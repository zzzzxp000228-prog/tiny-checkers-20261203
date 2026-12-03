# Bitboard bot
import os,json,http.client
XY=[(2*(i%4)+i//4%2,i//4) for i in range(32)]
SQ=[chr(97+x)+str(y+1) for x,y in XY]
J=[[[] for i in XY] for _ in (0,1,2)]
S=[{},{}]
for i,(x,y) in enumerate(XY):
 for dx,dy in ((1,1),(-1,1),(1,-1),(-1,-1)):
  s=dy<0
  if (a:=(x+dx,y+dy)) in XY:
   j=XY.index(a)
   S[s][j-i]=S[s].get(j-i,0)|1<<i
   if (b:=(x+2*dx,y+2*dy)) in XY:
    e=XY.index(b)
    for t in (s,2):J[t][i].append((1<<j,1<<e,e))
S=[tuple(d.items()) for d in S]
C=0xf0000000,15
MID=0x00666600
ADV=0xfff00000,0xfff
def shift(b,d):
 return b<<d if d>0 else b>>-d
T=[[(d,m&shift(n,-d),e) for d,m in a for e,n in a if abs(d+e-8+16*t)==1] for t,a in enumerate(S)]
def gen(p,q,k,s,leaf=False):
 out=[]
 empty=~(-1<<32)^(p|q)
 a=0
 for t,u in ((s,p),(1-s,p&k)):
  if u:
   for d,m,e in T[t]:
    a|=u&m&shift(q&shift(empty,-e),-d)
 if not a:
  for t,u in ((s,p),(1-s,p&k)):
   for d,m in S[t]:
    b=shift(u&m,d)&empty
    if b and leaf:return 1
    while b:
     v=b&-b;b-=v
     j=v.bit_length()-1;i=j-d;w=1<<i
     out.append(((i+32)*32+j,p^w^v,q,(k&~w)|(v if (w&k or v&C[s]) else 0)))
  return out
 def jump(i,q,k,path,opts):
  n=len(out)
  for h,v,j in opts[i]:
   if q&h and not v&(stay|q):
    z=path*32+j;q1=q^h;k1=k&~h
    if v&C[s] and opts is J[s]:out.append((z,stay|v,q1,k1|v))
    else:jump(j,q1,k1,z,opts)
  if len(out)==n and path>=1024:
   v=1<<i;out.append((path,stay|v,q,k|(v if opts is J[2] else 0)))
 while a:
  u=a&-a;a-=u;i=u.bit_length()-1;stay=p^u
  jump(i,q,k&~u,i+32,J[2 if k&u else s])
 return out
pc=int.bit_count
def value(p,q,k,s):
 a=p&~k;b=q&~k;n=pc(p|q);m=2*pc(p)-n
 v=m*(124-n)+(pc(p&k)-pc(q&k))*(61+25//(1+n//4))
 v+=5*(pc(p&MID)-pc(q&MID))+9*(pc(a&ADV[s])-pc(b&ADV[1-s]))
 v+=n//3*(pc(a&C[1-s])-pc(b&C[s]))
 e=~(-1<<32)^(p|q);x=shift(p,4-8*s);y=shift(q,8*s-4)
 v+=4*(pc(x&p)-pc(y&q))+pc(x&e)-pc(y&e)
 if n<=8 and v:v+=(1 if v>0 else -1)*7*pc((q if v>0 else p)&0x81818181)
 return v
def pick(p,q,k,s,c,limit,ply):
 tt={};hist={};kill={};nodes=0
 def ab(p,q,k,s,c,d,a,b,h):
  nonlocal nodes
  nodes+=1
  if nodes>limit:raise OverflowError
  if c>=40:return 0
  key=p,q,k,s,c,h
  D,V,f,hint=tt.get(key,(-99,0,0,0))
  if D>=d and (f==0 or f>0 and V>=b or f<0 and V<=a):return V
  ms=gen(p,q,k,s,d<=0)
  if not ms:return h-30000
  if h==ply:return 0
  if ms==1:return value(p,q,k,s)*(80-c)//80
  cap=ms[0][2]!=q
  kp=pc(k&p)
  ms.sort(key=lambda x:99999 if x[0]==hint else 256*(pc(q^x[2])+pc(x[3]&x[1])-kp)+128*(x[0]&1023==kill.get(h))+hist.get(x[0]&1023,0),reverse=True)
  lo=a;best=-32000
  for i,(m,x,y,z) in enumerate(ms):
   args=y,x,z,1-s,0 if cap else c+1
   if i:
    r=int(d>=4 and i>=4 and not cap and pc(z&x)==kp)
    v=-ab(*args,d-1-r,-a-1,-a,h+1)
    if r and v>a:v=-ab(*args,d-1,-a-1,-a,h+1)
    if a<v<b:v=-ab(*args,d-1,-b,-a,h+1)
   else:v=-ab(*args,d-1,-b,-a,h+1)
   if v>best:best=v;move=m
   a=max(a,v)
   if a>=b:
    if not cap:
     t=m&1023;kill[h]=t
     hist[t]=min(120,hist.get(t,0)+d*d)
    break
  if len(tt)>16000:tt.clear()
  tt[key]=d,best,(best>=b)-(best<=lo),move
  return best
 root=p,q,k,s,c
 move=gen(p,q,k,s)[0][0];v=done=0
 try:
  for d in range(1,49):
   a,b=v-24,v+24
   w=ab(*root,d,a,b,0)
   v=w if a<w<b else ab(*root,d,-32000,32000,0)
   move=tt[(*root,0)][3]
   done=d
   if abs(v)>29000:break
 except OverflowError:pass
 return move,nodes,done,v
def decode(m):
 a=''
 while m>=32:a=SQ[m%32]+a;m//=32
 return a
def parse(pos):
 a,s,c=pos.split()
 s=s=='w'
 return (*(sum(1<<i for i,v in enumerate(a) if v in t) for t in ['bB','wW'][::1-2*s]+['BW']),s,int(c))
def run():
 H=http.client.HTTPConnection(os.environ['MAKEFUN_ENV_URL'].split('/')[2])
 def post(path,data):
  H.request('POST',path,json.dumps(data))
  return json.load(H.getresponse())
 credit=0
 while True:
  g=post('/game',{})
  if g['status']=='done':return
  credit+=1650000
  while g['status']=='your_move':
   m,*ls=g['legal_moves']
   if ls:
    a=parse(g['position'])
    z,n,_,_=pick(*a,min(96000,credit//(15+pc(a[0]|a[1]))),400-g['plies'])
    credit-=n
    m=decode(z)
   g=post('/move',dict(game=g['game'],move=m))
if __name__=='__main__': run()

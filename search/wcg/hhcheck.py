from models import *
from cg9use import groupoid, natural
import random
random.seed(5)
mats=[l.strip() for l in open('cg9_mats.txt')]
Cs=[groupoid(s) for s in random.sample(mats,30)]
Cs=[C for C in Cs if not natural(C)][:2]
ms=[m for m in load(R+'iso8.txt')]+[twisted(),product(central(3),T)]+load(R+'models16_sample.txt',4)+[product(C,T) for C in Cs]
ok1=ok2=0; tot=0
for M in ms:
    n=len(M); r=range(n); d=[len(set(M[x])) for x in r]; k=min(d)
    for u in [x for x in r if d[x]==k][:3]:
        tot+=1
        m_ok=all(M[M[M[u][a]][M[u][b]]][M[M[M[M[u][a]][M[u][b]]][c]][dd]]==M[M[M[u][a]][M[u][b]]][c] for a in r for b in r for c in r for dd in r) if n<=18 else None
        ok1+= bool(m_ok)
print(ok1,tot)

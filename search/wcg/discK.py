# identities over {x,y,c} valid for all models and all c in K (min degree)
import io, contextlib, random, numpy as np, sys
with contextlib.redirect_stdout(io.StringIO()):
    from cg9use import groupoid, natural
from models import *
random.seed(7)
mats=[l.strip() for l in open('cg9_mats.txt')]
Cs=[groupoid(s) for s in random.sample(mats,30)]
Cs=[C for C in Cs if not natural(C)][:1]
ms=[np.array(twisted()),np.array(product(twisted(),central(2)))]+[np.array(m) for m in load(R+"iso8.txt")]+[np.array(product(central(3),T))]+[np.array(m) for m in load(R+'models16_sample.txt',3)]+[np.array(product(C,T)) for C in Cs]
data=[]
for M in ms:
    n=len(M); d=np.array([len(set(M[x])) for x in range(n)]); k=d.min()
    Ks=[c for c in range(n) if d[c]==k]
    P=np.array([(x,y,c) for x in range(n) for y in range(n) for c in Ks])
    if len(P)>3000: P=P[np.random.RandomState(1).choice(len(P),3000,replace=False)]
    data.append((M,P))
names=['x','y','c']
def leaf(i): return [P[:,i] for M,P in data]
MAXS=int(sys.argv[1])
byvec={}; lv={1:[]}
def key(vec): return b''.join(v.astype(np.int16).tobytes() for v in vec)
for i,nm in enumerate(names):
    v=leaf(i); kk=key(v); byvec.setdefault(kk,[]).append(nm); lv[1].append((nm,v))
for s in range(2,MAXS+1):
    lv[s]=[]
    for a in range(1,s):
        for na,va in lv[a]:
            for nb,vb in lv[s-a]:
                vec=[M[p,q] for (M,P),p,q in zip(data,va,vb)]
                kk=key(vec); nm='('+na+'*'+nb+')'
                if kk in byvec: byvec[kk].append(nm)
                else: byvec[kk]=[nm]; lv[s].append((nm,vec))
for kk,names_ in byvec.items():
    if len(names_)>1:
        for o in names_[1:]: print(o,'=',names_[0])

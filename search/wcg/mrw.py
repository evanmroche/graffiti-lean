import io, contextlib, random, numpy as np
with contextlib.redirect_stdout(io.StringIO()):
    from cg9use import groupoid, natural
from models import *
random.seed(5)
mats=[l.strip() for l in open('cg9_mats.txt')]
Cs=[groupoid(s) for s in random.sample(mats,30)]
Cs=[C for C in Cs if not natural(C)][:1]
ms=[np.array(m) for m in load(R+'iso8.txt')]+[np.array(twisted()),np.array(product(central(3),T))]+[np.array(m) for m in load(R+'models16_sample.txt',3)]+[np.array(product(C,T)) for C in Cs]+[np.array(product(twisted(),central(2)))]
rng=np.random.RandomState(2)
data=[]
for M in ms:
    n=len(M); d=np.array([len(set(M[x])) for x in range(n)]); K=np.where(d==d.min())[0]
    P=np.stack([rng.randint(0,n,300),rng.randint(0,n,300),rng.randint(0,n,300),K[rng.randint(0,len(K),300)]],1)
    data.append((M,P))
names=['x','y','s','u']
def ok(vec):
    for (M,P),r in zip(data,vec):
        x,y,s,u=P.T
        if np.any(M[x,M[r,y]]!=M[x,M[s,u]]): return False
    return True
lv={1:[(nm,[P[:,i] for M,P in data]) for i,nm in enumerate(names)]}
seen=set(); found=[]
for nm,v in lv[1]:
    if ok(v): found.append(nm)
for size in range(2,6):
    lv[size]=[]
    for a in range(1,size):
        for na,va in lv[a]:
            for nb,vb in lv[size-a]:
                vec=[M[p,q] for (M,P),p,q in zip(data,va,vb)]
                key=b''.join(x.astype(np.int16).tobytes() for x in vec)
                if key in seen: continue
                seen.add(key); nm='('+na+'*'+nb+')'; lv[size].append((nm,vec))
                if ok(vec): found.append(nm)
                if len(found)>=4: break
            if len(found)>=4: break
        if len(found)>=4: break
    print(size,len(lv[size]),found[:4],flush=True)
    if found or len(lv[size])>20000: break

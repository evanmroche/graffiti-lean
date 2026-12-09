import io, contextlib, random
with contextlib.redirect_stdout(io.StringIO()):
    from cgu import cong_gen
from models import *
from cg9use import groupoid, natural
from collections import Counter
random.seed(5)
mats=[l.strip() for l in open('cg9_mats.txt')]
Cs=[]
for s in random.sample(mats,400):
    M=groupoid(s)
    if not natural(M): Cs.append(M)
    if len(Cs)>=4: break
def test(M):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; d=[len(o) for o in O]; k=min(d); D=max(d)
    K=[x for x in r if d[x]==k]; H=[x for x in r if d[x]==D]
    res={}
    res['kD=N']=(k*D==n)
    res['HHinK']=all(d[M[w][w2]]==k for w in H for w2 in H)
    res['beta']=tuple(sorted(Counter(len([y for y in O[w] if d[y]==k]) for w in H).items()))
    res['|K|,|H|']=(len(K),len(H),k)
    u=K[0]; o=list(O[u]); th=cong_gen(M,[(o[0],x) for x in o[1:]])
    res['theta']=tuple(sorted(Counter(len(c) for c in th).items()))
    cl={}
    for i,c in enumerate(th):
        for x in c: cl[x]=i
    res['degconst']=all(len(set(d[x] for x in c))==1 for c in th)
    m=len(th); Q=[[cl[M[x][y]] for y in r] for x in r]  # use rep
    Qt={}
    for x in r:
        for y in r: Qt[(cl[x],cl[y])]=cl[M[x][y]]
    bad=sum(1 for a in r for v in O[a] for z in O[v] if Qt[(cl[a],cl[z])]==cl[v] and M[a][z]!=v)
    res['RLbad']=bad
    res['D1']=all(len(set(d[M[w][a]] for w in o))==1 for a in r)
    res['D2']=all(len(set(d[M[a][w]] for w in o))==1 for a in r)
    return res
for C in Cs:
    for nm,M in [('CxT',product(C,T)),('CxT2',product(C,product(T,T)))]:
        print(nm, test(M))

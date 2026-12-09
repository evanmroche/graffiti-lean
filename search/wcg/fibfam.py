from models import *
from collections import Counter
import sys
def fam(M, v):
    n=len(M); r=range(n)
    O=[frozenset(M[x]) for x in r]; I=[frozenset(M[a][x] for a in r) for x in r]
    d=[len(o) for o in O]
    F={a: frozenset(w for w in r if M[a][w]==v) for a in I[v]}
    fs=set(F.values())
    # closure under intersection / union?
    inter=all((A&B) in fs for A in fs for B in fs)
    union=all((A|B) in fs for A in fs for B in fs)
    sizes=Counter(len(A) for A in fs)
    mult=Counter(Counter(F.values()).values())
    # atoms of generated partition
    atoms=Counter()
    for w in O[v]:
        sig=tuple(sorted(a for a in F if w in F[a]))
        atoms[sig]+=1
    return dict(dv=d[v], nfib=len(fs), sizes=dict(sizes), inter=inter, union=union, mult=dict(mult), atomsizes=dict(Counter(atoms.values())), natoms=len(atoms))
for name,M in [('tw32',twisted())]+[('m16',m) for m in load(R+'models16_sample.txt',3)]+[('iso8',m) for m in load(R+'iso8.txt')[:3]]:
    n=len(M)
    seen=set()
    for v in range(n):
        f=fam(M,v); key=str(f)
        if key not in seen: seen.add(key); print(name, v, f)

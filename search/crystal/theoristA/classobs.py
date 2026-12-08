# For modulus M: m(w,i) mod M depends on (w mod M, i mod Pi). Find class pairs (c,C) of i mod Pi with disjoint residue sets.
import sys
from math import lcm
def tmod(j,M,K):
    t=[0,2%M]
    for k in range(K): t.append((j*t[-1]-t[-2]+2)%M)
    return t
def period(j,M):
    t=[0,2%M]; k=1
    while True:
        t.append((j*t[-1]-t[-2]+2)%M); k+=1
        if t[-2]==0 and t[-1]==2%M: return k-1
M=int(sys.argv[1])
Pi=1
for w in range(M): Pi=lcm(Pi,period((w-2)%M,M))
S={}
for c in range(Pi):
    s=set()
    for w in range(M):
        t=tmod((w-2)%M,M,Pi+3)
        y=t[(c+1)%Pi] if True else None
        s.add((w*y*(y-1))%M)
    S[c]=s
print("M",M,"Pi",Pi)
pairs=[(c,C) for c in range(Pi) for C in range(Pi) if c<=C and not (S[c]&S[C])]
print("disjoint class pairs:",pairs[:40], "count",len(pairs))
print({c:sorted(S[c]) for c in range(min(Pi,12))})

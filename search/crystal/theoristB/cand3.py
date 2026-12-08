from common import *
import sys
from collections import Counter
NMAX=int(float(sys.argv[1]))
cr=all_crystals(NMAX)
C=Counter(); ex={}
for n,w,i,a,b in sorted(cr):
    m=n+1; T=(a+b)//w
    f=factor(m); ds=divisors_from(f)
    for t1 in ds:
        T0=t1+1
        if T0==T or T0<3 or m%(T0*t1): continue
        w0=m//(T0*t1)
        if w0<3 or w0>T0-1: continue
        key=(min(i,3),'T0>T' if T0>T else 'T0<T')
        C[key]+=1
        ex.setdefault(key,[]).append((n,w,i,T,w0,T0))
print("crystals",len(cr))
for k,v in sorted(C.items()): print(k,v, ex[k][:4])

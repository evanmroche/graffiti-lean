from common import *
# verify: crystals <-> (Y,Z) coprime, YZ | Y^2+Z^2-1, n=(2X^2-1)(2wY^2-1), X=Y+Z, w=(X^2-1)/(YZ)
NMAX=10**9
S1=set()
for n,w,i,a,b in all_crystals(NMAX): S1.add((a,b))
S2=set()
for Y in range(1,40000):
    for Z in range(1,40000):
        X=Y+Z
        if (2*X*X-1) > NMAX: break
        if (Y*Y+Z*Z-1)%(Y*Z): continue
        w=(X*X-1)//(Y*Z)
        a,b=sorted((2*X*X-1,2*w*Y*Y-1))
        if a>1 and a*b<=NMAX: S2.add((a,b))
print(len(S1),len(S2),S1==S2)
# brute check on small range
S3=set()
for a in range(3,2000,2):
    for b in range(a,10**6//a+1,2):
        if is_crystal_pair(a,b): S3.add((a,b))
print(len(S3), S3=={p for p in S1 if p[0]*p[1]<=10**6})

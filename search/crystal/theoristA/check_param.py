# Check the (X,Y) parametrisation and related claims against brute force (small, memory-light).
import math
from math import gcd, isqrt
LIM=2*10**6
brute=set()
for a in range(3,isqrt(LIM)+1,2):
    for b in range(a+2,LIM//a+1,2):
        if (a+b)**2 % ((a+1)*(b+1))==0: brute.add((a,b))
print("brute crystals n<=%d:"%LIM,len(brute))
def issq(v): r=isqrt(v); return r*r==v
bad=0
for a,b in brute:
    n=a*b; m=n+1; s=(a+1)//2; t=(b+1)//2
    w=(a+b)**2//((a+1)*(b+1))
    # T1: one of s,t is a square X^2, the other w*Y^2, with X^2 - wXY + wY^2 = 1
    reps=[]
    for p,q in ((s,t),(t,s)):
        if issq(p) and q%w==0 and issq(q//w):
            X=isqrt(p); Y=isqrt(q//w)
            if X*X-w*X*Y+w*Y*Y==1: reps.append((X,Y))
    if not reps: bad+=1; print("T1 fail",a,b); continue
    for X,Y in reps:
        Z=X-Y
        ok = Y>=1 and Z>=1 and Y*Y+Z*Z-(w-2)*Y*Z==1 and (X*X-1)%(Y*Z)==0
        u=(a*b+1)//(a+b)
        ok = ok and m==2*w*X*Y*(2*X*Y-1) and u==2*X*Y-1
        ok = ok and (n-(2*w-1))%Z==0 and gcd(Y,Z)==1 and (Z*Z-1)%Y==0 and (Y*Y-1)%Z==0
        ok = ok and (2*(a+b))%1==0 and ((a+1)*(b+1))%(2*(a+b))==0
        if not ok: bad+=1; print("fail",a,b,X,Y,w)
print("failures:",bad)
# converse T6: every coprime (Y,Z) with Y|Z^2-1, Z|Y^2-1 gives a crystal; compare sets
conv=set()
for Y in range(1,1500):
    for Z in range(1,1500):
        if (Z*Z-1)%Y==0 and (Y*Y-1)%Z==0:
            X=Y+Z; w=(X*X-1)//(Y*Z)
            A=2*X*X-1; B=2*w*Y*Y-1
            a,b=min(A,B),max(A,B)
            if a>1 and a*b<=LIM: conv.add((a,b))
print("from (Y,Z):",len(conv),"equal:",conv==brute)

# Runge-type check for the index pair (i,I)=(1,4): f(w)=m(w,1)=2w(w-1)(2w-3), g(W)=m(W,4)=2W N4 (2N4-1), N4=(W-1)(W-3)(W^2-3W+1).
from fractions import Fraction as Fr
def pmul(a,b):
    r=[Fr(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def padd(a,b):
    n=max(len(a),len(b)); return [ (a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def psc(a,c): return [c*x for x in a]
def P(*c): return [Fr(x) for x in c]   # coefficients low->high
W=P(0,1)
N4=pmul(pmul(P(-1,1),P(-3,1)),P(1,-3,1))
g=pmul(psc(pmul(W,N4),2),padd(psc(N4,2),P(-1)))
def f_of(h): # f(h)=4h^3-10h^2+6h
    h2=pmul(h,h); h3=pmul(h2,h)
    return padd(padd(psc(h3,4),psc(h2,-10)),psc(h,6))
print("deg g",len(g)-1,"lead",g[-1])
# find h = W^3 + a W^2 + b W + c minimizing degree of g - f(h)
import itertools
h=[Fr(0),Fr(0),Fr(0),Fr(1)]
for k in (2,1,0):   # successively kill coefficients of W^(6+k)
    # coefficient of W^(6+k) in f(h) is linear in h[k] with slope 12 (from 4*3*h3^2*hk)
    d=padd(g,psc(f_of(h),-1))
    h[k]+= d[6+k]/12
d=padd(g,psc(f_of(h),-1))
while d and d[-1]==0: d.pop()
print("h =",h)
print("g - f(h): degree",len(d)-1,"coeffs high->low",[str(x) for x in d[::-1]])

# rigorous finish: E(W)=g-f(h)>0 and F2(W)=f(h+1/162)-g>0 for W>=W0 (Cauchy root bound), small W by direct check
def ev(p,x): return sum(c*x**i for i,c in enumerate(p))
def cauchy(p):
    p=p[:]; 
    while p[-1]==0: p.pop()
    return 1+max(abs(c/p[-1]) for c in p[:-1])
E=d
hd=h[:]; hd[0]+=Fr(1,162)
F2=padd(f_of(hd),psc(g,-1))
while F2[-1]==0: F2.pop()
print("deg F2",len(F2)-1,"lead",F2[-1])
B=max(cauchy(E),cauchy(F2)); print("Cauchy bound on real roots of E and F2:",float(B))
W0=int(B)+1
assert all(ev(E,x)>0 and ev(F2,x)>0 for x in range(W0,W0+5))  # leading coeffs positive => positive beyond bound
assert E[-1]>0 and F2[-1]>0
assert all(162*ev(h,x)==int(162*ev(h,x)) for x in range(1,50))
# direct check for 4<=W<W0 (and confirm h(W)>=2 there not needed): is g(W)=f(w) for some integer w>=3?
def f(w): return 2*w*(w-1)*(2*w-3)
from math import isqrt
sols=[]
for Wv in range(4,W0+1):
    gv=int(ev(g,Wv)); lo,hi=2,2
    while f(hi)<gv: hi*=2
    while lo<hi:
        mid=(lo+hi)//2
        if f(mid)<gv: lo=mid+1
        else: hi=mid
    if f(lo)==gv: sols.append((Wv,lo))
print("W0 =",W0,"; solutions with 4<=W<=W0:",sols)
print("min over W>=W0 of h(W) >= 2:", all(ev(h,x)>=2 for x in range(W0,W0+3)))

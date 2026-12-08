# Checks for the lemmas in proof_B.md (small, memory-light).
from common import *
import math
ok=True
# (1) e-sequence factorizations: c_i +1 = 2*om_{i+1} e_{i+1}^2, c_i -1 = 2*om_i e_i e_{i+2}; n+1 = 2 s1 s2 (E1E2+E0E3)
for w in range(3,60):
    e=[0,1]
    for k in range(1,40): e.append((w if k%2==0 else 1)*e[k]-e[k-1])
    om=lambda k: w if k%2==0 else 1
    c=[1,2*w-1]
    for k in range(1,30): c.append((w-2)*c[k]-c[k-1]+w)
    for i in range(1,25):
        if w==3 and i>1: break
        a,b=c[i],c[i+1]
        E0,E1,E2,E3=e[i],e[i+1],e[i+2],e[i+3]
        s1,s2=E0+E2,E1+E3
        ok &= (a+1==2*om(i+1)*E1**2) and (a-1==2*om(i)*E0*E2) and (b+1==2*om(i+2)*E2**2)
        ok &= (a+1==2*E1*s1) and (a-1==2*E0*s2) and (b+1==2*E2*s2) and (b-1==2*E3*s1)
        ok &= (E1*E2-E0*E3==1) and (s1%E1==0) and (s2%E2==0) and (s1*s2==w*E1*E2)
        m=a*b+1; T=(a+b)//w
        ok &= (m==2*s1*s2*(E1*E2+E0*E3)) and (T==2*E1*E2) and (m==w*T*(T-1)) and (w<=T//2+1) and ((w==T//2+1)==(i==1))
        if i>=2: ok &= (T>=2*(w-1)*(w-2))
print("e-sequence identities:",ok)
# (2) Lemma A sanity: pronic coincidences w T(T-1) = w' T'(T'-1), w>w', ww' square  =>  w >= 4T'
from collections import defaultdict
viol=0; found=0
for w in range(1,400):
    for wp in range(1,w):
        r=math.isqrt(w*wp)
        if r*r!=w*wp: continue
        for T in range(2,3000):
            m=w*T*(T-1)
            q=m//wp; s=math.isqrt(1+4*q)
            if q*wp==m and s*s==1+4*q:
                Tp=(1+s)//2
                found+=1
                if not (w>=4*Tp): viol+=1; print("VIOL",w,wp,T,Tp)
print("Lemma A: coincidences found",found,"violations",viol)
# (3) index ordering: t_k(w) increasing in k (w>=4) and in w (k>=2)
def tseq(w,K):
    t=[0,2]
    for k in range(1,K): t.append((w-2)*t[k]-t[k-1]+2)
    return t
mono=all(tseq(w,30)[k]<tseq(w,30)[k+1] for w in range(4,80) for k in range(0,29))
monow=all(tseq(w,30)[k]<tseq(w+1,30)[k] for w in range(3,80) for k in range(2,30))
print("t_k increasing in k:",mono," in w:",monow)

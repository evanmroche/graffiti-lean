# For each crystal n<=NMAX, list pronic divisors T'(T'-1) | m=n+1 with T'>T (w'<w), w'>=4, and test D'.
from common import *
import sys
NMAX=int(float(sys.argv[1]))
cr=all_crystals(NMAX)
cnt=0; tot=0; shown=0
stats={}
for n,w,i,a,b in sorted(cr):
    m=n+1; T=(a+b)//w
    assert w*T*(T-1)==m
    f=factor(m); ds=divisors_from(f); dset=set(ds)
    for t1 in ds:  # t1 = T'-1
        Tp=t1+1
        if Tp<=T: continue
        if m%(Tp*t1): continue
        wp=m//(Tp*t1)
        if wp<4: continue
        tot+=1
        Dp=wp*(wp-4)*Tp*Tp+4*wp*Tp+4
        sq=is_square(Dp)
        if sq: print("COLLISION?",n,w,T,wp,Tp)
        if shown<40:
            print(n,"w,i,T=",w,i,T," cand w',T'=",wp,Tp, "  T'(T'-1)=",Tp*t1)
            shown+=1
print("crystals",len(cr),"candidates",tot)

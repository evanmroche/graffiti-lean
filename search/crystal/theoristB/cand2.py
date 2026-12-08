from common import *
import sys
def jacobi(a,n):
    assert n>0 and n%2==1
    a%=n; r=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5): r=-r
        a,n=n,a
        if a%4==3 and n%4==3: r=-r
        a%=n
    return r if n==1 else 0
NMAX=int(float(sys.argv[1]))
cr=all_crystals(NMAX)
res=[]
for n,w,i,a,b in sorted(cr):
    m=n+1; T=(a+b)//w
    f=factor(m); ds=divisors_from(f)
    for t1 in ds:
        Tp=t1+1
        if Tp<=T or m%(Tp*t1): continue
        wp=m//(Tp*t1)
        if wp<4: continue
        Dp=wp*(wp-4)*Tp*Tp+4*wp*Tp+4
        # local obstructions: odd primes p|m with (Dp/p)=-1, and where they sit
        bad=[]
        for p,e in f.items():
            if p==2: continue
            if jacobi(Dp,p)==-1:
                where=[nm for nm,v in (('w',w),('T',T),('u',T-1),("w'",wp),("T'",Tp),("u'",Tp-1)) if v%p==0]
                bad.append((p,''.join(where)))
        # symbols
        u=T-1; up=Tp-1
        Jb=jacobi(Dp,u)
        print(n,"(w,i,T)=",(w,i,T),"(w',T')=",(wp,Tp),"Dp mod8",Dp%8,"(Dp/u)=",Jb,"obstr:",bad, "Dp mod m-primes all ok" if not bad else "")

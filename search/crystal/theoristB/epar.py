# check the (p,q,E) parametrization of pronic coincidences on the candidate list (crystal 1 admissible)
from common import *
from fractions import Fraction
cr=all_crystals(10**12); bad=0; cnt=0; rows=[]
for n,w,i,a,b in cr:
    m=n+1; T=(a+b)//w
    for t1 in divisors_from(factor(m)):
        Tp=t1+1
        if Tp<=T or m%(Tp*t1): continue
        wp=m//(Tp*t1)
        if wp<3: continue
        fr=Fraction(T-1, wp*Tp); p,q=fr.numerator, fr.denominator
        E=q*q-w*wp*p*p
        ok = E>0 and q*(q+wp*p)%E==0 and q*(q+wp*p)//E==T and q*(q+w*p)//E==Tp and fr==Fraction(m,(a+b)*(wp*Tp))
        cnt+=1; bad+= (not ok)
        if len(rows)<8: rows.append((w,i,T,wp,Tp,p,q,E))
print("candidates",cnt,"param failures",bad); print(rows)

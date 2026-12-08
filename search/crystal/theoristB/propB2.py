import math
bad=0
for w in range(8,2000001,2):
    m=2*w*(w-1)*(2*w-3); wp=w//2
    q,r=divmod(m,wp)
    if r==0:
        s=math.isqrt(1+4*q)
        if s*s==1+4*q: bad+=1; print("pronic!",w)
print("Prop B2 check, even w<=2e6, counterexamples:",bad)

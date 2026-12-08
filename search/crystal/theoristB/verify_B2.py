from common import *
import math
ok=True
# Lemma 6 via norm form: w*Y*(X-Y)=X^2-1  =>  w <= X+1 <= P+1 ; equality iff i=1
for n,w,i,a,b in all_crystals(10**15):
    if (a+1)%2: ok=False
    A1,B1=(a+1)//2,(b+1)//2
    if i%2==0: X=math.isqrt(A1); Y2=B1//w; assert B1%w==0 and X*X==A1
    else: X=math.isqrt(B1); Y2=A1//w; assert A1%w==0 and X*X==B1
    Y=math.isqrt(Y2); assert Y*Y==Y2 and X*X-w*X*Y+w*Y*Y==1 and X>Y>=1
    P=X*Y; T=(a+b)//w
    ok &= (T==2*P) and (w<=X+1<=P+1) and ((w==P+1)==(i==1)) and (a*b+1==2*w*P*(2*P-1))
    # Pell form of the lead: w V^2-(w-4)R^2=4, V=(w-4)P+1, R=(b-a)/2
    V=(w-4)*P+1; R=(b-a)//2; ok &= (w*V*V-(w-4)*R*R==4)
    # w=4 family: n+2 square, n = 7 mod 8, all primes +-1 mod 8 (check primes on small n)
    if w==4:
        ok &= is_square(a*b+2) and (a*b)%8==7
        if a*b<10**12: ok &= all(p%8 in (1,7) for p in factor(a*b))
    # (2/W)=-1 when w=2,3 mod 4 and Y odd, W = 2wY^2-1
    W=2*w*Y*Y-1
    if Y%2==1 and w%4 in (2,3): ok &= (W%8 in (3,5))
print("Lemma 6 / Pell form / w=4 facts:",ok)

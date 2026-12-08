# brute-force crystals (a odd, b odd, a<b, n=ab <= LIM) and check reductions R2-R6; also R4 converse
import math
LIM=3*10**6
cry=set(); bad=0
for a in range(3, int(math.isqrt(LIM))+1, 2):
    for b in range(a, LIM//a+1, 2):
        if (a+b)**2 % ((a+1)*(b+1))==0:
            cry.add((a,b))
            n=a*b; m=n+1; w=(a+b)**2//((a+1)*(b+1))
            ok = (m%(a+b)==0)
            u = m//(a+b) if ok else None
            ok = ok and (a+b)%(u+1)==0 and m==w*u*(u+1) and (a+1)*(b+1)==w*(u+1)**2
            x=a-u; y=u+1
            ok = ok and 2<=x<y and (x*(x-2)+y*(y-2))%(x*y)==0 and a==x+y-1 and b==y-1+y*(y-2)//x
            ok = ok and u<a<2*u and b<a*a and 3<=w<=u and a!=b
            if not ok: bad+=1; print("FAIL",a,b)
print("crystals with n<=%d:"%LIM, len(cry), "reduction failures:", bad)
# converse: every (x,y) with 2<=x<y, xy | x(x-2)+y(y-2) gives a crystal with n<=LIM
conv=set()
for y in range(3, 2000):
    for x in range(2, y):
        if (x*(x-2)+y*(y-2))%(x*y)==0:
            a=x+y-1; b=y-1+y*(y-2)//x
            if a*b<=LIM: conv.add((a,b))
print("from (x,y):",len(conv),"equal sets:",conv==cry)

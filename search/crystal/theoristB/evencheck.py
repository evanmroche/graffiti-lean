# crystal pairs without the oddness requirement: n=ab, 1<a<=b, (a+1)(b+1) | (a+b)^2 ; look for n with >=2 pairs
from collections import defaultdict
LIM=2*10**6
D=defaultdict(list)
import math
for a in range(2, math.isqrt(LIM)+1):
    for b in range(a, LIM//a+1):
        if (a+b)**2 % ((a+1)*(b+1))==0:
            D[a*b].append((a,b,(a+b)**2//((a+1)*(b+1))))
cnt_even=sum(1 for n in D if n%2==0); print("n even with a crystal pair:",cnt_even, "odd:", sum(1 for n in D if n%2))
multi=[(n,v) for n,v in D.items() if len(v)>1]
print("multi:",len(multi)); print(sorted(multi)[:20])
print("some even:", sorted([(n,v) for n,v in D.items() if n%2==0])[:15])

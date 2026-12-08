# pairs (a,b), a<b, with (a+b) | (ab+1): parametrized by k | a^2-1, b = (a^2-1)/k - a.
# crystal additionally needs k*(a-k+1) | a^2-1.  Look for n with two such pairs.
import sys
from collections import defaultdict
A=int(sys.argv[1])
def divisors(x):
    ds=[];i=1
    while i*i<=x:
        if x%i==0: ds.append(i); ds.append(x//i)
        i+=1
    return ds
weak=defaultdict(list); cry=defaultdict(list)
for a in range(3,A,2):
    N=a*a-1
    for k in set(divisors(N)):
        b=N//k-a
        if b<=a: continue
        n=a*b
        weak[n].append((a,b,k))
        if N % (k*(a-k+1))==0: cry[n].append((a,b,k))
dw=[(n,v) for n,v in weak.items() if len(v)>1]
dc=[(n,v) for n,v in cry.items() if len(v)>1]
print("weak pairs:",sum(len(v) for v in weak.values()),"n with >=2 weak pairs:",len(dw))
print("crystals:",sum(len(v) for v in cry.values()),"n with >=2 crystal pairs:",len(dc))
for n,v in sorted(dw)[:12]:
    print(n,v,[ (a,b,k, (a*a-1)%(k*(a-k+1))==0) for a,b,k in v])

# weak collisions n=ab=cd with (a+b)|(n+1),(c+d)|(n+1); check K relations
import sys, math
from collections import defaultdict
A=int(sys.argv[1])
def divisors(x):
    ds=[];i=1
    while i*i<=x:
        if x%i==0: ds.append(i); ds.append(x//i)
        i+=1
    return set(ds)
weak=defaultdict(list)
for a in range(3,A,2):
    N=a*a-1
    for k in divisors(N):
        b=N//k-a
        if b<=a: continue
        weak[a*b].append((a,b))
cnt=0
for n,v in sorted(weak.items()):
    if len(v)<2: continue
    v=sorted(v)
    for i1 in range(len(v)):
      for i2 in range(i1+1,len(v)):
        a,b=v[i1]; c,d=v[i2]   # a<c
        m=n+1; S=a+b; Sp=c+d
        g=math.gcd(a,c); al=a//g; ga=c//g; h=b//ga
        assert d==al*h and b==ga*h
        D2=ga*ga-al*al; Dh=h*h-g*g
        Kn=m*D2; Kd=S*Sp; K=Kn//Kd; Kp=(m*Dh)//(S*Sp)
        ok1 = Kn%Kd==0 and (K*g*h-1)%al==0 and (K*g*h+1)%ga==0 and (m*Dh)%(S*Sp)==0
        if cnt<12 or not ok1:
            print(n,(a,b),(c,d),"g,al,ga,h=",(g,al,ga,h),"K=",K,"K'=",Kp,"ok",ok1,"(Kgh+1)/(al ga)=",(K*g*h+1)//(al*ga),"(K'al ga+1)/(gh)=",(Kp*al*ga+1)//(g*h))
        cnt+=1
print("pairs",cnt)

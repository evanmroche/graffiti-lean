import re, math, sys
from math import gcd
rows=[]
for line in open('coll200k.txt'):
    mm=re.search(r'n=(\d+) \(a=(\d+),b=(\d+)\) \(c=(\d+),d=(\d+)\)',line)
    if not mm: continue
    n,a,b,c,d=map(int,mm.groups()); tag=line.split()[0]
    rows.append((tag,n,a,b,c,d))
def info(tag,n,a,b,c,d):
    m=n+1; P=a+b; Q=c+d; G=gcd(P,Q); L=P*Q//G; k=m//L; assert m%L==0
    p,q=P//G,Q//G; u=m//P; U=m//Q
    g=gcd(a,c); al=a//g; ga=c//g; h=b//ga
    assert al*h==d and ga*h==b
    return dict(tag=tag[:6],n=n,a=a,b=b,c=c,d=d,u=u,U=U,k=k,G=G,p=p,q=q,g=g,al=al,ga=ga,h=h,
                us=P%(u+1)==0, Us=Q%(U+1)==0)
for r in rows[:40]:
    I=info(*r)
    print(I['tag'],'n',I['n'],'a,b',I['a'],I['b'],'c,d',I['c'],I['d'],'u',I['u'],'U',I['U'],'k',I['k'],'G',I['G'],"p'",I['p'],"q'",I['q'],'g,al,ga,h',I['g'],I['al'],I['ga'],I['h'])

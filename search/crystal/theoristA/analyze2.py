import re
from math import gcd
rows=[]
for line in open('coll200k.txt'):
    mm=re.search(r'n=(\d+) \(a=(\d+),b=(\d+)\) \(c=(\d+),d=(\d+)\)',line)
    if not mm: continue
    n,a,b,c,d=map(int,mm.groups()); tag=line.split()[0][:5]
    if n%2==0: continue
    rows.append((tag,n,a,b,c,d))
print(len(rows),"odd-n collisions")
import collections
st=collections.Counter()
for tag,n,a,b,c,d in rows:
    m=n+1;P=a+b;Q=c+d;u=m//P;U=m//Q;x=a-u;X=c-U
    rho_a=m/u**3; rho_c=m/U**3
    wa=P/(u+1); wc=Q/(U+1)
    st['rho_c<=0.5']+= rho_c<=0.5
    st['wc<=(U+3)/2']+= wc<=(U+3)/2
    st['X>=2']+= X>=2
    st['x>=2']+= x>=2
    st['Q<P']+=1
for k,v in st.items(): print(k,v)
print("sample with wc<=(U+3)/2:")
cnt=0
for tag,n,a,b,c,d in rows:
    m=n+1;P=a+b;Q=c+d;u=m//P;U=m//Q;x=a-u;X=c-U
    if Q/(U+1)<=(U+3)/2:
        cnt+=1
        if cnt<30: print(tag,n,(a,b),(c,d),'u',u,'x',x,'U',U,'X',X,'P/(u+1)=%.2f Q/(U+1)=%.2f'%(P/(u+1),Q/(U+1)), 'gcd(Q,U+1)=',gcd(Q,U+1),'gcd(P,u+1)=',gcd(P,u+1))

from math import isqrt
N=3232819590; V=6644911
A=[a for a in range(1,1479) if N%a==0]
print("divisors a<=1478:",len(A))
amgm=[];rest=[]
tot=0; mx=0
for a in A:
    m=N//a
    if m>=V or 4*a*a*m>=(V-m)**2: amgm.append(a); continue
    s=-(-(V-m)//a)   # need b+c >= s
    r=isqrt(m)
    # bstar: largest b with b*(s-1-b) < m  (then b<=bstar => b+c>=s)
    lo,hi=0,r
    # find largest b in [0,r] with b*(s-1-b) < m ; g increasing on [0,(s-1)/2]
    bs=0
    for b in range(0,r+1):
        if b*(s-1-b)<m: bs=b
        else: break
    w=r-bs
    rest.append((a,m,s,bs,r,w)); tot+=w; mx=max(mx,w)
print("AM-GM handles",len(amgm),"; remaining",len(rest),"total window",tot,"max",mx)
for t in rest[:50]: print(t)

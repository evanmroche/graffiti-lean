from common import *
cr=all_crystals(10**12)
tot=0; adj=0; ex=[]
for n,w,i,a,b in cr:
    ds=divisors_from(factor(n))
    mid=[d for d in ds if a<d<b]
    tot+=1
    if not mid: adj+=1
    elif len(ex)<5: ex.append((n,w,i,a,b,sorted(mid)[:4]))
print(tot,adj); print(ex)

from gen import crystals
from pronic import factor, merge, divisors
from collections import Counter
cs=crystals(10**14)
st=Counter(); ex=[]
for c in cs:
    a,b,n=c['a'],c['b'],c['n']
    M2=((n+1)//2)**2
    ds=divisors(merge(factor(a),factor(b)))
    S=sorted(d for d in ds if d>1 and M2%((d+1)//2)==0)
    st[len(S)]+=1
    if len(S)>2 and len(ex)<25: ex.append((c['w'],c['i'],a,b,S))
print(sorted(st.items()))
for e in ex: print(e)

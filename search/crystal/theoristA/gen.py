# generate crystals via families: j>=1 (w=j+2), t_0=0,t_1=2,t_{k+1}=j t_k - t_{k-1} + 2; crystal (x,y)=(t_i,t_{i+1}), i>=1
def crystals(MLIM):
    out=[]
    j=1
    while True:
        w=j+2
        tp,t=0,2
        i=0
        anyfound=False
        while True:
            tn=j*t-tp+2; tp,t=t,tn; i+=1   # now (tp,t)=(t_i,t_{i+1})
            if t<=tp: break  # j=1 periodic
            x,y=tp,t
            m=w*y*(y-1)
            if m>MLIM: break
            a=x+y-1; b=y-1+y*(y-2)//x
            out.append(dict(w=w,i=i,x=x,y=y,u=y-1,a=a,b=b,m=m,n=m-1))
            anyfound=True
        if not anyfound and j>2: break
        j+=1
    return out
if __name__=="__main__":
    import sys
    L=int(float(sys.argv[1]))
    cs=crystals(L)
    print(len(cs))
    from collections import Counter
    print(Counter(c['i'] for c in cs))
    for c in cs:
        a,b=c['a'],c['b']
        assert (a+b)**2 % ((a+1)*(b+1))==0 and a*b==c['n']
    ms=[c['m'] for c in cs]; print("distinct m:",len(set(ms))==len(ms))

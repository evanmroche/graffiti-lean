# For family-index pairs (i,I), test whether {m(w,i) mod M : w} and {m(W,I) mod M : W} are disjoint, for M up to some bound.
def tseq(j,K):
    t=[0,2]
    for k in range(K): t.append(j*t[-1]-t[-2]+2)
    return t
def mval(w,i):
    t=tseq(w-2,i+1); y=t[i+1]; return w*y*(y-1)
def vals(i,M):
    # m(w,i) mod M is periodic in w with period M (polynomial in w)
    return set(mval(w,i)%M for w in range(M))
if __name__=="__main__":
  import sys
  Ms=list(range(2,int(sys.argv[1])))
  for i in range(1,5):
      for I in range(i+1,6):
          found=[]
          for M in Ms:
              if not (vals(i,M)&vals(I,M)): found.append(M)
              if len(found)>=3: break
          print("pair",(i,I),"obstructing moduli:",found)

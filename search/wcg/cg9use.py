from models import *
import random
from collections import Counter
random.seed(3)
mats=[l.strip() for l in open('cg9_mats.txt')]
def groupoid(s):
    n=9; A=[[int(s[i*9+j]) for j in range(9)] for i in range(9)]
    M=[[None]*9 for _ in range(9)]
    for x in range(9):
        for y in range(9):
            zs=[z for z in range(9) if A[x][z] and A[z][y]]
            assert len(zs)==1; M[x][y]=zs[0]
    return M
def natural(M):
    O=[set(row) for row in M]
    return all(O[x]==O[x1] or not (O[x]&O[x1]) for x in range(9) for x1 in range(9))
inv=Counter()
pick={}
for s in mats:
    M=groupoid(s)
    key=(natural(M), sum(M[x][x]==x for x in range(9)))
    inv[key]+=1
    if key not in pick: pick[key]=M
print(inv)
import json
json.dump({str(k):v for k,v in pick.items()}, open('cg9_pick.json','w'))

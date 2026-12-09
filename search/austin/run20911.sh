#!/bin/bash
# all cycle types of L on N-1 points
N=$1
python3 -c "
def parts(n,m=None):
    m=m or n
    if n==0: yield []; return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield [k]+p
for p in parts($N-1): print('.'.join(map(str,p)))
" | while read ct; do
  r=$(DERIVED=1 CT=$ct timeout 1800 /lake/lean-conjecture/venv/bin/python fms.py 20911 $N 2>&1 | grep -E "SAT|UNSAT|verified" | head -2 | tr '\n' ' ')
  echo "N=$N L=$ct : ${r:-TIMEOUT}"
done

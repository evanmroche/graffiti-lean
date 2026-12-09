#!/bin/bash
# ansatz: L = e* is an automorphism; cycle types of L with all parts >= 5
for N in $(seq $1 $2); do
  start=$(date +%s)
  python3 -c "
def parts(n,m=None):
    m=m or n
    if n==0: yield []; return
    for k in range(min(n,m),4,-1):
        for p in parts(n-k,k): yield [k]+p
for p in parts($N-1): print('.'.join(map(str,p)))
" | while read ct; do
    r=$(LAUT=1 DERIVED=1 CT=$ct timeout 1200 /lake/lean-conjecture/venv/bin/python fms_laut.py 20911 $N 2>&1 | grep -E "SAT|UNSAT|verified" | head -2 | tr '\n' ' ')
    echo "N=$N L=$ct : ${r:-TIMEOUT}"
  done > laut_N$N.txt
  echo "N=$N types=$(wc -l < laut_N$N.txt) SAT=$(grep -c ' SAT ' laut_N$N.txt) TIMEOUT=$(grep -c TIMEOUT laut_N$N.txt) time=$(( $(date +%s)-start ))s"
done

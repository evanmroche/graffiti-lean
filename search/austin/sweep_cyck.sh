#!/bin/bash
# automorphism with K equal cycles on Q\{e}
K=$1
for N in $(seq $2 $3); do
  [ $(( (N-1) % K )) -ne 0 ] && continue
  r=$(CYCK=$K DERIVED=1 timeout 3600 /lake/lean-conjecture/venv/bin/python fms.py 20911 $N 2>&1 | grep -E "SAT|UNSAT|verified" | head -2 | tr '\n' ' ')
  echo "K=$K N=$N : ${r:-TIMEOUT}"
done

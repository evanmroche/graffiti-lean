#!/bin/bash
# Order 24, k=3: every K-table of every tiling-allowed (|K|,|H|).
N=24
for f in "$@"; do
  b=${f%.txt}; nk=$(echo $b | cut -d_ -f2); nh=$(echo $b | cut -d_ -f3)
  while read t; do
    [ -z "$t" ] && continue
    r=$( (ulimit -v 2500000; NK=$nk NH=$nh KTAB=$t SOLVER=cadical195 timeout 1800 /lake/lean-conjecture/venv/bin/python gen_deg8.py $N 3 2>&1 | grep -E "^(SAT|UNSAT|verified)|rror" | tr '\n' ' ') )
    echo "N=$N k=3 |K|=$nk |H|=$nh tab=$t : ${r:-TIMEOUT/ERR}"
  done < $f
done

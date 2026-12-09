#!/bin/bash
# k=2 bad configurations at even orders N, with the O(N^4) encoding.
for N in "$@"; do
  for spec in "2 0,1,2,3" $(sed "s/^/3_/" kt_3_4.txt); do
    if [[ $spec == 3_* ]]; then nk=3; t=${spec#3_}; else nk=2; t=0,1,2,3; fi
    [[ $spec == "2" ]] && continue
    r=$( (ulimit -v 4500000; NK=$nk NH=4 KTAB=$t SOLVER=cadical195 timeout 3000 /lake/lean-conjecture/venv/bin/python gen_deg8.py $N 2 2>&1 | grep -E "^(N |SAT|UNSAT|verified)|rror" | tr '\n' ' ') )
    echo "N=$N |K|=$nk tab=$t : ${r:-TIMEOUT/ERR}"
  done
done

#!/bin/bash
# For each auxiliary law L, run completion on {E23357, L}; record convergent systems (passive 0, discarded 0).
KB=/lake/lean-conjecture/work/austin/eq/kb3d
i=0
while IFS= read -r L; do
  i=$((i+1))
  f=tmp_$i.kb
  printf 'axiom X = ((Y*X)*Y)*(X*(Y*Z))\naxiom %s\nprec a b\ngoal a = b\n' "$L" > $f
  out=$( (ulimit -v 1500000; DUMP=1 timeout 20 $KB $f 60 200000 2>/dev/null) )
  head=$(echo "$out" | head -1)
  echo "$i | $L | ${head:-TIMEOUT}"
  if echo "$head" | grep -q "passive 0, discarded 0"; then echo "$out" > conv_$i.out; fi
  rm -f $f
done < $1

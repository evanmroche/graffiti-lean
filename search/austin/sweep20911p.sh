#!/bin/bash
for N in $(seq $1 $2); do
  start=$(date +%s)
  out=$(./run20911p.sh $N)
  nsat=$(echo "$out" | grep -c " SAT ")
  nto=$(echo "$out" | grep -c TIMEOUT)
  ntot=$(echo "$out" | wc -l)
  echo "N=$N types=$ntot SAT=$nsat TIMEOUT=$nto time=$(( $(date +%s)-start ))s"
  echo "$out" | grep -E " SAT |TIMEOUT" | head -3
  echo "$out" >> sweep20911p.detail
  [ $nsat -gt 0 ] && echo "$out" | grep " SAT " > model20911_N$N.txt
done

#!/bin/bash
for N in $(seq 11 24); do
  start=$(date +%s)
  out=$(./run20911.sh $N)
  nsat=$(echo "$out" | grep -c " SAT ")
  nto=$(echo "$out" | grep -c TIMEOUT)
  ntot=$(echo "$out" | wc -l)
  echo "N=$N types=$ntot SAT=$nsat TIMEOUT=$nto time=$(( $(date +%s)-start ))s"
  echo "$out" | grep -E " SAT |TIMEOUT" | head -3
  [ $nsat -gt 0 ] && echo "$out" | grep " SAT " > model20911_N$N.txt
done

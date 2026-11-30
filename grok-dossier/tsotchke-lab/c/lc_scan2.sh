# usage: lc_scan2.sh start end step
for N in $(seq $1 $3 $2); do
  r=$(awk -v n=$N '{print $(n+1)}' r3_table.txt); t=$((r-2))
  s=$(date +%s); R3FILE=r3_table.txt timeout 3000 ./apfree_count 100 $N $t | grep '^N=' | tr '\n' ' '; echo " secs=$(( $(date +%s) - s ))"
done

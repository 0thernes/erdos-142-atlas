for N in $(seq 61 100); do
  r=$(awk -v n=$N '{print $(n+1)}' r3_table.txt); t=$((r-3))
  s=$(date +%s.%N); R3FILE=r3_table.txt timeout 900 ./apfree_count 100 $N $t | grep '^N=' | tr '\n' ' '; echo " secs=$(echo "$(date +%s.%N) - $s" | bc)"
done

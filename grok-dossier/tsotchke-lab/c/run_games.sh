for n in $(seq 1 16); do ./apgame ae 3 $n 0; ./apgame ae 3 $n 1; done
for n in $(seq 12 18); do ./apgame mb 4 $n 0; timeout 1800 ./apgame mb 4 $n 1; done
for n in 19 20 21; do timeout 1800 ./apgame mb 5 $n 0; timeout 1800 ./apgame mb 5 $n 1; done

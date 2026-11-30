# usage: check_grok_cert.sh N   (run from exp/eshkol)
set -e
C=/workspace/tsotchke/exp/sa_round2_cert_grok_N$1.json
E=/workspace/tsotchke/eshkol-bin/eshkol-v1.3.6-evolve-linux-x64-lite
python3 cert2sexp.py $C G$1.sexp
SA2_CERT=$PWD/G$1.sexp $E/bin/eshkol-run -r $PWD/verify_sa2.esk 2>&1 | grep '^(N ' > G$1.eshkol.txt
cat G$1.eshkol.txt
python3 fill_header.py $C G$1.eshkol.txt
python3 /workspace/erdos142/atlas-r12/neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half $C

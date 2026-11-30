#!/usr/bin/env bash
# Expected outcomes for run_all.sh output (stdin). Fails if any file deviates.
fail=0
while read -r _ f rc errs sw sa; do
  case "$f" in
    opus-dossier/lean/TamperMustFail.lean) [[ $rc != rc=0 ]] || { echo "UNEXPECTED: tamper test compiled"; fail=1; } ;;
    *) [[ $rc == rc=0 ]] || { echo "UNEXPECTED: $f $rc $errs"; fail=1; } ;;
  esac
done < <(grep '^RESULT')
exit $fail

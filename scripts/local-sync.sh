#!/usr/bin/env bash
# Sync the local Erdos #142 atlas checkout with GitHub and run the same checks
# the required Grok workflows run. Companion to scripts/local-sync.ps1.
#
# Usage:
#   scripts/local-sync.sh [--repo-path PATH] [--lean] [--certs] [--release vX.Y.Z]
#                         [--dry-run] [--git-timeout SECONDS]
#
# Default --repo-path is the repository that contains this script. The Windows
# PowerShell companion defaults to:
#   Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142
#
# Behaviour (idempotent; no secrets or email addresses; never rebase or force-push):
#   1. Preflight: git, gh auth status, python, just, optional elan/lake, free RAM.
#   2. Auto-stash local changes (including untracked, not ignored).
#   3. git fetch; git pull --ff-only origin main (stop with guidance if diverged);
#      git push origin main when this checkout is ahead.
#   4. just ci-local, or the same Python checks if just is missing.
#   5. Print gh run list for main, the latest release, and the repo About.
#   6. Restore the stash.
# Optional --lean runs just lean-mathlib and, when at least 14 GiB of RAM is free,
# compiles GrokMaxCardEnumTable (about 12 GiB RSS; not in default CI).
# Optional --certs runs just certs. Optional --release vX.Y.Z creates a GitHub
# release for an already-pushed tag (five paper PDFs + SHA256SUMS) only when
# every required local check passed. It will not create or move a tag.
#
# Every git invocation is run with -c core.fsmonitor=false -c core.preloadIndex=true
# -c gc.auto=0 and is killed if it exceeds --git-timeout (default 180s), which
# guards against previously observed hangs on the Z: checkout. Logs go to
# .tmp/local-sync/. --dry-run plans the same steps without changing the tree,
# writing to remotes, or creating a release.
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_PATH="$(cd "$SCRIPT_DIR/.." && pwd)"
LEAN=0
CERTS=0
RELEASE=""
DRY_RUN=0
GIT_TIMEOUT=180
MIN_TABLE_KIB=$((14 * 1024 * 1024))

PAPER_PDFS='
papers/suite/E142-P1-Main-White-Paper.pdf
papers/suite/E142-P2-Methods-Verification-Audit.pdf
papers/suite/E142-P3-Navigator.pdf
papers/suite/E142-P4-Atlas.pdf
papers/suite/E142-P5-Open-Problems-Risk-Register.pdf
'

FAILED=0
CHECKS_PASSED=0
STASH_REF=""
LOG_PATH=""
LOG_DIR=""
PY=""
HAS_JUST=0
HAS_ELAN=0
HAS_LAKE=0

# name|status|detail  (pipe-separated, one per line)
RESULTS=""

usage() {
  awk 'NR==1 && /^#!/ { next } /^#/ { sub(/^# ?/, ""); print; next } { exit }' "$0"
}

die() {
  printf '%s\n' "$*" >&2
  exit 2
}

pacific_stamp() {
  TZ=America/Los_Angeles date '+%Y-%m-%d %H:%M:%S US Pacific'
}

# Color only when stdout is a terminal and NO_COLOR is unset.
if [ -t 1 ] && [ -z "${NO_COLOR:-}" ]; then
  C_RED="$(printf '\033[31m')"
  C_GRN="$(printf '\033[32m')"
  C_YEL="$(printf '\033[33m')"
  C_CYN="$(printf '\033[36m')"
  C_RST="$(printf '\033[0m')"
else
  C_RED=""; C_GRN=""; C_YEL=""; C_CYN=""; C_RST=""
fi

color_for() {
  case "$1" in
    PASS) printf '%s' "$C_GRN" ;;
    FAIL) printf '%s' "$C_RED" ;;
    WARN) printf '%s' "$C_YEL" ;;
    SKIP) printf '%s' "$C_CYN" ;;
    *) printf '' ;;
  esac
}

write_log() {
  local line
  line="[$(pacific_stamp)] $*"
  if [ -n "$LOG_PATH" ]; then
    printf '%s\n' "$line" >> "$LOG_PATH"
  fi
  # stderr so command substitutions (git, gh) only capture tool output
  printf '%s\n' "$line" >&2
}

add_step() {
  local name="$1" status="$2" detail="$3" col
  RESULTS="${RESULTS}${name}|${status}|${detail}"$'\n'
  if [ "$status" = FAIL ]; then
    FAILED=1
  fi
  col="$(color_for "$status")"
  write_log "${col}${status}${C_RST}: ${name} - ${detail}"
}

redact() {
  sed -E -e 's/ghp_[A-Za-z0-9]+|gho_[A-Za-z0-9]+|github_pat_[A-Za-z0-9_]+/[redacted]/g' \
         -e 's/Token: .*/Token: [redacted]/'
}

free_ram_kib() {
  if [ -r /proc/meminfo ]; then
    awk '/^MemAvailable:/ { print $2; found=1 } END { if (!found) exit 1 }' /proc/meminfo && return 0
  fi
  if command -v sysctl >/dev/null 2>&1; then
    # macOS: pages * page size / 1024
    local pages psize
    pages="$(sysctl -n vm.page_free_count 2>/dev/null || true)"
    psize="$(sysctl -n hw.pagesize 2>/dev/null || true)"
    if [ -n "$pages" ] && [ -n "$psize" ]; then
      awk -v p="$pages" -v s="$psize" 'BEGIN { printf "%d\n", (p * s) / 1024 }'
      return 0
    fi
  fi
  printf '%s\n' '-1'
}

format_kib() {
  local kib="$1"
  if [ "$kib" -lt 0 ] 2>/dev/null; then
    printf '%s\n' 'unknown'
    return
  fi
  awk -v k="$kib" 'BEGIN { printf "%.1f GiB\n", k / 1024 / 1024 }'
}

run_git() {
  local timeout_sec="$GIT_TIMEOUT"
  if [ "${1:-}" = --timeout ]; then
    timeout_sec="$2"
    shift 2
  fi
  write_log "git $*"
  # Prefer GNU timeout; fall back to a background + kill guard; then unguarded git.
  set +e
  if command -v timeout >/dev/null 2>&1; then
    timeout --signal=KILL "${timeout_sec}" \
      git -c core.fsmonitor=false -c core.preloadIndex=true -c gc.auto=0 "$@"
  else
    git -c core.fsmonitor=false -c core.preloadIndex=true -c gc.auto=0 "$@" &
    local pid=$!
    local i=0
    while kill -0 "$pid" 2>/dev/null; do
      if [ "$i" -ge "$timeout_sec" ]; then
        kill -KILL "$pid" 2>/dev/null || true
        wait "$pid" 2>/dev/null || true
        set -e
        printf '%s\n' "git timed out after ${timeout_sec}s (Z: hang guard): git $*" >&2
        return 124
      fi
      sleep 1
      i=$((i + 1))
    done
    wait "$pid"
  fi
  local rc=$?
  set -e
  return "$rc"
}


show_summary() {
  local name status detail name_w=18 IFS
  printf '\n==== local-sync summary (%s) ====\n' "$(pacific_stamp)"
  while IFS='|' read -r name status detail; do
    [ -z "${name:-}" ] && continue
    if [ "${#name}" -gt "$name_w" ]; then
      name_w=${#name}
    fi
  done <<EOF
$RESULTS
EOF
  printf '%-*s  %-6s  %s\n' "$name_w" 'Step' 'Status' 'Detail'
  printf '%s\n' '------------------------------------------------------------'
  while IFS='|' read -r name status detail; do
    [ -z "${name:-}" ] && continue
    printf '%s%-*s  %-6s  %s%s\n' "$(color_for "$status")" "$name_w" "$name" "$status" "$detail" "$C_RST"
    if [ -n "$LOG_PATH" ]; then
      printf '%-*s  %-6s  %s\n' "$name_w" "$name" "$status" "$detail" >> "$LOG_PATH"
    fi
  done <<EOF
$RESULTS
EOF
  if [ -n "$LOG_PATH" ]; then
    printf 'Log: %s\n' "$LOG_PATH"
  fi
}

restore_stash() {
  if [ -z "$STASH_REF" ]; then
    return 0
  fi
  write_log "Restoring stash $STASH_REF"
  set +e
  run_git stash pop --index >/dev/null 2>&1
  local rc=$?
  if [ "$rc" -ne 0 ]; then
    run_git stash pop >/dev/null 2>&1
    rc=$?
  fi
  set -e
  if [ "$rc" -ne 0 ]; then
    add_step 'Stash restore' FAIL "conflict or error restoring ${STASH_REF}. Keep the stash; inspect with git stash show -p and git status. Do not drop it until the files are back."
    return 0
  fi
  add_step 'Stash restore' PASS "restored ${STASH_REF}"
  STASH_REF=""
}

normalize_release() {
  local v="$1"
  case "$v" in
    v[0-9]*.[0-9]*.[0-9]*) printf '%s\n' "$v" ;;
    [0-9]*.[0-9]*.[0-9]*) printf 'v%s\n' "$v" ;;
    *) die "--release must look like v0.8.0 or 0.8.0, not $v" ;;
  esac
}

resolve_python() {
  if command -v python >/dev/null 2>&1; then
    command -v python
  elif command -v python3 >/dev/null 2>&1; then
    command -v python3
  elif command -v py >/dev/null 2>&1; then
    printf '%s\n' 'py -3'
  else
    printf '\n'
  fi
}

run_logged() {
  write_log "$*"
  if [ "$DRY_RUN" -eq 1 ]; then
    return 0
  fi
  set +e
  "$@" 2>&1 | tee -a "$LOG_PATH"
  local rc=${PIPESTATUS[0]}
  set -e
  return "$rc"
}

python_checks() {
  local kind="$1"
  if [ -z "$PY" ]; then
    return 1
  fi
  # shellcheck disable=SC2086
  case "$kind" in
    check)
      run_logged $PY -B papers/suite/tools/lint_text.py --repo --quiet || return $?
      run_logged $PY -B papers/suite/tools/check_numbers.py || return $?
      run_logged $PY -B papers/suite/tools/check_constants.py || return $?
      run_logged $PY -B papers/suite/tools/check_cyclic_scope.py || return $?
      run_logged $PY -B grok-dossier/tools/no_sorry_gate.py || return $?
      run_logged $PY -B grok-dossier/lean-coverage/lean_coverage.py || return $?
      run_logged $PY -B scripts/novelty_gate.py || return $?
      run_logged $PY -B scripts/check_front_door.py || return $?
      run_logged $PY -B scripts/repo_map.py --check || return $?
      run_logged $PY -B scripts/lean_index.py || return $?
      run_logged git -c core.fsmonitor=false -c core.preloadIndex=true diff --exit-code -- docs/LEAN_INDEX.md docs/LEAN_FENCE.tsv || return $?
      ;;
    test)
      run_logged $PY -m unittest discover -s lab/tests -v || return $?
      ;;
    certs)
      run_logged $PY -B grok-dossier/certs/inventory.py --check || return $?
      run_logged $PY -B grok-dossier/certs/verify_sa_certs.py || return $?
      ;;
    *)
      return 2
      ;;
  esac
}

run_gh() {
  write_log "gh $*"
  set +e
  local out
  out="$(gh "$@" 2>&1)"
  local rc=$?
  set -e
  printf '%s\n' "$out" | redact
  return "$rc"
}

while [ $# -gt 0 ]; do
  case "$1" in
    --repo-path)
      [ $# -ge 2 ] || die 'missing value for --repo-path'
      REPO_PATH="$2"
      shift 2
      ;;
    --lean) LEAN=1; shift ;;
    --certs) CERTS=1; shift ;;
    --release)
      [ $# -ge 2 ] || die 'missing value for --release'
      RELEASE="$(normalize_release "$2")"
      shift 2
      ;;
    --dry-run) DRY_RUN=1; shift ;;
    --git-timeout)
      [ $# -ge 2 ] || die 'missing value for --git-timeout'
      GIT_TIMEOUT="$2"
      shift 2
      ;;
    -h|--help) usage; exit 0 ;;
    *) die "unknown argument: $1 (see --help)" ;;
  esac
done

if ! [ "$GIT_TIMEOUT" -ge 15 ] 2>/dev/null; then
  die '--git-timeout must be an integer of at least 15'
fi

export GIT_OPTIONAL_LOCKS=0
export GIT_PAGER=cat
export PAGER=cat
export GH_PAGER=cat
export LC_ALL=C

if [ ! -d "$REPO_PATH" ]; then
  die "RepoPath does not exist: $REPO_PATH
Pass --repo-path to the local clone of 0thernes/erdos-142-atlas."
fi
# Resolve after the existence check so bracketed Windows paths stay literal.
REPO_PATH="$(cd "$REPO_PATH" && pwd)"
if [ ! -d "$REPO_PATH/.git" ] && [ ! -f "$REPO_PATH/.git" ]; then
  die "Not a git checkout: $REPO_PATH"
fi

LOG_DIR="$REPO_PATH/.tmp/local-sync"
mkdir -p "$LOG_DIR"
log_stamp="$(pacific_stamp | tr ': ' '--' | sed 's/US-Pacific/PT/')"
LOG_PATH="$LOG_DIR/local-sync-${log_stamp}.log"
cd "$REPO_PATH"
write_log "local-sync start; repo=$REPO_PATH dryRun=$DRY_RUN lean=$LEAN certs=$CERTS release=${RELEASE:-}"

# ---------- preflight ----------
pre=""
if command -v git >/dev/null 2>&1; then
  ver="$(run_git --timeout 30 --version | tr -d '\r')"
  pre="${ver}"
else
  add_step Preflight FAIL 'git is not on PATH'
  show_summary
  exit 2
fi
if command -v gh >/dev/null 2>&1; then
  set +e
  auth="$(gh auth status 2>&1 | redact)"
  auth_rc=$?
  set -e
  write_log "$auth"
  if [ "$auth_rc" -eq 0 ]; then
    pre="${pre}; gh auth ok"
  else
    add_step Preflight FAIL 'gh is not logged in (gh auth status failed). Log in with the GitHub CLI on this machine and retry.'
    show_summary
    exit 2
  fi
else
  add_step Preflight FAIL 'gh is not on PATH'
  show_summary
  exit 2
fi

PY="$(resolve_python)"
if [ -n "$PY" ]; then
  pre="${pre}; python=${PY}"
elif [ "$DRY_RUN" -eq 1 ]; then
  pre="${pre}; python missing (ok for --dry-run)"
else
  add_step Preflight FAIL 'Python is not on PATH (python, python3, or py -3). Needed for the local CI checks.'
  show_summary
  exit 2
fi

if command -v just >/dev/null 2>&1; then
  HAS_JUST=1
  pre="${pre}; just ok"
else
  pre="${pre}; just missing (will use Python checks)"
fi
if command -v elan >/dev/null 2>&1; then
  HAS_ELAN=1
  pre="${pre}; elan ok"
else
  pre="${pre}; elan missing (optional)"
fi
if command -v lake >/dev/null 2>&1; then
  HAS_LAKE=1
  pre="${pre}; lake ok"
else
  pre="${pre}; lake missing (optional)"
fi
if [ "$LEAN" -eq 1 ] && [ "$HAS_LAKE" -eq 0 ] && [ "$HAS_JUST" -eq 0 ] && [ "$HAS_ELAN" -eq 0 ]; then
  add_step Preflight WARN '--lean was requested but elan/lake/just were not found'
fi

free_kib="$(free_ram_kib || true)"
[ -n "$free_kib" ] || free_kib=-1
pre="${pre}; free RAM $(format_kib "$free_kib")"
add_step Preflight PASS "$pre"

# ---------- git sync ----------
branch="$(run_git --timeout 60 rev-parse --abbrev-ref HEAD | tr -d '\r')"
if [ "$branch" != main ]; then
  add_step Branch FAIL "checked out ${branch}, not main. This script only syncs main.  git checkout main  and retry."
  show_summary
  exit 1
fi

set +e
dirty="$(run_git --timeout 90 status --porcelain)"
dirty_rc=$?
set -e
if [ "$dirty_rc" -ne 0 ]; then
  add_step Git FAIL 'git status failed'
  show_summary
  exit 1
fi

if [ "$DRY_RUN" -eq 1 ]; then
  if [ -n "$dirty" ]; then
    dirty_n="$(printf '%s\n' "$dirty" | grep -c . || true)"
    add_step Stash SKIP "--dry-run: would stash ${dirty_n} dirty path(s)"
  else
    add_step Stash SKIP '--dry-run: working tree is clean'
  fi
  add_step Fetch SKIP '--dry-run: would git fetch origin'
  add_step Pull SKIP '--dry-run: would git pull --ff-only origin main (stop if diverged)'
  add_step Push SKIP '--dry-run: would git push origin main if this checkout is ahead'
else
  if [ -n "$dirty" ]; then
    msg="local-sync auto-stash $(pacific_stamp)"
    run_git --timeout 120 stash push -u -m "$msg" >/dev/null
    STASH_REF="$(run_git --timeout 30 stash list --format='%gd' -n 1 | tr -d '\r')"
    [ -n "$STASH_REF" ] || STASH_REF='stash@{0}'
    add_step Stash PASS "saved as ${STASH_REF}"
  else
    add_step Stash SKIP 'working tree is clean'
  fi

  set +e
  fetch_out="$(run_git fetch origin 2>&1)"
  fetch_rc=$?
  set -e
  if [ "$fetch_rc" -ne 0 ]; then
    write_log "$fetch_out"
    add_step Fetch FAIL "git fetch failed (exit ${fetch_rc})"
    restore_stash
    show_summary
    exit 1
  fi
  add_step Fetch PASS 'fetched origin'

  head="$(run_git --timeout 30 rev-parse HEAD | tr -d '\r')"
  remote="$(run_git --timeout 30 rev-parse origin/main | tr -d '\r')"
  base="$(run_git --timeout 30 merge-base HEAD origin/main | tr -d '\r')"
  if [ "$head" = "$remote" ]; then
    add_step Pull SKIP "already up to date at ${head:0:7}"
    add_step Push SKIP 'no local commits to push'
  elif [ "$head" = "$base" ]; then
    set +e
    pull_out="$(run_git pull --ff-only origin main 2>&1)"
    pull_rc=$?
    set -e
    write_log "$pull_out"
    if [ "$pull_rc" -ne 0 ]; then
      add_step Pull FAIL "git pull --ff-only failed (exit ${pull_rc})"
      restore_stash
      show_summary
      exit 1
    fi
    new_head="$(run_git --timeout 30 rev-parse HEAD | tr -d '\r')"
    add_step Pull PASS "fast-forward ${head:0:7} -> ${new_head:0:7}"
    add_step Push SKIP 'no local commits to push'
  elif [ "$remote" = "$base" ]; then
    add_step Pull SKIP 'ahead of origin/main'
    set +e
    push_out="$(run_git push origin main 2>&1)"
    push_rc=$?
    set -e
    write_log "$push_out"
    if [ "$push_rc" -ne 0 ]; then
      add_step Push FAIL "git push origin main failed (exit ${push_rc})"
      restore_stash
      show_summary
      exit 1
    fi
    add_step Push PASS "pushed local commits; HEAD ${head:0:7}"
  else
    add_step Pull FAIL "local main and origin/main have diverged (HEAD ${head:0:7}, origin/main ${remote:0:7}, merge-base ${base:0:7}). This script never rebases and never force-pushes. Inspect with: git log --oneline --left-right HEAD...origin/main. To keep the remote and park local commits, run git format-patch origin/main --stdout > /tmp/local-main.patch and then discuss before resetting. To keep local commits, do not reset; integrate by hand. Do not use --force."
    restore_stash
    show_summary
    exit 1
  fi
fi

# ---------- local checks ----------
if [ "$DRY_RUN" -eq 1 ]; then
  if [ "$HAS_JUST" -eq 1 ]; then
    add_step Checks SKIP '--dry-run: would run just ci-local'
  else
    add_step Checks SKIP '--dry-run: would run the Python check/test suite (just is missing)'
  fi
  CHECKS_PASSED=0
else
  rc=1
  set +e
  if [ "$HAS_JUST" -eq 1 ]; then
    if [ -n "$PY" ] && [ "$PY" != python ]; then
      run_logged just "py=${PY}" ci-local
      rc=$?
    else
      run_logged just ci-local
      rc=$?
    fi
  else
    write_log 'just not found; running the Python equivalent of just ci-local (check + test; lean-core only if elan is present)'
    set +e
    python_checks check
    rc=$?
    if [ "$rc" -eq 0 ]; then
      python_checks test
      rc=$?
    fi
    if [ "$rc" -eq 0 ] && [ -f grok-dossier/lean-core/run.sh ] && [ "$HAS_ELAN" -eq 1 ]; then
      run_logged bash grok-dossier/lean-core/run.sh
      rc=$?
    fi
    set -e
  fi
  set -e
  if [ "$rc" -eq 0 ]; then
    CHECKS_PASSED=1
    if [ "$HAS_JUST" -eq 1 ]; then
      add_step Checks PASS 'just ci-local'
    else
      add_step Checks PASS 'Python check + test (just missing)'
    fi
  else
    CHECKS_PASSED=0
    add_step Checks FAIL "local CI equivalent exited ${rc}"
  fi
fi

if [ "$LEAN" -eq 1 ]; then
  if [ "$DRY_RUN" -eq 1 ]; then
    add_step Lean SKIP '--dry-run: would run just lean-mathlib and, if 14 GiB free, compile GrokMaxCardEnumTable'
  elif [ "$HAS_JUST" -eq 0 ] && [ ! -f grok-dossier/lean-ci/run_all.sh ]; then
    add_step Lean FAIL 'lean-mathlib entry point is missing'
  else
    set +e
    if [ "$HAS_JUST" -eq 1 ]; then
      if [ -n "$PY" ] && [ "$PY" != python ]; then
        run_logged just "py=${PY}" lean-mathlib
        rc=$?
      else
        run_logged just lean-mathlib
        rc=$?
      fi
    else
      run_logged bash grok-dossier/lean-ci/run_all.sh .
      rc=$?
    fi
    set -e
    if [ "$rc" -ne 0 ]; then
      add_step Lean FAIL "lean-mathlib exited ${rc}"
    else
      free2="$(free_ram_kib || true)"
      [ -n "$free2" ] || free2=-1
      table='grok-dossier/lean-ci/proofs/GrokMaxCardEnumTable.lean'
      if [ ! -f "$table" ]; then
        add_step Lean WARN 'lean-mathlib passed, but GrokMaxCardEnumTable.lean was not found'
      elif [ "$free2" -ge 0 ] 2>/dev/null && [ "$free2" -lt "$MIN_TABLE_KIB" ]; then
        add_step 'Lean table' SKIP "lean-mathlib passed; table compile skipped (need 14 GiB free, have $(format_kib "$free2")). Default CI also omits this file; peak RSS was about 12 GiB."
        add_step Lean PASS 'lean-mathlib'
      else
        mkdir -p grok-dossier/lean-ci/work
        cp -f "$table" grok-dossier/lean-ci/work/GrokMaxCardEnumTable.lean
        set +e
        (
          cd grok-dossier/lean-ci
          # shellcheck disable=SC2016  # expand LEAN_PATH inside lake's shell, not this one
          lake env sh -c 'LEAN_PATH="$LEAN_PATH:work" lean -o work/GrokMaxCardEnumTable.olean work/GrokMaxCardEnumTable.lean'
        ) 2>&1 | tee -a "$LOG_PATH"
        rc2=${PIPESTATUS[0]}
        set -e
        if [ "$rc2" -eq 0 ]; then
          add_step Lean PASS "lean-mathlib + GrokMaxCardEnumTable (free RAM $(format_kib "$free2"))"
        else
          add_step Lean FAIL "GrokMaxCardEnumTable compile exited ${rc2}"
        fi
      fi
    fi
  fi
else
  add_step Lean SKIP 'pass --lean to run lean-mathlib and the 12 GiB table theorem'
fi

if [ "$CERTS" -eq 1 ]; then
  if [ "$DRY_RUN" -eq 1 ]; then
    add_step Certs SKIP '--dry-run: would run just certs'
  elif [ "$HAS_JUST" -eq 1 ]; then
    set +e
    if [ -n "$PY" ] && [ "$PY" != python ]; then
      run_logged just "py=${PY}" certs
      rc=$?
    else
      run_logged just certs
      rc=$?
    fi
    set -e
    if [ "$rc" -eq 0 ]; then
      add_step Certs PASS 'just certs'
    else
      add_step Certs FAIL "just certs exited ${rc}"
    fi
  else
    set +e
    python_checks certs
    rc=$?
    set -e
    if [ "$rc" -eq 0 ]; then
      add_step Certs PASS 'inventory.py --check + verify_sa_certs.py'
    else
      add_step Certs FAIL "certificate checks exited ${rc}"
    fi
  fi
else
  add_step Certs SKIP 'pass --certs to run the certificate inventory'
fi

# ---------- GitHub read-only status ----------
printf '\n---- gh run list (main) ----\n'
set +e
runs="$(run_gh run list --branch main --limit 12)"
set -e
printf '%s\n' "$runs"
write_log "$runs"

printf '\n---- latest release ----\n'
set +e
rel="$(run_gh release view --json tagName,url,publishedAt,targetCommitish,name --jq '.name + " " + .tagName + " " + .url + " target=" + .targetCommitish + " published=" + .publishedAt')"
set -e
printf '%s\n' "$rel"
write_log "$rel"

printf '\n---- repository About ----\n'
set +e
about="$(run_gh repo view --json description,homepageUrl,url,repositoryTopics --jq '"url: " + .url + "\nhomepage: " + .homepageUrl + "\ndescription: " + .description + "\ntopics: " + ([.repositoryTopics[].name] | join(","))')"
set -e
printf '%s\n' "$about"
write_log "$about"
add_step 'GitHub status' PASS 'ran gh run list, latest release, and About (read-only)'

# ---------- optional release ----------
if [ -z "$RELEASE" ]; then
  add_step Release SKIP 'pass --release vX.Y.Z to publish an existing tag after checks pass'
elif [ "$DRY_RUN" -eq 1 ]; then
  add_step Release SKIP "--dry-run: would create GitHub release ${RELEASE} with the five PDFs + SHA256SUMS if checks passed and the tag already exists"
elif [ "$CHECKS_PASSED" -ne 1 ]; then
  add_step Release FAIL "refusing to create ${RELEASE}: local checks did not pass"
elif [ "$FAILED" -ne 0 ]; then
  add_step Release FAIL "refusing to create ${RELEASE}: an earlier required step failed"
else
  set +e
  existing="$(run_gh release view "$RELEASE" --json url --jq '.url')"
  set -e
  if printf '%s\n' "$existing" | grep -q 'https://'; then
    add_step Release SKIP "${RELEASE} already exists (${existing}); leaving it unchanged"
  else
    set +e
    run_git --timeout 60 ls-remote --exit-code --tags origin "refs/tags/${RELEASE}" >/dev/null
    tag_rc=$?
    set -e
    if [ "$tag_rc" -ne 0 ]; then
      add_step Release FAIL "tag ${RELEASE} is not on origin. Create and push an annotated tag first, then rerun: git tag -a ${RELEASE} <sha> ; git push origin ${RELEASE}. This script will not create or move tags."
    else
      missing=""
      for rel_path in $PAPER_PDFS; do
        [ -f "$rel_path" ] || missing="${missing} ${rel_path}"
      done
      if [ -n "$missing" ]; then
        add_step Release FAIL "missing PDF(s):${missing}"
      else
        sums="$LOG_DIR/SHA256SUMS"
        : > "$sums"
        for rel_path in $PAPER_PDFS; do
          (cd "$(dirname "$rel_path")" && sha256sum "$(basename "$rel_path")") >> "$sums"
        done
        notes="$LOG_DIR/release-notes.md"
        head_now="$(run_git --timeout 30 rev-parse HEAD | tr -d '\r')"
        {
          printf 'Release %s created by scripts/local-sync.sh.\n\n' "$RELEASE"
          printf 'HEAD at creation: %s\n' "$head_now"
          printf 'Assets: the five paper PDFs and SHA256SUMS.\n'
          printf 'This script does not move tags and does not force-push.\n'
        } > "$notes"
        title="Erdos #142 atlas ${RELEASE#v}"
        set +e
        # shellcheck disable=SC2086
        out="$(run_gh release create "$RELEASE" --title "$title" --notes-file "$notes" $PAPER_PDFS "$sums")"
        set -e
        printf '%s\n' "$out"
        write_log "$out"
        if printf '%s\n' "$out" | grep -q 'https://github.com/.*/releases/tag/'; then
          add_step Release PASS "$out"
        else
          add_step Release FAIL "gh release create did not return a release URL: ${out}"
        fi
      fi
    fi
  fi
fi

restore_stash
show_summary
if [ "$FAILED" -ne 0 ]; then
  exit 1
fi
exit 0

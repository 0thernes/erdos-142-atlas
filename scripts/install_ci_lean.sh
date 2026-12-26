#!/usr/bin/env bash
# Install the verified Linux x86-64 elan release, then the requested Lean toolchain.
set -euo pipefail
: "${GITHUB_PATH:?GitHub runner path file required}"
: "${RUNNER_TEMP:?GitHub runner temporary directory required}"
toolchain=${1:?Pass an explicit Lean toolchain}
if [[ ! "$toolchain" =~ ^leanprover/lean4:v[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
  echo "Expected a pinned leanprover/lean4 release" >&2
  exit 2
fi
work=$(mktemp -d "$RUNNER_TEMP/atlas-elan.XXXXXXXX")
(
  cd "$work"
  curl -fsSL --retry 5 --retry-all-errors --retry-max-time 150 \
    --connect-timeout 20 --max-time 120 \
    -o elan.tar.gz \
    https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
  echo '797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz' | sha256sum -c -
  tar -xzf elan.tar.gz elan-init
  ./elan-init -y --no-modify-path --default-toolchain none
)
export PATH="$HOME/.elan/bin:$PATH"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
for attempt in 1 2 3; do
  if elan toolchain install "$toolchain"; then
    elan default "$toolchain"
    lean "+$toolchain" --version
    lake "+$toolchain" --version
    exit 0
  fi
  if [[ "$attempt" != 3 ]]; then sleep "$((5 * attempt))"; fi
done
echo "Lean setup failed for $toolchain" >&2
exit 1

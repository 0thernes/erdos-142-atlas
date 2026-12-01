#!/usr/bin/env sh
# SPDX-License-Identifier: Apache-2.0
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
if command -v cygpath >/dev/null 2>&1; then
    here=$(cygpath -m "$here")
fi
if command -v python3 >/dev/null 2>&1; then
    exec python3 "$here/check_grok_cert.py" "$@"
fi
exec python "$here/check_grok_cert.py" "$@"

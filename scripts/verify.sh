#!/usr/bin/env bash
# Linux with a preinstalled toolchain and Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."
record=0
palomar=0
wait_for_results=0
for option in "$@"; do
  case "$option" in
    --record) ((record == 0)) && record=1 || exit 2 ;;
    --palomar) ((palomar == 0)) && palomar=1 || exit 2 ;;
    --await-results) ((wait_for_results == 0)) && wait_for_results=1 || exit 2 ;;
    *) echo 'usage: scripts/verify.sh [--record] [--palomar] [--await-results]' >&2; exit 2 ;;
  esac
done
if ((wait_for_results && (!record || palomar))); then
  echo 'Use --await-results only to record a standard Lean run' >&2
  exit 2
fi
export PATH="$HOME/.elan/bin:$HOME/.venv/bin:$PATH"
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export LC_ALL=C PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1
export JOBS=${VERIFY_JOBS:-26}
[[ $JOBS =~ ^[1-9][0-9]*$ ]] || { echo 'Invalid VERIFY_JOBS' >&2; exit 2; }
ulimit -v 150994944
command -v taskset >/dev/null
command -v prlimit >/dev/null
if ((palomar)); then
  # Only this mode needs sandboxed export and the temporary kernel config.
  command -v bwrap >/dev/null
  bwrap --unshare-all --ro-bind / / --dev /dev --proc /proc -- /bin/true
fi
exec lake env python3 -B scripts/check.py "$@"

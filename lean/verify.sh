#!/usr/bin/env bash
# Rebuild the Lean library and repeat the proof audits.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
workers="${AUDIT_JOBS:-4}"
[[ "$workers" =~ ^[1-9][0-9]*$ ]] || exit 2
out=.verification
mkdir -p "$out"
python3 tools/bootstrap.py
{ lean --version; lake --version; git --version; } | tee "$out/versions.log"
grep -q 'version 4.19.0,' "$out/versions.log"
lake build 2>&1 | tee "$out/build.log"
lake env lean --root=.. -o .lake/build/lib/lean/Submission.olean ../Submission.lean 2>&1 | tee "$out/submission.log"
for item in Kernel Statement Scope; do
  lake env lean "audit/$item.lean" >"$out/${item,,}.log" 2>&1 || { tail -20 "$out/${item,,}.log"; exit 1; }
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 audit/names.py "$tmp/All.lean"
python3 - "$tmp" "$workers" <<'PY'
from pathlib import Path
import sys
d, n = Path(sys.argv[1]), int(sys.argv[2])
src = (d / 'All.lean').read_text().splitlines()
for i in range(n):
    (d / f'Audit{i}.lean').write_text('\n'.join([src[0]] + src[1+i::n]) + '\n')
PY
pids=()
for ((j=0; j<workers; j++)); do
  LEAN_NUM_THREADS=1 lake env lean "$tmp/Audit$j.lean" >"$tmp/Audit$j.log" 2>&1 &
  pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
cat "$tmp"/Audit*.log > "$out/axioms.log"
if (( failed )); then grep -nE 'error:|timeout' "$out/axioms.log" || :; exit 1; fi
python3 audit/check.py "$out" | tee "$out/check.log"

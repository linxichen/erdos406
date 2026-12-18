#!/bin/sh
set -eu
cd "$(dirname "$0")"
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lake was not found. Install Lean with elan, open a new terminal and retry.' >&2
  exit 1
fi
lake build
lake env lean Audit.lean
lake build sparse
.lake/build/bin/sparse controls
echo 'PASS: default kernel proofs, conditional reductions and small executable controls.'
echo 'The two full sparse sweeps are separate. See README.md.'

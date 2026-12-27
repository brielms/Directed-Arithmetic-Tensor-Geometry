#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
TARGET="$1"
cd /home/brielms/code/datg-check
exec 9>/tmp/datg_lean.lock
flock 9
echo "[DATG Lean Check] Checking $TARGET ..."
lake env lean -DwarningAsError=true "$TARGET"
echo "[DATG Lean Check] PASS: $TARGET (0 warnings, exit 0)"

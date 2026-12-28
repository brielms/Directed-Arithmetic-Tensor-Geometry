#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
TARGET="$1"
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -n "${DATG_CHECK_DIR:-}" ]]; then
  WORK_DIR="$DATG_CHECK_DIR"
elif [[ -d "/home/brielms/code/datg-check" ]]; then
  WORK_DIR="/home/brielms/code/datg-check"
else
  WORK_DIR="$ROOT_DIR"
fi
LOCK_FILE="${DATG_LEAN_LOCK:-/tmp/datg_lean.lock}"
cd "$WORK_DIR"
exec 9>"$LOCK_FILE"
flock 9
echo "[DATG Lean Check] Checking $TARGET ..."
lake env lean -DwarningAsError=true "$TARGET"
echo "[DATG Lean Check] PASS: $TARGET (0 warnings, exit 0)"

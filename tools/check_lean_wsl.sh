#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
TARGET="$1"
ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -n "${DATG_CHECK_DIR:-}" ]]; then
  WORK_DIR="$DATG_CHECK_DIR"
elif [[ -d "$ROOT_DIR/.lake/build" ]]; then
  WORK_DIR="$ROOT_DIR"
elif [[ -d "/home/brielms/code/datg-check" ]]; then
  WORK_DIR="/home/brielms/code/datg-check"
else
  WORK_DIR="$ROOT_DIR"
fi
LOCK_FILE="${DATG_LEAN_LOCK:-/tmp/datg_lean.lock}"
echo "[DATG Lean Check] WORK_DIR=$WORK_DIR TARGET=$TARGET"
cd "$WORK_DIR"
exec 9>"$LOCK_FILE"
flock 9
lake env lean -DwarningAsError=true "$TARGET"
echo "[DATG Lean Check] PASS: $TARGET (0 warnings, exit 0)"

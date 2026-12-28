#!/usr/bin/env bash
set -euo pipefail

# Audit all Lean files under DATG/ and DATG.lean for forbidden tokens:
# sorry, admit, native_decide, custom axiom declarations, unsafe, implemented_by.

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

lean_files=()
while IFS= read -r f; do
  lean_files+=("$f")
done < <(find -L DATG DATG.lean -name '*.lean' 2>/dev/null | sort)

if [[ ${#lean_files[@]} -eq 0 ]]; then
  echo "No Lean files found."
  exit 1
fi

fail=0
for f in "${lean_files[@]}"; do
  # Strip line comments before checking forbidden proof holes/axioms
  if grep -nE '(^|[^A-Za-z0-9_])(sorry|admit|native_decide|implemented_by|unsafe)([^A-Za-z0-9_]|$)' "$f" | grep -vE '^[0-9]+:[[:space:]]*(--|/-)'; then
    echo "[FORBIDDEN TOKEN] $f"
    fail=1
  fi
  if grep -nE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]+' "$f"; then
    echo "[CUSTOM AXIOM] $f"
    fail=1
  fi
  if grep -nE '(^|[^A-Za-z0-9_])ring_nf([^A-Za-z0-9_]|$)' "$f" | grep -vE '^[0-9]+:[[:space:]]*(--|/-)'; then
    echo "[FORBIDDEN RING_NF] $f"
    fail=1
  fi
  if [[ "$f" == DATG/Core/* ]] && grep -nE '^[[:space:]]*import[[:space:]]+DATG\.Targets' "$f"; then
    echo "[CORE LAYER VIOLATION] $f imports DATG.Targets"
    fail=1
  fi
done

if [[ $fail -ne 0 ]]; then
  echo "Lean hygiene audit FAILED."
  exit 1
fi

echo "Lean hygiene audit PASSED across ${#lean_files[@]} files (0 sorry, 0 admit, 0 native_decide, 0 unsafe, 0 custom axioms, 0 ring_nf, 0 Core->Targets leaks)."

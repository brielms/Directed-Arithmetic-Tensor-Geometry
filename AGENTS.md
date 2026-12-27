# DATG Engineering & Verification Rules (`brielms/directed-arithmetic-tensor-geometry`)

## Official Name & Extensible Architecture
- Official field name: **Directed Arithmetic Tensor Geometry (DATG)**.
- Keep core theory cleanly separated under `DATG/Core/` and plug every conjecture or application domain into `DATG/Targets/<Name>/` (and `studies/targets/<name>/`, `papers/<name>/`) so new proof targets slot in without refactoring existing modules.
- Advance DATG as **one unified field**: prioritize cross-target theorems, structural reductions, and exact separations over isolated problem-specific tricks.

## Strict Anti-Zeno Policy
- **No** epsilon-chiseling (e.g., `0.2499 -> 0.2498`).
- **No** degree-by-degree or $q \in \{3,4\}$-only micro-ladders without a general all-$q$ / all-$d$ structural mechanism.
- **No** treating already-resolved problems as open (Seymour's SNC was solved Sept 2026; large-$k$ Bermond–Thomassen was solved Dec 2026).

## Lean 4.35.0 & Manual CI
- Toolchain pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`) with Mathlib locked in `lake-manifest.json`.
- **Manual CI only:** `.github/workflows/datg-ci.yml` triggers exclusively on `workflow_dispatch` — invoke at will via GitHub Actions or `gh workflow run datg-ci.yml`, never automatically on push.
- Locally, check individual files one at a time via `lake env lean path/to/File.lean`.
- Every finalized Lean module must compile with exit code `0`, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s, and `#print axioms` strictly in `[propext, Classical.choice, Quot.sound]`.
- Keep `.lake/` and generated `.olean` files out of Git.

## Exact-Arithmetic Computational Verification Standards
- Every computational study script `verify_*.py` under `studies/` must pass:
  ```bash
  python3 tools/audit_zero_float.py path/to/verify_file.py
  ```
- Requirements: Python stdlib only, AST-verified `0` float/complex literals, `0` raw `/` division operators, exit code `0`, `0` warnings (`-W error`), `0` `__pycache__` (`-B`).
- Never commit scratch logs (`raw.log`, `prompt.txt`, `run.sh`, `final_msg.md`) or unfinished partial directories.

# DATG Engineering & Verification Rules (`brielms/directed-arithmetic-tensor-geometry`)

## Official Name & Scope
- Official field name: **Directed Arithmetic Tensor Geometry (DATG)**.
- Keep DATG modular across `DATG/Core/`, `DATG/CH/`, `DATG/ES/`, `DATG/Woodall/`, `DATG/NL/`, and `DATG/Tuza/`, with `DATG/Capstone.lean` re-exporting curated, non-redundant master theorems and live closure gates.
- Advance DATG as **one unified field**: prioritize cross-pillar theorems, structural reductions, and exact separations over isolated problem-specific tricks.

## Strict Anti-Zeno Policy
- **No** epsilon-chiseling (e.g., `0.2499 -> 0.2498`).
- **No** degree-by-degree or $q \in \{3,4\}$-only micro-ladders without a general all-$q$ / all-$d$ structural mechanism.
- **No** treating already-resolved problems as open (Seymour's SNC was solved Sept 2026; large-$k$ Bermond–Thomassen was solved Dec 2026).

## Lean 4.35.0 Verification Standards
- Toolchain pinned in `lean-toolchain` (`leanprover/lean4:v4.35.0`) with Mathlib locked in `lake-manifest.json`.
- **Use GitHub Actions CI (`verify/**` branches + `main`) for full builds** rather than long local `lake build` runs.
- Locally, check individual files one at a time via `lake env lean path/to/File.lean`.
- Every finalized Lean module must compile with:
  - exit code `0`, `0` warnings
  - `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s
  - `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.
- Keep `.lake/` and generated `.olean` files out of Git.

## Exact-Arithmetic Computational Verification Standards
- Every computational study script `verify_*.py` under `studies/` must pass:
  ```bash
  python3 tools/audit_zero_float.py path/to/verify_file.py
  ```
- Requirements enforced by `tools/audit_zero_float.py`:
  - Python standard library only (zero third-party packages or floating-point solvers).
  - AST-verified **0 float literals**, **0 complex literals**, **0 raw `/` division operators** (use `fractions.Fraction(a, b)` or integer `//` cleanly).
  - Runs cleanly under `OMP_NUM_THREADS=1 python3 -u -B -W error` with exit code `0`, `0` warnings, and `0` `__pycache__` artifacts.
- Never commit scratch logs (`raw.log`, `prompt.txt`, `run.sh`, `final_msg.md`) or unfinished partial directories.

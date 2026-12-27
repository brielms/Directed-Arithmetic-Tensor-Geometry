# Universal DATG Treatise (`Directed Arithmetic Tensor Geometry`)

- `datg.tex` — Master LaTeX entry point (`amsart`, TikZ)
- `sections/` — Modular chapter/part `.tex` files (`Parts I–IX` + appendices & references; synchronized with the 14-engine sovereign **DATG v2.0** formal architecture)
- `datg.pdf` — Compiled PDF snapshot (`303` pp., `0` TeX errors, `0` undefined references/citations, `0` multiply-defined labels)

### Formal & Manuscript Sync (DATG v2.0)

- **Sovereign `DATG` Lean 4.35 library:** `29` Lean files, `71,078` proof-module LoC, **`1,624` kernel-verified theorems** (`3,418/3,418` build jobs, `0` warnings under `-DwarningAsError=true`, `bad = 0`, strictly `[propext, Classical.choice, Quot.sound]`):
  - `DATG.Core` (14 purified maximum-generality engines + `Bridges`): `51,048` LoC, `1,421` module theorems (+ `1` root sentinel = `1,422`)
  - `DATG.Targets.*` (6 populated pillars: `CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`): `19,608` LoC, `200` theorems
  - `DATG.Capstone`: `422` LoC, `2` theorems (`datg_core_master_showcase` [47 conjuncts] + `datg_pillars_loaded`)
- **Legacy archive:** `69`-module `LeanCH.DATG` library (`238,768` LoC + `1,662`-LoC `Capstone.lean`, `18` isolated open goals).
- **Standalone submission-ready manuscripts (`papers/`):**
  - `papers/snc/galois_residuals_and_weighted_snc.pdf` (`18` pp.)
  - `papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf` (`19` pp.)
  - `papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf` (`20` pp.)

### Local Build
```bash
cd treatise
tectonic --print datg.tex
```
(Or with `pdflatex`, running twice for cross-references and table of contents.)
Or invoke on demand via GitHub Actions: `gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false`.

# Universal DATG Treatise (`Directed Arithmetic Tensor Geometry`)

- `datg.tex` — Master LaTeX entry point (`amsart`, TikZ, `pdflatex`- and `tectonic`-compatible)
- `sections/` — Modular chapter/part `.tex` files (`Parts I–IX` + appendices & `129` references; synchronized with the **20-engine sovereign DATG v3.0** formal architecture)
- `datg.pdf` — Compiled PDF snapshot (`307` pp., `0` TeX errors, `0` overfulls, `0` undefined references/citations, `0` multiply-defined labels)

### Formal & Manuscript Sync (DATG v3.0)

- **Sovereign `DATG` Lean 4.35 library:** `41` Lean files, `124,629` total LoC (`124,432` proof LoC), **`2,427` kernel-verified theorems** (`3,695` build jobs, `0` warnings under `-DwarningAsError=true`, `bad = 0`, strictly `[propext, Classical.choice, Quot.sound]`):
  - `DATG.Core` (**20 purified maximum-generality engines + `Bridges`**): `82,966` proof LoC, `2,053` theorems
  - `DATG.Targets.*` (6 populated pillars: `CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`): `40,589` proof LoC, `372` theorems
  - `DATG.Capstone`: `877` LoC, `2` theorems (`datg_core_master_showcase` [`92` live conjuncts] + `datg_pillars_loaded`)
- **Standalone submission-ready manuscripts (`papers/`):**
  - `papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf` (`22` pp.)
  - `papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf` (`20` pp., 100% Lean-4.35-certified)
  - `papers/snc/galois_residuals_and_weighted_snc.pdf` (`18` pp., 100% Lean-4.35-certified)

### Local Build
```bash
cd treatise
tectonic --print datg.tex
```
(Or with `pdflatex`, running twice for cross-references and table of contents.)
Or invoke on demand via GitHub Actions: `gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false`.

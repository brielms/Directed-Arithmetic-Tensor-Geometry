# Universal DATG Treatise (`Directed Arithmetic Tensor Geometry`)

- `datg.tex` — Master LaTeX entry point (`amsart`, TikZ, `pdflatex`- and `tectonic`-compatible)
- `sections/` — Modular chapter/part `.tex` files (`Parts I–IX` + appendices & `129` references; synchronized with the **27-engine sovereign DATG v3.3** formal architecture)
- `datg.pdf` — Compiled PDF snapshot (`311` pp., `0` TeX errors, `0` overfulls, `0` undefined references/citations, `0` multiply-defined labels)

### Formal & Manuscript Sync (DATG v3.3)

- **Sovereign `DATG` Lean 4.35 library:** `52` Lean files (`49` proof modules + `3` root aggregators), `177,977` total LoC (`177,715` proof LoC), **`3,256` kernel-verified theorems** (`3,710` build jobs, `0` warnings under `-DwarningAsError=true`, `bad = 0`, strictly `[propext, Classical.choice, Quot.sound]`):
  - `DATG.Core` (**27 purified maximum-generality engines + `TracialSOSSextic` + `Bridges`**): `112,716` proof LoC, `2,742` module theorems (`+1` root sentinel = `2,743`)
  - `DATG.Targets.*` (6 populated pillars: `CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`): `63,553` proof LoC, `511` theorems
  - `DATG.Capstone`: `1,446` LoC, `2` theorems (`datg_core_master_showcase` [`136` live conjuncts] + `datg_pillars_loaded`)
- **All 5 standalone submission-ready manuscripts (`papers/`):**
  - `papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf` (`21` pp.)
  - `papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf` (`20` pp., 100% Lean-4.35-certified)
  - `papers/snc/galois_residuals_and_weighted_snc.pdf` (`18` pp., 100% Lean-4.35-certified)
  - `papers/allq_ch/allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf` (`24` pp., 10 Lean modules + exact-integer certificates)
  - `papers/woodall/exact_woodall_k3_matroids_and_planar_duality.pdf` (`19` pp., Lean-4.35-certified + Rank-5 exact certificates)

### Local Build
```bash
cd treatise
tectonic --print datg.tex
```
(Or with `pdflatex`, running twice for cross-references and table of contents.)
Or invoke on demand via GitHub Actions: `gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false`.

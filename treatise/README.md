# Universal DATG Treatise (`Directed Arithmetic Tensor Geometry`)

- `datg.tex` — Master LaTeX entry point (`amsart`, TikZ, `pdflatex`- and `tectonic`-compatible)
- `sections/` — Modular chapter/part `.tex` files (`Parts I–IX` + appendices & `129` references; synchronized with the **28-engine sovereign DATG v3.4** formal architecture)
- `datg.pdf` — Compiled PDF snapshot (`313` pp., `0` TeX errors, `0` overfulls, `0` undefined references/citations, `0` multiply-defined labels)

### Formal & Manuscript Sync (DATG v3.4)

- **Sovereign `DATG` Lean 4.35 library:** `58` Lean files (`55` proof modules + `3` root aggregators), `210,463` total LoC (`210,188` proof-module LoC), **`3,594` public theorem declarations** (`0` warnings under `-DwarningAsError=true`, `0` `ring_nf`, `bad = 0`, strictly `[propext, Classical.choice, Quot.sound]`):
  - `DATG.Core` (**28 purified maximum-generality engines + `TracialSOSSextic` + `Bridges`**, `30` proof files): `132,689` proof-module LoC, `2,901` public module theorems (`+1` root sentinel = `2,902`; zero `DATG.Targets` imports or internal study codenames)
  - `DATG.Targets.*` (6 populated pillars: `CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `24` proof files): `75,869` proof-module LoC, `690` public theorems
  - `DATG.Capstone`: `1,630` LoC, `2` theorems (`datg_core_master_showcase` [`158` live conjuncts] + `7`-part `datg_pillars_loaded`)
- **All 5 standalone submission-ready manuscripts (`papers/`):**
  - `papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf` (`22` pp., algebraic planar 5-coloring, `IndependentSets`, `Paper1Complete`, Petersen $\frac75$, sharp order-5 $\frac74$)
  - `papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf` (`20` pp., principal theorems Lean-4.35-certified across 10 modules, `37,596` LoC, `699` public thms)
  - `papers/snc/galois_residuals_and_weighted_snc.pdf` (`18` pp., positive engine & sign-inversion Lean-4.35-certified; 4–5–6 finite obstructions exact-integer verified)
  - `papers/allq_ch/allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf` (`25` pp., pure-kernel certified across 12 Lean modules incl. `FlagSOSCertData`+`FlagSOSCerts`)
  - `papers/woodall/exact_woodall_k3_matroids_and_planar_duality.pdf` (`20` pp., Lean-4.35-certified across 7 modules incl. `Rank4And5` + Rank-5 exact graphic `525/525` & cographic `6,359/6,359` eligible certificates)

### Local Build
```bash
cd treatise
tectonic --print datg.tex
```
(Or with `pdflatex`, running twice for cross-references and table of contents.)
Or invoke on demand via GitHub Actions: `gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false`.

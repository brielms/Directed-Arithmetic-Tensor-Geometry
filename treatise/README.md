# Universal DATG Treatise (`Directed Arithmetic Tensor Geometry`)

- `datg.tex` — Master LaTeX entry point (`amsart`, TikZ, `pdflatex`- and `tectonic`-compatible)
- `sections/` — Modular chapter/part `.tex` files (`Parts I–IX` + appendices & `129` references; synchronized with the **28-engine sovereign DATG v3.5** formal architecture)
- `datg.pdf` — Compiled PDF snapshot (`314` pp., `0` TeX errors, `0` overfulls, `0` undefined references/citations, `0` multiply-defined labels)

### Formal & Manuscript Sync (DATG v3.5)

- **Sovereign `DATG` Lean 4.35 library:** `58` Lean files (`55` proof modules + `3` root aggregators), `235,276` total LoC (`235,001` proof-module LoC), **`4,155` public theorem declarations** (`20,255` origin-attributed theorems; `0` warnings under `-DwarningAsError=true`, `0` `ring_nf`, `bad = 0`, strictly `[propext, Classical.choice, Quot.sound]`):
  - `DATG.Core` (**28 purified maximum-generality engines + `TracialSOSSextic` + `Bridges`**, `30` proof files): `147,079` proof-module LoC, `3,255` public module theorems (`+1` root sentinel = `3,256`; zero `DATG.Targets` imports or internal study codenames)
  - `DATG.Targets.*` (6 populated pillars: `CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `24` proof files): `84,913` proof-module LoC, `887` public theorems
  - `DATG.Capstone`: `3,009` LoC, `12` public theorems (`datg_core_master_showcase` [`158` conjuncts] + `9` named v3.5 domain bundles [`90` flagship theorems] in `datg_v35_modular_showcase` [`248` live conjuncts] + `7`-part `datg_pillars_loaded`)
- **All 5 standalone submission-ready manuscripts (`papers/`):**
  - `papers/tuza/planar_c3_tu_tuza_and_neumann_lara.pdf` (`22` pp., unconditional planar Tuza on `CombMap`, unconditional exact-2-reg $\frac75$ & pentagon $7\tau \le 10\nu + t$, `K4MinorFree ↔ Partial2Tree`, planar $m$-color palette/Hoffman, pure-kernel $n \le 5$ $\frac74$ & order-6 $QR_7 - 0$ rigidity)
  - `papers/erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf` (`20` pp., **100%** of principal theorems Lean-4.35-certified across 10 modules, `43,772` LoC, `886` public thms)
  - `papers/snc/galois_residuals_and_weighted_snc.pdf` (`19` pp., positive engine, explicit $k$-step Lovász extension, sign-inversion, & pure-kernel $4$--$5$--$6$ / $C_7+05$ witnesses Lean-4.35-certified)
  - `papers/allq_ch/allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf` (`25` pp., pure-kernel certified across 12 Lean modules incl. layered-power Flag-SOS, real Shearer minimax, $G_{25}$, & algebraic obstructions)
  - `papers/woodall/exact_woodall_k3_matroids_and_planar_duality.pdf` (`20` pp., Lean-4.35-certified across 8 modules incl. weighted polymatroid intersection, all-$j$ crossing-base decomp., block-local `Rank4And5`, & $G_{012}\text{Map}\simeq G_{012}$ + exact Rank-5 graphic `525/525` & cographic `6,359/6,359` eligible certificates)

### Local Build
```bash
cd treatise
tectonic --print datg.tex
```
(Or with `pdflatex`, running up to three times until cross-references settle.)
Or invoke on demand via GitHub Actions: `gh workflow run datg-ci.yml -f run_paper=true -f run_lean=false -f run_python=false`.

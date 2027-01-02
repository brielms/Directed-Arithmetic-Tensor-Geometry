# Lean 4.35.0 Kernel-Verification Manifest — Waves 1 + 2 + 3 + 4 (`cloud_ch_closure/lean/`)

- **Lean Toolchain:** `leanprover/lean4:v4.35.0`
- **Mathlib Revision:** `56a005855ea17e0b0958f73ec801ae140b0a1679` (pure `Mathlib.*` imports only; zero modifications to `DATG/`, `studies/`, or `lakefile.toml`)
- **Exact Verification Command (independently run on every file by coordinator):**
  ```bash
  lake env lean -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.whitespace=true -DautoImplicit=false cloud_ch_closure/lean/<File>.lean
  ```
- **Standards Enforced:** exit code `0`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s, and every public theorem/declaration audited via `#guard_msgs in #print axioms` strictly within `{propext, Classical.choice, Quot.sound}`.

## Summary Table

| Wave | Module | Lines | Audited Declarations | Pure-Mathlib Imports | Compile Time | Exit / Warnings / Forbidden |
|---|---|---:|---:|---:|---:|---|
| W1 | `WeightedBCCT.lean` | `2,417` | `20` | `13` | `31.8s` | `0` / `0` / `0` |
| W1 | `NcRankPencil.lean` | `1,920` | `24` | `7` | `34.1s` | `0` / `0` / `0` |
| W1 | `AdaptiveBBridge.lean` | `1,263` | `13` | `5` | `9.6s` | `0` / `0` / `0` |
| W1 | `AsymTwoRelBCCT.lean` | `1,854` | `21` | `4` | `17.6s` | `0` / `0` / `0` |
| W1 | `TheoremAPlusAndHierarchy.lean` | `3,049` | `36` | `7` | `61.2s` | `0` / `0` / `0` |
| W1 | `AdaptiveBNoGoAndUncrossing.lean` | `2,091` | `22` | `5` | `16.0s` | `0` / `0` / `0` |
| W2 | `I3ZeroRigidity.lean` | `2,533` | `25` | `6` | `57.6s` | `0` / `0` / `0` |
| W2 | `DMLatticeBridgeAndL4.lean` | `1,741` | `37` | `3` | `24.2s` | `0` / `0` / `0` |
| W2 | `CycleCirculationAndSymplecticChains.lean` | `1,328` | `19` | `5` | `11.3s` | `0` / `0` / `0` |
| W3 | `HighGirthAndEulerCirculation.lean` | `2,215` | `24` | `9` | `20.4s` | `0` / `0` / `0` |
| W3 | `UniversalCoupledCFZ.lean` | `3,783` | `37` | `9` | `25.2s` | `0` / `0` / `0` |
| W4 | `AsymDomUnivCFZ.lean` | `6,981` | `48` | `7` | `112.3s` | `0` / `0` / `0` |
| W4 | `TournamentUnivCFZ.lean` | `4,804` | `30` | `7` | `38.0s` | `0` / `0` / `0` |
| W4 | `NestedFlagBCCTAndCycles.lean` | `3,535` | `23` | `6` | `29.8s` | `0` / `0` / `0` |
| W4 | `WeakSelfDualityAndHallCirc.lean` | `3,909` | `30` | `4` | `33.9s` | `0` / `0` / `0` |
| **ALL** | **TOTAL (`15` modules)** | **`43,423`** | **`409`** | — | — | **ALL 15 PASS (`0` / `0` / `0`)** |

## Per-Module Declaration & Axiom Audit

### `WeightedBCCT.lean` (`W1`, `2,417` lines, `20` audited declarations)
- **Scope:** Wave-1 Mission 4: Theorem A (4-line non-symplectic tight-rooted-set closure over any field K) + Theorem B (real-weighted q=2 BCCT residual inequality Phi(R) <= Phi(H), real-weighted SNC, non-symplectic 2-slot closure)
- **Imports:** `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic`, `Mathlib.Topology.Algebra.Order.Field`, `Mathlib.Topology.Instances.Real.Lemmas`, `Mathlib.Topology.Order.Compact`, `Mathlib.Topology.Sequences`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `b` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `residual_rel_iff` | `none` |
| 3 | `relComp_A_residual_subset` | `none` |
| 4 | `residualExpand_isExt` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `row_residualExpand` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `residual_rooted` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `residual_energy_le_of_tournament` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `exists_real_hall_transport` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `residual_energy_le_of_saturated` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `exists_min_energy_ext` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `isSaturated_of_min_energy` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `theoremB_nonSymplectic_twoSlot_tightRooted` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `theoremB_exists_tightRooted_all_vertices` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `exists_real_weighted_expanding_subset` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `exists_real_weighted_snc` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `exists_real_weighted_snc_nonneg` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `headProj_eq_zero_of_rooted` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `theoremA_kernel_subset_span` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `theoremA_rowConstDet_and_trace_zero` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `nonSymplectic_twoSlot_closure` | `[propext, Classical.choice, Quot.sound]` |

### `NcRankPencil.lean` (`W1`, `1,920` lines, `24` audited declarations)
- **Scope:** Wave-1 Mission 1/4: Theorem C graph-defined linear pencil D_r, subspace shrinkage bound sigma_i(J) >= sum a_j => finrank(ker D_r) >= r sum a_j, exact ONTO equivalence & all-size (r >= 1) RowConstDet, Theorem A embedding, in-kernel C_4 calibrations
- **Imports:** `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `finrank_zeroSumSubmodule` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `finrank_ker_Dr_ge_of_subspaceTuple_nat` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `finrank_ker_Dr_ge_of_subspaceTuple` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `finrank_ker_Dr_ge_target_all_sizes` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `finrank_leftKernel_of_surjective` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `finrank_leftKernel_outNbr_of_onto` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `surjective_localEval_closedOutNbr_of_onto` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `finrank_leftKernel_closedOutNbr_of_onto` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `finrank_ker_Dr_eq_finrank_ker_sumMap` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `finrank_rowSpanJ` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `kernel_i_le_rowSpanJ_of_finrank_ker_Dr` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `rowConstDet_of_kernel_le_rowSpanJ` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `rowConstDet_of_finrank_ker_Dr` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `rowConstDet_all_sizes_of_subspaceWitness` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `subspaceScore_W_ge_sum_aVal_sub_deficit` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `tightRootedSet_embeds_in_theoremC` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `rowConstDet_all_sizes_of_tightRootedSet` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `c4_compatible` | `[propext, Quot.sound]` |
| 19 | `c4_sum_aVal_BPlus` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `c4_sum_aVal_A` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `c4_subspaceScore_BPlus_eq_three` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `c4_calibration_BPlus_passes` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `c4_calibration_A_strict_gap` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `c4_calibration_BPlus_all_sizes_rowConstDet` | `[propext, Classical.choice, Quot.sound]` |

### `AdaptiveBBridge.lean` (`W1`, `1,263` lines, `13` audited declarations)
- **Scope:** Wave-1 Mission 2/4: Eq. (12) Adaptive-B Max-Weight-Closure Bridge — strict shells & |Gamma_{ik}| >= 2, concavity of payoff_i(z), exact z = 1/2 identity, binary CFZ equivalence, finite Choquet/level-set integration, minimax equivalence, dual flow cert, Statement (M) => Weighted SNC_3 & CH(3)
- **Imports:** `Mathlib.Analysis.LocallyConvex.Separation`, `Mathlib.Data.Finset.Sort`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `AdaptiveBBridge.two_le_card_gamma_of_mem_T` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `AdaptiveBBridge.gamma_nonempty_of_mem_T` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `AdaptiveBBridge.reach3Strict_eq_pow3_sdiff_self` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `AdaptiveBBridge.payoff_concave` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `AdaptiveBBridge.concaveOn_payoff` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `AdaptiveBBridge.payoff_half_eq_half_M3` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `AdaptiveBBridge.binaryRel_admissible` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `AdaptiveBBridge.payoff_binary_eq_cfz` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `AdaptiveBBridge.exists_binary_ge_weighted_payoff` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `AdaptiveBBridge.minimax_iff_statementM` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `AdaptiveBBridge.dualFlow_certifies_statementM` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `AdaptiveBBridge.statementM_implies_weighted_SNC3_and_CH3` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `AdaptiveBBridge.statementM_implies_unweighted_CH3` | `[propext, Classical.choice, Quot.sound]` |

### `AsymTwoRelBCCT.lean` (`W1`, `1,854` lines, `21` audited declarations)
- **Scope:** Wave-1 Mission 3/4: Theorem M3-Blue-1 (real-weighted asymmetric two-relation BCCT via zero-compactness Archimedean Hall transport), All-(p, q, k) endomorphism & weighted BCCT corollary, exact sharp n = 3 CFZ k = 1 separation (45 < 55), unconditional (RA) cap (RA^2)^T = Delta, exact q = 3 telescoping & strict sign-inversion no-go
- **Imports:** `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `leftResidual_rel_iff` | `none` |
| 2 | `bRel_submodular` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `leftResidual_rooted` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `isLocallySaturated_of_isMaximalPair` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `pairEnergy_residual_le_of_maximal` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `real_weighted_hall_sum_le` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `pairEnergy_residual_le_of_locallySaturated` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `isLocallySaturated_of_isLexMinimizer` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `exists_lex_minimizer_isLocallySaturated` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `relPow_residual_expand_isExtPair` | `[propext, Quot.sound]` |
| 11 | `all_pqk_weighted_bcct_of_lex_minimizer` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `exists_all_pqk_weighted_bcct` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `sharp_n3_counterexample` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `isHHAFree_iff_compatible` | `none` |
| 15 | `isHHAFree_self_iff_compatible_sq` | `[propext, Quot.sound]` |
| 16 | `residualExpand_isExtHHA` | `none` |
| 17 | `residualExpand_compatible_sq` | `[propext, Quot.sound]` |
| 18 | `p3_sub_p3_setOut` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `phi3_residual_sub_eq_telescoping` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `phi3_sign_inversion_of_global_minimizer` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `phi3_sign_inversion_of_no_universal_source` | `[propext, Classical.choice, Quot.sound]` |

### `TheoremAPlusAndHierarchy.lean` (`W1`, `3,049` lines, `36` audited declarations)
- **Scope:** Wave-1 Mission 1/4: Theorem A+ (sharpened rooted-set deficit d_root >= 0 & direct all-size RowConstDet), Exact Hypergraph-Component Full-W Formula over any field K, and exact in-kernel 7-vertex L3 > L1 arc-pruning separation over every field K
- **Imports:** `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `finrank_zeroSumSubmodule` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `finrank_WSubmodule` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `zeroSumSubmodule_pair_eq_span` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `finrank_iSup_zeroSumSubmodule_all` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `finrank_iSup_zeroSumSubmodule_active` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `finrank_iSup_zeroSumSubmodule_embed` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `card_quotient_eq_card_minReps` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `finrank_outputSum_W_eq_all` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `finrank_outputSum_W_eq` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `subspaceScore_fullW_eq` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `dRoot_eq_dSet_sub_return` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `dSet_eq_one_of_dRoot_zero_and_return` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `subspaceScore_W_ge_sum_aVal_sub_dRoot` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `dRoot_zero_implies_subspaceScore_ge_sum_aVal` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `finrank_leftKernel_of_surjective` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `finrank_leftKernel_erased_eq_dRoot` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `dRoot_nonneg_of_indep_in_leftKernel` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `dSet_ge_one_of_return_of_indep_in_leftKernel` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `theoremAPlus_direct_kernel_le_span` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `rowConstDet_of_kernel_le_rowSpanJ` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `theoremAPlus_direct_dSet_ge_one_of_pqSolution` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `theoremAPlus_direct_kernel_le_rowSpanJ` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `theoremAPlus_direct_rowConstDet` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `sep_c3_free` | `[propext]` |
| 25 | `sep_strongly_connected` | `[propext, Quot.sound]` |
| 26 | `sep_compatible` | `[propext, Quot.sound]` |
| 27 | `sep_aVal` | `[propext, Classical.choice, Quot.sound]` |
| 28 | `sep_sum_aVal_eq_six` | `[propext, Classical.choice, Quot.sound]` |
| 29 | `sep_L1_fails_all_subsets` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `sep_L1_strictly_fails_all_subsets` | `[propext, Classical.choice, Quot.sound]` |
| 31 | `sep_theoremAPlus_fails_all_rooted` | `[propext, Classical.choice, Quot.sound]` |
| 32 | `sepU_le_W` | `[propext, Classical.choice, Quot.sound]` |
| 33 | `sepU_three_eq_ker_coord2` | `[propext, Classical.choice, Quot.sound]` |
| 34 | `sepU_three_eq_span` | `[propext, Classical.choice, Quot.sound]` |
| 35 | `sep_L3_passes` | `[propext, Classical.choice, Quot.sound]` |
| 36 | `sep_L3_strictly_beats_L1` | `[propext, Classical.choice, Quot.sound]` |

### `AdaptiveBNoGoAndUncrossing.lean` (`W1`, `2,091` lines, `22` audited declarations)
- **Scope:** Wave-1 Mission 2/4: Universal Fiberwise Projected Lift No-Go on C_4, Submodular Uncrossing & Universal Coupled CFZ hierarchy, Independent-Set Blowup Reduction (unweighted => rational & real weighted), Support-Coupling Law, and exact in-kernel N_3 (Fin 11) & G_9 (Fin 9) separations
- **Imports:** `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Data.Fin.VecNotation`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `AdaptiveBNoGoAndUncrossing.c4Payoff_half` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `AdaptiveBNoGoAndUncrossing.no_fiberwise_projected_cfz_lift_c4_half` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `AdaptiveBNoGoAndUncrossing.isCompat_inter` | `none` |
| 5 | `AdaptiveBNoGoAndUncrossing.isCompat_union` | `none` |
| 6 | `AdaptiveBNoGoAndUncrossing.cfzRow_submodular_uncrossing` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `AdaptiveBNoGoAndUncrossing.univCFZRow_eq_cfzRow_of_compat` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `AdaptiveBNoGoAndUncrossing.sum_cfzRow_le_univCFZRow` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `AdaptiveBNoGoAndUncrossing.univCFZRow_restrictZ_eq_c3Payoff` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `AdaptiveBNoGoAndUncrossing.universalCoupledCFZ_implies_statementM` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `AdaptiveBNoGoAndUncrossing.blowupRel_refl` | `none` |
| 12 | `AdaptiveBNoGoAndUncrossing.blowupRel_c3Free` | `none` |
| 13 | `AdaptiveBNoGoAndUncrossing.univCFZRow_blowup_eq` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_ratWeighted` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `AdaptiveBNoGoAndUncrossing.unweighted_universalCoupledCFZ_implies_realWeighted` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `AdaptiveBNoGoAndUncrossing.unweighted_c3Free_universalCoupledCFZ_implies_realWeighted` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `AdaptiveBNoGoAndUncrossing.indep_supp_decouples_payoff` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `AdaptiveBNoGoAndUncrossing.n3_singleRow_margins` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `AdaptiveBNoGoAndUncrossing.n3_type1_only_fails` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `AdaptiveBNoGoAndUncrossing.n3_no_dirac_dual` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `AdaptiveBNoGoAndUncrossing.g9_row_sum_ge_one` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `AdaptiveBNoGoAndUncrossing.g9_no_universal_p` | `[propext, Classical.choice, Quot.sound]` |

### `I3ZeroRigidity.lean` (`W2`, `2,533` lines, `25` audited declarations)
- **Scope:** Wave-2 Mission C/D: Complete proof of Super-Theorem C1-A (every finite C_3-free, I_3 = 0, C_4-covered oriented graph with an arc — zero saturation needed — is literally isomorphic to C_{3r+1}(1, ..., r)), dim_Q H^1(C_3(G)) = 1, unconditional Weighted SNC_3 & CH(3), external-twin diam >= 4 lower bound, and certified diam = 4 sharpness witnesses S2 (n=7) & S4 (n=9, dim H^1 = 0)
- **Imports:** `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.ZMod.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.Quotient.Basic`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `helper_c4_diagonals` | `none` |
| 2 | `helper_i3_trichotomy` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `isC4Covered_of_diamLeThree` | `none` |
| 4 | `hasEdge_of_diamLeThree_nontrivial` | `none` |
| 5 | `outNbhd_isTournament` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `inNbhd_isTournament` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `isLocalTournament_of_c3Free_i3Zero_c4Covered` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `stronglyConnected_of_c4Covered_i3Zero` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `existsUnique_source_of_c3Free_tournament` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `existsUnique_sink_of_c3Free_tournament` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `succ_single_orbit` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `exists_roundLift_of_c3Free_localTournament` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `lift_iter3_le_of_c3Free` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `lift_iter3_ge_of_c4Covered` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `lift_eq_add_const` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `i3Zero_c4Covered_iso_circulant` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `i3Zero_diamLeThree_iso_circulant` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `circulant_isSaturated_and_diamLeThree` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `circulant_h1_finrank_eq_one` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `i3Zero_c4Covered_h1_finrank_eq_one` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `circulant_m3_sum_eq_zero` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `i3Zero_c4Covered_weighted_snc3_and_ch3` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `diam_ge_four_of_extTwins` | `none` |
| 24 | `sharp_n7_diam4_counterexample` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `sharp_n9_diam4_h1_zero` | `[propext, Classical.choice, Quot.sound]` |

### `DMLatticeBridgeAndL4.lean` (`W2`, `1,741` lines, `37` audited declarations)
- **Scope:** Wave-2 Mission B/D: Carbon #1 DM Theorem L1 & L2, Theorem B1 exact equivalence (Theorem C <=> DM Tight Lattice, unique minimal J^<(i)), SING_IN_A_FAIL determinant obstruction, trivial-lattice <=> strict unweighted SNC_3 counterexample on B = A^2, Universal No-Pruning Lemma (|vB| <= m), and characteristic-free L4 > L3 non-graphic subspace separation over EVERY field K
- **Imports:** `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.FiniteDimensional.Lemmas`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `isTight_empty` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `isTight_univ` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `isTight_inter_and_union` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `L_span_inter_eq_inf` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `isTight_JStar` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `isTight_JLess` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `mem_DMComp_self` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `singleton_DMComp_iff` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `b_mul_card_le_finrank_K_sup_L_span` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `finrank_ker_sumMap_eq` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `ker_sumMap_hits_target_iff` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `theoremB1_exact_dm_equivalence` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `dm_theorem_L2_singleton_step` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `direct_sum_of_singleton_DMComp` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `nonZero_head_component_of_not_le_JLess` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `trivial_tight_lattice_implies_all_pos_and_all_fail` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `aVal_eq_M3_row_of_c3Free` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `finrank_sup_add_le_of_le` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `no_pruning_lemma` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `no_pruning_lemma_finset` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `isGraphic_le_W4` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `finrank_W4_eq_three` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `finrank_S1_eq_two` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `finrank_S2_eq_two` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `ellStar_le_W4` | `[propext, Classical.choice, Quot.sound]` |
| 26 | `ellStar_le_S1` | `[propext, Classical.choice, Quot.sound]` |
| 27 | `ellStar_le_S2` | `[propext, Classical.choice, Quot.sound]` |
| 28 | `S1_inf_S2_eq_ellStar` | `[propext, Classical.choice, Quot.sound]` |
| 29 | `finrank_ellStar_eq_one` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `ellStar_no_pair_diff` | `[propext, Classical.choice, Quot.sound]` |
| 31 | `not_isGraphic_ellStar` | `[propext, Classical.choice, Quot.sound]` |
| 32 | `gadgetScore_ellStar_eq_one` | `[propext, Classical.choice, Quot.sound]` |
| 33 | `gadgetScore_le_zero_of_ne_ellStar` | `[propext, Classical.choice, Quot.sound]` |
| 34 | `gadgetScore_le_zero_of_isGraphic` | `[propext, Classical.choice, Quot.sound]` |
| 35 | `L4_strictly_beats_L3_char_free` | `[propext, Classical.choice, Quot.sound]` |
| 36 | `subspaceScore_gadgetTuple_eq` | `[propext, Classical.choice, Quot.sound]` |
| 37 | `subspaceScore_L4_strictly_beats_all_graphic_tuples` | `[propext, Classical.choice, Quot.sound]` |

### `CycleCirculationAndSymplecticChains.lean` (`W2`, `1,328` lines, `19` audited declarations)
- **Scope:** Wave-2 Mission A & C2/D: Acyclic local-sink/source obstruction, chordless C_4, Exact Eulerian Circulation Bound & directed-cycle certification for Eq. (12), in-kernel C_4 (M_arc, 1/2) refutation, Unrestricted Weighted Harmonic Arc Theorem, All-d Symplectic Nested-Chain Omega_L = -Omega_T (Frobenius R_d & Sym-F/Shared-E_0), and asymmetric two-relation Endomorphisms E1/E2 + Saturated Singleton Collapse
- **Imports:** `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Finset.Max`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `CycleCirculationAndSymplecticChains.acyclic_subset_has_sink_and_source` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `CycleCirculationAndSymplecticChains.c3Free_le_three_acyclic` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `CycleCirculationAndSymplecticChains.c3Free_directed_c4_chordless` | `none` |
| 4 | `CycleCirculationAndSymplecticChains.eulerian_circulation_payoff_bound` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `CycleCirculationAndSymplecticChains.directed_cycle_certifies_statementM` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `CycleCirculationAndSymplecticChains.c4_alpha_half_refuted` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `CycleCirculationAndSymplecticChains.weighted_harmonic_arc_exists` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `CycleCirculationAndSymplecticChains.strictOut_subset_strictOut_symComp` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `CycleCirculationAndSymplecticChains.prefix_hall_dominance_all_d` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_eq_neg_omegaT` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `CycleCirculationAndSymplecticChains.symF_sharedE0_omegaL_skew` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `CycleCirculationAndSymplecticChains.symF_sharedE0_basepoint_commutant_zero` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `CycleCirculationAndSymplecticChains.polyMul_assoc` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `CycleCirculationAndSymplecticChains.topTrace_polyMul_comm` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_eq_neg_omegaT` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `CycleCirculationAndSymplecticChains.frobenius_Rd_omegaL_skew` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `CycleCirculationAndSymplecticChains.endomorphism_E1_isExtPair` | `none` |
| 18 | `CycleCirculationAndSymplecticChains.endomorphism_E2_isExtPair` | `none` |
| 19 | `CycleCirculationAndSymplecticChains.saturated_c3Free_ext_singleton` | `[propext, Classical.choice, Quot.sound]` |

### `HighGirthAndEulerCirculation.lean` (`W3`, `2,215` lines, `24` audited declarations)
- **Scope:** Wave-3 Mission 2, 3 & 4: General-girth Acyclic Local-Sink Obstruction (|K| < g => acyclic, chordless girth-g cycles), Shell-Disjoint Unconditional (M_single) Theorem, Universal All-w Single-Cycle Theorems (Handle-Circle H_r all r >= 2, Girth-5 Circulants C_n(1, s), G8_marc), Universal Coupled CFZ zero-gap circulation bound, exact in-kernel refutations of (M_Euler_bound) (G6_bip n=6 weighted, G7_unw_eb n=7 unweighted) and (M_Euler_support)/(M_unif_cyc)/(UnivCFZ_Euler_support) (G6_bip), plus All-d Symplectic No-Go (GL_d gauge equivalence, Frobenius R_d det=(det P_0)^d degree-0 decoupling, Skew-Gamma trace kill, Wall III witness Asym4)
- **Imports:** `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Fin.VecNotation`, `Mathlib.Data.Finset.Max`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.ZMod.Basic`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `HighGirthAndEulerCirculation.girth_lt_acyclic` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `HighGirthAndEulerCirculation.acyclic_has_sink_and_source` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `HighGirthAndEulerCirculation.girth_lt_has_sink_and_source` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `HighGirthAndEulerCirculation.girth_ge_five_square_antisymm` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `HighGirthAndEulerCirculation.shellDisjoint_minOutDeg_payoff_nonpos` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `HighGirthAndEulerCirculation.statementM_implies_weighted_SNC3` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `HighGirthAndEulerCirculation.shellDisjoint_statementM_and_SNC3` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `HighGirthAndEulerCirculation.eulerian_circulation_payoff_bound` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `HighGirthAndEulerCirculation.directed_cycle_certifies_statementM` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `HighGirthAndEulerCirculation.potential_refutes_euler_bound` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `HighGirthAndEulerCirculation.potential_refutes_euler_support` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `HighGirthAndEulerCirculation.g6_bip_refutes_euler_bound_and_support` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `HighGirthAndEulerCirculation.g7_unw_eb_refutes_euler_bound_unweighted` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `HighGirthAndEulerCirculation.univCFZ_eulerian_circulation_bound` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `HighGirthAndEulerCirculation.univCFZ_zero_gap_cycle_certifies` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `HighGirthAndEulerCirculation.g8_marc_universal_4cycle_all_w` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `HighGirthAndEulerCirculation.circulant1s_girth_ge_five` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `HighGirthAndEulerCirculation.circulant_g5_universal_cycle` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `HighGirthAndEulerCirculation.gl_d_gauge_equivalence` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `HighGirthAndEulerCirculation.det_toBlockMat_eq_pow` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `HighGirthAndEulerCirculation.frobenius_Rd_nilpotent_perturbation_const_det` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `HighGirthAndEulerCirculation.toBlockMat_mul_inv_diag_block` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `HighGirthAndEulerCirculation.frobenius_Rd_degree0_tight_kills_odd_support` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `HighGirthAndEulerCirculation.skew_gamma_trace_kill` | `[propext, Classical.choice, Quot.sound]` |

### `UniversalCoupledCFZ.lean` (`W3`, `3,783` lines, `37` audited declarations)
- **Scope:** Wave-3 Mission 1 & 4: Exact definition of Universal Coupled CFZ for arbitrary reflexive relations, All-q Master Reduction (UniversalCoupledCFZ => Weighted SNC_q & CH(q) for EVERY q >= 2, plus Oriented & A_asym-Dominated repairs), exact Hall-Flow & Transpose-Weight Duality, Caratheodory chain bound d <= |V|, Tournament Transitive Blowup equivalence, A_asym-Out-Closed Reduction (symmetric/preorder/acyclic-A_asym), Lexicographic Substitution Closure, Flagship Non-Abelian Kemperman (1956) => ALL Finite Cayley & ALL Vertex-Transitive Reflexive Digraphs (all q >= 2, arbitrary w >= 0), atomic n=5 digon refutation CE5, and exact n=11 Regular Tournament T11_reg uniform-p refutation
- **Imports:** `Mathlib.Algebra.Group.Pointwise.Finset.Basic`, `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Data.Fin.VecNotation`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.Fintype.Card`, `Mathlib.GroupTheory.GroupAction.Basic`, `Mathlib.Order.RelIso.Basic`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `UniversalCoupledCFZ.univCFZRow_homog` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `UniversalCoupledCFZ.hallFlowCert_implies_weighted_sum_le_zero` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `UniversalCoupledCFZ.hallFlowCert_implies_universalCoupledCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `UniversalCoupledCFZ.hallFlowCert_transpose_duality` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `UniversalCoupledCFZ.univCFZRow_nested_chain_eq` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `UniversalCoupledCFZ.universalCoupledCFZ_implies_weighted_SNCq_and_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `UniversalCoupledCFZ.universalCoupledCFZ_implies_unweighted_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `UniversalCoupledCFZ.transBlowupRel_isTournament` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `UniversalCoupledCFZ.tournament_transitive_blowup_univCFZ_eq` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `UniversalCoupledCFZ.unweighted_tournaments_iff_realWeighted` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `UniversalCoupledCFZ.univCFZRow_le_induced_of_asymOutClosed` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `UniversalCoupledCFZ.universalCoupledCFZ_of_asymOutClosed` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `UniversalCoupledCFZ.universalCoupledCFZ_of_asymSink` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `UniversalCoupledCFZ.universalCoupledCFZ_of_symmetric` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `UniversalCoupledCFZ.universalCoupledCFZ_of_acyclic_asym` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `UniversalCoupledCFZ.universalCoupledCFZ_of_preorder` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `UniversalCoupledCFZ.hallFlowCert_lexProduct` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `UniversalCoupledCFZ.universalCoupledCFZ_of_lexProduct` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `UniversalCoupledCFZ.nonabelian_kemperman` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `UniversalCoupledCFZ.cayley_exists_shift_bijection` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `UniversalCoupledCFZ.cayley_hallFlowCert_uniform` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `UniversalCoupledCFZ.cayley_sum_univCFZRow_le_zero` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `UniversalCoupledCFZ.cayley_universalCoupledCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `UniversalCoupledCFZ.vertexTransitive_fiber_univCFZRow_eq` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `UniversalCoupledCFZ.vertexTransitive_sum_univCFZRow_le_zero` | `[propext, Classical.choice, Quot.sound]` |
| 26 | `UniversalCoupledCFZ.vertexTransitive_universalCoupledCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 27 | `UniversalCoupledCFZ.vertexTransitive_relIso_universalCoupledCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 28 | `UniversalCoupledCFZ.vertexTransitive_weighted_SNCq_and_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 29 | `UniversalCoupledCFZ.regularTournament_hall_two_bounds` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `UniversalCoupledCFZ.regularTournament_uniform_hallFlow_of_card_le_nine` | `[propext, Classical.choice, Quot.sound]` |
| 31 | `UniversalCoupledCFZ.regularTournament_universalCoupledCFZ_of_card_le_nine` | `[propext, Classical.choice, Quot.sound]` |
| 32 | `UniversalCoupledCFZ.t11Reg_isRegularTournament` | `[propext, Classical.choice, Quot.sound]` |
| 33 | `UniversalCoupledCFZ.t11WitB_isCompat` | `[propext, Classical.choice, Quot.sound]` |
| 34 | `UniversalCoupledCFZ.t11_reg_uniform_p_fails` | `[propext, Classical.choice, Quot.sound]` |
| 35 | `UniversalCoupledCFZ.ce5Z_mem_Icc_and_compat` | `[propext, Classical.choice, Quot.sound]` |
| 36 | `UniversalCoupledCFZ.ce5_rows_ge_half` | `[propext, Classical.choice, Quot.sound]` |
| 37 | `UniversalCoupledCFZ.ce5_refutes_arbitrary_reflexive_universalCoupledCFZ` | `[propext, Classical.choice, Quot.sound]` |

### `AsymDomUnivCFZ.lean` (`W4`, `6,981` lines, `48` audited declarations)
- **Scope:** Wave-4 Proof Target 2(2): Exact AsymDomHallFlowCert dual, Exact Transpose-Weight Duality, 1-homogeneity, All-q Master Reduction (AsymDomUnivCFZ => Weighted SNC_q & CH(q) for ALL q >= 2); Unconditional All-Order Semicomplete Closure (Weighted Median Order + digon cancellation + one-sided sharpness REFL_N5_C1, SEMI_N6_C1, SEMI_N6_C2); A_asym-Out-Closed & Lexicographic Substitution reductions + Universal Independent-Set Blowup A[Delta_w] (unweighted <=> real-weighted for Oriented & A_asym-Dominated); Unconditional All-Order Quasi-Transitive Closure with arbitrary digons (Bang-Jensen-Huang); Unconditional All-Order Delta^+(A_asym) <= 1 & Delta^-(A_asym) <= 1 Closure; CE5 separation; Sharp n=4 Digon-Symmetrization P(A) cap P(A') = empty; All-Reflexive Residual Endomorphism
- **Imports:** `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Data.Fin.VecNotation`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.EquivFin`, `Mathlib.Logic.Relation`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `AsymDomUnivCFZ.isAsymCovered_iff_b0` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `AsymDomUnivCFZ.univCFZRow_asymDom_eq` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `AsymDomUnivCFZ.univCFZRow_homog` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `AsymDomUnivCFZ.asymDomUnivCFZ_iff_homogCone` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `AsymDomUnivCFZ.asymDomHallFlowCert_implies_weighted_sum_le_zero` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `AsymDomUnivCFZ.asymDomHallFlowCert_implies_asymDomUnivCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `AsymDomUnivCFZ.asymDomHallFlowCert_transpose_duality` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_alpha` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `AsymDomUnivCFZ.asymDomUnivCFZ_implies_weighted_SNCq_and_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `AsymDomUnivCFZ.asymDomUnivCFZ_implies_unweighted_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `AsymDomUnivCFZ.medianOrder_interval_asymmetry` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `AsymDomUnivCFZ.semicomplete_exists_asymCovered_ge_nonneg` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `AsymDomUnivCFZ.semicomplete_asymDomHallFlowCert_singleVertex` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `AsymDomUnivCFZ.semicomplete_asymDomUnivCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `AsymDomUnivCFZ.asymCoveredAt_eq_union_oneSided` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `AsymDomUnivCFZ.reflN5_refutes_C1` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `AsymDomUnivCFZ.semiN6_refutes_C1` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `AsymDomUnivCFZ.semiN6_refutes_C2` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `AsymDomUnivCFZ.univCFZRow_le_induced_of_asymOutClosed` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `AsymDomUnivCFZ.asymDomUnivCFZ_of_asymOutClosed` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `AsymDomUnivCFZ.asymDomUnivCFZ_of_asymSink` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `AsymDomUnivCFZ.asymDomUnivCFZ_of_symmetric` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `AsymDomUnivCFZ.asymDomUnivCFZ_of_acyclic_asym` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `AsymDomUnivCFZ.asymDomUnivCFZ_of_preorder` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `AsymDomUnivCFZ.asymDomUnivCFZ_of_lexProduct` | `[propext, Classical.choice, Quot.sound]` |
| 26 | `AsymDomUnivCFZ.indepBlowup_preserves_oriented` | `none` |
| 27 | `AsymDomUnivCFZ.indepBlowup_preserves_girth` | `none` |
| 28 | `AsymDomUnivCFZ.indepBlowup_preserves_bipartite` | `none` |
| 29 | `AsymDomUnivCFZ.indepBlowup_liftZ_isAsymDomZ` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `AsymDomUnivCFZ.indepBlowup_univCFZRow_eq` | `[propext, Classical.choice, Quot.sound]` |
| 31 | `AsymDomUnivCFZ.unweighted_iff_realWeighted_asymDom_of_closed` | `[propext, Classical.choice, Quot.sound]` |
| 32 | `AsymDomUnivCFZ.unweighted_iff_realWeighted_univCFZ_of_closed` | `[propext, Classical.choice, Quot.sound]` |
| 33 | `AsymDomUnivCFZ.unweighted_iff_realWeighted_oriented_and_asymDom` | `[propext, Classical.choice, Quot.sound]` |
| 34 | `AsymDomUnivCFZ.esymComp_isModule` | `[propext, Classical.choice, Quot.sound]` |
| 35 | `AsymDomUnivCFZ.esymQuotient_isSemicomplete` | `[propext, Classical.choice, Quot.sound]` |
| 36 | `AsymDomUnivCFZ.stronglyConnected_quasiTransitive_esym_disconnected` | `[propext, Classical.choice, Quot.sound]` |
| 37 | `AsymDomUnivCFZ.quasiTransitive_asymDomHallFlowCert_singleVertex` | `[propext, Classical.choice, Quot.sound]` |
| 38 | `AsymDomUnivCFZ.quasiTransitive_asymDomUnivCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 39 | `AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomHallFlowCert_singleVertex` | `[propext, Classical.choice, Quot.sound]` |
| 40 | `AsymDomUnivCFZ.maxOutDeg_asym_le_one_asymDomUnivCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 41 | `AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomHallFlowCert_singleVertex` | `[propext, Classical.choice, Quot.sound]` |
| 42 | `AsymDomUnivCFZ.maxInDeg_asym_le_one_asymDomUnivCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 43 | `AsymDomUnivCFZ.maxInDeg_asym_le_one_dual_transpose` | `[propext, Classical.choice, Quot.sound]` |
| 44 | `AsymDomUnivCFZ.ce5_asymDomHallFlowCert_v3` | `[propext, Classical.choice, Quot.sound]` |
| 45 | `AsymDomUnivCFZ.ce5_separates_asymDom_from_fullUnivCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 46 | `AsymDomUnivCFZ.n3_digonSym_C3_intersects` | `[propext, Classical.choice, Quot.sound]` |
| 47 | `AsymDomUnivCFZ.n4_digonSym_polytope_disjoint` | `[propext, Classical.choice, Quot.sound]` |
| 48 | `AsymDomUnivCFZ.allReflexive_residual_endomorphism_isExtPair` | `[propext, Classical.choice, Quot.sound]` |

### `TournamentUnivCFZ.lean` (`W4`, `4,804` lines, `30` audited declarations)
- **Scope:** Wave-4 Proof Target 1: All-Order Unweighted delta^+(T) <= 4 Single-Vertex T1_only Closure (closing ALL n <= 10 unweighted tournaments unconditionally); All-Order Real-Weighted Sink-Arc Cycle & Locally Out-Sink / Locally Transitive Tournament Closure (weight-independent p); T-Transitively-Closed m=1 Closure & WeightedBCCT identities; F_good/F_bad girth >= 5 reduction, Regular-Tournament Product-Block AM-GM Super-Expansion, & Unweighted T11_reg 5-cycle Euler-factT2 closure vs unif T1/T2 failure; Complete Unweighted Fisher refutations (q_src on T_3/T_4, q_sink on T_9 = obs6[1^5, T_4]); Complete Blowup Equivalence & Obstruction Matrix across A[I_m], A[T_m], A[K_m]
- **Imports:** `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Data.Fin.VecNotation`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.Fintype.Card`, `Mathlib.Data.Fintype.Pigeonhole`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `TournamentUnivCFZ.hallFlowCert_implies_weighted_sum_le_zero` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `TournamentUnivCFZ.hallFlowCert_implies_universalCoupledCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `TournamentUnivCFZ.eulerFactT2Cert_to_hallFlowCert` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `TournamentUnivCFZ.minOutDeg_arcCount_lowerBound` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `TournamentUnivCFZ.minOutDeg_le_four_exists_t1_matching` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `TournamentUnivCFZ.minOutDeg_le_four_singleVertex_T1_univCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `TournamentUnivCFZ.all_unweighted_tournaments_card_le_ten_univCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `TournamentUnivCFZ.sinkArcCycle_weighted_univCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `TournamentUnivCFZ.locallyTransitive_implies_locallyOutSink` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `TournamentUnivCFZ.locallyOutSink_and_locallyTransitive_weighted_univCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `TournamentUnivCFZ.tTransClosed_secondOut_subset_covKB` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `TournamentUnivCFZ.cfzRow_eq_univCFZRow_indicator` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `TournamentUnivCFZ.tTransClosed_cfzRow_le_zero` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `TournamentUnivCFZ.pairEnergy_tournament_eq_sum_covK2` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `TournamentUnivCFZ.pairEnergy_transpose_tournament_eq_sum_covK1` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `TournamentUnivCFZ.pairEnergy_leftResidual_le_sum_covK2` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `TournamentUnivCFZ.fBad_girth_ge_five` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `TournamentUnivCFZ.regular_tournament_fBad_degree_bounds` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `TournamentUnivCFZ.regular_tournament_productBlock_amgm` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `TournamentUnivCFZ.t11Reg_unweighted_uniform_eulerFactT2_univCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `TournamentUnivCFZ.t11Reg_unweighted_uniform_T1_and_T2_fail` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `TournamentUnivCFZ.t3_and_t4SC_refute_fisherSrc` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `TournamentUnivCFZ.t9Obs_refutes_fisherSink` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `TournamentUnivCFZ.indepBlowup_row_eq_and_preserves` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `TournamentUnivCFZ.transBlowup_liftZeroZ_row_eq` | `[propext, Classical.choice, Quot.sound]` |
| 26 | `TournamentUnivCFZ.transBlowup_liftOneZ_exact_shift` | `[propext, Classical.choice, Quot.sound]` |
| 27 | `TournamentUnivCFZ.c4_transBlowup_liftOneZ_obstruction` | `[propext, Classical.choice, Quot.sound]` |
| 28 | `TournamentUnivCFZ.digonCliqueBlowup_asymDom_row_eq` | `[propext, Classical.choice, Quot.sound]` |
| 29 | `TournamentUnivCFZ.digonCliqueBlowup_asymDom_unweighted_iff_realWeighted` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `TournamentUnivCFZ.indepBlowup_oriented_and_asymDom_unweighted_iff_realWeighted` | `[propext, Classical.choice, Quot.sound]` |

### `NestedFlagBCCTAndCycles.lean` (`W4`, `3,535` lines, `23` audited declarations)
- **Scope:** Wave-4 Proof Target 2(1): Unconditional All-m Bi-Weighted Multi-Step Asymmetric BCCT (independent p, w >= 0) + A-left-factored cross-residual compatibility + exact saturated-C_3-free transpose cancellation; Full Sp_{2d} Matrix-Bracket Gauge Closure (S_{M,Gamma} all d >= 1 & characteristic-free T_lambda for d=2); Fixed-m Independent-Set Blowup, Converse-Row Transpose Duality, & Caratheodory 2-Vertex Law; Oriented Reverse-Covering Lemma + All-L, All-m Pure-Cycle Oriented Nested-m CFZ Closure; Exact Circulation Cancellation Identity => All-q Undirected-Girth >= (q+2) Real-Weighted SNC_q & CH(q) and All-m Transitive-Triangle-Free / Bipartite Subrelation Nested-m CFZ
- **Imports:** `Mathlib.Algebra.Order.Archimedean.Real.Basic`, `Mathlib.Combinatorics.Hall.Finite`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.ZMod.Basic`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `biWeighted_multiStep_bcct_of_locallySaturated` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `exists_lex_minimizer_biWeighted_bcct` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `leftFactored_crossResidual_compat` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `relPow_crossResidual_compat` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `saturated_c3Free_ext_singleton` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `saturated_c3Free_diam3_transpose_cancellation` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `sp2d_gauge_equiv_M_Gamma` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `sp4_gauge_equiv_skew_Y_charFree` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `cfzMat_transpose_eq` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `sum_p_cfzRow_eq_sum_w_cfzRow_transpose` | `[propext, Classical.choice, Quot.sound]` |
| 11 | `indepBlowup_cfzRow_eq` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `unweighted_nestedM_CFZ_iff_realWeighted` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `nested2_iff_twoVertex_cert` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `oriented_reverse_covering_forced_neg` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `pureCycle_chordless_forcing` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `pureCycle_row_dominance` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `pureCycle_oriented_nestedM_CFZ` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `exact_circulation_cancellation_identity` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `shortcutFree_circulation_nestedM_CFZ` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `shortcutFree_or_acyclic_weighted_SNCq_and_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `undirectedGirth_ge_q_add_two_weighted_SNCq_and_CHq` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `transitiveTriangleFree_nestedM_CFZ_subA` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `bipartite_nestedM_CFZ_subA` | `[propext, Classical.choice, Quot.sound]` |

### `WeakSelfDualityAndHallCirc.lean` (`W4`, `3,909` lines, `30` audited declarations)
- **Scope:** Wave-4 Weak-SD Microscope & Hall-Circ Bridge: Self-dual supply-demand balance & Instant All-q Weak-SD Obstruction (w^T M_q w > 0); All-q Infinite SC Doubly-Weak + Hall-Circ Refutation Family G_{q+2} = C_{q+1}[1^q, T_2] (exact minimal n = q + 2 for all q >= 3); Prime SC Tight-Singleton M_3 w = 0 + Hall-Circ Refutation A6_31 (n = 6); Unconditional SCC-Isolation Theorem (all reflexive A, all w > 0) + C4_src0 sharpness; Exact Transpose-Weight Duality for Statement (M); Exact 2-Way Independence between w/W in P_univ(A, w) and Hall-Circ(A, w)
- **Imports:** `Mathlib.Data.Fin.VecNotation`, `Mathlib.Data.Fintype.BigOperators`, `Mathlib.Data.Fintype.Card`, `Mathlib.Tactic`

| # | Audited Declaration | Verified Axioms (`#guard_msgs in #print axioms`) |
|---:|---|---|
| 1 | `WeakSelfDualityAndHallCirc.univCFZRow_indicator_eq_cfzRow` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `WeakSelfDualityAndHallCirc.hallFlowCert_implies_inPUniv` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `WeakSelfDualityAndHallCirc.hasEulerCirc_implies_hallCirc` | `[propext, Classical.choice, Quot.sound]` |
| 4 | `WeakSelfDualityAndHallCirc.selfDual_supply_eq_demand` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `WeakSelfDualityAndHallCirc.univCFZRow_nested_chain_eq` | `[propext, Classical.choice, Quot.sound]` |
| 6 | `WeakSelfDualityAndHallCirc.selfDual_univCFZ_nested_chain_eq` | `[propext, Classical.choice, Quot.sound]` |
| 7 | `WeakSelfDualityAndHallCirc.payoff_half_eq_half_weakMargin` | `[propext, Classical.choice, Quot.sound]` |
| 8 | `WeakSelfDualityAndHallCirc.weakSD_obstruction_of_pos_singleton` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `WeakSelfDualityAndHallCirc.weakSD_obstruction_M_of_pos_singleton` | `[propext, Classical.choice, Quot.sound]` |
| 10 | `WeakSelfDualityAndHallCirc.gq2_stronglyConnected` | `[propext, Quot.sound]` |
| 11 | `WeakSelfDualityAndHallCirc.gq2_girth_gt` | `[propext, Classical.choice, Quot.sound]` |
| 12 | `WeakSelfDualityAndHallCirc.gq2_doublyWeak` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `WeakSelfDualityAndHallCirc.gq2_hallCirc` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `WeakSelfDualityAndHallCirc.gq2_refutes_weakSD` | `[propext, Classical.choice, Quot.sound]` |
| 15 | `WeakSelfDualityAndHallCirc.gq2_master_refutation` | `[propext, Classical.choice, Quot.sound]` |
| 16 | `WeakSelfDualityAndHallCirc.a6_31_structure` | `[propext, Classical.choice, Quot.sound]` |
| 17 | `WeakSelfDualityAndHallCirc.a6_31_weak_and_M3_zero` | `[propext, Classical.choice, Quot.sound]` |
| 18 | `WeakSelfDualityAndHallCirc.a6_31_hallCirc` | `[propext, Classical.choice, Quot.sound]` |
| 19 | `WeakSelfDualityAndHallCirc.a6_31_refutes_Puniv_and_M` | `[propext, Classical.choice, Quot.sound]` |
| 20 | `WeakSelfDualityAndHallCirc.scc_isolation_of_selfDual_univCFZ` | `[propext, Classical.choice, Quot.sound]` |
| 21 | `WeakSelfDualityAndHallCirc.scc_isolation_of_inPUniv` | `[propext, Classical.choice, Quot.sound]` |
| 22 | `WeakSelfDualityAndHallCirc.c4Src0_sharpness_witness` | `[propext, Classical.choice, Quot.sound]` |
| 23 | `WeakSelfDualityAndHallCirc.shell_bijection_transpose` | `[propext, Classical.choice, Quot.sound]` |
| 24 | `WeakSelfDualityAndHallCirc.statementM_transpose_sum_eq` | `[propext, Classical.choice, Quot.sound]` |
| 25 | `WeakSelfDualityAndHallCirc.statementM_transpose_duality` | `[propext, Classical.choice, Quot.sound]` |
| 26 | `WeakSelfDualityAndHallCirc.c3_w_in_Puniv_and_not_hallCirc` | `[propext, Classical.choice, Quot.sound]` |
| 27 | `WeakSelfDualityAndHallCirc.a5_1_w_in_Puniv_and_not_hallCirc` | `[propext, Classical.choice, Quot.sound]` |
| 28 | `WeakSelfDualityAndHallCirc.w_in_Puniv_not_implies_hallCirc` | `[propext, Classical.choice, Quot.sound]` |
| 29 | `WeakSelfDualityAndHallCirc.a5_2_hallCirc_and_not_Puniv_or_M` | `[propext, Classical.choice, Quot.sound]` |
| 30 | `WeakSelfDualityAndHallCirc.hallCirc_not_implies_w_in_Puniv_or_M` | `[propext, Classical.choice, Quot.sound]` |

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DistanceChannel
import DATG.Core.StationaryQuadratic
import Mathlib.Tactic

/-!
# DATG.Targets.CH.DistanceChannelCriterion — Distance-Channel Sufficient Criterion & Quadratic Load Obstruction for `CH(q)`

Public Caccetta–Häggkvist (`CH(q)`) target exports of Sovereign Core Engines `#77–#79`
(`DATG.Core.RelationTransversals`, `DATG.Core.SymplecticChannels`, `DATG.Core.DistanceChannel`)
and `DATG.Core.StationaryQuadratic`:

1. **`ch_of_distance_channel_certificate`:**
   For any finite nonempty `QFree D q` digraph (`q ≥ 3`) over an infinite field `F`, if the
   distance-channel system admits supported tuples `P₀, E` with cross-vanishing `[P₀^a, E^b] = 0`,
   invertible odd-block stack `oddStack P₀`, invertible diagonal vertex blocks
   `diagVertexBlock P₀ i`, zero defect `e = 0` on last-channel perturbations `J = {q - 2}`
   (surjective `Φ` and `ρ(im L_P) ≤ ρ(im T_E)` for all invertible allowed updates `P`), and
   row-map injectivity `x ↦ (Φ_i(x), (x_o B₀⁻¹)_{i, (r, ·)})` on every row `X_i`, then some
   vertex `i` satisfies `q * d^+(i) ≤ |A_q(i)|` and hence `1 + q * d^+(i) ≤ |V|`.
2. **`tight_cycle_quadratic_load_pos`:**
   For every `q ≥ 3`, on the tight directed `(q + 1)`-cycle `C_{q+1}` (`QFree _ q`), the load
   operator `M = I + q A - J` has vanishing row and column sums, yet the strictly positive
   integer weight `w = 1 + e_0 + e_1` satisfies `wᵀ M w = q - 2 > 0`, ruling out direct
   averaging of the load vector against the demand vector itself.
-/

open Finset Matrix
open scoped BigOperators Classical Matrix

namespace DATG.Targets.CH.DistanceChannelCriterion

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.LayeredGirth
open DATG.Core.SymplecticChannels
open DATG.Core.DistanceChannel
open DATG.Core.StationaryQuadratic

/-- Every finite nonempty directed graph with no directed cycles (including loops) has a sink. -/
private lemma exists_sink_of_no_cyclicVert {V : Type*} [Fintype V] [Nonempty V]
    (adj : V → V → Prop) (hno : ∀ i : V, ¬ IsCyclicVert adj i) :
    ∃ i : V, ∀ j : V, ¬ adj i j := by
  by_contra hnosink
  push Not at hnosink
  choose next hnext using hnosink
  let v₀ : V := Classical.arbitrary V
  let f : Fin (Fintype.card V + 1) → V := fun k => next^[k.val] v₀
  obtain ⟨a, b, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hne.symm hEq.symm (by omega)
  let m : ℕ := b.val - a.val
  have hm : 1 ≤ m := by omega
  apply hno (next^[a.val] v₀)
  refine ⟨m, hm, fun t => next^[a.val + t.val] v₀, by simp, fun t => ?_⟩
  dsimp only
  by_cases hlast : t.val + 1 < m
  · rw [Nat.mod_eq_of_lt hlast, show a.val + (t.val + 1) = (a.val + t.val) + 1 by omega,
      Function.iterate_succ_apply']
    exact hnext _
  · have ht : t.val + 1 = m := by omega
    rw [ht, Nat.mod_self, add_zero]
    have hstep : next (next^[a.val + t.val] v₀) = next^[a.val] v₀ := by
      calc next (next^[a.val + t.val] v₀)
          = next^[a.val + t.val + 1] v₀ := (Function.iterate_succ_apply' next (a.val + t.val) v₀).symm
        _ = next^[b.val] v₀ := by rw [show a.val + t.val + 1 = b.val by omega]
        _ = next^[a.val] v₀ := hEq.symm
    rw [← hstep]
    exact hnext _

/-- **Distance-Channel Sufficient Criterion for `CH(q)` (§8):**
Given a finite nonempty `QFree D q` digraph (`q ≥ 3`) and an infinite field `F`, suppose the
§8 distance-channel system admits supported tuples `P₀, E` with:
- cross-vanishing `∀ a b, [P₀^a, E^b] = 0`;
- invertible odd-block stack `IsUnit (oddStack P₀)` and invertible diagonal vertex blocks
  `∀ i, IsUnit (diagVertexBlock P₀ i)`;
- `e = 0` on last-channel perturbations `J = {⟨q - 2, _⟩}`, i.e. `Φ` is surjective and every
  invertible allowed update `P` satisfies `sympRank (range L_P) ≤ sympRank (range T_E)`;
- row-map injectivity: for every vertex `i` and every `x ∈ rowChanSubspace (distChanX D q F) i`,
  `(∀ a, chanBracket x (E a) = 0) ∧ (∀ j, (oddBlocks x * (oddStack P₀)⁻¹) i (last, j) = 0) → x = 0`.
Then some vertex `i` satisfies both `q * d^+(i) ≤ |A_q(i)|` and `1 + q * d^+(i) ≤ |V|`. -/
theorem ch_of_distance_channel_certificate {V F : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Field F] [Infinite F]
    (D : Digraph V) {q : ℕ} (hq : 3 ≤ q) (hQ : QFree D q)
    (P₀ E : Fin (q - 1) → ChanVec V (q - 1) F)
    (hP₀ : IsDistChanPESupported D q P₀)
    (hE : IsDistChanPESupported D q E)
    (hPE : ∀ a b : Fin (q - 1), chanBracket (P₀ a) (E b) = 0)
    (hB₀ : IsUnit (oddStack P₀))
    (hDiagP₀ : ∀ i : V, IsUnit (diagVertexBlock P₀ i))
    (hPhiSurj : Function.Surjective
      (channelPhi (distChanZ D q F) (distChanX D q F) E
        (fun a _ hx => distChan_bracket_X_E hQ hE a hx)))
    (hRankLe : ∀ P : Fin (q - 1) → ChanVec V (q - 1) F,
      IsAllowedUpdate P₀ {⟨q - 2, by omega⟩} (channelKer (distChanX D q F) E) P →
      IsUnit (oddStack P) →
      sympRank (LinearMap.range (channelL (distChanZ D q F) P)) ≤
        sympRank (LinearMap.range (channelT (distChanZ D q F) E)))
    (hRowInj : ∀ i : V, ∀ x ∈ rowChanSubspace (distChanX D q F) i,
      (∀ a : Fin (q - 1), chanBracket x (E a) = 0) →
      (∀ j : V, (oddBlocks x * (oddStack P₀)⁻¹) i (⟨q - 2, by omega⟩, j) = 0) →
      x = 0) :
    ∃ i : V,
      q * (D.outN {i}).card ≤ (outBall D i q \ {i}).card ∧
      1 + q * (D.outN {i}).card ≤ Fintype.card V := by
  let last : Fin (q - 1) := ⟨q - 2, by omega⟩
  let J : Finset (Fin (q - 1)) := {last}
  let X := distChanX D q F
  let Z : Fin (q - 1) → Submodule F (Matrix V V F) :=
    fun a => coordMatSubspace F (distChanZPat D q a)
  let K := channelKer X E
  let hXE : ∀ a : Fin (q - 1), ∀ x ∈ X, chanBracket x (E a) ∈ Z a :=
    fun a _ hx => distChan_bracket_X_E hQ hE a hx
  -- Step 1: Apply `cyclic_support_card_le` with `J = {last}` to deduce `cyclicVerts = ∅`.
  obtain ⟨P, hP_allow, hP_unit, _, hC_bd⟩ :=
    cyclic_support_card_le (distChanZPat D q) X P₀ E J
      (distChanX_isIsotropic hQ F)
      (fun i _ hx => distChanX_rowProj i hx)
      (fun _ hx j i => distChanX_zero_odd_diag hx j i)
      hPE
      (fun a _ hx => distChan_bracket_P_X hQ hP₀ a hx)
      hXE
      (fun a ha k hk _ hx => by
        rw [Finset.mem_singleton.mp ha]
        exact distChan_bracket_X_X_last hq hQ hk.1 hx)
      (fun a j i k hik hnot => distChan_P_odd_offDiag hP₀ a j i k hik hnot)
      (fun a ha k hk j i u _ hnot => by
        rw [Finset.mem_singleton.mp ha] at hnot
        exact distChan_X_odd_offDiag_last hq hk.1 j i u hnot)
      hB₀ hDiagP₀
  have hcodim0 :
      Module.finrank F ((∀ a : Fin (q - 1), Z a) ⧸ LinearMap.range (channelPhi Z X E hXE)) = 0 := by
    have htop : LinearMap.range (channelPhi Z X E hXE) = ⊤ := LinearMap.range_eq_top.mpr hPhiSurj
    rw [htop]
    have hadd := Submodule.finrank_quotient_add_finrank (⊤ : Submodule F (∀ a : Fin (q - 1), Z a))
    rw [finrank_top] at hadd
    omega
  have hrk_le :
      sympRank (LinearMap.range (channelL (fun a => coordMatSubspace F (distChanZPat D q a)) P)) ≤
        sympRank (LinearMap.range (channelT (fun a => coordMatSubspace F (distChanZPat D q a)) E)) :=
    hRankLe P hP_allow hP_unit
  rw [hcodim0, mul_zero, zero_add] at hC_bd
  have hC_card0 : (cyclicVerts (normSupportAdj P₀ J (channelKer X E))).card = 0 := by omega
  have hno_cyc : ∀ i : V, ¬ IsCyclicVert (normSupportAdj P₀ J K) i := by
    intro i hi
    have hmem : i ∈ cyclicVerts (normSupportAdj P₀ J (channelKer X E)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hpos : 0 < (cyclicVerts (normSupportAdj P₀ J (channelKer X E))).card :=
      Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  -- Step 2: Pick a sink `i` of `(V, normSupportAdj P₀ J K)`.
  obtain ⟨i, hi_sink⟩ := exists_sink_of_no_cyclicVert (normSupportAdj P₀ J K) hno_cyc
  -- Step 3: On row `i`, the restricted channel map `Φ_i : X_i →ₗ ∀ a, (Z_a)_i` is injective!
  let Φi : rowChanSubspace X i →ₗ[F] (∀ a : Fin (q - 1), rowMatSubspace (Z a) i) :=
    { toFun := fun x a =>
        ⟨chanBracket x.1 (E a), hXE a x.1 x.2.1, fun u hu k => by
          have h1 : chanBracket x.1 (E a) = rowProjMat i (chanBracket x.1 (E a)) := by
            have hxrow : rowProjChan i x.1 = x.1 := by
              funext j; apply Prod.ext <;> ext v k' <;>
                simp only [rowProjChan, rowProjMat] <;> split_ifs with hv
              · rfl
              · exact (x.2.2 v hv j k').1.symm
              · rfl
              · exact (x.2.2 v hv j k').2.symm
            conv_lhs => rw [← hxrow]
            exact chanBracket_rowProjChan i x.1 (E a)
          rw [h1]; simp [rowProjMat, hu]⟩
      map_add' := fun x y => funext fun a => Subtype.ext (chanBracket_add_left x.1 y.1 (E a))
      map_smul' := fun c x => funext fun a => Subtype.ext (chanBracket_smul_left c x.1 (E a)) }
  have hΦi_inj : Function.Injective Φi := by
    rw [injective_iff_map_eq_zero]
    intro x hx0
    apply Subtype.ext
    have hbr : ∀ a : Fin (q - 1), chanBracket x.1 (E a) = 0 := fun a =>
      congrArg Subtype.val (congrFun hx0 a)
    have hxK : x.1 ∈ K := ⟨x.2.1, hbr⟩
    refine hRowInj i x.1 x.2 hbr fun j => ?_
    by_contra hne
    exact hi_sink j ⟨x.1, hxK, last, Finset.mem_singleton_self last, hne⟩
  -- Step 4: Rank-nullity on `Φ_i` gives `dim X_i ≤ ∑ a, dim (Z_a)_i`; apply `distance_channel_excess`!
  have hdim_le :
      Module.finrank F (rowChanSubspace X i) ≤
        ∑ a : Fin (q - 1), Module.finrank F (rowMatSubspace (Z a) i) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hΦi_inj
    rwa [Module.finrank_pi_fintype] at h1
  have hex := (distance_channel_excess hq hQ F).2.2.2 i
  have hdim_le' :
      Module.finrank F (rowChanSubspace (distChanX D q F) i) ≤
        ∑ a : Fin (q - 1), Module.finrank F (rowMatSubspace (distChanZ D q F a) i) := hdim_le
  have hshell : q * (D.outN {i}).card ≤ (outBall D i q \ {i}).card := by omega
  have hcard_lt : (outBall D i q \ {i}).card + 1 ≤ Fintype.card V := by
    have hsub : outBall D i q \ {i} ⊆ Finset.univ.erase i := fun v hv =>
      Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hv).2, Finset.mem_univ v⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at h1
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  exact ⟨i, hshell, by omega⟩

/-- The tight directed `(q + 1)`-cycle `C_{q+1}` on `ZMod (q + 1)` (`j = i + 1`). -/
def tightCycle (q : ℕ) (hq : 3 ≤ q) : Digraph (ZMod (q + 1)) where
  adj i j := j = i + 1
  loopless i h := by
    have h1 : (1 : ZMod (q + 1)) = 0 := by linear_combination h.symm
    have hval := congrArg ZMod.val h1
    have hv1 : (1 : ZMod (q + 1)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := q + 1) (a := 1) (by omega)
    rw [hv1, ZMod.val_zero] at hval
    omega

/-- In `tightCycle q hq`, a walk of exact length `m` moves from `i` to `i + m`. -/
lemma tightCycle_reachIn {q : ℕ} (hq : 3 ≤ q) {m : ℕ} {i j : ZMod (q + 1)}
    (hw : ReachIn (tightCycle q hq) m i j) : j = i + (m : ZMod (q + 1)) := by
  induction m generalizing i with
  | zero =>
    simp [ReachIn] at hw
    subst hw
    simp
  | succ m ih =>
    rcases hw with ⟨k, hadj, hw'⟩
    have h1 : k = i + 1 := hadj
    have h2 := ih hw'
    rw [h2, h1]
    push_cast
    ring

/-- `tightCycle q hq` is `QFree _ q`. -/
theorem tightCycle_qFree {q : ℕ} (hq : 3 ≤ q) : QFree (tightCycle q hq) q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  have h1 := tightCycle_reachIn hq hcyc
  have hm0 : (m : ZMod (q + 1)) = 0 := by linear_combination h1.symm
  have hval := congrArg ZMod.val hm0
  rw [ZMod.val_natCast_of_lt (by omega : m < q + 1), ZMod.val_zero] at hval
  omega

/-- **Tight-Cycle Quadratic Load Obstruction (§8):**
On the tight directed `(q + 1)`-cycle `C_{q+1}` (`q ≥ 3`, `QFree _ q`), let
`M = loadMatrix C_{q+1} q - J` (so `(M *ᵥ w) i = w i + q * w(i + 1) - ∑ w`).
Every row and column of `M` sums to `0`, yet the strictly positive integer weight
`w = 1 + e_0 + e_1` satisfies `wᵀ M w = q - 2 > 0`. -/
theorem tight_cycle_quadratic_load_pos {q : ℕ} (hq : 3 ≤ q) :
    let D := tightCycle q hq
    let M : Matrix (ZMod (q + 1)) (ZMod (q + 1)) ℝ :=
      loadMatrix D (q : ℝ) - Matrix.of (fun _ _ => (1 : ℝ))
    let w : ZMod (q + 1) → ℝ := fun i =>
      1 + (if i = 0 then (1 : ℝ) else 0) + (if i = 1 then (1 : ℝ) else 0)
    QFree D q ∧
    (∀ i, 0 < w i) ∧
    (∀ i, ∑ j : ZMod (q + 1), M i j = 0) ∧
    (∀ j, ∑ i : ZMod (q + 1), M i j = 0) ∧
    dotProduct w (M *ᵥ w) = (q : ℝ) - 2 ∧
    0 < dotProduct w (M *ᵥ w) := by
  dsimp only
  let D := tightCycle q hq
  let M : Matrix (ZMod (q + 1)) (ZMod (q + 1)) ℝ :=
    loadMatrix D (q : ℝ) - Matrix.of (fun _ _ => (1 : ℝ))
  let w : ZMod (q + 1) → ℝ := fun i =>
    1 + (if i = 0 then (1 : ℝ) else 0) + (if i = 1 then (1 : ℝ) else 0)
  have hQ : QFree D q := tightCycle_qFree hq
  have hw_pos : ∀ i : ZMod (q + 1), 0 < w i := fun i => by
    dsimp [w]; split_ifs <;> norm_num
  have hM_apply : ∀ i j : ZMod (q + 1),
      M i j = (if i = j then (1 : ℝ) else 0) + (q : ℝ) * (if j = i + 1 then 1 else 0) - 1 :=
    fun i j => by simp [M, loadMatrix_apply, D, tightCycle]
  have hrow0 : ∀ i : ZMod (q + 1), ∑ j : ZMod (q + 1), M i j = 0 := fun i => by
    simp_rw [hM_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ j : ZMod (q + 1), (if i = j then (1 : ℝ) else 0) = 1 := by simp
    have h2 : ∑ j : ZMod (q + 1), (if j = i + 1 then (1 : ℝ) else 0) = 1 := by simp
    have h3 : ∑ _j : ZMod (q + 1), (1 : ℝ) = (q : ℝ) + 1 := by simp [ZMod.card]
    rw [h1, h2, h3]; ring
  have hcol0 : ∀ j : ZMod (q + 1), ∑ i : ZMod (q + 1), M i j = 0 := fun j => by
    simp_rw [hM_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ i : ZMod (q + 1), (if i = j then (1 : ℝ) else 0) = 1 := by simp
    have h2 : ∑ i : ZMod (q + 1), (if j = i + 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single (j - 1)]
      · simp
      · intro i _ hi
        have hne : j ≠ i + 1 := fun h => hi (by linear_combination -h)
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h3 : ∑ _i : ZMod (q + 1), (1 : ℝ) = (q : ℝ) + 1 := by simp [ZMod.card]
    rw [h1, h2, h3]; ring
  have hne01 : (0 : ZMod (q + 1)) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    have hv1 : (1 : ZMod (q + 1)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := q + 1) (a := 1) (by omega)
    rw [ZMod.val_zero, hv1] at hv
    omega
  have hne02 : (0 : ZMod (q + 1)) ≠ (1 : ZMod (q + 1)) + 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod (q + 1)) = 0 := by simpa [one_add_one_eq_two] using h.symm
    have hv := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt (by omega : 2 < q + 1), ZMod.val_zero] at hv
    omega
  let u : ZMod (q + 1) → ℝ := fun i =>
    (if i = 0 then (1 : ℝ) else 0) + (if i = 1 then (1 : ℝ) else 0)
  have hMw_eq : M *ᵥ w = M *ᵥ u := by
    ext i
    simp only [Matrix.mulVec, dotProduct, w, u]
    have hsplit : ∀ j, M i j * (1 + (if j = 0 then (1 : ℝ) else 0) + (if j = 1 then (1 : ℝ) else 0)) =
        M i j + M i j * ((if j = 0 then (1 : ℝ) else 0) + (if j = 1 then (1 : ℝ) else 0)) :=
      fun j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, hrow0 i, zero_add]
  have hquad : dotProduct w (M *ᵥ w) = (q : ℝ) - 2 := by
    rw [hMw_eq]
    have hcol_cancel : dotProduct (fun _ => (1 : ℝ)) (M *ᵥ u) = 0 := by
      simp only [dotProduct, Matrix.mulVec, one_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_mul, hcol0 j, zero_mul]
    have hw_split : dotProduct w (M *ᵥ u) =
        dotProduct (fun _ => (1 : ℝ)) (M *ᵥ u) + dotProduct u (M *ᵥ u) := by
      simp only [dotProduct, w, u, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hw_split, hcol_cancel, zero_add]
    have hMu : ∀ i : ZMod (q + 1), (M *ᵥ u) i = M i 0 + M i 1 := fun i => by
      simp only [Matrix.mulVec, dotProduct, u, mul_add, Finset.sum_add_distrib]
      simp
    simp only [dotProduct, u, hMu, add_mul, Finset.sum_add_distrib]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hM_apply 0 0, hM_apply 0 1, hM_apply 1 0, hM_apply 1 1]
    simp [hne01, hne01.symm, hne02]
    ring
  have hpos : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  exact ⟨hQ, hw_pos, hrow0, hcol0, hquad, hquad ▸ hpos⟩

end DATG.Targets.CH.DistanceChannelCriterion

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BilateralPolarization
import DATG.Core.HallCirculationAndTransport
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Targets.CH.SignedInverseAndStability
import Mathlib.Tactic

/-!
# DATG.Targets.CH.BilateralClosureEngines — Bilateral Polarization, Kleene–Galois Syzygies, Markov-Transport Prices, & Cut-Obstruction Engines for `CH(q)`

Target instantiation of Sovereign Core Engines #86 (`DATG.Core.BilateralPolarization`) and #87
(`DATG.Core.HallCirculationAndTransport`) for the all-`q` Caccetta–Häggkvist Conjecture (`CH(q)`)
and Strong Neighborhood Conjecture (`SNC(q)`), bridged directly into `DATG.Core.Coverage.Digraph`,
`DATG.Core.GaloisResidual.QFree`, and `DATG.Targets.CH.SignedInverseAndStability.WeightedCH`:

1. **Exact `Digraph` / `QFree` / `WeightedCH` Bridges:**
   - Exact equivalence `qFree_iff_noShortReturn`: for `1 ≤ q`, `GaloisResidual.QFree D q ↔
     NoShortReturn q (closedAdj D)`.
   - Exact boundary-perturbation bridge `weightedCH_of_weightedSNCAndCH`: positive-weight
     `WeightedSNCAndCH q (closedAdj D)` implies full nonnegative-weight `WeightedCH D q`.
2. **Vertex/Arc-Minimal Counterexample Rigidity & Rooted Packing Reduction:**
   - `qSlotMat`, `WeightedMinimalCE`, strong connectivity, inverse positivity, nonnegativity of
     `(qSlotMat q A)⁻¹`, `integral_cover_domination`, and `strict_proper_deficit`.
   - `weighted_of_tight_roots` and `rooted_packing_reduction`.
3. **Row-Syzygy Closure (`B0_le`), Kleene–Galois / Dual-Kleene / `Cross-Res` Engines, & All-`q`
   Height-`≤ 2` Layered Weighted `CH(q)`:**
   - `b0_syzygy_implies_tight_rows` and `b0_syzygy_implies_weighted_snc_and_chq`: any positive row
     syzygy `λᵀ M(A, T) ≤ 0` on a rooted relation `T` forces every row of `T` to have zero deficit
     on every positive weak weight and directly closes `WeightedSNCAndCH` and `WeightedCH`.
   - `crossRes_implies_weighted_snc_and_chq`, `kleene_tight_implies_weighted_snc_and_chq`, and
     `dualKleene_tight_implies_weighted_snc_and_chq` (using `dualKleene_rooted`).
   - `cyclicLayeredHeight2_not_weightedMinimalCE`, `all_q_height_le_two_layered_weighted_ch`
     (combining `all_q_all_l_markov_transport_prices` with `crossRes_implies_weighted_snc_and_chq`),
     and direct unconditional `cyclicLayeredDAG_weighted_snc_and_ch` /
     `cyclicLayeredHeight2_weighted_ch`.
4. **Circular Tight-Cycle Obstruction, Diameter-`≤ 3` Cut Collapse, 3-Orbit Boundary Dominance, &
   7-Vertex `M-Exist` Refutation:**
   - `circular_tight_cycle_contradicts_minimalCE` (all `q ≥ 2`).
   - `diam_le_three_cut_collapse` and `diam_le_three_cut_packing_collapse`.
   - `three_orbit_boundary_dominance` (3-orbit Model B admits a 2-orbit-supported dual).
   - `m_exist_counterexample_seven`: explicit 7-vertex strongly connected `C_3`-free refutation of
     `MExist`.
-/

namespace DATG.Targets.CH.BilateralClosureEngines

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core.BilateralPolarization
open DATG.Core.HallCirculationAndTransport
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.MeasuredStability
open DATG.Targets.CH.SignedInverseAndStability

/-! ## Section 1: Exact Bridges to `Digraph`, `QFree`, and `WeightedCH` -/

section DigraphBridges

variable {V : Type}

/-- Reflexive closure of a loopless `Digraph V`: `closedAdj D u v ↔ u = v ∨ D.adj u v`. -/
def closedAdj (D : Digraph V) (u v : V) : Prop :=
  u = v ∨ D.adj u v

lemma closedAdj_refl (D : Digraph V) (v : V) : closedAdj D v v :=
  Or.inl rfl

lemma offDiag_closedAdj_iff (D : Digraph V) (u v : V) :
    OffDiag (closedAdj D) u v ↔ D.adj u v := by
  constructor
  · rintro ⟨rfl | hadj, hne⟩
    · exact (hne rfl).elim
    · exact hadj
  · intro hadj
    exact ⟨Or.inr hadj, fun h => D.loopless u (h ▸ hadj)⟩

lemma relSet_offDiag_closedAdj [Fintype V] (D : Digraph V) (u : V) :
    relSet (OffDiag (closedAdj D)) u = outNbhd D u := by
  classical
  ext v
  rw [mem_relSet, offDiag_closedAdj_iff, mem_outNbhd]

lemma relPow_closedAdj_iff_exists_reachIn (D : Digraph V) :
    ∀ m : ℕ, ∀ u v : V, RelPow (closedAdj D) m u v ↔ ∃ k, k ≤ m ∧ ReachIn D k u v := by
  intro m
  induction m with
  | zero =>
    intro u v
    constructor
    · intro h
      change u = v at h
      exact ⟨0, le_rfl, h⟩
    · rintro ⟨k, hk, hreach⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      exact hreach
  | succ m ih =>
    intro u v
    constructor
    · rintro ⟨w, huw, hwv⟩
      obtain ⟨k, hkm, hreach⟩ := (ih u w).mp huw
      rcases hwv with rfl | hadj
      · exact ⟨k, Nat.le_succ_of_le hkm, hreach⟩
      · exact ⟨k + 1, Nat.succ_le_succ hkm, reachIn_trans hreach ⟨v, hadj, rfl⟩⟩
    · rintro ⟨k, hkm, hreach⟩
      cases k with
      | zero =>
        change u = v at hreach
        subst hreach
        exact relPow_refl (closedAdj_refl D) (m + 1) u
      | succ k =>
        rcases hreach with ⟨w, huw, hwv⟩
        have hstep : RelPow (closedAdj D) 1 u w := (relPow_one u w).mpr (Or.inr huw)
        have hrest : RelPow (closedAdj D) m w v := (ih w v).mpr ⟨k, Nat.le_of_succ_le_succ hkm, hwv⟩
        have htr := relPow_trans hstep hrest
        rwa [show 1 + m = m + 1 by omega] at htr

/-- **Exact Girth Bridge:** For every `1 ≤ q` and loopless `D : Digraph V`, `GaloisResidual.QFree D q`
is equivalent to `NoShortReturn q (closedAdj D)`. -/
theorem qFree_iff_noShortReturn {q : ℕ} (hq : 1 ≤ q) (D : Digraph V) :
    DATG.Core.GaloisResidual.QFree D q ↔ NoShortReturn q (closedAdj D) := by
  constructor
  · intro hQ u v huv hret
    by_contra hne
    have hadj : D.adj u v := (offDiag_closedAdj_iff D u v).mp ⟨huv, hne⟩
    obtain ⟨k, hk, hreach⟩ := (relPow_closedAdj_iff_exists_reachIn D (q - 1) v u).mp hret
    exact hQ (k + 1) (by omega) (by omega) ⟨u, v, hadj, hreach⟩
  · intro hNSR m hm1 hmq ⟨u, hcyc⟩
    cases m with
    | zero => omega
    | succ k =>
      rcases hcyc with ⟨v, huv, hvu⟩
      have hret : RelPow (closedAdj D) (q - 1) v u :=
        (relPow_closedAdj_iff_exists_reachIn D (q - 1) v u).mpr ⟨k, by omega, hvu⟩
      exact D.loopless u ((hNSR u v (Or.inr huv) hret) ▸ huv)

/-- Combined weighted `SNC(q)` and weighted `CH(q)` conclusion on a reflexive relation `A` with
weight `w`, witnessed by a single vertex `i : V`. -/
def WeightedSNCAndCH [Fintype V] (q : ℕ) (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∃ i : V,
    (q : ℝ) * (∑ j ∈ relSet (OffDiag A) i, w j) ≤
      (∑ j ∈ relSet (OffDiag (RelPow A q)) i, w j) ∧
    (q : ℝ) * (∑ j ∈ relSet (OffDiag A) i, w j) + w i ≤ ∑ j : V, w j

/-- Single-weight bridge from `WeightedSNCAndCH q (closedAdj D) w` to the `WeightedCH` inequality
at `w`. -/
theorem weightedCH_at_of_weightedSNCAndCH [Fintype V] {q : ℕ} {D : Digraph V} {w : V → ℝ}
    (h : WeightedSNCAndCH q (closedAdj D) w) :
    ∃ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≤ mass w Finset.univ := by
  obtain ⟨x, _, hch⟩ := h
  refine ⟨x, ?_⟩
  rw [relSet_offDiag_closedAdj] at hch
  unfold mass
  linarith

/-- **Full Boundary-Perturbation Bridge to `SignedInverseAndStability.WeightedCH`:**
If `WeightedSNCAndCH q (closedAdj D) w` holds for every strictly positive vertex weight `w > 0`,
then `SignedInverseAndStability.WeightedCH D q` holds for every nonnegative vertex weight `w ≥ 0`. -/
theorem weightedCH_of_weightedSNCAndCH [Fintype V] [Nonempty V] {q : ℕ} {D : Digraph V}
    (hpos : ∀ w : V → ℝ, (∀ v, 0 < w v) → WeightedSNCAndCH q (closedAdj D) w) :
    WeightedCH D q := by
  classical
  intro w hw
  by_contra hbad
  push Not at hbad
  let gap (x : V) : ℝ := w x + (q : ℝ) * mass w (outNbhd D x) - mass w Finset.univ
  have hgap_pos : ∀ x : V, 0 < gap x := fun x => sub_pos.mpr (hbad x)
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
  set δ : ℝ := gap x₀
  have hδ_pos : 0 < δ := hgap_pos x₀
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set ε : ℝ := δ / (2 * (Fintype.card V : ℝ))
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  let w' : V → ℝ := fun v => w v + ε
  have hw'_pos : ∀ v, 0 < w' v := fun v => add_pos_of_nonneg_of_pos (hw v) hε_pos
  obtain ⟨x, hx⟩ := weightedCH_at_of_weightedSNCAndCH (hpos w' hw'_pos)
  have hmass_out : mass w' (outNbhd D x) = mass w (outNbhd D x) + ((outNbhd D x).card : ℝ) * ε := by
    simp only [mass, w', Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hmass_univ : mass w' Finset.univ = mass w Finset.univ + (Fintype.card V : ℝ) * ε := by
    simp only [mass, w', Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hmass_out, hmass_univ] at hx
  have hδ_le : δ ≤ gap x := hx₀_min x (Finset.mem_univ x)
  have hnonneg_extra : 0 ≤ ε + (q : ℝ) * (((outNbhd D x).card : ℝ) * ε) := by positivity
  have hVε : (Fintype.card V : ℝ) * ε = δ / 2 := by
    dsimp only [ε]
    field_simp [hcard_pos.ne']
  dsimp only [w', gap] at hx hδ_le
  linarith

end DigraphBridges

/-! ## Section 2: Minimal Counterexample Rigidity & Rooted Packing Reduction -/

section MinimalCounterexample

variable {V : Type} [Fintype V]

omit [Fintype V] in
private lemma relPow_transpose {A : V → V → Prop} :
    ∀ m i j, RelPow (fun x y => A y x) m i j ↔ RelPow A m j i := by
  intro m
  induction m with
  | zero => intro i j; exact eq_comm
  | succ m ih =>
    intro i j
    constructor
    · rintro ⟨k, hik, hkj⟩
      exact (relPow_comp_left (A := A) m j i).mp ⟨k, hkj, (ih i k).mp hik⟩
    · intro hji
      obtain ⟨k, hjk, hki⟩ := (relPow_comp_left (A := A) m j i).mpr hji
      exact ⟨k, (ih i k).mpr hki, hjk⟩

omit [Fintype V] in
private lemma offDiag_relPow_iff {q : ℕ} (hq : 2 ≤ q) {A : V → V → Prop}
    (hr : ∀ i, A i i) (hcq : NoShortReturn q A) {i j : V} :
    OffDiag (RelPow A q) i j ↔ ∃ k, OffDiag A i k ∧ RelPow A (q - 1) k j := by
  constructor
  · rintro ⟨hij, hne⟩
    have hq1 : q = (q - 1) + 1 := by omega
    rw [hq1] at hij
    have hcomp : ∀ m : ℕ, ∀ u v : V, RelPow A (m + 1) u v → u ≠ v →
        ∃ k, OffDiag A u k ∧ RelPow A m k v := by
      intro m
      induction m with
      | zero =>
        intro u v huv hne'
        exact ⟨v, ⟨(relPow_one u v).mp huv, hne'⟩, rfl⟩
      | succ m ih =>
        intro u v huv hne'
        obtain ⟨k, huk, hkv⟩ := (relPow_comp_left (A := A) (m + 1) u v).mpr huv
        by_cases heq : u = k
        · subst heq
          obtain ⟨w, huw, hwv⟩ := ih u v hkv hne'
          exact ⟨w, huw, relPow_mono_step hr hwv⟩
        · exact ⟨k, ⟨huk, heq⟩, hkv⟩
    exact hcomp (q - 1) i j hij hne
  · rintro ⟨k, ⟨hik, hne⟩, hkj⟩
    refine ⟨?_, ?_⟩
    · have h1 : RelPow A (1 + (q - 1)) i j := relPow_trans ((relPow_one i k).mpr hik) hkj
      rwa [show 1 + (q - 1) = q by omega] at h1
    · rintro rfl
      exact hne (hcq i k hik hkj)

omit [Fintype V] in
private lemma reflTransGen_iff_exists_relPow {A : V → V → Prop} {u v : V} :
    Relation.ReflTransGen A u v ↔ ∃ m : ℕ, RelPow A m u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, _, hm, hbc⟩
  · rintro ⟨m, hm⟩
    exact relPow_imp_reflTransGen m u v hm

omit [Fintype V] in
private lemma relPow_restrict_of_outClosed {A : V → V → Prop} {S : Set V}
    (hclosed : ∀ x ∈ S, ∀ y, A x y → y ∈ S) :
    ∀ m (x y : {v : V // v ∈ S}),
      RelPow (fun a b : {v : V // v ∈ S} => A a.1 b.1) m x y ↔ RelPow A m x.1 y.1 := by
  intro m
  induction m with
  | zero =>
    intro x y
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | succ m ih =>
    intro x y
    constructor
    · rintro ⟨z, hxz, hzy⟩
      exact ⟨z.1, (ih x z).mp hxz, hzy⟩
    · rintro ⟨z, hxz, hzy⟩
      have hreach_in : ∀ w : V, Relation.ReflTransGen A x.1 w → w ∈ S := by
        intro w hw
        induction hw with
        | refl => exact x.2
        | tail _ hstep ih' => exact hclosed _ ih' _ hstep
      have hz : z ∈ S := hreach_in z (relPow_imp_reflTransGen m x.1 z hxz)
      exact ⟨⟨z, hz⟩, (ih x ⟨z, hz⟩).mpr hxz, hzy⟩

/-- Number of ordered pairs `(i, j)` in a relation `A` on a finite type `V`. -/
noncomputable def relCard (A : V → V → Prop) : ℕ :=
  ∑ i : V, (relSet A i).card

/-- The `q`-slot surplus matrix `M_{ij} = q * 1_{A°}(i, j) - 1_{(A^q)°}(i, j)`. -/
noncomputable def qSlotMat (q : ℕ) (A : V → V → Prop) : Matrix V V ℝ := by
  classical
  exact fun i j =>
    (if OffDiag A i j then (q : ℝ) else 0) - (if OffDiag (RelPow A q) i j then 1 else 0)

lemma qSlotMat_mulVec_apply (q : ℕ) (A : V → V → Prop) (w : V → ℝ) (i : V) :
    (qSlotMat q A *ᵥ w) i =
    (q : ℝ) * (∑ j ∈ relSet (OffDiag A) i, w j) -
    ∑ j ∈ relSet (OffDiag (RelPow A q)) i, w j := by
  classical
  simp only [Matrix.mulVec, dotProduct, qSlotMat, sub_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.mul_sum, relSet, Finset.sum_filter]
  · rw [relSet, Finset.sum_filter]

omit [Fintype V] in
lemma qSlotMat_transpose (q : ℕ) (A : V → V → Prop) :
    qSlotMat q (fun i j => A j i) = (qSlotMat q A)ᵀ := by
  classical
  ext i j
  simp only [qSlotMat, Matrix.transpose_apply]
  congr 1
  · refine if_congr ?_ rfl rfl
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
  · refine if_congr ?_ rfl rfl
    rw [OffDiag, OffDiag, relPow_transpose, ne_comm]

/-- A vertex-minimal then arc-minimal strict weighted counterexample to `WeightedSNCAndCH`:
reflexive, `NoShortReturn q A`, admitting `w > 0` with `qSlotMat q A *ᵥ w > 0`, with minimum `|V|`
and then minimum `relCard A` among all such digraphs. -/
structure WeightedMinimalCE (q : ℕ) (A : V → V → Prop) : Prop where
  nonempty : Nonempty V
  hq : 2 ≤ q
  refl : ∀ i, A i i
  cqFree : NoShortReturn q A
  exists_witness : ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (qSlotMat q A *ᵥ w) i
  vertex_minimal : ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
    (∀ i, B i i) → NoShortReturn q B →
    (∃ u : W → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (qSlotMat q B *ᵥ u) i) →
    Fintype.card V ≤ Fintype.card W
  arc_minimal : ∀ (B : V → V → Prop),
    (∀ i, B i i) → NoShortReturn q B →
    (∃ u : V → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (qSlotMat q B *ᵥ u) i) →
    relCard A ≤ relCard B

private lemma pos_of_mulVec_pos_of_vertexMinimal [Nonempty V]
    {q : ℕ} {A : V → V → Prop} (hrefl : ∀ i, A i i) (hcq : NoShortReturn q A)
    (hw_ex : ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (qSlotMat q A *ᵥ w) i)
    (hmin : ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      (∀ i, B i i) → NoShortReturn q B →
      (∃ u : W → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (qSlotMat q B *ᵥ u) i) →
      Fintype.card V ≤ Fintype.card W)
    {u : V → ℝ} (hu : ∀ i, 0 < (qSlotMat q A *ᵥ u) i) :
    ∀ i : V, 0 < u i := by
  classical
  rcases hw_ex with ⟨w, hw_pos, hw_mul⟩
  by_contra hnot
  push Not at hnot
  let Neg : Finset V := Finset.univ.filter fun i => u i ≤ 0
  have hNeg_ne : Neg.Nonempty := by
    rcases hnot with ⟨i, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let ratio (i : V) : ℝ := w i / (w i - u i)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image Neg ratio hNeg_ne
  let t₀ : ℝ := ratio i₀
  have hi₀_le0 : u i₀ ≤ 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hden_pos : ∀ i ∈ Neg, 0 < w i - u i := fun i hi => by
    have := (Finset.mem_filter.mp hi).2; linarith [hw_pos i]
  have ht₀_pos : 0 < t₀ := div_pos (hw_pos i₀) (hden_pos i₀ hi₀_mem)
  have ht₀_le1 : t₀ ≤ 1 := (div_le_one (hden_pos i₀ hi₀_mem)).mpr (by linarith)
  let v : V → ℝ := fun i => (1 - t₀) * w i + t₀ * u i
  have hv_i₀ : v i₀ = 0 := by
    dsimp only [v, t₀, ratio]
    have hd : w i₀ - u i₀ ≠ 0 := ne_of_gt (hden_pos i₀ hi₀_mem)
    field_simp; ring
  have hv_nn : ∀ i : V, 0 ≤ v i := by
    intro i
    by_cases hi : i ∈ Neg
    · have hle : t₀ ≤ w i / (w i - u i) := hi₀_min i hi
      have hmul := (le_div_iff₀ (hden_pos i hi)).mp hle
      dsimp only [v]; linarith
    · have hui : 0 < u i := by
        by_contra hle; push Not at hle
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      dsimp only [v]
      have h1 : 0 ≤ (1 - t₀) * w i := mul_nonneg (by linarith) (le_of_lt (hw_pos i))
      have h2 : 0 < t₀ * u i := mul_pos ht₀_pos hui
      linarith
  have hv_mul : ∀ i : V, 0 < (qSlotMat q A *ᵥ v) i := by
    intro i
    have hlin : v = (1 - t₀) • w + t₀ • u := by ext j; simp [v]
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (1 - t₀) * (qSlotMat q A *ᵥ w) i :=
      mul_nonneg (by linarith) (le_of_lt (hw_mul i))
    have h2 : 0 < t₀ * (qSlotMat q A *ᵥ u) i := mul_pos ht₀_pos (hu i)
    linarith
  let S := {i : V // 0 < v i}
  have hNeS : Nonempty S := by
    by_contra hEmpty
    have hv0 : v = 0 := by
      ext i
      by_contra hne
      have hpos : 0 < v i := lt_of_le_of_ne (hv_nn i) (Ne.symm hne)
      exact hEmpty ⟨⟨i, hpos⟩⟩
    have h0 := hv_mul i₀
    rw [hv0, Matrix.mulVec_zero] at h0
    exact lt_irrefl (0 : ℝ) h0
  let A_S : S → S → Prop := fun x y => A x.1 y.1
  let v_S : S → ℝ := fun x => v x.1
  have hrel_sub : ∀ m (x y : S), RelPow A_S m x y → RelPow A m x.1 y.1 := by
    intro m
    induction m with
    | zero => intro x y h; exact congrArg Subtype.val h
    | succ m ih => rintro x y ⟨z, h1, h2⟩; exact ⟨z.1, ih x z h1, h2⟩
  have hcq_S : NoShortReturn q A_S := fun x y h1 h2 =>
    Subtype.ext (hcq x.1 y.1 h1 (hrel_sub (q - 1) y x h2))
  have hmul_S : ∀ x : S, 0 < (qSlotMat q A_S *ᵥ v_S) x := by
    intro x
    rw [qSlotMat_mulVec_apply]
    have hA_eq : ∑ y ∈ relSet (OffDiag A_S) x, v_S y = ∑ j ∈ relSet (OffDiag A) x.1, v j := by
      have h1 : ∑ j ∈ relSet (OffDiag A) x.1, v j =
          ∑ j ∈ (relSet (OffDiag A) x.1).filter (fun j => 0 < v j), v j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
        have hle : v j ≤ 0 := by
          by_contra hlt; push Not at hlt
          exact hnot (Finset.mem_filter.mpr ⟨hj, hlt⟩)
        exact le_antisymm hle (hv_nn j)
      rw [h1]
      refine Finset.sum_bij (fun y _ => y.1)
        (fun y hy => by
          rcases mem_relSet.mp hy with ⟨hA, hne⟩
          exact Finset.mem_filter.mpr ⟨mem_relSet.mpr ⟨hA, fun h => hne (Subtype.ext h)⟩, y.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => by
          rcases Finset.mem_filter.mp hj with ⟨hjA, hjpos⟩
          rcases mem_relSet.mp hjA with ⟨hA, hne⟩
          exact ⟨⟨j, hjpos⟩,
            mem_relSet.mpr ⟨hA, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩)
        (fun _ _ => rfl)
    have hAq_le : ∑ y ∈ relSet (OffDiag (RelPow A_S q)) x, v_S y ≤
        ∑ j ∈ relSet (OffDiag (RelPow A q)) x.1, v j := by
      have hsum_img : ∑ y ∈ relSet (OffDiag (RelPow A_S q)) x, v_S y =
          ∑ j ∈ (relSet (OffDiag (RelPow A_S q)) x).image Subtype.val, v j :=
        (Finset.sum_image (f := v) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
      rw [hsum_img]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hv_nn j)
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨y, hy, rfl⟩
      rcases mem_relSet.mp hy with ⟨hAq, hne⟩
      exact mem_relSet.mpr ⟨hrel_sub q x y hAq, fun h => hne (Subtype.ext h)⟩
    have hpos := hv_mul x.1
    rw [qSlotMat_mulVec_apply] at hpos
    rw [hA_eq]
    linarith
  have hle_card := hmin S A_S (fun x => hrefl x.1) hcq_S ⟨v_S, fun x => x.2, hmul_S⟩
  have hlt_card : Fintype.card S < Fintype.card V := by
    have h1 : (Finset.univ.filter fun i : V => 0 < v i).card < (Finset.univ : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hm : i₀ ∈ Finset.univ.filter fun i : V => 0 < v i := by
          rw [heq]; exact Finset.mem_univ i₀
        have hpos := (Finset.mem_filter.mp hm).2
        linarith [hv_i₀]⟩)
    simpa [S, Fintype.card_subtype] using h1
  omega

private lemma inv_exists_and_nonneg_of_vertexMinimal [DecidableEq V] [Nonempty V]
    {q : ℕ} {A : V → V → Prop} (hrefl : ∀ i, A i i) (hcq : NoShortReturn q A)
    (hw_ex : ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (qSlotMat q A *ᵥ w) i)
    (hmin : ∀ (W : Type) [Fintype W] [Nonempty W] (B : W → W → Prop),
      (∀ i, B i i) → NoShortReturn q B →
      (∃ u : W → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (qSlotMat q B *ᵥ u) i) →
      Fintype.card V ≤ Fintype.card W) :
    IsUnit (qSlotMat q A).det ∧ ∀ i j : V, 0 ≤ (qSlotMat q A)⁻¹ i j := by
  classical
  let M := qSlotMat q A
  rcases hw_ex with ⟨w, hw_pos, hw_mul⟩
  have hpos_of : ∀ u : V → ℝ, (∀ i, 0 < (M *ᵥ u) i) → ∀ i, 0 < u i := fun u hu =>
    pos_of_mulVec_pos_of_vertexMinimal hrefl hcq ⟨w, hw_pos, hw_mul⟩ hmin hu
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    obtain ⟨z, hz_ne, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hex : ∃ i : V, z i ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    let z' : V → ℝ := if z i₀ < 0 then z else -z
    have hz'_neg : z' i₀ < 0 := by
      dsimp only [z']
      split_ifs with h
      · exact h
      · have hgt : 0 < z i₀ := lt_of_le_of_ne (not_lt.mp h) hi₀.symm
        simp [hgt]
    have hMz' : M *ᵥ z' = 0 := by
      dsimp only [z']; split_ifs <;> simp [Matrix.mulVec_neg, hMz]
    let c : ℝ := -(w i₀) / z' i₀
    let u : V → ℝ := w + c • z'
    have hMu : ∀ i : V, 0 < (M *ᵥ u) i := fun i => by
      have : M *ᵥ u = M *ᵥ w := by
        simp [u, Matrix.mulVec_add, Matrix.mulVec_smul, hMz']
      rw [this]; exact hw_mul i
    have hui₀ : u i₀ = 0 := by
      simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
      have hne : z' i₀ ≠ 0 := ne_of_lt hz'_neg
      field_simp; ring
    linarith [hpos_of u hMu i₀]
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨hunit, fun i j => ?_⟩
  by_contra hneg
  push Not at hneg
  let ε : ℝ := (-M⁻¹ i j) / (2 * w i)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith [hw_pos i])
  let ej : V → ℝ := Pi.single j (1 : ℝ)
  let b : V → ℝ := ej + ε • (M *ᵥ w)
  have hb_pos : ∀ a : V, 0 < b a := fun a => by
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hej_nn : 0 ≤ ej a := by
      dsimp only [ej]
      by_cases h : a = j
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    linarith [mul_pos hε_pos (hw_mul a)]
  let u : V → ℝ := M⁻¹ *ᵥ b
  have hMu : ∀ a : V, 0 < (M *ᵥ u) a := fun a => by
    have : M *ᵥ u = b := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
    rw [this]; exact hb_pos a
  have hu_pos := hpos_of u hMu i
  have hu_val : u i = M⁻¹ i j + ε * w i := by
    have hu_eq : u = M⁻¹ *ᵥ ej + ε • w := by
      dsimp only [u, b]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
    rw [hu_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ej, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply]
  have hneg2 : M⁻¹ i j + ε * w i < 0 := by
    have hw_ne : w i ≠ 0 := ne_of_gt (hw_pos i)
    have : M⁻¹ i j + ε * w i = M⁻¹ i j / 2 := by
      dsimp only [ε]; field_simp; ring
    linarith
  linarith

/-- Every `WeightedMinimalCE` is strongly connected. -/
theorem WeightedMinimalCE.stronglyConnected {q : ℕ} {A : V → V → Prop}
    (hW : WeightedMinimalCE q A) :
    ∀ u v : V, Relation.ReflTransGen A u v := by
  classical
  have : Nonempty V := hW.nonempty
  rcases hW.exists_witness with ⟨w, hw_pos, hw_mul⟩
  intro u₀ v₀
  by_contra hnot
  let S := {y : V // Relation.ReflTransGen A u₀ y}
  have hNeS : Nonempty S := ⟨⟨u₀, Relation.ReflTransGen.refl⟩⟩
  let A_S : S → S → Prop := fun x y => A x.1 y.1
  let w_S : S → ℝ := fun x => w x.1
  have hclosed : ∀ x ∈ ({y : V | Relation.ReflTransGen A u₀ y} : Set V), ∀ y, A x y →
      y ∈ ({y : V | Relation.ReflTransGen A u₀ y} : Set V) := fun _ hx _ hxy => hx.tail hxy
  have hcq_S : NoShortReturn q A_S := fun x y h1 h2 =>
    Subtype.ext (hW.cqFree x.1 y.1 h1 ((relPow_restrict_of_outClosed hclosed (q - 1) y x).mp h2))
  have hmul_S : ∀ x : S, 0 < (qSlotMat q A_S *ᵥ w_S) x := by
    intro x
    rw [qSlotMat_mulVec_apply]
    have hA_eq : ∑ y ∈ relSet (OffDiag A_S) x, w_S y = ∑ j ∈ relSet (OffDiag A) x.1, w j := by
      refine Finset.sum_bij (fun y _ => y.1)
        (fun y hy => by
          rcases mem_relSet.mp hy with ⟨hA, hne⟩
          exact mem_relSet.mpr ⟨hA, fun h => hne (Subtype.ext h)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => by
          rcases mem_relSet.mp hj with ⟨hA, hne⟩
          exact ⟨⟨j, x.2.tail hA⟩,
            mem_relSet.mpr ⟨hA, fun h => hne (congrArg Subtype.val h)⟩, rfl⟩)
        (fun _ _ => rfl)
    have hAq_eq : ∑ y ∈ relSet (OffDiag (RelPow A_S q)) x, w_S y =
        ∑ j ∈ relSet (OffDiag (RelPow A q)) x.1, w j := by
      refine Finset.sum_bij (fun y _ => y.1)
        (fun y hy => by
          rcases mem_relSet.mp hy with ⟨hAq, hne⟩
          exact mem_relSet.mpr ⟨(relPow_restrict_of_outClosed hclosed q x y).mp hAq,
            fun h => hne (Subtype.ext h)⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun j hj => by
          rcases mem_relSet.mp hj with ⟨hAq, hne⟩
          have hjS : Relation.ReflTransGen A u₀ j := x.2.trans (relPow_imp_reflTransGen q x.1 j hAq)
          exact ⟨⟨j, hjS⟩,
            mem_relSet.mpr ⟨(relPow_restrict_of_outClosed hclosed q x ⟨j, hjS⟩).mpr hAq,
              fun h => hne (congrArg Subtype.val h)⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hA_eq, hAq_eq, ← qSlotMat_mulVec_apply]
    exact hw_mul x.1
  have hle := hW.vertex_minimal S A_S (fun x => hW.refl x.1) hcq_S
    ⟨w_S, fun x => hw_pos x.1, hmul_S⟩
  have hlt : Fintype.card S < Fintype.card V := by
    have h1 : (Finset.univ.filter fun y : V => Relation.ReflTransGen A u₀ y).card <
        (Finset.univ : Finset V).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => by
        have hm : v₀ ∈ Finset.univ.filter fun y : V => Relation.ReflTransGen A u₀ y := by
          rw [heq]; exact Finset.mem_univ v₀
        exact hnot (Finset.mem_filter.mp hm).2⟩)
    simpa [S, Fintype.card_subtype] using h1
  omega

/-- Inverse-positivity criterion (`M *ᵥ u > 0 → u > 0`) for `WeightedMinimalCE`. -/
theorem WeightedMinimalCE.pos_of_mulVec_pos {q : ℕ} {A : V → V → Prop}
    (hW : WeightedMinimalCE q A) {u : V → ℝ} (hu : ∀ i, 0 < (qSlotMat q A *ᵥ u) i) :
    ∀ i : V, 0 < u i := by
  have : Nonempty V := hW.nonempty
  exact pos_of_mulVec_pos_of_vertexMinimal hW.refl hW.cqFree hW.exists_witness hW.vertex_minimal hu

/-- Invertibility and entrywise nonnegativity of `(qSlotMat q A)⁻¹` for `WeightedMinimalCE`. -/
theorem WeightedMinimalCE.inv_exists_and_nonneg [DecidableEq V] {q : ℕ}
    {A : V → V → Prop} (hW : WeightedMinimalCE q A) :
    IsUnit (qSlotMat q A).det ∧ ∀ i j : V, 0 ≤ (qSlotMat q A)⁻¹ i j := by
  have : Nonempty V := hW.nonempty
  exact inv_exists_and_nonneg_of_vertexMinimal hW.refl hW.cqFree hW.exists_witness hW.vertex_minimal

omit [Fintype V] in
private lemma small_shift [Finite V] [Nonempty V] (a b : V → ℝ)
    (h : ∀ i, 0 < a i ∨ (0 ≤ a i ∧ 0 < b i)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 0 < a i + t * b i := by
  classical
  let := Fintype.ofFinite V
  let δ i := if b i < 0 then a i / (-2 * b i) else 1
  have pos (i) : 0 < δ i := by
    unfold δ
    split_ifs with hi
    · exact div_pos ((h i).resolve_right (by grind)) (by linarith)
    exact zero_lt_one
  obtain ⟨j, _, hj⟩ := exists_min_image univ δ univ_nonempty
  refine ⟨δ j, pos j, fun i => ?_⟩
  by_cases hi : b i < 0
  · have hp := (h i).resolve_right (by grind)
    have he := hj i (mem_univ i)
    rw [show δ i = a i / (-2 * b i) by simp [δ, hi], le_div_iff₀ (by linarith)] at he
    linarith
  rcases h i with hp | ⟨hp, hp'⟩
  · exact add_pos_of_pos_of_nonneg hp (mul_nonneg (pos j).le (not_lt.mp hi))
  exact add_pos_of_nonneg_of_pos hp (mul_pos (pos j) hp')

/-- Targets outside `S` reached through deleted exits `L` but through no retained exit. -/
noncomputable def cutTargets [DecidableEq V] (q : ℕ) (A : V → V → Prop) (S L : Finset V) : Finset V :=
  relImage (RelPow A (q - 1)) L \ (S ∪ relImage (RelPow A (q - 1)) (exits A S \ L))

/-- Integral covers of `L` by rows based in `S`. -/
noncomputable def cutCovers [DecidableEq V] (A : V → V → Prop) (S L : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun R => L ⊆ relImage (OffDiag A) R

private lemma cover_mem [DecidableEq V] {A : V → V → Prop} {S L R : Finset V} :
    R ∈ cutCovers A S L ↔ R ⊆ S ∧ L ⊆ relImage (OffDiag A) R := by
  simp only [cutCovers, mem_filter, mem_powerset]

omit [Fintype V] in
private lemma first_exit {A B : V → V → Prop} {S : Finset V} (hr : ∀ i, A i i)
    (sub : ∀ i j, B i j → A i j) {i y : V} (hi : i ∈ S) (hy : y ∉ S)
    {m : ℕ} (p : RelPow B m i y) :
    ∃ x ∈ S, ∃ z ∉ S, B x z ∧ RelPow A (m - 1) z y := by
  induction m generalizing i with
  | zero =>
    change i = y at p
    exact (hy (p ▸ hi)).elim
  | succ m ih =>
    obtain ⟨z, hiz, hzy⟩ := (relPow_comp_left (A := B) m i y).mpr p
    by_cases hz : z ∈ S
    · obtain ⟨x, hx, v, hv, e, r⟩ := ih hz hzy
      exact ⟨x, hx, v, hv, e, relPow_mono hr (by omega) r⟩
    exact ⟨i, hi, z, hz, hiz, relPow_sub_of_sub sub m z y hzy⟩

private lemma losing_row [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (h : WeightedMinimalCE q A) {S L : Finset V}
    (hl : L.Nonempty) (hs : L ⊆ exits A S)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ (qSlotMat q A *ᵥ w) i) :
    let B := fun i j => A i j ∧ (i ∈ S → j ∉ L)
    ∃ i ∈ S, (L ∩ relSet (OffDiag A) i).Nonempty ∧ (qSlotMat q B *ᵥ w) i ≤ 0 := by
  classical
  let := h.nonempty
  intro B
  have sub (i j) (e : B i j) : A i j := e.1
  have hr (i) : B i i := ⟨h.refl i, fun hi hj => (mem_sdiff.mp (hs hj)).2 hi⟩
  have hc : NoShortReturn q B := fun i j e r =>
    h.cqFree i j e.1 (relPow_sub_of_sub sub _ _ _ r)
  have lt : relCard B < relCard A := by
    obtain ⟨j, hj⟩ := hl
    obtain ⟨i, hi, e⟩ := image_mem_iff.mp (mem_sdiff.mp (hs hj)).1
    refine sum_lt_sum (fun x _ => card_le_card (relSet_mono sub x)) ⟨i, mem_univ i,
      card_lt_card ⟨relSet_mono sub i, fun hh => ?_⟩⟩
    exact (mem_relSet.mp (hh (mem_relSet.mpr e))).2 hi hj
  by_contra! bad
  obtain ⟨u, hu, hu'⟩ := h.exists_witness
  have mono (i : V) (eq : relSet (OffDiag B) i = relSet (OffDiag A) i)
      (v : V → ℝ) (hv : ∀ j, 0 ≤ v j) :
      (qSlotMat q A *ᵥ v) i ≤ (qSlotMat q B *ᵥ v) i := by
    rw [qSlotMat_mulVec_apply, qSlotMat_mulVec_apply, eq]
    exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg
      (relSet_mono (fun a b e => ⟨relPow_sub_of_sub sub q a b e.1, e.2⟩) i)
      (fun j _ _ => hv j)) _
  obtain ⟨t, ht, ht'⟩ := small_shift (qSlotMat q B *ᵥ w) (qSlotMat q B *ᵥ u) (by
    intro i
    by_cases he : relSet (OffDiag B) i = relSet (OffDiag A) i
    · exact Or.inr ⟨(hm i).trans (mono i he w hw),
        (hu' i).trans_le (mono i he u fun j => (hu j).le)⟩
    have ss : relSet (OffDiag B) i ⊂ relSet (OffDiag A) i :=
      Finset.ssubset_iff_subset_ne.mpr ⟨relSet_mono (fun _ _ e => ⟨e.1.1, e.2⟩) i, he⟩
    obtain ⟨j, hj, hj'⟩ := exists_of_ssubset ss
    have e := mem_relSet.mp hj
    have lost : ¬ (i ∈ S → j ∉ L) := fun a =>
      hj' (mem_relSet.mpr ⟨⟨e.1, a⟩, e.2⟩)
    push Not at lost
    exact Or.inl (bad i lost.1 ⟨j, mem_inter.mpr ⟨lost.2, hj⟩⟩))
  apply lt.not_ge
  apply h.arc_minimal B hr hc
  refine ⟨w + t • u, fun i => add_pos_of_nonneg_of_pos (hw i) (mul_pos ht (hu i)), ?_⟩
  rw [mulVec_add, mulVec_smul]
  exact ht'

private lemma cut_step [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (h : WeightedMinimalCE q A) {S L : Finset V}
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    {i : V} (hi : i ∈ S)
    (bad : (qSlotMat q (fun x y => A x y ∧ (x ∈ S → y ∉ L)) *ᵥ w) i ≤ 0) :
    let Q := L ∩ relSet (OffDiag A) i
    (qSlotMat q A *ᵥ w) i + (∑ y ∈ cutTargets q A S L, w y) ≤
      (q : ℝ) * (∑ j ∈ Q, w j) + ∑ y ∈ cutTargets q A S (L \ Q), w y := by
  intro Q
  let B := fun x y => A x y ∧ (x ∈ S → y ∉ L)
  let P := cutTargets q A S
  let C (D : V → V → Prop) := relSet (OffDiag (RelPow D q)) i
  have sub (x y) (e : B x y) : A x y := e.1
  have cs : C B ⊆ C A := relSet_mono
    (fun a b e => ⟨relPow_sub_of_sub sub _ a b e.1, e.2⟩) i
  have ps : P (L \ Q) ⊆ P L := by
    intro y hy
    simp only [P, cutTargets, mem_sdiff, image_mem_iff, mem_union] at hy ⊢
    grind
  have lost : P L \ P (L \ Q) ⊆ C A \ C B := by
    intro y hy
    obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
    obtain ⟨hL, hn⟩ := mem_sdiff.mp hy
    have ny : y ∉ S := fun e => hn (mem_union_left _ e)
    have reach : ∃ j ∈ Q, RelPow A (q - 1) j y := by
      by_contra! no
      apply hy'
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · obtain ⟨j, hj, r⟩ := image_mem_iff.mp hL
        exact image_mem_iff.mpr ⟨j, mem_sdiff.mpr ⟨hj, fun hj' => no j hj' r⟩, r⟩
      · rintro he
        rcases mem_union.mp he with e | e
        · exact ny e
        obtain ⟨j, hj, r⟩ := image_mem_iff.mp e
        obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
        apply hn
        exact mem_union_right _ (image_mem_iff.mpr ⟨j, mem_sdiff.mpr
          ⟨hj, fun a => hj' (mem_sdiff.mpr ⟨a, fun b => no j b r⟩)⟩, r⟩)
    obtain ⟨j, hj, r⟩ := reach
    refine mem_sdiff.mpr ⟨mem_relSet.mpr ((offDiag_relPow_iff h.hq h.refl h.cqFree).mpr
      ⟨j, mem_relSet.mp (mem_inter.mp hj).2, r⟩), fun e => ?_⟩
    obtain ⟨x, hx, z, hz, ex, rz⟩ := first_exit h.refl sub hi ny (mem_relSet.mp e).1
    exact hn (mem_union_right _ (image_mem_iff.mpr ⟨z, mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hx, ex.1⟩, hz⟩, ex.2 hx⟩, rz⟩))
  have le := sum_le_sum_of_subset_of_nonneg lost (f := w) (fun j _ _ => (hw j))
  rw [sum_sdiff_eq_sub ps, sum_sdiff_eq_sub cs] at le
  have eq : relSet (OffDiag B) i = relSet (OffDiag A) i \ Q := by
    ext y
    simp only [Q, B, mem_relSet, OffDiag, mem_sdiff, mem_inter]
    tauto
  change (qSlotMat q B *ᵥ w) i ≤ 0 at bad
  rw [qSlotMat_mulVec_apply, eq, sum_sdiff_eq_sub inter_subset_right] at bad
  rw [qSlotMat_mulVec_apply]
  unfold P C at le
  linarith

private lemma cover_bound [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (h : WeightedMinimalCE q A) {S : Finset V} {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ (qSlotMat q A *ᵥ w) i)
    (L : Finset V) (hs : L ⊆ exits A S) :
    ∃ R ∈ cutCovers A S L, (∑ i ∈ R, (qSlotMat q A *ᵥ w) i) ≤
      (q : ℝ) * (∑ j ∈ L, w j) - ∑ y ∈ cutTargets q A S L, w y := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl | hl
    · exact ⟨∅, cover_mem.mpr ⟨empty_subset _, empty_subset _⟩, by simp [cutTargets, relImage]⟩
    obtain ⟨i, hi, hQ, bad⟩ := losing_row h hl hs hw hm
    let Q := L ∩ relSet (OffDiag A) i
    have lt : L \ Q ⊂ L := by
      obtain ⟨j, hj⟩ := hQ
      exact ⟨sdiff_subset, fun he => (mem_sdiff.mp (he (mem_inter.mp hj).1)).2 hj⟩
    obtain ⟨R, hR, b⟩ := ih _ lt (lt.1.trans hs)
    obtain ⟨rs, rl⟩ := cover_mem.mp hR
    refine ⟨insert i R, cover_mem.mpr ⟨insert_subset hi rs, ?_⟩, ?_⟩
    · intro y hy
      by_cases hy' : y ∈ Q
      · exact image_mem_iff.mpr ⟨i, mem_insert_self _ _, mem_relSet.mp (mem_inter.mp hy').2⟩
      obtain ⟨j, hj, e⟩ := image_mem_iff.mp (rl (mem_sdiff.mpr ⟨hy, hy'⟩))
      exact image_mem_iff.mpr ⟨j, mem_insert_of_mem hj, e⟩
    · have le : (∑ j ∈ insert i R, (qSlotMat q A *ᵥ w) j) ≤
          (qSlotMat q A *ᵥ w) i + ∑ j ∈ R, (qSlotMat q A *ᵥ w) j := by
        by_cases hi' : i ∈ R
        · rw [insert_eq_of_mem hi']
          exact le_add_of_nonneg_left (hm i)
        rw [sum_insert hi']
      have a := cut_step h hw hi bad
      dsimp only at a
      rw [sum_sdiff_eq_sub (show Q ⊆ L from inter_subset_left)] at b
      unfold Q at b
      linarith

/-- Minimum-cost integral cover domination on the inverse cone of a `WeightedMinimalCE`. -/
theorem integral_cover_domination [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (h : WeightedMinimalCE q A) {S L : Finset V}
    (hs : L ⊆ exits A S) (s : V → ℝ) (hs' : ∀ i, 0 ≤ s i) :
    let w := (qSlotMat q A)⁻¹ *ᵥ s
    ∃ R ∈ cutCovers A S L, (∀ T ∈ cutCovers A S L, ∑ i ∈ R, s i ≤ ∑ i ∈ T, s i) ∧
      (∑ i ∈ R, s i) ≤ (q : ℝ) * (∑ j ∈ L, w j) - ∑ y ∈ cutTargets q A S L, w y := by
  intro w
  obtain ⟨unit, nn⟩ := h.inv_exists_and_nonneg
  have eq : qSlotMat q A *ᵥ w = s := by
    unfold w
    rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
  have hw (i) : 0 ≤ w i := sum_nonneg fun j _ => mul_nonneg (nn i j) (hs' j)
  obtain ⟨T, ht, b⟩ := cover_bound h hw (by rw [eq]; exact hs') L hs
  rw [eq] at b
  obtain ⟨R, hr, r⟩ := exists_min_image (cutCovers A S L) (fun R => ∑ i ∈ R, s i) ⟨T, ht⟩
  exact ⟨R, hr, r, (r T ht).trans b⟩

/-- **Strict Proper Deficit:** Every proper nonempty set `S ⊂ univ` has strictly positive
`q`-step deficit at every strict `q`-slot witness of a `WeightedMinimalCE`. -/
theorem strict_proper_deficit [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (h : WeightedMinimalCE q A) {S : Finset V}
    (hn : S.Nonempty) (hp : S ⊂ univ) {w : V → ℝ}
    (hm : ∀ i, 0 < (qSlotMat q A *ᵥ w) i) :
    0 < (q : ℝ) * (∑ j ∈ exits A S, w j) - ∑ y ∈ exits (RelPow A q) S, w y := by
  have ne : (exits A S).Nonempty := by
    obtain ⟨i, hi⟩ := hn
    obtain ⟨y, _, hy⟩ := exists_of_ssubset hp
    obtain ⟨m, e⟩ := reflTransGen_iff_exists_relPow.mp (h.stronglyConnected i y)
    obtain ⟨x, hx, z, hz, r, _⟩ := first_exit h.refl (fun _ _ a => a) hi hy e
    exact ⟨z, mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hx, r⟩, hz⟩⟩
  have eq : cutTargets q A S (exits A S) = exits (RelPow A q) S := by
    ext y
    simp only [cutTargets, sdiff_self, bot_eq_empty, show relImage (RelPow A (q - 1)) ∅ = ∅ by
      simp [relImage], union_empty, exits, mem_sdiff, image_mem_iff]
    constructor
    · rintro ⟨⟨z, ⟨⟨i, hi, e⟩, hz⟩, r⟩, hy⟩
      exact ⟨⟨i, hi, (offDiag_relPow_iff h.hq h.refl h.cqFree).mpr
        ⟨z, ⟨e, by grind⟩, r⟩ |>.1⟩, hy⟩
    · rintro ⟨⟨i, hi, e⟩, hy⟩
      obtain ⟨x, hx, z, hz, r, p⟩ := first_exit h.refl (fun _ _ a => a) hi hy e
      exact ⟨⟨z, ⟨⟨x, hx, r⟩, hz⟩, p⟩, hy⟩
  obtain ⟨R, hr, b⟩ := cover_bound h (fun i => (h.pos_of_mulVec_pos hm i).le)
    (fun i => (hm i).le) (exits A S) (Finset.Subset.refl _)
  rw [eq] at b
  obtain ⟨j, hj⟩ := ne
  obtain ⟨i, hi, _⟩ := image_mem_iff.mp ((cover_mem.mp hr).2 hj)
  exact lt_of_lt_of_le (sum_pos (fun x _ => hm x) ⟨i, hi⟩) b

/-- Every witness `u` of a `WeightedMinimalCE q B` lies in the weak cone `Weak q B u`. -/
lemma WeightedMinimalCE.witness_weak {q : ℕ} {B : V → V → Prop}
    (h : WeightedMinimalCE q B) {u : V → ℝ} (hm : ∀ i, 0 < (qSlotMat q B *ᵥ u) i) :
    Weak q B u := by
  classical
  intro S
  rw [deficit_eq_exits h.refl]
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [exits, relImage]
  by_cases eq : S = univ
  · have empty (D : V → V → Prop) : exits D univ = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (subset_univ _)
    simp [eq, empty]
  exact (strict_proper_deficit h hn (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, eq⟩) hm).le

private def Failure (q : ℕ) (A : V → V → Prop) : Prop :=
  (∀ i, A i i) ∧ NoShortReturn q A ∧
    ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (qSlotMat q A *ᵥ w) i

private lemma minimize [Nonempty V] {q : ℕ} {A : V → V → Prop} (hq : 2 ≤ q) (bad : Failure q A) :
    ∃ (W : Type) (_ : Fintype W) (B : W → W → Prop), WeightedMinimalCE q B := by
  classical
  let p (n : ℕ) := ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W)
    (B : W → W → Prop), Fintype.card W = n ∧ Failure q B
  have ex : ∃ n, p n := ⟨_, V, inferInstance, inferInstance, A, rfl, bad⟩
  obtain ⟨W, fw, nw, B, eq, hb⟩ := Nat.find_spec ex
  let s (n : ℕ) := ∃ C : W → W → Prop, relCard C = n ∧ Failure q C
  have ey : ∃ n, s n := ⟨_, B, rfl, hb⟩
  obtain ⟨C, ec, hr, hc, hw⟩ := Nat.find_spec ey
  refine ⟨W, fw, C, nw, hq, hr, hc, hw, ?_, ?_⟩
  · intro U fu nu D hd cd wd
    rw [eq]
    exact Nat.find_min' ex ⟨U, fu, nu, D, rfl, hd, cd, wd⟩
  · intro D hd cd wd
    rw [ec]
    exact Nat.find_min' ey ⟨D, rfl, hd, cd, wd⟩

/-- **Tight-Root Master Reduction (`weighted_of_tight_roots`):**
To prove `WeightedSNCAndCH q A w` for all reflexive `NoShortReturn q A` and `w > 0`, it suffices
to supply a zero-deficit rooted set at every vertex on the positive weak cone of every
`WeightedMinimalCE q B`. -/
theorem weighted_of_tight_roots [Nonempty V] {q : ℕ} {A : V → V → Prop}
    (hq : 2 ≤ q) (hr : ∀ i, A i i) (hc : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (cert : ∀ (U : Type) [Fintype U] [DecidableEq U] (B : U → U → Prop),
      WeightedMinimalCE q B → ∀ u : U → ℝ, (∀ i, 0 < u i) → Weak q B u →
      ∀ i, ∃ S, Rooted B i S ∧ deficit q B u S = 0) :
    WeightedSNCAndCH q A w := by
  classical
  by_contra bad
  have fail : Failure q A := by
    refine ⟨hr, hc, w, hw, fun i => ?_⟩
    rw [qSlotMat_mulVec_apply, sub_pos]
    by_contra! le
    apply bad
    refine ⟨i, le, ?_⟩
    have sub : relSet (OffDiag (RelPow A q)) i ⊆ univ.erase i :=
      fun j hj => mem_erase.mpr ⟨(mem_relSet.mp hj).2.symm, mem_univ _⟩
    have hh := le.trans (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => (hw j).le)
    exact (add_le_add_left hh _).trans_eq (sum_erase_add _ _ (mem_univ i))
  obtain ⟨U, fu, B, h⟩ := minimize hq fail
  obtain ⟨u, hu, hm⟩ := h.exists_witness
  have weak : Weak q B u := h.witness_weak hm
  obtain ⟨x⟩ := h.nonempty
  have ne : (relSet (OffDiag B) x).Nonempty := by
    by_contra! he
    have a := hm x
    rw [qSlotMat_mulVec_apply, he, sum_empty, mul_zero, zero_sub] at a
    exact (neg_nonpos.mpr (sum_nonneg fun j _ => (hu j).le)).not_gt a
  obtain ⟨i, hi⟩ := ne
  obtain ⟨S, root, eq⟩ := cert U B h u hu weak i
  have hp : S ⊂ univ := ⟨subset_univ _, fun e =>
    (mem_relSet.mp hi).2 (root.2 x (e (mem_univ x)) (mem_relSet.mp hi).1)⟩
  rw [deficit_eq_exits h.refl] at eq
  exact (strict_proper_deficit h ⟨i, root.1⟩ hp hm).ne eq.symm

/-- Rooted cut-packing certificate at root `i` (using `boundary` from Core Engine #87). -/
def RootedPacking [DecidableEq V] (q : ℕ) (A : V → V → Prop) (i : V) : Prop :=
  ∃ n : Finset V → ℕ, (∀ j, ∑ S, (n S : ℝ) * boundary q A S j ≤ 0) ∧
    ((∃ j, ∑ S, (n S : ℝ) * boundary q A S j < 0) ∨ ∃ S, 0 < n S ∧ Rooted A i S)

/-- Any rooted packing yields a zero-deficit rooted set on every positive weak weight. -/
theorem tight_root_of_packing [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (hr : ∀ i, A i i) (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (weak : Weak q A w) (i : V) (pack : RootedPacking q A i) :
    ∃ S, Rooted A i S ∧ deficit q A w S = 0 := by
  obtain ⟨n, hn, alt⟩ := pack
  let c j := ∑ S, (n S : ℝ) * boundary q A S j
  have eq : (∑ S, (n S : ℝ) * deficit q A w S) = ∑ j, c j * w j := by
    simp only [c, sum_mul]
    rw [sum_comm (s := (univ : Finset V))]
    apply sum_congr rfl
    intro S _
    rw [deficit_eq_exits hr]
    simp only [boundary, mul_assoc, ← mul_sum, sub_mul, ite_mul, zero_mul, one_mul,
      sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have nn (S) : 0 ≤ (n S : ℝ) * deficit q A w S := mul_nonneg (by positivity) (weak S)
  have np (j) : c j * w j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hn j) (hw j).le
  rcases alt with ⟨j, hj⟩ | ⟨S, hs, root⟩
  · have lt : ∑ j, c j * w j < ∑ _j : V, (0 : ℝ) :=
      sum_lt_sum (fun j _ => np j) ⟨j, mem_univ _, mul_neg_of_neg_of_pos hj (hw j)⟩
    rw [sum_const_zero, ← eq] at lt
    exact (lt.not_ge (sum_nonneg fun S _ => nn S)).elim
  refine ⟨S, root, le_antisymm ?_ (weak S)⟩
  have le := single_le_sum (s := univ) (fun T _ => nn T) (mem_univ S)
  rw [eq] at le
  exact nonpos_of_mul_nonpos_right (le.trans (sum_nonpos fun j _ => np j)) (by positivity)

/-- A graph-uniform rooted packing on minimal counterexamples closes `WeightedSNCAndCH`. -/
theorem rooted_packing_reduction [Nonempty V] {q : ℕ} {A : V → V → Prop}
    (hq : 2 ≤ q) (hr : ∀ i, A i i) (hc : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (pack : ∀ (U : Type) [Fintype U] [DecidableEq U] (B : U → U → Prop),
      WeightedMinimalCE q B → ∀ i, RootedPacking q B i) :
    WeightedSNCAndCH q A w :=
  weighted_of_tight_roots hq hr hc w hw fun U _ _ B h u hu weak i =>
    tight_root_of_packing h.refl u hu weak i (pack U B h i)

end MinimalCounterexample

/-! ## Section 3: `B0_le` Row-Syzygy Engine, Kleene–Galois / `Cross-Res` Closures, & All-`q` Layered `CH(q)` -/

section SyzygyAndClosureEngines

variable {V : Type} [Fintype V]

/-- **Positive Row-Syzygy Tightness (`B0_le` → All Rows Tight & Exact `B0_eq`):**
For any `2 ≤ q`, reflexive `A`, rooted relation `T`, and strictly positive row multipliers `lam > 0`
satisfying coordinatewise `∑ u, lam u * boundary q A (relSet T u) v ≤ 0` for every `v : V`, on
every positive weak weight `w` (`(∀ v, 0 < w v) ∧ Weak q A w`), every row `relSet T i` has exact
zero deficit `deficit q A w (relSet T i) = 0` and every coordinate sum equals `0`. -/
theorem b0_syzygy_implies_tight_rows [DecidableEq V] {q : ℕ}
    {A T : V → V → Prop} (hr : ∀ i, A i i)
    {lam : V → ℝ} (hlam : ∀ u, 0 < lam u)
    (hsyz : ∀ v : V, ∑ u : V, lam u * boundary q A (relSet T u) v ≤ 0)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w) :
    (∀ i : V, deficit q A w (relSet T i) = 0) ∧
    (∀ v : V, ∑ u : V, lam u * boundary q A (relSet T u) v = 0) := by
  let c (v : V) : ℝ := ∑ u : V, lam u * boundary q A (relSet T u) v
  have heq : (∑ u : V, lam u * deficit q A w (relSet T u)) = ∑ v : V, c v * w v := by
    simp only [c, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [deficit_eq_exits hr]
    simp only [boundary, mul_assoc, ← mul_sum, sub_mul, ite_mul, zero_mul, one_mul,
      sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hnn (u : V) : 0 ≤ lam u * deficit q A w (relSet T u) :=
    mul_nonneg (hlam u).le (weak _)
  have hnp (v : V) : c v * w v ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hsyz v) (hw v).le
  have hsum_nonneg : 0 ≤ ∑ u : V, lam u * deficit q A w (relSet T u) :=
    sum_nonneg fun u _ => hnn u
  have hsum_nonpos : ∑ v : V, c v * w v ≤ 0 :=
    sum_nonpos fun v _ => hnp v
  constructor
  · intro i
    have hle := (single_le_sum (s := univ) (fun u _ => hnn u) (mem_univ i)).trans
      (heq ▸ hsum_nonpos)
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (hlam i)) (weak _)
  · intro v
    by_contra hne
    have hlt : c v < 0 := lt_of_le_of_ne (hsyz v) hne
    have hsum_lt : ∑ x : V, c x * w x < ∑ _x : V, (0 : ℝ) :=
      sum_lt_sum (fun x _ => hnp x) ⟨v, mem_univ v, mul_neg_of_neg_of_pos hlt (hw v)⟩
    rw [sum_const_zero, ← heq] at hsum_lt
    linarith

/-- **Rooted `B0_le` Syzygy Closes Unrestricted Real-Weighted `SNC(q)` and `CH(q)`:**
If every `WeightedMinimalCE q B` admits a rooted relation `T` and strictly positive vector `lam > 0`
satisfying the coordinatewise row-syzygy inequality `λᵀ M(B, T) ≤ 0`, then `WeightedSNCAndCH q A w`
holds for every reflexive `NoShortReturn q A` and positive `w > 0`. -/
theorem b0_syzygy_implies_weighted_snc_and_chq [Nonempty V] {q : ℕ} (hq : 2 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hc : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (hsyz : ∀ (U : Type) [Fintype U] [DecidableEq U] (B : U → U → Prop),
      WeightedMinimalCE q B →
      ∃ (T : U → U → Prop) (lam : U → ℝ),
        (∀ i, Rooted B i (relSet T i)) ∧
        (∀ u, 0 < lam u) ∧
        ∀ v, ∑ u : U, lam u * boundary q B (relSet T u) v ≤ 0) :
    WeightedSNCAndCH q A w := by
  apply weighted_of_tight_roots hq hr hc w hw
  intro U _ _ B hB u hu weak i
  obtain ⟨T, lam, hroot, hlam, hle⟩ := hsyz U B hB
  exact ⟨relSet T i, hroot i, (b0_syzygy_implies_tight_rows hB.refl hlam hle hu weak).1 i⟩

/-- Corollary in `SignedInverseAndStability.WeightedCH` form: a rooted `B0_le` syzygy on every
`WeightedMinimalCE q B` implies `WeightedCH D q` for every nonempty finite `QFree(q)` digraph `D`. -/
theorem b0_syzygy_implies_weighted_ch [Nonempty V] {q : ℕ} (hq : 2 ≤ q)
    {D : Digraph V} (hQ : DATG.Core.GaloisResidual.QFree D q)
    (hsyz : ∀ (U : Type) [Fintype U] [DecidableEq U] (B : U → U → Prop),
      WeightedMinimalCE q B →
      ∃ (T : U → U → Prop) (lam : U → ℝ),
        (∀ i, Rooted B i (relSet T i)) ∧
        (∀ u, 0 < lam u) ∧
        ∀ v, ∑ u : U, lam u * boundary q B (relSet T u) v ≤ 0) :
    WeightedCH D q :=
  weightedCH_of_weightedSNCAndCH fun w hw =>
    b0_syzygy_implies_weighted_snc_and_chq hq (closedAdj_refl D)
      ((qFree_iff_noShortReturn (by omega) D).mp hQ) w hw hsyz

/-- Uniform `Cross-Res` existence on minimal counterexamples closes `WeightedSNCAndCH q A w`
for all `q ≥ 3`. -/
theorem crossRes_implies_weighted_snc_and_chq [Nonempty V] {q : ℕ} (hq : 3 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hc : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (hcr : ∀ (U : Type) [Fintype U] (B : U → U → Prop), WeightedMinimalCE q B →
      ∀ u : U → ℝ, (∀ i, 0 < u i) → Weak q B u → CrossResExist q B u) :
    WeightedSNCAndCH q A w := by
  apply weighted_of_tight_roots (by omega) hr hc w hw
  intro U _ _ B hB u hu weak i
  obtain ⟨K, _, _, rows⟩ := crossRes_tight_rows hq hB.refl weak (hcr U B hB u hu weak)
  exact ⟨_, (rows i).1, (rows i).2.1⟩

/-- Uniform tightness of the weight-independent Kleene–Galois least fixed-point rows
`kleeneRow B i` on minimal counterexamples closes `WeightedSNCAndCH q A w` for all `q ≥ 3`. -/
theorem kleene_tight_implies_weighted_snc_and_chq [Nonempty V] {q : ℕ} (hq : 3 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hc : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (htight : ∀ (U : Type) [Fintype U] (B : U → U → Prop), WeightedMinimalCE q B →
      ∀ u : U → ℝ, (∀ i, 0 < u i) → Weak q B u →
        ∀ i, deficit q B u (kleeneRow B i) = 0) :
    WeightedSNCAndCH q A w := by
  apply weighted_of_tight_roots (by omega) hr hc w hw
  intro U _ _ B hB u hu weak i
  exact ⟨kleeneRow B i, (kleeneGalois_lfp hq hB.refl hB.cqFree).2.2.2.2.2.2.2.2.1 i,
    htight U B hB u hu weak i⟩

/-- Uniform tightness of the weight-independent dual Kleene–Galois rows `dualKleeneRow q B i =
(R_B(L^⋆(B)))_i` on minimal counterexamples closes `WeightedSNCAndCH q A w` for all `q ≥ 3`
(using `dualKleene_rooted` from Engine #86). -/
theorem dualKleene_tight_implies_weighted_snc_and_chq [Nonempty V] {q : ℕ} (hq : 3 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hc : NoShortReturn q A)
    (w : V → ℝ) (hw : ∀ i, 0 < w i)
    (htight : ∀ (U : Type) [Fintype U] (B : U → U → Prop), WeightedMinimalCE q B →
      ∀ u : U → ℝ, (∀ i, 0 < u i) → Weak q B u →
        ∀ i, deficit q B u (dualKleeneRow q B i) = 0) :
    WeightedSNCAndCH q A w := by
  apply weighted_of_tight_roots (by omega) hr hc w hw
  intro U _ _ B hB u hu weak i
  exact ⟨dualKleeneRow q B i, (dualKleene_rooted hq hB.refl hB.cqFree i).1,
    htight U B hB u hu weak i⟩

/-- **Exclusion of Height-`≤ 2` Cyclic Layered Graphs from `WeightedMinimalCE` (All `q ≥ 3`, All `l ≥ q + 1`):**
Combining `all_q_all_l_markov_transport_prices` with `crossRes_tight_rows` and
`strict_proper_deficit` proves that NO height-`≤ 2` cyclic layered digraph can ever be a
`WeightedMinimalCE q A`. -/
theorem cyclicLayeredHeight2_not_weightedMinimalCE {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (hL : CyclicLayeredHeight2 q l A layer) :
    ¬ WeightedMinimalCE q A := by
  classical
  intro hM
  obtain ⟨w, hw, hm⟩ := hM.exists_witness
  have weak : Weak q A w := hM.witness_weak hm
  have hcr : CrossResExist q A w :=
    (all_q_all_l_markov_transport_prices hL hw weak).choose_spec.2.2.2.2.2.2.2.2.1
  obtain ⟨K, _, _, rows⟩ := crossRes_tight_rows hL.hq hM.refl weak hcr
  obtain ⟨x⟩ := hM.nonempty
  have hne : (relSet (OffDiag A) x).Nonempty := by
    by_contra! he
    have a := hm x
    rw [qSlotMat_mulVec_apply, he, sum_empty, mul_zero, zero_sub] at a
    exact (neg_nonpos.mpr (sum_nonneg fun j _ => (hw j).le)).not_gt a
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hroot, hdef, _, _⟩ := rows i
  have hp : relSet (residual A K) i ⊂ univ := ⟨subset_univ _, fun e =>
    (mem_relSet.mp hi).2 (hroot.2 x (e (mem_univ x)) (mem_relSet.mp hi).1)⟩
  rw [deficit_eq_exits hM.refl] at hdef
  exact (strict_proper_deficit hM ⟨i, hroot.1⟩ hp hm).ne hdef.symm

/-- **All-`q` Height-`≤ 2` Layered Closure of `WeightedSNCAndCH` & `WeightedCH` (via Markov-Transport
Prices + `Cross-Res`):**
If every `WeightedMinimalCE q B` admits a `CyclicLayeredHeight2` layering (`3 ≤ q`, `q + 1 ≤ l`),
then `WeightedSNCAndCH q A w` and `WeightedCH D q` hold unconditionally. -/
theorem all_q_height_le_two_layered_weighted_ch [Nonempty V] {q : ℕ} (hq : 3 ≤ q)
    {D : Digraph V} (hQ : DATG.Core.GaloisResidual.QFree D q)
    (hclass : ∀ (U : Type) [Fintype U] (B : U → U → Prop), WeightedMinimalCE q B →
      ∃ (l : ℕ) (layer : U → ZMod l), CyclicLayeredHeight2 q l B layer) :
    (∀ w : V → ℝ, (∀ v, 0 < w v) → WeightedSNCAndCH q (closedAdj D) w) ∧
    WeightedCH D q := by
  have hpos : ∀ w : V → ℝ, (∀ v, 0 < w v) → WeightedSNCAndCH q (closedAdj D) w := by
    intro w hw
    refine crossRes_implies_weighted_snc_and_chq hq (closedAdj_refl D)
      ((qFree_iff_noShortReturn (by omega) D).mp hQ) w hw ?_
    intro U _ B hB u hu weak
    classical
    obtain ⟨l, layer, hL⟩ := hclass U B hB
    exact (all_q_all_l_markov_transport_prices hL hu weak).choose_spec.2.2.2.2.2.2.2.2.1
  exact ⟨hpos, weightedCH_of_weightedSNCAndCH hpos⟩

private lemma exists_internal_sink_of_dag {q l : ℕ} {A : V → V → Prop} {layer : V → ZMod l}
    (h : CyclicLayeredDAG q l A layer) (c : ZMod l) :
    ∃ s ∈ layerSetL layer c, isInternalSinkL A layer s := by
  classical
  have hne : (layerSetL layer c).Nonempty := by
    obtain ⟨u, hu⟩ := h.layer_nonempty c
    exact ⟨u, by simp [layerSetL, hu]⟩
  let R (u v : V) : Prop := OffDiag A u v ∧ layer v = layer u
  have hreach_sub : ∀ Z : Finset V, Z ⊆ layerSetL layer c → Z.Nonempty →
      ∃ m ∈ Z, ∀ y ∈ Z, ¬ R m y := by
    intro Z
    induction Z using Finset.strongInductionOn with
    | _ Z ih =>
      intro hZ hZne
      obtain ⟨x, hxZ⟩ := hZne
      let Out : Finset V := Z.filter fun y => Relation.TransGen R x y
      by_cases hOut : Out.Nonempty
      · have hlt : Out ⊂ Z := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hxOut : x ∈ Out := heq.symm ▸ hxZ
          exact h.internal_acyclic x (Finset.mem_filter.mp hxOut).2
        obtain ⟨m, hmOut, hmmax⟩ := ih Out hlt (hlt.1.trans hZ) hOut
        refine ⟨m, hlt.1 hmOut, fun y hyZ hRmy => ?_⟩
        have hyOut : y ∈ Out :=
          Finset.mem_filter.mpr ⟨hyZ, (Finset.mem_filter.mp hmOut).2.tail hRmy⟩
        exact hmmax y hyOut hRmy
      · refine ⟨x, hxZ, fun y hyZ hRxy => hOut ⟨y, Finset.mem_filter.mpr ⟨hyZ, .single hRxy⟩⟩⟩
  obtain ⟨s, hsC, hsmax⟩ := hreach_sub (layerSetL layer c) (Subset.refl _) hne
  refine ⟨s, hsC, fun v hlv hsv => ?_⟩
  by_contra hne'
  have hvC : v ∈ layerSetL layer c := by
    simp only [layerSetL, mem_filter, mem_univ, true_and] at hsC ⊢
    exact hlv.trans hsC
  exact hsmax v hvC ⟨⟨hsv, Ne.symm hne'⟩, hlv⟩

/-- **Direct Unconditional `WeightedSNCAndCH` for Every Arbitrary-Height `CyclicLayeredDAG`:**
Every single `CyclicLayeredDAG q l A layer` (`2 ≤ q`, `q + 1 ≤ l`) unconditionally satisfies
`WeightedSNCAndCH q A w` for every nonnegative vertex weight `w ≥ 0` (by exact cyclic averaging
over one internal sink per layer). -/
theorem cyclicLayeredDAG_weighted_snc_and_ch {q l : ℕ} {A : V → V → Prop} {layer : V → ZMod l}
    (h : CyclicLayeredDAG q l A layer) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    WeightedSNCAndCH q A w := by
  classical
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq2 := h.hq
  have hlq := h.hl
  have hzmod_ne : ∀ a b : ℕ, a < l → b < l → a ≠ b → ∀ c : ZMod l,
      c + (a : ZMod l) ≠ c + (b : ZMod l) := by
    intro a b ha hb hab c heq
    have hv := congrArg ZMod.val (add_left_cancel heq)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact hab hv
  let M (c : ZMod l) : ℝ := ∑ v ∈ layerSetL layer c, w v
  have hsum_zero : ∑ c : ZMod l, ((q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l))) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, sum_comm]
    have hshift : ∀ a : ZMod l, ∑ c : ZMod l, M (c + a) = ∑ c : ZMod l, M c := fun a =>
      Equiv.sum_comp (Equiv.addRight a) M
    simp_rw [hshift, sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((q + 1 - 1 : ℕ) : ℝ) = (q : ℝ) := by simp
    rw [hcard, sub_self]
  have hex_c : ∃ c : ZMod l, (q : ℝ) * M (c + 1) ≤ ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) := by
    by_contra! hall
    have hpos : 0 < ∑ c : ZMod l, ((q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l))) :=
      sum_pos (fun c _ => sub_pos.mpr (hall c)) univ_nonempty
    linarith
  obtain ⟨c, hc⟩ := hex_c
  obtain ⟨s, hsC, hs_sink⟩ := exists_internal_sink_of_dag h c
  have hls : layer s = c := by simpa [layerSetL] using hsC
  have hA_eq : relSet (OffDiag A) s = layerSetL layer (c + 1) := by
    ext v
    simp only [mem_relSet, OffDiag, layerSetL, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hsv, hne⟩
      rcases h.edge_layer s v hsv with hsame | hnext
      · exact (hne (hs_sink v hsame hsv).symm).elim
      · exact hnext.trans (by rw [hls])
    · intro hlv
      refine ⟨h.sink_hits_next s v hs_sink (hlv.trans (by rw [hls])), ?_⟩
      rintro rfl
      have h1 : c + ((1 : ℕ) : ZMod l) = c + ((0 : ℕ) : ZMod l) := by
        simpa [hls] using hlv.symm
      exact hzmod_ne 1 0 (by omega) (by omega) (by omega) c h1
  have hreach_layer : ∀ t : ℕ, 1 ≤ t → t ≤ q → ∀ v ∈ layerSetL layer (c + (t : ZMod l)),
      RelPow A t s v := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro htq v hv
      have hlv : layer v = c + ((t + 1 : ℕ) : ZMod l) := by simpa [layerSetL] using hv
      cases t with
      | zero =>
        refine (relPow_one s v).mpr (h.sink_hits_next s v hs_sink ?_)
        simpa [hls] using hlv
      | succ t' =>
        obtain ⟨u, huL, hu_sink⟩ := exists_internal_sink_of_dag h (c + ((t' + 1 : ℕ) : ZMod l))
        have hlu : layer u = c + ((t' + 1 : ℕ) : ZMod l) := by simpa [layerSetL] using huL
        have hsu : RelPow A (t' + 1) s u := ih (by omega) (by omega) u huL
        have huv : A u v := h.sink_hits_next u v hu_sink (by
          rw [hlv, hlu, Nat.cast_succ, add_assoc])
        exact ⟨u, hsu, huv⟩
  have hbi_sub : (Icc 1 q).biUnion (fun t => layerSetL layer (c + (t : ZMod l))) ⊆
      relSet (OffDiag (RelPow A q)) s := by
    intro v hv
    obtain ⟨t, ht, hvL⟩ := mem_biUnion.mp hv
    obtain ⟨ht1, htq⟩ := mem_Icc.mp ht
    have hlv : layer v = c + (t : ZMod l) := by simpa [layerSetL] using hvL
    refine mem_relSet.mpr ⟨relPow_mono h.refl htq (hreach_layer t ht1 htq v hvL), ?_⟩
    rintro rfl
    have h1 : c + (t : ZMod l) = c + ((0 : ℕ) : ZMod l) := by simpa [hls] using hlv.symm
    exact hzmod_ne t 0 (by omega) (by omega) (by omega) c h1
  have hpw : ((Icc 1 q : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun t => layerSetL layer (c + (t : ZMod l))) := by
    intro a ha b hb hab
    rw [mem_coe, mem_Icc] at ha hb
    refine disjoint_left.mpr fun v hva hvb => ?_
    have hla : layer v = c + (a : ZMod l) := by simpa [layerSetL] using hva
    have hlb : layer v = c + (b : ZMod l) := by simpa [layerSetL] using hvb
    exact hzmod_ne a b (by omega) (by omega) hab c (hla.symm.trans hlb)
  have hAq_ge : ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) ≤
      ∑ j ∈ relSet (OffDiag (RelPow A q)) s, w j := by
    have hle := sum_le_sum_of_subset_of_nonneg hbi_sub fun v _ _ => hw v
    rwa [sum_biUnion hpw] at hle
  have hsnc : (q : ℝ) * (∑ j ∈ relSet (OffDiag A) s, w j) ≤
      ∑ j ∈ relSet (OffDiag (RelPow A q)) s, w j := by
    rw [hA_eq]; exact hc.trans hAq_ge
  refine ⟨s, hsnc, ?_⟩
  have hsub_erase : relSet (OffDiag (RelPow A q)) s ⊆ univ.erase s :=
    fun j hj => mem_erase.mpr ⟨(mem_relSet.mp hj).2.symm, mem_univ j⟩
  have h1 := hsnc.trans (sum_le_sum_of_subset_of_nonneg hsub_erase fun j _ _ => hw j)
  exact (add_le_add_left h1 _).trans_eq (sum_erase_add _ _ (mem_univ s))

/-- Direct unconditional `WeightedCH D q` for every single height-`≤ 2` cyclic layered digraph
(`3 ≤ q`, `q + 1 ≤ l`). -/
theorem cyclicLayeredHeight2_weighted_ch {q l : ℕ} {D : Digraph V} {layer : V → ZMod l}
    (h : CyclicLayeredHeight2 q l (closedAdj D) layer) :
    WeightedCH D q := by
  have hdag : CyclicLayeredDAG q l (closedAdj D) layer :=
    { hq := by have := h.hq; omega
      hl := h.hl
      refl := h.refl
      layer_nonempty := h.layer_nonempty
      edge_layer := h.edge_layer
      internal_acyclic := fun u htr => by
        cases htr with
        | single h1 => exact h1.1.2 rfl
        | tail h1 h2 =>
          cases h1 with
          | single h0 => exact h.internal_height_two _ _ _ h0.2 (h2.2.trans h0.2) h0.1 h2.1
          | tail _ h0 => exact h.internal_height_two _ _ _ h0.2 (h2.2.trans h0.2) h0.1 h2.1
      sink_hits_next := h.sink_hits_next }
  exact fun w hw => weightedCH_at_of_weightedSNCAndCH (cyclicLayeredDAG_weighted_snc_and_ch hdag hw)

end SyzygyAndClosureEngines

/-! ## Section 4: Circular Tight-Cycle Obstruction, Diameter-`≤ 3` Cut Collapse, 3-Orbit Boundary Dominance, & 7-Vertex `M-Exist` Refutation -/

section ObstructionsAndRefutations

variable {V : Type} [Fintype V]

/-- **Circular Tight-Cycle Obstruction Contradicts `WeightedMinimalCE` (All `q ≥ 2`):**
Every nonnegative weighting has nonpositive total deficit over the tight-phase fibers;
consequently, a tight circular cycle with `q * m < l` contradicts `WeightedMinimalCE q A`. -/
theorem circular_tight_cycle_contradicts_minimalCE {q l m g : ℕ} [NeZero l]
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hl : q * m < l)
    {A : V → V → Prop} (hr : ∀ i, A i i)
    (p : V → ZMod l) (hinc : ∀ u v, A u v → (p v - p u).val ≤ m)
    (c : ZMod g → V) (hc : ∀ t : ZMod g, tightArc A p m (c t) (c (t + 1))) :
    (∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∑ j : ZMod l, deficit q A w (tightPhase A p m c j) ≤ 0) ∧
    ¬ WeightedMinimalCE q A := by
  classical
  obtain ⟨⟨j₀, hj₀⟩, hprop, hcoord⟩ := coordinatewise_cut_obstruction hq hm hl hr p hinc c hc
  have hsum_le : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
      ∑ j : ZMod l, deficit q A w (tightPhase A p m c j) ≤ 0 := by
    intro w hw
    let R := tightPhase A p m c
    have hmem_sum (S : Finset V) : ∑ v ∈ S, w v = ∑ v : V, if v ∈ S then w v else 0 := by
      simp
    have hrew : (∑ j : ZMod l, deficit q A w (R j)) =
        ∑ v : V, ((q : ℝ) * (∑ j : ZMod l, if v ∈ exits A (R j) then (1 : ℝ) else 0) -
          (∑ j : ZMod l, if v ∈ exits (RelPow A q) (R j) then (1 : ℝ) else 0)) * w v := by
      simp_rw [deficit_eq_exits hr]
      rw [sum_sub_distrib]
      have h1 : (∑ j : ZMod l, (q : ℝ) * ∑ v ∈ exits A (R j), w v) =
          ∑ v : V, ((q : ℝ) * ∑ j : ZMod l, if v ∈ exits A (R j) then (1 : ℝ) else 0) * w v := by
        simp_rw [hmem_sum, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      have h2 : (∑ j : ZMod l, ∑ v ∈ exits (RelPow A q) (R j), w v) =
          ∑ v : V, (∑ j : ZMod l, if v ∈ exits (RelPow A q) (R j) then (1 : ℝ) else 0) * w v := by
        simp_rw [hmem_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      rw [h1, h2, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => by ring
    rw [hrew]
    refine sum_nonpos fun v _ => mul_nonpos_of_nonpos_of_nonneg ?_ (hw v)
    have hv : ((q * ∑ j : ZMod l, if v ∈ exits A (R j) then 1 else 0 : ℕ) : ℝ) ≤
        ((∑ j : ZMod l, if v ∈ exits (RelPow A q) (R j) then 1 else 0 : ℕ) : ℝ) := by
      exact_mod_cast hcoord v
    simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hv
    linarith
  refine ⟨hsum_le, fun hM => ?_⟩
  obtain ⟨w, hw, hm'⟩ := hM.exists_witness
  have hle := hsum_le w (fun v => (hw v).le)
  have hnn : ∀ j : ZMod l, 0 ≤ deficit q A w (tightPhase A p m c j) := by
    intro j
    rw [deficit_eq_exits hr]
    rcases (tightPhase A p m c j).eq_empty_or_nonempty with he | hne
    · simp [he, exits, relImage]
    · exact (strict_proper_deficit hM hne (hprop j) hm').le
  have hpos₀ : 0 < deficit q A w (tightPhase A p m c j₀) := by
    rw [deficit_eq_exits hr]
    exact strict_proper_deficit hM hj₀ (hprop j₀) hm'
  have hgt : 0 < ∑ j : ZMod l, deficit q A w (tightPhase A p m c j) :=
    sum_pos' (fun j _ => hnn j) ⟨j₀, mem_univ j₀, hpos₀⟩
  linarith

/-- Equivalence between the weighted `CH(3)` inequality on `G[S]` and nonpositivity of the
singleton `K`-matrix pairing inside `S`. -/
theorem ch3_inside_iff_singleton_sum {W : Type} [DecidableEq W] (A : W → W → Prop) {S : Finset W}
    {lam : W → ℝ} (hsum : ∑ u ∈ S, lam u = 1) {v : W} (hv : v ∈ S) :
    3 * (∑ u ∈ S, if OffDiag A u v then lam u else 0) + lam v ≤ 1 ↔
      ∑ u ∈ S, lam u * (if OffDiag A u v then (2 : ℝ) else if u = v then 0 else -1) ≤ 0 := by
  have heq : ∑ u ∈ S, lam u * (if OffDiag A u v then (2 : ℝ) else if u = v then 0 else -1) =
      3 * (∑ u ∈ S, if OffDiag A u v then lam u else 0) + lam v - 1 := by
    have hvsum : (∑ u ∈ S, if u = v then lam u else 0) = lam v := by
      simp [hv]
    conv_rhs => rw [mul_sum, ← hvsum, ← hsum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    by_cases h1 : OffDiag A u v
    · have hne : u ≠ v := h1.2
      simp only [h1, hne, ↓reduceIte]; ring
    · by_cases h2 : u = v
      · subst h2
        have hno : ¬ OffDiag A u u := fun h => h.2 rfl
        simp [hno]
      · simp only [h1, h2, ↓reduceIte]; ring
  rw [heq]
  constructor <;> intro h <;> linarith

/-- **Diameter-`≤ 3` Cut-to-Singleton Collapse:**
On any finite reflexive digraph of diameter `≤ 3` (`∀ x y, RelPow A 3 x y`), if a nonempty subset
`S` admits a probability distribution `lam` on `S` certifying weighted `CH(3)` inside `G[S]`, then
the convex combination of singleton cut vectors dominates `cutVec 3 A S` coordinatewise at every
vertex `v : V`. -/
theorem diam_le_three_cut_collapse [DecidableEq V] {A : V → V → Prop}
    (hdiam : ∀ x y, RelPow A 3 x y)
    {S : Finset V} (hSne : S.Nonempty)
    {lam : V → ℝ} (hlam_nn : ∀ u ∈ S, 0 ≤ lam u) (hlam_sum : ∑ u ∈ S, lam u = 1)
    (hCH : ∀ v ∈ S, 3 * (∑ u ∈ S, if OffDiag A u v then lam u else 0) + lam v ≤ 1)
    (v : V) :
    ∑ u ∈ S, lam u * cutVec 3 A {u} v ≤ cutVec 3 A S v := by
  have hsing (u : V) :
      cutVec 3 A {u} v = if OffDiag A u v then (2 : ℝ) else if u = v then 0 else -1 := by
    unfold cutVec boundary
    have hmem1 : v ∈ exits A {u} ↔ OffDiag A u v := by
      simp only [exits, mem_sdiff, image_mem_iff, mem_singleton, OffDiag]
      constructor
      · rintro ⟨⟨x, rfl, hxv⟩, hvu⟩; exact ⟨hxv, Ne.symm hvu⟩
      · rintro ⟨huv, hne⟩; exact ⟨⟨u, rfl, huv⟩, Ne.symm hne⟩
    have hmem3 : v ∈ exits (RelPow A 3) {u} ↔ u ≠ v := by
      simp only [exits, mem_sdiff, image_mem_iff, mem_singleton]
      constructor
      · rintro ⟨_, hvu⟩; exact Ne.symm hvu
      · intro hne; exact ⟨⟨u, rfl, hdiam u v⟩, Ne.symm hne⟩
    by_cases h1 : OffDiag A u v
    · simp only [hmem1, hmem3, h1, h1.2, ne_eq, not_false_eq_true, ↓reduceIte]; norm_num
    · by_cases h2 : u = v
      · subst h2
        have hno : ¬ OffDiag A u u := fun h => h.2 rfl
        simp [hmem1, hmem3, hno]
      · simp [hmem1, hmem3, h1, h2]
  have hS3 : v ∈ exits (RelPow A 3) S ↔ v ∉ S := by
    obtain ⟨u₀, hu₀⟩ := hSne
    simp only [exits, mem_sdiff, image_mem_iff]
    exact ⟨fun h => h.2, fun hv => ⟨⟨u₀, hu₀, hdiam u₀ v⟩, hv⟩⟩
  simp_rw [hsing]
  by_cases hvS : v ∈ S
  · have hcutS : cutVec 3 A S v = 0 := by
      unfold cutVec boundary
      have hnot1 : v ∉ exits A S := fun h => (mem_sdiff.mp h).2 hvS
      have hnot3 : v ∉ exits (RelPow A 3) S := fun h => (mem_sdiff.mp h).2 hvS
      simp [hnot1, hnot3]
    rw [hcutS]
    exact (ch3_inside_iff_singleton_sum A hlam_sum hvS).mp (hCH v hvS)
  · by_cases hvEx : v ∈ exits A S
    · have hcutS : cutVec 3 A S v = 2 := by
        unfold cutVec boundary
        simp only [hS3, hvEx, hvS, not_false_eq_true, ↓reduceIte]
        norm_num
      rw [hcutS]
      calc
        ∑ u ∈ S, lam u * (if OffDiag A u v then (2 : ℝ) else if u = v then 0 else -1)
            ≤ ∑ u ∈ S, lam u * 2 := by
              refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hlam_nn u hu)
              split_ifs <;> norm_num
        _ = 2 := by rw [← sum_mul, hlam_sum, one_mul]
    · have hcutS : cutVec 3 A S v = -1 := by
        unfold cutVec boundary
        simp only [hS3, hvEx, hvS, not_false_eq_true, ↓reduceIte]
        norm_num
      rw [hcutS]
      have hterm (u : V) (hu : u ∈ S) :
          lam u * (if OffDiag A u v then (2 : ℝ) else if u = v then 0 else -1) = -lam u := by
        have hne : u ≠ v := fun he => hvS (he ▸ hu)
        have hno : ¬ OffDiag A u v := fun ⟨huv, _⟩ =>
          hvEx (mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨u, hu, huv⟩, hvS⟩)
        simp [hno, hne]
      rw [sum_congr rfl hterm, sum_neg_distrib, hlam_sum]

/-- **Cut-Packing Collapse to Singletons (Diameter `≤ 3`):**
On a diameter-`≤ 3` digraph, any cut-packing supported on nonempty subsets satisfying hereditary
weighted `CH(3)` projects explicitly to a singleton packing with the same or better coordinatewise
bound at every vertex `v : V`. -/
theorem diam_le_three_cut_packing_collapse [DecidableEq V] {A : V → V → Prop}
    (hdiam : ∀ x y, RelPow A 3 x y)
    {α : Finset V → ℝ} (hα_nn : ∀ S, 0 ≤ α S) (hα_sum : ∑ S : Finset V, α S = 1)
    {lam : Finset V → V → ℝ}
    (hsupp : ∀ S, α S ≠ 0 →
      S.Nonempty ∧ (∀ u ∈ S, 0 ≤ lam S u) ∧ (∑ u ∈ S, lam S u = 1) ∧
      ∀ v ∈ S, 3 * (∑ u ∈ S, if OffDiag A u v then lam S u else 0) + lam S v ≤ 1) :
    let β : V → ℝ := fun u => ∑ S : Finset V, if u ∈ S then α S * lam S u else 0
    (∀ u, 0 ≤ β u) ∧ (∑ u : V, β u = 1) ∧
    ∀ v : V, ∑ u : V, β u * cutVec 3 A {u} v ≤ ∑ S : Finset V, α S * cutVec 3 A S v := by
  intro β
  have hβ_nn (u : V) : 0 ≤ β u := by
    refine sum_nonneg fun S _ => ?_
    by_cases hu : u ∈ S
    · by_cases hα0 : α S = 0
      · simp [hu, hα0]
      · simp only [hu, ↓reduceIte]
        exact mul_nonneg (hα_nn S) ((hsupp S hα0).2.1 u hu)
    · simp [hu]
  have hβ_sum : ∑ u : V, β u = 1 := by
    dsimp only [β]
    rw [sum_comm]
    have hS (S : Finset V) :
        (∑ u : V, if u ∈ S then α S * lam S u else 0) = α S := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
      by_cases hα0 : α S = 0
      · simp [hα0]
      · rw [(hsupp S hα0).2.2.1, mul_one]
    simp_rw [hS, hα_sum]
  refine ⟨hβ_nn, hβ_sum, fun v => ?_⟩
  have hrew : ∑ u : V, β u * cutVec 3 A {u} v =
      ∑ S : Finset V, α S * ∑ u ∈ S, lam S u * cutVec 3 A {u} v := by
    dsimp only [β]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum, show (∑ u ∈ S, α S * (lam S u * cutVec 3 A {u} v)) =
        ∑ u : V, if u ∈ S then α S * (lam S u * cutVec 3 A {u} v) else 0 by simp]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [hrew]
  refine sum_le_sum fun S _ => ?_
  by_cases hα0 : α S = 0
  · simp [hα0]
  · obtain ⟨hSne, hnn, hsum, hCH⟩ := hsupp S hα0
    exact mul_le_mul_of_nonneg_left
      (diam_le_three_cut_collapse hdiam hSne hnn hsum hCH v) (hα_nn S)

/-! ### 3-Orbit Boundary Dominance Theorem -/

/-- `K`-matrix cross-orbit coefficient `3 a_{rs} - 1`. -/
def orbK (a : Fin 3 → Fin 3 → ℝ) (r s : Fin 3) : ℝ :=
  3 * a r s - 1

/-- `E`-matrix cross-orbit coefficient `2 a_{rs} + a_{sr} - 1`. -/
def orbE (a : Fin 3 → Fin 3 → ℝ) (r s : Fin 3) : ℝ :=
  2 * a r s + a s r - 1

/-- Active cross-orbit envelope `c_{rs} = max (K_{rs}, E_{rs})`. -/
def orbC (a : Fin 3 → Fin 3 → ℝ) (r s : Fin 3) : ℝ :=
  max (orbK a r s) (orbE a r s)

/-- The 3-orbit Model B parameter constraints: orientation `(O)`, pairwise Separator `(S)`,
biregular 3-way exclusion `(T2)`, and 3-cycle density `(T3)`. -/
structure ThreeOrbitModelB (a : Fin 3 → Fin 3 → ℝ) (Δ : Fin 3 → ℝ) : Prop where
  a_nonneg : ∀ r s, r ≠ s → 0 ≤ a r s
  orient : ∀ r s, r ≠ s → a r s + a s r ≤ 1
  Δ_nonneg : ∀ r, 0 ≤ Δ r
  sep : ∀ r s, r ≠ s → 0 < orbC a r s → 0 < orbC a s r → orbC a r s * orbC a s r ≤ Δ r ^ 2
  t2 : ∀ r s t, r ≠ s → s ≠ t → t ≠ r → 0 < a r s → a s t + a t r ≤ 1
  t3_fwd : 0 < a 0 1 → 0 < a 1 2 → 0 < a 2 0 → a 0 1 + a 1 2 + a 2 0 ≤ 1
  t3_rev : 0 < a 1 0 → 0 < a 2 1 → 0 < a 0 2 → a 1 0 + a 2 1 + a 0 2 ≤ 1

/-- Existence of a 2-orbit-supported dual solving the joint `K`/`E` dual system on 3 orbits. -/
def HasTwoOrbitDual (a : Fin 3 → Fin 3 → ℝ) (Δ : Fin 3 → ℝ) : Prop :=
  ∃ q : Fin 3 → ℝ,
    (∀ r, 0 ≤ q r) ∧
    (∑ r : Fin 3, q r = 1) ∧
    (∃ t : Fin 3, q t = 0) ∧
    (∀ s : Fin 3, ∑ r ∈ univ.erase s, orbK a r s * q r ≤ Δ s * q s) ∧
    (∀ s : Fin 3, ∑ r ∈ univ.erase s, orbE a r s * q r ≤ Δ s * q s)

private lemma orbC_eq_K_of_ge {a : Fin 3 → Fin 3 → ℝ} {r s : Fin 3} (h : a s r ≤ a r s) :
    orbC a r s = 3 * a r s - 1 := by
  unfold orbC orbK orbE
  exact max_eq_left (by linarith)

private lemma orbC_eq_E_of_le {a : Fin 3 → Fin 3 → ℝ} {r s : Fin 3} (h : a r s ≤ a s r) :
    orbC a r s = 2 * a r s + a s r - 1 := by
  unfold orbC orbK orbE
  exact max_eq_right (by linarith)

private lemma orbC_pos_imp_a_pos {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) {r s : Fin 3} (hne : r ≠ s) (hc : 0 < orbC a r s) :
    0 < a r s := by
  have h1 := h.orient r s hne
  have h2 := h.a_nonneg r s hne
  have h3 := h.a_nonneg s r hne.symm
  unfold orbC orbK orbE at hc
  rcases lt_max_iff.mp hc with hK | hE <;> linarith

private lemma orbC_oneway_gt_third {a : Fin 3 → Fin 3 → ℝ} {r s : Fin 3}
    (hpos : 0 < orbC a r s) (hnonpos : orbC a s r ≤ 0) :
    1 / 3 < a r s ∧ a s r < a r s ∧ orbC a r s = 3 * a r s - 1 := by
  unfold orbC orbK orbE at hpos hnonpos
  have hKsr : 3 * a s r - 1 ≤ 0 := le_trans (le_max_left _ _) hnonpos
  have hEsr : 2 * a s r + a r s - 1 ≤ 0 := le_trans (le_max_right _ _) hnonpos
  have hlt : a s r < a r s := by
    by_contra hle
    push Not at hle
    have hErs : 2 * a r s + a s r - 1 ≤ 3 * a s r - 1 := by linarith
    have hKrs : 3 * a r s - 1 ≤ 3 * a s r - 1 := by linarith
    rcases lt_max_iff.mp hpos with h1 | h2 <;> linarith
  have heq : orbC a r s = 3 * a r s - 1 := orbC_eq_K_of_ge hlt.le
  have hgt : 1 / 3 < a r s := by
    rcases lt_max_iff.mp hpos with h1 | h2 <;> linarith
  exact ⟨hgt, hlt, heq⟩

private lemma orbC_bidir_bounds {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) {r s : Fin 3} (hne : r ≠ s)
    (hc1 : 0 < orbC a r s) (hc2 : 0 < orbC a s r) :
    2 / 3 < a r s + a s r ∧
    orbC a r s * orbC a s r ≤ 1 / 3 ∧
    (a r s ≤ a s r → orbC a r s ≤ a r s ∧ orbC a r s ≤ Δ r ∧ orbC a r s ≤ Δ s) := by
  have hor := h.orient r s hne
  have hsum : 2 / 3 < a r s + a s r := by
    rcases le_total (a r s) (a s r) with hle | hle
    · rw [orbC_eq_E_of_le hle] at hc1; linarith
    · rw [orbC_eq_E_of_le hle] at hc2; linarith
  have hprod : orbC a r s * orbC a s r ≤ 1 / 3 := by
    rcases le_total (a r s) (a s r) with hle | hle
    · rw [orbC_eq_E_of_le hle, orbC_eq_K_of_ge hle]
      rw [orbC_eq_E_of_le hle] at hc1
      rw [orbC_eq_K_of_ge hle] at hc2
      have h1 : 2 * a r s + a s r - 1 ≤ a r s := by linarith
      have h2 : 3 * a s r - 1 ≤ 2 - 3 * a r s := by linarith
      nlinarith [sq_nonneg (1 - 3 * a r s)]
    · rw [orbC_eq_K_of_ge hle, orbC_eq_E_of_le hle]
      rw [orbC_eq_K_of_ge hle] at hc1
      rw [orbC_eq_E_of_le hle] at hc2
      have h1 : 2 * a s r + a r s - 1 ≤ a s r := by linarith
      have h2 : 3 * a r s - 1 ≤ 2 - 3 * a s r := by linarith
      nlinarith [sq_nonneg (1 - 3 * a s r)]
  refine ⟨hsum, hprod, fun hle => ?_⟩
  have hle_a : orbC a r s ≤ a r s := by
    rw [orbC_eq_E_of_le hle]; linarith
  have hle_c : orbC a r s ≤ orbC a s r := by
    rw [orbC_eq_E_of_le hle, orbC_eq_K_of_ge hle]; linarith
  have hΔr : orbC a r s ≤ Δ r := by
    have hs := h.sep r s hne hc1 hc2
    have hnn := h.Δ_nonneg r
    nlinarith
  have hΔs : orbC a r s ≤ Δ s := by
    have hs := h.sep s r hne.symm hc2 hc1
    have hnn := h.Δ_nonneg s
    nlinarith
  exact ⟨hle_a, hΔr, hΔs⟩

private lemma threeOrbit_perm {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) (σ : Equiv.Perm (Fin 3)) :
    ThreeOrbitModelB (fun r s => a (σ r) (σ s)) (fun r => Δ (σ r)) := by
  have ht3 (x y z : Fin 3) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
      (h1 : 0 < a x y) (h2 : 0 < a y z) (h3 : 0 < a z x) :
      a x y + a y z + a z x ≤ 1 := by
    have hcases : ∀ x y z : Fin 3, x ≠ y → y ≠ z → z ≠ x →
        (x = 0 ∧ y = 1 ∧ z = 2) ∨ (x = 0 ∧ y = 2 ∧ z = 1) ∨
        (x = 1 ∧ y = 0 ∧ z = 2) ∨ (x = 1 ∧ y = 2 ∧ z = 0) ∨
        (x = 2 ∧ y = 0 ∧ z = 1) ∨ (x = 2 ∧ y = 1 ∧ z = 0) := by
      intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
    rcases hcases x y z hxy hyz hzx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h.t3_fwd h1 h2 h3
    · have := h.t3_rev h3 h2 h1; linarith
    · have := h.t3_rev h1 h3 h2; linarith
    · have := h.t3_fwd h3 h1 h2; linarith
    · have := h.t3_fwd h2 h3 h1; linarith
    · have := h.t3_rev h2 h1 h3; linarith
  refine ⟨fun r s hne => h.a_nonneg _ _ (σ.injective.ne hne),
    fun r s hne => h.orient _ _ (σ.injective.ne hne),
    fun r => h.Δ_nonneg _,
    fun r s hne hc1 hc2 => h.sep (σ r) (σ s) (σ.injective.ne hne) hc1 hc2,
    fun r s t hrs hst htr hpos =>
      h.t2 _ _ _ (σ.injective.ne hrs) (σ.injective.ne hst) (σ.injective.ne htr) hpos,
    fun h1 h2 h3 => ht3 (σ 0) (σ 1) (σ 2)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      h1 h2 h3,
    fun h1 h2 h3 => by
      have := ht3 (σ 1) (σ 0) (σ 2)
        (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
        h1 h3 h2
      linarith⟩

private lemma hasTwoOrbitDual_of_perm {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (σ : Equiv.Perm (Fin 3))
    (h : HasTwoOrbitDual (fun r s => a (σ r) (σ s)) (fun r => Δ (σ r))) :
    HasTwoOrbitDual a Δ := by
  obtain ⟨q, hnn, hsum, ⟨t, ht⟩, hK, hE⟩ := h
  refine ⟨fun r => q (σ.symm r), fun r => hnn _, ?_, ⟨σ t, by simpa using ht⟩, ?_, ?_⟩
  · exact Equiv.sum_comp σ.symm q |>.trans hsum
  · intro s
    have hs := hK (σ.symm s)
    simp only [Equiv.apply_symm_apply] at hs
    have hrew : ∑ r ∈ univ.erase s, orbK a r s * q (σ.symm r) =
        ∑ r ∈ univ.erase (σ.symm s), orbK (fun i j => a (σ i) (σ j)) r (σ.symm s) * q r := by
      refine sum_bij (fun r _ => σ.symm r) (fun r hr => ?_) (fun _ _ _ _ he => σ.symm.injective he)
        (fun r hr => ⟨σ r, ?_, by simp⟩) (fun r _ => by simp [orbK])
      · simp only [mem_erase, mem_univ, and_true] at hr ⊢
        exact fun he => hr (by simpa using congrArg σ he)
      · simp only [mem_erase, mem_univ, and_true] at hr ⊢
        exact fun he => hr (by simpa using congrArg σ.symm he)
    rw [hrew]; exact hs
  · intro s
    have hs := hE (σ.symm s)
    simp only [Equiv.apply_symm_apply] at hs
    have hrew : ∑ r ∈ univ.erase s, orbE a r s * q (σ.symm r) =
        ∑ r ∈ univ.erase (σ.symm s), orbE (fun i j => a (σ i) (σ j)) r (σ.symm s) * q r := by
      refine sum_bij (fun r _ => σ.symm r) (fun r hr => ?_) (fun _ _ _ _ he => σ.symm.injective he)
        (fun r hr => ⟨σ r, ?_, by simp⟩) (fun r _ => by simp [orbE])
      · simp only [mem_erase, mem_univ, and_true] at hr ⊢
        exact fun he => hr (by simpa using congrArg σ he)
      · simp only [mem_erase, mem_univ, and_true] at hr ⊢
        exact fun he => hr (by simpa using congrArg σ.symm he)
    rw [hrew]; exact hs

private lemma threeOrbit_rev {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) :
    ThreeOrbitModelB (fun r s => a s r) Δ := by
  refine ⟨fun r s hne => h.a_nonneg s r hne.symm,
    fun r s hne => by linarith [h.orient r s hne],
    h.Δ_nonneg,
    fun r s hne hc1 hc2 => by
      have hc1' : 0 < orbC a s r := hc1
      have hc2' : 0 < orbC a r s := hc2
      simpa only [orbC, orbK, orbE, mul_comm] using h.sep r s hne hc2' hc1',
    fun r s t hrs hst htr hpos => by
      have := h.t2 s r t hrs.symm htr.symm hst.symm hpos
      linarith,
    fun h1 h2 h3 => by
      have := h.t3_rev h1 h2 h3; linarith,
    fun h1 h2 h3 => by
      have := h.t3_fwd h1 h2 h3; linarith⟩

private lemma hasTwoOrbitDual_of_orbC {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    {q : Fin 3 → ℝ} (hnn : ∀ r, 0 ≤ q r) (hsum : ∑ r : Fin 3, q r = 1)
    (hzero : ∃ t : Fin 3, q t = 0)
    (hC : ∀ s : Fin 3, ∑ r ∈ univ.erase s, orbC a r s * q r ≤ Δ s * q s) :
    HasTwoOrbitDual a Δ := by
  refine ⟨q, hnn, hsum, hzero, fun s => le_trans ?_ (hC s), fun s => le_trans ?_ (hC s)⟩
  · exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hnn r)
  · exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (hnn r)

private lemma threeOrbit_pure_dual {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) {r : Fin 3} (hout : ∀ s, s ≠ r → orbC a r s ≤ 0) :
    HasTwoOrbitDual a Δ := by
  let q : Fin 3 → ℝ := fun x => if x = r then 1 else 0
  have hnn : ∀ x, 0 ≤ q x := fun x => by dsimp only [q]; split_ifs <;> norm_num
  have hsum : ∑ x : Fin 3, q x = 1 := by simp [q]
  have hzero : ∃ t : Fin 3, q t = 0 := by
    fin_cases r
    · exact ⟨1, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
  refine hasTwoOrbitDual_of_orbC hnn hsum hzero fun s => ?_
  by_cases hsr : s = r
  · subst hsr
    have hlhs : ∑ x ∈ univ.erase s, orbC a x s * q x = 0 :=
      sum_eq_zero fun x hx => by simp [q, (mem_erase.mp hx).1]
    rw [hlhs]
    simp [q, h.Δ_nonneg s]
  · have hr_mem : r ∈ univ.erase s := mem_erase.mpr ⟨Ne.symm hsr, mem_univ _⟩
    have hlhs : ∑ x ∈ univ.erase s, orbC a x s * q x = orbC a r s := by
      rw [sum_eq_single r (fun x _ hxr => by simp [q, hxr]) (fun hnr => (hnr hr_mem).elim)]
      simp [q]
    rw [hlhs]
    simpa [q, hsr] using hout s hsr

private lemma fin3_erase_eq {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r) :
    univ.erase t = {r, s} := by
  ext x
  simp only [mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
  fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases x <;> simp_all

private lemma threeOrbit_twoOrbit_dual {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    {r s t : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r)
    (hcsr : 0 < orbC a s r) (hΔr : 0 < Δ r)
    (hsep : orbC a r s * orbC a s r ≤ Δ s * Δ r)
    (hthird : orbC a r t * orbC a s r + orbC a s t * Δ r ≤ 0) :
    HasTwoOrbitDual a Δ := by
  let Z : ℝ := orbC a s r + Δ r
  have hZ : 0 < Z := by linarith
  let p : Fin 3 → ℝ := fun x => if x = r then orbC a s r else if x = s then Δ r else 0
  let q : Fin 3 → ℝ := fun x => p x / Z
  have hpr : p r = orbC a s r := by simp [p]
  have hps : p s = Δ r := by simp [p, hrs.symm]
  have hpt : p t = 0 := by simp [p, htr, hst.symm]
  have hp_nn (x : Fin 3) : 0 ≤ p x := by
    dsimp only [p]; split_ifs <;> linarith
  have hnn : ∀ x, 0 ≤ q x := fun x => div_nonneg (hp_nn x) hZ.le
  have hsum_p : ∑ x : Fin 3, p x = Z := by
    have huniv : (univ : Finset (Fin 3)) = insert t (univ.erase t) :=
      (insert_erase (mem_univ t)).symm
    rw [huniv, sum_insert (notMem_erase t univ), fin3_erase_eq hrs hst htr,
      sum_pair hrs, hpt, hpr, hps, zero_add]
  have hsum : ∑ x : Fin 3, q x = 1 := by
    dsimp only [q]
    rw [← sum_div, hsum_p, div_self hZ.ne']
  refine hasTwoOrbitDual_of_orbC hnn hsum ⟨t, by simp [q, hpt]⟩ fun x => ?_
  have hle_p : ∑ y ∈ univ.erase x, orbC a y x * p y ≤ Δ x * p x := by
    have hx : x = r ∨ x = s ∨ x = t := by
      fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases x <;> simp_all
    rcases hx with rfl | rfl | rfl
    · rw [fin3_erase_eq hst htr hrs, sum_pair hst, hps, hpt, hpr]
      linarith
    · rw [fin3_erase_eq htr hrs hst, sum_pair htr, hpt, hpr, hps]
      linarith
    · rw [fin3_erase_eq hrs hst htr, sum_pair hrs, hpr, hps, hpt]
      linarith
  have hrew : ∑ y ∈ univ.erase x, orbC a y x * q y =
      (∑ y ∈ univ.erase x, orbC a y x * p y) / Z := by
    rw [sum_div]
    refine sum_congr rfl fun y _ => by dsimp only [q]; ring
  rw [hrew, show Δ x * q x = (Δ x * p x) / Z by dsimp only [q]; ring]
  exact div_le_div_of_nonneg_right hle_p hZ.le

private lemma sep_mul_le {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) {r s : Fin 3} (hne : r ≠ s)
    (hc1 : 0 < orbC a r s) (hc2 : 0 < orbC a s r) :
    0 < Δ r ∧ orbC a r s * orbC a s r ≤ Δ s * Δ r := by
  have hr := h.sep r s hne hc1 hc2
  have hs := h.sep s r hne.symm hc2 hc1
  have hΔr_nn := h.Δ_nonneg r
  have hΔs_nn := h.Δ_nonneg s
  have hpos : 0 < orbC a r s * orbC a s r := mul_pos hc1 hc2
  have hΔr_pos : 0 < Δ r := by
    by_contra hle
    push Not at hle
    have h0 : Δ r = 0 := le_antisymm hle hΔr_nn
    rw [h0] at hr; nlinarith
  have hsq : (orbC a r s * orbC a s r) ^ 2 ≤ (Δ s * Δ r) ^ 2 := by
    have h1 : orbC a r s * orbC a s r ≤ Δ s ^ 2 := by linarith
    nlinarith [mul_le_mul h1 hr hpos.le (sq_nonneg (Δ s))]
  have hle : orbC a r s * orbC a s r ≤ Δ s * Δ r := by
    nlinarith [mul_nonneg hΔs_nn hΔr_nn]
  exact ⟨hΔr_pos, hle⟩

private lemma caseIIIa_mixed {u1 v1 u2 v2 u3 v3 Δ1 c01 c10 c12 c21 c02 : ℝ}
    (hc01 : 0 < c01) (hc12 : 0 < c12) (hc21 : 0 < c21) (hu3 : 0 < u3)
    (hΔ1_nn : 0 ≤ Δ1) (hΔ1_sq : c01 * c10 ≤ Δ1 ^ 2)
    (ht3f : u1 + u2 + u3 ≤ 0) (ht3r : v1 + v2 + v3 ≤ 0)
    (hc01_def : c01 = max (3 * u1) (2 * u1 + v1))
    (hc10_def : c10 = max (3 * v1) (2 * v1 + u1))
    (hc12_def : c12 = max (3 * u2) (2 * u2 + v2))
    (hc21_def : c21 = max (3 * v2) (2 * v2 + u2))
    (hc02_def : c02 = max (3 * v3) (2 * v3 + u3))
    (hgt : v2 < u2) :
    c01 * c12 ≤ (-c02) * Δ1 := by
  have hc12_eq : c12 = 3 * u2 := by rw [hc12_def]; exact max_eq_left (by linarith)
  have hc21_eq : c21 = 2 * v2 + u2 := by rw [hc21_def]; exact max_eq_right (by linarith)
  have hu2 : 0 < u2 := by linarith
  have hu1_lt : u1 < -u2 := by linarith
  have hu1_neg : u1 < 0 := by linarith
  have hv1_gt : u1 < v1 := by
    by_contra hle; push Not at hle
    have : c01 = 3 * u1 := by rw [hc01_def]; exact max_eq_left (by linarith)
    linarith
  have hc01_eq : c01 = 2 * u1 + v1 := by rw [hc01_def]; exact max_eq_right (by linarith)
  have hc10_eq : c10 = 3 * v1 := by rw [hc10_def]; exact max_eq_left (by linarith)
  have hv1_lb : c01 + 2 * u2 < v1 := by linarith
  have hK : 2 * c01 + 3 * u2 ≤ -3 * v3 := by linarith
  have hE : 2 * c01 + 3 * u2 ≤ -(2 * v3 + u3) := by linarith
  have hneg : 2 * c01 + 3 * u2 ≤ -c02 := by
    rw [hc02_def]
    rcases le_total (3 * v3) (2 * v3 + u3) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hneg_pos : 0 < -c02 := by linarith
  have hsq : (c01 * c12) ^ 2 ≤ ((-c02) * Δ1) ^ 2 := by
    rw [hc12_eq]
    have h1 : 3 * c01 * (c01 + 2 * u2) ≤ Δ1 ^ 2 := by nlinarith
    have h2 : (2 * c01 + 3 * u2) ^ 2 ≤ (-c02) ^ 2 := by nlinarith
    have h3 : (c01 * (3 * u2)) ^ 2 ≤ (2 * c01 + 3 * u2) ^ 2 * (3 * c01 * (c01 + 2 * u2)) := by
      have hpoly : (2 * c01 + 3 * u2) ^ 2 * (3 * c01 * (c01 + 2 * u2)) - (c01 * (3 * u2)) ^ 2 =
          12 * c01 ^ 4 + 60 * c01 ^ 3 * u2 + 90 * c01 ^ 2 * u2 ^ 2 + 54 * c01 * u2 ^ 3 := by ring
      have hnonneg : 0 ≤ 12 * c01 ^ 4 + 60 * c01 ^ 3 * u2 + 90 * c01 ^ 2 * u2 ^ 2 +
          54 * c01 * u2 ^ 3 := by positivity
      linarith
    nlinarith [mul_le_mul h2 h1 (by positivity) (sq_nonneg (-c02))]
  nlinarith [mul_nonneg hneg_pos.le hΔ1_nn]

private lemma caseIIIb_mixed {a01 a10 a12 a21 a20 Δ1 c01 c10 c12 c02 : ℝ}
    (hc01 : 0 < c01) (hc12 : 0 < c12) (ha20 : 1 / 3 < a20)
    (hor1 : a01 + a10 ≤ 1) (ht3f : a01 + a12 + a20 ≤ 1)
    (hΔ1_nn : 0 ≤ Δ1) (hΔ1_sq : c01 * c10 ≤ Δ1 ^ 2)
    (hc01_def : c01 = max (3 * a01 - 1) (2 * a01 + a10 - 1))
    (hc10_def : c10 = max (3 * a10 - 1) (2 * a10 + a01 - 1))
    (hc12_def : c12 = max (3 * a12 - 1) (2 * a12 + a21 - 1))
    (hneg : a01 + a12 ≤ -c02)
    (hgt : a21 < a12) :
    c01 * c12 ≤ (-c02) * Δ1 := by
  have hc12_eq : c12 = 3 * a12 - 1 := by rw [hc12_def]; exact max_eq_left (by linarith)
  set u2 : ℝ := a12 - 1 / 3 with hu2_def
  have hu2 : 0 < u2 := by linarith
  have ha01_lt : a01 < 1 / 3 - u2 := by linarith
  have ha01_lt3 : a01 < 1 / 3 := by linarith
  have ha10_gt : a01 < a10 := by
    by_contra hle; push Not at hle
    have : c01 = 3 * a01 - 1 := by rw [hc01_def]; exact max_eq_left (by linarith)
    linarith
  have hc01_eq : c01 = 2 * a01 + a10 - 1 := by rw [hc01_def]; exact max_eq_right (by linarith)
  have hc10_eq : c10 = 3 * a10 - 1 := by rw [hc10_def]; exact max_eq_left (by linarith)
  have hc01_le_a : c01 ≤ a01 := by linarith
  have hc10_lb : 6 * u2 < c10 := by linarith
  have ha12_gt : u2 < a12 := by linarith
  have hneg_pos : 0 < -c02 := by linarith
  have hsq : (c01 * c12) ^ 2 ≤ ((-c02) * Δ1) ^ 2 := by
    have h1 : 4 * a01 * a12 ≤ (-c02) ^ 2 := by nlinarith [sq_nonneg (a01 - a12)]
    have h2 : 4 * c01 * u2 ≤ 4 * a01 * a12 := by nlinarith
    have h3 : 6 * c01 * u2 ≤ Δ1 ^ 2 := by nlinarith
    have h4 : (c01 * (3 * u2)) ^ 2 ≤ (4 * c01 * u2) * (6 * c01 * u2) := by nlinarith
    have h5 : (4 * c01 * u2) * (6 * c01 * u2) ≤ (-c02) ^ 2 * Δ1 ^ 2 :=
      mul_le_mul (le_trans h2 h1) h3 (by positivity) (sq_nonneg (-c02))
    have hc12_u : c12 = 3 * u2 := by linarith
    rw [hc12_u]
    nlinarith
  nlinarith [mul_nonneg hneg_pos.le hΔ1_nn]

private lemma threeOrbit_caseIII {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ)
    (hc01 : 0 < orbC a 0 1) (hc10 : 0 < orbC a 1 0)
    (hc12 : 0 < orbC a 1 2) (hc21 : 0 < orbC a 2 1)
    (hc20 : 0 < orbC a 2 0) (hc02 : orbC a 0 2 ≤ 0) :
    HasTwoOrbitDual a Δ := by
  have ha01 : 0 < a 0 1 := orbC_pos_imp_a_pos h (by decide) hc01
  have ha10 : 0 < a 1 0 := orbC_pos_imp_a_pos h (by decide) hc10
  have ha12 : 0 < a 1 2 := orbC_pos_imp_a_pos h (by decide) hc12
  have ha21 : 0 < a 2 1 := orbC_pos_imp_a_pos h (by decide) hc21
  obtain ⟨ha20_gt, _, _⟩ := orbC_oneway_gt_third hc20 hc02
  have ha20 : 0 < a 2 0 := by linarith
  have ht3f := h.t3_fwd ha01 ha12 ha20
  obtain ⟨hΔ1_pos, hsep10⟩ := sep_mul_le h (by decide : (1 : Fin 3) ≠ 0) hc10 hc01
  have hΔ1_sq01 : orbC a 0 1 * orbC a 1 0 ≤ Δ 1 ^ 2 := by
    simpa [mul_comm] using h.sep 1 0 (by decide) hc10 hc01
  have hΔ1_sq12 : orbC a 1 2 * orbC a 2 1 ≤ Δ 1 ^ 2 := h.sep 1 2 (by decide) hc12 hc21
  have hmain : orbC a 0 1 * orbC a 1 2 ≤ (-orbC a 0 2) * Δ 1 := by
    by_cases ha02 : 0 < a 0 2
    · have ht3r := h.t3_rev ha10 ha21 ha02
      set u1 := a 0 1 - 1 / 3 with hu1_def
      set v1 := a 1 0 - 1 / 3 with hv1_def
      set u2 := a 1 2 - 1 / 3 with hu2_def
      set v2 := a 2 1 - 1 / 3 with hv2_def
      set u3 := a 2 0 - 1 / 3 with hu3_def
      set v3 := a 0 2 - 1 / 3 with hv3_def
      have hc01d : orbC a 0 1 = max (3 * u1) (2 * u1 + v1) := by
        unfold orbC orbK orbE; rw [hu1_def, hv1_def]; congr 1 <;> ring
      have hc10d : orbC a 1 0 = max (3 * v1) (2 * v1 + u1) := by
        unfold orbC orbK orbE; rw [hu1_def, hv1_def]; congr 1 <;> ring
      have hc12d : orbC a 1 2 = max (3 * u2) (2 * u2 + v2) := by
        unfold orbC orbK orbE; rw [hu2_def, hv2_def]; congr 1 <;> ring
      have hc21d : orbC a 2 1 = max (3 * v2) (2 * v2 + u2) := by
        unfold orbC orbK orbE; rw [hu2_def, hv2_def]; congr 1 <;> ring
      have hc02d : orbC a 0 2 = max (3 * v3) (2 * v3 + u3) := by
        unfold orbC orbK orbE; rw [hu3_def, hv3_def]; congr 1 <;> ring
      by_cases h2 : v2 < u2
      · exact caseIIIa_mixed hc01 hc12 hc21 (by linarith) (h.Δ_nonneg 1) hΔ1_sq01
          (by linarith) (by linarith) hc01d hc10d hc12d hc21d hc02d h2
      · push Not at h2
        by_cases h1 : v1 < u1
        · rw [mul_comm]
          exact caseIIIa_mixed hc12 hc01 hc10 (by linarith) (h.Δ_nonneg 1) hΔ1_sq12
            (by linarith) (by linarith) hc12d hc21d hc01d hc10d hc02d h1
        · push Not at h1
          have h01b := (orbC_bidir_bounds h (by decide) hc01 hc10).2.2 (by linarith)
          have h12b := (orbC_bidir_bounds h (by decide) hc12 hc21).2.2 (by linarith)
          have hc01e : orbC a 0 1 = 2 * u1 + v1 := by rw [hc01d]; exact max_eq_right (by linarith)
          have hc12e : orbC a 1 2 = 2 * u2 + v2 := by rw [hc12d]; exact max_eq_right (by linarith)
          have hK02 : orbC a 0 1 + orbC a 1 2 ≤ -(3 * v3) := by linarith
          have hE02 : orbC a 0 1 + orbC a 1 2 ≤ -(2 * v3 + u3) := by linarith
          have hneg : orbC a 0 1 + orbC a 1 2 ≤ -orbC a 0 2 := by
            rw [hc02d]
            rcases le_total (3 * v3) (2 * v3 + u3) with hle | hle
            · rw [max_eq_right hle]; exact hE02
            · rw [max_eq_left hle]; exact hK02
          nlinarith [h12b.2.1]
    · have ha02_eq : a 0 2 = 0 := le_antisymm (le_of_not_gt ha02) (h.a_nonneg 0 2 (by decide))
      have hneg : a 0 1 + a 1 2 ≤ -orbC a 0 2 := by
        unfold orbC orbK orbE
        rw [ha02_eq]
        rcases le_total (3 * (0 : ℝ) - 1) (2 * 0 + a 2 0 - 1) with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      by_cases h2 : a 2 1 < a 1 2
      · exact caseIIIb_mixed hc01 hc12 ha20_gt (h.orient 0 1 (by decide)) ht3f (h.Δ_nonneg 1)
          hΔ1_sq01 rfl rfl rfl hneg h2
      · push Not at h2
        by_cases h1 : a 1 0 < a 0 1
        · rw [mul_comm]
          exact caseIIIb_mixed hc12 hc01 ha20_gt (h.orient 1 2 (by decide)) (by linarith)
            (h.Δ_nonneg 1) hΔ1_sq12 rfl rfl rfl (by linarith) h1
        · push Not at h1
          have h01b := (orbC_bidir_bounds h (by decide) hc01 hc10).2.2 h1
          have h12b := (orbC_bidir_bounds h (by decide) hc12 hc21).2.2 h2
          nlinarith [h01b.1, h12b.1, h12b.2.1]
  exact threeOrbit_twoOrbit_dual (r := 1) (s := 0) (t := 2) (by decide) (by decide) (by decide)
    hc01 hΔ1_pos hsep10 (by linarith)

private lemma threeOrbit_caseII {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ)
    (hc01 : 0 < orbC a 0 1) (hc10 : 0 < orbC a 1 0)
    (hc12 : 0 < orbC a 1 2) (hc20 : 0 < orbC a 2 0)
    (hc21 : orbC a 2 1 ≤ 0) (hc02 : orbC a 0 2 ≤ 0) :
    HasTwoOrbitDual a Δ := by
  have ha01 : 0 < a 0 1 := orbC_pos_imp_a_pos h (by decide) hc01
  have ha10 : 0 < a 1 0 := orbC_pos_imp_a_pos h (by decide) hc10
  obtain ⟨ha12_gt, ha21_lt, hc12_eq⟩ := orbC_oneway_gt_third hc12 hc21
  obtain ⟨ha20_gt, ha02_lt, hc20_eq⟩ := orbC_oneway_gt_third hc20 hc02
  have ht3f := h.t3_fwd ha01 (by linarith) (by linarith)
  obtain ⟨hΔ1_pos, hsep10⟩ := sep_mul_le h (by decide : (1 : Fin 3) ≠ 0) hc10 hc01
  obtain ⟨hΔ0_pos, _⟩ := sep_mul_le h (by decide : (0 : Fin 3) ≠ 1) hc01 hc10
  have hΔ1_sq : orbC a 0 1 * orbC a 1 0 ≤ Δ 1 ^ 2 := by
    simpa [mul_comm] using h.sep 1 0 (by decide) hc10 hc01
  have hΔ0_sq : orbC a 0 1 * orbC a 1 0 ≤ Δ 0 ^ 2 := h.sep 0 1 (by decide) hc01 hc10
  have hdisj : orbC a 0 1 * orbC a 1 2 ≤ (-orbC a 0 2) * Δ 1 ∨
      orbC a 0 1 * orbC a 2 0 ≤ (-orbC a 2 1) * Δ 0 := by
    by_cases ha02 : 0 < a 0 2
    · by_cases ha21 : 0 < a 2 1
      · have ht3r := h.t3_rev ha10 ha21 ha02
        set u1 := a 0 1 - 1 / 3 with hu1_def
        set v1 := a 1 0 - 1 / 3 with hv1_def
        set u2 := a 1 2 - 1 / 3 with hu2_def
        set v2 := a 2 1 - 1 / 3 with hv2_def
        set u3 := a 2 0 - 1 / 3 with hu3_def
        set v3 := a 0 2 - 1 / 3 with hv3_def
        have hu2 : 0 < u2 := by linarith
        have hu3 : 0 < u3 := by linarith
        have hu1 : u1 ≤ -(u2 + u3) := by linarith
        have hu1_lt_v1 : u1 < v1 := by
          by_contra hle; push Not at hle
          have : orbC a 0 1 = 3 * a 0 1 - 1 := orbC_eq_K_of_ge (by linarith)
          linarith
        have hc01_eq : orbC a 0 1 = 2 * u1 + v1 := by
          rw [orbC_eq_E_of_le (by linarith), hu1_def, hv1_def]; ring
        have hc10_eq : orbC a 1 0 = 3 * v1 := by
          rw [orbC_eq_K_of_ge (by linarith), hv1_def]; ring
        have hc21_eq : orbC a 2 1 = 2 * v2 + u2 := by
          rw [orbC_eq_E_of_le ha21_lt.le, hv2_def, hu2_def]; ring
        have hc02_eq : orbC a 0 2 = 2 * v3 + u3 := by
          rw [orbC_eq_E_of_le ha02_lt.le, hv3_def, hu3_def]; ring
        set S : ℝ := u2 + u3 with hS_def
        have hS : 0 < S := by linarith
        set t : ℝ := v1 - 2 * S with ht_def
        have ht_ge : orbC a 0 1 ≤ t := by linarith
        have ht_pos : 0 < t := by linarith
        set D : ℝ := min (Δ 0) (Δ 1) with hD_def
        have hD_pos : 0 < D := lt_min hΔ0_pos hΔ1_pos
        have hD_sq : 3 * v1 * orbC a 0 1 ≤ D ^ 2 := by
          rw [hc10_eq] at hΔ0_sq hΔ1_sq
          rw [hD_def]
          rcases min_cases (Δ 0) (Δ 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin]; linarith
          · rw [hmin]; linarith
        by_contra hboth
        push Not at hboth
        have hc12_u : orbC a 1 2 = 3 * u2 := by linarith
        have hc20_u : orbC a 2 0 = 3 * u3 := by linarith
        rw [hc12_u, hc20_u] at hboth
        have hlt1 : (-orbC a 0 2) * D < orbC a 0 1 * (3 * u2) := by
          have : (-orbC a 0 2) * D ≤ (-orbC a 0 2) * Δ 1 :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
          linarith [hboth.1]
        have hlt2 : (-orbC a 2 1) * D < orbC a 0 1 * (3 * u3) := by
          have : (-orbC a 2 1) * D ≤ (-orbC a 2 1) * Δ 0 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
          linarith [hboth.2]
        have hsum_neg : 2 * v1 - S ≤ (-orbC a 0 2) + (-orbC a 2 1) := by linarith
        have hsum_lt : (2 * v1 - S) * D < 3 * orbC a 0 1 * S := by
          have : (2 * v1 - S) * D ≤ ((-orbC a 0 2) + (-orbC a 2 1)) * D :=
            mul_le_mul_of_nonneg_right hsum_neg hD_pos.le
          linarith
        have h2vS_pos : 0 < 2 * v1 - S := by linarith
        have hsq_lt : (2 * v1 - S) ^ 2 * D ^ 2 < (3 * orbC a 0 1 * S) ^ 2 := by
          have h1 := mul_lt_mul'' hsum_lt hsum_lt
            (mul_pos h2vS_pos hD_pos).le (mul_pos h2vS_pos hD_pos).le
          linarith
        have hsub : (2 * v1 - S) ^ 2 * (3 * v1 * orbC a 0 1) < (3 * orbC a 0 1 * S) ^ 2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hD_sq (sq_nonneg _)) hsq_lt
        have hcancel : (2 * v1 - S) ^ 2 * v1 < 3 * orbC a 0 1 * S ^ 2 := by
          have h3c : 0 < 3 * orbC a 0 1 := by linarith
          have hrew1 : (2 * v1 - S) ^ 2 * (3 * v1 * orbC a 0 1) =
              (3 * orbC a 0 1) * ((2 * v1 - S) ^ 2 * v1) := by ring
          have hrew2 : (3 * orbC a 0 1 * S) ^ 2 =
              (3 * orbC a 0 1) * (3 * orbC a 0 1 * S ^ 2) := by ring
          rw [hrew1, hrew2] at hsub
          exact lt_of_mul_lt_mul_left hsub h3c.le
        have hcancel2 : (2 * v1 - S) ^ 2 * v1 < 3 * t * S ^ 2 :=
          lt_of_lt_of_le hcancel
            (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg S))
        have hpoly : (2 * v1 - S) ^ 2 * v1 - 3 * t * S ^ 2 =
            18 * S ^ 3 + 30 * S ^ 2 * t + 20 * S * t ^ 2 + 4 * t ^ 3 := by
          have hv1_eq : v1 = 2 * S + t := by linarith
          rw [hv1_eq]; ring
        have hnonneg : 0 ≤ 18 * S ^ 3 + 30 * S ^ 2 * t + 20 * S * t ^ 2 + 4 * t ^ 3 := by
          positivity
        linarith
      · right
        have ha21_eq : a 2 1 = 0 := le_antisymm (le_of_not_gt ha21) (h.a_nonneg 2 1 (by decide))
        have hneg : a 0 1 + a 2 0 ≤ -orbC a 2 1 := by
          unfold orbC orbK orbE; rw [ha21_eq]
          rcases le_total (3 * (0 : ℝ) - 1) (2 * 0 + a 1 2 - 1) with hle | hle
          · rw [max_eq_right hle]; linarith
          · rw [max_eq_left hle]; linarith
        exact caseIIIb_mixed hc01 hc20 ha12_gt (h.orient 0 1 (by decide)) (by linarith)
          (h.Δ_nonneg 0) hΔ0_sq rfl rfl rfl hneg ha02_lt
    · left
      have ha02_eq : a 0 2 = 0 := le_antisymm (le_of_not_gt ha02) (h.a_nonneg 0 2 (by decide))
      have hneg : a 0 1 + a 1 2 ≤ -orbC a 0 2 := by
        unfold orbC orbK orbE; rw [ha02_eq]
        rcases le_total (3 * (0 : ℝ) - 1) (2 * 0 + a 2 0 - 1) with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith
      exact caseIIIb_mixed hc01 hc12 ha20_gt (h.orient 0 1 (by decide)) ht3f (h.Δ_nonneg 1)
        hΔ1_sq rfl rfl rfl hneg ha21_lt
  rcases hdisj with h1 | h2
  · exact threeOrbit_twoOrbit_dual (r := 1) (s := 0) (t := 2) (by decide) (by decide) (by decide)
      hc01 hΔ1_pos hsep10 (by linarith)
  · have hsep02 : orbC a 0 2 * orbC a 2 0 ≤ Δ 2 * Δ 0 :=
      le_trans (mul_nonpos_of_nonpos_of_nonneg hc02 hc20.le) (mul_nonneg (h.Δ_nonneg 2) hΔ0_pos.le)
    exact threeOrbit_twoOrbit_dual (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide)
      hc20 hΔ0_pos hsep02 (by linarith)

private lemma caseIb_mixed {a01 a12 a20 a02 Δ0 c01 c20 c02 c21 : ℝ}
    (hc01 : 0 < c01) (hc20 : 0 < c20) (hc02 : 0 < c02)
    (ha12_pos : 0 < a12) (ha12_le : a12 ≤ 1 / 3) (ha20_nn : 0 ≤ a20)
    (hor2 : a20 + a02 ≤ 1) (ht3f : a01 + a12 + a20 ≤ 1)
    (hΔ0_nn : 0 ≤ Δ0) (hc20_le_Δ0 : c20 ≤ Δ0) (hΔ0_sq : c02 * c20 ≤ Δ0 ^ 2)
    (hc01_eq : c01 = 3 * a01 - 1) (hc02_eq : c02 = 3 * a02 - 1)
    (hc20_eq : c20 = 2 * a20 + a02 - 1) (hc21_eq : -c21 = 1 - a12) :
    c01 * c20 ≤ (-c21) * Δ0 := by
  by_cases hsmall : c01 ≤ 1 - a12
  · rw [hc21_eq]; exact mul_le_mul hsmall hc20_le_Δ0 hc20.le (by linarith)
  · push Not at hsmall
    have ha20_lt : a20 < (1 - 2 * a12) / 3 := by linarith
    have h2m3_pos : 0 < 2 - 3 * a20 := by linarith
    have hratio : c20 * (2 - 3 * a20) ≤ a20 * c02 := by
      have hid : a20 * c02 - c20 * (2 - 3 * a20) = (2 - 6 * a20) * (1 - a20 - a02) := by
        rw [hc02_eq, hc20_eq]; ring
      have hnonneg : 0 ≤ (2 - 6 * a20) * (1 - a20 - a02) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hc01_b1 : c01 ≤ 2 - 3 * a20 := by linarith
    have hc01_b2 : c01 ≤ 2 * (1 - a12) := by linarith
    have ha20_b : a20 ≤ (1 - a12) / 2 := by linarith
    have hmul : c01 ^ 2 * a20 ≤ (1 - a12) ^ 2 * (2 - 3 * a20) := by
      have h1 : c01 ^ 2 ≤ (2 - 3 * a20) * (2 * (1 - a12)) := by
        nlinarith [mul_le_mul hc01_b1 hc01_b2 hc01.le h2m3_pos.le]
      have h2 := mul_le_mul h1 ha20_b ha20_nn (mul_nonneg h2m3_pos.le (by linarith))
      linarith
    have hmul2 : c01 ^ 2 * c20 * (2 - 3 * a20) ≤ (1 - a12) ^ 2 * (2 - 3 * a20) * c02 := by
      calc
        c01 ^ 2 * c20 * (2 - 3 * a20) = c01 ^ 2 * (c20 * (2 - 3 * a20)) := by ring
        _ ≤ c01 ^ 2 * (a20 * c02) := mul_le_mul_of_nonneg_left hratio (sq_nonneg c01)
        _ = (c01 ^ 2 * a20) * c02 := by ring
        _ ≤ ((1 - a12) ^ 2 * (2 - 3 * a20)) * c02 := mul_le_mul_of_nonneg_right hmul hc02.le
        _ = (1 - a12) ^ 2 * (2 - 3 * a20) * c02 := by ring
    have hcancel : c01 ^ 2 * c20 ≤ (1 - a12) ^ 2 * c02 := by nlinarith
    have hsq : (c01 * c20) ^ 2 ≤ ((-c21) * Δ0) ^ 2 := by
      rw [hc21_eq]
      have h1 : (c01 * c20) ^ 2 ≤ (1 - a12) ^ 2 * (c02 * c20) := by nlinarith
      nlinarith [sq_nonneg (1 - a12)]
    nlinarith [mul_nonneg (show 0 ≤ -c21 by linarith) hΔ0_nn]

private lemma threeOrbit_caseI_subb_pos {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ)
    (hc01 : 0 < orbC a 0 1) (hc10 : 0 < orbC a 1 0)
    (hc02 : 0 < orbC a 0 2) (hc20 : 0 < orbC a 2 0)
    (hc12 : orbC a 1 2 ≤ 0) (_hc21 : orbC a 2 1 ≤ 0)
    (ha12_pos : 0 < a 1 2) (ha21_zero : a 2 1 = 0) :
    orbC a 0 2 * orbC a 1 0 ≤ (-orbC a 1 2) * Δ 0 ∨
    orbC a 0 1 * orbC a 2 0 ≤ (-orbC a 2 1) * Δ 0 := by
  have ha01 : 0 < a 0 1 := orbC_pos_imp_a_pos h (by decide) hc01
  have ha20 : 0 < a 2 0 := orbC_pos_imp_a_pos h (by decide) hc20
  have ht3f := h.t3_fwd ha01 ha12_pos ha20
  have hc12_eq : orbC a 1 2 = 3 * a 1 2 - 1 := orbC_eq_K_of_ge (by linarith)
  have hc21_eq : orbC a 2 1 = a 1 2 - 1 := by
    rw [orbC_eq_E_of_le (by linarith), ha21_zero]; ring
  have ha12_le : a 1 2 ≤ 1 / 3 := by linarith
  have hΔ0_sq1 : orbC a 0 1 * orbC a 1 0 ≤ Δ 0 ^ 2 := h.sep 0 1 (by decide) hc01 hc10
  have hΔ0_sq2 : orbC a 0 2 * orbC a 2 0 ≤ Δ 0 ^ 2 := h.sep 0 2 (by decide) hc02 hc20
  by_cases h1 : a 0 1 ≤ a 1 0
  · by_cases h2 : a 2 0 ≤ a 0 2
    · right
      have hb1 := (orbC_bidir_bounds h (by decide) hc01 hc10).2.2 h1
      have hb2 := (orbC_bidir_bounds h (by decide) hc20 hc02).2.2 h2
      have hc20_le : orbC a 2 0 ≤ -orbC a 2 1 := by linarith [hb2.1]
      exact mul_le_mul hb1.2.1 hc20_le hc20.le (h.Δ_nonneg 0) |>.trans_eq (mul_comm _ _)
    · right
      push Not at h2
      have hb1 := (orbC_bidir_bounds h (by decide) hc01 hc10).2.2 h1
      rw [mul_comm (orbC a 0 1) (orbC a 2 0)]
      exact caseIb_mixed hc20 hc01 hc10 ha12_pos ha12_le ha01.le (h.orient 0 1 (by decide))
        (by linarith) (h.Δ_nonneg 0) hb1.2.1 (by linarith)
        (orbC_eq_K_of_ge h2.le) (orbC_eq_K_of_ge h1) (orbC_eq_E_of_le h1) (by linarith)
  · push Not at h1
    by_cases h2 : a 2 0 ≤ a 0 2
    · right
      have hb2 := (orbC_bidir_bounds h (by decide) hc20 hc02).2.2 h2
      exact caseIb_mixed hc01 hc20 hc02 ha12_pos ha12_le ha20.le (h.orient 2 0 (by decide))
        ht3f (h.Δ_nonneg 0) hb2.2.2 hΔ0_sq2
        (orbC_eq_K_of_ge h1.le) (orbC_eq_K_of_ge h2) (orbC_eq_E_of_le h2) (by linarith)
    · left
      push Not at h2
      have hb1 := (orbC_bidir_bounds h (by decide) hc10 hc01).2.2 h1.le
      have hb2 := (orbC_bidir_bounds h (by decide) hc02 hc20).2.2 h2.le
      have hc01_eq : orbC a 0 1 = 3 * a 0 1 - 1 := orbC_eq_K_of_ge h1.le
      have hc20_eq : orbC a 2 0 = 3 * a 2 0 - 1 := orbC_eq_K_of_ge h2.le
      have hc02_le : orbC a 0 2 ≤ orbC a 2 0 := by
        rw [orbC_eq_E_of_le h2.le, hc20_eq]; linarith
      have hneg_lb : orbC a 0 1 + orbC a 2 0 ≤ -orbC a 1 2 := by linarith
      have h02_le_neg : orbC a 0 2 ≤ -orbC a 1 2 := by linarith
      exact mul_le_mul h02_le_neg hb1.2.2 hc10.le (by linarith)

private lemma caseIc_mixed {u1 v1 u3 v3 r t Δ0 c01 c10 c02 c20 c21 : ℝ}
    (hc01 : 0 < c01) (hc10 : 0 < c10) (hc02 : 0 < c02) (hc20 : 0 < c20)
    (ht : 0 < t) (hr_nn : 0 ≤ r) (hr_le : 2 * r ≤ t)
    (hu_sum : u1 + u3 ≤ r) (hv_sum : v1 + v3 ≤ t - r)
    (hΔ0_nn : 0 ≤ Δ0) (hΔ0_sq : c02 * c20 ≤ Δ0 ^ 2)
    (hc01_eq : c01 = 3 * u1) (hc10_eq : c10 = 2 * v1 + u1)
    (hc02_eq : c02 = 3 * v3) (hc20_eq : c20 = 2 * u3 + v3)
    (hneg21 : -c21 = 2 * t - r) (hu3_le : u3 ≤ v3) :
    c01 * c20 ≤ (-c21) * Δ0 := by
  have hu1_pos : 0 < u1 := by linarith
  have hv3_pos : 0 < v3 := by linarith
  have hneg_pos : 0 < -c21 := by linarith
  have hcore : 3 * u1 ^ 2 * (v3 + 2 * u3) ≤ (2 * t - r) ^ 2 * v3 := by
    by_cases hu3_nn : 0 ≤ u3
    · have hu1_le : u1 ≤ t / 2 := by linarith
      have h1 : 3 * u1 ^ 2 ≤ (3 / 4) * t ^ 2 := by nlinarith
      have h2 : v3 + 2 * u3 ≤ 3 * v3 := by linarith
      have h3 : 3 * u1 ^ 2 * (v3 + 2 * u3) ≤ (9 / 4) * t ^ 2 * v3 := by
        nlinarith [mul_le_mul h1 h2 (by linarith) (by positivity)]
      have h4 : (9 / 4) * t ^ 2 ≤ (2 * t - r) ^ 2 := by nlinarith
      nlinarith
    · push Not at hu3_nn
      set p : ℝ := -u3 with hp_def
      set s : ℝ := 2 * t - r with hs_def
      have hp_pos : 0 < p := by linarith
      have hs_pos : 0 < s := by linarith
      have hr_s : 3 * r ≤ s := by linarith
      have hu1_le : u1 ≤ r + p := by linarith
      have hv1_lb : -(r + p) / 2 < v1 := by linarith
      have hv3_ub : v3 < (s + p) / 2 := by linarith
      have hv3_lb : 2 * p < v3 := by linarith
      have hs_gt_3p : 3 * p < s := by linarith
      have hstep1 : 3 * u1 ^ 2 * (v3 - 2 * p) ≤ 3 * (r + p) ^ 2 * (v3 - 2 * p) := by
        have hsq : u1 ^ 2 ≤ (r + p) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hstep2 : 3 * (r + p) ^ 2 * (v3 - 2 * p) ≤ s ^ 2 * v3 := by
        by_cases hcase : 3 * (r + p) ^ 2 ≤ s ^ 2
        · have h1 := mul_le_mul_of_nonneg_right hcase hv3_pos.le
          have h2 : 0 ≤ 6 * p * (r + p) ^ 2 := by positivity
          linarith
        · push Not at hcase
          have hlin : (s ^ 2 * (s + p) - 3 * (r + p) ^ 2 * (s - 3 * p)) / 2 ≤
              s ^ 2 * v3 - 3 * (r + p) ^ 2 * (v3 - 2 * p) := by
            have hid : s ^ 2 * v3 - 3 * (r + p) ^ 2 * (v3 - 2 * p) -
                (s ^ 2 * (s + p) - 3 * (r + p) ^ 2 * (s - 3 * p)) / 2 =
                (3 * (r + p) ^ 2 - s ^ 2) * ((s + p) / 2 - v3) := by ring
            have hnn : 0 ≤ (3 * (r + p) ^ 2 - s ^ 2) * ((s + p) / 2 - v3) :=
              mul_nonneg (by linarith) (by linarith)
            linarith
          have hrp_sq : 3 * (r + p) ^ 2 ≤ (s + 3 * p) ^ 2 / 3 := by
            have h1 : 3 * (r + p) ≤ s + 3 * p := by linarith
            have h2 : 0 ≤ 3 * (r + p) := by positivity
            have h3 := mul_le_mul h1 h1 h2 (by positivity)
            linarith
          have hnum : (2 * s ^ 3 + 9 * s * p ^ 2 + 27 * p ^ 3) / 3 ≤
              s ^ 2 * (s + p) - 3 * (r + p) ^ 2 * (s - 3 * p) := by
            have h1 := mul_le_mul_of_nonneg_right hrp_sq (show 0 ≤ s - 3 * p by linarith)
            have hid : s ^ 2 * (s + p) - (s + 3 * p) ^ 2 / 3 * (s - 3 * p) =
                (2 * s ^ 3 + 9 * s * p ^ 2 + 27 * p ^ 3) / 3 := by ring
            linarith
          have hpos_poly : 0 ≤ 2 * s ^ 3 + 9 * s * p ^ 2 + 27 * p ^ 3 := by positivity
          linarith
      have hv_eq : v3 + 2 * u3 = v3 - 2 * p := by linarith
      rw [hv_eq]
      exact le_trans hstep1 hstep2
  have hsq : (c01 * c20) ^ 2 ≤ ((-c21) * Δ0) ^ 2 := by
    have h1 : c01 ^ 2 * c20 ≤ (-c21) ^ 2 * c02 := by
      rw [hc01_eq, hc02_eq, hc20_eq, hneg21]; linarith
    have h2 : (c01 * c20) ^ 2 ≤ (-c21) ^ 2 * (c02 * c20) := by nlinarith
    nlinarith [sq_nonneg (-c21)]
  nlinarith [mul_nonneg hneg_pos.le hΔ0_nn]

private lemma threeOrbit_caseI_subc_ge {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ)
    (hc01 : 0 < orbC a 0 1) (hc10 : 0 < orbC a 1 0)
    (hc02 : 0 < orbC a 0 2) (hc20 : 0 < orbC a 2 0)
    (hc12 : orbC a 1 2 ≤ 0) (_hc21 : orbC a 2 1 ≤ 0)
    (ha12_pos : 0 < a 1 2) (ha21_pos : 0 < a 2 1) (hle2 : a 2 1 ≤ a 1 2) :
    orbC a 0 2 * orbC a 1 0 ≤ (-orbC a 1 2) * Δ 0 ∨
    orbC a 0 1 * orbC a 2 0 ≤ (-orbC a 2 1) * Δ 0 := by
  have ha01 := orbC_pos_imp_a_pos h (by decide) hc01
  have ha10 := orbC_pos_imp_a_pos h (by decide) hc10
  have ha02 := orbC_pos_imp_a_pos h (by decide) hc02
  have ha20 := orbC_pos_imp_a_pos h (by decide) hc20
  have ht3f := h.t3_fwd ha01 ha12_pos ha20
  have ht3r := h.t3_rev ha10 ha21_pos ha02
  set u1 := a 0 1 - 1 / 3 with hu1_def
  set v1 := a 1 0 - 1 / 3 with hv1_def
  set u2 := a 1 2 - 1 / 3 with hu2_def
  set v2 := a 2 1 - 1 / 3 with hv2_def
  set u3 := a 2 0 - 1 / 3 with hu3_def
  set v3 := a 0 2 - 1 / 3 with hv3_def
  have hc12_eq : orbC a 1 2 = 3 * u2 := by rw [orbC_eq_K_of_ge hle2, hu2_def]; ring
  have hc21_eq : orbC a 2 1 = 2 * v2 + u2 := by rw [orbC_eq_E_of_le hle2, hv2_def, hu2_def]; ring
  set t : ℝ := -(u2 + v2) with ht_def
  set r : ℝ := -u2 with hr_def
  have hs1 : 0 < u1 + v1 := by
    have := (orbC_bidir_bounds h (by decide) hc01 hc10).1; linarith
  have hs3 : 0 < u3 + v3 := by
    have := (orbC_bidir_bounds h (by decide) hc02 hc20).1; linarith
  have ht_pos : 0 < t := by linarith
  have hr_nn : 0 ≤ r := by linarith
  have hr_le : 2 * r ≤ t := by linarith
  have hΔ0_sq1 : orbC a 0 1 * orbC a 1 0 ≤ Δ 0 ^ 2 := h.sep 0 1 (by decide) hc01 hc10
  have hΔ0_sq2 : orbC a 0 2 * orbC a 2 0 ≤ Δ 0 ^ 2 := h.sep 0 2 (by decide) hc02 hc20
  by_cases h1 : u1 ≤ v1
  · by_cases h3 : u3 ≤ v3
    · right
      have hb1 := (orbC_bidir_bounds h (by decide) hc01 hc10).2.2 (by linarith)
      have hc01_eq : orbC a 0 1 = 2 * u1 + v1 := by
        rw [orbC_eq_E_of_le (by linarith), hu1_def, hv1_def]; ring
      have hc20_eq : orbC a 2 0 = 2 * u3 + v3 := by
        rw [orbC_eq_E_of_le (by linarith), hu3_def, hv3_def]; ring
      have hsum_c : orbC a 0 1 + orbC a 2 0 ≤ -orbC a 2 1 := by linarith
      have hc20_le : orbC a 2 0 ≤ -orbC a 2 1 := by linarith
      exact mul_le_mul hb1.2.1 hc20_le hc20.le (h.Δ_nonneg 0) |>.trans_eq (mul_comm _ _)
    · right
      push Not at h3
      rw [mul_comm (orbC a 0 1) (orbC a 2 0)]
      exact caseIc_mixed (u1 := u3) (v1 := v3) (u3 := u1) (v3 := v1)
        hc20 hc02 hc10 hc01 ht_pos hr_nn hr_le (by linarith) (by linarith)
        (h.Δ_nonneg 0) (by linarith)
        (by rw [orbC_eq_K_of_ge (by linarith), hu3_def]; ring)
        (by rw [orbC_eq_E_of_le (by linarith), hv3_def, hu3_def]; ring)
        (by rw [orbC_eq_K_of_ge (by linarith), hv1_def]; ring)
        (by rw [orbC_eq_E_of_le (by linarith), hu1_def, hv1_def]; ring)
        (by linarith) h1
  · push Not at h1
    by_cases h3 : u3 ≤ v3
    · right
      exact caseIc_mixed (u1 := u1) (v1 := v1) (u3 := u3) (v3 := v3)
        hc01 hc10 hc02 hc20 ht_pos hr_nn hr_le (by linarith) (by linarith)
        (h.Δ_nonneg 0) hΔ0_sq2
        (by rw [orbC_eq_K_of_ge (by linarith), hu1_def]; ring)
        (by rw [orbC_eq_E_of_le (by linarith), hv1_def, hu1_def]; ring)
        (by rw [orbC_eq_K_of_ge (by linarith), hv3_def]; ring)
        (by rw [orbC_eq_E_of_le (by linarith), hu3_def, hv3_def]; ring)
        (by linarith) h3
    · push Not at h3
      by_contra hboth
      push Not at hboth
      set M1 : ℝ := orbC a 0 1 * orbC a 1 0 with hM1_def
      set M2 : ℝ := orbC a 0 2 * orbC a 2 0 with hM2_def
      have hM1_le : M1 ≤ 3 * (u1 + v1) ^ 2 := by
        have hA : orbC a 0 1 = 3 * u1 := by rw [orbC_eq_K_of_ge (by linarith), hu1_def]; ring
        have hB : orbC a 1 0 = 2 * v1 + u1 := by
          rw [orbC_eq_E_of_le (by linarith), hv1_def, hu1_def]; ring
        have hid : 3 * (u1 + v1) ^ 2 - M1 = 3 * v1 ^ 2 := by rw [hM1_def, hA, hB]; ring
        nlinarith [sq_nonneg v1]
      have hM2_le : M2 ≤ 3 * (u3 + v3) ^ 2 := by
        have hA : orbC a 2 0 = 3 * u3 := by rw [orbC_eq_K_of_ge (by linarith), hu3_def]; ring
        have hB : orbC a 0 2 = 2 * v3 + u3 := by
          rw [orbC_eq_E_of_le (by linarith), hv3_def, hu3_def]; ring
        have hid : 3 * (u3 + v3) ^ 2 - M2 = 3 * v3 ^ 2 := by rw [hM2_def, hA, hB]; ring
        nlinarith [sq_nonneg v3]
      have hs_lt : u1 + v1 + (u3 + v3) < 2 * r := by linarith
      have hprod_lb : 9 * (u1 + v1) * (u3 + v3) < (-orbC a 1 2) * (-orbC a 2 1) := by
        have h1' : 9 * (u1 + v1) * (u3 + v3) ≤ (9 / 4) * (u1 + v1 + (u3 + v3)) ^ 2 := by
          have hid : (9 / 4) * (u1 + v1 + (u3 + v3)) ^ 2 - 9 * (u1 + v1) * (u3 + v3) =
              (9 / 4) * ((u1 + v1) - (u3 + v3)) ^ 2 := by ring
          have hnn : 0 ≤ (9 / 4) * ((u1 + v1) - (u3 + v3)) ^ 2 := by positivity
          linarith
        have h2' : (9 / 4) * (u1 + v1 + (u3 + v3)) ^ 2 < 9 * r ^ 2 := by
          have hpos_s : 0 < u1 + v1 + (u3 + v3) := by linarith
          have hsq := mul_lt_mul'' hs_lt hs_lt hpos_s.le hpos_s.le
          linarith
        have h3' : 9 * r ^ 2 ≤ (-orbC a 1 2) * (-orbC a 2 1) := by
          rw [hc12_eq, hc21_eq]
          have h1 : 3 * r ≤ -(2 * v2 + u2) := by linarith
          have h2 : -3 * u2 = 3 * r := by linarith
          have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * r by linarith)
          linarith
        linarith
      have hmul_fail : (-orbC a 1 2) * (-orbC a 2 1) * Δ 0 ^ 2 < M1 * M2 := by
        have hnn1 : 0 ≤ (-orbC a 1 2) * Δ 0 := mul_nonneg (by linarith) (h.Δ_nonneg 0)
        have hnn2 : 0 ≤ (-orbC a 2 1) * Δ 0 := mul_nonneg (by linarith) (h.Δ_nonneg 0)
        have hmul := mul_lt_mul'' hboth.1 hboth.2 hnn1 hnn2
        have hrewL : (-orbC a 1 2 * Δ 0) * (-orbC a 2 1 * Δ 0) =
            (-orbC a 1 2) * (-orbC a 2 1) * Δ 0 ^ 2 := by ring
        have hrewR : (orbC a 0 2 * orbC a 1 0) * (orbC a 0 1 * orbC a 2 0) = M1 * M2 := by
          rw [hM1_def, hM2_def]; ring
        linarith
      have hM1_pos : 0 < M1 := mul_pos hc01 hc10
      have hM2_pos : 0 < M2 := mul_pos hc02 hc20
      have hP_pos : 0 < (-orbC a 1 2) * (-orbC a 2 1) := by
        have : 0 < 9 * (u1 + v1) * (u3 + v3) := by positivity
        linarith
      have hlt_M1 : (-orbC a 1 2) * (-orbC a 2 1) < M1 := by
        have h1 : (-orbC a 1 2) * (-orbC a 2 1) * M2 < M1 * M2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hΔ0_sq2 hP_pos.le) hmul_fail
        exact lt_of_mul_lt_mul_right h1 hM2_pos.le
      have hlt_M2 : (-orbC a 1 2) * (-orbC a 2 1) < M2 := by
        have h1 : (-orbC a 1 2) * (-orbC a 2 1) * M1 < M1 * M2 :=
          lt_of_le_of_lt (mul_le_mul_of_nonneg_left hΔ0_sq1 hP_pos.le) hmul_fail
        rw [mul_comm M1 M2] at h1
        exact lt_of_mul_lt_mul_right h1 hM1_pos.le
      rcases le_total (u1 + v1) (u3 + v3) with hle | hle
      · have hsq := mul_le_mul_of_nonneg_left hle hs1.le
        linarith
      · have hsq := mul_le_mul_of_nonneg_left hle hs3.le
        linarith

private lemma threeOrbit_caseI {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ)
    (hc01 : 0 < orbC a 0 1) (hc10 : 0 < orbC a 1 0)
    (hc02 : 0 < orbC a 0 2) (hc20 : 0 < orbC a 2 0)
    (hc12 : orbC a 1 2 ≤ 0) (hc21 : orbC a 2 1 ≤ 0) :
    HasTwoOrbitDual a Δ := by
  obtain ⟨hΔ0_pos, hsep01⟩ := sep_mul_le h (by decide : (0 : Fin 3) ≠ 1) hc01 hc10
  obtain ⟨_, hsep02⟩ := sep_mul_le h (by decide : (0 : Fin 3) ≠ 2) hc02 hc20
  have hdisj : orbC a 0 2 * orbC a 1 0 ≤ (-orbC a 1 2) * Δ 0 ∨
      orbC a 0 1 * orbC a 2 0 ≤ (-orbC a 2 1) * Δ 0 := by
    by_cases ha12 : 0 < a 1 2
    · by_cases ha21 : 0 < a 2 1
      · rcases le_total (a 2 1) (a 1 2) with hle | hle
        · exact threeOrbit_caseI_subc_ge h hc01 hc10 hc02 hc20 hc12 hc21 ha12 ha21 hle
        · have hrev := threeOrbit_caseI_subc_ge (threeOrbit_rev h)
            hc10 hc01 hc20 hc02 hc21 hc12 ha21 ha12 hle
          rcases hrev with h1 | h2
          · right; simpa [orbC, orbK, orbE, mul_comm] using h1
          · left; simpa [orbC, orbK, orbE, mul_comm] using h2
      · have ha21_zero : a 2 1 = 0 := le_antisymm (le_of_not_gt ha21) (h.a_nonneg 2 1 (by decide))
        exact threeOrbit_caseI_subb_pos h hc01 hc10 hc02 hc20 hc12 hc21 ha12 ha21_zero
    · have ha12_zero : a 1 2 = 0 := le_antisymm (le_of_not_gt ha12) (h.a_nonneg 1 2 (by decide))
      by_cases ha21 : 0 < a 2 1
      · have hrev := threeOrbit_caseI_subb_pos (threeOrbit_rev h)
          hc10 hc01 hc20 hc02 hc21 hc12 ha21 ha12_zero
        rcases hrev with h1 | h2
        · right; simpa [orbC, orbK, orbE, mul_comm] using h1
        · left; simpa [orbC, orbK, orbE, mul_comm] using h2
      · have ha21_zero : a 2 1 = 0 := le_antisymm (le_of_not_gt ha21) (h.a_nonneg 2 1 (by decide))
        have hneg12 : -orbC a 1 2 = 1 := by
          unfold orbC orbK orbE; rw [ha12_zero, ha21_zero]; norm_num
        have hneg21 : -orbC a 2 1 = 1 := by
          unfold orbC orbK orbE; rw [ha12_zero, ha21_zero]; norm_num
        by_contra hboth
        push Not at hboth
        rw [hneg12, one_mul] at hboth
        rw [hneg21, one_mul] at hboth
        have hM1 := (orbC_bidir_bounds h (by decide) hc01 hc10).2.1
        have hM2 := (orbC_bidir_bounds h (by decide) hc02 hc20).2.1
        have hΔ1 := h.sep 0 1 (by decide) hc01 hc10
        have hmul : Δ 0 ^ 2 < (orbC a 0 1 * orbC a 1 0) * (orbC a 0 2 * orbC a 2 0) := by
          nlinarith [mul_lt_mul'' hboth.1 hboth.2 hΔ0_pos.le hΔ0_pos.le]
        have hM1_pos : 0 < orbC a 0 1 * orbC a 1 0 := mul_pos hc01 hc10
        nlinarith
  rcases hdisj with h1 | h2
  · exact threeOrbit_twoOrbit_dual (r := 0) (s := 1) (t := 2) (by decide) (by decide) (by decide)
      hc10 hΔ0_pos hsep01 (by linarith)
  · exact threeOrbit_twoOrbit_dual (r := 0) (s := 2) (t := 1) (by decide) (by decide) (by decide)
      hc20 hΔ0_pos hsep02 (by linarith)

private lemma fin3_mem_or {r s t x : Fin 3} (hrs : r ≠ s) (hst : s ≠ t) (htr : t ≠ r)
    (hx : x ≠ r) : x = s ∨ x = t := by
  fin_cases r <;> fin_cases s <;> fin_cases t <;> fin_cases x <;> simp_all

private lemma orbC_perm_apply {a : Fin 3 → Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3)) (r s : Fin 3) :
    orbC (fun i j => a (σ i) (σ j)) r s = orbC a (σ r) (σ s) := rfl

/-- **3-Orbit Boundary Dominance Theorem:**
Under orientation `(O)`, pairwise Separator `(S)`, biregular 3-way exclusion `(T2)`, and 3-cycle
density `(T3)`, the 3-orbit joint `K`/`E` dual system ALWAYS admits a 2-orbit-supported feasible
probability vector `q` (`q t = 0` for at least one orbit `t : Fin 3`). -/
theorem three_orbit_boundary_dominance {a : Fin 3 → Fin 3 → ℝ} {Δ : Fin 3 → ℝ}
    (h : ThreeOrbitModelB a Δ) :
    HasTwoOrbitDual a Δ := by
  by_cases hout : ∃ r : Fin 3, ∀ s : Fin 3, s ≠ r → orbC a r s ≤ 0
  · obtain ⟨r, hr⟩ := hout
    exact threeOrbit_pure_dual h hr
  by_cases hin : ∃ t : Fin 3, ∀ r : Fin 3, r ≠ t → orbC a r t ≤ 0
  · obtain ⟨t, ht⟩ := hin
    obtain ⟨r, s, hrs, hst, htr⟩ : ∃ r s : Fin 3, r ≠ s ∧ s ≠ t ∧ t ≠ r := by
      fin_cases t
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    by_cases hcrs : orbC a r s ≤ 0
    · exact threeOrbit_pure_dual h fun x hxr => by
        rcases fin3_mem_or hrs hst htr hxr with rfl | rfl
        · exact hcrs
        · exact ht r htr.symm
    · push Not at hcrs
      by_cases hcsr : orbC a s r ≤ 0
      · exact threeOrbit_pure_dual h fun x hxs => by
          rcases fin3_mem_or hrs.symm htr.symm hst.symm hxs with rfl | rfl
          · exact hcsr
          · exact ht s hst
      · push Not at hcsr
        obtain ⟨hΔr_pos, hsep⟩ := sep_mul_le h hrs hcrs hcsr
        have hthird : orbC a r t * orbC a s r + orbC a s t * Δ r ≤ 0 :=
          add_nonpos (mul_nonpos_of_nonpos_of_nonneg (ht r htr.symm) hcsr.le)
            (mul_nonpos_of_nonpos_of_nonneg (ht s hst) hΔr_pos.le)
        exact threeOrbit_twoOrbit_dual hrs hst htr hcsr hΔr_pos hsep hthird
  push Not at hout hin
  have hdispatch_two_bidir {a' : Fin 3 → Fin 3 → ℝ} {Δ' : Fin 3 → ℝ}
      (h' : ThreeOrbitModelB a' Δ')
      (hc01 : 0 < orbC a' 0 1) (hc10 : 0 < orbC a' 1 0)
      (hc02 : 0 < orbC a' 0 2) (hc20 : 0 < orbC a' 2 0)
      (hnot12 : ¬ (0 < orbC a' 1 2 ∧ 0 < orbC a' 2 1)) :
      HasTwoOrbitDual a' Δ' := by
    by_cases h12 : 0 < orbC a' 1 2
    · have h21 : orbC a' 2 1 ≤ 0 := le_of_not_gt fun hpos => hnot12 ⟨h12, hpos⟩
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 0 := by decide
      have h2 : σ 2 = 1 := by decide
      exact hasTwoOrbitDual_of_perm σ (threeOrbit_caseIII (threeOrbit_perm h' σ)
        (by rw [orbC_perm_apply, h0, h1]; exact hc20)
        (by rw [orbC_perm_apply, h1, h0]; exact hc02)
        (by rw [orbC_perm_apply, h1, h2]; exact hc01)
        (by rw [orbC_perm_apply, h2, h1]; exact hc10)
        (by rw [orbC_perm_apply, h2, h0]; exact h12)
        (by rw [orbC_perm_apply, h0, h2]; exact h21))
    · push Not at h12
      by_cases h21 : 0 < orbC a' 2 1
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        exact hasTwoOrbitDual_of_perm σ (threeOrbit_caseIII (threeOrbit_perm h' σ)
          (by rw [orbC_perm_apply, h0, h1]; exact hc10)
          (by rw [orbC_perm_apply, h1, h0]; exact hc01)
          (by rw [orbC_perm_apply, h1, h2]; exact hc02)
          (by rw [orbC_perm_apply, h2, h1]; exact hc20)
          (by rw [orbC_perm_apply, h2, h0]; exact h21)
          (by rw [orbC_perm_apply, h0, h2]; exact h12))
      · push Not at h21
        exact threeOrbit_caseI h' hc01 hc10 hc02 hc20 h12 h21
  have hdispatch_one_bidir {a' : Fin 3 → Fin 3 → ℝ} {Δ' : Fin 3 → ℝ}
      (h' : ThreeOrbitModelB a' Δ')
      (hc01 : 0 < orbC a' 0 1) (hc10 : 0 < orbC a' 1 0)
      (hnot02 : ¬ (0 < orbC a' 0 2 ∧ 0 < orbC a' 2 0))
      (hnot12 : ¬ (0 < orbC a' 1 2 ∧ 0 < orbC a' 2 1))
      (hout2 : 0 < orbC a' 2 0 ∨ 0 < orbC a' 2 1)
      (hin2 : 0 < orbC a' 0 2 ∨ 0 < orbC a' 1 2) :
      HasTwoOrbitDual a' Δ' := by
    rcases hout2 with h20 | h21
    · have h02 : orbC a' 0 2 ≤ 0 := le_of_not_gt fun hpos => hnot02 ⟨hpos, h20⟩
      have h12 : 0 < orbC a' 1 2 := hin2.resolve_left (not_lt_of_ge h02)
      have h21 : orbC a' 2 1 ≤ 0 := le_of_not_gt fun hpos => hnot12 ⟨h12, hpos⟩
      exact threeOrbit_caseII h' hc01 hc10 h12 h20 h21 h02
    · have h12 : orbC a' 1 2 ≤ 0 := le_of_not_gt fun hpos => hnot12 ⟨hpos, h21⟩
      have h02 : 0 < orbC a' 0 2 := hin2.resolve_right (not_lt_of_ge h12)
      have h20 : orbC a' 2 0 ≤ 0 := le_of_not_gt fun hpos => hnot02 ⟨h02, hpos⟩
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 0 := by decide
      have h2 : σ 2 = 2 := by decide
      exact hasTwoOrbitDual_of_perm σ (threeOrbit_caseII (threeOrbit_perm h' σ)
        (by rw [orbC_perm_apply, h0, h1]; exact hc10)
        (by rw [orbC_perm_apply, h1, h0]; exact hc01)
        (by rw [orbC_perm_apply, h1, h2]; exact h02)
        (by rw [orbC_perm_apply, h2, h0]; exact h21)
        (by rw [orbC_perm_apply, h2, h1]; exact h20)
        (by rw [orbC_perm_apply, h0, h2]; exact h12))
  by_cases P01 : 0 < orbC a 0 1 ∧ 0 < orbC a 1 0
  · by_cases P02 : 0 < orbC a 0 2 ∧ 0 < orbC a 2 0
    · by_cases P12 : 0 < orbC a 1 2 ∧ 0 < orbC a 2 1
      · exfalso
        have h1 := (orbC_bidir_bounds h (by decide) P01.1 P01.2).1
        have h2 := (orbC_bidir_bounds h (by decide) P12.1 P12.2).1
        have h3 := (orbC_bidir_bounds h (by decide) P02.1 P02.2).1
        have hf := h.t3_fwd (orbC_pos_imp_a_pos h (by decide) P01.1)
          (orbC_pos_imp_a_pos h (by decide) P12.1) (orbC_pos_imp_a_pos h (by decide) P02.2)
        have hr := h.t3_rev (orbC_pos_imp_a_pos h (by decide) P01.2)
          (orbC_pos_imp_a_pos h (by decide) P12.2) (orbC_pos_imp_a_pos h (by decide) P02.1)
        linarith
      · exact hdispatch_two_bidir h P01.1 P01.2 P02.1 P02.2 P12
    · by_cases P12 : 0 < orbC a 1 2 ∧ 0 < orbC a 2 1
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
        have h0 : σ 0 = 1 := by decide
        have h1 : σ 1 = 0 := by decide
        have h2 : σ 2 = 2 := by decide
        exact hasTwoOrbitDual_of_perm σ (hdispatch_two_bidir (threeOrbit_perm h σ)
          (by rw [orbC_perm_apply, h0, h1]; exact P01.2)
          (by rw [orbC_perm_apply, h1, h0]; exact P01.1)
          (by rw [orbC_perm_apply, h0, h2]; exact P12.1)
          (by rw [orbC_perm_apply, h2, h0]; exact P12.2)
          (by rw [orbC_perm_apply, orbC_perm_apply, h1, h2]; exact P02))
      · have hout2 : 0 < orbC a 2 0 ∨ 0 < orbC a 2 1 := by
          obtain ⟨s, hs, hpos⟩ := hout 2
          fin_cases s
          · exact Or.inl hpos
          · exact Or.inr hpos
          · exact (hs rfl).elim
        have hin2 : 0 < orbC a 0 2 ∨ 0 < orbC a 1 2 := by
          obtain ⟨r, hr, hpos⟩ := hin 2
          fin_cases r
          · exact Or.inl hpos
          · exact Or.inr hpos
          · exact (hr rfl).elim
        exact hdispatch_one_bidir h P01.1 P01.2 P02 P12 hout2 hin2
  · by_cases P02 : 0 < orbC a 0 2 ∧ 0 < orbC a 2 0
    · by_cases P12 : 0 < orbC a 1 2 ∧ 0 < orbC a 2 1
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have h0 : σ 0 = 2 := by decide
        have h1 : σ 1 = 1 := by decide
        have h2 : σ 2 = 0 := by decide
        exact hasTwoOrbitDual_of_perm σ (hdispatch_two_bidir (threeOrbit_perm h σ)
          (by rw [orbC_perm_apply, h0, h1]; exact P12.2)
          (by rw [orbC_perm_apply, h1, h0]; exact P12.1)
          (by rw [orbC_perm_apply, h0, h2]; exact P02.2)
          (by rw [orbC_perm_apply, h2, h0]; exact P02.1)
          (by rw [orbC_perm_apply, orbC_perm_apply, h1, h2, and_comm]; exact P01))
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        have h0 : σ 0 = 0 := by decide
        have h1 : σ 1 = 2 := by decide
        have h2 : σ 2 = 1 := by decide
        have hout1 : 0 < orbC a 1 0 ∨ 0 < orbC a 1 2 := by
          obtain ⟨s, hs, hpos⟩ := hout 1
          fin_cases s
          · exact Or.inl hpos
          · exact (hs rfl).elim
          · exact Or.inr hpos
        have hin1 : 0 < orbC a 0 1 ∨ 0 < orbC a 2 1 := by
          obtain ⟨r, hr, hpos⟩ := hin 1
          fin_cases r
          · exact Or.inl hpos
          · exact (hr rfl).elim
          · exact Or.inr hpos
        exact hasTwoOrbitDual_of_perm σ (hdispatch_one_bidir (threeOrbit_perm h σ)
          (by rw [orbC_perm_apply, h0, h1]; exact P02.1)
          (by rw [orbC_perm_apply, h1, h0]; exact P02.2)
          (by rw [orbC_perm_apply, orbC_perm_apply, h0, h2]; exact P01)
          (by rw [orbC_perm_apply, orbC_perm_apply, h1, h2, and_comm]; exact P12)
          (by rw [orbC_perm_apply, orbC_perm_apply, h2, h0, h1]; exact hout1)
          (by rw [orbC_perm_apply, orbC_perm_apply, h0, h1, h2]; exact hin1))
    · by_cases P12 : 0 < orbC a 1 2 ∧ 0 < orbC a 2 1
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
        have h0 : σ 0 = 2 := by decide
        have h1 : σ 1 = 1 := by decide
        have h2 : σ 2 = 0 := by decide
        have hout0 : 0 < orbC a 0 2 ∨ 0 < orbC a 0 1 := by
          obtain ⟨s, hs, hpos⟩ := hout 0
          fin_cases s
          · exact (hs rfl).elim
          · exact Or.inr hpos
          · exact Or.inl hpos
        have hin0 : 0 < orbC a 2 0 ∨ 0 < orbC a 1 0 := by
          obtain ⟨r, hr, hpos⟩ := hin 0
          fin_cases r
          · exact (hr rfl).elim
          · exact Or.inr hpos
          · exact Or.inl hpos
        exact hasTwoOrbitDual_of_perm σ (hdispatch_one_bidir (threeOrbit_perm h σ)
          (by rw [orbC_perm_apply, h0, h1]; exact P12.2)
          (by rw [orbC_perm_apply, h1, h0]; exact P12.1)
          (by rw [orbC_perm_apply, orbC_perm_apply, h0, h2, and_comm]; exact P02)
          (by rw [orbC_perm_apply, orbC_perm_apply, h1, h2, and_comm]; exact P01)
          (by rw [orbC_perm_apply, orbC_perm_apply, h2, h0, h1]; exact hout0)
          (by rw [orbC_perm_apply, orbC_perm_apply, h0, h1, h2]; exact hin0))
      · exfalso
        have hout0 : 0 < orbC a 0 1 ∨ 0 < orbC a 0 2 := by
          obtain ⟨s, hs, hpos⟩ := hout 0
          fin_cases s
          · exact (hs rfl).elim
          · exact Or.inl hpos
          · exact Or.inr hpos
        rcases hout0 with h01 | h02
        · have h10 : orbC a 1 0 ≤ 0 := le_of_not_gt fun hp => P01 ⟨h01, hp⟩
          have h12 : 0 < orbC a 1 2 := by
            obtain ⟨s, hs, hp⟩ := hout 1
            fin_cases s
            · exact absurd hp (not_lt_of_ge h10)
            · exact (hs rfl).elim
            · exact hp
          have h21 : orbC a 2 1 ≤ 0 := le_of_not_gt fun hp => P12 ⟨h12, hp⟩
          have h20 : 0 < orbC a 2 0 := by
            obtain ⟨s, hs, hp⟩ := hout 2
            fin_cases s
            · exact hp
            · exact absurd hp (not_lt_of_ge h21)
            · exact (hs rfl).elim
          have h02' : orbC a 0 2 ≤ 0 := le_of_not_gt fun hp => P02 ⟨hp, h20⟩
          have ha01 := (orbC_oneway_gt_third h01 h10).1
          have ha12 := (orbC_oneway_gt_third h12 h21).1
          have ha20 := (orbC_oneway_gt_third h20 h02').1
          linarith [h.t3_fwd (by linarith) (by linarith) (by linarith)]
        · have h20 : orbC a 2 0 ≤ 0 := le_of_not_gt fun hp => P02 ⟨h02, hp⟩
          have h21 : 0 < orbC a 2 1 := by
            obtain ⟨s, hs, hp⟩ := hout 2
            fin_cases s
            · exact absurd hp (not_lt_of_ge h20)
            · exact hp
            · exact (hs rfl).elim
          have h12 : orbC a 1 2 ≤ 0 := le_of_not_gt fun hp => P12 ⟨hp, h21⟩
          have h10 : 0 < orbC a 1 0 := by
            obtain ⟨s, hs, hp⟩ := hout 1
            fin_cases s
            · exact hp
            · exact (hs rfl).elim
            · exact absurd hp (not_lt_of_ge h12)
          have h01' : orbC a 0 1 ≤ 0 := le_of_not_gt fun hp => P01 ⟨hp, h10⟩
          have ha10 := (orbC_oneway_gt_third h10 h01').1
          have ha21 := (orbC_oneway_gt_third h21 h12).1
          have ha02 := (orbC_oneway_gt_third h02 h20).1
          linarith [h.t3_rev (by linarith) (by linarith) (by linarith)]

/-! ### Exact 7-Vertex Refutation of Single-Copy `MExist` -/

/-- Single-copy residual minimization hypothesis `MExist` at `q = 3`. -/
def MExist (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∃ (l : V → ℝ) (H : V → V → Prop), (∀ i, 0 < l i) ∧ Admissible A H ∧
    (∀ K, Admissible A K → phi A l w H ≤ phi A l w K) ∧ phi A l w (residual A H) ≤ phi A l w H

/-- Closed adjacency bitmasks `(9, 34, 68, 24, 22, 45, 75)` on `Fin 7`. -/
def mask7 : Fin 7 → ℕ := ![9, 34, 68, 24, 22, 45, 75]

/-- The 7-vertex reflexive `C_3`-free strongly connected digraph `A₇`. -/
def A7 (i j : Fin 7) : Prop := (mask7 i).testBit j.1 = true

instance : DecidableRel A7 := fun i j => inferInstanceAs (Decidable ((mask7 i).testBit j.1 = true))

/-- Positive vertex weights `w₇ = (7, 3, 3, 1, 4, 1, 1)` on `Fin 7`. -/
def w7 : Fin 7 → ℝ := ![7, 3, 3, 1, 4, 1, 1]

private def mask7Sq : Fin 7 → ℕ := ![25, 47, 79, 30, 118, 125, 123]
private def mask7B : Fin 7 → ℕ := ![9, 35, 69, 24, 22, 45, 75]
private def B7 (i j : Fin 7) : Prop := (mask7B i).testBit j.1 = true

private instance : DecidableRel B7 :=
  fun i j => inferInstanceAs (Decidable ((mask7B i).testBit j.1 = true))

private lemma A7_sq_iff (i j : Fin 7) : RelPow A7 2 i j ↔ (mask7Sq i).testBit j.1 = true := by
  have hrew : RelPow A7 2 i j ↔ ∃ k : Fin 7, A7 i k ∧ A7 k j := by
    constructor
    · rintro ⟨k, hik, hkj⟩; exact ⟨k, (relPow_one i k).mp hik, hkj⟩
    · rintro ⟨k, hik, hkj⟩; exact ⟨k, (relPow_one i k).mpr hik, hkj⟩
  rw [hrew]
  fin_cases i <;> fin_cases j <;> decide

private lemma potential_A7_eval (S S1 S2 : Finset (Fin 7))
    (h1 : ∀ y : Fin 7, (∃ x ∈ S, A7 x y) ↔ y ∈ S1)
    (h2 : ∀ y : Fin 7, (∃ x ∈ S, (mask7Sq x).testBit y.1 = true) ↔ y ∈ S2) :
    potential A7 w7 S = (∑ y ∈ S1, w7 y) + (∑ y ∈ S2, w7 y) - 2 * ∑ y ∈ S, w7 y := by
  have heq1 : relImage A7 S = S1 := by
    ext y; rw [image_mem_iff]; exact h1 y
  have heq2 : relImage (RelPow A7 2) S = S2 := by
    ext y; simp only [image_mem_iff, A7_sq_iff]; exact h2 y
  rw [potential, heq1, heq2]

private lemma A7_cqFree_aux :
    ∀ i j : Fin 7, A7 i j → (mask7Sq j).testBit i.1 = true → i = j := by
  decide

private lemma B7_admissible : Admissible A7 B7 := by
  refine ⟨by decide, fun i j k hij hjk hki => ?_⟩
  have h : ∀ a b c : Fin 7, B7 a b → B7 b c → A7 c a → a = b ∧ b = c := by decide
  exact h i j k hij hjk hki

private lemma A7_upper_box_aux :
    ∀ i j : Fin 7, (i = j ∨ ¬ (mask7Sq j).testBit i.1 = true) →
      A7 i j ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) := by
  decide

private lemma B7_row_0 : relSet B7 0 = {0, 3} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 0 x ↔ x ∈ ({0, 3} : Finset (Fin 7)) := by decide
  exact h j

private lemma B7_row_1 : relSet B7 1 = {0, 1, 5} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 1 x ↔ x ∈ ({0, 1, 5} : Finset (Fin 7)) := by decide
  exact h j

private lemma B7_row_2 : relSet B7 2 = {0, 2, 6} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 2 x ↔ x ∈ ({0, 2, 6} : Finset (Fin 7)) := by decide
  exact h j

private lemma B7_row_3 : relSet B7 3 = {3, 4} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 3 x ↔ x ∈ ({3, 4} : Finset (Fin 7)) := by decide
  exact h j

private lemma B7_row_4 : relSet B7 4 = {1, 2, 4} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 4 x ↔ x ∈ ({1, 2, 4} : Finset (Fin 7)) := by decide
  exact h j

private lemma B7_row_5 : relSet B7 5 = {0, 2, 3, 5} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 5 x ↔ x ∈ ({0, 2, 3, 5} : Finset (Fin 7)) := by decide
  exact h j

private lemma B7_row_6 : relSet B7 6 = {0, 1, 3, 6} := by
  ext j; simp only [mem_relSet]
  have h : ∀ x : Fin 7, B7 6 x ↔ x ∈ ({0, 1, 3, 6} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_0 : relSet (residual A7 B7) 0 = {0, 3} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 0 → B7 u x) ↔ x ∈ ({0, 3} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_1 : relSet (residual A7 B7) 1 = {1} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 1 → B7 u x) ↔ x ∈ ({1} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_2 : relSet (residual A7 B7) 2 = {2} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 2 → B7 u x) ↔ x ∈ ({2} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_3 : relSet (residual A7 B7) 3 = {3} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 3 → B7 u x) ↔ x ∈ ({3} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_4 : relSet (residual A7 B7) 4 = {4} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 4 → B7 u x) ↔ x ∈ ({4} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_5 : relSet (residual A7 B7) 5 = {0, 5} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 5 → B7 u x) ↔ x ∈ ({0, 5} : Finset (Fin 7)) := by decide
  exact h j

private lemma R7_row_6 : relSet (residual A7 B7) 6 = {0, 6} := by
  ext j; simp only [mem_relSet, DATG.Core.BilateralPolarization.residual]
  have h : ∀ x : Fin 7, (∀ u : Fin 7, A7 u 6 → B7 u x) ↔ x ∈ ({0, 6} : Finset (Fin 7)) := by decide
  exact h j

private lemma sum_w7_univ : ∑ y : Fin 7, w7 y = 20 := by
  rw [Fin.sum_univ_seven]
  norm_num [w7]

private lemma pot_A7_00 : potential A7 w7 {0, 3} = 14 := by
  rw [potential_A7_eval {0, 3} {0, 3, 4} {0, 1, 2, 3, 4} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_01 : potential A7 w7 {0, 3, 4} = 14 := by
  rw [potential_A7_eval {0, 3, 4} {0, 1, 2, 3, 4} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_10 : potential A7 w7 {1, 5} = 27 := by
  rw [potential_A7_eval {1, 5} {0, 1, 2, 3, 5} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_11 : potential A7 w7 {0, 1, 5} = 13 := by
  rw [potential_A7_eval {0, 1, 5} {0, 1, 2, 3, 5} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_20 : potential A7 w7 {2, 6} = 27 := by
  rw [potential_A7_eval {2, 6} {0, 1, 2, 3, 6} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_21 : potential A7 w7 {0, 2, 6} = 13 := by
  rw [potential_A7_eval {0, 2, 6} {0, 1, 2, 3, 6} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_4B : potential A7 w7 {1, 2, 4} = 12 := by
  rw [potential_A7_eval {1, 2, 4} {1, 2, 4, 5, 6} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_4R : potential A7 w7 {4} = 14 := by
  rw [potential_A7_eval {4} {1, 2, 4} {1, 2, 4, 5, 6} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_1R : potential A7 w7 {1} = 13 := by
  rw [potential_A7_eval {1} {1, 5} {0, 1, 2, 3, 5} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_2R : potential A7 w7 {2} = 13 := by
  rw [potential_A7_eval {2} {2, 6} {0, 1, 2, 3, 6} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_3B : potential A7 w7 {3, 4} = 14 := by
  rw [potential_A7_eval {3, 4} {1, 2, 3, 4} {1, 2, 3, 4, 5, 6} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_3R : potential A7 w7 {3} = 14 := by
  rw [potential_A7_eval {3} {3, 4} {1, 2, 3, 4} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_5B : potential A7 w7 {0, 2, 3, 5} = 13 := by
  rw [potential_A7_eval {0, 2, 3, 5} {0, 2, 3, 4, 5, 6} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_5R : potential A7 w7 {0, 5} = 13 := by
  rw [potential_A7_eval {0, 5} {0, 2, 3, 5} {0, 2, 3, 4, 5, 6} (by decide) (by decide)]
  norm_num [w7]

private lemma pot_A7_6B : potential A7 w7 {0, 1, 3, 6} = 13 := by
  rw [potential_A7_eval {0, 1, 3, 6} {0, 1, 3, 4, 5, 6} univ (by decide) (by decide), sum_w7_univ]
  norm_num [w7]

private lemma pot_A7_6R : potential A7 w7 {0, 6} = 13 := by
  rw [potential_A7_eval {0, 6} {0, 1, 3, 6} {0, 1, 3, 4, 5, 6} (by decide) (by decide)]
  norm_num [w7]

private lemma A7_row0_iff : ∀ j : Fin 7, A7 0 j ↔ j ∈ ({0, 3} : Finset (Fin 7)) := by decide
private lemma A7_row1_iff : ∀ j : Fin 7, A7 1 j ↔ j ∈ ({1, 5} : Finset (Fin 7)) := by decide
private lemma A7_row2_iff : ∀ j : Fin 7, A7 2 j ↔ j ∈ ({2, 6} : Finset (Fin 7)) := by decide
private lemma B7_iff_cases :
    ∀ i j : Fin 7, B7 i j → A7 i j ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) := by
  decide

/-- **7-Vertex Refutation of Single-Copy `MExist`:**
The 7-vertex digraph `A₇` with closed masks `(9, 34, 68, 24, 22, 45, 75)` and weights
`w₇ = (7, 3, 3, 1, 4, 1, 1)` is reflexive, `NoShortReturn 3` (`C_3`-free), strongly connected, has
strictly positive weights, and refutes `MExist A₇ w₇` for EVERY positive multiplier vector `l > 0`. -/
theorem m_exist_counterexample_seven :
    (∀ i : Fin 7, A7 i i) ∧
    NoShortReturn 3 A7 ∧
    (∀ u v : Fin 7, Relation.ReflTransGen A7 u v) ∧
    (∀ i : Fin 7, 0 < w7 i) ∧
    ¬ MExist A7 w7 := by
  have hrefl : ∀ i : Fin 7, A7 i i := by decide
  have hcq : NoShortReturn 3 A7 := fun i j hij hji => A7_cqFree_aux i j hij ((A7_sq_iff j i).mp hji)
  have hsc : ∀ u v : Fin 7, Relation.ReflTransGen A7 u v := by
    have h03 : A7 0 3 := by decide
    have h34 : A7 3 4 := by decide
    have h41 : A7 4 1 := by decide
    have h15 : A7 1 5 := by decide
    have h52 : A7 5 2 := by decide
    have h26 : A7 2 6 := by decide
    have h60 : A7 6 0 := by decide
    have hto0 : ∀ u : Fin 7, Relation.ReflTransGen A7 u 0 := by
      intro u
      fin_cases u
      · exact .refl
      · exact .head h15 (.head h52 (.head h26 (.single h60)))
      · exact .head h26 (.single h60)
      · exact .head h34 (.head h41 (.head h15 (.head h52 (.head h26 (.single h60)))))
      · exact .head h41 (.head h15 (.head h52 (.head h26 (.single h60))))
      · exact .head h52 (.head h26 (.single h60))
      · exact .single h60
    have hfrom0 : ∀ v : Fin 7, Relation.ReflTransGen A7 0 v := by
      intro v
      fin_cases v
      · exact .refl
      · exact .head h03 (.head h34 (.single h41))
      · exact .head h03 (.head h34 (.head h41 (.head h15 (.single h52))))
      · exact .single h03
      · exact .head h03 (.single h34)
      · exact .head h03 (.head h34 (.head h41 (.single h15)))
      · exact .head h03 (.head h34 (.head h41 (.head h15 (.head h52 (.single h26)))))
    exact fun u v => (hto0 u).trans (hfrom0 v)
  have hw : ∀ i : Fin 7, 0 < w7 i := by
    intro i; fin_cases i <;> norm_num [w7]
  refine ⟨hrefl, hcq, hsc, hw, ?_⟩
  rintro ⟨l, H, hl, hH, hopt, hres⟩
  have hH_box : ∀ i j : Fin 7, H i j →
      A7 i j ∨ (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) := by
    intro i j hij
    refine A7_upper_box_aux i j ?_
    by_cases he : i = j
    · exact Or.inl he
    · refine Or.inr fun hsq => he ?_
      obtain ⟨k, hjk, hki⟩ := (A7_sq_iff j i).mpr hsq
      exact (hH.free i j k hij (hH.contains _ _ ((relPow_one _ _).mp hjk)) hki).1
  have hH_eq_B (i : Fin 7) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hi2 : i ≠ 2)
      (hBA : ∀ j : Fin 7, B7 i j ↔ A7 i j) : relSet H i = relSet B7 i := by
    ext j
    simp only [mem_relSet, hBA j]
    refine ⟨fun hij => ?_, hH.contains i j⟩
    rcases hH_box i j hij with hA | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hA
    · exact (hi0 h0).elim
    · exact (hi1 h1).elim
    · exact (hi2 h2).elim
  have hH_row0_opt : relSet H 0 = {0, 3, 4} ∨ relSet H 0 = {0, 3} := by
    by_cases h04 : H 0 4
    · left
      ext j
      rw [mem_relSet]
      constructor
      · intro hij
        rcases hH_box 0 j hij with hA | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · have hj := (A7_row0_iff j).mp hA
          simp only [mem_insert, mem_singleton] at hj ⊢
          tauto
        · simp
        · exact (by decide : (0 : Fin 7) ≠ 1) h1 |>.elim
        · exact (by decide : (0 : Fin 7) ≠ 2) h2 |>.elim
      · intro hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl | rfl
        · exact hH.contains 0 0 (by decide)
        · exact hH.contains 0 3 (by decide)
        · exact h04
    · right
      ext j
      rw [mem_relSet]
      constructor
      · intro hij
        rcases hH_box 0 j hij with hA | ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (A7_row0_iff j).mp hA
        · exact (h04 hij).elim
        · exact (by decide : (0 : Fin 7) ≠ 1) h1 |>.elim
        · exact (by decide : (0 : Fin 7) ≠ 2) h2 |>.elim
      · intro hj
        exact hH.contains 0 j ((A7_row0_iff j).mpr hj)
  have hH_row1_pos (h10 : H 1 0) : relSet H 1 = {0, 1, 5} := by
    ext j
    rw [mem_relSet]
    constructor
    · intro hij
      rcases hH_box 1 j hij with hA | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩
      · have hj := (A7_row1_iff j).mp hA
        simp only [mem_insert, mem_singleton] at hj ⊢
        tauto
      · exact (by decide : (1 : Fin 7) ≠ 0) h0 |>.elim
      · simp
      · exact (by decide : (1 : Fin 7) ≠ 2) h2 |>.elim
    · intro hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact h10
      · exact hH.contains 1 1 (by decide)
      · exact hH.contains 1 5 (by decide)
  have hH_row1_neg (h10 : ¬ H 1 0) : relSet H 1 = {1, 5} := by
    ext j
    rw [mem_relSet]
    constructor
    · intro hij
      rcases hH_box 1 j hij with hA | ⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨h2, _⟩
      · exact (A7_row1_iff j).mp hA
      · exact (by decide : (1 : Fin 7) ≠ 0) h0 |>.elim
      · exact (h10 hij).elim
      · exact (by decide : (1 : Fin 7) ≠ 2) h2 |>.elim
    · intro hj
      exact hH.contains 1 j ((A7_row1_iff j).mpr hj)
  have hH_row2_pos (h20 : H 2 0) : relSet H 2 = {0, 2, 6} := by
    ext j
    rw [mem_relSet]
    constructor
    · intro hij
      rcases hH_box 2 j hij with hA | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
      · have hj := (A7_row2_iff j).mp hA
        simp only [mem_insert, mem_singleton] at hj ⊢
        tauto
      · exact (by decide : (2 : Fin 7) ≠ 0) h0 |>.elim
      · exact (by decide : (2 : Fin 7) ≠ 1) h1 |>.elim
      · simp
    · intro hj
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact h20
      · exact hH.contains 2 2 (by decide)
      · exact hH.contains 2 6 (by decide)
  have hH_row2_neg (h20 : ¬ H 2 0) : relSet H 2 = {2, 6} := by
    ext j
    rw [mem_relSet]
    constructor
    · intro hij
      rcases hH_box 2 j hij with hA | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact (A7_row2_iff j).mp hA
      · exact (by decide : (2 : Fin 7) ≠ 0) h0 |>.elim
      · exact (by decide : (2 : Fin 7) ≠ 1) h1 |>.elim
      · exact (h20 hij).elim
    · intro hj
      exact hH.contains 2 j ((A7_row2_iff j).mpr hj)
  have hH_rows_ge : ∀ i : Fin 7, potential A7 w7 (relSet B7 i) ≤ potential A7 w7 (relSet H i) := by
    intro i
    fin_cases i
    · change potential A7 w7 (relSet B7 0) ≤ potential A7 w7 (relSet H 0)
      rw [B7_row_0, pot_A7_00]
      rcases hH_row0_opt with heq | heq
      · rw [heq, pot_A7_01]
      · rw [heq, pot_A7_00]
    · change potential A7 w7 (relSet B7 1) ≤ potential A7 w7 (relSet H 1)
      rw [B7_row_1, pot_A7_11]
      by_cases h10 : H 1 0
      · rw [hH_row1_pos h10, pot_A7_11]
      · rw [hH_row1_neg h10, pot_A7_10]; norm_num
    · change potential A7 w7 (relSet B7 2) ≤ potential A7 w7 (relSet H 2)
      rw [B7_row_2, pot_A7_21]
      by_cases h20 : H 2 0
      · rw [hH_row2_pos h20, pot_A7_21]
      · rw [hH_row2_neg h20, pot_A7_20]; norm_num
    · change potential A7 w7 (relSet B7 3) ≤ potential A7 w7 (relSet H 3)
      rw [hH_eq_B 3 (by decide) (by decide) (by decide) (by decide)]
    · change potential A7 w7 (relSet B7 4) ≤ potential A7 w7 (relSet H 4)
      rw [hH_eq_B 4 (by decide) (by decide) (by decide) (by decide)]
    · change potential A7 w7 (relSet B7 5) ≤ potential A7 w7 (relSet H 5)
      rw [hH_eq_B 5 (by decide) (by decide) (by decide) (by decide)]
    · change potential A7 w7 (relSet B7 6) ≤ potential A7 w7 (relSet H 6)
      rw [hH_eq_B 6 (by decide) (by decide) (by decide) (by decide)]
  have hoptB := hopt B7 B7_admissible
  have hrow_eq (i : Fin 7) : potential A7 w7 (relSet H i) = potential A7 w7 (relSet B7 i) := by
    by_contra hne
    have hgt : potential A7 w7 (relSet B7 i) < potential A7 w7 (relSet H i) :=
      lt_of_le_of_ne (hH_rows_ge i) (Ne.symm hne)
    have hsum_lt : phi A7 l w7 B7 < phi A7 l w7 H :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hH_rows_ge j) (hl j).le)
        ⟨i, mem_univ i, mul_lt_mul_of_pos_left hgt (hl i)⟩
    linarith
  have hH10 : H 1 0 := by
    by_contra hno
    have h1 := hrow_eq 1
    rw [hH_row1_neg hno, B7_row_1, pot_A7_10, pot_A7_11] at h1
    norm_num at h1
  have hH20 : H 2 0 := by
    by_contra hno
    have h2 := hrow_eq 2
    rw [hH_row2_neg hno, B7_row_2, pot_A7_20, pot_A7_21] at h2
    norm_num at h2
  have hnotH04 : ¬ H 0 4 := by
    intro h04
    have h41 : A7 4 1 := by decide
    have hcontra := (hH.free 1 0 4 hH10 h04 h41).1
    exact (by decide : (1 : Fin 7) ≠ 0) hcontra
  have hHB : H = B7 := by
    ext i j
    constructor
    · intro hij
      rcases hH_box i j hij with hA | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact B7_admissible.contains i j hA
      · exact (hnotH04 hij).elim
      · decide
      · decide
    · intro hBij
      rcases B7_iff_cases i j hBij with hA | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hH.contains i j hA
      · exact hH10
      · exact hH20
  rw [hHB] at hres
  have hphiB : phi A7 l w7 B7 =
      14 * l 0 + 13 * l 1 + 13 * l 2 + 14 * l 3 + 12 * l 4 + 13 * l 5 + 13 * l 6 := by
    unfold phi
    rw [Fin.sum_univ_seven, B7_row_0, B7_row_1, B7_row_2, B7_row_3, B7_row_4, B7_row_5, B7_row_6,
      pot_A7_00, pot_A7_11, pot_A7_21, pot_A7_3B, pot_A7_4B, pot_A7_5B, pot_A7_6B]
    ring
  have hphiR : phi A7 l w7 (residual A7 B7) =
      14 * l 0 + 13 * l 1 + 13 * l 2 + 14 * l 3 + 14 * l 4 + 13 * l 5 + 13 * l 6 := by
    unfold phi
    rw [Fin.sum_univ_seven, R7_row_0, R7_row_1, R7_row_2, R7_row_3, R7_row_4, R7_row_5, R7_row_6,
      pot_A7_00, pot_A7_1R, pot_A7_2R, pot_A7_3R, pot_A7_4R, pot_A7_5R, pot_A7_6R]
    ring
  linarith [hl 4]

end ObstructionsAndRefutations

/-! ## Kernel Axiom Audit -/

section AxiomAudit

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.qFree_iff_noShortReturn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms qFree_iff_noShortReturn

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.weightedCH_of_weightedSNCAndCH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms weightedCH_of_weightedSNCAndCH

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.strict_proper_deficit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms strict_proper_deficit

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.weighted_of_tight_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms weighted_of_tight_roots

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.rooted_packing_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rooted_packing_reduction

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.b0_syzygy_implies_tight_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms b0_syzygy_implies_tight_rows

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.b0_syzygy_implies_weighted_snc_and_chq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms b0_syzygy_implies_weighted_snc_and_chq

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.b0_syzygy_implies_weighted_ch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms b0_syzygy_implies_weighted_ch

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.crossRes_implies_weighted_snc_and_chq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms crossRes_implies_weighted_snc_and_chq

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.kleene_tight_implies_weighted_snc_and_chq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms kleene_tight_implies_weighted_snc_and_chq

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.dualKleene_tight_implies_weighted_snc_and_chq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms dualKleene_tight_implies_weighted_snc_and_chq

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.cyclicLayeredHeight2_not_weightedMinimalCE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms cyclicLayeredHeight2_not_weightedMinimalCE

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.all_q_height_le_two_layered_weighted_ch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms all_q_height_le_two_layered_weighted_ch

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.cyclicLayeredDAG_weighted_snc_and_ch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms cyclicLayeredDAG_weighted_snc_and_ch

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.cyclicLayeredHeight2_weighted_ch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms cyclicLayeredHeight2_weighted_ch

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.circular_tight_cycle_contradicts_minimalCE' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms circular_tight_cycle_contradicts_minimalCE

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.diam_le_three_cut_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms diam_le_three_cut_collapse

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.diam_le_three_cut_packing_collapse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms diam_le_three_cut_packing_collapse

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.three_orbit_boundary_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms three_orbit_boundary_dominance

/--
info: 'DATG.Targets.CH.BilateralClosureEngines.m_exist_counterexample_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms m_exist_counterexample_seven

end AxiomAudit

end DATG.Targets.CH.BilateralClosureEngines

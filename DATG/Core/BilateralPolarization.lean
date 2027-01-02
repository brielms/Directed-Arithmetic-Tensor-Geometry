/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Core.BilateralPolarization — Chu-Polarized Cross-Compatible Lattices, Kleene–Galois Preorder Towers, Co-Monotonic Nested Flags, & Unnested 4-Relation Compatibility

Sovereign Core Engine #86 of Directed Arithmetic Tensor Geometry (`DATG`), formalizing
conjecture-free bilateral relational polarization at full generality:

1. **Section 1 — Relation Powers, Shell Potentials, & Two-Copy Cross-Compatible Lattice `𝒳(A)` (`q ≥ 3`):**
   - `CrossCompatible`, `crossCompatible_inf_sup`, `crossCompatible_phi_submodular`,
     `crossCompatible_residual_selfMap`, `crossCompatible_leftResidual_selfMap`,
     `crossCompatible_self_of_noShortReturn`, `exists_canonical_extreme_minimizers`,
     `crossRes_tight_rows`, `fractional_min_half_crossCompatible`,
     `admissible_fractional_opt_iff_upward_downward`, `fractionalQ_of_priceCertificateQ`,
     `crossCompatible_of_priceCertificateQ`, `dual_gap_eq_sum_charges`,
     `zero_charge_implies_integral_opt`, `conflict_cycle_zero_interference`, and
     `conflict_cycle_bypass_necessity`.
2. **Section 2 — Kleene–Galois Canonical Preorder Tower & Dual Rootedness (`q ≥ 3`, All `N`):**
   - `kleeneGalois_step_preorder` (unconditional stepwise reflexivity, transitivity, and
     absorption with zero girth hypothesis), `kleeneGalois_lfp`, `dualKleene_rooted`
     (weight-independent dual rooted sets `T^⋆(A) = R_A(L^⋆(A))`), `kleeneGalois_arc_shift`,
     and `kleene_phi_diff_eq_sum_deficits`.
3. **Section 3 — Co-Monotonic Nested-Flag Zero-Integrality-Gap, `D₁`-SCC Digon Quotient, & Tournament Transitive Blowup Isomorphism:**
   - `bilateralPayoff_eq_binary`, `comonotonic_nested_flag_exact`,
     `comonotonic_jensen_dominance`, `digon_absent_from_bilateralPayoff`,
     `d1_sink_scc_reduction`, `bilateralPayoff_of_d1_sink`, `bilateralPayoff_of_symmetric`,
     `bilateralPayoff_of_acyclic_d1`, `mem_bilateralDual_iff_binary`,
     `tournament_zero_c3_arc_forces_zero`, and `tournament_transitive_blowup_equiv`.
4. **Section 4 — Unnested 4-Relation Compatibility Equivalence (`m = 2` Nested Flag):**
   - `unnested_four_relation_iff_nested_flag`: exact equivalence between 2-level nested
     compatible flags `(A; B₁ ⊆ B₂)` and arbitrary unnested reflexive quadruples
     `(A₁, A₂, B₁, B₂)` with `(A₁ ∪ A₂) ∩ (B₁ ∪ B₂)ᵀ = Δ`.
-/

open Finset Matrix Function
open scoped BigOperators Classical

namespace DATG.Core.BilateralPolarization

noncomputable section

/-! ## Section 0: Pure Relation Algebra & Shell Potentials -/

section Primitives

variable {V : Type}

/-- Walk-order relation composition `(A · B)(i, k) ↔ ∃ j, A i j ∧ B j k`. -/
def CompRel (A B : V → V → Prop) : V → V → Prop :=
  fun i k => ∃ j, A i j ∧ B j k

/-- Symmetric composition union `A · B ∪ B · A`. -/
def CRel (A B : V → V → Prop) : V → V → Prop :=
  fun i k => CompRel A B i k ∨ CompRel B A i k

/-- Strict off-diagonal part `R° = R \ Δ`. -/
def OffDiag (R : V → V → Prop) : V → V → Prop :=
  fun i j => R i j ∧ i ≠ j

/-- Compatible pair of reflexive relations: `A ∩ Bᵀ = Δ`. -/
structure Compatible (A B : V → V → Prop) : Prop where
  reflA : ∀ i, A i i
  reflB : ∀ i, B i i
  antisymm : ∀ i j, A i j → B j i → i = j

/-- `m`-step reflexive reachability `A^m`. -/
def RelPow (A : V → V → Prop) : ℕ → V → V → Prop
  | 0 => fun i j => i = j
  | m + 1 => CompRel (RelPow A m) A

/-- Directed girth strictly exceeding `q`: no arc `i → j` closes a walk of length `≤ q - 1` back. -/
def NoShortReturn (q : ℕ) (A : V → V → Prop) : Prop :=
  ∀ i j : V, A i j → RelPow A (q - 1) j i → i = j

lemma relPow_refl {A : V → V → Prop} (hA : ∀ i, A i i) : ∀ m i, RelPow A m i i
  | 0, _ => rfl
  | m + 1, i => ⟨i, relPow_refl hA m i, hA i⟩

lemma relPow_one {A : V → V → Prop} (i j : V) : RelPow A 1 i j ↔ A i j := by
  simp [RelPow, CompRel]

lemma relPow_comp_left {A : V → V → Prop} :
    ∀ m i k, CompRel A (RelPow A m) i k ↔ RelPow A (m + 1) i k
  | 0, i, k => by simp [RelPow, CompRel]
  | m + 1, i, k => by
    constructor
    · rintro ⟨j, hij, ⟨l, hjl, hlk⟩⟩
      exact ⟨l, (relPow_comp_left m i l).mp ⟨j, hij, hjl⟩, hlk⟩
    · rintro ⟨l, hil, hlk⟩
      rcases (relPow_comp_left m i l).mpr hil with ⟨j, hij, hjl⟩
      exact ⟨j, hij, ⟨l, hjl, hlk⟩⟩

lemma relPow_mono_step {A : V → V → Prop} (hA : ∀ i, A i i) {m : ℕ} {i j : V}
    (h : RelPow A m i j) : RelPow A (m + 1) i j :=
  ⟨j, h, hA j⟩

lemma relPow_mono {A : V → V → Prop} (hA : ∀ i, A i i) {a b : ℕ} (hab : a ≤ b) {i j : V}
    (h : RelPow A a i j) : RelPow A b i j := by
  induction hab with
  | refl => exact h
  | step _ ih => exact relPow_mono_step hA ih

lemma relPow_sub_of_sub {A' A : V → V → Prop} (hsub : ∀ u v, A' u v → A u v) :
    ∀ m u v, RelPow A' m u v → RelPow A m u v
  | 0, _, _, h => h
  | m + 1, u, v, ⟨w, h1, h2⟩ => ⟨w, relPow_sub_of_sub hsub m u w h1, hsub w v h2⟩

lemma relPow_add {A : V → V → Prop} :
    ∀ a b u w, RelPow A (a + b) u w ↔ ∃ v, RelPow A a u v ∧ RelPow A b v w
  | a, 0, u, w => by simp [RelPow]
  | a, b + 1, u, w => by
    rw [← Nat.add_assoc]
    constructor
    · rintro ⟨x, h1, h2⟩
      rcases (relPow_add a b u x).mp h1 with ⟨v, huv, hvx⟩
      exact ⟨v, huv, ⟨x, hvx, h2⟩⟩
    · rintro ⟨v, huv, ⟨x, hvx, hxw⟩⟩
      exact ⟨x, (relPow_add a b u x).mpr ⟨v, huv, hvx⟩, hxw⟩

lemma relPow_trans {A : V → V → Prop} {a b : ℕ} {u v w : V}
    (h1 : RelPow A a u v) (h2 : RelPow A b v w) : RelPow A (a + b) u w :=
  (relPow_add a b u w).mpr ⟨v, h1, h2⟩

lemma relPow_imp_reflTransGen {A : V → V → Prop} :
    ∀ m u v, RelPow A m u v → Relation.ReflTransGen A u v
  | 0, _, _, h => by cases h; exact Relation.ReflTransGen.refl
  | m + 1, u, v, ⟨w, h1, h2⟩ => (relPow_imp_reflTransGen m u w h1).tail h2

/-- Converse complement off the diagonal with diagonal restored: `H⊥(i, j) ↔ i = j ∨ ¬ H j i`. -/
def perp (H : V → V → Prop) (i j : V) : Prop := i = j ∨ ¬ H j i

/-- Right Galois residual `R_A(H)(x, y) ↔ ∀ u, A u x → H u y` (largest `R` with `A R ⊆ H`). -/
def residual (A H : V → V → Prop) (x y : V) : Prop := ∀ u, A u x → H u y

/-- Left Galois residual `L_A(K)(i, j) ↔ ∀ k, A j k → K i k` (largest `L` with `L A ⊆ K`). -/
def leftResidual (A K : V → V → Prop) (i j : V) : Prop := ∀ k, A j k → K i k

/-- Admissible single extension at `q = 3`: contains `A` and has no nonconstant `HHA` return. -/
structure Admissible (A H : V → V → Prop) : Prop where
  contains : ∀ i j, A i j → H i j
  free : ∀ i j k, H i j → H j k → A k i → i = j ∧ j = k

/-- Admissible preorder `P` for `q`-step girth preservation: reflexive, transitive, `NoShortReturn q (PA)`. -/
structure AdmissiblePreorder (q : ℕ) (A P : V → V → Prop) : Prop where
  refl : ∀ i, P i i
  trans : ∀ i j k, P i j → P j k → P i k
  free : NoShortReturn q (CompRel P A)

/-- Out-neighborhood finset `R(i) = {j | R i j}`. -/
def relSet [Fintype V] (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => R i j)

lemma mem_relSet [Fintype V] {R : V → V → Prop} {i j : V} :
    j ∈ relSet R i ↔ R i j := by
  simp [relSet]

lemma relSet_mono [Fintype V] {R₁ R₂ : V → V → Prop} (h : ∀ i j, R₁ i j → R₂ i j) (i : V) :
    relSet R₁ i ⊆ relSet R₂ i := fun _ hj =>
  mem_relSet.mpr (h i _ (mem_relSet.mp hj))

/-- Image of a finite set under a relation. -/
def relImage [Fintype V] (A : V → V → Prop) (S : Finset V) : Finset V :=
  S.biUnion (relSet A)

lemma image_mem_iff [Fintype V] {A : V → V → Prop} {S : Finset V} {y : V} :
    y ∈ relImage A S ↔ ∃ x ∈ S, A x y := by
  simp only [relImage, mem_biUnion, mem_relSet]

lemma relImage_subset_mono [Fintype V] {A : V → V → Prop} {S T : Finset V} (h : S ⊆ T) :
    relImage A S ⊆ relImage A T := fun _ hy => by
  obtain ⟨x, hx, hxy⟩ := image_mem_iff.mp hy
  exact image_mem_iff.mpr ⟨x, h hx, hxy⟩

lemma relImage_union_eq [Fintype V] [DecidableEq V] (A : V → V → Prop) (S T : Finset V) :
    relImage A (S ∪ T) = relImage A S ∪ relImage A T := by
  ext y; simp only [image_mem_iff, mem_union]; grind

lemma relImage_comp_eq [Fintype V] (A B : V → V → Prop) (S : Finset V) :
    relImage (CompRel A B) S = relImage B (relImage A S) := by
  ext y; simp only [image_mem_iff, CompRel]; grind

lemma relSet_comp_eq [Fintype V] (A B : V → V → Prop) (i : V) :
    relSet (CompRel A B) i = relImage B (relSet A i) := by
  ext y; simp only [image_mem_iff, mem_relSet, CompRel]

lemma subset_relImage_of_refl [Fintype V] {A : V → V → Prop} (hr : ∀ i, A i i) (S : Finset V) :
    S ⊆ relImage A S := fun i hi => image_mem_iff.mpr ⟨i, hi, hr i⟩

lemma relPow_two_eq {A : V → V → Prop} : RelPow A 2 = CompRel A A := by
  ext u v
  exact ⟨fun ⟨j, hij, hjv⟩ => ⟨j, (relPow_one u j).mp hij, hjv⟩,
    fun ⟨j, hij, hjv⟩ => ⟨j, (relPow_one u j).mpr hij, hjv⟩⟩

lemma relImage_zero [Fintype V] (A : V → V → Prop) (S : Finset V) :
    relImage (RelPow A 0) S = S := by
  ext y; simp [image_mem_iff, RelPow]

lemma relImage_one [Fintype V] (A : V → V → Prop) (S : Finset V) :
    relImage (RelPow A 1) S = relImage A S := by
  ext y; simp [image_mem_iff, relPow_one]

lemma relImage_succ [Fintype V] (A : V → V → Prop) (d : ℕ) (S : Finset V) :
    relImage (RelPow A (d + 1)) S = relImage A (relImage (RelPow A d) S) :=
  relImage_comp_eq (RelPow A d) A S

/-- Strict 1-step image `Z · A°`. -/
def strictImage [Fintype V] (A : V → V → Prop) (Z : Finset V) : Finset V :=
  relImage (OffDiag A) Z

/-- Outward boundary `exits A S = S A \ S`. -/
def exits [Fintype V] [DecidableEq V] (A : V → V → Prop) (S : Finset V) : Finset V :=
  relImage A S \ S

/-- Rootedness of a set `S` at vertex `i`: `i ∈ S` and no proper `j ∈ S` points into `i`. -/
def Rooted (A : V → V → Prop) (i : V) (S : Finset V) : Prop :=
  i ∈ S ∧ ∀ j ∈ S, A j i → j = i

/-- `q`-step shell deficit `f_q(S) = q · w(S A \ S) - w(S A^q \ S)`. -/
def deficit [Fintype V] (q : ℕ) (A : V → V → Prop) (w : V → ℝ) (S : Finset V) : ℝ :=
  (q : ℝ) * ((∑ j ∈ relImage A S, w j) - ∑ j ∈ S, w j) -
    ((∑ j ∈ relImage (RelPow A q) S, w j) - ∑ j ∈ S, w j)

/-- Weak shell cone: `f_q(S; w) ≥ 0` for all subsets `S ⊆ V`. -/
def Weak [Fintype V] (q : ℕ) (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∀ S, 0 ≤ deficit q A w S

lemma deficit_eq_exits [Fintype V] [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (hr : ∀ i, A i i) (w : V → ℝ) (S : Finset V) :
    deficit q A w S =
      (q : ℝ) * (∑ j ∈ exits A S, w j) - ∑ j ∈ exits (RelPow A q) S, w j := by
  rw [exits, exits, sum_sdiff_eq_sub (subset_relImage_of_refl hr _),
    sum_sdiff_eq_sub (subset_relImage_of_refl (relPow_refl hr q) _)]
  rfl

/-- Total boundary potential before step `q`: `p_w(X) = ∑_{j < q} (w(X A^j) - w(X))`. -/
def p_w [Fintype V] (q : ℕ) (A : V → V → Prop) (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ j ∈ range q, ((∑ i ∈ relImage (RelPow A j) X, w i) - ∑ i ∈ X, w i)

/-- Exact telescoping identity `p_w(X) - p_w(X A) = f_q(X)` for all `q` without girth hypotheses. -/
theorem potential_difference [Fintype V] (q : ℕ) (A : V → V → Prop) (w : V → ℝ) (X : Finset V) :
    p_w q A w X - p_w q A w (relImage A X) = deficit q A w X := by
  have pow_image : ∀ m, relImage (RelPow A m) (relImage A X) = relImage (RelPow A (m + 1)) X := by
    intro m
    rw [← relImage_comp_eq]
    congr 1; ext u v; exact relPow_comp_left m u v
  induction q with
  | zero =>
    have eq : relImage (RelPow A 0) X = X := by ext; simp [image_mem_iff, RelPow]
    simp [p_w, deficit, eq]
  | succ q ih =>
    unfold p_w deficit at *
    rw [sum_range_succ, sum_range_succ, pow_image q, Nat.cast_succ]
    linarith

/-- Sum of the two image increments at `q = 3`. -/
def potential [Fintype V] (A : V → V → Prop) (w : V → ℝ) (X : Finset V) : ℝ :=
  (∑ j ∈ relImage A X, w j) + (∑ j ∈ relImage (RelPow A 2) X, w j) - 2 * ∑ j ∈ X, w j

lemma potential_three [Fintype V] (A : V → V → Prop) (w : V → ℝ) (X : Finset V) :
    p_w 3 A w X = potential A w X := by
  have eq : relImage (RelPow A 0) X = X := by ext; simp [image_mem_iff, RelPow]
  have one : RelPow A 1 = A := funext fun i => funext fun j => propext (relPow_one i j)
  rw [p_w, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, eq, one, potential]
  ring

/-- Weighted sum of `3`-step boundary potentials. -/
def phi [Fintype V] (A : V → V → Prop) (l w : V → ℝ) (H : V → V → Prop) : ℝ :=
  ∑ i, l i * potential A w (relSet H i)

/-- Discrete telescoping identity on a sorted finite set of nonnegative reals containing `0`. -/


private lemma discrete_threshold_eq {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S)
    (hnn : ∀ z ∈ S, 0 ≤ z) {z : ℝ} (hz : z ∈ S) :
    let s := S.orderEmbOfFin rfl
    ∑ r : Fin (S.card - 1),
      (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
        (if s ⟨r.1 + 1, by omega⟩ ≤ z then (1 : ℝ) else 0) = z := by
  intro s
  have hpos : 0 < S.card := card_pos.mpr ⟨0, h0⟩
  have hs0 : s ⟨0, hpos⟩ = 0 := by
    have hmem : s ⟨0, hpos⟩ ∈ S := orderEmbOfFin_mem S rfl ⟨0, hpos⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin S.card, s k = 0 := by
      have : (0 : ℝ) ∈ Set.range s := by
        rw [range_orderEmbOfFin]
        exact h0
      exact this
    have h0k : (⟨0, hpos⟩ : Fin S.card) ≤ k := Fin.le_iff_val_le_val.mpr (Nat.zero_le k.1)
    exact le_antisymm (hk ▸ s.monotone h0k) (hnn _ hmem)
  obtain ⟨k, hk⟩ : ∃ k : Fin S.card, s k = z := by
    have : z ∈ Set.range s := by
      rw [range_orderEmbOfFin]
      exact hz
    exact this
  subst hk
  have hiff : ∀ r : Fin (S.card - 1),
      s ⟨r.1 + 1, by omega⟩ ≤ s k ↔ r.1 < k.1 := fun r => by
    rw [s.le_iff_le]
    simp only [Fin.le_iff_val_le_val]
    omega
  simp_rw [hiff, mul_ite, mul_one, mul_zero]
  let f : ℕ → ℝ := fun n => if h : n < S.card then s ⟨n, h⟩ else 0
  have hfun : ∀ r : Fin (S.card - 1),
      (if r.1 < k.1 then s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩ else 0) =
        (if r.1 < k.1 then f (r.1 + 1) - f r.1 else 0) := fun r => by
    simp only [f, show r.1 + 1 < S.card by omega, show r.1 < S.card by omega, ↓reduceDIte]
  simp_rw [hfun]
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < k.1 then f (r + 1) - f r else 0) (S.card - 1)]
  rw [← sum_filter]
  have hfilt : (range (S.card - 1)).filter (fun r => r < k.1) = range k.1 := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [hfilt, sum_range_sub f k.1]
  simp only [f, k.isLt, hpos, ↓reduceDIte, hs0, sub_zero]


/-- Marginal arc probability `y_{i, j} = ∑_{L ∋ j} x_{i, L}` of a fractional row distribution. -/
def marginalQ [Fintype V] [DecidableEq V] (x : V → Finset V → ℝ) (i j : V) : ℝ :=
  ∑ L, if j ∈ L then x i L else 0

/-- Total conflict-price charge on row `i` at candidate subset `L`, counting both roles. -/
def charge [Fintype V] [DecidableEq V] (π : V × V × V → ℝ) (i : V) (L : Finset V) : ℝ :=
  ∑ t, ((if i = t.1 then if t.2.1 ∈ L then π t else 0 else 0) +
    (if i = t.2.1 then if t.2.2 ∈ L then π t else 0 else 0))

end Primitives

section CrossCompatibleLattice

variable {V : Type} [Fintype V]

/-- General-`q` row potential objective `Φ_λ(H) = ∑ i, l i * p_w q A w (relSet H i)`. -/
def phiQ (q : ℕ) (A : V → V → Prop) (l w : V → ℝ) (H : V → V → Prop) : ℝ :=
  ∑ i, l i * p_w q A w (relSet H i)

/-- At `q = 3`, `phiQ` agrees identically with `Closure.phi`. -/
theorem phiQ_three (A : V → V → Prop) (l w : V → ℝ) (H : V → V → Prop) :
    phiQ 3 A l w H = phi A l w H := by
  simp only [phiQ, phi, potential_three]

/-- A pair `(K, L)` of extensions is `q`-cross-compatible if both lie in the upper box
`A ≤ K, L ≤ (A^{q-1})^\perp` and neither `K L A^{q-2}` nor `L K A^{q-2}` has a nonconstant
return. At `q = 3` and `K = L = H`, this agrees identically with `Admissible A H`. -/
structure CrossCompatible (q : ℕ) (A K L : V → V → Prop) : Prop where
  containsK : ∀ i j, A i j → K i j
  containsL : ∀ i j, A i j → L i j
  upperK : ∀ i j, K i j → perp (RelPow A (q - 1)) i j
  upperL : ∀ i j, L i j → perp (RelPow A (q - 1)) i j
  freeKL : ∀ i j k, K i j → L j k → RelPow A (q - 2) k i → i = j ∧ j = k
  freeLK : ∀ i j k, L i j → K j k → RelPow A (q - 2) k i → i = j ∧ j = k

omit [Fintype V] in
/-- At `q = 3`, diagonal cross-compatibility is identical to `Admissible`. -/
theorem crossCompatible_three_diag_iff {A H : V → V → Prop} :
    CrossCompatible 3 A H H ↔ Admissible A H := by
  constructor
  · intro h
    refine ⟨h.containsK, fun i j k hij hjk hki =>
      h.freeKL i j k hij hjk ((relPow_one k i).mpr hki)⟩
  · intro h
    have hup : ∀ i j, H i j → perp (RelPow A 2) i j := by
      intro i j hij
      by_cases he : i = j
      · exact Or.inl he
      · refine Or.inr fun ⟨k, hjk, hki⟩ => he ?_
        exact (h.free i j k hij (h.contains _ _ ((relPow_one _ _).mp hjk)) hki).1
    exact ⟨h.contains, h.contains, hup, hup,
      fun i j k hij hjk hki => h.free i j k hij hjk ((relPow_one k i).mp hki),
      fun i j k hij hjk hki => h.free i j k hij hjk ((relPow_one k i).mp hki)⟩

omit [Fintype V] in
/-- Distributive lattice closure of `CrossCompatible`: `(K₁ ⊓ K₂, L₁ ⊔ L₂)` and
`(K₁ ⊔ K₂, L₁ ⊓ L₂)` remain cross-compatible. -/
theorem crossCompatible_inf_sup {q : ℕ} {A K₁ L₁ K₂ L₂ : V → V → Prop}
    (h₁ : CrossCompatible q A K₁ L₁) (h₂ : CrossCompatible q A K₂ L₂) :
    CrossCompatible q A (K₁ ⊓ K₂) (L₁ ⊔ L₂) ∧ CrossCompatible q A (K₁ ⊔ K₂) (L₁ ⊓ L₂) := by
  have symm {X Y : V → V → Prop} (h : CrossCompatible q A X Y) : CrossCompatible q A Y X :=
    ⟨h.containsL, h.containsK, h.upperL, h.upperK, h.freeLK, h.freeKL⟩
  have half {X₁ Y₁ X₂ Y₂ : V → V → Prop}
      (a : CrossCompatible q A X₁ Y₁) (b : CrossCompatible q A X₂ Y₂) :
      CrossCompatible q A (X₁ ⊓ X₂) (Y₁ ⊔ Y₂) := by
    refine ⟨fun i j e => ⟨a.containsK i j e, b.containsK i j e⟩,
      fun i j e => Or.inl (a.containsL i j e),
      fun i j e => a.upperK i j e.1,
      fun i j e => e.elim (a.upperL i j) (b.upperL i j),
      fun i j k e f r => f.elim (fun f1 => a.freeKL i j k e.1 f1 r)
        (fun f2 => b.freeKL i j k e.2 f2 r),
      fun i j k e f r => e.elim (fun e1 => a.freeLK i j k e1 f.1 r)
        (fun e2 => b.freeLK i j k e2 f.2 r)⟩
  exact ⟨half h₁ h₂, symm (half (symm h₁) (symm h₂))⟩

private lemma p_w_submodular [DecidableEq V] (q : ℕ) (A : V → V → Prop) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (X Y : Finset V) :
    p_w q A w (X ∩ Y) + p_w q A w (X ∪ Y) ≤ p_w q A w X + p_w q A w Y := by
  unfold p_w
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have him : (∑ i ∈ relImage (RelPow A d) (X ∩ Y), w i) +
      (∑ i ∈ relImage (RelPow A d) (X ∪ Y), w i) ≤
      (∑ i ∈ relImage (RelPow A d) X, w i) + ∑ i ∈ relImage (RelPow A d) Y, w i := by
    rw [relImage_union_eq, add_comm,
      ← sum_union_inter (s₁ := relImage (RelPow A d) X) (s₂ := relImage (RelPow A d) Y)]
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg
      (subset_inter (relImage_subset_mono inter_subset_left)
        (relImage_subset_mono inter_subset_right)) fun i _ _ => hw i) _
  have hmod := sum_union_inter (s₁ := X) (s₂ := Y) (f := w)
  linarith

/-- Submodularity of the two-copy objective `Φ_λ(K) + Φ_λ(L)` under the distributive
lattice operations `(K₁ ⊓ K₂, L₁ ⊔ L₂)` and `(K₁ ⊔ K₂, L₁ ⊓ L₂)`. -/
theorem crossCompatible_phi_submodular (q : ℕ) (A : V → V → Prop) {l w : V → ℝ}
    (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i) (K₁ L₁ K₂ L₂ : V → V → Prop) :
    phiQ q A l w (K₁ ⊓ K₂) + phiQ q A l w (L₁ ⊔ L₂) +
      phiQ q A l w (K₁ ⊔ K₂) + phiQ q A l w (L₁ ⊓ L₂) ≤
      phiQ q A l w K₁ + phiQ q A l w L₁ + phiQ q A l w K₂ + phiQ q A l w L₂ := by
  classical
  have pair (X Y : V → V → Prop) :
      phiQ q A l w (X ⊓ Y) + phiQ q A l w (X ⊔ Y) ≤ phiQ q A l w X + phiQ q A l w Y := by
    unfold phiQ
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hinf : relSet (X ⊓ Y) i = relSet X i ∩ relSet Y i := by
      ext j; simp [mem_relSet]
    have hsup : relSet (X ⊔ Y) i = relSet X i ∪ relSet Y i := by
      ext j; simp [mem_relSet]
    rw [hinf, hsup, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (p_w_submodular q A hw (relSet X i) (relSet Y i)) (hl i)
  linarith [pair K₁ K₂, pair L₁ L₂]

omit [Fintype V] in
/-- The residual expansion `(R_A(K) A, R_A(L) A)` is a self-map of `CrossCompatible q A`
for all `q ≥ 3` on any reflexive digraph `A`. -/
theorem crossCompatible_residual_selfMap {q : ℕ} (hq : 3 ≤ q) {A K L : V → V → Prop}
    (hr : ∀ i, A i i) (h : CrossCompatible q A K L) :
    CrossCompatible q A (CompRel (residual A K) A) (CompRel (residual A L) A) := by
  let K' := CompRel (residual A K) A
  let L' := CompRel (residual A L) A
  have hcK : ∀ i j, A i j → K' i j := fun i j hij => ⟨i, fun u a => h.containsK u i a, hij⟩
  have hcL : ∀ i j, A i j → L' i j := fun i j hij => ⟨i, fun u a => h.containsL u i a, hij⟩
  have hfree {X Y : V → V → Prop} (g : CrossCompatible q A X Y) :
      ∀ i j k, CompRel (residual A X) A i j → CompRel (residual A Y) A j k →
        RelPow A (q - 2) k i → i = j ∧ j = k := by
    rintro i j k ⟨x, hx, hxj⟩ ⟨y, hy, hyk⟩ hki
    have hq2 : q - 2 = (q - 3) + 1 := by omega
    rw [hq2] at hki
    obtain ⟨z, hkz, hzi⟩ := hki
    have hzx : X z x := hx z hzi
    have hxy : Y x y := hy x hxj
    have hyz : RelPow A (q - 2) y z := by
      rw [hq2]
      exact (relPow_comp_left (q - 3) y z).mp ⟨k, hyk, hkz⟩
    obtain ⟨rfl, rfl⟩ := g.freeKL z x y hzx hxy hyz
    have hiz : i = z := (g.freeKL i z z (hx i (hr i)) (g.containsL z z (hr z))
      (relPow_mono hr (show 1 ≤ q - 2 by omega) ((relPow_one z i).mpr hzi))).1
    have hjz : j = z := (g.freeLK j z z (hy j (hr j)) (g.containsK z z (hr z))
      (relPow_mono hr (show 1 ≤ q - 2 by omega) ((relPow_one z j).mpr hxj))).1
    have hzk : z = k := (g.freeKL z k k (g.containsK z k hyk) (g.containsL k k (hr k))
      (relPow_mono hr (show q - 3 ≤ q - 2 by omega) hkz)).1
    exact ⟨hiz.trans hjz.symm, hjz.trans hzk⟩
  have hsymm : CrossCompatible q A L K :=
    ⟨h.containsL, h.containsK, h.upperL, h.upperK, h.freeLK, h.freeKL⟩
  have hfKL := hfree h
  have hfLK := hfree hsymm
  have hupK : ∀ i j, K' i j → perp (RelPow A (q - 1)) i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · refine Or.inr fun hji => he ?_
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1] at hji
      obtain ⟨k, hjk, hki⟩ := (relPow_comp_left (q - 2) j i).mpr hji
      exact (hfKL i j k hij (hcL j k hjk) hki).1
  have hupL : ∀ i j, L' i j → perp (RelPow A (q - 1)) i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · refine Or.inr fun hji => he ?_
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1] at hji
      obtain ⟨k, hjk, hki⟩ := (relPow_comp_left (q - 2) j i).mpr hji
      exact (hfLK i j k hij (hcK j k hjk) hki).1
  exact ⟨hcK, hcL, hupK, hupL, hfKL, hfLK⟩

/-- Existence of a two-copy cross-compatible residual witness (`Cross-Res`) at positive
multipliers `l > 0`. -/
def CrossResExist (q : ℕ) (A : V → V → Prop) (w : V → ℝ) : Prop :=
  ∃ (l : V → ℝ) (K L : V → V → Prop), (∀ i, 0 < l i) ∧ CrossCompatible q A K L ∧
    (∀ K' L', CrossCompatible q A K' L' →
      phiQ q A l w K + phiQ q A l w L ≤ phiQ q A l w K' + phiQ q A l w L') ∧
    phiQ q A l w (residual A K) + phiQ q A l w (residual A L) ≤
      phiQ q A l w K + phiQ q A l w L

/-- Under `Weak q A w`, a `Cross-Res` minimizer forces every row of both `residual A K`
and `residual A L` to be rooted with zero deficit. -/
theorem crossRes_tight_rows {q : ℕ} (hq : 3 ≤ q) {A : V → V → Prop}
    (hr : ∀ i, A i i) {w : V → ℝ} (weak : Weak q A w)
    (hcr : CrossResExist q A w) :
    ∃ K L, CrossCompatible q A K L ∧
      ∀ i, Rooted A i (relSet (residual A K) i) ∧ deficit q A w (relSet (residual A K) i) = 0 ∧
        Rooted A i (relSet (residual A L) i) ∧ deficit q A w (relSet (residual A L) i) = 0 := by
  obtain ⟨l, K, L, hl, hKL, hopt, hres⟩ := hcr
  let RK := residual A K
  let RL := residual A L
  have hself := crossCompatible_residual_selfMap hq hr hKL
  have hle : phiQ q A l w RK + phiQ q A l w RL ≤
      phiQ q A l w (CompRel RK A) + phiQ q A l w (CompRel RL A) :=
    hres.trans (hopt _ _ hself)
  have hdiff (H : V → V → Prop) :
      ∑ i, l i * deficit q A w (relSet H i) = phiQ q A l w H - phiQ q A l w (CompRel H A) := by
    unfold phiQ
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [relSet_comp_eq, ← mul_sub, potential_difference]
  have hsum : ∑ i, (l i * deficit q A w (relSet RK i) + l i * deficit q A w (relSet RL i)) ≤ 0 := by
    rw [sum_add_distrib, hdiff RK, hdiff RL]
    linarith
  have hnn (i : V) : 0 ≤ l i * deficit q A w (relSet RK i) + l i * deficit q A w (relSet RL i) :=
    add_nonneg (mul_nonneg (hl i).le (weak _)) (mul_nonneg (hl i).le (weak _))
  have hroot {X Y : V → V → Prop} (g : CrossCompatible q A X Y) (i : V) :
      Rooted A i (relSet (residual A X) i) := by
    refine ⟨mem_relSet.mpr (fun u a => g.containsK u i a), fun j hj hji => ?_⟩
    have hij : X i j := mem_relSet.mp hj i (hr i)
    have hret : RelPow A (q - 1) j i :=
      relPow_mono hr (show 1 ≤ q - 1 by omega) ((relPow_one j i).mpr hji)
    exact (g.upperK i j hij).resolve_right (fun hno => hno hret) |>.symm
  have hsymm : CrossCompatible q A L K :=
    ⟨hKL.containsL, hKL.containsK, hKL.upperL, hKL.upperK, hKL.freeLK, hKL.freeKL⟩
  refine ⟨K, L, hKL, fun i => ?_⟩
  have hi_le : l i * deficit q A w (relSet RK i) + l i * deficit q A w (relSet RL i) ≤ 0 :=
    (single_le_sum (s := univ) (fun j _ => hnn j) (mem_univ i)).trans hsum
  have hK0 : deficit q A w (relSet RK i) = 0 := by
    have h1 : l i * deficit q A w (relSet RK i) ≤ 0 := by
      have : 0 ≤ l i * deficit q A w (relSet RL i) := mul_nonneg (hl i).le (weak _)
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hl i)) (weak _)
  have hL0 : deficit q A w (relSet RL i) = 0 := by
    have h1 : l i * deficit q A w (relSet RL i) ≤ 0 := by
      have : 0 ≤ l i * deficit q A w (relSet RK i) := mul_nonneg (hl i).le (weak _)
      linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 (hl i)) (weak _)
  exact ⟨hroot hKL i, hK0, hroot hsymm i, hL0⟩

def BoxQ (q : ℕ) (A : V → V → Prop) (i : V) (L : Finset V) : Prop :=
  relSet A i ⊆ L ∧ L ⊆ relSet (perp (RelPow A (q - 1))) i

/-- General-`q` conflict triple `(i, j, k)` with `k A^{q-2} i` and `¬ (i = j ∧ j = k)`. -/
def ConflictQ (q : ℕ) (A : V → V → Prop) (t : V × V × V) : Prop :=
  RelPow A (q - 2) t.2.2 t.1 ∧ ¬ (t.1 = t.2.1 ∧ t.2.1 = t.2.2)

/-- General-`q` fractional row distribution extending `Closure.Fractional`. -/
structure FractionalQ [DecidableEq V] (q : ℕ) (A : V → V → Prop)
    (x : V → Finset V → ℝ) : Prop where
  nonneg : ∀ i L, 0 ≤ x i L
  box : ∀ i L, x i L ≠ 0 → BoxQ q A i L
  probability : ∀ i, ∑ L, x i L = 1
  legal : ∀ t, ConflictQ q A t → marginalQ x t.1 t.2.1 + marginalQ x t.2.1 t.2.2 ≤ 1

/-- Objective value of a fractional row distribution at general `q`. -/
def fractionalCostQ (q : ℕ) (A : V → V → Prop) (l w : V → ℝ) (x : V → Finset V → ℝ) : ℝ :=
  ∑ i, ∑ L, x i L * (l i * p_w q A w L)

/-- The equal half-mixture distribution of two relations `(K, L)`. -/
def halfMixture [DecidableEq V] (K L : V → V → Prop) (i : V) (S : Finset V) : ℝ :=
  (if relSet K i = S then (1 / 2 : ℝ) else 0) + (if relSet L i = S then (1 / 2 : ℝ) else 0)

/-- **Astra #15 §5.2 Eq. (3) (Two-Copy Half-Integral Threshold Rounding, all `q ≥ 3`):**
1. For any feasible `FractionalQ q A x`, there exists a nested cross-compatible pair `(K, L)`
   (`∀ i j, K i j → L i j`) with `Φ_λ(K) + Φ_λ(L) ≤ 2 * fractionalCostQ q A l w x`.
2. Conversely, any cross-compatible pair `(K, L)` yields a feasible `FractionalQ q A`
   half-mixture with cost `(Φ_λ(K) + Φ_λ(L)) / 2`. -/
theorem fractional_min_half_crossCompatible [DecidableEq V] {q : ℕ}
    {A : V → V → Prop} {l w : V → ℝ} (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i) :
    (∀ x, FractionalQ q A x →
      ∃ K L, (∀ i j, K i j → L i j) ∧ CrossCompatible q A K L ∧
        phiQ q A l w K + phiQ q A l w L ≤ 2 * fractionalCostQ q A l w x) ∧
    (∀ K L, CrossCompatible q A K L →
      FractionalQ q A (halfMixture K L) ∧
        fractionalCostQ q A l w (halfMixture K L) = (phiQ q A l w K + phiQ q A l w L) / 2) := by
  classical
  constructor
  · intro x hx
    let y : V → V → ℝ := marginalQ x
    have hy_nn (i j : V) : 0 ≤ y i j :=
      sum_nonneg fun L _ => by split_ifs <;> [exact hx.nonneg i L; exact le_rfl]
    have hy_le1 (i j : V) : y i j ≤ 1 := by
      calc
        y i j ≤ ∑ L, x i L :=
          sum_le_sum fun L _ => by split_ifs <;> [exact le_rfl; exact hx.nonneg i L]
        _ = 1 := hx.probability i
    have hy_one {i j : V} (hij : A i j) : y i j = 1 := by
      have heq : y i j = ∑ L, x i L := by
        refine sum_congr rfl fun L _ => ?_
        by_cases hmem : j ∈ L
        · simp [hmem]
        · have hz : x i L = 0 := by
            by_contra hne
            exact hmem ((hx.box i L hne).1 (mem_relSet.mpr hij))
          simp [hmem, hz]
      rw [heq, hx.probability i]
    have hy_zero {i j : V} (hno : ¬ perp (RelPow A (q - 1)) i j) : y i j = 0 := by
      refine sum_eq_zero fun L _ => ?_
      split_ifs with hmem
      · by_contra hne
        exact hno (mem_relSet.mp ((hx.box i L hne).2 hmem))
      · rfl
    -- Build the symmetric finite set `S` of breakpoints in `[0, 1]`.
    let vals : Finset ℝ := (univ : Finset (V × V)).image (fun p => y p.1 p.2)
    let S : Finset ℝ := insert (0 : ℝ) (insert (1 : ℝ) (vals ∪ vals.image (fun u => 1 - u)))
    have h0S : (0 : ℝ) ∈ S := mem_insert_self _ _
    have h1S : (1 : ℝ) ∈ S := mem_insert_of_mem (mem_insert_self _ _)
    have hyS (i j : V) : y i j ∈ S :=
      mem_insert_of_mem (mem_insert_of_mem
        (mem_union_left _ (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩)))
    have hS_bounds : ∀ u ∈ S, 0 ≤ u ∧ u ≤ 1 := by
      intro u hu
      simp only [S, vals, mem_insert, mem_union, mem_image, mem_univ, true_and] at hu
      rcases hu with rfl | rfl | ⟨⟨i, j⟩, rfl⟩ | ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨hy_nn i j, hy_le1 i j⟩
      · exact ⟨sub_nonneg.mpr (hy_le1 i j), by linarith [hy_nn i j]⟩
    have hS_symm : ∀ u ∈ S, 1 - u ∈ S := by
      intro u hu
      simp only [S, vals, mem_insert, mem_union, mem_image, mem_univ, true_and] at hu ⊢
      rcases hu with rfl | rfl | ⟨p, rfl⟩ | ⟨v, ⟨p, rfl⟩, rfl⟩
      · right; left; norm_num
      · left; norm_num
      · right; right; right; exact ⟨y p.1 p.2, ⟨p, rfl⟩, rfl⟩
      · right; right; left; exact ⟨p, by ring⟩
    have hScard2 : 2 ≤ S.card := by
      have hsub : ({(0 : ℝ), 1} : Finset ℝ) ⊆ S := by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have := card_le_card hsub
      simpa using this
    let M := S.card - 1
    have hMpos : 0 < M := by omega
    let s := S.orderEmbOfFin rfl
    have hs0 : s ⟨0, by omega⟩ = 0 := by
      have hmem := orderEmbOfFin_mem S rfl ⟨0, by omega⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin S.card, s k = 0 := by
        have : (0 : ℝ) ∈ Set.range s := by rw [range_orderEmbOfFin]; exact h0S
        exact this
      have h0k : (⟨0, by omega⟩ : Fin S.card) ≤ k := Fin.le_iff_val_le_val.mpr (Nat.zero_le k.1)
      exact le_antisymm (hk ▸ s.monotone h0k) (hS_bounds _ hmem).1
    -- Symmetry of `s`: `s (M - k) = 1 - s k`.
    have hs_symm : ∀ k : Fin S.card, s ⟨M - k.1, by omega⟩ = 1 - s k := by
      let revFun : Fin S.card → ℝ := fun k => 1 - s ⟨M - k.1, by omega⟩
      have hrev_mono : StrictMono revFun := by
        intro a b hab
        dsimp only [revFun]
        have hlt : (⟨M - b.1, by omega⟩ : Fin S.card) < ⟨M - a.1, by omega⟩ := by
          simp only [Fin.lt_def, M]
          omega
        linarith [s.strictMono hlt]
      let revEmb : Fin S.card ↪o ℝ := OrderEmbedding.ofStrictMono revFun hrev_mono
      have huniq : revEmb = s :=
        orderEmbOfFin_unique' rfl (f := revEmb) fun _ =>
          hS_symm _ (orderEmbOfFin_mem S rfl _)
      intro k
      have hk : revEmb ⟨M - k.1, by omega⟩ = s ⟨M - k.1, by omega⟩ :=
        congrArg (fun f : Fin S.card ↪o ℝ => f ⟨M - k.1, by omega⟩) huniq
      change 1 - s ⟨M - (M - k.1), by omega⟩ = s ⟨M - k.1, by omega⟩ at hk
      have heq' : (⟨M - (M - k.1), by omega⟩ : Fin S.card) = k := Fin.ext (by dsimp [M]; omega)
      rw [heq'] at hk
      linarith
    -- Midpoints `t r` and interval lengths `Δ r`.
    let Δ (r : Fin M) : ℝ := s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩
    let t (r : Fin M) : ℝ := (s ⟨r.1, by omega⟩ + s ⟨r.1 + 1, by omega⟩) / 2
    have hΔ_pos (r : Fin M) : 0 < Δ r := by
      have hlt : (⟨r.1, by omega⟩ : Fin S.card) < ⟨r.1 + 1, by omega⟩ := by simp [Fin.lt_def]
      exact sub_pos.mpr (s.strictMono hlt)
    have hΔ_sum : ∑ r : Fin M, Δ r = 1 := by
      have h1 := discrete_threshold_eq h0S (fun u hu => (hS_bounds u hu).1) h1S
      dsimp only at h1
      have hle (r : Fin M) : s ⟨r.1 + 1, by omega⟩ ≤ 1 :=
        (hS_bounds _ (orderEmbOfFin_mem S rfl _)).2
      simpa [Δ, M, s, hle] using h1
    have ht_open (r : Fin M) : 0 < t r ∧ t r < 1 := by
      have h0 : 0 ≤ s ⟨r.1, by omega⟩ := (hS_bounds _ (orderEmbOfFin_mem S rfl _)).1
      have h1 : s ⟨r.1 + 1, by omega⟩ ≤ 1 := (hS_bounds _ (orderEmbOfFin_mem S rfl _)).2
      have hlt : s ⟨r.1, by omega⟩ < s ⟨r.1 + 1, by omega⟩ :=
        s.strictMono (by simp [Fin.lt_def])
      dsimp only [t]
      constructor <;> linarith
    have ht_iff (r : Fin M) {z : ℝ} (hz : z ∈ S) :
        t r < z ↔ s ⟨r.1 + 1, by omega⟩ ≤ z := by
      obtain ⟨k, rfl⟩ : ∃ k : Fin S.card, s k = z := by
        have : z ∈ Set.range s := by rw [range_orderEmbOfFin]; exact hz
        exact this
      have hlt : s ⟨r.1, by omega⟩ < s ⟨r.1 + 1, by omega⟩ :=
        s.strictMono (by simp [Fin.lt_def])
      constructor
      · intro htz
        by_contra hnot
        have hle : k.1 ≤ r.1 := by
          have : k < ⟨r.1 + 1, by omega⟩ := s.lt_iff_lt.mp (lt_of_not_ge hnot)
          simp only [Fin.lt_def] at this
          omega
        have hsk : s k ≤ s ⟨r.1, by omega⟩ := s.monotone (Fin.le_iff_val_le_val.mpr hle)
        dsimp only [t] at htz
        linarith
      · intro hle
        dsimp only [t]
        linarith
    -- Threshold relation `D θ i j ↔ θ < y i j`.
    let D (θ : ℝ) (i j : V) : Prop := θ < y i j
    have hCC (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
        CrossCompatible q A (D θ) (D (1 - θ)) := by
      refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_,
        fun i j k hij hjk hki => ?_, fun i j k hij hjk hki => ?_⟩
      · change θ < y i j; rw [hy_one hij]; exact hθ1
      · change 1 - θ < y i j; rw [hy_one hij]; linarith
      · by_contra hno
        have hz := hy_zero hno
        change θ < y i j at hij
        linarith
      · by_contra hno
        have hz := hy_zero hno
        change 1 - θ < y i j at hij
        linarith
      · by_contra hnc
        have hleg := hx.legal (i, j, k) ⟨hki, hnc⟩
        change θ < y i j at hij
        change 1 - θ < y j k at hjk
        change y i j + y j k ≤ 1 at hleg
        linarith
      · by_contra hnc
        have hleg := hx.legal (i, j, k) ⟨hki, hnc⟩
        change 1 - θ < y i j at hij
        change θ < y j k at hjk
        change y i j + y j k ≤ 1 at hleg
        linarith
    -- Average cost bound for `D (t r)`.
    have havg : ∑ r : Fin M, Δ r * phiQ q A l w (D (t r)) ≤ fractionalCostQ q A l w x := by
      have hreach (i : V) (d : ℕ) (k : V) :
          ∑ r : Fin M, Δ r *
              (if k ∈ relImage (RelPow A d) (relSet (D (t r)) i) then (1 : ℝ) else 0) ≤
            ∑ L : Finset V, x i L *
              (if k ∈ relImage (RelPow A d) L then (1 : ℝ) else 0) := by
        let J : Finset V := univ.filter fun j => RelPow A d j k
        rcases J.eq_empty_or_nonempty with hJe | hJne
        · have hno (T : Finset V) : k ∉ relImage (RelPow A d) T := by
            intro hk
            obtain ⟨j, _, hjk⟩ := image_mem_iff.mp hk
            have : j ∈ J := mem_filter.mpr ⟨mem_univ j, hjk⟩
            rw [hJe] at this
            exact notMem_empty j this
          simp [hno]
        · obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image J (fun j => y i j) hJne
          have hjk₀ : RelPow A d j₀ k :=
            (mem_filter.mp (show j₀ ∈ univ.filter (fun j => RelPow A d j k) from hj₀)).2
          have hiff (r : Fin M) :
              k ∈ relImage (RelPow A d) (relSet (D (t r)) i) ↔
                s ⟨r.1 + 1, by omega⟩ ≤ y i j₀ := by
            rw [image_mem_iff, ← ht_iff r (hyS i j₀)]
            constructor
            · rintro ⟨j, hj, hjk⟩
              have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ j, hjk⟩
              have hj' : t r < y i j := (mem_relSet (R := D (t r))).mp hj
              exact lt_of_lt_of_le hj' (hmax j hjJ)
            · intro hlt
              exact ⟨j₀, mem_relSet.mpr hlt, hjk₀⟩
          simp_rw [hiff]
          have htel := discrete_threshold_eq h0S (fun u hu => (hS_bounds u hu).1) (hyS i j₀)
          dsimp only at htel
          change ∑ r : Fin M, Δ r * (if s ⟨r.1 + 1, by omega⟩ ≤ y i j₀ then (1 : ℝ) else 0) =
              y i j₀ at htel
          rw [htel]
          change ∑ L, (if j₀ ∈ L then x i L else 0) ≤ _
          refine sum_le_sum fun L _ => ?_
          split_ifs with hjL hkL
          · linarith
          · exact (hkL (image_mem_iff.mpr ⟨j₀, hjL, hjk₀⟩)).elim
          · exact mul_nonneg (hx.nonneg i L) zero_le_one
          · linarith
      have hself (i : V) (j : V) :
          ∑ r : Fin M, Δ r * (if j ∈ relSet (D (t r)) i then (1 : ℝ) else 0) =
            ∑ L : Finset V, x i L * (if j ∈ L then (1 : ℝ) else 0) := by
        have hiff (r : Fin M) :
            j ∈ relSet (D (t r)) i ↔ s ⟨r.1 + 1, by omega⟩ ≤ y i j := by
          rw [mem_relSet]
          exact ht_iff r (hyS i j)
        simp_rw [hiff]
        have htel := discrete_threshold_eq h0S (fun u hu => (hS_bounds u hu).1) (hyS i j)
        dsimp only at htel
        change ∑ r : Fin M, Δ r * (if s ⟨r.1 + 1, by omega⟩ ≤ y i j then (1 : ℝ) else 0) =
            y i j at htel
        rw [htel]
        unfold y marginalQ
        refine sum_congr rfl fun L _ => ?_
        split_ifs <;> ring
      have hmem_sum (T : Finset V) : ∑ k ∈ T, w k = ∑ k : V, if k ∈ T then w k else 0 := by simp
      have hpw_lhs (i : V) :
          ∑ r : Fin M, Δ r * p_w q A w (relSet (D (t r)) i) ≤
            ∑ L : Finset V, x i L * p_w q A w L := by
        unfold p_w
        simp_rw [mul_sum]
        rw [sum_comm, sum_comm (s := (univ : Finset (Finset V)))]
        refine sum_le_sum fun d _ => ?_
        simp_rw [mul_sub, sum_sub_distrib]
        have h1 : ∑ r : Fin M, Δ r * (∑ k ∈ relImage (RelPow A d) (relSet (D (t r)) i), w k) ≤
            ∑ L : Finset V, x i L * (∑ k ∈ relImage (RelPow A d) L, w k) := by
          have rewl : (∑ r : Fin M, Δ r * ∑ k ∈ relImage (RelPow A d) (relSet (D (t r)) i), w k) =
              ∑ k : V, w k * ∑ r : Fin M, Δ r *
                (if k ∈ relImage (RelPow A d) (relSet (D (t r)) i) then (1 : ℝ) else 0) := by
            simp_rw [hmem_sum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun k _ => sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
          have rewr : (∑ L : Finset V, x i L * ∑ k ∈ relImage (RelPow A d) L, w k) =
              ∑ k : V, w k * ∑ L : Finset V, x i L *
                (if k ∈ relImage (RelPow A d) L then (1 : ℝ) else 0) := by
            simp_rw [hmem_sum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun k _ => sum_congr rfl fun L _ => ?_
            split_ifs <;> ring
          rw [rewl, rewr]
          exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hreach i d k) (hw k)
        have h2 : ∑ r : Fin M, Δ r * (∑ j ∈ relSet (D (t r)) i, w j) =
            ∑ L : Finset V, x i L * (∑ j ∈ L, w j) := by
          have rewl : (∑ r : Fin M, Δ r * ∑ j ∈ relSet (D (t r)) i, w j) =
              ∑ j : V, w j * ∑ r : Fin M, Δ r *
                (if j ∈ relSet (D (t r)) i then (1 : ℝ) else 0) := by
            simp_rw [hmem_sum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
          have rewr : (∑ L : Finset V, x i L * ∑ j ∈ L, w j) =
              ∑ j : V, w j * ∑ L : Finset V, x i L *
                (if j ∈ L then (1 : ℝ) else 0) := by
            simp_rw [hmem_sum, mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun j _ => sum_congr rfl fun L _ => ?_
            split_ifs <;> ring
          rw [rewl, rewr]
          exact sum_congr rfl fun j _ => congrArg (w j * ·) (hself i j)
        linarith
      unfold phiQ fractionalCostQ
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      have h1 : (∑ r : Fin M, Δ r * (l i * p_w q A w (relSet (D (t r)) i))) =
          l i * ∑ r : Fin M, Δ r * p_w q A w (relSet (D (t r)) i) := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by ring
      have h2 : (∑ L : Finset V, x i L * (l i * p_w q A w L)) =
          l i * ∑ L : Finset V, x i L * p_w q A w L := by
        rw [mul_sum]
        exact sum_congr rfl fun L _ => by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hpw_lhs i) (hl i)
    -- Symmetry of `Δ r` and `t r` under `r ↦ M - 1 - r`.
    let revIdx : Fin M → Fin M := fun r => ⟨M - 1 - r.1, by omega⟩
    have hrev_inv : Function.Involutive revIdx := fun r => Fin.ext (by dsimp [revIdx]; omega)
    have hΔ_symm (r : Fin M) : Δ (revIdx r) = Δ r := by
      dsimp only [Δ, revIdx]
      have h1 : (⟨M - 1 - r.1 + 1, by omega⟩ : Fin S.card) = ⟨M - r.1, by omega⟩ :=
        Fin.ext (by dsimp [M]; omega)
      have h2 : (⟨M - 1 - r.1, by omega⟩ : Fin S.card) = ⟨M - (r.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp [M]; omega)
      rw [h1, h2, hs_symm ⟨r.1, by omega⟩, hs_symm ⟨r.1 + 1, by omega⟩]
      ring
    have ht_symm (r : Fin M) : t (revIdx r) = 1 - t r := by
      dsimp only [t, revIdx]
      have h1 : (⟨M - 1 - r.1 + 1, by omega⟩ : Fin S.card) = ⟨M - r.1, by omega⟩ :=
        Fin.ext (by dsimp [M]; omega)
      have h2 : (⟨M - 1 - r.1, by omega⟩ : Fin S.card) = ⟨M - (r.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp [M]; omega)
      rw [h1, h2, hs_symm ⟨r.1, by omega⟩, hs_symm ⟨r.1 + 1, by omega⟩]
      ring
    have havg_rev : ∑ r : Fin M, Δ r * phiQ q A l w (D (1 - t r)) =
        ∑ r : Fin M, Δ r * phiQ q A l w (D (t r)) := by
      calc
        ∑ r : Fin M, Δ r * phiQ q A l w (D (1 - t r))
            = ∑ r : Fin M, Δ (revIdx r) * phiQ q A l w (D (t (revIdx r))) := by
              refine sum_congr rfl fun r _ => by rw [hΔ_symm, ht_symm]
        _ = ∑ r : Fin M, Δ r * phiQ q A l w (D (t r)) :=
              Fintype.sum_equiv hrev_inv.toPerm _ _ fun _ => rfl
    have hsum_pair :
        ∑ r : Fin M, Δ r * (phiQ q A l w (D (t r)) + phiQ q A l w (D (1 - t r))) ≤
          2 * fractionalCostQ q A l w x := by
      simp_rw [mul_add]
      rw [sum_add_distrib, havg_rev]
      linarith
    have hneM : (univ : Finset (Fin M)).Nonempty := ⟨⟨0, hMpos⟩, mem_univ _⟩
    obtain ⟨r₀, _, hr₀⟩ := exists_min_image univ
      (fun r : Fin M => phiQ q A l w (D (t r)) + phiQ q A l w (D (1 - t r))) hneM
    have hbest : phiQ q A l w (D (t r₀)) + phiQ q A l w (D (1 - t r₀)) ≤
        2 * fractionalCostQ q A l w x := by
      have hle : (phiQ q A l w (D (t r₀)) + phiQ q A l w (D (1 - t r₀))) * ∑ r : Fin M, Δ r ≤
          ∑ r : Fin M, Δ r * (phiQ q A l w (D (t r)) + phiQ q A l w (D (1 - t r))) := by
        rw [mul_sum]
        refine sum_le_sum fun r _ => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hr₀ r (mem_univ r)) (hΔ_pos r).le
      rw [hΔ_sum, mul_one] at hle
      exact hle.trans hsum_pair
    obtain ⟨h0, h1⟩ := ht_open r₀
    by_cases hhalf : 1 - t r₀ ≤ t r₀
    · refine ⟨D (t r₀), D (1 - t r₀), fun i j hij => lt_of_le_of_lt hhalf hij,
        hCC (t r₀) h0 h1, hbest⟩
    · have hle' : t r₀ ≤ 1 - t r₀ := le_of_not_ge hhalf
      have hCC' := hCC (t r₀) h0 h1
      refine ⟨D (1 - t r₀), D (t r₀), fun i j hij => lt_of_le_of_lt hle' hij,
        ⟨hCC'.containsL, hCC'.containsK, hCC'.upperL, hCC'.upperK, hCC'.freeLK, hCC'.freeKL⟩,
        by linarith⟩
  · intro K L hKL
    have hmarg (i j : V) : marginalQ (halfMixture K L) i j =
        (if K i j then (1 / 2 : ℝ) else 0) + (if L i j then (1 / 2 : ℝ) else 0) := by
      unfold marginalQ halfMixture
      simp_rw [ite_add_zero]
      rw [sum_add_distrib]
      have hsingle (R : V → V → Prop) :
          (∑ S : Finset V, if j ∈ S then if relSet R i = S then (1 / 2 : ℝ) else 0 else 0) =
            if R i j then (1 / 2 : ℝ) else 0 := by
        rw [sum_eq_single (relSet R i)]
        · simp [mem_relSet]
        · intro S _ hne; simp [Ne.symm hne]
        · simp
      rw [hsingle K, hsingle L]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i S
      unfold halfMixture
      split_ifs <;> norm_num
    · intro i S hne
      unfold halfMixture at hne
      by_cases hK : relSet K i = S
      · rw [← hK]
        exact ⟨relSet_mono hKL.containsK i, relSet_mono hKL.upperK i⟩
      · by_cases hL : relSet L i = S
        · rw [← hL]
          exact ⟨relSet_mono hKL.containsL i, relSet_mono hKL.upperL i⟩
        · simp [hK, hL] at hne
    · intro i
      unfold halfMixture
      rw [sum_add_distrib]
      simp
      norm_num
    · rintro ⟨i, j, k⟩ ⟨hki, hnc⟩
      rw [hmarg i j, hmarg j k]
      by_cases hKij : K i j <;> by_cases hLij : L i j <;>
        by_cases hKjk : K j k <;> by_cases hLjk : L j k
      all_goals
        first
        | exact (hnc (hKL.freeKL i j k hKij hLjk hki)).elim
        | exact (hnc (hKL.freeLK i j k hLij hKjk hki)).elim
        | (simp only [hKij, hLij, hKjk, hLjk, ↓reduceIte]; norm_num)
    · unfold fractionalCostQ halfMixture phiQ
      simp_rw [add_mul]
      have hrow (i : V) :
          (∑ S : Finset V, ((if relSet K i = S then (1 / 2 : ℝ) else 0) * (l i * p_w q A w S) +
              (if relSet L i = S then (1 / 2 : ℝ) else 0) * (l i * p_w q A w S))) =
            (l i * p_w q A w (relSet K i) + l i * p_w q A w (relSet L i)) / 2 := by
        rw [sum_add_distrib]
        simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
        ring
      simp_rw [hrow, ← sum_div, sum_add_distrib]

/-- Upward-downward conflict covering condition `N(E) ⊆ F` for `E ⊆ U \ H` and `F ⊆ H \ A`
(Astra #15 §5.1). -/
def CoversConflicts (q : ℕ) (A H E F : V → V → Prop) : Prop :=
  (∀ i j, E i j → perp (RelPow A (q - 1)) i j ∧ ¬ H i j) ∧
  (∀ i j, F i j → H i j ∧ ¬ A i j) ∧
  (∀ i j k, ConflictQ q A (i, j, k) → E i j → H j k → F j k) ∧
  (∀ i j k, ConflictQ q A (i, j, k) → E j k → H i j → F i j)

/-- **Astra #15 §5.1 Cut Theorem `(1) ↔ (3)` (all `q ≥ 3`):**
A `q`-admissible extension `H` (`CrossCompatible q A H H`) attains the two-copy fractional
optimum (`2 * Φ_λ(H) ≤ Φ_λ(K) + Φ_λ(L)` for all cross-compatible `(K, L)`) if and only if
for every addition set `E ⊆ U \ H` and deletion set `F ⊆ H \ A` covering all conflicts from `E`,
the upward saving `r(E) = Φ_λ(H) - Φ_λ(H ∪ E)` is at most the downward cost
`d(F) = Φ_λ(H \ F) - Φ_λ(H)`. -/
theorem admissible_fractional_opt_iff_upward_downward {q : ℕ} {A H : V → V → Prop}
    (hH : CrossCompatible q A H H) {l w : V → ℝ} (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i) :
    (∀ K L, CrossCompatible q A K L →
      2 * phiQ q A l w H ≤ phiQ q A l w K + phiQ q A l w L) ↔
    (∀ E F : V → V → Prop, CoversConflicts q A H E F →
      phiQ q A l w H - phiQ q A l w (fun i j => H i j ∨ E i j) ≤
        phiQ q A l w (fun i j => H i j ∧ ¬ F i j) - phiQ q A l w H) := by
  constructor
  · intro hopt E F ⟨hE, hF, hcov1, hcov2⟩
    let K : V → V → Prop := fun i j => H i j ∧ ¬ F i j
    let L : V → V → Prop := fun i j => H i j ∨ E i j
    have hKL : CrossCompatible q A K L := by
      refine ⟨fun i j a => ⟨hH.containsK i j a, fun f => (hF i j f).2 a⟩,
        fun i j a => Or.inl (hH.containsL i j a),
        fun i j k => hH.upperK i j k.1,
        fun i j e => e.elim (hH.upperL i j) (fun he => (hE i j he).1),
        fun i j k hk hl' hki => ?_, fun i j k hl' hk hki => ?_⟩
      · rcases hl' with hjk | ejk
        · exact hH.freeKL i j k hk.1 hjk hki
        · by_contra hnc
          exact hk.2 (hcov2 i j k ⟨hki, hnc⟩ ejk hk.1)
      · rcases hl' with hij | eij
        · exact hH.freeLK i j k hij hk.1 hki
        · by_contra hnc
          exact hk.2 (hcov1 i j k ⟨hki, hnc⟩ eij hk.1)
    linarith [hopt K L hKL]
  · intro hcut K L hKL
    have hhalf {X Y : V → V → Prop} (hXY : CrossCompatible q A X Y) :
        2 * phiQ q A l w H ≤ phiQ q A l w (X ⊓ H) + phiQ q A l w (Y ⊔ H) := by
      let E : V → V → Prop := fun i j => Y i j ∧ ¬ H i j
      let F : V → V → Prop := fun i j => H i j ∧ ¬ X i j
      have hcov : CoversConflicts q A H E F := by
        refine ⟨fun i j e => ⟨hXY.upperL i j e.1, e.2⟩,
          fun i j f => ⟨f.1, fun a => f.2 (hXY.containsK i j a)⟩,
          fun i j k ⟨hki, hnc⟩ eij hjk => ⟨hjk, fun xjk => hnc (hXY.freeLK i j k eij.1 xjk hki)⟩,
          fun i j k ⟨hki, hnc⟩ ejk hij => ⟨hij, fun xij => hnc (hXY.freeKL i j k xij ejk.1 hki)⟩⟩
      have hle := hcut E F hcov
      have heqK : (fun i j => H i j ∧ ¬ F i j) = (X ⊓ H) := by
        ext i j; simp only [F, Pi.inf_apply, inf_Prop_eq]; tauto
      have heqL : (fun i j => H i j ∨ E i j) = (Y ⊔ H) := by
        ext i j; simp only [E, Pi.sup_apply, sup_Prop_eq]; tauto
      rw [heqK, heqL] at hle
      linarith
    have hsymm : CrossCompatible q A L K :=
      ⟨hKL.containsL, hKL.containsK, hKL.upperL, hKL.upperK, hKL.freeLK, hKL.freeKL⟩
    have h1 := hhalf hKL
    have h2 := hhalf hsymm
    have hsub := crossCompatible_phi_submodular q A hl hw K L H H
    linarith [h1, h2, hsub]

end CrossCompatibleLattice

section PriceCert

variable {V : Type} [Fintype V]

structure PriceCertificateQ [DecidableEq V] (q : ℕ) (A S : V → V → Prop) (l w : V → ℝ)
    (π : V × V × V → ℝ) (b : V → ℝ) : Prop where
  positive : ∀ i, 0 < l i
  nonneg : ∀ t, 0 ≤ π t
  supported : ∀ t, π t ≠ 0 → ConflictQ q A t
  row : ∀ i L, BoxQ q A i L → b i ≤ l i * p_w q A w L + charge π i L
  comparison : phiQ q A l w S ≤ (∑ i, b i) - ∑ t, π t

private lemma expected_price' [DecidableEq V] (π : V × V × V → ℝ) (x : V → Finset V → ℝ) :
    (∑ i, ∑ L, x i L * charge π i L) =
      ∑ t, (marginalQ x t.1 t.2.1 + marginalQ x t.2.1 t.2.2) * π t := by
  unfold charge
  simp only [mul_sum]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  simp only [marginalQ, add_mul, sum_add_distrib, mul_add, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true, sum_mul, ite_mul, zero_mul]

/-- Weak LP duality for general-`q` conflict-price certificates: any `PriceCertificateQ`
lower-bounds every feasible `FractionalQ q A` distribution. -/
theorem fractionalQ_of_priceCertificateQ [DecidableEq V] {q : ℕ} {A S : V → V → Prop}
    {l w : V → ℝ} {π : V × V × V → ℝ} {b : V → ℝ}
    (p : PriceCertificateQ q A S l w π b) {x : V → Finset V → ℝ} (hx : FractionalQ q A x) :
    phiQ q A l w S ≤ fractionalCostQ q A l w x := by
  have cap : (∑ i, ∑ L, x i L * charge π i L) ≤ ∑ t, π t := by
    rw [expected_price']
    refine sum_le_sum fun t _ => ?_
    by_cases z : π t = 0
    · simp [z]
    exact mul_le_of_le_one_left (p.nonneg t) (hx.legal t (p.supported t z))
  have row (i : V) : b i ≤ ∑ L, x i L * (l i * p_w q A w L + charge π i L) := by
    calc
      b i = ∑ L, x i L * b i := by rw [← sum_mul, hx.probability, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun L _ => ?_
        by_cases z : x i L = 0
        · simp [z]
        exact mul_le_mul_of_nonneg_left (p.row i L (hx.box i L z)) (hx.nonneg i L)
  have hle := sum_le_sum (s := univ) fun i _ => row i
  simp only [mul_add, sum_add_distrib] at hle
  unfold fractionalCostQ
  linarith [p.comparison]

/-- Any `PriceCertificateQ` certifies optimality of `S` against all two-copy
cross-compatible pairs `(K, L)`. -/
theorem crossCompatible_of_priceCertificateQ [DecidableEq V] {q : ℕ} {A S : V → V → Prop}
    {l w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {π : V × V × V → ℝ} {b : V → ℝ}
    (p : PriceCertificateQ q A S l w π b) {K L : V → V → Prop}
    (hKL : CrossCompatible q A K L) :
    2 * phiQ q A l w S ≤ phiQ q A l w K + phiQ q A l w L := by
  have hhalf := (fractional_min_half_crossCompatible (q := q) (A := A)
    (fun i => (p.positive i).le) hw).2 K L hKL
  have hle := fractionalQ_of_priceCertificateQ p hhalf.1
  rw [hhalf.2] at hle
  linarith

end PriceCert

section CanonicalMinimizersAndDualGap

variable {V : Type} [Fintype V]

omit [Fintype V] in
/-- Any `NoShortReturn q A` relation (`3 ≤ q`) forms a self-cross-compatible pair `(A, A)`. -/
theorem crossCompatible_self_of_noShortReturn {q : ℕ} (hq : 3 ≤ q) {A : V → V → Prop}
    (hcq : NoShortReturn q A) : CrossCompatible q A A A := by
  have hup : ∀ i j, A i j → perp (RelPow A (q - 1)) i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · exact Or.inr fun hji => he (hcq i j hij hji)
  have hfree : ∀ i j k, A i j → A j k → RelPow A (q - 2) k i → i = j ∧ j = k := by
    intro i j k hij hjk hki
    have hji : RelPow A (q - 1) j i := by
      have h1 : RelPow A ((q - 2) + 1) j i := (relPow_comp_left (q - 2) j i).mp ⟨k, hjk, hki⟩
      rwa [show q - 2 + 1 = q - 1 by omega] at h1
    have hkj : RelPow A (q - 1) k j := by
      have h1 : RelPow A ((q - 2) + 1) k j := ⟨i, hki, hij⟩
      rwa [show q - 2 + 1 = q - 1 by omega] at h1
    exact ⟨hcq i j hij hji, hcq j k hjk hkj⟩
  exact ⟨fun _ _ h => h, fun _ _ h => h, hup, hup, hfree, hfree⟩

/-- **Neon #2 Theorem 1(3) (Canonical Extreme Minimizers `(K_min, L_max)`):**
For any `l, w ≥ 0` and any nonempty cross-compatible lattice `CrossCompatible q A`, the global
minimizers of `Φ_l(K) + Φ_l(L)` admit a unique `⊑`-minimum `(Kmin, Lmax)` (`Kmin ≤ K, L ≤ Lmax`
for every minimizer `(K, L)`). Moreover `Kmin ≤ Lmax`, `CrossCompatible q A Kmin Kmin`, and
`Φ_l(Lmax) ≤ Φ_l(Kmin)`. -/
theorem exists_canonical_extreme_minimizers {q : ℕ} {A : V → V → Prop}
    {l w : V → ℝ} (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i)
    (hne : ∃ K₀ L₀, CrossCompatible q A K₀ L₀) :
    ∃ Kmin Lmax : V → V → Prop,
      CrossCompatible q A Kmin Lmax ∧
      (∀ K L, CrossCompatible q A K L →
        phiQ q A l w Kmin + phiQ q A l w Lmax ≤ phiQ q A l w K + phiQ q A l w L) ∧
      (∀ K L, CrossCompatible q A K L →
        phiQ q A l w K + phiQ q A l w L = phiQ q A l w Kmin + phiQ q A l w Lmax →
        (∀ i j, Kmin i j → K i j) ∧ (∀ i j, L i j → Lmax i j) ∧
        (∀ i j, Kmin i j → L i j) ∧ (∀ i j, K i j → Lmax i j)) ∧
      (∀ Kmin' Lmax',
        CrossCompatible q A Kmin' Lmax' →
        (∀ K L, CrossCompatible q A K L →
          phiQ q A l w Kmin' + phiQ q A l w Lmax' ≤ phiQ q A l w K + phiQ q A l w L) →
        (∀ K L, CrossCompatible q A K L →
          phiQ q A l w K + phiQ q A l w L = phiQ q A l w Kmin' + phiQ q A l w Lmax' →
          (∀ i j, Kmin' i j → K i j) ∧ (∀ i j, L i j → Lmax' i j)) →
        Kmin' = Kmin ∧ Lmax' = Lmax) ∧
      (∀ i j, Kmin i j → Lmax i j) ∧
      CrossCompatible q A Kmin Kmin ∧
      phiQ q A l w Lmax ≤ phiQ q A l w Kmin := by
  classical
  let := Fintype.ofFinite ((V → V → Prop) × (V → V → Prop))
  let X : Finset ((V → V → Prop) × (V → V → Prop)) :=
    univ.filter fun p => CrossCompatible q A p.1 p.2
  have hX_ne : X.Nonempty := by
    obtain ⟨K₀, L₀, h0⟩ := hne
    exact ⟨(K₀, L₀), mem_filter.mpr ⟨mem_univ _, h0⟩⟩
  let F : (V → V → Prop) × (V → V → Prop) → ℝ := fun p => phiQ q A l w p.1 + phiQ q A l w p.2
  obtain ⟨p₀, hp₀X, hp₀_min⟩ := exists_min_image X F hX_ne
  let mOpt : ℝ := F p₀
  let M : Finset ((V → V → Prop) × (V → V → Prop)) := X.filter fun p => F p = mOpt
  have hM_ne : M.Nonempty := ⟨p₀, mem_filter.mpr ⟨hp₀X, rfl⟩⟩
  have hmemM {p : (V → V → Prop) × (V → V → Prop)} :
      p ∈ M ↔ CrossCompatible q A p.1 p.2 ∧ F p = mOpt := by
    simp [M, X]
  have hM_inf : ∀ p₁ ∈ M, ∀ p₂ ∈ M, (p₁.1 ⊓ p₂.1, p₁.2 ⊔ p₂.2) ∈ M := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨hc₁, hf₁⟩ := hmemM.mp hp₁
    obtain ⟨hc₂, hf₂⟩ := hmemM.mp hp₂
    obtain ⟨hinf, hsup⟩ := crossCompatible_inf_sup hc₁ hc₂
    have hge1 : mOpt ≤ F (p₁.1 ⊓ p₂.1, p₁.2 ⊔ p₂.2) :=
      hp₀_min _ (mem_filter.mpr ⟨mem_univ _, hinf⟩)
    have hge2 : mOpt ≤ F (p₁.1 ⊔ p₂.1, p₁.2 ⊓ p₂.2) :=
      hp₀_min _ (mem_filter.mpr ⟨mem_univ _, hsup⟩)
    have hsub := crossCompatible_phi_submodular q A hl hw p₁.1 p₁.2 p₂.1 p₂.2
    refine hmemM.mpr ⟨hinf, ?_⟩
    dsimp only [F] at hf₁ hf₂ hge1 hge2 ⊢
    linarith
  have hM_swap {K L : V → V → Prop} (h : (K, L) ∈ M) : (L, K) ∈ M := by
    obtain ⟨hc, hf⟩ := hmemM.mp h
    refine hmemM.mpr ⟨⟨hc.containsL, hc.containsK, hc.upperL, hc.upperK, hc.freeLK, hc.freeKL⟩, ?_⟩
    dsimp only [F] at hf ⊢
    linarith
  have hfold : ∀ S : Finset ((V → V → Prop) × (V → V → Prop)), S.Nonempty → S ⊆ M →
      ((fun i j => ∀ p ∈ S, p.1 i j), (fun i j => ∃ p ∈ S, p.2 i j)) ∈ M := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne'; exact (not_nonempty_empty hne').elim
    | @insert p T hpT ih =>
      intro _ hsub
      have hpM : p ∈ M := hsub (mem_insert_self p T)
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · convert hpM using 1
        apply Prod.ext <;> (ext i j; simp)
      · have hTM : T ⊆ M := fun q hq => hsub (mem_insert_of_mem hq)
        have hcomb := hM_inf p hpM _ (ih hTne hTM)
        convert hcomb using 1
        apply Prod.ext
        · ext i j; simp [Pi.inf_apply]
        · ext i j; simp [Pi.sup_apply]
  let Kmin : V → V → Prop := fun i j => ∀ p ∈ M, p.1 i j
  let Lmax : V → V → Prop := fun i j => ∃ p ∈ M, p.2 i j
  have hKL_M : (Kmin, Lmax) ∈ M := hfold M hM_ne Subset.rfl
  obtain ⟨hKL_cc, hKL_opt⟩ := hmemM.mp hKL_M
  have hmin_all : ∀ K L, CrossCompatible q A K L →
      phiQ q A l w Kmin + phiQ q A l w Lmax ≤ phiQ q A l w K + phiQ q A l w L := by
    intro K L hKL
    have hle := hp₀_min (K, L) (mem_filter.mpr ⟨mem_univ _, hKL⟩)
    dsimp only [F] at hKL_opt hle
    linarith
  have hbounds : ∀ K L, CrossCompatible q A K L →
      phiQ q A l w K + phiQ q A l w L = phiQ q A l w Kmin + phiQ q A l w Lmax →
      (∀ i j, Kmin i j → K i j) ∧ (∀ i j, L i j → Lmax i j) ∧
      (∀ i j, Kmin i j → L i j) ∧ (∀ i j, K i j → Lmax i j) := by
    intro K L hKL heq
    have hM1 : (K, L) ∈ M := hmemM.mpr ⟨hKL, heq.trans hKL_opt⟩
    have hM2 : (L, K) ∈ M := hM_swap hM1
    exact ⟨fun i j h => h (K, L) hM1, fun i j h => ⟨(K, L), hM1, h⟩,
      fun i j h => h (L, K) hM2, fun i j h => ⟨(L, K), hM2, h⟩⟩
  have huniq : ∀ Kmin' Lmax',
      CrossCompatible q A Kmin' Lmax' →
      (∀ K L, CrossCompatible q A K L →
        phiQ q A l w Kmin' + phiQ q A l w Lmax' ≤ phiQ q A l w K + phiQ q A l w L) →
      (∀ K L, CrossCompatible q A K L →
        phiQ q A l w K + phiQ q A l w L = phiQ q A l w Kmin' + phiQ q A l w Lmax' →
        (∀ i j, Kmin' i j → K i j) ∧ (∀ i j, L i j → Lmax' i j)) →
      Kmin' = Kmin ∧ Lmax' = Lmax := by
    intro Kmin' Lmax' hcc' hopt' hbd'
    have heq : phiQ q A l w Kmin' + phiQ q A l w Lmax' =
        phiQ q A l w Kmin + phiQ q A l w Lmax :=
      le_antisymm (hopt' Kmin Lmax hKL_cc) (hmin_all Kmin' Lmax' hcc')
    have h1 := hbounds Kmin' Lmax' hcc' heq
    have h2 := hbd' Kmin Lmax hKL_cc heq.symm
    exact ⟨funext fun i => funext fun j => propext ⟨h2.1 i j, h1.1 i j⟩,
      funext fun i => funext fun j => propext ⟨h1.2.1 i j, h2.2 i j⟩⟩
  have hKmin_le_Lmax : ∀ i j, Kmin i j → Lmax i j := (hbounds Kmin Lmax hKL_cc rfl).2.2.1
  have hKmin_cc : CrossCompatible q A Kmin Kmin :=
    ⟨hKL_cc.containsK, hKL_cc.containsK, hKL_cc.upperK, hKL_cc.upperK,
      fun i j k hij hjk hki => hKL_cc.freeKL i j k hij (hKmin_le_Lmax j k hjk) hki,
      fun i j k hij hjk hki => hKL_cc.freeKL i j k hij (hKmin_le_Lmax j k hjk) hki⟩
  have hphi_order : phiQ q A l w Lmax ≤ phiQ q A l w Kmin := by
    linarith [hmin_all Kmin Kmin hKmin_cc]
  exact ⟨Kmin, Lmax, hKL_cc, hmin_all, hbounds, huniq, hKmin_le_Lmax, hKmin_cc, hphi_order⟩

omit [Fintype V] in
/-- **Neon #2 Theorem 1(4) (Left-Residual Self-Map):**
`(A L_A(K), A L_A(L))` maps `CrossCompatible q A` into itself. -/
theorem crossCompatible_leftResidual_selfMap {q : ℕ} (hq : 3 ≤ q) {A K L : V → V → Prop}
    (hr : ∀ i, A i i) (h : CrossCompatible q A K L) :
    CrossCompatible q A (CompRel A (leftResidual A K)) (CompRel A (leftResidual A L)) := by
  let K' := CompRel A (leftResidual A K)
  let L' := CompRel A (leftResidual A L)
  have hcK : ∀ i j, A i j → K' i j := fun i j hij => ⟨j, hij, fun k a => h.containsK j k a⟩
  have hcL : ∀ i j, A i j → L' i j := fun i j hij => ⟨j, hij, fun k a => h.containsL j k a⟩
  have hfree {X Y : V → V → Prop} (g : CrossCompatible q A X Y) :
      ∀ i j k, CompRel A (leftResidual A X) i j → CompRel A (leftResidual A Y) j k →
        RelPow A (q - 2) k i → i = j ∧ j = k := by
    rintro i j k ⟨u, hiu, huj⟩ ⟨v, hjv, hvk⟩ hki
    have hq2 : q - 2 = (q - 3) + 1 := by omega
    rw [hq2] at hki
    obtain ⟨w, hkw, hwi⟩ := (relPow_comp_left (q - 3) k i).mpr hki
    have huv : X u v := huj v hjv
    have hvw : Y v w := hvk w hkw
    have hwu : RelPow A (q - 2) w u := by
      rw [hq2]
      exact ⟨i, hwi, hiu⟩
    obtain ⟨rfl, rfl⟩ := g.freeKL u v w huv hvw hwu
    have hiu_eq : i = u := (g.freeKL i u u (g.containsK i u hiu) (g.containsL u u (hr u))
      (relPow_mono hr (show q - 3 ≤ q - 2 by omega) hwi)).1
    have huj_eq : u = j := (g.freeKL u j u (huj j (hr j)) (g.containsL j u hjv)
      (relPow_refl hr (q - 2) u)).1
    have huk_eq : u = k := (g.freeLK u k u (hvk k (hr k)) (g.containsK k u hkw)
      (relPow_refl hr (q - 2) u)).1
    exact ⟨hiu_eq.trans huj_eq, huj_eq.symm.trans huk_eq⟩
  have hsymm : CrossCompatible q A L K :=
    ⟨h.containsL, h.containsK, h.upperL, h.upperK, h.freeLK, h.freeKL⟩
  have hfKL := hfree h
  have hfLK := hfree hsymm
  have hupK : ∀ i j, K' i j → perp (RelPow A (q - 1)) i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · refine Or.inr fun hji => he ?_
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1] at hji
      obtain ⟨k, hjk, hki⟩ := (relPow_comp_left (q - 2) j i).mpr hji
      exact (hfKL i j k hij (hcL j k hjk) hki).1
  have hupL : ∀ i j, L' i j → perp (RelPow A (q - 1)) i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · refine Or.inr fun hji => he ?_
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1] at hji
      obtain ⟨k, hjk, hki⟩ := (relPow_comp_left (q - 2) j i).mpr hji
      exact (hfLK i j k hij (hcK j k hjk) hki).1
  exact ⟨hcK, hcL, hupK, hupL, hfKL, hfLK⟩

/-- Total per-arc dual conflict charge `c_{ij} = ∑_k π(i, j, k) + ∑_h π(h, i, j)`. -/
def arcCharge (π : V × V × V → ℝ) (i j : V) : ℝ :=
  (∑ k : V, π (i, j, k)) + ∑ h : V, π (h, i, j)

private lemma charge_eq_sum_arcCharge [DecidableEq V] (π : V × V × V → ℝ) (i : V) (X : Finset V) :
    charge π i X = ∑ j ∈ X, arcCharge π i j := by
  unfold charge arcCharge
  rw [sum_add_distrib, sum_add_distrib]
  congr 1
  · simp_rw [Fintype.sum_prod_type]
    rw [sum_eq_single i (fun a _ hne => by simp [Ne.symm hne]) (by simp)]
    simp only [↓reduceIte]
    have h1 (j : V) : (∑ k : V, if j ∈ X then π (i, j, k) else 0) =
        if j ∈ X then ∑ k : V, π (i, j, k) else 0 := by split_ifs <;> simp
    simp_rw [h1, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp
  · simp_rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext h
      rw [sum_eq_single i (fun a _ hne => by simp [Ne.symm hne]) (by simp)]
    simp only [↓reduceIte]
    rw [sum_comm]
    have h1 (j : V) : (∑ h : V, if j ∈ X then π (h, i, j) else 0) =
        if j ∈ X then ∑ h : V, π (h, i, j) else 0 := by split_ifs <;> simp
    simp_rw [h1, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp

/-- **Neon #2 Theorem 3(3) (Exact Dual-Gap Identity):**
For any nested pair `K ≤ L` whose rows both minimize the charged row cost
`X ↦ l i * p_w q A w X + charge π i X` over `BoxQ q A i` for a nonnegative dual price `π ≥ 0`,
`Φ_l(K) - Φ_l(L) = ∑_{(i,j) ∈ L \ K} c_{ij} ≥ 0`, and equality holds iff `c_{ij} = 0` on
`L \ K`. -/
theorem dual_gap_eq_sum_charges [DecidableEq V] {q : ℕ} {A K L : V → V → Prop}
    {l w : V → ℝ} {π : V × V × V → ℝ}
    (hπ : ∀ t, 0 ≤ π t)
    (hKL_sub : ∀ i j, K i j → L i j)
    (hK_box : ∀ i, BoxQ q A i (relSet K i))
    (hL_box : ∀ i, BoxQ q A i (relSet L i))
    (hK_min : ∀ i X, BoxQ q A i X →
      l i * p_w q A w (relSet K i) + charge π i (relSet K i) ≤
        l i * p_w q A w X + charge π i X)
    (hL_min : ∀ i X, BoxQ q A i X →
      l i * p_w q A w (relSet L i) + charge π i (relSet L i) ≤
        l i * p_w q A w X + charge π i X) :
    phiQ q A l w K - phiQ q A l w L =
      ∑ i : V, ∑ j ∈ relSet L i \ relSet K i, arcCharge π i j ∧
    0 ≤ phiQ q A l w K - phiQ q A l w L ∧
    (phiQ q A l w K = phiQ q A l w L ↔ ∀ i j, L i j → ¬ K i j → arcCharge π i j = 0) := by
  have hrow_eq (i : V) :
      l i * p_w q A w (relSet K i) + charge π i (relSet K i) =
        l i * p_w q A w (relSet L i) + charge π i (relSet L i) :=
    le_antisymm (hK_min i (relSet L i) (hL_box i)) (hL_min i (relSet K i) (hK_box i))
  have hgap : phiQ q A l w K - phiQ q A l w L =
      ∑ i : V, ∑ j ∈ relSet L i \ relSet K i, arcCharge π i j := by
    unfold phiQ
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hri := hrow_eq i
    rw [charge_eq_sum_arcCharge, charge_eq_sum_arcCharge] at hri
    have hsd := sum_sdiff_eq_sub (f := arcCharge π i) (relSet_mono hKL_sub i)
    linarith
  have hc_nn (i j : V) : 0 ≤ arcCharge π i j :=
    add_nonneg (sum_nonneg fun _ _ => hπ _) (sum_nonneg fun _ _ => hπ _)
  have hgap_nn : 0 ≤ phiQ q A l w K - phiQ q A l w L := by
    rw [hgap]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => hc_nn i j
  refine ⟨hgap, hgap_nn, ?_⟩
  constructor
  · intro heq i j hLij hnotKij
    have hsum0 : ∑ a : V, ∑ b ∈ relSet L a \ relSet K a, arcCharge π a b = 0 := by linarith
    have hi_le : ∑ b ∈ relSet L i \ relSet K i, arcCharge π i b ≤ 0 :=
      (single_le_sum (s := univ)
        (f := fun a : V => ∑ b ∈ relSet L a \ relSet K a, arcCharge π a b)
        (fun a _ => sum_nonneg fun b _ => hc_nn a b) (mem_univ i)).trans_eq hsum0
    have hj_mem : j ∈ relSet L i \ relSet K i :=
      mem_sdiff.mpr ⟨mem_relSet.mpr hLij, fun h => hnotKij (mem_relSet.mp h)⟩
    have hj_le : arcCharge π i j ≤ 0 :=
      (single_le_sum (fun b _ => hc_nn i b) hj_mem).trans hi_le
    exact le_antisymm hj_le (hc_nn i j)
  · intro hzero
    have hsum0 : ∑ i : V, ∑ j ∈ relSet L i \ relSet K i, arcCharge π i j = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j hj =>
        hzero i j (mem_relSet.mp (mem_sdiff.mp hj).1)
          (fun h => (mem_sdiff.mp hj).2 (mem_relSet.mpr h))
    linarith

/-- **Zero-charge integrality corollary:**
If an optimal nested cross-compatible pair `(K, L)` has zero dual charge on `L \ K` for a
row-optimal nonnegative dual price `π ≥ 0`, then `Φ_l(K) = Φ_l(L) = m_frac`, `K` is itself
admissible (`CrossCompatible q A K K`), and `K` attains the full `FractionalQ q A` optimum. -/
theorem zero_charge_implies_integral_opt [DecidableEq V] {q : ℕ} {A K L : V → V → Prop}
    {l w : V → ℝ} {π : V × V × V → ℝ}
    (hl : ∀ i, 0 ≤ l i) (hw : ∀ i, 0 ≤ w i) (hπ : ∀ t, 0 ≤ π t)
    (hKL_cc : CrossCompatible q A K L) (hKL_sub : ∀ i j, K i j → L i j)
    (hKL_opt : ∀ K' L', CrossCompatible q A K' L' →
      phiQ q A l w K + phiQ q A l w L ≤ phiQ q A l w K' + phiQ q A l w L')
    (hK_min : ∀ i X, BoxQ q A i X →
      l i * p_w q A w (relSet K i) + charge π i (relSet K i) ≤
        l i * p_w q A w X + charge π i X)
    (hL_min : ∀ i X, BoxQ q A i X →
      l i * p_w q A w (relSet L i) + charge π i (relSet L i) ≤
        l i * p_w q A w X + charge π i X)
    (hzero : ∀ i j, L i j → ¬ K i j → arcCharge π i j = 0) :
    phiQ q A l w K = phiQ q A l w L ∧
    CrossCompatible q A K K ∧
    ∀ x, FractionalQ q A x → phiQ q A l w K ≤ fractionalCostQ q A l w x := by
  have hK_box (i : V) : BoxQ q A i (relSet K i) :=
    ⟨relSet_mono hKL_cc.containsK i, relSet_mono hKL_cc.upperK i⟩
  have hL_box (i : V) : BoxQ q A i (relSet L i) :=
    ⟨relSet_mono hKL_cc.containsL i, relSet_mono hKL_cc.upperL i⟩
  have heq : phiQ q A l w K = phiQ q A l w L :=
    ((dual_gap_eq_sum_charges hπ hKL_sub hK_box hL_box hK_min hL_min).2.2).mpr hzero
  have hK_cc : CrossCompatible q A K K :=
    ⟨hKL_cc.containsK, hKL_cc.containsK, hKL_cc.upperK, hKL_cc.upperK,
      fun i j k hij hjk hki => hKL_cc.freeKL i j k hij (hKL_sub j k hjk) hki,
      fun i j k hij hjk hki => hKL_cc.freeKL i j k hij (hKL_sub j k hjk) hki⟩
  refine ⟨heq, hK_cc, fun x hx => ?_⟩
  obtain ⟨K', L', _, hK'L'_cc, hle⟩ :=
    (fractional_min_half_crossCompatible (q := q) (A := A) hl hw).1 x hx
  have hopt := hKL_opt K' L' hK'L'_cc
  linarith

end CanonicalMinimizersAndDualGap

section ConflictCycles

variable {V : Type} [Fintype V]

/-- For any cross-compatible pair `(K, L)` on a reflexive relation `A` and any directed cycle
`c : ZMod m → V` of optional arcs in `L \ K`, we have
`c (t - 1) ∉ relImage (RelPow A (q - 2)) (relSet K (c t))` for every `t : ZMod m`. -/
theorem conflict_cycle_zero_interference {q m : ℕ} [NeZero m]
    {A K L : V → V → Prop} (hr : ∀ i, A i i) (hKL : CrossCompatible q A K L)
    (c : ZMod m → V)
    (harc : ∀ t : ZMod m, L (c t) (c (t + 1)) ∧ ¬ K (c t) (c (t + 1))) (t : ZMod m) :
    c (t - 1) ∉ relImage (RelPow A (q - 2)) (relSet K (c t)) := by
  intro hmem
  obtain ⟨u, huK, hu_ret⟩ := image_mem_iff.mp hmem
  have hKtu : K (c t) u := mem_relSet.mp huK
  have hLprev : L (c (t - 1)) (c t) := by
    have h1 := (harc (t - 1)).1
    rwa [sub_add_cancel] at h1
  obtain ⟨heq, _⟩ := hKL.freeLK (c (t - 1)) (c t) u hLprev hKtu hu_ret
  have hKprev : K (c (t - 1)) (c t) := hKL.containsK _ _ (heq ▸ hr (c (t - 1)))
  have hnotK : ¬ K (c (t - 1)) (c t) := by
    have h1 := (harc (t - 1)).2
    rwa [sub_add_cancel] at h1
  exact hnotK hKprev

private lemma charge_insert_eq [DecidableEq V] (π : V × V × V → ℝ) (i j : V)
    (X : Finset V) (hj : j ∉ X) :
    charge π i (insert j X) - charge π i X = arcCharge π i j := by
  have hchg (S : Finset V) : charge π i S = ∑ y ∈ S, arcCharge π i y := by
    unfold charge arcCharge
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    · simp_rw [Fintype.sum_prod_type]
      rw [sum_eq_single i (fun a _ hne => by simp [Ne.symm hne]) (by simp)]
      simp only [↓reduceIte]
      have h1 (y : V) : (∑ k : V, if y ∈ S then π (i, y, k) else 0) =
          if y ∈ S then ∑ k : V, π (i, y, k) else 0 := by split_ifs <;> simp
      simp_rw [h1, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp
    · simp_rw [Fintype.sum_prod_type]
      conv_lhs =>
        arg 2; ext h
        rw [sum_eq_single i (fun a _ hne => by simp [Ne.symm hne]) (by simp)]
      simp only [↓reduceIte]
      rw [sum_comm]
      have h1 (y : V) : (∑ h : V, if y ∈ S then π (h, i, y) else 0) =
          if y ∈ S then ∑ h : V, π (h, i, y) else 0 := by split_ifs <;> simp
      simp_rw [h1, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp
  rw [hchg (insert j X), hchg X, sum_insert hj]
  ring

/-- **Neon #4 Theorem 3(2)–(3) (Conflict-Cycle Sum-Saving Bound & Bypass Necessity, `q = 3`):**
For any reflexive `A`, any cross-compatible pair `(K, L)` at `q = 3`, any directed `HHA`-conflict
cycle `c : ZMod m → V` in `L \ K` (`A (c (t + 2)) (c t)` and `c (t + 1) ≠ c (t - 1)`), and any
nonnegative weights `w ≥ 0` (NO weakness assumed!):
1. Exact unconditional sum-saving bound:
   `∑ t, (p_w 3 A w (K_{c t}) - p_w 3 A w (insert (c (t + 1)) (K_{c t}))) ≤`
   `∑_{t : c (t - 3) ∈ K_{c t} A²} w (c (t - 3))`
   `- ∑ t, w(A°(c (t + 1)) \ (K_{c t} A ∪ {c (t - 1)}))`
   `- ∑ t, w((c (t + 1)) A² \ (K_{c t} A² ∪ {c (t - 3)}))`.
2. Bypass necessity: for positive multipliers `l > 0` and nonnegative conflict prices `π ≥ 0`
   at which both `K` and `L` minimize the charged row cost over `BoxQ 3 A` with single-arc-per-row
   additions `relSet L (c t) = insert (c (t + 1)) (relSet K (c t))`, if some cycle arc carries
   positive charge `0 < arcCharge π (c t₀) (c (t₀ + 1))`, then there exists `t : ZMod m` with a
   length-`≤ 2` `K`-bypass `c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t))`. -/
theorem conflict_cycle_bypass_necessity [DecidableEq V] {m : ℕ} [NeZero m]
    {A K L : V → V → Prop} (hr : ∀ i, A i i) (hKL : CrossCompatible 3 A K L)
    (c : ZMod m → V)
    (harc : ∀ t : ZMod m, L (c t) (c (t + 1)) ∧ ¬ K (c t) (c (t + 1)))
    (hconf : ∀ t : ZMod m, A (c (t + 2)) (c t) ∧ c (t + 1) ≠ c (t - 1))
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∑ t : ZMod m,
        (p_w 3 A w (relSet K (c t)) - p_w 3 A w (insert (c (t + 1)) (relSet K (c t)))) ≤
      (∑ t ∈ (univ : Finset (ZMod m)).filter
          (fun t => c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t))), w (c (t - 3))) -
      (∑ t : ZMod m,
        ∑ v ∈ relSet (OffDiag A) (c (t + 1)) \ (relImage A (relSet K (c t)) ∪ {c (t - 1)}), w v) -
      (∑ t : ZMod m,
        ∑ v ∈ relImage (RelPow A 2) {c (t + 1)} \
          (relImage (RelPow A 2) (relSet K (c t)) ∪ {c (t - 3)}), w v)) ∧
    (∀ (l : V → ℝ) (π : V × V × V → ℝ),
      (∀ i, 0 < l i) → (∀ tr, 0 ≤ π tr) →
      (∀ i X, BoxQ 3 A i X →
        l i * p_w 3 A w (relSet K i) + charge π i (relSet K i) ≤
          l i * p_w 3 A w X + charge π i X) →
      (∀ i X, BoxQ 3 A i X →
        l i * p_w 3 A w (relSet L i) + charge π i (relSet L i) ≤
          l i * p_w 3 A w X + charge π i X) →
      (∀ t : ZMod m, relSet L (c t) = insert (c (t + 1)) (relSet K (c t))) →
      (∃ t₀ : ZMod m, 0 < arcCharge π (c t₀) (c (t₀ + 1))) →
      ∃ t : ZMod m, c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t))) := by
  have hpoint (t : ZMod m) :
      p_w 3 A w (relSet K (c t)) - p_w 3 A w (insert (c (t + 1)) (relSet K (c t))) ≤
        (2 * w (c (t + 1)) - w (c (t - 1)) - w (c (t - 3))) +
        (if c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t)) then w (c (t - 3)) else 0) -
        (∑ v ∈ relSet (OffDiag A) (c (t + 1)) \ (relImage A (relSet K (c t)) ∪ {c (t - 1)}), w v) -
        (∑ v ∈ relImage (RelPow A 2) {c (t + 1)} \
          (relImage (RelPow A 2) (relSet K (c t)) ∪ {c (t - 3)}), w v) := by
    let x := c t
    let y := c (t + 1)
    let X := relSet K x
    have hy_notX : y ∉ X := fun h => (harc t).2 (mem_relSet.mp h)
    have hImg_ins (R : V → V → Prop) : relImage R (insert y X) = relImage R X ∪ relImage R {y} := by
      ext v
      simp only [image_mem_iff, mem_insert, mem_union, mem_singleton]
      constructor
      · rintro ⟨u, rfl | huX, huv⟩
        · exact Or.inr ⟨y, rfl, huv⟩
        · exact Or.inl ⟨u, huX, huv⟩
      · rintro (⟨u, huX, huv⟩ | ⟨u, rfl, huv⟩)
        · exact ⟨u, Or.inr huX, huv⟩
        · exact ⟨y, Or.inl rfl, huv⟩
    have hstep1 : p_w 3 A w X - p_w 3 A w (insert y X) =
        2 * w y - (∑ v ∈ relImage A {y} \ relImage A X, w v) -
          ∑ v ∈ relImage (RelPow A 2) {y} \ relImage (RelPow A 2) X, w v := by
      rw [potential_three, potential_three]
      unfold potential
      rw [hImg_ins A, hImg_ins (RelPow A 2), sum_insert hy_notX]
      have h1 : (∑ v ∈ relImage A X ∪ relImage A {y}, w v) =
          (∑ v ∈ relImage A X, w v) + ∑ v ∈ relImage A {y} \ relImage A X, w v := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_self_eq_union]
      have h2 : (∑ v ∈ relImage (RelPow A 2) X ∪ relImage (RelPow A 2) {y}, w v) =
          (∑ v ∈ relImage (RelPow A 2) X, w v) +
            ∑ v ∈ relImage (RelPow A 2) {y} \ relImage (RelPow A 2) X, w v := by
        rw [← sum_union disjoint_sdiff_self_right, union_sdiff_self_eq_union]
      linarith
    -- Term 1: `c (t - 1) ∈ relSet (OffDiag A) y \ relImage A X`.
    have hAy_prev : A y (c (t - 1)) := by
      have h1 := (hconf (t - 1)).1
      rwa [show t - 1 + 2 = t + 1 by ring] at h1
    have hprev_off : c (t - 1) ∈ relSet (OffDiag A) y :=
      mem_relSet.mpr ⟨hAy_prev, (hconf t).2⟩
    have hprev_notKX : c (t - 1) ∉ relImage A X := by
      have hzi := conflict_cycle_zero_interference (q := 3) hr hKL c harc t
      simpa [relImage_one] using hzi
    have hsub1 : relSet (OffDiag A) y \ relImage A X ⊆ relImage A {y} \ relImage A X := by
      intro v hv
      obtain ⟨hvO, hvNot⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨y, mem_singleton_self y, (mem_relSet.mp hvO).1⟩, hvNot⟩
    have hterm1 : w (c (t - 1)) +
        ∑ v ∈ relSet (OffDiag A) y \ (relImage A X ∪ {c (t - 1)}), w v ≤
        ∑ v ∈ relImage A {y} \ relImage A X, w v := by
      have hle := sum_le_sum_of_subset_of_nonneg hsub1 fun v _ _ => hw v
      have hmem : c (t - 1) ∈ relSet (OffDiag A) y \ relImage A X :=
        mem_sdiff.mpr ⟨hprev_off, hprev_notKX⟩
      have herase : (relSet (OffDiag A) y \ relImage A X).erase (c (t - 1)) =
          relSet (OffDiag A) y \ (relImage A X ∪ {c (t - 1)}) := by
        ext v; simp only [mem_erase, mem_sdiff, mem_union, mem_singleton]; tauto
      have hadd := sum_erase_add (relSet (OffDiag A) y \ relImage A X) w hmem
      rw [herase] at hadd
      linarith
    -- Term 2: `c (t - 3) ∈ relImage (RelPow A 2) {y}`.
    have hAprev_3 : A (c (t - 1)) (c (t - 3)) := by
      have h1 := (hconf (t - 3)).1
      rwa [show t - 3 + 2 = t - 1 by ring] at h1
    have h3_in_A2y : c (t - 3) ∈ relImage (RelPow A 2) {y} :=
      image_mem_iff.mpr
        ⟨y, mem_singleton_self y, ⟨c (t - 1), (relPow_one _ _).mpr hAy_prev, hAprev_3⟩⟩
    have hterm2 : ∑ v ∈ relImage (RelPow A 2) {y} \ relImage (RelPow A 2) X, w v =
        w (c (t - 3)) -
        (if c (t - 3) ∈ relImage (RelPow A 2) X then w (c (t - 3)) else 0) +
        ∑ v ∈ relImage (RelPow A 2) {y} \ (relImage (RelPow A 2) X ∪ {c (t - 3)}), w v := by
      by_cases h3in : c (t - 3) ∈ relImage (RelPow A 2) X
      · simp only [h3in, ↓reduceIte, sub_self, zero_add]
        congr 1
        ext v
        simp only [mem_sdiff, mem_union, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.elim h2 (fun he => h2 (he ▸ h3in))⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h)⟩
      · simp only [h3in, ↓reduceIte, sub_zero]
        have hmem : c (t - 3) ∈ relImage (RelPow A 2) {y} \ relImage (RelPow A 2) X :=
          mem_sdiff.mpr ⟨h3_in_A2y, h3in⟩
        have herase : (relImage (RelPow A 2) {y} \ relImage (RelPow A 2) X).erase (c (t - 3)) =
            relImage (RelPow A 2) {y} \ (relImage (RelPow A 2) X ∪ {c (t - 3)}) := by
          ext v; simp only [mem_erase, mem_sdiff, mem_union, mem_singleton]; tauto
        have hadd := sum_erase_add (relImage (RelPow A 2) {y} \ relImage (RelPow A 2) X) w hmem
        rw [herase] at hadd
        linarith
    linarith
  have hsum_bound :
      ∑ t : ZMod m,
        (p_w 3 A w (relSet K (c t)) - p_w 3 A w (insert (c (t + 1)) (relSet K (c t)))) ≤
      (∑ t ∈ (univ : Finset (ZMod m)).filter
          (fun t => c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t))), w (c (t - 3))) -
      (∑ t : ZMod m,
        ∑ v ∈ relSet (OffDiag A) (c (t + 1)) \ (relImage A (relSet K (c t)) ∪ {c (t - 1)}), w v) -
      (∑ t : ZMod m,
        ∑ v ∈ relImage (RelPow A 2) {c (t + 1)} \
          (relImage (RelPow A 2) (relSet K (c t)) ∪ {c (t - 3)}), w v) := by
    have hsum := sum_le_sum (s := (univ : Finset (ZMod m))) fun t _ => hpoint t
    conv_rhs at hsum => rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib]
    have hshift (a : ZMod m) : ∑ t : ZMod m, w (c (t + a)) = ∑ t : ZMod m, w (c t) :=
      Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
    have hcancel : ∑ t : ZMod m, (2 * w (c (t + 1)) - w (c (t - 1)) - w (c (t - 3))) = 0 := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, hshift 1]
      have h1 : ∑ t : ZMod m, w (c (t - 1)) = ∑ t : ZMod m, w (c t) := by
        simpa [sub_eq_add_neg] using hshift (-1)
      have h3 : ∑ t : ZMod m, w (c (t - 3)) = ∑ t : ZMod m, w (c t) := by
        simpa [sub_eq_add_neg] using hshift (-3)
      rw [h1, h3]
      ring
    rw [hcancel, zero_add, ← sum_filter] at hsum
    exact hsum
  refine ⟨hsum_bound, fun l π hl hπ hK_min hL_min hsingle ⟨t₀, ht₀_pos⟩ => ?_⟩
  have hK_box (i : V) : BoxQ 3 A i (relSet K i) :=
    ⟨relSet_mono hKL.containsK i, relSet_mono hKL.upperK i⟩
  have hL_box (i : V) : BoxQ 3 A i (relSet L i) :=
    ⟨relSet_mono hKL.containsL i, relSet_mono hKL.upperL i⟩
  have hrow_diff (t : ZMod m) :
      p_w 3 A w (relSet K (c t)) - p_w 3 A w (insert (c (t + 1)) (relSet K (c t))) =
        arcCharge π (c t) (c (t + 1)) / l (c t) := by
    have heq : l (c t) * p_w 3 A w (relSet K (c t)) + charge π (c t) (relSet K (c t)) =
        l (c t) * p_w 3 A w (relSet L (c t)) + charge π (c t) (relSet L (c t)) :=
      le_antisymm (hK_min (c t) (relSet L (c t)) (hL_box (c t)))
        (hL_min (c t) (relSet K (c t)) (hK_box (c t)))
    rw [hsingle t] at heq
    have hchg := charge_insert_eq π (c t) (c (t + 1)) (relSet K (c t))
      (fun h => (harc t).2 (mem_relSet.mp h))
    have hli : l (c t) ≠ 0 := (hl (c t)).ne'
    have hmul : l (c t) *
        (p_w 3 A w (relSet K (c t)) - p_w 3 A w (insert (c (t + 1)) (relSet K (c t)))) =
        arcCharge π (c t) (c (t + 1)) := by linarith
    exact eq_div_of_mul_eq hli (by linarith)
  have hLHS_pos : 0 < ∑ t : ZMod m,
      (p_w 3 A w (relSet K (c t)) - p_w 3 A w (insert (c (t + 1)) (relSet K (c t)))) := by
    simp_rw [hrow_diff]
    have hnn (t : ZMod m) : 0 ≤ arcCharge π (c t) (c (t + 1)) / l (c t) :=
      div_nonneg (add_nonneg (sum_nonneg fun _ _ => hπ _) (sum_nonneg fun _ _ => hπ _))
        (hl (c t)).le
    exact sum_pos' (fun t _ => hnn t) ⟨t₀, mem_univ t₀, div_pos ht₀_pos (hl (c t₀))⟩
  have hpen1_nn : 0 ≤ ∑ t : ZMod m,
      ∑ v ∈ relSet (OffDiag A) (c (t + 1)) \ (relImage A (relSet K (c t)) ∪ {c (t - 1)}), w v :=
    sum_nonneg fun _ _ => sum_nonneg fun v _ => hw v
  have hpen2_nn : 0 ≤ ∑ t : ZMod m,
      ∑ v ∈ relImage (RelPow A 2) {c (t + 1)} \
        (relImage (RelPow A 2) (relSet K (c t)) ∪ {c (t - 3)}), w v :=
    sum_nonneg fun _ _ => sum_nonneg fun v _ => hw v
  have hfilt_pos : 0 < ∑ t ∈ (univ : Finset (ZMod m)).filter
      (fun t => c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t))), w (c (t - 3)) := by
    linarith
  by_contra hno
  push Not at hno
  have hempty : ((univ : Finset (ZMod m)).filter
      (fun t => c (t - 3) ∈ relImage (RelPow A 2) (relSet K (c t)))) = ∅ := by
    ext t; simp [hno t]
  rw [hempty, sum_empty] at hfilt_pos
  linarith

end ConflictCycles

section KleeneGalois

variable {V : Type}

/-- Ascending Kleene–Galois extension iterate: `K^{(0)} = A`,
`K^{(t + 1)} = R_A(K^{(t)}) · A`. -/
def kleeneK (A : V → V → Prop) : ℕ → (V → V → Prop)
  | 0 => A
  | t + 1 => CompRel (residual A (kleeneK A t)) A

/-- Kleene–Galois residual preorder iterate `T^{(t)} = R_A(K^{(t)})`. -/
def kleeneT (A : V → V → Prop) (t : ℕ) : V → V → Prop :=
  residual A (kleeneK A t)

/-- Dual descending Kleene–Galois iterate starting from `U = (A^{q - 1})⊥`:
`L^{(0)} = perp (RelPow A (q - 1))`, `L^{(t + 1)} = R_A(L^{(t)}) · A`. -/
def kleeneL (q : ℕ) (A : V → V → Prop) : ℕ → (V → V → Prop)
  | 0 => perp (RelPow A (q - 1))
  | t + 1 => CompRel (residual A (kleeneL q A t)) A

/-- Stabilized Kleene–Galois extension `K_⋆(A) = K^{(|V|²)}`. -/
def kleeneKStar [Fintype V] (A : V → V → Prop) : V → V → Prop :=
  kleeneK A (Fintype.card V * Fintype.card V)

/-- Stabilized Kleene–Galois canonical preorder `T_⋆(A) = T^{(|V|²)} = R_A(K_⋆(A))`. -/
def kleeneTStar [Fintype V] (A : V → V → Prop) : V → V → Prop :=
  kleeneT A (Fintype.card V * Fintype.card V)

/-- Stabilized dual Kleene–Galois extension `L^⋆(A) = L^{(|V|²)}`. -/
def kleeneLStar [Fintype V] (q : ℕ) (A : V → V → Prop) : V → V → Prop :=
  kleeneL q A (Fintype.card V * Fintype.card V)

/-- Canonical combinatorial row set `S_i = (T_⋆(A))_i` of vertex `i`. -/
def kleeneRow [Fintype V] (A : V → V → Prop) (i : V) : Finset V :=
  relSet (kleeneTStar A) i

private lemma residual_mono {A X Y : V → V → Prop} (h : ∀ i j, X i j → Y i j) :
    ∀ i j, residual A X i j → residual A Y i j :=
  fun _ _ hrx u hux => h u _ (hrx u hux)

private lemma resStep_mono {A X Y : V → V → Prop} (h : ∀ i j, X i j → Y i j) :
    ∀ i j, CompRel (residual A X) A i j → CompRel (residual A Y) A i j :=
  fun _ _ ⟨w, hw, hwy⟩ => ⟨w, residual_mono h _ _ hw, hwy⟩

private lemma kleeneK_contains_A {A : V → V → Prop} (t : ℕ) :
    ∀ i j, A i j → kleeneK A t i j := by
  induction t with
  | zero => exact fun _ _ h => h
  | succ t ih => exact fun i j hij => ⟨i, fun u hui => ih u i hui, hij⟩

/-- **Carbon #5 Theorem I.1(1) (Stepwise Kleene–Galois Preorder — No Girth Needed):**
For every reflexive relation `A` and every `t : ℕ`:
1. `I ≤ kleeneT A t` (reflexive);
2. `CompRel (kleeneT A t) (kleeneT A t) ≤ kleeneT A t` (transitive);
3. `CompRel (kleeneT A t) (kleeneK A (t + 1)) = kleeneK A (t + 1)`. -/
theorem kleeneGalois_step_preorder {A : V → V → Prop} (t : ℕ) :
    (∀ i, kleeneT A t i i) ∧
    (∀ x y z, kleeneT A t x y → kleeneT A t y z → kleeneT A t x z) ∧
    CompRel (kleeneT A t) (kleeneK A (t + 1)) = kleeneK A (t + 1) := by
  have hrefl : ∀ s i, kleeneT A s i i := fun s i u hui => kleeneK_contains_A s u i hui
  have htrans : ∀ s x y z, kleeneT A s x y → kleeneT A s y z → kleeneT A s x z := by
    intro s
    induction s with
    | zero =>
      intro x y z hxy hyz u hux
      exact hyz u (hxy u hux)
    | succ s ih =>
      intro x y z hxy hyz u hux
      obtain ⟨w, huw, hwy⟩ := hxy u hux
      obtain ⟨v, hwv, hvz⟩ := hyz w hwy
      exact ⟨v, ih u w v huw hwv, hvz⟩
  refine ⟨hrefl t, htrans t, ?_⟩
  ext a c
  constructor
  · rintro ⟨b, hab, ⟨w, hbw, hwc⟩⟩
    exact ⟨w, htrans t a b w hab hbw, hwc⟩
  · intro hac
    exact ⟨a, hrefl t a, hac⟩

private def relCard [Fintype V] (R : V → V → Prop) : ℕ :=
  ∑ i : V, (relSet R i).card

private lemma relCard_le_sq [Fintype V] (R : V → V → Prop) :
    relCard R ≤ Fintype.card V * Fintype.card V := by
  classical
  calc
    relCard R = ∑ i : V, (relSet R i).card := rfl
    _ ≤ ∑ _i : V, Fintype.card V := sum_le_sum fun i _ => card_le_univ _
    _ = Fintype.card V * Fintype.card V := by simp

private lemma relCard_lt_of_sub_ne [Fintype V] {R₁ R₂ : V → V → Prop}
    (hsub : ∀ i j, R₁ i j → R₂ i j) (hne : R₁ ≠ R₂) :
    relCard R₁ < relCard R₂ := by
  classical
  have hex : ∃ i j, R₂ i j ∧ ¬ R₁ i j := by
    by_contra hno
    push Not at hno
    apply hne
    ext i j
    exact ⟨hsub i j, hno i j⟩
  obtain ⟨i₀, j₀, h2, h1⟩ := hex
  refine sum_lt_sum (fun i _ => card_le_card (relSet_mono hsub i)) ⟨i₀, mem_univ i₀, ?_⟩
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨relSet_mono hsub i₀, fun heq => h1 (mem_relSet.mp (heq ▸ mem_relSet.mpr h2))⟩)

private lemma mono_chain_stabilizes_asc [Fintype V] {F : (V → V → Prop) → (V → V → Prop)}
    (R : ℕ → (V → V → Prop))
    (hstep : ∀ t, R (t + 1) = F (R t))
    (hasc : ∀ t i j, R t i j → R (t + 1) i j) :
    R (Fintype.card V * Fintype.card V + 1) = R (Fintype.card V * Fintype.card V) := by
  have hfix : ∀ t, R (t + 1) = R t → ∀ k, R (t + k) = R t := by
    intro t ht k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hstep, ih, ← hstep, ht]
  by_contra hne
  have hne_all : ∀ s ≤ Fintype.card V * Fintype.card V, R s ≠ R (s + 1) := by
    intro s hs heq
    have h1 := hfix s heq.symm (Fintype.card V * Fintype.card V - s)
    have h2 := hfix s heq.symm (Fintype.card V * Fintype.card V + 1 - s)
    rw [Nat.add_sub_of_le hs] at h1
    rw [Nat.add_sub_of_le (by omega)] at h2
    exact hne (h2.trans h1.symm)
  have hgrow : ∀ t ≤ Fintype.card V * Fintype.card V + 1, t ≤ relCard (R t) := by
    intro t ht
    induction t with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      have hlt := relCard_lt_of_sub_ne (hasc s) (hne_all s (by omega))
      have hs := ih (by omega)
      omega
  have hbad := hgrow (Fintype.card V * Fintype.card V + 1) le_rfl
  have hle := relCard_le_sq (R (Fintype.card V * Fintype.card V + 1))
  omega

private lemma mono_chain_stabilizes_desc [Fintype V] {F : (V → V → Prop) → (V → V → Prop)}
    (R : ℕ → (V → V → Prop))
    (hstep : ∀ t, R (t + 1) = F (R t))
    (hdesc : ∀ t i j, R (t + 1) i j → R t i j) :
    R (Fintype.card V * Fintype.card V + 1) = R (Fintype.card V * Fintype.card V) := by
  have hfix : ∀ t, R (t + 1) = R t → ∀ k, R (t + k) = R t := by
    intro t ht k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hstep, ih, ← hstep, ht]
  by_contra hne
  have hne_all : ∀ s ≤ Fintype.card V * Fintype.card V, R (s + 1) ≠ R s := by
    intro s hs heq
    have h1 := hfix s heq (Fintype.card V * Fintype.card V - s)
    have h2 := hfix s heq (Fintype.card V * Fintype.card V + 1 - s)
    rw [Nat.add_sub_of_le hs] at h1
    rw [Nat.add_sub_of_le (by omega)] at h2
    exact hne (h2.trans h1.symm)
  have hdrop : ∀ t ≤ Fintype.card V * Fintype.card V + 1,
      relCard (R t) + t ≤ relCard (R 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ s ih =>
      have hlt := relCard_lt_of_sub_ne (hdesc s) (hne_all s (by omega))
      have hs := ih (by omega)
      omega
  have hbad := hdrop (Fintype.card V * Fintype.card V + 1) le_rfl
  have hle := relCard_le_sq (R 0)
  omega

/-- **Carbon #5 Theorem I.1(2) (Kleene–Galois Canonical Preorder & Least Fixed Point):**
For `3 ≤ q` and any reflexive `NoShortReturn q A` relation `A`:
1. `(A, (A^{q-1})⊥)` is the `⊑`-minimum of `CrossCompatible q A`;
2. `kleeneKStar A` and `kleeneLStar q A` are fixed points of `X ↦ R_A(X) · A`;
3. `kleeneKStar A ≤ kleeneLStar q A`, `CrossCompatible q A (kleeneKStar A) (kleeneLStar q A)`,
   and `CrossCompatible q A (kleeneKStar A) (kleeneKStar A)`;
4. `kleeneTStar A ≤ perp (RelPow A q)` and `Rooted A i (kleeneRow A i)` for every `i : V`;
5. `(kleeneKStar A, kleeneLStar q A)` is the `⊑`-least fixed point of `X ↦ R_A(X) · A`
   in `CrossCompatible q A`. -/
theorem kleeneGalois_lfp [Fintype V] {q : ℕ} (hq : 3 ≤ q) {A : V → V → Prop}
    (hr : ∀ i, A i i) (hcq : NoShortReturn q A) :
    let U := perp (RelPow A (q - 1))
    CrossCompatible q A A U ∧
    (∀ K L, CrossCompatible q A K L →
      (∀ i j, A i j → K i j) ∧ (∀ i j, L i j → U i j)) ∧
    CompRel (kleeneTStar A) A = kleeneKStar A ∧
    CompRel (residual A (kleeneLStar q A)) A = kleeneLStar q A ∧
    (∀ i j, kleeneKStar A i j → kleeneLStar q A i j) ∧
    CrossCompatible q A (kleeneKStar A) (kleeneLStar q A) ∧
    CrossCompatible q A (kleeneKStar A) (kleeneKStar A) ∧
    (∀ i j, kleeneTStar A i j → perp (RelPow A q) i j) ∧
    (∀ i, Rooted A i (kleeneRow A i)) ∧
    (∀ K L, CrossCompatible q A K L →
      CompRel (residual A K) A = K → CompRel (residual A L) A = L →
      (∀ i j, kleeneKStar A i j → K i j) ∧ (∀ i j, L i j → kleeneLStar q A i j)) := by
  intro U
  have hAU : ∀ i j, A i j → U i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · exact Or.inr fun hji => he (hcq i j hij hji)
  have hbot_cc : CrossCompatible q A A U := by
    refine ⟨fun _ _ h => h, hAU, hAU, fun _ _ h => h, ?_, ?_⟩
    · intro i j k hij hjk hki
      have hkj : RelPow A (q - 1) k j := by
        have h1 : RelPow A ((q - 2) + 1) k j := ⟨i, hki, hij⟩
        rwa [show q - 2 + 1 = q - 1 by omega] at h1
      have hjk_eq : j = k := hjk.resolve_right (fun hno => hno hkj)
      subst hjk_eq
      have hji : RelPow A (q - 1) j i := relPow_mono hr (by omega) hki
      exact ⟨hcq i j hij hji, rfl⟩
    · intro i j k hij hjk hki
      have hji : RelPow A (q - 1) j i := by
        have h1 : RelPow A ((q - 2) + 1) j i := (relPow_comp_left (q - 2) j i).mp ⟨k, hjk, hki⟩
        rwa [show q - 2 + 1 = q - 1 by omega] at h1
      have hij_eq : i = j := hij.resolve_right (fun hno => hno hji)
      subst hij_eq
      have hki' : RelPow A (q - 1) k i := relPow_mono hr (by omega) hki
      exact ⟨rfl, hcq i k hjk hki'⟩
  have hbot_min : ∀ K L, CrossCompatible q A K L →
      (∀ i j, A i j → K i j) ∧ (∀ i j, L i j → U i j) :=
    fun _ _ hKL => ⟨hKL.containsK, hKL.upperL⟩
  have hcc_t : ∀ t, CrossCompatible q A (kleeneK A t) (kleeneL q A t) := by
    intro t
    induction t with
    | zero => exact hbot_cc
    | succ t ih => exact crossCompatible_residual_selfMap hq hr ih
  have hasc : ∀ t i j, kleeneK A t i j → kleeneK A (t + 1) i j := by
    intro t
    induction t with
    | zero => exact kleeneK_contains_A 1
    | succ t ih => exact resStep_mono ih
  have hdesc : ∀ t i j, kleeneL q A (t + 1) i j → kleeneL q A t i j := by
    intro t
    induction t with
    | zero => exact (hcc_t 1).upperL
    | succ t ih => exact resStep_mono ih
  have hKfix : CompRel (kleeneTStar A) A = kleeneKStar A :=
    mono_chain_stabilizes_asc (F := fun X => CompRel (residual A X) A)
      (kleeneK A) (fun _ => rfl) hasc
  have hLfix : CompRel (residual A (kleeneLStar q A)) A = kleeneLStar q A :=
    mono_chain_stabilizes_desc (F := fun X => CompRel (residual A X) A)
      (kleeneL q A) (fun _ => rfl) hdesc
  have hKL_le_t : ∀ t i j, kleeneK A t i j → kleeneL q A t i j := by
    intro t
    induction t with
    | zero => exact hAU
    | succ t ih => exact resStep_mono ih
  have hKL_le : ∀ i j, kleeneKStar A i j → kleeneLStar q A i j :=
    hKL_le_t (Fintype.card V * Fintype.card V)
  have hKL_cc : CrossCompatible q A (kleeneKStar A) (kleeneLStar q A) :=
    hcc_t (Fintype.card V * Fintype.card V)
  have hKK_cc : CrossCompatible q A (kleeneKStar A) (kleeneKStar A) :=
    ⟨hKL_cc.containsK, hKL_cc.containsK, hKL_cc.upperK, hKL_cc.upperK,
      fun i j k hij hjk hki => hKL_cc.freeKL i j k hij (hKL_le j k hjk) hki,
      fun i j k hij hjk hki => hKL_cc.freeKL i j k hij (hKL_le j k hjk) hki⟩
  have hT_perp : ∀ i j, kleeneTStar A i j → perp (RelPow A q) i j := by
    intro i j hij
    by_cases he : i = j
    · exact Or.inl he
    · refine Or.inr fun hji => he ?_
      have hq1 : q = (q - 1) + 1 := by omega
      rw [hq1] at hji
      obtain ⟨k, hjk, hki⟩ := (relPow_comp_left (q - 1) j i).mpr hji
      have hik : kleeneKStar A i k := hKfix ▸ ⟨j, hij, hjk⟩
      have hik_eq : i = k := (hKK_cc.upperK i k hik).resolve_right (fun hno => hno hki)
      subst hik_eq
      have hKij : kleeneKStar A i j := hij i (hr i)
      have hji1 : RelPow A (q - 1) j i :=
        relPow_mono hr (show 1 ≤ q - 1 by omega) ((relPow_one j i).mpr hjk)
      exact (hKK_cc.upperK i j hKij).resolve_right (fun hno => hno hji1)
  have hroot : ∀ i, Rooted A i (kleeneRow A i) := by
    intro i
    refine ⟨mem_relSet.mpr ((kleeneGalois_step_preorder (A := A) _).1 i), fun j hj hji => ?_⟩
    have hij : kleeneTStar A i j := mem_relSet.mp hj
    have hjiq : RelPow A q j i :=
      relPow_mono hr (show 1 ≤ q by omega) ((relPow_one j i).mpr hji)
    exact ((hT_perp i j hij).resolve_right (fun hno => hno hjiq)).symm
  have hlfp : ∀ K L, CrossCompatible q A K L →
      CompRel (residual A K) A = K → CompRel (residual A L) A = L →
      (∀ i j, kleeneKStar A i j → K i j) ∧ (∀ i j, L i j → kleeneLStar q A i j) := by
    intro K L hKL hKf hLf
    have hind : ∀ t, (∀ i j, kleeneK A t i j → K i j) ∧ (∀ i j, L i j → kleeneL q A t i j) := by
      intro t
      induction t with
      | zero => exact hbot_min K L hKL
      | succ t ih =>
        refine ⟨fun i j h => hKf ▸ resStep_mono ih.1 i j h,
          fun i j h => resStep_mono ih.2 i j (hLf.symm ▸ h)⟩
    exact hind (Fintype.card V * Fintype.card V)
  exact ⟨hbot_cc, hbot_min, hKfix, hLfix, hKL_le, hKL_cc, hKK_cc, hT_perp, hroot, hlfp⟩

/-- **Carbon #5 Lemma I.2 (Universal Preorder-Shift Law & Strict Shell Advancement):**
For `3 ≤ q` and reflexive `NoShortReturn q A`:
1. Every arc `A u v` shifts rows inside one `A`-step: `kleeneRow A v ⊆ relImage A (kleeneRow A u)`.
2. Inductively, `RelPow A d u v → kleeneRow A v ⊆ relImage (RelPow A d) (kleeneRow A u)`.
3. Every non-`T_⋆` arc `A u v ∧ ¬ kleeneTStar A u v` yields strict 1-step shell entry
   `v ∈ exits A (kleeneRow A u)`. -/
theorem kleeneGalois_arc_shift [Fintype V] [DecidableEq V] {q : ℕ} (hq : 3 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hcq : NoShortReturn q A) :
    (∀ u v, A u v → kleeneRow A v ⊆ relImage A (kleeneRow A u)) ∧
    (∀ d u v, RelPow A d u v → kleeneRow A v ⊆ relImage (RelPow A d) (kleeneRow A u)) ∧
    (∀ u v, A u v ∧ ¬ kleeneTStar A u v → v ∈ exits A (kleeneRow A u)) := by
  have hKfix : CompRel (kleeneTStar A) A = kleeneKStar A :=
    (kleeneGalois_lfp hq hr hcq).2.2.1
  have h1 : ∀ u v, A u v → kleeneRow A v ⊆ relImage A (kleeneRow A u) := by
    intro u v huv y hy
    have hvy : kleeneTStar A v y := mem_relSet.mp hy
    have huy : kleeneKStar A u y := hvy u huv
    rw [← hKfix] at huy
    obtain ⟨x, hux, hxy⟩ := huy
    exact image_mem_iff.mpr ⟨x, mem_relSet.mpr hux, hxy⟩
  have hd : ∀ d u v, RelPow A d u v → kleeneRow A v ⊆ relImage (RelPow A d) (kleeneRow A u) := by
    intro d
    induction d with
    | zero =>
      intro u v huv
      change u = v at huv
      subst huv
      rw [relImage_zero]
    | succ d ih =>
      intro u v ⟨x, hux, hxv⟩
      rw [relImage_succ]
      exact (h1 x v hxv).trans (relImage_subset_mono (ih u x hux))
  refine ⟨h1, hd, fun u v ⟨huv, hnot⟩ => ?_⟩
  have hv_self : v ∈ kleeneRow A v := mem_relSet.mpr ((kleeneGalois_step_preorder (A := A) _).1 v)
  exact mem_sdiff.mpr ⟨h1 u v huv hv_self, fun hv => hnot (mem_relSet.mp hv)⟩

/-- **Carbon #5 Eq. (I.1):** Global potential difference between `T_⋆(A)` and `K_⋆(A) = T_⋆(A) · A`
equals the weighted sum of row deficits `∑ i, l i * deficit q A w (kleeneRow A i)`. -/
theorem kleene_phi_diff_eq_sum_deficits [Fintype V] {q : ℕ} (hq : 3 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hcq : NoShortReturn q A) (l w : V → ℝ) :
    phiQ q A l w (kleeneTStar A) - phiQ q A l w (kleeneKStar A) =
      ∑ i : V, l i * deficit q A w (kleeneRow A i) := by
  have hKfix : CompRel (kleeneTStar A) A = kleeneKStar A :=
    (kleeneGalois_lfp hq hr hcq).2.2.1
  unfold phiQ
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← hKfix, relSet_comp_eq, ← mul_sub, potential_difference]
  rfl

/-- Dual stabilized Kleene–Galois residual `T^⋆(A) = R_A(L^⋆(A))` (weight-independent). -/
def dualKleeneTStar [Fintype V] (q : ℕ) (A : V → V → Prop) : V → V → Prop :=
  residual A (kleeneLStar q A)

/-- Dual stabilized Kleene–Galois row set `S^⋆_i = (T^⋆(A))_i`. -/
def dualKleeneRow [Fintype V] (q : ℕ) (A : V → V → Prop) (i : V) : Finset V :=
  relSet (dualKleeneTStar q A) i

/-- Every row of the dual Kleene–Galois residual `T^⋆(A) = R_A(L^⋆(A))` is unconditionally
rooted at `i` and contained in `(A^q)⊥_i` for every reflexive `NoShortReturn q A` (`q ≥ 3`). -/
theorem dualKleene_rooted [Fintype V] {q : ℕ} (hq : 3 ≤ q) {A : V → V → Prop}
    (hr : ∀ i, A i i) (hc : NoShortReturn q A) (i : V) :
    Rooted A i (dualKleeneRow q A i) ∧
      ∀ j ∈ dualKleeneRow q A i, perp (RelPow A q) i j := by
  have hL := (kleeneGalois_lfp hq hr hc).2.2.2.2.2.1
  have hsymm : CrossCompatible q A (kleeneLStar q A) (kleeneKStar A) :=
    ⟨hL.containsL, hL.containsK, hL.upperL, hL.upperK, hL.freeLK, hL.freeKL⟩
  refine ⟨⟨mem_relSet.mpr (fun u hua => hsymm.containsK u i hua), fun j hj hji => ?_⟩,
    fun j hj => ?_⟩
  · have hij : kleeneLStar q A i j := mem_relSet.mp hj i (hr i)
    have hret : RelPow A (q - 1) j i :=
      relPow_mono hr (show 1 ≤ q - 1 by omega) ((relPow_one j i).mpr hji)
    exact (hsymm.upperK i j hij).resolve_right (fun hno => hno hret) |>.symm
  · by_cases hij : i = j
    · exact Or.inl hij
    · right
      intro hret
      have hq1 : q = (q - 1) + 1 := by omega
      rw [hq1] at hret
      obtain ⟨t, hjt, hti⟩ := hret
      have htk : kleeneLStar q A t j := mem_relSet.mp hj t hti
      have htj : t = j := (hsymm.upperK t j htk).resolve_right (fun hno => hno hjt)
      subst htj
      have hji' : RelPow A (q - 1) t i :=
        relPow_mono hr (show 1 ≤ q - 1 by omega) ((relPow_one t i).mpr hti)
      have hit : kleeneLStar q A i t := mem_relSet.mp hj i (hr i)
      exact hij ((hsymm.upperK i t hit).resolve_right (fun hno => hno hji'))

end KleeneGalois


section BilateralTransshipment

variable {V : Type} [Fintype V]

/-- Binary bilateral payoff `w(A°(u)) + w(B°(u)) - w((AB ∪ BA)°(u))` at vertex `u`. -/
def binaryBilateralPayoff [DecidableEq V] (A B : V → V → Prop) (w : V → ℝ) (u : V) : ℝ :=
  (∑ j ∈ relSet (OffDiag A) u, w j) + (∑ j ∈ relSet (OffDiag B) u, w j) -
    ∑ j ∈ relSet (OffDiag (CRel A B)) u, w j

/-- Strictly one-way arcs `D_1 = A \ A^T`. -/
def D1Rel (A : V → V → Prop) (u v : V) : Prop :=
  A u v ∧ ¬ A v u

/-- Symmetric digons `D_2 = (A ∩ A^T) \ Δ`. -/
def D2Rel (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ A u v ∧ A v u

/-- Lower-forced set `Δ ∪ D_1` for `A_asym`-dominated bilateral polarization. -/
def AsymDomF1 (A : V → V → Prop) (u v : V) : Prop :=
  u = v ∨ D1Rel A u v

/-- Upper-forbidden set `D_1^T` for `A_asym`-dominated bilateral polarization. -/
def AsymDomF0 (A : V → V → Prop) (u v : V) : Prop :=
  D1Rel A v u

/-- Box constraints `0 ≤ z ≤ 1`, `z = 1` on `F1`, `z = 0` on `F0`. -/
def InBilateralBox (F1 F0 : V → V → Prop) (z : V → V → ℝ) : Prop :=
  (∀ u j, 0 ≤ z u j ∧ z u j ≤ 1) ∧
  (∀ u j, F1 u j → z u j = 1) ∧
  (∀ u j, F0 u j → z u j = 0)

open Classical in
/-- Row `u` of `M_compat(A) = A* \ Δ`: vertices `j ≠ u` with `¬ A j u`. -/
def compatOut [DecidableEq V] (A : V → V → Prop) (u : V) : Finset V :=
  univ.filter fun j => u ≠ j ∧ ¬ A j u

open Classical in
/-- Row `u` of `N_miss(A)`: vertices `k ≠ u` with `¬ A u k`. -/
def missOut [DecidableEq V] (A : V → V → Prop) (u : V) : Finset V :=
  univ.filter fun k => u ≠ k ∧ ¬ A u k

open Classical in
/-- Trigger set `Γ_{u, k}` of Carbon #3 Eq. (2.2): Type-1 `A B` triggers `(v, k) ∈ M_compat(A)`
with `A u v`, and Type-2 `B A` triggers `(u, j) ∈ M_compat(A)` with `A j k`. -/
def bilateralTriggers [DecidableEq V] (A : V → V → Prop) (u k : V) : Finset (V × V) :=
  univ.filter fun e =>
    (e.1 ≠ e.2 ∧ ¬ A e.2 e.1) ∧ ((e.2 = k ∧ A u e.1) ∨ (e.1 = u ∧ A e.2 k))

open Classical in
/-- Maximum trigger weight `max_{e ∈ Γ_{u, k}} z_e` (floored at `0` for empty trigger sets). -/
def trigMax [DecidableEq V] (A : V → V → Prop) (z : V → V → ℝ) (u k : V) : ℝ :=
  (insert (0 : ℝ) ((bilateralTriggers A u k).image fun e => z e.1 e.2)).max' (insert_nonempty _ _)

open Classical in
/-- Fractional bilateral transshipment vertex payoff (Carbon #3 Eq. (2.1)). -/
def bilateralPayoff [DecidableEq V] (A : V → V → Prop) (w : V → ℝ) (z : V → V → ℝ) (u : V) : ℝ :=
  (∑ j ∈ compatOut A u, w j * z u j) - ∑ k ∈ missOut A u, w k * trigMax A z u k

private lemma mem_compatOut [DecidableEq V] {A : V → V → Prop} {u j : V} :
    j ∈ compatOut A u ↔ u ≠ j ∧ ¬ A j u := by
  classical
  simp [compatOut]

private lemma mem_missOut [DecidableEq V] {A : V → V → Prop} {u k : V} :
    k ∈ missOut A u ↔ u ≠ k ∧ ¬ A u k := by
  classical
  simp [missOut]

private lemma mem_bilateralTriggers [DecidableEq V] {A : V → V → Prop} {u k : V} {e : V × V} :
    e ∈ bilateralTriggers A u k ↔
      (e.1 ≠ e.2 ∧ ¬ A e.2 e.1) ∧ ((e.2 = k ∧ A u e.1) ∨ (e.1 = u ∧ A e.2 k)) := by
  classical
  simp [bilateralTriggers]

private lemma zero_le_trigMax [DecidableEq V] (A : V → V → Prop) (z : V → V → ℝ) (u k : V) :
    0 ≤ trigMax A z u k :=
  le_max' _ _ (mem_insert_self 0 _)

private lemma le_trigMax [DecidableEq V] {A : V → V → Prop} {z : V → V → ℝ} {u k : V}
    {e : V × V} (he : e ∈ bilateralTriggers A u k) :
    z e.1 e.2 ≤ trigMax A z u k := by
  unfold trigMax
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun p : V × V => z p.1 p.2) he))

private lemma trigMax_le_iff [DecidableEq V] {A : V → V → Prop} {z : V → V → ℝ} {u k : V} {c : ℝ} :
    trigMax A z u k ≤ c ↔ 0 ≤ c ∧ ∀ e ∈ bilateralTriggers A u k, z e.1 e.2 ≤ c := by
  unfold trigMax
  rw [max'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (mem_insert_self _ _), fun e he =>
      h _ (mem_insert_of_mem (mem_image.mpr ⟨e, he, rfl⟩))⟩
  · rintro ⟨hc0, he⟩ x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact hc0
    · obtain ⟨e, he_mem, rfl⟩ := mem_image.mp hx'
      exact he e he_mem

private lemma trigMax_mem_or_zero [DecidableEq V] (A : V → V → Prop) (z : V → V → ℝ) (u k : V) :
    trigMax A z u k = 0 ∨ ∃ e ∈ bilateralTriggers A u k, trigMax A z u k = z e.1 e.2 := by
  have hmem := max'_mem (insert (0 : ℝ) ((bilateralTriggers A u k).image fun e => z e.1 e.2))
    (insert_nonempty _ _)
  rcases mem_insert.mp hmem with h0 | h1
  · exact Or.inl h0
  · obtain ⟨e, he, hze⟩ := mem_image.mp h1
    exact Or.inr ⟨e, he, hze.symm⟩

private lemma bilateralPayoff_congr_compat [DecidableEq V] {A : V → V → Prop} {w : V → ℝ}
    {z1 z2 : V → V → ℝ}
    (hagree : ∀ x y, x ≠ y → ¬ A y x → z1 x y = z2 x y) (u : V) :
    bilateralPayoff A w z1 u = bilateralPayoff A w z2 u := by
  unfold bilateralPayoff
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    obtain ⟨hne, hno⟩ := mem_compatOut.mp hj
    rw [hagree u j hne hno]
  · refine sum_congr rfl fun k _ => ?_
    congr 1
    unfold trigMax
    have himg : (bilateralTriggers A u k).image (fun e => z1 e.1 e.2) =
        (bilateralTriggers A u k).image (fun e => z2 e.1 e.2) := by
      refine image_congr fun e he => ?_
      obtain ⟨⟨hne, hno⟩, _⟩ := mem_bilateralTriggers.mp he
      exact hagree e.1 e.2 hne hno
    simp_rw [himg]

open Classical in
/-- **Carbon #3 Lemma 2.0 (Universal Cancellation of `A°(u)` on Arbitrary Reflexive `A`):**
For any reflexive `A` and any compatible binary relation `B` (`Compatible A B`), evaluating
`bilateralPayoff` at the indicator `zB u j = 1_{B u j}` reproduces `binaryBilateralPayoff A B w u`
identically (with no `C_3`-free or orientation assumption on `A`). -/
theorem bilateralPayoff_eq_binary [DecidableEq V] {A B : V → V → Prop}
    (hcompat : Compatible A B) (w : V → ℝ) (u : V) :
    bilateralPayoff A w (fun x y => if B x y then (1 : ℝ) else 0) u =
      binaryBilateralPayoff A B w u := by
  classical
  set zB : V → V → ℝ := fun x y => if B x y then 1 else 0
  have h1 : ∑ j ∈ compatOut A u, w j * zB u j = ∑ j ∈ relSet (OffDiag B) u, w j := by
    have hsub : relSet (OffDiag B) u ⊆ compatOut A u := by
      intro j hj
      obtain ⟨hBuj, hne⟩ := (mem_relSet.mp hj : OffDiag B u j)
      exact mem_compatOut.mpr ⟨hne, fun hAju => hne (hcompat.antisymm j u hAju hBuj).symm⟩
    rw [← sum_subset hsub]
    · refine sum_congr rfl fun j hj => ?_
      have hBuj : B u j := (mem_relSet.mp hj : OffDiag B u j).1
      simp [zB, hBuj]
    · intro j hj hnot
      obtain ⟨hne, _⟩ := mem_compatOut.mp hj
      have hnotB : ¬ B u j := fun hB => hnot (mem_relSet.mpr ⟨hB, hne⟩)
      simp [zB, hnotB]
  have htrig (k : V) (hk : k ∈ missOut A u) :
      trigMax A zB u k = if CRel A B u k then (1 : ℝ) else 0 := by
    obtain ⟨hne, hnoA⟩ := mem_missOut.mp hk
    by_cases hC : CRel A B u k
    · simp only [hC, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · rw [trigMax_le_iff]
        refine ⟨by norm_num, fun e _ => ?_⟩
        dsimp only [zB]; split_ifs <;> norm_num
      · rcases hC with ⟨v, hAuv, hBvk⟩ | ⟨j, hBuj, hAjk⟩
        · have hvk : v ≠ k := fun he => hnoA (he ▸ hAuv)
          have hnoAkv : ¬ A k v := fun h => hvk (hcompat.antisymm k v h hBvk).symm
          have hmem : (v, k) ∈ bilateralTriggers A u k :=
            mem_bilateralTriggers.mpr ⟨⟨hvk, hnoAkv⟩, Or.inl ⟨rfl, hAuv⟩⟩
          have hle := le_trigMax (z := zB) hmem
          simpa [zB, hBvk] using hle
        · have huj : u ≠ j := fun he => hnoA (he ▸ hAjk)
          have hnoAju : ¬ A j u := fun h => huj (hcompat.antisymm j u h hBuj).symm
          have hmem : (u, j) ∈ bilateralTriggers A u k :=
            mem_bilateralTriggers.mpr ⟨⟨huj, hnoAju⟩, Or.inr ⟨rfl, hAjk⟩⟩
          have hle := le_trigMax (z := zB) hmem
          simpa [zB, hBuj] using hle
    · simp only [hC, ↓reduceIte]
      refine le_antisymm ?_ (zero_le_trigMax A zB u k)
      rw [trigMax_le_iff]
      refine ⟨le_refl 0, fun e he => ?_⟩
      obtain ⟨_, ⟨rfl, hA⟩ | ⟨rfl, hA⟩⟩ := mem_bilateralTriggers.mp he
      · have hnotB : ¬ B e.1 e.2 := fun hB => hC (Or.inl ⟨e.1, hA, hB⟩)
        simp [zB, hnotB]
      · have hnotB : ¬ B e.1 e.2 := fun hB => hC (Or.inr ⟨e.2, hB, hA⟩)
        simp [zB, hnotB]
  have h2 : ∑ k ∈ missOut A u, w k * trigMax A zB u k =
      (∑ k ∈ relSet (OffDiag (CRel A B)) u, w k) - ∑ k ∈ relSet (OffDiag A) u, w k := by
    have hdisj : Disjoint (relSet (OffDiag A) u)
        ((missOut A u).filter fun k => CRel A B u k) :=
      disjoint_left.mpr fun k hk1 hk2 =>
        (mem_missOut.mp (mem_filter.mp hk2).1).2 (mem_relSet.mp hk1).1
    have hunion : relSet (OffDiag (CRel A B)) u =
        relSet (OffDiag A) u ∪ (missOut A u).filter fun k => CRel A B u k := by
      ext k
      simp only [mem_relSet, OffDiag, mem_union, mem_filter, mem_missOut]
      constructor
      · rintro ⟨hC, hne⟩
        by_cases hA : A u k
        · exact Or.inl ⟨hA, hne⟩
        · exact Or.inr ⟨⟨hne, hA⟩, hC⟩
      · rintro (⟨hA, hne⟩ | ⟨⟨hne, _⟩, hC⟩)
        · exact ⟨Or.inl ⟨k, hA, hcompat.reflB k⟩, hne⟩
        · exact ⟨hC, hne⟩
    have hsum_miss : ∑ k ∈ missOut A u, w k * trigMax A zB u k =
        ∑ k ∈ (missOut A u).filter fun k => CRel A B u k, w k := by
      rw [sum_filter]
      refine sum_congr rfl fun k hk => ?_
      rw [htrig k hk]
      split_ifs <;> ring
    rw [hunion, sum_union hdisj, hsum_miss]
    ring
  unfold bilateralPayoff binaryBilateralPayoff
  rw [h1, h2]
  ring

/-- **Carbon #3 Theorem 2.1 (Part 1 — Exact Co-Monotonic Discrete Lovász Nested-Flag Realization):**
For any reflexive relation `A`, any weight vector `w`, any box constraints `(F1, F0)` (including
both `A_asym`-dominated `F1 = Δ ∪ D_1, F0 = D_1^T` and unconstrained `F1 = F0 = ⊥`),
and any fractional matrix `z` in the box, the discrete Lovász level-set flag `B_r` achieves the
EXACT same payoff as `z` at EVERY vertex `u : V` (and hence for every `p : V → ℝ`), using finite
sorted breakpoints with zero measure theory. -/
theorem comonotonic_nested_flag_exact [DecidableEq V] {A F1 F0 : V → V → Prop}
    (hrefl : ∀ u, A u u) (w : V → ℝ) {z : V → V → ℝ} (hz : InBilateralBox F1 F0 z) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (Δ t : Fin m → ℝ) (B : Fin m → V → V → Prop) (Z : Fin m → V → V → ℝ),
      (∀ r, 0 < Δ r) ∧
      (∑ r : Fin m, Δ r = 1) ∧
      (∀ r, 0 < t r ∧ t r < 1) ∧
      (∀ r u j, B r u j ↔ u = j ∨ (¬ A j u ∧ t r < z u j)) ∧
      (∀ r1 r2, r1 ≤ r2 → ∀ u j, B r1 u j → B r2 u j) ∧
      (∀ r, Compatible A (B r)) ∧
      (∀ r, InBilateralBox F1 F0 (Z r)) ∧
      (∀ r u, bilateralPayoff A w (Z r) u = binaryBilateralPayoff A (B r) w u) ∧
      (∀ u, ∑ r : Fin m, Δ r * binaryBilateralPayoff A (B r) w u = bilateralPayoff A w z u) ∧
      (∀ p : V → ℝ,
        ∑ r : Fin m, Δ r * (∑ u : V, p u * binaryBilateralPayoff A (B r) w u) =
          ∑ u : V, p u * bilateralPayoff A w z u) := by
  classical
  let S : Finset ℝ := insert 0 (insert 1 (univ.image fun e : V × V => z e.1 e.2))
  have h0S : (0 : ℝ) ∈ S := mem_insert_self _ _
  have h1S : (1 : ℝ) ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have hzS (u j : V) : z u j ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨(u, j), mem_univ _, rfl⟩))
  have hS_bounds (x : ℝ) (hx : x ∈ S) : 0 ≤ x ∧ x ≤ 1 := by
    rcases mem_insert.mp hx with rfl | hx1
    · exact ⟨le_refl 0, by norm_num⟩
    · rcases mem_insert.mp hx1 with rfl | hx2
      · exact ⟨by norm_num, le_refl 1⟩
      · obtain ⟨e, _, rfl⟩ := mem_image.mp hx2
        exact hz.1 e.1 e.2
  have hcard : 2 ≤ S.card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx1
      · exact h0S
      · rw [mem_singleton.mp hx1]; exact h1S
    have h2 : ({0, 1} : Finset ℝ).card = 2 := by rw [card_pair (by norm_num)]
    exact h2 ▸ card_le_card hsub
  let m : ℕ := S.card - 1
  have hm : 1 ≤ m := by omega
  let s := S.orderEmbOfFin rfl
  let rev (r : Fin m) : Fin m := Fin.rev r
  let Δ0 (r : Fin m) : ℝ := s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩
  let t0 (r : Fin m) : ℝ := (s ⟨r.1, by omega⟩ + s ⟨r.1 + 1, by omega⟩) / 2
  let Δ (r : Fin m) : ℝ := Δ0 (rev r)
  let t (r : Fin m) : ℝ := t0 (rev r)
  let B (r : Fin m) (u j : V) : Prop := u = j ∨ (¬ A j u ∧ t r < z u j)
  let Z (r : Fin m) (u j : V) : ℝ := if t r < z u j then 1 else 0
  have hs_lt (r : Fin m) : s ⟨r.1, by omega⟩ < s ⟨r.1 + 1, by omega⟩ :=
    s.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r.1))
  have hΔ0_pos (r : Fin m) : 0 < Δ0 r := sub_pos.mpr (hs_lt r)
  have ht0_bounds (r : Fin m) : 0 < t0 r ∧ t0 r < 1 := by
    have hlo : 0 ≤ s ⟨r.1, by omega⟩ := (hS_bounds _ (orderEmbOfFin_mem S rfl _)).1
    have hhi : s ⟨r.1 + 1, by omega⟩ ≤ 1 := (hS_bounds _ (orderEmbOfFin_mem S rfl _)).2
    have hlt := hs_lt r
    constructor <;> dsimp only [t0] <;> linarith
  have ht0_iff {r : Fin m} {x : ℝ} (hx : x ∈ S) :
      t0 r < x ↔ s ⟨r.1 + 1, by omega⟩ ≤ x := by
    obtain ⟨k, rfl⟩ : ∃ k : Fin S.card, s k = x := by
      have : x ∈ Set.range s := by rw [range_orderEmbOfFin]; exact hx
      exact this
    have hlt := hs_lt r
    constructor
    · intro htx
      have h1 : s ⟨r.1, by omega⟩ < s k := by dsimp only [t0] at htx; linarith
      have hk : r.1 < k.1 := by simpa [Fin.lt_def] using s.lt_iff_lt.mp h1
      exact s.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
    · intro hle
      dsimp only [t0]; linarith
  have hΔ_sum : ∑ r : Fin m, Δ r = 1 := by
    have hcomp : ∑ r : Fin m, Δ r = ∑ r : Fin m, Δ0 r := by
      simpa [Δ, rev] using Equiv.sum_comp (Fin.revPerm (n := m)) Δ0
    rw [hcomp]
    have h1 := discrete_threshold_eq h0S (fun x hx => (hS_bounds x hx).1) h1S
    have hle1 (r : Fin m) : s ⟨r.1 + 1, by omega⟩ ≤ 1 :=
      (hS_bounds _ (orderEmbOfFin_mem S rfl _)).2
    simpa only [Δ0, s, hle1, ↓reduceIte, mul_one] using h1
  have hnested : ∀ r1 r2 : Fin m, r1 ≤ r2 → ∀ u j, B r1 u j → B r2 u j := by
    intro r1 r2 hle u j hB1
    rcases hB1 with rfl | ⟨hno, hlt⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨hno, lt_of_le_of_lt ?_ hlt⟩
      have hrev : rev r2 ≤ rev r1 := Fin.rev_le_rev.mpr hle
      have hle_val : (rev r2).1 ≤ (rev r1).1 := Fin.le_iff_val_le_val.mp hrev
      have h1 : s ⟨(rev r2).1, by omega⟩ ≤ s ⟨(rev r1).1, by omega⟩ :=
        s.monotone (Fin.le_iff_val_le_val.mpr hle_val)
      have h2 : s ⟨(rev r2).1 + 1, by omega⟩ ≤ s ⟨(rev r1).1 + 1, by omega⟩ :=
        s.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
      dsimp only [t, t0]
      linarith
  have hcompat (r : Fin m) : Compatible A (B r) :=
    ⟨hrefl, fun u => Or.inl rfl, fun u v hAuv hBvu => by
      rcases hBvu with rfl | ⟨hno, _⟩
      · rfl
      · exact (hno hAuv).elim⟩
  have hbox (r : Fin m) : InBilateralBox F1 F0 (Z r) := by
    obtain ⟨htpos, htlt⟩ := ht0_bounds (rev r)
    refine ⟨fun u j => by dsimp only [Z]; split_ifs <;> norm_num,
      fun u j hF1 => by
        dsimp only [Z, t]
        rw [hz.2.1 u j hF1]
        simp [htlt],
      fun u j hF0 => by
        dsimp only [Z, t]
        rw [hz.2.2 u j hF0]
        simp [not_lt_of_ge htpos.le]⟩
  have hbin (r : Fin m) (u : V) :
      bilateralPayoff A w (Z r) u = binaryBilateralPayoff A (B r) w u := by
    rw [← bilateralPayoff_eq_binary (hcompat r) w u]
    refine bilateralPayoff_congr_compat (fun x y hne hno => ?_) u
    dsimp only [Z, B]
    by_cases hlt : t r < z x y <;> simp [hne, hno, hlt]
  have htrig_eq (r : Fin m) (u k : V) :
      trigMax A (Z r) u k = if t r < trigMax A z u k then 1 else 0 := by
    have htpos : 0 < t r := (ht0_bounds (rev r)).1
    by_cases hlt : t r < trigMax A z u k
    · simp only [hlt, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · rw [trigMax_le_iff]
        exact ⟨by norm_num, fun e _ => by dsimp only [Z]; split_ifs <;> norm_num⟩
      · rcases trigMax_mem_or_zero A z u k with h0 | ⟨e, he, hze⟩
        · linarith
        · have hle := le_trigMax (z := Z r) he
          have hze_lt : t r < z e.1 e.2 := hze ▸ hlt
          simpa [Z, hze_lt] using hle
    · simp only [hlt, ↓reduceIte]
      refine le_antisymm ?_ (zero_le_trigMax A (Z r) u k)
      rw [trigMax_le_iff]
      refine ⟨le_refl 0, fun e he => ?_⟩
      have hle : z e.1 e.2 ≤ t r := le_trans (le_trigMax he) (le_of_not_gt hlt)
      simp [Z, not_lt_of_ge hle]
  have htel (x : ℝ) (hx : x ∈ S) :
      ∑ r : Fin m, Δ r * (if t r < x then (1 : ℝ) else 0) = x := by
    have hcomp : (∑ r : Fin m, Δ r * (if t r < x then (1 : ℝ) else 0)) =
        ∑ r : Fin m, Δ0 r * (if t0 r < x then (1 : ℝ) else 0) := by
      simpa [Δ, t, rev] using
        Equiv.sum_comp (Fin.revPerm (n := m)) (fun r => Δ0 r * (if t0 r < x then (1 : ℝ) else 0))
    rw [hcomp]
    have hrew (r : Fin m) :
        (if t0 r < x then (1 : ℝ) else 0) = if s ⟨r.1 + 1, by omega⟩ ≤ x then 1 else 0 := by
      simp only [ht0_iff hx]
    simp_rw [hrew]
    exact discrete_threshold_eq h0S (fun y hy => (hS_bounds y hy).1) hx
  have htrigS (u k : V) : trigMax A z u k ∈ S := by
    rcases trigMax_mem_or_zero A z u k with h0 | ⟨e, _, hze⟩
    · rw [h0]; exact h0S
    · rw [hze]; exact hzS e.1 e.2
  have hexact_u (u : V) :
      ∑ r : Fin m, Δ r * binaryBilateralPayoff A (B r) w u = bilateralPayoff A w z u := by
    simp_rw [← hbin, bilateralPayoff, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      have h1 : (∑ r : Fin m, Δ r * (w j * Z r u j)) =
          w j * ∑ r : Fin m, Δ r * (if t r < z u j then (1 : ℝ) else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by dsimp only [Z]; ring
      rw [h1, htel (z u j) (hzS u j)]
    · rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      have h1 : (∑ r : Fin m, Δ r * (w k * trigMax A (Z r) u k)) =
          w k * ∑ r : Fin m, Δ r * (if t r < trigMax A z u k then (1 : ℝ) else 0) := by
        rw [mul_sum]
        exact sum_congr rfl fun r _ => by rw [htrig_eq]; ring
      rw [h1, htel (trigMax A z u k) (htrigS u k)]
  refine ⟨m, hm, Δ, t, B, Z, fun r => hΔ0_pos (rev r), hΔ_sum, fun r => ht0_bounds (rev r),
    fun _ _ _ => Iff.rfl, hnested, hcompat, hbox, hbin, hexact_u, fun p => ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have h1 : (∑ r : Fin m, Δ r * (p u * binaryBilateralPayoff A (B r) w u)) =
      p u * ∑ r : Fin m, Δ r * binaryBilateralPayoff A (B r) w u := by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [h1, hexact_u u]

/-- **Carbon #3 Theorem 2.1 (Part 2 — Jensen Dominance of Single-Matrix Relaxation):**
For any finite convex combination `μ` of matrices `Z a` in `InBilateralBox F1 F0`, their expectation
`zbar = ∑ a, μ a * Z a` lies in `InBilateralBox F1 F0` and dominates the expected payoff at EVERY vertex
`u : V` (hence against every `p ≥ 0`). Combined with `comonotonic_nested_flag_exact`, this proves
zero integrality gap between binary, mixed, and single-matrix fractional bilateral payoffs. -/
theorem comonotonic_jensen_dominance [DecidableEq V] {ι : Type} [Fintype ι]
    {A F1 F0 : V → V → Prop} {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {μ : ι → ℝ} (hμ_nn : ∀ a, 0 ≤ μ a) (hμ_sum : ∑ a : ι, μ a = 1)
    {Z : ι → V → V → ℝ} (hZ : ∀ a, InBilateralBox F1 F0 (Z a)) :
    let zbar : V → V → ℝ := fun u j => ∑ a : ι, μ a * Z a u j
    InBilateralBox F1 F0 zbar ∧
    (∀ u : V, ∑ a : ι, μ a * bilateralPayoff A w (Z a) u ≤ bilateralPayoff A w zbar u) ∧
    (∀ p : V → ℝ, (∀ u, 0 ≤ p u) →
      ∑ a : ι, μ a * (∑ u : V, p u * bilateralPayoff A w (Z a) u) ≤
        ∑ u : V, p u * bilateralPayoff A w zbar u) := by
  intro zbar
  have hbox : InBilateralBox F1 F0 zbar := by
    refine ⟨fun u j => ⟨sum_nonneg fun a _ => mul_nonneg (hμ_nn a) ((hZ a).1 u j).1, ?_⟩,
      fun u j hF1 => ?_, fun u j hF0 => ?_⟩
    · calc
        ∑ a : ι, μ a * Z a u j ≤ ∑ a : ι, μ a * 1 :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((hZ a).1 u j).2 (hμ_nn a)
        _ = 1 := by simp [hμ_sum]
    · dsimp only [zbar]
      simp_rw [(hZ _).2.1 u j hF1, mul_one]
      exact hμ_sum
    · dsimp only [zbar]
      simp_rw [(hZ _).2.2 u j hF0, mul_zero]
      exact sum_const_zero
  have hjensen (u k : V) :
      trigMax A zbar u k ≤ ∑ a : ι, μ a * trigMax A (Z a) u k := by
    rw [trigMax_le_iff]
    refine ⟨sum_nonneg fun a _ =>
      mul_nonneg (hμ_nn a) (zero_le_trigMax A (Z a) u k), fun e he => ?_⟩
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le_trigMax he) (hμ_nn a)
  have hu_le (u : V) :
      ∑ a : ι, μ a * bilateralPayoff A w (Z a) u ≤ bilateralPayoff A w zbar u := by
    simp only [bilateralPayoff, mul_sub, sum_sub_distrib, mul_sum]
    have h1 : (∑ a : ι, ∑ j ∈ compatOut A u, μ a * (w j * Z a u j)) =
        ∑ j ∈ compatOut A u, w j * zbar u j := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [zbar]
      rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    have h2 : ∑ k ∈ missOut A u, w k * trigMax A zbar u k ≤
        ∑ a : ι, ∑ k ∈ missOut A u, μ a * (w k * trigMax A (Z a) u k) := by
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      calc
        w k * trigMax A zbar u k
            ≤ w k * ∑ a : ι, μ a * trigMax A (Z a) u k :=
              mul_le_mul_of_nonneg_left (hjensen u k) (hw k)
        _ = ∑ a : ι, μ a * (w k * trigMax A (Z a) u k) := by
              rw [mul_sum]
              exact sum_congr rfl fun a _ => by ring
    linarith
  refine ⟨hbox, hu_le, fun p hp => ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  calc
    ∑ a : ι, μ a * (p u * bilateralPayoff A w (Z a) u)
        = p u * ∑ a : ι, μ a * bilateralPayoff A w (Z a) u := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ p u * bilateralPayoff A w zbar u := mul_le_mul_of_nonneg_left (hu_le u) (hp u)

/-- **Carbon #3 §1.2 (Digons Drop Out Identically from Bilateral Transshipment):**
Every symmetric digon `(u, v) ∈ D_2 = (A ∩ A^T) \ Δ` is absent from `compatOut A u`,
`missOut A u`, and every trigger set `bilateralTriggers A x k`; hence `bilateralPayoff` depends on `z`
only on non-digon compatible pairs `(x, y)` (`x ≠ y ∧ ¬ A y x`). -/
theorem digon_absent_from_bilateralPayoff [DecidableEq V] (A : V → V → Prop) (w : V → ℝ) :
    (∀ u v, D2Rel A u v →
      v ∉ compatOut A u ∧ v ∉ missOut A u ∧ ∀ x k, (u, v) ∉ bilateralTriggers A x k) ∧
    (∀ z1 z2 : V → V → ℝ, (∀ x y, x ≠ y → ¬ A y x → z1 x y = z2 x y) →
      ∀ u, bilateralPayoff A w z1 u = bilateralPayoff A w z2 u) := by
  refine ⟨fun u v ⟨_, hAuv, hAvu⟩ => ⟨?_, ?_, fun x k => ?_⟩,
    fun z1 z2 hagree u => bilateralPayoff_congr_compat hagree u⟩
  · intro hv; exact (mem_compatOut.mp hv).2 hAvu
  · intro hv; exact (mem_missOut.mp hv).2 hAuv
  · intro he; exact (mem_bilateralTriggers.mp he).1.2 hAvu

/-- **Carbon #3 Theorem 2.4A (`D_1`-Sink-Component Reduction Theorem):**
Let `A` be reflexive on `V`, `w ≥ 0`, and `S ⊆ V` be nonempty and `D_1`-out-closed
(`∀ u ∈ S, ∀ v, A u v → ¬ A v u → v ∈ S`, e.g., any sink SCC of `D_1 = A \ A^T`).
Then:
1. For EVERY `z ≥ 0` and EVERY `u ∈ S`, `bilateralPayoff A w z u ≤ bilateralPayoff A|_S w|_S z|_S u`.
2. Extending ANY valid dual `p_S` on `S` by `0` outside `S` gives a valid dual `p` on all of `V`
   with equal or strictly better payoff against every `z ≥ 0`. -/
theorem d1_sink_scc_reduction [DecidableEq V] {A : V → V → Prop}
    (hrefl : ∀ u, A u u) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {S : Finset V} (hclosed : ∀ u ∈ S, ∀ v, D1Rel A u v → v ∈ S) :
    let AS : S → S → Prop := fun a b => A a.1 b.1
    let wS : S → ℝ := fun a => w a.1
    (∀ (z : V → V → ℝ), (∀ x y, 0 ≤ z x y) → ∀ u : S,
      bilateralPayoff A w z u.1 ≤ bilateralPayoff AS wS (fun a b => z a.1 b.1) u) ∧
    (∀ (pS : S → ℝ), (∀ a, 0 ≤ pS a) → (∑ a : S, pS a = 1) →
      let p : V → ℝ := fun v => if hv : v ∈ S then pS ⟨v, hv⟩ else 0
      (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ (z : V → V → ℝ), (∀ x y, 0 ≤ z x y) →
        ∑ v : V, p v * bilateralPayoff A w z v ≤
          ∑ a : S, pS a * bilateralPayoff AS wS (fun x y => z x.1 y.1) a) := by
  intro AS wS
  have hpoint (z : V → V → ℝ) (_hz_nn : ∀ x y, 0 ≤ z x y) (u : S) :
      bilateralPayoff A w z u.1 ≤ bilateralPayoff AS wS (fun a b => z a.1 b.1) u := by
    let zS : S → S → ℝ := fun a b => z a.1 b.1
    have hcomp_split : ∑ j ∈ compatOut A u.1, w j * z u.1 j =
        (∑ j ∈ (compatOut A u.1).filter (· ∈ S), w j * z u.1 j) +
        (∑ j ∈ (compatOut A u.1).filter (· ∉ S), w j * z u.1 j) :=
      (sum_filter_add_sum_filter_not (compatOut A u.1) (· ∈ S) _).symm
    have hmiss_split : ∑ k ∈ missOut A u.1, w k * trigMax A z u.1 k =
        (∑ k ∈ (missOut A u.1).filter (· ∈ S), w k * trigMax A z u.1 k) +
        (∑ k ∈ (missOut A u.1).filter (· ∉ S), w k * trigMax A z u.1 k) :=
      (sum_filter_add_sum_filter_not (missOut A u.1) (· ∈ S) _).symm
    have hcomp_in : ∑ j ∈ (compatOut A u.1).filter (· ∈ S), w j * z u.1 j =
        ∑ j ∈ compatOut AS u, wS j * zS u j := by
      refine sum_bij (fun j hj => (⟨j, (mem_filter.mp hj).2⟩ : S))
        (fun j hj => ?_) (fun _ _ _ _ he => congrArg Subtype.val he)
        (fun b hb => ⟨b.1, ?_, Subtype.eta b _⟩) (fun _ _ => rfl)
      · obtain ⟨hne, hno⟩ := mem_compatOut.mp (mem_filter.mp hj).1
        exact mem_compatOut.mpr ⟨fun he => hne (congrArg Subtype.val he), hno⟩
      · obtain ⟨hne, hno⟩ := mem_compatOut.mp hb
        exact mem_filter.mpr ⟨mem_compatOut.mpr ⟨fun he => hne (Subtype.ext he), hno⟩, b.2⟩
    have hmiss_in : ∑ k ∈ missOut AS u, wS k * trigMax AS zS u k ≤
        ∑ k ∈ (missOut A u.1).filter (· ∈ S), w k * trigMax A z u.1 k := by
      have hrew : ∑ k ∈ (missOut A u.1).filter (· ∈ S), w k * trigMax A z u.1 k =
          ∑ k ∈ missOut AS u, wS k * trigMax A z u.1 k.1 := by
        refine sum_bij (fun k hk => (⟨k, (mem_filter.mp hk).2⟩ : S))
          (fun k hk => ?_) (fun _ _ _ _ he => congrArg Subtype.val he)
          (fun b hb => ⟨b.1, ?_, Subtype.eta b _⟩) (fun _ _ => rfl)
        · obtain ⟨hne, hno⟩ := mem_missOut.mp (mem_filter.mp hk).1
          exact mem_missOut.mpr ⟨fun he => hne (congrArg Subtype.val he), hno⟩
        · obtain ⟨hne, hno⟩ := mem_missOut.mp hb
          exact mem_filter.mpr ⟨mem_missOut.mpr ⟨fun he => hne (Subtype.ext he), hno⟩, b.2⟩
      rw [hrew]
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hw k.1)
      rw [trigMax_le_iff]
      refine ⟨zero_le_trigMax A z u.1 k.1, fun e he => ?_⟩
      obtain ⟨⟨hne, hno⟩, hcase⟩ := mem_bilateralTriggers.mp he
      have he' : (e.1.1, e.2.1) ∈ bilateralTriggers A u.1 k.1 := by
        refine mem_bilateralTriggers.mpr ⟨⟨fun h => hne (Subtype.ext h), hno⟩, ?_⟩
        rcases hcase with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
        · exact Or.inl ⟨rfl, hA⟩
        · exact Or.inr ⟨rfl, hA⟩
      dsimp only [zS]
      exact le_trigMax (z := z) he'
    have hout_cancel : ∑ j ∈ (compatOut A u.1).filter (· ∉ S), w j * z u.1 j ≤
        ∑ k ∈ (missOut A u.1).filter (· ∉ S), w k * trigMax A z u.1 k := by
      have hsub : (compatOut A u.1).filter (· ∉ S) ⊆ (missOut A u.1).filter (· ∉ S) := by
        intro j hj
        obtain ⟨hcomp, hjNotS⟩ := mem_filter.mp hj
        obtain ⟨hne, hnoAju⟩ := mem_compatOut.mp hcomp
        have hnoAuj : ¬ A u.1 j := fun hAuj => hjNotS (hclosed u.1 u.2 j ⟨hAuj, hnoAju⟩)
        exact mem_filter.mpr ⟨mem_missOut.mpr ⟨hne, hnoAuj⟩, hjNotS⟩
      calc
        ∑ j ∈ (compatOut A u.1).filter (· ∉ S), w j * z u.1 j
            ≤ ∑ j ∈ (compatOut A u.1).filter (· ∉ S), w j * trigMax A z u.1 j := by
              refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j)
              obtain ⟨hne, hnoAju⟩ := mem_compatOut.mp (mem_filter.mp hj).1
              have htrig : (u.1, j) ∈ bilateralTriggers A u.1 j :=
                mem_bilateralTriggers.mpr ⟨⟨hne, hnoAju⟩, Or.inl ⟨rfl, hrefl u.1⟩⟩
              exact le_trigMax (z := z) htrig
        _ ≤ ∑ k ∈ (missOut A u.1).filter (· ∉ S), w k * trigMax A z u.1 k :=
              sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                mul_nonneg (hw k) (zero_le_trigMax A z u.1 k)
    unfold bilateralPayoff
    rw [hcomp_split, hmiss_split, hcomp_in]
    linarith
  refine ⟨hpoint, fun pS hpS_nn hpS_sum => ?_⟩
  intro p
  have hp_nn (v : V) : 0 ≤ p v := by
    dsimp only [p]; split_ifs with hv
    · exact hpS_nn ⟨v, hv⟩
    · exact le_refl 0
  have hp_sum : ∑ v : V, p v = 1 := by
    have h1 : ∑ v : V, p v = ∑ v ∈ S, p v := by
      symm
      refine sum_subset (subset_univ _) fun v _ hvNotS => ?_
      simp [p, hvNotS]
    rw [h1, ← hpS_sum]
    rw [← sum_attach S]
    refine sum_congr rfl fun a _ => ?_
    simp [p, a.2]
  refine ⟨hp_nn, hp_sum, fun z hz_nn => ?_⟩
  have hrew : ∑ v : V, p v * bilateralPayoff A w z v =
      ∑ a : S, pS a * bilateralPayoff A w z a.1 := by
    have h1 : ∑ v : V, p v * bilateralPayoff A w z v = ∑ v ∈ S, p v * bilateralPayoff A w z v := by
      symm
      refine sum_subset (subset_univ _) fun v _ hvNotS => ?_
      simp [p, hvNotS]
    rw [h1, ← sum_attach S]
    refine sum_congr rfl fun a _ => ?_
    simp [p, a.2]
  rw [hrew]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpoint z hz_nn a) (hpS_nn a)

/-- **Carbon #3 Corollary 2.4A-1 (`D_1`-Sink Closure):**
If `u₀` has no outgoing strictly one-way `D_1`-arcs (`∀ v, ¬ D1Rel A u₀ v`), then the Dirac dual
`p = e_{u₀}` satisfies `bilateralPayoff A w z u₀ ≤ 0` for EVERY `z ≥ 0` and EVERY `w ≥ 0`. -/
theorem bilateralPayoff_of_d1_sink [DecidableEq V] {A : V → V → Prop}
    (hrefl : ∀ u, A u u) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {u₀ : V} (hsink : ∀ v, ¬ D1Rel A u₀ v) :
    let p : V → ℝ := fun v => if v = u₀ then 1 else 0
    (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
    (∀ z : V → V → ℝ, (∀ x y, 0 ≤ z x y) → bilateralPayoff A w z u₀ ≤ 0) ∧
    (∀ z : V → V → ℝ, (∀ x y, 0 ≤ z x y) → ∑ v : V, p v * bilateralPayoff A w z v ≤ 0) := by
  intro p
  have hclosed : ∀ u ∈ ({u₀} : Finset V), ∀ v, D1Rel A u v → v ∈ ({u₀} : Finset V) := by
    intro u hu v hD
    rw [mem_singleton.mp hu] at hD
    exact (hsink v hD).elim
  have hred := (d1_sink_scc_reduction hrefl hw hclosed).1
  have hzero (z : V → V → ℝ) (hz_nn : ∀ x y, 0 ≤ z x y) : bilateralPayoff A w z u₀ ≤ 0 := by
    let u0S : ({u₀} : Finset V) := ⟨u₀, mem_singleton_self u₀⟩
    have hle := hred z hz_nn u0S
    have hcomp_empty : compatOut (fun a b : ({u₀} : Finset V) => A a.1 b.1) u0S = ∅ := by
      ext x
      simp only [mem_compatOut, notMem_empty, iff_false, not_and]
      intro hne
      exact (hne (Subtype.ext (mem_singleton.mp x.2).symm)).elim
    have hmiss_empty : missOut (fun a b : ({u₀} : Finset V) => A a.1 b.1) u0S = ∅ := by
      ext x
      simp only [mem_missOut, notMem_empty, iff_false, not_and]
      intro hne
      exact (hne (Subtype.ext (mem_singleton.mp x.2).symm)).elim
    have hval0 : bilateralPayoff (fun a b : ({u₀} : Finset V) => A a.1 b.1)
        (fun a => w a.1) (fun a b => z a.1 b.1) u0S = 0 := by
      unfold bilateralPayoff
      rw [hcomp_empty, hmiss_empty]
      simp
    linarith
  refine ⟨fun v => by dsimp only [p]; split_ifs <;> norm_num, by simp [p], hzero, fun z hz => ?_⟩
  have hsum : ∑ v : V, p v * bilateralPayoff A w z v = bilateralPayoff A w z u₀ := by
    rw [sum_eq_single u₀ (fun v _ hne => by simp [p, hne]) (fun h => (h (mem_univ _)).elim)]
    simp [p]
  rw [hsum]
  exact hzero z hz

/-- **Carbon #3 Corollary 2.4A-2 (All Symmetric Reflexive Digraphs):**
Every reflexive symmetric relation (`∀ u v, A u v → A v u`) on a nonempty finite set `V` satisfies
bilateral transshipment duality unconditionally for all `w ≥ 0` via any Dirac vertex dual `e_{u₀}`. -/
theorem bilateralPayoff_of_symmetric [DecidableEq V] [Nonempty V] {A : V → V → Prop}
    (hrefl : ∀ u, A u u) (hsym : ∀ u v, A u v → A v u) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ z : V → V → ℝ, (∀ x y, 0 ≤ z x y) → ∑ v : V, p v * bilateralPayoff A w z v ≤ 0 := by
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have hsink : ∀ v, ¬ D1Rel A u₀ v := fun v ⟨h1, h2⟩ => h2 (hsym u₀ v h1)
  have h := bilateralPayoff_of_d1_sink hrefl hw hsink
  exact ⟨fun v => if v = u₀ then 1 else 0, h.1, h.2.1, h.2.2.2⟩

/-- **Carbon #3 Corollary 2.4A-3 (All Digraphs with Acyclic `D_1 = A \ A^T`):**
Every reflexive relation `A` on a nonempty finite set `V` whose asymmetric part `D_1 = A \ A^T` is
acyclic (`∀ u, ¬ Relation.TransGen (D1Rel A) u u`) admits a `D_1`-sink `u₀` and therefore satisfies
bilateral transshipment duality unconditionally for all `w ≥ 0` via `p = e_{u₀}`. -/
theorem bilateralPayoff_of_acyclic_d1 [DecidableEq V] [Nonempty V] {A : V → V → Prop}
    (hrefl : ∀ u, A u u) (hacyc : ∀ u, ¬ Relation.TransGen (D1Rel A) u u)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    (∃ u₀ : V, ∀ v, ¬ D1Rel A u₀ v) ∧
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ z : V → V → ℝ, (∀ x y, 0 ≤ z x y) → ∑ v : V, p v * bilateralPayoff A w z v ≤ 0 := by
  have hex : ∃ u₀ : V, ∀ v, ¬ D1Rel A u₀ v := by
    classical
    let reach (u : V) : Finset V := univ.filter fun v => Relation.TransGen (D1Rel A) u v
    obtain ⟨u₀, _, hmin⟩ :=
      exists_min_image (univ : Finset V) (fun u => (reach u).card) univ_nonempty
    refine ⟨u₀, fun v hD => ?_⟩
    have hsub : reach v ⊆ reach u₀ := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, Relation.TransGen.head hD (mem_filter.mp hx).2⟩
    have hv_in : v ∈ reach u₀ := mem_filter.mpr ⟨mem_univ _, Relation.TransGen.single hD⟩
    have hv_not : v ∉ reach v := fun hv => hacyc v (mem_filter.mp hv).2
    have hlt : (reach v).card < (reach u₀).card :=
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hv_not (he ▸ hv_in)⟩)
    exact not_lt_of_ge (hmin v (mem_univ v)) hlt
  obtain ⟨u₀, hsink⟩ := hex
  have h := bilateralPayoff_of_d1_sink hrefl hw hsink
  exact ⟨⟨u₀, hsink⟩, fun v => if v = u₀ then 1 else 0, h.1, h.2.1, h.2.2.2⟩

end BilateralTransshipment

section TournamentBlowup

variable {V : Type} [Fintype V]

/-- A reflexive tournament on `V`: reflexive and for every `u ≠ v`, `T u v ↔ ¬ T v u`. -/
def IsTournament (T : V → V → Prop) : Prop :=
  (∀ u, T u u) ∧ ∀ u v, u ≠ v → (T u v ↔ ¬ T v u)

/-- The bilateral transshipment dual polytope `P_univ(A, w)`: probability distributions `p ≥ 0`,
`∑ p = 1` satisfying `∑ u, p u * bilateralPayoff A w z u ≤ 0` for all `z : V → V → ℝ` with
`0 ≤ z ≤ 1`. -/
def BilateralDual [DecidableEq V] (A : V → V → Prop) (w : V → ℝ) : Set (V → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
    ∀ z : V → V → ℝ, (∀ x y, 0 ≤ z x y ∧ z x y ≤ 1) →
      ∑ v : V, p v * bilateralPayoff A w z v ≤ 0}

/-- Unweighted transitive blowup tournament `T_hat` on `Σ i : V, Fin (w i)` replacing each
vertex `i` by a transitive tournament `0 → 1 → ... → w i - 1`. -/
def transBlowupTour (T : V → V → Prop) (w : V → ℕ)
    (x y : Σ i : V, Fin (w i)) : Prop :=
  (x.1 = y.1 ∧ x.2.1 ≤ y.2.1) ∨ (x.1 ≠ y.1 ∧ T x.1 y.1)

private lemma mem_compatOut_kh [DecidableEq V] {A : V → V → Prop} {u j : V} :
    j ∈ compatOut A u ↔ u ≠ j ∧ ¬ A j u := by
  classical simp [compatOut]

private lemma mem_missOut_kh [DecidableEq V] {A : V → V → Prop} {u k : V} :
    k ∈ missOut A u ↔ u ≠ k ∧ ¬ A u k := by
  classical simp [missOut]

private lemma mem_bilateralTriggers_kh [DecidableEq V] {A : V → V → Prop} {u k : V} {e : V × V} :
    e ∈ bilateralTriggers A u k ↔
      (e.1 ≠ e.2 ∧ ¬ A e.2 e.1) ∧ ((e.2 = k ∧ A u e.1) ∨ (e.1 = u ∧ A e.2 k)) := by
  classical simp [bilateralTriggers]

private lemma zero_le_trigMax_kh [DecidableEq V] (A : V → V → Prop) (z : V → V → ℝ) (u k : V) :
    0 ≤ trigMax A z u k :=
  le_max' _ _ (mem_insert_self 0 _)

private lemma le_trigMax_kh [DecidableEq V] {A : V → V → Prop} {z : V → V → ℝ} {u k : V}
    {e : V × V} (he : e ∈ bilateralTriggers A u k) :
    z e.1 e.2 ≤ trigMax A z u k := by
  classical
  unfold trigMax
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (fun p : V × V => z p.1 p.2) he))

private lemma trigMax_le_iff_kh [DecidableEq V] {A : V → V → Prop} {z : V → V → ℝ}
    {u k : V} {c : ℝ} :
    trigMax A z u k ≤ c ↔ 0 ≤ c ∧ ∀ e ∈ bilateralTriggers A u k, z e.1 e.2 ≤ c := by
  classical
  unfold trigMax
  rw [max'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (mem_insert_self _ _), fun e he =>
      h _ (mem_insert_of_mem (mem_image.mpr ⟨e, he, rfl⟩))⟩
  · rintro ⟨hc0, he⟩ x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact hc0
    · obtain ⟨e, he_mem, rfl⟩ := mem_image.mp hx'
      exact he e he_mem

/-- Exact equivalence between fractional `BilateralDual A w` and binary `Compatible A B`
duality (from `comonotonic_nested_flag_exact` and `bilateralPayoff_eq_binary`). -/
theorem mem_bilateralDual_iff_binary [DecidableEq V] {A : V → V → Prop}
    (hr : ∀ u, A u u) (w : V → ℝ) (p : V → ℝ) :
    p ∈ BilateralDual A w ↔
      (∀ v, 0 ≤ p v) ∧ (∑ v : V, p v = 1) ∧
      ∀ B : V → V → Prop, Compatible A B → ∑ v : V, p v * binaryBilateralPayoff A B w v ≤ 0 := by
  classical
  constructor
  · rintro ⟨hp_nn, hp_sum, hfrac⟩
    refine ⟨hp_nn, hp_sum, fun B hcompat => ?_⟩
    let zB : V → V → ℝ := fun x y => if B x y then 1 else 0
    have hzB : ∀ x y, 0 ≤ zB x y ∧ zB x y ≤ 1 := fun x y => by
      dsimp only [zB]; split_ifs <;> norm_num
    have hle := hfrac zB hzB
    dsimp only [zB] at hle
    simp_rw [bilateralPayoff_eq_binary hcompat] at hle
    exact hle
  · rintro ⟨hp_nn, hp_sum, hbin⟩
    refine ⟨hp_nn, hp_sum, fun z hz => ?_⟩
    have hbox : InBilateralBox (fun _ _ : V => False) (fun _ _ : V => False) z :=
      ⟨hz, fun _ _ h => h.elim, fun _ _ h => h.elim⟩
    obtain ⟨m, _, Δ, _, B, _, hΔ_pos, _, _, _, _, hcompat, _, _, _, havg⟩ :=
      comonotonic_nested_flag_exact hr w hbox
    rw [← havg p]
    exact sum_nonpos fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (hΔ_pos r).le (hbin (B r) (hcompat r))

/-- **Carbon #4 Theorem 2.3(1) (Zero-3-Cycle Arc Forcing on Tournaments):**
On any finite reflexive tournament `T` with positive weights `w > 0`, if `a ≠ b`, `T a b`,
and no vertex `c` forms a directed 3-cycle `T b c ∧ T c a`, then every `p ∈ BilateralDual T w`
satisfies `p a = 0`. -/
theorem tournament_zero_c3_arc_forces_zero [DecidableEq V] {T : V → V → Prop}
    (hT : IsTournament T) {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {a b : V} (hab_ne : a ≠ b) (hab : T a b) (hno3 : ∀ c : V, ¬ (T b c ∧ T c a))
    {p : V → ℝ} (hp : p ∈ BilateralDual T w) :
    p a = 0 := by
  let z : V → V → ℝ := fun x y => if x = a ∧ y = b then 1 else 0
  have hz : ∀ x y, 0 ≤ z x y ∧ z x y ≤ 1 := fun x y => by
    dsimp only [z]; split_ifs <;> norm_num
  have hnot_trig (u k : V) (hk : k ∈ missOut T u) : (a, b) ∉ bilateralTriggers T u k := by
    intro hmem
    obtain ⟨huk, hnotTuk⟩ := mem_missOut_kh.mp hk
    have hTku : T k u := by
      have hiff := hT.2 u k huk
      tauto
    obtain ⟨_, ⟨rfl, hTua⟩ | ⟨rfl, hTbk⟩⟩ := mem_bilateralTriggers_kh.mp hmem
    · exact hno3 u ⟨hTku, hTua⟩
    · exact hno3 k ⟨hTbk, hTku⟩
  have htrig_zero (u k : V) (hk : k ∈ missOut T u) : trigMax T z u k = 0 := by
    refine le_antisymm ?_ (zero_le_trigMax_kh T z u k)
    rw [trigMax_le_iff_kh]
    refine ⟨le_rfl, fun e he => ?_⟩
    have hne : e ≠ (a, b) := fun h => hnot_trig u k hk (h ▸ he)
    have hcond : ¬ (e.1 = a ∧ e.2 = b) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
    simp [z, hcond]
  have hb_comp : b ∈ compatOut T a :=
    mem_compatOut_kh.mpr ⟨hab_ne, (hT.2 a b hab_ne).mp hab⟩
  have hpay (u : V) : bilateralPayoff T w z u = if u = a then w b else 0 := by
    unfold bilateralPayoff
    have hneg : ∑ k ∈ missOut T u, w k * trigMax T z u k = 0 :=
      sum_eq_zero fun k hk => by rw [htrig_zero u k hk, mul_zero]
    rw [hneg, sub_zero]
    by_cases hua : u = a
    · subst hua
      simp only [↓reduceIte]
      rw [sum_eq_single b]
      · simp [z]
      · intro j _ hjb; simp [z, hjb]
      · intro hnot; exact (hnot hb_comp).elim
    · simp only [hua, ↓reduceIte]
      exact sum_eq_zero fun j _ => by simp [z, hua]
  have hle := hp.2.2 z hz
  simp_rw [hpay] at hle
  have hsum : ∑ v : V, p v * (if v = a then w b else 0) = p a * w b := by
    rw [sum_eq_single a (fun v _ hne => by simp [hne]) (fun h => (h (mem_univ a)).elim)]
    simp
  rw [hsum] at hle
  exact le_antisymm (nonpos_of_mul_nonpos_left hle (hw b)) (hp.1 a)

/-- **Carbon #4 Theorem 2.2 (Tournament Transitive Blowup Isomorphism & Equivalence):**
For any finite reflexive tournament `T` and positive integer weights `w : V → ℕ` (`∀ i, 0 < w i`),
the unweighted transitive blowup `T_hat = transBlowupTour T w` on `Σ i : V, Fin (w i)` is a
reflexive tournament such that:
1. Every `p_hat ∈ BilateralDual T_hat 1` vanishes on every non-sink copy `(i, a)` (`a.1 + 1 < w i`);
2. Lifting `p` onto the block sinks `(i, w i - 1)` is an exact bijection from `BilateralDual T w`
   onto `BilateralDual T_hat 1`;
3. Hence `(BilateralDual T_hat 1).Nonempty ↔ (BilateralDual T (fun i => (w i : ℝ))).Nonempty`. -/
theorem tournament_transitive_blowup_equiv [DecidableEq V] {T : V → V → Prop}
    (hT : IsTournament T) {w : V → ℕ} (hw : ∀ i, 0 < w i) :
    let That := transBlowupTour T w
    let one : (Σ i : V, Fin (w i)) → ℝ := fun _ => 1
    let wR : V → ℝ := fun i => (w i : ℝ)
    let sink (i : V) : Σ j : V, Fin (w j) := ⟨i, ⟨w i - 1, by have := hw i; omega⟩⟩
    let liftP (p : V → ℝ) : (Σ i : V, Fin (w i)) → ℝ :=
      fun x => if x.2.1 + 1 = w x.1 then p x.1 else 0
    let projP (pHat : (Σ i : V, Fin (w i)) → ℝ) : V → ℝ := fun i => pHat (sink i)
    IsTournament That ∧
    (∀ pHat ∈ BilateralDual That one, ∀ (i : V) (a : Fin (w i)), a.1 + 1 < w i → pHat ⟨i, a⟩ = 0) ∧
    (∀ p : V → ℝ, p ∈ BilateralDual T wR ↔ liftP p ∈ BilateralDual That one) ∧
    (∀ pHat ∈ BilateralDual That one, projP pHat ∈ BilateralDual T wR ∧ liftP (projP pHat) = pHat) ∧
    ((BilateralDual That one).Nonempty ↔ (BilateralDual T wR).Nonempty) := by
  intro That one wR sink liftP projP
  have hThat_tour : IsTournament That := by
    refine ⟨fun x => Or.inl ⟨rfl, le_rfl⟩, fun x y hxy => ?_⟩
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      have hab : a.1 ≠ b.1 := fun h => hxy (congrArg (Sigma.mk i) (Fin.ext h))
      simp only [That, transBlowupTour, ne_eq, not_true_eq_false, false_and, or_false, true_and]
      omega
    · have hji : j ≠ i := Ne.symm hij
      simp only [That, transBlowupTour, hij, hji, ne_eq, not_false_eq_true, false_and, false_or,
        true_and]
      exact hT.2 i j hij
  -- Part 1: Non-sink forcing via `tournament_zero_c3_arc_forces_zero`.
  have hnonsink : ∀ pHat ∈ BilateralDual That one,
      ∀ (i : V) (a : Fin (w i)), a.1 + 1 < w i → pHat ⟨i, a⟩ = 0 := by
    intro pHat hpHat i a ha
    let x : Σ j : V, Fin (w j) := ⟨i, a⟩
    let b : Σ j : V, Fin (w j) := sink i
    have hxb_ne : x ≠ b := by
      intro heq
      have hv : a.1 = w i - 1 := by
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        exact congrArg Fin.val h2
      omega
    have hxb : That x b := Or.inl ⟨rfl, by dsimp [x, b, sink]; omega⟩
    have hno3 : ∀ c : Σ j : V, Fin (w j), ¬ (That b c ∧ That c x) := by
      rintro ⟨k, r⟩ ⟨hbc, hcx⟩
      by_cases hik : i = k
      · subst hik
        rcases hbc with ⟨_, h1⟩ | ⟨hne, _⟩
        · rcases hcx with ⟨_, h2⟩ | ⟨hne, _⟩
          · dsimp [x, b, sink] at h1 h2; omega
          · exact hne rfl
        · exact hne rfl
      · have hki : k ≠ i := Ne.symm hik
        rcases hbc with ⟨he, _⟩ | ⟨_, h1⟩
        · exact hik he
        · rcases hcx with ⟨he, _⟩ | ⟨_, h2⟩
          · exact hki he
          · exact ((hT.2 i k hik).mp h1) h2
    exact tournament_zero_c3_arc_forces_zero hThat_tour (fun _ => zero_lt_one)
      hxb_ne hxb hno3 hpHat
  -- Helpers characterizing `compatOut` and `missOut` of `sink i`.
  let embI (i : V) : Fin (w i) ↪ (Σ j : V, Fin (w j)) :=
    ⟨fun a => ⟨i, a⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩
  have hcomp_sink (i : V) :
      compatOut That (sink i) =
        (compatOut T i).sigma (fun j => (univ : Finset (Fin (w j)))) := by
    ext ⟨j, b⟩
    simp only [mem_compatOut_kh, mem_sigma, mem_univ, and_true]
    by_cases hij : i = j
    · subst hij
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_not]
      intro _
      exact Or.inl ⟨rfl, by have := b.2; dsimp [sink]; omega⟩
    · have hji : j ≠ i := Ne.symm hij
      have hne_sig : sink i ≠ ⟨j, b⟩ := fun h => hij (congrArg Sigma.fst h)
      constructor
      · rintro ⟨_, hnot⟩
        exact ⟨hij, fun hTji => hnot (Or.inr ⟨hji, hTji⟩)⟩
      · rintro ⟨_, hnot⟩
        refine ⟨hne_sig, ?_⟩
        rintro (⟨heq, _⟩ | ⟨_, hTji⟩)
        · exact hji heq
        · exact hnot hTji
  have hmiss_sink_split (i : V) :
      missOut That (sink i) =
        (missOut T i).sigma (fun k => (univ : Finset (Fin (w k)))) ∪
        ((univ : Finset (Fin (w i))).filter (fun a => a.1 + 1 < w i)).map (embI i) := by
    ext ⟨k, c⟩
    simp only [mem_missOut_kh, mem_union, mem_sigma, mem_univ, and_true, true_and, mem_map,
      mem_filter]
    by_cases hik : i = k
    · subst hik
      simp only [ne_eq, not_true_eq_false, false_and, false_or]
      constructor
      · rintro ⟨_, hnot⟩
        refine ⟨c, ?_, rfl⟩
        by_contra hge
        apply hnot
        refine Or.inl ⟨rfl, ?_⟩
        dsimp [sink]
        omega
      · rintro ⟨a, ha, heq⟩
        have hca : a = c := eq_of_heq (Sigma.mk.inj heq).2
        subst hca
        refine ⟨fun h => ?_, ?_⟩
        · have hv : w i - 1 = a.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
          omega
        · rintro (⟨_, hle⟩ | ⟨hne, _⟩)
          · dsimp [sink] at hle; omega
          · exact hne rfl
    · have hne_sig : sink i ≠ ⟨k, c⟩ := fun h => hik (congrArg Sigma.fst h)
      constructor
      · rintro ⟨_, hnot⟩
        exact Or.inl ⟨hik, fun hTik => hnot (Or.inr ⟨hik, hTik⟩)⟩
      · rintro (⟨_, hnot⟩ | ⟨_, _, heq⟩)
        · refine ⟨hne_sig, ?_⟩
          rintro (⟨heq, _⟩ | ⟨_, hTik⟩)
          · exact hik heq
          · exact hnot hTik
        · exact (hik (congrArg Sigma.fst heq)).elim
  have hmiss_sink_disj (i : V) :
      Disjoint ((missOut T i).sigma (fun k => (univ : Finset (Fin (w k)))))
        (((univ : Finset (Fin (w i))).filter (fun a => a.1 + 1 < w i)).map (embI i)) := by
    refine disjoint_left.mpr fun ⟨k, c⟩ h1 h2 => ?_
    obtain ⟨_, _, heq⟩ := mem_map.mp h2
    have hik : i = k := congrArg Sigma.fst heq
    exact (mem_missOut_kh.mp (mem_sigma.mp h1).1).1 hik
  have hsum_lift (p : V → ℝ) (f : (Σ i : V, Fin (w i)) → ℝ) :
      ∑ x : Σ i : V, Fin (w i), liftP p x * f x = ∑ i : V, p i * f (sink i) := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (⟨w i - 1, by have := hw i; omega⟩ : Fin (w i))]
    · have h1 : w i - 1 + 1 = w i := by have := hw i; omega
      simp [liftP, sink, h1]
    · intro a _ hne
      have hne' : a.1 + 1 ≠ w i := fun h => hne (Fin.ext (by dsimp; omega))
      simp [liftP, hne']
    · intro h; exact (h (mem_univ _)).elim
  -- Forward lift: `p ∈ BilateralDual T wR → liftP p ∈ BilateralDual That one`.
  have hlift_mem : ∀ p, p ∈ BilateralDual T wR → liftP p ∈ BilateralDual That one := by
    intro p ⟨hp_nn, hp_sum, hp_pay⟩
    refine ⟨fun x => by dsimp only [liftP]; split_ifs <;> [exact hp_nn x.1; exact le_rfl], ?_, ?_⟩
    · have h1 := hsum_lift p (fun _ => 1)
      simp_rw [mul_one] at h1
      exact h1.trans hp_sum
    · intro zHat hzHat
      let z : V → V → ℝ := fun i j => (∑ b : Fin (w j), zHat (sink i) ⟨j, b⟩) / (w j : ℝ)
      have hwR_pos (i : V) : (0 : ℝ) < (w i : ℝ) := by exact_mod_cast hw i
      have hz : ∀ i j, 0 ≤ z i j ∧ z i j ≤ 1 := fun i j => by
        dsimp only [z]
        refine ⟨div_nonneg (sum_nonneg fun b _ => (hzHat _ _).1) (hwR_pos j).le, ?_⟩
        rw [div_le_one (hwR_pos j)]
        calc
          ∑ b : Fin (w j), zHat (sink i) ⟨j, b⟩ ≤ ∑ _b : Fin (w j), (1 : ℝ) :=
            sum_le_sum fun b _ => (hzHat _ _).2
          _ = (w j : ℝ) := by simp
      have hrow_le (i : V) : bilateralPayoff That one zHat (sink i) ≤ bilateralPayoff T wR z i := by
        unfold bilateralPayoff
        have hpos_eq : ∑ y ∈ compatOut That (sink i), one y * zHat (sink i) y =
            ∑ j ∈ compatOut T i, wR j * z i j := by
          rw [hcomp_sink i, sum_sigma]
          refine sum_congr rfl fun j _ => ?_
          simp only [one, one_mul, wR, z, mul_div_cancel₀ _ (hwR_pos j).ne']
        have hneg_ge : ∑ k ∈ missOut T i, wR k * trigMax T z i k ≤
            ∑ y ∈ missOut That (sink i), one y * trigMax That zHat (sink i) y := by
          rw [hmiss_sink_split i, sum_union (hmiss_sink_disj i), sum_sigma]
          have hrest_nn : 0 ≤ ∑ y ∈ ((univ : Finset (Fin (w i))).filter
              (fun a => a.1 + 1 < w i)).map (embI i),
              one y * trigMax That zHat (sink i) y :=
            sum_nonneg fun y _ => by simp only [one, one_mul]; exact zero_le_trigMax_kh _ _ _ _
          have hmain_le : ∑ k ∈ missOut T i, wR k * trigMax T z i k ≤
              ∑ k ∈ missOut T i,
                ∑ c : Fin (w k), one ⟨k, c⟩ * trigMax That zHat (sink i) ⟨k, c⟩ := by
            refine sum_le_sum fun k hk => ?_
            simp only [one, one_mul, wR]
            rw [← le_div_iff₀' (hwR_pos k), trigMax_le_iff_kh]
            refine ⟨div_nonneg (sum_nonneg fun c _ => zero_le_trigMax_kh _ _ _ _) (hwR_pos k).le,
              fun e he => ?_⟩
            rw [le_div_iff₀' (hwR_pos k)]
            obtain ⟨⟨hne_e, hnotTe⟩, ⟨rfl, hTiu⟩ | ⟨rfl, hTek⟩⟩ := mem_bilateralTriggers_kh.mp he
            · -- Type 1 trigger `e = (u, k)` with `u ≠ k`, `¬ T k u`, `T i u`.
              dsimp only [z]
              rw [mul_div_cancel₀ _ (hwR_pos e.2).ne']
              refine sum_le_sum fun c _ => ?_
              have htrig : (sink e.1, (⟨e.2, c⟩ : Σ j : V, Fin (w j))) ∈
                  bilateralTriggers That (sink i) ⟨e.2, c⟩ := by
                refine mem_bilateralTriggers_kh.mpr ⟨⟨fun h => hne_e (congrArg Sigma.fst h), ?_⟩,
                  Or.inl ⟨rfl, ?_⟩⟩
                · rintro (⟨heq, _⟩ | ⟨_, hT⟩)
                  · exact hne_e heq.symm
                  · exact hnotTe hT
                · by_cases hi1 : i = e.1
                  · subst hi1; exact hThat_tour.1 _
                  · exact Or.inr ⟨hi1, hTiu⟩
              exact le_trigMax_kh htrig
            · -- Type 2 trigger `e = (i, j)` with `i ≠ j`, `¬ T j i`, `T j k`.
              obtain ⟨hik, hnotTik⟩ := mem_missOut_kh.mp hk
              have hTki : T k e.1 := by have := hT.2 e.1 k hik; tauto
              have hjk_ne : e.2 ≠ k := fun h => hnotTe (h ▸ hTki)
              have hle_c (c : Fin (w k)) : z e.1 e.2 ≤ trigMax That zHat (sink e.1) ⟨k, c⟩ := by
                dsimp only [z]
                rw [div_le_iff₀ (hwR_pos e.2)]
                calc
                  ∑ b : Fin (w e.2), zHat (sink e.1) ⟨e.2, b⟩
                      ≤ ∑ _b : Fin (w e.2), trigMax That zHat (sink e.1) ⟨k, c⟩ := by
                        refine sum_le_sum fun b _ => ?_
                        have htrig : (sink e.1, (⟨e.2, b⟩ : Σ j : V, Fin (w j))) ∈
                            bilateralTriggers That (sink e.1) ⟨k, c⟩ := by
                          refine mem_bilateralTriggers_kh.mpr
                            ⟨⟨fun h => hne_e (congrArg Sigma.fst h), ?_⟩, Or.inr ⟨rfl, ?_⟩⟩
                          · rintro (⟨heq, _⟩ | ⟨_, hT⟩)
                            · exact hne_e heq.symm
                            · exact hnotTe hT
                          · exact Or.inr ⟨hjk_ne, hTek⟩
                        exact le_trigMax_kh htrig
                  _ = trigMax That zHat (sink e.1) ⟨k, c⟩ * (w e.2 : ℝ) := by
                        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
              calc
                (w k : ℝ) * z e.1 e.2 = ∑ _c : Fin (w k), z e.1 e.2 := by
                  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ ≤ ∑ c : Fin (w k), trigMax That zHat (sink e.1) ⟨k, c⟩ :=
                  sum_le_sum fun c _ => hle_c c
          linarith
        linarith
      rw [hsum_lift]
      calc
        ∑ i : V, p i * bilateralPayoff That one zHat (sink i)
            ≤ ∑ i : V, p i * bilateralPayoff T wR z i :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_le i) (hp_nn i)
        _ ≤ 0 := hp_pay z hz
  -- Backward projection: `pHat ∈ BilateralDual That one → projP pHat ∈ BilateralDual T wR`.
  have hproj_mem : ∀ pHat ∈ BilateralDual That one,
      projP pHat ∈ BilateralDual T wR ∧ liftP (projP pHat) = pHat := by
    intro pHat hpHat
    have hlift_eq : liftP (projP pHat) = pHat := by
      funext ⟨i, a⟩
      dsimp only [liftP, projP, sink]
      split_ifs with hlast
      · congr 1
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp; omega)))
      · symm
        exact hnonsink pHat hpHat i a (by have := a.2; omega)
    refine ⟨⟨fun i => hpHat.1 (sink i), ?_, ?_⟩, hlift_eq⟩
    · have h1 := hsum_lift (projP pHat) (fun _ => 1)
      rw [hlift_eq] at h1
      simp_rw [mul_one] at h1
      exact h1.symm.trans hpHat.2.1
    · intro z hz
      let zHat : (Σ i : V, Fin (w i)) → (Σ i : V, Fin (w i)) → ℝ :=
        fun x y => if x.1 = y.1 then 0 else z x.1 y.1
      have hzHat : ∀ x y, 0 ≤ zHat x y ∧ zHat x y ≤ 1 := fun x y => by
        dsimp only [zHat]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact hz x.1 y.1
      have hrow_ge (i : V) : bilateralPayoff T wR z i ≤ bilateralPayoff That one zHat (sink i) := by
        unfold bilateralPayoff
        have hpos_eq : ∑ y ∈ compatOut That (sink i), one y * zHat (sink i) y =
            ∑ j ∈ compatOut T i, wR j * z i j := by
          rw [hcomp_sink i, sum_sigma]
          refine sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (mem_compatOut_kh.mp hj).1
          simp only [one, one_mul, zHat, sink, hij, ↓reduceIte, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul, wR]
        have hneg_le : ∑ y ∈ missOut That (sink i), one y * trigMax That zHat (sink i) y ≤
            ∑ k ∈ missOut T i, wR k * trigMax T z i k := by
          rw [hmiss_sink_split i, sum_union (hmiss_sink_disj i), sum_sigma]
          have hint_zero : ∑ y ∈ ((univ : Finset (Fin (w i))).filter
              (fun a => a.1 + 1 < w i)).map (embI i),
              one y * trigMax That zHat (sink i) y = 0 := by
            refine sum_eq_zero fun y hy => ?_
            obtain ⟨a, ha, rfl⟩ := mem_map.mp hy
            have ha_lt : a.1 + 1 < w i := (mem_filter.mp ha).2
            simp only [one, one_mul]
            refine le_antisymm ?_ (zero_le_trigMax_kh _ _ _ _)
            rw [trigMax_le_iff_kh]
            refine ⟨le_rfl, fun ⟨x₁, x₂⟩ he => ?_⟩
            by_cases h12 : x₁.1 = x₂.1
            · simp [zHat, h12]
            · obtain ⟨⟨_, hnotT21⟩, ⟨hx2, hTx1⟩ | ⟨hx1, hTx2⟩⟩ := mem_bilateralTriggers_kh.mp he
              · subst hx2
                have hi1 : i ≠ x₁.1 := Ne.symm h12
                rcases hTx1 with ⟨heq, _⟩ | ⟨_, hT1⟩
                · exact (hi1 heq).elim
                · exact (hnotT21 (Or.inr ⟨hi1, hT1⟩)).elim
              · subst hx1
                have h2i : x₂.1 ≠ i := Ne.symm h12
                rcases hTx2 with ⟨heq, _⟩ | ⟨_, hT2⟩
                · exact (h2i heq).elim
                · exact (hnotT21 (Or.inr ⟨h2i, hT2⟩)).elim
          rw [hint_zero, add_zero]
          refine sum_le_sum fun k hk => ?_
          obtain ⟨hik, hnotTik⟩ := mem_missOut_kh.mp hk
          have hTki : T k i := by have := hT.2 i k hik; tauto
          calc
            ∑ c : Fin (w k), one ⟨k, c⟩ * trigMax That zHat (sink i) ⟨k, c⟩
                ≤ ∑ _c : Fin (w k), trigMax T z i k := by
                  refine sum_le_sum fun c _ => ?_
                  simp only [one, one_mul]
                  rw [trigMax_le_iff_kh]
                  refine ⟨zero_le_trigMax_kh T z i k, fun ⟨x₁, x₂⟩ he => ?_⟩
                  by_cases h12 : x₁.1 = x₂.1
                  · simp only [zHat, h12, ↓reduceIte]; exact zero_le_trigMax_kh T z i k
                  · simp only [zHat, h12, ↓reduceIte]
                    obtain ⟨⟨_, hnotT21⟩, ⟨hx2, hTx1⟩ | ⟨hx1, hTx2⟩⟩ := mem_bilateralTriggers_kh.mp he
                    · have hnotT : ¬ T x₂.1 x₁.1 := fun hT => hnotT21 (Or.inr ⟨Ne.symm h12, hT⟩)
                      have hx2k : x₂.1 = k := congrArg Sigma.fst hx2
                      have hTix1 : T i x₁.1 := by
                        rcases hTx1 with ⟨heq, _⟩ | ⟨_, hT1⟩
                        · exact heq ▸ hT.1 i
                        · exact hT1
                      have htrig : (x₁.1, x₂.1) ∈ bilateralTriggers T i k :=
                        mem_bilateralTriggers_kh.mpr ⟨⟨h12, hnotT⟩, Or.inl ⟨hx2k, hTix1⟩⟩
                      exact le_trigMax_kh htrig
                    · have hnotT : ¬ T x₂.1 x₁.1 := fun hT => hnotT21 (Or.inr ⟨Ne.symm h12, hT⟩)
                      have hx1i : x₁.1 = i := congrArg Sigma.fst hx1
                      have hTx2k : T x₂.1 k := by
                        rcases hTx2 with ⟨heq, _⟩ | ⟨_, hT2⟩
                        · exact (hnotT (hx1i.symm ▸ heq.symm ▸ hTki)).elim
                        · exact hT2
                      have htrig : (x₁.1, x₂.1) ∈ bilateralTriggers T i k :=
                        mem_bilateralTriggers_kh.mpr ⟨⟨h12, hnotT⟩, Or.inr ⟨hx1i, hTx2k⟩⟩
                      exact le_trigMax_kh htrig
            _ = wR k * trigMax T z i k := by
                  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hle_hat := hpHat.2.2 zHat hzHat
      rw [← hlift_eq, hsum_lift] at hle_hat
      calc
        ∑ i : V, projP pHat i * bilateralPayoff T wR z i
            ≤ ∑ i : V, projP pHat i * bilateralPayoff That one zHat (sink i) :=
              sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_ge i) (hpHat.1 (sink i))
        _ ≤ 0 := hle_hat
  have hiff_lift : ∀ p : V → ℝ, p ∈ BilateralDual T wR ↔ liftP p ∈ BilateralDual That one := by
    intro p
    refine ⟨hlift_mem p, fun hlp => ?_⟩
    have hproj := (hproj_mem (liftP p) hlp).1
    have heq : projP (liftP p) = p := by
      funext i
      have h1 : w i - 1 + 1 = w i := by have := hw i; omega
      simp [projP, liftP, sink, h1]
    rwa [heq] at hproj
  refine ⟨hThat_tour, hnonsink, hiff_lift, hproj_mem, ?_⟩
  exact ⟨fun ⟨pHat, hpHat⟩ => ⟨projP pHat, (hproj_mem pHat hpHat).1⟩,
    fun ⟨p, hp⟩ => ⟨liftP p, hlift_mem p hp⟩⟩

end TournamentBlowup


/-! ## Section 4: Unnested 4-Relation Compatibility Equivalence -/

section UnnestedFourRelation

variable {V : Type} [Fintype V]

/-- 2-level nested flag compatibility inequality on `V`: for every reflexive `A` and nested
reflexive `B₁ ⊆ B₂` with `A ∩ B₂ᵀ = Δ`, some vertex satisfies
`2 |A(i)| + |B₁(i)| + |B₂(i)| ≤ |(AB₁ ∪ B₁A)(i)| + |(AB₂ ∪ B₂A)(i)| + 2`. -/
def NestedFlagIneq (V : Type) [Fintype V] : Prop :=
  ∀ (A B₁ B₂ : V → V → Prop),
    (∀ i, A i i) → (∀ i, B₁ i i) → (∀ i, B₂ i i) →
    (∀ i j, B₁ i j → B₂ i j) →
    (∀ i j, A i j → B₂ j i → i = j) →
    ∃ i : V,
      2 * (relSet A i).card + (relSet B₁ i).card + (relSet B₂ i).card ≤
        (relSet (CRel A B₁) i).card + (relSet (CRel A B₂) i).card + 2

/-- Unnested 4-relation compatibility inequality on `V`: for arbitrary reflexive
`(A₁, A₂, B₁, B₂)` with `(A₁ ∪ A₂) ∩ (B₁ ∪ B₂)ᵀ = Δ` (no inclusion between `A₁, A₂` or
`B₁, B₂`), some vertex satisfies
`|A₁(i)| + |A₂(i)| + |B₁(i)| + |B₂(i)| ≤ |C₁(i)| + |C₂(i)| + 2`. -/
def UnnestedFourRelIneq (V : Type) [Fintype V] : Prop :=
  ∀ (A₁ A₂ B₁ B₂ : V → V → Prop),
    (∀ i, A₁ i i) → (∀ i, A₂ i i) → (∀ i, B₁ i i) → (∀ i, B₂ i i) →
    (∀ i j, (A₁ i j ∨ A₂ i j) → (B₁ j i ∨ B₂ j i) → i = j) →
    ∃ i : V,
      (relSet A₁ i).card + (relSet A₂ i).card + (relSet B₁ i).card + (relSet B₂ i).card ≤
        (relSet (CRel (fun x y => A₁ x y ∨ A₂ x y) B₁) i).card +
        (relSet (CRel (fun x y => A₁ x y ∨ A₂ x y) (fun x y => B₁ x y ∨ B₂ x y)) i).card + 2

/-- **Unnested 4-Relation Compatibility Equivalence:**
The 2-level nested flag compatibility inequality is logically equivalent to the unnested
4-relation compatibility inequality with unit deletion weight on all four slot relations. -/
theorem unnested_four_relation_iff_nested_flag (V : Type) [Fintype V] :
    UnnestedFourRelIneq V ↔ NestedFlagIneq V := by
  classical
  constructor
  · intro hU A B₁ B₂ hA hB₁ hB₂ hsub hanti
    have hanti' : ∀ i j, (A i j ∨ A i j) → (B₁ j i ∨ B₂ j i) → i = j := fun i j ha hb =>
      hanti i j (ha.elim id id) (hb.elim (hsub j i) id)
    obtain ⟨i, hi⟩ := hU A A B₁ B₂ hA hA hB₁ hB₂ hanti'
    have hAor : (fun x y => A x y ∨ A x y) = A := by ext x y; simp
    have hBor : (fun x y => B₁ x y ∨ B₂ x y) = B₂ := by
      ext x y; exact ⟨fun h => h.elim (hsub x y) id, Or.inr⟩
    rw [hAor, hBor] at hi
    exact ⟨i, by omega⟩
  · intro hN A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ hanti
    let At : V → V → Prop := fun x y => A₁ x y ∨ A₂ x y
    let Bt₁ : V → V → Prop := fun x y => B₁ x y ∧ B₂ x y
    let Bt₂ : V → V → Prop := fun x y => B₁ x y ∨ B₂ x y
    obtain ⟨i, hi⟩ := hN At Bt₁ Bt₂
      (fun x => Or.inl (hA₁ x))
      (fun x => ⟨hB₁ x, hB₂ x⟩)
      (fun x => Or.inl (hB₁ x))
      (fun _ _ h => Or.inl h.1)
      hanti
    have hA1_le : (relSet A₁ i).card ≤ (relSet At i).card :=
      card_le_card (relSet_mono (fun _ _ h => Or.inl h) i)
    have hA2_le : (relSet A₂ i).card ≤ (relSet At i).card :=
      card_le_card (relSet_mono (fun _ _ h => Or.inr h) i)
    have hB_union : relSet Bt₂ i = relSet B₁ i ∪ relSet B₂ i := by
      ext y; simp [mem_relSet, Bt₂]
    have hB_inter : relSet Bt₁ i = relSet B₁ i ∩ relSet B₂ i := by
      ext y; simp [mem_relSet, Bt₁]
    have hB_eq : (relSet B₁ i).card + (relSet B₂ i).card =
        (relSet Bt₁ i).card + (relSet Bt₂ i).card := by
      rw [hB_inter, hB_union, add_comm (relSet B₁ i ∩ relSet B₂ i).card, card_union_add_card_inter]
    have hC1_le : (relSet (CRel At Bt₁) i).card ≤ (relSet (CRel At B₁) i).card := by
      refine card_le_card (relSet_mono (fun x y h => ?_) i)
      rcases h with ⟨z, hxz, hzy⟩ | ⟨z, hxz, hzy⟩
      · exact Or.inl ⟨z, hxz, hzy.1⟩
      · exact Or.inr ⟨z, hxz.1, hzy⟩
    dsimp only [At, Bt₂] at hi hA1_le hA2_le hB_eq hC1_le
    exact ⟨i, by omega⟩

end UnnestedFourRelation


/-! ## Kernel Axiom Audit -/

section AxiomAudit

/-- info: 'DATG.Core.BilateralPolarization.potential_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potential_difference

/-- info: 'DATG.Core.BilateralPolarization.crossCompatible_inf_sup' depends on axioms: [propext] -/
#guard_msgs in #print axioms crossCompatible_inf_sup

/-- info: 'DATG.Core.BilateralPolarization.crossCompatible_phi_submodular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms crossCompatible_phi_submodular

/-- info: 'DATG.Core.BilateralPolarization.crossCompatible_residual_selfMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms crossCompatible_residual_selfMap

/-- info: 'DATG.Core.BilateralPolarization.crossCompatible_leftResidual_selfMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms crossCompatible_leftResidual_selfMap

/-- info: 'DATG.Core.BilateralPolarization.exists_canonical_extreme_minimizers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms exists_canonical_extreme_minimizers

/-- info: 'DATG.Core.BilateralPolarization.crossRes_tight_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crossRes_tight_rows

/-- info: 'DATG.Core.BilateralPolarization.fractional_min_half_crossCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms fractional_min_half_crossCompatible

/-- info: 'DATG.Core.BilateralPolarization.admissible_fractional_opt_iff_upward_downward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms admissible_fractional_opt_iff_upward_downward

/-- info: 'DATG.Core.BilateralPolarization.dual_gap_eq_sum_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dual_gap_eq_sum_charges

/-- info: 'DATG.Core.BilateralPolarization.zero_charge_implies_integral_opt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms zero_charge_implies_integral_opt

/-- info: 'DATG.Core.BilateralPolarization.conflict_cycle_zero_interference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms conflict_cycle_zero_interference

/-- info: 'DATG.Core.BilateralPolarization.conflict_cycle_bypass_necessity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms conflict_cycle_bypass_necessity

/-- info: 'DATG.Core.BilateralPolarization.kleeneGalois_step_preorder' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms kleeneGalois_step_preorder

/-- info: 'DATG.Core.BilateralPolarization.kleeneGalois_lfp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kleeneGalois_lfp

/-- info: 'DATG.Core.BilateralPolarization.dualKleene_rooted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dualKleene_rooted

/-- info: 'DATG.Core.BilateralPolarization.kleeneGalois_arc_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kleeneGalois_arc_shift

/-- info: 'DATG.Core.BilateralPolarization.comonotonic_nested_flag_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms comonotonic_nested_flag_exact

/-- info: 'DATG.Core.BilateralPolarization.comonotonic_jensen_dominance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms comonotonic_jensen_dominance

/-- info: 'DATG.Core.BilateralPolarization.digon_absent_from_bilateralPayoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms digon_absent_from_bilateralPayoff

/-- info: 'DATG.Core.BilateralPolarization.d1_sink_scc_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d1_sink_scc_reduction

/-- info: 'DATG.Core.BilateralPolarization.tournament_zero_c3_arc_forces_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tournament_zero_c3_arc_forces_zero

/-- info: 'DATG.Core.BilateralPolarization.tournament_transitive_blowup_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms tournament_transitive_blowup_equiv

/-- info: 'DATG.Core.BilateralPolarization.unnested_four_relation_iff_nested_flag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms unnested_four_relation_iff_nested_flag

end AxiomAudit

end

end DATG.Core.BilateralPolarization

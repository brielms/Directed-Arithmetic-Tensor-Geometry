/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SymplecticChannels
import DATG.Core.RelationTransversals
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Core.DistanceChannel — General-`q` Distance-Channel System, Generic Surjectivity & Tight Circulant Obstruction

Pure directed-graph and multichannel symplectic engine linking directed distance balls (`QFree D q`)
to the multichannel symplectic framework (`DATG.Core.SymplecticChannels`):

1. **General-`q` Distance-Channel System & Exact Shell Excess (`distance_channel_excess`, `Section 1`):**
   For any `QFree D q` digraph (`q ≥ 3`, `r = q - 1`) and any field `F`:
   - `X` has odd blocks supported on `A_1` and even block `j` (`1 ≤ j ≤ r`) supported on `A_j`;
   - `P^a, E^a` (`1 ≤ a ≤ r`) have odd block `j` supported on `B_{a+1-j}` (empty if `j > a + 1`)
     and even blocks supported on `B_a`;
   - `Z_a` has support `A_{a+1}` (`1 ≤ a ≤ r`, so `Z_r = A_q`).
   Proves `X` is isotropic, row-projection closed, and has zero odd diagonals; proves
   `[P^a, X] ⊆ Z_a` and `[X, E^a] ⊆ Z_a`; and proves the exact row-wise dimension excess identity
   `dim X_i + |A_q(i)| = ∑_a dim (Z_a)_i + q * d_1(i)`.
2. **Arc-Minimal Shell Failure & Simultaneous Generic Surjectivity (`minimal_shell_generic_surjective`, `Section 2`):**
   At any arc-minimal shell failure (`∀ i, |A_q(i)| < q * d_1(i)`), proves
   `∀ S ⊂ O(i), q * |S| ≤ |B_{q-1}[S]|` and constructs a nonzero multivariate polynomial
   (the product of full matched row minors) over any infinite field `F` whose nonvanishing implies
   simultaneous surjectivity of `Φ`.
3. **All-`q ≥ 3, d ≥ 1` Tight Circulant Obstruction (`interval_first_channel_injective`, `Section 3`):**
   On the tight interval circulant `C_{qd+1}(1, ..., d)` over any field `F`, exhibits explicit
   supported tuples `E^a` for which `Φ` is bijective while the linear system `[P^1, E^a] = 0`
   (`∀ a`) forces `P^1 = 0` in the restricted first-channel support pattern.
-/

open Finset Matrix
open scoped BigOperators Classical Matrix

namespace DATG.Core.DistanceChannel

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.LayeredGirth
open DATG.Core.SymplecticChannels

/-! ## Section 1: Distance-Channel System & Exact Shell Excess -/

section DistanceChannelSystem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positive-distance reachability pattern `A_k`: `i ≠ j` and `ReachLe D k i j`. -/
def posReach (D : Digraph V) (k : ℕ) (i j : V) : Prop :=
  i ≠ j ∧ ReachLe D k i j

omit [Fintype V] [DecidableEq V] in
lemma posReach_zero (D : Digraph V) (i j : V) : ¬ posReach D 0 i j := by
  rintro ⟨hne, m, hm, hw⟩
  have hm0 : m = 0 := by omega
  subst hm0
  exact hne hw

omit [Fintype V] [DecidableEq V] in
lemma posReach_one_iff (D : Digraph V) (i j : V) : posReach D 1 i j ↔ D.adj i j := by
  unfold posReach
  rw [reachLe_one_iff]
  constructor
  · rintro ⟨hne, rfl | hadj⟩
    · exact (hne rfl).elim
    · exact hadj
  · intro hadj
    exact ⟨fun h => D.loopless i (h ▸ hadj), Or.inr hadj⟩

omit [Fintype V] [DecidableEq V] in
lemma posReach_mono {D : Digraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {i j : V}
    (h : posReach D k₁ i j) : posReach D k₂ i j := by
  rcases h with ⟨hne, m, hm, hw⟩
  exact ⟨hne, m, by omega, hw⟩

lemma mem_outBall_sdiff_iff (D : Digraph V) (k : ℕ) (i j : V) :
    j ∈ outBall D i k \ {i} ↔ posReach D k i j := by
  simp only [Finset.mem_sdiff, mem_outBall, dirDist_le_coe_iff, Finset.mem_singleton, posReach]
  exact ⟨fun ⟨hr, hne⟩ => ⟨Ne.symm hne, hr⟩, fun ⟨hne, hr⟩ => ⟨hr, Ne.symm hne⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma posReach_trans_reachLe {D : Digraph V} {q k₁ k₂ : ℕ} (hQ : QFree D q)
    (hk : k₁ + k₂ ≤ q) {i u j : V}
    (h1 : posReach D k₁ i u) (h2 : ReachLe D k₂ u j) :
    posReach D (k₁ + k₂) i j := by
  rcases h1 with ⟨hne, m₁, hm₁, hw₁⟩
  rcases h2 with ⟨m₂, hm₂, hw₂⟩
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra h0; have : m₁ = 0 := by omega
    subst this; exact hne hw₁
  refine ⟨fun hEq => ?_, m₁ + m₂, by omega, reachIn_trans hw₁ hw₂⟩
  subst hEq
  exact hQ (m₁ + m₂) (by omega) (by omega) ⟨i, reachIn_trans hw₁ hw₂⟩

omit [Fintype V] [DecidableEq V] in
lemma reachLe_trans_posReach {D : Digraph V} {q k₁ k₂ : ℕ} (hQ : QFree D q)
    (hk : k₁ + k₂ ≤ q) {i u j : V}
    (h1 : ReachLe D k₁ i u) (h2 : posReach D k₂ u j) :
    posReach D (k₁ + k₂) i j := by
  rcases h1 with ⟨m₁, hm₁, hw₁⟩
  rcases h2 with ⟨hne, m₂, hm₂, hw₂⟩
  have hm₂_pos : 1 ≤ m₂ := by
    by_contra h0; have : m₂ = 0 := by omega
    subst this; exact hne hw₂
  refine ⟨fun hEq => ?_, m₁ + m₂, by omega, reachIn_trans hw₁ hw₂⟩
  subst hEq
  exact hQ (m₁ + m₂) (by omega) (by omega) ⟨i, reachIn_trans hw₁ hw₂⟩

/-- Target coordinate pattern `Z_a = A_{a+2}` (`0 ≤ a < q - 1`, so last channel is `A_q`). -/
def distChanZPat (D : Digraph V) (q : ℕ) (a : Fin (q - 1)) : V → V → Prop :=
  posReach D (a.val + 2)

/-- Target channel subspace `Z_a = coordMatSubspace F (A_{a+2})`. -/
def distChanZ (D : Digraph V) (q : ℕ) (F : Type*) [Field F] (a : Fin (q - 1)) :
    Submodule F (Matrix V V F) :=
  coordMatSubspace F (distChanZPat D q a)

/-- Odd-block pattern for channel tuple `a` at block `j`: `B_{a+1-j}` when `j ≤ a + 1`, else empty. -/
def distChanPEOddPat (D : Digraph V) (q : ℕ) (a j : Fin (q - 1)) (i k : V) : Prop :=
  j.val ≤ a.val + 1 ∧ ReachLe D (a.val + 1 - j.val) i k

/-- Even-block pattern for channel tuple `a`: `B_{a+1}`. -/
def distChanPEEvenPat (D : Digraph V) (q : ℕ) (a : Fin (q - 1)) (i k : V) : Prop :=
  ReachLe D (a.val + 1) i k

/-- Single-tuple support predicate for channel `a` (`P^a` or `E^a`). -/
def IsDistChanTupleSupported {R : Type*} [Zero R] (D : Digraph V) (q : ℕ)
    (a : Fin (q - 1)) (M : ChanVec V (q - 1) R) : Prop :=
  ∀ j : Fin (q - 1),
    (∀ i k : V, ¬ distChanPEOddPat D q a j i k → (M j).1 i k = 0) ∧
    (∀ i k : V, ¬ distChanPEEvenPat D q a i k → (M j).2 i k = 0)

/-- Full support predicate for a tuple family `M : Fin (q - 1) → ChanVec V (q - 1) R`. -/
def IsDistChanPESupported {R : Type*} [Zero R] (D : Digraph V) (q : ℕ)
    (M : Fin (q - 1) → ChanVec V (q - 1) R) : Prop :=
  ∀ a : Fin (q - 1), IsDistChanTupleSupported D q a (M a)

/-- Ambient input subspace `X` for the distance-channel system:
odd block `j` supported on `A_1`, even block `j` supported on `A_{j+1}`. -/
def distChanX (D : Digraph V) (q : ℕ) (F : Type*) [Field F] :
    Submodule F (ChanVec V (q - 1) F) where
  carrier := {x | ∀ j : Fin (q - 1),
    (∀ i k : V, ¬ posReach D 1 i k → (x j).1 i k = 0) ∧
    (∀ i k : V, ¬ posReach D (j.val + 1) i k → (x j).2 i k = 0)}
  add_mem' hx hy j := ⟨fun i k h => by simp [(hx j).1 i k h, (hy j).1 i k h],
    fun i k h => by simp [(hx j).2 i k h, (hy j).2 i k h]⟩
  zero_mem' _ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c x hx j := ⟨fun i k h => by simp [(hx j).1 i k h],
    fun i k h => by simp [(hx j).2 i k h]⟩

/-- Row-`i` subspace of a channel subspace `X`. -/
def rowChanSubspace {r : ℕ} {F : Type*} [Field F]
    (X : Submodule F (ChanVec V r F)) (i : V) : Submodule F (ChanVec V r F) where
  carrier := {x | x ∈ X ∧ ∀ u : V, u ≠ i → ∀ j : Fin r, ∀ k : V, (x j).1 u k = 0 ∧ (x j).2 u k = 0}
  add_mem' ha hb := ⟨X.add_mem ha.1 hb.1, fun u hu j k =>
    ⟨by simp [(ha.2 u hu j k).1, (hb.2 u hu j k).1], by simp [(ha.2 u hu j k).2, (hb.2 u hu j k).2]⟩⟩
  zero_mem' := ⟨X.zero_mem, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  smul_mem' c x hx := ⟨X.smul_mem c hx.1, fun u hu j k =>
    ⟨by simp [(hx.2 u hu j k).1], by simp [(hx.2 u hu j k).2]⟩⟩

/-- Row-`i` subspace of a matrix subspace `Z`. -/
def rowMatSubspace {F : Type*} [Field F]
    (Z : Submodule F (Matrix V V F)) (i : V) : Submodule F (Matrix V V F) where
  carrier := {M | M ∈ Z ∧ ∀ u : V, u ≠ i → ∀ k : V, M u k = 0}
  add_mem' ha hb := ⟨Z.add_mem ha.1 hb.1, fun u hu k => by simp [ha.2 u hu k, hb.2 u hu k]⟩
  zero_mem' := ⟨Z.zero_mem, fun _ _ _ => rfl⟩
  smul_mem' c M hM := ⟨Z.smul_mem c hM.1, fun u hu k => by simp [hM.2 u hu k]⟩

omit [Fintype V] in
lemma distChanX_rowProj {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    (i : V) {x : ChanVec V (q - 1) F} (hx : x ∈ distChanX D q F) :
    rowProjChan i x ∈ distChanX D q F := by
  intro j
  constructor
  · intro u k hnot; dsimp [rowProjChan, rowProjMat]
    split_ifs; exact (hx j).1 u k hnot; rfl
  · intro u k hnot; dsimp [rowProjChan, rowProjMat]
    split_ifs; exact (hx j).2 u k hnot; rfl

omit [Fintype V] [DecidableEq V] in
lemma distChanX_zero_odd_diag {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    {x : ChanVec V (q - 1) F} (hx : x ∈ distChanX D q F) (j : Fin (q - 1)) (i : V) :
    (x j).1 i i = 0 :=
  (hx j).1 i i (fun h => h.1 rfl)

lemma distChanX_isIsotropic {D : Digraph V} {q : ℕ} (hQ : QFree D q) (F : Type*) [Field F] :
    IsIsotropic (distChanX D q F) := by
  intro x hx y hy
  simp only [chanSymp_apply, chanBracket, Matrix.trace_sum, Matrix.trace_sub]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ht1 : ((x j).1 * (y j).2).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : posReach D 1 i u
    · have h2 : ¬ posReach D (j.val + 1) u i := by
        intro h2
        have hp := posReach_trans_reachLe hQ (by omega : 1 + (j.val + 1) ≤ q) h1 h2.2
        exact hp.1 rfl
      rw [(hy j).2 u i h2, mul_zero]
    · rw [(hx j).1 i u h1, zero_mul]
  have ht2 : ((x j).2 * (y j).1).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : posReach D (j.val + 1) i u
    · have h2 : ¬ posReach D 1 u i := by
        intro h2
        have hp := posReach_trans_reachLe hQ (by omega : (j.val + 1) + 1 ≤ q) h1 h2.2
        exact hp.1 rfl
      rw [(hy j).1 u i h2, mul_zero]
    · rw [(hx j).2 i u h1, zero_mul]
  rw [ht1, ht2, sub_self]

omit [DecidableEq V] in
lemma distChan_bracket_P_X {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    (hQ : QFree D q) {P : Fin (q - 1) → ChanVec V (q - 1) F}
    (hP : IsDistChanPESupported D q P) (a : Fin (q - 1))
    {x : ChanVec V (q - 1) F} (hx : x ∈ distChanX D q F) :
    chanBracket (P a) x ∈ distChanZ D q F a := by
  intro i k hnot
  simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ht1 : ∑ u : V, (P a j).1 i u * (x j).2 u k = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : distChanPEOddPat D q a j i u
    · have hjle : j.val ≤ a.val + 1 := h1.1
      have h2 : ¬ posReach D (j.val + 1) u k := by
        intro h2
        have hlen : (a.val + 1 - j.val) + (j.val + 1) = a.val + 2 := by omega
        have hp := reachLe_trans_posReach hQ (by omega : (a.val + 1 - j.val) + (j.val + 1) ≤ q)
          h1.2 h2
        rw [hlen] at hp
        exact hnot hp
      rw [(hx j).2 u k h2, mul_zero]
    · rw [(hP a j).1 i u h1, zero_mul]
  have ht2 : ∑ u : V, (P a j).2 i u * (x j).1 u k = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : distChanPEEvenPat D q a i u
    · have h2 : ¬ posReach D 1 u k := by
        intro h2
        have hp := reachLe_trans_posReach hQ (by omega : (a.val + 1) + 1 ≤ q) h1 h2
        exact hnot hp
      rw [(hx j).1 u k h2, mul_zero]
    · rw [(hP a j).2 i u h1, zero_mul]
  rw [ht1, ht2, sub_self]

omit [DecidableEq V] in
lemma distChan_bracket_X_E {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    (hQ : QFree D q) {E : Fin (q - 1) → ChanVec V (q - 1) F}
    (hE : IsDistChanPESupported D q E) (a : Fin (q - 1))
    {x : ChanVec V (q - 1) F} (hx : x ∈ distChanX D q F) :
    chanBracket x (E a) ∈ distChanZ D q F a := by
  intro i k hnot
  simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ht1 : ∑ u : V, (x j).1 i u * (E a j).2 u k = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : posReach D 1 i u
    · have h2 : ¬ distChanPEEvenPat D q a u k := by
        intro h2
        have hp := posReach_trans_reachLe hQ (by omega : 1 + (a.val + 1) ≤ q) h1 h2
        have hlen : 1 + (a.val + 1) = a.val + 2 := by omega
        rw [hlen] at hp
        exact hnot hp
      rw [(hE a j).2 u k h2, mul_zero]
    · rw [(hx j).1 i u h1, zero_mul]
  have ht2 : ∑ u : V, (x j).2 i u * (E a j).1 u k = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : posReach D (j.val + 1) i u
    · have h2 : ¬ distChanPEOddPat D q a j u k := by
        intro h2
        have hjle : j.val ≤ a.val + 1 := h2.1
        have hp := posReach_trans_reachLe hQ (by omega : (j.val + 1) + (a.val + 1 - j.val) ≤ q)
          h1 h2.2
        have hlen : (j.val + 1) + (a.val + 1 - j.val) = a.val + 2 := by omega
        rw [hlen] at hp
        exact hnot hp
      rw [(hE a j).1 u k h2, mul_zero]
    · rw [(hx j).2 i u h1, zero_mul]
  rw [ht1, ht2, sub_self]

omit [DecidableEq V] in
lemma distChan_bracket_X_X_last {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    (hq : 3 ≤ q) (hQ : QFree D q)
    {x y : ChanVec V (q - 1) F} (hx : x ∈ distChanX D q F) (hy : y ∈ distChanX D q F) :
    chanBracket x y ∈ distChanZ D q F ⟨q - 2, by omega⟩ := by
  intro i k hnot
  simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have ht1 : ∑ u : V, (x j).1 i u * (y j).2 u k = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : posReach D 1 i u
    · have h2 : ¬ posReach D (j.val + 1) u k := by
        intro h2
        have hp := posReach_trans_reachLe hQ (by omega : 1 + (j.val + 1) ≤ q) h1 h2.2
        have hp' : posReach D (q - 2 + 2) i k := posReach_mono (by omega) hp
        exact hnot hp'
      rw [(hy j).2 u k h2, mul_zero]
    · rw [(hx j).1 i u h1, zero_mul]
  have ht2 : ∑ u : V, (x j).2 i u * (y j).1 u k = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : posReach D (j.val + 1) i u
    · have h2 : ¬ posReach D 1 u k := by
        intro h2
        have hp := posReach_trans_reachLe hQ (by omega : (j.val + 1) + 1 ≤ q) h1 h2.2
        have hp' : posReach D (q - 2 + 2) i k := posReach_mono (by omega) hp
        exact hnot hp'
      rw [(hy j).1 u k h2, mul_zero]
    · rw [(hx j).2 i u h1, zero_mul]
  rw [ht1, ht2, sub_self]

omit [Fintype V] [DecidableEq V] in
lemma distChan_P_odd_offDiag {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    {P : Fin (q - 1) → ChanVec V (q - 1) F} (hP : IsDistChanPESupported D q P)
    (a j : Fin (q - 1)) (i k : V) (hik : i ≠ k) (hnot : ¬ distChanZPat D q a i k) :
    (P a j).1 i k = 0 := by
  apply (hP a j).1 i k
  rintro ⟨hjle, hreach⟩
  apply hnot
  exact posReach_mono (by omega : a.val + 1 - j.val ≤ a.val + 2) ⟨hik, hreach⟩

omit [Fintype V] [DecidableEq V] in
lemma distChan_X_odd_offDiag_last {D : Digraph V} {q : ℕ} {F : Type*} [Field F]
    (hq : 3 ≤ q) {x : ChanVec V (q - 1) F} (hx : x ∈ distChanX D q F)
    (j : Fin (q - 1)) (i k : V) (hnot : ¬ distChanZPat D q ⟨q - 2, by omega⟩ i k) :
    (x j).1 i k = 0 := by
  apply (hx j).1 i k
  intro h1
  exact hnot (posReach_mono (by dsimp only; omega) h1)

lemma finrank_rowMatSubspace_coord {F : Type*} [Field F] (pat : V → V → Prop) (i : V) :
    Module.finrank F (rowMatSubspace (coordMatSubspace F pat) i) =
      (Finset.univ.filter fun k : V => pat i k).card := by
  let S : Finset V := Finset.univ.filter fun k : V => pat i k
  let e : rowMatSubspace (coordMatSubspace F pat) i ≃ₗ[F] (S → F) :=
    { toFun := fun M k => M.1 i k.1
      invFun := fun g =>
        ⟨fun u k => if hu : u = i then if hk : k ∈ S then g ⟨k, hk⟩ else 0 else 0,
          fun u k hnot => by
            dsimp only
            split_ifs with hu hk
            · subst hu; exact (hnot (Finset.mem_filter.mp hk).2).elim
            · rfl
            · rfl,
          fun u hu k => by simp [hu]⟩
      left_inv := fun M => by
        apply Subtype.ext; ext u k
        by_cases hu : u = i
        · subst hu
          by_cases hk : k ∈ S
          · simp [hk]
          · simp only [↓reduceDIte, hk]
            exact (M.2.1 u k (fun hp => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))).symm
        · simp only [hu, ↓reduceDIte]
          exact (M.2.2 u hu k).symm
      right_inv := fun g => by funext ⟨k, hk⟩; simp [hk]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    Module.finrank_self, mul_one, S]

lemma finrank_rowMatSubspace_distChanZ (D : Digraph V) (q : ℕ) (F : Type*) [Field F]
    (a : Fin (q - 1)) (i : V) :
    Module.finrank F (rowMatSubspace (distChanZ D q F a) i) =
      (outBall D i (a.val + 2) \ {i}).card := by
  rw [distChanZ, finrank_rowMatSubspace_coord]
  congr 1; ext k
  rw [Finset.mem_filter, mem_outBall_sdiff_iff]
  simp [distChanZPat]

lemma finrank_rowChanSubspace_distChanX (D : Digraph V) (q : ℕ) (F : Type*) [Field F] (i : V) :
    Module.finrank F (rowChanSubspace (distChanX D q F) i) =
      (q - 1) * (D.outN {i}).card + ∑ j : Fin (q - 1), (outBall D i (j.val + 1) \ {i}).card := by
  let S1 : Finset V := D.outN {i}
  let Sj : Fin (q - 1) → Finset V := fun j => outBall D i (j.val + 1) \ {i}
  let e : rowChanSubspace (distChanX D q F) i ≃ₗ[F]
      ((Fin (q - 1) → S1 → F) × (∀ j : Fin (q - 1), Sj j → F)) :=
    { toFun := fun x => (fun j k => (x.1 j).1 i k.1, fun j k => (x.1 j).2 i k.1)
      invFun := fun fg =>
        ⟨fun j =>
          (fun u k => if hu : u = i then if hk : k ∈ S1 then fg.1 j ⟨k, hk⟩ else 0 else 0,
           fun u k => if hu : u = i then if hk : k ∈ Sj j then fg.2 j ⟨k, hk⟩ else 0 else 0),
          fun j => ⟨fun u k hnot => by
            dsimp only
            split_ifs with hu hk
            · subst hu
              have hadj : D.adj u k := by simpa [S1, Digraph.mem_outN] using hk
              exact (hnot ((posReach_one_iff D u k).mpr hadj)).elim
            · rfl
            · rfl,
            fun u k hnot => by
              dsimp only
              split_ifs with hu hk
              · subst hu
                exact (hnot ((mem_outBall_sdiff_iff D (j.val + 1) u k).mp hk)).elim
              · rfl
              · rfl⟩,
          fun u hu j k => by simp [hu]⟩
      left_inv := fun x => by
        apply Subtype.ext; funext j; apply Prod.ext <;> ext u k
        · by_cases hu : u = i
          · subst hu
            by_cases hk : k ∈ S1
            · simp [hk]
            · simp only [↓reduceDIte, hk]
              have hnot : ¬ posReach D 1 u k := fun hp =>
                hk (by simpa [S1, Digraph.mem_outN] using (posReach_one_iff D u k).mp hp)
              exact ((x.2.1 j).1 u k hnot).symm
          · simp only [hu, ↓reduceDIte]; exact (x.2.2 u hu j k).1.symm
        · by_cases hu : u = i
          · subst hu
            by_cases hk : k ∈ Sj j
            · simp [hk]
            · simp only [↓reduceDIte, hk]
              have hnot : ¬ posReach D (j.val + 1) u k := fun hp =>
                hk ((mem_outBall_sdiff_iff D (j.val + 1) u k).mpr hp)
              exact ((x.2.1 j).2 u k hnot).symm
          · simp only [hu, ↓reduceDIte]; exact (x.2.2 u hu j k).2.symm
      right_inv := fun fg => by
        apply Prod.ext
        · funext j ⟨k, hk⟩; simp [hk]
        · funext j ⟨k, hk⟩; simp [hk]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_coe, smul_eq_mul, Module.finrank_self, mul_one, S1, Sj]

/-- **General-`q` Distance-Channel Exact Shell Excess (§8):**
For any `QFree D q` digraph (`q ≥ 3`) and any field `F`:
1. `distChanX D q F` is isotropic;
2. `[P^a, X] ⊆ Z_a` and `[X, E^a] ⊆ Z_a` for any supported tuples `P, E`;
3. For every vertex `i : V`,
   `dim X_i + |A_q(i)| = (∑ a, dim (Z_a)_i) + q * d_1(i)`. -/
theorem distance_channel_excess {D : Digraph V} {q : ℕ} (hq : 3 ≤ q) (hQ : QFree D q)
    (F : Type*) [Field F] :
    IsIsotropic (distChanX D q F) ∧
    (∀ P : Fin (q - 1) → ChanVec V (q - 1) F, IsDistChanPESupported D q P →
      ∀ a : Fin (q - 1), ∀ x ∈ distChanX D q F, chanBracket (P a) x ∈ distChanZ D q F a) ∧
    (∀ E : Fin (q - 1) → ChanVec V (q - 1) F, IsDistChanPESupported D q E →
      ∀ a : Fin (q - 1), ∀ x ∈ distChanX D q F, chanBracket x (E a) ∈ distChanZ D q F a) ∧
    ∀ i : V,
      Module.finrank F (rowChanSubspace (distChanX D q F) i) + (outBall D i q \ {i}).card =
        (∑ a : Fin (q - 1), Module.finrank F (rowMatSubspace (distChanZ D q F a) i)) +
          q * (D.outN {i}).card := by
  refine ⟨distChanX_isIsotropic hQ F, fun P hP a x hx => distChan_bracket_P_X hQ hP a hx,
    fun E hE a x hx => distChan_bracket_X_E hQ hE a hx, fun i => ?_⟩
  rw [finrank_rowChanSubspace_distChanX]
  simp_rw [finrank_rowMatSubspace_distChanZ]
  -- Telescoping sum: `∑_{j=0}^{r-1} |A_{j+1}(i)| + |A_q(i)| = |A_1(i)| + ∑_{a=0}^{r-1} |A_{a+2}(i)|`.
  let f : ℕ → ℕ := fun k => (outBall D i k \ {i}).card
  have htel : ∀ r : ℕ, (∑ j : Fin r, f (j.val + 1)) + f (r + 1) = f 1 + ∑ a : Fin r, f (a.val + 2) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h2 : r + 1 + 1 = r + 2 := rfl
      rw [h2]
      omega
  have htel_q := htel (q - 1)
  have hq1 : q - 1 + 1 = q := by omega
  rw [hq1] at htel_q
  have hf1 : f 1 = (D.outN {i}).card := by
    dsimp only [f]; congr 1; ext v
    rw [mem_outBall_sdiff_iff, posReach_one_iff]
    simp [Digraph.mem_outN]
  have hq_mul : q * (D.outN {i}).card = (q - 1) * (D.outN {i}).card + (D.outN {i}).card := by
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  change (q - 1) * (D.outN {i}).card + (∑ j : Fin (q - 1), f (j.val + 1)) + f q =
    (∑ a : Fin (q - 1), f (a.val + 2)) + q * (D.outN {i}).card
  omega

end DistanceChannelSystem

/-! ## Section 2: Arc-Minimal Shell Failure & Simultaneous Generic Surjectivity (§8.1) -/

section GenericSurjectivity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Arc-Minimal Shell Failure Proper-Subset Bound (§8.1):**
If every row strictly fails `q * d_1(i) ≤ |A_q(i)|` and `D` is arc-minimal among such subgraphs,
then every proper subset `S ⊂ O(i)` satisfies `q * |S| ≤ |B_{q-1}[S]|`. -/
theorem minimal_shell_proper_out_bound {D : Digraph V} {q : ℕ} (hq : 1 ≤ q)
    (hfail : ∀ i : V, (outBall D i q \ {i}).card < q * (D.outN {i}).card)
    (hmin : ∀ D' : Digraph V, Subdigraph D' D → D' ≠ D →
      ∃ i : V, q * (D'.outN {i}).card ≤ (outBall D' i q \ {i}).card)
    (i : V) (S : Finset V) (hS : S ⊂ D.outN {i}) :
    q * S.card ≤ (S.biUnion fun u => outBall D u (q - 1)).card := by
  by_contra hlt
  push Not at hlt
  have hSsub : S ⊆ D.outN {i} := hS.subset
  let D' : Digraph V :=
    { adj := fun u v => if u = i then v ∈ S else D.adj u v
      loopless := fun u h => by
        by_cases hu : u = i
        · subst hu; simp only [↓reduceIte] at h
          have : u ∈ D.outN {u} := hSsub h
          simp [Digraph.mem_outN, D.loopless u] at this
        · simp only [hu, ↓reduceIte] at h; exact D.loopless u h }
  have hsub : Subdigraph D' D := by
    intro u v huv
    dsimp [D'] at huv
    by_cases hu : u = i
    · subst hu; simp only [↓reduceIte] at huv
      simpa [Digraph.mem_outN] using hSsub huv
    · simpa [hu] using huv
  have hne : D' ≠ D := by
    intro hEq
    obtain ⟨v, hvO, hvNotS⟩ := Finset.exists_of_ssubset hS
    have hadj : D.adj i v := by simpa [Digraph.mem_outN] using hvO
    have hadj' : D'.adj i v := hEq.symm ▸ hadj
    simp [D', hvNotS] at hadj'
  obtain ⟨j, hj⟩ := hmin D' hsub hne
  by_cases hji : j = i
  · subst hji
    have hout : D'.outN {j} = S := by
      ext v; simp [Digraph.mem_outN, D']
    have hball_sub : outBall D' j q \ {j} ⊆ S.biUnion (fun u => outBall D u (q - 1)) := by
      intro v hv
      rcases (mem_outBall_sdiff_iff D' q j v).mp hv with ⟨hne_jv, m, hmq, hwalk⟩
      cases m with
      | zero => exact (hne_jv hwalk).elim
      | succ m' =>
        rcases hwalk with ⟨u, hju, huv⟩
        have huS : u ∈ S := by simpa [D'] using hju
        refine Finset.mem_biUnion.mpr ⟨u, huS, ?_⟩
        rw [mem_outBall, dirDist_le_coe_iff]
        exact ⟨m', by omega, reachIn_mono hsub huv⟩
    have hcard_le := Finset.card_le_card hball_sub
    rw [hout] at hj
    omega
  · have hout : D'.outN {j} = D.outN {j} := by
      ext v; simp [Digraph.mem_outN, D', hji]
    have hball_sub : outBall D' j q \ {j} ⊆ outBall D j q \ {j} := by
      intro v hv
      rcases (mem_outBall_sdiff_iff D' q j v).mp hv with ⟨hne_jv, hr⟩
      exact (mem_outBall_sdiff_iff D q j v).mpr ⟨hne_jv, reachLe_mono hsub hr⟩
    have hcard_le := Finset.card_le_card hball_sub
    have hfj := hfail j
    rw [hout] at hj
    omega

/-- Free-entry index type for independently supported `E : Fin (q - 1) → ChanVec V (q - 1) R`:
`isEven = false` indexes odd block `(E a j).1 u v`; `isEven = true` indexes even block `(E a j).2 u v`. -/
abbrev EFreeIdx (D : Digraph V) (q : ℕ) : Type _ :=
  {p : Fin (q - 1) × Fin (q - 1) × Bool × V × V //
    if p.2.2.1 then distChanPEEvenPat D q p.1 p.2.2.2.1 p.2.2.2.2
    else distChanPEOddPat D q p.1 p.2.1 p.2.2.2.1 p.2.2.2.2}

/-- Assemble `E : Fin (q - 1) → ChanVec V (q - 1) R` from free-entry values `f : EFreeIdx D q → R`. -/
noncomputable def EOfFree (D : Digraph V) (q : ℕ) {R : Type*} [Zero R]
    (f : EFreeIdx D q → R) : Fin (q - 1) → ChanVec V (q - 1) R :=
  fun a j =>
    (fun u v => if h : distChanPEOddPat D q a j u v then f ⟨(a, j, false, u, v), h⟩ else 0,
     fun u v => if h : distChanPEEvenPat D q a u v then f ⟨(a, j, true, u, v), h⟩ else 0)

omit [Fintype V] [DecidableEq V] in
lemma EOfFree_supported (D : Digraph V) (q : ℕ) {R : Type*} [Zero R]
    (f : EFreeIdx D q → R) : IsDistChanPESupported D q (EOfFree D q f) := by
  intro a j
  exact ⟨fun u v hnot => dite_eq_right hnot, fun u v hnot => dite_eq_right hnot⟩

/-- **Simultaneous Generic Surjectivity at Arc-Minimal Shell Failures (§8.1):**
For any `QFree D q` (`q ≥ 3`) digraph that is an arc-minimal failure of `q * d_1(i) ≤ |A_q(i)|`,
and any infinite field `F`:
1. Every proper `S ⊂ O(i)` satisfies `q * |S| ≤ |B_{q-1}[S]|`.
2. There exists a nonzero multivariate polynomial `p : MvPolynomial (EFreeIdx D q) F` (the product
   of full matched row minors) such that for EVERY `f : EFreeIdx D q → F` with `eval f p ≠ 0`,
   the channel operator `Φ(E(f))` is surjective.
3. In particular, there exists a supported `E` for which `Φ(E)` is surjective. -/
theorem minimal_shell_generic_surjective {D : Digraph V} {q : ℕ} (hq : 3 ≤ q) (hQ : QFree D q)
    (hfail : ∀ i : V, (outBall D i q \ {i}).card < q * (D.outN {i}).card)
    (hmin : ∀ D' : Digraph V, Subdigraph D' D → D' ≠ D →
      ∃ i : V, q * (D'.outN {i}).card ≤ (outBall D' i q \ {i}).card)
    (F : Type*) [Field F] [Infinite F] :
    (∀ i : V, ∀ S : Finset V, S ⊂ D.outN {i} →
      q * S.card ≤ (S.biUnion fun u => outBall D u (q - 1)).card) ∧
    (∃ p : MvPolynomial (EFreeIdx D q) F, p ≠ 0 ∧
      ∀ f : EFreeIdx D q → F, MvPolynomial.eval f p ≠ 0 →
        Function.Surjective
          (channelPhi (distChanZ D q F) (distChanX D q F) (EOfFree D q f)
            (fun a _ hx => distChan_bracket_X_E hQ (EOfFree_supported D q f) a hx))) ∧
    (∃ (E : Fin (q - 1) → ChanVec V (q - 1) F) (hE : IsDistChanPESupported D q E),
      Function.Surjective
        (channelPhi (distChanZ D q F) (distChanX D q F) E
          (fun a _ hx => distChan_bracket_X_E hQ hE a hx))) := by
  have hbound : ∀ i : V, ∀ S : Finset V, S ⊂ D.outN {i} →
      q * S.card ≤ (S.biUnion fun u => outBall D u (q - 1)).card :=
    minimal_shell_proper_out_bound (by omega) hfail hmin
  -- Step 1: For each row `i`, extract a Hall matching `μ_i : A_q(i) ↪ Fin q × O(i)`
  -- and construct a nonzero row-minor polynomial `p_i` guaranteeing row-`i` surjectivity!
  let R := MvPolynomial (EFreeIdx D q) F
  let EUniv : Fin (q - 1) → ChanVec V (q - 1) R := EOfFree D q MvPolynomial.X
  have hex_row_poly : ∀ i : V, ∃ p_i : R, p_i ≠ 0 ∧
      ∀ f : EFreeIdx D q → F, MvPolynomial.eval f p_i ≠ 0 →
        ∀ z : Fin (q - 1) → Matrix V V F,
          (∀ a, z a ∈ distChanZ D q F a) →
          ∃ x : ChanVec V (q - 1) F,
            x ∈ rowChanSubspace (distChanX D q F) i ∧
            ∀ a : Fin (q - 1), ∀ v : V, chanBracket x (EOfFree D q f a) i v = z a i v := by
    intro i
    -- Apply Hall's marriage theorem to `A_q(i) → Fin q × O(i)`.
    let Aq : Finset V := outBall D i q \ {i}
    let N : {v : V // v ∈ Aq} → Finset (Fin q × V) := fun v =>
      (Finset.univ : Finset (Fin q)) ×ˢ ((D.outN {i}).filter fun u => v.1 ∈ outBall D u (q - 1))
    have hHall : ∀ Y : Finset {v : V // v ∈ Aq}, Y.card ≤ (Y.biUnion N).card := by
      intro Y
      by_cases hYe : Y = ∅
      · simp [hYe]
      · let Yval : Finset V := Y.image Subtype.val
        have hYcard : Yval.card = Y.card := Finset.card_image_of_injective Y Subtype.val_injective
        have hYsub : Yval ⊆ Aq := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
        let T : Finset V := (D.outN {i}).filter fun u => ∃ v ∈ Yval, v ∈ outBall D u (q - 1)
        have hbiU : Y.biUnion N = (Finset.univ : Finset (Fin q)) ×ˢ T := by
          ext ⟨c, u⟩
          simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_univ, true_and,
            Finset.mem_filter, N, T, Yval, Finset.mem_image]
          constructor
          · rintro ⟨⟨v, hv⟩, hvY, huO, hvu⟩
            exact ⟨huO, v, ⟨⟨v, hv⟩, hvY, rfl⟩, hvu⟩
          · rintro ⟨huO, v, ⟨⟨w, hw⟩, hwY, rfl⟩, hvu⟩
            exact ⟨⟨w, hw⟩, hwY, huO, hvu⟩
        rw [hbiU, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        let S : Finset V := D.outN {i} \ T
        have hTsub : T ⊆ D.outN {i} := Finset.filter_subset _ _
        have hSsub : S ⊂ D.outN {i} := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq => ?_⟩
          obtain ⟨⟨v₀, hv₀⟩, hv₀Y⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
          rcases (mem_outBall_sdiff_iff D q i v₀).mp hv₀ with ⟨hne0, m, hmq, hwalk⟩
          cases m with
          | zero => exact hne0 hwalk
          | succ m' =>
            rcases hwalk with ⟨u₀, hiu₀, hu₀v₀⟩
            have hu₀O : u₀ ∈ D.outN {i} := by simpa [Digraph.mem_outN] using hiu₀
            have hu₀T : u₀ ∈ T := Finset.mem_filter.mpr ⟨hu₀O, v₀,
              Finset.mem_image.mpr ⟨⟨v₀, hv₀⟩, hv₀Y, rfl⟩,
              (mem_outBall D).mpr ((dirDist_le_coe_iff D).mpr ⟨m', by omega, hu₀v₀⟩)⟩
            have hu₀S : u₀ ∈ S := hEq.symm ▸ hu₀O
            exact (Finset.mem_sdiff.mp hu₀S).2 hu₀T
        have hSbd := hbound i S hSsub
        have hUsub : S.biUnion (fun u => outBall D u (q - 1)) ⊆ Aq \ Yval := by
          intro v hv
          rcases Finset.mem_biUnion.mp hv with ⟨u, huS, hvu⟩
          have huO : u ∈ D.outN {i} := (Finset.mem_sdiff.mp huS).1
          have huNotT : u ∉ T := (Finset.mem_sdiff.mp huS).2
          have hiu : D.adj i u := by simpa [Digraph.mem_outN] using huO
          have hreach : ReachLe D (q - 1) u v := (dirDist_le_coe_iff D).mp ((mem_outBall D).mp hvu)
          have hvAq : v ∈ Aq := by
            rw [mem_outBall_sdiff_iff]
            have hp := posReach_trans_reachLe hQ (by omega : 1 + (q - 1) ≤ q)
              ((posReach_one_iff D i u).mpr hiu) hreach
            have h1q : 1 + (q - 1) = q := by omega
            rwa [h1q] at hp
          refine Finset.mem_sdiff.mpr ⟨hvAq, fun hvY => huNotT ?_⟩
          exact Finset.mem_filter.mpr ⟨huO, v, hvY, hvu⟩
        have hcard1 : (S.biUnion fun u => outBall D u (q - 1)).card ≤ Aq.card - Yval.card := by
          have hsdiff : (Aq \ Yval).card = Aq.card - Yval.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hYsub]
          rw [← hsdiff]
          exact Finset.card_le_card hUsub
        have hcardO : S.card + T.card = (D.outN {i}).card := by
          have hsdiff : S.card = (D.outN {i}).card - T.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hTsub]
          have := Finset.card_le_card hTsub
          omega
        have hmul : q * S.card + q * T.card = q * (D.outN {i}).card := by
          rw [← mul_add, hcardO]
        have hfi : Aq.card < q * (D.outN {i}).card := hfail i
        have hYle : Yval.card ≤ Aq.card := Finset.card_le_card hYsub
        omega
    obtain ⟨μ, hμ_inj, hμ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
    -- Build the row-`i` output index type `OutIdx` and matched input mapping `matchIn`.
    let OutIdx := Σ a : Fin (q - 1), {v : V // distChanZPat D q a i v}
    let InIdx := Fin (q - 1) × Bool × V
    let matchIn : OutIdx → InIdx := fun ⟨a, v, hv⟩ =>
      if ha : a.val < q - 2 then
        (⟨a.val + 1, by omega⟩, true, v)
      else
        let hvAq : v ∈ Aq := by
          have ha_eq : a.val = q - 2 := by omega
          have : a.val + 2 = q := by omega
          exact (mem_outBall_sdiff_iff D q i v).mpr (this ▸ hv)
        let p := μ ⟨v, hvAq⟩
        if hc : p.1.val < q - 1 then (⟨p.1.val, hc⟩, false, p.2)
        else (⟨0, by omega⟩, true, p.2)
    have hmatch_inj : Function.Injective matchIn := by
      rintro ⟨a₁, v₁, hv₁⟩ ⟨a₂, v₂, hv₂⟩ hEq
      dsimp only [matchIn] at hEq
      by_cases h1 : a₁.val < q - 2 <;> by_cases h2 : a₂.val < q - 2
      · rw [dite_eq_left h1, dite_eq_left h2] at hEq
        have ha : a₁ = a₂ := Fin.ext (by
          have := congrArg (fun p : InIdx => p.1.val) hEq; dsimp at this; omega)
        have hv : v₁ = v₂ := congrArg (fun p : InIdx => p.2.2) hEq
        subst ha; subst hv; rfl
      · rw [dite_eq_left h1, dite_eq_right h2] at hEq
        split_ifs at hEq with hc
        · have htf : true = false := congrArg (fun p : InIdx => p.2.1) hEq
          exact Bool.noConfusion htf
        · have := congrArg (fun p : InIdx => p.1.val) hEq; dsimp at this; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at hEq
        split_ifs at hEq with hc
        · have hft : false = true := congrArg (fun p : InIdx => p.2.1) hEq
          exact Bool.noConfusion hft
        · have := congrArg (fun p : InIdx => p.1.val) hEq; dsimp at this; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at hEq
        have ha : a₁ = a₂ := Fin.ext (by omega)
        subst ha
        have hv1Aq : v₁ ∈ Aq := (mem_outBall_sdiff_iff D q i v₁).mpr
          (show posReach D q i v₁ from (show a₁.val + 2 = q by omega) ▸ hv₁)
        have hv2Aq : v₂ ∈ Aq := (mem_outBall_sdiff_iff D q i v₂).mpr
          (show posReach D q i v₂ from (show a₁.val + 2 = q by omega) ▸ hv₂)
        have hμ_eq : μ ⟨v₁, hv1Aq⟩ = μ ⟨v₂, hv2Aq⟩ := by
          split_ifs at hEq with hc1 hc2
          · exact Prod.ext (Fin.ext (congrArg (fun p : InIdx => p.1.val) hEq))
              (congrArg (fun p : InIdx => p.2.2) hEq)
          · have hft : false = true := congrArg (fun p : InIdx => p.2.1) hEq
            exact Bool.noConfusion hft
          · have htf : true = false := congrArg (fun p : InIdx => p.2.1) hEq
            exact Bool.noConfusion htf
          · exact Prod.ext (Fin.ext (by
              have h1' : (μ ⟨v₁, hv1Aq⟩).1.val = q - 1 := by omega
              have h2' : (μ ⟨v₂, hv2Aq⟩).1.val = q - 1 := by omega
              omega)) (congrArg (fun p : InIdx => p.2.2) hEq)
        have hv : v₁ = v₂ := congrArg Subtype.val (hμ_inj hμ_eq)
        subst hv; rfl
    -- Every `matchIn o` lies in the allowed input support of `distChanX` at row `i`.
    have hmatch_valid : ∀ o : OutIdx,
        if (matchIn o).2.1 then posReach D ((matchIn o).1.val + 1) i (matchIn o).2.2
        else posReach D 1 i (matchIn o).2.2 := by
      rintro ⟨a, v, hv⟩
      by_cases ha : a.val < q - 2
      · have hm : matchIn ⟨a, v, hv⟩ = (⟨a.val + 1, by omega⟩, true, v) := by
          dsimp only [matchIn]; rw [dite_eq_left ha]
        rw [hm]; exact hv
      · let hvAq : v ∈ Aq := (mem_outBall_sdiff_iff D q i v).mpr
          (show posReach D q i v from (show a.val + 2 = q by omega) ▸ hv)
        have huO : (μ ⟨v, hvAq⟩).2 ∈ D.outN {i} :=
          (Finset.mem_filter.mp (Finset.mem_product.mp (hμ_mem ⟨v, hvAq⟩)).2).1
        have hpos1 : posReach D 1 i (μ ⟨v, hvAq⟩).2 :=
          (posReach_one_iff D i _).mpr (by simpa [Digraph.mem_outN] using huO)
        by_cases hc : (μ ⟨v, hvAq⟩).1.val < q - 1
        · have hm : matchIn ⟨a, v, hv⟩ = (⟨(μ ⟨v, hvAq⟩).1.val, hc⟩, false, (μ ⟨v, hvAq⟩).2) := by
            dsimp only [matchIn]; rw [dite_eq_right ha, dite_eq_left hc]
          rw [hm]; simpa using hpos1
        · have hm : matchIn ⟨a, v, hv⟩ = (⟨0, by omega⟩, true, (μ ⟨v, hvAq⟩).2) := by
            dsimp only [matchIn]; rw [dite_eq_right ha, dite_eq_right hc]
          rw [hm]; simpa using hpos1
    -- Form the square minor matrix `M_i : Matrix OutIdx OutIdx R` and its `F`-valued evaluation.
    let MUniv : Matrix OutIdx OutIdx R := fun ⟨a, v, _⟩ o₂ =>
      let (j, isEven, u) := matchIn o₂
      if isEven then -((EUniv a j).1 u v) else (EUniv a j).2 u v
    let matEntry : (Fin (q - 1) → ChanVec V (q - 1) F) → OutIdx → OutIdx → F :=
      fun E ⟨a, v, _⟩ o₂ =>
        let (j, isEven, u) := matchIn o₂
        if isEven then -((E a j).1 u v) else (E a j).2 u v
    -- Exhibit the explicit `{0, 1}` assignment `f₀ : EFreeIdx D q → F` making `M_i(f₀)` diagonal `±1`!
    let f₀ : EFreeIdx D q → F := fun ⟨(a, j, isEven, u, v), _⟩ =>
      if ha : a.val < q - 2 then
        if !isEven ∧ j.val = a.val + 1 ∧ u = v ∧ distChanZPat D q a i v then 1 else 0
      else
        if hv : v ∈ Aq then
          let p := μ ⟨v, hv⟩
          if hc : p.1.val < q - 1 then
            if isEven ∧ j.val = p.1.val ∧ u = p.2 then 1 else 0
          else
            if !isEven ∧ j.val = 0 ∧ u = p.2 then 1 else 0
        else 0
    have hM_eval : ∀ (f : EFreeIdx D q → F) (o₁ o₂ : OutIdx),
        (MUniv.map (MvPolynomial.eval f)) o₁ o₂ = matEntry (EOfFree D q f) o₁ o₂ := by
      intro f ⟨a, v, hv⟩ o₂
      change MvPolynomial.eval f (MUniv ⟨a, v, hv⟩ o₂) = matEntry (EOfFree D q f) ⟨a, v, hv⟩ o₂
      rcases hm : matchIn o₂ with ⟨j, isEven, u⟩
      cases isEven
      · dsimp only [MUniv, matEntry, EUniv, EOfFree]
        rw [hm]; dsimp only
        split_ifs <;> simp
      · dsimp only [MUniv, matEntry, EUniv, EOfFree]
        rw [hm]; dsimp only
        split_ifs <;> simp
    have hM_f0_diag : ∀ o₁ o₂ : OutIdx,
        (MUniv.map (MvPolynomial.eval f₀)) o₁ o₂ =
          if o₁ = o₂ then (if (matchIn o₁).2.1 then (-1 : F) else 1) else 0 := by
      intro o₁ o₂
      rw [hM_eval f₀ o₁ o₂]
      rcases o₁ with ⟨a, v, hv⟩
      by_cases hEq : (⟨a, v, hv⟩ : OutIdx) = o₂
      · subst hEq
        rw [ite_eq_left rfl]
        by_cases ha : a.val < q - 2
        · have hm : matchIn ⟨a, v, hv⟩ = (⟨a.val + 1, by omega⟩, true, v) := by
            dsimp only [matchIn]; rw [dite_eq_left ha]
          dsimp only [matEntry, EOfFree]
          rw [hm]
          have hpat : distChanPEOddPat D q a ⟨a.val + 1, by omega⟩ v v :=
            ⟨le_rfl, reachLe_refl D _ v⟩
          simp only [↓reduceIte, hpat, ↓reduceDIte, f₀, ha, Bool.not_false, true_and, hv]
        · have ha_eq : a.val = q - 2 := by omega
          have hvAq : v ∈ Aq := (mem_outBall_sdiff_iff D q i v).mpr
            (show posReach D q i v from (show a.val + 2 = q by omega) ▸ hv)
          have hreach : ReachLe D (q - 1) (μ ⟨v, hvAq⟩).2 v :=
            (dirDist_le_coe_iff D).mp ((mem_outBall D).mp
              (Finset.mem_filter.mp (Finset.mem_product.mp (hμ_mem ⟨v, hvAq⟩)).2).2)
          by_cases hc : (μ ⟨v, hvAq⟩).1.val < q - 1
          · have hm : matchIn ⟨a, v, hv⟩ =
                (⟨(μ ⟨v, hvAq⟩).1.val, hc⟩, false, (μ ⟨v, hvAq⟩).2) := by
              dsimp only [matchIn]; rw [dite_eq_right ha, dite_eq_left hc]
            dsimp only [matEntry, EOfFree]
            rw [hm]
            have hpat : distChanPEEvenPat D q a (μ ⟨v, hvAq⟩).2 v := by
              unfold distChanPEEvenPat; rwa [show a.val + 1 = q - 1 by omega]
            simp only [Bool.false_eq_true, ↓reduceIte, hpat, ↓reduceDIte, f₀, ha, hvAq, hc,
              and_self]
          · have hm : matchIn ⟨a, v, hv⟩ = (⟨0, by omega⟩, true, (μ ⟨v, hvAq⟩).2) := by
              dsimp only [matchIn]; rw [dite_eq_right ha, dite_eq_right hc]
            dsimp only [matEntry, EOfFree]
            rw [hm]
            have hpat : distChanPEOddPat D q a ⟨0, by omega⟩ (μ ⟨v, hvAq⟩).2 v := by
              refine ⟨by omega, ?_⟩
              rwa [show a.val + 1 - 0 = q - 1 by omega]
            simp only [↓reduceIte, hpat, ↓reduceDIte, f₀, ha, hvAq, hc, Bool.not_false,
              and_self]
      · rw [ite_eq_right hEq]
        have hne_in : matchIn ⟨a, v, hv⟩ ≠ matchIn o₂ := fun h => hEq (hmatch_inj h)
        rcases hm2 : matchIn o₂ with ⟨j2, b2, u2⟩
        dsimp only [matEntry, EOfFree]
        rw [hm2]; dsimp only
        by_cases ha : a.val < q - 2
        · cases b2
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs with hpat
            · simp [f₀, ha]
            · rfl
          · simp only [↓reduceIte, neg_eq_zero]
            split_ifs with hpat
            · dsimp only [f₀]
              rw [dite_eq_left ha]
              have hnot : ¬ (true = true ∧ j2.val = a.val + 1 ∧
                  u2 = v ∧ distChanZPat D q a i v) := by
                rintro ⟨_, hj, hu, _⟩
                apply hne_in
                rw [hm2]; dsimp only [matchIn]; rw [dite_eq_left ha]
                exact Prod.ext (Fin.ext hj.symm) (Prod.ext rfl hu.symm)
              exact ite_eq_right (fun h => hnot (by simpa using h))
            · rfl
        · have hvAq : v ∈ Aq := (mem_outBall_sdiff_iff D q i v).mpr
            (show posReach D q i v from (show a.val + 2 = q by omega) ▸ hv)
          by_cases hc : (μ ⟨v, hvAq⟩).1.val < q - 1
          · cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs with hpat
              · dsimp only [f₀]; rw [dite_eq_right ha, dite_eq_left hvAq, dite_eq_left hc]
                have hnot : ¬ (true = true ∧ j2.val = (μ ⟨v, hvAq⟩).1.val ∧
                    u2 = (μ ⟨v, hvAq⟩).2) := by
                  rintro ⟨_, hj, hu⟩
                  apply hne_in
                  rw [hm2]; dsimp only [matchIn]; rw [dite_eq_right ha, dite_eq_left hc]
                  exact Prod.ext (Fin.ext hj.symm) (Prod.ext rfl hu.symm)
                exact ite_eq_right (fun h => hnot (by simpa using h))
              · rfl
            · simp only [↓reduceIte, neg_eq_zero]
              split_ifs with hpat
              · simp [f₀, ha, hvAq, hc]
              · rfl
          · cases b2
            · simp only [Bool.false_eq_true, ↓reduceIte]
              split_ifs with hpat
              · simp [f₀, ha, hvAq, hc]
              · rfl
            · simp only [↓reduceIte, neg_eq_zero]
              split_ifs with hpat
              · dsimp only [f₀]; rw [dite_eq_right ha, dite_eq_left hvAq, dite_eq_right hc]
                have hnot : ¬ (true = true ∧ j2.val = 0 ∧ u2 = (μ ⟨v, hvAq⟩).2) := by
                  rintro ⟨_, hj, hu⟩
                  apply hne_in
                  rw [hm2]; dsimp only [matchIn]; rw [dite_eq_right ha, dite_eq_right hc]
                  exact Prod.ext (Fin.ext hj.symm) (Prod.ext rfl hu.symm)
                exact ite_eq_right (fun h => hnot (by simpa using h))
              · rfl
    have hpi_ne : MUniv.det ≠ 0 := by
      intro h0
      have hev : MvPolynomial.eval f₀ MUniv.det = (MUniv.map (MvPolynomial.eval f₀)).det := by
        rw [RingHom.map_det]; rfl
      rw [h0, map_zero] at hev
      have hdiag : MUniv.map (MvPolynomial.eval f₀) =
          Matrix.diagonal (fun o : OutIdx => if (matchIn o).2.1 then (-1 : F) else 1) := by
        ext o₁ o₂; rw [hM_f0_diag, Matrix.diagonal_apply]
      rw [hdiag, Matrix.det_diagonal] at hev
      have hprod_ne : ∏ o : OutIdx, (if (matchIn o).2.1 then (-1 : F) else 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun o _ => by split_ifs <;> simp
      exact hprod_ne hev.symm
    refine ⟨MUniv.det, hpi_ne, fun f hf z hz => ?_⟩
    -- Invert `M_f := MUniv.map (eval f)` and construct the explicit row-`i` preimage `x`!
    let Mf : Matrix OutIdx OutIdx F := MUniv.map (MvPolynomial.eval f)
    have hMf_det : IsUnit Mf.det := by
      rw [isUnit_iff_ne_zero]
      change ((MvPolynomial.eval f).mapMatrix MUniv).det ≠ 0
      rw [← RingHom.map_det]; exact hf
    let b : OutIdx → F := fun ⟨a, v, _⟩ => z a i v
    let c : OutIdx → F := Mf⁻¹ *ᵥ b
    have hMc : Mf *ᵥ c = b := by
      dsimp only [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMf_det, Matrix.one_mulVec]
    let x : ChanVec V (q - 1) F := fun j =>
      (fun u k => if u = i then ∑ o : OutIdx, if matchIn o = (j, false, k) then c o else 0 else 0,
       fun u k => if u = i then ∑ o : OutIdx, if matchIn o = (j, true, k) then c o else 0 else 0)
    have hx_row : x ∈ rowChanSubspace (distChanX D q F) i := by
      refine ⟨fun j => ⟨fun u k hnot => ?_, fun u k hnot => ?_⟩, fun u hu j k => by simp [x, hu]⟩
      · dsimp only [x]; split_ifs with hu
        · subst hu; refine Finset.sum_eq_zero fun o _ => ?_
          split_ifs with hm
          · have hv := hmatch_valid o; rw [hm] at hv; exact (hnot hv).elim
          · rfl
        · rfl
      · dsimp only [x]; split_ifs with hu
        · subst hu; refine Finset.sum_eq_zero fun o _ => ?_
          split_ifs with hm
          · have hv := hmatch_valid o; rw [hm] at hv; exact (hnot hv).elim
          · rfl
        · rfl
    refine ⟨x, hx_row, fun a v => ?_⟩
    by_cases hv : distChanZPat D q a i v
    · -- Evaluate `chanBracket x (EOfFree D q f a) i v = (Mf *ᵥ c) ⟨a, v, hv⟩ = z a i v`.
      have hbr : chanBracket x (EOfFree D q f a) i v =
          ∑ o : OutIdx, matEntry (EOfFree D q f) ⟨a, v, hv⟩ o * c o := by
        simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply]
        simp only [x, ↓reduceIte]
        have h1 : ∀ j : Fin (q - 1),
            (∑ u : V, (∑ o : OutIdx, if matchIn o = (j, false, u) then c o else 0) *
                (EOfFree D q f a j).2 u v) =
              ∑ o : OutIdx, if (matchIn o).1 = j ∧ (matchIn o).2.1 = false then
                (EOfFree D q f a j).2 (matchIn o).2.2 v * c o else 0 := fun j => by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun o _ => ?_
          rcases hm : matchIn o with ⟨jo, bo, uo⟩
          by_cases hjb : jo = j ∧ bo = false
          · rcases hjb with ⟨rfl, rfl⟩
            rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single uo]
            · rw [ite_eq_left rfl, mul_comm]
            · intro u _ hu
              rw [ite_eq_right (fun h => hu (congrArg (fun p => p.2.2) h).symm), zero_mul]
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          · rw [ite_eq_right hjb]
            refine Finset.sum_eq_zero fun u _ => ?_
            have hne : (jo, bo, uo) ≠ (j, false, u) := fun h => hjb
              ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
            rw [ite_eq_right hne, zero_mul]
        have h2 : ∀ j : Fin (q - 1),
            (∑ u : V, (∑ o : OutIdx, if matchIn o = (j, true, u) then c o else 0) *
                (EOfFree D q f a j).1 u v) =
              ∑ o : OutIdx, if (matchIn o).1 = j ∧ (matchIn o).2.1 = true then
                (EOfFree D q f a j).1 (matchIn o).2.2 v * c o else 0 := fun j => by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun o _ => ?_
          rcases hm : matchIn o with ⟨jo, bo, uo⟩
          by_cases hjb : jo = j ∧ bo = true
          · rcases hjb with ⟨rfl, rfl⟩
            rw [ite_eq_left ⟨rfl, rfl⟩, Finset.sum_eq_single uo]
            · rw [ite_eq_left rfl, mul_comm]
            · intro u _ hu
              rw [ite_eq_right (fun h => hu (congrArg (fun p => p.2.2) h).symm), zero_mul]
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          · rw [ite_eq_right hjb]
            refine Finset.sum_eq_zero fun u _ => ?_
            have hne : (jo, bo, uo) ≠ (j, true, u) := fun h => hjb
              ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
            rw [ite_eq_right hne, zero_mul]
        simp_rw [h1, h2, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_eq_single (matchIn o).1]
        · rcases hm : matchIn o with ⟨jo, bo, uo⟩
          dsimp only [matEntry]
          rw [hm]; dsimp only
          cases bo
          · rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => Bool.noConfusion h.2),
              ite_eq_right (fun h => Bool.noConfusion h), sub_zero]
          · rw [ite_eq_right (fun h => Bool.noConfusion h.2), ite_eq_left ⟨rfl, rfl⟩,
              ite_eq_left rfl, zero_sub, neg_mul]
        · intro j _ hj
          rw [ite_eq_right (fun h => hj h.1.symm), ite_eq_right (fun h => hj h.1.symm), sub_self]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hbr]
      have hrow := congrFun hMc ⟨a, v, hv⟩
      simp only [Matrix.mulVec, dotProduct, Mf, b] at hrow
      simp_rw [hM_eval] at hrow
      exact hrow
    · have hxmem := distChan_bracket_X_E hQ (EOfFree_supported D q f) a hx_row.1
      rw [hxmem i v hv, (hz a) i v hv]
  choose pRow hpRow_ne hpRow_surj using hex_row_poly
  let pTot : R := ∏ i : V, pRow i
  have hpTot_ne : pTot ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hpRow_ne i
  have hgen : ∀ f : EFreeIdx D q → F, MvPolynomial.eval f pTot ≠ 0 →
      Function.Surjective
        (channelPhi (distChanZ D q F) (distChanX D q F) (EOfFree D q f)
          (fun a _ hx => distChan_bracket_X_E hQ (EOfFree_supported D q f) a hx)) := by
    intro f hf z
    rw [map_prod] at hf
    have hrow : ∀ i : V, ∃ x : ChanVec V (q - 1) F,
        x ∈ rowChanSubspace (distChanX D q F) i ∧
        ∀ a : Fin (q - 1), ∀ v : V, chanBracket x (EOfFree D q f a) i v = (z a).1 i v := fun i =>
      hpRow_surj i f (Finset.prod_ne_zero_iff.mp hf i (Finset.mem_univ i))
        (fun a => (z a).1) (fun a => (z a).2)
    choose xRow hxRow_mem hxRow_eq using hrow
    let xTot : ChanVec V (q - 1) F := ∑ i : V, xRow i
    have hxTot_mem : xTot ∈ distChanX D q F :=
      Submodule.sum_mem _ fun i _ => (hxRow_mem i).1
    refine ⟨⟨xTot, hxTot_mem⟩, funext fun a => Subtype.ext (Matrix.ext fun i v => ?_)⟩
    change chanBracket (∑ u : V, xRow u) (EOfFree D q f a) i v = (z a).1 i v
    rw [chanBracket_sum_left, Matrix.sum_apply, Finset.sum_eq_single i]
    · exact hxRow_eq i a v
    · intro u _ hui
      simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h01 : ∀ k : V, (xRow u j).1 i k = 0 := fun k => ((hxRow_mem u).2 i hui.symm j k).1
      have h02 : ∀ k : V, (xRow u j).2 i k = 0 := fun k => ((hxRow_mem u).2 i hui.symm j k).2
      simp [h01, h02]
    · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  obtain ⟨f₀, hf₀⟩ := exists_eval_ne_zero_of_infinite hpTot_ne
  exact ⟨hbound, ⟨pTot, hpTot_ne, hgen⟩, ⟨EOfFree D q f₀, EOfFree_supported D q f₀, hgen f₀ hf₀⟩⟩

end GenericSurjectivity

/-! ## Section 3: All-`q ≥ 3, d ≥ 1` Tight Interval-Circulant Obstruction (§8.2) -/

section TightCirculantObstruction

/-- Tight interval circulant `C_{qd+1}(1, ..., d)` on `ZMod (q * d + 1)`. -/
def intervalCirculant (q d : ℕ) : Digraph (ZMod (q * d + 1)) where
  adj i j := 1 ≤ (j - i).val ∧ (j - i).val ≤ d
  loopless i h := by simp at h

private lemma zmod_val_add_of_lt {n : ℕ} [NeZero n] {a b : ℕ} (h : a + b < n) :
    ((a : ZMod n) + (b : ZMod n)).val = a + b := by
  rw [← Nat.cast_add, ZMod.val_natCast_of_lt h]

private lemma intervalCirculant_reachIn_bounds {q d m : ℕ} (hm : m ≤ q)
    {i j : ZMod (q * d + 1)} (h : ReachIn (intervalCirculant q d) m i j) :
    m ≤ (j - i).val ∧ (j - i).val ≤ m * d := by
  induction m generalizing i with
  | zero =>
    change i = j at h; subst h; simp
  | succ m ih =>
    rcases h with ⟨k, hik, hkj⟩
    obtain ⟨h1, h2⟩ := ih (by omega) hkj
    have hki : 1 ≤ (k - i).val ∧ (k - i).val ≤ d := hik
    have hsum_lt : (k - i).val + (j - k).val < q * d + 1 := by
      have : m * d + d = (m + 1) * d := by ring
      have : (m + 1) * d ≤ q * d := Nat.mul_le_mul_right d hm
      omega
    have hdiff : j - i = (k - i) + (j - k) := by ring
    have hval : (j - i).val = (k - i).val + (j - k).val := by
      rw [hdiff]
      have hcast1 : ((k - i).val : ZMod (q * d + 1)) = k - i := ZMod.natCast_zmod_val _
      have hcast2 : ((j - k).val : ZMod (q * d + 1)) = j - k := ZMod.natCast_zmod_val _
      conv_lhs => rw [← hcast1, ← hcast2]
      exact zmod_val_add_of_lt hsum_lt
    rw [hval]
    constructor
    · omega
    · calc (k - i).val + (j - k).val ≤ d + m * d := by omega
        _ = (m + 1) * d := by ring

/-- `intervalCirculant q d` is `QFree _ q` for every `q, d`. -/
theorem intervalCirculant_qFree (q d : ℕ) : QFree (intervalCirculant q d) q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  have ⟨hlo, _⟩ := intervalCirculant_reachIn_bounds hmq hcyc
  simp at hlo
  omega

/-- Exact `k`-ball characterization in `intervalCirculant q d` (`k ≤ q`, `1 ≤ d`):
`ReachLe (intervalCirculant q d) k i j ↔ (j - i).val ≤ k * d`. -/
lemma intervalCirculant_reachLe_iff {q d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ q)
    (i j : ZMod (q * d + 1)) :
    ReachLe (intervalCirculant q d) k i j ↔ (j - i).val ≤ k * d := by
  constructor
  · rintro ⟨m, hmk, hw⟩
    have ⟨_, hhi⟩ := intervalCirculant_reachIn_bounds (by omega) hw
    exact hhi.trans (Nat.mul_le_mul_right d hmk)
  · intro hle
    suffices h : ∀ (t s : ℕ), s ≤ t * d → t ≤ q → ∀ u : ZMod (q * d + 1),
        ReachLe (intervalCirculant q d) t u (u + (s : ZMod (q * d + 1))) by
      have h1 := h k (j - i).val hle hk i
      have hcast : i + ((j - i).val : ZMod (q * d + 1)) = j := by
        rw [ZMod.natCast_zmod_val]; ring
      rwa [hcast] at h1
    intro t
    induction t with
    | zero =>
      intro s hs _ u
      have hs0 : s = 0 := by omega
      subst hs0; simp [reachLe_refl]
    | succ t ih =>
      intro s hs htq u
      by_cases hsd : s ≤ d
      · by_cases hs0 : s = 0
        · subst hs0; simp [reachLe_refl]
        · refine ⟨1, by omega, u + (s : ZMod (q * d + 1)), ?_, rfl⟩
          have hslt : s < q * d + 1 := by
            have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega)
            omega
          simp [intervalCirculant, ZMod.val_natCast_of_lt hslt, show 1 ≤ s by omega, hsd]
      · have hd_lt : d < q * d + 1 := by
          have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega)
          omega
        have hadj : (intervalCirculant q d).adj u (u + (d : ZMod (q * d + 1))) := by
          simp [intervalCirculant, ZMod.val_natCast_of_lt hd_lt, hd]
        have hs' : s - d ≤ t * d := by
          have : (t + 1) * d = t * d + d := by ring
          omega
        rcases ih (s - d) hs' (by omega) (u + (d : ZMod (q * d + 1))) with ⟨m, hmt, hwalk⟩
        have hsum : u + (d : ZMod (q * d + 1)) + ((s - d : ℕ) : ZMod (q * d + 1)) =
            u + (s : ZMod (q * d + 1)) := by
          rw [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
        rw [hsum] at hwalk
        exact ⟨m + 1, by omega, u + (d : ZMod (q * d + 1)), hadj, hwalk⟩

/-- Forward shift matrix `H^s` on `ZMod n`: `(H^s) i j = 1` iff `j = i + s`. -/
def shiftMat (n s : ℕ) (F : Type*) [Field F] : Matrix (ZMod n) (ZMod n) F :=
  fun i j => if j = i + (s : ZMod n) then 1 else 0

lemma mul_shiftMat_apply {n : ℕ} [NeZero n] (s : ℕ) {F : Type*} [Field F]
    (A : Matrix (ZMod n) (ZMod n) F) (i j : ZMod n) :
    (A * shiftMat n s F) i j = A i (j - (s : ZMod n)) := by
  simp only [Matrix.mul_apply, shiftMat]
  rw [Finset.sum_eq_single (j - (s : ZMod n))]
  · simp
  · intro k _ hk
    have hne : j ≠ k + (s : ZMod n) := fun h => hk (by rw [h]; ring)
    simp [hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Explicit supported tuple family `E^a` on `C_{qd+1}(1, ..., d)` from §8.2. -/
def intervalE (q d : ℕ) (_hq : 3 ≤ q) (F : Type*) [Field F] :
    Fin (q - 1) → ChanVec (ZMod (q * d + 1)) (q - 1) F := fun a j =>
  let n := q * d + 1
  if a.val < q - 2 then
    (if j.val = a.val + 1 then shiftMat n 0 F else 0,
     if a.val = 0 ∧ j.val = 0 then shiftMat n d F else 0)
  else
    (if j.val = 0 then shiftMat n ((q - 1) * d) F
     else if j.val = 1 then shiftMat n 0 F else 0,
     if j.val = 1 then shiftMat n 0 F
     else if 2 ≤ j.val then shiftMat n (j.val * d) F else 0)

lemma intervalE_supported {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) (F : Type*) [Field F] :
    IsDistChanPESupported (intervalCirculant q d) q (intervalE q d hq F) := by
  have hshift : ∀ (k s : ℕ), k ≤ q → s ≤ k * d → ∀ i j : ZMod (q * d + 1),
      ¬ ReachLe (intervalCirculant q d) k i j → shiftMat (q * d + 1) s F i j = 0 := by
    intro k s hk hs i j hnot
    dsimp [shiftMat]
    split_ifs with hEq
    · exfalso; apply hnot
      rw [intervalCirculant_reachLe_iff hd hk, hEq, add_sub_cancel_left]
      have hslt : s < q * d + 1 := by
        have : k * d ≤ q * d := Nat.mul_le_mul_right d hk
        omega
      rw [ZMod.val_natCast_of_lt hslt]; exact hs
    · rfl
  intro a j
  dsimp only [intervalE]
  by_cases ha : a.val < q - 2
  · rw [ite_eq_left ha]
    constructor
    · intro i k hnot; dsimp only; split_ifs with hj
      · apply hshift 0 0 (by omega) (by omega) i k
        intro hr; apply hnot; refine ⟨by omega, ?_⟩
        rwa [show a.val + 1 - j.val = 0 by omega]
      · rfl
    · intro i k hnot; dsimp only; split_ifs with h0
      · apply hshift (a.val + 1) d (by omega) (by nlinarith) i k hnot
      · rfl
  · rw [ite_eq_right ha]
    have ha_eq : a.val = q - 2 := by omega
    constructor
    · intro i k hnot; dsimp only; split_ifs with hj0 hj1
      · apply hshift (q - 1) ((q - 1) * d) (by omega) le_rfl i k
        intro hr; apply hnot; refine ⟨by omega, ?_⟩
        rwa [show a.val + 1 - j.val = q - 1 by omega]
      · apply hshift (q - 2) 0 (by omega) (by omega) i k
        intro hr; apply hnot; refine ⟨by omega, ?_⟩
        rwa [show a.val + 1 - j.val = q - 2 by omega]
      · rfl
    · intro i k hnot; dsimp only; split_ifs with hj1 hj2
      · apply hshift (a.val + 1) 0 (by omega) (by omega) i k hnot
      · apply hshift (a.val + 1) (j.val * d) (by omega)
          (Nat.mul_le_mul_right d (by omega)) i k hnot
      · rfl

/-- **All-`q ≥ 3, d ≥ 1` Tight Interval-Circulant Obstruction (§8.2):**
On `C_{qd+1}(1, ..., d)` over ANY field `F`, the explicit supported family `intervalE q d hq F`
simultaneously satisfies:
1. `QFree (intervalCirculant q d) q` and `IsDistChanPESupported _ q (intervalE q d hq F)`;
2. `Φ` is **bijective** (an isomorphism `distChanX ≃ₗ ∀ a, distChanZ a`);
3. Every first-channel tuple `P₁` (`IsDistChanTupleSupported _ q ⟨0, _⟩ P₁`) solving
   `∀ a, [P₁, E^a] = 0` is forced to vanish (`P₁ = 0`). -/
theorem interval_first_channel_injective {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (F : Type*) [Field F] :
    let D := intervalCirculant q d
    let E := intervalE q d hq F
    let hQ := intervalCirculant_qFree q d
    let hE := intervalE_supported hq hd F
    QFree D q ∧
    IsDistChanPESupported D q E ∧
    Function.Bijective
      (channelPhi (distChanZ D q F) (distChanX D q F) E
        (fun a _ hx => distChan_bracket_X_E hQ hE a hx)) ∧
    ∀ P₁ : ChanVec (ZMod (q * d + 1)) (q - 1) F,
      IsDistChanTupleSupported D q ⟨0, by omega⟩ P₁ →
      (∀ a : Fin (q - 1), chanBracket P₁ (E a) = 0) →
      P₁ = 0 := by
  dsimp only
  let D := intervalCirculant q d
  let E := intervalE q d hq F
  let hQ := intervalCirculant_qFree q d
  let hE := intervalE_supported hq hd F
  let n := q * d + 1
  -- Extract the exact three kernel equations for ANY `x : ChanVec (ZMod n) (q - 1) F`
  -- satisfying `∀ a, chanBracket x (E a) = 0`!
  have hker_eqs : ∀ x : ChanVec (ZMod n) (q - 1) F,
      (∀ a : Fin (q - 1), chanBracket x (E a) = 0) →
      (∀ i m : ZMod n, (x ⟨1, by omega⟩).2 i (i + m) = (x ⟨0, by omega⟩).1 i (i + m - (d : ZMod n))) ∧
      (∀ j : Fin (q - 1), 2 ≤ j.val → ∀ i m : ZMod n, (x j).2 i (i + m) = 0) ∧
      (∀ i m : ZMod n,
        (x ⟨1, by omega⟩).1 i (i + m) +
        (∑ j : Fin (q - 1), if 2 ≤ j.val then (x j).1 i (i + m - ((j.val * d : ℕ) : ZMod n)) else 0) -
        (x ⟨0, by omega⟩).2 i (i + m - (((q - 1) * d : ℕ) : ZMod n)) -
        (x ⟨1, by omega⟩).2 i (i + m) = 0) := by
    intro x hbr
    -- Equation 1 (`a = 0`): `v_1(m) = u_0(m - d)`.
    have heq0 : ∀ i m : ZMod n,
        (x ⟨1, by omega⟩).2 i (i + m) = (x ⟨0, by omega⟩).1 i (i + m - (d : ZMod n)) := by
      intro i m
      have h0 := congrFun (congrFun (hbr ⟨0, by omega⟩) i) (i + m)
      simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.zero_apply] at h0
      have hsum1 : ∑ j : Fin (q - 1), ((x j).1 * (E ⟨0, by omega⟩ j).2) i (i + m) =
          (x ⟨0, by omega⟩).1 i (i + m - (d : ZMod n)) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have ha : (0 : ℕ) < q - 2 := by omega
          simp only [E, intervalE, ha, ↓reduceIte, and_self]
          exact mul_shiftMat_apply d (x ⟨0, by omega⟩).1 i (i + m)
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          have ha : (0 : ℕ) < q - 2 := by omega
          simp [E, intervalE, ha, hj0]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      have hsum2 : ∑ j : Fin (q - 1), ((x j).2 * (E ⟨0, by omega⟩ j).1) i (i + m) =
          (x ⟨1, by omega⟩).2 i (i + m) := by
        rw [Finset.sum_eq_single ⟨1, by omega⟩]
        · have ha : (0 : ℕ) < q - 2 := by omega
          simp only [E, intervalE, ha, ↓reduceIte]
          rw [mul_shiftMat_apply 0 (x ⟨1, by omega⟩).2 i (i + m)]; simp
        · intro j _ hj
          have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
          have ha : (0 : ℕ) < q - 2 := by omega
          simp [E, intervalE, ha, hj1]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [Finset.sum_sub_distrib, hsum1, hsum2] at h0
      exact (sub_eq_zero.mp h0).symm
    -- Equation 2 (`1 ≤ a < q - 2`): `v_{a+1} = 0`.
    have heq_mid : ∀ j : Fin (q - 1), 2 ≤ j.val → ∀ i m : ZMod n, (x j).2 i (i + m) = 0 := by
      intro j hj2 i m
      let a : Fin (q - 1) := ⟨j.val - 1, by omega⟩
      have ha : a.val < q - 2 := by dsimp [a]; omega
      have ha0 : a.val ≠ 0 := by dsimp [a]; omega
      have h0 := congrFun (congrFun (hbr a) i) (i + m)
      simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.zero_apply] at h0
      have hsum1 : ∑ k : Fin (q - 1), ((x k).1 * (E a k).2) i (i + m) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [E, intervalE, ha, ha0]
      have hsum2 : ∑ k : Fin (q - 1), ((x k).2 * (E a k).1) i (i + m) = (x j).2 i (i + m) := by
        rw [Finset.sum_eq_single j]
        · have hja : j.val = a.val + 1 := by dsimp [a]; omega
          simp only [E, intervalE, ha, hja, ↓reduceIte]
          rw [mul_shiftMat_apply 0 (x j).2 i (i + m)]; simp
        · intro k _ hkj
          have hka : k.val ≠ a.val + 1 := fun h => hkj (Fin.ext (by dsimp [a] at h; omega))
          simp [E, intervalE, ha, hka]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [Finset.sum_sub_distrib, hsum1, hsum2, zero_sub, neg_eq_zero] at h0
      exact h0
    -- Equation 3 (`a = q - 2`, last equation).
    have heq_last : ∀ i m : ZMod n,
        (x ⟨1, by omega⟩).1 i (i + m) +
        (∑ j : Fin (q - 1), if 2 ≤ j.val then (x j).1 i (i + m - ((j.val * d : ℕ) : ZMod n)) else 0) -
        (x ⟨0, by omega⟩).2 i (i + m - (((q - 1) * d : ℕ) : ZMod n)) -
        (x ⟨1, by omega⟩).2 i (i + m) = 0 := by
      intro i m
      let a : Fin (q - 1) := ⟨q - 2, by omega⟩
      have ha : ¬ a.val < q - 2 := by dsimp [a]; omega
      have h0 := congrFun (congrFun (hbr a) i) (i + m)
      simp only [chanBracket, Matrix.sum_apply, Matrix.sub_apply, Matrix.zero_apply] at h0
      rw [Finset.sum_sub_distrib] at h0
      have hsum1 : ∑ j : Fin (q - 1), ((x j).1 * (E a j).2) i (i + m) =
          (x ⟨1, by omega⟩).1 i (i + m) +
          ∑ j : Fin (q - 1), if 2 ≤ j.val then (x j).1 i (i + m - ((j.val * d : ℕ) : ZMod n)) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin (q - 1)))]
        congr 1
        · simp only [E, intervalE, ha, ↓reduceIte]
          rw [mul_shiftMat_apply 0 (x ⟨1, by omega⟩).1 i (i + m)]; simp
        · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨1, by omega⟩ : Fin (q - 1)))]
          have h1z : (if 2 ≤ (⟨1, by omega⟩ : Fin (q - 1)).val then
              (x ⟨1, by omega⟩).1 i (i + m - ((1 * d : ℕ) : ZMod n)) else 0) = 0 := by simp
          rw [h1z, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hj2 : 2 ≤ j.val
          · simp only [E, intervalE, ha, hj1, hj2, ↓reduceIte]
            exact mul_shiftMat_apply (j.val * d) (x j).1 i (i + m)
          · simp [E, intervalE, ha, hj1, hj2]
      have hsum2 : ∑ j : Fin (q - 1), ((x j).2 * (E a j).1) i (i + m) =
          (x ⟨0, by omega⟩).2 i (i + m - (((q - 1) * d : ℕ) : ZMod n)) +
          (x ⟨1, by omega⟩).2 i (i + m) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (q - 1)))]
        have h1mem : (⟨1, by omega⟩ : Fin (q - 1)) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
          Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
            Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hrest : ∑ j ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin (q - 1))).erase ⟨1, by omega⟩,
            ((x j).2 * (E a j).1) i (i + m) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj1 : j.val ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
          have hj0 : j.val ≠ 0 := fun h =>
            (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
          simp [E, intervalE, ha, hj0, hj1]
        rw [hrest, add_zero]
        congr 1
        · simp only [E, intervalE, ha, ↓reduceIte]
          exact mul_shiftMat_apply ((q - 1) * d) (x ⟨0, by omega⟩).2 i (i + m)
        · simp only [E, intervalE, ha, ↓reduceIte, one_ne_zero]
          rw [mul_shiftMat_apply 0 (x ⟨1, by omega⟩).2 i (i + m)]; simp
      rw [hsum1, hsum2] at h0
      linear_combination h0
    exact ⟨heq0, heq_mid, heq_last⟩
  -- Helper: `(a - b).val` in `ZMod n` when `0 ≤ a, b < n`.
  have hsub_val : ∀ (a b : ℕ), a < n → b < n →
      (((a : ZMod n) - (b : ZMod n)).val) = if b ≤ a then a - b else n + a - b := by
    intro a b ha hb
    split_ifs with hba
    · have : (a : ZMod n) - (b : ZMod n) = ((a - b : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hba]
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    · have : (a : ZMod n) - (b : ZMod n) = ((n + a - b : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [this, ZMod.val_natCast_of_lt (by omega)]
  -- Part A: Injectivity (hence bijectivity) of `Φ` on `distChanX D q F`.
  let Φ := channelPhi (distChanZ D q F) (distChanX D q F) E
    (fun a _ hx => distChan_bracket_X_E hQ hE a hx)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ hΦ0
    apply Subtype.ext
    have hbr : ∀ a : Fin (q - 1), chanBracket x (E a) = 0 := fun a =>
      congrArg Subtype.val (congrFun hΦ0 a)
    obtain ⟨heq0, heq_mid, heq_last⟩ := hker_eqs x hbr
    -- Helper: `(x j).1 i (i + m) = 0` unless `1 ≤ m.val ≤ d`.
    have hu_supp : ∀ (j : Fin (q - 1)) (i m : ZMod n),
        ¬ (1 ≤ m.val ∧ m.val ≤ d) → (x j).1 i (i + m) = 0 := by
      intro j i m hnot
      apply (hx j).1 i (i + m)
      intro hp
      have h1 := (posReach_one_iff D i (i + m)).mp hp
      simp only [D, intervalCirculant, add_sub_cancel_left] at h1
      exact hnot h1
    -- Helper: `(x 0).2 i (i + m) = 0` unless `1 ≤ m.val ≤ d`.
    have hv0_supp : ∀ (i m : ZMod n),
        ¬ (1 ≤ m.val ∧ m.val ≤ d) → (x ⟨0, by omega⟩).2 i (i + m) = 0 := by
      intro i m hnot
      apply (hx ⟨0, by omega⟩).2 i (i + m)
      intro hp
      have h1 := (posReach_one_iff D i (i + m)).mp hp
      simp only [D, intervalCirculant, add_sub_cancel_left] at h1
      exact hnot h1
    -- Show `u_j = 0` for all `j` and `v_0 = 0` by evaluating `heq_last` on the `q` disjoint blocks!
    have hall_u0 : ∀ (j : Fin (q - 1)) (i : ZMod n) (k : ℕ), 1 ≤ k → k ≤ d →
        (x j).1 i (i + (k : ZMod n)) = 0 := by
      intro j i k hk1 hkd
      have hk_lt : k < n := by
        have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
      by_cases hj1 : j.val = 1
      · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
        have hL := heq_last i (k : ZMod n)
        rw [heq0] at hL
        have hm0 : ((k : ZMod n) - (d : ZMod n)).val = n + k - d ∨
            ((k : ZMod n) - (d : ZMod n)).val = 0 := by
          rw [hsub_val k d hk_lt (by have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega)]
          split_ifs with hdk
          · right; omega
          · left; rfl
        have h1 : (x ⟨0, by omega⟩).1 i (i + (k : ZMod n) - (d : ZMod n)) = 0 := by
          rw [add_sub_assoc]
          apply hu_supp ⟨0, by omega⟩ i ((k : ZMod n) - (d : ZMod n))
          rcases hm0 with h | h <;> (rw [h]; have : 3 * d ≤ q * d := Nat.mul_le_mul_right d hq; omega)
        have h2 : (x ⟨0, by omega⟩).2 i (i + (k : ZMod n) - (((q - 1) * d : ℕ) : ZMod n)) = 0 := by
          rw [add_sub_assoc]
          apply hv0_supp i ((k : ZMod n) - (((q - 1) * d : ℕ) : ZMod n))
          have hlt2 : (q - 1) * d < n := by
            have : (q - 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
          rw [hsub_val k ((q - 1) * d) hk_lt hlt2]
          have h3 : 2 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
          have hnot : ¬ (q - 1) * d ≤ k := by omega
          rw [ite_eq_right hnot]
          have : (q - 1) * d + d = q * d := by
            have hq1 : (q - 1) + 1 = q := by omega
            calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
              _ = q * d := by rw [hq1]
          omega
        have h3 : ∑ j' : Fin (q - 1), (if 2 ≤ j'.val then
            (x j').1 i (i + (k : ZMod n) - ((j'.val * d : ℕ) : ZMod n)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          split_ifs with hj2
          · rw [add_sub_assoc]
            apply hu_supp j' i ((k : ZMod n) - ((j'.val * d : ℕ) : ZMod n))
            have hlt' : j'.val * d < n := by
              have : j'.val * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
            rw [hsub_val k (j'.val * d) hk_lt hlt']
            have hge2d : 2 * d ≤ j'.val * d := Nat.mul_le_mul_right d hj2
            have hnot : ¬ j'.val * d ≤ k := by omega
            rw [ite_eq_right hnot]
            have hle_qd : j'.val * d + d ≤ q * d := by
              have : j'.val + 1 ≤ q := by omega
              calc j'.val * d + d = (j'.val + 1) * d := by ring
                _ ≤ q * d := Nat.mul_le_mul_right d this
            omega
          · rfl
        rw [h1, h2, h3] at hL; simpa using hL
      · by_cases hj0 : j.val = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj_eq]
          let m_nat : ℕ := d + k
          have hm_lt : m_nat < n := by
            have : 3 * d ≤ q * d := Nat.mul_le_mul_right d hq; omega
          have hL := heq_last i (m_nat : ZMod n)
          rw [heq0] at hL
          have h1 : (x ⟨1, by omega⟩).1 i (i + (m_nat : ZMod n)) = 0 := by
            apply hu_supp ⟨1, by omega⟩ i (m_nat : ZMod n)
            rw [ZMod.val_natCast_of_lt hm_lt]; omega
          have h2 : (x ⟨0, by omega⟩).2 i (i + (m_nat : ZMod n) - (((q - 1) * d : ℕ) : ZMod n)) = 0 := by
            rw [add_sub_assoc]
            apply hv0_supp i ((m_nat : ZMod n) - (((q - 1) * d : ℕ) : ZMod n))
            have hlt2 : (q - 1) * d < n := by
              have : (q - 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
            rw [hsub_val m_nat ((q - 1) * d) hm_lt hlt2]
            have hqd : (q - 1) * d + d = q * d := by
              have : (q - 1) + 1 = q := by omega
              calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
                _ = q * d := by rw [this]
            have h2d : 2 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
            dsimp only [m_nat]
            split_ifs with hle <;> omega
          have h3 : ∑ j' : Fin (q - 1), (if 2 ≤ j'.val then
              (x j').1 i (i + (m_nat : ZMod n) - ((j'.val * d : ℕ) : ZMod n)) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j' _ => ?_
            split_ifs with hj2
            · rw [add_sub_assoc]
              apply hu_supp j' i ((m_nat : ZMod n) - ((j'.val * d : ℕ) : ZMod n))
              have hlt' : j'.val * d < n := by
                have : j'.val * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
              rw [hsub_val m_nat (j'.val * d) hm_lt hlt']
              have hge2d : 2 * d ≤ j'.val * d := Nat.mul_le_mul_right d hj2
              have hle_qd : j'.val * d + d ≤ q * d := by
                have : j'.val + 1 ≤ q := by omega
                calc j'.val * d + d = (j'.val + 1) * d := by ring
                  _ ≤ q * d := Nat.mul_le_mul_right d this
              split_ifs with hle <;> omega
            · rfl
          have hsub_d : i + (m_nat : ZMod n) - (d : ZMod n) = i + (k : ZMod n) := by
            dsimp [m_nat]; push_cast; ring
          rw [h1, h2, h3, hsub_d] at hL; simpa using hL
        · have hj2 : 2 ≤ j.val := by omega
          let m_nat : ℕ := j.val * d + k
          have hm_lt : m_nat < n := by
            have : (j.val + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
            have : j.val * d + d = (j.val + 1) * d := by ring
            omega
          have hL := heq_last i (m_nat : ZMod n)
          rw [heq0] at hL
          have hge2d : 2 * d ≤ j.val * d := Nat.mul_le_mul_right d hj2
          have h1 : (x ⟨1, by omega⟩).1 i (i + (m_nat : ZMod n)) = 0 := by
            apply hu_supp ⟨1, by omega⟩ i (m_nat : ZMod n)
            rw [ZMod.val_natCast_of_lt hm_lt]; omega
          have h2 : (x ⟨0, by omega⟩).1 i (i + (m_nat : ZMod n) - (d : ZMod n)) = 0 := by
            rw [add_sub_assoc]
            apply hu_supp ⟨0, by omega⟩ i ((m_nat : ZMod n) - (d : ZMod n))
            have hd_lt : d < n := by
              have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
            rw [hsub_val m_nat d hm_lt hd_lt, ite_eq_left (by omega)]
            omega
          have h3 : (x ⟨0, by omega⟩).2 i (i + (m_nat : ZMod n) - (((q - 1) * d : ℕ) : ZMod n)) = 0 := by
            rw [add_sub_assoc]
            apply hv0_supp i ((m_nat : ZMod n) - (((q - 1) * d : ℕ) : ZMod n))
            have hlt2 : (q - 1) * d < n := by
              have : (q - 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
            rw [hsub_val m_nat ((q - 1) * d) hm_lt hlt2]
            have hle_j : j.val * d + d ≤ (q - 1) * d := by
              have : j.val + 1 ≤ q - 1 := by omega
              calc j.val * d + d = (j.val + 1) * d := by ring
                _ ≤ (q - 1) * d := Nat.mul_le_mul_right d this
            have hqd : (q - 1) * d + d = q * d := by
              have : (q - 1) + 1 = q := by omega
              calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
                _ = q * d := by rw [this]
            dsimp only [m_nat]
            split_ifs with hle <;> omega
          have h4 : ∑ j' : Fin (q - 1), (if 2 ≤ j'.val then
              (x j').1 i (i + (m_nat : ZMod n) - ((j'.val * d : ℕ) : ZMod n)) else 0) =
              (x j).1 i (i + (k : ZMod n)) := by
            rw [Finset.sum_eq_single j]
            · rw [ite_eq_left hj2]
              have hsub_j : i + (m_nat : ZMod n) - ((j.val * d : ℕ) : ZMod n) = i + (k : ZMod n) := by
                dsimp [m_nat]; push_cast; ring
              rw [hsub_j]
            · intro j' _ hne
              split_ifs with hj'2
              · rw [add_sub_assoc]
                apply hu_supp j' i ((m_nat : ZMod n) - ((j'.val * d : ℕ) : ZMod n))
                have hlt' : j'.val * d < n := by
                  have : j'.val * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
                rw [hsub_val m_nat (j'.val * d) hm_lt hlt']
                have hne_val : j'.val ≠ j.val := fun h => hne (Fin.ext h)
                by_cases hltj : j'.val < j.val
                · have hle : j'.val * d + d ≤ j.val * d := by
                    have : j'.val + 1 ≤ j.val := by omega
                    calc j'.val * d + d = (j'.val + 1) * d := by ring
                      _ ≤ j.val * d := Nat.mul_le_mul_right d this
                  rw [ite_eq_left (by omega)]; omega
                · have hgt : j.val * d + d ≤ j'.val * d := by
                    have : j.val + 1 ≤ j'.val := by omega
                    calc j.val * d + d = (j.val + 1) * d := by ring
                      _ ≤ j'.val * d := Nat.mul_le_mul_right d this
                  have hqd : j'.val * d + d ≤ q * d := by
                    have : j'.val + 1 ≤ q := by omega
                    calc j'.val * d + d = (j'.val + 1) * d := by ring
                      _ ≤ q * d := Nat.mul_le_mul_right d this
                  dsimp only [m_nat]
                  split_ifs with hle <;> omega
              · rfl
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          rw [h1, h2, h3, h4] at hL; simpa using hL
    have hu_all : ∀ j : Fin (q - 1), (x j).1 = 0 := by
      intro j; ext i k
      have hdiff : k = i + ((k - i).val : ZMod n) := by rw [ZMod.natCast_zmod_val]; ring
      rw [hdiff]
      by_cases h : 1 ≤ (k - i).val ∧ (k - i).val ≤ d
      · exact hall_u0 j i (k - i).val h.1 h.2
      · exact hu_supp j i ((k - i).val : ZMod n) (by rwa [ZMod.val_natCast_of_lt (ZMod.val_lt _)])
    have hv_all : ∀ j : Fin (q - 1), (x j).2 = 0 := by
      intro j
      by_cases hj2 : 2 ≤ j.val
      · ext i k
        have hdiff : k = i + (k - i) := by ring
        rw [hdiff]; exact heq_mid j hj2 i (k - i)
      · by_cases hj1 : j.val = 1
        · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
          ext i k
          have hdiff : k = i + (k - i) := by ring
          rw [hdiff, heq0, hu_all ⟨0, by omega⟩]; rfl
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [hj_eq]
          ext i k
          have hL := heq_last i ((k - i) + (((q - 1) * d : ℕ) : ZMod n))
          have h1 : (x ⟨1, by omega⟩).1 = 0 := hu_all ⟨1, by omega⟩
          have h2 : ∀ j' : Fin (q - 1), (x j').1 = 0 := hu_all
          have h3 : (x ⟨1, by omega⟩).2 i (i + ((k - i) + (((q - 1) * d : ℕ) : ZMod n))) = 0 := by
            rw [heq0, hu_all ⟨0, by omega⟩]; rfl
          have harg : i + (k - i + (((q - 1) * d : ℕ) : ZMod n)) - (((q - 1) * d : ℕ) : ZMod n) = k := by
            ring
          rw [h3, harg] at hL
          simp [h1, h2] at hL
          exact hL
    funext j; exact Prod.ext (hu_all j) (hv_all j)
  -- Bijectivity of `Φ` from injectivity + equal dimensions!
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hΦ_inj⟩
    -- Compute `dim X` and `dim (∀ a, Z a)` via `distance_channel_excess` summed over rows `i`!
    -- Even simpler: direct row-decomposition equivalence for `distChanX` and `distChanZ`!
    have hX_dim : Module.finrank F (distChanX D q F) =
        ∑ i : ZMod n, Module.finrank F (rowChanSubspace (distChanX D q F) i) := by
      let eX : distChanX D q F ≃ₗ[F] (∀ i : ZMod n, rowChanSubspace (distChanX D q F) i) :=
        { toFun := fun x i => ⟨rowProjChan i x.1, distChanX_rowProj i x.2,
            fun u hu j k => by simp [rowProjChan, rowProjMat, hu]⟩
          invFun := fun f => ⟨∑ i : ZMod n, (f i).1, Submodule.sum_mem _ fun i _ => (f i).2.1⟩
          left_inv := fun x => by
            apply Subtype.ext; funext j; apply Prod.ext <;> ext i k
            · simp only [Finset.sum_apply, Prod.fst_sum, Matrix.sum_apply, rowProjChan, rowProjMat]
              rw [Finset.sum_eq_single i]
              · simp
              · intro u _ hu; simp [hu.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · simp only [Finset.sum_apply, Prod.snd_sum, Matrix.sum_apply, rowProjChan, rowProjMat]
              rw [Finset.sum_eq_single i]
              · simp
              · intro u _ hu; simp [hu.symm]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
          right_inv := fun f => by
            funext i; apply Subtype.ext; funext j; apply Prod.ext <;> ext u k
            · simp only [rowProjChan, rowProjMat, Finset.sum_apply, Prod.fst_sum, Matrix.sum_apply]
              split_ifs with hu
              · subst hu
                rw [Finset.sum_eq_single u]
                · intro v _ hv; exact ((f v).2.2 u hv.symm j k).1
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · exact ((f i).2.2 u hu j k).1.symm
            · simp only [rowProjChan, rowProjMat, Finset.sum_apply, Prod.snd_sum, Matrix.sum_apply]
              split_ifs with hu
              · subst hu
                rw [Finset.sum_eq_single u]
                · intro v _ hv; exact ((f v).2.2 u hv.symm j k).2
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · exact ((f i).2.2 u hu j k).2.symm
          map_add' := fun _ _ => by
            funext i; apply Subtype.ext; funext j; apply Prod.ext <;> ext u k <;>
              simp [rowProjChan, rowProjMat] <;> split_ifs <;> simp
          map_smul' := fun _ _ => by
            funext i; apply Subtype.ext; funext j; apply Prod.ext <;> ext u k <;>
              simp [rowProjChan, rowProjMat] }
      rw [eX.finrank_eq, Module.finrank_pi_fintype]
    have hZ_dim : Module.finrank F (∀ a : Fin (q - 1), distChanZ D q F a) =
        ∑ i : ZMod n, ∑ a : Fin (q - 1), Module.finrank F (rowMatSubspace (distChanZ D q F a) i) := by
      rw [Module.finrank_pi_fintype, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      let eZ : distChanZ D q F a ≃ₗ[F] (∀ i : ZMod n, rowMatSubspace (distChanZ D q F a) i) :=
        { toFun := fun M i => ⟨rowProjMat i M.1,
            fun u k hnot => by dsimp [rowProjMat]; split_ifs; exact M.2 u k hnot; rfl,
            fun u hu k => by simp [rowProjMat, hu]⟩
          invFun := fun f => ⟨∑ i : ZMod n, (f i).1, Submodule.sum_mem _ fun i _ => (f i).2.1⟩
          left_inv := fun M => by
            apply Subtype.ext; ext i k
            simp only [Matrix.sum_apply, rowProjMat]
            rw [Finset.sum_eq_single i]
            · simp
            · intro u _ hu; simp [hu.symm]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          right_inv := fun f => by
            funext i; apply Subtype.ext; ext u k
            simp only [rowProjMat, Matrix.sum_apply]
            split_ifs with hu
            · subst hu
              rw [Finset.sum_eq_single u]
              · intro v _ hv; exact (f v).2.2 u hv.symm k
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · exact ((f i).2.2 u hu k).symm
          map_add' := fun _ _ => by
            funext i; apply Subtype.ext; ext u k; simp [rowProjMat]; split_ifs <;> simp
          map_smul' := fun _ _ => by
            funext i; apply Subtype.ext; ext u k; simp [rowProjMat] }
      rw [eZ.finrank_eq, Module.finrank_pi_fintype]
    rw [hX_dim, hZ_dim]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hex : Module.finrank F (rowChanSubspace (distChanX D q F) i) + (outBall D i q \ {i}).card =
        (∑ a : Fin (q - 1), Module.finrank F (rowMatSubspace (distChanZ D q F a) i)) +
          q * (D.outN {i}).card := (distance_channel_excess hq hQ F).2.2.2 i
    have hAq : (outBall D i q \ {i}).card = q * d := by
      have hset : outBall D i q \ {i} = Finset.univ.erase i := by
        ext j
        rw [mem_outBall_sdiff_iff, Finset.mem_erase, posReach, intervalCirculant_reachLe_iff hd le_rfl]
        simp only [Finset.mem_univ, and_true, ne_comm]
        have hlt : (j - i).val < q * d + 1 := ZMod.val_lt _
        exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      omega
    have hO1 : (D.outN {i}).card = d := by
      have hset : D.outN {i} = (Finset.Icc 1 d).image (fun s : ℕ => i + (s : ZMod n)) := by
        ext j
        simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, Finset.mem_image,
          Finset.mem_Icc, D, intervalCirculant]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(j - i).val, ⟨h1, h2⟩, by rw [ZMod.natCast_zmod_val]; ring⟩
        · rintro ⟨s, ⟨hs1, hsd⟩, rfl⟩
          have hslt : s < n := by
            have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
          simp [ZMod.val_natCast_of_lt hslt, hs1, hsd]
      rw [hset, Finset.card_image_of_injOn]
      · simp
      · intro s₁ hs₁ s₂ hs₂ hEq
        have h1 := Finset.mem_Icc.mp hs₁
        have h2 := Finset.mem_Icc.mp hs₂
        have hlt1 : s₁ < n := by have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
        have hlt2 : s₂ < n := by have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
        have hcast : (s₁ : ZMod n) = (s₂ : ZMod n) := add_left_cancel hEq
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    rw [hAq, hO1] at hex
    omega
  -- Part B: First-channel cross-solution forced zero (`P₁ = 0`).
  refine ⟨hQ, hE, hΦ_bij, fun P₁ hP₁ hbr => ?_⟩
  obtain ⟨heq0, heq_mid, heq_last⟩ := hker_eqs P₁ hbr
  have hu0_supp : ∀ (i m : ZMod n), ¬ (m.val ≤ d) → (P₁ ⟨0, by omega⟩).1 i (i + m) = 0 := by
    intro i m hnot
    apply (hP₁ ⟨0, by omega⟩).1 i (i + m)
    rintro ⟨_, hr⟩
    rw [intervalCirculant_reachLe_iff hd (by omega), add_sub_cancel_left] at hr
    exact hnot (by simpa using hr)
  have hu1_supp : ∀ (i m : ZMod n), m ≠ 0 → (P₁ ⟨1, by omega⟩).1 i (i + m) = 0 := by
    intro i m hm0
    apply (hP₁ ⟨1, by omega⟩).1 i (i + m)
    rintro ⟨_, hr⟩
    rw [intervalCirculant_reachLe_iff hd (by omega), add_sub_cancel_left] at hr
    have hv0 : m.val = 0 := by simpa using hr
    exact hm0 ((ZMod.val_eq_zero m).mp hv0)
  have hu_hi : ∀ (j : Fin (q - 1)), 2 ≤ j.val → (P₁ j).1 = 0 := by
    intro j hj2; ext i k
    apply (hP₁ j).1 i k
    rintro ⟨hle, _⟩; dsimp at hle; omega
  have hv_supp : ∀ (j : Fin (q - 1)) (i m : ZMod n), ¬ (m.val ≤ d) → (P₁ j).2 i (i + m) = 0 := by
    intro j i m hnot
    apply (hP₁ j).2 i (i + m)
    intro hr
    unfold distChanPEEvenPat at hr
    rw [intervalCirculant_reachLe_iff hd (by omega), add_sub_cancel_left] at hr
    exact hnot (by simpa using hr)
  -- Step 1: `u_0` is supported only at `0` (from `v_1(m) = u_0(m - d)` for `d + 1 ≤ m ≤ 2d`).
  have hu0_pos_zero : ∀ (i : ZMod n) (k : ℕ), 1 ≤ k → k ≤ d →
      (P₁ ⟨0, by omega⟩).1 i (i + (k : ZMod n)) = 0 := by
    intro i k hk1 hkd
    have h1 := heq0 i ((d + k : ℕ) : ZMod n)
    have hlt : d + k < n := by
      have : 3 * d ≤ q * d := Nat.mul_le_mul_right d hq; omega
    have hv10 : (P₁ ⟨1, by omega⟩).2 i (i + ((d + k : ℕ) : ZMod n)) = 0 := by
      apply hv_supp ⟨1, by omega⟩ i ((d + k : ℕ) : ZMod n)
      rw [ZMod.val_natCast_of_lt hlt]; omega
    have hsub_d : i + ((d + k : ℕ) : ZMod n) - (d : ZMod n) = i + (k : ZMod n) := by
      push_cast; ring
    rw [hv10, hsub_d] at h1
    exact h1.symm
  have hu0_nz : ∀ (i m : ZMod n), m ≠ 0 → (P₁ ⟨0, by omega⟩).1 i (i + m) = 0 := by
    intro i m hm0
    by_cases hmd : m.val ≤ d
    · have hm_pos : 1 ≤ m.val := by
        by_contra h0; exact hm0 ((ZMod.val_eq_zero m).mp (by omega))
      have hcast : ((m.val : ℕ) : ZMod n) = m := ZMod.natCast_zmod_val m
      simpa [hcast] using hu0_pos_zero i m.val hm_pos hmd
    · exact hu0_supp i m hmd
  -- Step 2: `v_1(m) = 0` for `m ≠ d`, and `v_1(d) = u_0(0)`.
  have hv1_ne_d : ∀ (i m : ZMod n), m ≠ (d : ZMod n) → (P₁ ⟨1, by omega⟩).2 i (i + m) = 0 := by
    intro i m hmd
    rw [heq0, add_sub_assoc]
    exact hu0_nz i (m - (d : ZMod n)) (sub_ne_zero.mpr hmd)
  -- Step 3: From `heq_last` at `m = 0`, `u_1(0) = 0`.
  have hu1_zero : ∀ i : ZMod n, (P₁ ⟨1, by omega⟩).1 i i = 0 := by
    intro i
    have hL := heq_last i 0
    have hsum0 : ∑ j : Fin (q - 1), (if 2 ≤ j.val then
        (P₁ j).1 i (i + 0 - ((j.val * d : ℕ) : ZMod n)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs with hj2; rw [hu_hi j hj2]; rfl; rfl
    have hv10 : (P₁ ⟨1, by omega⟩).2 i (i + 0) = 0 := by
      apply hv1_ne_d i 0
      intro h0
      have hd_lt : d < n := by have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt hd_lt] at hval; omega
    have hv00 : (P₁ ⟨0, by omega⟩).2 i (i + 0 - (((q - 1) * d : ℕ) : ZMod n)) = 0 := by
      rw [add_zero, show i - (((q - 1) * d : ℕ) : ZMod n) =
        i + ((0 : ZMod n) - (((q - 1) * d : ℕ) : ZMod n)) by ring]
      apply hv_supp ⟨0, by omega⟩ i ((0 : ZMod n) - (((q - 1) * d : ℕ) : ZMod n))
      have hlt2 : (q - 1) * d < n := by
        have : (q - 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
      rw [show (0 : ZMod n) = ((0 : ℕ) : ZMod n) from rfl, hsub_val 0 ((q - 1) * d) (by omega) hlt2]
      have hpos : 0 < (q - 1) * d := Nat.mul_pos (by omega) hd
      rw [ite_eq_right (by omega)]
      have hqd : (q - 1) * d + d = q * d := by
        have : (q - 1) + 1 = q := by omega
        calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
          _ = q * d := by rw [this]
      omega
    rw [hsum0, hv10, hv00] at hL; simpa using hL
  have hu1_all : (P₁ ⟨1, by omega⟩).1 = 0 := by
    ext i k
    by_cases hik : k = i
    · rw [hik]; exact hu1_zero i
    · have hdiff : k = i + (k - i) := by ring
      rw [hdiff]; exact hu1_supp i (k - i) (sub_ne_zero.mpr hik)
  -- Step 4: From `heq_last` at `m = d`, `v_1(d) = 0`, hence `u_0(0) = 0` and `u_0 = 0`, `v_1 = 0`.
  have hv1_d_zero : ∀ i : ZMod n, (P₁ ⟨1, by omega⟩).2 i (i + (d : ZMod n)) = 0 := by
    intro i
    have hL := heq_last i (d : ZMod n)
    have hsum0 : ∑ j : Fin (q - 1), (if 2 ≤ j.val then
        (P₁ j).1 i (i + (d : ZMod n) - ((j.val * d : ℕ) : ZMod n)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs with hj2; rw [hu_hi j hj2]; rfl; rfl
    have hv0d : (P₁ ⟨0, by omega⟩).2 i (i + (d : ZMod n) - (((q - 1) * d : ℕ) : ZMod n)) = 0 := by
      rw [add_sub_assoc]
      apply hv_supp ⟨0, by omega⟩ i ((d : ZMod n) - (((q - 1) * d : ℕ) : ZMod n))
      have hd_lt : d < n := by have : d ≤ q * d := Nat.le_mul_of_pos_left d (by omega); omega
      have hlt2 : (q - 1) * d < n := by
        have : (q - 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega); omega
      rw [hsub_val d ((q - 1) * d) hd_lt hlt2]
      have hge2d : 2 * d ≤ (q - 1) * d := Nat.mul_le_mul_right d (by omega)
      rw [ite_eq_right (by omega)]
      have hqd : (q - 1) * d + d = q * d := by
        have : (q - 1) + 1 = q := by omega
        calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
          _ = q * d := by rw [this]
      omega
    rw [hu1_all, hsum0, hv0d] at hL; simpa using hL
  have hu0_all : (P₁ ⟨0, by omega⟩).1 = 0 := by
    ext i k
    by_cases hik : k = i
    · rw [hik]
      have h1 := heq0 i (d : ZMod n)
      rw [hv1_d_zero i, add_sub_cancel_right] at h1
      exact h1.symm
    · have hdiff : k = i + (k - i) := by ring
      rw [hdiff]; exact hu0_nz i (k - i) (sub_ne_zero.mpr hik)
  have hv1_all : (P₁ ⟨1, by omega⟩).2 = 0 := by
    ext i k
    have hdiff : k = i + (k - i) := by ring
    rw [hdiff, heq0, hu0_all]; rfl
  -- Step 5: From `heq_last`, `v_0 = 0` everywhere.
  have hv0_all : (P₁ ⟨0, by omega⟩).2 = 0 := by
    ext i k
    have hL := heq_last i ((k - i) + (((q - 1) * d : ℕ) : ZMod n))
    have hsum0 : ∑ j : Fin (q - 1), (if 2 ≤ j.val then
        (P₁ j).1 i (i + ((k - i) + (((q - 1) * d : ℕ) : ZMod n)) - ((j.val * d : ℕ) : ZMod n))
        else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by split_ifs with hj2; rw [hu_hi j hj2]; rfl; rfl
    have harg : i + (k - i + (((q - 1) * d : ℕ) : ZMod n)) - (((q - 1) * d : ℕ) : ZMod n) = k := by
      ring
    rw [hu1_all, hv1_all, hsum0, harg] at hL
    simpa using hL
  funext j
  by_cases hj2 : 2 ≤ j.val
  · refine Prod.ext (hu_hi j hj2) ?_
    ext i k
    have hdiff : k = i + (k - i) := by ring
    rw [hdiff]; exact heq_mid j hj2 i (k - i)
  · by_cases hj1 : j.val = 1
    · have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1; rw [hj_eq]
      exact Prod.ext hu1_all hv1_all
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); rw [hj_eq]
      exact Prod.ext hu0_all hv0_all

end TightCirculantObstruction

end DATG.Core.DistanceChannel

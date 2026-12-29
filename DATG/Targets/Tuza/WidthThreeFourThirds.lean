/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza.WidthThreeFourThirdsCert
import DATG.Core.ProfileAutomaton
import DATG.Core.DirectedTreewidth
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.WidthThreeFourThirds — Sharp `3τ ≤ 4ν` on Oriented Partial 3-Trees & Link-Cycle Theorem

Lean 4.35 formalization of Astra #126 §2:

1. **Exact Boundary Semantics & `TropicalProfileAutomaton` Instantiation (`§2.2`):**
   - Exact boundary cover cost `coverCost ℱ B X` (minimum `|C \ X|`) and packing cost
     `packCost ℱ B Y` (maximum edge-disjoint packing using boundary edges only inside `Y`) on a
     3-edge triangular boundary `B`.
   - Exact Join and Fold recurrences, `(d, f, g)` normalization, and pointwise domination bridging
     directly to `DATG.Core.ProfileAutomaton.TropicalProfileAutomaton`, `TropTree`, `evalTree`,
     `IsClosedTropicalFamily`, and `tropical_oneFacet_root_soundness`.
2. **Pure-Kernel Certificate Bridge (`WidthThreeFourThirdsCert`):**
   - Generic zero-loss soundness theorem decoding any verified `PackedCert` into an
     `IsClosedTropicalFamily` with `evalRoot ≤ 0`, instantiated for both the 60-state 4-sort
     oriented `a = 3` certificate and the 40-state 2-sort link-`C₃`-free `a = 2` certificate.
3. **3-Tree Facet-Ownership `TropTree` Decomposition (`§2.1`):**
   - Deterministic parent-facet relation `stepParent` on `3`-cliques of any `3`-tree `H`, proving
     exact partition of strictly descendant vertices and triangles at every facet and compiling
     any sorted triangle family into a `TropTree`.
4. **4-Sort Direction Labeling & Sharp Oriented Partial 3-Tree Tuza (`§2.3`):**
   - `oriented_partialThreeTree_hereditary_tuza_four_thirds`: for EVERY finite oriented
     (digon-free) partial `3`-tree `D` (arbitrary arc multiplicity) and EVERY subfamily `F` of
     directed triangles of `D`, `3 * tauSel D F ≤ 4 * nuSel D F`.
   - `oriented_partialThreeTree_tuza_four_thirds`: at `F = Finset.univ`, `3 * tauC3 D ≤ 4 * nuC3 D`.
5. **Link-Cycle Obstructions & Complete `a = 2` Characterization (`Theorem 2.1`):**
   - `wheel_odd_link_cycle_lower_bound`: any `(2j + 1)`-cycle in a vertex link `L_v` yields a
     subfamily with `ν = j`, `τ = j + 1`, and an incidence `(4j + 2)`-cycle.
   - `partialThreeTree_hereditary_three_halves_tfae`: complete equivalence for any triangle family
     on a partial `3`-tree between hereditary `2τ ≤ 3ν`, link triangle-freeness, and absence of
     incidence `6`-cycles.
-/

namespace DATG.Targets.Tuza.WidthThreeFourThirds

open DATG.Targets.Tuza.WidthThreeFourThirdsCert
open DATG.Core.ProfileAutomaton
open DATG.Core.ProfileAutomaton.TropicalProfileAutomaton
open DATG.Core.DirectedTreewidth
open DATG.Core.HoleRotation
open DATG.Core.TotalUnimodularity
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open scoped BigOperators

/-! ## Section 1: 3-Bit Boundary Masks, Exact `Int` Operators & `TropicalProfileAutomaton` -/

section AutomatonBridge

/-- Test bit `i ∈ Fin 3` of a 3-bit mask `m : Fin 8`. -/
def bitM (m : Fin 8) (i : Fin 3) : Bool :=
  Nat.beq ((m.val >>> i.val) % 2) 1

/-- Bitwise inclusion `x ⊆ z` on `Fin 8`. -/
def maskLe (x z : Fin 8) : Prop :=
  ∀ i : Fin 3, bitM x i = true → bitM z i = true

instance (x z : Fin 8) : Decidable (maskLe x z) := by
  unfold maskLe; infer_instance

/-- Popcount of a 3-bit mask. -/
def maskPop (m : Fin 8) : ℕ :=
  (if bitM m 0 then 1 else 0) + (if bitM m 1 then 1 else 0) + (if bitM m 2 then 1 else 0)

/-- Number of bits in `z \ x`. -/
def maskDiffPop (z x : Fin 8) : ℕ :=
  (if bitM z 0 && !bitM x 0 then 1 else 0) +
  (if bitM z 1 && !bitM x 1 then 1 else 0) +
  (if bitM z 2 && !bitM x 2 then 1 else 0)

/-- Disjoint union `u ⊔ v = y` of two 3-bit masks. -/
def maskDisjUnion (u v y : Fin 8) : Prop :=
  ∀ i : Fin 3, (bitM u i = false ∨ bitM v i = false) ∧ (bitM u i || bitM v i) = bitM y i

instance (u v y : Fin 8) : Decidable (maskDisjUnion u v y) := by
  unfold maskDisjUnion; infer_instance

/-- Build a 3-bit mask `Fin 8` from three Booleans. -/
def mkMask (b0 b1 b2 : Bool) : Fin 8 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> decide⟩

lemma bitM_mkMask (b0 b1 b2 : Bool) (i : Fin 3) :
    bitM (mkMask b0 b1 b2) i = match i.val with | 0 => b0 | 1 => b1 | _ => b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> fin_cases i <;> decide

/-- Cover restriction of base mask `x` and spoke mask `w` onto child `i : Fin 3`. -/
def coverRestrict (i : Fin 3) (x w : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => mkMask (bitM x 0) (bitM w 0) (bitM w 1)
  | 1 => mkMask (bitM x 1) (bitM w 1) (bitM w 2)
  | _ => mkMask (bitM x 2) (bitM w 0) (bitM w 2)

/-- Packing restriction of base mask `y` and spoke partition `m` onto child `i : Fin 3`. -/
def packRestrict (i : Fin 3) (y m : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => mkMask (bitM y 0) (bitM m 0) (bitM m 1)
  | 1 => mkMask (bitM y 1) (!bitM m 1) (bitM m 2)
  | _ => mkMask (bitM y 2) (!bitM m 0) (!bitM m 2)

lemma coverRestrict_0 (x w : Fin 8) :
    coverRestrict 0 x w = mkMask (bitM x 0) (bitM w 0) (bitM w 1) := rfl
lemma coverRestrict_1 (x w : Fin 8) :
    coverRestrict 1 x w = mkMask (bitM x 1) (bitM w 1) (bitM w 2) := rfl
lemma coverRestrict_2 (x w : Fin 8) :
    coverRestrict 2 x w = mkMask (bitM x 2) (bitM w 0) (bitM w 2) := rfl
lemma coverRestrict_eq_0 (x w : Fin 8) :
    coverRestrict ⟨0, by decide⟩ x w = mkMask (bitM x 0) (bitM w 0) (bitM w 1) := rfl
lemma coverRestrict_eq_1 (x w : Fin 8) :
    coverRestrict ⟨1, by decide⟩ x w = mkMask (bitM x 1) (bitM w 1) (bitM w 2) := rfl
lemma coverRestrict_eq_2 (x w : Fin 8) :
    coverRestrict ⟨2, by decide⟩ x w = mkMask (bitM x 2) (bitM w 0) (bitM w 2) := rfl
lemma packRestrict_0 (y m : Fin 8) :
    packRestrict 0 y m = mkMask (bitM y 0) (bitM m 0) (bitM m 1) := rfl
lemma packRestrict_1 (y m : Fin 8) :
    packRestrict 1 y m = mkMask (bitM y 1) (!bitM m 1) (bitM m 2) := rfl
lemma packRestrict_2 (y m : Fin 8) :
    packRestrict 2 y m = mkMask (bitM y 2) (!bitM m 0) (!bitM m 2) := rfl
lemma packRestrict_eq_0 (y m : Fin 8) :
    packRestrict ⟨0, by decide⟩ y m = mkMask (bitM y 0) (bitM m 0) (bitM m 1) := rfl
lemma packRestrict_eq_1 (y m : Fin 8) :
    packRestrict ⟨1, by decide⟩ y m = mkMask (bitM y 1) (!bitM m 1) (bitM m 2) := rfl
lemma packRestrict_eq_2 (y m : Fin 8) :
    packRestrict ⟨2, by decide⟩ y m = mkMask (bitM y 2) (!bitM m 0) (!bitM m 2) := rfl

/-- Finite minimum over `Fin 8`. -/
def fin8Min (f : Fin 8 → ℤ) : ℤ :=
  min (min (min (f 0) (f 1)) (min (f 2) (f 3)))
      (min (min (f 4) (f 5)) (min (f 6) (f 7)))

/-- Finite maximum over `Fin 8`. -/
def fin8Max (f : Fin 8 → ℤ) : ℤ :=
  max (max (max (f 0) (f 1)) (max (f 2) (f 3)))
      (max (max (f 4) (f 5)) (max (f 6) (f 7)))

lemma fin8Min_le (f : Fin 8 → ℤ) (i : Fin 8) : fin8Min f ≤ f i := by
  fin_cases i
  · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))

lemma le_fin8Min {f : Fin 8 → ℤ} {c : ℤ} (h : ∀ i : Fin 8, c ≤ f i) : c ≤ fin8Min f := by
  exact le_min (le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3)))
    (le_min (le_min (h 4) (h 5)) (le_min (h 6) (h 7)))

private lemma exists_min2 {f : Fin 8 → ℤ} {a b : ℤ}
    (ha : ∃ i : Fin 8, f i = a) (hb : ∃ i : Fin 8, f i = b) :
    ∃ i : Fin 8, f i = min a b := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

lemma exists_fin8Min (f : Fin 8 → ℤ) : ∃ i : Fin 8, f i = fin8Min f := by
  have h : ∀ k : Fin 8, ∃ i : Fin 8, f i = f k := fun k => ⟨k, rfl⟩
  exact exists_min2
    (exists_min2 (exists_min2 (h 0) (h 1)) (exists_min2 (h 2) (h 3)))
    (exists_min2 (exists_min2 (h 4) (h 5)) (exists_min2 (h 6) (h 7)))

lemma le_fin8Max (f : Fin 8 → ℤ) (i : Fin 8) : f i ≤ fin8Max f := by
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma fin8Max_le {f : Fin 8 → ℤ} {c : ℤ} (h : ∀ i : Fin 8, f i ≤ c) : fin8Max f ≤ c := by
  exact max_le (max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3)))
    (max_le (max_le (h 4) (h 5)) (max_le (h 6) (h 7)))

private lemma exists_max2 {f : Fin 8 → ℤ} {a b : ℤ}
    (ha : ∃ i : Fin 8, f i = a) (hb : ∃ i : Fin 8, f i = b) :
    ∃ i : Fin 8, f i = max a b := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

lemma exists_fin8Max (f : Fin 8 → ℤ) : ∃ i : Fin 8, f i = fin8Max f := by
  have h : ∀ k : Fin 8, ∃ i : Fin 8, f i = f k := fun k => ⟨k, rfl⟩
  exact exists_max2
    (exists_max2 (exists_max2 (h 0) (h 1)) (exists_max2 (h 2) (h 3)))
    (exists_max2 (exists_max2 (h 4) (h 5)) (exists_max2 (h 6) (h 7)))

/-- Exact `pay` operator over `ℤ`: `payInt raw x = min_{z ⊇ x} (raw z + |z \ x|)`. -/
def payInt (raw : Fin 8 → ℤ) (x : Fin 8) : ℤ :=
  if x.val = 0 then
    min (min (min (raw 0) (raw 1 + 1)) (min (raw 2 + 1) (raw 3 + 2)))
        (min (min (raw 4 + 1) (raw 5 + 2)) (min (raw 6 + 2) (raw 7 + 3)))
  else if x.val = 1 then min (min (raw 1) (raw 3 + 1)) (min (raw 5 + 1) (raw 7 + 2))
  else if x.val = 2 then min (min (raw 2) (raw 3 + 1)) (min (raw 6 + 1) (raw 7 + 2))
  else if x.val = 3 then min (raw 3) (raw 7 + 1)
  else if x.val = 4 then min (min (raw 4) (raw 5 + 1)) (min (raw 6 + 1) (raw 7 + 2))
  else if x.val = 5 then min (raw 5) (raw 7 + 1)
  else if x.val = 6 then min (raw 6) (raw 7 + 1)
  else raw 7

private lemma fin8_eq_mkMask (m : Fin 8) :
    m = mkMask (bitM m 0) (bitM m 1) (bitM m 2) := by
  fin_cases m <;> rfl

private lemma mkMask_fff : mkMask false false false = 0 := rfl
private lemma mkMask_tff : mkMask true false false = 1 := rfl
private lemma mkMask_ftf : mkMask false true false = 2 := rfl
private lemma mkMask_ttf : mkMask true true false = 3 := rfl
private lemma mkMask_fft : mkMask false false true = 4 := rfl
private lemma mkMask_tft : mkMask true false true = 5 := rfl
private lemma mkMask_ftt : mkMask false true true = 6 := rfl
private lemma mkMask_ttt : mkMask true true true = 7 := rfl

private lemma payInt_0 (raw : Fin 8 → ℤ) :
    payInt raw 0 = min (min (min (raw 0) (raw 1 + 1)) (min (raw 2 + 1) (raw 3 + 2)))
      (min (min (raw 4 + 1) (raw 5 + 2)) (min (raw 6 + 2) (raw 7 + 3))) := rfl
private lemma payInt_1 (raw : Fin 8 → ℤ) :
    payInt raw 1 = min (min (raw 1) (raw 3 + 1)) (min (raw 5 + 1) (raw 7 + 2)) := rfl
private lemma payInt_2 (raw : Fin 8 → ℤ) :
    payInt raw 2 = min (min (raw 2) (raw 3 + 1)) (min (raw 6 + 1) (raw 7 + 2)) := rfl
private lemma payInt_3 (raw : Fin 8 → ℤ) : payInt raw 3 = min (raw 3) (raw 7 + 1) := rfl
private lemma payInt_4 (raw : Fin 8 → ℤ) :
    payInt raw 4 = min (min (raw 4) (raw 5 + 1)) (min (raw 6 + 1) (raw 7 + 2)) := rfl
private lemma payInt_5 (raw : Fin 8 → ℤ) : payInt raw 5 = min (raw 5) (raw 7 + 1) := rfl
private lemma payInt_6 (raw : Fin 8 → ℤ) : payInt raw 6 = min (raw 6) (raw 7 + 1) := rfl
private lemma payInt_7 (raw : Fin 8 → ℤ) : payInt raw 7 = raw 7 := rfl

private lemma le_bit_cases {a b : Bool} (h : a = true → b = true) :
    (a = false ∧ b = false) ∨ (a = false ∧ b = true) ∨ (a = true ∧ b = true) := by
  cases a <;> cases b <;> simp_all

lemma payInt_le (raw : Fin 8 → ℤ) {x z : Fin 8} (hxz : maskLe x z) :
    payInt raw x ≤ raw z + (maskDiffPop z x : ℤ) := by
  rw [fin8_eq_mkMask x, fin8_eq_mkMask z]
  rcases le_bit_cases (hxz 0) with ⟨hx0, hz0⟩ | ⟨hx0, hz0⟩ | ⟨hx0, hz0⟩ <;>
  rcases le_bit_cases (hxz 1) with ⟨hx1, hz1⟩ | ⟨hx1, hz1⟩ | ⟨hx1, hz1⟩ <;>
  rcases le_bit_cases (hxz 2) with ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩ <;>
  (rw [hx0, hz0, hx1, hz1, hx2, hz2];
   simp only [mkMask_fff, mkMask_tff, mkMask_ftf, mkMask_ttf,
              mkMask_fft, mkMask_tft, mkMask_ftt, mkMask_ttt,
              payInt_0, payInt_1, payInt_2, payInt_3, payInt_4, payInt_5, payInt_6, payInt_7];
   try (rw [show (maskDiffPop _ _ : ℤ) = 0 from rfl, add_zero]);
   try (rw [show (maskDiffPop _ _ : ℤ) = 1 from rfl]);
   try (rw [show (maskDiffPop _ _ : ℤ) = 2 from rfl]);
   try (rw [show (maskDiffPop _ _ : ℤ) = 3 from rfl]);
   try simp only [min_le_iff, le_refl, or_true, true_or])

lemma le_payInt (raw : Fin 8 → ℤ) (x : Fin 8) {c : ℤ}
    (h : ∀ z : Fin 8, maskLe x z → c ≤ raw z + (maskDiffPop z x : ℤ)) :
    c ≤ payInt raw x := by
  fin_cases x
  · have h0 : c ≤ raw 0 := by simpa [show maskDiffPop 0 0 = 0 by decide] using h 0 (by decide)
    have h1 : c ≤ raw 1 + 1 := by simpa [show maskDiffPop 1 0 = 1 by decide] using h 1 (by decide)
    have h2 : c ≤ raw 2 + 1 := by simpa [show maskDiffPop 2 0 = 1 by decide] using h 2 (by decide)
    have h3 : c ≤ raw 3 + 2 := by simpa [show maskDiffPop 3 0 = 2 by decide] using h 3 (by decide)
    have h4 : c ≤ raw 4 + 1 := by simpa [show maskDiffPop 4 0 = 1 by decide] using h 4 (by decide)
    have h5 : c ≤ raw 5 + 2 := by simpa [show maskDiffPop 5 0 = 2 by decide] using h 5 (by decide)
    have h6 : c ≤ raw 6 + 2 := by simpa [show maskDiffPop 6 0 = 2 by decide] using h 6 (by decide)
    have h7 : c ≤ raw 7 + 3 := by simpa [show maskDiffPop 7 0 = 3 by decide] using h 7 (by decide)
    exact le_min (le_min (le_min h0 h1) (le_min h2 h3)) (le_min (le_min h4 h5) (le_min h6 h7))
  · have h1 : c ≤ raw 1 := by simpa [show maskDiffPop 1 1 = 0 by decide] using h 1 (by decide)
    have h3 : c ≤ raw 3 + 1 := by simpa [show maskDiffPop 3 1 = 1 by decide] using h 3 (by decide)
    have h5 : c ≤ raw 5 + 1 := by simpa [show maskDiffPop 5 1 = 1 by decide] using h 5 (by decide)
    have h7 : c ≤ raw 7 + 2 := by simpa [show maskDiffPop 7 1 = 2 by decide] using h 7 (by decide)
    exact le_min (le_min h1 h3) (le_min h5 h7)
  · have h2 : c ≤ raw 2 := by simpa [show maskDiffPop 2 2 = 0 by decide] using h 2 (by decide)
    have h3 : c ≤ raw 3 + 1 := by simpa [show maskDiffPop 3 2 = 1 by decide] using h 3 (by decide)
    have h6 : c ≤ raw 6 + 1 := by simpa [show maskDiffPop 6 2 = 1 by decide] using h 6 (by decide)
    have h7 : c ≤ raw 7 + 2 := by simpa [show maskDiffPop 7 2 = 2 by decide] using h 7 (by decide)
    exact le_min (le_min h2 h3) (le_min h6 h7)
  · have h3 : c ≤ raw 3 := by simpa [show maskDiffPop 3 3 = 0 by decide] using h 3 (by decide)
    have h7 : c ≤ raw 7 + 1 := by simpa [show maskDiffPop 7 3 = 1 by decide] using h 7 (by decide)
    exact le_min h3 h7
  · have h4 : c ≤ raw 4 := by simpa [show maskDiffPop 4 4 = 0 by decide] using h 4 (by decide)
    have h5 : c ≤ raw 5 + 1 := by simpa [show maskDiffPop 5 4 = 1 by decide] using h 5 (by decide)
    have h6 : c ≤ raw 6 + 1 := by simpa [show maskDiffPop 6 4 = 1 by decide] using h 6 (by decide)
    have h7 : c ≤ raw 7 + 2 := by simpa [show maskDiffPop 7 4 = 2 by decide] using h 7 (by decide)
    exact le_min (le_min h4 h5) (le_min h6 h7)
  · have h5 : c ≤ raw 5 := by simpa [show maskDiffPop 5 5 = 0 by decide] using h 5 (by decide)
    have h7 : c ≤ raw 7 + 1 := by simpa [show maskDiffPop 7 5 = 1 by decide] using h 7 (by decide)
    exact le_min h5 h7
  · have h6 : c ≤ raw 6 := by simpa [show maskDiffPop 6 6 = 0 by decide] using h 6 (by decide)
    have h7 : c ≤ raw 7 + 1 := by simpa [show maskDiffPop 7 6 = 1 by decide] using h 7 (by decide)
    exact le_min h6 h7
  · have h7 : c ≤ raw 7 := by simpa [show maskDiffPop 7 7 = 0 by decide] using h 7 (by decide)
    exact h7

lemma exists_payInt (raw : Fin 8 → ℤ) (x : Fin 8) :
    ∃ z : Fin 8, maskLe x z ∧ raw z + (maskDiffPop z x : ℤ) = payInt raw x := by
  by_contra hno
  push Not at hno
  have hlt : ∀ z : Fin 8, maskLe x z → payInt raw x + 1 ≤ raw z + (maskDiffPop z x : ℤ) := by
    intro z hxz
    have hle := payInt_le raw hxz
    have hne := hno z hxz
    omega
  have hcontr := le_payInt raw x hlt
  omega

private lemma maskDiffPop_sub_1 {z : Fin 8} (h : maskLe 1 z) :
    maskDiffPop z 0 = maskDiffPop z 1 + 1 := by
  have h0 : bitM z 0 = true := h 0 (by decide)
  fin_cases z <;> (revert h0; decide)
private lemma maskDiffPop_sub_2 {z : Fin 8} (h : maskLe 2 z) :
    maskDiffPop z 0 = maskDiffPop z 2 + 1 := by
  have h1 : bitM z 1 = true := h 1 (by decide)
  fin_cases z <;> (revert h1; decide)
private lemma maskDiffPop_sub_4 {z : Fin 8} (h : maskLe 4 z) :
    maskDiffPop z 0 = maskDiffPop z 4 + 1 := by
  have h2 : bitM z 2 = true := h 2 (by decide)
  fin_cases z <;> (revert h2; decide)

private lemma min_dp4 (a b c d : ℤ) :
    min (min a (b + 1)) (min (c + 1) (d + 2)) =
      min a (min (min b (d + 1)) (min c (d + 1)) + 1) := by
  omega

private lemma payInt_dp_rec (raw : Fin 8 → ℤ) :
    payInt raw 7 = raw 7 ∧
    payInt raw 6 = min (raw 6) (payInt raw 7 + 1) ∧
    payInt raw 5 = min (raw 5) (payInt raw 7 + 1) ∧
    payInt raw 3 = min (raw 3) (payInt raw 7 + 1) ∧
    payInt raw 4 = min (raw 4) (min (payInt raw 5) (payInt raw 6) + 1) ∧
    payInt raw 2 = min (raw 2) (min (payInt raw 3) (payInt raw 6) + 1) ∧
    payInt raw 1 = min (raw 1) (min (payInt raw 3) (payInt raw 5) + 1) ∧
    payInt raw 0 = min (raw 0) (min (payInt raw 1) (min (payInt raw 2) (payInt raw 4)) + 1) := by
  have h7 : payInt raw 7 = raw 7 := rfl
  have h6 : payInt raw 6 = min (raw 6) (payInt raw 7 + 1) := rfl
  have h5 : payInt raw 5 = min (raw 5) (payInt raw 7 + 1) := rfl
  have h3 : payInt raw 3 = min (raw 3) (payInt raw 7 + 1) := rfl
  have h4 : payInt raw 4 = min (raw 4) (min (payInt raw 5) (payInt raw 6) + 1) :=
    min_dp4 (raw 4) (raw 5) (raw 6) (raw 7)
  have h2 : payInt raw 2 = min (raw 2) (min (payInt raw 3) (payInt raw 6) + 1) :=
    min_dp4 (raw 2) (raw 3) (raw 6) (raw 7)
  have h1 : payInt raw 1 = min (raw 1) (min (payInt raw 3) (payInt raw 5) + 1) :=
    min_dp4 (raw 1) (raw 3) (raw 5) (raw 7)
  have h0 : payInt raw 0 = min (raw 0) (min (payInt raw 1) (min (payInt raw 2) (payInt raw 4)) + 1) := by
    apply le_antisymm
    · refine le_min
        (by simpa [show maskDiffPop 0 0 = 0 by decide] using payInt_le raw (x := 0) (z := 0) (by decide)) ?_
      have hb1 : payInt raw 0 ≤ payInt raw 1 + 1 := by
        obtain ⟨z, h1z, hz⟩ := exists_payInt raw 1
        have h0z : maskLe 0 z := by intro i hi; fin_cases i <;> simp [bitM] at hi
        have hd := maskDiffPop_sub_1 h1z
        have hle := payInt_le raw h0z; omega
      have hb2 : payInt raw 0 ≤ payInt raw 2 + 1 := by
        obtain ⟨z, h2z, hz⟩ := exists_payInt raw 2
        have h0z : maskLe 0 z := by intro i hi; fin_cases i <;> simp [bitM] at hi
        have hd := maskDiffPop_sub_2 h2z
        have hle := payInt_le raw h0z; omega
      have hb4 : payInt raw 0 ≤ payInt raw 4 + 1 := by
        obtain ⟨z, h4z, hz⟩ := exists_payInt raw 4
        have h0z : maskLe 0 z := by intro i hi; fin_cases i <;> simp [bitM] at hi
        have hd := maskDiffPop_sub_4 h4z
        have hle := payInt_le raw h0z; omega
      omega
    · refine le_payInt raw 0 fun z _ => ?_
      fin_cases z
      · simp [show maskDiffPop 0 0 = 0 by decide]
      · have := payInt_le raw (x := 1) (z := 1) (by decide)
        simp [show maskDiffPop 1 0 = 1 by decide, show maskDiffPop 1 1 = 0 by decide] at this ⊢; omega
      · have := payInt_le raw (x := 2) (z := 2) (by decide)
        simp [show maskDiffPop 2 0 = 1 by decide, show maskDiffPop 2 2 = 0 by decide] at this ⊢; omega
      · have := payInt_le raw (x := 1) (z := 3) (by decide)
        simp [show maskDiffPop 3 0 = 2 by decide, show maskDiffPop 3 1 = 1 by decide] at this ⊢; omega
      · have := payInt_le raw (x := 4) (z := 4) (by decide)
        simp [show maskDiffPop 4 0 = 1 by decide, show maskDiffPop 4 4 = 0 by decide] at this ⊢; omega
      · have := payInt_le raw (x := 1) (z := 5) (by decide)
        simp [show maskDiffPop 5 0 = 2 by decide, show maskDiffPop 5 1 = 1 by decide] at this ⊢; omega
      · have := payInt_le raw (x := 2) (z := 6) (by decide)
        simp [show maskDiffPop 6 0 = 2 by decide, show maskDiffPop 6 2 = 1 by decide] at this ⊢; omega
      · have := payInt_le raw (x := 1) (z := 7) (by decide)
        simp [show maskDiffPop 7 0 = 3 by decide, show maskDiffPop 7 1 = 2 by decide] at this ⊢; omega
  exact ⟨h7, h6, h5, h3, h4, h2, h1, h0⟩

/-- Exact Join cover operator `c(X) = min_{Z ⊇ X} (|Z \ X| + c₁(Z) + c₂(Z))`. -/
def joinCoverInt (c₁ c₂ : Fin 8 → ℤ) : Fin 8 → ℤ :=
  payInt (fun z => c₁ z + c₂ z)

/-- Exact Join packing operator `p(Y) = max_{U ⊔ V = Y} (p₁(U) + p₂(V))`. -/
def joinPackInt (p₁ p₂ : Fin 8 → ℤ) (y : Fin 8) : ℤ :=
  if y.val = 0 then p₁ 0 + p₂ 0
  else if y.val = 1 then max (p₁ 0 + p₂ 1) (p₁ 1 + p₂ 0)
  else if y.val = 2 then max (p₁ 0 + p₂ 2) (p₁ 2 + p₂ 0)
  else if y.val = 3 then max (max (p₁ 0 + p₂ 3) (p₁ 1 + p₂ 2)) (max (p₁ 2 + p₂ 1) (p₁ 3 + p₂ 0))
  else if y.val = 4 then max (p₁ 0 + p₂ 4) (p₁ 4 + p₂ 0)
  else if y.val = 5 then max (max (p₁ 0 + p₂ 5) (p₁ 1 + p₂ 4)) (max (p₁ 4 + p₂ 1) (p₁ 5 + p₂ 0))
  else if y.val = 6 then max (max (p₁ 0 + p₂ 6) (p₁ 2 + p₂ 4)) (max (p₁ 4 + p₂ 2) (p₁ 6 + p₂ 0))
  else max (max (max (p₁ 0 + p₂ 7) (p₁ 1 + p₂ 6)) (max (p₁ 2 + p₂ 5) (p₁ 3 + p₂ 4)))
           (max (max (p₁ 4 + p₂ 3) (p₁ 5 + p₂ 2)) (max (p₁ 6 + p₂ 1) (p₁ 7 + p₂ 0)))

private lemma disj_bit_cases {a b c : Bool} (h : (a = false ∨ b = false) ∧ (a || b) = c) :
    (a = false ∧ b = false ∧ c = false) ∨
    (a = false ∧ b = true ∧ c = true) ∨
    (a = true ∧ b = false ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma joinPackInt_0 (p₁ p₂ : Fin 8 → ℤ) : joinPackInt p₁ p₂ 0 = p₁ 0 + p₂ 0 := rfl
private lemma joinPackInt_1 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 1 = max (p₁ 0 + p₂ 1) (p₁ 1 + p₂ 0) := rfl
private lemma joinPackInt_2 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 2 = max (p₁ 0 + p₂ 2) (p₁ 2 + p₂ 0) := rfl
private lemma joinPackInt_3 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 3 = max (max (p₁ 0 + p₂ 3) (p₁ 1 + p₂ 2)) (max (p₁ 2 + p₂ 1) (p₁ 3 + p₂ 0)) := rfl
private lemma joinPackInt_4 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 4 = max (p₁ 0 + p₂ 4) (p₁ 4 + p₂ 0) := rfl
private lemma joinPackInt_5 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 5 = max (max (p₁ 0 + p₂ 5) (p₁ 1 + p₂ 4)) (max (p₁ 4 + p₂ 1) (p₁ 5 + p₂ 0)) := rfl
private lemma joinPackInt_6 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 6 = max (max (p₁ 0 + p₂ 6) (p₁ 2 + p₂ 4)) (max (p₁ 4 + p₂ 2) (p₁ 6 + p₂ 0)) := rfl
private lemma joinPackInt_7 (p₁ p₂ : Fin 8 → ℤ) :
    joinPackInt p₁ p₂ 7 =
      max (max (max (p₁ 0 + p₂ 7) (p₁ 1 + p₂ 6)) (max (p₁ 2 + p₂ 5) (p₁ 3 + p₂ 4)))
          (max (max (p₁ 4 + p₂ 3) (p₁ 5 + p₂ 2)) (max (p₁ 6 + p₂ 1) (p₁ 7 + p₂ 0))) := rfl

lemma le_joinPackInt (p₁ p₂ : Fin 8 → ℤ) {u v y : Fin 8} (huv : maskDisjUnion u v y) :
    p₁ u + p₂ v ≤ joinPackInt p₁ p₂ y := by
  rw [fin8_eq_mkMask u, fin8_eq_mkMask v, fin8_eq_mkMask y]
  rcases disj_bit_cases (huv 0) with ⟨hu0, hv0, hy0⟩ | ⟨hu0, hv0, hy0⟩ | ⟨hu0, hv0, hy0⟩ <;>
  rcases disj_bit_cases (huv 1) with ⟨hu1, hv1, hy1⟩ | ⟨hu1, hv1, hy1⟩ | ⟨hu1, hv1, hy1⟩ <;>
  rcases disj_bit_cases (huv 2) with ⟨hu2, hv2, hy2⟩ | ⟨hu2, hv2, hy2⟩ | ⟨hu2, hv2, hy2⟩ <;>
  (rw [hu0, hv0, hy0, hu1, hv1, hy1, hu2, hv2, hy2];
   simp only [mkMask_fff, mkMask_tff, mkMask_ftf, mkMask_ttf,
              mkMask_fft, mkMask_tft, mkMask_ftt, mkMask_ttt,
              joinPackInt_0, joinPackInt_1, joinPackInt_2, joinPackInt_3,
              joinPackInt_4, joinPackInt_5, joinPackInt_6, joinPackInt_7,
              le_max_iff, le_refl, or_true, true_or])

lemma joinPackInt_le (p₁ p₂ : Fin 8 → ℤ) (y : Fin 8) {c : ℤ}
    (h : ∀ u v : Fin 8, maskDisjUnion u v y → p₁ u + p₂ v ≤ c) :
    joinPackInt p₁ p₂ y ≤ c := by
  fin_cases y
  · exact h 0 0 (by decide)
  · exact max_le (h 0 1 (by decide)) (h 1 0 (by decide))
  · exact max_le (h 0 2 (by decide)) (h 2 0 (by decide))
  · exact max_le (max_le (h 0 3 (by decide)) (h 1 2 (by decide)))
      (max_le (h 2 1 (by decide)) (h 3 0 (by decide)))
  · exact max_le (h 0 4 (by decide)) (h 4 0 (by decide))
  · exact max_le (max_le (h 0 5 (by decide)) (h 1 4 (by decide)))
      (max_le (h 4 1 (by decide)) (h 5 0 (by decide)))
  · exact max_le (max_le (h 0 6 (by decide)) (h 2 4 (by decide)))
      (max_le (h 4 2 (by decide)) (h 6 0 (by decide)))
  · exact max_le
      (max_le (max_le (h 0 7 (by decide)) (h 1 6 (by decide)))
        (max_le (h 2 5 (by decide)) (h 3 4 (by decide))))
      (max_le (max_le (h 4 3 (by decide)) (h 5 2 (by decide)))
        (max_le (h 6 1 (by decide)) (h 7 0 (by decide))))

lemma exists_joinPackInt (p₁ p₂ : Fin 8 → ℤ) (y : Fin 8) :
    ∃ u v : Fin 8, maskDisjUnion u v y ∧ p₁ u + p₂ v = joinPackInt p₁ p₂ y := by
  by_contra hno
  push Not at hno
  have hlt : ∀ u v : Fin 8, maskDisjUnion u v y → p₁ u + p₂ v ≤ joinPackInt p₁ p₂ y - 1 := by
    intro u v huv
    have hle := le_joinPackInt p₁ p₂ huv
    have hne := hno u v huv
    omega
  have hcontr := joinPackInt_le p₁ p₂ y hlt
  omega

/-- Exact Fold raw cover cost before `pay`. -/
def foldCoverRawInt (c₀ c₁ c₂ : Fin 8 → ℤ) (z : Fin 8) : ℤ :=
  fin8Min (fun w => (maskPop w : ℤ) +
    c₀ (coverRestrict 0 z w) + c₁ (coverRestrict 1 z w) + c₂ (coverRestrict 2 z w))

/-- Exact Fold cover operator (equation (3)). -/
def foldCoverInt (c₀ c₁ c₂ : Fin 8 → ℤ) : Fin 8 → ℤ :=
  payInt (foldCoverRawInt c₀ c₁ c₂)

/-- Exact Fold packing operator (equation (3)). -/
def foldPackInt (p₀ p₁ p₂ : Fin 8 → ℤ) (y : Fin 8) : ℤ :=
  fin8Max (fun m =>
    p₀ (packRestrict 0 y m) + p₁ (packRestrict 1 y m) + p₂ (packRestrict 2 y m))

/-- Upper-bound cost table `D(X, Y) = d + a * f(X) - (a + 1) * g(Y)` in `WithTop ℤ`. -/
def tableOfDFG (a : ℕ) (d : ℤ) (f g : Fin 8 → ℤ) : Fin 8 × Fin 8 → WithTop ℤ :=
  fun q => (((d + (a : ℤ) * f q.1 - ((a + 1 : ℕ) : ℤ) * g q.2) : ℤ) : WithTop ℤ)

/-- Convenience table `D(X, Y) = a * c(X) - (a + 1) * p(Y)`. -/
abbrev tableOfCP (a : ℕ) (c p : Fin 8 → ℤ) : Fin 8 × Fin 8 → WithTop ℤ :=
  tableOfDFG a 0 c p

open scoped Classical

/-- Transition constructors for the Tuza bounded-treewidth tropical automaton. -/
inductive TuzaTrans (S : ℕ) (rel : Fin S → Fin S → Fin S → Fin S → Prop) (hS : 0 < S) where
  | emptyLeaf (s : Fin S) : TuzaTrans S rel hS
  | triLeaf : TuzaTrans S rel hS
  | fold (s0 s1 s2 sP : Fin S) (hrel : rel s0 s1 s2 sP) : TuzaTrans S rel hS

/-- Exact `TropicalProfileAutomaton` instantiation for width-3 triangle packing/covering (`§2.2`). -/
noncomputable def tuzaAutomaton (a S : ℕ) (rel : Fin S → Fin S → Fin S → Fin S → Prop)
    (hS : 0 < S) : TropicalProfileAutomaton (Fin S) where
  Prof := fun _ => Fin 8 × Fin 8
  base := fun _ _ => 0
  relaxCost := fun _ p p' => if p = p' then ((0 : ℤ) : WithTop ℤ) else ⊤
  relaxCost_refl := fun _ p => by simp
  autAct := fun _ => {Equiv.refl (Fin 8 × Fin 8)}
  Trans := TuzaTrans S rel hS
  parentSort := fun
    | .emptyLeaf s => s
    | .triLeaf => ⟨0, hS⟩
    | .fold _ _ _ sP _ => sP
  arity := fun
    | .emptyLeaf _ => 0
    | .triLeaf => 0
    | .fold _ _ _ _ _ => 3
  childSort := fun
    | .emptyLeaf _ => Fin.elim0
    | .triLeaf => Fin.elim0
    | .fold s0 s1 s2 _ _ => ![s0, s1, s2]
  transCost := fun
    | .emptyLeaf _ => fun _ _ => ((0 : ℤ) : WithTop ℤ)
    | .triLeaf => fun p _ =>
        (((if p.1 = 0 then (a : ℤ) else 0) -
          (if p.2 = 7 then ((a + 1 : ℕ) : ℤ) else 0) : ℤ) : WithTop ℤ)
    | .fold _ _ _ _ _ => fun p ps =>
        Finset.univ.inf (fun q : Fin 8 × Fin 8 × Fin 8 =>
          if maskLe p.1 q.1 ∧
             (∀ i : Fin 3, (ps i).1 = coverRestrict i q.1 q.2.1) ∧
             (∀ i : Fin 3, (ps i).2 = packRestrict i p.2 q.2.2)
          then ((((a : ℤ) * ((maskDiffPop q.1 p.1 + maskPop q.2.1 : ℕ) : ℤ)) : ℤ) : WithTop ℤ)
          else ⊤)
  joinCost := fun _ p q1 q2 =>
    if maskLe p.1 q1.1 ∧ q1.1 = q2.1 ∧ maskDisjUnion q1.2 q2.2 p.2
    then ((((a : ℤ) * (maskDiffPop q1.1 p.1 : ℤ)) : ℤ) : WithTop ℤ)
    else ⊤
  rootCost := fun _ p => if p.1 = 0 ∧ p.2 = 7 then ((0 : ℤ) : WithTop ℤ) else ⊤

lemma tuzaAutomaton_evalRoot (a S : ℕ) (rel : Fin S → Fin S → Fin S → Fin S → Prop)
    (hS : 0 < S) (s : Fin S) (g : Fin 8 × Fin 8 → WithTop ℤ) :
    (tuzaAutomaton a S rel hS).evalRoot s g = g (0, 7) := by
  apply le_antisymm
  · calc (tuzaAutomaton a S rel hS).evalRoot s g
        ≤ g (0, 7) + (tuzaAutomaton a S rel hS).rootCost s (0, 7) :=
          Finset.inf_le (Finset.mem_univ ((0 : Fin 8), (7 : Fin 8)))
      _ = g (0, 7) := by simp [tuzaAutomaton]
  · refine Finset.le_inf fun p _ => ?_
    by_cases hp : p.1 = 0 ∧ p.2 = 7
    · have hp_eq : p = (0, 7) := Prod.ext hp.1 hp.2
      subst hp_eq
      simp [tuzaAutomaton]
    · simp [tuzaAutomaton, hp]

private lemma liftTrans_le_apply {SortId : Type} (A : TropicalProfileAutomaton SortId)
    (τ : A.Trans) (cs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ)
    (p₀ : A.Prof (A.parentSort τ)) (ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i)) :
    A.liftTrans τ cs p₀ ≤ A.transCost τ p₀ ps + ∑ i : Fin (A.arity τ), cs i (ps i) :=
  Finset.inf_le (Finset.mem_univ ps)

private lemma le_liftTrans {SortId : Type} (A : TropicalProfileAutomaton SortId)
    (τ : A.Trans) (cs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ)
    (p₀ : A.Prof (A.parentSort τ)) {c : WithTop ℤ}
    (h : ∀ ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i),
      c ≤ A.transCost τ p₀ ps + ∑ i : Fin (A.arity τ), cs i (ps i)) :
    c ≤ A.liftTrans τ cs p₀ :=
  Finset.le_inf fun ps _ => h ps

private lemma liftJoin_le_apply {SortId : Type} (A : TropicalProfileAutomaton SortId)
    (s : SortId) (α : Equiv.Perm (A.Prof s)) (g₁ g₂ : A.Prof s → WithTop ℤ)
    (p₀ q₁ q₂ : A.Prof s) :
    A.liftJoin s α g₁ g₂ p₀ ≤ A.joinCost s p₀ q₁ q₂ + g₁ q₁ + g₂ (α q₂) :=
  Finset.inf_le (Finset.mem_univ (q₁, q₂))

private lemma le_liftJoin {SortId : Type} (A : TropicalProfileAutomaton SortId)
    (s : SortId) (α : Equiv.Perm (A.Prof s)) (g₁ g₂ : A.Prof s → WithTop ℤ)
    (p₀ : A.Prof s) {c : WithTop ℤ}
    (h : ∀ q₁ q₂ : A.Prof s, c ≤ A.joinCost s p₀ q₁ q₂ + g₁ q₁ + g₂ (α q₂)) :
    c ≤ A.liftJoin s α g₁ g₂ p₀ :=
  Finset.le_inf fun q _ => h q.1 q.2

lemma tuzaAutomaton_liftTrans_emptyLeaf (a S : ℕ) (rel : Fin S → Fin S → Fin S → Fin S → Prop)
    (hS : 0 < S) (s : Fin S)
    (gs : ∀ i : Fin ((tuzaAutomaton a S rel hS).arity (.emptyLeaf s)),
      (tuzaAutomaton a S rel hS).Prof ((tuzaAutomaton a S rel hS).childSort (.emptyLeaf s) i) → WithTop ℤ) :
    (tuzaAutomaton a S rel hS).liftTrans (.emptyLeaf s) gs =
      tableOfCP a (fun _ => 0) (fun _ => 0) := by
  let A := tuzaAutomaton a S rel hS
  let τ : A.Trans := .emptyLeaf s
  let ps0 : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) := fun i => i.elim0
  funext ⟨x, y⟩
  apply le_antisymm
  · refine (liftTrans_le_apply A τ gs (x, y) ps0).trans ?_
    have hsum : ∑ i : Fin (A.arity τ), gs i (ps0 i) = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    rw [hsum]
    simp [A, τ, tuzaAutomaton, tableOfCP, tableOfDFG]
  · refine le_liftTrans A τ gs (x, y) fun ps => ?_
    have hsum : ∑ i : Fin (A.arity τ), gs i (ps i) = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    rw [hsum]
    simp [A, τ, tuzaAutomaton, tableOfCP, tableOfDFG]

lemma tuzaAutomaton_liftTrans_triLeaf (a S : ℕ) (rel : Fin S → Fin S → Fin S → Fin S → Prop)
    (hS : 0 < S)
    (gs : ∀ i : Fin ((tuzaAutomaton a S rel hS).arity .triLeaf),
      (tuzaAutomaton a S rel hS).Prof ((tuzaAutomaton a S rel hS).childSort .triLeaf i) → WithTop ℤ) :
    (tuzaAutomaton a S rel hS).liftTrans .triLeaf gs =
      tableOfCP a (fun x => if x = 0 then 1 else 0) (fun y => if y = 7 then 1 else 0) := by
  let A := tuzaAutomaton a S rel hS
  let τ : A.Trans := .triLeaf
  let ps0 : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) := fun i => i.elim0
  funext ⟨x, y⟩
  apply le_antisymm
  · refine (liftTrans_le_apply A τ gs (x, y) ps0).trans ?_
    have hsum : ∑ i : Fin (A.arity τ), gs i (ps0 i) = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    rw [hsum]
    dsimp only [A, τ, tuzaAutomaton, tableOfCP, tableOfDFG]
    rw [add_zero]
    exact WithTop.coe_le_coe.mpr (by split_ifs <;> omega)
  · refine le_liftTrans A τ gs (x, y) fun ps => ?_
    have hsum : ∑ i : Fin (A.arity τ), gs i (ps i) = 0 :=
      Finset.sum_eq_zero fun i _ => i.elim0
    rw [hsum]
    dsimp only [A, τ, tuzaAutomaton, tableOfCP, tableOfDFG]
    rw [add_zero]
    exact WithTop.coe_le_coe.mpr (by split_ifs <;> omega)

lemma tuzaAutomaton_liftJoin_tableOfDFG (a S : ℕ) (rel : Fin S → Fin S → Fin S → Fin S → Prop)
    (hS : 0 < S) (s : Fin S) (d₁ d₂ : ℤ) (f₁ g₁ f₂ g₂ : Fin 8 → ℤ) :
    (tuzaAutomaton a S rel hS).liftJoin s (Equiv.refl _)
      (tableOfDFG a d₁ f₁ g₁) (tableOfDFG a d₂ f₂ g₂) =
    tableOfDFG a (d₁ + d₂) (joinCoverInt f₁ f₂) (joinPackInt g₁ g₂) := by
  let A := tuzaAutomaton a S rel hS
  funext ⟨x, y⟩
  apply le_antisymm
  · obtain ⟨z, hxz, hz⟩ := exists_payInt (fun z => f₁ z + f₂ z) x
    obtain ⟨u, v, huv, hp⟩ := exists_joinPackInt g₁ g₂ y
    refine (liftJoin_le_apply A s (Equiv.refl _) (tableOfDFG a d₁ f₁ g₁) (tableOfDFG a d₂ f₂ g₂)
      (x, y) (z, u) (z, v)).trans ?_
    change A.joinCost s (x, y) (z, u) (z, v) +
      tableOfDFG a d₁ f₁ g₁ (z, u) + tableOfDFG a d₂ f₂ g₂ (z, v) ≤ _
    simp only [A, tuzaAutomaton, hxz, huv, and_self, ↓reduceIte,
      tableOfDFG, ← WithTop.coe_add]
    refine WithTop.coe_le_coe.mpr ?_
    dsimp only [joinCoverInt]
    rw [← hz, ← hp]
    linarith
  · refine le_liftJoin A s (Equiv.refl _) (tableOfDFG a d₁ f₁ g₁) (tableOfDFG a d₂ f₂ g₂) (x, y)
      fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => ?_
    change tableOfDFG a (d₁ + d₂) (joinCoverInt f₁ f₂) (joinPackInt g₁ g₂) (x, y) ≤
      (if maskLe x x₁ ∧ x₁ = x₂ ∧ maskDisjUnion y₁ y₂ y
       then ((((a : ℤ) * (maskDiffPop x₁ x : ℤ)) : ℤ) : WithTop ℤ)
       else ⊤) + tableOfDFG a d₁ f₁ g₁ (x₁, y₁) + tableOfDFG a d₂ f₂ g₂ (x₂, y₂)
    split_ifs with hcond
    · rcases hcond with ⟨hxz, rfl, huv⟩
      simp only [tableOfDFG, ← WithTop.coe_add]
      refine WithTop.coe_le_coe.mpr ?_
      have hc : joinCoverInt f₁ f₂ x ≤ f₁ x₁ + f₂ x₁ + (maskDiffPop x₁ x : ℤ) :=
        payInt_le (fun z => f₁ z + f₂ z) hxz
      have hp : g₁ y₁ + g₂ y₂ ≤ joinPackInt g₁ g₂ y := le_joinPackInt g₁ g₂ huv
      have ha : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
      have hb : (0 : ℤ) ≤ ((a + 1 : ℕ) : ℤ) := Int.natCast_nonneg (a + 1)
      nlinarith
    · simp

lemma tuzaAutomaton_liftTrans_fold_tableOfDFG (a S : ℕ)
    (rel : Fin S → Fin S → Fin S → Fin S → Prop) (hS : 0 < S)
    {s0 s1 s2 sP : Fin S} (hrel : rel s0 s1 s2 sP)
    (d₀ d₁ d₂ : ℤ) (f₀ g₀ f₁ g₁ f₂ g₂ : Fin 8 → ℤ) :
    (tuzaAutomaton a S rel hS).liftTrans (.fold s0 s1 s2 sP hrel)
      (fun i => match i.val with
        | 0 => tableOfDFG a d₀ f₀ g₀
        | 1 => tableOfDFG a d₁ f₁ g₁
        | _ => tableOfDFG a d₂ f₂ g₂) =
    tableOfDFG a (d₀ + d₁ + d₂) (foldCoverInt f₀ f₁ f₂) (foldPackInt g₀ g₁ g₂) := by
  let A := tuzaAutomaton a S rel hS
  let τ : A.Trans := .fold s0 s1 s2 sP hrel
  let cs : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) → WithTop ℤ := fun i =>
    match i.val with
    | 0 => tableOfDFG a d₀ f₀ g₀
    | 1 => tableOfDFG a d₁ f₁ g₁
    | _ => tableOfDFG a d₂ f₂ g₂
  have hsum3 : ∀ ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i),
      ∑ i : Fin (A.arity τ), cs i (ps i) =
      tableOfDFG a d₀ f₀ g₀ (ps (0 : Fin 3)) +
      tableOfDFG a d₁ f₁ g₁ (ps (1 : Fin 3)) +
      tableOfDFG a d₂ f₂ g₂ (ps (2 : Fin 3)) := by
    intro ps
    change ∑ i : Fin 3, cs i (ps i) = _
    rw [Fin.sum_univ_three]
    rfl
  funext ⟨x, y⟩
  change A.liftTrans τ cs (x, y) = _
  apply le_antisymm
  · obtain ⟨z, hxz, hz⟩ := exists_payInt (foldCoverRawInt f₀ f₁ f₂) x
    obtain ⟨w, hw⟩ := exists_fin8Min (fun w => (maskPop w : ℤ) +
      f₀ (coverRestrict 0 z w) + f₁ (coverRestrict 1 z w) + f₂ (coverRestrict 2 z w))
    obtain ⟨m, hm⟩ := exists_fin8Max (fun m =>
      g₀ (packRestrict 0 y m) + g₁ (packRestrict 1 y m) + g₂ (packRestrict 2 y m))
    let ps : ∀ i : Fin (A.arity τ), A.Prof (A.childSort τ i) :=
      fun i => (coverRestrict i z w, packRestrict i y m)
    have hle1 : A.liftTrans τ cs (x, y) ≤
        A.transCost τ (x, y) ps + ∑ i : Fin (A.arity τ), cs i (ps i) :=
      liftTrans_le_apply A τ cs (x, y) ps
    have hle2 : A.transCost τ (x, y) ps ≤
        ((((a : ℤ) * ((maskDiffPop z x + maskPop w : ℕ) : ℤ)) : ℤ) : WithTop ℤ) := by
      have hq := Finset.inf_le (f := fun q : Fin 8 × Fin 8 × Fin 8 =>
        if maskLe x q.1 ∧
           (∀ i : Fin 3, (ps i).1 = coverRestrict i q.1 q.2.1) ∧
           (∀ i : Fin 3, (ps i).2 = packRestrict i y q.2.2)
        then ((((a : ℤ) * ((maskDiffPop q.1 x + maskPop q.2.1 : ℕ) : ℤ)) : ℤ) : WithTop ℤ)
        else ⊤) (Finset.mem_univ (z, w, m))
      simpa [A, τ, tuzaAutomaton, ps, hxz] using hq
    refine hle1.trans ((add_le_add hle2 le_rfl).trans ?_)
    rw [hsum3]
    simp only [ps, tableOfDFG, ← WithTop.coe_add]
    refine WithTop.coe_le_coe.mpr ?_
    dsimp only [foldCoverInt]
    rw [← hz]
    dsimp only [foldCoverRawInt, foldPackInt]
    rw [← hw, ← hm]
    push_cast
    linarith
  · refine le_liftTrans A τ cs (x, y) fun ps => ?_
    rw [hsum3]
    have hinf_add : ∀ (q : Fin 8 × Fin 8 × Fin 8),
        tableOfDFG a (d₀ + d₁ + d₂) (foldCoverInt f₀ f₁ f₂) (foldPackInt g₀ g₁ g₂) (x, y) ≤
        (if maskLe x q.1 ∧
            (∀ i : Fin 3, (ps i).1 = coverRestrict i q.1 q.2.1) ∧
            (∀ i : Fin 3, (ps i).2 = packRestrict i y q.2.2)
         then ((((a : ℤ) * ((maskDiffPop q.1 x + maskPop q.2.1 : ℕ) : ℤ)) : ℤ) : WithTop ℤ)
         else ⊤) +
        (tableOfDFG a d₀ f₀ g₀ (ps (0 : Fin 3)) +
         tableOfDFG a d₁ f₁ g₁ (ps (1 : Fin 3)) +
         tableOfDFG a d₂ f₂ g₂ (ps (2 : Fin 3))) := by
      intro ⟨z, w, m⟩
      split_ifs with hcond
      · rcases hcond with ⟨hxz, hcov, hpk⟩
        simp only [hcov 0, hcov 1, hcov 2, hpk 0, hpk 1, hpk 2, tableOfDFG, ← WithTop.coe_add]
        refine WithTop.coe_le_coe.mpr ?_
        have hc1 : foldCoverInt f₀ f₁ f₂ x ≤
            foldCoverRawInt f₀ f₁ f₂ z + (maskDiffPop z x : ℤ) :=
          payInt_le (foldCoverRawInt f₀ f₁ f₂) hxz
        have hc2 : foldCoverRawInt f₀ f₁ f₂ z ≤
            (maskPop w : ℤ) + f₀ (coverRestrict 0 z w) + f₁ (coverRestrict 1 z w) +
              f₂ (coverRestrict 2 z w) :=
          fin8Min_le _ w
        have hp : g₀ (packRestrict 0 y m) + g₁ (packRestrict 1 y m) + g₂ (packRestrict 2 y m) ≤
            foldPackInt g₀ g₁ g₂ y :=
          le_fin8Max _ m
        have ha : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
        have hb : (0 : ℤ) ≤ ((a + 1 : ℕ) : ℤ) := Int.natCast_nonneg (a + 1)
        push_cast
        nlinarith
      · simp
    have hfin : (Finset.univ : Finset (Fin 8 × Fin 8 × Fin 8)).Nonempty := ⟨(0, 0, 0), Finset.mem_univ _⟩
    obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_inf Finset.univ hfin
      (fun q : Fin 8 × Fin 8 × Fin 8 =>
        if maskLe x q.1 ∧
           (∀ i : Fin 3, (ps i).1 = coverRestrict i q.1 q.2.1) ∧
           (∀ i : Fin 3, (ps i).2 = packRestrict i y q.2.2)
        then ((((a : ℤ) * ((maskDiffPop q.1 x + maskPop q.2.1 : ℕ) : ℤ)) : ℤ) : WithTop ℤ)
        else ⊤)
    dsimp only [A, τ, tuzaAutomaton]
    rw [hq₀]
    exact hinf_add q₀

end AutomatonBridge

/-! ## Section 2: Soundness of Pure-Kernel `PackedCert` -> `IsClosedTropicalFamily` -/

section PackedCertSoundness

/-- Generic bit-slice composition: `(((n >>> a) % 2^w) >>> b) % 2^k = (n >>> (a + b)) % 2^k`
whenever `b + k ≤ w`. -/
lemma shift_mod_shift_mod (n a b w k : ℕ) (hbk : b + k ≤ w) :
    (((n >>> a) % 2 ^ w) >>> b) % 2 ^ k = (n >>> (a + b)) % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < k
  · have hbj : b + j < w := by omega
    simp [hj, hbj, Nat.add_assoc]
  · simp [hj]

lemma minNat_eq_min (a b : ℕ) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [hb, min_eq_left h]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h') h
    rw [hb, min_eq_right (Nat.le_of_not_le h)]

lemma maxNat_eq_max (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    rw [hb, max_eq_right h]
  · have hb : Nat.ble a b = false := by
      cases h' : Nat.ble a b with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h') h
    rw [hb, max_eq_left (Nat.le_of_not_le h)]

lemma get2_le_three (v m : ℕ) : get2 v m ≤ 3 := by
  unfold get2; omega

lemma get2_le_maxDiff2 (v2 v1 : ℕ) (m : Fin 8) :
    get2 v2 m.val - get2 v1 m.val ≤ maxDiff2 v2 v1 := by
  fin_cases m
  · change v2 % 4 - v1 % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, true_or]
  · change (v2 >>> 2) % 4 - (v1 >>> 2) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true, true_or]
  · change (v2 >>> 4) % 4 - (v1 >>> 4) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true, true_or]
  · change (v2 >>> 6) % 4 - (v1 >>> 6) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true, true_or]
  · change (v2 >>> 8) % 4 - (v1 >>> 8) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true, true_or]
  · change (v2 >>> 10) % 4 - (v1 >>> 10) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true, true_or]
  · change (v2 >>> 12) % 4 - (v1 >>> 12) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true, true_or]
  · change (v2 >>> 14) % 4 - (v1 >>> 14) % 4 ≤ maxDiff2 v2 v1
    dsimp only [maxDiff2]; simp only [maxNat_eq_max, le_max_iff, le_refl, or_true]

lemma get2_pack8 (v0 v1 v2 v3 v4 v5 v6 v7 : ℕ)
    (h0 : v0 < 4) (h1 : v1 < 4) (h2 : v2 < 4) (h3 : v3 < 4)
    (h4 : v4 < 4) (h5 : v5 < 4) (h6 : v6 < 4) (h7 : v7 < 4) (m : Fin 8) :
    get2 (v0 + v1 * 4 + v2 * 16 + v3 * 64 + v4 * 256 + v5 * 1024 + v6 * 4096 + v7 * 16384) m.val =
      match m.val with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7 := by
  fin_cases m <;> dsimp only [get2] <;>
    simp only [Nat.shiftRight_eq_div_pow] <;> omega

/-- Decode packed 16-bit `nf` (`-f ∈ 0..3`) into `Fin 8 → ℤ`. -/
def decodeNF (nf : ℕ) : Fin 8 → ℤ :=
  fun m => -((get2 nf m.val : ℕ) : ℤ)

/-- Decode packed 16-bit `g` (`g ∈ 0..3`) into `Fin 8 → ℤ`. -/
def decodeG (g : ℕ) : Fin 8 → ℤ :=
  fun m => ((get2 g m.val : ℕ) : ℤ)

/-- Decode packed 48-bit `nmn` (`-M ∈ 0..4`) into `Fin 16 → ℤ`. -/
def decodeNM (nm : ℕ) : Fin 16 → ℤ :=
  fun idx => -((get3 nm idx.val : ℕ) : ℤ)

/-- Decode packed 48-bit `pn` (`P ∈ 0..4`) into `Fin 16 → ℤ`. -/
def decodeP (p : ℕ) : Fin 16 → ℤ :=
  fun idx => ((get3 p idx.val : ℕ) : ℤ)

/-- Decode state `i` of `C : PackedCert` into a `WithTop ℤ` cost table. -/
def decodeCertState (C : PackedCert) (i : ℕ) : Fin 8 × Fin 8 → WithTop ℤ :=
  tableOfDFG C.a (C.stD i : ℤ) (decodeNF (C.stNF i)) (decodeG (C.stG i))

/-- Soundness of pure-`Nat` `belowNat` for `TableLe` on `tableOfDFG`. -/
lemma belowNat_sound {a : ℕ} {d1 d2 : ℤ} {d1p d2p nf1 g1 nf2 g2 : ℕ}
    (hd1 : (d1p : ℤ) = d1 + 16) (hd2 : (d2p : ℤ) = d2 + 16)
    (h : belowNat a (a + 1) d1p nf1 g1 d2p nf2 g2 = true) :
    TableLe (tableOfDFG a d1 (decodeNF nf1) (decodeG g1))
      (tableOfDFG a d2 (decodeNF nf2) (decodeG g2)) := by
  intro ⟨x, y⟩
  dsimp only [tableOfDFG, decodeNF, decodeG]
  refine WithTop.coe_le_coe.mpr ?_
  have hle : d1p + a * maxDiff2 nf2 nf1 + (a + 1) * maxDiff2 g2 g1 ≤ d2p := Nat.ble_eq.mp h
  have hleZ : (d1p : ℤ) + (a : ℤ) * (maxDiff2 nf2 nf1 : ℤ) +
      ((a + 1 : ℕ) : ℤ) * (maxDiff2 g2 g1 : ℤ) ≤ (d2p : ℤ) := by exact_mod_cast hle
  have hfx : (get2 nf2 x.val : ℤ) - (get2 nf1 x.val : ℤ) ≤ (maxDiff2 nf2 nf1 : ℤ) := by
    have := get2_le_maxDiff2 nf2 nf1 x
    omega
  have hgy : (get2 g2 y.val : ℤ) - (get2 g1 y.val : ℤ) ≤ (maxDiff2 g2 g1 : ℤ) := by
    have := get2_le_maxDiff2 g2 g1 y
    omega
  have ha : (0 : ℤ) ≤ (a : ℤ) := Int.natCast_nonneg a
  have hb : (0 : ℤ) ≤ ((a + 1 : ℕ) : ℤ) := Int.natCast_nonneg (a + 1)
  nlinarith

private lemma minNat_cast_shift {r x : ℕ} {a b : ℤ}
    (hr : (r : ℤ) = a + 8) (hx : (x : ℤ) = b + 8) :
    (minNat r (x + 1) : ℤ) = min a (b + 1) + 8 := by
  rw [minNat_eq_min, Nat.cast_min, Nat.cast_add, Nat.cast_one, hr, hx]
  simp only [min_add]; congr 1; ring

private lemma minNat2_cast_shift {r x y : ℕ} {a b c : ℤ}
    (hr : (r : ℤ) = a + 8) (hx : (x : ℤ) = b + 8) (hy : (y : ℤ) = c + 8) :
    (minNat r (minNat x y + 1) : ℤ) = min a (min b c + 1) + 8 := by
  rw [minNat_eq_min, minNat_eq_min, Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_min, hr, hx, hy]
  simp only [min_add]; congr 1; congr 1 <;> ring

private lemma minNat3_cast_shift {r x y z : ℕ} {a b c d : ℤ}
    (hr : (r : ℤ) = a + 8) (hx : (x : ℤ) = b + 8) (hy : (y : ℤ) = c + 8) (hz : (z : ℤ) = d + 8) :
    (minNat r (minNat x (minNat y z) + 1) : ℤ) = min a (min b (min c d) + 1) + 8 := by
  rw [minNat_eq_min, minNat_eq_min, minNat_eq_min,
      Nat.cast_min, Nat.cast_add, Nat.cast_one, Nat.cast_min, Nat.cast_min, hr, hx, hy, hz]
  simp only [min_add]
  have h1 : b + 8 + 1 = b + 1 + 8 := by ring
  have h2 : c + 8 + 1 = c + 1 + 8 := by ring
  have h3 : d + 8 + 1 = d + 1 + 8 := by ring
  rw [h1, h2, h3]

/-- Linear-size 8-step DP equivalence for shifted `payInt` (avoids nested `min` blowup). -/
private lemma payInt_dp_steps (raw : Fin 8 → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 : ℕ)
    (h0 : (r0 : ℤ) = raw 0 + 8) (h1 : (r1 : ℤ) = raw 1 + 8)
    (h2 : (r2 : ℤ) = raw 2 + 8) (h3 : (r3 : ℤ) = raw 3 + 8)
    (h4 : (r4 : ℤ) = raw 4 + 8) (h5 : (r5 : ℤ) = raw 5 + 8)
    (h6 : (r6 : ℤ) = raw 6 + 8) (h7 : (r7 : ℤ) = raw 7 + 8) :
    let p7 := r7
    let p6 := minNat r6 (p7 + 1)
    let p5 := minNat r5 (p7 + 1)
    let p3 := minNat r3 (p7 + 1)
    let p4 := minNat r4 (minNat p5 p6 + 1)
    let p2 := minNat r2 (minNat p3 p6 + 1)
    let p1 := minNat r1 (minNat p3 p5 + 1)
    let p0 := minNat r0 (minNat p1 (minNat p2 p4) + 1)
    (p7 : ℤ) = payInt raw 7 + 8 ∧
    (p6 : ℤ) = payInt raw 6 + 8 ∧
    (p5 : ℤ) = payInt raw 5 + 8 ∧
    (p3 : ℤ) = payInt raw 3 + 8 ∧
    (p4 : ℤ) = payInt raw 4 + 8 ∧
    (p2 : ℤ) = payInt raw 2 + 8 ∧
    (p1 : ℤ) = payInt raw 1 + 8 ∧
    (p0 : ℤ) = payInt raw 0 + 8 := by
  intro p7 p6 p5 p3 p4 p2 p1 p0
  obtain ⟨q7, q6, q5, q3, q4, q2, q1, q0⟩ := payInt_dp_rec raw
  have e7 : (p7 : ℤ) = payInt raw 7 + 8 := by rw [q7]; exact h7
  have e6 : (p6 : ℤ) = payInt raw 6 + 8 := by rw [q6]; exact minNat_cast_shift h6 e7
  have e5 : (p5 : ℤ) = payInt raw 5 + 8 := by rw [q5]; exact minNat_cast_shift h5 e7
  have e3 : (p3 : ℤ) = payInt raw 3 + 8 := by rw [q3]; exact minNat_cast_shift h3 e7
  have e4 : (p4 : ℤ) = payInt raw 4 + 8 := by rw [q4]; exact minNat2_cast_shift h4 e5 e6
  have e2 : (p2 : ℤ) = payInt raw 2 + 8 := by rw [q2]; exact minNat2_cast_shift h2 e3 e6
  have e1 : (p1 : ℤ) = payInt raw 1 + 8 := by rw [q1]; exact minNat2_cast_shift h1 e3 e5
  have e0 : (p0 : ℤ) = payInt raw 0 + 8 := by rw [q0]; exact minNat3_cast_shift h0 e1 e2 e4
  exact ⟨e7, e6, e5, e3, e4, e2, e1, e0⟩

/-- Standalone unrolled `joinPackInt` equivalence for packed 16-bit vectors. -/
private lemma joinPackDP_eq (gx gy : ℕ) :
    let j0 := get2 gx 0 + get2 gy 0
    let j1 := maxNat (get2 gx 0 + get2 gy 1) (get2 gx 1 + get2 gy 0)
    let j2 := maxNat (get2 gx 0 + get2 gy 2) (get2 gx 2 + get2 gy 0)
    let j3 := maxNat (maxNat (get2 gx 0 + get2 gy 3) (get2 gx 1 + get2 gy 2))
                     (maxNat (get2 gx 2 + get2 gy 1) (get2 gx 3 + get2 gy 0))
    let j4 := maxNat (get2 gx 0 + get2 gy 4) (get2 gx 4 + get2 gy 0)
    let j5 := maxNat (maxNat (get2 gx 0 + get2 gy 5) (get2 gx 1 + get2 gy 4))
                     (maxNat (get2 gx 4 + get2 gy 1) (get2 gx 5 + get2 gy 0))
    let j6 := maxNat (maxNat (get2 gx 0 + get2 gy 6) (get2 gx 2 + get2 gy 4))
                     (maxNat (get2 gx 4 + get2 gy 2) (get2 gx 6 + get2 gy 0))
    let j7 := maxNat
      (maxNat (maxNat (get2 gx 0 + get2 gy 7) (get2 gx 1 + get2 gy 6))
              (maxNat (get2 gx 2 + get2 gy 5) (get2 gx 3 + get2 gy 4)))
      (maxNat (maxNat (get2 gx 4 + get2 gy 3) (get2 gx 5 + get2 gy 2))
              (maxNat (get2 gx 6 + get2 gy 1) (get2 gx 7 + get2 gy 0)))
    ∀ v : Fin 8, joinPackInt (decodeG gx) (decodeG gy) v =
      match v.val with
      | 0 => (j0 : ℤ) | 1 => (j1 : ℤ) | 2 => (j2 : ℤ) | 3 => (j3 : ℤ)
      | 4 => (j4 : ℤ) | 5 => (j5 : ℤ) | 6 => (j6 : ℤ) | _ => (j7 : ℤ) := by
  intro j0 j1 j2 j3 j4 j5 j6 j7 v
  fin_cases v
  · change joinPackInt (decodeG gx) (decodeG gy) 0 = (j0 : ℤ)
    simp only [joinPackInt_0, decodeG, j0, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 1 = (j1 : ℤ)
    simp only [joinPackInt_1, decodeG, j1, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 2 = (j2 : ℤ)
    simp only [joinPackInt_2, decodeG, j2, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 3 = (j3 : ℤ)
    simp only [joinPackInt_3, decodeG, j3, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 4 = (j4 : ℤ)
    simp only [joinPackInt_4, decodeG, j4, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 5 = (j5 : ℤ)
    simp only [joinPackInt_5, decodeG, j5, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 6 = (j6 : ℤ)
    simp only [joinPackInt_6, decodeG, j6, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl
  · change joinPackInt (decodeG gx) (decodeG gy) 7 = (j7 : ℤ)
    simp only [joinPackInt_7, decodeG, j7, maxNat_eq_max, Nat.cast_max, Nat.cast_add]; rfl

/-- Soundness of the 12-op subset-min DP `checkPayEq` for exact `payInt`. -/
lemma checkPayEq_sound (raw : Fin 8 → ℤ) (r0 r1 r2 r3 r4 r5 r6 r7 negC0 fv : ℕ)
    (h0 : (r0 : ℤ) = raw 0 + 8) (h1 : (r1 : ℤ) = raw 1 + 8)
    (h2 : (r2 : ℤ) = raw 2 + 8) (h3 : (r3 : ℤ) = raw 3 + 8)
    (h4 : (r4 : ℤ) = raw 4 + 8) (h5 : (r5 : ℤ) = raw 5 + 8)
    (h6 : (r6 : ℤ) = raw 6 + 8) (h7 : (r7 : ℤ) = raw 7 + 8)
    (hfv0 : get2 fv 0 = 0)
    (hchk : checkPayEq r0 r1 r2 r3 r4 r5 r6 r7 negC0 fv = true) :
    ∀ x : Fin 8, payInt raw x = -(negC0 : ℤ) + decodeNF fv x := by
  obtain ⟨e7, e6, e5, e3, e4, e2, e1, e0⟩ := payInt_dp_steps raw r0 r1 r2 r3 r4 r5 r6 r7
    h0 h1 h2 h3 h4 h5 h6 h7
  dsimp only [checkPayEq] at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩
  intro x
  fin_cases x
  · change payInt raw 0 = -(negC0 : ℤ) + -(get2 fv 0 : ℤ); omega
  · change payInt raw 1 = -(negC0 : ℤ) + -((fv >>> 2) % 4 : ℤ); omega
  · change payInt raw 2 = -(negC0 : ℤ) + -((fv >>> 4) % 4 : ℤ); omega
  · change payInt raw 3 = -(negC0 : ℤ) + -((fv >>> 6) % 4 : ℤ); omega
  · change payInt raw 4 = -(negC0 : ℤ) + -((fv >>> 8) % 4 : ℤ); omega
  · change payInt raw 5 = -(negC0 : ℤ) + -((fv >>> 10) % 4 : ℤ); omega
  · change payInt raw 6 = -(negC0 : ℤ) + -((fv >>> 12) % 4 : ℤ); omega
  · change payInt raw 7 = -(negC0 : ℤ) + -((fv >>> 14) % 4 : ℤ); omega

/-- Exact two-stage factorization of `foldCoverRawInt`. -/
def midCoverInt (f h : Fin 8 → ℤ) (idx : Fin 16) : ℤ :=
  let x0 := (idx.val >>> 3) % 2
  let x1 := (idx.val >>> 2) % 2
  let w0 := (idx.val >>> 1) % 2
  let w2 := idx.val % 2
  min (f ⟨x0 + 2 * w0, by omega⟩ + h ⟨x1 + 4 * w2, by omega⟩)
      (1 + f ⟨x0 + 2 * w0 + 4, by omega⟩ + h ⟨x1 + 2 + 4 * w2, by omega⟩)

def combCoverRawInt (M : Fin 16 → ℤ) (l : Fin 8 → ℤ) (x : Fin 8) : ℤ :=
  let x0 := x.val % 2
  let x1 := (x.val >>> 1) % 2
  let x2 := (x.val >>> 2) % 2
  let base := x0 * 8 + x1 * 4
  min (min (l ⟨x2, by omega⟩ + M ⟨base, by omega⟩)
           (1 + l ⟨x2 + 4, by omega⟩ + M ⟨base + 1, by omega⟩))
      (min (1 + l ⟨x2 + 2, by omega⟩ + M ⟨base + 2, by omega⟩)
           (2 + l ⟨x2 + 6, by omega⟩ + M ⟨base + 3, by omega⟩))

private lemma min8_reord (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) :
    min (min (min a0 a1) (min a2 a3)) (min (min a4 a5) (min a6 a7)) =
    min (min (min a0 a2) (min a4 a6)) (min (min a1 a3) (min a5 a7)) := by
  ac_rfl

private lemma max8_reord (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) :
    max (max (max a0 a1) (max a2 a3)) (max (max a4 a5) (max a6 a7)) =
    max (max (max a0 a2) (max a4 a6)) (max (max a1 a3) (max a5 a7)) := by
  ac_rfl

private lemma cover_leaf0 (a b d : ℤ) : (0 : ℤ) + a + b + d = d + (a + b) := by ring
private lemma cover_leaf1 (a b d : ℤ) : (1 : ℤ) + a + b + d = d + (1 + a + b) := by ring
private lemma cover_leaf2 (a b d : ℤ) : (1 : ℤ) + a + b + d = 1 + d + (a + b) := by ring
private lemma cover_leaf3 (a b d : ℤ) : (2 : ℤ) + a + b + d = 1 + d + (1 + a + b) := by ring
private lemma cover_leaf4 (a b d : ℤ) : (2 : ℤ) + a + b + d = 2 + d + (a + b) := by ring
private lemma cover_leaf5 (a b d : ℤ) : (3 : ℤ) + a + b + d = 2 + d + (1 + a + b) := by ring
private lemma pack_leaf (a b d : ℤ) : a + b + d = d + (a + b) := by ring

lemma foldCoverRawInt_eq_comb (f h l : Fin 8 → ℤ) (x : Fin 8) :
    foldCoverRawInt f h l x = combCoverRawInt (midCoverInt f h) l x := by
  fin_cases x <;>
    (dsimp only [foldCoverRawInt, fin8Min, combCoverRawInt, midCoverInt];
     simp only [add_min];
     rw [min8_reord];
     congr 1 <;> congr 1 <;> congr 1 <;>
       first | exact cover_leaf0 _ _ _ | exact cover_leaf1 _ _ _ | exact cover_leaf2 _ _ _
             | exact cover_leaf3 _ _ _ | exact cover_leaf4 _ _ _ | exact cover_leaf5 _ _ _)

lemma combCoverRawInt_add_const (M : Fin 16 → ℤ) (l : Fin 8 → ℤ) (c : ℤ) (x : Fin 8) :
    combCoverRawInt (fun i => c + M i) l x = c + combCoverRawInt M l x := by
  fin_cases x <;>
    (dsimp only [combCoverRawInt]; simp only [add_min]; congr 1 <;> congr 1 <;> ring)

lemma payInt_add_const (raw : Fin 8 → ℤ) (c : ℤ) (x : Fin 8) :
    payInt (fun z => c + raw z) x = c + payInt raw x := by
  apply le_antisymm
  · obtain ⟨z, hxz, hz⟩ := exists_payInt raw x
    have := payInt_le (fun z => c + raw z) hxz; omega
  · refine le_payInt (fun z => c + raw z) x fun z hxz => ?_
    have := payInt_le raw hxz; omega

/-- Exact two-stage factorization of `foldPackInt`. -/
def midPackInt (g k : Fin 8 → ℤ) (idx : Fin 16) : ℤ :=
  let y0 := (idx.val >>> 3) % 2
  let y1 := (idx.val >>> 2) % 2
  let w0 := (idx.val >>> 1) % 2
  let w2 := idx.val % 2
  max (g ⟨y0 + 2 * w0, by omega⟩ + k ⟨y1 + 2 + 4 * w2, by omega⟩)
      (g ⟨y0 + 2 * w0 + 4, by omega⟩ + k ⟨y1 + 4 * w2, by omega⟩)

def combPackInt (P : Fin 16 → ℤ) (r : Fin 8 → ℤ) (y : Fin 8) : ℤ :=
  let y0 := y.val % 2
  let y1 := (y.val >>> 1) % 2
  let y2 := (y.val >>> 2) % 2
  let base := y0 * 8 + y1 * 4
  max (max (r ⟨y2 + 6, by omega⟩ + P ⟨base, by omega⟩)
           (r ⟨y2 + 2, by omega⟩ + P ⟨base + 1, by omega⟩))
      (max (r ⟨y2 + 4, by omega⟩ + P ⟨base + 2, by omega⟩)
           (r ⟨y2, by omega⟩ + P ⟨base + 3, by omega⟩))

lemma foldPackInt_eq_comb (g k r : Fin 8 → ℤ) (y : Fin 8) :
    foldPackInt g k r y = combPackInt (midPackInt g k) r y := by
  fin_cases y <;>
    (dsimp only [foldPackInt, fin8Max, combPackInt, midPackInt];
     simp only [add_max];
     rw [max8_reord];
     congr 1 <;> congr 1 <;> congr 1 <;>
       exact pack_leaf _ _ _)

lemma combPackInt_add_const (P : Fin 16 → ℤ) (r : Fin 8 → ℤ) (c : ℤ) (y : Fin 8) :
    combPackInt (fun i => c + P i) r y = c + combPackInt P r y := by
  fin_cases y <;>
    (dsimp only [combPackInt]; simp only [add_max]; congr 1 <;> congr 1 <;> ring)

lemma midCoverNat_eq_midCoverInt (nf1 nf2 : ℕ) (idx : Fin 16) :
    (midCoverNat nf1 nf2 idx.val : ℤ) = midCoverInt (decodeNF nf1) (decodeNF nf2) idx + 8 := by
  dsimp only [midCoverNat, midCoverInt, decodeNF]
  simp only [minNat_eq_min, Nat.cast_min, min_add]
  have h1a := get2_le_three nf1 ((idx.val >>> 3) % 2 + 2 * ((idx.val >>> 1) % 2))
  have h1b := get2_le_three nf1 ((idx.val >>> 3) % 2 + 2 * ((idx.val >>> 1) % 2) + 4)
  have h2a := get2_le_three nf2 ((idx.val >>> 2) % 2 + 4 * (idx.val % 2))
  have h2b := get2_le_three nf2 ((idx.val >>> 2) % 2 + 2 + 4 * (idx.val % 2))
  congr 1 <;> omega

lemma midPackNat_eq_midPackInt (g1 g2 : ℕ) (idx : Fin 16) :
    (midPackNat g1 g2 idx.val : ℤ) = midPackInt (decodeG g1) (decodeG g2) idx := by
  dsimp only [midPackNat, midPackInt, decodeG]
  simp only [maxNat_eq_max, Nat.cast_max, Nat.cast_add]

lemma combCoverRawNat_eq_combCoverRawInt (nmn nf3 : ℕ)
    (hnm : ∀ idx : Fin 16, get3 nmn idx.val ≤ 4) (x : Fin 8) :
    (combCoverRawNat nmn nf3 x.val : ℤ) =
      combCoverRawInt (decodeNM nmn) (decodeNF nf3) x + 8 := by
  dsimp only [combCoverRawNat, combCoverRawInt, decodeNM, decodeNF]
  simp only [minNat_eq_min, Nat.cast_min, min_add]
  set x0 := x.val % 2; set x1 := (x.val >>> 1) % 2; set x2 := (x.val >>> 2) % 2
  set base := x0 * 8 + x1 * 4
  have hf0 := get2_le_three nf3 x2
  have hf1 := get2_le_three nf3 (x2 + 4)
  have hf2 := get2_le_three nf3 (x2 + 2)
  have hf3 := get2_le_three nf3 (x2 + 6)
  have hm0 : get3 nmn base ≤ 4 := hnm ⟨base, by omega⟩
  have hm1 : get3 nmn (base + 1) ≤ 4 := hnm ⟨base + 1, by omega⟩
  have hm2 : get3 nmn (base + 2) ≤ 4 := hnm ⟨base + 2, by omega⟩
  have hm3 : get3 nmn (base + 3) ≤ 4 := hnm ⟨base + 3, by omega⟩
  congr 1 <;> congr 1 <;> omega

lemma combPackNat_eq_combPackInt (pn g3 : ℕ) (y : Fin 8) :
    (combPackNat pn g3 y.val : ℤ) = combPackInt (decodeP pn) (decodeG g3) y := by
  dsimp only [combPackNat, combPackInt, decodeP, decodeG]
  simp only [maxNat_eq_max, Nat.cast_max, Nat.cast_add]

/-- Fast table-hoisted boolean check that every `MTable` entry has all 16 entries `≤ 4`. -/
def checkMLe4Aux (mTab nM : ℕ) : Bool :=
  allLt nM fun mi =>
    let mv := (mTab >>> (mi * 48)) % 281474976710656
    allLt 16 fun idx => Nat.ble (get3 mv idx) 4

def checkMLe4 (C : PackedCert) : Bool :=
  checkMLe4Aux C.MTable C.numM

/-- Fast table-hoisted per-row boolean check that every valid join output stays within `0..3`
without bit-packing overflow or `dOutP` underflow (takes only small tables, never `PackedCert`). -/
def checkJoinRangeRowAux (a S nSt stTab fTab gTab x : ℕ) : Bool :=
  let rx := (stTab >>> (x * 24)) % 16777216
  let dx := rx % 16
  let nfx := (fTab >>> (((rx >>> 4) % 64) * 16)) % 65536
  let gx := (gTab >>> (((rx >>> 10) % 64) * 16)) % 65536
  let sx := (rx >>> 16) % 256
  let xf0 := get2 nfx 0; let xf1 := get2 nfx 1; let xf2 := get2 nfx 2; let xf3 := get2 nfx 3
  let xf4 := get2 nfx 4; let xf5 := get2 nfx 5; let xf6 := get2 nfx 6; let xf7 := get2 nfx 7
  let xg0 := get2 gx 0; let xg1 := get2 gx 1; let xg2 := get2 gx 2; let xg3 := get2 gx 3
  let xg4 := get2 gx 4; let xg5 := get2 gx 5; let xg6 := get2 gx 6; let xg7 := get2 gx 7
  allLt nSt fun y =>
    let ry := (stTab >>> (y * 24)) % 16777216
    let sy := (ry >>> 16) % 256
    let noCommon := allLt S (fun s => !(Nat.beq ((sx >>> s) % 2) 1 && Nat.beq ((sy >>> s) % 2) 1))
    if noCommon then true
    else
      let dy := ry % 16
      let nfy := (fTab >>> (((ry >>> 4) % 64) * 16)) % 65536
      let gy := (gTab >>> (((ry >>> 10) % 64) * 16)) % 65536
      let yf0 := get2 nfy 0; let yf1 := get2 nfy 1; let yf2 := get2 nfy 2; let yf3 := get2 nfy 3
      let yf4 := get2 nfy 4; let yf5 := get2 nfy 5; let yf6 := get2 nfy 6; let yf7 := get2 nfy 7
      let yg0 := get2 gy 0; let yg1 := get2 gy 1; let yg2 := get2 gy 2; let yg3 := get2 gy 3
      let yg4 := get2 gy 4; let yg5 := get2 gy 5; let yg6 := get2 gy 6; let yg7 := get2 gy 7
      let r0 := 8 - xf0 - yf0; let r1 := 8 - xf1 - yf1
      let r2 := 8 - xf2 - yf2; let r3 := 8 - xf3 - yf3
      let r4 := 8 - xf4 - yf4; let r5 := 8 - xf5 - yf5
      let r6 := 8 - xf6 - yf6; let r7 := 8 - xf7 - yf7
      let p7 := r7
      let p6 := minNat r6 (p7 + 1); let p5 := minNat r5 (p7 + 1); let p3 := minNat r3 (p7 + 1)
      let p4 := minNat r4 (minNat p5 p6 + 1); let p2 := minNat r2 (minNat p3 p6 + 1)
      let p1 := minNat r1 (minNat p3 p5 + 1); let p0 := minNat r0 (minNat p1 (minNat p2 p4) + 1)
      let j0 := xg0 + yg0
      let j1 := maxNat (xg0 + yg1) (xg1 + yg0)
      let j2 := maxNat (xg0 + yg2) (xg2 + yg0)
      let j3 := maxNat (maxNat (xg0 + yg3) (xg1 + yg2)) (maxNat (xg2 + yg1) (xg3 + yg0))
      let j4 := maxNat (xg0 + yg4) (xg4 + yg0)
      let j5 := maxNat (maxNat (xg0 + yg5) (xg1 + yg4)) (maxNat (xg4 + yg1) (xg5 + yg0))
      let j6 := maxNat (maxNat (xg0 + yg6) (xg2 + yg4)) (maxNat (xg4 + yg2) (xg6 + yg0))
      let j7 := maxNat
        (maxNat (maxNat (xg0 + yg7) (xg1 + yg6)) (maxNat (xg2 + yg5) (xg3 + yg4)))
        (maxNat (maxNat (xg4 + yg3) (xg5 + yg2)) (maxNat (xg6 + yg1) (xg7 + yg0)))
      Nat.ble (a * 8) (16 + dx + dy + a * p0) &&
      Nat.ble p1 p0 && Nat.ble p2 p0 && Nat.ble p3 p0 && Nat.ble p4 p0 &&
      Nat.ble p5 p0 && Nat.ble p6 p0 && Nat.ble p7 p0 &&
      Nat.ble (p0 - p1) 3 && Nat.ble (p0 - p2) 3 && Nat.ble (p0 - p3) 3 && Nat.ble (p0 - p4) 3 &&
      Nat.ble (p0 - p5) 3 && Nat.ble (p0 - p6) 3 && Nat.ble (p0 - p7) 3 &&
      Nat.ble j0 3 && Nat.ble j1 3 && Nat.ble j2 3 && Nat.ble j3 3 &&
      Nat.ble j4 3 && Nat.ble j5 3 && Nat.ble j6 3 && Nat.ble j7 3

def checkJoinRangeRow (C : PackedCert) (x : ℕ) : Bool :=
  checkJoinRangeRowAux C.a C.S C.numStates C.stateTable C.fTable C.gTable x

private theorem orient_mLe4_ok : checkMLe4 orientCert = true := by decide +kernel
private theorem orient_jr_b0 :
    allRange 0 10 (checkJoinRangeRowAux orientCert.a orientCert.S orientCert.numStates
      orientCert.stateTable orientCert.fTable orientCert.gTable) = true := by decide +kernel
private theorem orient_jr_b1 :
    allRange 10 10 (checkJoinRangeRowAux orientCert.a orientCert.S orientCert.numStates
      orientCert.stateTable orientCert.fTable orientCert.gTable) = true := by decide +kernel
private theorem orient_jr_b2 :
    allRange 20 10 (checkJoinRangeRowAux orientCert.a orientCert.S orientCert.numStates
      orientCert.stateTable orientCert.fTable orientCert.gTable) = true := by decide +kernel
private theorem orient_jr_b3 :
    allRange 30 10 (checkJoinRangeRowAux orientCert.a orientCert.S orientCert.numStates
      orientCert.stateTable orientCert.fTable orientCert.gTable) = true := by decide +kernel
private theorem orient_jr_b4 :
    allRange 40 10 (checkJoinRangeRowAux orientCert.a orientCert.S orientCert.numStates
      orientCert.stateTable orientCert.fTable orientCert.gTable) = true := by decide +kernel
private theorem orient_jr_b5 :
    allRange 50 10 (checkJoinRangeRowAux orientCert.a orientCert.S orientCert.numStates
      orientCert.stateTable orientCert.fTable orientCert.gTable) = true := by decide +kernel

private theorem orient_joinRanges_ok :
    ∀ i, i < orientCert.numStates → checkJoinRangeRow orientCert i = true := by
  intro i hi
  by_cases h0 : i < 10
  · exact allRange_elim orient_jr_b0 i (by omega) (by omega)
  by_cases h1 : i < 20
  · exact allRange_elim orient_jr_b1 i (by omega) (by omega)
  by_cases h2 : i < 30
  · exact allRange_elim orient_jr_b2 i (by omega) (by omega)
  by_cases h3 : i < 40
  · exact allRange_elim orient_jr_b3 i (by omega) (by omega)
  by_cases h4 : i < 50
  · exact allRange_elim orient_jr_b4 i (by omega) (by omega)
  exact allRange_elim orient_jr_b5 i (by omega) (by exact hi)

private theorem link2_mLe4_ok : checkMLe4 link2Cert = true := by decide +kernel
private theorem link2_jr_b0 :
    allRange 0 10 (checkJoinRangeRowAux link2Cert.a link2Cert.S link2Cert.numStates
      link2Cert.stateTable link2Cert.fTable link2Cert.gTable) = true := by decide +kernel
private theorem link2_jr_b1 :
    allRange 10 10 (checkJoinRangeRowAux link2Cert.a link2Cert.S link2Cert.numStates
      link2Cert.stateTable link2Cert.fTable link2Cert.gTable) = true := by decide +kernel
private theorem link2_jr_b2 :
    allRange 20 10 (checkJoinRangeRowAux link2Cert.a link2Cert.S link2Cert.numStates
      link2Cert.stateTable link2Cert.fTable link2Cert.gTable) = true := by decide +kernel
private theorem link2_jr_b3 :
    allRange 30 10 (checkJoinRangeRowAux link2Cert.a link2Cert.S link2Cert.numStates
      link2Cert.stateTable link2Cert.fTable link2Cert.gTable) = true := by decide +kernel

private theorem link2_joinRanges_ok :
    ∀ i, i < link2Cert.numStates → checkJoinRangeRow link2Cert i = true := by
  intro i hi
  by_cases h0 : i < 10
  · exact allRange_elim link2_jr_b0 i (by omega) (by omega)
  by_cases h1 : i < 20
  · exact allRange_elim link2_jr_b1 i (by omega) (by omega)
  by_cases h2 : i < 30
  · exact allRange_elim link2_jr_b2 i (by omega) (by omega)
  exact allRange_elim link2_jr_b3 i (by omega) (by exact hi)

/-- Bundled soundness hypotheses for a `PackedCert`. -/
structure ValidPackedCert (C : PackedCert) : Prop where
  hb : C.b = C.a + 1
  hS_pos : 0 < C.S
  hS_le : C.S ≤ 4
  hN_le : C.numStates ≤ 64
  hF_le : C.numF ≤ 64
  hG_le : C.numG ≤ 64
  hM_le : C.numM ≤ 1024
  hP_le : C.numP ≤ 1024
  hFO_le : C.numFOut ≤ 64
  hGO_le : C.numGOut ≤ 64
  hMP_le : C.numMP ≤ 1024
  hFG_le : C.numFG ≤ 64
  hJwMod : C.jwRowMod = 2 ^ (C.numStates * C.S * 6)
  hMMMod : C.mMapRowMod = 2 ^ (C.numF * 12)
  hPMMod : C.pMapRowMod = 2 ^ (C.numG * 12)
  hCFMod : C.cf2RowMod = 2 ^ (C.numF * 8)
  hPFMod : C.pf2RowMod = 2 ^ (C.numG * 8)
  hXYMod : C.xyMpRowMod = 2 ^ (C.numStates * 10)
  hTMMod : C.tmRowMod = 2 ^ (C.S * C.S * 5)
  hBasics : C.checkBasics = true
  hMLe4 : checkMLe4 C = true
  hJoinRanges : ∀ i, i < C.numStates → checkJoinRangeRow C i = true
  hTopZ : C.checkTopZ = true
  hJoins : ∀ i, i < C.numStates → C.checkJoinsRow i = true
  hM : ∀ i, i < C.numF → C.checkMRow i = true
  hP : ∀ i, i < C.numG → C.checkPRow i = true
  hCF2 : ∀ i, i < C.numM → C.checkCF2Row i = true
  hPF2 : ∀ i, i < C.numP → C.checkPF2Row i = true
  hMaxD : ∀ i, i < C.numFOut → C.checkMaxDRow i = true
  hTopMid : ∀ i, i < C.numStates → C.checkTopMidRow i = true
  hContract : ∀ i, i < C.numMP → C.checkContractRow i = true

/-- Guarantee family decoded from a `PackedCert`. -/
def certFamily (C : PackedCert) (s : Fin C.S) : Set (Fin 8 × Fin 8 → WithTop ℤ) :=
  {g | ∃ i : ℕ, i < C.numStates ∧ C.stInSort i s.val = true ∧ g = decodeCertState C i}

/-- Auxiliary `Fin`-indexed relation from `C.rel`. -/
def certRel (C : PackedCert) (s0 s1 s2 sP : Fin C.S) : Prop :=
  C.rel s0.val s1.val s2.val sP.val = true

/-- Every state in `certFamily C s` satisfies `evalRoot ≤ 0`. -/
theorem validPackedCert_evalRoot_le_zero {C : PackedCert} (hV : ValidPackedCert C)
    (s : Fin C.S) {g : Fin 8 × Fin 8 → WithTop ℤ} (hg : g ∈ certFamily C s) :
    (tuzaAutomaton C.a C.S (certRel C) hV.hS_pos).evalRoot s g ≤ ((0 : ℤ) : WithTop ℤ) := by
  rcases hg with ⟨i, hi, _, rfl⟩
  rw [tuzaAutomaton_evalRoot]
  have hb := hV.hBasics
  dsimp only [PackedCert.checkBasics] at hb
  simp only [Bool.and_eq_true] at hb
  have hst := allLt_elim hb.1.1.2 i hi
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hst
  dsimp only [decodeCertState, tableOfDFG, decodeNF, decodeG]
  refine WithTop.coe_le_coe.mpr ?_
  have hf0 : get2 (C.stNF i) 0 = 0 := hst.1.1.2
  have hroot : C.stD i ≤ C.b * get2 (C.stG i) 7 := hst.2
  rw [hV.hb] at hroot
  have hrootZ : (C.stD i : ℤ) ≤ ((C.a + 1 : ℕ) : ℤ) * (get2 (C.stG i) 7 : ℤ) := by
    exact_mod_cast hroot
  change (C.stD i : ℤ) + (C.a : ℤ) * -(get2 (C.stNF i) 0 : ℤ) -
      ((C.a + 1 : ℕ) : ℤ) * (get2 (C.stG i) 7 : ℤ) ≤ 0
  rw [hf0]; simp; linarith

/-- Helper: `n >>> a >>> b = n >>> (a + b)` via `testBit`. -/
lemma nat_shiftRight_add (n a b : ℕ) : (n >>> a) >>> b = n >>> (a + b) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight, Nat.add_assoc]

/-- Helper: `((stRaw i >>> 16) >>> s) % 2 = (stSorts i >>> s) % 2` for `s < 4`. -/
lemma stRaw_sort_bit (C : PackedCert) (i s : ℕ) (hs : s < 4) :
    (((C.stRaw i >>> 16) >>> s) % 2) = (C.stSorts i >>> s) % 2 := by
  have h1 := shift_mod_shift_mod (C.stRaw i) 16 s 8 1 (by omega)
  rw [pow_one] at h1
  have h2 : (C.stRaw i >>> 16 >>> s) % 2 = (C.stRaw i >>> (16 + s)) % 2 := by
    rw [nat_shiftRight_add]
  rw [h2, ← h1]; rfl

private lemma mul_add_le_mul (a b k : ℕ) (h : a < b) : a * k + k ≤ b * k := by
  calc a * k + k = (a + 1) * k := by ring
    _ ≤ b * k := Nat.mul_le_mul_right k h

private lemma prod_mul_add_le (a b c k : ℕ) (ha : a < c) (hb : b < c) :
    (a * c + b) * k + k ≤ c * c * k := by
  calc (a * c + b) * k + k = (a * c + (b + 1)) * k := by ring
    _ ≤ (a * c + c) * k := Nat.mul_le_mul_right k (Nat.add_le_add_left hb _)
    _ = (a + 1) * c * k := by ring
    _ ≤ c * c * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_right c ha)

private lemma mul_prod_add_le (y n s S k : ℕ) (hy : y < n) (hs : s < S) :
    y * (S * k) + s * k + k ≤ n * S * k := by
  calc y * (S * k) + s * k + k = (y * S + (s + 1)) * k := by ring
    _ ≤ (y * S + S) * k := Nat.mul_le_mul_right k (Nat.add_le_add_left hs _)
    _ = (y + 1) * S * k := by ring
    _ ≤ n * S * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_right S hy)

set_option maxHeartbeats 800000 in
/-- **Core Certificate Closure Theorem:**
Any `ValidPackedCert C` decodes directly into an `IsClosedTropicalFamily` for
`tuzaAutomaton C.a C.S (certRel C) hV.hS_pos`. -/
theorem validPackedCert_isClosedTropicalFamily {C : PackedCert} (hV : ValidPackedCert C) :
    (tuzaAutomaton C.a C.S (certRel C) hV.hS_pos).IsClosedTropicalFamily (certFamily C) := by
  have hb := hV.hBasics
  dsimp only [PackedCert.checkBasics] at hb
  simp only [Bool.and_eq_true] at hb
  have hZero := hb.1.1.1.1
  have hTri := hb.1.1.1.2
  have hStates := hb.1.1.2
  have hFOut0 := hb.1.2
  have hM_le4 : ∀ mi, mi < C.numM → ∀ idx : Fin 16, get3 (C.mVec mi) idx.val ≤ 4 := by
    intro mi hmi idx
    exact Nat.ble_eq.mp (allLt_elim (allLt_elim hV.hMLe4 mi hmi) idx.val idx.isLt)
  have hstProps : ∀ i, i < C.numStates →
      C.stFId i < C.numF ∧ C.stGId i < C.numG ∧
      get2 (C.stNF i) 0 = 0 ∧ get2 (C.stG i) 0 = 0 := by
    intro i hi
    have h := allLt_elim hStates i hi
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2⟩
  have hM_spec : ∀ fi, fi < C.numF → ∀ fj, fj < C.numF →
      C.mMapId fi fj < C.numM ∧
      (∀ idx : Fin 16,
        midCoverInt (decodeNF (C.fVec fi)) (decodeNF (C.fVec fj)) idx =
          -(C.mMapNegM0 fi fj : ℤ) + decodeNM (C.mVec (C.mMapId fi fj)) idx) := by
    intro fi hfi fj hfj
    have hrow := allLt_elim (hV.hM fi hfi) fj hfj
    dsimp only at hrow
    simp only [Bool.and_eq_true, Nat.blt_eq] at hrow
    have hslice : (((C.MMapTable >>> (fi * C.numF * 12)) % C.mMapRowMod) >>> (fj * 12)) % 4096 =
        C.mMapRaw fi fj := by
      rw [hV.hMMMod]
      have := shift_mod_shift_mod C.MMapTable (fi * C.numF * 12) (fj * 12) (C.numF * 12) 12
        (by nlinarith)
      simpa [PackedCert.mMapRaw, Nat.add_mul, Nat.mul_assoc] using this
    have hmid : C.mMapId fi fj < C.numM := by
      simpa [PackedCert.mMapId, hslice] using hrow.1
    refine ⟨hmid, fun idx => ?_⟩
    have hidx := allLt_elim hrow.2 idx.val idx.isLt
    simp only [Nat.beq_eq, hslice] at hidx
    have hnat := midCoverNat_eq_midCoverInt (C.fVec fi) (C.fVec fj) idx
    have hne : midCoverNat (C.fVec fi) (C.fVec fj) idx.val + C.mMapNegM0 fi fj +
        get3 (C.mVec (C.mMapId fi fj)) idx.val = 8 := by
      simpa [PackedCert.mMapNegM0, PackedCert.mMapId, PackedCert.fVec, PackedCert.mVec] using hidx
    dsimp only [decodeNM]
    omega
  have hP_spec : ∀ gi, gi < C.numG → ∀ gj, gj < C.numG →
      C.pMapId gi gj < C.numP ∧
      (∀ idx : Fin 16,
        midPackInt (decodeG (C.gVec gi)) (decodeG (C.gVec gj)) idx =
          (C.pMapP0 gi gj : ℤ) + decodeP (C.pVec (C.pMapId gi gj)) idx) := by
    intro gi hgi gj hgj
    have hrow := allLt_elim (hV.hP gi hgi) gj hgj
    dsimp only at hrow
    simp only [Bool.and_eq_true, Nat.blt_eq] at hrow
    have hslice : (((C.PMapTable >>> (gi * C.numG * 12)) % C.pMapRowMod) >>> (gj * 12)) % 4096 =
        C.pMapRaw gi gj := by
      rw [hV.hPMMod]
      have := shift_mod_shift_mod C.PMapTable (gi * C.numG * 12) (gj * 12) (C.numG * 12) 12
        (by nlinarith)
      simpa [PackedCert.pMapRaw, Nat.add_mul, Nat.mul_assoc] using this
    have hpid : C.pMapId gi gj < C.numP := by
      simpa [PackedCert.pMapId, hslice] using hrow.1
    refine ⟨hpid, fun idx => ?_⟩
    have hidx := allLt_elim hrow.2 idx.val idx.isLt
    simp only [Nat.beq_eq, hslice] at hidx
    have hnat := midPackNat_eq_midPackInt (C.gVec gi) (C.gVec gj) idx
    have hne : midPackNat (C.gVec gi) (C.gVec gj) idx.val =
        C.pMapP0 gi gj + get3 (C.pVec (C.pMapId gi gj)) idx.val := by
      simpa [PackedCert.pMapP0, PackedCert.pMapId, PackedCert.gVec, PackedCert.pVec] using hidx
    dsimp only [decodeP]
    omega
  have hCF2_spec : ∀ mi, mi < C.numM → ∀ fk, fk < C.numF →
      C.cf2Id mi fk < C.numFOut ∧
      (∀ x : Fin 8,
        payInt (combCoverRawInt (decodeNM (C.mVec mi)) (decodeNF (C.fVec fk))) x =
          -(C.cf2NegC0 mi fk : ℤ) + decodeNF (C.fOutVec (C.cf2Id mi fk)) x) := by
    intro mi hmi fk hfk
    have hrow := allLt_elim (hV.hCF2 mi hmi) fk hfk
    dsimp only at hrow
    simp only [Bool.and_eq_true, Nat.blt_eq] at hrow
    have hslice : (((C.cf2Table >>> (mi * C.numF * 8)) % C.cf2RowMod) >>> (fk * 8)) % 256 =
        C.cf2Raw mi fk := by
      rw [hV.hCFMod]
      have := shift_mod_shift_mod C.cf2Table (mi * C.numF * 8) (fk * 8) (C.numF * 8) 8
        (by nlinarith)
      simpa [PackedCert.cf2Raw, Nat.add_mul, Nat.mul_assoc] using this
    have hci : C.cf2Id mi fk < C.numFOut := by
      simpa [PackedCert.cf2Id, hslice] using hrow.1
    refine ⟨hci, ?_⟩
    have hf0 : get2 (C.fOutVec (C.cf2Id mi fk)) 0 = 0 :=
      Nat.beq_eq.mp (allLt_elim hFOut0 (C.cf2Id mi fk) hci)
    have hpay : checkPayEq
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 0)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 1)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 2)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 3)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 4)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 5)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 6)
        (combCoverRawNat (C.mVec mi) (C.fVec fk) 7)
        (C.cf2NegC0 mi fk) (C.fOutVec (C.cf2Id mi fk)) = true := by
      simpa [PackedCert.cf2NegC0, PackedCert.cf2Id, PackedCert.fVec, PackedCert.fOutVec,
        hslice] using hrow.2
    exact checkPayEq_sound (combCoverRawInt (decodeNM (C.mVec mi)) (decodeNF (C.fVec fk)))
      _ _ _ _ _ _ _ _ _ _
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 0)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 1)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 2)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 3)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 4)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 5)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 6)
      (combCoverRawNat_eq_combCoverRawInt _ _ (hM_le4 mi hmi) 7)
      hf0 hpay
  have hPF2_spec : ∀ pi, pi < C.numP → ∀ gk, gk < C.numG →
      C.pf2Id pi gk < C.numGOut ∧
      (∀ y : Fin 8,
        combPackInt (decodeP (C.pVec pi)) (decodeG (C.gVec gk)) y =
          (C.pf2Q0 pi gk : ℤ) + decodeG (C.gOutVec (C.pf2Id pi gk)) y) := by
    intro pi hpi gk hgk
    have hrow := allLt_elim (hV.hPF2 pi hpi) gk hgk
    dsimp only at hrow
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hrow
    have hslice : (((C.pf2Table >>> (pi * C.numG * 8)) % C.pf2RowMod) >>> (gk * 8)) % 256 =
        C.pf2Raw pi gk := by
      rw [hV.hPFMod]
      have := shift_mod_shift_mod C.pf2Table (pi * C.numG * 8) (gk * 8) (C.numG * 8) 8
        (by nlinarith)
      simpa [PackedCert.pf2Raw, Nat.add_mul, Nat.mul_assoc] using this
    have hgi : C.pf2Id pi gk < C.numGOut := by
      simpa [PackedCert.pf2Id, hslice] using hrow.1.1.1.1.1.1.1.1
    refine ⟨hgi, fun y => ?_⟩
    have hnat := combPackNat_eq_combPackInt (C.pVec pi) (C.gVec gk) y
    simp only [hslice] at hrow
    rw [← hnat]
    fin_cases y
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 0 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 0 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.1.1.1.1.1.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 0 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 0 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 1 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 1 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.1.1.1.1.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 1 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 1 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 2 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 2 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.1.1.1.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 2 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 2 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 3 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 3 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.1.1.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 3 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 3 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 4 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 4 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.1.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 4 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 4 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 5 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 5 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 5 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 5 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 6 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 6 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.1.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 6 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 6 : ℤ)
      exact_mod_cast h
    · have h : combPackNat (C.pVec pi) (C.gVec gk) 7 = C.pf2Q0 pi gk + get2 (C.gOutVec (C.pf2Id pi gk)) 7 := by
        simpa [PackedCert.pVec, PackedCert.gVec, PackedCert.gOutVec, PackedCert.pf2Q0, PackedCert.pf2Id, get2] using hrow.2
      change (combPackNat (C.pVec pi) (C.gVec gk) 7 : ℤ) = (C.pf2Q0 pi gk : ℤ) + (get2 (C.gOutVec (C.pf2Id pi gk)) 7 : ℤ)
      exact_mod_cast h
  have hMaxD_spec : ∀ ci, ci < C.numFOut → ∀ pi, pi < C.numGOut → ∀ s, s < C.S →
      C.maxWVal s ci pi < C.numStates ∧ C.stInSort (C.maxWVal s ci pi) s = true ∧
      TableLe (tableOfDFG C.a (C.maxDVal s ci pi : ℤ) (decodeNF (C.fOutVec ci)) (decodeG (C.gOutVec pi)))
        (decodeCertState C (C.maxWVal s ci pi)) := by
    intro ci hci pi hpi s hs
    have hrow := allLt_elim (allLt_elim (hV.hMaxD ci hci) pi hpi) s hs
    dsimp only at hrow
    simp only [Bool.and_eq_true, Nat.blt_eq] at hrow
    have hd_sl : (((C.maxDRow ci >>> (pi * C.S * 4)) % 65536) >>> (s * 4)) % 16 = C.maxDVal s ci pi := by
      have := shift_mod_shift_mod (C.maxDRow ci) (pi * C.S * 4) (s * 4) 16 4 (by have := hV.hS_le; omega)
      simpa [PackedCert.maxDVal, Nat.add_mul, Nat.mul_assoc] using this
    have hw_sl : (((C.maxWRow ci >>> (pi * C.S * 6)) % 16777216) >>> (s * 6)) % 64 = C.maxWVal s ci pi := by
      have := shift_mod_shift_mod (C.maxWRow ci) (pi * C.S * 6) (s * 6) 24 6 (by have := hV.hS_le; omega)
      simpa [PackedCert.maxWVal, Nat.add_mul, Nat.mul_assoc] using this
    simp only [hd_sl, hw_sl] at hrow
    refine ⟨hrow.1.1, ?_, ?_⟩
    · have hstS := stRaw_sort_bit C (C.maxWVal s ci pi) s (by have := hV.hS_le; omega)
      dsimp only [PackedCert.stRaw] at hstS
      simpa [PackedCert.stInSort, hstS] using hrow.1.2
    · have hbel : belowNat C.a (C.a + 1) (16 + C.maxDVal s ci pi) (C.fOutVec ci) (C.gOutVec pi)
          (16 + C.stD (C.maxWVal s ci pi)) (C.stNF (C.maxWVal s ci pi)) (C.stG (C.maxWVal s ci pi)) = true := by
        simpa [hV.hb, PackedCert.stD, PackedCert.stNF, PackedCert.stG, PackedCert.stFId,
          PackedCert.stGId, PackedCert.stRaw, PackedCert.fVec, PackedCert.gVec,
          PackedCert.gOutVec] using hrow.2
      exact belowNat_sound (by omega) (by omega) hbel
  -- Now construct `IsClosedTropicalFamily`!
  refine ⟨?_, ?_⟩
  · -- `step_closed`
    intro τ gs hgs
    cases τ with
    | emptyLeaf s =>
      simp only [Nat.blt_eq, Nat.beq_eq] at hZero
      refine ⟨decodeCertState C 0, ⟨0, hZero.1.1.1.1, allLt_elim hZero.2 s.val s.isLt, rfl⟩, ?_⟩
      rw [tuzaAutomaton_liftTrans_emptyLeaf]
      intro ⟨x, y⟩
      simp only [decodeCertState, tableOfDFG, decodeNF, decodeG, hZero.1.1.1.2,
        hZero.1.1.2, hZero.1.2, get2]
      simp
    | triLeaf =>
      simp only [Nat.blt_eq, Nat.beq_eq] at hTri
      refine ⟨decodeCertState C C.triIdx, ⟨C.triIdx, hTri.1.1.1.1, hTri.2, rfl⟩, ?_⟩
      rw [tuzaAutomaton_liftTrans_triLeaf]
      intro ⟨x, y⟩
      simp only [decodeCertState, tableOfDFG, decodeNF, decodeG, hTri.1.1.1.2,
        hTri.1.1.2, hTri.1.2]
      refine WithTop.coe_le_coe.mpr ?_
      have hx : (if x = 0 then (1 : ℤ) else 0) = 1 + -((get2 0x5554 x.val : ℕ) : ℤ) := by
        fin_cases x <;> decide
      have hy : (if y = 7 then (1 : ℤ) else 0) = ((get2 0x4000 y.val : ℕ) : ℤ) := by
        fin_cases y <;> decide
      rw [hx, hy]
      exact le_of_eq (by ring)
    | fold s0 s1 s2 sP hrel =>
      rcases hgs (0 : Fin 3) with ⟨x, hx, hxs0, hgx⟩
      rcases hgs (1 : Fin 3) with ⟨y, hy, hys1, hgy⟩
      rcases hgs (2 : Fin 3) with ⟨z, hz, hzs2, hgz⟩
      have hgs_match : gs = fun i => match i.val with
          | 0 => tableOfDFG C.a (C.stD x : ℤ) (decodeNF (C.stNF x)) (decodeG (C.stG x))
          | 1 => tableOfDFG C.a (C.stD y : ℤ) (decodeNF (C.stNF y)) (decodeG (C.stG y))
          | _ => tableOfDFG C.a (C.stD z : ℤ) (decodeNF (C.stNF z)) (decodeG (C.stG z)) := by
        funext i; fin_cases i; exact hgx; exact hgy; exact hgz
      rw [hgs_match]
      rw [tuzaAutomaton_liftTrans_fold_tableOfDFG C.a C.S (certRel C) hV.hS_pos hrel]
      obtain ⟨hfx, hgx_id, _, _⟩ := hstProps x hx
      obtain ⟨hfy, hgy_id, _, _⟩ := hstProps y hy
      obtain ⟨hfz, hgz_id, _, _⟩ := hstProps z hz
      set fx := C.stFId x; set fy := C.stFId y; set fz := C.stFId z
      set gx := C.stGId x; set gy := C.stGId y; set gz := C.stGId z
      obtain ⟨hmid, hMeq⟩ := hM_spec fx hfx fy hfy
      obtain ⟨hpid, hPeq⟩ := hP_spec gx hgx_id gy hgy_id
      set negM0 := C.mMapNegM0 fx fy; set mid := C.mMapId fx fy
      set p0 := C.pMapP0 gx gy; set pid := C.pMapId gx gy
      obtain ⟨hci, hCF2eq⟩ := hCF2_spec mid hmid fz hfz
      obtain ⟨hpi, hPF2eq⟩ := hPF2_spec pid hpid gz hgz_id
      set negC0 := C.cf2NegC0 mid fz; set ci := C.cf2Id mid fz
      set q0 := C.pf2Q0 pid gz; set pi := C.pf2Id pid gz
      -- Step 4a: `topMid` bound
      have htm_row := allLt_elim (hV.hTopMid x hx) y hy
      dsimp only at htm_row
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at htm_row
      have hfy_def : ((C.stateTable >>> (y * 24)) % 16777216) >>> 4 % 64 = fy := rfl
      have hgy_def : ((C.stateTable >>> (y * 24)) % 16777216) >>> 10 % 64 = gy := rfl
      have hdy_def : ((C.stateTable >>> (y * 24)) % 16777216) % 16 = C.stD y := rfl
      have hsy_def : ((C.stateTable >>> (y * 24)) % 16777216) >>> 16 % 256 = C.stSorts y := rfl
      have hm_sl : (((C.MMapTable >>> (C.stFId x * C.numF * 12)) % C.mMapRowMod) >>> (fy * 12)) % 4096 =
          C.mMapRaw fx fy := by
        rw [hV.hMMMod]
        have := shift_mod_shift_mod C.MMapTable (fx * C.numF * 12) (fy * 12) (C.numF * 12) 12
          (mul_add_le_mul fy C.numF 12 hfy)
        simpa [fx, PackedCert.mMapRaw, Nat.add_mul, Nat.mul_assoc] using this
      have hp_sl : (((C.PMapTable >>> (C.stGId x * C.numG * 12)) % C.pMapRowMod) >>> (gy * 12)) % 4096 =
          C.pMapRaw gx gy := by
        rw [hV.hPMMod]
        have := shift_mod_shift_mod C.PMapTable (gx * C.numG * 12) (gy * 12) (C.numG * 12) 12
          (mul_add_le_mul gy C.numG 12 hgy_id)
        simpa [gx, PackedCert.pMapRaw, Nat.add_mul, Nat.mul_assoc] using this
      have hxy_sl : (((C.xyMpTable >>> (x * C.numStates * 10)) % C.xyMpRowMod) >>> (y * 10)) % 1024 =
          C.xyMp x y := by
        rw [hV.hXYMod]
        have := shift_mod_shift_mod C.xyMpTable (x * C.numStates * 10) (y * 10) (C.numStates * 10) 10
          (mul_add_le_mul y C.numStates 10 hy)
        simpa [PackedCert.xyMp, Nat.add_mul, Nat.mul_assoc] using this
      set mpi := C.xyMp x y
      have hmpi : mpi < C.numMP := by simpa [mpi, hxy_sl] using htm_row.1.1.1.1
      have hmp_mid : C.mpMid mpi = mid := by
        have h := htm_row.1.1.1.2
        rw [hfy_def, hxy_sl, hm_sl] at h
        exact h
      have hmp_pid : C.mpPid mpi = pid := by
        have h := htm_row.1.1.2
        rw [hgy_def, hxy_sl, hp_sl] at h
        exact h
      have hno_uf : C.a * negM0 + C.b * p0 ≤ 4 + C.stD x + C.stD y := by
        have h := htm_row.1.2
        rw [hfy_def, hgy_def, hdy_def, hm_sl, hp_sl] at h
        exact h
      have hs0_ne0 : (C.stSorts x >>> s0.val) % 2 ≠ 0 := by
        have h1 : (C.stSorts x >>> s0.val) % 2 = 1 := Nat.beq_eq.mp hxs0
        omega
      have hs1_ne0 : (C.stSorts y >>> s1.val) % 2 ≠ 0 := by
        have h1 : (C.stSorts y >>> s1.val) % 2 = 1 := Nat.beq_eq.mp hys1
        omega
      have htm1 := allLt_elim htm_row.2 s0.val s0.isLt
      simp only [hs0_ne0, ↓reduceIte] at htm1
      have htm2 := allLt_elim htm1 s1.val s1.isLt
      simp only [hsy_def, hs1_ne0, ↓reduceIte] at htm2
      have htm_check := allLt_elim (allLt_elim htm2 s2.val s2.isLt) sP.val sP.isLt
      have hrel_b : C.rel s0.val s1.val s2.val sP.val = true := hrel
      have htm_sl : (((C.topMidTable >>> (mpi * C.S * C.S * 5)) % C.tmRowMod) >>>
          ((s2.val * C.S + sP.val) * 5)) % 32 = C.topMidEnc mpi s2.val sP.val := by
        rw [hV.hTMMod]
        have hbk : (s2.val * C.S + sP.val) * 5 + 5 ≤ C.S * C.S * 5 :=
          prod_mul_add_le s2.val sP.val C.S 5 s2.isLt sP.isLt
        have := shift_mod_shift_mod C.topMidTable (mpi * C.S * C.S * 5)
          ((s2.val * C.S + sP.val) * 5) (C.S * C.S * 5) 5 hbk
        simpa [PackedCert.topMidEnc, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using this
      simp only [hrel_b, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
        hfy_def, hgy_def, hdy_def, hm_sl, hp_sl, hxy_sl, htm_sl] at htm_check
      have htm_pos : 0 < C.topMidEnc mpi s2.val sP.val := htm_check.1
      have htm_le : 4 + C.stD x + C.stD y - C.a * negM0 - C.b * p0 ≤ C.topMidEnc mpi s2.val sP.val :=
        htm_check.2
      -- Step 4b: `topZ` bound
      have htz_all := allLt_elim hV.hTopZ z hz
      dsimp only at htz_all
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at htz_all
      set fgi := C.stateFg z
      have hfgi : fgi < C.numFG := htz_all.1.1.1
      have hfg_f : C.fgFId fgi = fz := htz_all.1.1.2
      have hfg_g : C.fgGId fgi = gz := htz_all.1.2
      have htz_k := allLt_elim htz_all.2 s2.val s2.isLt
      have hs2_ne0 : (C.stSorts z >>> s2.val) % 2 ≠ 0 := by
        have h1 : (C.stSorts z >>> s2.val) % 2 = 1 := Nat.beq_eq.mp hzs2
        omega
      simp only [hs2_ne0, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at htz_k
      have htz_pos : 0 < C.topZEnc fgi s2.val := htz_k.1
      have htz_le : C.stD z + 1 ≤ C.topZEnc fgi s2.val := htz_k.2
      -- Step 4c: `contract` bound
      have hcf_sl : (((C.cf2Table >>> (mid * C.numF * 8)) % C.cf2RowMod) >>> (fz * 8)) % 256 =
          C.cf2Raw mid fz := by
        rw [hV.hCFMod]
        have := shift_mod_shift_mod C.cf2Table (mid * C.numF * 8) (fz * 8) (C.numF * 8) 8
          (mul_add_le_mul fz C.numF 8 hfz)
        simpa [PackedCert.cf2Raw, Nat.add_mul, Nat.mul_assoc] using this
      have hpf_sl : (((C.pf2Table >>> (pid * C.numG * 8)) % C.pf2RowMod) >>> (gz * 8)) % 256 =
          C.pf2Raw pid gz := by
        rw [hV.hPFMod]
        have := shift_mod_shift_mod C.pf2Table (pid * C.numG * 8) (gz * 8) (C.numG * 8) 8
          (mul_add_le_mul gz C.numG 8 hgz_id)
        simpa [PackedCert.pf2Raw, Nat.add_mul, Nat.mul_assoc] using this
      have htz_sl : (((C.topZTable >>> (fgi * C.S * 4)) % 65536) >>> (s2.val * 4)) % 16 =
          C.topZEnc fgi s2.val := by
        have := shift_mod_shift_mod C.topZTable (fgi * C.S * 4) (s2.val * 4) 16 4 (by have := hV.hS_le; omega)
        simpa [PackedCert.topZEnc, Nat.add_mul, Nat.mul_assoc] using this
      have htm2_sl : (((((C.topMidTable >>> (mpi * C.S * C.S * 5)) % C.tmRowMod) >>>
          (s2.val * C.S * 5)) % 1048576) >>> (sP.val * 5)) % 32 = C.topMidEnc mpi s2.val sP.val := by
        have hstep1 := shift_mod_shift_mod ((C.topMidTable >>> (mpi * C.S * C.S * 5)) % C.tmRowMod)
          (s2.val * C.S * 5) (sP.val * 5) 20 5 (by have := hV.hS_le; omega)
        rw [show (1048576 : ℕ) = 2 ^ 20 by decide, show (32 : ℕ) = 2 ^ 5 by decide]
        rw [hstep1]
        have hstep2 : (s2.val * C.S * 5 + sP.val * 5) = (s2.val * C.S + sP.val) * 5 := by ring
        rw [hstep2]
        exact htm_sl
      have hd_sl : (((C.maxDRow ci >>> (pi * C.S * 4)) % 65536) >>> (sP.val * 4)) % 16 =
          C.maxDVal sP.val ci pi := by
        have := shift_mod_shift_mod (C.maxDRow ci) (pi * C.S * 4) (sP.val * 4) 16 4
          (by have := hV.hS_le; omega)
        simpa [PackedCert.maxDVal, Nat.add_mul, Nat.mul_assoc] using this
      have htz_ne0 : Nat.beq (C.topZEnc fgi s2.val) 0 = false := by
        cases h : Nat.beq (C.topZEnc fgi s2.val) 0 with
        | false => rfl
        | true => have := Nat.beq_eq.mp h; omega
      have htm_ne0 : Nat.beq (C.topMidEnc mpi s2.val sP.val) 0 = false := by
        cases h : Nat.beq (C.topMidEnc mpi s2.val sP.val) 0 with
        | false => rfl
        | true => have := Nat.beq_eq.mp h; omega
      have hcon1 := allLt_elim (allLt_elim (hV.hContract mpi hmpi) fgi hfgi) s2.val s2.isLt
      dsimp only at hcon1
      rw [htz_sl, htz_ne0] at hcon1
      simp only [Bool.false_eq_true, ↓reduceIte] at hcon1
      have hcon := allLt_elim hcon1 sP.val sP.isLt
      have hcon_le : C.topMidEnc mpi s2.val sP.val + C.topZEnc fgi s2.val ≤
          C.maxDVal sP.val ci pi + (5 + C.a * negC0 + C.b * q0) := by
        have hmp_m' : C.mpPairRaw mpi % 1024 = mid := hmp_mid
        have hmp_p' : C.mpPairRaw mpi >>> 10 = pid := hmp_pid
        have hfg_f' : ((C.fgTable >>> (fgi * 12)) % 4096) % 64 = fz := hfg_f
        have hfg_g' : ((C.fgTable >>> (fgi * 12)) % 4096) >>> 6 = gz := hfg_g
        simp only [hmp_m', hmp_p', hfg_f', hfg_g', hcf_sl, hpf_sl, htm2_sl,
          htm_ne0, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hcon
        change C.topMidEnc mpi s2.val sP.val + C.topZEnc fgi s2.val ≤
            (((C.maxDRow ci >>> (pi * C.S * 4)) % 65536) >>> (sP.val * 4)) % 16 +
            (5 + C.a * negC0 + C.b * q0) at hcon
        rwa [hd_sl] at hcon
      -- Combine into witness `w = C.maxWVal sP ci pi`!
      obtain ⟨hw_lt, hw_sort, hw_dom⟩ := hMaxD_spec ci hci pi hpi sP.val sP.isLt
      refine ⟨decodeCertState C (C.maxWVal sP.val ci pi),
        ⟨C.maxWVal sP.val ci pi, hw_lt, hw_sort, rfl⟩, ?_⟩
      refine tableLe_trans ?_ hw_dom
      intro ⟨u, v⟩
      dsimp only [tableOfDFG]
      refine WithTop.coe_le_coe.mpr ?_
      -- Evaluate `foldCoverInt` and `foldPackInt` via our two-stage identities!
      have hfc : foldCoverInt (decodeNF (C.stNF x)) (decodeNF (C.stNF y)) (decodeNF (C.stNF z)) u =
          -(negM0 : ℤ) - (negC0 : ℤ) + decodeNF (C.fOutVec ci) u := by
        dsimp only [foldCoverInt, PackedCert.stNF]
        have h1 : foldCoverRawInt (decodeNF (C.fVec fx)) (decodeNF (C.fVec fy)) (decodeNF (C.fVec fz)) =
            fun w => -(negM0 : ℤ) + combCoverRawInt (decodeNM (C.mVec mid)) (decodeNF (C.fVec fz)) w := by
          funext w
          rw [foldCoverRawInt_eq_comb]
          have hmf : midCoverInt (decodeNF (C.fVec fx)) (decodeNF (C.fVec fy)) =
              fun idx => -(negM0 : ℤ) + decodeNM (C.mVec mid) idx := funext hMeq
          rw [hmf, combCoverRawInt_add_const]
        rw [h1, payInt_add_const, hCF2eq u]
        ring
      have hfp : foldPackInt (decodeG (C.stG x)) (decodeG (C.stG y)) (decodeG (C.stG z)) v =
          (p0 : ℤ) + (q0 : ℤ) + decodeG (C.gOutVec pi) v := by
        dsimp only [PackedCert.stG]
        rw [foldPackInt_eq_comb]
        have hmp : midPackInt (decodeG (C.gVec gx)) (decodeG (C.gVec gy)) =
            fun idx => (p0 : ℤ) + decodeP (C.pVec pid) idx := funext hPeq
        rw [hmp, combPackInt_add_const, hPF2eq v]
        ring
      rw [hfc, hfp]
      rw [hV.hb] at hno_uf htm_le hcon_le
      have h1Z : ((C.a : ℤ) * (negM0 : ℤ) + ((C.a + 1 : ℕ) : ℤ) * (p0 : ℤ)) ≤
          4 + (C.stD x : ℤ) + (C.stD y : ℤ) := by exact_mod_cast hno_uf
      have h2Z : (4 + (C.stD x : ℤ) + (C.stD y : ℤ)) -
          (C.a : ℤ) * (negM0 : ℤ) - ((C.a + 1 : ℕ) : ℤ) * (p0 : ℤ) ≤
          (C.topMidEnc mpi s2.val sP.val : ℤ) := by omega
      have h3Z : (C.stD z : ℤ) + 1 ≤ (C.topZEnc fgi s2.val : ℤ) := by exact_mod_cast htz_le
      have h4Z : (C.topMidEnc mpi s2.val sP.val : ℤ) + (C.topZEnc fgi s2.val : ℤ) ≤
          (C.maxDVal sP.val ci pi : ℤ) + (5 + (C.a : ℤ) * (negC0 : ℤ) +
          ((C.a + 1 : ℕ) : ℤ) * (q0 : ℤ)) := by exact_mod_cast hcon_le
      linarith
  · -- `join_closed`
    intro s α hα g₁ hg₁ g₂ hg₂
    have hαeq : α = Equiv.refl _ := Set.mem_singleton_iff.mp hα
    subst hαeq
    rcases hg₁ with ⟨x, hx, hxs, rfl⟩
    rcases hg₂ with ⟨y, hy, hys, rfl⟩
    dsimp only [decodeCertState]
    rw [tuzaAutomaton_liftJoin_tableOfDFG]
    have hj_row := allLt_elim (allLt_elim (hV.hJoins x hx) y hy) s.val s.isLt
    have hr_row := allLt_elim (hV.hJoinRanges x hx) y hy
    dsimp only [checkJoinRangeRow, checkJoinRangeRowAux] at hr_row
    dsimp only at hj_row hr_row
    set nfx := C.stNF x; set nfy := C.stNF y
    set gx := C.stG x; set gy := C.stG y
    have hdx_def : (C.stateTable >>> (x * 24) % 16777216) % 16 = C.stD x := rfl
    have hdy_def : (C.stateTable >>> (y * 24) % 16777216) % 16 = C.stD y := rfl
    have hsx_def : (C.stateTable >>> (x * 24) % 16777216) >>> 16 % 256 = C.stSorts x := rfl
    have hsy_def : (C.stateTable >>> (y * 24) % 16777216) >>> 16 % 256 = C.stSorts y := rfl
    have hnfx_def : C.fTable >>> (((C.stateTable >>> (x * 24) % 16777216) >>> 4 % 64) * 16) % 65536 = nfx := rfl
    have hnfy_def : C.fTable >>> (((C.stateTable >>> (y * 24) % 16777216) >>> 4 % 64) * 16) % 65536 = nfy := rfl
    have hgx_def : C.gTable >>> (((C.stateTable >>> (x * 24) % 16777216) >>> 10 % 64) * 16) % 65536 = gx := rfl
    have hgy_def : C.gTable >>> (((C.stateTable >>> (y * 24) % 16777216) >>> 10 % 64) * 16) % 65536 = gy := rfl
    have hcommon : allLt C.S (fun s' =>
        !(Nat.beq ((C.stSorts x >>> s') % 2) 1 && Nat.beq ((C.stSorts y >>> s') % 2) 1)) = false := by
      cases h : allLt C.S (fun s' =>
          !(Nat.beq ((C.stSorts x >>> s') % 2) 1 && Nat.beq ((C.stSorts y >>> s') % 2) 1)) with
      | false => rfl
      | true =>
        have hbad := allLt_elim h s.val s.isLt
        simp [PackedCert.stInSort] at hxs hys
        simp [hxs, hys] at hbad
    simp only [hdx_def, hdy_def, hsx_def, hsy_def, hnfx_def, hnfy_def, hgx_def, hgy_def,
      hcommon, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hr_row
    rcases hr_row with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hno_uf, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩, hp7⟩,
      hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩, hd7⟩,
      hj0⟩, hj1⟩, hj2⟩, hj3⟩, hj4⟩, hj5⟩, hj6⟩, hj7⟩
    -- Unpack DP values `p0..p7` and `j0..j7`
    let r0 := 8 - get2 nfx 0 - get2 nfy 0; let r1 := 8 - get2 nfx 1 - get2 nfy 1
    let r2 := 8 - get2 nfx 2 - get2 nfy 2; let r3 := 8 - get2 nfx 3 - get2 nfy 3
    let r4 := 8 - get2 nfx 4 - get2 nfy 4; let r5 := 8 - get2 nfx 5 - get2 nfy 5
    let r6 := 8 - get2 nfx 6 - get2 nfy 6; let r7 := 8 - get2 nfx 7 - get2 nfy 7
    let p7 := r7
    let p6 := minNat r6 (p7 + 1); let p5 := minNat r5 (p7 + 1); let p3 := minNat r3 (p7 + 1)
    let p4 := minNat r4 (minNat p5 p6 + 1); let p2 := minNat r2 (minNat p3 p6 + 1)
    let p1 := minNat r1 (minNat p3 p5 + 1); let p0 := minNat r0 (minNat p1 (minNat p2 p4) + 1)
    let j0 := get2 gx 0 + get2 gy 0
    let j1 := maxNat (get2 gx 0 + get2 gy 1) (get2 gx 1 + get2 gy 0)
    let j2 := maxNat (get2 gx 0 + get2 gy 2) (get2 gx 2 + get2 gy 0)
    let j3 := maxNat (maxNat (get2 gx 0 + get2 gy 3) (get2 gx 1 + get2 gy 2))
                     (maxNat (get2 gx 2 + get2 gy 1) (get2 gx 3 + get2 gy 0))
    let j4 := maxNat (get2 gx 0 + get2 gy 4) (get2 gx 4 + get2 gy 0)
    let j5 := maxNat (maxNat (get2 gx 0 + get2 gy 5) (get2 gx 1 + get2 gy 4))
                     (maxNat (get2 gx 4 + get2 gy 1) (get2 gx 5 + get2 gy 0))
    let j6 := maxNat (maxNat (get2 gx 0 + get2 gy 6) (get2 gx 2 + get2 gy 4))
                     (maxNat (get2 gx 4 + get2 gy 2) (get2 gx 6 + get2 gy 0))
    let j7 := maxNat
      (maxNat (maxNat (get2 gx 0 + get2 gy 7) (get2 gx 1 + get2 gy 6))
              (maxNat (get2 gx 2 + get2 gy 5) (get2 gx 3 + get2 gy 4)))
      (maxNat (maxNat (get2 gx 4 + get2 gy 3) (get2 gx 5 + get2 gy 2))
              (maxNat (get2 gx 6 + get2 gy 1) (get2 gx 7 + get2 gy 0)))
    let nfOut := (p0 - p1) * 4 + (p0 - p2) * 16 + (p0 - p3) * 64 +
      (p0 - p4) * 256 + (p0 - p5) * 1024 + (p0 - p6) * 4096 + (p0 - p7) * 16384
    let gOut := j0 + j1 * 4 + j2 * 16 + j3 * 64 + j4 * 256 + j5 * 1024 + j6 * 4096 + j7 * 16384
    have hnf_get : ∀ u : Fin 8, get2 nfOut u.val = match u.val with
        | 0 => 0 | 1 => p0 - p1 | 2 => p0 - p2 | 3 => p0 - p3
        | 4 => p0 - p4 | 5 => p0 - p5 | 6 => p0 - p6 | _ => p0 - p7 := by
      intro u
      have := get2_pack8 0 (p0 - p1) (p0 - p2) (p0 - p3) (p0 - p4) (p0 - p5) (p0 - p6) (p0 - p7)
        (by decide) (Nat.lt_succ_of_le hd1) (Nat.lt_succ_of_le hd2) (Nat.lt_succ_of_le hd3)
        (Nat.lt_succ_of_le hd4) (Nat.lt_succ_of_le hd5) (Nat.lt_succ_of_le hd6) (Nat.lt_succ_of_le hd7) u
      simpa [nfOut] using this
    have hg_get : ∀ v : Fin 8, get2 gOut v.val = match v.val with
        | 0 => j0 | 1 => j1 | 2 => j2 | 3 => j3 | 4 => j4 | 5 => j5 | 6 => j6 | _ => j7 := by
      intro v
      exact get2_pack8 j0 j1 j2 j3 j4 j5 j6 j7
        (Nat.lt_succ_of_le hj0) (Nat.lt_succ_of_le hj1) (Nat.lt_succ_of_le hj2) (Nat.lt_succ_of_le hj3)
        (Nat.lt_succ_of_le hj4) (Nat.lt_succ_of_le hj5) (Nat.lt_succ_of_le hj6) (Nat.lt_succ_of_le hj7) v
    have hcov_eq : ∀ u : Fin 8,
        joinCoverInt (decodeNF nfx) (decodeNF nfy) u =
          ((p0 : ℤ) - 8) + decodeNF nfOut u := by
      have hx3 := get2_le_three nfx; have hy3 := get2_le_three nfy
      have hrz : ∀ k : Fin 8, ((8 - get2 nfx k.val - get2 nfy k.val : ℕ) : ℤ) =
          decodeNF nfx k + decodeNF nfy k + 8 := fun k => by
        dsimp only [decodeNF]; have := hx3 k.val; have := hy3 k.val; omega
      obtain ⟨e7, e6, e5, e3, e4, e2, e1, e0⟩ :=
        payInt_dp_steps (fun z => decodeNF nfx z + decodeNF nfy z) r0 r1 r2 r3 r4 r5 r6 r7
          (hrz 0) (hrz 1) (hrz 2) (hrz 3) (hrz 4) (hrz 5) (hrz 6) (hrz 7)
      have e0' : (p0 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 0 + 8 := e0
      have e1' : (p1 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 1 + 8 := e1
      have e2' : (p2 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 2 + 8 := e2
      have e3' : (p3 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 3 + 8 := e3
      have e4' : (p4 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 4 + 8 := e4
      have e5' : (p5 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 5 + 8 := e5
      have e6' : (p6 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 6 + 8 := e6
      have e7' : (p7 : ℤ) = payInt (fun z => decodeNF nfx z + decodeNF nfy z) 7 + 8 := e7
      have hp1' : p1 ≤ p0 := hp1; have hp2' : p2 ≤ p0 := hp2; have hp3' : p3 ≤ p0 := hp3
      have hp4' : p4 ≤ p0 := hp4; have hp5' : p5 ≤ p0 := hp5; have hp6' : p6 ≤ p0 := hp6
      have hp7' : p7 ≤ p0 := hp7
      intro u
      rw [decodeNF, hnf_get u]
      fin_cases u
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 0 = ((p0 : ℤ) - 8) + -((0 : ℕ) : ℤ)
        rw [Nat.cast_zero]; linarith [e0']
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 1 = ((p0 : ℤ) - 8) + -((p0 - p1 : ℕ) : ℤ)
        have hsub : ((p0 - p1 : ℕ) : ℤ) = (p0 : ℤ) - (p1 : ℤ) := Nat.cast_sub hp1'
        linarith [e1', hsub]
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 2 = ((p0 : ℤ) - 8) + -((p0 - p2 : ℕ) : ℤ)
        have hsub : ((p0 - p2 : ℕ) : ℤ) = (p0 : ℤ) - (p2 : ℤ) := Nat.cast_sub hp2'
        linarith [e2', hsub]
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 3 = ((p0 : ℤ) - 8) + -((p0 - p3 : ℕ) : ℤ)
        have hsub : ((p0 - p3 : ℕ) : ℤ) = (p0 : ℤ) - (p3 : ℤ) := Nat.cast_sub hp3'
        linarith [e3', hsub]
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 4 = ((p0 : ℤ) - 8) + -((p0 - p4 : ℕ) : ℤ)
        have hsub : ((p0 - p4 : ℕ) : ℤ) = (p0 : ℤ) - (p4 : ℤ) := Nat.cast_sub hp4'
        linarith [e4', hsub]
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 5 = ((p0 : ℤ) - 8) + -((p0 - p5 : ℕ) : ℤ)
        have hsub : ((p0 - p5 : ℕ) : ℤ) = (p0 : ℤ) - (p5 : ℤ) := Nat.cast_sub hp5'
        linarith [e5', hsub]
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 6 = ((p0 : ℤ) - 8) + -((p0 - p6 : ℕ) : ℤ)
        have hsub : ((p0 - p6 : ℕ) : ℤ) = (p0 : ℤ) - (p6 : ℤ) := Nat.cast_sub hp6'
        linarith [e6', hsub]
      · change payInt (fun z => decodeNF nfx z + decodeNF nfy z) 7 = ((p0 : ℤ) - 8) + -((p0 - p7 : ℕ) : ℤ)
        have hsub : ((p0 - p7 : ℕ) : ℤ) = (p0 : ℤ) - (p7 : ℤ) := Nat.cast_sub hp7'
        linarith [e7', hsub]
    have hpk_eq : ∀ v : Fin 8,
        joinPackInt (decodeG gx) (decodeG gy) v = decodeG gOut v := by
      intro v
      rw [decodeG, hg_get v, joinPackDP_eq gx gy v]
      fin_cases v <;> rfl
    -- Extract witness `w = C.joinWit s.val x y` from `hj_row`!
    have hjw_sl : (((((C.joinWitTable >>> (x * C.numStates * (C.S * 6))) % C.jwRowMod) >>>
        (y * (C.S * 6))) % 16777216) >>> (s.val * 6)) % 64 = C.joinWit s.val x y := by
      have h1 := shift_mod_shift_mod
        ((C.joinWitTable >>> (x * C.numStates * (C.S * 6))) % C.jwRowMod)
        (y * (C.S * 6)) (s.val * 6) 24 6 (by have := hV.hS_le; have := s.isLt; omega)
      rw [show (16777216 : ℕ) = 2 ^ 24 by decide, show (64 : ℕ) = 2 ^ 6 by decide]
      rw [h1, hV.hJwMod]
      have h2 := shift_mod_shift_mod C.joinWitTable (x * C.numStates * (C.S * 6))
        (y * (C.S * 6) + s.val * 6) (C.numStates * C.S * 6) 6
        (mul_prod_add_le y C.numStates s.val C.S 6 hy s.isLt)
      rw [h2]
      have h3 : (C.joinWitTable >>> (x * C.numStates * (C.S * 6) + (y * (C.S * 6) + s.val * 6))) % 2 ^ 6 =
          ((C.joinWitTable >>> ((x * C.numStates + y) * (C.S * 6))) >>> (s.val * 6)) % 64 := by
        rw [nat_shiftRight_add]
        congr 1; congr 1; ring
      exact h3
    set w := C.joinWit s.val x y
    have hsx_b : Nat.beq ((C.stSorts x >>> s.val) % 2) 1 = true := hxs
    have hsy_b : Nat.beq ((C.stSorts y >>> s.val) % 2) 1 = true := hys
    have hj_simp : w < C.numStates ∧ C.stInSort w s.val = true ∧
        belowNat C.a (C.a + 1) (16 + C.stD x + C.stD y + C.a * p0 - C.a * 8) nfOut gOut
          (16 + C.stD w) (C.stNF w) (C.stG w) = true := by
      have hstW := stRaw_sort_bit C w s.val (by have := hV.hS_le; have := s.isLt; omega)
      dsimp only [PackedCert.stRaw] at hstW
      simp only [hsy_def, hsx_b, hsy_b, Bool.and_self, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq,
        hjw_sl, hV.hb] at hj_row
      refine ⟨hj_row.1.1, ?_, ?_⟩
      · rw [PackedCert.stInSort, ← hstW]; exact hj_row.1.2
      · simpa [w, nfOut, gOut, p0, p1, p2, p3, p4, p5, p6, p7, r0, r1, r2, r3, r4, r5, r6, r7,
          j0, j1, j2, j3, j4, j5, j6, j7, nfx, nfy, gx, gy, get2,
          PackedCert.stD, PackedCert.stNF, PackedCert.stG, PackedCert.stFId, PackedCert.stGId,
          PackedCert.stRaw, PackedCert.fVec, PackedCert.gVec] using hj_row.2
    refine ⟨decodeCertState C w, ⟨w, hj_simp.1, hj_simp.2.1, rfl⟩, ?_⟩
    have hno_uf' : C.a * 8 ≤ 16 + C.stD x + C.stD y + C.a * p0 := hno_uf
    have hd_out : ((16 + C.stD x + C.stD y + C.a * p0 - C.a * 8 : ℕ) : ℤ) =
        ((C.stD x : ℤ) + (C.stD y : ℤ) + (C.a : ℤ) * ((p0 : ℤ) - 8)) + 16 := by
      have h1 : ((16 + C.stD x + C.stD y + C.a * p0 - C.a * 8 : ℕ) : ℤ) =
          (16 + C.stD x + C.stD y + C.a * p0 : ℕ) - (C.a * 8 : ℕ) := Nat.cast_sub hno_uf'
      rw [h1]; push_cast; ring
    have hdom := belowNat_sound hd_out (by push_cast; ring) hj_simp.2.2
    refine tableLe_trans ?_ hdom
    intro ⟨u, v⟩
    dsimp only [tableOfDFG]
    rw [hcov_eq u, hpk_eq v]
    exact WithTop.coe_le_coe.mpr (le_of_eq (by ring))

/-- Soundness bundle for the 60-state 4-sort oriented `a = 3` certificate (`3τ ≤ 4ν`). -/
theorem orientCert_valid : ValidPackedCert orientCert where
  hb := rfl
  hS_pos := by decide
  hS_le := by decide
  hN_le := by decide
  hF_le := by decide
  hG_le := by decide
  hM_le := by decide
  hP_le := by decide
  hFO_le := by decide
  hGO_le := by decide
  hMP_le := by decide
  hFG_le := by decide
  hJwMod := by decide +kernel
  hMMMod := by decide +kernel
  hPMMod := by decide +kernel
  hCFMod := by decide +kernel
  hPFMod := by decide +kernel
  hXYMod := by decide +kernel
  hTMMod := by decide +kernel
  hBasics := orient_basics_ok
  hMLe4 := orient_mLe4_ok
  hJoinRanges := orient_joinRanges_ok
  hTopZ := orient_topZ_ok
  hJoins := orient_joins_ok
  hM := orient_M_ok
  hP := orient_P_ok
  hCF2 := orient_cf2_ok
  hPF2 := orient_pf2_ok
  hMaxD := orient_maxD_ok
  hTopMid := orient_topMid_ok
  hContract := orient_contract_ok

/-- Soundness bundle for the 40-state 2-sort link-`C₃`-free `a = 2` certificate (`2τ ≤ 3ν`). -/
theorem link2Cert_valid : ValidPackedCert link2Cert where
  hb := rfl
  hS_pos := by decide
  hS_le := by decide
  hN_le := by decide
  hF_le := by decide
  hG_le := by decide
  hM_le := by decide
  hP_le := by decide
  hFO_le := by decide
  hGO_le := by decide
  hMP_le := by decide
  hFG_le := by decide
  hJwMod := by decide +kernel
  hMMMod := by decide +kernel
  hPMMod := by decide +kernel
  hCFMod := by decide +kernel
  hPFMod := by decide +kernel
  hXYMod := by decide +kernel
  hTMMod := by decide +kernel
  hBasics := link2_basics_ok
  hMLe4 := link2_mLe4_ok
  hJoinRanges := link2_joinRanges_ok
  hTopZ := link2_topZ_ok
  hJoins := link2_joins_ok
  hM := link2_M_ok
  hP := link2_P_ok
  hCF2 := link2_cf2_ok
  hPF2 := link2_pf2_ok
  hMaxD := link2_maxD_ok
  hTopMid := link2_topMid_ok
  hContract := link2_contract_ok

/-- Unified `TropTree` root soundness for any `ValidPackedCert C` via `ProfileAutomaton`. -/
theorem validPackedCert_tropTree_sound {C : PackedCert} (hV : ValidPackedCert C)
    {s : Fin C.S} (t : TropTree (tuzaAutomaton C.a C.S (certRel C) hV.hS_pos) s) :
    (tuzaAutomaton C.a C.S (certRel C) hV.hS_pos).evalRoot s
      ((tuzaAutomaton C.a C.S (certRel C) hV.hS_pos).evalTree t) ≤ ((0 : ℤ) : WithTop ℤ) :=
  (tuzaAutomaton C.a C.S (certRel C) hV.hS_pos).tropical_oneFacet_root_soundness
    (validPackedCert_isClosedTropicalFamily hV)
    (fun s' _ hg => validPackedCert_evalRoot_le_zero hV s' hg) t

end PackedCertSoundness


/-! ## Section 3: Unordered Triangle Families, Boundary Semantics & Join/Fold Recurrences -/

section BoundarySemantics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `Sym2 V` edge set of a vertex subset `T : Finset V`. -/
def triEdges (T : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ e = s(u, v)

lemma mem_triEdges {T : Finset V} {e : Sym2 V} :
    e ∈ triEdges T ↔ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ e = s(u, v) := by
  simp [triEdges]

lemma triEdges_eq_triple {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    triEdges ({a, b, c} : Finset V) = {s(a, b), s(b, c), s(a, c)} := by
  ext e
  simp only [mem_triEdges, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Sym2.eq_swap)
    · exact absurd rfl huv
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact absurd rfl huv
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, Or.inl rfl, b, Or.inr (Or.inl rfl), hab, rfl⟩
    · exact ⟨b, Or.inr (Or.inl rfl), c, Or.inr (Or.inr rfl), hbc, rfl⟩
    · exact ⟨a, Or.inl rfl, c, Or.inr (Or.inr rfl), hac, rfl⟩

lemma triEdges_nonempty_of_card_three {T : Finset V} (hT : T.card = 3) : (triEdges T).Nonempty := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  exact ⟨s(a, b), mem_triEdges.mpr ⟨a, by simp, b, by simp, hab, rfl⟩⟩

omit [Fintype V] in
lemma sym2_mem_both_sets {S₁ S₂ : Finset V} {u v x y : V}
    (hu : u ∈ S₁) (hv : v ∈ S₁) (hx : x ∈ S₂) (hy : y ∈ S₂)
    (heq : (s(u, v) : Sym2 V) = s(x, y)) :
    u ∈ S₁ ∩ S₂ ∧ v ∈ S₁ ∩ S₂ := by
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Finset.mem_inter.mpr ⟨hu, hx⟩, Finset.mem_inter.mpr ⟨hv, hy⟩⟩
  · exact ⟨Finset.mem_inter.mpr ⟨hu, hy⟩, Finset.mem_inter.mpr ⟨hv, hx⟩⟩

/-- Two distinct 3-element sets share at most one `Sym2 V` edge. -/
lemma triEdges_inter_unique {T₁ T₂ : Finset V} (h1 : T₁.card = 3) (h2 : T₂.card = 3)
    (hne : T₁ ≠ T₂) {e₁ e₂ : Sym2 V}
    (h11 : e₁ ∈ triEdges T₁) (h12 : e₁ ∈ triEdges T₂)
    (h21 : e₂ ∈ triEdges T₁) (h22 : e₂ ∈ triEdges T₂) : e₁ = e₂ := by
  by_contra he
  obtain ⟨a, ha1, b, hb1, hab, rfl⟩ := mem_triEdges.mp h11
  obtain ⟨a', ha'2, b', hb'2, _, heq1⟩ := mem_triEdges.mp h12
  obtain ⟨haI, hbI⟩ := sym2_mem_both_sets ha1 hb1 ha'2 hb'2 heq1
  obtain ⟨c, hc1, d, hd1, hcd, rfl⟩ := mem_triEdges.mp h21
  obtain ⟨c', hc'2, d', hd'2, _, heq2⟩ := mem_triEdges.mp h22
  obtain ⟨hcI, hdI⟩ := sym2_mem_both_sets hc1 hd1 hc'2 hd'2 heq2
  have hsub1 : T₁ ∩ T₂ ⊆ T₁ := Finset.inter_subset_left
  have hsub2 : T₁ ∩ T₂ ⊆ T₂ := Finset.inter_subset_right
  have hex3 : ∃ z ∈ T₁ ∩ T₂, z ≠ a ∧ z ≠ b := by
    by_cases hca : c = a
    · by_cases hdb : d = b
      · exfalso; exact he (by rw [hca, hdb])
      · refine ⟨d, hdI, ?_, hdb⟩
        intro hda; exact hcd (hca.trans hda.symm)
    · by_cases hcb : c = b
      · by_cases hda : d = a
        · exfalso; exact he (by rw [hcb, hda, Sym2.eq_swap])
        · refine ⟨d, hdI, hda, ?_⟩
          intro hdb; exact hcd (hcb.trans hdb.symm)
      · exact ⟨c, hcI, hca, hcb⟩
  obtain ⟨z, hzI, hza, hzb⟩ := hex3
  have htriple : ({a, b, z} : Finset V) ⊆ T₁ ∩ T₂ := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard3 : 3 ≤ (T₁ ∩ T₂).card := by
    have := Finset.card_le_card htriple
    rw [Finset.card_insert_of_notMem (by simp [hab, hza.symm]),
      Finset.card_pair hzb.symm] at this
    exact this
  have hEq1 : T₁ ∩ T₂ = T₁ := Finset.eq_of_subset_of_card_le hsub1 (by omega)
  have hEq2 : T₁ ∩ T₂ = T₂ := Finset.eq_of_subset_of_card_le hsub2 (by omega)
  exact hne (hEq1.symm.trans hEq2)

/-- A family of `3`-element subsets of `V`. -/
def IsTriFamily (ℱ : Finset (Finset V)) : Prop :=
  ∀ T ∈ ℱ, T.card = 3

/-- An edge cover of a triangle family `ℱ`. -/
def IsTriCover (ℱ : Finset (Finset V)) (C : Finset (Sym2 V)) : Prop :=
  ∀ T ∈ ℱ, ∃ e ∈ C, e ∈ triEdges T

/-- An edge-disjoint packing of triangles in `ℱ`. -/
def IsTriPacking (ℱ : Finset (Finset V)) (P : Finset (Finset V)) : Prop :=
  P ⊆ ℱ ∧ ∀ T₁ ∈ P, ∀ T₂ ∈ P, T₁ ≠ T₂ → Disjoint (triEdges T₁) (triEdges T₂)

/-- Minimum edge-cover cardinality `τ(ℱ)`. -/
noncomputable def tauTri (ℱ : Finset (Finset V)) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℱ C ∧ C.card = k}

/-- Maximum edge-disjoint packing cardinality `ν(ℱ)`. -/
noncomputable def nuTri (ℱ : Finset (Finset V)) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℱ P ∧ P.card = k}

/-- The three ordered boundary edges of an ordered vertex triple `B : Fin 3 → V`:
edge 0 is `{B 0, B 1}`, edge 1 is `{B 1, B 2}`, edge 2 is `{B 0, B 2}`. -/
def boundEdge (B : Fin 3 → V) : Fin 3 → Sym2 V
  | ⟨0, _⟩ => s(B 0, B 1)
  | ⟨1, _⟩ => s(B 1, B 2)
  | ⟨2, _⟩ => s(B 0, B 2)

omit [Fintype V] [DecidableEq V] in
lemma boundEdge_injective {B : Fin 3 → V} (hB : Function.Injective B) :
    Function.Injective (boundEdge B) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only [boundEdge] at hij <;>
    try rfl
  all_goals
    rw [Sym2.eq_iff] at hij
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hB h1; have := hB h2; omega
    · have := hB h1; have := hB h2; omega

/-- Subset of boundary edges selected by 3-bit mask `X : Fin 8`. -/
def maskEdges (B : Fin 3 → V) (X : Fin 8) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ∃ i : Fin 3, bitM X i = true ∧ e = boundEdge B i

/-- All three boundary edges of `B`. -/
def boundSet (B : Fin 3 → V) : Finset (Sym2 V) := maskEdges B 7

lemma mem_maskEdges {B : Fin 3 → V} {X : Fin 8} {e : Sym2 V} :
    e ∈ maskEdges B X ↔ ∃ i : Fin 3, bitM X i = true ∧ e = boundEdge B i := by
  simp [maskEdges]

lemma mem_boundSet {B : Fin 3 → V} {e : Sym2 V} :
    e ∈ boundSet B ↔ ∃ i : Fin 3, e = boundEdge B i := by
  simp only [boundSet, mem_maskEdges]
  constructor
  · rintro ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i, by fin_cases i <;> decide, rfl⟩

lemma maskEdges_zero (B : Fin 3 → V) : maskEdges B 0 = ∅ := by
  ext e; simp only [mem_maskEdges, Finset.notMem_empty, iff_false]
  rintro ⟨i, hi, _⟩; fin_cases i <;> simp [bitM] at hi

lemma maskEdges_subset_boundSet (B : Fin 3 → V) (X : Fin 8) :
    maskEdges B X ⊆ boundSet B := by
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_maskEdges.mp he
  exact mem_boundSet.mpr ⟨i, rfl⟩

lemma maskEdges_mono {B : Fin 3 → V} {X Z : Fin 8} (hXZ : maskLe X Z) :
    maskEdges B X ⊆ maskEdges B Z := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := mem_maskEdges.mp he
  exact mem_maskEdges.mpr ⟨i, hXZ i hi, rfl⟩

lemma maskEdges_sdiff_card {B : Fin 3 → V} (hB : Function.Injective B) {X Z : Fin 8} :
    (maskEdges B Z \ maskEdges B X).card = maskDiffPop Z X := by
  have hinj := boundEdge_injective hB
  let S : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 => bitM Z i = true ∧ bitM X i = false
  have heq : maskEdges B Z \ maskEdges B X = S.image (boundEdge B) := by
    ext e
    simp only [Finset.mem_sdiff, mem_maskEdges, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    constructor
    · rintro ⟨⟨i, hiZ, rfl⟩, hnotX⟩
      refine ⟨i, ⟨hiZ, ?_⟩, rfl⟩
      cases h : bitM X i with
      | false => rfl
      | true => exact False.elim (hnotX ⟨i, h, rfl⟩)
    · rintro ⟨i, ⟨hiZ, hiX⟩, rfl⟩
      refine ⟨⟨i, hiZ, rfl⟩, ?_⟩
      rintro ⟨j, hjX, hij⟩
      have hji : i = j := hinj hij
      subst hji; rw [hiX] at hjX; exact Bool.noConfusion hjX
  rw [heq, Finset.card_image_of_injective _ hinj]
  have hS : S.card = (if bitM Z 0 && !bitM X 0 then 1 else 0) +
      (if bitM Z 1 && !bitM X 1 then 1 else 0) +
      (if bitM Z 2 && !bitM X 2 then 1 else 0) := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
    have h1 : ∀ i : Fin 3, (if bitM Z i = true ∧ bitM X i = false then 1 else 0) =
        (if bitM Z i && !bitM X i then 1 else 0) := by
      intro i; cases bitM Z i <;> cases bitM X i <;> decide
    simp only [h1, add_assoc]
  exact hS

lemma maskEdges_card {B : Fin 3 → V} (hB : Function.Injective B) (W : Fin 8) :
    (maskEdges B W).card = maskPop W := by
  have h := maskEdges_sdiff_card hB (X := 0) (Z := W)
  rw [maskEdges_zero, Finset.sdiff_empty] at h
  rw [h]
  fin_cases W <;> decide

/-- Extract the mask of boundary edges of `B` appearing in `E : Finset (Sym2 V)`. -/
noncomputable def maskOfSet (B : Fin 3 → V) (E : Finset (Sym2 V)) : Fin 8 :=
  mkMask (decide (boundEdge B 0 ∈ E)) (decide (boundEdge B 1 ∈ E)) (decide (boundEdge B 2 ∈ E))

omit [Fintype V] in
lemma bitM_maskOfSet (B : Fin 3 → V) (E : Finset (Sym2 V)) (i : Fin 3) :
    bitM (maskOfSet B E) i = true ↔ boundEdge B i ∈ E := by
  rw [maskOfSet, bitM_mkMask]
  fin_cases i <;> simp

lemma maskEdges_maskOfSet (B : Fin 3 → V) (E : Finset (Sym2 V)) :
    maskEdges B (maskOfSet B E) = E ∩ boundSet B := by
  ext e
  simp only [mem_maskEdges, Finset.mem_inter, mem_boundSet, bitM_maskOfSet]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i, rfl⟩
  · rintro ⟨heE, i, rfl⟩; exact ⟨i, heE, rfl⟩

/-- Exact boundary cover cost `c(X) = min { |C \ X| : C covers ℱ }`. -/
noncomputable def coverCost (ℱ : Finset (Finset V)) (B : Fin 3 → V) (X : Fin 8) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℱ C ∧ (C \ maskEdges B X).card = k}

/-- Exact boundary packing cost `p(Y) = max { |P| : P packing of ℱ using boundary edges only in Y }`. -/
noncomputable def packCost (ℱ : Finset (Finset V)) (B : Fin 3 → V) (Y : Fin 8) : ℕ :=
  sSup {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℱ P ∧
    (∀ T ∈ P, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y) ∧ P.card = k}

lemma coverCost_nonempty {ℱ : Finset (Finset V)} (hℱ : IsTriFamily ℱ) (B : Fin 3 → V) (X : Fin 8) :
    {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℱ C ∧ (C \ maskEdges B X).card = k}.Nonempty := by
  refine ⟨(Finset.univ \ maskEdges B X).card, Finset.univ, fun T hT => ?_, rfl⟩
  obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three (hℱ T hT)
  exact ⟨e, Finset.mem_univ e, he⟩

lemma exists_min_coverCost {ℱ : Finset (Finset V)} (hℱ : IsTriFamily ℱ) (B : Fin 3 → V) (X : Fin 8) :
    ∃ C : Finset (Sym2 V), IsTriCover ℱ C ∧ (C \ maskEdges B X).card = coverCost ℱ B X :=
  Nat.sInf_mem (coverCost_nonempty hℱ B X)

lemma coverCost_le {ℱ : Finset (Finset V)} {B : Fin 3 → V} {X : Fin 8} {C : Finset (Sym2 V)}
    (hC : IsTriCover ℱ C) : coverCost ℱ B X ≤ (C \ maskEdges B X).card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

lemma packCost_nonempty (ℱ : Finset (Finset V)) (B : Fin 3 → V) (Y : Fin 8) :
    {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℱ P ∧
      (∀ T ∈ P, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y) ∧ P.card = k}.Nonempty :=
  ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩,
    fun _ h => absurd h (Finset.notMem_empty _), Finset.card_empty⟩

lemma packCost_bddAbove (ℱ : Finset (Finset V)) (B : Fin 3 → V) (Y : Fin 8) :
    BddAbove {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℱ P ∧
      (∀ T ∈ P, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y) ∧ P.card = k} := by
  refine ⟨ℱ.card, ?_⟩
  rintro k ⟨P, ⟨hPsub, _⟩, _, rfl⟩
  exact Finset.card_le_card hPsub

lemma exists_max_packCost (ℱ : Finset (Finset V)) (B : Fin 3 → V) (Y : Fin 8) :
    ∃ P : Finset (Finset V), IsTriPacking ℱ P ∧
      (∀ T ∈ P, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y) ∧
      P.card = packCost ℱ B Y :=
  Nat.sSup_mem (packCost_nonempty ℱ B Y) (packCost_bddAbove ℱ B Y)

lemma le_packCost {ℱ : Finset (Finset V)} {B : Fin 3 → V} {Y : Fin 8} {P : Finset (Finset V)}
    (hP : IsTriPacking ℱ P)
    (hB : ∀ T ∈ P, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y) :
    P.card ≤ packCost ℱ B Y :=
  le_csSup (packCost_bddAbove ℱ B Y) ⟨P, hP, hB, rfl⟩

lemma coverCost_zero (ℱ : Finset (Finset V)) (B : Fin 3 → V) :
    coverCost ℱ B 0 = tauTri ℱ := by
  simp [coverCost, tauTri, maskEdges_zero]

lemma packCost_seven (ℱ : Finset (Finset V)) (B : Fin 3 → V) :
    packCost ℱ B 7 = nuTri ℱ := by
  simp [packCost, nuTri, boundSet]

lemma coverCost_empty (B : Fin 3 → V) (X : Fin 8) : coverCost (∅ : Finset (Finset V)) B X = 0 := by
  apply Nat.eq_zero_of_le_zero
  have h := coverCost_le (ℱ := ∅) (B := B) (X := X) (C := ∅)
    (fun _ h => absurd h (Finset.notMem_empty _))
  simpa using h

lemma packCost_empty (B : Fin 3 → V) (Y : Fin 8) : packCost (∅ : Finset (Finset V)) B Y = 0 := by
  obtain ⟨P, ⟨hsub, _⟩, _, hcard⟩ := exists_max_packCost (∅ : Finset (Finset V)) B Y
  have hP0 : P = ∅ := Finset.subset_empty.mp hsub
  rw [← hcard, hP0, Finset.card_empty]

lemma coverCost_singleton {B : Fin 3 → V} (hB : Function.Injective B) (X : Fin 8) :
    (coverCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B X : ℤ) =
      if X = 0 then 1 else 0 := by
  have h01 : B 0 ≠ B 1 := fun h => by have := hB h; omega
  have h12 : B 1 ≠ B 2 := fun h => by have := hB h; omega
  have h02 : B 0 ≠ B 2 := fun h => by have := hB h; omega
  have htri : triEdges ({B 0, B 1, B 2} : Finset V) = boundSet B := by
    rw [triEdges_eq_triple h01 h12 h02]
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton, mem_boundSet]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [boundEdge]
  have hfam : IsTriFamily ({{B 0, B 1, B 2}} : Finset (Finset V)) := by
    intro T hT; rw [Finset.mem_singleton.mp hT]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
  by_cases hX : X = 0
  · subst hX
    simp only [↓reduceIte]
    have hle : coverCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B 0 ≤ 1 := by
      have hc := coverCost_le (ℱ := {{B 0, B 1, B 2}}) (B := B) (X := 0) (C := {boundEdge B 0})
        (fun T hT => by
          rw [Finset.mem_singleton.mp hT, htri]
          exact ⟨boundEdge B 0, Finset.mem_singleton_self _, mem_boundSet.mpr ⟨0, rfl⟩⟩)
      simpa [maskEdges_zero] using hc
    have hge : 1 ≤ coverCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B 0 := by
      obtain ⟨C, hC, hcard⟩ := exists_min_coverCost hfam B 0
      obtain ⟨e, heC, _⟩ := hC {B 0, B 1, B 2} (Finset.mem_singleton_self _)
      rw [maskEdges_zero, Finset.sdiff_empty] at hcard
      rw [← hcard]
      exact Finset.card_pos.mpr ⟨e, heC⟩
    omega
  · simp only [hX, ↓reduceIte]
    have hex : ∃ i : Fin 3, bitM X i = true := by
      fin_cases X
      · exact absurd rfl hX
      all_goals decide
    obtain ⟨i, hi⟩ := hex
    have hle : coverCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B X ≤ 0 := by
      have hc := coverCost_le (ℱ := {{B 0, B 1, B 2}}) (B := B) (X := X) (C := {boundEdge B i})
        (fun T hT => by
          rw [Finset.mem_singleton.mp hT, htri]
          exact ⟨boundEdge B i, Finset.mem_singleton_self _, mem_boundSet.mpr ⟨i, rfl⟩⟩)
      have hsdiff : ({boundEdge B i} \ maskEdges B X : Finset (Sym2 V)) = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
        exact mem_maskEdges.mpr ⟨i, hi, rfl⟩
      rw [hsdiff, Finset.card_empty] at hc
      exact hc
    omega

lemma packCost_singleton {B : Fin 3 → V} (hB : Function.Injective B) (Y : Fin 8) :
    (packCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B Y : ℤ) =
      if Y = 7 then 1 else 0 := by
  have h01 : B 0 ≠ B 1 := fun h => by have := hB h; omega
  have h12 : B 1 ≠ B 2 := fun h => by have := hB h; omega
  have h02 : B 0 ≠ B 2 := fun h => by have := hB h; omega
  have htri : triEdges ({B 0, B 1, B 2} : Finset V) = boundSet B := by
    rw [triEdges_eq_triple h01 h12 h02]
    ext e; simp only [Finset.mem_insert, Finset.mem_singleton, mem_boundSet]
    constructor
    · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [boundEdge]
  by_cases hY : Y = 7
  · subst hY
    simp only [↓reduceIte]
    have hge : 1 ≤ packCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B 7 := by
      have hp := le_packCost (ℱ := {{B 0, B 1, B 2}}) (B := B) (Y := 7) (P := {{B 0, B 1, B 2}})
        ⟨Finset.Subset.refl _, fun T₁ h1 T₂ h2 hne => by
          rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne
          exact absurd rfl hne⟩
        (fun _ _ _ _ he => he)
      simpa using hp
    have hle : packCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B 7 ≤ 1 := by
      obtain ⟨P, ⟨hsub, _⟩, _, hcard⟩ := exists_max_packCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B 7
      rw [← hcard]
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · simp only [hY, ↓reduceIte]
    have hmiss : ∃ i : Fin 3, bitM Y i = false := by
      fin_cases Y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact absurd rfl hY
    obtain ⟨i, hi⟩ := hmiss
    obtain ⟨P, ⟨hsub, _⟩, hallow, hcard⟩ := exists_max_packCost ({{B 0, B 1, B 2}} : Finset (Finset V)) B Y
    have hP0 : P = ∅ := by
      by_contra hne
      obtain ⟨T, hTP⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hTeq : T = {B 0, B 1, B 2} := Finset.mem_singleton.mp (hsub hTP)
      subst hTeq
      have hmem : boundEdge B i ∈ maskEdges B Y :=
        hallow _ hTP (boundEdge B i) (htri ▸ mem_boundSet.mpr ⟨i, rfl⟩) (mem_boundSet.mpr ⟨i, rfl⟩)
      obtain ⟨j, hj, hij⟩ := mem_maskEdges.mp hmem
      have hEq : i = j := boundEdge_injective hB hij
      subst hEq; rw [hi] at hj; exact Bool.noConfusion hj
    rw [← hcard, hP0, Finset.card_empty]; rfl

/-- Union of all edges used by triangles in `ℱ`. -/
def famEdges (ℱ : Finset (Finset V)) : Finset (Sym2 V) :=
  ℱ.biUnion triEdges

lemma triEdges_subset_famEdges {ℱ : Finset (Finset V)} {T : Finset V} (hT : T ∈ ℱ) :
    triEdges T ⊆ famEdges ℱ :=
  Finset.subset_biUnion_of_mem triEdges hT

/-- If `ℱ₁, ℱ₂` live on vertex sets `verts₁ ∪ B` and `verts₂ ∪ B` with `Disjoint verts₁ verts₂`,
every shared edge between `ℱ₁` and `ℱ₂` lies in `boundSet B`. -/
lemma famEdges_inter_subset_boundSet {B : Fin 3 → V} {verts₁ verts₂ : Finset V}
    {ℱ₁ ℱ₂ : Finset (Finset V)}
    (hdisjV : Disjoint verts₁ verts₂)
    (hsub₁ : ∀ T ∈ ℱ₁, T ⊆ verts₁ ∪ {B 0, B 1, B 2})
    (hsub₂ : ∀ T ∈ ℱ₂, T ⊆ verts₂ ∪ {B 0, B 1, B 2})
    {e : Sym2 V} (he₁ : e ∈ famEdges ℱ₁) (he₂ : e ∈ famEdges ℱ₂) :
    e ∈ boundSet B := by
  obtain ⟨T₁, hT₁, heT₁⟩ := Finset.mem_biUnion.mp he₁
  obtain ⟨T₂, hT₂, heT₂⟩ := Finset.mem_biUnion.mp he₂
  obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges.mp heT₁
  obtain ⟨x, hx, y, hy, _, heq⟩ := mem_triEdges.mp heT₂
  obtain ⟨huI, hvI⟩ := sym2_mem_both_sets (hsub₁ T₁ hT₁ hu) (hsub₁ T₁ hT₁ hv)
    (hsub₂ T₂ hT₂ hx) (hsub₂ T₂ hT₂ hy) heq
  have hmemB : ∀ z, z ∈ (verts₁ ∪ {B 0, B 1, B 2}) ∩ (verts₂ ∪ {B 0, B 1, B 2}) →
      z = B 0 ∨ z = B 1 ∨ z = B 2 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_union.mp hz1 with h1 | h1
    · rcases Finset.mem_union.mp hz2 with h2 | h2
      · exact False.elim (Finset.disjoint_left.mp hdisjV h1 h2)
      · simpa using h2
    · simpa using h1
  rcases hmemB u huI with rfl | rfl | rfl <;> rcases hmemB v hvI with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact mem_boundSet.mpr ⟨0, rfl⟩
  · exact mem_boundSet.mpr ⟨2, rfl⟩
  · exact mem_boundSet.mpr ⟨0, Sym2.eq_swap⟩
  · exact absurd rfl huv
  · exact mem_boundSet.mpr ⟨1, rfl⟩
  · exact mem_boundSet.mpr ⟨2, Sym2.eq_swap⟩
  · exact mem_boundSet.mpr ⟨1, Sym2.eq_swap⟩
  · exact absurd rfl huv

/-- **Exact Join Cover Recurrence (§2.2 equation (2)).** -/
theorem coverCost_join {B : Fin 3 → V} (hB : Function.Injective B)
    {verts₁ verts₂ : Finset V} {ℱ₁ ℱ₂ : Finset (Finset V)}
    (hF₁ : IsTriFamily ℱ₁) (hF₂ : IsTriFamily ℱ₂)
    (hdisjV : Disjoint verts₁ verts₂)
    (hsub₁ : ∀ T ∈ ℱ₁, T ⊆ verts₁ ∪ {B 0, B 1, B 2})
    (hsub₂ : ∀ T ∈ ℱ₂, T ⊆ verts₂ ∪ {B 0, B 1, B 2})
    (X : Fin 8) :
    (coverCost (ℱ₁ ∪ ℱ₂) B X : ℤ) =
      joinCoverInt (fun Z => (coverCost ℱ₁ B Z : ℤ)) (fun Z => (coverCost ℱ₂ B Z : ℤ)) X := by
  have hF₁₂ : IsTriFamily (ℱ₁ ∪ ℱ₂) := fun T hT => by
    rcases Finset.mem_union.mp hT with h | h; exact hF₁ T h; exact hF₂ T h
  apply le_antisymm
  · obtain ⟨Z, hXZ, hZeq⟩ := exists_payInt (fun Z => (coverCost ℱ₁ B Z : ℤ) + (coverCost ℱ₂ B Z : ℤ)) X
    dsimp only [joinCoverInt]
    rw [← hZeq]
    obtain ⟨C₁, hC₁, hc₁⟩ := exists_min_coverCost hF₁ B Z
    obtain ⟨C₂, hC₂, hc₂⟩ := exists_min_coverCost hF₂ B Z
    let C := maskEdges B Z ∪ C₁ ∪ C₂
    have hCcov : IsTriCover (ℱ₁ ∪ ℱ₂) C := by
      intro T hT
      rcases Finset.mem_union.mp hT with h1 | h2
      · obtain ⟨e, heC, heT⟩ := hC₁ T h1
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ heC), heT⟩
      · obtain ⟨e, heC, heT⟩ := hC₂ T h2
        exact ⟨e, Finset.mem_union_right _ heC, heT⟩
    have hsubC : C \ maskEdges B X ⊆
        (maskEdges B Z \ maskEdges B X) ∪ (C₁ \ maskEdges B Z) ∪ (C₂ \ maskEdges B Z) := by
      intro e he
      obtain ⟨heC, heX⟩ := Finset.mem_sdiff.mp he
      by_cases heZ : e ∈ maskEdges B Z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heZ, heX⟩))
      · rcases Finset.mem_union.mp heC with h1 | h2
        · rcases Finset.mem_union.mp h1 with hZ | h1'
          · exact absurd hZ heZ
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1', heZ⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, heZ⟩)
    have hcard := calc coverCost (ℱ₁ ∪ ℱ₂) B X
        ≤ (C \ maskEdges B X).card := coverCost_le hCcov
      _ ≤ ((maskEdges B Z \ maskEdges B X) ∪ (C₁ \ maskEdges B Z) ∪ (C₂ \ maskEdges B Z)).card :=
          Finset.card_le_card hsubC
      _ ≤ ((maskEdges B Z \ maskEdges B X) ∪ (C₁ \ maskEdges B Z)).card + (C₂ \ maskEdges B Z).card :=
          Finset.card_union_le _ _
      _ ≤ (maskEdges B Z \ maskEdges B X).card + (C₁ \ maskEdges B Z).card + (C₂ \ maskEdges B Z).card := by
          have := Finset.card_union_le (maskEdges B Z \ maskEdges B X) (C₁ \ maskEdges B Z); omega
      _ = maskDiffPop Z X + coverCost ℱ₁ B Z + coverCost ℱ₂ B Z := by
          rw [maskEdges_sdiff_card hB, hc₁, hc₂]
    omega
  · obtain ⟨C, hCcov, hCcard⟩ := exists_min_coverCost hF₁₂ B X
    let Z := maskOfSet B (C ∪ maskEdges B X)
    have hXZ : maskLe X Z := by
      intro i hi
      rw [bitM_maskOfSet]
      exact Finset.mem_union_right _ (mem_maskEdges.mpr ⟨i, hi, rfl⟩)
    have hZeq : maskEdges B Z = (C ∩ boundSet B) ∪ maskEdges B X := by
      rw [maskEdges_maskOfSet, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr (maskEdges_subset_boundSet B X)]
    let C₁' := (C \ maskEdges B Z) ∩ famEdges ℱ₁
    let C₂' := (C \ maskEdges B Z) ∩ famEdges ℱ₂
    have hC₁cov : IsTriCover ℱ₁ (maskEdges B Z ∪ C₁') := by
      intro T hT
      obtain ⟨e, heC, heT⟩ := hCcov T (Finset.mem_union_left _ hT)
      by_cases heZ : e ∈ maskEdges B Z
      · exact ⟨e, Finset.mem_union_left _ heZ, heT⟩
      · exact ⟨e, Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨heC, heZ⟩, triEdges_subset_famEdges hT heT⟩), heT⟩
    have hC₂cov : IsTriCover ℱ₂ (maskEdges B Z ∪ C₂') := by
      intro T hT
      obtain ⟨e, heC, heT⟩ := hCcov T (Finset.mem_union_right _ hT)
      by_cases heZ : e ∈ maskEdges B Z
      · exact ⟨e, Finset.mem_union_left _ heZ, heT⟩
      · exact ⟨e, Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨heC, heZ⟩, triEdges_subset_famEdges hT heT⟩), heT⟩
    have hc₁ : coverCost ℱ₁ B Z ≤ C₁'.card := by
      have h := coverCost_le (ℱ := ℱ₁) (B := B) (X := Z) hC₁cov
      have hs : (maskEdges B Z ∪ C₁') \ maskEdges B Z ⊆ C₁' := by
        intro e he; rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1; exact absurd h1 h2; exact h1
      exact h.trans (Finset.card_le_card hs)
    have hc₂ : coverCost ℱ₂ B Z ≤ C₂'.card := by
      have h := coverCost_le (ℱ := ℱ₂) (B := B) (X := Z) hC₂cov
      have hs : (maskEdges B Z ∪ C₂') \ maskEdges B Z ⊆ C₂' := by
        intro e he; rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1; exact absurd h1 h2; exact h1
      exact h.trans (Finset.card_le_card hs)
    have hdisj12 : Disjoint C₁' C₂' := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      have heZ := (Finset.mem_sdiff.mp (Finset.mem_inter.mp he1).1).2
      have heC := (Finset.mem_sdiff.mp (Finset.mem_inter.mp he1).1).1
      have heB := famEdges_inter_subset_boundSet hdisjV hsub₁ hsub₂
        (Finset.mem_inter.mp he1).2 (Finset.mem_inter.mp he2).2
      exact heZ (hZeq ▸ Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨heC, heB⟩))
    have hdisjZ1 : Disjoint (maskEdges B Z \ maskEdges B X) C₁' :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hdisjZ2 : Disjoint (maskEdges B Z \ maskEdges B X) C₂' :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hsubAll : (maskEdges B Z \ maskEdges B X) ∪ (C₁' ∪ C₂') ⊆ C \ maskEdges B X := by
      intro e he
      rcases Finset.mem_union.mp he with hZ | h12
      · obtain ⟨heZ, heX⟩ := Finset.mem_sdiff.mp hZ
        rw [hZeq] at heZ
        rcases Finset.mem_union.mp heZ with hCB | hX'
        · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hCB).1, heX⟩
        · exact absurd hX' heX
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨heC, heZ⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1
          exact Finset.mem_sdiff.mpr ⟨heC, fun hX' => heZ (maskEdges_mono hXZ hX')⟩
        · obtain ⟨heC, heZ⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1
          exact Finset.mem_sdiff.mpr ⟨heC, fun hX' => heZ (maskEdges_mono hXZ hX')⟩
    have hcard_le : maskDiffPop Z X + coverCost ℱ₁ B Z + coverCost ℱ₂ B Z ≤ coverCost (ℱ₁ ∪ ℱ₂) B X := by
      rw [← maskEdges_sdiff_card hB, ← hCcard]
      have hu := Finset.card_le_card hsubAll
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisjZ1, hdisjZ2⟩),
        Finset.card_union_of_disjoint hdisj12] at hu
      omega
    have hpay := payInt_le (fun Z => (coverCost ℱ₁ B Z : ℤ) + (coverCost ℱ₂ B Z : ℤ)) hXZ
    dsimp only [joinCoverInt]
    omega

/-- **Exact Join Packing Recurrence (§2.2 equation (2)).** -/
theorem packCost_join {B : Fin 3 → V} (hB : Function.Injective B)
    {verts₁ verts₂ : Finset V} {ℱ₁ ℱ₂ : Finset (Finset V)}
    (hdisjV : Disjoint verts₁ verts₂) (hdisjF : Disjoint ℱ₁ ℱ₂)
    (hsub₁ : ∀ T ∈ ℱ₁, T ⊆ verts₁ ∪ {B 0, B 1, B 2})
    (hsub₂ : ∀ T ∈ ℱ₂, T ⊆ verts₂ ∪ {B 0, B 1, B 2})
    (Y : Fin 8) :
    (packCost (ℱ₁ ∪ ℱ₂) B Y : ℤ) =
      joinPackInt (fun U => (packCost ℱ₁ B U : ℤ)) (fun U => (packCost ℱ₂ B U : ℤ)) Y := by
  apply le_antisymm
  · obtain ⟨P, ⟨hPsub, hPdisj⟩, hPallow, hPcard⟩ := exists_max_packCost (ℱ₁ ∪ ℱ₂) B Y
    let P₁ := P ∩ ℱ₁
    let P₂ := P ∩ ℱ₂
    let U := maskOfSet B (famEdges P₁)
    let W := mkMask (bitM Y 0 && !bitM U 0) (bitM Y 1 && !bitM U 1) (bitM Y 2 && !bitM U 2)
    have hUleY : maskLe U Y := by
      intro i hi
      rw [bitM_maskOfSet] at hi
      obtain ⟨T, hTP₁, heT⟩ := Finset.mem_biUnion.mp hi
      have hmem := hPallow T (Finset.mem_inter.mp hTP₁).1 (boundEdge B i) heT (mem_boundSet.mpr ⟨i, rfl⟩)
      obtain ⟨j, hj, hij⟩ := mem_maskEdges.mp hmem
      have := boundEdge_injective hB hij
      subst this; exact hj
    have hUW : maskDisjUnion U W Y := by
      intro i
      have hle := hUleY i
      rw [bitM_mkMask]
      fin_cases i <;> cases h1 : bitM U _ <;> cases h2 : bitM Y _ <;> simp_all
    have hP₁_pack : IsTriPacking ℱ₁ P₁ :=
      ⟨Finset.inter_subset_right, fun T₁ h1 T₂ h2 hne =>
        hPdisj T₁ (Finset.mem_inter.mp h1).1 T₂ (Finset.mem_inter.mp h2).1 hne⟩
    have hP₂_pack : IsTriPacking ℱ₂ P₂ :=
      ⟨Finset.inter_subset_right, fun T₁ h1 T₂ h2 hne =>
        hPdisj T₁ (Finset.mem_inter.mp h1).1 T₂ (Finset.mem_inter.mp h2).1 hne⟩
    have hP₁_allow : ∀ T ∈ P₁, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B U := by
      intro T hT e heT heB
      rw [maskEdges_maskOfSet]
      exact Finset.mem_inter.mpr ⟨triEdges_subset_famEdges hT heT, heB⟩
    have hP₂_allow : ∀ T ∈ P₂, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B W := by
      intro T hT e heT heB
      have heY := hPallow T (Finset.mem_inter.mp hT).1 e heT heB
      obtain ⟨i, hiY, rfl⟩ := mem_maskEdges.mp heY
      refine mem_maskEdges.mpr ⟨i, ?_, rfl⟩
      have hnotU : bitM U i = false := by
        cases hu : bitM U i with
        | false => rfl
        | true =>
          rw [bitM_maskOfSet] at hu
          obtain ⟨T₁, hT₁, heT₁⟩ := Finset.mem_biUnion.mp hu
          have hne : T₁ ≠ T := fun h =>
            Finset.disjoint_left.mp hdisjF (Finset.mem_inter.mp hT₁).2 (h ▸ (Finset.mem_inter.mp hT).2)
          exact False.elim (Finset.disjoint_left.mp
            (hPdisj T₁ (Finset.mem_inter.mp hT₁).1 T (Finset.mem_inter.mp hT).1 hne) heT₁ heT)
      have := (hUW i).2
      rw [hnotU, Bool.false_or] at this
      exact this.trans hiY
    have hsplit : P = P₁ ∪ P₂ := by
      ext T; simp only [Finset.mem_union, Finset.mem_inter, P₁, P₂]
      constructor
      · intro hTP; rcases Finset.mem_union.mp (hPsub hTP) with h1 | h2; exact Or.inl ⟨hTP, h1⟩; exact Or.inr ⟨hTP, h2⟩
      · rintro (⟨hTP, _⟩ | ⟨hTP, _⟩) <;> exact hTP
    have hdisjP : Disjoint P₁ P₂ :=
      Finset.disjoint_left.mpr fun T h1 h2 =>
        Finset.disjoint_left.mp hdisjF (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have h1 := le_packCost hP₁_pack hP₁_allow
    have h2 := le_packCost hP₂_pack hP₂_allow
    have hjp := le_joinPackInt (fun U => (packCost ℱ₁ B U : ℤ)) (fun U => (packCost ℱ₂ B U : ℤ)) hUW
    have hcard_eq : P.card = P₁.card + P₂.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisjP]
    omega
  · obtain ⟨U, W, hUW, hjp⟩ :=
      exists_joinPackInt (fun U => (packCost ℱ₁ B U : ℤ)) (fun U => (packCost ℱ₂ B U : ℤ)) Y
    rw [← hjp]
    obtain ⟨P₁, ⟨hP₁sub, hP₁disj⟩, hP₁allow, hP₁card⟩ := exists_max_packCost ℱ₁ B U
    obtain ⟨P₂, ⟨hP₂sub, hP₂disj⟩, hP₂allow, hP₂card⟩ := exists_max_packCost ℱ₂ B W
    have hdisjP : Disjoint P₁ P₂ :=
      Finset.disjoint_left.mpr fun T h1 h2 => Finset.disjoint_left.mp hdisjF (hP₁sub h1) (hP₂sub h2)
    have hpack : IsTriPacking (ℱ₁ ∪ ℱ₂) (P₁ ∪ P₂) := by
      refine ⟨Finset.union_subset (hP₁sub.trans Finset.subset_union_left)
        (hP₂sub.trans Finset.subset_union_right), fun T₁ h1 T₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
      · exact hP₁disj T₁ h1 T₂ h2 hne
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have heB := famEdges_inter_subset_boundSet hdisjV hsub₁ hsub₂
          (triEdges_subset_famEdges (hP₁sub h1) he1) (triEdges_subset_famEdges (hP₂sub h2) he2)
        obtain ⟨i, hiU, rfl⟩ := mem_maskEdges.mp (hP₁allow T₁ h1 e he1 heB)
        obtain ⟨j, hjW, hij⟩ := mem_maskEdges.mp (hP₂allow T₂ h2 _ he2 heB)
        have := boundEdge_injective hB hij
        subst this
        rcases (hUW i).1 with h | h <;> simp_all
      · rw [Finset.disjoint_left]
        intro e he1 he2
        have heB := famEdges_inter_subset_boundSet hdisjV hsub₁ hsub₂
          (triEdges_subset_famEdges (hP₁sub h2) he2) (triEdges_subset_famEdges (hP₂sub h1) he1)
        obtain ⟨i, hiU, rfl⟩ := mem_maskEdges.mp (hP₁allow T₂ h2 e he2 heB)
        obtain ⟨j, hjW, hij⟩ := mem_maskEdges.mp (hP₂allow T₁ h1 _ he1 heB)
        have := boundEdge_injective hB hij
        subst this
        rcases (hUW i).1 with h | h <;> simp_all
      · exact hP₂disj T₁ h1 T₂ h2 hne
    have hallow : ∀ T ∈ P₁ ∪ P₂, ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y := by
      intro T hT e heT heB
      rcases Finset.mem_union.mp hT with h1 | h2
      · obtain ⟨i, hiU, rfl⟩ := mem_maskEdges.mp (hP₁allow T h1 e heT heB)
        refine mem_maskEdges.mpr ⟨i, ?_, rfl⟩
        have := (hUW i).2; rw [hiU, Bool.true_or] at this; exact this.symm
      · obtain ⟨i, hiW, rfl⟩ := mem_maskEdges.mp (hP₂allow T h2 e heT heB)
        refine mem_maskEdges.mpr ⟨i, ?_, rfl⟩
        have := (hUW i).2; rw [hiW, Bool.or_true] at this; exact this.symm
    have hle := le_packCost hpack hallow
    rw [Finset.card_union_of_disjoint hdisjP, hP₁card, hP₂card] at hle
    omega

/-- The three ordered child boundary triples created when vertex `w` attaches to `B = (v₀, v₁, v₂)`:
child 0 = `(v₁, v₀, w)`, child 1 = `(v₂, v₁, w)`, child 2 = `(v₂, v₀, w)`. -/
def childB (B : Fin 3 → V) (w : V) : Fin 3 → Fin 3 → V
  | ⟨0, _⟩ => ![B 1, B 0, w]
  | ⟨1, _⟩ => ![B 2, B 1, w]
  | ⟨2, _⟩ => ![B 2, B 0, w]

/-- The three spoke edges `s(B j, w)`. -/
def spokeEdge (B : Fin 3 → V) (w : V) (j : Fin 3) : Sym2 V := s(B j, w)

/-- Subset of spoke edges selected by 3-bit mask `W : Fin 8`. -/
def spokeMaskEdges (B : Fin 3 → V) (w : V) (W : Fin 8) : Finset (Sym2 V) :=
  Finset.univ.filter fun e => ∃ j : Fin 3, bitM W j = true ∧ e = spokeEdge B w j

def spokeSet (B : Fin 3 → V) (w : V) : Finset (Sym2 V) := spokeMaskEdges B w 7

lemma mem_spokeMaskEdges {B : Fin 3 → V} {w : V} {W : Fin 8} {e : Sym2 V} :
    e ∈ spokeMaskEdges B w W ↔ ∃ j : Fin 3, bitM W j = true ∧ e = spokeEdge B w j := by
  simp [spokeMaskEdges]

lemma mem_spokeSet {B : Fin 3 → V} {w : V} {e : Sym2 V} :
    e ∈ spokeSet B w ↔ ∃ j : Fin 3, e = spokeEdge B w j := by
  simp only [spokeSet, mem_spokeMaskEdges]
  constructor
  · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, by fin_cases j <;> decide, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma childB_injective {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j) (i : Fin 3) :
    Function.Injective (childB B w i) := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    dsimp only [childB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hab <;>
    try rfl
  all_goals
    first
    | exact absurd hab.symm (hw _)
    | exact absurd hab (hw _)
    | (have := hB hab; omega)

omit [Fintype V] [DecidableEq V] in
lemma spokeEdge_injective {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j) :
    Function.Injective (spokeEdge B w) := by
  intro i j hij
  dsimp only [spokeEdge] at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hB h1
  · exact absurd h1.symm (hw i)

omit [Fintype V] [DecidableEq V] in
lemma boundEdge_ne_spokeEdge {B : Fin 3 → V} {w : V} (hw : ∀ j : Fin 3, w ≠ B j)
    (i j : Fin 3) : boundEdge B i ≠ spokeEdge B w j := by
  intro h
  fin_cases i <;> dsimp only [boundEdge, spokeEdge] at h <;> rw [Sym2.eq_iff] at h
  all_goals
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hw _ h2.symm
    · exact hw _ h1.symm

lemma spokeMaskEdges_card {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j) (W : Fin 8) :
    (spokeMaskEdges B w W).card = maskPop W := by
  let S : Finset (Fin 3) := Finset.univ.filter fun j : Fin 3 => bitM W j = true
  have heq : spokeMaskEdges B w W = S.image (spokeEdge B w) := by
    ext e; simp [mem_spokeMaskEdges, S]; aesop
  rw [heq, Finset.card_image_of_injective _ (spokeEdge_injective hB hw)]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_three]
  simp [maskPop, add_assoc]

omit [Fintype V] [DecidableEq V] in
lemma childBoundEdge_eval (B : Fin 3 → V) (w : V) :
    boundEdge (childB B w 0) 0 = boundEdge B 0 ∧
    boundEdge (childB B w 0) 1 = spokeEdge B w 0 ∧
    boundEdge (childB B w 0) 2 = spokeEdge B w 1 ∧
    boundEdge (childB B w 1) 0 = boundEdge B 1 ∧
    boundEdge (childB B w 1) 1 = spokeEdge B w 1 ∧
    boundEdge (childB B w 1) 2 = spokeEdge B w 2 ∧
    boundEdge (childB B w 2) 0 = boundEdge B 2 ∧
    boundEdge (childB B w 2) 1 = spokeEdge B w 0 ∧
    boundEdge (childB B w 2) 2 = spokeEdge B w 2 := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl⟩ <;>
    simp [boundEdge, childB, Sym2.eq_swap]

lemma maskEdges_coverRestrict {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j) (Z W : Fin 8) (i : Fin 3) :
    maskEdges (childB B w i) (coverRestrict i Z W) =
      (maskEdges B Z ∪ spokeMaskEdges B w W) ∩ boundSet (childB B w i) := by
  have hc := childBoundEdge_eval B w
  have hb_inj := boundEdge_injective hB
  have hs_inj := spokeEdge_injective hB hw
  have hne := boundEdge_ne_spokeEdge hw
  ext e
  simp only [mem_maskEdges, Finset.mem_inter, Finset.mem_union, mem_spokeMaskEdges, mem_boundSet]
  fin_cases i <;> dsimp only
  · constructor
    · rintro ⟨k, hk, rfl⟩
      rw [coverRestrict_eq_0, bitM_mkMask] at hk
      fin_cases k
      · exact ⟨Or.inl ⟨0, hk, hc.1⟩, 0, rfl⟩
      · exact ⟨Or.inr ⟨0, hk, hc.2.1⟩, 1, rfl⟩
      · exact ⟨Or.inr ⟨1, hk, hc.2.2.1⟩, 2, rfl⟩
    · rintro ⟨hZW, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rw [coverRestrict_eq_0, bitM_mkMask]
      fin_cases k <;> dsimp only at hZW ⊢
      · rw [show boundEdge (childB B w ⟨0, by decide⟩) ⟨0, by decide⟩ = boundEdge B 0 from hc.1] at hZW
        rcases hZW with ⟨j, hj, heq⟩ | ⟨j, _, heq⟩
        · have := hb_inj heq; subst this; exact hj
        · exact absurd heq (hne 0 j)
      · rw [show boundEdge (childB B w ⟨0, by decide⟩) ⟨1, by decide⟩ = spokeEdge B w 0 from hc.2.1] at hZW
        rcases hZW with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
        · exact absurd heq.symm (hne j 0)
        · have := hs_inj heq; subst this; exact hj
      · rw [show boundEdge (childB B w ⟨0, by decide⟩) ⟨2, by decide⟩ = spokeEdge B w 1 from hc.2.2.1] at hZW
        rcases hZW with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
        · exact absurd heq.symm (hne j 1)
        · have := hs_inj heq; subst this; exact hj
  · constructor
    · rintro ⟨k, hk, rfl⟩
      rw [coverRestrict_eq_1, bitM_mkMask] at hk
      fin_cases k
      · exact ⟨Or.inl ⟨1, hk, hc.2.2.2.1⟩, 0, rfl⟩
      · exact ⟨Or.inr ⟨1, hk, hc.2.2.2.2.1⟩, 1, rfl⟩
      · exact ⟨Or.inr ⟨2, hk, hc.2.2.2.2.2.1⟩, 2, rfl⟩
    · rintro ⟨hZW, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rw [coverRestrict_eq_1, bitM_mkMask]
      fin_cases k <;> dsimp only at hZW ⊢
      · rw [show boundEdge (childB B w ⟨1, by decide⟩) ⟨0, by decide⟩ = boundEdge B 1 from hc.2.2.2.1] at hZW
        rcases hZW with ⟨j, hj, heq⟩ | ⟨j, _, heq⟩
        · have := hb_inj heq; subst this; exact hj
        · exact absurd heq (hne 1 j)
      · rw [show boundEdge (childB B w ⟨1, by decide⟩) ⟨1, by decide⟩ = spokeEdge B w 1 from hc.2.2.2.2.1] at hZW
        rcases hZW with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
        · exact absurd heq.symm (hne j 1)
        · have := hs_inj heq; subst this; exact hj
      · rw [show boundEdge (childB B w ⟨1, by decide⟩) ⟨2, by decide⟩ = spokeEdge B w 2 from hc.2.2.2.2.2.1] at hZW
        rcases hZW with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
        · exact absurd heq.symm (hne j 2)
        · have := hs_inj heq; subst this; exact hj
  · constructor
    · rintro ⟨k, hk, rfl⟩
      rw [coverRestrict_eq_2, bitM_mkMask] at hk
      fin_cases k
      · exact ⟨Or.inl ⟨2, hk, hc.2.2.2.2.2.2.1⟩, 0, rfl⟩
      · exact ⟨Or.inr ⟨0, hk, hc.2.2.2.2.2.2.2.1⟩, 1, rfl⟩
      · exact ⟨Or.inr ⟨2, hk, hc.2.2.2.2.2.2.2.2⟩, 2, rfl⟩
    · rintro ⟨hZW, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      rw [coverRestrict_eq_2, bitM_mkMask]
      fin_cases k <;> dsimp only at hZW ⊢
      · rw [show boundEdge (childB B w ⟨2, by decide⟩) ⟨0, by decide⟩ = boundEdge B 2 from hc.2.2.2.2.2.2.1] at hZW
        rcases hZW with ⟨j, hj, heq⟩ | ⟨j, _, heq⟩
        · have := hb_inj heq; subst this; exact hj
        · exact absurd heq (hne 2 j)
      · rw [show boundEdge (childB B w ⟨2, by decide⟩) ⟨1, by decide⟩ = spokeEdge B w 0 from hc.2.2.2.2.2.2.2.1] at hZW
        rcases hZW with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
        · exact absurd heq.symm (hne j 0)
        · have := hs_inj heq; subst this; exact hj
      · rw [show boundEdge (childB B w ⟨2, by decide⟩) ⟨2, by decide⟩ = spokeEdge B w 2 from hc.2.2.2.2.2.2.2.2] at hZW
        rcases hZW with ⟨j, _, heq⟩ | ⟨j, hj, heq⟩
        · exact absurd heq.symm (hne j 2)
        · have := hs_inj heq; subst this; exact hj

/-- Edge-sharing characterization for the 3 child subtrees of a fold at `(B, w)`. -/
lemma fold_child_edges_structure {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j)
    {verts : Fin 3 → Finset V} {ℱ : Fin 3 → Finset (Finset V)}
    (hdisjV : ∀ i j : Fin 3, i ≠ j → Disjoint (verts i) (verts j))
    (hdisjB : ∀ i : Fin 3, Disjoint (verts i) {B 0, B 1, B 2, w})
    (hsub : ∀ i : Fin 3, ∀ T ∈ ℱ i, T ⊆ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2}) :
    (∀ i : Fin 3, ∀ e ∈ famEdges (ℱ i), e ∈ boundSet B ∪ spokeSet B w → e ∈ boundSet (childB B w i)) ∧
    (∀ i j : Fin 3, i ≠ j → ∀ e ∈ famEdges (ℱ i), e ∈ famEdges (ℱ j) → e ∈ spokeSet B w) := by
  have hc := childBoundEdge_eval B w
  have hchild_verts : ∀ i : Fin 3, {childB B w i 0, childB B w i 1, childB B w i 2} ⊆
      ({B 0, B 1, B 2, w} : Finset V) := by
    intro i; fin_cases i <;> intro x hx <;> simp [childB] at hx ⊢ <;> tauto
  have hmem_pair : ∀ (i : Fin 3) {e : Sym2 V}, e ∈ famEdges (ℱ i) →
      ∀ u v : V, u ≠ v → e = s(u, v) →
      u ∈ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2} ∧
      v ∈ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2} := by
    intro i e he u v _ huv
    obtain ⟨T, hT, heT⟩ := Finset.mem_biUnion.mp he
    obtain ⟨a, ha, b, hb, _, hab⟩ := mem_triEdges.mp heT
    have heq : (s(u, v) : Sym2 V) = s(a, b) := huv.symm.trans hab
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hsub i T hT ha, hsub i T hT hb⟩
    · exact ⟨hsub i T hT hb, hsub i T hT ha⟩
  constructor
  · intro i e hei heBS
    have hin : ∀ x : V, x ∈ ({B 0, B 1, B 2, w} : Finset V) →
        x ∈ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2} →
        x ∈ ({childB B w i 0, childB B w i 1, childB B w i 2} : Finset V) := by
      intro x hxB hxU
      rcases Finset.mem_union.mp hxU with hvi | hci
      · exact False.elim (Finset.disjoint_left.mp (hdisjB i) hvi hxB)
      · exact hci
    have htri_i : triEdges ({childB B w i 0, childB B w i 1, childB B w i 2} : Finset V) =
        boundSet (childB B w i) := by
      have hinj := childB_injective hB hw i
      rw [triEdges_eq_triple (fun h => by have := hinj h; omega)
        (fun h => by have := hinj h; omega) (fun h => by have := hinj h; omega)]
      ext z; simp only [Finset.mem_insert, Finset.mem_singleton, mem_boundSet]
      constructor
      · rintro (rfl | rfl | rfl); exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
      · rintro ⟨k, rfl⟩; fin_cases k <;> simp [boundEdge]
    rw [← htri_i, mem_triEdges]
    rcases Finset.mem_union.mp heBS with hB' | hS'
    · obtain ⟨k, rfl⟩ := mem_boundSet.mp hB'
      fin_cases k
      · obtain ⟨h1, h2⟩ := hmem_pair i hei (B 0) (B 1) (fun h => by have := hB h; omega) rfl
        exact ⟨B 0, hin _ (by simp) h1, B 1, hin _ (by simp) h2, fun h => by have := hB h; omega, rfl⟩
      · obtain ⟨h1, h2⟩ := hmem_pair i hei (B 1) (B 2) (fun h => by have := hB h; omega) rfl
        exact ⟨B 1, hin _ (by simp) h1, B 2, hin _ (by simp) h2, fun h => by have := hB h; omega, rfl⟩
      · obtain ⟨h1, h2⟩ := hmem_pair i hei (B 0) (B 2) (fun h => by have := hB h; omega) rfl
        exact ⟨B 0, hin _ (by simp) h1, B 2, hin _ (by simp) h2, fun h => by have := hB h; omega, rfl⟩
    · obtain ⟨j, rfl⟩ := mem_spokeSet.mp hS'
      obtain ⟨h1, h2⟩ := hmem_pair i hei (B j) w (hw j).symm rfl
      exact ⟨B j, hin _ (by fin_cases j <;> simp) h1, w, hin _ (by simp) h2, (hw j).symm, rfl⟩
  · intro i j hij e hei hej
    obtain ⟨Ti, hTi, heTi⟩ := Finset.mem_biUnion.mp hei
    obtain ⟨u, hu, v, hv, huv, rfl⟩ := mem_triEdges.mp heTi
    obtain ⟨hu1, hv1⟩ := hmem_pair i hei u v huv rfl
    obtain ⟨hu2, hv2⟩ := hmem_pair j hej u v huv rfl
    have hboth : ∀ z, z ∈ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2} →
        z ∈ verts j ∪ {childB B w j 0, childB B w j 1, childB B w j 2} →
        z ∈ ({childB B w i 0, childB B w i 1, childB B w i 2} : Finset V) ∧
        z ∈ ({childB B w j 0, childB B w j 1, childB B w j 2} : Finset V) := by
      intro z hz1 hz2
      rcases Finset.mem_union.mp hz1 with h1 | h1 <;> rcases Finset.mem_union.mp hz2 with h2 | h2
      · exact False.elim (Finset.disjoint_left.mp (hdisjV i j hij) h1 h2)
      · exact False.elim (Finset.disjoint_left.mp (hdisjB i) h1 (hchild_verts j h2))
      · exact False.elim (Finset.disjoint_left.mp (hdisjB j) h2 (hchild_verts i h1))
      · exact ⟨h1, h2⟩
    obtain ⟨hui, huj⟩ := hboth u hu1 hu2
    obtain ⟨hvi, hvj⟩ := hboth v hv1 hv2
    fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
    all_goals
      simp only [childB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton] at hui huj hvi hvj
      rcases hui with rfl | rfl | rfl <;> rcases huj with h1 | h1 | h1 <;>
        rcases hvi with rfl | rfl | rfl <;> rcases hvj with h2 | h2 | h2 <;>
        try (exact absurd rfl huv)
      all_goals
        first
        | exact mem_spokeSet.mpr ⟨0, rfl⟩
        | exact mem_spokeSet.mpr ⟨1, rfl⟩
        | exact mem_spokeSet.mpr ⟨2, rfl⟩
        | exact mem_spokeSet.mpr ⟨0, Sym2.eq_swap⟩
        | exact mem_spokeSet.mpr ⟨1, Sym2.eq_swap⟩
        | exact mem_spokeSet.mpr ⟨2, Sym2.eq_swap⟩
        | exact absurd h1.symm (hw _)
        | exact absurd h2.symm (hw _)
        | (have := hB h1; omega)
        | (have := hB h2; omega)

/-- **Exact Fold Cover Recurrence (§2.2 equation (3)).** -/
theorem coverCost_fold {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j)
    {verts : Fin 3 → Finset V} {ℱ : Fin 3 → Finset (Finset V)}
    (hF : ∀ i : Fin 3, IsTriFamily (ℱ i))
    (hdisjV : ∀ i j : Fin 3, i ≠ j → Disjoint (verts i) (verts j))
    (hdisjB : ∀ i : Fin 3, Disjoint (verts i) {B 0, B 1, B 2, w})
    (hsub : ∀ i : Fin 3, ∀ T ∈ ℱ i, T ⊆ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2})
    (X : Fin 8) :
    (coverCost (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) B X : ℤ) =
      foldCoverInt
        (fun Z => (coverCost (ℱ 0) (childB B w 0) Z : ℤ))
        (fun Z => (coverCost (ℱ 1) (childB B w 1) Z : ℤ))
        (fun Z => (coverCost (ℱ 2) (childB B w 2) Z : ℤ)) X := by
  have hF012 : IsTriFamily (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) := fun T hT => by
    rcases Finset.mem_union.mp hT with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1; exact hF 0 T h0; exact hF 1 T h1
    · exact hF 2 T h2
  obtain ⟨hchildBS, hshared⟩ := fold_child_edges_structure hB hw hdisjV hdisjB hsub
  apply le_antisymm
  · obtain ⟨Z, hXZ, hZeq⟩ := exists_payInt
      (foldCoverRawInt (fun Z => (coverCost (ℱ 0) (childB B w 0) Z : ℤ))
        (fun Z => (coverCost (ℱ 1) (childB B w 1) Z : ℤ))
        (fun Z => (coverCost (ℱ 2) (childB B w 2) Z : ℤ))) X
    obtain ⟨W, hWeq⟩ := exists_fin8Min (fun W => (maskPop W : ℤ) +
      (coverCost (ℱ 0) (childB B w 0) (coverRestrict 0 Z W) : ℤ) +
      (coverCost (ℱ 1) (childB B w 1) (coverRestrict 1 Z W) : ℤ) +
      (coverCost (ℱ 2) (childB B w 2) (coverRestrict 2 Z W) : ℤ))
    dsimp only [foldCoverInt]
    rw [← hZeq]
    dsimp only [foldCoverRawInt]
    rw [← hWeq]
    obtain ⟨C₀, hC₀, hc₀⟩ := exists_min_coverCost (hF 0) (childB B w 0) (coverRestrict 0 Z W)
    obtain ⟨C₁, hC₁, hc₁⟩ := exists_min_coverCost (hF 1) (childB B w 1) (coverRestrict 1 Z W)
    obtain ⟨C₂, hC₂, hc₂⟩ := exists_min_coverCost (hF 2) (childB B w 2) (coverRestrict 2 Z W)
    have hZW_res : ∀ i : Fin 3, maskEdges (childB B w i) (coverRestrict i Z W) ⊆
        maskEdges B Z ∪ spokeMaskEdges B w W := fun i => by
      rw [maskEdges_coverRestrict hB hw Z W i]; exact Finset.inter_subset_left
    let C₀' := C₀ ∩ famEdges (ℱ 0)
    let C₁' := C₁ ∩ famEdges (ℱ 1)
    let C₂' := C₂ ∩ famEdges (ℱ 2)
    let C' := maskEdges B Z ∪ spokeMaskEdges B w W ∪ C₀' ∪ C₁' ∪ C₂'
    have hC'cov : IsTriCover (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) C' := by
      intro T hT
      rcases Finset.mem_union.mp hT with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · obtain ⟨e, heC, heT⟩ := hC₀ T h0
          exact ⟨e, by simp [C', C₀', heC, triEdges_subset_famEdges h0 heT], heT⟩
        · obtain ⟨e, heC, heT⟩ := hC₁ T h1
          exact ⟨e, by simp [C', C₁', heC, triEdges_subset_famEdges h1 heT], heT⟩
      · obtain ⟨e, heC, heT⟩ := hC₂ T h2
        exact ⟨e, by simp [C', C₂', heC, triEdges_subset_famEdges h2 heT], heT⟩
    have hsubC' : C' \ maskEdges B X ⊆
        (maskEdges B Z \ maskEdges B X) ∪ spokeMaskEdges B w W ∪
        (C₀ \ maskEdges (childB B w 0) (coverRestrict 0 Z W)) ∪
        (C₁ \ maskEdges (childB B w 1) (coverRestrict 1 Z W)) ∪
        (C₂ \ maskEdges (childB B w 2) (coverRestrict 2 Z W)) := by
      intro e he
      obtain ⟨heC', heX⟩ := Finset.mem_sdiff.mp he
      by_cases heZ : e ∈ maskEdges B Z
      · simp [heZ, heX]
      by_cases heW : e ∈ spokeMaskEdges B w W
      · simp [heW]
      have hnot_i : ∀ i : Fin 3, e ∈ famEdges (ℱ i) →
          e ∉ maskEdges (childB B w i) (coverRestrict i Z W) := fun i _ hmem => by
        rcases Finset.mem_union.mp (hZW_res i hmem) with h | h; exact heZ h; exact heW h
      simp only [C', Finset.mem_union, heZ, heW, false_or] at heC'
      rcases heC' with ((h0 | h1) | h2)
      · obtain ⟨h0C, h0E⟩ := Finset.mem_inter.mp h0
        simp [h0C, hnot_i 0 h0E]
      · obtain ⟨h1C, h1E⟩ := Finset.mem_inter.mp h1
        simp [h1C, hnot_i 1 h1E]
      · obtain ⟨h2C, h2E⟩ := Finset.mem_inter.mp h2
        simp [h2C, hnot_i 2 h2E]
    have hcard := calc coverCost (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) B X
        ≤ (C' \ maskEdges B X).card := coverCost_le hC'cov
      _ ≤ _ := Finset.card_le_card hsubC'
      _ ≤ (maskEdges B Z \ maskEdges B X).card + (spokeMaskEdges B w W).card +
          (C₀ \ maskEdges (childB B w 0) (coverRestrict 0 Z W)).card +
          (C₁ \ maskEdges (childB B w 1) (coverRestrict 1 Z W)).card +
          (C₂ \ maskEdges (childB B w 2) (coverRestrict 2 Z W)).card := by
            have h1 := Finset.card_union_le
              ((maskEdges B Z \ maskEdges B X) ∪ spokeMaskEdges B w W ∪
               (C₀ \ maskEdges (childB B w 0) (coverRestrict 0 Z W)) ∪
               (C₁ \ maskEdges (childB B w 1) (coverRestrict 1 Z W)))
              (C₂ \ maskEdges (childB B w 2) (coverRestrict 2 Z W))
            have h2 := Finset.card_union_le
              ((maskEdges B Z \ maskEdges B X) ∪ spokeMaskEdges B w W ∪
               (C₀ \ maskEdges (childB B w 0) (coverRestrict 0 Z W)))
              (C₁ \ maskEdges (childB B w 1) (coverRestrict 1 Z W))
            have h3 := Finset.card_union_le
              ((maskEdges B Z \ maskEdges B X) ∪ spokeMaskEdges B w W)
              (C₀ \ maskEdges (childB B w 0) (coverRestrict 0 Z W))
            have h4 := Finset.card_union_le (maskEdges B Z \ maskEdges B X) (spokeMaskEdges B w W)
            omega
      _ = maskDiffPop Z X + maskPop W +
          coverCost (ℱ 0) (childB B w 0) (coverRestrict 0 Z W) +
          coverCost (ℱ 1) (childB B w 1) (coverRestrict 1 Z W) +
          coverCost (ℱ 2) (childB B w 2) (coverRestrict 2 Z W) := by
            rw [maskEdges_sdiff_card hB, spokeMaskEdges_card hB hw, hc₀, hc₁, hc₂]
    omega
  · obtain ⟨C, hCcov, hCcard⟩ := exists_min_coverCost hF012 B X
    let Z := maskOfSet B (C ∪ maskEdges B X)
    let W := mkMask (decide (spokeEdge B w 0 ∈ C)) (decide (spokeEdge B w 1 ∈ C))
      (decide (spokeEdge B w 2 ∈ C))
    have hXZ : maskLe X Z := by
      intro i hi; rw [bitM_maskOfSet]; exact Finset.mem_union_right _ (mem_maskEdges.mpr ⟨i, hi, rfl⟩)
    have hZeq : maskEdges B Z = (C ∩ boundSet B) ∪ maskEdges B X := by
      rw [maskEdges_maskOfSet, Finset.union_inter_distrib_right,
        Finset.inter_eq_left.mpr (maskEdges_subset_boundSet B X)]
    have hWeq : spokeMaskEdges B w W = C ∩ spokeSet B w := by
      ext e
      simp only [mem_spokeMaskEdges, Finset.mem_inter, mem_spokeSet, W, bitM_mkMask]
      constructor
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, j, rfl⟩
        fin_cases j <;> simpa using hj
      · rintro ⟨heC, j, rfl⟩
        exact ⟨j, by fin_cases j <;> simpa using heC, rfl⟩
    let ZW := maskEdges B Z ∪ spokeMaskEdges B w W
    let Ci (i : Fin 3) := (C \ ZW) ∩ famEdges (ℱ i)
    have hCi_cov : ∀ i : Fin 3, IsTriCover (ℱ i) (maskEdges (childB B w i) (coverRestrict i Z W) ∪ Ci i) := by
      intro i T hT
      have hTin : T ∈ ℱ 0 ∪ ℱ 1 ∪ ℱ 2 := by
        fin_cases i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hT)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hT)
        · exact Finset.mem_union_right _ hT
      obtain ⟨e, heC, heT⟩ := hCcov T hTin
      by_cases heZW : e ∈ ZW
      · refine ⟨e, Finset.mem_union_left _ ?_, heT⟩
        rw [maskEdges_coverRestrict hB hw Z W i]
        refine Finset.mem_inter.mpr ⟨heZW, hchildBS i e (triEdges_subset_famEdges hT heT) ?_⟩
        rcases Finset.mem_union.mp heZW with hZ' | hW'
        · exact Finset.mem_union_left _ (maskEdges_subset_boundSet B Z hZ')
        · refine Finset.mem_union_right _ ?_
          obtain ⟨j, _, rfl⟩ := mem_spokeMaskEdges.mp hW'
          exact mem_spokeSet.mpr ⟨j, rfl⟩
      · exact ⟨e, Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨heC, heZW⟩, triEdges_subset_famEdges hT heT⟩), heT⟩
    have hci : ∀ i : Fin 3, coverCost (ℱ i) (childB B w i) (coverRestrict i Z W) ≤ (Ci i).card := by
      intro i
      have h := coverCost_le (B := childB B w i) (X := coverRestrict i Z W) (hCi_cov i)
      have hs : (maskEdges (childB B w i) (coverRestrict i Z W) ∪ Ci i) \
          maskEdges (childB B w i) (coverRestrict i Z W) ⊆ Ci i := by
        intro e he; rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with h1 | h1; exact absurd h1 h2; exact h1
      exact h.trans (Finset.card_le_card hs)
    have hdisj_ij : ∀ i j : Fin 3, i ≠ j → Disjoint (Ci i) (Ci j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e hi hj
      obtain ⟨heC, heZW⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hi).1
      have heS := hshared i j hij e (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
      exact heZW (Finset.mem_union_right _ (hWeq ▸ Finset.mem_inter.mpr ⟨heC, heS⟩))
    have hdisj_B_W : Disjoint (maskEdges B Z \ maskEdges B X) (spokeMaskEdges B w W) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨i, _, rfl⟩ := mem_maskEdges.mp (Finset.mem_sdiff.mp h1).1
      obtain ⟨j, _, hij⟩ := mem_spokeMaskEdges.mp h2
      exact boundEdge_ne_spokeEdge hw i j hij
    have hdisj_ZW_C : ∀ i : Fin 3,
        Disjoint ((maskEdges B Z \ maskEdges B X) ∪ spokeMaskEdges B w W) (Ci i) := by
      intro i; rw [Finset.disjoint_left]
      intro e h1 h2
      have heZW := (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
      rcases Finset.mem_union.mp h1 with hZ' | hW'
      · exact heZW (Finset.mem_union_left _ (Finset.mem_sdiff.mp hZ').1)
      · exact heZW (Finset.mem_union_right _ hW')
    have hsubAll : ((maskEdges B Z \ maskEdges B X) ∪ spokeMaskEdges B w W) ∪
        (Ci 0 ∪ (Ci 1 ∪ Ci 2)) ⊆ C \ maskEdges B X := by
      intro e he
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_union.mp h1 with hZ' | hW'
        · obtain ⟨heZ, heX⟩ := Finset.mem_sdiff.mp hZ'
          rw [hZeq] at heZ
          rcases Finset.mem_union.mp heZ with hCB | hX'
          · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hCB).1, heX⟩
          · exact absurd hX' heX
        · rw [hWeq] at hW'
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hW').1, fun hX' => ?_⟩
          obtain ⟨i, _, rfl⟩ := mem_maskEdges.mp hX'
          obtain ⟨j, hij⟩ := mem_spokeSet.mp (Finset.mem_inter.mp hW').2
          exact boundEdge_ne_spokeEdge hw i j hij
      · have hfromCi : ∀ i : Fin 3, e ∈ Ci i → e ∈ C \ maskEdges B X := fun i hci' => by
          obtain ⟨heC, heZW⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hci').1
          exact Finset.mem_sdiff.mpr ⟨heC, fun hX' => heZW (Finset.mem_union_left _ (maskEdges_mono hXZ hX'))⟩
        rcases Finset.mem_union.mp h2 with h0 | h12
        · exact hfromCi 0 h0
        · rcases Finset.mem_union.mp h12 with h1 | h2'; exact hfromCi 1 h1; exact hfromCi 2 h2'
    have hcard_le : maskDiffPop Z X + maskPop W +
        coverCost (ℱ 0) (childB B w 0) (coverRestrict 0 Z W) +
        coverCost (ℱ 1) (childB B w 1) (coverRestrict 1 Z W) +
        coverCost (ℱ 2) (childB B w 2) (coverRestrict 2 Z W) ≤ coverCost (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) B X := by
      rw [← maskEdges_sdiff_card hB, ← spokeMaskEdges_card hB hw, ← hCcard]
      have hu := Finset.card_le_card hsubAll
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
            ⟨hdisj_ZW_C 0, Finset.disjoint_union_right.mpr ⟨hdisj_ZW_C 1, hdisj_ZW_C 2⟩⟩),
        Finset.card_union_of_disjoint hdisj_B_W,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
          ⟨hdisj_ij 0 1 (by decide), hdisj_ij 0 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hdisj_ij 1 2 (by decide))] at hu
      have h0 := hci 0; have h1 := hci 1; have h2 := hci 2
      omega
    have hpay := payInt_le (foldCoverRawInt
      (fun Z => (coverCost (ℱ 0) (childB B w 0) Z : ℤ))
      (fun Z => (coverCost (ℱ 1) (childB B w 1) Z : ℤ))
      (fun Z => (coverCost (ℱ 2) (childB B w 2) Z : ℤ))) hXZ
    have hmin : foldCoverRawInt
        (fun Z => (coverCost (ℱ 0) (childB B w 0) Z : ℤ))
        (fun Z => (coverCost (ℱ 1) (childB B w 1) Z : ℤ))
        (fun Z => (coverCost (ℱ 2) (childB B w 2) Z : ℤ)) Z ≤
        (maskPop W : ℤ) +
        (coverCost (ℱ 0) (childB B w 0) (coverRestrict 0 Z W) : ℤ) +
        (coverCost (ℱ 1) (childB B w 1) (coverRestrict 1 Z W) : ℤ) +
        (coverCost (ℱ 2) (childB B w 2) (coverRestrict 2 Z W) : ℤ) :=
      fin8Min_le _ W
    dsimp only [foldCoverInt]
    omega

/-- **Exact Fold Packing Recurrence (§2.2 equation (3)).** -/
theorem packCost_fold {B : Fin 3 → V} (hB : Function.Injective B) {w : V}
    (hw : ∀ j : Fin 3, w ≠ B j)
    {verts : Fin 3 → Finset V} {ℱ : Fin 3 → Finset (Finset V)}
    (hdisjV : ∀ i j : Fin 3, i ≠ j → Disjoint (verts i) (verts j))
    (hdisjF : ∀ i j : Fin 3, i ≠ j → Disjoint (ℱ i) (ℱ j))
    (hdisjB : ∀ i : Fin 3, Disjoint (verts i) {B 0, B 1, B 2, w})
    (hsub : ∀ i : Fin 3, ∀ T ∈ ℱ i, T ⊆ verts i ∪ {childB B w i 0, childB B w i 1, childB B w i 2})
    (Y : Fin 8) :
    (packCost (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) B Y : ℤ) =
      foldPackInt
        (fun U => (packCost (ℱ 0) (childB B w 0) U : ℤ))
        (fun U => (packCost (ℱ 1) (childB B w 1) U : ℤ))
        (fun U => (packCost (ℱ 2) (childB B w 2) U : ℤ)) Y := by
  have hc := childBoundEdge_eval B w
  have hb_inj := boundEdge_injective hB
  have hs_inj := spokeEdge_injective hB hw
  have hne := boundEdge_ne_spokeEdge hw
  obtain ⟨hchildBS, hshared⟩ := fold_child_edges_structure hB hw hdisjV hdisjB hsub
  apply le_antisymm
  · obtain ⟨P, ⟨hPsub, hPdisj⟩, hPallow, hPcard⟩ := exists_max_packCost (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) B Y
    let Pi (i : Fin 3) := P ∩ ℱ i
    let M : Fin 8 := mkMask
      (decide (spokeEdge B w 0 ∈ famEdges (Pi 0)))
      (decide (spokeEdge B w 1 ∈ famEdges (Pi 0)))
      (decide (spokeEdge B w 2 ∈ famEdges (Pi 1)))
    have hPi_pack : ∀ i : Fin 3, IsTriPacking (ℱ i) (Pi i) := fun i =>
      ⟨Finset.inter_subset_right, fun T₁ h1 T₂ h2 hne' =>
        hPdisj T₁ (Finset.mem_inter.mp h1).1 T₂ (Finset.mem_inter.mp h2).1 hne'⟩
    have hPi_disj_spoke : ∀ (i j : Fin 3), i ≠ j →
        ∀ e ∈ famEdges (Pi i), e ∉ famEdges (Pi j) := by
      intro i j hij e hi hj
      obtain ⟨T₁, hT₁, he₁⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨T₂, hT₂, he₂⟩ := Finset.mem_biUnion.mp hj
      have hneT : T₁ ≠ T₂ := fun h =>
        Finset.disjoint_left.mp (hdisjF i j hij) (Finset.mem_inter.mp hT₁).2 (h ▸ (Finset.mem_inter.mp hT₂).2)
      exact Finset.disjoint_left.mp
        (hPdisj T₁ (Finset.mem_inter.mp hT₁).1 T₂ (Finset.mem_inter.mp hT₂).1 hneT) he₁ he₂
    have hPi_allow : ∀ i : Fin 3, ∀ T ∈ Pi i, ∀ e ∈ triEdges T,
        e ∈ boundSet (childB B w i) → e ∈ maskEdges (childB B w i) (packRestrict i Y M) := by
      intro i T hT e heT heBi
      obtain ⟨k, rfl⟩ := mem_boundSet.mp heBi
      refine mem_maskEdges.mpr ⟨k, ?_, rfl⟩
      have hbase : ∀ (r : Fin 3), boundEdge (childB B w i) k = boundEdge B r → bitM Y r = true := by
        intro r hr
        have hmem := hPallow T (Finset.mem_inter.mp hT).1 (boundEdge B r) (hr ▸ heT) (mem_boundSet.mpr ⟨r, rfl⟩)
        obtain ⟨r', hr', heq⟩ := mem_maskEdges.mp hmem
        have := hb_inj heq; subst this; exact hr'
      have heFam : boundEdge (childB B w i) k ∈ famEdges (Pi i) := triEdges_subset_famEdges hT heT
      fin_cases i <;> fin_cases k <;>
        simp only [packRestrict_eq_0, packRestrict_eq_1, packRestrict_eq_2, bitM_mkMask, M]
      · exact hbase 0 hc.1
      · change decide (spokeEdge B w 0 ∈ famEdges (Pi 0)) = true
        rw [decide_eq_true_eq]; exact hc.2.1 ▸ heFam
      · change decide (spokeEdge B w 1 ∈ famEdges (Pi 0)) = true
        rw [decide_eq_true_eq]; exact hc.2.2.1 ▸ heFam
      · exact hbase 1 hc.2.2.2.1
      · change (!decide (spokeEdge B w 1 ∈ famEdges (Pi 0))) = true
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h0; exact hPi_disj_spoke 0 1 (by decide) _ h0 (hc.2.2.2.2.1 ▸ heFam)
      · change decide (spokeEdge B w 2 ∈ famEdges (Pi 1)) = true
        rw [decide_eq_true_eq]; exact hc.2.2.2.2.2.1 ▸ heFam
      · exact hbase 2 hc.2.2.2.2.2.2.1
      · change (!decide (spokeEdge B w 0 ∈ famEdges (Pi 0))) = true
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h0; exact hPi_disj_spoke 0 2 (by decide) _ h0 (hc.2.2.2.2.2.2.2.1 ▸ heFam)
      · change (!decide (spokeEdge B w 2 ∈ famEdges (Pi 1))) = true
        rw [Bool.not_eq_true', decide_eq_false_iff_not]
        intro h1; exact hPi_disj_spoke 1 2 (by decide) _ h1 (hc.2.2.2.2.2.2.2.2 ▸ heFam)
    have hsplit : P = Pi 0 ∪ (Pi 1 ∪ Pi 2) := by
      ext T; simp only [Finset.mem_union, Finset.mem_inter, Pi]
      constructor
      · intro hTP
        rcases Finset.mem_union.mp (hPsub hTP) with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact Or.inl ⟨hTP, h0⟩
          · exact Or.inr (Or.inl ⟨hTP, h1⟩)
        · exact Or.inr (Or.inr ⟨hTP, h2⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisjPi : ∀ i j : Fin 3, i ≠ j → Disjoint (Pi i) (Pi j) := fun i j hij =>
      Finset.disjoint_left.mpr fun T h1 h2 =>
        Finset.disjoint_left.mp (hdisjF i j hij) (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    have hcard_eq : P.card = (Pi 0).card + (Pi 1).card + (Pi 2).card := by
      rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
            ⟨hdisjPi 0 1 (by decide), hdisjPi 0 2 (by decide)⟩),
        Finset.card_union_of_disjoint (hdisjPi 1 2 (by decide)), add_assoc]
    have h0 := le_packCost (hPi_pack 0) (hPi_allow 0)
    have h1 := le_packCost (hPi_pack 1) (hPi_allow 1)
    have h2 := le_packCost (hPi_pack 2) (hPi_allow 2)
    have hfp := le_fin8Max (fun m =>
      (packCost (ℱ 0) (childB B w 0) (packRestrict 0 Y m) : ℤ) +
      (packCost (ℱ 1) (childB B w 1) (packRestrict 1 Y m) : ℤ) +
      (packCost (ℱ 2) (childB B w 2) (packRestrict 2 Y m) : ℤ)) M
    dsimp only [foldPackInt]
    omega
  · obtain ⟨M, hMeq⟩ := exists_fin8Max (fun m =>
      (packCost (ℱ 0) (childB B w 0) (packRestrict 0 Y m) : ℤ) +
      (packCost (ℱ 1) (childB B w 1) (packRestrict 1 Y m) : ℤ) +
      (packCost (ℱ 2) (childB B w 2) (packRestrict 2 Y m) : ℤ))
    dsimp only [foldPackInt]
    rw [← hMeq]
    obtain ⟨P₀, ⟨hP₀sub, hP₀disj⟩, hP₀allow, hP₀card⟩ := exists_max_packCost (ℱ 0) (childB B w 0) (packRestrict 0 Y M)
    obtain ⟨P₁, ⟨hP₁sub, hP₁disj⟩, hP₁allow, hP₁card⟩ := exists_max_packCost (ℱ 1) (childB B w 1) (packRestrict 1 Y M)
    obtain ⟨P₂, ⟨hP₂sub, hP₂disj⟩, hP₂allow, hP₂card⟩ := exists_max_packCost (ℱ 2) (childB B w 2) (packRestrict 2 Y M)
    have hcross : ∀ (i j : Fin 3), i ≠ j →
        ∀ T₁ ∈ (match i.val with | 0 => P₀ | 1 => P₁ | _ => P₂),
        ∀ T₂ ∈ (match j.val with | 0 => P₀ | 1 => P₁ | _ => P₂),
        Disjoint (triEdges T₁) (triEdges T₂) := by
      intro i j hij T₁ h1 T₂ h2
      rw [Finset.disjoint_left]
      intro e he1 he2
      have heS : e ∈ spokeSet B w := by
        fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
        · exact hshared 0 1 hij e (triEdges_subset_famEdges (hP₀sub h1) he1) (triEdges_subset_famEdges (hP₁sub h2) he2)
        · exact hshared 0 2 hij e (triEdges_subset_famEdges (hP₀sub h1) he1) (triEdges_subset_famEdges (hP₂sub h2) he2)
        · exact hshared 1 0 hij e (triEdges_subset_famEdges (hP₁sub h1) he1) (triEdges_subset_famEdges (hP₀sub h2) he2)
        · exact hshared 1 2 hij e (triEdges_subset_famEdges (hP₁sub h1) he1) (triEdges_subset_famEdges (hP₂sub h2) he2)
        · exact hshared 2 0 hij e (triEdges_subset_famEdges (hP₂sub h1) he1) (triEdges_subset_famEdges (hP₀sub h2) he2)
        · exact hshared 2 1 hij e (triEdges_subset_famEdges (hP₂sub h1) he1) (triEdges_subset_famEdges (hP₁sub h2) he2)
      obtain ⟨r, rfl⟩ := mem_spokeSet.mp heS
      have hbit : ∀ (idx : Fin 3) (T : Finset V),
          T ∈ (match idx.val with | 0 => P₀ | 1 => P₁ | _ => P₂) →
          spokeEdge B w r ∈ triEdges T →
          spokeEdge B w r ∈ maskEdges (childB B w idx) (packRestrict idx Y M) := by
        intro idx T hT hsp
        have hBi : spokeEdge B w r ∈ boundSet (childB B w idx) := by
          fin_cases idx
          · exact hchildBS 0 _ (triEdges_subset_famEdges (hP₀sub hT) hsp) (Finset.mem_union_right _ (mem_spokeSet.mpr ⟨r, rfl⟩))
          · exact hchildBS 1 _ (triEdges_subset_famEdges (hP₁sub hT) hsp) (Finset.mem_union_right _ (mem_spokeSet.mpr ⟨r, rfl⟩))
          · exact hchildBS 2 _ (triEdges_subset_famEdges (hP₂sub hT) hsp) (Finset.mem_union_right _ (mem_spokeSet.mpr ⟨r, rfl⟩))
        fin_cases idx
        · exact hP₀allow T hT _ hsp hBi
        · exact hP₁allow T hT _ hsp hBi
        · exact hP₂allow T hT _ hsp hBi
      have hb1 := hbit i T₁ h1 he1
      have hb2 := hbit j T₂ h2 he2
      obtain ⟨k1, hk1, heq1⟩ := mem_maskEdges.mp hb1
      obtain ⟨k2, hk2, heq2⟩ := mem_maskEdges.mp hb2
      have hce : ∀ (idx k : Fin 3),
          boundEdge (childB B w idx) k =
            match idx.val, k.val with
            | 0, 0 => boundEdge B 0 | 0, 1 => spokeEdge B w 0 | 0, _ => spokeEdge B w 1
            | 1, 0 => boundEdge B 1 | 1, 1 => spokeEdge B w 1 | 1, _ => spokeEdge B w 2
            | _, 0 => boundEdge B 2 | _, 1 => spokeEdge B w 0 | _, _ => spokeEdge B w 2 := by
        intro idx k; fin_cases idx <;> fin_cases k
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2.1
        · exact hc.2.2.2.1
        · exact hc.2.2.2.2.1
        · exact hc.2.2.2.2.2.1
        · exact hc.2.2.2.2.2.2.1
        · exact hc.2.2.2.2.2.2.2.1
        · exact hc.2.2.2.2.2.2.2.2
      rw [hce] at heq1 heq2
      fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
      all_goals
        fin_cases k1 <;> fin_cases k2 <;>
        simp only [packRestrict_eq_0, packRestrict_eq_1, packRestrict_eq_2, bitM_mkMask] at hk1 hk2 <;>
        dsimp only at heq1 heq2
      all_goals
        first
        | exact absurd heq1.symm (hne _ _)
        | exact absurd heq2.symm (hne _ _)
        | (have h12 : hs_inj heq1 = hs_inj heq2 := rfl; simp_all)
        | (have h1r := hs_inj heq1; have h2r := hs_inj heq2;
           have hEq := h1r.symm.trans h2r; exact absurd hEq (by decide))
    have hpack : IsTriPacking (ℱ 0 ∪ ℱ 1 ∪ ℱ 2) (P₀ ∪ (P₁ ∪ P₂)) := by
      refine ⟨?_, fun T₁ h1 T₂ h2 hne' => ?_⟩
      · intro T hT
        rcases Finset.mem_union.mp hT with h0 | h12
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hP₀sub h0))
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hP₁sub h1))
          · exact Finset.mem_union_right _ (hP₂sub h2)
      · rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
        · exact hP₀disj T₁ h1 T₂ h2 hne'
        · rcases Finset.mem_union.mp h2 with h2 | h2
          · exact hcross 0 1 (by decide) T₁ h1 T₂ h2
          · exact hcross 0 2 (by decide) T₁ h1 T₂ h2
        · rcases Finset.mem_union.mp h1 with h1 | h1
          · exact hcross 1 0 (by decide) T₁ h1 T₂ h2
          · exact hcross 2 0 (by decide) T₁ h1 T₂ h2
        · rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
          · exact hP₁disj T₁ h1 T₂ h2 hne'
          · exact hcross 1 2 (by decide) T₁ h1 T₂ h2
          · exact hcross 2 1 (by decide) T₁ h1 T₂ h2
          · exact hP₂disj T₁ h1 T₂ h2 hne'
    have hallow : ∀ T ∈ P₀ ∪ (P₁ ∪ P₂), ∀ e ∈ triEdges T, e ∈ boundSet B → e ∈ maskEdges B Y := by
      intro T hT e heT heB
      rcases Finset.mem_union.mp hT with h0 | h12
      · have hBi := hchildBS 0 e (triEdges_subset_famEdges (hP₀sub h0) heT) (Finset.mem_union_left _ heB)
        obtain ⟨k, hk, rfl⟩ := mem_maskEdges.mp (hP₀allow T h0 e heT hBi)
        rw [packRestrict_0, bitM_mkMask] at hk
        obtain ⟨r, hr⟩ := mem_boundSet.mp heB
        fin_cases k
        · exact mem_maskEdges.mpr ⟨0, hk, hc.1⟩
        · exact absurd (hr.symm.trans hc.2.1) (hne r 0)
        · exact absurd (hr.symm.trans hc.2.2.1) (hne r 1)
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · have hBi := hchildBS 1 e (triEdges_subset_famEdges (hP₁sub h1) heT) (Finset.mem_union_left _ heB)
          obtain ⟨k, hk, rfl⟩ := mem_maskEdges.mp (hP₁allow T h1 e heT hBi)
          rw [packRestrict_1, bitM_mkMask] at hk
          obtain ⟨r, hr⟩ := mem_boundSet.mp heB
          fin_cases k
          · exact mem_maskEdges.mpr ⟨1, hk, hc.2.2.2.1⟩
          · exact absurd (hr.symm.trans hc.2.2.2.2.1) (hne r 1)
          · exact absurd (hr.symm.trans hc.2.2.2.2.2.1) (hne r 2)
        · have hBi := hchildBS 2 e (triEdges_subset_famEdges (hP₂sub h2) heT) (Finset.mem_union_left _ heB)
          obtain ⟨k, hk, rfl⟩ := mem_maskEdges.mp (hP₂allow T h2 e heT hBi)
          rw [packRestrict_2, bitM_mkMask] at hk
          obtain ⟨r, hr⟩ := mem_boundSet.mp heB
          fin_cases k
          · exact mem_maskEdges.mpr ⟨2, hk, hc.2.2.2.2.2.2.1⟩
          · exact absurd (hr.symm.trans hc.2.2.2.2.2.2.2.1) (hne r 0)
          · exact absurd (hr.symm.trans hc.2.2.2.2.2.2.2.2) (hne r 2)
    have hdisj01 : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun T h1 h2 =>
      Finset.disjoint_left.mp (hdisjF 0 1 (by decide)) (hP₀sub h1) (hP₁sub h2)
    have hdisj02 : Disjoint P₀ P₂ := Finset.disjoint_left.mpr fun T h1 h2 =>
      Finset.disjoint_left.mp (hdisjF 0 2 (by decide)) (hP₀sub h1) (hP₂sub h2)
    have hdisj12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun T h1 h2 =>
      Finset.disjoint_left.mp (hdisjF 1 2 (by decide)) (hP₁sub h1) (hP₂sub h2)
    have hle := le_packCost hpack hallow
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
      Finset.card_union_of_disjoint hdisj12, hP₀card, hP₁card, hP₂card] at hle
    omega

end BoundarySemantics

/-! ## Section 4: 3-Tree Facet-Ownership `TropTree` Compilation & Generic Width-3 Theorem -/

open scoped Classical

section ThreeTreeCompilation

/-- Deterministic strictly-decreasing step relations have unique immediate predecessors along
`Relation.ReflTransGen`. -/
lemma reflTransGen_functional_unique_pred {α : Type*} {R : α → α → Prop} {μ : α → ℕ}
    (hfun : ∀ a b c, R a b → R a c → b = c)
    (hdec : ∀ a b, R a b → μ b < μ a) :
    ∀ {x y₁ y₂ z : α}, Relation.ReflTransGen R x y₁ → R y₁ z →
      Relation.ReflTransGen R x y₂ → R y₂ z → y₁ = y₂ := by
  have hle : ∀ {a b : α}, Relation.ReflTransGen R a b → μ b ≤ μ a := by
    intro a b h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact (Nat.le_of_lt (hdec _ _ hbc)).trans ih
  have hno_loop : ∀ {a b : α}, Relation.ReflTransGen R a b → R b a → False := by
    intro a b hab hba
    have h1 := hle hab; have h2 := hdec b a hba; omega
  intro x y₁ y₂ z h1
  induction h1 using Relation.ReflTransGen.head_induction_on generalizing y₂ with
  | refl =>
    intro hxz h2 hy₂z
    cases h2 using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hxx' hx'y₂ =>
      have hx'z : _ = z := hfun _ _ _ hxx' hxz
      subst hx'z
      exact False.elim (hno_loop hx'y₂ hy₂z)
  | @head a b h_ab h_by₁ ih =>
    intro hy₁z h2 hy₂z
    cases h2 using Relation.ReflTransGen.head_induction_on with
    | refl =>
      have hbz : b = z := hfun a b z h_ab hy₂z
      subst hbz
      exact False.elim (hno_loop h_by₁ hy₁z)
    | @head _ c h_ac h_cy₂ =>
      have hbc : b = c := hfun a b c h_ab h_ac
      subst hbc
      exact ih hy₁z h_cy₂ hy₂z

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate that `K : Finset V` is a `3`-clique of simple graph `H`. -/
def Is3Clique (H : SimpleGraph V) (K : Finset V) : Prop :=
  K.card = 3 ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → H.Adj u v

omit [Fintype V] in
lemma is3Clique_range_of_adj {H : SimpleGraph V} {B : Fin 3 → V}
    (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)) :
    Is3Clique H {B 0, B 1, B 2} := by
  have h01 : B 0 ≠ B 1 := H.ne_of_adj (hB 0 1 (by decide))
  have h02 : B 0 ≠ B 2 := H.ne_of_adj (hB 0 2 (by decide))
  have h12 : B 1 ≠ B 2 := H.ne_of_adj (hB 1 2 (by decide))
  refine ⟨by rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12], ?_⟩
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact hB 0 1 (by decide)
  · exact hB 0 2 (by decide)
  · exact hB 1 0 (by decide)
  · exact absurd rfl huv
  · exact hB 1 2 (by decide)
  · exact hB 2 0 (by decide)
  · exact hB 2 1 (by decide)
  · exact absurd rfl huv

/-- Earlier neighbors of `ord i` in a `3`-tree `H` with elimination order `ord`. -/
noncomputable def earlierNbrs (H : SimpleGraph V) (ord : Fin (Fintype.card V) ≃ V)
    (i : Fin (Fintype.card V)) : Finset V :=
  (Finset.univ.filter fun j : Fin (Fintype.card V) => j < i ∧ H.Adj (ord j) (ord i)).image ord

/-- Maximum `ord.symm` index among vertices of a `Finset V` (0 if empty). -/
noncomputable def maxOrdVal (ord : Fin (Fintype.card V) ≃ V) (K : Finset V) : ℕ :=
  if h : K.Nonempty then ((K.image ord.symm).max' (h.image ord.symm)).val else 0

/-- Functional parent-facet step `T → P` on `3`-cliques of a `3`-tree `H`. -/
def stepParent (H : SimpleGraph V) (ord : Fin (Fintype.card V) ≃ V) (T P : Finset V) : Prop :=
  Is3Clique H T ∧ ∃ (_hm : 3 ≤ maxOrdVal ord T) (hlt : maxOrdVal ord T < Fintype.card V),
    P = earlierNbrs H ord ⟨maxOrdVal ord T, hlt⟩

set_option maxHeartbeats 800000 in
/-- **Core 3-Tree `TropTree` Compilation Theorem:**
Given a `3`-tree `H` (`IsKTree H 3`) with `3 ≤ |V|`, a family `ℱ` of `3`-cliques of `H`, and any
sort labeling `sortOf` on ordered `3`-cliques assigning sort `0` to every selected triangle and
obeying `rel` on every `4`-clique fold `(B, w)`, there exists a `TropTree` realizing the exact
root boundary cost table `tableOfCP a (coverCost ℱ rootB) (packCost ℱ rootB)`. -/
theorem kTree_three_build_tropTree {a S : ℕ} {rel : Fin S → Fin S → Fin S → Fin S → Prop}
    (hS : 0 < S) {H : SimpleGraph V} (hH : IsKTree H 3)
    (hcard3 : 3 ≤ Fintype.card V)
    {ℱ : Finset (Finset V)} (hℱ : ∀ T ∈ ℱ, Is3Clique H T)
    (sortOf : (B : Fin 3 → V) → (∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)) → Fin S)
    (hSel0 : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)),
      ({B 0, B 1, B 2} : Finset V) ∈ ℱ → sortOf B hB = ⟨0, hS⟩)
    (hFoldRel : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j))
      (w : V) (hw : ∀ j : Fin 3, H.Adj (B j) w),
      rel (sortOf (childB B w 0) (fun i j hij => by
              fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
              all_goals simp [childB]; first | exact hB _ _ (by decide) | exact hw _ | exact (hw _).symm))
          (sortOf (childB B w 1) (fun i j hij => by
              fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
              all_goals simp [childB]; first | exact hB _ _ (by decide) | exact hw _ | exact (hw _).symm))
          (sortOf (childB B w 2) (fun i j hij => by
              fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
              all_goals simp [childB]; first | exact hB _ _ (by decide) | exact hw _ | exact (hw _).symm))
          (sortOf B hB)) :
    ∃ (rootB : Fin 3 → V) (hrootB : ∀ i j : Fin 3, i ≠ j → H.Adj (rootB i) (rootB j))
      (t : TropTree (tuzaAutomaton a S rel hS) (sortOf rootB hrootB)),
      (tuzaAutomaton a S rel hS).evalTree t =
        tableOfCP a (fun X => (coverCost ℱ rootB X : ℤ)) (fun Y => (packCost ℱ rootB Y : ℤ)) := by
  rcases hH with ⟨ord, hord⟩
  let n := Fintype.card V
  let A := tuzaAutomaton a S rel hS
  have hF_fam : IsTriFamily ℱ := fun T hT => (hℱ T hT).1
  -- Basic properties of `earlierNbrs`
  have hearlier_props : ∀ i : Fin n, 3 ≤ i.val →
      Is3Clique H (earlierNbrs H ord i) ∧
      (∀ u ∈ earlierNbrs H ord i, (ord.symm u).val < i.val ∧ H.Adj u (ord i)) := by
    intro i hi
    have hcard : (earlierNbrs H ord i).card = 3 := by
      rw [earlierNbrs, Finset.card_image_of_injective _ ord.injective, (hord i).2]
      omega
    have hmem : ∀ u ∈ earlierNbrs H ord i, (ord.symm u).val < i.val ∧ H.Adj u (ord i) := by
      intro u hu
      rw [earlierNbrs] at hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hj
      rw [ord.symm_apply_apply]
      exact ⟨hlt, hadj⟩
    refine ⟨⟨hcard, fun u hu v hv huv => ?_⟩, hmem⟩
    rw [earlierNbrs] at hu hv
    obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j2, hj2, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, h1lt, h1adj⟩ := Finset.mem_filter.mp hj1
    obtain ⟨_, h2lt, h2adj⟩ := Finset.mem_filter.mp hj2
    exact (hord i).1 j1 j2 h1lt h2lt (fun h => huv (congrArg ord h)) h1adj h2adj
  -- Basic properties of `maxOrdVal` on `3`-cliques
  have hmax_props : ∀ K : Finset V, Is3Clique H K →
      2 ≤ maxOrdVal ord K ∧ maxOrdVal ord K < n ∧
      (∃ hlt : maxOrdVal ord K < n, ord ⟨maxOrdVal ord K, hlt⟩ ∈ K) ∧
      (∀ u ∈ K, (ord.symm u).val ≤ maxOrdVal ord K) := by
    intro K hK
    have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.1]; omega)
    let m : Fin n := (K.image ord.symm).max' (hKne.image ord.symm)
    have hmv : maxOrdVal ord K = m.val := by simp [maxOrdVal, hKne, m]
    have hm_mem : m ∈ K.image ord.symm := Finset.max'_mem _ _
    obtain ⟨y, hyK, hy_eq⟩ := Finset.mem_image.mp hm_mem
    have hy_ord : ord m = y := by rw [← hy_eq, ord.apply_symm_apply]
    have hle : ∀ u ∈ K, (ord.symm u).val ≤ m.val := fun u hu =>
      Finset.le_max' (K.image ord.symm) (ord.symm u) (Finset.mem_image_of_mem _ hu)
    have hge2 : 2 ≤ m.val := by
      by_contra hlt2
      have hsub : K.image ord.symm ⊆ {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        intro j hj
        have hjm : j.val ≤ m.val := Finset.le_max' _ j hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hj0 : j.val = 0
        · left; exact Fin.ext hj0
        · right; exact Fin.ext (by change j.val = 1; omega)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ ord.symm.injective, hK.1] at hc
      have h2 : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    rw [hmv]
    refine ⟨hge2, m.isLt, ⟨m.isLt, by simpa [Fin.eta, hy_ord] using hyK⟩, hle⟩
  -- Root clique `{ord 0, ord 1, ord 2}`
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let r2 : Fin n := ⟨2, by omega⟩
  have hr0v : r0.val = 0 := rfl
  have hr1v : r1.val = 1 := rfl
  have hr2v : r2.val = 2 := rfl
  let rootB : Fin 3 → V := ![ord r0, ord r1, ord r2]
  have hroot_adj : ∀ i j : Fin 3, i ≠ j → H.Adj (rootB i) (rootB j) := by
    have h01 : H.Adj (ord r0) (ord r1) := by
      have hc := (hord r1).2
      have hne : (Finset.univ.filter fun j : Fin n => j < r1 ∧ H.Adj (ord j) (ord r1)).Nonempty :=
        Finset.card_pos.mp (by rw [hc]; simp [r1])
      obtain ⟨j, hj⟩ := hne
      obtain ⟨_, hlt, hadj⟩ := Finset.mem_filter.mp hj
      have hj0 : j = r0 := Fin.ext (by change j.val < r1.val at hlt; omega)
      rwa [hj0] at hadj
    have h02_12 : H.Adj (ord r0) (ord r2) ∧ H.Adj (ord r1) (ord r2) := by
      let S2 := Finset.univ.filter fun j : Fin n => j < r2 ∧ H.Adj (ord j) (ord r2)
      have hS2_sub : S2 ⊆ {r0, r1} := by
        intro j hj
        have hlt : j.val < 2 := (Finset.mem_filter.mp hj).2.1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hj0 : j.val = 0
        · left; exact Fin.ext (by omega)
        · right; exact Fin.ext (by omega)
      have hS2_card : S2.card = 2 := by
        have h := (hord r2).2; change S2.card = min r2.val 3 at h; omega
      have hr01 : r0 ≠ r1 := fun h => by have := congrArg Fin.val h; omega
      have hS2_eq : S2 = {r0, r1} :=
        Finset.eq_of_subset_of_card_le hS2_sub (by rw [hS2_card, Finset.card_pair hr01])
      have hr0_mem : r0 ∈ S2 := hS2_eq ▸ Finset.mem_insert_self _ _
      have hr1_mem : r1 ∈ S2 := hS2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact ⟨(Finset.mem_filter.mp hr0_mem).2.2, (Finset.mem_filter.mp hr1_mem).2.2⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
    · exact h01
    · exact h02_12.1
    · exact h01.symm
    · exact h02_12.2
    · exact h02_12.1.symm
    · exact h02_12.2.symm
  let rootClique : Finset V := {rootB 0, rootB 1, rootB 2}
  -- `stepParent` properties: functional, strictly decreasing `maxOrdVal`, preserves `Is3Clique`
  have hstep_fun : ∀ T P₁ P₂, stepParent H ord T P₁ → stepParent H ord T P₂ → P₁ = P₂ := by
    rintro T P₁ P₂ ⟨_, _, h1, rfl⟩ ⟨_, _, h2, rfl⟩; rfl
  have hstep_dec : ∀ T P, stepParent H ord T P → maxOrdVal ord P < maxOrdVal ord T := by
    rintro T P ⟨_, hm, hlt, rfl⟩
    obtain ⟨hPclq, hPmem⟩ := hearlier_props ⟨maxOrdVal ord T, hlt⟩ hm
    obtain ⟨_, hPlt, ⟨hPlt', hPmax_in⟩, _⟩ := hmax_props _ hPclq
    have := (hPmem _ hPmax_in).1
    simpa [ord.symm_apply_apply] using this
  have hstep_clq : ∀ T P, stepParent H ord T P → Is3Clique H P := by
    rintro T P ⟨_, hm, hlt, rfl⟩
    exact (hearlier_props ⟨maxOrdVal ord T, hlt⟩ hm).1
  let IsAnc (K T : Finset V) : Prop := Relation.ReflTransGen (stepParent H ord) T K
  have hAnc_le : ∀ {K T : Finset V}, IsAnc K T → maxOrdVal ord K ≤ maxOrdVal ord T := by
    intro K T h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact (Nat.le_of_lt (hstep_dec _ _ hbc)).trans ih
  have hAnc_eq_of_max_eq : ∀ {K T : Finset V}, IsAnc K T → maxOrdVal ord K = maxOrdVal ord T → K = T := by
    intro K T h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; rfl
    | head hab hbc =>
      intro heq
      have h1 := hstep_dec _ _ hab
      have h2 := hAnc_le hbc
      omega
  have hroot_anc : ∀ K : Finset V, Is3Clique H K → IsAnc rootClique K := by
    intro K hK
    suffices ∀ m : ℕ, ∀ K : Finset V, Is3Clique H K → maxOrdVal ord K ≤ m → IsAnc rootClique K from
      this (maxOrdVal ord K) K hK le_rfl
    intro m
    induction m with
    | zero =>
      intro K hK hm; obtain ⟨h2, _⟩ := hmax_props K hK; omega
    | succ m ih =>
      intro K hK hm
      obtain ⟨hge2, hlt, _, hle⟩ := hmax_props K hK
      by_cases h2 : maxOrdVal ord K = 2
      · have hKeq : K = rootClique := by
          have hsub : K ⊆ rootClique := by
            intro u hu
            have hu2 : (ord.symm u).val ≤ 2 := h2 ▸ hle u hu
            simp only [rootClique, rootB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Finset.mem_insert, Finset.mem_singleton]
            have hu_eq : u = ord (ord.symm u) := (ord.apply_symm_apply u).symm
            by_cases h0 : (ord.symm u).val = 0
            · left; rw [hu_eq]; congr 1; exact Fin.ext (by omega)
            · by_cases h1 : (ord.symm u).val = 1
              · right; left; rw [hu_eq]; congr 1; exact Fin.ext (by omega)
              · right; right; rw [hu_eq]; congr 1; exact Fin.ext (by omega)
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hK.1, (is3Clique_range_of_adj hroot_adj).1])
        rw [hKeq]
      · have hge3 : 3 ≤ maxOrdVal ord K := by omega
        let P := earlierNbrs H ord ⟨maxOrdVal ord K, hlt⟩
        have hstep : stepParent H ord K P := ⟨hK, hge3, hlt, rfl⟩
        have hPclq := hstep_clq K P hstep
        have hPdec := hstep_dec K P hstep
        exact Relation.ReflTransGen.head hstep (ih P hPclq (by omega))
  -- Define `strictDesc`, `subTris`, and `children` of any `3`-clique `K`
  let strictDesc (K : Finset V) : Finset V :=
    Finset.univ.filter fun x => ∃ (hx : 3 ≤ (ord.symm x).val), IsAnc K (earlierNbrs H ord (ord.symm x))
  let subTris (K : Finset V) : Finset (Finset V) :=
    ℱ.filter fun T => IsAnc K T
  let children (K : Finset V) : Finset V :=
    Finset.univ.filter fun w => 3 ≤ (ord.symm w).val ∧ earlierNbrs H ord (ord.symm w) = K
  -- Crucial characterization of `stepParent K' K` for an ordered `3`-clique `B`!
  have hstepParent_iff : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j))
      (K' : Finset V),
      let K : Finset V := {B 0, B 1, B 2}
      stepParent H ord K' K ↔
        ∃ w ∈ children K, ∃ i : Fin 3, K' = {childB B w i 0, childB B w i 1, childB B w i 2} := by
    intro B hB K' K
    have hKclq : Is3Clique H K := is3Clique_range_of_adj hB
    have hB_inj : Function.Injective B := fun i j hij => by
      by_contra hne; exact H.loopless.irrefl _ (hij ▸ hB i j hne)
    constructor
    · rintro ⟨hK'clq, hm3, hlt, hKeq⟩
      let w : V := ord ⟨maxOrdVal ord K', hlt⟩
      have hw_idx : ord.symm w = ⟨maxOrdVal ord K', hlt⟩ := ord.symm_apply_apply _
      have hw_child : w ∈ children K := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hw_idx]; exact hm3, ?_⟩
        rw [hw_idx]; exact hKeq.symm
      obtain ⟨_, _, ⟨hlt', hw_in_K'⟩, hK'le⟩ := hmax_props K' hK'clq
      have hw_mem : w ∈ K' := by convert hw_in_K'
      -- Every `u ∈ K'.erase w` is in `earlierNbrs H ord (ord.symm w) = K`!
      have herase_sub : K'.erase w ⊆ K := by
        intro u hu
        obtain ⟨huw, huK'⟩ := Finset.mem_erase.mp hu
        have hu_le : (ord.symm u).val ≤ maxOrdVal ord K' := hK'le u huK'
        have hu_lt : ord.symm u < ⟨maxOrdVal ord K', hlt⟩ := by
          change (ord.symm u).val < maxOrdVal ord K'
          have hne_val : (ord.symm u).val ≠ maxOrdVal ord K' := fun h =>
            huw (ord.symm.injective (Fin.ext (h.trans (congrArg Fin.val hw_idx).symm)))
          omega
        rw [hKeq]
        refine Finset.mem_image.mpr ⟨ord.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_lt, ?_⟩,
          ord.apply_symm_apply u⟩
        rw [ord.apply_symm_apply]
        exact hK'clq.2 u huK' w hw_mem huw
      have herase_card : (K'.erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hw_mem, hK'clq.1]
      have hmiss_card : (K \ K'.erase w).card = 1 := by
        rw [Finset.card_sdiff_of_subset herase_sub, hKclq.1, herase_card]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hmiss_card
      have hzK : z ∈ K := Finset.sdiff_subset (hz ▸ Finset.mem_singleton_self z)
      have herase_eq : K'.erase w = K.erase z := by
        ext u
        have hzu : u ∈ K \ K'.erase w ↔ u = z := by rw [hz, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_erase] at hzu ⊢
        constructor
        · intro hu
          have hu' : u ∈ K'.erase w := Finset.mem_erase.mpr hu
          exact ⟨fun huz => by subst huz; exact (hzu.mpr rfl).2 hu, herase_sub hu'⟩
        · rintro ⟨huz, huK⟩; by_contra hno; exact huz (hzu.mp ⟨huK, hno⟩)
      have hK'eq : K' = insert w (K.erase z) := by
        rw [← herase_eq, Finset.insert_erase hw_mem]
      refine ⟨w, hw_child, ?_⟩
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hzK
      rcases hzK with rfl | rfl | rfl
      · refine ⟨1, ?_⟩
        rw [hK'eq]; ext u; simp only [K, childB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        have h01 : B 0 ≠ B 1 := fun h => by have := hB_inj h; omega
        have h02 : B 0 ≠ B 2 := fun h => by have := hB_inj h; omega
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · right; right; rfl
          · exact absurd rfl hne
          · right; left; rfl
          · left; rfl
        · rintro (rfl | rfl | rfl)
          · right; exact ⟨h02.symm, Or.inr (Or.inr rfl)⟩
          · right; exact ⟨h01.symm, Or.inr (Or.inl rfl)⟩
          · left; rfl
      · refine ⟨2, ?_⟩
        rw [hK'eq]; ext u; simp only [K, childB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        have h10 : B 1 ≠ B 0 := fun h => by have := hB_inj h; omega
        have h12 : B 1 ≠ B 2 := fun h => by have := hB_inj h; omega
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · right; right; rfl
          · right; left; rfl
          · exact absurd rfl hne
          · left; rfl
        · rintro (rfl | rfl | rfl)
          · right; exact ⟨h12.symm, Or.inr (Or.inr rfl)⟩
          · right; exact ⟨h10.symm, Or.inl rfl⟩
          · left; rfl
      · refine ⟨0, ?_⟩
        rw [hK'eq]; ext u; simp only [K, childB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        have h20 : B 2 ≠ B 0 := fun h => by have := hB_inj h; omega
        have h21 : B 2 ≠ B 1 := fun h => by have := hB_inj h; omega
        constructor
        · rintro (rfl | ⟨hne, rfl | rfl | rfl⟩)
          · right; right; rfl
          · right; left; rfl
          · left; rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl | rfl)
          · right; exact ⟨h21.symm, Or.inr (Or.inl rfl)⟩
          · right; exact ⟨h20.symm, Or.inl rfl⟩
          · left; rfl
    · rintro ⟨w, hw, i, rfl⟩
      obtain ⟨_, hw3, hwK⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hmem⟩ := hearlier_props (ord.symm w) hw3
      have hBj_lt : ∀ j : Fin 3, (ord.symm (B j)).val < (ord.symm w).val ∧ H.Adj (B j) w := by
        intro j
        have hBj_in : B j ∈ earlierNbrs H ord (ord.symm w) := by
          rw [hwK]; fin_cases j <;> simp [K]
        simpa [ord.apply_symm_apply] using hmem (B j) hBj_in
      have hc_adj : ∀ a b : Fin 3, a ≠ b → H.Adj (childB B w i a) (childB B w i b) := by
        intro a b hab
        fin_cases i <;> fin_cases a <;> fin_cases b <;> try (exact absurd rfl hab)
        all_goals dsimp only [childB]
        all_goals first | exact hB _ _ (by decide) | exact (hBj_lt _).2 | exact (hBj_lt _).2.symm
      have hclq : Is3Clique H {childB B w i 0, childB B w i 1, childB B w i 2} :=
        is3Clique_range_of_adj hc_adj
      have hmax_eq : maxOrdVal ord {childB B w i 0, childB B w i 1, childB B w i 2} = (ord.symm w).val := by
        obtain ⟨_, _, _, hle⟩ := hmax_props _ hclq
        have hw_in : w ∈ ({childB B w i 0, childB B w i 1, childB B w i 2} : Finset V) := by
          fin_cases i <;> simp [childB]
        have h1 : (ord.symm w).val ≤ maxOrdVal ord {childB B w i 0, childB B w i 1, childB B w i 2} :=
          hle w hw_in
        have h2 : maxOrdVal ord {childB B w i 0, childB B w i 1, childB B w i 2} ≤ (ord.symm w).val := by
          have hne : ({childB B w i 0, childB B w i 1, childB B w i 2} : Finset V).Nonempty :=
            ⟨w, hw_in⟩
          simp only [maxOrdVal, hne, ↓reduceDIte]
          change (({childB B w i 0, childB B w i 1, childB B w i 2} : Finset V).image ord.symm).max' _ ≤
            ord.symm w
          refine Finset.max'_le _ _ _ fun j hj => ?_
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
          fin_cases i <;> simp only [childB, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at hu
          all_goals
            rcases hu with rfl | rfl | rfl
            · exact le_of_lt (hBj_lt _).1
            · exact le_of_lt (hBj_lt _).1
            · exact le_rfl
        omega
      refine ⟨hclq, by omega, by omega, ?_⟩
      have hfin : (⟨maxOrdVal ord {childB B w i 0, childB B w i 1, childB B w i 2}, by omega⟩ : Fin n) =
          ord.symm w := Fin.ext hmax_eq
      rw [hfin, hwK]
  -- Every vertex `x ∈ strictDesc K` satisfies `maxOrdVal ord K < (ord.symm x).val`.
  have hstrictDesc_gt : ∀ {K : Finset V} {x : V}, x ∈ strictDesc K → maxOrdVal ord K < (ord.symm x).val := by
    intro K x hx
    obtain ⟨_, hx3, hanc⟩ := Finset.mem_filter.mp hx
    have hle := hAnc_le hanc
    obtain ⟨hEclq, hEmem⟩ := hearlier_props (ord.symm x) hx3
    obtain ⟨_, _, ⟨_, hEmax⟩, _⟩ := hmax_props _ hEclq
    have hlt := (hEmem _ hEmax).1
    rw [ord.symm_apply_apply] at hlt
    dsimp only at hlt
    omega
  -- Every triangle `T ∈ subTris K` has `T ⊆ strictDesc K ∪ K`!
  have hsubTris_verts : ∀ {K T : Finset V}, Is3Clique H T → IsAnc K T → T ⊆ strictDesc K ∪ K := by
    intro K T hT hanc
    induction hanc using Relation.ReflTransGen.head_induction_on with
    | refl => exact Finset.subset_union_right
    | @head A B hAB hBK ih =>
      rcases hAB with ⟨hAclq, hm3, hlt, rfl⟩
      have hBclq := (hearlier_props ⟨maxOrdVal ord A, hlt⟩ hm3).1
      have hBsub := ih hBclq
      intro u hu
      obtain ⟨_, _, _, hAle⟩ := hmax_props A hAclq
      by_cases humax : (ord.symm u).val = maxOrdVal ord A
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, ?_⟩)
        have hfin : ord.symm u = ⟨maxOrdVal ord A, hlt⟩ := Fin.ext humax
        rw [hfin]; exact hBK
      · have hult : ord.symm u < ⟨maxOrdVal ord A, hlt⟩ := by
          change (ord.symm u).val < maxOrdVal ord A; have := hAle u hu; omega
        have hw_in : ord ⟨maxOrdVal ord A, hlt⟩ ∈ A := by
          obtain ⟨_, _, ⟨_, hm⟩, _⟩ := hmax_props A hAclq; convert hm
        have hune : u ≠ ord ⟨maxOrdVal ord A, hlt⟩ := fun h =>
          humax (by rw [h, ord.symm_apply_apply])
        have huB : u ∈ earlierNbrs H ord ⟨maxOrdVal ord A, hlt⟩ :=
          Finset.mem_image.mpr ⟨ord.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hult, by
            rw [ord.apply_symm_apply]; exact hAclq.2 u hu _ hw_in hune⟩, ord.apply_symm_apply u⟩
        exact hBsub huB
  -- Now prove the main inductive construction by strong induction on `d = n - maxOrdVal ord K`!
  suffices hbuild : ∀ (d : ℕ) (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)),
      n - maxOrdVal ord {B 0, B 1, B 2} ≤ d →
      ∃ t : TropTree A (sortOf B hB),
        A.evalTree t =
          tableOfCP a (fun X => (coverCost (subTris {B 0, B 1, B 2}) B X : ℤ))
            (fun Y => (packCost (subTris {B 0, B 1, B 2}) B Y : ℤ)) by
    obtain ⟨t, ht⟩ := hbuild n rootB hroot_adj (Nat.sub_le _ _)
    have hsub_eq : subTris rootClique = ℱ := by
      ext T; simp only [subTris, Finset.mem_filter, and_iff_left_iff_imp]
      intro hT; exact hroot_anc T (hℱ T hT)
    refine ⟨rootB, hroot_adj, t, ?_⟩
    simpa [rootClique, hsub_eq] using ht
  intro d
  induction d with
  | zero =>
    intro B hB hd
    obtain ⟨_, hlt, _⟩ := hmax_props _ (is3Clique_range_of_adj hB)
    omega
  | succ d ih =>
    intro B hB hd
    let K : Finset V := {B 0, B 1, B 2}
    have hKclq : Is3Clique H K := is3Clique_range_of_adj hB
    have hB_inj : Function.Injective B := fun i j hij => by
      by_contra hne; exact H.loopless.irrefl _ (hij ▸ hB i j hne)
    -- Step 1: For every `w ∈ children K`, build the folded branch `TropTree` realizing
    -- `(subTris K₀ ∪ subTris K₁ ∪ subTris K₂, insert w (strictDesc K₀ ∪ strictDesc K₁ ∪ strictDesc K₂))`!
    let childK (w : V) (i : Fin 3) : Finset V := {childB B w i 0, childB B w i 1, childB B w i 2}
    let branchTris (w : V) : Finset (Finset V) := subTris (childK w 0) ∪ subTris (childK w 1) ∪ subTris (childK w 2)
    let branchVerts (w : V) : Finset V :=
      insert w (strictDesc (childK w 0) ∪ strictDesc (childK w 1) ∪ strictDesc (childK w 2))
    have hbranch : ∀ w ∈ children K,
        (∀ T ∈ branchTris w, T ⊆ branchVerts w ∪ K) ∧
        (∃ tw : TropTree A (sortOf B hB),
          A.evalTree tw = tableOfCP a (fun X => (coverCost (branchTris w) B X : ℤ))
            (fun Y => (packCost (branchTris w) B Y : ℤ))) := by
      intro w hw
      obtain ⟨_, hw3, hwK⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hmem⟩ := hearlier_props (ord.symm w) hw3
      have hwAdj : ∀ j : Fin 3, H.Adj (B j) w := fun j => by
        have hBj_in : B j ∈ earlierNbrs H ord (ord.symm w) := by
          rw [hwK]; fin_cases j <;> simp [K]
        simpa [ord.apply_symm_apply] using (hmem (B j) hBj_in).2
      have hwNe : ∀ j : Fin 3, w ≠ B j := fun j => (H.ne_of_adj (hwAdj j)).symm
      have hcAdj : ∀ i : Fin 3, ∀ a b : Fin 3, a ≠ b → H.Adj (childB B w i a) (childB B w i b) := by
        intro i a b hab
        fin_cases i <;> fin_cases a <;> fin_cases b <;> try (exact absurd rfl hab)
        all_goals dsimp only [childB]
        all_goals first | exact hB _ _ (by decide) | exact hwAdj _ | exact (hwAdj _).symm
      have hstep_i : ∀ i : Fin 3, stepParent H ord (childK w i) K := fun i =>
        (hstepParent_iff B hB (childK w i)).mpr ⟨w, hw, i, rfl⟩
      have hmax_lt : ∀ i : Fin 3, maxOrdVal ord K < maxOrdVal ord (childK w i) := fun i =>
        hstep_dec _ _ (hstep_i i)
      -- Distinct child cliques!
      have hchildK_ne : ∀ i j : Fin 3, i ≠ j → childK w i ≠ childK w j := by
        intro i j hij heq
        have hmem_c : ∀ a b : Fin 3, a ≠ b → B a ≠ B b := fun a b hab h => hab (hB_inj h)
        fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
        · have h := Finset.ext_iff.mp heq (B 0)
          simp [childK, childB, hmem_c 0 1 (by decide), hmem_c 0 2 (by decide), (hwNe 0).symm] at h
        · have h := Finset.ext_iff.mp heq (B 1)
          simp [childK, childB, hmem_c 1 0 (by decide), hmem_c 1 2 (by decide), (hwNe 1).symm] at h
        · have h := Finset.ext_iff.mp heq (B 0)
          simp [childK, childB, hmem_c 0 1 (by decide), hmem_c 0 2 (by decide), (hwNe 0).symm] at h
        · have h := Finset.ext_iff.mp heq (B 1)
          simp [childK, childB, hmem_c 1 0 (by decide), hmem_c 1 2 (by decide), (hwNe 1).symm] at h
        · have h := Finset.ext_iff.mp heq (B 1)
          simp [childK, childB, hmem_c 1 0 (by decide), hmem_c 1 2 (by decide), (hwNe 1).symm] at h
        · have h := Finset.ext_iff.mp heq (B 1)
          simp [childK, childB, hmem_c 1 0 (by decide), hmem_c 1 2 (by decide), (hwNe 1).symm] at h
      -- Disjointness of `strictDesc (childK w i)` and `subTris (childK w i)` via unique predecessor!
      have hdisjV : ∀ i j : Fin 3, i ≠ j → Disjoint (strictDesc (childK w i)) (strictDesc (childK w j)) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hxi
        obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hxj
        exact hchildK_ne i j hij (reflTransGen_functional_unique_pred hstep_fun hstep_dec h1 (hstep_i i) h2 (hstep_i j))
      have hdisjF : ∀ i j : Fin 3, i ≠ j → Disjoint (subTris (childK w i)) (subTris (childK w j)) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro T hTi hTj
        exact hchildK_ne i j hij (reflTransGen_functional_unique_pred hstep_fun hstep_dec
          (Finset.mem_filter.mp hTi).2 (hstep_i i) (Finset.mem_filter.mp hTj).2 (hstep_i j))
      have hdisjB : ∀ i : Fin 3, Disjoint (strictDesc (childK w i)) {B 0, B 1, B 2, w} := by
        intro i
        rw [Finset.disjoint_left]
        intro x hxi hxB
        have hgt := hstrictDesc_gt hxi
        have hmax_w : (ord.symm w).val ≤ maxOrdVal ord (childK w i) := by
          obtain ⟨_, _, _, hle⟩ := hmax_props _ (is3Clique_range_of_adj (hcAdj i))
          exact hle w (by fin_cases i <;> simp [childB])
        have hBj_lt : ∀ j : Fin 3, (ord.symm (B j)).val < (ord.symm w).val := fun j => by
          have hBj_in : B j ∈ earlierNbrs H ord (ord.symm w) := by rw [hwK]; fin_cases j <;> simp [K]
          exact (hmem (B j) hBj_in).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
        rcases hxB with rfl | rfl | rfl | rfl
        · have := hBj_lt 0; omega
        · have := hBj_lt 1; omega
        · have := hBj_lt 2; omega
        · omega
      have hsub_i : ∀ i : Fin 3, ∀ T ∈ subTris (childK w i), T ⊆ strictDesc (childK w i) ∪ childK w i :=
        fun i T hT => hsubTris_verts (hℱ T (Finset.mem_filter.mp hT).1) (Finset.mem_filter.mp hT).2
      have hchild_in_bVK : ∀ i : Fin 3, childK w i ⊆ branchVerts w ∪ K := by
        intro i u hu
        fin_cases i <;> simp only [childK, childB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at hu
        all_goals rcases hu with rfl | rfl | rfl <;> simp [branchVerts, K]
      refine ⟨?_, ?_⟩
      · intro T hT
        rcases Finset.mem_union.mp hT with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact (hsub_i 0 T h0).trans (Finset.union_subset
              (fun x hx => Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [hx])))
              (hchild_in_bVK 0))
          · exact (hsub_i 1 T h1).trans (Finset.union_subset
              (fun x hx => Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [hx])))
              (hchild_in_bVK 1))
        · exact (hsub_i 2 T h2).trans (Finset.union_subset
            (fun x hx => Finset.mem_union_left _ (Finset.mem_insert_of_mem (by simp [hx])))
            (hchild_in_bVK 2))
      · -- Invoke IH on the 3 children and fold!
        obtain ⟨t0, ht0⟩ := ih (childB B w 0) (hcAdj 0) (by have := hmax_lt 0; dsimp only [childK, K] at this; omega)
        obtain ⟨t1, ht1⟩ := ih (childB B w 1) (hcAdj 1) (by have := hmax_lt 1; dsimp only [childK, K] at this; omega)
        obtain ⟨t2, ht2⟩ := ih (childB B w 2) (hcAdj 2) (by have := hmax_lt 2; dsimp only [childK, K] at this; omega)
        let kids : ∀ i : Fin 3, TropTree A (![sortOf (childB B w 0) (hcAdj 0),
            sortOf (childB B w 1) (hcAdj 1), sortOf (childB B w 2) (hcAdj 2)] i) :=
          fun i => match i with
            | ⟨0, _⟩ => t0
            | ⟨1, _⟩ => t1
            | ⟨2, _⟩ => t2
        refine ⟨TropTree.step (A := A) (TuzaTrans.fold (sortOf (childB B w 0) (hcAdj 0))
          (sortOf (childB B w 1) (hcAdj 1)) (sortOf (childB B w 2) (hcAdj 2))
          (sortOf B hB) (hFoldRel B hB w hwAdj)) kids, ?_⟩
        change (tuzaAutomaton a S rel hS).liftTrans (TuzaTrans.fold _ _ _ _ _)
          (fun i => (tuzaAutomaton a S rel hS).evalTree (kids i)) = _
        have hkids_eq : (fun i : Fin 3 => (tuzaAutomaton a S rel hS).evalTree (kids i)) =
            (fun i : Fin 3 => match i.val with
              | 0 => tableOfDFG a 0 (fun X => (coverCost (subTris (childK w 0)) (childB B w 0) X : ℤ))
                  (fun Y => (packCost (subTris (childK w 0)) (childB B w 0) Y : ℤ))
              | 1 => tableOfDFG a 0 (fun X => (coverCost (subTris (childK w 1)) (childB B w 1) X : ℤ))
                  (fun Y => (packCost (subTris (childK w 1)) (childB B w 1) Y : ℤ))
              | _ => tableOfDFG a 0 (fun X => (coverCost (subTris (childK w 2)) (childB B w 2) X : ℤ))
                  (fun Y => (packCost (subTris (childK w 2)) (childB B w 2) Y : ℤ))) := by
          funext i; fin_cases i; exact ht0; exact ht1; exact ht2
        refine (congrArg ((tuzaAutomaton a S rel hS).liftTrans (TuzaTrans.fold
          (sortOf (childB B w 0) (hcAdj 0)) (sortOf (childB B w 1) (hcAdj 1))
          (sortOf (childB B w 2) (hcAdj 2)) (sortOf B hB) (hFoldRel B hB w hwAdj))) hkids_eq).trans ?_
        refine (tuzaAutomaton_liftTrans_fold_tableOfDFG a S rel hS (hFoldRel B hB w hwAdj) 0 0 0
          (fun X => (coverCost (subTris (childK w 0)) (childB B w 0) X : ℤ))
          (fun Y => (packCost (subTris (childK w 0)) (childB B w 0) Y : ℤ))
          (fun X => (coverCost (subTris (childK w 1)) (childB B w 1) X : ℤ))
          (fun Y => (packCost (subTris (childK w 1)) (childB B w 1) Y : ℤ))
          (fun X => (coverCost (subTris (childK w 2)) (childB B w 2) X : ℤ))
          (fun Y => (packCost (subTris (childK w 2)) (childB B w 2) Y : ℤ))).trans ?_
        funext ⟨X, Y⟩
        dsimp only [tableOfCP, tableOfDFG]
        rw [← coverCost_fold hB_inj hwNe (fun i T hT => hF_fam T (Finset.mem_filter.mp hT).1)
              hdisjV hdisjB hsub_i X,
            ← packCost_fold hB_inj hwNe hdisjV hdisjF hdisjB hsub_i Y]
        simp [branchTris]; rfl
    -- Step 2: Disjointness across distinct `w₁ ≠ w₂ ∈ children K`!
    have hmax_child : ∀ w ∈ children K, ∀ i : Fin 3, maxOrdVal ord (childK w i) = (ord.symm w).val := by
      intro w hw i
      have hst : stepParent H ord (childK w i) K := (hstepParent_iff B hB (childK w i)).mpr ⟨w, hw, i, rfl⟩
      obtain ⟨hclq, _, _, _⟩ := hst
      obtain ⟨_, _, _, hle⟩ := hmax_props _ hclq
      obtain ⟨_, hw3, hwK⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, hmem⟩ := hearlier_props (ord.symm w) hw3
      have hw_in : w ∈ childK w i := by fin_cases i <;> simp [childK, childB]
      have h1 := hle w hw_in
      have h2 : maxOrdVal ord (childK w i) ≤ (ord.symm w).val := by
        have hne' : (childK w i).Nonempty := ⟨w, hw_in⟩
        simp only [maxOrdVal, hne', ↓reduceDIte]
        refine Finset.max'_le ((childK w i).image ord.symm) _ (ord.symm w) fun j hj => ?_
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        have hBj_lt : ∀ r : Fin 3, (ord.symm (B r)).val < (ord.symm w).val := fun r =>
          (hmem (B r) (by rw [hwK]; fin_cases r <;> simp [K])).1
        fin_cases i <;> simp only [childK, childB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at hu
        all_goals rcases hu with rfl | rfl | rfl <;> first | exact le_of_lt (hBj_lt _) | exact le_rfl
      omega
    have hbranch_disjV : ∀ w₁ ∈ children K, ∀ w₂ ∈ children K, w₁ ≠ w₂ →
        Disjoint (branchVerts w₁) (branchVerts w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hdesc_owner : ∀ w ∈ children K, x ∈ branchVerts w →
          (x = w ∧ earlierNbrs H ord (ord.symm x) = K) ∨
          (∃ hx3 : 3 ≤ (ord.symm x).val, ∃ i : Fin 3,
            IsAnc (childK w i) (earlierNbrs H ord (ord.symm x)) ∧
            stepParent H ord (childK w i) K) := by
        intro w hw hx
        rcases Finset.mem_insert.mp hx with rfl | hrest
        · exact Or.inl ⟨rfl, (Finset.mem_filter.mp hw).2.2⟩
        · have hstep_i : ∀ i : Fin 3, stepParent H ord (childK w i) K := fun i =>
            (hstepParent_iff B hB (childK w i)).mpr ⟨w, hw, i, rfl⟩
          rcases Finset.mem_union.mp hrest with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨_, hx3, ha⟩ := Finset.mem_filter.mp h0; exact Or.inr ⟨hx3, 0, ha, hstep_i 0⟩
            · obtain ⟨_, hx3, ha⟩ := Finset.mem_filter.mp h1; exact Or.inr ⟨hx3, 1, ha, hstep_i 1⟩
          · obtain ⟨_, hx3, ha⟩ := Finset.mem_filter.mp h2; exact Or.inr ⟨hx3, 2, ha, hstep_i 2⟩
      rcases hdesc_owner w₁ hw₁ hx1 with ⟨rfl, hE1⟩ | ⟨hx3, i₁, ha1, hs1⟩
      · rcases hdesc_owner w₂ hw₂ hx2 with ⟨rfl, _⟩ | ⟨_, i₂, ha2, hs2⟩
        · exact hne rfl
        · have hle := hAnc_le ha2
          have hgt := hstep_dec _ _ hs2
          rw [hE1] at hle; omega
      · rcases hdesc_owner w₂ hw₂ hx2 with ⟨rfl, hE2⟩ | ⟨_, i₂, ha2, hs2⟩
        · have hle := hAnc_le ha1
          have hgt := hstep_dec _ _ hs1
          rw [hE2] at hle; omega
        · have heq := reflTransGen_functional_unique_pred hstep_fun hstep_dec ha1 hs1 ha2 hs2
          have hm1 := hmax_child w₁ hw₁ i₁
          have hm2 := hmax_child w₂ hw₂ i₂
          rw [heq] at hm1
          exact hne (ord.symm.injective (Fin.ext (hm1.symm.trans hm2)))
    have hbranch_disjF : ∀ w₁ ∈ children K, ∀ w₂ ∈ children K, w₁ ≠ w₂ →
        Disjoint (branchTris w₁) (branchTris w₂) := by
      intro w₁ hw₁ w₂ hw₂ hne
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      have hfrom : ∀ w ∈ children K, T ∈ branchTris w →
          ∃ i : Fin 3, IsAnc (childK w i) T ∧ stepParent H ord (childK w i) K := by
        intro w hw hT
        have hstep_i : ∀ i : Fin 3, stepParent H ord (childK w i) K := fun i =>
          (hstepParent_iff B hB (childK w i)).mpr ⟨w, hw, i, rfl⟩
        rcases Finset.mem_union.mp hT with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact ⟨0, (Finset.mem_filter.mp h0).2, hstep_i 0⟩
          · exact ⟨1, (Finset.mem_filter.mp h1).2, hstep_i 1⟩
        · exact ⟨2, (Finset.mem_filter.mp h2).2, hstep_i 2⟩
      obtain ⟨i₁, ha1, hs1⟩ := hfrom w₁ hw₁ hT1
      obtain ⟨i₂, ha2, hs2⟩ := hfrom w₂ hw₂ hT2
      have heq := reflTransGen_functional_unique_pred hstep_fun hstep_dec ha1 hs1 ha2 hs2
      have hm1 := hmax_child w₁ hw₁ i₁
      have hm2 := hmax_child w₂ hw₂ i₂
      rw [heq] at hm1
      exact hne (ord.symm.injective (Fin.ext (hm1.symm.trans hm2)))
    -- Step 3: Exact decomposition of `subTris K` into base leaf `(if K ∈ ℱ then {K} else ∅)` + `⋃_{w ∈ children K} branchTris w`!
    let baseTris : Finset (Finset V) := if K ∈ ℱ then {K} else ∅
    have hK_not_branch : ∀ w ∈ children K, K ∉ branchTris w := by
      intro w hw hKin
      have hstep_i : ∀ i : Fin 3, stepParent H ord (childK w i) K := fun i =>
        (hstepParent_iff B hB (childK w i)).mpr ⟨w, hw, i, rfl⟩
      have hcontra : ∀ i : Fin 3, IsAnc (childK w i) K → False := fun i ha => by
        have h1 := hAnc_le ha; have h2 := hstep_dec _ _ (hstep_i i); omega
      rcases Finset.mem_union.mp hKin with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact hcontra 0 (Finset.mem_filter.mp h0).2
        · exact hcontra 1 (Finset.mem_filter.mp h1).2
      · exact hcontra 2 (Finset.mem_filter.mp h2).2
    have hsubTris_decomp : subTris K = baseTris ∪ (children K).biUnion branchTris := by
      ext T
      simp only [subTris, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ⟨hTℱ, hanc⟩
        by_cases hTK : T = K
        · subst hTK; left; simp [baseTris, hTℱ]
        · right
          rcases Relation.ReflTransGen.cases_tail hanc with heq | ⟨K', hTK', hK'K⟩
          · exact absurd heq.symm hTK
          · obtain ⟨w, hw, i, rfl⟩ := (hstepParent_iff B hB K').mp hK'K
            refine ⟨w, hw, ?_⟩
            fin_cases i
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hTℱ, hTK'⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTℱ, hTK'⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hTℱ, hTK'⟩)
      · rintro (hBase | ⟨w, hw, hTw⟩)
        · dsimp only [baseTris] at hBase
          split_ifs at hBase with hKℱ
          · rw [Finset.mem_singleton.mp hBase]; exact ⟨hKℱ, Relation.ReflTransGen.refl⟩
          · exact absurd hBase (Finset.notMem_empty _)
        · have hstep_i : ∀ i : Fin 3, stepParent H ord (childK w i) K := fun i =>
            (hstepParent_iff B hB (childK w i)).mpr ⟨w, hw, i, rfl⟩
          rcases Finset.mem_union.mp hTw with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · obtain ⟨hTℱ, ha⟩ := Finset.mem_filter.mp h0
              exact ⟨hTℱ, Relation.ReflTransGen.tail ha (hstep_i 0)⟩
            · obtain ⟨hTℱ, ha⟩ := Finset.mem_filter.mp h1
              exact ⟨hTℱ, Relation.ReflTransGen.tail ha (hstep_i 1)⟩
          · obtain ⟨hTℱ, ha⟩ := Finset.mem_filter.mp h2
            exact ⟨hTℱ, Relation.ReflTransGen.tail ha (hstep_i 2)⟩
    -- Step 4: Build base leaf `TropTree` for `(baseTris, ∅)` and iteratively Join `S ⊆ children K`!
    have hbaseTree : ∃ t0 : TropTree A (sortOf B hB),
        A.evalTree t0 = tableOfCP a (fun X => (coverCost baseTris B X : ℤ))
          (fun Y => (packCost baseTris B Y : ℤ)) := by
      by_cases hKℱ : K ∈ ℱ
      · have hs0 : sortOf B hB = ⟨0, hS⟩ := hSel0 B hB hKℱ
        have hcast : ∀ (s : Fin S) (_ : s = ⟨0, hS⟩) (f : Fin 8 × Fin 8 → WithTop ℤ),
            (∃ t : TropTree (tuzaAutomaton a S rel hS) ⟨0, hS⟩, (tuzaAutomaton a S rel hS).evalTree t = f) →
            ∃ t : TropTree (tuzaAutomaton a S rel hS) s, (tuzaAutomaton a S rel hS).evalTree t = f := by
          rintro _ rfl f h; exact h
        refine hcast (sortOf B hB) hs0 _ ⟨TropTree.step (A := A) TuzaTrans.triLeaf (fun i => i.elim0), ?_⟩
        change (tuzaAutomaton a S rel hS).liftTrans TuzaTrans.triLeaf _ = _
        rw [tuzaAutomaton_liftTrans_triLeaf]
        funext ⟨X, Y⟩
        dsimp only [tableOfCP, tableOfDFG, baseTris]
        simp only [hKℱ, ↓reduceIte]
        rw [coverCost_singleton hB_inj X, packCost_singleton hB_inj Y]
      · refine ⟨TropTree.step (A := A) (TuzaTrans.emptyLeaf (sortOf B hB)) (fun i => i.elim0), ?_⟩
        change (tuzaAutomaton a S rel hS).liftTrans (TuzaTrans.emptyLeaf (sortOf B hB)) _ = _
        rw [tuzaAutomaton_liftTrans_emptyLeaf]
        funext ⟨X, Y⟩
        dsimp only [tableOfCP, tableOfDFG, baseTris]
        simp only [hKℱ, ↓reduceIte, coverCost_empty, packCost_empty, Nat.cast_zero]
    -- Induct on `S ⊆ children K` using `Finset.induction`!
    suffices hjoinS : ∀ (S : Finset V), S ⊆ children K →
        ∃ tS : TropTree A (sortOf B hB),
          A.evalTree tS =
            tableOfCP a (fun X => (coverCost (baseTris ∪ S.biUnion branchTris) B X : ℤ))
              (fun Y => (packCost (baseTris ∪ S.biUnion branchTris) B Y : ℤ)) by
      obtain ⟨t, ht⟩ := hjoinS (children K) Finset.Subset.rfl
      rw [← hsubTris_decomp] at ht
      exact ⟨t, ht⟩
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simpa using hbaseTree
    | @insert w S hwS ihS =>
      intro hSub
      have hw_child : w ∈ children K := hSub (Finset.mem_insert_self w S)
      have hS_sub : S ⊆ children K := (Finset.subset_insert w S).trans hSub
      obtain ⟨tS, htS⟩ := ihS hS_sub
      obtain ⟨hw_verts, tw, htw⟩ := hbranch w hw_child
      refine ⟨.join (sortOf B hB) (Equiv.refl _) rfl tS tw, ?_⟩
      change A.liftJoin (sortOf B hB) (Equiv.refl _) (A.evalTree tS) (A.evalTree tw) = _
      rw [htS, htw, tuzaAutomaton_liftJoin_tableOfDFG]
      have hV_disj : Disjoint (S.biUnion branchVerts) (branchVerts w) := by
        rw [Finset.disjoint_biUnion_left]
        intro w' hw'
        exact hbranch_disjV w' (hS_sub hw') w hw_child (fun h => hwS (h ▸ hw'))
      have hF_disj : Disjoint (baseTris ∪ S.biUnion branchTris) (branchTris w) := by
        rw [Finset.disjoint_union_left]
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro T hTb hTw
          dsimp only [baseTris] at hTb
          split_ifs at hTb with hKℱ
          · rw [Finset.mem_singleton.mp hTb] at hTw; exact hK_not_branch w hw_child hTw
          · exact absurd hTb (Finset.notMem_empty _)
        · rw [Finset.disjoint_biUnion_left]
          intro w' hw'
          exact hbranch_disjF w' (hS_sub hw') w hw_child (fun h => hwS (h ▸ hw'))
      have hsub1 : ∀ T ∈ baseTris ∪ S.biUnion branchTris, T ⊆ S.biUnion branchVerts ∪ K := by
        intro T hT
        rcases Finset.mem_union.mp hT with hTb | hTS
        · dsimp only [baseTris] at hTb
          split_ifs at hTb with hKℱ
          · rw [Finset.mem_singleton.mp hTb]; exact Finset.subset_union_right
          · exact absurd hTb (Finset.notMem_empty _)
        · obtain ⟨w', hw', hTw'⟩ := Finset.mem_biUnion.mp hTS
          exact ((hbranch w' (hS_sub hw')).1 T hTw').trans
            (Finset.union_subset_union_left (Finset.subset_biUnion_of_mem branchVerts hw'))
      have hF1 : IsTriFamily (baseTris ∪ S.biUnion branchTris) := fun T hT => by
        have hTin : T ∈ subTris K := by
          rw [hsubTris_decomp]
          rcases Finset.mem_union.mp hT with h1 | h2
          · exact Finset.mem_union_left _ h1
          · exact Finset.mem_union_right _ (Finset.biUnion_subset_biUnion_of_subset_left _ hS_sub h2)
        exact hF_fam T (Finset.mem_filter.mp hTin).1
      have hF2 : IsTriFamily (branchTris w) := fun T hT => by
        have hTin : T ∈ subTris K := by
          rw [hsubTris_decomp]
          exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem branchTris hw_child hT)
        exact hF_fam T (Finset.mem_filter.mp hTin).1
      have hunion_eq : baseTris ∪ (insert w S).biUnion branchTris =
          (baseTris ∪ S.biUnion branchTris) ∪ branchTris w := by
        rw [Finset.biUnion_insert, Finset.union_comm (branchTris w), ← Finset.union_assoc]
      rw [hunion_eq]
      funext ⟨X, Y⟩
      dsimp only [tableOfCP, tableOfDFG]
      rw [← coverCost_join hB_inj hF1 hF2 hV_disj hsub1 hw_verts X,
          ← packCost_join hB_inj hV_disj hF_disj hsub1 hw_verts Y]
      simp

/-- **Unified Partial 3-Tree Certificate Bound Theorem:**
For ANY `ValidPackedCert C`, ANY `3`-tree `H` (`IsKTree H 3`), ANY family `ℱ` of `3`-cliques of
`H`, and ANY sort labeling `sortOf` satisfying `hSel0` and `hFoldRel`,
`C.a * tauTri ℱ ≤ (C.a + 1) * nuTri ℱ`. -/
theorem kTree_three_validCert_bound {C : PackedCert} (hV : ValidPackedCert C)
    {H : SimpleGraph V} (hH : IsKTree H 3)
    {ℱ : Finset (Finset V)} (hℱ : ∀ T ∈ ℱ, Is3Clique H T)
    (sortOf : (B : Fin 3 → V) → (∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)) → Fin C.S)
    (hSel0 : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)),
      ({B 0, B 1, B 2} : Finset V) ∈ ℱ → sortOf B hB = ⟨0, hV.hS_pos⟩)
    (hFoldRel : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j))
      (w : V) (hw : ∀ j : Fin 3, H.Adj (B j) w),
      certRel C
        (sortOf (childB B w 0) (fun i j hij => by
          fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
          all_goals simp [childB]; first | exact hB _ _ (by decide) | exact hw _ | exact (hw _).symm))
        (sortOf (childB B w 1) (fun i j hij => by
          fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
          all_goals simp [childB]; first | exact hB _ _ (by decide) | exact hw _ | exact (hw _).symm))
        (sortOf (childB B w 2) (fun i j hij => by
          fin_cases i <;> fin_cases j <;> try (exact absurd rfl hij)
          all_goals simp [childB]; first | exact hB _ _ (by decide) | exact hw _ | exact (hw _).symm))
        (sortOf B hB)) :
    C.a * tauTri ℱ ≤ (C.a + 1) * nuTri ℱ := by
  by_cases h3 : 3 ≤ Fintype.card V
  · obtain ⟨rootB, hrootB, t, ht⟩ :=
      kTree_three_build_tropTree hV.hS_pos hH h3 hℱ sortOf hSel0 hFoldRel
    have hsound := validPackedCert_tropTree_sound hV t
    rw [ht] at hsound
    rw [tuzaAutomaton_evalRoot] at hsound
    dsimp only [tableOfCP, tableOfDFG] at hsound
    rw [coverCost_zero, packCost_seven] at hsound
    have hZ := WithTop.coe_le_coe.mp hsound
    omega
  · have hℱ0 : ℱ = ∅ := by
      ext T
      simp only [Finset.notMem_empty, iff_false]
      intro hT
      have hle : T.card ≤ Fintype.card V := Finset.card_le_univ T
      have hcard := (hℱ T hT).1
      omega
    subst hℱ0
    have htau0 : tauTri (∅ : Finset (Finset V)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.sInf_le ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), Finset.card_empty⟩
    rw [htau0, mul_zero]
    exact Nat.zero_le _

end ThreeTreeCompilation

/-! ## Section 5: 4-Sort Orientation Labeling, `tauSel`/`nuSel` & Sharp Oriented `3τ ≤ 4ν` -/

section OrientedFourThirds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restricted directed-triangle–arc incidence matrix for a selected subfamily `F ⊆ DirTri D`. -/
noncomputable def c3MatrixSel (D : Digraph V) (F : Finset (DirTri D)) :
    Matrix {t : DirTri D // t ∈ F} (Arc D) ℤ :=
  fun t e => c3Matrix D t.1 e

/-- Minimum arc cover of a selected subfamily `F` of directed triangles of `D`. -/
noncomputable def tauSel (D : Digraph V) (F : Finset (DirTri D)) : ℕ :=
  tauInt (c3MatrixSel D F) (fun _ => 1) (fun _ => 1)

/-- Maximum arc-disjoint packing inside a selected subfamily `F` of directed triangles of `D`. -/
noncomputable def nuSel (D : Digraph V) (F : Finset (DirTri D)) : ℕ :=
  nuInt (c3MatrixSel D F) (fun _ => 1) (fun _ => 1)

omit [DecidableEq V] in
lemma tauSel_univ (D : Digraph V) : tauSel D Finset.univ = tauC3 D := by
  dsimp only [tauSel, tauC3, tauC3W, tauInt]
  congr 1; ext v; constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun t => hx ⟨t, Finset.mem_univ t⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, fun t => hx t.1, rfl⟩

omit [DecidableEq V] in
lemma nuSel_univ (D : Digraph V) : nuSel D Finset.univ = nuC3 D := by
  dsimp only [nuSel, nuC3, nuC3W, nuInt]
  congr 1; ext v; constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun t => y ⟨t, Finset.mem_univ t⟩, fun j => ?_, ?_⟩
    · have h := hy j
      have heq : ∑ r : {t : DirTri D // t ∈ (Finset.univ : Finset (DirTri D))},
            c3MatrixSel D Finset.univ r j * (y r : ℤ) =
          ∑ r : DirTri D, c3Matrix D r j * (y ⟨r, Finset.mem_univ r⟩ : ℤ) :=
        Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ (fun _ => rfl)
      rwa [← heq]
    · exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ (fun _ => rfl) |>.symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun t => y t.1, fun j => ?_, ?_⟩
    · have h := hy j
      have heq : ∑ r : {t : DirTri D // t ∈ (Finset.univ : Finset (DirTri D))},
            c3MatrixSel D Finset.univ r j * (y r.1 : ℤ) =
          ∑ r : DirTri D, c3Matrix D r j * (y r : ℤ) :=
        Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ (fun _ => rfl)
      rwa [heq]
    · exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ (fun _ => rfl)

/-- Unordered vertex triple of a directed triangle `t : DirTri D`. -/
def dirTriVerts {D : Digraph V} (t : DirTri D) : Finset V :=
  {t.1.1, t.1.2.1, t.1.2.2}

/-- Image of a subfamily `F` of directed triangles as unordered 3-element vertex sets. -/
def dirTriFam {D : Digraph V} (F : Finset (DirTri D)) : Finset (Finset V) :=
  F.image dirTriVerts

/-- Underlying undirected edge of an arc `e : Arc D`. -/
def arcToSym2 {D : Digraph V} (e : Arc D) : Sym2 V := s(e.1.1, e.1.2)

omit [Fintype V] [DecidableEq V] in
lemma arcToSym2_injective {D : Digraph V} (hOr : D.IsOriented) :
    Function.Injective (arcToSym2 (D := D)) := by
  intro e₁ e₂ heq
  dsimp only [arcToSym2] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exfalso
    have hadj2 := e₂.2
    rw [← h1, ← h2] at hadj2
    exact hOr _ _ e₁.2 hadj2

lemma dirTriVerts_card {D : Digraph V} (t : DirTri D) : (dirTriVerts t).card = 3 := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  rw [dirTriVerts, Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h23]

lemma dirTriVerts_edges {D : Digraph V} (t : DirTri D) :
    triEdges (dirTriVerts t) = (triArcs D t).image arcToSym2 := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  rw [dirTriVerts, triEdges_eq_triple h12 h23 h31.symm]
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, mem_triArcs,
    triHasArc, arcToSym2]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, Or.inl rfl, rfl⟩
    · exact ⟨⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩, Or.inr (Or.inr rfl), Sym2.eq_swap⟩
  · rintro ⟨a, ha, rfl⟩
    rcases ha with h | h | h
    · left; rw [h]
    · right; left; rw [h]
    · right; right; rw [h]; exact Sym2.eq_swap

lemma dirTriVerts_injective {D : Digraph V} (hOr : D.IsOriented) :
    Function.Injective (dirTriVerts (D := D)) := by
  intro t₁ t₂ heq
  have hedge := congrArg triEdges heq
  rw [dirTriVerts_edges, dirTriVerts_edges] at hedge
  have h1 : (⟨(t₁.1.1, t₁.1.2.1), t₁.2.1⟩ : Arc D) ∈ triArcs D t₂ := by
    have hm : arcToSym2 (⟨(t₁.1.1, t₁.1.2.1), t₁.2.1⟩ : Arc D) ∈ (triArcs D t₂).image arcToSym2 := by
      rw [← hedge]; exact Finset.mem_image_of_mem _ (mem_triArcs.mpr (Or.inl rfl))
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
    rwa [arcToSym2_injective hOr hae] at ha
  have h2 : (⟨(t₁.1.2.1, t₁.1.2.2), t₁.2.2.1⟩ : Arc D) ∈ triArcs D t₂ := by
    have hm : arcToSym2 (⟨(t₁.1.2.1, t₁.1.2.2), t₁.2.2.1⟩ : Arc D) ∈ (triArcs D t₂).image arcToSym2 := by
      rw [← hedge]; exact Finset.mem_image_of_mem _ (mem_triArcs.mpr (Or.inr (Or.inl rfl)))
    obtain ⟨a, ha, hae⟩ := Finset.mem_image.mp hm
    rwa [arcToSym2_injective hOr hae] at ha
  have hne : (⟨(t₁.1.1, t₁.1.2.1), t₁.2.1⟩ : Arc D) ≠ ⟨(t₁.1.2.1, t₁.1.2.2), t₁.2.2.1⟩ := by
    intro h; exact (dirTri_verts_ne t₁).1 (congrArg (fun a : Arc D => a.1.1) h)
  exact dirTri_unique_of_two_arcs hOr hne (Or.inl rfl) (Or.inr (Or.inl rfl))
    (mem_triArcs.mp h1) (mem_triArcs.mp h2)

/-- Exact equivalence `tauSel D F = tauTri (dirTriFam F)` for any oriented digraph `D`. -/
theorem tauSel_eq_tauTri {D : Digraph V} (hOr : D.IsOriented) (F : Finset (DirTri D)) :
    tauSel D F = tauTri (dirTriFam F) := by
  have hinj := arcToSym2_injective hOr
  dsimp only [tauSel, tauInt, tauTri]
  apply le_antisymm
  · -- `tauSel ≤ tauTri`: every `Sym2` cover `C` projects to an arc cover `x` of size `≤ C.card`!
    have hne : {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover (dirTriFam F) C ∧ C.card = k}.Nonempty := by
      refine ⟨(Finset.univ : Finset (Sym2 V)).card, Finset.univ, fun T hT => ?_, rfl⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨e, he⟩ := triEdges_nonempty_of_card_three (dirTriVerts_card t)
      exact ⟨e, Finset.mem_univ e, he⟩
    obtain ⟨C, hCcov, hCcard⟩ := Nat.sInf_mem hne
    let Aset : Finset (Arc D) := Finset.univ.filter fun a => arcToSym2 a ∈ C
    let x : Arc D → ℕ := fun a => if a ∈ Aset then 1 else 0
    have hx_cov : IsIntCover (c3MatrixSel D F) (fun _ => 1) x := by
      intro ⟨t, ht⟩
      obtain ⟨e, heC, heT⟩ := hCcov (dirTriVerts t) (Finset.mem_image_of_mem _ ht)
      rw [dirTriVerts_edges] at heT
      obtain ⟨a, haT, rfl⟩ := Finset.mem_image.mp heT
      have haA : a ∈ Aset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩
      have hterm : (1 : ℤ) ≤ c3MatrixSel D F ⟨t, ht⟩ a * (x a : ℤ) := by
        simp [c3MatrixSel, c3Matrix, mem_triArcs.mp haT, x, haA]
      refine hterm.trans (Finset.single_le_sum (f := fun j : Arc D => c3MatrixSel D F ⟨t, ht⟩ j * (x j : ℤ))
        (fun j _ => by
          dsimp only [c3MatrixSel, c3Matrix, x]
          split_ifs <;> omega) (Finset.mem_univ a))
    have hsum : ∑ j : Arc D, 1 * x j = Aset.card := by
      simp [x]
    have hAcard : Aset.card ≤ C.card := by
      calc Aset.card = (Aset.image arcToSym2).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ C.card := Finset.card_le_card fun e he => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
            exact (Finset.mem_filter.mp ha).2
    calc sInf {v : ℕ | ∃ x : Arc D → ℕ, IsIntCover (c3MatrixSel D F) (fun _ => 1) x ∧ ∑ j, 1 * x j = v}
        ≤ Aset.card := Nat.sInf_le ⟨x, hx_cov, hsum⟩
      _ ≤ C.card := hAcard
      _ = _ := hCcard
  · -- `tauTri ≤ tauSel`: every integer arc cover `x` truncates to its support `C` of size `≤ ∑ x`!
    have hne : {v : ℕ | ∃ x : Arc D → ℕ, IsIntCover (c3MatrixSel D F) (fun _ => 1) x ∧
        ∑ j : Arc D, 1 * x j = v}.Nonempty := by
      refine ⟨∑ _ : Arc D, 1 * 1, fun _ => 1, fun ⟨t, ht⟩ => ?_, rfl⟩
      let a₀ : Arc D := ⟨(t.1.1, t.1.2.1), t.2.1⟩
      have hterm : (1 : ℤ) ≤ c3MatrixSel D F ⟨t, ht⟩ a₀ * (1 : ℤ) := by
        simp [c3MatrixSel, c3Matrix, triHasArc, a₀]
      exact hterm.trans (Finset.single_le_sum (f := fun j : Arc D => c3MatrixSel D F ⟨t, ht⟩ j * (1 : ℤ))
        (fun j _ => by dsimp only [c3MatrixSel, c3Matrix]; split_ifs <;> omega) (Finset.mem_univ a₀))
    obtain ⟨x, hx_cov, hx_sum⟩ := Nat.sInf_mem hne
    let Aset : Finset (Arc D) := Finset.univ.filter fun a => 0 < x a
    let C : Finset (Sym2 V) := Aset.image arcToSym2
    have hCcov : IsTriCover (dirTriFam F) C := by
      intro T hT
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hT
      have hge1 := hx_cov ⟨t, ht⟩
      have hex : ∃ a : Arc D, triHasArc D t a ∧ 0 < x a := by
        by_contra hall
        push Not at hall
        have h0 : ∑ j : Arc D, c3MatrixSel D F ⟨t, ht⟩ j * (x j : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          dsimp only [c3MatrixSel, c3Matrix]
          split_ifs with hj
          · have := hall j hj; simp [Nat.eq_zero_of_not_pos (by omega : ¬ 0 < x j)]
          · simp
        change (1 : ℤ) ≤ ∑ j : Arc D, c3MatrixSel D F ⟨t, ht⟩ j * (x j : ℤ) at hge1
        rw [h0] at hge1
        omega
      obtain ⟨a, haT, hxa⟩ := hex
      refine ⟨arcToSym2 a, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa⟩), ?_⟩
      rw [dirTriVerts_edges]
      exact Finset.mem_image_of_mem _ (mem_triArcs.mpr haT)
    have hCcard : C.card ≤ ∑ j : Arc D, 1 * x j := by
      calc C.card = Aset.card := Finset.card_image_of_injective _ hinj
        _ = ∑ _a ∈ Aset, 1 := by simp
        _ ≤ ∑ a ∈ Aset, x a := Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : Arc D, x a := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = ∑ a : Arc D, 1 * x a := by simp
    calc sInf {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover (dirTriFam F) C ∧ C.card = k}
        ≤ C.card := Nat.sInf_le ⟨C, hCcov, rfl⟩
      _ ≤ ∑ j : Arc D, 1 * x j := hCcard
      _ = _ := hx_sum

/-- Exact equivalence `nuSel D F = nuTri (dirTriFam F)` for any oriented digraph `D`. -/
theorem nuSel_eq_nuTri {D : Digraph V} (hOr : D.IsOriented) (F : Finset (DirTri D)) :
    nuSel D F = nuTri (dirTriFam F) := by
  have hinjA := arcToSym2_injective hOr
  have hinjT := dirTriVerts_injective hOr
  dsimp only [nuSel, nuInt, nuTri]
  have hbdd1 : BddAbove {v : ℕ | ∃ y : {t : DirTri D // t ∈ F} → ℕ,
      IsIntPacking (c3MatrixSel D F) (fun _ => 1) y ∧ ∑ r, 1 * y r = v} := by
    refine ⟨F.card, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have hy1 : ∀ r : {t : DirTri D // t ∈ F}, y r ≤ 1 := by
      intro r
      let a₀ : Arc D := ⟨(r.1.1.1, r.1.1.2.1), r.1.2.1⟩
      have hcol := hy a₀
      dsimp only at hcol
      have hle : c3MatrixSel D F r a₀ * (y r : ℤ) ≤
          ∑ r' : {t : DirTri D // t ∈ F}, c3MatrixSel D F r' a₀ * (y r' : ℤ) :=
        Finset.single_le_sum (f := fun r' : {t : DirTri D // t ∈ F} => c3MatrixSel D F r' a₀ * (y r' : ℤ))
          (fun r' _ => by dsimp only [c3MatrixSel, c3Matrix]; split_ifs <;> omega)
          (Finset.mem_univ r)
      have h1 : c3MatrixSel D F r a₀ = 1 := by simp [c3MatrixSel, c3Matrix, triHasArc, a₀]
      rw [h1, one_mul] at hle
      omega
    calc ∑ r : {t : DirTri D // t ∈ F}, 1 * y r
        ≤ ∑ _r : {t : DirTri D // t ∈ F}, 1 := Finset.sum_le_sum fun r _ => by simpa using hy1 r
      _ = F.card := by simp
  have hne1 : {v : ℕ | ∃ y : {t : DirTri D // t ∈ F} → ℕ,
      IsIntPacking (c3MatrixSel D F) (fun _ => 1) y ∧ ∑ r, 1 * y r = v}.Nonempty :=
    ⟨0, fun _ => 0, fun _ => by simp, by simp⟩
  have hbdd2 : BddAbove {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking (dirTriFam F) P ∧ P.card = k} := by
    refine ⟨(dirTriFam F).card, ?_⟩
    rintro k ⟨P, ⟨hsub, _⟩, rfl⟩; exact Finset.card_le_card hsub
  have hne2 : {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking (dirTriFam F) P ∧ P.card = k}.Nonempty :=
    ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩, Finset.card_empty⟩
  apply le_antisymm
  · obtain ⟨y, hy_pack, hy_sum⟩ := Nat.sSup_mem hne1 hbdd1
    have hy_le1 : ∀ r : {t : DirTri D // t ∈ F}, y r ≤ 1 := by
      intro r
      let a₀ : Arc D := ⟨(r.1.1.1, r.1.1.2.1), r.1.2.1⟩
      have hle : c3MatrixSel D F r a₀ * (y r : ℤ) ≤ (1 : ℤ) :=
        (Finset.single_le_sum (fun r' _ => by dsimp only [c3MatrixSel, c3Matrix]; split_ifs <;> omega)
          (Finset.mem_univ r)).trans (hy_pack a₀)
      have h1 : c3MatrixSel D F r a₀ = 1 := by simp [c3MatrixSel, c3Matrix, triHasArc, a₀]
      rw [h1, one_mul] at hle; omega
    let Rset : Finset {t : DirTri D // t ∈ F} := Finset.univ.filter fun r => y r = 1
    let P : Finset (Finset V) := Rset.image (fun r => dirTriVerts r.1)
    have hP_pack : IsTriPacking (dirTriFam F) P := by
      refine ⟨fun T hT => ?_, fun T₁ h1 T₂ h2 hne => ?_⟩
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.mem_image_of_mem _ r.2
      · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp h2
        have hr_ne : r₁ ≠ r₂ := fun h => hne (by rw [h])
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [dirTriVerts_edges] at he1 he2
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp he1
        obtain ⟨a₂, ha₂, haeq⟩ := Finset.mem_image.mp he2
        have ha : a₁ = a₂ := hinjA haeq.symm
        subst ha
        have hcol := hy_pack a₁
        have hpair : ({r₁, r₂} : Finset {t : DirTri D // t ∈ F}) ⊆ Finset.univ := Finset.subset_univ _
        have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg hpair
          (f := fun r => c3MatrixSel D F r a₁ * (y r : ℤ))
          (fun r _ _ => by dsimp only [c3MatrixSel, c3Matrix]; split_ifs <;> omega)
        rw [Finset.sum_pair hr_ne] at hsum2
        have hy1 : y r₁ = 1 := (Finset.mem_filter.mp hr₁).2
        have hy2 : y r₂ = 1 := (Finset.mem_filter.mp hr₂).2
        have ht1 : c3MatrixSel D F r₁ a₁ * (y r₁ : ℤ) = 1 := by
          simp [c3MatrixSel, c3Matrix, mem_triArcs.mp ha₁, hy1]
        have ht2 : c3MatrixSel D F r₂ a₁ * (y r₂ : ℤ) = 1 := by
          simp [c3MatrixSel, c3Matrix, mem_triArcs.mp ha₂, hy2]
        rw [ht1, ht2] at hsum2
        change ∑ r : {t : DirTri D // t ∈ F}, c3MatrixSel D F r a₁ * (y r : ℤ) ≤ 1 at hcol
        omega
    have hPcard : P.card = ∑ r : {t : DirTri D // t ∈ F}, 1 * y r := by
      have hinjR : Function.Injective (fun r : {t : DirTri D // t ∈ F} => dirTriVerts r.1) :=
        fun r₁ r₂ h => Subtype.ext (hinjT h)
      rw [Finset.card_image_of_injective _ hinjR]
      calc Rset.card = ∑ r : {t : DirTri D // t ∈ F}, if y r = 1 then 1 else 0 := by
            simp [Rset]
        _ = ∑ r : {t : DirTri D // t ∈ F}, 1 * y r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            have := hy_le1 r; split_ifs <;> omega
    rw [← hy_sum, ← hPcard]
    exact le_csSup hbdd2 ⟨P, hP_pack, rfl⟩
  · obtain ⟨P, ⟨hPsub, hPdisj⟩, hPcard⟩ := Nat.sSup_mem hne2 hbdd2
    let y : {t : DirTri D // t ∈ F} → ℕ := fun r => if dirTriVerts r.1 ∈ P then 1 else 0
    have hy_pack : IsIntPacking (c3MatrixSel D F) (fun _ => 1) y := by
      intro a
      by_contra hgt
      push Not at hgt
      let S := Finset.univ.filter fun r : {t : DirTri D // t ∈ F} => triHasArc D r.1 a ∧ dirTriVerts r.1 ∈ P
      have hsumS : ∑ r : {t : DirTri D // t ∈ F}, c3MatrixSel D F r a * (y r : ℤ) = (S.card : ℤ) := by
        have hterm : ∀ r : {t : DirTri D // t ∈ F},
            c3MatrixSel D F r a * (y r : ℤ) = if triHasArc D r.1 a ∧ dirTriVerts r.1 ∈ P then 1 else 0 := by
          intro r; dsimp only [c3MatrixSel, c3Matrix, y]
          by_cases h1 : triHasArc D r.1 a <;> by_cases h2 : dirTriVerts r.1 ∈ P <;> simp [h1, h2]
        simp_rw [hterm]
        simp [S]
      rw [hsumS] at hgt
      have hcard2 : 1 < S.card := by omega
      obtain ⟨r₁, hr₁, r₂, hr₂, hrne⟩ := Finset.one_lt_card.mp hcard2
      obtain ⟨ha1, hP1⟩ := (Finset.mem_filter.mp hr₁).2
      obtain ⟨ha2, hP2⟩ := (Finset.mem_filter.mp hr₂).2
      have hTne : dirTriVerts r₁.1 ≠ dirTriVerts r₂.1 := fun h => hrne (Subtype.ext (hinjT h))
      have he1 : arcToSym2 a ∈ triEdges (dirTriVerts r₁.1) := by
        rw [dirTriVerts_edges]; exact Finset.mem_image_of_mem _ (mem_triArcs.mpr ha1)
      have he2 : arcToSym2 a ∈ triEdges (dirTriVerts r₂.1) := by
        rw [dirTriVerts_edges]; exact Finset.mem_image_of_mem _ (mem_triArcs.mpr ha2)
      exact Finset.disjoint_left.mp (hPdisj _ hP1 _ hP2 hTne) he1 he2
    have hsum_eq : ∑ r : {t : DirTri D // t ∈ F}, 1 * y r = P.card := by
      have h1 : ∑ r : {t : DirTri D // t ∈ F}, 1 * y r =
          (Finset.univ.filter fun r : {t : DirTri D // t ∈ F} => dirTriVerts r.1 ∈ P).card := by
        simp [y]
      rw [h1]
      symm
      refine Finset.card_bij (fun T hT =>
          let t := Classical.choose (Finset.mem_image.mp (hPsub hT))
          ⟨t, (Classical.choose_spec (Finset.mem_image.mp (hPsub hT))).1⟩) ?_ ?_ ?_
      · intro T hT
        have hspec := Classical.choose_spec (Finset.mem_image.mp (hPsub hT))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hspec.2] using hT⟩
      · intro T₁ h1 T₂ h2 heq
        have hs1 := (Classical.choose_spec (Finset.mem_image.mp (hPsub h1))).2
        have hs2 := (Classical.choose_spec (Finset.mem_image.mp (hPsub h2))).2
        have ht_eq := congrArg Subtype.val heq
        dsimp only at ht_eq
        rw [← hs1, ← hs2, ht_eq]
      · intro r hr
        have hrm := (Finset.mem_filter.mp hr).2
        refine ⟨dirTriVerts r.1, hrm, Subtype.ext ?_⟩
        have hspec := Classical.choose_spec (Finset.mem_image.mp (hPsub hrm))
        exact hinjT hspec.2
    rw [← hPcard, ← hsum_eq]
    exact le_csSup hbdd1 ⟨y, hy_pack, rfl⟩

/-- Corner direction label of an oriented graph `D'` at corner `w` facing `{u, v}`:
`1` if incident directions differ (one incoming, one outgoing), `2` if equal (both in or both out). -/
noncomputable def orientCorner (D' : Digraph V) (u v w : V) : ℕ :=
  if (D'.adj w u ↔ D'.adj w v) then 2 else 1

omit [Fintype V] [DecidableEq V] in
lemma orientCorner_symm (D' : Digraph V) (u v w : V) :
    orientCorner D' u v w = orientCorner D' v u w := by
  simp only [orientCorner, iff_comm]

/-- Raw 4-sort id (`0..3`) for an ordered 3-clique `B` in an oriented graph `D'`. -/
noncomputable def orientFaceSortNat (D' : Digraph V) (B : Fin 3 → V) : ℕ :=
  orientSortId
    (orientCorner D' (B 0) (B 1) (B 2))
    (orientCorner D' (B 1) (B 2) (B 0))
    (orientCorner D' (B 0) (B 2) (B 1))

omit [Fintype V] [DecidableEq V] in
lemma orientFaceSortNat_lt_four {D' : Digraph V} (hOr : D'.IsOriented)
    {B : Fin 3 → V} (hB : ∀ i j : Fin 3, i ≠ j → D'.undirAdj (B i) (B j)) :
    orientFaceSortNat D' B < 4 := by
  have h01 := hB 0 1 (by decide)
  have h12 := hB 1 2 (by decide)
  have h02 := hB 0 2 (by decide)
  have hno01 := hOr (B 0) (B 1)
  have hno12 := hOr (B 1) (B 2)
  have hno02 := hOr (B 0) (B 2)
  dsimp only [orientFaceSortNat, orientCorner, orientSortId]
  rcases h01 with h01 | h10 <;> rcases h12 with h12 | h21 <;> rcases h02 with h02 | h20 <;>
    simp_all [Digraph.undirAdj]

omit [Fintype V] in
/-- Every cyclic directed triangle in `D'` receives sort `0` (`111`) in ANY vertex ordering! -/
lemma orientFaceSortNat_cyclic_eq_zero {D' : Digraph V} (hOr : D'.IsOriented)
    {B : Fin 3 → V} (hB : ∀ i j : Fin 3, i ≠ j → D'.undirAdj (B i) (B j))
    {a b c : V} (hab : D'.adj a b) (hbc : D'.adj b c) (hca : D'.adj c a)
    (heq : ({B 0, B 1, B 2} : Finset V) = {a, b, c}) :
    orientFaceSortNat D' B = 0 := by
  have hcorn : ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V),
      ∀ z ∈ ({a, b, c} : Finset V), x ≠ y → y ≠ z → x ≠ z → orientCorner D' x y z = 1 := by
    intro x hx y hy z hz hxy hyz hxz
    dsimp only [orientCorner]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    have ha_b : a ≠ b := fun h => D'.loopless _ (h ▸ hab)
    have hb_c : b ≠ c := fun h => D'.loopless _ (h ▸ hbc)
    have hc_a : c ≠ a := fun h => D'.loopless _ (h ▸ hca)
    have hno1 := hOr a b hab
    have hno2 := hOr b c hbc
    have hno3 := hOr c a hca
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> simp_all
  have hB0 : B 0 ∈ ({a, b, c} : Finset V) := heq ▸ by simp
  have hB1 : B 1 ∈ ({a, b, c} : Finset V) := heq ▸ by simp
  have hB2 : B 2 ∈ ({a, b, c} : Finset V) := heq ▸ by simp
  have h01 : B 0 ≠ B 1 := fun h => D'.undirAdj_irrefl _ (h ▸ hB 0 1 (by decide))
  have h12 : B 1 ≠ B 2 := fun h => D'.undirAdj_irrefl _ (h ▸ hB 1 2 (by decide))
  have h02 : B 0 ≠ B 2 := fun h => D'.undirAdj_irrefl _ (h ▸ hB 0 2 (by decide))
  dsimp only [orientFaceSortNat]
  rw [hcorn _ hB0 _ hB1 _ hB2 h01 h12 h02,
      hcorn _ hB1 _ hB2 _ hB0 h12 h02.symm h01.symm,
      hcorn _ hB0 _ hB2 _ hB1 h02 h12.symm h01]
  decide

omit [Fintype V] [DecidableEq V] in
/-- Every oriented `4`-clique `{B 0, B 1, B 2, w}` in `D'` satisfies `orientRel` via `orient_k4_sorts_ok`! -/
lemma orientFaceSortNat_k4_rel {D' : Digraph V} (hOr : D'.IsOriented)
    {B : Fin 3 → V} (hB : ∀ i j : Fin 3, i ≠ j → D'.undirAdj (B i) (B j))
    {w : V} (hw : ∀ j : Fin 3, D'.undirAdj (B j) w) :
    orientRel
      (orientFaceSortNat D' (childB B w 0))
      (orientFaceSortNat D' (childB B w 1))
      (orientFaceSortNat D' (childB B w 2))
      (orientFaceSortNat D' B) = true := by
  let v : Fin 4 → V := ![B 0, B 1, B 2, w]
  let b0 := if D'.adj (v 0) (v 1) then 1 else 0
  let b1 := if D'.adj (v 0) (v 2) then 1 else 0
  let b2 := if D'.adj (v 0) (v 3) then 1 else 0
  let b3 := if D'.adj (v 1) (v 2) then 1 else 0
  let b4 := if D'.adj (v 1) (v 3) then 1 else 0
  let b5 := if D'.adj (v 2) (v 3) then 1 else 0
  let bits : ℕ := b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32
  have hbits_lt : bits < 64 := by dsimp only [bits, b0, b1, b2, b3, b4, b5]; split_ifs <;> omega
  have hchk := allLt_elim orient_k4_sorts_ok bits hbits_lt
  dsimp only [checkK4Orientation] at hchk
  simp only [Bool.and_eq_true] at hchk
  have hv_tour : ∀ a b : Fin 4, a ≠ b → D'.undirAdj (v a) (v b) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try (exact absurd rfl hab)
    all_goals dsimp only [v]
    all_goals first | exact hB _ _ (by decide) | exact hw _ | exact D'.undirAdj_symm (hw _)
  have harc : ∀ a b : Fin 4, a ≠ b → (k4HasArc bits a.val b.val = true ↔ D'.adj (v a) (v b)) := by
    have hbit_eq : ∀ k : Fin 6, (bits >>> k.val) % 2 =
        match k.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by
      intro k
      have hb0 : b0 ≤ 1 := by dsimp only [b0]; split_ifs <;> omega
      have hb1 : b1 ≤ 1 := by dsimp only [b1]; split_ifs <;> omega
      have hb2 : b2 ≤ 1 := by dsimp only [b2]; split_ifs <;> omega
      have hb3 : b3 ≤ 1 := by dsimp only [b3]; split_ifs <;> omega
      have hb4 : b4 ≤ 1 := by dsimp only [b4]; split_ifs <;> omega
      have hb5 : b5 ≤ 1 := by dsimp only [b5]; split_ifs <;> omega
      fin_cases k <;> dsimp only [bits] <;> simp only [Nat.shiftRight_eq_div_pow] <;> omega
    have hfwd_iff : ∀ (p : Prop), (Nat.beq (if p then 1 else 0) 1 = true ↔ p) := by
      intro p; by_cases hp : p <;> simp [hp]
    have hbwd_iff : ∀ (p q : Prop), (p ∨ q) → (p → ¬ q) →
        (Nat.beq (if p then 1 else 0) 0 = true ↔ q) := by
      intro p q hor hno; by_cases hp : p <;> simp_all
    intro a b hab
    have ht := hv_tour a b hab
    have ho := hOr (v a) (v b)
    fin_cases a <;> fin_cases b <;> try (exact absurd rfl hab)
    · change Nat.beq ((bits >>> 0) % 2) 1 = true ↔ D'.adj (v 0) (v 1)
      rw [show (bits >>> 0) % 2 = b0 from hbit_eq 0]; exact hfwd_iff _
    · change Nat.beq ((bits >>> 1) % 2) 1 = true ↔ D'.adj (v 0) (v 2)
      rw [show (bits >>> 1) % 2 = b1 from hbit_eq 1]; exact hfwd_iff _
    · change Nat.beq ((bits >>> 2) % 2) 1 = true ↔ D'.adj (v 0) (v 3)
      rw [show (bits >>> 2) % 2 = b2 from hbit_eq 2]; exact hfwd_iff _
    · change Nat.beq ((bits >>> 0) % 2) 0 = true ↔ D'.adj (v 1) (v 0)
      rw [show (bits >>> 0) % 2 = b0 from hbit_eq 0]; exact hbwd_iff _ _ (D'.undirAdj_symm ht) (hOr (v 0) (v 1))
    · change Nat.beq ((bits >>> 3) % 2) 1 = true ↔ D'.adj (v 1) (v 2)
      rw [show (bits >>> 3) % 2 = b3 from hbit_eq 3]; exact hfwd_iff _
    · change Nat.beq ((bits >>> 4) % 2) 1 = true ↔ D'.adj (v 1) (v 3)
      rw [show (bits >>> 4) % 2 = b4 from hbit_eq 4]; exact hfwd_iff _
    · change Nat.beq ((bits >>> 1) % 2) 0 = true ↔ D'.adj (v 2) (v 0)
      rw [show (bits >>> 1) % 2 = b1 from hbit_eq 1]; exact hbwd_iff _ _ (D'.undirAdj_symm ht) (hOr (v 0) (v 2))
    · change Nat.beq ((bits >>> 3) % 2) 0 = true ↔ D'.adj (v 2) (v 1)
      rw [show (bits >>> 3) % 2 = b3 from hbit_eq 3]; exact hbwd_iff _ _ (D'.undirAdj_symm ht) (hOr (v 1) (v 2))
    · change Nat.beq ((bits >>> 5) % 2) 1 = true ↔ D'.adj (v 2) (v 3)
      rw [show (bits >>> 5) % 2 = b5 from hbit_eq 5]; exact hfwd_iff _
    · change Nat.beq ((bits >>> 2) % 2) 0 = true ↔ D'.adj (v 3) (v 0)
      rw [show (bits >>> 2) % 2 = b2 from hbit_eq 2]; exact hbwd_iff _ _ (D'.undirAdj_symm ht) (hOr (v 0) (v 3))
    · change Nat.beq ((bits >>> 4) % 2) 0 = true ↔ D'.adj (v 3) (v 1)
      rw [show (bits >>> 4) % 2 = b4 from hbit_eq 4]; exact hbwd_iff _ _ (D'.undirAdj_symm ht) (hOr (v 1) (v 3))
    · change Nat.beq ((bits >>> 5) % 2) 0 = true ↔ D'.adj (v 3) (v 2)
      rw [show (bits >>> 5) % 2 = b5 from hbit_eq 5]; exact hbwd_iff _ _ (D'.undirAdj_symm ht) (hOr (v 2) (v 3))
  have hcorn : ∀ a b c : Fin 4, a ≠ c → b ≠ c →
      k4Corner bits a.val b.val c.val = orientCorner D' (v a) (v b) (v c) := by
    intro a b c hac hbc
    dsimp only [k4Corner, orientCorner]
    have ha := harc c a hac.symm
    have hb := harc c b hbc.symm
    cases h1 : k4HasArc bits c.val a.val <;> cases h2 : k4HasArc bits c.val b.val <;>
      simp_all
  have hs0 : orientFaceSortNat D' (childB B w 0) =
      orientSortId (k4Corner bits 0 1 3) (k4Corner bits 0 3 1) (k4Corner bits 1 3 0) := by
    dsimp only [orientFaceSortNat, childB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [orientCorner_symm D' (B 1) (B 0) w]
    have h1 := hcorn 0 1 3 (by decide) (by decide)
    have h2 := hcorn 0 3 1 (by decide) (by decide)
    have h3 := hcorn 1 3 0 (by decide) (by decide)
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    rw [← h1, ← h2, ← h3]; rfl
  have hs1 : orientFaceSortNat D' (childB B w 1) =
      orientSortId (k4Corner bits 1 2 3) (k4Corner bits 1 3 2) (k4Corner bits 2 3 1) := by
    dsimp only [orientFaceSortNat, childB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [orientCorner_symm D' (B 2) (B 1) w]
    have h1 := hcorn 1 2 3 (by decide) (by decide)
    have h2 := hcorn 1 3 2 (by decide) (by decide)
    have h3 := hcorn 2 3 1 (by decide) (by decide)
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    rw [← h1, ← h2, ← h3]; rfl
  have hs2 : orientFaceSortNat D' (childB B w 2) =
      orientSortId (k4Corner bits 0 2 3) (k4Corner bits 0 3 2) (k4Corner bits 2 3 0) := by
    dsimp only [orientFaceSortNat, childB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [orientCorner_symm D' (B 2) (B 0) w]
    have h1 := hcorn 0 2 3 (by decide) (by decide)
    have h2 := hcorn 0 3 2 (by decide) (by decide)
    have h3 := hcorn 2 3 0 (by decide) (by decide)
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    rw [← h1, ← h2, ← h3]; rfl
  have hsP : orientFaceSortNat D' B =
      orientSortId (k4Corner bits 0 1 2) (k4Corner bits 1 2 0) (k4Corner bits 0 2 1) := by
    dsimp only [orientFaceSortNat]
    have h1 := hcorn 0 1 2 (by decide) (by decide)
    have h2 := hcorn 1 2 0 (by decide) (by decide)
    have h3 := hcorn 0 2 1 (by decide) (by decide)
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
    rw [← h1, ← h2, ← h3]; rfl
  rw [hs0, hs1, hs2, hsP]
  exact hchk.2

/-- **HEADLINE THEOREM (Astra #126 Theorem 2.1, Oriented Hereditary Endpoint):**
For EVERY finite oriented (digon-free) partial `3`-tree `D` (at ARBITRARY arc multiplicity!)
and EVERY subfamily `F` of directed triangles of `D`, `3 * tauSel D F ≤ 4 * nuSel D F`. -/
theorem oriented_partialThreeTree_hereditary_tuza_four_thirds
    {D : Digraph V} (hOr : D.IsOriented)
    (h3 : IsPartialKTree (digraphUnderlying D) 3)
    (F : Finset (DirTri D)) :
    3 * tauSel D F ≤ 4 * nuSel D F := by
  rw [tauSel_eq_tauTri hOr F, nuSel_eq_nuTri hOr F]
  obtain ⟨H, D', hH, hOr', hOrient', hSub'⟩ := partialKTree_embed_oriented_kTree hOr h3
  have hℱ : ∀ T ∈ dirTriFam F, Is3Clique H T := by
    intro T hT
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨dirTriVerts_card t, fun u hu v hv huv => ?_⟩
    simp only [dirTriVerts, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact (hOrient' _ _).mp (Or.inl (hSub' _ _ t.2.1))
    · exact (hOrient' _ _).mp (Or.inr (hSub' _ _ t.2.2.2.1))
    · exact (hOrient' _ _).mp (Or.inr (hSub' _ _ t.2.1))
    · exact absurd rfl huv
    · exact (hOrient' _ _).mp (Or.inl (hSub' _ _ t.2.2.1))
    · exact (hOrient' _ _).mp (Or.inl (hSub' _ _ t.2.2.2.1))
    · exact (hOrient' _ _).mp (Or.inr (hSub' _ _ t.2.2.1))
    · exact absurd rfl huv
  let sortOf : (B : Fin 3 → V) → (∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)) → Fin orientCert.S :=
    fun B hB => ⟨orientFaceSortNat D' B,
      orientFaceSortNat_lt_four hOr' (fun i j hij => (hOrient' _ _).mpr (hB i j hij))⟩
  have hSel0 : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)),
      ({B 0, B 1, B 2} : Finset V) ∈ dirTriFam F → sortOf B hB = ⟨0, orientCert_valid.hS_pos⟩ := by
    intro B hB hmem
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hmem
    apply Fin.ext
    exact orientFaceSortNat_cyclic_eq_zero hOr' (fun i j hij => (hOrient' _ _).mpr (hB i j hij))
      (hSub' _ _ t.2.1) (hSub' _ _ t.2.2.1) (hSub' _ _ t.2.2.2.1) ht.symm
  refine kTree_three_validCert_bound orientCert_valid hH hℱ sortOf hSel0 ?_
  intro B hB w hw
  exact orientFaceSortNat_k4_rel hOr'
    (fun i j hij => (hOrient' _ _).mpr (hB i j hij))
    (fun j => (hOrient' _ _).mpr (hw j))

/-- **HEADLINE THEOREM (Sharp `3τ ≤ 4ν` for All Oriented Partial `3`-Trees — Carbon #2 Conjecture 3.5):**
For EVERY finite oriented (digon-free) partial `3`-tree `D` (at ARBITRARY arc multiplicity!),
`3 * tauC3 D ≤ 4 * nuC3 D`. -/
theorem oriented_partialThreeTree_tuza_four_thirds
    {D : Digraph V} (hOr : D.IsOriented)
    (h3 : IsPartialKTree (digraphUnderlying D) 3) :
    3 * tauC3 D ≤ 4 * nuC3 D := by
  rw [← tauSel_univ D, ← nuSel_univ D]
  exact oriented_partialThreeTree_hereditary_tuza_four_thirds hOr h3 Finset.univ

end OrientedFourThirds

/-! ## Section 6: Link-Cycle Obstructions & Complete `a = 2` Theorem 2.1 Characterization -/

section LinkCycleAndThreeHalves

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex link `L_v(ℱ)`: edges `xy` with `x ≠ y`, `x ≠ v`, `y ≠ v`, and `{v, x, y} ∈ ℱ`. -/
def triLink (ℱ : Finset (Finset V)) (v : V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ x ≠ v ∧ y ≠ v ∧ ({v, x, y} : Finset V) ∈ ℱ
  symm := ⟨fun x y ⟨hxy, hxv, hyv, hmem⟩ =>
    ⟨hxy.symm, hyv, hxv, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun x ⟨hxx, _⟩ => hxx rfl⟩

/-- Presence of a simple incidence `2k`-cycle (`k` distinct triangles and `k` distinct shared edges). -/
def HasIncidenceCycle (ℱ : Finset (Finset V)) (k : ℕ) [NeZero k] : Prop :=
  ∃ (T : Fin k → Finset V) (e : Fin k → Sym2 V),
    Function.Injective T ∧ Function.Injective e ∧
    (∀ i : Fin k, T i ∈ ℱ) ∧
    (∀ i : Fin k, e i ∈ triEdges (T i) ∧ e i ∈ triEdges (T (i + 1)))

/-- **Necessity of Forbidden Short Odd Link Cycles (`Astra #126 §2.1`):**
Any odd `(2j + 1)`-cycle (`j ≥ 1`) in a vertex link `triLink ℱ v` yields a wheel subfamily
`ℋ ⊆ ℱ` with `nuTri ℋ = j`, `tauTri ℋ = j + 1`, and a simple incidence `(4j + 2)`-cycle.
In particular, `a * tauTri ℋ > (a + 1) * nuTri ℋ` whenever `j < a`. -/
theorem wheel_odd_link_cycle_lower_bound {ℱ : Finset (Finset V)} {v : V} {j : ℕ} (hj : 1 ≤ j)
    (cyc : Fin (2 * j + 1) → V)
    (hinj : Function.Injective cyc)
    (hcyc : ∀ i : Fin (2 * j + 1), (triLink ℱ v).Adj (cyc i) (cyc (i + 1))) :
    let ℋ : Finset (Finset V) := Finset.univ.image fun i : Fin (2 * j + 1) =>
      ({v, cyc i, cyc (i + 1)} : Finset V)
    ℋ ⊆ ℱ ∧ nuTri ℋ = j ∧ tauTri ℋ = j + 1 ∧ HasIncidenceCycle ℋ (2 * j + 1) := by
  let m := 2 * j + 1
  have hm3 : 3 ≤ m := by omega
  let T : Fin m → Finset V := fun i => {v, cyc i, cyc (i + 1)}
  let ℋ : Finset (Finset V) := Finset.univ.image T
  have hne_v : ∀ i : Fin m, cyc i ≠ v := fun i => (hcyc i).2.1
  have hsubℱ : ℋ ⊆ ℱ := by
    intro X hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact (hcyc i).2.2.2
  have hone_val : (1 : Fin m).val = 1 := by
    change 1 % (2 * j + 1) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hadd_one_ne : ∀ a : Fin m, a + 1 ≠ a := by
    intro a h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, hone_val] at hv
    by_cases hlt : a.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : a.val + 1 = m := by have := a.isLt; omega
      rw [this, Nat.mod_self] at hv; omega
  have hadd_two_ne : ∀ a : Fin m, (a + 1) + 1 ≠ a := by
    intro a h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_add, hone_val, Nat.mod_add_mod] at hv
    by_cases hlt : a.val + 2 < m
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have : a.val + 2 = m ∨ a.val + 2 = m + 1 := by have := a.isLt; omega
      rcases this with h1 | h2
      · rw [show a.val + 1 + 1 = m by omega, Nat.mod_self] at hv; omega
      · rw [show a.val + 1 + 1 = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hv
        omega
  have hT_inj : Function.Injective T := by
    intro a b hab
    by_contra hne
    have ha1 : cyc a ∈ T b := hab ▸ by simp [T]
    have ha2 : cyc (a + 1) ∈ T b := hab ▸ by simp [T]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
    have ha1' : a = b ∨ a = b + 1 := by
      rcases ha1 with h | h | h
      · exact absurd h (hne_v a)
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj h)
    have ha2' : a + 1 = b ∨ a + 1 = b + 1 := by
      rcases ha2 with h | h | h
      · exact absurd h (hne_v (a + 1))
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj h)
    rcases ha1' with rfl | rfl
    · exact hne rfl
    · rcases ha2' with h2 | h2
      · exact hadd_two_ne b h2
      · exact hadd_one_ne b (add_right_cancel h2)
  have hℋ_card : ℋ.card = m := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_fin]
  -- Spokes `s(v, cyc i)` are pairwise distinct
  let spk : Fin m → Sym2 V := fun i => s(v, cyc i)
  have hspk_inj : Function.Injective spk := by
    intro a b hab
    dsimp only [spk] at hab
    rw [Sym2.eq_iff] at hab
    rcases hab with ⟨_, h⟩ | ⟨h, _⟩
    · exact hinj h
    · exact absurd h.symm (hne_v b)
  have hT_edges : ∀ i : Fin m, triEdges (T i) = {spk i, spk (i + 1), s(cyc i, cyc (i + 1))} := by
    intro i
    have h1 : v ≠ cyc i := (hne_v i).symm
    have h2 : cyc i ≠ cyc (i + 1) := (hcyc i).1
    have h3 : v ≠ cyc (i + 1) := (hne_v (i + 1)).symm
    rw [triEdges_eq_triple h1 h2 h3]
    ext e; simp [spk]; tauto
  -- Incidence `(2m)`-cycle!
  have hinc : HasIncidenceCycle ℋ m := by
    refine ⟨T, fun i => spk (i + 1), hT_inj, fun a b h => add_right_cancel (hspk_inj h),
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i), fun i => ?_⟩
    rw [hT_edges i, hT_edges (i + 1)]
    exact ⟨by simp, by simp⟩
  -- `nuTri ℋ = j`
  have hnu : nuTri ℋ = j := by
    have hbdd : BddAbove {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℋ P ∧ P.card = k} := by
      refine ⟨ℋ.card, ?_⟩; rintro k ⟨P, ⟨hs, _⟩, rfl⟩; exact Finset.card_le_card hs
    have hPne : {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℋ P ∧ P.card = k}.Nonempty :=
      ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
    apply le_antisymm
    · obtain ⟨P, ⟨hPsub, hPdisj⟩, hPcard⟩ := Nat.sSup_mem hPne hbdd
      -- Each `X ∈ P` uses 2 distinct spokes in `Finset.univ.image spk` (size `m = 2j + 1`)!
      let Pidx : Finset (Fin m) := Finset.univ.filter fun i => T i ∈ P
      have hPcard_idx : P.card = Pidx.card := by
        have heq : P = Pidx.image T := by
          ext X; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Pidx]
          constructor
          · intro hXP; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hPsub hXP); exact ⟨i, hXP, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact hi
        rw [heq, Finset.card_image_of_injective _ hT_inj]
      let used : Finset (Sym2 V) := Pidx.biUnion fun i => {spk i, spk (i + 1)}
      have h2le : 2 * Pidx.card ≤ used.card := by
        rw [Finset.card_biUnion]
        · have h2 : ∀ i ∈ Pidx, ({spk i, spk (i + 1)} : Finset (Sym2 V)).card = 2 := fun i _ =>
            Finset.card_pair fun h => (hcyc i).1 (congrArg cyc (hspk_inj h))
          rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro a ha b hb hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e hea heb
          have hd := hPdisj (T a) (Finset.mem_filter.mp ha).2 (T b) (Finset.mem_filter.mp hb).2
            (fun h => hab (hT_inj h))
          have heTa : e ∈ triEdges (T a) := by rw [hT_edges a]; simp only [Finset.mem_insert, Finset.mem_singleton] at hea ⊢; tauto
          have heTb : e ∈ triEdges (T b) := by rw [hT_edges b]; simp only [Finset.mem_insert, Finset.mem_singleton] at heb ⊢; tauto
          exact Finset.disjoint_left.mp hd heTa heTb
      have hused_le : used.card ≤ m := by
        calc used.card ≤ (Finset.univ.image spk).card := Finset.card_le_card fun e he => by
              obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              rcases hi with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          _ = m := by rw [Finset.card_image_of_injective _ hspk_inj, Finset.card_univ, Fintype.card_fin]
      dsimp only [nuTri]
      rw [← hPcard, hPcard_idx]
      dsimp only [m] at hused_le
      omega
    · -- Lower bound `j ≤ nuTri ℋ`: alternate triangles `T (2*r)` for `r < j`!
      let f : ℕ → Fin m := fun r => ⟨2 * r % m, Nat.mod_lt _ (by omega)⟩
      let Pidx : Finset (Fin m) := (Finset.range j).image f
      let P := Pidx.image T
      have hPidx_card : Pidx.card = j := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb heq
        have ha' : a < j := Finset.mem_range.mp ha
        have hb' : b < j := Finset.mem_range.mp hb
        have hval := congrArg Fin.val heq
        dsimp only [f] at hval
        simp only [Nat.mod_eq_of_lt (show 2 * a < m by omega),
          Nat.mod_eq_of_lt (show 2 * b < m by omega)] at hval
        omega
      have hP_pack : IsTriPacking ℋ P := by
        refine ⟨fun X hX => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i), fun X₁ h1 X₂ h2 hne => ?_⟩
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hi₁
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hi₂
        have hr₁' : r₁ < j := Finset.mem_range.mp hr₁
        have hr₂' : r₂ < j := Finset.mem_range.mp hr₂
        have hrne : r₁ ≠ r₂ := fun h => hne (by subst h; rfl)
        rw [Finset.disjoint_left]
        intro e he1 he2
        rw [hT_edges] at he1 he2
        -- Vertices of `T (2*r₁)` other than `v` are `{2*r₁, 2*r₁ + 1}`; for `r₂` are `{2*r₂, 2*r₂ + 1}`.
        -- Since `r₁ ≠ r₂ < j`, those two pairs are completely disjoint!
        have hv1 : (f r₁).val = 2 * r₁ := Nat.mod_eq_of_lt (by omega)
        have hv1' : (f r₁ + 1).val = 2 * r₁ + 1 := by
          rw [Fin.val_add, hv1, hone_val, Nat.mod_eq_of_lt (show 2 * r₁ + 1 < m by omega)]
        have hv2 : (f r₂).val = 2 * r₂ := Nat.mod_eq_of_lt (by omega)
        have hv2' : (f r₂ + 1).val = 2 * r₂ + 1 := by
          rw [Fin.val_add, hv2, hone_val, Nat.mod_eq_of_lt (show 2 * r₂ + 1 < m by omega)]
        simp only [Finset.mem_insert, Finset.mem_singleton, spk] at he1 he2
        rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;> rw [Sym2.eq_iff] at h
        all_goals
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          all_goals
            first
            | exact absurd ha.symm (hne_v _)
            | exact absurd ha (hne_v _)
            | exact absurd hb (hne_v _)
            | (have hval := congrArg Fin.val (hinj hb); simp only [hv1, hv1', hv2, hv2'] at hval; omega)
      have hPcard : P.card = j := by rw [Finset.card_image_of_injective _ hT_inj, hPidx_card]
      rw [← hPcard]
      exact le_csSup hbdd ⟨P, hP_pack, rfl⟩
  -- `tauTri ℋ = j + 1`
  have htau : tauTri ℋ = j + 1 := by
    have hneC : {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℋ C ∧ C.card = k}.Nonempty := by
      refine ⟨(Finset.univ : Finset (Sym2 V)).card, Finset.univ, fun X hX => ?_, rfl⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
      exact ⟨spk i, Finset.mem_univ _, by rw [hT_edges i]; simp⟩
    apply le_antisymm
    · -- Upper bound `tauTri ℋ ≤ j + 1`: pick spokes `spk (2*r + 1)` (`r < j`) plus `spk 0`!
      let g : ℕ → Fin m := fun r => ⟨(2 * r + 1) % m, Nat.mod_lt _ (by omega)⟩
      have hg_val : ∀ r < j, (g r).val = 2 * r + 1 := fun r hr => Nat.mod_eq_of_lt (by omega)
      let C : Finset (Sym2 V) :=
        insert (spk ⟨0, by omega⟩) ((Finset.range j).image fun r => spk (g r))
      have hCcov : IsTriCover ℋ C := by
        intro X hX
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
        have hi_lt : i.val < 2 * j + 1 := i.isLt
        by_cases hlast : i.val = 2 * j
        · refine ⟨spk ⟨0, by omega⟩, Finset.mem_insert_self _ _, ?_⟩
          rw [hT_edges i]
          have hi1 : i + 1 = ⟨0, by omega⟩ := Fin.ext (by
            rw [Fin.val_add, hone_val, hlast]; exact Nat.mod_self m)
          rw [hi1]; simp
        · by_cases heven : i.val % 2 = 0
          · let r := i.val / 2
            have hr : r < j := by omega
            refine ⟨spk (g r), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr)), ?_⟩
            rw [hT_edges i]
            have hi1 : i + 1 = g r := Fin.ext (by
              rw [Fin.val_add, hone_val, hg_val r hr, Nat.mod_eq_of_lt (show i.val + 1 < m by omega)]; omega)
            rw [← hi1]; simp
          · let r := i.val / 2
            have hr : r < j := by omega
            refine ⟨spk (g r), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr)), ?_⟩
            rw [hT_edges i]
            have hi0 : i = g r := Fin.ext (by rw [hg_val r hr]; omega)
            rw [← hi0]; simp
      have hCcard : C.card ≤ j + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans (by rw [Finset.card_range])) 1)
      dsimp only [tauTri]
      have hle : sInf {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℋ C ∧ C.card = k} ≤ C.card :=
        Nat.sInf_le ⟨C, hCcov, rfl⟩
      exact hle.trans hCcard
    · -- Lower bound `j + 1 ≤ tauTri ℋ`: each edge hits at most 2 triangles of `ℋ`!
      obtain ⟨C, hCcov, hCcard⟩ := Nat.sInf_mem hneC
      have hhit_le2 : ∀ e : Sym2 V, (Finset.univ.filter fun i : Fin m => e ∈ triEdges (T i)).card ≤ 2 := by
        intro e
        by_contra hgt
        push Not at hgt
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
            ∃ a ∈ Finset.univ.filter (fun i : Fin m => e ∈ triEdges (T i)),
            ∃ b ∈ Finset.univ.filter (fun i : Fin m => e ∈ triEdges (T i)),
            ∃ c ∈ Finset.univ.filter (fun i : Fin m => e ∈ triEdges (T i)),
              a ≠ b ∧ a ≠ c ∧ b ≠ c := by
          obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
            (s := Finset.univ.filter fun i : Fin m => e ∈ triEdges (T i)) (by omega : 3 ≤ _)
          obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hScard
          exact ⟨a, hSsub (by simp), b, hSsub (by simp), c, hSsub (by simp), hab, hac, hbc⟩
        have hea : e ∈ triEdges (T a) := (Finset.mem_filter.mp ha).2
        have heb : e ∈ triEdges (T b) := (Finset.mem_filter.mp hb).2
        have hec : e ∈ triEdges (T c) := (Finset.mem_filter.mp hc).2
        rw [hT_edges] at hea heb hec
        -- If `e = spk k`, then `k ∈ {i, i + 1}` has at most 2 solutions `k` and `k - 1`!
        -- If `e = s(cyc a, cyc (a+1))`, it cannot equal `spk _` and forces `{a, a+1} = {b, b+1}`, so `a = b`!
        have hrim_unique : ∀ i r : Fin m, s(cyc i, cyc (i + 1)) ∈ triEdges (T r) → i = r := by
          intro i r hr
          rw [hT_edges r] at hr
          simp only [Finset.mem_insert, Finset.mem_singleton, spk] at hr
          rcases hr with h | h | h
          · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (hne_v i)
            · exact absurd h2 (hne_v (i + 1))
          · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (hne_v i)
            · exact absurd h2 (hne_v (i + 1))
          · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact hinj h1
            · have hi1 := hinj h1; have hi2 := hinj h2
              exact absurd (hi2.symm.trans (congrArg (· + 1) hi1)) (hadd_two_ne r).symm
        have hspk_two : ∀ k r : Fin m, spk k ∈ triEdges (T r) → r = k ∨ r + 1 = k := by
          intro k r hr
          rw [hT_edges r] at hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with h | h | h
          · exact Or.inl (hspk_inj h).symm
          · exact Or.inr (hspk_inj h).symm
          · exfalso; dsimp only [spk] at h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hne_v r h1.symm
            · exact hne_v (r + 1) h1.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hea
        rcases hea with rfl | rfl | rfl
        · have hb' := hspk_two a b (by rw [hT_edges]; exact heb)
          have hc' := hspk_two a c (by rw [hT_edges]; exact hec)
          rcases hb' with rfl | hb1
          · exact hab rfl
          · rcases hc' with rfl | hc1
            · exact hac rfl
            · exact hbc (add_right_cancel (hb1.trans hc1.symm))
        · have hb' := hspk_two (a + 1) b (by rw [hT_edges]; exact heb)
          have hc' := hspk_two (a + 1) c (by rw [hT_edges]; exact hec)
          rcases hb' with rfl | hb1
          · rcases hc' with rfl | hc1
            · exact hbc rfl
            · exact hac (add_right_cancel hc1.symm)
          · exact hab (add_right_cancel hb1.symm)
        · exact hab (hrim_unique a b (by rw [hT_edges]; exact heb))
      have hdouble : m ≤ 2 * C.card := by
        have hcov_sub : (Finset.univ : Finset (Fin m)) ⊆
            C.biUnion fun e => Finset.univ.filter fun i : Fin m => e ∈ triEdges (T i) := by
          intro i _
          obtain ⟨e, heC, heT⟩ := hCcov (T i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heT⟩⟩
        calc m = (Finset.univ : Finset (Fin m)).card := by simp
          _ ≤ (C.biUnion fun e => Finset.univ.filter fun i : Fin m => e ∈ triEdges (T i)).card :=
              Finset.card_le_card hcov_sub
          _ ≤ ∑ e ∈ C, (Finset.univ.filter fun i : Fin m => e ∈ triEdges (T i)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _e ∈ C, 2 := Finset.sum_le_sum fun e _ => hhit_le2 e
          _ = 2 * C.card := by simp [mul_comm]
      dsimp only [tauTri]
      rw [← hCcard]
      dsimp only [m] at hdouble
      omega
  exact ⟨hsubℱ, hnu, htau, hinc⟩

/-- **Theorem 2.1 `(1) → (3)` for `a = 2`:** Hereditary `2τ ≤ 3ν` forbids incidence `6`-cycles. -/
theorem no_incidence_sixCycle_of_hereditary_three_halves {ℱ : Finset (Finset V)}
    (hℱ : IsTriFamily ℱ)
    (hher : ∀ ℋ ⊆ ℱ, 2 * tauTri ℋ ≤ 3 * nuTri ℋ) :
    ¬ HasIncidenceCycle ℱ 3 := by
  rintro ⟨T, e, hT_inj, he_inj, hT_mem, hinc⟩
  let ℋ : Finset (Finset V) := {T 0, T 1, T 2}
  have hℋ_sub : ℋ ⊆ ℱ := by
    intro X hX; simp only [ℋ, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact hT_mem _
  -- Every two distinct triangles of `ℋ` share one of `e 0, e 1, e 2`, so `nuTri ℋ ≤ 1`!
  have hnu_le1 : nuTri ℋ ≤ 1 := by
    have hbdd : BddAbove {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℋ P ∧ P.card = k} := by
      refine ⟨ℋ.card, ?_⟩; rintro k ⟨P, ⟨hs, _⟩, rfl⟩; exact Finset.card_le_card hs
    have hPne : {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℋ P ∧ P.card = k}.Nonempty :=
      ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
    obtain ⟨P, ⟨hPsub, hPdisj⟩, hPcard⟩ := Nat.sSup_mem hPne hbdd
    dsimp only [nuTri]
    rw [← hPcard]
    by_contra hgt
    push Not at hgt
    obtain ⟨X, hXP, Y, hYP, hXY⟩ := Finset.one_lt_card.mp hgt
    have hX := hPsub hXP; have hY := hPsub hYP
    simp only [ℋ, Finset.mem_insert, Finset.mem_singleton] at hX hY
    have hshare : ∃ f, f ∈ triEdges X ∧ f ∈ triEdges Y := by
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hXY
      · exact ⟨e 0, (hinc 0).1, (hinc 0).2⟩
      · exact ⟨e 2, (hinc 2).2, (hinc 2).1⟩
      · exact ⟨e 0, (hinc 0).2, (hinc 0).1⟩
      · exact absurd rfl hXY
      · exact ⟨e 1, (hinc 1).1, (hinc 1).2⟩
      · exact ⟨e 2, (hinc 2).1, (hinc 2).2⟩
      · exact ⟨e 1, (hinc 1).2, (hinc 1).1⟩
      · exact absurd rfl hXY
    obtain ⟨f, hfX, hfY⟩ := hshare
    exact Finset.disjoint_left.mp (hPdisj X hXP Y hYP hXY) hfX hfY
  -- No single edge can hit all three of `T 0, T 1, T 2`, so `tauTri ℋ ≥ 2`!
  have htau_ge2 : 2 ≤ tauTri ℋ := by
    have hneC : {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℋ C ∧ C.card = k}.Nonempty := by
      refine ⟨(Finset.univ : Finset (Sym2 V)).card, Finset.univ, fun X hX => ?_, rfl⟩
      obtain ⟨f, hf⟩ := triEdges_nonempty_of_card_three (hℱ X (hℋ_sub hX))
      exact ⟨f, Finset.mem_univ f, hf⟩
    obtain ⟨C, hCcov, hCcard⟩ := Nat.sInf_mem hneC
    dsimp only [tauTri]
    rw [← hCcard]
    by_contra hlt
    have hle1 : C.card ≤ 1 := by omega
    by_cases h0 : C.card = 0
    · rw [Finset.card_eq_zero.mp h0] at hCcov
      obtain ⟨f, hf, _⟩ := hCcov (T 0) (by simp [ℋ])
      exact Finset.notMem_empty f hf
    · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp (by omega : C.card = 1)
      have hf0 : f ∈ triEdges (T 0) := by
        obtain ⟨g, hg, hg0⟩ := hCcov (T 0) (by simp [ℋ]); rwa [Finset.mem_singleton.mp hg] at hg0
      have hf1 : f ∈ triEdges (T 1) := by
        obtain ⟨g, hg, hg1⟩ := hCcov (T 1) (by simp [ℋ]); rwa [Finset.mem_singleton.mp hg] at hg1
      have hf2 : f ∈ triEdges (T 2) := by
        obtain ⟨g, hg, hg2⟩ := hCcov (T 2) (by simp [ℋ]); rwa [Finset.mem_singleton.mp hg] at hg2
      have h01 : f = e 0 := triEdges_inter_unique (hℱ _ (hT_mem 0)) (hℱ _ (hT_mem 1))
        (fun h => absurd (hT_inj h) (by decide)) hf0 hf1 (hinc 0).1 (hinc 0).2
      have h12 : f = e 1 := triEdges_inter_unique (hℱ _ (hT_mem 1)) (hℱ _ (hT_mem 2))
        (fun h => absurd (hT_inj h) (by decide)) hf1 hf2 (hinc 1).1 (hinc 1).2
      exact absurd (he_inj (h01.symm.trans h12)) (by decide)
  have hbound := hher ℋ hℋ_sub
  omega

/-- **Theorem 2.1 `(3) → (2)` for `a = 2`:** No incidence `6`-cycle implies every link `L_v` is triangle-free. -/
theorem link_cliqueFree_three_of_no_incidence_sixCycle {ℱ : Finset (Finset V)}
    (hno6 : ¬ HasIncidenceCycle ℱ 3) (v : V) :
    (triLink ℱ v).CliqueFree 3 := by
  intro S hS
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  let cyc : Fin 3 → V := ![x, y, z]
  have hinj : Function.Injective cyc := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals dsimp only [cyc] at hab
    · exact absurd hab hxy.1
    · exact absurd hab hxz.1
    · exact absurd hab.symm hxy.1
    · exact absurd hab hyz.1
    · exact absurd hab.symm hxz.1
    · exact absurd hab.symm hyz.1
  have hcyc : ∀ i : Fin 3, (triLink ℱ v).Adj (cyc i) (cyc (i + 1)) := by
    intro i; fin_cases i
    · exact hxy
    · exact hyz
    · exact hxz.symm
  obtain ⟨hsub, _, _, ⟨T, e, hTi, hei, hTm, hinc⟩⟩ :=
    wheel_odd_link_cycle_lower_bound (j := 1) le_rfl cyc hinj hcyc
  exact hno6 ⟨T, e, hTi, hei, fun i => hsub (hTm i), hinc⟩

/-- **Theorem 2.1 `(2) → (1)` for `a = 2` (Computer-Assisted 40-State Pure-Kernel Certificate):**
Every link-`C₃`-free triangle family `ℱ` in a partial `3`-tree `G` satisfies `2 * tauTri ℱ ≤ 3 * nuTri ℱ`. -/
theorem partialThreeTree_linkTriangleFree_tuza_three_halves
    {G : SimpleGraph V} (h3 : IsPartialKTree G 3)
    {ℱ : Finset (Finset V)} (hℱ : ∀ T ∈ ℱ, Is3Clique G T)
    (hlink : ∀ v : V, (triLink ℱ v).CliqueFree 3) :
    2 * tauTri ℱ ≤ 3 * nuTri ℱ := by
  rcases h3 with ⟨H, hH, hGH⟩
  have hℱH : ∀ T ∈ ℱ, Is3Clique H T := fun T hT =>
    ⟨(hℱ T hT).1, fun u hu v hv huv => hGH ((hℱ T hT).2 u hu v hv huv)⟩
  -- 2-sort labeling: `0` if face `{B 0, B 1, B 2} ∈ ℱ`, `1` otherwise!
  let sortOf : (B : Fin 3 → V) → (∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)) → Fin link2Cert.S :=
    fun B _ => if ({B 0, B 1, B 2} : Finset V) ∈ ℱ then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have hSel0 : ∀ (B : Fin 3 → V) (hB : ∀ i j : Fin 3, i ≠ j → H.Adj (B i) (B j)),
      ({B 0, B 1, B 2} : Finset V) ∈ ℱ → sortOf B hB = ⟨0, link2Cert_valid.hS_pos⟩ := by
    intro B _ hmem; simp [sortOf, hmem]
  refine kTree_three_validCert_bound link2Cert_valid hH hℱH sortOf hSel0 ?_
  intro B hB w hw
  have h01 : B 0 ≠ B 1 := H.ne_of_adj (hB 0 1 (by decide))
  have h12 : B 1 ≠ B 2 := H.ne_of_adj (hB 1 2 (by decide))
  have h02 : B 0 ≠ B 2 := H.ne_of_adj (hB 0 2 (by decide))
  have hw0 : B 0 ≠ w := H.ne_of_adj (hw 0)
  have hw1 : B 1 ≠ w := H.ne_of_adj (hw 1)
  have hw2 : B 2 ≠ w := H.ne_of_adj (hw 2)
  -- Any 3 selected faces among the 4 faces of `{B 0, B 1, B 2, w}` share a common vertex `v`,
  -- forming a `3`-clique in `triLink ℱ v`, contradicting `hlink v`!
  have hno3 : ∀ (a b c d : V), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (({a, b, c} : Finset V) ∈ ℱ ∧ ({a, b, d} : Finset V) ∈ ℱ ∧ ({a, c, d} : Finset V) ∈ ℱ) := by
    intro a b c d hab hac had hbc hbd hcd ⟨h1, h2, h3'⟩
    refine hlink a ({b, c, d} : Finset V) (SimpleGraph.is3Clique_iff.mpr
      ⟨b, c, d, ⟨hbc, hab.symm, hac.symm, h1⟩, ⟨hbd, hab.symm, had.symm, h2⟩,
       ⟨hcd, hac.symm, had.symm, h3'⟩, rfl⟩)
  -- Rewrite the 4 child/parent face sets cleanly
  have hf0 : ({childB B w 0 0, childB B w 0 1, childB B w 0 2} : Finset V) = {B 0, B 1, w} := by
    ext x; simp [childB]; tauto
  have hf1 : ({childB B w 1 0, childB B w 1 1, childB B w 1 2} : Finset V) = {B 1, B 2, w} := by
    ext x; simp [childB]; tauto
  have hf2 : ({childB B w 2 0, childB B w 2 1, childB B w 2 2} : Finset V) = {B 0, B 2, w} := by
    ext x; simp [childB]; tauto
  dsimp only [certRel, link2Cert, link2Rel, sortOf]
  rw [hf0, hf1, hf2]
  by_cases m0 : ({B 0, B 1, w} : Finset V) ∈ ℱ <;>
  by_cases m1 : ({B 1, B 2, w} : Finset V) ∈ ℱ <;>
  by_cases m2 : ({B 0, B 2, w} : Finset V) ∈ ℱ <;>
  by_cases mP : ({B 0, B 1, B 2} : Finset V) ∈ ℱ <;>
  simp only [m0, m1, m2, mP, ↓reduceIte]
  all_goals try decide
  · -- All 4 in ℱ: vertex `w` sees `{B 0, B 1, B 2}`
    exfalso; exact hno3 w (B 0) (B 1) (B 2) hw0.symm hw1.symm hw2.symm h01 h02 h12
      ⟨by convert m0 using 1; ext; simp; tauto,
       by convert m2 using 1; ext; simp; tauto,
       by convert m1 using 1; ext; simp; tauto⟩
  · -- `m0, m1, m2`: vertex `w` sees `{B 0, B 1, B 2}`
    exfalso; exact hno3 w (B 0) (B 1) (B 2) hw0.symm hw1.symm hw2.symm h01 h02 h12
      ⟨by convert m0 using 1; ext; simp; tauto,
       by convert m2 using 1; ext; simp; tauto,
       by convert m1 using 1; ext; simp; tauto⟩
  · -- `m0, m1, mP`: vertex `B 1` sees `{B 0, B 2, w}`
    exfalso; exact hno3 (B 1) (B 0) (B 2) w h01.symm h12 hw1 h02 hw0 hw2
      ⟨by convert mP using 1; ext; simp; tauto,
       by convert m0 using 1; ext; simp; tauto,
       m1⟩
  · -- `m0, m2, mP`: vertex `B 0` sees `{B 1, B 2, w}`
    exfalso; exact hno3 (B 0) (B 1) (B 2) w h01 h02 hw0 h12 hw1 hw2
      ⟨mP, m0, m2⟩
  · -- `m1, m2, mP`: vertex `B 2` sees `{B 0, B 1, w}`
    exfalso; exact hno3 (B 2) (B 0) (B 1) w h02.symm h12.symm hw2 h01 hw0 hw1
      ⟨by convert mP using 1; ext; simp; tauto,
       by convert m2 using 1; ext; simp; tauto,
       by convert m1 using 1; ext; simp; tauto⟩

/-- **HEADLINE THEOREM (Astra #126 Theorem 2.1 Complete Equivalence at `a = 2`):**
For EVERY triangle family `ℱ` of a finite partial `3`-tree `G`, the following are equivalent:
1. Every subfamily `ℋ ⊆ ℱ` satisfies `2 * tauTri ℋ ≤ 3 * nuTri ℋ`.
2. Every vertex link `triLink ℱ v` is triangle-free (contains no `C₃`).
3. The triangle-edge incidence graph of `ℱ` contains no `6`-cycle (`¬ HasIncidenceCycle ℱ 3`). -/
theorem partialThreeTree_hereditary_three_halves_tfae
    {G : SimpleGraph V} (h3 : IsPartialKTree G 3)
    {ℱ : Finset (Finset V)} (hℱ : ∀ T ∈ ℱ, Is3Clique G T) :
    List.TFAE [
      (∀ ℋ ⊆ ℱ, 2 * tauTri ℋ ≤ 3 * nuTri ℋ),
      (∀ v : V, (triLink ℱ v).CliqueFree 3),
      (¬ HasIncidenceCycle ℱ 3)
    ] := by
  have hFam : IsTriFamily ℱ := fun T hT => (hℱ T hT).1
  tfae_have 1 → 3 := fun h1 => no_incidence_sixCycle_of_hereditary_three_halves hFam h1
  tfae_have 3 → 2 := fun h3' => link_cliqueFree_three_of_no_incidence_sixCycle h3'
  tfae_have 2 → 1 := fun h2 ℋ hℋ => by
    refine partialThreeTree_linkTriangleFree_tuza_three_halves h3
      (fun T hT => hℱ T (hℋ hT)) (fun v S hS => h2 v S ?_)
    have hle : triLink ℋ v ≤ triLink ℱ v :=
      fun x y ⟨hxy, hxv, hyv, hmem⟩ => ⟨hxy, hxv, hyv, hℋ hmem⟩
    exact hS.mono hle
  tfae_finish

/-- **Theorem 2.1 `(1) → (3)` for `a = 3`:** Hereditary `3τ ≤ 4ν` forbids both incidence `6`-cycles
and incidence `10`-cycles (hence every vertex link has neither `C₃` nor `C₅`). -/
theorem no_incidence_six_or_tenCycle_of_hereditary_four_thirds {ℱ : Finset (Finset V)}
    (hℱ : IsTriFamily ℱ)
    (hher : ∀ ℋ ⊆ ℱ, 3 * tauTri ℋ ≤ 4 * nuTri ℋ) :
    ¬ HasIncidenceCycle ℱ 3 ∧ ¬ HasIncidenceCycle ℱ 5 := by
  have hno6 : ¬ HasIncidenceCycle ℱ 3 :=
    no_incidence_sixCycle_of_hereditary_three_halves hℱ fun ℋ' hℋ' => by
      have := hher ℋ' hℋ'; omega
  refine ⟨hno6, ?_⟩
  rintro ⟨T, e, hT_inj, he_inj, hT_mem, hinc⟩
  have hadd1_ne : ∀ x : Fin 5, x ≠ x + 1 := by decide
  have hadd2_ne : ∀ x : Fin 5, x ≠ x + 2 := by decide
  have hadd12_ne : ∀ x : Fin 5, x + 1 ≠ x + 2 := by decide
  -- No chord between non-consecutive triangles `T i` and `T (i + 2)` (else an incidence 6-cycle!)
  have hno_chord : ∀ i : Fin 5, Disjoint (triEdges (T i)) (triEdges (T (i + 2))) := by
    intro i
    rw [Finset.disjoint_left]
    intro f hf0 hf2
    have hne_ei : f ≠ e i := by
      intro heq; subst heq
      have h12 := triEdges_inter_unique (hℱ _ (hT_mem (i + 1))) (hℱ _ (hT_mem (i + 2)))
        (fun h => hadd12_ne i (hT_inj h))
        (hinc i).2 hf2 (hinc (i + 1)).1 (by simpa [add_assoc] using (hinc (i + 1)).2)
      exact hadd1_ne i (he_inj h12)
    have hne_ei1 : f ≠ e (i + 1) := by
      intro heq; subst heq
      have h01 := triEdges_inter_unique (hℱ _ (hT_mem i)) (hℱ _ (hT_mem (i + 1)))
        (fun h => hadd1_ne i (hT_inj h))
        (hinc i).1 (hinc i).2 hf0 (hinc (i + 1)).1
      exact hadd1_ne i (he_inj h01)
    let T3 : Fin 3 → Finset V := ![T i, T (i + 1), T (i + 2)]
    let e3 : Fin 3 → Sym2 V := ![e i, e (i + 1), f]
    refine hno6 ⟨T3, e3, ?_, ?_, fun k => by fin_cases k <;> exact hT_mem _, fun k => ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        dsimp only [T3] at hab
        have h := hT_inj hab
        first | exact absurd h (hadd1_ne i) | exact absurd h (hadd2_ne i) |
          exact absurd h.symm (hadd1_ne i) | exact absurd h (hadd12_ne i) |
          exact absurd h.symm (hadd2_ne i) | exact absurd h.symm (hadd12_ne i)
    · intro a b hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        dsimp only [e3] at hab
        first
        | exact absurd hab.symm hne_ei
        | exact absurd hab hne_ei
        | exact absurd hab.symm hne_ei1
        | exact absurd hab hne_ei1
        | exact absurd (he_inj hab) (hadd1_ne i)
        | exact absurd (he_inj hab).symm (hadd1_ne i)
    · fin_cases k <;> dsimp only [T3, e3]
      · exact ⟨(hinc i).1, (hinc i).2⟩
      · exact ⟨(hinc (i + 1)).1, by simpa [add_assoc] using (hinc (i + 1)).2⟩
      · exact ⟨hf2, hf0⟩
  let ℋ : Finset (Finset V) := Finset.univ.image T
  have hℋ_sub : ℋ ⊆ ℱ := by
    intro X hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact hT_mem i
  -- `nuTri ℋ ≤ 2`: any 3 indices in `Fin 5` contain a consecutive pair `i, i + 1`!
  have hnu_le2 : nuTri ℋ ≤ 2 := by
    have hbdd : BddAbove {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℋ P ∧ P.card = k} := by
      refine ⟨ℋ.card, ?_⟩; rintro k ⟨P, ⟨hs, _⟩, rfl⟩; exact Finset.card_le_card hs
    have hPne : {k : ℕ | ∃ P : Finset (Finset V), IsTriPacking ℋ P ∧ P.card = k}.Nonempty :=
      ⟨0, ∅, ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩, rfl⟩
    obtain ⟨P, ⟨hPsub, hPdisj⟩, hPcard⟩ := Nat.sSup_mem hPne hbdd
    dsimp only [nuTri]
    rw [← hPcard]
    by_contra hgt
    let Pidx : Finset (Fin 5) := Finset.univ.filter fun i => T i ∈ P
    have hPeq : P = Pidx.image T := by
      ext X; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Pidx]
      constructor
      · intro hXP; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hPsub hXP); exact ⟨i, hXP, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact hi
    have hcard3 : 3 ≤ Pidx.card := by
      rw [hPeq, Finset.card_image_of_injective _ hT_inj] at hgt; omega
    have hconsec : ∃ i : Fin 5, i ∈ Pidx ∧ i + 1 ∈ Pidx := by
      by_contra hno
      push Not at hno
      have h0 : (0 : Fin 5) ∈ Pidx → (1 : Fin 5) ∉ Pidx := hno 0
      have h1 : (1 : Fin 5) ∈ Pidx → (2 : Fin 5) ∉ Pidx := hno 1
      have h2 : (2 : Fin 5) ∈ Pidx → (3 : Fin 5) ∉ Pidx := hno 2
      have h3 : (3 : Fin 5) ∈ Pidx → (4 : Fin 5) ∉ Pidx := hno 3
      have h4 : (4 : Fin 5) ∈ Pidx → (0 : Fin 5) ∉ Pidx := hno 4
      have hsum : Pidx.card = (if (0 : Fin 5) ∈ Pidx then 1 else 0) +
          (if (1 : Fin 5) ∈ Pidx then 1 else 0) + (if (2 : Fin 5) ∈ Pidx then 1 else 0) +
          (if (3 : Fin 5) ∈ Pidx then 1 else 0) + (if (4 : Fin 5) ∈ Pidx then 1 else 0) := by
        have h1' : Pidx.card = ∑ i : Fin 5, if i ∈ Pidx then 1 else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
        rw [h1', Fin.sum_univ_five]
      split_ifs at hsum <;> first | omega | exact absurd (by assumption) (h0 (by assumption)) |
        exact absurd (by assumption) (h1 (by assumption)) |
        exact absurd (by assumption) (h2 (by assumption)) |
        exact absurd (by assumption) (h3 (by assumption)) |
        exact absurd (by assumption) (h4 (by assumption))
    obtain ⟨i, hi, hi1⟩ := hconsec
    exact Finset.disjoint_left.mp
      (hPdisj (T i) (Finset.mem_filter.mp hi).2 (T (i + 1)) (Finset.mem_filter.mp hi1).2
        (fun h => hadd1_ne i (hT_inj h)))
      (hinc i).1 (hinc i).2
  -- `tauTri ℋ ≥ 3`: any 3 indices in `Fin 5` contain a non-consecutive pair `i, i + 2`, so each edge hits ≤ 2!
  have htau_ge3 : 3 ≤ tauTri ℋ := by
    have hneC : {k : ℕ | ∃ C : Finset (Sym2 V), IsTriCover ℋ C ∧ C.card = k}.Nonempty := by
      refine ⟨(Finset.univ : Finset (Sym2 V)).card, Finset.univ, fun X hX => ?_, rfl⟩
      obtain ⟨f, hf⟩ := triEdges_nonempty_of_card_three (hℱ X (hℋ_sub hX))
      exact ⟨f, Finset.mem_univ f, hf⟩
    obtain ⟨C, hCcov, hCcard⟩ := Nat.sInf_mem hneC
    have hhit_le2 : ∀ f : Sym2 V, (Finset.univ.filter fun i : Fin 5 => f ∈ triEdges (T i)).card ≤ 2 := by
      intro f
      let S := Finset.univ.filter fun i : Fin 5 => f ∈ triEdges (T i)
      by_contra hgt
      have hScard3 : 3 ≤ S.card := by dsimp only [S]; omega
      have hnoncon : ∃ i : Fin 5, i ∈ S ∧ i + 2 ∈ S := by
        by_contra hno
        push Not at hno
        have h0 : (0 : Fin 5) ∈ S → (2 : Fin 5) ∉ S := hno 0
        have h1 : (1 : Fin 5) ∈ S → (3 : Fin 5) ∉ S := hno 1
        have h2 : (2 : Fin 5) ∈ S → (4 : Fin 5) ∉ S := hno 2
        have h3 : (3 : Fin 5) ∈ S → (0 : Fin 5) ∉ S := hno 3
        have h4 : (4 : Fin 5) ∈ S → (1 : Fin 5) ∉ S := hno 4
        have hsum : S.card = (if (0 : Fin 5) ∈ S then 1 else 0) +
            (if (1 : Fin 5) ∈ S then 1 else 0) + (if (2 : Fin 5) ∈ S then 1 else 0) +
            (if (3 : Fin 5) ∈ S then 1 else 0) + (if (4 : Fin 5) ∈ S then 1 else 0) := by
          have h1' : S.card = ∑ i : Fin 5, if i ∈ S then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
          rw [h1', Fin.sum_univ_five]
        split_ifs at hsum <;> first | omega | exact absurd (by assumption) (h0 (by assumption)) |
          exact absurd (by assumption) (h1 (by assumption)) |
          exact absurd (by assumption) (h2 (by assumption)) |
          exact absurd (by assumption) (h3 (by assumption)) |
          exact absurd (by assumption) (h4 (by assumption))
      obtain ⟨i, hi, hi2⟩ := hnoncon
      exact Finset.disjoint_left.mp (hno_chord i) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hi2).2
    have hdouble : 5 ≤ 2 * C.card := by
      have hcov_sub : (Finset.univ : Finset (Fin 5)) ⊆
          C.biUnion fun f => Finset.univ.filter fun i : Fin 5 => f ∈ triEdges (T i) := by
        intro i _
        obtain ⟨f, hfC, hfT⟩ := hCcov (T i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact Finset.mem_biUnion.mpr ⟨f, hfC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfT⟩⟩
      calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
        _ ≤ (C.biUnion fun f => Finset.univ.filter fun i : Fin 5 => f ∈ triEdges (T i)).card :=
            Finset.card_le_card hcov_sub
        _ ≤ ∑ f ∈ C, (Finset.univ.filter fun i : Fin 5 => f ∈ triEdges (T i)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ C, 2 := Finset.sum_le_sum fun f _ => hhit_le2 f
        _ = 2 * C.card := by simp [mul_comm]
    dsimp only [tauTri]
    rw [← hCcard]
    omega
  have hbound := hher ℋ hℋ_sub
  omega

end LinkCycleAndThreeHalves

end DATG.Targets.Tuza.WidthThreeFourThirds

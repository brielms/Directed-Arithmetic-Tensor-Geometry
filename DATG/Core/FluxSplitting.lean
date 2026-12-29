/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BlossomMatching
import DATG.Core.HoleRotation
import DATG.Core.MapPeriods
import DATG.Core.MatroidIntersection
import DATG.Core.OrientationBalance
import DATG.Core.PlanarDuality
import DATG.Core.SignedTraversal
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Core.FluxSplitting — Unrestricted Flux Splitting, Weighted Cubic-Dual Matching 2-Dicoloring, and Book-Incidence Balancing

Pure, zero-geometry and planar-map combinatorial splitting, matching, and balancing engine:

1. **Unrestricted Flux Criterion & Four-Terminal Always-Splits Theorem (`Section 1`):**
   - On any finite multigraph (loops allowed, contributing degree `2`) partitioned into `M`
     (undirected edges to orient) and `Z` (directed edges oriented opposite their base direction),
     defines `degM`, `oddTerminals`, `cutM` (`q(X)`), `outCutZ` (`|δ_Z⁺(X)|`), and
     `fluxCap` (`r(X) = q(X) + 2 |δ_Z⁺(X)|`).
   - `r_submodular`: submodularity of `fluxCap`.
   - `exists_flux_split_iff`: exact equivalence between an orientation of `M` whose two opposite
     reversals both enter every proper nonempty shore at least once and an integral divergence
     `w : V → ℤ` satisfying `∑ w = 0`, `w v ≡ deg_M v (mod 2)`, `|w(X)| ≤ q(X)`, and
     `|w(X)| ≤ r(X) - 2` on all proper nonempty shores.
   - `exists_unit_flux_of_card_odd_le_four` & `exists_flux_split_of_card_odd_le_four`: whenever
     at most `4` vertices have odd `M`-degree and `r(X) ≥ 2` on all proper nonempty shores, a
     unit `±1`-terminal flux solution and split orientation ALWAYS exist.
2. **Master Planar `≤ 8` Defective-Face Exact Three-Order Theorem (`Section 2`):**
   - `planar_le_eight_defects_exact_three_orders`: combining `exists_three_crossing_outdeg_decomp`
     with `Fin 3` odd-residual double counting (`N ≤ 8 ⇒ ∃ row with ≤ 4 odd residuals`) and
     `exists_unit_flux_of_card_odd_le_four`, proves that every connected planar loopless digon-free
     oriented map with at most `8` defective faces anywhere possesses an exact 3-way DAG-reversal
     partition and three linear orders giving every arc **exactly 2** forward votes.
3. **Weighted Cubic-Dual Perfect-Matching 2-Dicoloring for Sphere Triangulations (`Section 3`):**
   - Proves that the dual of every connected simple planar triangulation on `≥ 4` vertices is a
     simple, 3-regular (cubic), bridgeless graph (`dualSimpleGraph`), matching
     `DATG.Core.BlossomMatching.bridgeless_cubic_exists_perfectMatching_weight_le`.
   - Assigns each dual edge weight equal to the number of incident transitive triangles whose long
     arc it crosses (total weight `N`), extracts a dual perfect matching of weight `z ≤ N / 3`,
     integrates the resulting even-period edge bit to a vertex 2-coloring of positive error mass
     `N + z`, and proves `planar_triangulation_weighted_matching_two_dicoloring`:
     if every separating directed simple cycle has length `≥ g` and `N + N / 3 < 2 * g`, then
     `M.toDigraph hS` possesses an exact `HoleRotation.Digraph.IsAcyclicColoring _ 2`.
   - Exports immediate corollaries for `N ≤ 4` (any simple sphere triangulation, `g ≥ 3`),
     `N ≤ 5` (`g ≥ 4`), and `N ≤ 7` (`g ≥ 5`).
4. **Book-Incidence König Matching & Signed Euler-Tour 2-Balancing (`Section 4`):**
   - `book_incidence_cover_le_pack_add_oddHit` and `book_incidence_bipartite_cover_eq_pack`:
     given a finite family of 3-element sets in which each set contains at most `2` shared
     elements, if `r` shared elements hit all odd simple circuits of the induced shared-element
     multigraph, then a cover `C` and disjoint packing `P` exist with `|C| ≤ |P| + r` (giving
     exact `|C| = |P|` on bipartite incidence at arbitrary multiplicity).
   - `euler_tour_two_coloring_balance`: every finite multigraph (loops and parallels allowed)
     possesses an edge 2-coloring whose color-degree discrepancy at every vertex is `≤ 1` on any
     component with odd-degree vertices, `0` everywhere on any even-edge Eulerian component, and
     `0` off a single vertex of discrepancy `2` on any odd-edge Eulerian component.
-/

namespace DATG.Core.FluxSplitting

open scoped BigOperators Classical
open DATG.Core.BlossomMatching
open DATG.Core.DirectedConnectivity
open DATG.Core.HoleRotation
open DATG.Core.MapPeriods
open DATG.Core.MatroidIntersection
open DATG.Core.OrientationBalance
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal

/-! ## Section 1: Unrestricted Flux Criterion & Four-Terminal Always-Splits Theorem -/

section FluxCriterion

variable {V EM EZ : Type*}

/-- Undirected multigraph degree of `x` in `M` (self-loops contribute `2`). -/
def degM [DecidableEq V] [Fintype EM] (uM vM : EM → V) (x : V) : ℕ :=
  (Finset.univ.filter fun e : EM => uM e = x).card +
  (Finset.univ.filter fun e : EM => vM e = x).card

/-- Odd-degree terminal set `T` of the multigraph `M`. -/
def oddTerminals [Fintype V] [DecidableEq V] [Fintype EM] (uM vM : EM → V) : Finset V :=
  Finset.univ.filter fun x : V => Odd (degM uM vM x)

/-- Undirected `M`-cut size `q(X) = |δ_M(X)|`. -/
def cutM [DecidableEq V] [Fintype EM] (uM vM : EM → V) (X : Finset V) : ℕ :=
  (Finset.univ.filter fun e : EM => (uM e ∈ X ∧ vM e ∉ X) ∨ (uM e ∉ X ∧ vM e ∈ X)).card

/-- Outgoing `Z`-cut size `|δ_Z⁺(X)|`. -/
def outCutZ [DecidableEq V] [Fintype EZ] (uZ vZ : EZ → V) (X : Finset V) : ℕ :=
  (Finset.univ.filter fun e : EZ => uZ e ∈ X ∧ vZ e ∉ X).card

/-- Directed residual cut capacity `r(X) = q(X) + 2 |δ_Z⁺(X)|`. -/
def fluxCap [DecidableEq V] [Fintype EM] [Fintype EZ]
    (uM vM : EM → V) (uZ vZ : EZ → V) (X : Finset V) : ℕ :=
  cutM uM vM X + 2 * outCutZ uZ vZ X

/-- Edges of `M` leaving `X` under orientation `dir : EM → Bool`. -/
def outCutM [DecidableEq V] [Fintype EM] (uM vM : EM → V) (dir : EM → Bool) (X : Finset V) : ℕ :=
  (Finset.univ.filter fun e : EM => oriSrc uM vM dir e ∈ X ∧ oriDst uM vM dir e ∉ X).card

/-- Edges of `M` entering `X` under orientation `dir : EM → Bool`. -/
def inCutM [DecidableEq V] [Fintype EM] (uM vM : EM → V) (dir : EM → Bool) (X : Finset V) : ℕ :=
  (Finset.univ.filter fun e : EM => oriSrc uM vM dir e ∉ X ∧ oriDst uM vM dir e ∈ X).card

lemma oriOutDeg_add_oriInDeg [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) (dir : EM → Bool) (x : V) :
    oriOutDeg uM vM dir x + oriInDeg uM vM dir x = degM uM vM x := by
  unfold oriOutDeg oriInDeg degM
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : dir e <;> by_cases hu : uM e = x <;> by_cases hv : vM e = x <;> simp [oriSrc, oriDst, h, hu, hv]

lemma sum_oriOutDeg_eq_internal_add_outCutM [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) (dir : EM → Bool) (X : Finset V) :
    ∑ x ∈ X, oriOutDeg uM vM dir x = internalCount uM vM X + outCutM uM vM dir X := by
  rw [sum_oriOutDeg_subset]
  unfold internalCount internalEdges outCutM
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : dir e <;> (simp only [oriSrc, oriDst, h, ↓reduceIte, Bool.false_eq_true]; tauto)
  · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => by
      cases h : dir e <;> simp [oriSrc, oriDst, h] at h2 <;> tauto

lemma sum_oriInDeg_eq_internal_add_inCutM [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) (dir : EM → Bool) (X : Finset V) :
    ∑ x ∈ X, oriInDeg uM vM dir x = internalCount uM vM X + inCutM uM vM dir X := by
  rw [sum_oriInDeg_subset]
  unfold internalCount internalEdges inCutM
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : dir e <;> (simp only [oriSrc, oriDst, h, ↓reduceIte, Bool.false_eq_true]; tauto)
  · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => by
      cases h : dir e <;> simp [oriSrc, oriDst, h] at h2 <;> tauto

lemma outCutM_add_inCutM [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) (dir : EM → Bool) (X : Finset V) :
    outCutM uM vM dir X + inCutM uM vM dir X = cutM uM vM X := by
  unfold outCutM inCutM cutM
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : dir e
    · simp only [oriSrc, oriDst, h, ↓reduceIte, Bool.false_eq_true]
    · simp only [oriSrc, oriDst, h, ↓reduceIte]; tauto
  · exact Finset.disjoint_filter.mpr fun e _ h1 h2 => h2.1 h1.1

lemma sum_degM_eq_two_internal_add_cutM [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) (X : Finset V) :
    ∑ x ∈ X, degM uM vM x = 2 * internalCount uM vM X + cutM uM vM X := by
  have h1 := sum_oriOutDeg_eq_internal_add_outCutM uM vM (fun _ => false) X
  have h2 := sum_oriInDeg_eq_internal_add_inCutM uM vM (fun _ => false) X
  have h3 := outCutM_add_inCutM uM vM (fun _ => false) X
  have h4 : ∑ x ∈ X, degM uM vM x =
      (∑ x ∈ X, oriOutDeg uM vM (fun _ => false) x) +
      (∑ x ∈ X, oriInDeg uM vM (fun _ => false) x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => (oriOutDeg_add_oriInDeg uM vM (fun _ => false) x).symm
  omega

lemma sum_degM_univ [Fintype V] [DecidableEq V] [Fintype EM] (uM vM : EM → V) :
    ∑ x : V, degM uM vM x = 2 * Fintype.card EM := by
  have h := sum_degM_eq_two_internal_add_cutM uM vM Finset.univ
  have hi : internalCount uM vM Finset.univ = Fintype.card EM := by
    simp [internalCount, internalEdges]
  have hc : cutM uM vM Finset.univ = 0 := by
    simp [cutM]
  omega

lemma cutM_singleton_le_degM [DecidableEq V] [Fintype EM] (uM vM : EM → V) (x : V) :
    cutM uM vM {x} ≤ degM uM vM x := by
  have h := sum_degM_eq_two_internal_add_cutM uM vM {x}
  simp only [Finset.sum_singleton] at h
  omega

/-- Parity of `cutM X` equals parity of `(X ∩ oddTerminals).card`. -/
lemma odd_cutM_iff_odd_inter [Fintype V] [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) (X : Finset V) :
    Odd (cutM uM vM X) ↔ Odd (X ∩ oddTerminals uM vM).card := by
  have h1 := sum_degM_eq_two_internal_add_cutM uM vM X
  have hsum_mod : (∑ x ∈ X, degM uM vM x) % 2 = (X ∩ oddTerminals uM vM).card % 2 := by
    have hcard : (X ∩ oddTerminals uM vM).card = ∑ x ∈ X, degM uM vM x % 2 := by
      have hf : X ∩ oddTerminals uM vM = X.filter fun x => Odd (degM uM vM x) := by
        ext x; simp [oddTerminals]
      rw [hf, Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases ho : Odd (degM uM vM x)
      · rw [ite_eq_left ho, Nat.odd_iff.mp ho]
      · rw [ite_eq_right ho]
        have hev : Even (degM uM vM x) := Nat.not_odd_iff_even.mp ho
        exact (Nat.even_iff.mp hev).symm
    rw [hcard, Finset.sum_nat_mod]
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

lemma odd_fluxCap_iff_odd_inter [Fintype V] [DecidableEq V] [Fintype EM] [Fintype EZ]
    (uM vM : EM → V) (uZ vZ : EZ → V) (X : Finset V) :
    Odd (fluxCap uM vM uZ vZ X) ↔ Odd (X ∩ oddTerminals uM vM).card := by
  rw [← odd_cutM_iff_odd_inter uM vM X]
  unfold fluxCap
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

lemma even_card_oddTerminals [Fintype V] [DecidableEq V] [Fintype EM] (uM vM : EM → V) :
    Even (oddTerminals uM vM).card := by
  have h := odd_cutM_iff_odd_inter uM vM Finset.univ
  have hc0 : cutM uM vM Finset.univ = 0 := by simp [cutM]
  rw [hc0, Finset.univ_inter] at h
  rw [← Nat.not_odd_iff_even]
  intro ho
  have h0 := h.mpr ho
  obtain ⟨k, hk⟩ := h0
  omega

lemma cutM_inter_eq_zero_of_zero [DecidableEq V] [Fintype EM]
    (uM vM : EM → V) {X Y : Finset V}
    (hX : cutM uM vM X = 0) (hY : cutM uM vM Y = 0) :
    cutM uM vM (X ∩ Y) = 0 := by
  unfold cutM at hX hY ⊢
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hX hY ⊢
  intro e _ hcr
  have h1 := hX (Finset.mem_univ e)
  have h2 := hY (Finset.mem_univ e)
  simp only [Finset.mem_inter] at hcr
  tauto

/-- **Submodularity of the Directed Residual Cut Capacity `r(X) = q(X) + 2 |δ_Z⁺(X)|`:**
`r(X ∩ Y) + r(X ∪ Y) ≤ r(X) + r(Y)` for all vertex subsets `X, Y`. -/
theorem r_submodular [DecidableEq V] [Fintype EM] [Fintype EZ]
    (uM vM : EM → V) (uZ vZ : EZ → V) (X Y : Finset V) :
    fluxCap uM vM uZ vZ (X ∩ Y) + fluxCap uM vM uZ vZ (X ∪ Y) ≤
      fluxCap uM vM uZ vZ X + fluxCap uM vM uZ vZ Y := by
  have hq : cutM uM vM (X ∩ Y) + cutM uM vM (X ∪ Y) ≤ cutM uM vM X + cutM uM vM Y := by
    have hcast : ∀ S : Finset V, cutM uM vM S =
        ∑ e : EM, if (uM e ∈ S ∧ vM e ∉ S) ∨ (uM e ∉ S ∧ vM e ∈ S) then 1 else 0 := fun S => by
      simp [cutM, Finset.sum_boole]
    rw [hcast, hcast, hcast, hcast, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h1 : uM e ∈ X <;> by_cases h2 : uM e ∈ Y <;>
      by_cases h3 : vM e ∈ X <;> by_cases h4 : vM e ∈ Y <;>
      simp [h1, h2, h3, h4]
  have hz : outCutZ uZ vZ (X ∩ Y) + outCutZ uZ vZ (X ∪ Y) ≤ outCutZ uZ vZ X + outCutZ uZ vZ Y := by
    have hcast : ∀ S : Finset V, outCutZ uZ vZ S =
        ∑ e : EZ, if uZ e ∈ S ∧ vZ e ∉ S then 1 else 0 := fun S => by
      simp [outCutZ, Finset.sum_boole]
    rw [hcast, hcast, hcast, hcast, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    by_cases h1 : uZ e ∈ X <;> by_cases h2 : uZ e ∈ Y <;>
      by_cases h3 : vZ e ∈ X <;> by_cases h4 : vZ e ∈ Y <;>
      simp [h1, h2, h3, h4]
  unfold fluxCap
  omega

/-- **Exact Unrestricted Flux Orientation Equivalence:**
An orientation `dir : EM → Bool` of `M` whose two opposite choices (`dir` and `!dir`, both using
the original direction of `Z`, so entering count on `Z` is `outCutZ`) both enter every proper
nonempty shore at least once exists if and only if there is an integral divergence `w : V → ℤ`
with `∑ w = 0`, `w x ≡ deg_M x (mod 2)`, `|w(X)| ≤ q(X)`, and `|w(X)| ≤ r(X) - 2` on all proper
nonempty shores `X`. -/
theorem exists_flux_split_iff [Fintype V] [DecidableEq V] [Fintype EM] [DecidableEq EM] [Fintype EZ]
    (uM vM : EM → V) (uZ vZ : EZ → V) :
    (∃ dir : EM → Bool, ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      1 ≤ inCutM uM vM dir X + outCutZ uZ vZ X ∧
      1 ≤ outCutM uM vM dir X + outCutZ uZ vZ X) ↔
    (∃ w : V → ℤ,
      (∑ x : V, w x = 0) ∧
      (∀ x : V, Even ((degM uM vM x : ℤ) + w x)) ∧
      (∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        |∑ x ∈ X, w x| ≤ (cutM uM vM X : ℤ) ∧
        |∑ x ∈ X, w x| ≤ (fluxCap uM vM uZ vZ X : ℤ) - 2)) := by
  constructor
  · rintro ⟨dir, hdir⟩
    let w : V → ℤ := fun x => (oriOutDeg uM vM dir x : ℤ) - (oriInDeg uM vM dir x : ℤ)
    have hw_sub : ∀ X : Finset V,
        ∑ x ∈ X, w x = (outCutM uM vM dir X : ℤ) - (inCutM uM vM dir X : ℤ) := fun X => by
      dsimp only [w]
      rw [Finset.sum_sub_distrib]
      have h1 : (∑ x ∈ X, (oriOutDeg uM vM dir x : ℤ)) =
          (internalCount uM vM X : ℤ) + (outCutM uM vM dir X : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast sum_oriOutDeg_eq_internal_add_outCutM uM vM dir X
      have h2 : (∑ x ∈ X, (oriInDeg uM vM dir x : ℤ)) =
          (internalCount uM vM X : ℤ) + (inCutM uM vM dir X : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast sum_oriInDeg_eq_internal_add_inCutM uM vM dir X
      omega
    refine ⟨w, ?_, ?_, fun X hXne hXnu => ?_⟩
    · rw [hw_sub]
      have h1 : outCutM uM vM dir Finset.univ = 0 := by simp [outCutM]
      have h2 : inCutM uM vM dir Finset.univ = 0 := by simp [inCutM]
      omega
    · intro x
      have hdeg := oriOutDeg_add_oriInDeg uM vM dir x
      refine ⟨(oriOutDeg uM vM dir x : ℤ), ?_⟩
      dsimp only [w]; omega
    · have hwX := hw_sub X
      have hq := outCutM_add_inCutM uM vM dir X
      have ⟨h1, h2⟩ := hdir X hXne hXnu
      unfold fluxCap
      rw [abs_le, abs_le]
      constructor <;> constructor <;> omega
  · rintro ⟨w, hsum0, heven, hcut⟩
    have hq_all : ∀ X : Finset V, |∑ x ∈ X, w x| ≤ (cutM uM vM X : ℤ) := by
      intro X
      by_cases h0 : X = ∅
      · subst h0; simp
      · by_cases hu : X = Finset.univ
        · subst hu; rw [hsum0]; simp
        · exact (hcut X (Finset.nonempty_iff_ne_empty.mpr h0) hu).1
    have hnn : ∀ x : V, 0 ≤ (degM uM vM x : ℤ) + w x := fun x => by
      have h1 := hq_all {x}
      simp only [Finset.sum_singleton] at h1
      rw [abs_le] at h1
      have h2 := cutM_singleton_le_degM uM vM x
      omega
    let a : V → ℕ := fun x => (((degM uM vM x : ℤ) + w x) / 2).toNat
    have ha_two : ∀ x : V, 2 * (a x : ℤ) = (degM uM vM x : ℤ) + w x := fun x => by
      obtain ⟨k, hk⟩ := heven x
      have h0 := hnn x
      dsimp only [a]
      have hdiv : ((degM uM vM x : ℤ) + w x) / 2 = k := by omega
      rw [hdiv, Int.toNat_of_nonneg (by omega)]
      omega
    have ha_sum : ∑ x : V, a x = Fintype.card EM := by
      have hZ : 2 * ((∑ x : V, a x : ℕ) : ℤ) = 2 * (Fintype.card EM : ℤ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        have h1 : ∑ x : V, 2 * (a x : ℤ) = (∑ x : V, (degM uM vM x : ℤ)) + ∑ x : V, w x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => ha_two x
        rw [h1, hsum0, add_zero, ← Nat.cast_sum, sum_degM_univ]
        push_cast; rfl
      omega
    have ha_cut : ∀ X : Finset V, internalCount uM vM X ≤ ∑ x ∈ X, a x := by
      intro X
      have hZ : 2 * ((∑ x ∈ X, a x : ℕ) : ℤ) =
          2 * (internalCount uM vM X : ℤ) + (cutM uM vM X : ℤ) + ∑ x ∈ X, w x := by
        rw [Nat.cast_sum, Finset.mul_sum]
        have h1 : ∑ x ∈ X, 2 * (a x : ℤ) = (∑ x ∈ X, (degM uM vM x : ℤ)) + ∑ x ∈ X, w x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => ha_two x
        have h2 : (∑ x ∈ X, (degM uM vM x : ℤ)) =
            2 * (internalCount uM vM X : ℤ) + (cutM uM vM X : ℤ) := by
          rw [← Nat.cast_sum]; exact_mod_cast sum_degM_eq_two_internal_add_cutM uM vM X
        omega
      have hq := hq_all X
      rw [abs_le] at hq
      omega
    obtain ⟨dir, hdir⟩ := exists_orientation_of_outdeg_demands uM vM a ha_sum ha_cut
    refine ⟨dir, fun X hXne hXnu => ?_⟩
    have hw_eq : ∀ x : V, (oriOutDeg uM vM dir x : ℤ) - (oriInDeg uM vM dir x : ℤ) = w x := fun x => by
      have h1 := oriOutDeg_add_oriInDeg uM vM dir x
      have h2 := hdir x
      have h3 := ha_two x
      omega
    have hdiff : (outCutM uM vM dir X : ℤ) - (inCutM uM vM dir X : ℤ) = ∑ x ∈ X, w x := by
      have h1 : (∑ x ∈ X, (oriOutDeg uM vM dir x : ℤ)) =
          (internalCount uM vM X : ℤ) + (outCutM uM vM dir X : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast sum_oriOutDeg_eq_internal_add_outCutM uM vM dir X
      have h2 : (∑ x ∈ X, (oriInDeg uM vM dir x : ℤ)) =
          (internalCount uM vM X : ℤ) + (inCutM uM vM dir X : ℤ) := by
        rw [← Nat.cast_sum]; exact_mod_cast sum_oriInDeg_eq_internal_add_inCutM uM vM dir X
      have h3 : ∑ x ∈ X, w x =
          (∑ x ∈ X, (oriOutDeg uM vM dir x : ℤ)) - (∑ x ∈ X, (oriInDeg uM vM dir x : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => (hw_eq x).symm
      omega
    have hq := outCutM_add_inCutM uM vM dir X
    have hr := (hcut X hXne hXnu).2
    rw [abs_le] at hr
    unfold fluxCap at hr
    omega

/-- **Four-Terminal Always-Splits Theorem (Unit-Sign Flux Solution):**
Whenever the odd-degree terminal set `T = oddTerminals uM vM` has cardinality at most `4` and
`r(X) ≥ 2` on all proper nonempty shores `X`, there exists a unit-sign divergence `w : V → ℤ`
taking values `±1` on `T` and `0` outside `T` satisfying every condition of the flux criterion. -/
theorem exists_unit_flux_of_card_odd_le_four [Fintype V] [DecidableEq V] [Fintype EM] [Fintype EZ]
    (uM vM : EM → V) (uZ vZ : EZ → V)
    (hr : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ fluxCap uM vM uZ vZ X)
    (hT : (oddTerminals uM vM).card ≤ 4) :
    ∃ w : V → ℤ,
      (∀ x ∈ oddTerminals uM vM, w x = 1 ∨ w x = -1) ∧
      (∀ x ∉ oddTerminals uM vM, w x = 0) ∧
      (∑ x : V, w x = 0) ∧
      (∀ x : V, Even ((degM uM vM x : ℤ) + w x)) ∧
      (∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
        |∑ x ∈ X, w x| ≤ (cutM uM vM X : ℤ) ∧
        |∑ x ∈ X, w x| ≤ (fluxCap uM vM uZ vZ X : ℤ) - 2) := by
  set T := oddTerminals uM vM
  have hevT : Even T.card := even_card_oddTerminals uM vM
  have hT_cases : T.card = 0 ∨ T.card = 2 ∨ T.card = 4 := by
    obtain ⟨k, hk⟩ := hevT; omega
  have heven_of_unit : ∀ w : V → ℤ,
      (∀ x ∈ T, w x = 1 ∨ w x = -1) → (∀ x ∉ T, w x = 0) →
      ∀ x : V, Even ((degM uM vM x : ℤ) + w x) := by
    intro w h1 h0 x
    by_cases hx : x ∈ T
    · have ho : Odd (degM uM vM x) := (Finset.mem_filter.mp hx).2
      obtain ⟨k, hk⟩ := ho
      rcases h1 x hx with hw | hw
      · refine ⟨(k : ℤ) + 1, ?_⟩; rw [hk, hw]; push_cast; omega
      · refine ⟨(k : ℤ), ?_⟩; rw [hk, hw]; push_cast; omega
    · have hnot : ¬ Odd (degM uM vM x) := fun ho => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, ho⟩)
      obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hnot
      rw [h0 x hx, add_zero, hk]; push_cast
      exact ⟨(k : ℤ), by omega⟩
  rcases hT_cases with hT0 | hT2 | hT4
  · -- Case `|T| = 0`: `w := 0`.
    have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
    refine ⟨fun _ => 0, fun x hx => (hTe ▸ hx |> Finset.notMem_empty _).elim, fun _ _ => rfl,
      by simp, heven_of_unit _ (fun x hx => (hTe ▸ hx |> Finset.notMem_empty _).elim) (fun _ _ => rfl),
      fun X hXne hXnu => ?_⟩
    have hr2 := hr X hXne hXnu
    simp only [Finset.sum_const_zero, abs_zero]
    exact ⟨Nat.cast_nonneg _, by omega⟩
  · -- Case `|T| = 2`: `T = {t₁, t₂}` with signs `+1, -1`.
    obtain ⟨t₁, t₂, hne12, hTeq⟩ := Finset.card_eq_two.mp hT2
    let w : V → ℤ := fun x => if x = t₁ then 1 else if x = t₂ then -1 else 0
    have hw_in : ∀ x ∈ T, w x = 1 ∨ w x = -1 := fun x hx => by
      rw [hTeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · left; simp [w]
      · right; simp [w, hne12.symm]
    have hw_out : ∀ x ∉ T, w x = 0 := fun x hx => by
      rw [hTeq, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [w, hx.1, hx.2]
    have hw_sum : ∀ X : Finset V, ∑ x ∈ X, w x =
        (if t₁ ∈ X then (1 : ℤ) else 0) + (if t₂ ∈ X then (-1 : ℤ) else 0) := fun X => by
      have hsub : ∑ x ∈ X, w x = ∑ x ∈ X ∩ T, w x := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        intro x hx hn
        exact hw_out x (fun hxT => hn (Finset.mem_inter.mpr ⟨hx, hxT⟩))
      rw [hsub]
      have hcard_sum : ∑ x ∈ X ∩ T, w x = ∑ x ∈ T, if x ∈ X then w x else 0 := by
        rw [Finset.inter_comm, ← Finset.sum_filter]; rfl
      rw [hcard_sum, hTeq, Finset.sum_pair hne12]
      simp [w, hne12.symm]
    refine ⟨w, hw_in, hw_out, by simp [hw_sum], heven_of_unit w hw_in hw_out,
      fun X hXne hXnu => ?_⟩
    have hq_odd := odd_cutM_iff_odd_inter uM vM X
    have hr_odd := odd_fluxCap_iff_odd_inter uM vM uZ vZ X
    have hr2 := hr X hXne hXnu
    by_cases h1 : t₁ ∈ X <;> by_cases h2 : t₂ ∈ X
    · rw [hw_sum]; simp [h1, h2]; omega
    · have hcard1 : (X ∩ T).card = 1 := by
        have : X ∩ T = {t₁} := by
          ext x; simp only [Finset.mem_inter, hTeq, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hxX, hx⟩ => hx.elim id (fun h => (h2 (h ▸ hxX)).elim),
            by rintro rfl; exact ⟨h1, Or.inl rfl⟩⟩
        rw [this, Finset.card_singleton]
      have hq1 : 1 ≤ cutM uM vM X := by
        obtain ⟨k, hk⟩ := hq_odd.mpr (by rw [hcard1]; exact odd_one); omega
      have hr3 : 3 ≤ fluxCap uM vM uZ vZ X := by
        obtain ⟨k, hk⟩ := hr_odd.mpr (by rw [hcard1]; exact odd_one); omega
      rw [hw_sum]; simp [h1, h2]; omega
    · have hcard1 : (X ∩ T).card = 1 := by
        have : X ∩ T = {t₂} := by
          ext x; simp only [Finset.mem_inter, hTeq, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hxX, hx⟩ => hx.elim (fun h => (h1 (h ▸ hxX)).elim) id,
            by rintro rfl; exact ⟨h2, Or.inr rfl⟩⟩
        rw [this, Finset.card_singleton]
      have hq1 : 1 ≤ cutM uM vM X := by
        obtain ⟨k, hk⟩ := hq_odd.mpr (by rw [hcard1]; exact odd_one); omega
      have hr3 : 3 ≤ fluxCap uM vM uZ vZ X := by
        obtain ⟨k, hk⟩ := hr_odd.mpr (by rw [hcard1]; exact odd_one); omega
      rw [hw_sum]; simp [h1, h2]; omega
    · rw [hw_sum]; simp [h1, h2]; omega
  · -- Case `|T| = 4`: extract `t₀, t₁, t₂, t₃` and test the 3 mates `m ∈ {t₁, t₂, t₃}` of `t₀`.
    have hex0 : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t₀, ht₀⟩ := hex0
    have hT3 : (T.erase t₀).card = 3 := by rw [Finset.card_erase_of_mem ht₀, hT4]
    obtain ⟨t₁, t₂, t₃, hne12, hne13, hne23, hT3_eq⟩ := Finset.card_eq_three.mp hT3
    have hne01 : t₀ ≠ t₁ := fun h => Finset.notMem_erase t₀ T (by rw [hT3_eq, h]; simp)
    have hne02 : t₀ ≠ t₂ := fun h => Finset.notMem_erase t₀ T (by rw [hT3_eq, h]; simp)
    have hne03 : t₀ ≠ t₃ := fun h => Finset.notMem_erase t₀ T (by rw [hT3_eq, h]; simp)
    have hTeq : T = {t₀, t₁, t₂, t₃} := by
      rw [← Finset.insert_erase ht₀, hT3_eq]
    -- Represent the 3 candidate pairings by `j : Fin 3`, pairing `t₀` with `mate j`.
    let mate : Fin 3 → V := ![t₁, t₂, t₃]
    let pairSet : Fin 3 → Finset V := fun j => {t₀, mate j}
    let wOf : Fin 3 → V → ℤ := fun j x =>
      if x = t₀ ∨ x = mate j then 1
      else if x ∈ T then -1
      else 0
    -- A shore `X` matches pairing `j` if `X ∩ T = {t₀, mate j}` or `X ∩ T = T \ {t₀, mate j}`.
    let matchesPair (j : Fin 3) (X : Finset V) : Prop :=
      X ∩ T = pairSet j ∨ X ∩ T = T \ pairSet j
    -- Key crossing lemma: two shores matching DISTINCT pairings intersect in 1 terminal and
    -- unite in 3 terminals!
    have hcross_cards : ∀ {j₁ j₂ : Fin 3} {X Y : Finset V},
        j₁ ≠ j₂ → matchesPair j₁ X → matchesPair j₂ Y →
        ((X ∩ Y) ∩ T).card = 1 ∧ ((X ∪ Y) ∩ T).card = 3 := by
      intro j₁ j₂ X Y hjne hX hY
      have h_inter_eq : (X ∩ Y) ∩ T = (X ∩ T) ∩ (Y ∩ T) := by
        ext v; simp only [Finset.mem_inter]; tauto
      have h_union_eq : (X ∪ Y) ∩ T = (X ∩ T) ∪ (Y ∩ T) := by
        ext v; simp only [Finset.mem_inter, Finset.mem_union]; tauto
      have hmate_ne0 : ∀ j : Fin 3, mate j ≠ t₀ := by
        intro j; fin_cases j <;> simp [mate, hne01.symm, hne02.symm, hne03.symm]
      have hmate_inj : Function.Injective mate := by
        intro a b h
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact (hne12 h).elim | exact (hne13 h).elim | exact (hne23 h).elim
                | exact (hne12 h.symm).elim | exact (hne13 h.symm).elim | exact (hne23 h.symm).elim
      have hsub_pair : ∀ j : Fin 3, pairSet j ⊆ T := by
        intro j x hx
        simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ht₀
        · fin_cases j <;> simp [mate, hTeq]
      have hpair_card : ∀ j : Fin 3, (pairSet j).card = 2 ∧ (T \ pairSet j).card = 2 := by
        intro j
        have hc : (pairSet j).card = 2 := Finset.card_pair (hmate_ne0 j).symm
        exact ⟨hc, by rw [Finset.card_sdiff_of_subset (hsub_pair j), hT4, hc]⟩
      dsimp only [matchesPair] at hX hY
      set A := X ∩ T
      set B := Y ∩ T
      have hA2 : A.card = 2 := by
        rcases hX with h | h <;> rw [h]
        · exact (hpair_card j₁).1
        · exact (hpair_card j₁).2
      have hB2 : B.card = 2 := by
        rcases hY with h | h <;> rw [h]
        · exact (hpair_card j₂).1
        · exact (hpair_card j₂).2
      have hcard_union : (A ∪ B).card + (A ∩ B).card = 4 := by
        have := Finset.card_union_add_card_inter A B; omega
      have hAB_sub : A ∪ B ⊆ T := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hAB_le4 : (A ∪ B).card ≤ 4 := by
        calc (A ∪ B).card ≤ T.card := Finset.card_le_card hAB_sub
          _ = 4 := hT4
      have hinter_le2 : (A ∩ B).card ≤ 2 := by
        calc (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := hA2
      have hnot_eq_or_compl : ¬ (B = A ∨ B = T \ A) := by
        intro hrel
        have hB1 : B = pairSet j₁ ∨ B = T \ pairSet j₁ := by
          rcases hrel with hBA | hBA
          · rw [hBA]; exact hX
          · rw [hBA]
            rcases hX with hA | hA
            · exact Or.inr (by rw [hA])
            · exact Or.inl (by rw [hA, Finset.sdiff_sdiff_eq_self (hsub_pair j₁)])
        have hpair_rel : pairSet j₁ = pairSet j₂ ∨ pairSet j₁ = T \ pairSet j₂ := by
          rcases hB1 with h1 | h1 <;> rcases hY with h2 | h2
          · exact Or.inl (h1.symm.trans h2)
          · exact Or.inr (h1.symm.trans h2)
          · exact Or.inr (by
              have := congrArg (fun S => T \ S) (h1.symm.trans h2)
              simpa [Finset.sdiff_sdiff_eq_self (hsub_pair j₁)] using this)
          · exact Or.inl (by
              have := congrArg (fun S => T \ S) (h1.symm.trans h2)
              simpa [Finset.sdiff_sdiff_eq_self (hsub_pair j₁),
                     Finset.sdiff_sdiff_eq_self (hsub_pair j₂)] using this)
        rcases hpair_rel with heq | hcompl
        · have hm : mate j₁ ∈ pairSet j₂ := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h0 | h12
          · exact hmate_ne0 j₁ h0
          · exact hjne (hmate_inj h12)
        · have ht0_in : t₀ ∈ T \ pairSet j₂ := hcompl ▸ Finset.mem_insert_self t₀ {mate j₁}
          exact (Finset.mem_sdiff.mp ht0_in).2 (Finset.mem_insert_self t₀ {mate j₂})
      have hne2 : (A ∩ B).card ≠ 2 := by
        intro h2
        have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2' : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hnot_eq_or_compl (Or.inl (h2'.symm.trans h1))
      have hne0 : (A ∩ B).card ≠ 0 := by
        intro h0
        have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
        have hun : A ∪ B = T := Finset.eq_of_subset_of_card_le hAB_sub (by omega)
        have hB_eq : B = T \ A := by
          ext v
          rw [← hun, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun hvB => ⟨Or.inr hvB, Finset.disjoint_right.mp hdisj hvB⟩,
            fun ⟨h, hna⟩ => h.elim (fun ha => (hna ha).elim) id⟩
        exact hnot_eq_or_compl (Or.inr hB_eq)
      have h1 : (A ∩ B).card = 1 := by omega
      rw [h_inter_eq, h_union_eq]
      change (A ∩ B).card = 1 ∧ (A ∪ B).card = 3
      omega
    -- Obstruction 1: at most ONE `j : Fin 3` has a `cutM X = 0` witness matching `j`.
    have hq_unique : ∀ j₁ j₂ : Fin 3,
        (∃ X : Finset V, cutM uM vM X = 0 ∧ matchesPair j₁ X) →
        (∃ Y : Finset V, cutM uM vM Y = 0 ∧ matchesPair j₂ Y) → j₁ = j₂ := by
      intro j₁ j₂ ⟨X, hqX, hmX⟩ ⟨Y, hqY, hmY⟩
      by_contra hjne
      have hqXY : cutM uM vM (X ∩ Y) = 0 := cutM_inter_eq_zero_of_zero uM vM hqX hqY
      have hc1 := (hcross_cards hjne hmX hmY).1
      have hodd : Odd (cutM uM vM (X ∩ Y)) :=
        (odd_cutM_iff_odd_inter uM vM (X ∩ Y)).mpr (by rw [hc1]; exact odd_one)
      rw [hqXY] at hodd
      obtain ⟨k, hk⟩ := hodd; omega
    -- Obstruction 2: at most ONE `j : Fin 3` has a `fluxCap X = 2` witness matching `j`.
    have hr_unique : ∀ j₁ j₂ : Fin 3,
        (∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧ fluxCap uM vM uZ vZ X = 2 ∧ matchesPair j₁ X) →
        (∃ Y : Finset V, Y.Nonempty ∧ Y ≠ Finset.univ ∧ fluxCap uM vM uZ vZ Y = 2 ∧ matchesPair j₂ Y) →
        j₁ = j₂ := by
      intro j₁ j₂ ⟨X, _, _, hrX, hmX⟩ ⟨Y, _, _, hrY, hmY⟩
      by_contra hjne
      obtain ⟨hc1, hc3⟩ := hcross_cards hjne hmX hmY
      have hXY_ne : (X ∩ Y).Nonempty := by
        have : ((X ∩ Y) ∩ T).Nonempty := Finset.card_pos.mp (by omega)
        exact this.mono Finset.inter_subset_left
      have hXY_nu : X ∩ Y ≠ Finset.univ := fun huniv => by
        rw [huniv, Finset.univ_inter] at hc1; omega
      have hXU_ne : (X ∪ Y).Nonempty := hXY_ne.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
      have hXU_nu : X ∪ Y ≠ Finset.univ := fun huniv => by
        rw [huniv, Finset.univ_inter] at hc3; omega
      have h1_ge2 := hr (X ∩ Y) hXY_ne hXY_nu
      have h2_ge2 := hr (X ∪ Y) hXU_ne hXU_nu
      have h1_odd : Odd (fluxCap uM vM uZ vZ (X ∩ Y)) :=
        (odd_fluxCap_iff_odd_inter uM vM uZ vZ (X ∩ Y)).mpr (by rw [hc1]; exact odd_one)
      have h2_odd : Odd (fluxCap uM vM uZ vZ (X ∪ Y)) :=
        (odd_fluxCap_iff_odd_inter uM vM uZ vZ (X ∪ Y)).mpr (by rw [hc3]; exact ⟨1, by omega⟩)
      have h1_ge3 : 3 ≤ fluxCap uM vM uZ vZ (X ∩ Y) := by obtain ⟨k, hk⟩ := h1_odd; omega
      have h2_ge3 : 3 ≤ fluxCap uM vM uZ vZ (X ∪ Y) := by obtain ⟨k, hk⟩ := h2_odd; omega
      have hsubm := r_submodular uM vM uZ vZ X Y
      omega
    -- Therefore some `j₀ : Fin 3` avoids BOTH obstructions!
    have hex_j : ∃ j₀ : Fin 3,
        (¬ ∃ X : Finset V, cutM uM vM X = 0 ∧ matchesPair j₀ X) ∧
        (¬ ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧ fluxCap uM vM uZ vZ X = 2 ∧ matchesPair j₀ X) := by
      let badQ (j : Fin 3) : Prop := ∃ X : Finset V, cutM uM vM X = 0 ∧ matchesPair j X
      let badR (j : Fin 3) : Prop := ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧ fluxCap uM vM uZ vZ X = 2 ∧ matchesPair j X
      by_contra hall
      push Not at hall
      have hdisj_or : ∀ j : Fin 3, badQ j ∨ badR j := fun j => by
        by_cases hq : badQ j
        · exact Or.inl hq
        · refine Or.inr (hall j fun X hX hm => hq ⟨X, hX, hm⟩)
      have h0 : badQ 0 ∨ badR 0 := hdisj_or 0
      have h1 : badQ 1 ∨ badR 1 := hdisj_or 1
      have h2 : badQ 2 ∨ badR 2 := hdisj_or 2
      rcases h0 with q0 | r0 <;> rcases h1 with q1 | r1 <;> rcases h2 with q2 | r2
      · exact absurd (hq_unique 0 1 q0 q1) (by decide)
      · exact absurd (hq_unique 0 1 q0 q1) (by decide)
      · exact absurd (hq_unique 0 2 q0 q2) (by decide)
      · exact absurd (hr_unique 1 2 r1 r2) (by decide)
      · exact absurd (hq_unique 1 2 q1 q2) (by decide)
      · exact absurd (hr_unique 0 2 r0 r2) (by decide)
      · exact absurd (hr_unique 0 1 r0 r1) (by decide)
      · exact absurd (hr_unique 0 1 r0 r1) (by decide)
    obtain ⟨j₀, hnoQ, hnoR⟩ := hex_j
    let w := wOf j₀
    have hw_in : ∀ x ∈ T, w x = 1 ∨ w x = -1 := fun x hx => by
      dsimp only [w, wOf]; split_ifs <;> simp
    have hw_out : ∀ x ∉ T, w x = 0 := fun x hx => by
      have hnt0 : x ≠ t₀ := fun h => hx (h ▸ ht₀)
      have hnm : x ≠ mate j₀ := fun h => by
        apply hx; rw [h, hTeq]; fin_cases j₀ <;> simp [mate]
      simp [w, wOf, hnt0, hnm, hx]
    have hsum_X : ∀ X : Finset V,
        ∑ x ∈ X, w x = ((X ∩ pairSet j₀).card : ℤ) - ((X ∩ (T \ pairSet j₀)).card : ℤ) := by
      intro X
      have hsub : ∑ x ∈ X, w x = ∑ x ∈ X ∩ T, w x := by
        rw [← Finset.sum_subset Finset.inter_subset_left]
        intro x hx hn
        exact hw_out x (fun hxT => hn (Finset.mem_inter.mpr ⟨hx, hxT⟩))
      rw [hsub]
      have hps_sub : pairSet j₀ ⊆ T := by
        rw [hTeq]; intro x hx; fin_cases j₀ <;> simp [pairSet, mate] at hx ⊢ <;> tauto
      have hpart : X ∩ T = (X ∩ pairSet j₀) ∪ (X ∩ (T \ pairSet j₀)) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (X ∩ pairSet j₀) (X ∩ (T \ pairSet j₀)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_inter.mp h1).2
      rw [hpart, Finset.sum_union hdisj]
      have hpos : ∑ x ∈ X ∩ pairSet j₀, w x = ((X ∩ pairSet j₀).card : ℤ) := by
        have : ∀ x ∈ X ∩ pairSet j₀, w x = 1 := fun x hx => by
          have hp := (Finset.mem_inter.mp hx).2
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hp
          simp [w, wOf, hp]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hneg : ∑ x ∈ X ∩ (T \ pairSet j₀), w x = -((X ∩ (T \ pairSet j₀)).card : ℤ) := by
        have : ∀ x ∈ X ∩ (T \ pairSet j₀), w x = -1 := fun x hx => by
          rcases Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2 with ⟨hxT, hnp⟩
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
          simp [w, wOf, hnp.1, hnp.2, hxT]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hpos, hneg]; ring
    have hpair_card : (pairSet j₀).card = 2 ∧ (T \ pairSet j₀).card = 2 := by
      have hsub : pairSet j₀ ⊆ T := by
        rw [hTeq]; intro x hx; fin_cases j₀ <;> simp [pairSet, mate] at hx ⊢ <;> tauto
      have hc : (pairSet j₀).card = 2 := by
        fin_cases j₀ <;> simp [pairSet, mate, hne01, hne02, hne03]
      exact ⟨hc, by rw [Finset.card_sdiff_of_subset hsub, hT4, hc]⟩
    have hsum0 : ∑ x : V, w x = 0 := by
      rw [hsum_X Finset.univ, Finset.univ_inter, Finset.univ_inter, hpair_card.1, hpair_card.2]
      omega
    refine ⟨w, hw_in, hw_out, hsum0, heven_of_unit w hw_in hw_out, fun X hXne hXnu => ?_⟩
    rw [hsum_X X]
    set a := (X ∩ pairSet j₀).card
    set b := (X ∩ (T \ pairSet j₀)).card
    have ha_le : a ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hpair_card.1)
    have hb_le : b ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hpair_card.2)
    have hXT_card : (X ∩ T).card = a + b := by
      have hps_sub : pairSet j₀ ⊆ T := by
        rw [hTeq]; intro x hx; fin_cases j₀ <;> simp [pairSet, mate] at hx ⊢ <;> tauto
      have hpart : X ∩ T = (X ∩ pairSet j₀) ∪ (X ∩ (T \ pairSet j₀)) := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (X ∩ pairSet j₀) (X ∩ (T \ pairSet j₀)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
          (Finset.mem_inter.mp h1).2
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hr2 := hr X hXne hXnu
    by_cases heq2 : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2)
    · -- Then `X` matches pairing `j₀`! So `cutM X ≠ 0` (hence `≥ 2` by parity) and `fluxCap X ≠ 2` (hence `≥ 4` by parity)!
      have hmatch : matchesPair j₀ X := by
        rcases heq2 with ⟨ha2, hb0⟩ | ⟨ha0, hb2⟩
        · left
          have h1 : X ∩ pairSet j₀ = pairSet j₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have h2 : X ∩ (T \ pairSet j₀) = ∅ := Finset.card_eq_zero.mp hb0
          have hps_sub : pairSet j₀ ⊆ T := by
            rw [hTeq]; intro x hx; fin_cases j₀ <;> simp [pairSet, mate] at hx ⊢ <;> tauto
          have hpart : X ∩ T = (X ∩ pairSet j₀) ∪ (X ∩ (T \ pairSet j₀)) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
          rw [hpart, h1, h2, Finset.union_empty]
        · right
          have h1 : X ∩ pairSet j₀ = ∅ := Finset.card_eq_zero.mp ha0
          have h2 : X ∩ (T \ pairSet j₀) = T \ pairSet j₀ :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hps_sub : pairSet j₀ ⊆ T := by
            rw [hTeq]; intro x hx; fin_cases j₀ <;> simp [pairSet, mate] at hx ⊢ <;> tauto
          have hpart : X ∩ T = (X ∩ pairSet j₀) ∪ (X ∩ (T \ pairSet j₀)) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
          rw [hpart, h1, h2, Finset.empty_union]
      have hq_ne0 : cutM uM vM X ≠ 0 := fun h0 => hnoQ ⟨X, h0, hmatch⟩
      have hr_ne2 : fluxCap uM vM uZ vZ X ≠ 2 := fun h2 => hnoR ⟨X, hXne, hXnu, h2, hmatch⟩
      have hcard_ev : ¬ Odd (X ∩ T).card := by rw [hXT_card]; rcases heq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
      have hq_ev : Even (cutM uM vM X) := Nat.not_odd_iff_even.mp (mt (odd_cutM_iff_odd_inter uM vM X).mp hcard_ev)
      have hr_ev : Even (fluxCap uM vM uZ vZ X) := Nat.not_odd_iff_even.mp (mt (odd_fluxCap_iff_odd_inter uM vM uZ vZ X).mp hcard_ev)
      obtain ⟨kq, hkq⟩ := hq_ev
      obtain ⟨kr, hkr⟩ := hr_ev
      rw [abs_le, abs_le]
      rcases heq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> constructor <;> omega
    · -- Otherwise `|a - b| ≤ 1`: if `0` trivial, if `1` then `a + b` is odd so `q ≥ 1` and `r ≥ 3`!
      by_cases hab : a = b
      · rw [hab, sub_self, abs_zero]
        exact ⟨Nat.cast_nonneg _, by omega⟩
      · have hdiff1 : (a : ℤ) - (b : ℤ) = 1 ∨ (a : ℤ) - (b : ℤ) = -1 := by omega
        have hodd_ab : Odd (X ∩ T).card := by
          rw [hXT_card]
          rcases hdiff1 with h1 | h1
          · exact ⟨b, by omega⟩
          · exact ⟨a, by omega⟩
        have hq1 : 1 ≤ cutM uM vM X := by
          obtain ⟨k, hk⟩ := (odd_cutM_iff_odd_inter uM vM X).mpr hodd_ab; omega
        have hr3 : 3 ≤ fluxCap uM vM uZ vZ X := by
          obtain ⟨k, hk⟩ := (odd_fluxCap_iff_odd_inter uM vM uZ vZ X).mpr hodd_ab; omega
        rw [abs_le, abs_le]
        rcases hdiff1 with h1 | h1 <;> rw [h1] <;> constructor <;> omega

/-- Direct orientation-splitting form of `exists_unit_flux_of_card_odd_le_four`. -/
theorem exists_flux_split_of_card_odd_le_four [Fintype V] [DecidableEq V]
    [Fintype EM] [DecidableEq EM] [Fintype EZ]
    (uM vM : EM → V) (uZ vZ : EZ → V)
    (hr : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → 2 ≤ fluxCap uM vM uZ vZ X)
    (hT : (oddTerminals uM vM).card ≤ 4) :
    ∃ dir : EM → Bool, ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      1 ≤ inCutM uM vM dir X + outCutZ uZ vZ X ∧
      1 ≤ outCutM uM vM dir X + outCutZ uZ vZ X := by
  obtain ⟨w, _, _, hsum0, heven, hcut⟩ :=
    exists_unit_flux_of_card_odd_le_four uM vM uZ vZ hr hT
  exact (exists_flux_split_iff uM vM uZ vZ).mpr ⟨w, hsum0, heven, hcut⟩

end FluxCriterion

/-! ## Section 2: Master Planar `≤ 8` Defective-Face Exact Three-Order Theorem -/

section PlanarEightDefects

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Master Planar `≤ 8` Defective-Face Theorem (`planar_le_eight_defects_exact_three_orders`):**
On ANY connected planar loopless digon-free oriented combinatorial map (allowing parallel
same-direction arcs) having **at most 8 defective faces anywhere** (`¬ (3 ∣ faceLoad M f)`),
there exist a 3-way arc partition `col : M.FwdDarts → Fin 3` whose three single-class reversals
are all acyclic AND three linear orders `ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)`
giving every arc **exactly 2** forward votes! -/
theorem planar_le_eight_defects_exact_three_orders (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂))
    (hdef : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 8) :
    ∃ (col : M.FwdDarts → Fin 3) (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex)),
      (∀ i : Fin 3, ∀ cyc : List M.Vertex,
        ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop) cyc) ∧
      (∀ (i : Fin 3) (e : M.FwdDarts),
        if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
        else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) ∧
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) := by
  -- Step 1: Multiplicity-3 crossing-base box decomposition on the dual.
  obtain ⟨rows, hbox, htot, hsh, hadd⟩ :=
    exists_three_crossing_outdeg_decomp (dSrc M) (dDst M) (faceLoad M)
      (sum_faceLoad M) (shore_k_ge_three M hconn hloop hnd)
  -- Step 2: Double-counting over `Fin 3` shows some row `i₀` has at most `5` odd residuals.
  have hface_cnt : ∀ f : M.Face,
      (Finset.univ.filter fun i : Fin 3 => Odd (faceLoad M f - rows i f)).card =
        if 3 ∣ faceLoad M f then 0 else 2 := by
    intro f
    have ⟨hlo0, hhi0⟩ := hbox 0 f
    have ⟨hlo1, hhi1⟩ := hbox 1 f
    have ⟨hlo2, hhi2⟩ := hbox 2 f
    have hs := hadd f
    rw [Finset.card_filter, Fin.sum_univ_three]
    set q := faceLoad M f / 3
    set r := faceLoad M f % 3
    have hdm : faceLoad M f = 3 * q + r := by omega
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with hr0 | hr1 | hr2
    · have hdvd : 3 ∣ faceLoad M f := ⟨q, by omega⟩
      rw [ite_eq_left hdvd]
      have h0 : rows 0 f = q := by omega
      have h1 : rows 1 f = q := by omega
      have h2 : rows 2 f = q := by omega
      have hev : ¬ Odd (2 * q) := by
        rw [Nat.not_odd_iff_even]; exact ⟨q, by omega⟩
      have he0 : faceLoad M f - rows 0 f = 2 * q := by omega
      have he1 : faceLoad M f - rows 1 f = 2 * q := by omega
      have he2 : faceLoad M f - rows 2 f = 2 * q := by omega
      rw [he0, he1, he2, ite_eq_right hev]
    · have hndvd : ¬ (3 ∣ faceLoad M f) := by rintro ⟨k, hk⟩; omega
      rw [ite_eq_right hndvd]
      have hev : ¬ Odd (2 * q) := by rw [Nat.not_odd_iff_even]; exact ⟨q, by omega⟩
      have hodd : Odd (2 * q + 1) := ⟨q, by omega⟩
      have hcases : (rows 0 f = q + 1 ∧ rows 1 f = q ∧ rows 2 f = q) ∨
          (rows 0 f = q ∧ rows 1 f = q + 1 ∧ rows 2 f = q) ∨
          (rows 0 f = q ∧ rows 1 f = q ∧ rows 2 f = q + 1) := by omega
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have he0 : faceLoad M f - rows 0 f = 2 * q := by omega
        have he1 : faceLoad M f - rows 1 f = 2 * q + 1 := by omega
        have he2 : faceLoad M f - rows 2 f = 2 * q + 1 := by omega
        rw [he0, he1, he2, ite_eq_right hev, ite_eq_left hodd]
      · have he0 : faceLoad M f - rows 0 f = 2 * q + 1 := by omega
        have he1 : faceLoad M f - rows 1 f = 2 * q := by omega
        have he2 : faceLoad M f - rows 2 f = 2 * q + 1 := by omega
        rw [he0, he1, he2, ite_eq_right hev, ite_eq_left hodd]
      · have he0 : faceLoad M f - rows 0 f = 2 * q + 1 := by omega
        have he1 : faceLoad M f - rows 1 f = 2 * q + 1 := by omega
        have he2 : faceLoad M f - rows 2 f = 2 * q := by omega
        rw [he0, he1, he2, ite_eq_right hev, ite_eq_left hodd]
    · have hndvd : ¬ (3 ∣ faceLoad M f) := by rintro ⟨k, hk⟩; omega
      rw [ite_eq_right hndvd]
      have hev : ¬ Odd (2 * q + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨q + 1, by omega⟩
      have hodd : Odd (2 * q + 1) := ⟨q, by omega⟩
      have hcases : (rows 0 f = q ∧ rows 1 f = q + 1 ∧ rows 2 f = q + 1) ∨
          (rows 0 f = q + 1 ∧ rows 1 f = q ∧ rows 2 f = q + 1) ∨
          (rows 0 f = q + 1 ∧ rows 1 f = q + 1 ∧ rows 2 f = q) := by omega
      rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · have he0 : faceLoad M f - rows 0 f = 2 * q + 2 := by omega
        have he1 : faceLoad M f - rows 1 f = 2 * q + 1 := by omega
        have he2 : faceLoad M f - rows 2 f = 2 * q + 1 := by omega
        rw [he0, he1, he2, ite_eq_right hev, ite_eq_left hodd]
      · have he0 : faceLoad M f - rows 0 f = 2 * q + 1 := by omega
        have he1 : faceLoad M f - rows 1 f = 2 * q + 2 := by omega
        have he2 : faceLoad M f - rows 2 f = 2 * q + 1 := by omega
        rw [he0, he1, he2, ite_eq_right hev, ite_eq_left hodd]
      · have he0 : faceLoad M f - rows 0 f = 2 * q + 1 := by omega
        have he1 : faceLoad M f - rows 1 f = 2 * q + 1 := by omega
        have he2 : faceLoad M f - rows 2 f = 2 * q + 2 := by omega
        rw [he0, he1, he2, ite_eq_right hev, ite_eq_left hodd]
  have hsum_odd : ∑ i : Fin 3, (Finset.univ.filter fun f : M.Face => Odd (faceLoad M f - rows i f)).card =
      2 * (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card := by
    calc ∑ i : Fin 3, (Finset.univ.filter fun f : M.Face => Odd (faceLoad M f - rows i f)).card
        = ∑ i : Fin 3, ∑ f : M.Face, if Odd (faceLoad M f - rows i f) then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
      _ = ∑ f : M.Face, ∑ i : Fin 3, if Odd (faceLoad M f - rows i f) then 1 else 0 := Finset.sum_comm
      _ = ∑ f : M.Face, (Finset.univ.filter fun i : Fin 3 => Odd (faceLoad M f - rows i f)).card := by
          refine Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
      _ = ∑ f : M.Face, (if 3 ∣ faceLoad M f then 0 else 2) :=
          Finset.sum_congr rfl fun f _ => hface_cnt f
      _ = ∑ f : M.Face, (if ¬ (3 ∣ faceLoad M f) then 2 else 0) :=
          Finset.sum_congr rfl fun f _ => by split_ifs <;> rfl
      _ = 2 * (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => by split_ifs <;> omega
  have hex_row : ∃ i₀ : Fin 3, (Finset.univ.filter fun f : M.Face => Odd (faceLoad M f - rows i₀ f)).card ≤ 5 := by
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    rw [Fin.sum_univ_three] at hsum_odd
    omega
  obtain ⟨i₀, hi₀_le5⟩ := hex_row
  let a := rows i₀
  have ha_cut : ∀ X : Finset M.Face, internalCount (dSrc M) (dDst M) X ≤ ∑ f ∈ X, a f := by
    intro X
    by_cases h0 : X = ∅
    · subst h0; simp [internalCount, internalEdges]
    · by_cases hu : X = Finset.univ
      · subst hu; change internalCount (dSrc M) (dDst M) Finset.univ ≤ ∑ f : M.Face, rows i₀ f
        rw [htot i₀]; exact Finset.card_le_univ _
      · dsimp only [a]; have := hsh i₀ X (Finset.nonempty_iff_ne_empty.mpr h0) hu; omega
  have ha_res : ∀ X : Finset M.Face, X.Nonempty → X ≠ Finset.univ →
      2 + 2 * internalCount (dSrc M) (dDst M) X ≤ ∑ f ∈ X, (faceLoad M f - a f) := by
    intro X hXne hXnu
    dsimp only [a]
    fin_cases i₀
    · have h1 := hsh 1 X hXne hXnu; have h2 := hsh 2 X hXne hXnu
      have heq : ∑ f ∈ X, (faceLoad M f - rows 0 f) = ∑ f ∈ X, rows 1 f + ∑ f ∈ X, rows 2 f := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ => by have := hadd f; omega
      change 2 + 2 * internalCount (dSrc M) (dDst M) X ≤ ∑ f ∈ X, (faceLoad M f - rows 0 f)
      omega
    · have h0 := hsh 0 X hXne hXnu; have h2 := hsh 2 X hXne hXnu
      have heq : ∑ f ∈ X, (faceLoad M f - rows 1 f) = ∑ f ∈ X, rows 0 f + ∑ f ∈ X, rows 2 f := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ => by have := hadd f; omega
      change 2 + 2 * internalCount (dSrc M) (dDst M) X ≤ ∑ f ∈ X, (faceLoad M f - rows 1 f)
      omega
    · have h0 := hsh 0 X hXne hXnu; have h1 := hsh 1 X hXne hXnu
      have heq : ∑ f ∈ X, (faceLoad M f - rows 2 f) = ∑ f ∈ X, rows 0 f + ∑ f ∈ X, rows 1 f := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ => by have := hadd f; omega
      change 2 + 2 * internalCount (dSrc M) (dDst M) X ≤ ∑ f ∈ X, (faceLoad M f - rows 2 f)
      omega
  -- Step 3: Realize `a` as a dual orientation `c : M.FwdDarts → Bool`.
  obtain ⟨c, hc⟩ := exists_orientation_of_outdeg_demands (dSrc M) (dDst M) a (htot i₀) ha_cut
  -- Step 4: Partition forward darts into `EM := {c = true}` and `EZ := {c = false}` (reversed).
  let EM := {e : M.FwdDarts // c e = true}
  let EZ := {e : M.FwdDarts // c e = false}
  let uM : EM → M.Face := fun e => dSrc M e.1
  let vM : EM → M.Face := fun e => dDst M e.1
  let uZ : EZ → M.Face := fun e => dDst M e.1
  let vZ : EZ → M.Face := fun e => dSrc M e.1
  -- Exact face-by-face identity: `faceLoad f - a f = degM f + 2 * #{e ∈ EZ | uZ e = f}`.
  have hres_face : ∀ f : M.Face,
      faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f =
        degM uM vM f + 2 * (Finset.univ.filter fun e : EZ => uZ e = f).card := by
    intro f
    have hle := oriOutDeg_le_faceLoad M c f
    have hsubM : degM uM vM f =
        ∑ e : M.FwdDarts, if c e = true then
          (if dSrc M e = f then 1 else 0) + (if dDst M e = f then 1 else 0) else 0 := by
      unfold degM
      simp only [Finset.card_filter]
      rw [← Finset.sum_add_distrib]
      have hbij : ∑ e : EM, ((if uM e = f then 1 else 0) + (if vM e = f then 1 else 0)) =
          ∑ e ∈ Finset.univ.filter (fun e : M.FwdDarts => c e = true),
            ((if dSrc M e = f then 1 else 0) + (if dDst M e = f then 1 else 0)) := by
        refine Finset.sum_bij (fun e _ => e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, Finset.sum_filter]
    have hsubZ : (Finset.univ.filter fun e : EZ => uZ e = f).card =
        ∑ e : M.FwdDarts, if c e = false then (if dDst M e = f then 1 else 0) else 0 := by
      simp only [Finset.card_filter]
      have hbij : ∑ e : EZ, (if uZ e = f then 1 else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : M.FwdDarts => c e = false),
            (if dDst M e = f then 1 else 0) := by
        refine Finset.sum_bij (fun e _ => e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, Finset.sum_filter]
    have hfl_sum : faceLoad M f =
        ∑ e : M.FwdDarts, ((if dSrc M e = f then 1 else 0) + 2 * (if dDst M e = f then 1 else 0)) := by
      unfold faceLoad
      simp only [Finset.card_filter]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by
        by_cases h1 : M.faceOf e.1 = f <;> by_cases h2 : M.faceOf (M.α e.1) = f <;>
          simp [dSrc, dDst, h1, h2]
    have ha_sum_f : oriOutDeg (dSrc M) (dDst M) c f =
        ∑ e : M.FwdDarts, if oriSrc (dSrc M) (dDst M) c e = f then 1 else 0 := by
      unfold oriOutDeg; simp only [Finset.card_filter]
    have hadd_eq : oriOutDeg (dSrc M) (dDst M) c f +
        (degM uM vM f + 2 * (Finset.univ.filter fun e : EZ => uZ e = f).card) = faceLoad M f := by
      rw [ha_sum_f, hsubM, hsubZ, hfl_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      cases hce : c e <;> simp only [oriSrc, hce, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] <;>
        split_ifs <;> omega
    omega
  -- Exact shore identity: `∑ f ∈ U, (faceLoad f - a f) = 2 * i(U) + fluxCap U`.
  have hres_shore : ∀ U : Finset M.Face,
      ∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) =
        2 * internalCount (dSrc M) (dDst M) U + fluxCap uM vM uZ vZ U := by
    intro U
    have h1 : ∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) =
        ∑ f ∈ U, degM uM vM f + 2 * ∑ f ∈ U, (Finset.univ.filter fun e : EZ => uZ e = f).card := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => hres_face f
    have hZ_sum : ∑ f ∈ U, (Finset.univ.filter fun e : EZ => uZ e = f).card =
        internalCount uZ vZ U + outCutZ uZ vZ U := by
      have htot : ∑ f ∈ U, (Finset.univ.filter fun e : EZ => uZ e = f).card =
          (Finset.univ.filter fun e : EZ => uZ e ∈ U).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := uZ) (t := U)]
        · refine Finset.sum_congr rfl fun f hf => ?_
          congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h ▸ hf, h⟩, fun h => h.2⟩
        · intro e he; exact (Finset.mem_filter.mp he).2
      rw [htot]
      unfold internalCount internalEdges outCutZ
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
    have hi_split : internalCount (dSrc M) (dDst M) U =
        internalCount uM vM U + internalCount uZ vZ U := by
      unfold internalCount internalEdges
      have hdisj : Disjoint
          ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U).filter fun e => c e = true)
          ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U).filter fun e => c e = false) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
      have hunion :
          ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U).filter fun e => c e = true) ∪
          ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U).filter fun e => c e = false) =
          (Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U) := by
        ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases c e <;> simp
      have hM : (Finset.univ.filter fun e : EM => uM e ∈ U ∧ vM e ∈ U).card =
          ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U).filter fun e => c e = true).card :=
        Finset.card_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩, rfl⟩)
      have hZ : (Finset.univ.filter fun e : EZ => uZ e ∈ U ∧ vZ e ∈ U).card =
          ((Finset.univ.filter fun e : M.FwdDarts => dSrc M e ∈ U ∧ dDst M e ∈ U).filter fun e => c e = false).card :=
        Finset.card_bij (fun e _ => e.1)
          (fun e he => by
            rcases (Finset.mem_filter.mp he).2 with ⟨h1', h2'⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2', h1'⟩, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => by
            rcases Finset.mem_filter.mp he with ⟨h1', h2'⟩
            rcases (Finset.mem_filter.mp h1').2 with ⟨hs, hd⟩
            exact ⟨⟨e, h2'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hs⟩, rfl⟩)
      rw [hM, hZ, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hM_sum := sum_degM_eq_two_internal_add_cutM uM vM U
    unfold fluxCap
    omega
  -- Verify hypotheses of `exists_flux_split_of_card_odd_le_four`!
  have hodd_eq : oddTerminals uM vM =
      Finset.univ.filter fun f : M.Face => Odd (faceLoad M f - rows i₀ f) := by
    ext f
    simp only [oddTerminals, Finset.mem_filter, Finset.mem_univ, true_and]
    have hf := hres_face f
    rw [hc f] at hf
    dsimp only [a] at hf
    rw [Nat.odd_iff, Nat.odd_iff]; omega
  have hT_le4 : (oddTerminals uM vM).card ≤ 4 := by
    have hev := even_card_oddTerminals uM vM
    rw [hodd_eq] at hev ⊢
    obtain ⟨k, hk⟩ := hev; omega
  have hr_ge2 : ∀ U : Finset M.Face, U.Nonempty → U ≠ Finset.univ → 2 ≤ fluxCap uM vM uZ vZ U := by
    intro U hUne hUnu
    have h1 := ha_res U hUne hUnu
    have h2 := hres_shore U
    have h3 : ∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) =
        ∑ f ∈ U, (faceLoad M f - a f) :=
      Finset.sum_congr rfl fun f _ => by rw [hc f]
    omega
  -- Step 5: Obtain the split orientation `dir : EM → Bool` and construct the 3-way arc coloring!
  obtain ⟨dir, hdir⟩ := exists_flux_split_of_card_odd_le_four uM vM uZ vZ hr_ge2 hT_le4
  let col : M.FwdDarts → Fin 3 := fun e =>
    if h : c e = true then
      if dir ⟨e, h⟩ then 1 else 2
    else 0
  have hacyc : ∀ i : Fin 3, ∀ cyc : List M.Vertex,
      ¬ IsDirCycle (flipDigraph M.src M.tgt (fun e => decide (col e = i)) hloop) cyc := by
    intro i cyc hcyc
    obtain ⟨u, w, hsc, hflip, _⟩ := isDirCycle_to_simpleCircuit hcyc
    obtain ⟨U, hUne, hUnu, hmf, hmt, _, _, hAR, _⟩ :=
      exists_shore_of_simple_circuit M hconn hP hsc
    -- No edge of `M` can violate `hflip` across `U`.
    have hno_cross_f : ∀ e : M.FwdDarts,
        decide (col e = i) = true → ¬ (M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U) := by
      intro e hfl hcr
      have hmem : (e, false) ∈ w := (hmf e).mpr hcr
      have h2 := hflip (e, false) hmem
      dsimp only at h2
      rw [hfl] at h2; exact Bool.noConfusion h2
    have hno_cross_t : ∀ e : M.FwdDarts,
        decide (col e = i) = false → ¬ (M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U) := by
      intro e hfl hcr
      have hmem : (e, true) ∈ w := (hmt e).mpr hcr
      have h2 := hflip (e, true) hmem
      dsimp only at h2
      rw [hfl] at h2; exact Bool.noConfusion h2
    fin_cases i
    · -- Color `0`: `walkA c w = 0`, contradicting `1 + i(U) ≤ ∑_{f ∈ U} a f`.
      have hA_ge1 : 1 ≤ walkA c w := by
        rw [(hAR c).1]
        have hsum : ∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ) = ((∑ f ∈ U, a f : ℕ) : ℤ) := by
          push_cast; exact Finset.sum_congr rfl fun f _ => congrArg Nat.cast (hc f)
        rw [hsum]
        have h1 := hsh i₀ U hUne hUnu
        dsimp only [a]; omega
      have hA_zero : walkA c w = 0 := by
        suffices ∀ l : List (M.FwdDarts × Bool),
            (∀ s ∈ l, s.2 = decide (col s.1 = 0)) → walkA c l = 0 from this w hflip
        intro l hl
        induction l with
        | nil => rfl
        | cons s ws ih =>
          have hs := hl s (List.mem_cons_self ..)
          have h1 : stepA c s = 0 := by
            rcases s with ⟨e, b⟩
            dsimp only at hs; rw [hs]
            cases hce : c e
            · have hcol0 : col e = 0 := by simp [col, hce]
              simp [stepA, hcol0, hce]
            · have hcol_ne0 : col e ≠ 0 := by
                dsimp only [col]; simp only [hce, ↓reduceDIte]; split_ifs <;> decide
              simp [stepA, hcol_ne0, hce]
          simp only [walkA_cons, h1, zero_add]
          exact ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      omega
    · -- Color `1`: entering count `inCutM dir U + outCutZ U = 0`, contradicting `≥ 1`!
      have hpos := (hdir U hUne hUnu).1
      have hinM0 : inCutM uM vM dir U = 0 := by
        unfold inCutM
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨hs, hd⟩
        cases hde : dir e
        · simp only [oriSrc, oriDst, hde, Bool.false_eq_true, ↓reduceIte, uM, vM, dSrc, dDst] at hs hd
          have hcol2 : col e.1 = 2 := by simp [col, e.2, hde]
          exact hno_cross_t e.1 (by rw [hcol2]; decide) ⟨hs, hd⟩
        · simp only [oriSrc, oriDst, hde, ↓reduceIte, uM, vM, dSrc, dDst] at hs hd
          have hcol1 : col e.1 = 1 := by simp [col, e.2, hde]
          exact hno_cross_f e.1 (by rw [hcol1]; decide) ⟨hd, hs⟩
      have houtZ0 : outCutZ uZ vZ U = 0 := by
        unfold outCutZ
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨hs, hd⟩
        have hcol0 : col e.1 = 0 := by simp [col, e.2]
        exact hno_cross_t e.1 (by rw [hcol0]; decide) ⟨hd, hs⟩
      omega
    · -- Color `2`: entering count `outCutM dir U + outCutZ U = 0`, contradicting `≥ 1`!
      have hpos := (hdir U hUne hUnu).2
      have houtM0 : outCutM uM vM dir U = 0 := by
        unfold outCutM
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨hs, hd⟩
        cases hde : dir e
        · simp only [oriSrc, oriDst, hde, Bool.false_eq_true, ↓reduceIte, uM, vM, dSrc, dDst] at hs hd
          have hcol2 : col e.1 = 2 := by simp [col, e.2, hde]
          exact hno_cross_f e.1 (by rw [hcol2]; decide) ⟨hs, hd⟩
        · simp only [oriSrc, oriDst, hde, ↓reduceIte, uM, vM, dSrc, dDst] at hs hd
          have hcol1 : col e.1 = 1 := by simp [col, e.2, hde]
          exact hno_cross_t e.1 (by rw [hcol1]; decide) ⟨hd, hs⟩
      have houtZ0 : outCutZ uZ vZ U = 0 := by
        unfold outCutZ
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨hs, hd⟩
        have hcol0 : col e.1 = 0 := by simp [col, e.2]
        exact hno_cross_t e.1 (by rw [hcol0]; decide) ⟨hd, hs⟩
      omega
  obtain ⟨ord, hdir_ord, hvote⟩ := exact_three_orders_of_dag_partition hloop col hacyc
  exact ⟨col, ord, hacyc, hdir_ord, hvote⟩

end PlanarEightDefects

/-! ## Section 3: Weighted Cubic-Dual Perfect-Matching 2-Dicoloring for Sphere Triangulations -/

section TriangulationWeightedMatching

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper: every orbit of size `3` under a permutation `π` is `{x, π x, π (π x)}` with `π^3 x = x`. -/
private lemma orbit_size_three_spec (π : Equiv.Perm D) (x : D)
    (h3 : orbitSize π (orbitOf π x) = 3) :
    π (π (π x)) = x ∧
    x ≠ π x ∧ x ≠ π (π x) ∧ π x ≠ π (π x) ∧
    (Finset.univ.filter fun y : D => orbitOf π y = orbitOf π x) = {x, π x, π (π x)} := by
  set S : Finset D := Finset.univ.filter fun y : D => orbitOf π y = orbitOf π x
  have hS3 : S.card = 3 := h3
  have hxS : x ∈ S := by simp [S]
  have h1S : π x ∈ S := by simp [S, orbitOf_apply]
  have h2S : π (π x) ∈ S := by simp [S, orbitOf_apply]
  have hne01 : x ≠ π x := by
    intro h
    have hfix : ∀ k : ℕ, (π ^ k) x = x := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, ← h]
    have hsub : S ⊆ {x} := by
      intro y hy
      have hsc : π.SameCycle x y := (orbitOf_eq_iff.mp (Finset.mem_filter.mp hy).2).symm
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow π x y).mp hsc
      rw [hfix k] at hk; exact Finset.mem_singleton.mpr hk.symm
    have hle := Finset.card_le_card hsub
    simp at hle; omega
  have hne02 : x ≠ π (π x) := by
    intro h
    have hper2 : ∀ k : ℕ, (π ^ k) x = x ∨ (π ^ k) x = π x := by
      intro k; induction k with
      | zero => left; simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with h0 | h1
        · right; rw [h0]
        · left; rw [h1, ← h]
    have hsub : S ⊆ {x, π x} := by
      intro y hy
      have hsc : π.SameCycle x y := (orbitOf_eq_iff.mp (Finset.mem_filter.mp hy).2).symm
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow π x y).mp hsc
      rcases hper2 k with h0 | h1
      · rw [h0] at hk; simp [hk.symm]
      · rw [h1] at hk; simp [hk.symm]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne01] at hle; omega
  have hne12 : π x ≠ π (π x) := fun h => hne01 (π.injective h)
  have h3sub : ({x, π x, π (π x)} : Finset D) ⊆ S := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have h3card : ({x, π x, π (π x)} : Finset D).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hSeq : S = {x, π x, π (π x)} :=
    (Finset.eq_of_subset_of_card_le h3sub (by omega)).symm
  have h3S : π (π (π x)) ∈ S := by simp [S, orbitOf_apply]
  rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at h3S
  have h3eq : π (π (π x)) = x := by
    rcases h3S with h | h | h
    · exact h
    · exact (hne02 (π.injective h).symm).elim
    · exact (hne01 (π.injective (π.injective h)).symm).elim
  exact ⟨h3eq, hne01, hne02, hne12, hSeq⟩

/-- In any simple triangulation (`faceDeg = 3`), every dual edge connects two DISTINCT faces. -/
theorem triangulation_dual_loopless (M : CombMap D)
    (hS : M.IsSimpleMap) (htri : ∀ f : M.Face, M.faceDeg f = 3) :
    ∀ d : D, M.faceOf d ≠ M.faceOf (M.α d) := by
  intro d heq
  obtain ⟨hφ3, _, _, _, hSet⟩ := orbit_size_three_spec M.φ d (htri (M.faceOf d))
  have hα_mem : M.α d ∈ Finset.univ.filter fun y : D => orbitOf M.φ y = orbitOf M.φ d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
  rw [hSet, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hα_mem
  have hloop_of_α_eq_φ : ∀ x : D, M.α x = M.φ x → False := by
    intro x hx
    obtain ⟨hx3, _, _, _, _⟩ := orbit_size_three_spec M.φ x (htri (M.faceOf x))
    have hφ2 : M.φ (M.φ x) = M.σ⁻¹ x := by
      rw [← hx]; simp [CombMap.φ_apply, M.α_invol]
    rw [hφ2] at hx3
    have hα_σinv : M.α (M.σ⁻¹ x) = M.σ x := by
      apply M.σ⁻¹.injective
      simpa [CombMap.φ_apply] using hx3
    have hv1 : M.vertOf (M.σ⁻¹ x) = M.vertOf x := orbitOf_symm_apply M.σ x
    have hv2 : M.vertOf (M.α (M.σ⁻¹ x)) = M.vertOf x := by
      rw [hα_σinv]; exact M.vertOf_σ x
    exact hS.1 (M.σ⁻¹ x) (hv1.trans hv2.symm)
  rcases hα_mem with h0 | h1 | h2
  · exact M.α_ne d h0
  · exact hloop_of_α_eq_φ d h1
  · have hα_d' : M.α (M.α d) = M.φ (M.α d) := by
      rw [M.α_invol, h2, hφ3]
    exact hloop_of_α_eq_φ (M.α d) hα_d'

/-- In any connected simple triangulation on `≥ 4` vertices, no two distinct darts share the same
ordered pair of incident faces (so the dual graph has NO parallel edges). -/
theorem triangulation_dual_no_parallel (M : CombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices) :
    ∀ d₁ d₂ : D, M.faceOf d₁ = M.faceOf d₂ → M.faceOf (M.α d₁) = M.faceOf (M.α d₂) → d₁ = d₂ := by
  have hstep : ∀ e₁ e₂ : D, M.faceOf e₁ = M.faceOf e₂ → M.faceOf (M.α e₁) = M.faceOf (M.α e₂) →
      e₂ = M.φ e₁ → False := by
    intro e₁ e₂ hf1 hf2 he2
    obtain ⟨hφ3_1, _, _, _, _⟩ := orbit_size_three_spec M.φ e₁ (htri (M.faceOf e₁))
    let e₃ := M.φ e₂
    have hφe3 : M.φ e₃ = e₁ := by simp only [e₃, he2, hφ3_1]
    have hvert_α : ∀ x : D, M.vertOf (M.α x) = M.vertOf (M.φ x) := fun x => by
      rw [CombMap.φ_apply]; exact (orbitOf_symm_apply M.σ (M.α x)).symm
    let v₀ := M.vertOf e₁
    let v₁ := M.vertOf e₂
    let v₂ := M.vertOf e₃
    have hα1_v : M.vertOf (M.α e₁) = v₁ := (hvert_α e₁).trans (by rw [← he2])
    have hα2_v : M.vertOf (M.α e₂) = v₂ := hvert_α e₂
    have hα3_v : M.vertOf (M.α e₃) = v₀ := (hvert_α e₃).trans (by rw [hφe3])
    have hv02 : v₀ ≠ v₂ := fun h => hS.1 e₃ (h.symm.trans hα3_v.symm)
    obtain ⟨hφ3_2, _, _, _, hSet2⟩ := orbit_size_three_spec M.φ (M.α e₁) (htri (M.faceOf (M.α e₁)))
    have hα2_mem : M.α e₂ ∈ Finset.univ.filter fun y : D => orbitOf M.φ y = orbitOf M.φ (M.α e₁) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2.symm⟩
    rw [hSet2, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hα2_mem
    have hne_e12 : e₁ ≠ e₂ := by
      have := (orbit_size_three_spec M.φ e₁ (htri (M.faceOf e₁))).2.1
      rwa [← he2] at this
    have hα2_eq : M.α e₂ = M.φ (M.φ (M.α e₁)) := by
      rcases hα2_mem with h0 | h1 | h2
      · exact (hne_e12 (M.α.injective h0.symm)).elim
      · exfalso
        have hv : M.vertOf (M.α e₂) = M.vertOf e₁ := by
          rw [h1, ← hvert_α (M.α e₁), M.α_invol]
        exact hv02 (hv.symm.trans hα2_v)
      · exact h2
    let z := M.φ (M.α e₁)
    have hz_v : M.vertOf z = v₀ := by
      dsimp only [z]; rw [← hvert_α (M.α e₁), M.α_invol]
    have hαz_v : M.vertOf (M.α z) = v₂ := by
      rw [hvert_α z]; dsimp only [z]; rw [← hα2_eq]; exact hα2_v
    have hz_eq : z = M.α e₃ :=
      hS.2 z (M.α e₃) (hz_v.trans hα3_v.symm) (hαz_v.trans (by rw [M.α_invol]))
    -- The 6 darts `{e₁, e₂, e₃, α e₁, α e₂, α e₃}` are closed under `α` and `φ`!
    let S6 : Finset D := {e₁, e₂, e₃, M.α e₁, M.α e₂, M.α e₃}
    have hS6_α : ∀ d : D, d ∈ S6 ↔ M.α d ∈ S6 := by
      have himp : ∀ d ∈ S6, M.α d ∈ S6 := fun d hd => by
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M.α_invol]
      exact fun d => ⟨himp d, fun h => M.α_invol d ▸ himp (M.α d) h⟩
    have hS6_φ : ∀ d : D, d ∈ S6 ↔ M.φ d ∈ S6 := by
      have himp : ∀ d ∈ S6, M.φ d ∈ S6 := fun d hd => by
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · right; left; exact he2.symm
        · right; right; left; rfl
        · left; exact hφe3
        · right; right; right; right; right; exact hz_eq
        · right; right; right; left; rw [hα2_eq]; exact hφ3_2
        · right; right; right; right; left; rw [← hz_eq]; exact hα2_eq.symm
      have hcard_eq : (S6.image M.φ) = S6 :=
        Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr himp)
          (by rw [Finset.card_image_of_injective _ M.φ.injective])
      intro d
      refine ⟨himp d, fun h => ?_⟩
      rw [← hcard_eq, Finset.mem_image] at h
      obtain ⟨d', hd', hdd'⟩ := h
      exact M.φ.injective hdd' ▸ hd'
    have hall_S6 : ∀ d : D, d ∈ S6 := by
      intro d
      have hcomp : M.compRel e₁ d := by
        have : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
        exact M.compOf_eq_iff.mp (Subsingleton.elim (M.compOf e₁) (M.compOf d))
      have hdrel : M.dualMap.compRel e₁ d := (M.dualMap_compRel_iff e₁ d).mpr hcomp
      exact (CombMap.compRel_invariant (M := M.dualMap) hS6_φ hS6_α hdrel).mp (by simp [S6])
    have hall_V : (Finset.univ : Finset M.Vertex) ⊆ {v₀, v₁, v₂} := by
      intro v _
      obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
      have hd := hall_S6 d
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl hα1_v)
      · exact Or.inr (Or.inr hα2_v)
      · exact Or.inl hα3_v
    have hV_le3 : M.numVertices ≤ 3 := by
      calc M.numVertices = (Finset.univ : Finset M.Vertex).card := rfl
        _ ≤ ({v₀, v₁, v₂} : Finset M.Vertex).card := Finset.card_le_card hall_V
        _ ≤ 3 := by
          calc ({v₀, v₁, v₂} : Finset M.Vertex).card ≤ ({v₁, v₂} : Finset M.Vertex).card + 1 :=
                Finset.card_insert_le _ _
            _ ≤ ({v₂} : Finset M.Vertex).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
            _ = 3 := by simp
    omega
  intro d₁ d₂ hf1 hf2
  by_contra hne
  obtain ⟨hφ3, _, _, _, hSet⟩ := orbit_size_three_spec M.φ d₁ (htri (M.faceOf d₁))
  have hd2_mem : d₂ ∈ Finset.univ.filter fun y : D => orbitOf M.φ y = orbitOf M.φ d₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1.symm⟩
  rw [hSet, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hd2_mem
  rcases hd2_mem with h0 | h1 | h2
  · exact hne h0.symm
  · exact hstep d₁ d₂ hf1 hf2 h1
  · exact hstep d₂ d₁ hf1.symm hf2.symm (by rw [h2, hφ3])

/-- The dual simple graph on `M.Face`. -/
def dualSimpleGraph (M : CombMap D) : SimpleGraph M.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ d : D, M.faceOf d = f₁ ∧ M.faceOf (M.α d) = f₂
  symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ => ⟨hne.symm, M.α d, h2, by rwa [M.α_invol]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- In a connected simple triangulation on `≥ 4` vertices, `dualSimpleGraph M` is 3-regular. -/
theorem triangulation_dualSimpleGraph_cubic (M : CombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices) :
    ∀ f : M.Face, (dualSimpleGraph M).degree f = 3 := by
  have hloop := triangulation_dual_loopless M hS htri
  have hnopar := triangulation_dual_no_parallel M hconn hS htri hV4
  intro f
  rw [← htri f, CombMap.faceDeg, orbitSize, SimpleGraph.degree, SimpleGraph.neighborFinset]
  symm
  refine Finset.card_bij (fun d _ => M.faceOf (M.α d)) (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ heq => ?_)
    (fun g hg => ?_)
  · have hfd : M.faceOf d = f := (Finset.mem_filter.mp hd).2
    rw [Set.mem_toFinset]
    exact ⟨hfd ▸ hloop d, d, hfd, rfl⟩
  · exact hnopar d₁ d₂ ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) heq
  · rw [Set.mem_toFinset] at hg
    obtain ⟨_, d, hd1, hd2⟩ := hg
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd1⟩, hd2⟩

/-- Bijection between primal forward darts `M.FwdDarts` and dual edges `(dualSimpleGraph M).edgeFinset`
on a connected simple triangulation with `≥ 4` vertices. -/
private lemma triangulation_fwd_dualEdge_bij (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices) :
    let G := dualSimpleGraph M.toCombMap
    let toEdge : M.FwdDarts → Sym2 M.Face := fun e => s(M.faceOf e.1, M.faceOf (M.α e.1))
    (∀ e : M.FwdDarts, toEdge e ∈ G.edgeFinset) ∧
    Function.Injective toEdge ∧
    (∀ g ∈ G.edgeFinset, ∃ e : M.FwdDarts, toEdge e = g) := by
  have hloop := triangulation_dual_loopless M.toCombMap hS htri
  have hnopar := triangulation_dual_no_parallel M.toCombMap hconn hS htri hV4
  intro G toEdge
  refine ⟨fun e => ?_, fun e₁ e₂ heq => ?_, fun g hg => ?_⟩
  · rw [SimpleGraph.mem_edgeFinset]
    exact ⟨hloop e.1, e.1, rfl, rfl⟩
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (hnopar e₁.1 e₂.1 h1 h2)
    · exfalso
      have hα := hnopar e₁.1 (M.α e₂.1) h1 (by rw [M.α_invol]; exact h2)
      have hdir := M.dir_α e₂.1
      rw [← hα, e₁.2, e₂.2] at hdir
      exact Bool.noConfusion hdir
  · induction g using Sym2.ind with | h f₁ f₂ =>
    have hadj : G.Adj f₁ f₂ := SimpleGraph.mem_edgeFinset.mp hg
    obtain ⟨_, d, hd1, hd2⟩ := hadj
    cases hdir : M.dir d
    · have hαdir : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
      refine ⟨⟨M.α d, hαdir⟩, ?_⟩
      simp only [toEdge, M.α_invol, hd1, hd2, Sym2.eq_swap]
    · exact ⟨⟨d, hdir⟩, by simp only [toEdge, hd1, hd2]⟩

/-- In a connected simple oriented triangulation on `≥ 4` vertices, `dualSimpleGraph M` is bridgeless. -/
theorem triangulation_dualSimpleGraph_bridgeless (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices) :
    ∀ e ∈ (dualSimpleGraph M.toCombMap).edgeSet, ¬ (dualSimpleGraph M.toCombMap).IsBridge e := by
  let G := dualSimpleGraph M.toCombMap
  rw [isBridgeless_iff_cutEdges_card_ne_one G]
  obtain ⟨hto_mem, hto_inj, hto_surj⟩ := triangulation_fwd_dualEdge_bij M hconn hS htri hV4
  intro U
  by_cases hU0 : U = ∅
  · subst hU0; rw [cutEdges_empty]; simp
  · by_cases hUu : U = Finset.univ
    · subst hUu; rw [cutEdges_univ]; simp
    · have hge3 := OrientedCombMap.simple_dual_cut_card_ge_three hconn hS
        (Finset.nonempty_iff_ne_empty.mpr hU0) hUu
      have hcard_eq : (cutEdges G U).card =
          undirCutCard (fun e : M.FwdDarts => (M.faceOf e.1, M.faceOf (M.α e.1))) U := by
        symm
        refine Finset.card_bij (fun e _ => s(M.faceOf e.1, M.faceOf (M.α e.1)))
          (fun e he => ?_) (fun _ _ _ _ h => hto_inj h) (fun g hg => ?_)
        · rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact mem_cutEdges.mpr ⟨hto_mem e, M.faceOf e.1, h1, M.faceOf (M.α e.1), h2, rfl⟩
          · exact mem_cutEdges.mpr ⟨hto_mem e, M.faceOf (M.α e.1), h2, M.faceOf e.1, h1, Sym2.eq_swap⟩
        · obtain ⟨hgG, f₁, hf₁, f₂, hf₂, rfl⟩ := mem_cutEdges.mp hg
          obtain ⟨e, heq⟩ := hto_surj s(f₁, f₂) hgG
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · dsimp only; exact Or.inl ⟨h1 ▸ hf₁, h2 ▸ hf₂⟩
          · dsimp only; exact Or.inr ⟨h1 ▸ hf₂, h2 ▸ hf₁⟩
      omega

/-- Dart-level predicate for the unique long arc (source-to-sink minority direction) of a
transitive triangular face (`faceLoad = 4` with `dir = false`, or `faceLoad = 5` with `dir = true`). -/
noncomputable def IsLongDart (M : OrientedCombMap D) (d : D) : Prop :=
  (faceLoad M (M.faceOf d) = 4 ∧ M.dir d = false) ∨
  (faceLoad M (M.faceOf d) = 5 ∧ M.dir d = true)

/-- Integer weight of a forward dart `e`: number of incident transitive faces on which `e` crosses
the long arc (0, 1, or 2). -/
noncomputable def longArcEdgeWt (M : OrientedCombMap D) (e : M.FwdDarts) : ℕ :=
  (if IsLongDart M e.1 then 1 else 0) + (if IsLongDart M (M.α e.1) then 1 else 0)

/-- Exact classification of triangular face loads and long-dart counts on a face of degree `3`. -/
private lemma triangulation_face_load_cases (M : OrientedCombMap D)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (f : M.Face) :
    let F_f : Finset D := Finset.univ.filter fun d : D => M.faceOf d = f
    let nP : ℕ := (F_f.filter fun d => M.dir d = true).card
    let nM : ℕ := (F_f.filter fun d => M.dir d = false).card
    nP + nM = 3 ∧
    faceLoad M f = nP + 2 * nM ∧
    (faceLoad M f = 3 ∨ faceLoad M f = 4 ∨ faceLoad M f = 5 ∨ faceLoad M f = 6) ∧
    (¬ (3 ∣ faceLoad M f) ↔ faceLoad M f = 4 ∨ faceLoad M f = 5) ∧
    (F_f.filter fun d => IsLongDart M d).card = if ¬ (3 ∣ faceLoad M f) then 1 else 0 := by
  intro F_f nP nM
  have hF3 : F_f.card = 3 := htri f
  have hsplit : nP + nM = 3 := by
    dsimp only [nP, nM]
    rw [← Finset.card_union_of_disjoint]
    · rw [← hF3]; congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]; cases M.dir d <;> simp
    · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
  have hP_eq : (Finset.univ.filter fun e : M.FwdDarts => M.faceOf e.1 = f).card = nP :=
    Finset.card_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, e.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hdF, hdir⟩
        exact ⟨⟨d, hdir⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hdF).2⟩, rfl⟩)
  have hM_eq : (Finset.univ.filter fun e : M.FwdDarts => M.faceOf (M.α e.1) = f).card = nM :=
    Finset.card_bij (fun e _ => M.α e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩,
        by rw [M.dir_α, e.2]; rfl⟩)
      (fun _ _ _ _ h => Subtype.ext (M.α.injective h))
      (fun d hd => by
        rcases Finset.mem_filter.mp hd with ⟨hdF, hdir⟩
        have hαdir : M.dir (M.α d) = true := by rw [M.dir_α, hdir]; rfl
        exact ⟨⟨M.α d, hαdir⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [M.α_invol]; exact (Finset.mem_filter.mp hdF).2⟩, M.α_invol d⟩)
  have hfl : faceLoad M f = nP + 2 * nM := by unfold faceLoad; rw [hP_eq, hM_eq]
  have hcases : faceLoad M f = 3 ∨ faceLoad M f = 4 ∨ faceLoad M f = 5 ∨ faceLoad M f = 6 := by omega
  have hndvd : ¬ (3 ∣ faceLoad M f) ↔ faceLoad M f = 4 ∨ faceLoad M f = 5 := by
    constructor
    · intro h; rcases hcases with h3 | h4 | h5 | h6
      · exact (h ⟨1, by omega⟩).elim
      · exact Or.inl h4
      · exact Or.inr h5
      · exact (h ⟨2, by omega⟩).elim
    · rintro (h4 | h5) ⟨k, hk⟩ <;> omega
  have hlong : (F_f.filter fun d => IsLongDart M d).card = if ¬ (3 ∣ faceLoad M f) then 1 else 0 := by
    rcases hcases with h3 | h4 | h5 | h6
    · have hdv : 3 ∣ faceLoad M f := ⟨1, by omega⟩
      rw [ite_eq_right (not_not.mpr hdv), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd hld
      have hfd : M.faceOf d = f := (Finset.mem_filter.mp hd).2
      unfold IsLongDart at hld; rw [hfd, h3] at hld; omega
    · have hnd : ¬ (3 ∣ faceLoad M f) := hndvd.mpr (Or.inl h4)
      rw [ite_eq_left hnd]
      have heq : F_f.filter (fun d => IsLongDart M d) = F_f.filter (fun d => M.dir d = false) := by
        ext d
        rw [Finset.mem_filter]
        conv_rhs => rw [Finset.mem_filter]
        unfold IsLongDart
        constructor
        · rintro ⟨hd, ⟨_, h⟩ | ⟨h5, _⟩⟩
          · exact ⟨hd, h⟩
          · rw [(Finset.mem_filter.mp hd).2, h4] at h5; omega
        · rintro ⟨hd, h⟩
          exact ⟨hd, Or.inl ⟨(Finset.mem_filter.mp hd).2 ▸ h4, h⟩⟩
      rw [heq]; change nM = 1; omega
    · have hnd : ¬ (3 ∣ faceLoad M f) := hndvd.mpr (Or.inr h5)
      rw [ite_eq_left hnd]
      have heq : F_f.filter (fun d => IsLongDart M d) = F_f.filter (fun d => M.dir d = true) := by
        ext d
        rw [Finset.mem_filter]
        conv_rhs => rw [Finset.mem_filter]
        unfold IsLongDart
        constructor
        · rintro ⟨hd, ⟨h4, _⟩ | ⟨_, h⟩⟩
          · rw [(Finset.mem_filter.mp hd).2, h5] at h4; omega
          · exact ⟨hd, h⟩
        · rintro ⟨hd, h⟩
          exact ⟨hd, Or.inr ⟨(Finset.mem_filter.mp hd).2 ▸ h5, h⟩⟩
      rw [heq]; change nP = 1; omega
    · have hdv : 3 ∣ faceLoad M f := ⟨2, by omega⟩
      rw [ite_eq_right (not_not.mpr hdv), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd hld
      have hfd : M.faceOf d = f := (Finset.mem_filter.mp hd).2
      unfold IsLongDart at hld; rw [hfd, h6] at hld; omega
  exact ⟨hsplit, hfl, hcases, hndvd, hlong⟩

/-- A separating directed simple circuit in an oriented combinatorial map: a forward simple
circuit whose dual shore `U` has vertices strictly on both sides (`U`-side and `Uᶜ`-side). -/
def IsSeparatingDirCircuit (M : OrientedCombMap D) (u : M.Vertex) (w : List (M.FwdDarts × Bool)) : Prop :=
  IsSimpleCircuit M.src M.tgt u w ∧
  (∀ s ∈ w, s.2 = false) ∧
  ∃ U : Finset M.Face,
    U.Nonempty ∧ U ≠ Finset.univ ∧
    (∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U) ∧
    (∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U) ∧
    (∃ v₁ : M.Vertex, v₁ ∉ w.map (stepSrc M.src M.tgt) ∧ ∃ f₁ ∈ U, FaceIncident M.toCombMap v₁ f₁) ∧
    (∃ v₂ : M.Vertex, v₂ ∉ w.map (stepSrc M.src M.tgt) ∧ ∃ f₂ ∉ U, FaceIncident M.toCombMap v₂ f₂)

/-- Helper: extract a monochromatic `IsDirCycle` from a failure of `HoleRotation.Digraph.IsAcyclic`. -/
private lemma exists_isDirCycle_of_transGen_stepIn {V : Type*} {D : HoleRotation.Digraph V}
    {S : Finset V} {v₀ : V} (h : Relation.TransGen (D.stepIn S) v₀ v₀) :
    ∃ cyc : List V, IsDirCycle ⟨D.adj, D.loopless⟩ cyc ∧ ∀ x ∈ cyc, x ∈ S := by
  let Dc : Coverage.Digraph V := ⟨D.adj, D.loopless⟩
  have hwalk_of_tg : ∀ {a b : V}, Relation.TransGen (D.stepIn S) a b →
      ∃ l : List V, ∃ hne : l ≠ [], l.head hne = a ∧ (∀ x ∈ l, x ∈ S) ∧
        IsDirWalk Dc l ∧ Dc.adj (l.getLast hne) b := by
    intro a b htg
    induction htg with
    | single hab =>
      exact ⟨[a], List.cons_ne_nil _ _, rfl, fun x hx => by rw [List.mem_singleton.mp hx]; exact hab.1,
        trivial, hab.2.2⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hne, hhead, hS, hwalk, hadj⟩ := ih
      refine ⟨l ++ [b], by simp, ?_, ?_, isDirWalk_append_arc hne (List.cons_ne_nil _ _) hwalk trivial hadj,
        by simp [Dc, hbc.2.2]⟩
      · rw [List.head_append_of_ne_nil hne]; exact hhead
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hS x h1
        · rw [List.mem_singleton.mp h2]; exact hbc.1
  obtain ⟨l₀, hne₀, hhead₀, hS₀, hwalk₀, hadj₀⟩ := hwalk_of_tg h
  have hclose₀ : Dc.adj (l₀.getLast hne₀) (l₀.head hne₀) := hhead₀ ▸ hadj₀
  -- Strong induction on `l.length` to eliminate duplicate vertices.
  suffices ∀ (n : ℕ) (l : List V) (hne : l ≠ []), l.length = n →
      (∀ x ∈ l, x ∈ S) → IsDirWalk Dc l → Dc.adj (l.getLast hne) (l.head hne) →
      ∃ cyc : List V, IsDirCycle Dc cyc ∧ ∀ x ∈ cyc, x ∈ S from
    this l₀.length l₀ hne₀ rfl hS₀ hwalk₀ hclose₀
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hne hn hS hwalk hclose
    by_cases hnd : l.Nodup
    · exact ⟨l, ⟨hne, hnd, hwalk, hclose⟩, hS⟩
    · have hex_dup : ∀ m : List V, ¬ m.Nodup → ∃ p₁ x p₂ p₃, m = p₁ ++ x :: p₂ ++ x :: p₃ := by
        intro m
        induction m with
        | nil => intro h; exact (h List.nodup_nil).elim
        | cons a as ihm =>
          intro h; rw [List.nodup_cons] at h
          by_cases ha : a ∈ as
          · obtain ⟨p₂, p₃, rfl⟩ := List.append_of_mem ha
            exact ⟨[], a, p₂, p₃, by simp⟩
          · obtain ⟨p₁, x, p₂, p₃, rfl⟩ := ihm (fun hnd' => h ⟨ha, hnd'⟩)
            exact ⟨a :: p₁, x, p₂, p₃, by simp⟩
      obtain ⟨p₁, x, p₂, p₃, rfl⟩ := hex_dup l hnd
      let cyc' := x :: p₂
      have hne' : cyc' ≠ [] := List.cons_ne_nil _ _
      have hwalk' : IsDirWalk Dc (x :: p₂ ++ x :: p₃) :=
        isDirWalk_of_append_right (by simpa only [List.append_assoc] using hwalk)
      have hwalk_c : IsDirWalk Dc cyc' := isDirWalk_of_append_left hwalk'
      have hclose_c : Dc.adj (cyc'.getLast hne') (cyc'.head hne') := by
        have hstep_walk : ∀ (q : List V) (hq : q ≠ []) (r : List V),
            IsDirWalk Dc (q ++ x :: r) → Dc.adj (q.getLast hq) x := by
          intro q
          induction q with
          | nil => intro hq; exact (hq rfl).elim
          | cons a as ihq =>
            intro _ r hw
            cases as with
            | nil => exact hw.1
            | cons b bs =>
              simp only [List.getLast_cons (List.cons_ne_nil b bs)]
              exact ihq (List.cons_ne_nil b bs) r hw.2
        exact hstep_walk cyc' hne' p₃ hwalk'
      have hS' : ∀ y ∈ cyc', y ∈ S := fun y hy => hS y (by
        simp only [List.mem_append, List.mem_cons]
        simp only [cyc', List.mem_cons] at hy; tauto)
      have hlt : cyc'.length < n := by rw [← hn]; simp [cyc']; omega
      exact ih cyc'.length hlt cyc' hne' rfl hS' hwalk_c hclose_c

/-- **Weighted Petersen Matching 2-Dicoloring Theorem for Sphere Triangulations:**
On any connected simple planar oriented triangulation `M` on `≥ 4` vertices with `N` transitive
faces (`¬ (3 ∣ faceLoad M f)`), if every separating directed simple circuit has length `≥ g`
and `N + N / 3 < 2 * g`, then `M.toDigraph hS` possesses an exact `2`-acyclic coloring! -/
theorem planar_triangulation_weighted_matching_two_dicoloring
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (g : ℕ)
    (hg : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → g ≤ w.length)
    (hN : let N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card
      N + N / 3 < 2 * g) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col := by
  set N := (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card
  let G := dualSimpleGraph M.toCombMap
  have hcubic := triangulation_dualSimpleGraph_cubic M.toCombMap hconn hS htri hV4
  have hbridge := triangulation_dualSimpleGraph_bridgeless M hconn hS htri hV4
  obtain ⟨hto_mem, hto_inj, hto_surj⟩ := triangulation_fwd_dualEdge_bij M hconn hS htri hV4
  let toEdge : M.FwdDarts → Sym2 M.Face := fun e => s(M.faceOf e.1, M.faceOf (M.α e.1))
  -- Real edge-weight function on `Sym2 M.Face` matching `longArcEdgeWt`.
  let wtR : Sym2 M.Face → ℝ := fun e =>
    if h : ∃ a : M.FwdDarts, toEdge a = e then (longArcEdgeWt M h.choose : ℝ) else 0
  have hwtR_toEdge : ∀ a : M.FwdDarts, wtR (toEdge a) = (longArcEdgeWt M a : ℝ) := fun a => by
    have hex : ∃ b : M.FwdDarts, toEdge b = toEdge a := ⟨a, rfl⟩
    simp only [wtR, hex, ↓reduceDIte]
    rw [hto_inj hex.choose_spec]
  -- Total weight over `G.edgeFinset` equals `N`.
  have htot_wt_nat : ∑ e : M.FwdDarts, longArcEdgeWt M e = N := by
    have hdart_sum : ∑ e : M.FwdDarts, longArcEdgeWt M e =
        ∑ d : D, if IsLongDart M d then 1 else 0 := by
      unfold longArcEdgeWt
      rw [Finset.sum_add_distrib]
      have hpos_sum : ∑ e : M.FwdDarts, (if IsLongDart M e.1 then 1 else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : D => M.dir d = true), if IsLongDart M d then 1 else 0 :=
        Finset.sum_bij (fun e _ => e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun d hd => ⟨⟨d, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      have hneg_sum : ∑ e : M.FwdDarts, (if IsLongDart M (M.α e.1) then 1 else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : D => M.dir d = false), if IsLongDart M d then 1 else 0 :=
        Finset.sum_bij (fun e _ => M.α e.1)
          (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [M.dir_α, e.2]; rfl⟩)
          (fun _ _ _ _ h => Subtype.ext (M.α.injective h))
          (fun d hd => by
            have hαdir : M.dir (M.α d) = true := by rw [M.dir_α, (Finset.mem_filter.mp hd).2]; rfl
            exact ⟨⟨M.α d, hαdir⟩, Finset.mem_univ _, M.α_invol d⟩)
          (fun _ _ => rfl)
      rw [hpos_sum, hneg_sum, ← Finset.sum_union]
      · congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases M.dir d <;> simp
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
    rw [hdart_sum]
    calc ∑ d : D, (if IsLongDart M d then 1 else 0)
        = ∑ f : M.Face, ∑ d ∈ Finset.univ.filter (fun d : D => M.faceOf d = f),
            if IsLongDart M d then 1 else 0 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := M.faceOf) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
      _ = ∑ f : M.Face, ((Finset.univ.filter (fun d : D => M.faceOf d = f)).filter fun d => IsLongDart M d).card :=
          Finset.sum_congr rfl fun f _ => by rw [Finset.card_filter]
      _ = ∑ f : M.Face, (if ¬ (3 ∣ faceLoad M f) then 1 else 0) :=
          Finset.sum_congr rfl fun f _ => (triangulation_face_load_cases M htri f).2.2.2.2
      _ = N := (Finset.card_filter _ _).symm
  have htot_wt_R : ∑ g ∈ G.edgeFinset, wtR g = (N : ℝ) := by
    have hbij : ∑ g ∈ G.edgeFinset, wtR g = ∑ e : M.FwdDarts, wtR (toEdge e) := by
      symm
      refine Finset.sum_bij (fun e _ => toEdge e) (fun e _ => hto_mem e)
        (fun _ _ _ _ h => hto_inj h) (fun g hg => ?_) (fun _ _ => rfl)
      obtain ⟨e, heq⟩ := hto_surj g hg
      exact ⟨e, Finset.mem_univ e, heq⟩
    rw [hbij]
    simp_rw [hwtR_toEdge]
    exact_mod_cast htot_wt_nat
  -- Apply Weighted Petersen (`bridgeless_cubic_exists_perfectMatching_weight_le`)!
  obtain ⟨PM, hPM, hPM_wt⟩ := bridgeless_cubic_exists_perfectMatching_weight_le G hcubic hbridge wtR
  rw [htot_wt_R] at hPM_wt
  -- Define matched edge bit `c : M.FwdDarts → Bool`: `false` on `PM`, `true` outside `PM`.
  let c : M.FwdDarts → Bool := fun e => decide (toEdge e ∉ PM)
  let matchedFwd : Finset M.FwdDarts := Finset.univ.filter fun e => toEdge e ∈ PM
  let z : ℕ := ∑ e ∈ matchedFwd, longArcEdgeWt M e
  have hz_eq_R : matchingWeight wtR PM = (z : ℝ) := by
    unfold matchingWeight
    have hbij : ∑ g ∈ PM, wtR g = ∑ e ∈ matchedFwd, wtR (toEdge e) := by
      symm
      refine Finset.sum_bij (fun e _ => toEdge e)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h => hto_inj h)
        (fun g hg => by
          obtain ⟨e, heq⟩ := hto_surj g (hPM.1.1 hg)
          dsimp only at heq
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, by dsimp only [toEdge]; rw [heq]; exact hg⟩, heq⟩)
        (fun _ _ => rfl)
    rw [hbij]
    simp_rw [hwtR_toEdge]
    exact_mod_cast rfl
  have hz_le : z ≤ N / 3 := by
    rw [hz_eq_R] at hPM_wt
    have h3z : (3 * z : ℝ) ≤ (N : ℝ) := by linarith
    have h3zN : 3 * z ≤ N := by exact_mod_cast h3z
    omega
  -- For every face `f`, there is a UNIQUE dart `d_m` in `f` whose dual edge lies in `PM`!
  have hface_match : ∀ f : M.Face,
      ∃! d : D, M.faceOf d = f ∧ s(M.faceOf d, M.faceOf (M.α d)) ∈ PM := by
    intro f
    obtain ⟨g, hgPM, hfg⟩ := hPM.2 f
    obtain ⟨e, heq⟩ := hto_surj g (hPM.1.1 hgPM)
    dsimp only at heq
    have hmem : f ∈ s(M.faceOf e.1, M.faceOf (M.α e.1)) := heq ▸ hfg
    have huniq : ∀ d₁ d₂ : D,
        (M.faceOf d₁ = f ∧ s(M.faceOf d₁, M.faceOf (M.α d₁)) ∈ PM) →
        (M.faceOf d₂ = f ∧ s(M.faceOf d₂, M.faceOf (M.α d₂)) ∈ PM) → d₁ = d₂ := by
      intro d₁ d₂ ⟨hf1, hm1⟩ ⟨hf2, hm2⟩
      have hf1_mem : f ∈ s(M.faceOf d₁, M.faceOf (M.α d₁)) := by rw [← hf1]; exact Sym2.mem_mk_left _ _
      have hf2_mem : f ∈ s(M.faceOf d₂, M.faceOf (M.α d₂)) := by rw [← hf2]; exact Sym2.mem_mk_left _ _
      have hedge_eq := hPM.1.edge_unique hm1 hm2 hf1_mem hf2_mem
      rw [Sym2.eq_iff] at hedge_eq
      rcases hedge_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact triangulation_dual_no_parallel M.toCombMap hconn hS htri hV4 d₁ d₂ h1 h2
      · exfalso; exact triangulation_dual_loopless M.toCombMap hS htri d₁ (hf1.trans (hf2.symm.trans h2.symm))
    have hePM : s(M.faceOf e.1, M.faceOf (M.α e.1)) ∈ PM := by rw [heq]; exact hgPM
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · exact ⟨e.1, ⟨h1.symm, hePM⟩, fun d hd => huniq d e.1 hd ⟨h1.symm, hePM⟩⟩
    · refine ⟨M.α e.1, ⟨h2.symm, ?_⟩, fun d hd => huniq d (M.α e.1) hd ⟨h2.symm, ?_⟩⟩
      · rw [M.α_invol, Sym2.eq_swap]; exact hePM
      · rw [M.α_invol, Sym2.eq_swap]; exact hePM
  -- Exact dart-level formula for `oriOutDeg (dSrc M) (dDst M) c f`, parity of `faceLoad - a`,
  -- and exact error `err f := 3 * a f - faceLoad M f`!
  let err : M.Face → ℤ := fun f =>
    3 * (oriOutDeg (dSrc M) (dDst M) c f : ℤ) - (faceLoad M f : ℤ)
  have hface_analysis : ∀ f : M.Face,
      let dm := (hface_match f).choose
      Even (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) ∧
      |err f| = (if ¬ (3 ∣ faceLoad M f) then 2 else 0) + (if IsLongDart M dm then 2 else 0) := by
    intro f dm
    have hdm_spec := (hface_match f).choose_spec
    have hdm_f : M.faceOf dm = f := hdm_spec.1.1
    have hdm_PM : s(M.faceOf dm, M.faceOf (M.α dm)) ∈ PM := hdm_spec.1.2
    have hdm_uniq : ∀ d : D, M.faceOf d = f → s(M.faceOf d, M.faceOf (M.α d)) ∈ PM → d = dm :=
      fun d hf hm => hdm_spec.2 d ⟨hf, hm⟩
    set F_f : Finset D := Finset.univ.filter fun d : D => M.faceOf d = f
    -- Express `oriOutDeg c f` as a sum over the 3 darts `d ∈ F_f`!
    have ha_dart : oriOutDeg (dSrc M) (dDst M) c f =
        ∑ d ∈ F_f, if (d = dm ∧ M.dir d = true) ∨ (d ≠ dm ∧ M.dir d = false) then 1 else 0 := by
      unfold oriOutDeg
      rw [Finset.card_filter]
      have hdisj : Disjoint
          (F_f.filter fun d => d = dm ∧ M.dir d = true)
          (F_f.filter fun d => d ≠ dm ∧ M.dir d = false) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
      have hrhs : ∑ d ∈ F_f, (if (d = dm ∧ M.dir d = true) ∨ (d ≠ dm ∧ M.dir d = false) then 1 else 0) =
          (F_f.filter fun d => (d = dm ∧ M.dir d = true) ∨ (d ≠ dm ∧ M.dir d = false)).card := by
        rw [Finset.card_filter]
      rw [hrhs]
      have hlhs : (∑ e : M.FwdDarts, if oriSrc (dSrc M) (dDst M) c e = f then 1 else 0) =
          (Finset.univ.filter fun e : M.FwdDarts => oriSrc (dSrc M) (dDst M) c e = f).card := by
        rw [Finset.card_filter]
      rw [hlhs]
      have hloopD := triangulation_dual_loopless M.toCombMap hS htri
      refine Finset.card_bij
        (fun e _ => if c e then M.α e.1 else e.1)
        (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_) (fun d hd => ?_)
      · have hs := (Finset.mem_filter.mp he).2
        cases hce : c e
        · simp only [oriSrc, hce, Bool.false_eq_true, ↓reduceIte, dSrc] at hs
          have hPM_e : toEdge e ∈ PM := not_not.mp (of_decide_eq_false hce)
          have hed : e.1 = dm := hdm_uniq e.1 hs hPM_e
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, F_f, Finset.mem_univ, true_and]
          exact ⟨hs, Or.inl ⟨hed, e.2⟩⟩
        · simp only [oriSrc, hce, ↓reduceIte, dDst] at hs
          have hnPM : toEdge e ∉ PM := of_decide_eq_true hce
          have hne_dm : M.α e.1 ≠ dm := fun h => by
            apply hnPM
            have : s(M.faceOf (M.α e.1), M.faceOf (M.α (M.α e.1))) ∈ PM := h ▸ hdm_PM
            rw [M.α_invol, Sym2.eq_swap] at this; exact this
          simp only [↓reduceIte, Finset.mem_filter, F_f, Finset.mem_univ, true_and]
          exact ⟨hs, Or.inr ⟨hne_dm, by rw [M.dir_α, e.2]; rfl⟩⟩
      · cases hc1 : c e₁ <;> cases hc2 : c e₂ <;> simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at heq
        · exact Subtype.ext heq
        · exfalso; have hdir := M.dir_α e₂.1; rw [← heq, e₁.2, e₂.2] at hdir; exact Bool.noConfusion hdir
        · exfalso; have hdir := M.dir_α e₁.1; rw [heq, e₁.2, e₂.2] at hdir; exact Bool.noConfusion hdir
        · exact Subtype.ext (M.α.injective heq)
      · rcases Finset.mem_filter.mp hd with ⟨hdF, ⟨rfl, hdt⟩ | ⟨hne, hdf⟩⟩
        · let e : M.FwdDarts := ⟨dm, hdt⟩
          have hce : c e = false := decide_eq_false (not_not.mpr hdm_PM)
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hce, e]⟩
          simp [oriSrc, hce, dSrc, hdm_f, e]
        · have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdf]; rfl
          let e : M.FwdDarts := ⟨M.α d, hαt⟩
          have hfd : M.faceOf d = f := (Finset.mem_filter.mp hdF).2
          have hnPM : toEdge e ∉ PM := fun hm => by
            apply hne
            apply hdm_uniq d hfd
            dsimp only [toEdge, e] at hm
            rw [M.α_invol, Sym2.eq_swap] at hm
            exact hm
          have hce : c e = true := decide_eq_true hnPM
          refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [hce, e, M.α_invol]⟩
          simp [oriSrc, hce, dDst, e, M.α_invol, hfd]
    obtain ⟨hsplit, hfl, hcases, hndvd, _⟩ := triangulation_face_load_cases M htri f
    set nP := (F_f.filter fun d => M.dir d = true).card
    set nM := (F_f.filter fun d => M.dir d = false).card
    have hdmF : dm ∈ F_f := Finset.mem_filter.mpr ⟨Finset.mem_univ dm, hdm_f⟩
    -- Compute `a f` directly from `nM` and `M.dir dm`:
    -- if `M.dir dm = true`, `a f = 1 + nM`; if `M.dir dm = false`, `a f = nM - 1`!
    have ha_val : oriOutDeg (dSrc M) (dDst M) c f =
        if M.dir dm = true then nM + 1 else nM - 1 := by
      rw [ha_dart]
      have hdm_erase : ∑ d ∈ F_f, (if (d = dm ∧ M.dir d = true) ∨ (d ≠ dm ∧ M.dir d = false) then 1 else 0) =
          (if M.dir dm = true then 1 else 0) +
          ∑ d ∈ F_f.erase dm, if M.dir d = false then 1 else 0 := by
        rw [← Finset.add_sum_erase _ _ hdmF]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hne : d ≠ dm := (Finset.mem_erase.mp hd).1
          simp [hne]
      rw [hdm_erase]
      have hnM_sum : nM = (if M.dir dm = false then 1 else 0) +
          ∑ d ∈ F_f.erase dm, if M.dir d = false then 1 else 0 := by
        dsimp only [nM]
        rw [Finset.card_filter, ← Finset.add_sum_erase _ _ hdmF]
      cases hdir_m : M.dir dm <;> simp only [hdir_m, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hnM_sum ⊢ <;> omega
    -- Check all 4 face-load cases × 2 directions of `dm`!
    have hlong_iff : IsLongDart M dm ↔
        (faceLoad M f = 4 ∧ M.dir dm = false) ∨ (faceLoad M f = 5 ∧ M.dir dm = true) := by
      unfold IsLongDart; rw [hdm_f]
    rcases hcases with h3 | h4 | h5 | h6
    · -- `faceLoad = 3`: `nM = 0`, `nP = 3`, so `M.dir dm = true` and `a = 1`.
      have hnM0 : nM = 0 := by omega
      have hdir_t : M.dir dm = true := by
        by_contra hnt
        have hdf : M.dir dm = false := Bool.eq_false_iff.mpr hnt
        have hpos : 0 < nM := Finset.card_pos.mpr ⟨dm, Finset.mem_filter.mpr ⟨hdmF, hdf⟩⟩
        omega
      have ha1 : oriOutDeg (dSrc M) (dDst M) c f = 1 := by simp [ha_val, hdir_t, hnM0]
      have hnl : ¬ IsLongDart M dm := by rw [hlong_iff, h3]; omega
      refine ⟨⟨1, by omega⟩, ?_⟩
      simp [err, ha1, h3, hnl]
    · -- `faceLoad = 4`: `nM = 1`, `nP = 2`.
      have hnM1 : nM = 1 := by omega
      cases hdir_m : M.dir dm
      · have ha0 : oriOutDeg (dSrc M) (dDst M) c f = 0 := by simp [ha_val, hdir_m, hnM1]
        have hl : IsLongDart M dm := hlong_iff.mpr (Or.inl ⟨h4, hdir_m⟩)
        refine ⟨⟨2, by omega⟩, ?_⟩
        simp [err, ha0, h4, hl]
      · have ha2 : oriOutDeg (dSrc M) (dDst M) c f = 2 := by simp [ha_val, hdir_m, hnM1]
        have hnl : ¬ IsLongDart M dm := by rw [hlong_iff, h4, hdir_m]; decide
        refine ⟨⟨1, by omega⟩, ?_⟩
        simp [err, ha2, h4, hnl]
    · -- `faceLoad = 5`: `nM = 2`, `nP = 1`.
      have hnM2 : nM = 2 := by omega
      cases hdir_m : M.dir dm
      · have ha1 : oriOutDeg (dSrc M) (dDst M) c f = 1 := by simp [ha_val, hdir_m, hnM2]
        have hnl : ¬ IsLongDart M dm := by rw [hlong_iff, h5, hdir_m]; decide
        refine ⟨⟨2, by omega⟩, ?_⟩
        simp [err, ha1, h5, hnl]
      · have ha3 : oriOutDeg (dSrc M) (dDst M) c f = 3 := by simp [ha_val, hdir_m, hnM2]
        have hl : IsLongDart M dm := hlong_iff.mpr (Or.inr ⟨h5, hdir_m⟩)
        refine ⟨⟨1, by omega⟩, ?_⟩
        simp [err, ha3, h5, hl]
    · -- `faceLoad = 6`: `nM = 3`, `nP = 0`, so `M.dir dm = false` and `a = 2`.
      have hnM3 : nM = 3 := by omega
      have hdir_f : M.dir dm = false := by
        by_contra hnf
        have hdt : M.dir dm = true := Bool.eq_true_of_not_eq_false hnf
        have hpos : 0 < nP := Finset.card_pos.mpr ⟨dm, Finset.mem_filter.mpr ⟨hdmF, hdt⟩⟩
        omega
      have ha2 : oriOutDeg (dSrc M) (dDst M) c f = 2 := by simp [ha_val, hdir_f, hnM3]
      have hnl : ¬ IsLongDart M dm := by rw [hlong_iff, h6]; omega
      refine ⟨⟨2, by omega⟩, ?_⟩
      simp [err, ha2, h6, hnl]
  -- Sum of `err f` is `0`, and sum of `|err f|` is `2 * N + 2 * z`, so every shore has `∑_{f ∈ U} err f ≤ N + z`!
  have herr_sum0 : ∑ f : M.Face, err f = 0 := by
    unfold err
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : ∑ f : M.Face, (oriOutDeg (dSrc M) (dDst M) c f : ℤ) = (Fintype.card M.FwdDarts : ℤ) := by
      rw [← Nat.cast_sum, sum_oriOutDeg]
    have h2 : ∑ f : M.Face, (faceLoad M f : ℤ) = 3 * (Fintype.card M.FwdDarts : ℤ) := by
      rw [← Nat.cast_sum, sum_faceLoad]; push_cast; rfl
    omega
  have herr_abs_sum : ∑ f : M.Face, |err f| = 2 * (N : ℤ) + 2 * (z : ℤ) := by
    have h1 : ∑ f : M.Face, |err f| =
        (∑ f : M.Face, if ¬ (3 ∣ faceLoad M f) then (2 : ℤ) else 0) +
        (∑ f : M.Face, if IsLongDart M (hface_match f).choose then (2 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ => (hface_analysis f).2
    have h2 : (∑ f : M.Face, if ¬ (3 ∣ faceLoad M f) then (2 : ℤ) else 0) = 2 * (N : ℤ) := by
      have : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card = N := rfl
      rw [← this, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by split_ifs <;> omega
    have h3_nat : (∑ f : M.Face, if IsLongDart M (hface_match f).choose then 1 else 0) = z := by
      dsimp only [z]
      unfold longArcEdgeWt
      rw [Finset.sum_add_distrib]
      have hmatch_darts :
          (Finset.univ.filter fun d : D => s(M.faceOf d, M.faceOf (M.α d)) ∈ PM) =
          (Finset.univ : Finset M.Face).image (fun f => (hface_match f).choose) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hPMd
          exact ⟨M.faceOf d, ((hface_match (M.faceOf d)).choose_spec.2 d ⟨rfl, hPMd⟩).symm⟩
        · rintro ⟨f, rfl⟩
          exact (hface_match f).choose_spec.1.2
      have hdm_inj : Function.Injective (fun f : M.Face => (hface_match f).choose) := by
        intro f₁ f₂ heq
        dsimp only at heq
        have h1 := (hface_match f₁).choose_spec.1.1
        have h2 := (hface_match f₂).choose_spec.1.1
        rw [heq] at h1; exact h1.symm.trans h2
      have hsum_img : (∑ f : M.Face, if IsLongDart M (hface_match f).choose then 1 else 0) =
          ∑ d ∈ Finset.univ.filter (fun d : D => s(M.faceOf d, M.faceOf (M.α d)) ∈ PM),
            if IsLongDart M d then 1 else 0 := by
        rw [hmatch_darts, Finset.sum_image (fun f₁ _ f₂ _ h => hdm_inj h)]
      rw [hsum_img]
      have hpos : ∑ e ∈ matchedFwd, (if IsLongDart M e.1 then 1 else 0) =
          ∑ d ∈ (Finset.univ.filter (fun d : D => s(M.faceOf d, M.faceOf (M.α d)) ∈ PM)).filter (fun d => M.dir d = true),
            if IsLongDart M d then 1 else 0 :=
        Finset.sum_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, e.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun d hd => by
            rcases Finset.mem_filter.mp hd with ⟨hdM, hdt⟩
            exact ⟨⟨d, hdt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hdM).2⟩, rfl⟩)
          (fun _ _ => rfl)
      have hneg : ∑ e ∈ matchedFwd, (if IsLongDart M (M.α e.1) then 1 else 0) =
          ∑ d ∈ (Finset.univ.filter (fun d : D => s(M.faceOf d, M.faceOf (M.α d)) ∈ PM)).filter (fun d => M.dir d = false),
            if IsLongDart M d then 1 else 0 :=
        Finset.sum_bij (fun e _ => M.α e.1)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [M.α_invol, Sym2.eq_swap]; exact (Finset.mem_filter.mp he).2⟩,
            by rw [M.dir_α, e.2]; rfl⟩)
          (fun _ _ _ _ h => Subtype.ext (M.α.injective h))
          (fun d hd => by
            rcases Finset.mem_filter.mp hd with ⟨hdM, hdf⟩
            have hαt : M.dir (M.α d) = true := by rw [M.dir_α, hdf]; rfl
            refine ⟨⟨M.α d, hαt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, M.α_invol d⟩
            dsimp only [toEdge]; rw [M.α_invol, Sym2.eq_swap]; exact (Finset.mem_filter.mp hdM).2)
          (fun _ _ => rfl)
      rw [hpos, hneg, ← Finset.sum_union]
      · congr 1; ext d; simp only [Finset.mem_union, Finset.mem_filter]; cases M.dir d <;> simp
      · exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; exact Bool.noConfusion h2
    have h3 : (∑ f : M.Face, if IsLongDart M (hface_match f).choose then (2 : ℤ) else 0) = 2 * (z : ℤ) := by
      have hZ : ((∑ f : M.Face, if IsLongDart M (hface_match f).choose then 1 else 0 : ℕ) : ℤ) = (z : ℤ) :=
        congrArg Nat.cast h3_nat
      rw [← hZ, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by split_ifs <;> simp
    rw [h1, h2, h3]
  have hshore_err_le : ∀ U : Finset M.Face, ∑ f ∈ U, err f ≤ (N : ℤ) + (z : ℤ) := by
    intro U
    have hcompl := Finset.sum_add_sum_compl U err
    rw [herr_sum0] at hcompl
    have h1 : ∑ f ∈ U, err f ≤ ∑ f ∈ U, |err f| := Finset.sum_le_sum fun f _ => le_abs_self _
    have h2 : -(∑ f ∈ U, err f) ≤ ∑ f ∈ Uᶜ, |err f| := by
      have : -(∑ f ∈ U, err f) = ∑ f ∈ Uᶜ, err f := by omega
      rw [this]; exact Finset.sum_le_sum fun f _ => le_abs_self _
    have h2' : ∑ f ∈ U, err f ≤ ∑ f ∈ Uᶜ, |err f| := by
      have : ∑ f ∈ U, err f = ∑ f ∈ Uᶜ, (-err f) := by
        rw [Finset.sum_neg_distrib]; omega
      rw [this]; exact Finset.sum_le_sum fun f _ => neg_le_abs _
    have habs_add := Finset.sum_add_sum_compl U (fun f => |err f|)
    rw [herr_abs_sum] at habs_add
    omega
  -- Integrate `c` to a global vertex 2-coloring `p : M.Vertex → Bool`!
  have heven_R : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ (∅ : Finset M.Vertex)) → Even (walkR c w) := by
    intro u w hsc _
    obtain ⟨U, _, _, _, _, _, _, hAR, _⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [(hAR c).2]
    have hsum_ev_all : ∀ S : Finset M.Face,
        Even (∑ f ∈ S, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert f s hf ih =>
        rw [Finset.sum_insert hf]
        exact (hface_analysis f).1.add ih
    have hsum_ev := hsum_ev_all U
    obtain ⟨k, hk⟩ := hsum_ev
    have hcast : ∑ f ∈ U, ((faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f : ℕ) : ℤ) =
        ((∑ f ∈ U, (faceLoad M f - oriOutDeg (dSrc M) (dDst M) c f) : ℕ) : ℤ) := by
      push_cast; rfl
    rw [hcast, hk]; push_cast
    exact ⟨(k : ℤ) - (internalCount (dSrc M) (dDst M) U : ℤ), by omega⟩
  obtain ⟨p, hp⟩ := exists_ordinary_bit_of_even_R (∅ : Finset M.Vertex) heven_R
  have hp_all : ∀ e : M.FwdDarts, c e = xor (p (M.src e)) (p (M.tgt e)) := fun e =>
    hp e (Finset.notMem_empty _) (Finset.notMem_empty _)
  -- Convert `p` to `col : M.Vertex → Fin 2` and prove `IsAcyclicColoring 2 col`!
  let col : M.Vertex → Fin 2 := fun v => if p v then 1 else 0
  refine ⟨col, fun i v htg => ?_⟩
  obtain ⟨cyc, hcyc, hcyc_S⟩ := exists_isDirCycle_of_transGen_stepIn htg
  have hloopM : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := fun e => hS.1 e.1
  have hcyc_flip : IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloopM) cyc := by
    rcases hcyc with ⟨hne, hnd_c, hwalk_c, hclose_c⟩
    exact ⟨hne, hnd_c, isDirWalk_mono (fun _ _ h => h) hwalk_c, hclose_c⟩
  obtain ⟨u, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc_flip
  have hmono : ∀ v ∈ w.map (stepSrc M.src M.tgt), p v = decide (i = 1) := by
    intro v hv
    have hvS : v ∈ Finset.univ.filter fun x : M.Vertex => col x = i := hcyc_S v (hmap ▸ hv)
    have hcv : col v = i := (Finset.mem_filter.mp hvS).2
    dsimp only [col] at hcv
    cases hpv : p v <;> rw [hpv] at hcv <;> fin_cases i <;> simp_all
  -- Every step of `w` is forward and has `c e = false`, so `walkK w = walkA c w = w.length`!
  have hKA_eq : walkK w = (w.length : ℤ) ∧ walkA c w = (w.length : ℤ) := by
    have hstep : ∀ s ∈ w, stepK s = 1 ∧ stepA c s = 1 := by
      intro s hs
      have hsf : s.2 = false := hfwd s hs
      rcases s with ⟨e, b⟩
      dsimp only at hsf; subst hsf
      have hpu := hmono (M.src e) (List.mem_map.mpr ⟨(e, false), hs, rfl⟩)
      have hpv := hmono (M.tgt e) (stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs)
      have hce : c e = false := by rw [hp_all e, hpu, hpv, Bool.xor_self]
      simp [stepK, stepA, hce]
    suffices ∀ l : List (M.FwdDarts × Bool), (∀ s ∈ l, stepK s = 1 ∧ stepA c s = 1) →
        walkK l = (l.length : ℤ) ∧ walkA c l = (l.length : ℤ) from this w hstep
    intro l hl
    induction l with
    | nil => simp
    | cons s ws ih =>
      have ⟨hk1, ha1⟩ := hl s (List.mem_cons_self ..)
      have ⟨hk2, ha2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [walkK_cons, walkA_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  obtain ⟨U, hUne, hUnu, hmf, hmt, hK_eq, _, hAR, _⟩ :=
    exists_shore_of_simple_circuit M hconn hP hsc
  -- Show BOTH sides `U` and `Uᶜ` have an off-cycle vertex (otherwise a face in `U` or `Uᶜ` has
  -- all 3 vertices monochromatic, forcing ≥ 2 matched edges incident to one face, impossible!).
  have hhas_strict_vert : ∀ (Sface : Finset M.Face), Sface.Nonempty →
      ∃ v : M.Vertex, v ∉ w.map (stepSrc M.src M.tgt) ∧ ∃ f ∈ Sface, FaceIncident M.toCombMap v f := by
    intro Sface hSne
    by_contra hall; push Not at hall
    obtain ⟨f, hfS⟩ := hSne
    obtain ⟨d, hd_f⟩ := orbitOf_surjective M.φ f
    obtain ⟨_, hne_d, _, _, _⟩ := orbit_size_three_spec M.φ d (htri (M.faceOf d))
    let d' := M.φ d
    have hd'_f : M.faceOf d' = f := (M.faceOf_φ d).trans hd_f
    -- For any dart `x` with `faceOf x = f`, BOTH endpoints of `x` lie on `w`, so `x` is matched (`∈ PM`)!
    have hmatched_of_face : ∀ x : D, M.faceOf x = f → s(M.faceOf x, M.faceOf (M.α x)) ∈ PM := by
      intro x hx
      have hv1 : M.vertOf x ∈ w.map (stepSrc M.src M.tgt) := by
        by_contra hnot; exact hall (M.vertOf x) hnot f hfS ⟨x, rfl, hx⟩
      have hv2 : M.vertOf (M.α x) ∈ w.map (stepSrc M.src M.tgt) := by
        have hinc : FaceIncident M.toCombMap (M.vertOf (M.α x)) f := by
          refine ⟨M.φ x, ?_, (M.faceOf_φ x).trans hx⟩
          rw [CombMap.φ_apply]; exact orbitOf_symm_apply M.σ (M.α x)
        by_contra hnot; exact hall (M.vertOf (M.α x)) hnot f hfS hinc
      cases hdirx : M.dir x
      · have hαt : M.dir (M.α x) = true := by rw [M.dir_α, hdirx]; rfl
        let e : M.FwdDarts := ⟨M.α x, hαt⟩
        have hce : c e = false := by
          rw [hp_all e, hmono _ (by simpa [OrientedCombMap.src, e] using hv2),
            hmono _ (by simpa [OrientedCombMap.tgt, e, M.α_invol] using hv1), Bool.xor_self]
        have hPM_e : toEdge e ∈ PM := not_not.mp (of_decide_eq_false hce)
        dsimp only [toEdge, e] at hPM_e
        rwa [M.α_invol, Sym2.eq_swap] at hPM_e
      · let e : M.FwdDarts := ⟨x, hdirx⟩
        have hce : c e = false := by
          rw [hp_all e]
          dsimp only [OrientedCombMap.src, OrientedCombMap.tgt, e]
          rw [hmono _ hv1, hmono _ hv2, Bool.xor_self]
        exact not_not.mp (of_decide_eq_false hce)
    have hm1 := hmatched_of_face d hd_f
    have hm2 := hmatched_of_face d' hd'_f
    have huniq := (hface_match f).choose_spec.2
    have h1 := huniq d ⟨hd_f, hm1⟩
    have h2 := huniq d' ⟨hd'_f, hm2⟩
    exact hne_d (h1.trans h2.symm)
  obtain ⟨v₁, hv₁_not, f₁, hf₁U, hinc₁⟩ := hhas_strict_vert U hUne
  have hUc_ne : Uᶜ.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h; exact hUnu h
  obtain ⟨v₂, hv₂_not, f₂, hf₂Uc, hinc₂⟩ := hhas_strict_vert Uᶜ hUc_ne
  have hsep : IsSeparatingDirCircuit M u w :=
    ⟨hsc, hfwd, U, hUne, hUnu, hmf, hmt,
      ⟨v₁, hv₁_not, f₁, hf₁U, hinc₁⟩,
      ⟨v₂, hv₂_not, f₂, Finset.mem_compl.mp hf₂Uc, hinc₂⟩⟩
  have hlen_ge : g ≤ w.length := hg u w hsep
  -- Finally compare `2 * w.length = ∑_{f ∈ U} err f ≤ N + z ≤ N + N / 3 < 2 * g`!
  have h2len : 2 * (w.length : ℤ) = ∑ f ∈ U, err f := by
    have hA_eq := (hAR c).1
    have herr_sum : ∑ f ∈ U, err f =
        3 * (∑ f ∈ U, (oriOutDeg (dSrc M) (dDst M) c f : ℤ)) - ∑ f ∈ U, (faceLoad M f : ℤ) := by
      unfold err; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    omega
  have hbound := hshore_err_le U
  omega

/-- **Corollary (`N ≤ 4` on ANY Simple Sphere Triangulation):**
Every connected simple planar oriented triangulation on `≥ 4` vertices with at most `4`
transitive faces possesses an exact `2`-acyclic coloring (since every simple directed cycle has
length `≥ 3`). -/
theorem planar_triangulation_le_four_transitive_two_dicoloring
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 4) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col := by
  refine planar_triangulation_weighted_matching_two_dicoloring M hconn hP hS htri hV4 3 ?_ (by omega)
  intro u w ⟨hsc, hfwd, _⟩
  have hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := fun e => hS.1 e.1
  have hnd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂) := by
    intro e₁ e₂ ⟨h1, h2⟩
    exact M.toDigraph_isOriented hS (M.src e₁) (M.tgt e₁) ⟨e₁, rfl, rfl⟩ ⟨e₂, h2.symm, h1.symm⟩
  by_contra hlt
  cases w with
  | nil => exact hsc.1 rfl
  | cons s₀ rest =>
    have hs0 : s₀.2 = false := hfwd s₀ (List.mem_cons_self ..)
    rcases s₀ with ⟨e₀, b₀⟩; dsimp only at hs0; subst hs0
    cases rest with
    | nil =>
      exact hloop e₀ (hsc.2.1.1.trans hsc.2.1.2.symm)
    | cons s₁ rest' =>
      have hs1 : s₁.2 = false := hfwd s₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      rcases s₁ with ⟨e₁, b₁⟩; dsimp only at hs1; subst hs1
      cases rest' with
      | cons _ _ => simp at hlt
      | nil =>
        exact hnd e₀ e₁ ⟨hsc.2.1.1.trans hsc.2.1.2.2.symm, hsc.2.1.2.1.symm⟩

/-- **Corollary (`N ≤ 5` when Every Separating Directed Cycle Has Length `≥ 4`):** -/
theorem planar_triangulation_sepGirth4_le_five_transitive_two_dicoloring
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hg4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → 4 ≤ w.length)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 5) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col :=
  planar_triangulation_weighted_matching_two_dicoloring M hconn hP hS htri hV4 4 hg4 (by omega)

/-- **Corollary (`N ≤ 7` when Every Separating Directed Cycle Has Length `≥ 5`):** -/
theorem planar_triangulation_sepGirth5_le_seven_transitive_two_dicoloring
    (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : ∀ f : M.Face, M.faceDeg f = 3) (hV4 : 4 ≤ M.numVertices)
    (hg5 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSeparatingDirCircuit M u w → 5 ≤ w.length)
    (hN : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 7) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col :=
  planar_triangulation_weighted_matching_two_dicoloring M hconn hP hS htri hV4 5 hg5 (by omega)

end TriangulationWeightedMatching

/-! ## Section 4: Book-Incidence König Matching & Signed Euler-Tour 2-Balancing -/

section BookIncidenceAndEulerBalancing

/-- **Bipartite 2-Coloring Criterion via `ZMod 2` Periods:**
Any multigraph `(V, E, u, v)` with no odd-length simple circuit possesses a proper 2-coloring
`col : V → Bool` with `col (u e) ≠ col (v e)` on every edge `e : E`. -/
theorem exists_bipartite_coloring_of_no_odd_circuit {V E : Type*}
    (u v : E → V)
    (hno_odd : ∀ (x : V) (w : List (E × Bool)), IsSimpleCircuit u v x w → Even w.length) :
    ∃ col : V → Bool, ∀ e : E, col (u e) ≠ col (v e) := by
  let wgt : E × Bool → ZMod 2 := fun _ => 1
  have hrev : ∀ s : E × Bool, wgt (stepRev s) = -wgt s := fun _ => by decide
  have hsum_len : ∀ l : List (E × Bool), (l.map wgt).sum = (l.length : ZMod 2) := by
    intro l; induction l with
    | nil => simp
    | cons _ ls _ => simp [wgt, add_comm]
  obtain ⟨pot, hpot⟩ := potential_of_zero_periods (src := u) (dst := v) (∅ : Set V) wgt hrev
    (fun x w hsc _ => by
      rw [hsum_len]
      obtain ⟨k, hk⟩ := hno_odd x w hsc
      rw [hk]; push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      calc (k : ZMod 2) + (k : ZMod 2) = (2 : ZMod 2) * (k : ZMod 2) := by ring
        _ = 0 := by rw [h2, zero_mul])
  refine ⟨fun x => decide (pot x = 1), fun e heq => ?_⟩
  dsimp only at heq
  have h1 : pot (v e) - pot (u e) = 1 := hpot e (Set.notMem_empty _) (Set.notMem_empty _)
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z; exact Or.inl rfl; exact Or.inr rfl
  rcases hcases (pot (u e)) with hu | hu <;> rcases hcases (pot (v e)) with hv | hv <;>
    rw [hu, hv] at heq h1 <;> simp_all

/-- Shared elements of a finite set family `elems : T → Finset A`: elements lying in at least 2 sets. -/
def sharedElems {A T : Type*} [Fintype A] [DecidableEq A] [Fintype T]
    (elems : T → Finset A) : Finset A :=
  Finset.univ.filter fun a : A => 2 ≤ (Finset.univ.filter fun t : T => a ∈ elems t).card

/-- The induced shared-element multigraph edge type for triangles having 2 shared elements outside `R`. -/
abbrev SharedPairEdge {A T : Type*} [Fintype A] [DecidableEq A] [Fintype T]
    (elems : T → Finset A) (R : Finset A) : Type _ :=
  {p : T × A × A // p.2.1 ≠ p.2.2 ∧
    p.2.1 ∈ elems p.1 ∧ p.2.2 ∈ elems p.1 ∧
    p.2.1 ∈ sharedElems elems ∧ p.2.2 ∈ sharedElems elems ∧
    p.2.1 ∉ R ∧ p.2.2 ∉ R ∧ ∀ a ∈ R, a ∉ elems p.1}

/-- **Book-Incidence König Matching Theorem (`book_incidence_cover_le_pack_add_oddHit`):**
Given a finite family of 3-element sets `elems : T → Finset A` in which every set contains at most
`2` shared elements, if a subset `R ⊆ sharedElems elems` hits every odd simple circuit of the
induced shared-element multigraph (`SharedPairEdge elems R`), then there simultaneously exist a
covering set `C : Finset A` (meeting every `elems t`) and a pairwise-disjoint packing
`P : Finset T` such that `C.card ≤ P.card + R.card`! -/
theorem book_incidence_cover_le_pack_add_oddHit {A T : Type*}
    [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
    (elems : T → Finset A)
    (hcard3 : ∀ t : T, (elems t).card = 3)
    (hle2 : ∀ t : T, (elems t ∩ sharedElems elems).card ≤ 2)
    (R : Finset A)
    (hoddHit : ∀ (x : A) (w : List (SharedPairEdge elems R × Bool)),
      IsSimpleCircuit (fun e : SharedPairEdge elems R => e.1.2.1)
        (fun e : SharedPairEdge elems R => e.1.2.2) x w → Even w.length) :
    ∃ (C : Finset A) (P : Finset T),
      (∀ t : T, ∃ a ∈ C, a ∈ elems t) ∧
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (elems t₁) (elems t₂)) ∧
      C.card ≤ P.card + R.card := by
  obtain ⟨col, hcol⟩ := exists_bipartite_coloring_of_no_odd_circuit
    (fun e : SharedPairEdge elems R => e.1.2.1)
    (fun e : SharedPairEdge elems R => e.1.2.2) hoddHit
  -- For any triangle `t` avoiding `R`, distinct shared elements in `elems t` get opposite colors.
  have hcol_opp : ∀ (t : T), (∀ a ∈ R, a ∉ elems t) →
      ∀ a₁ ∈ elems t, ∀ a₂ ∈ elems t, a₁ ≠ a₂ →
        a₁ ∈ sharedElems elems → a₂ ∈ sharedElems elems → col a₁ ≠ col a₂ := by
    intro t htR a₁ ha₁ a₂ ha₂ hne hs₁ hs₂
    have ha1R : a₁ ∉ R := fun h => htR a₁ h ha₁
    have ha2R : a₂ ∉ R := fun h => htR a₂ h ha₂
    exact hcol ⟨(t, a₁, a₂), hne, ha₁, ha₂, hs₁, hs₂, ha1R, ha2R, htR⟩
  let Trem := {t : T // ∀ a ∈ R, a ∉ elems t}
  -- Helper: every `t : Trem` has a private element whenever it has ≤ 1 shared element (in fact ALWAYS, since 3 - 2 ≥ 1!).
  have hpriv_ex : ∀ t : Trem, ∃ p ∈ elems t.1, p ∉ sharedElems elems := by
    intro t
    have hsub : (elems t.1 \ sharedElems elems).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub' : elems t.1 ⊆ sharedElems elems := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have h1 : (elems t.1 ∩ sharedElems elems).card = 3 := by
        rw [Finset.inter_eq_left.mpr hsub', hcard3 t.1]
      have h2 := hle2 t.1
      omega
    obtain ⟨p, hp⟩ := hsub
    exact ⟨p, (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
  -- Build left (`col = false` shared, else private) and right (`col = true` shared, else private) maps on `Trem`.
  let leftEnd : Trem → A := fun t =>
    if h : ∃ a ∈ elems t.1, a ∈ sharedElems elems ∧ col a = false then h.choose
    else (hpriv_ex t).choose
  let rightEnd : Trem → A := fun t =>
    if h : ∃ a ∈ elems t.1, a ∈ sharedElems elems ∧ col a = true then h.choose
    else (hpriv_ex t).choose
  have hleft_mem : ∀ t : Trem, leftEnd t ∈ elems t.1 := fun t => by
    dsimp only [leftEnd]; split_ifs with h
    · exact h.choose_spec.1
    · exact (hpriv_ex t).choose_spec.1
  have hright_mem : ∀ t : Trem, rightEnd t ∈ elems t.1 := fun t => by
    dsimp only [rightEnd]; split_ifs with h
    · exact h.choose_spec.1
    · exact (hpriv_ex t).choose_spec.1
  -- Key property: every shared element in `elems t` appears as `leftEnd t` (if `col = false`) or `rightEnd t` (if `col = true`)!
  have hshared_left : ∀ (t : Trem) (a : A), a ∈ elems t.1 → a ∈ sharedElems elems →
      col a = false → leftEnd t = a := by
    intro t a ha hs hcf
    have hex : ∃ b ∈ elems t.1, b ∈ sharedElems elems ∧ col b = false := ⟨a, ha, hs, hcf⟩
    simp only [leftEnd, hex, ↓reduceDIte]
    obtain ⟨hb_el, hb_sh, hb_cf⟩ := hex.choose_spec
    by_contra hne
    exact hcol_opp t.1 t.2 hex.choose hb_el a ha hne hb_sh hs (hb_cf.trans hcf.symm)
  have hshared_right : ∀ (t : Trem) (a : A), a ∈ elems t.1 → a ∈ sharedElems elems →
      col a = true → rightEnd t = a := by
    intro t a ha hs hct
    have hex : ∃ b ∈ elems t.1, b ∈ sharedElems elems ∧ col b = true := ⟨a, ha, hs, hct⟩
    simp only [rightEnd, hex, ↓reduceDIte]
    obtain ⟨hb_el, hb_sh, hb_ct⟩ := hex.choose_spec
    by_contra hne
    exact hcol_opp t.1 t.2 hex.choose hb_el a ha hne hb_sh hs (hb_ct.trans hct.symm)
  -- Apply König's Bipartite Matching Theorem (`MatroidIntersection.konig_bipartite_matching_of_matroid_intersection`)!
  obtain ⟨M, CL, CR, hML, hMR, hcov, hMcard⟩ :=
    konig_bipartite_matching_of_matroid_intersection leftEnd rightEnd
  let C : Finset A := R ∪ CL ∪ CR
  let P : Finset T := M.image Subtype.val
  refine ⟨C, P, fun t => ?_, fun t₁ ht₁ t₂ ht₂ hne => ?_, ?_⟩
  · by_cases hhit : ∃ a ∈ R, a ∈ elems t
    · obtain ⟨a, haR, hae⟩ := hhit
      exact ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ haR), hae⟩
    · push Not at hhit
      let t' : Trem := ⟨t, hhit⟩
      rcases hcov t' with hL | hR
      · exact ⟨leftEnd t', Finset.mem_union_left _ (Finset.mem_union_right _ hL), hleft_mem t'⟩
      · exact ⟨rightEnd t', Finset.mem_union_right _ hR, hright_mem t'⟩
  · obtain ⟨s₁, hs₁M, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨s₂, hs₂M, rfl⟩ := Finset.mem_image.mp ht₂
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have ha_shared : a ∈ sharedElems elems := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
      have hsub : ({s₁.1, s₂.1} : Finset T) ⊆ Finset.univ.filter fun t => a ∈ elems t := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁⟩
        · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₂⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at hcard; exact hcard
    cases hca : col a
    · have hl1 := hshared_left s₁ a ha₁ ha_shared hca
      have hl2 := hshared_left s₂ a ha₂ ha_shared hca
      exact hne (congrArg Subtype.val (hML s₁ hs₁M s₂ hs₂M (hl1.trans hl2.symm)))
    · have hr1 := hshared_right s₁ a ha₁ ha_shared hca
      have hr2 := hshared_right s₂ a ha₂ ha_shared hca
      exact hne (congrArg Subtype.val (hMR s₁ hs₁M s₂ hs₂M (hr1.trans hr2.symm)))
  · have hPcard : P.card = M.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hC_le : C.card ≤ R.card + CL.card + CR.card := by
      calc C.card ≤ (R ∪ CL).card + CR.card := Finset.card_union_le _ _
        _ ≤ R.card + CL.card + CR.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    omega

/-- **Exact Bipartite Book-Incidence Min-Max Equality (`τ = ν` at Arbitrary Multiplicity):** -/
theorem book_incidence_bipartite_cover_eq_pack {A T : Type*}
    [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
    (elems : T → Finset A)
    (hcard3 : ∀ t : T, (elems t).card = 3)
    (hle2 : ∀ t : T, (elems t ∩ sharedElems elems).card ≤ 2)
    (hbip : ∀ (x : A) (w : List (SharedPairEdge elems ∅ × Bool)),
      IsSimpleCircuit (fun e : SharedPairEdge elems ∅ => e.1.2.1)
        (fun e : SharedPairEdge elems ∅ => e.1.2.2) x w → Even w.length) :
    ∃ (C : Finset A) (P : Finset T),
      (∀ t : T, ∃ a ∈ C, a ∈ elems t) ∧
      (∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (elems t₁) (elems t₂)) ∧
      C.card = P.card := by
  obtain ⟨C, P, hcov, hdisj, hle⟩ :=
    book_incidence_cover_le_pack_add_oddHit elems hcard3 hle2 ∅ hbip
  simp only [Finset.card_empty, add_zero] at hle
  -- Weak duality: `P.card ≤ C.card` since each `t ∈ P` needs a distinct element of `C`.
  have hge : P.card ≤ C.card := by
    let pick : T → A := fun t => (hcov t).choose
    refine Finset.card_le_card_of_injOn pick (fun t _ => (hcov t).choose_spec.1) ?_
    intro t₁ ht₁ t₂ ht₂ heq
    by_contra hne
    dsimp only [pick] at heq
    have h1 := (hcov t₁).choose_spec.2
    have h2 := (hcov t₂).choose_spec.2
    rw [← heq] at h2
    exact Finset.disjoint_left.mp (hdisj t₁ ht₁ t₂ ht₂ hne) h1 h2
  exact ⟨C, P, hcov, hdisj, le_antisymm hle hge⟩

/-! ### Euler-Tour Alternating 2-Coloring Balance for Arbitrary Multigraphs -/

/-- Undirected connected-component relation of a multigraph `(V, E, u, v)`. -/
def MultiCompRel {V E : Type*} (u v : E → V) : V → V → Prop :=
  Relation.EqvGen fun x y => ∃ e : E, u e = x ∧ v e = y

/-- Color-`b` degree of vertex `x` under edge 2-coloring `col : E → Bool` (loops contribute `2`). -/
def colDeg {V E : Type*} [DecidableEq V] [Fintype E]
    (u v : E → V) (col : E → Bool) (b : Bool) (x : V) : ℕ :=
  (Finset.univ.filter fun e : E => col e = b ∧ u e = x).card +
  (Finset.univ.filter fun e : E => col e = b ∧ v e = x).card

/-- Helper: given a nonempty finite multigraph where every vertex has even degree and every edge
is reachable from `x₀`, construct a closed edge-simple signed walk at `x₀` covering ALL edges! -/
private lemma exists_euler_circuit_at {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (u v : E → V) (x₀ : V)
    (heven : ∀ x : V, Even (degM u v x))
    (hreach : ∀ e : E, MultiCompRel u v x₀ (u e)) :
    ∃ w : List (E × Bool),
      IsSignedWalk u v x₀ x₀ w ∧
      (w.map Prod.fst).Nodup ∧
      (∀ e : E, e ∈ w.map Prod.fst) := by
  -- Helper: given any subset `used : Finset E` whose complementary degree at every vertex is even,
  -- and any unused edge `e₁ ∉ used` incident to `y`, build a nonempty closed edge-simple walk at `y`
  -- avoiding `used`!
  have hclosed_unused : ∀ (used : Finset E) (y : V),
      (∀ x : V, Even ((Finset.univ.filter fun e : E => e ∉ used ∧ u e = x).card +
        (Finset.univ.filter fun e : E => e ∉ used ∧ v e = x).card)) →
      (∃ s₀ : E × Bool, s₀.1 ∉ used ∧ stepSrc u v s₀ = y) →
      ∃ w' : List (E × Bool),
        w' ≠ [] ∧ IsSignedWalk u v y y w' ∧ (w'.map Prod.fst).Nodup ∧
        (∀ s ∈ w', s.1 ∉ used) := by
    intro used y hev_rem ⟨s₀, hs₀_out, hs₀_src⟩
    -- Build a maximum-length edge-simple walk starting at `y` avoiding `used`.
    let Valid (w : List (E × Bool)) : Prop :=
      w ≠ [] ∧ (∃ z : V, IsSignedWalk u v y z w) ∧ (w.map Prod.fst).Nodup ∧ ∀ s ∈ w, s.1 ∉ used
    have hex_len : ∃ k : ℕ, ∃ w : List (E × Bool), Valid w ∧ w.length = k :=
      ⟨1, [s₀], ⟨List.cons_ne_nil _ _, ⟨stepDst u v s₀, hs₀_src, rfl⟩, by simp,
        fun s hs => by rw [List.mem_singleton.mp hs]; exact hs₀_out⟩, rfl⟩
    have hbound : ∀ w : List (E × Bool), Valid w → w.length ≤ Fintype.card E := fun w hw => by
      have h1 : (w.map Prod.fst).length ≤ Fintype.card E := hw.2.2.1.length_le_card
      simpa using h1
    let maxLen : ℕ := ((Finset.range (Fintype.card E + 1)).filter fun k => ∃ w, Valid w ∧ w.length = k).max'
      (by
        obtain ⟨k, w, hw, rfl⟩ := hex_len
        exact ⟨w.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound w hw; omega), w, hw, rfl⟩⟩)
    have hmax_mem : maxLen ∈ (Finset.range (Fintype.card E + 1)).filter fun k => ∃ w, Valid w ∧ w.length = k :=
      Finset.max'_mem _ _
    obtain ⟨w, hw_val, hw_len⟩ := (Finset.mem_filter.mp hmax_mem).2
    obtain ⟨hw_ne, ⟨z, hw_walk⟩, hw_nd, hw_out⟩ := hw_val
    -- Every vertex `z ≠ y` has ODD degree in `w` (visited once more on arrival than departure),
    -- so since total remaining degree is even, `z` MUST have an unused incident edge — contradicting maximality!
    have hzy : z = y := by
      by_contra hne
      -- Count incident edge-ends of `w` at `z`: equals `2 * #{departures} + 1` (odd!).
      let Wset : Finset E := (w.map Prod.fst).toFinset
      have hW_deg : ∀ x : V,
          ((Wset.filter fun e => u e = x).card + (Wset.filter fun e => v e = x).card : ℤ) =
          ((w.map (stepSrc u v)).filter (fun a => decide (a = x))).length +
          ((w.map (stepDst u v)).filter (fun a => decide (a = x))).length := by
        intro x
        have h1 : ∀ (l : List (E × Bool)), (l.map Prod.fst).Nodup →
            (((l.map Prod.fst).toFinset.filter fun e => u e = x).card +
             ((l.map Prod.fst).toFinset.filter fun e => v e = x).card : ℤ) =
            ((l.map (stepSrc u v)).filter (fun a => decide (a = x))).length +
            ((l.map (stepDst u v)).filter (fun a => decide (a = x))).length := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons s ls ih =>
            intro hnd
            rw [List.map_cons, List.nodup_cons] at hnd
            have hnm : s.1 ∉ (ls.map Prod.fst).toFinset := by simpa using hnd.1
            have hih := ih hnd.2
            simp only [List.map_cons, List.toFinset_cons, Finset.filter_insert, List.filter_cons]
            rcases s with ⟨e, b⟩
            have hfu : (Finset.filter (fun e' => u e' = x) (insert e (ls.map Prod.fst).toFinset)).card =
                (if u e = x then 1 else 0) + (Finset.filter (fun e' => u e' = x) (ls.map Prod.fst).toFinset).card := by
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => hnm (Finset.mem_filter.mp hm).1)]; omega
              · omega
            have hfv : (Finset.filter (fun e' => v e' = x) (insert e (ls.map Prod.fst).toFinset)).card =
                (if v e = x then 1 else 0) + (Finset.filter (fun e' => v e' = x) (ls.map Prod.fst).toFinset).card := by
              rw [Finset.filter_insert]
              split_ifs with h
              · rw [Finset.card_insert_of_notMem (fun hm => hnm (Finset.mem_filter.mp hm).1)]; omega
              · omega
            rw [Finset.filter_insert] at hfu hfv
            cases b <;> simp only [stepSrc, stepDst, Bool.false_eq_true, ↓reduceIte] <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hu, hv] at hfu hfv ⊢ <;> omega
        exact h1 w hw_nd
      have hbal_z :
          (((w.map (stepDst u v)).filter (fun a => decide (a = z))).length : ℤ) -
          (((w.map (stepSrc u v)).filter (fun a => decide (a = z))).length : ℤ) = 1 := by
        have haux : ∀ {a b : V} (l : List (E × Bool)), IsSignedWalk u v a b l →
            (((l.map (stepDst u v)).filter (fun t => decide (t = z))).length : ℤ) -
            (((l.map (stepSrc u v)).filter (fun t => decide (t = z))).length : ℤ) =
            (if b = z then 1 else 0) - (if a = z then 1 else 0) := by
          intro a b l hl
          induction l generalizing a with
          | nil => have hab : a = b := hl; subst hab; simp
          | cons s ls ih =>
            have h1 := ih hl.2
            simp only [List.map_cons, List.filter_cons, hl.1]
            by_cases ha : a = z <;> by_cases hd : stepDst u v s = z <;>
              simp [ha, hd] at h1 ⊢ <;> omega
        have := haux w hw_walk
        have hneq : y ≠ z := fun h => hne h.symm
        simp only [hneq, ↓reduceIte, sub_zero] at this
        exact this
      have hW_odd : Odd ((Wset.filter fun e => u e = z).card + (Wset.filter fun e => v e = z).card) := by
        have hdeg := hW_deg z
        rw [Nat.odd_iff]; omega
      have hW_disj : Disjoint Wset used := Finset.disjoint_left.mpr fun e he => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
        exact hw_out s hs
      have hrem_pos : 0 < (Finset.univ.filter fun e : E => e ∉ used ∧ e ∉ Wset ∧ u e = z).card +
          (Finset.univ.filter fun e : E => e ∉ used ∧ e ∉ Wset ∧ v e = z).card := by
        have hu_split : (Finset.univ.filter fun e : E => e ∉ used ∧ u e = z).card =
            (Wset.filter fun e => u e = z).card +
            (Finset.univ.filter fun e : E => e ∉ used ∧ e ∉ Wset ∧ u e = z).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hu, hue⟩
              by_cases hw' : e ∈ Wset
              · exact Or.inl ⟨hw', hue⟩
              · exact Or.inr ⟨hu, hw', hue⟩
            · rintro (⟨hw', hue⟩ | ⟨hu, _, hue⟩)
              · exact ⟨Finset.disjoint_left.mp hW_disj hw', hue⟩
              · exact ⟨hu, hue⟩
          · exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).1
        have hv_split : (Finset.univ.filter fun e : E => e ∉ used ∧ v e = z).card =
            (Wset.filter fun e => v e = z).card +
            (Finset.univ.filter fun e : E => e ∉ used ∧ e ∉ Wset ∧ v e = z).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hu, hve⟩
              by_cases hw' : e ∈ Wset
              · exact Or.inl ⟨hw', hve⟩
              · exact Or.inr ⟨hu, hw', hve⟩
            · rintro (⟨hw', hve⟩ | ⟨hu, _, hve⟩)
              · exact ⟨Finset.disjoint_left.mp hW_disj hw', hve⟩
              · exact ⟨hu, hve⟩
          · exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).1
        have hev_z := hev_rem z
        obtain ⟨k1, hk1⟩ := hev_z
        obtain ⟨k2, hk2⟩ := hW_odd
        omega
      -- Pick an unused edge `e_new` incident to `z` and extend `w` by 1 step!
      have hex_step : ∃ s_new : E × Bool, s_new.1 ∉ used ∧ s_new.1 ∉ Wset ∧ stepSrc u v s_new = z := by
        by_cases h1 : 0 < (Finset.univ.filter fun e : E => e ∉ used ∧ e ∉ Wset ∧ u e = z).card
        · obtain ⟨e, he⟩ := Finset.card_pos.mp h1
          rcases (Finset.mem_filter.mp he).2 with ⟨h1', h2', h3'⟩
          exact ⟨(e, false), h1', h2', h3'⟩
        · have h2 : 0 < (Finset.univ.filter fun e : E => e ∉ used ∧ e ∉ Wset ∧ v e = z).card := by omega
          obtain ⟨e, he⟩ := Finset.card_pos.mp h2
          rcases (Finset.mem_filter.mp he).2 with ⟨h1', h2', h3'⟩
          exact ⟨(e, true), h1', h2', h3'⟩
      obtain ⟨s_new, hs_out, hs_notW, hs_src⟩ := hex_step
      let w_ext := w ++ [s_new]
      have hval_ext : Valid w_ext := by
        refine ⟨by simp [w_ext], ⟨stepDst u v s_new, isSignedWalk_append hw_walk ⟨hs_src, rfl⟩⟩, ?_, ?_⟩
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hw_nd, List.nodup_singleton _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton.mp hb]
          intro heq; exact hs_notW (List.mem_toFinset.mpr (heq ▸ ha))
        · intro s hs
          rcases List.mem_append.mp hs with h1 | h2
          · exact hw_out s h1
          · rw [List.mem_singleton.mp h2]; exact hs_out
      have hle_max : w_ext.length ≤ maxLen :=
        Finset.le_max' _ w_ext.length (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := hbound w_ext hval_ext; omega), w_ext, hval_ext, rfl⟩)
      simp only [w_ext, List.length_append, List.length_singleton] at hle_max
      omega
    subst hzy
    exact ⟨w, hw_ne, hw_walk, hw_nd, hw_out⟩
  -- Now take a maximum-length closed edge-simple walk at `x₀`!
  let ClosedValid (w : List (E × Bool)) : Prop :=
    IsSignedWalk u v x₀ x₀ w ∧ (w.map Prod.fst).Nodup
  have hcb : ∀ w, ClosedValid w → w.length ≤ Fintype.card E := fun w hw => by
    simpa using hw.2.length_le_card
  let bestLen : ℕ := ((Finset.range (Fintype.card E + 1)).filter fun k => ∃ w, ClosedValid w ∧ w.length = k).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), [], ⟨rfl, List.nodup_nil⟩, rfl⟩⟩
  have hbest_mem := Finset.max'_mem
    ((Finset.range (Fintype.card E + 1)).filter fun k => ∃ w, ClosedValid w ∧ w.length = k)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), [], ⟨rfl, List.nodup_nil⟩, rfl⟩⟩
  obtain ⟨w, ⟨hw_walk, hw_nd⟩, hw_len⟩ := (Finset.mem_filter.mp hbest_mem).2
  refine ⟨w, hw_walk, hw_nd, fun e_target => ?_⟩
  by_contra hmiss
  -- Show there exists an unused edge incident to some vertex in `walkVerts u v x₀ w`!
  let Wset : Finset E := (w.map Prod.fst).toFinset
  have hmiss_W : e_target ∉ Wset := fun hm => hmiss (List.mem_toFinset.mp hm)
  have hbridge_step : ∃ y ∈ walkVerts u v x₀ w, ∃ s₀ : E × Bool, s₀.1 ∉ Wset ∧ stepSrc u v s₀ = y := by
    by_contra hno; push Not at hno
    -- Then `walkVerts u v x₀ w` is closed under `MultiCompRel`: any edge incident to a vertex
    -- in `walkVerts` MUST be in `Wset` (hence its other endpoint is also in `walkVerts`)!
    have hinv : ∀ a b : V, MultiCompRel u v a b → (a ∈ walkVerts u v x₀ w ↔ b ∈ walkVerts u v x₀ w) := by
      intro a b hab
      induction hab with
      | refl _ => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      | rel a b hrel =>
        obtain ⟨e, ha, hb⟩ := hrel
        constructor
        · intro haV
          have heW : e ∈ Wset := by
            by_contra he_notW
            exact hno a haV (e, false) he_notW ha
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heW)
          rcases s with ⟨e, b'⟩
          cases b'
          · rw [← hb]; exact stepDst_mem_map_stepSrc_of_closed hw_walk hs |> fun hm => by
              cases w with
              | nil => exact (List.not_mem_nil hs).elim
              | cons _ _ => exact (mem_walkVerts_iff_of_closed (List.cons_ne_nil _ _) hw_walk).mpr hm
          · rw [← hb]
            have hm : stepSrc u v (e, true) ∈ w.map (stepSrc u v) := List.mem_map.mpr ⟨(e, true), hs, rfl⟩
            cases w with
            | nil => exact (List.not_mem_nil hs).elim
            | cons _ _ => exact (mem_walkVerts_iff_of_closed (List.cons_ne_nil _ _) hw_walk).mpr hm
        · intro hbV
          have heW : e ∈ Wset := by
            by_contra he_notW
            exact hno b hbV (e, true) he_notW hb
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp heW)
          rcases s with ⟨e, b'⟩
          cases b'
          · rw [← ha]
            have hm : stepSrc u v (e, false) ∈ w.map (stepSrc u v) := List.mem_map.mpr ⟨(e, false), hs, rfl⟩
            cases w with
            | nil => exact (List.not_mem_nil hs).elim
            | cons _ _ => exact (mem_walkVerts_iff_of_closed (List.cons_ne_nil _ _) hw_walk).mpr hm
          · rw [← ha]
            have hm : stepDst u v (e, true) ∈ w.map (stepSrc u v) := stepDst_mem_map_stepSrc_of_closed hw_walk hs
            cases w with
            | nil => exact (List.not_mem_nil hs).elim
            | cons _ _ => exact (mem_walkVerts_iff_of_closed (List.cons_ne_nil _ _) hw_walk).mpr hm
    have hu_in : u e_target ∈ walkVerts u v x₀ w :=
      (hinv x₀ (u e_target) (hreach e_target)).mp (mem_walkVerts_self u v x₀ w)
    exact hno (u e_target) hu_in (e_target, false) hmiss_W rfl
  obtain ⟨y, hy_mem, s₀, hs₀_out, hs₀_src⟩ := hbridge_step
  -- Every vertex has even remaining degree outside `Wset`.
  have hev_rem : ∀ x : V, Even ((Finset.univ.filter fun e : E => e ∉ Wset ∧ u e = x).card +
      (Finset.univ.filter fun e : E => e ∉ Wset ∧ v e = x).card) := by
    intro x
    have hW_deg_ev : Even ((Wset.filter fun e => u e = x).card + (Wset.filter fun e => v e = x).card) := by
      have hcnt : ∀ (l : List (E × Bool)), (l.map Prod.fst).Nodup →
          ((l.map Prod.fst).toFinset.filter fun e => u e = x).card +
          ((l.map Prod.fst).toFinset.filter fun e => v e = x).card =
          ((l.map (stepSrc u v)).filter fun a => decide (a = x)).length +
          ((l.map (stepDst u v)).filter fun a => decide (a = x)).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons s ls ih =>
          intro hnd; rw [List.map_cons, List.nodup_cons] at hnd
          have hnm : s.1 ∉ (ls.map Prod.fst).toFinset := by simpa using hnd.1
          have hih := ih hnd.2
          rcases s with ⟨e, b⟩
          simp only [List.map_cons, List.toFinset_cons, List.filter_cons]
          have hfu : (Finset.filter (fun e' => u e' = x) (insert e (ls.map Prod.fst).toFinset)).card =
              (if u e = x then 1 else 0) + (Finset.filter (fun e' => u e' = x) (ls.map Prod.fst).toFinset).card := by
            rw [Finset.filter_insert]; split_ifs with h
            · rw [Finset.card_insert_of_notMem (fun hm => hnm (Finset.mem_filter.mp hm).1)]; omega
            · omega
          have hfv : (Finset.filter (fun e' => v e' = x) (insert e (ls.map Prod.fst).toFinset)).card =
              (if v e = x then 1 else 0) + (Finset.filter (fun e' => v e' = x) (ls.map Prod.fst).toFinset).card := by
            rw [Finset.filter_insert]; split_ifs with h
            · rw [Finset.card_insert_of_notMem (fun hm => hnm (Finset.mem_filter.mp hm).1)]; omega
            · omega
          cases b <;> simp only [stepSrc, stepDst, Bool.false_eq_true, ↓reduceIte] <;>
            by_cases hu : u e = x <;> by_cases hv : v e = x <;>
            simp [hu, hv] at hfu hfv ⊢ <;> omega
      rw [hcnt w hw_nd, ((map_stepDst_perm_map_stepSrc hw_walk).filter _).length_eq]
      exact ⟨((w.map (stepSrc u v)).filter fun a => decide (a = x)).length, by omega⟩
    have hu_tot : (Finset.univ.filter fun e : E => u e = x).card =
        (Wset.filter fun e => u e = x).card + (Finset.univ.filter fun e : E => e ∉ Wset ∧ u e = x).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).1
    have hv_tot : (Finset.univ.filter fun e : E => v e = x).card =
        (Wset.filter fun e => v e = x).card + (Finset.univ.filter fun e : E => e ∉ Wset ∧ v e = x).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · exact Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).1
    obtain ⟨k1, hk1⟩ := heven x
    obtain ⟨k2, hk2⟩ := hW_deg_ev
    unfold degM at hk1
    exact ⟨k1 - k2, by omega⟩
  obtain ⟨w', hw'_ne, hw'_walk, hw'_nd, hw'_out⟩ := hclosed_unused Wset y hev_rem ⟨s₀, hs₀_out, hs₀_src⟩
  -- Splice `w'` into `w` at `y`!
  have hsplit_at_y : ∀ {a b : V} (l : List (E × Bool)),
      IsSignedWalk u v a b l → y ∈ walkVerts u v a l →
      ∃ l₁ l₂ : List (E × Bool), l = l₁ ++ l₂ ∧ IsSignedWalk u v a y l₁ ∧ IsSignedWalk u v y b l₂ := by
    intro a b l hl hy
    induction l generalizing a with
    | nil =>
      simp only [walkVerts, List.mem_singleton] at hy
      exact ⟨[], [], rfl, hy.symm, hy ▸ hl⟩
    | cons s ls ih =>
      simp only [walkVerts, List.mem_cons] at hy
      rcases hy with rfl | hy'
      · exact ⟨[], s :: ls, rfl, rfl, hl⟩
      · obtain ⟨l₁, l₂, rfl, h1, h2⟩ := ih hl.2 hy'
        exact ⟨s :: l₁, l₂, rfl, ⟨hl.1, h1⟩, h2⟩
  obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := hsplit_at_y w hw_walk hy_mem
  let w_new := w₁ ++ w' ++ w₂
  have hw_new_walk : IsSignedWalk u v x₀ x₀ w_new :=
    isSignedWalk_append (isSignedWalk_append hw₁ hw'_walk) hw₂
  have hw_new_nd : (w_new.map Prod.fst).Nodup := by
    have hperm : (w_new.map Prod.fst).Perm ((w₁ ++ w₂).map Prod.fst ++ w'.map Prod.fst) := by
      simp only [w_new, List.map_append, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hw_nd, hw'_nd, fun a ha b hb heq => ?_⟩
    subst heq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    exact hw'_out s hs (List.mem_toFinset.mpr ha)
  have hle_best : w_new.length ≤ bestLen :=
    Finset.le_max' _ w_new.length (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hcb w_new ⟨hw_new_walk, hw_new_nd⟩; omega),
       w_new, ⟨hw_new_walk, hw_new_nd⟩, rfl⟩)
  have hw'_pos : 0 < w'.length := List.length_pos_of_ne_nil hw'_ne
  simp only [w_new, List.length_append] at hle_best hw_len
  omega

/-- Helper: alternating edge 2-coloring along an Euler circuit `w` starting at `x₀` has exact
color-degree discrepancy `0` everywhere if `Even |E|` and `if x = x₀ then -2 else 0` if `Odd |E|`! -/
private lemma alternating_euler_coloring_balance {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (u v : E → V) (x₀ : V) (w : List (E × Bool))
    (hw : IsSignedWalk u v x₀ x₀ w) (hnd : (w.map Prod.fst).Nodup)
    (hcov : ∀ e : E, e ∈ w.map Prod.fst) :
    ∃ col : E → Bool,
      ∀ x : V,
        (colDeg u v col true x : ℤ) - (colDeg u v col false x : ℤ) =
          if Odd (Fintype.card E) ∧ x = x₀ then -2 else 0 := by
  have hlen_eq : w.length = Fintype.card E := by
    have h1 : (w.map Prod.fst).toFinset = Finset.univ := by ext e; simp [hcov e]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ, List.length_map] at h2
    exact h2.symm
  by_cases hE0 : w.length = 0
  · have hcard0 : Fintype.card E = 0 := by omega
    have hemp : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard0
    refine ⟨fun e => hemp.elim e, fun x => ?_⟩
    simp [colDeg, Finset.eq_empty_of_isEmpty]
  · have hm_pos : 0 < w.length := Nat.pos_of_ne_zero hE0
    let idxOf : E → Fin w.length := fun e =>
      (List.mem_iff_get.mp (hcov e)).choose.cast (List.length_map Prod.fst)
    have hidx_spec : ∀ e : E, (w.get (idxOf e)).1 = e := fun e => by
      have hspec := (List.mem_iff_get.mp (hcov e)).choose_spec
      simpa [idxOf, List.get_eq_getElem] using hspec
    have hidx_inj : Function.Injective idxOf := fun e₁ e₂ h => by
      have h1 := hidx_spec e₁; rw [h, hidx_spec e₂] at h1; exact h1.symm
    have hidx_bij : Function.Bijective idxOf :=
      (Fintype.bijective_iff_injective_and_card idxOf).mpr
        ⟨hidx_inj, by rw [Fintype.card_fin, hlen_eq]⟩
    let col : E → Bool := fun e => decide (Odd (idxOf e).1)
    let sgn : Bool → ℤ := fun b => if b then 1 else -1
    have hcol_get : ∀ i : Fin w.length, col (w.get i).1 = decide (Odd i.1) := fun i => by
      dsimp only [col]
      have heq : idxOf (w.get i).1 = i := by
        have hinj_get := List.nodup_iff_injective_get.mp hnd
        have h1 : (w.map Prod.fst).get ((idxOf (w.get i).1).cast (List.length_map _).symm) =
            (w.map Prod.fst).get (i.cast (List.length_map _).symm) := by
          simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
          have := hidx_spec (w.get i).1
          simpa [List.get_eq_getElem] using this
        have h2 := hinj_get h1
        exact Fin.ext (by simpa using congrArg Fin.val h2)
      rw [heq]
    -- Reindex discrepancy as a `Fin w.length` sum and shift the `stepSrc` half by `+1 (mod m)`!
    have hchain : ∀ (i : Fin w.length),
        stepDst u v (w.get i) = stepSrc u v (w.get ⟨(i.1 + 1) % w.length, Nat.mod_lt _ hm_pos⟩) ∧
        stepSrc u v (w.get ⟨0, hm_pos⟩) = x₀ ∧
        stepDst u v (w.get ⟨w.length - 1, by omega⟩) = x₀ := by
      have haux : ∀ {a b : V} (l : List (E × Bool)), IsSignedWalk u v a b l →
          (∀ (k : ℕ) (hk : k + 1 < l.length),
            stepDst u v (l.get ⟨k, by omega⟩) = stepSrc u v (l.get ⟨k + 1, hk⟩)) ∧
          (∀ h0 : 0 < l.length, stepSrc u v (l.get ⟨0, h0⟩) = a) ∧
          (∀ h0 : 0 < l.length, stepDst u v (l.get ⟨l.length - 1, by omega⟩) = b) := by
        intro a b l
        induction l generalizing a with
        | nil => intro _; exact ⟨fun _ h => by simp at h, fun h => by simp at h, fun h => by simp at h⟩
        | cons s ws ih =>
          intro h; obtain ⟨ih1, ih2, ih3⟩ := ih h.2
          refine ⟨fun k hk => ?_, fun _ => h.1, fun _ => ?_⟩
          · cases k with
            | zero => exact (ih2 (by simp at hk; omega)).symm
            | succ k' => exact ih1 k' (by simp at hk; omega)
          · cases ws with
            | nil => exact h.2
            | cons s' ws' => exact ih3 (by simp)
      obtain ⟨h1, h2, h3⟩ := haux w hw
      intro i
      refine ⟨?_, h2 hm_pos, h3 hm_pos⟩
      by_cases hlt : i.1 + 1 < w.length
      · have hmod : (i.1 + 1) % w.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
        have hg : w.get ⟨(i.1 + 1) % w.length, Nat.mod_lt _ hm_pos⟩ = w.get ⟨i.1 + 1, hlt⟩ := by
          congr 1; exact Fin.ext hmod
        rw [hg]; exact h1 i.1 hlt
      · have hi_last : i.1 = w.length - 1 := by omega
        have hmod : (i.1 + 1) % w.length = 0 := by
          rw [show i.1 + 1 = w.length by omega, Nat.mod_self]
        have hg1 : w.get i = w.get ⟨w.length - 1, by omega⟩ := by congr 1; exact Fin.ext hi_last
        have hg2 : w.get ⟨(i.1 + 1) % w.length, Nat.mod_lt _ hm_pos⟩ = w.get ⟨0, hm_pos⟩ := by
          congr 1; exact Fin.ext hmod
        rw [hg1, hg2, h3 hm_pos, h2 hm_pos]
    refine ⟨col, fun x => ?_⟩
    have hdiscrep_sum :
        (colDeg u v col true x : ℤ) - (colDeg u v col false x : ℤ) =
        ∑ i : Fin w.length,
          sgn (decide (Odd i.1)) *
            ((if stepSrc u v (w.get i) = x then (1 : ℤ) else 0) +
             (if stepDst u v (w.get i) = x then (1 : ℤ) else 0)) := by
      have hE_sum :
          (colDeg u v col true x : ℤ) - (colDeg u v col false x : ℤ) =
          ∑ e : E, sgn (col e) * ((if u e = x then (1 : ℤ) else 0) + (if v e = x then (1 : ℤ) else 0)) := by
        unfold colDeg
        simp only [Finset.card_filter]
        push_cast
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        cases hc : col e <;> by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp [sgn, hu, hv]
      rw [hE_sum]
      refine Finset.sum_bij (fun e _ => idxOf e) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => hidx_inj h)
        (fun i _ => by obtain ⟨e, he⟩ := hidx_bij.2 i; exact ⟨e, Finset.mem_univ e, he⟩)
        (fun e _ => ?_)
      have hget : (w.get (idxOf e)).1 = e := hidx_spec e
      have hce : col e = decide (Odd (idxOf e).1) := rfl
      rw [hce]
      congr 1
      rw [List.get_eq_getElem] at hget ⊢
      cases hb : w[(idxOf e).1].2
      · simp [stepSrc, stepDst, hb, hget]
      · simp [stepSrc, stepDst, hb, hget]; ring
    rw [hdiscrep_sum]
    -- Split sum into `stepSrc` and `stepDst`, and shift `stepSrc` by `i ↦ (i + 1) % m`!
    let nextFin : Fin w.length ≃ Fin w.length :=
      { toFun := fun i => ⟨(i.1 + 1) % w.length, Nat.mod_lt _ hm_pos⟩
        invFun := fun i => ⟨(i.1 + w.length - 1) % w.length, Nat.mod_lt _ hm_pos⟩
        left_inv := fun i => Fin.ext (by
          dsimp only
          by_cases h : i.1 + 1 < w.length
          · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + w.length - 1 = i.1 + w.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          · have hi : i.1 + 1 = w.length := by omega
            rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega)
        right_inv := fun i => Fin.ext (by
          dsimp only
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (show w.length - 1 < w.length by omega),
              show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
          · rw [show i.1 + w.length - 1 = (i.1 - 1) + w.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i.1 - 1 < w.length by omega),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]) }
    have hsplit_sum :
        (∑ i : Fin w.length,
          sgn (decide (Odd i.1)) *
            ((if stepSrc u v (w.get i) = x then (1 : ℤ) else 0) +
             (if stepDst u v (w.get i) = x then (1 : ℤ) else 0))) =
        ∑ i : Fin w.length,
          (sgn (decide (Odd (nextFin i).1)) + sgn (decide (Odd i.1))) *
            (if stepDst u v (w.get i) = x then (1 : ℤ) else 0) := by
      have h1 : ∀ i : Fin w.length,
          sgn (decide (Odd i.1)) *
            ((if stepSrc u v (w.get i) = x then (1 : ℤ) else 0) +
             (if stepDst u v (w.get i) = x then (1 : ℤ) else 0)) =
          sgn (decide (Odd i.1)) * (if stepSrc u v (w.get i) = x then (1 : ℤ) else 0) +
          sgn (decide (Odd i.1)) * (if stepDst u v (w.get i) = x then (1 : ℤ) else 0) := fun i => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hshift :
          (∑ i : Fin w.length, sgn (decide (Odd i.1)) * (if stepSrc u v (w.get i) = x then (1 : ℤ) else 0)) =
          ∑ i : Fin w.length, sgn (decide (Odd (nextFin i).1)) * (if stepDst u v (w.get i) = x then (1 : ℤ) else 0) := by
        rw [← Equiv.sum_comp nextFin]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hchain i).1]; rfl
      rw [hshift, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit_sum]
    let lastIdx : Fin w.length := ⟨w.length - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)]
    have hrest0 : ∑ i ∈ Finset.univ.erase lastIdx,
        (sgn (decide (Odd (nextFin i).1)) + sgn (decide (Odd i.1))) *
          (if stepDst u v (w.get i) = x then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne_last : i ≠ lastIdx := (Finset.mem_erase.mp hi).1
      have hlt : i.1 + 1 < w.length := by
        have h1 : i.1 ≠ w.length - 1 := fun h => hne_last (Fin.ext h)
        omega
      have hnext_val : (nextFin i).1 = i.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [hnext_val]
      by_cases ho : Odd i.1
      · have hno : ¬ Odd (i.1 + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr ho
        simp [sgn, ho, hno]
      · have ho1 : Odd (i.1 + 1) := by rw [Nat.odd_add_one]; exact ho
        simp [sgn, ho, ho1]
    rw [hrest0, add_zero]
    have hnext_last : (nextFin lastIdx).1 = 0 := by
      dsimp only [nextFin, lastIdx, Equiv.coe_fn_mk]
      rw [show w.length - 1 + 1 = w.length by omega, Nat.mod_self]
    have hdst_last : stepDst u v (w.get lastIdx) = x₀ := (hchain lastIdx).2.2
    have hlast_val : lastIdx.1 = w.length - 1 := rfl
    rw [hnext_last, hdst_last, hlast_val]
    have h0not : ¬ Odd (0 : ℕ) := by decide
    rw [← hlen_eq]
    by_cases ho_m : Odd w.length
    · have hno_last : ¬ Odd (w.length - 1) := by
        obtain ⟨k, hk⟩ := ho_m
        rw [Nat.not_odd_iff_even]; exact ⟨k, by omega⟩
      by_cases hx : x = x₀
      · simp [sgn, h0not, hno_last, ho_m, hx]
      · simp [sgn, h0not, hno_last, ho_m, hx, Ne.symm hx]
    · have ho_last : Odd (w.length - 1) := by
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp ho_m
        exact ⟨k - 1, by omega⟩
      simp [sgn, h0not, ho_last, ho_m]

/-- **Signed Book / Arbitrary Multigraph Euler-Tour 2-Balancing Theorem (`euler_tour_two_coloring_balance`):**
Every finite multigraph `(V, E, u, v)` (loops and parallel edges allowed) possesses an edge
2-coloring `col : E → Bool` such that, for every connected component `C` (equivalence class of
`MultiCompRel u v`):
1. if `C` contains at least one odd-degree vertex, then every vertex `x ∈ C` has color-degree
   discrepancy `|colDeg true x - colDeg false x| ≤ 1` (in fact `0` if `deg x` is even, `1` if odd);
2. if every vertex of `C` has even degree and `C` has an EVEN number of edges, then every vertex
   `x ∈ C` has discrepancy `0`;
3. if every vertex of `C` has even degree and `C` has an ODD number of edges, then there is a
   single vertex `x₀ ∈ C` with discrepancy `|colDeg true x₀ - colDeg false x₀| = 2`, and every
   other vertex `x ∈ C` (`x ≠ x₀`) has discrepancy `0`. -/
theorem euler_tour_two_coloring_balance {V E : Type*}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (u v : E → V) :
    ∃ col : E → Bool,
      ∀ x₀ : V,
        let C : Finset V := Finset.univ.filter fun x => MultiCompRel u v x₀ x
        let EC : Finset E := Finset.univ.filter fun e => u e ∈ C
        ((∃ y ∈ C, Odd (degM u v y)) →
          ∀ x ∈ C, |(colDeg u v col true x : ℤ) - (colDeg u v col false x : ℤ)| ≤ 1) ∧
        ((∀ y ∈ C, Even (degM u v y)) → Even EC.card →
          ∀ x ∈ C, (colDeg u v col true x : ℤ) - (colDeg u v col false x : ℤ) = 0) ∧
        ((∀ y ∈ C, Even (degM u v y)) → Odd EC.card →
          ∃ r ∈ C,
            |(colDeg u v col true r : ℤ) - (colDeg u v col false r : ℤ)| = 2 ∧
            ∀ x ∈ C, x ≠ r → (colDeg u v col true x : ℤ) - (colDeg u v col false x : ℤ) = 0) := by
  -- Work independently on each connected component quotient `Q := Quotient (compSetoid)`.
  let compSetoid : Setoid V := ⟨MultiCompRel u v, Relation.EqvGen.is_equivalence _⟩
  let Q := Quotient compSetoid
  let qOf : V → Q := Quotient.mk compSetoid
  have hcomp_edge : ∀ e : E, qOf (u e) = qOf (v e) := fun e =>
    Quotient.sound (Relation.EqvGen.rel (u e) (v e) ⟨e, rfl, rfl⟩)
  -- For each component `q : Q`, construct a balanced edge 2-coloring on `Eq := {e // qOf (u e) = q}`!
  have hcomp_col : ∀ q : Q,
      let Vq := {x : V // qOf x = q}
      let Eq := {e : E // qOf (u e) = q}
      let uq : Eq → Vq := fun e => ⟨u e.1, e.2⟩
      let vq : Eq → Vq := fun e => ⟨v e.1, (hcomp_edge e.1).symm.trans e.2⟩
      ∃ colq : Eq → Bool,
        ((∃ y : Vq, Odd (degM uq vq y)) →
          ∀ x : Vq, |(colDeg uq vq colq true x : ℤ) - (colDeg uq vq colq false x : ℤ)| ≤ 1) ∧
        ((∀ y : Vq, Even (degM uq vq y)) → Even (Fintype.card Eq) →
          ∀ x : Vq, (colDeg uq vq colq true x : ℤ) - (colDeg uq vq colq false x : ℤ) = 0) ∧
        ((∀ y : Vq, Even (degM uq vq y)) → Odd (Fintype.card Eq) →
          ∃ r : Vq,
            |(colDeg uq vq colq true r : ℤ) - (colDeg uq vq colq false r : ℤ)| = 2 ∧
            ∀ x : Vq, x ≠ r → (colDeg uq vq colq true x : ℤ) - (colDeg uq vq colq false x : ℤ) = 0) := by
    intro q Vq Eq uq vq
    obtain ⟨r₀_val, hr₀⟩ := Quotient.exists_rep q
    let r₀ : Vq := ⟨r₀_val, hr₀⟩
    have hreach_q : ∀ x y : Vq, MultiCompRel uq vq x y := by
      intro x y
      have hrel : MultiCompRel u v x.1 y.1 := Quotient.exact (x.2.trans y.2.symm)
      have hlift : ∀ {a b : V}, MultiCompRel u v a b →
          ∀ (ha : qOf a = q) (hb : qOf b = q), MultiCompRel uq vq ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b hab
        induction hab with
        | refl a => intro ha hb; exact Relation.EqvGen.refl _
        | symm a b _ ih => intro ha hb; exact Relation.EqvGen.symm _ _ (ih hb ha)
        | trans a b c hab hbc ih1 ih2 =>
          intro ha hc
          have hb : qOf b = q := (Quotient.sound hab).symm.trans ha
          exact Relation.EqvGen.trans _ _ _ (ih1 ha hb) (ih2 hb hc)
        | rel a b h =>
          intro ha hb
          obtain ⟨e, hae, hbe⟩ := h
          have heq : qOf (u e) = q := hae.symm ▸ ha
          exact Relation.EqvGen.rel _ _ ⟨⟨e, heq⟩, Subtype.ext hae, Subtype.ext hbe⟩
      exact hlift hrel x.2 y.2
    by_cases hhas_odd : ∃ y : Vq, Odd (degM uq vq y)
    · -- Add a hub `Option.none` joined by one edge to each odd-degree vertex of `Vq`!
      let OddV := {x : Vq // Odd (degM uq vq x)}
      let Eaug := Eq ⊕ OddV
      let uA : Eaug → Option Vq := Sum.elim (fun e => some (uq e)) (fun _ => none)
      let vA : Eaug → Option Vq := Sum.elim (fun e => some (vq e)) (fun x => some x.1)
      have hdegA_some : ∀ x : Vq, degM uA vA (some x) =
          degM uq vq x + (if Odd (degM uq vq x) then 1 else 0) := by
        intro x
        have huA : (Finset.univ.filter fun e : Eaug => uA e = some x).card =
            (Finset.univ.filter fun e : Eq => uq e = x).card :=
          Finset.card_bij (fun e he => by
            cases e with
            | inl e' => exact e'
            | inr y => exfalso; have := (Finset.mem_filter.mp he).2; simp [uA] at this)
            (fun e he => by
              cases e with
              | inl e' =>
                have h := (Finset.mem_filter.mp he).2
                simp only [uA, Sum.elim_inl, Option.some.injEq] at h
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
              | inr y => exfalso; have := (Finset.mem_filter.mp he).2; simp [uA] at this)
            (fun e₁ he₁ e₂ he₂ heq => by
              cases e₁ with
              | inr y => exfalso; have := (Finset.mem_filter.mp he₁).2; simp [uA] at this
              | inl e₁' =>
                cases e₂ with
                | inr y => exfalso; have := (Finset.mem_filter.mp he₂).2; simp [uA] at this
                | inl e₂' => exact congrArg Sum.inl heq)
            (fun e' he' => ⟨Sum.inl e', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [uA, (Finset.mem_filter.mp he').2]⟩, rfl⟩)
        have hvA : (Finset.univ.filter fun e : Eaug => vA e = some x).card =
            (Finset.univ.filter fun e : Eq => vq e = x).card + (if Odd (degM uq vq x) then 1 else 0) := by
          have hdisj : Disjoint
              ((Finset.univ.filter fun e : Eaug => vA e = some x).filter fun e => e.isLeft)
              ((Finset.univ.filter fun e : Eaug => vA e = some x).filter fun e => e.isRight) :=
            Finset.disjoint_filter.mpr fun e _ h1 h2 => by cases e <;> simp at h1 h2
          have hunion :
              ((Finset.univ.filter fun e : Eaug => vA e = some x).filter fun e => e.isLeft) ∪
              ((Finset.univ.filter fun e : Eaug => vA e = some x).filter fun e => e.isRight) =
              (Finset.univ.filter fun e : Eaug => vA e = some x) := by
            ext e; simp only [Finset.mem_union, Finset.mem_filter]; cases e <;> simp
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          · refine Finset.card_bij (fun e he => by
              cases e with
              | inl e' => exact e'
              | inr _ => exfalso; have := (Finset.mem_filter.mp he).2; simp at this)
              (fun e he => by
                cases e with
                | inl e' =>
                  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
                  simp only [vA, Sum.elim_inl, Option.some.injEq] at h
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                | inr _ => exfalso; have := (Finset.mem_filter.mp he).2; simp at this)
              (fun e₁ he₁ e₂ he₂ heq => by
                cases e₁ with
                | inr _ => exfalso; have := (Finset.mem_filter.mp he₁).2; simp at this
                | inl e₁' =>
                  cases e₂ with
                  | inr _ => exfalso; have := (Finset.mem_filter.mp he₂).2; simp at this
                  | inl e₂' => exact congrArg Sum.inl heq)
              (fun e' he' => ⟨Sum.inl e', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simp [vA, (Finset.mem_filter.mp he').2]⟩, by simp⟩, rfl⟩)
          · by_cases ho : Odd (degM uq vq x)
            · rw [ite_eq_left ho]
              have hsing : ((Finset.univ.filter fun e : Eaug => vA e = some x).filter fun e => e.isRight) =
                  {Sum.inr ⟨x, ho⟩} := by
                ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                cases e with
                | inl _ => simp
                | inr y =>
                  simp only [vA, Sum.elim_inr, Option.some.injEq, Sum.isRight_inr, and_true]
                  exact ⟨fun h => congrArg Sum.inr (Subtype.ext h),
                    fun h => congrArg Subtype.val (Sum.inr.inj h)⟩
              rw [hsing, Finset.card_singleton]
            · rw [ite_eq_right ho, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hr
              cases e with
              | inl _ => simp at hr
              | inr y =>
                have h := (Finset.mem_filter.mp he).2
                simp only [vA, Sum.elim_inr, Option.some.injEq] at h
                exact ho (h ▸ y.2)
        change (Finset.univ.filter fun e : Eaug => uA e = some x).card +
            (Finset.univ.filter fun e : Eaug => vA e = some x).card =
            ((Finset.univ.filter fun e : Eq => uq e = x).card +
             (Finset.univ.filter fun e : Eq => vq e = x).card) +
            (if Odd (degM uq vq x) then 1 else 0)
        rw [huA, hvA]; omega
      have hdegA_none : degM uA vA none = Fintype.card OddV := by
        have h1 : (Finset.univ.filter fun e : Eaug => uA e = none).card = Fintype.card OddV := by
          symm
          refine Finset.card_bij (fun y _ => Sum.inr y)
            (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
            (fun _ _ _ _ h => Sum.inr.inj h)
            (fun e he => by
              cases e with
              | inl _ => exfalso; have := (Finset.mem_filter.mp he).2; simp [uA] at this
              | inr y => exact ⟨y, Finset.mem_univ y, rfl⟩)
        have h2 : (Finset.univ.filter fun e : Eaug => vA e = none).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e _; cases e <;> simp [vA]
        change (Finset.univ.filter fun e : Eaug => uA e = none).card +
            (Finset.univ.filter fun e : Eaug => vA e = none).card = Fintype.card OddV
        rw [h1, h2, add_zero]
      have hevenA : ∀ z : Option Vq, Even (degM uA vA z) := by
        intro z
        cases z with
        | none =>
          rw [hdegA_none]
          have hcard_eq : Fintype.card OddV = (oddTerminals uq vq).card := Fintype.card_subtype _
          rw [hcard_eq]; exact even_card_oddTerminals uq vq
        | some x =>
          rw [hdegA_some]
          by_cases ho : Odd (degM uq vq x)
          · rw [ite_eq_left ho]; obtain ⟨k, hk⟩ := ho; exact ⟨k + 1, by omega⟩
          · rw [ite_eq_right ho, add_zero]; exact Nat.not_odd_iff_even.mp ho
      have hreachA : ∀ e : Eaug, MultiCompRel uA vA none (uA e) := by
        intro e
        cases e with
        | inr y => exact Relation.EqvGen.refl none
        | inl e' =>
          obtain ⟨y₀, hy₀⟩ := hhas_odd
          have h1 : MultiCompRel uA vA none (some y₀) :=
            Relation.EqvGen.rel _ _ ⟨Sum.inr ⟨y₀, hy₀⟩, rfl, rfl⟩
          have hlift_some : ∀ {a b : Vq}, MultiCompRel uq vq a b → MultiCompRel uA vA (some a) (some b) := by
            intro a b hab
            induction hab with
            | refl _ => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
            | rel a b h =>
              obtain ⟨e₀, ha, hb⟩ := h
              exact Relation.EqvGen.rel _ _ ⟨Sum.inl e₀, by simp [uA, ha], by simp [vA, hb]⟩
          exact Relation.EqvGen.trans _ _ _ h1 (hlift_some (hreach_q y₀ (uq e')))
      obtain ⟨wA, hwA, hndA, hcovA⟩ := exists_euler_circuit_at uA vA none hevenA hreachA
      obtain ⟨colA, hbalA⟩ := alternating_euler_coloring_balance uA vA none wA hwA hndA hcovA
      let colq : Eq → Bool := fun e => colA (Sum.inl e)
      refine ⟨colq, fun _ x => ?_, fun hall _ _ => by obtain ⟨y, hy⟩ := hhas_odd; exact (Nat.not_odd_iff_even.mpr (hall y) hy).elim,
        fun hall _ => by obtain ⟨y, hy⟩ := hhas_odd; exact (Nat.not_odd_iff_even.mpr (hall y) hy).elim⟩
      have hbal_x := hbalA (some x)
      simp only [Option.some_ne_none, and_false, ↓reduceIte] at hbal_x
      -- Compare `colDeg uA vA colA b (some x)` with `colDeg uq vq colq b x`: they differ by at most 1 hub edge!
      have hcol_diff : ∀ b : Bool,
          colDeg uA vA colA b (some x) =
            colDeg uq vq colq b x +
            (if h : Odd (degM uq vq x) then if colA (Sum.inr ⟨x, h⟩) = b then 1 else 0 else 0) := by
        intro b
        unfold colDeg
        have hu_eq : (Finset.univ.filter fun e : Eaug => colA e = b ∧ uA e = some x).card =
            (Finset.univ.filter fun e : Eq => colq e = b ∧ uq e = x).card :=
          Finset.card_bij (fun e he => by
            cases e with
            | inl e' => exact e'
            | inr _ => exfalso; have := (Finset.mem_filter.mp he).2.2; simp [uA] at this)
            (fun e he => by
              cases e with
              | inl e' =>
                rcases (Finset.mem_filter.mp he).2 with ⟨hc, hu'⟩
                simp only [uA, Sum.elim_inl, Option.some.injEq] at hu'
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hu'⟩
              | inr _ => exfalso; have := (Finset.mem_filter.mp he).2.2; simp [uA] at this)
            (fun e₁ he₁ e₂ he₂ heq => by
              cases e₁ with
              | inr _ => exfalso; have := (Finset.mem_filter.mp he₁).2.2; simp [uA] at this
              | inl e₁' =>
                cases e₂ with
                | inr _ => exfalso; have := (Finset.mem_filter.mp he₂).2.2; simp [uA] at this
                | inl e₂' => exact congrArg Sum.inl heq)
            (fun e' he' => ⟨Sum.inl e', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp he').2.1, by simp [uA, (Finset.mem_filter.mp he').2.2]⟩, rfl⟩)
        have hv_eq : (Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x).card =
            (Finset.univ.filter fun e : Eq => colq e = b ∧ vq e = x).card +
            (if h : Odd (degM uq vq x) then if colA (Sum.inr ⟨x, h⟩) = b then 1 else 0 else 0) := by
          have hdisj : Disjoint
              ((Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x).filter fun e => e.isLeft)
              ((Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x).filter fun e => e.isRight) :=
            Finset.disjoint_filter.mpr fun e _ h1 h2 => by cases e <;> simp at h1 h2
          have hunion :
              ((Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x).filter fun e => e.isLeft) ∪
              ((Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x).filter fun e => e.isRight) =
              (Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x) := by
            ext e; simp only [Finset.mem_union, Finset.mem_filter]; cases e <;> simp
          rw [← hunion, Finset.card_union_of_disjoint hdisj]
          congr 1
          · refine Finset.card_bij (fun e he => by
              cases e with
              | inl e' => exact e'
              | inr _ => exfalso; have := (Finset.mem_filter.mp he).2; simp at this)
              (fun e he => by
                cases e with
                | inl e' =>
                  rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨hc, hv'⟩
                  simp only [vA, Sum.elim_inl, Option.some.injEq] at hv'
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hv'⟩
                | inr _ => exfalso; have := (Finset.mem_filter.mp he).2; simp at this)
              (fun e₁ he₁ e₂ he₂ heq => by
                cases e₁ with
                | inr _ => exfalso; have := (Finset.mem_filter.mp he₁).2; simp at this
                | inl e₁' =>
                  cases e₂ with
                  | inr _ => exfalso; have := (Finset.mem_filter.mp he₂).2; simp at this
                  | inl e₂' => exact congrArg Sum.inl heq)
              (fun e' he' => ⟨Sum.inl e', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp he').2.1, by simp [vA, (Finset.mem_filter.mp he').2.2]⟩, by simp⟩, rfl⟩)
          · by_cases ho : Odd (degM uq vq x)
            · simp only [ho, ↓reduceDIte]
              by_cases hc : colA (Sum.inr ⟨x, ho⟩) = b
              · rw [ite_eq_left hc]
                have hsing : ((Finset.univ.filter fun e : Eaug => colA e = b ∧ vA e = some x).filter fun e => e.isRight) =
                    {Sum.inr ⟨x, ho⟩} := by
                  ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  cases e with
                  | inl _ => simp
                  | inr y =>
                    simp only [vA, Sum.elim_inr, Option.some.injEq, Sum.isRight_inr, and_true]
                    exact ⟨fun h => congrArg Sum.inr (Subtype.ext h.2),
                      fun h => by have hy : y = ⟨x, ho⟩ := Sum.inr.inj h; subst hy; exact ⟨hc, rfl⟩⟩
                rw [hsing, Finset.card_singleton]
              · rw [ite_eq_right hc, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro e he hr
                cases e with
                | inl _ => simp at hr
                | inr y =>
                  rcases (Finset.mem_filter.mp he).2 with ⟨hcb, hvy⟩
                  simp only [vA, Sum.elim_inr, Option.some.injEq] at hvy
                  have hy_eq : y = ⟨x, ho⟩ := Subtype.ext hvy
                  exact hc (hy_eq ▸ hcb)
            · simp only [ho, ↓reduceDIte]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro e he hr
              cases e with
              | inl _ => simp at hr
              | inr y =>
                have hvy := (Finset.mem_filter.mp he).2.2
                simp only [vA, Sum.elim_inr, Option.some.injEq] at hvy
                exact ho (hvy ▸ y.2)
        omega
      have ht := hcol_diff true
      have hf := hcol_diff false
      rw [ht, hf] at hbal_x
      rw [abs_le]
      by_cases ho : Odd (degM uq vq x)
      · simp only [ho, ↓reduceDIte] at hbal_x
        cases hcb : colA (Sum.inr ⟨x, ho⟩) <;> simp [hcb] at hbal_x <;> omega
      · simp only [ho, ↓reduceDIte] at hbal_x; omega
    · -- Eulerian component (every vertex has even degree): direct Euler circuit at `r₀`!
      push Not at hhas_odd
      have heven_q : ∀ x : Vq, Even (degM uq vq x) := fun x => Nat.not_odd_iff_even.mp (hhas_odd x)
      obtain ⟨w, hw, hnd, hcov⟩ := exists_euler_circuit_at uq vq r₀ heven_q (fun e => hreach_q r₀ (uq e))
      obtain ⟨colq, hbalq⟩ := alternating_euler_coloring_balance uq vq r₀ w hw hnd hcov
      refine ⟨colq, fun ⟨y, hy⟩ => (hhas_odd y hy).elim, fun _ hev x => ?_, fun _ hodd => ?_⟩
      · have h := hbalq x
        have hno : ¬ Odd (Fintype.card Eq) := Nat.not_odd_iff_even.mpr hev
        simp [hno] at h; exact h
      · refine ⟨r₀, ?_, fun x hne => ?_⟩
        · have h := hbalq r₀; simp [hodd] at h; rw [h]; decide
        · have h := hbalq x; simp [hodd, hne] at h; exact h
  -- Stitch the component colorings into a single global `col : E → Bool`!
  let col : E → Bool := fun e => (hcomp_col (qOf (u e))).choose ⟨e, rfl⟩
  refine ⟨col, fun x₀ => ?_⟩
  let q := qOf x₀
  let C : Finset V := Finset.univ.filter fun x => MultiCompRel u v x₀ x
  let EC : Finset E := Finset.univ.filter fun e => u e ∈ C
  let Vq := {x : V // qOf x = q}
  let Eq := {e : E // qOf (u e) = q}
  let uq : Eq → Vq := fun e => ⟨u e.1, e.2⟩
  let vq : Eq → Vq := fun e => ⟨v e.1, (hcomp_edge e.1).symm.trans e.2⟩
  let colq : Eq → Bool := (hcomp_col q).choose
  have hcolq_spec := (hcomp_col q).choose_spec
  have hC_iff : ∀ x : V, x ∈ C ↔ qOf x = q := fun x => by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, q, qOf]
    exact ⟨fun h => (Quotient.sound h).symm, fun h => Quotient.exact h.symm⟩
  have hdeg_eq : ∀ x : Vq, degM u v x.1 = degM uq vq x := fun x => by
    unfold degM
    congr 1
    · refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.symm ▸ x.2⟩)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Subtype.val (Finset.mem_filter.mp he).2⟩, Subtype.ext rfl⟩)
    · refine Finset.card_bij (fun e he => ⟨e, (hcomp_edge e).trans ((Finset.mem_filter.mp he).2.symm ▸ x.2)⟩)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Subtype.val (Finset.mem_filter.mp he).2⟩, Subtype.ext rfl⟩)
  have hcolDeg_eq : ∀ (b : Bool) (x : Vq), colDeg u v col b x.1 = colDeg uq vq colq b x := fun b x => by
    have hcol_gen : ∀ (q' : Q) (e : E) (he : qOf (u e) = q'),
        col e = (hcomp_col q').choose ⟨e, he⟩ := fun q' e he => by cases he; rfl
    have hcol_e : ∀ e : Eq, col e.1 = colq e := fun e => hcol_gen q e.1 e.2
    unfold colDeg
    congr 1
    · refine Finset.card_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.2.symm ▸ x.2⟩)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hc, hu'⟩
          let e' : Eq := ⟨e, hu'.symm ▸ x.2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_e e').symm.trans hc, Subtype.ext hu'⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hc, hu'⟩
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_e e).trans hc,
            congrArg Subtype.val hu'⟩, Subtype.ext rfl⟩)
    · refine Finset.card_bij (fun e he => ⟨e, (hcomp_edge e).trans ((Finset.mem_filter.mp he).2.2.symm ▸ x.2)⟩)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hc, hv'⟩
          let e' : Eq := ⟨e, (hcomp_edge e).trans (hv'.symm ▸ x.2)⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_e e').symm.trans hc, Subtype.ext hv'⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e he => by
          rcases (Finset.mem_filter.mp he).2 with ⟨hc, hv'⟩
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_e e).trans hc,
            congrArg Subtype.val hv'⟩, Subtype.ext rfl⟩)
  have hEC_card : EC.card = Fintype.card Eq := by
    rw [Fintype.card_subtype]
    congr 1; ext e; simp [EC, hC_iff]
  refine ⟨fun ⟨y, hyC, hyO⟩ x hxC => ?_, fun hall hev x hxC => ?_, fun hall hodd => ?_⟩
  · have hqO : ∃ y' : Vq, Odd (degM uq vq y') :=
      ⟨⟨y, (hC_iff y).mp hyC⟩, by rwa [← hdeg_eq ⟨y, (hC_iff y).mp hyC⟩]⟩
    let hx' : Vq := ⟨x, (hC_iff x).mp hxC⟩
    rw [hcolDeg_eq true hx', hcolDeg_eq false hx']
    exact hcolq_spec.1 hqO hx'
  · have hall_q : ∀ y' : Vq, Even (degM uq vq y') := fun y' => by
      rw [← hdeg_eq y']; exact hall y'.1 ((hC_iff y'.1).mpr y'.2)
    let hx' : Vq := ⟨x, (hC_iff x).mp hxC⟩
    rw [hcolDeg_eq true hx', hcolDeg_eq false hx']
    exact hcolq_spec.2.1 hall_q (hEC_card ▸ hev) hx'
  · have hall_q : ∀ y' : Vq, Even (degM uq vq y') := fun y' => by
      rw [← hdeg_eq y']; exact hall y'.1 ((hC_iff y'.1).mpr y'.2)
    obtain ⟨r, hr2, hrother⟩ := hcolq_spec.2.2 hall_q (hEC_card ▸ hodd)
    refine ⟨r.1, (hC_iff r.1).mpr r.2, ?_, fun x hxC hne => ?_⟩
    · rw [hcolDeg_eq true r, hcolDeg_eq false r]; exact hr2
    · let x' : Vq := ⟨x, (hC_iff x).mp hxC⟩
      rw [hcolDeg_eq true x', hcolDeg_eq false x']
      exact hrother x' (fun h => hne (congrArg Subtype.val h))

end BookIncidenceAndEulerBalancing

end DATG.Core.FluxSplitting

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.NL.MarkedFaces
import DATG.Targets.ES.ClosuresAndPaper2Complete
import Mathlib.Tactic

/-!
# DATG.Targets.ES.MarkedAsym — Erdős–Székely (`ES-QK`) Closures for Marked-Face Planar Asymmetric Parts (Digons Allowed!)

Public Erdős–Székely (`ES-QK`) target exports built directly on `DATG.Targets.NL.MarkedFaces`,
`DATG.Core.MapSectors`, `DATG.Core.Bridges`, `DATG.Core.DPCG`, and
`DATG.Targets.ES.ClosuresAndPaper2Complete`:

For ANY finite nonempty sink-free loopless digraph `D : HoleRotation.Digraph V` (**arbitrary digons
and unbounded degrees allowed!**) whose asymmetric part `D.asym` (either globally or on every weak
component, allowing isolated vertices in `D.asym` incident only to digons of `D`) is isomorphic to
`M.toDigraph hS` for a planar simple oriented combinatorial map `M` covered by Theorem I (`≤ 2`
marks) or Theorem II (separated / graph-distance `≥ 3` marks, `≤ 2` unbalanced mod-3 groups):

1. `D.asym.HasFracAcyclicCover 2` (`vecChiF(D.asym) ≤ 2`),
2. `(hrToCov D).HasCovGe (1 / 2 : ℝ)` & `(1 / 2 : ℝ) ≤ (hrToCov D).gammaCov` &
   `(1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2`,
3. `DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ)`,
4. `2 * (hrToCov D).q2 ≤ Fintype.card V` &
   `∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V`,
5. **Weighted half-weight quasi-kernel:**
   `∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v`.
-/

namespace DATG.Targets.ES.MarkedAsym

open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Bridges
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal
open DATG.Core.MapPeriods
open DATG.Core.MapSectors
open DATG.Targets.NL.MarkedFaces
open DATG.Targets.ES.ClosuresAndPaper2Complete

/-! ## Section 1: Digraph Pullback, Weak-Component Gluing & Exact Half-Bound ES-QK Master -/

section WeakCompAndMaster

variable {V W : Type*}

/-- Pull back an acyclic `k`-coloring across a digraph isomorphism `e : V ≃ W`. -/
theorem isAcyclicColoring_of_equiv [Fintype V] [Fintype W]
    {H₁ : HoleRotation.Digraph V} {H₂ : HoleRotation.Digraph W}
    (e : V ≃ W) (hadj : ∀ u v : V, H₁.adj u v ↔ H₂.adj (e u) (e v))
    {k : ℕ} {col : W → Fin k} (hcol : H₂.IsAcyclicColoring k col) :
    H₁.IsAcyclicColoring k (col ∘ e) := by
  intro i v hcyc
  have hlift : ∀ {x y : V},
      Relation.TransGen (H₁.stepIn (Finset.univ.filter fun z => col (e z) = i)) x y →
      Relation.TransGen (H₂.stepIn (Finset.univ.filter fun z => col z = i)) (e x) (e y) := by
    intro x y htr
    induction htr with
    | single hab =>
      rcases hab with ⟨hx, hy, huv⟩
      exact Relation.TransGen.single
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
         (hadj _ _).mp huv⟩
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨hb, hc, hbc'⟩
      exact Relation.TransGen.tail ih
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩,
         (hadj _ _).mp hbc'⟩
  exact hcol i (e v) (hlift hcyc)

/-- Weak connectivity equivalence relation on a `HoleRotation.Digraph`. -/
def WeakRel (H : HoleRotation.Digraph V) : V → V → Prop :=
  Relation.EqvGen H.adj

/-- Setoid of weak components of `H`. -/
def weakSetoid (H : HoleRotation.Digraph V) : Setoid V where
  r := WeakRel H
  iseqv := Relation.EqvGen.is_equivalence H.adj

/-- Type of weak components of `H`. -/
def WeakComp (H : HoleRotation.Digraph V) : Type _ :=
  Quotient (weakSetoid H)

/-- Canonical weak component of a vertex `v : V`. -/
def weakCompOf (H : HoleRotation.Digraph V) (v : V) : WeakComp H :=
  Quotient.mk (weakSetoid H) v

/-- Vertex subtype of a single weak component `c : WeakComp H`. -/
abbrev CompVert (H : HoleRotation.Digraph V) (c : WeakComp H) : Type _ :=
  {v : V // weakCompOf H v = c}

/-- Digraph induced on a single weak component `c : WeakComp H`. -/
def induceWeakComp (H : HoleRotation.Digraph V) (c : WeakComp H) :
    HoleRotation.Digraph (CompVert H c) where
  adj x y := H.adj x.1 y.1
  loopless x := H.loopless x.1

/-- Any edgeless digraph trivially has an acyclic `2`-coloring. -/
lemma isAcyclicColoring_two_of_edgeless [Fintype V] (H : HoleRotation.Digraph V)
    (hedgeless : ∀ u v : V, ¬ H.adj u v) :
    H.IsAcyclicColoring 2 (fun _ => 0) := by
  intro i v hcyc
  cases hcyc with
  | single h => exact hedgeless v v h.2.2
  | tail _ h => exact hedgeless _ v h.2.2

/-- Gluing lemma: if every weak component of `H` has an acyclic `k`-coloring, then `H` itself
has an acyclic `k`-coloring (since every directed cycle stays inside a single weak component). -/
theorem isAcyclicColoring_of_weakComps [Fintype V] (H : HoleRotation.Digraph V) (k : ℕ)
    (hcomp : ∀ c : WeakComp H, ∃ col_c : CompVert H c → Fin k,
      (induceWeakComp H c).IsAcyclicColoring k col_c) :
    ∃ col : V → Fin k, H.IsAcyclicColoring k col := by
  let colC : ∀ c : WeakComp H, CompVert H c → Fin k := fun c => (hcomp c).choose
  have hcolC : ∀ c : WeakComp H, (induceWeakComp H c).IsAcyclicColoring k (colC c) :=
    fun c => (hcomp c).choose_spec
  let col : V → Fin k := fun v => colC (weakCompOf H v) ⟨v, rfl⟩
  have hcol_in : ∀ (c : WeakComp H) (v : V) (hv : weakCompOf H v = c),
      colC c ⟨v, hv⟩ = col v := by
    intro c v hv; subst hv; rfl
  refine ⟨col, fun i v hcyc => ?_⟩
  let A := Finset.univ.filter fun x : V => col x = i
  have hlift : ∀ (c0 : WeakComp H) {x y : V},
      Relation.TransGen (H.stepIn A) x y →
      ∀ (hx : weakCompOf H x = c0),
      ∃ (hy : weakCompOf H y = c0),
        Relation.TransGen
          ((induceWeakComp H c0).stepIn (Finset.univ.filter fun z => colC c0 z = i))
          ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro c0 x y htr
    induction htr with
    | single hab =>
      intro hx
      rcases hab with ⟨hxA, hyA, huv⟩
      have hxy : weakCompOf H x = weakCompOf H _ :=
        Quotient.sound (Relation.EqvGen.rel _ _ huv)
      have hy : weakCompOf H _ = c0 := hxy.symm.trans hx
      refine ⟨hy, Relation.TransGen.single ⟨?_, ?_, huv⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_in c0 x hx).trans (Finset.mem_filter.mp hxA).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_in c0 _ hy).trans (Finset.mem_filter.mp hyA).2⟩
    | @tail b c _ hbc ih =>
      intro hx
      obtain ⟨hb, htr1⟩ := ih hx
      rcases hbc with ⟨hbA, hcA, hbc'⟩
      have hbc_eq : weakCompOf H b = weakCompOf H c :=
        Quotient.sound (Relation.EqvGen.rel _ _ hbc')
      have hc : weakCompOf H c = c0 := hbc_eq.symm.trans hb
      refine ⟨hc, Relation.TransGen.tail htr1 ⟨?_, ?_, hbc'⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_in c0 b hb).trans (Finset.mem_filter.mp hbA).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_in c0 c hc).trans (Finset.mem_filter.mp hcA).2⟩
  obtain ⟨_, htr⟩ := hlift (weakCompOf H v) hcyc rfl
  exact hcolC (weakCompOf H v) i ⟨v, rfl⟩ htr

/-- **Master Asymmetric 2-Dicoloring → Full Exact `ES-QK` Package (Digons Allowed!):**
On ANY finite nonempty sink-free digraph `D : HoleRotation.Digraph V` (arbitrary digons and
unbounded degrees allowed!), if `D.asym` has an acyclic `2`-coloring, then ALL EIGHT `ES-QK`
half-bounds hold simultaneously:
1. `D.asym.HasFracAcyclicCover 2`,
2. `(hrToCov D).HasCovGe (1 / 2 : ℝ)`,
3. `(1 / 2 : ℝ) ≤ (hrToCov D).gammaCov`,
4. `(1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2`,
5. `DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ)`,
6. `2 * (hrToCov D).q2 ≤ Fintype.card V`,
7. `∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V`,
8. `∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v`. -/
theorem es_qk_full_of_asym_two_dicoloring [Fintype V] [DecidableEq V] [Nonempty V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (h2 : ∃ col : V → Fin 2, D.asym.IsAcyclicColoring 2 col) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
  obtain ⟨col, hcol⟩ := h2
  have hcov : D.asym.HasFracAcyclicCover (2 : ℝ) := by
    simpa using HoleRotation.Digraph.hasFracAcyclicCover_of_isAcyclicColoring
      (H := D.asym) (k := 2) (by omega) hcol
  obtain ⟨hHasCov, hGamCov, hGamDPCG, hVQK, hQ2⟩ :=
    hasFracAcyclicCover_es_qk_master D hsf hcov
  have hmax : max (1 / 2 : ℝ) (1 - 1 / (2 : ℝ)) = 1 / 2 := by norm_num
  rw [hmax] at hVQK hQ2
  have hQ2_nat : 2 * (hrToCov D).q2 ≤ Fintype.card V := by
    have hr : (2 : ℝ) * ((hrToCov D).q2 : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  -- Weighted half-weight quasi-kernel directly via the membership distribution `μ`!
  obtain ⟨μ, hprob, hload⟩ := D.nl_to_es_qk_membership_bridge hsf hcov
  have hweighted : ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v := by
    intro w hw
    have hexp : ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v := by
      have hswap : ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v =
          ∑ v : V, w v * ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) := by
        have h1 : ∀ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v =
            ∑ v : V, if v ∈ Q then w v * μ Q else 0 := by
          intro Q _
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun v => v ∈ Q) = Q := by ext v; simp
          rw [hf]
          refine Finset.sum_congr rfl fun v _ => mul_comm _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hlv : ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0) ≤ 1 / 2 := by
        rw [← hmax]; convert hload v
      calc w v * ∑ Q ∈ D.qkFinset 2, (if v ∈ Q then μ Q else 0)
          ≤ w v * (1 / 2) := mul_le_mul_of_nonneg_left hlv (hw v)
        _ = (1 / 2) * w v := mul_comm _ _
    have hexK : ∃ K ∈ D.qkFinset 2, ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v := by
      by_contra hnot; push Not at hnot
      have hpos_ex : ∃ Q₀ ∈ D.qkFinset 2, 0 < μ Q₀ := by
        by_contra hall0; push Not at hall0
        have h0 : ∑ Q ∈ D.qkFinset 2, μ Q ≤ 0 := Finset.sum_nonpos fun Q hQ => hall0 Q hQ
        linarith [hprob.2.2]
      obtain ⟨Q₀, hQ₀, hμ₀⟩ := hpos_ex
      have hstrict : (1 / 2 : ℝ) * ∑ v : V, w v < ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v := by
        calc (1 / 2 : ℝ) * ∑ v : V, w v
            = ∑ Q ∈ D.qkFinset 2, μ Q * ((1 / 2 : ℝ) * ∑ v : V, w v) := by
              rw [← Finset.sum_mul, hprob.2.2, one_mul]
          _ < ∑ Q ∈ D.qkFinset 2, μ Q * ∑ v ∈ Q, w v :=
              Finset.sum_lt_sum
                (fun Q hQ => mul_le_mul_of_nonneg_left (le_of_lt (hnot Q hQ)) (hprob.1 Q hQ))
                ⟨Q₀, hQ₀, mul_lt_mul_of_pos_left (hnot Q₀ hQ₀) hμ₀⟩
      linarith
    obtain ⟨K, hKmem, hKw⟩ := hexK
    exact ⟨K, HoleRotation.Digraph.mem_qkFinset.mp hKmem, hKw⟩
  obtain ⟨K, hK, hK1⟩ := hweighted (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hKcard : 2 * K.card ≤ Fintype.card V := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ] at hK1
    have hr : (2 : ℝ) * (K.card : ℝ) ≤ (Fintype.card V : ℝ) := by linarith
    exact_mod_cast hr
  exact ⟨hcov, hHasCov, hGamCov, hGamDPCG, hVQK, hQ2_nat, ⟨K, hK, hKcard⟩, hweighted⟩

end WeakCompAndMaster

/-! ## Section 2: Theorem I `ES-QK` Exports (Two-Mark Planar Asymmetric Part, Digons Allowed!) -/

section TheoremIESQK

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Theorem I Single-Component `ES-QK` Export (`planar_two_mark_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D : HoleRotation.Digraph V` (arbitrary digons allowed!)
whose asymmetric part `D.asym` is isomorphic to `M.toDigraph hS` for a connected planar simple
oriented combinatorial map `M` with all defective faces incident to `≤ 2` vertices:
proves `vecChiF(D.asym) ≤ 2`, `γ_cov(D) ≥ 1/2`, `v_QK(D) ≤ 1/2`, `2 * q₂(D) ≤ |V|`,
`∃ K, IsQuasiKernel 2 K ∧ 2 * K.card ≤ |V|`, AND weighted half-weight quasi-kernel for every
nonnegative weight `w : V → ℝ`! -/
theorem planar_two_mark_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S : Finset M.Vertex) (hScard : S.card ≤ 2)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol, _⟩, _⟩ := planar_two_mark_vecChi_le_two M hconn hP hS S hScard hdef
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem I Global Disconnected-Map `ES-QK` Export (`planar_two_mark_asym_es_qk_uncond`):**
Same full `ES-QK` closure when `D.asym` is isomorphic to a (possibly disconnected!) planar simple
oriented map `M` with `≤ 2` marks covering the defective faces of each `M`-component. -/
theorem planar_two_mark_asym_es_qk_uncond {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (hdef_comp : ∀ c : M.Comp, ∃ S_c : Finset M.Vertex, S_c.card ≤ 2 ∧
      ∀ f : M.Face, faceComp M.toCombMap f = c → ¬ (3 ∣ faceLoad M f) →
        ∃ v ∈ S_c, FaceIncident M.toCombMap v f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨col, hcol⟩, _⟩ := planar_two_mark_vecChi_le_two_uncond M hP hS hdef_comp
  exact es_qk_full_of_asym_two_dicoloring D hsf ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

/-- **Theorem I Multi-Component (Weak Components of `D.asym`) `ES-QK` Export
(`planar_two_mark_weakComps_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D : HoleRotation.Digraph V` (arbitrary digons allowed!),
if every weak component `c : WeakComp D.asym` of `D.asym` is either edgeless (e.g. an isolated
vertex incident only to digons of `D`) OR isomorphic to `M.toDigraph hS` for its own connected
planar simple oriented map `M` with `≤ 2` marks covering all defective faces, then ALL EIGHT
exact `ES-QK` half-bounds hold on `D`! -/
theorem planar_two_mark_weakComps_asym_es_qk.{u, v}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (hcomps : ∀ c : WeakComp D.asym,
      (∀ x y : CompVert D.asym c, ¬ (induceWeakComp D.asym c).adj x y) ∨
      ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
        (M : OrientedCombMap Dart) (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
        (e : CompVert D.asym c ≃ M.Vertex),
        (∀ x y : CompVert D.asym c,
          (induceWeakComp D.asym c).adj x y ↔ (M.toDigraph hS).adj (e x) (e y)) ∧
        ∃ S : Finset M.Vertex, S.card ≤ 2 ∧
          ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ u ∈ S, FaceIncident M.toCombMap u f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  refine es_qk_full_of_asym_two_dicoloring D hsf (isAcyclicColoring_of_weakComps D.asym 2 fun c => ?_)
  rcases hcomps c with hedgeless | ⟨Dart, _, _, M, hconn, hP, hS, e, he, S, hScard, hdef⟩
  · exact ⟨fun _ => 0, isAcyclicColoring_two_of_edgeless (induceWeakComp D.asym c) hedgeless⟩
  · obtain ⟨⟨col, hcol, _⟩, _⟩ := planar_two_mark_vecChi_le_two M hconn hP hS S hScard hdef
    exact ⟨col ∘ e, isAcyclicColoring_of_equiv e he hcol⟩

end TheoremIESQK

/-! ## Section 3: Theorem II `ES-QK` Exports (Separated & Distance-`≥ 3` Marks, Digons Allowed!) -/

section TheoremIIESQK

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- **Theorem II Single-Component Separated-Marks `ES-QK` Export
(`planar_separated_marks_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D` (digons allowed!) whose asymmetric part `D.asym` is
isomorphic to a connected planar simple oriented map `M` with separated marks (`3 * t(w) ≤ walkK w`)
and at most two unbalanced mod-3 mark groups: ALL EIGHT exact `ES-QK` half-bounds hold! -/
theorem planar_separated_marks_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S : Finset M.Vertex)
    (hind : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f)
    (hK_ge : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      3 * (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkK w) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨p, _, hp⟩, _⟩ := planar_separated_marks_simultaneous_vecChi_le_two
    M hconn hP hS S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  exact es_qk_full_of_asym_two_dicoloring D hsf
    ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

/-- **Theorem II Single-Component Distance-`≥ 3` Marks `ES-QK` Export
(`planar_dist_three_marks_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D` (digons allowed!) whose asymmetric part `D.asym` is
isomorphic to a connected planar simple oriented map `M` with marks at pairwise undirected graph
distance `≥ 3` and at most two unbalanced mod-3 mark groups: ALL EIGHT exact `ES-QK` half-bounds
hold! -/
theorem planar_dist_three_marks_asym_es_qk {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (M : OrientedCombMap Dart) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (e : V ≃ M.Vertex)
    (he : ∀ u v : V, D.asym.adj u v ↔ (M.toDigraph hS).adj (e u) (e v))
    (S : Finset M.Vertex)
    (hno_adj : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
    (hno_common : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
      m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
      ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
      ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  obtain ⟨⟨p, _, hp⟩, _⟩ := planar_dist_three_marks_simultaneous_vecChi_le_two
    M hconn hP hS S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
  exact es_qk_full_of_asym_two_dicoloring D hsf
    ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

/-- **Theorem II Multi-Component (Weak Components of `D.asym`) Separated-Marks `ES-QK` Export
(`planar_separated_marks_weakComps_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D` (arbitrary digons allowed!), if every weak component
of `D.asym` is either edgeless OR isomorphic to a connected planar simple oriented map satisfying
the Theorem II separated-mark hypotheses (`3 * t(w) ≤ walkK w`, `≤ 2` unbalanced mod-3 groups),
then ALL EIGHT exact `ES-QK` half-bounds hold on `D`! -/
theorem planar_separated_marks_weakComps_asym_es_qk.{u, v}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (hcomps : ∀ c : WeakComp D.asym,
      (∀ x y : CompVert D.asym c, ¬ (induceWeakComp D.asym c).adj x y) ∨
      ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
        (M : OrientedCombMap Dart) (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
        (e : CompVert D.asym c ≃ M.Vertex),
        (∀ x y : CompVert D.asym c,
          (induceWeakComp D.asym c).adj x y ↔ (M.toDigraph hS).adj (e x) (e y)) ∧
        ∃ (S : Finset M.Vertex)
          (_ : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
          (assign : M.Face → Option M.Vertex)
          (_ : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
          (_ : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
          (m₁ m₂ : M.Vertex),
          (∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
            3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f) ∧
          (∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
            IsSimpleCircuit M.src M.tgt u w →
            3 * (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkK w)) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  refine es_qk_full_of_asym_two_dicoloring D hsf (isAcyclicColoring_of_weakComps D.asym 2 fun c => ?_)
  rcases hcomps c with hedgeless |
    ⟨Dart, _, _, M, hconn, hP, hS, e, he, S, hind, assign, hassign, hdef, m₁, m₂, hmod3, hK_ge⟩
  · exact ⟨fun _ => 0, isAcyclicColoring_two_of_edgeless (induceWeakComp D.asym c) hedgeless⟩
  · obtain ⟨⟨p, _, hp⟩, _⟩ := planar_separated_marks_simultaneous_vecChi_le_two
      M hconn hP hS S hind assign hassign hdef m₁ m₂ hmod3 hK_ge
    exact ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

/-- **Theorem II Multi-Component (Weak Components of `D.asym`) Distance-`≥ 3` Marks `ES-QK` Export
(`planar_dist_three_marks_weakComps_asym_es_qk`):**
For ANY finite nonempty sink-free digraph `D` (arbitrary digons allowed!), if every weak component
of `D.asym` is either edgeless OR isomorphic to a connected planar simple oriented map with marks at
pairwise undirected graph distance `≥ 3` and at most two unbalanced mod-3 mark groups, then ALL
EIGHT exact `ES-QK` half-bounds hold on `D`! -/
theorem planar_dist_three_marks_weakComps_asym_es_qk.{u, v}
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    (hcomps : ∀ c : WeakComp D.asym,
      (∀ x y : CompVert D.asym c, ¬ (induceWeakComp D.asym c).adj x y) ∨
      ∃ (Dart : Type v) (_ : Fintype Dart) (_ : DecidableEq Dart)
        (M : OrientedCombMap Dart) (_ : M.numComps = 1) (_ : M.IsPlanarMap) (hS : M.IsSimpleMap)
        (e : CompVert D.asym c ≃ M.Vertex),
        (∀ x y : CompVert D.asym c,
          (induceWeakComp D.asym c).adj x y ↔ (M.toDigraph hS).adj (e x) (e y)) ∧
        ∃ (S : Finset M.Vertex)
          (_ : ∀ ed : M.FwdDarts, ¬ (M.src ed ∈ S ∧ M.tgt ed ∈ S))
          (_ : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
            m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
            ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
            ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
          (assign : M.Face → Option M.Vertex)
          (_ : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
          (_ : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
          (m₁ m₂ : M.Vertex),
          ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
            3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f) :
    have : Nonempty (DPCG.QKSet (hrToDPCG D) 2) := Bridges.nonempty_qkSet_two (hrToDPCG D)
    D.asym.HasFracAcyclicCover 2 ∧
    (hrToCov D).HasCovGe (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) ≤ (hrToCov D).gammaCov ∧
    (1 / 2 : ℝ) ≤ DPCG.gammaCov (hrToDPCG D) 2 ∧
    DPCG.vQK (hrToDPCG D) 2 ≤ (1 / 2 : ℝ) ∧
    2 * (hrToCov D).q2 ≤ Fintype.card V ∧
    (∃ K : Finset V, D.IsQuasiKernel 2 K ∧ 2 * K.card ≤ Fintype.card V) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ K : Finset V, D.IsQuasiKernel 2 K ∧ ∑ v ∈ K, w v ≤ (1 / 2 : ℝ) * ∑ v : V, w v) := by
  refine es_qk_full_of_asym_two_dicoloring D hsf (isAcyclicColoring_of_weakComps D.asym 2 fun c => ?_)
  rcases hcomps c with hedgeless |
    ⟨Dart, _, _, M, hconn, hP, hS, e, he, S, hno_adj, hno_common, assign, hassign, hdef, m₁, m₂, hmod3⟩
  · exact ⟨fun _ => 0, isAcyclicColoring_two_of_edgeless (induceWeakComp D.asym c) hedgeless⟩
  · obtain ⟨⟨p, _, hp⟩, _⟩ := planar_dist_three_marks_simultaneous_vecChi_le_two
      M hconn hP hS S hno_adj hno_common assign hassign hdef m₁ m₂ hmod3
    exact ⟨p ∘ e, isAcyclicColoring_of_equiv e he (hp p fun _ _ => rfl)⟩

end TheoremIIESQK

end DATG.Targets.ES.MarkedAsym

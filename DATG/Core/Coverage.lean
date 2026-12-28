/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DATG.Core.Coverage — Asymmetric Closed-Neighborhood Coverage & Strong-Prime Renormalization

This module builds a self-contained Lean 4.35 theory of asymmetric closed-neighborhood coverage,
bilinear energy polarization, and strong-prime renormalization for finite loopless digraphs
(digons allowed), keeping `DATG.Core` strictly at its widest natural level of abstraction:

1. **Classical Foundations & Universal Independent-Set Floor:**
   - Finite loopless digraphs `Digraph V`, neighborhoods `inN`, `outN`, `closedIn`,
     kernels `IsKernel`, quasi-kernels `IsQuasiKernel`, weighted coverage `HasCovGe`,
     half-self-credit renormalization `HasHalfCovGe`, and independent-set relaxations
     `HasIndCovGe` / `HasIndHalfCovGe`.
   - **Chvátal–Lovász Quasi-Kernel Existence Theorem (1974)** (`chvatal_lovasz_exists_qk`).
   - **Universal Independent-Set Coverage Floor** (`universal_ind_cov_floor`):
     `HasIndCovGe D (1 / 2 + 1 / (2 * n))` and `HasIndHalfCovGe D (1 / 2)` via bilinear energy
     polarization cancellation.

2. **Bilinear Energy Polarization Closures, Landau's King Theorem, & General KP Machinery:**
   - Half-asymmetric quasi-transitive (`IsHAQT`) digraphs, encompassing tournaments, semicomplete
     digraphs (with digons), and quasi-transitive digraphs.
   - **Greedy-King Polarization Closure** (`haqt_greedy_king_cov`, `haqt_greedy_king_halfCov`).
   - **Landau's King Theorem (1953)** (`landau_absorbing_king_theorem`, `landau_king_theorem`)
     and the **Weighted Anchor Identity & Weighted Tournament Absorbing King Theorem**
     (`weighted_anchor_identity`, `tournament_weighted_absorbing_king`).
   - General **Target Lemma** (`target_lemma`) and **Bipartite Kernel-Perfection**
     (`isKP_of_bipartite`, Richardson's theorem with digons allowed).

3. **Strong-Prime Renormalization, Lexicographic Substitution, Blow-Up Sandwich,
   Localized Trimming, Quadruple Universal Equivalence, Strong-Prime Extension, & Hereditary Renormalization:**
   - **Complementary-Kernel Lift**, **Hereditary Renormalization Bridge**
     (`hereditary_renormalization_bridge`), and general **Hereditary-KP**
     bound (`hereditary_kp_hasHalfCovGe`).
   - Round-digraph predicate `IsRound`, sink-core reduction, out-closed/strong-component
     condensation closure, and lexicographic substitution closure of `HasHalfCovGe D (1 / 2)`.
   - Rotational regular tournament `rotTournament k` and the **Blow-Up Renormalization Sandwich**.
   - **Localized Trimming** and the universal equivalence
     `2 * q_2 ≤ n ↔ HasCovGe (1 / 2)` on sink-free digraphs.
   - **Quadruple Universal Strong-Prime Equivalence** (`quadruple_universal_strong_prime_equivalence`)
     and the **Strong-Prime `(2n + 6)` Extension Lemma** (`primeExt`, `prime_extension_lemma`).
-/

open Finset
open scoped Classical

namespace DATG.Core.Coverage

/-! ## Section 1: Finite Loopless Digraphs, Neighborhoods, and Coverage Invariants -/

/-- A loopless directed graph on vertex type `V` (digons `u → v` and `v → u` are allowed). -/
structure Digraph (V : Type*) where
  /-- Directed adjacency relation (`adj u v` means `u → v`). -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

@[ext]
lemma ext {V : Type*} {D₁ D₂ : Digraph V} (h : ∀ u v : V, D₁.adj u v ↔ D₂.adj u v) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  congr 1
  funext u v
  exact propext (h u v)

/-- An oriented digraph has no pair of opposite arcs (no digons). -/
def IsOriented {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, D.adj u v → ¬ D.adj v u

/-- Opposite digraph obtained by reversing all arcs. -/
def op {V : Type*} (D : Digraph V) : Digraph V where
  adj u v := D.adj v u
  loopless v := D.loopless v

/-- Edgeless digraph on `V`. -/
def empty (V : Type*) : Digraph V where
  adj _ _ := False
  loopless _ := id

/-- Induced subdigraph on a finite vertex subset `W : Finset V`. -/
def induce {V : Type*} (D : Digraph V) (W : Finset V) : Digraph {v : V // v ∈ W} where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

/-- Transport of a digraph along an equivalence `e : V ≃ W`. -/
def comap {V W : Type*} (D : Digraph W) (e : V ≃ W) : Digraph V where
  adj u v := D.adj (e u) (e v)
  loopless v := D.loopless (e v)

/-- Lexicographic substitution `B[H]` of a family of digraphs `H i` into a base digraph `B`. -/
def lex {ι : Type*} (B : Digraph ι) {α : ι → Type*} (H : ∀ i, Digraph (α i)) :
    Digraph (Σ i, α i) where
  adj x y := B.adj x.1 y.1 ∨ ∃ h : x.1 = y.1, (H y.1).adj (h ▸ x.2) y.2
  loopless x := by
    rintro (hB | ⟨_, hH⟩)
    · exact B.loopless x.1 hB
    · exact (H x.1).loopless x.2 hH

/-- Uniform lexicographic blow-up `B[H]` on the product `V × W`. -/
def prodLex {V W : Type*} (B : Digraph V) (H : Digraph W) : Digraph (V × W) where
  adj x y := B.adj x.1 y.1 ∨ (x.1 = y.1 ∧ H.adj x.2 y.2)
  loopless x := by
    rintro (hB | ⟨_, hH⟩)
    · exact B.loopless x.1 hB
    · exact H.loopless x.2 hH

section FiniteBasic

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- Open in-neighborhood `I(X) = {u ∈ V | ∃ x ∈ X, u → x}`. -/
noncomputable def inN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ x ∈ X, D.adj u x

/-- Open out-neighborhood `O(X) = {u ∈ V | ∃ x ∈ X, x → u}`. -/
noncomputable def outN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ x ∈ X, D.adj x u

/-- Closed in-neighborhood `B(X) = X ∪ I(X)`. -/
noncomputable def closedIn (X : Finset V) : Finset V :=
  X ∪ D.inN X

/-- Open underlying undirected neighborhood of `X` outside `X`. -/
noncomputable def undirN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => u ∉ X ∧ ∃ x ∈ X, D.adj u x ∨ D.adj x u

/-- Closed in-neighborhood restricted to a subset `W : Finset V`. -/
noncomputable def closedInOn (W X : Finset V) : Finset V :=
  D.closedIn X ∩ W

/-- A vertex is a sink if it has no outgoing arcs. -/
def IsSink (v : V) : Prop :=
  ∀ u : V, ¬ D.adj v u

/-- The set of all sinks of `D`. -/
noncomputable def sinks : Finset V :=
  Finset.univ.filter D.IsSink

/-- A digraph is sink-free if every vertex has at least one outgoing arc. -/
def SinkFree : Prop :=
  ∀ v : V, ∃ u : V, D.adj v u

/-- Independent set in `D` (no arcs between members in either direction). -/
def IsIndep (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ D.adj u v

/-- Nonempty independent set in `D`. -/
def IsNonemptyIndep (S : Finset V) : Prop :=
  S.Nonempty ∧ D.IsIndep S

/-- Kernel of `D`: an independent set `K` with `B(K) = V`. -/
def IsKernel (K : Finset V) : Prop :=
  D.IsIndep K ∧ D.closedIn K = Finset.univ

/-- Quasi-kernel of `D` (`t = 2`): an independent set `Q` with `B(B(Q)) = V`. -/
def IsQuasiKernel (Q : Finset V) : Prop :=
  D.IsIndep Q ∧ D.closedIn (D.closedIn Q) = Finset.univ

/-- Kernel of the induced subdigraph on `W ⊆ V`, represented inside `Finset V`. -/
def IsKernelOn (W K : Finset V) : Prop :=
  K ⊆ W ∧ D.IsIndep K ∧ W ⊆ D.closedIn K

/-- Quasi-kernel of the induced subdigraph on `W ⊆ V`, represented inside `Finset V`. -/
def IsQuasiKernelOn (W Q : Finset V) : Prop :=
  Q ⊆ W ∧ D.IsIndep Q ∧ W ⊆ D.closedInOn W (D.closedInOn W Q)

/-- Hereditary kernel-perfect subset: every subset of `T` has a kernel. -/
def IsKP (T : Finset V) : Prop :=
  ∀ T' : Finset V, T' ⊆ T → ∃ K : Finset V, D.IsKernelOn T' K

/-- Absorbing king: singleton `{k}` is a quasi-kernel (every vertex reaches `k` in `≤ 2` steps). -/
def IsKing (k : V) : Prop :=
  D.IsQuasiKernel {k}

/-- Classical Landau out-king: `k` reaches every vertex in `≤ 2` steps. -/
def IsOutKing (k : V) : Prop :=
  D.op.IsKing k

/-- Half-self-credit functional `h_f(Q) = f(I(Q)) + (1 / 2) * f(Q)`. -/
noncomputable def halfWeight (f : V → ℝ) (Q : Finset V) : ℝ :=
  (∑ v ∈ D.inN Q, f v) + (1 / 2 : ℝ) * ∑ v ∈ Q, f v

/-- Weighted closed-neighborhood coverage floor `γ_cov(D) ≥ θ`. -/
def HasCovGe (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * (∑ v : V, f v) ≤ ∑ v ∈ D.closedIn Q, f v

/-- Weighted half-self-credit renormalization floor `γ_cov^(1/2)(D) ≥ θ`. -/
def HasHalfCovGe (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * (∑ v : V, f v) ≤ D.halfWeight f Q

/-- Bypass independent-set closed-neighborhood coverage floor `γ_ind(D) ≥ θ`. -/
def HasIndCovGe (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ S : Finset V, D.IsNonemptyIndep S ∧ θ * (∑ v : V, f v) ≤ ∑ v ∈ D.closedIn S, f v

/-- Bypass independent-set half-self-credit floor `γ_ind^(1/2)(D) ≥ θ`. -/
def HasIndHalfCovGe (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ S : Finset V, D.IsNonemptyIndep S ∧ θ * (∑ v : V, f v) ≤ D.halfWeight f S

/-- Real-valued closed-neighborhood coverage invariant `γ_cov(D)`
(conventionally `1` on the empty digraph). -/
noncomputable def gammaCov : ℝ :=
  if IsEmpty V then 1 else sSup {θ : ℝ | D.HasCovGe θ}

/-- Real-valued half-self-credit renormalization invariant `γ_cov^(1/2)(D)`
(conventionally `1` on the empty digraph). -/
noncomputable def gammaHalfCov : ℝ :=
  if IsEmpty V then 1 else sSup {θ : ℝ | D.HasHalfCovGe θ}

/-- Minimum cardinality `q_2(D)` of a quasi-kernel of `D`. -/
noncomputable def q2 : ℕ :=
  sInf {k : ℕ | ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = k}

/-- Directed reachability `u ⇝ v`. -/
def Reaches (u v : V) : Prop :=
  Relation.ReflTransGen D.adj u v

/-- Strong connectivity: every vertex reaches every vertex. -/
def IsStronglyConnected : Prop :=
  ∀ u v : V, D.Reaches u v

/-- Out-closed vertex subset (no arcs leaving `C`). -/
def IsOutClosed (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v : V, D.adj u v → v ∈ C

/-- Homogeneous module: all vertices in `M` share identical exterior in- and out-adjacencies. -/
def IsModule (M : Finset V) : Prop :=
  ∀ u ∈ M, ∀ v ∈ M, ∀ w : V, w ∉ M → (D.adj u w ↔ D.adj v w) ∧ (D.adj w u ↔ D.adj w v)

/-- Proper nontrivial module (`2 ≤ |M| < |V|`). -/
def IsProperNontrivialModule (M : Finset V) : Prop :=
  D.IsModule M ∧ 2 ≤ M.card ∧ M.card < Fintype.card V

/-- Module-primality: no proper nontrivial module exists. -/
def IsPrime : Prop :=
  ∀ M : Finset V, ¬ D.IsProperNontrivialModule M

/-! ### Basic membership and monotonicity lemmas -/

omit [DecidableEq V] in
@[simp]
lemma mem_inN {X : Finset V} {u : V} : u ∈ D.inN X ↔ ∃ x ∈ X, D.adj u x := by
  simp [inN]

omit [DecidableEq V] in
@[simp]
lemma mem_outN {X : Finset V} {u : V} : u ∈ D.outN X ↔ ∃ x ∈ X, D.adj x u := by
  simp [outN]

@[simp]
lemma mem_closedIn {X : Finset V} {u : V} : u ∈ D.closedIn X ↔ u ∈ X ∨ ∃ x ∈ X, D.adj u x := by
  simp [closedIn, mem_inN]

@[simp]
lemma mem_undirN {X : Finset V} {u : V} :
    u ∈ D.undirN X ↔ u ∉ X ∧ ∃ x ∈ X, D.adj u x ∨ D.adj x u := by
  simp [undirN]

@[simp]
lemma mem_closedInOn {W X : Finset V} {u : V} :
    u ∈ D.closedInOn W X ↔ (u ∈ X ∨ ∃ x ∈ X, D.adj u x) ∧ u ∈ W := by
  simp [closedInOn, mem_closedIn]

lemma subset_closedIn (X : Finset V) : X ⊆ D.closedIn X :=
  Finset.subset_union_left

lemma inN_subset_closedIn (X : Finset V) : D.inN X ⊆ D.closedIn X :=
  Finset.subset_union_right

omit [DecidableEq V] in
lemma inN_mono {X Y : Finset V} (h : X ⊆ Y) : D.inN X ⊆ D.inN Y := by
  intro u hu
  rcases (D.mem_inN).1 hu with ⟨x, hx, hadj⟩
  exact (D.mem_inN).2 ⟨x, h hx, hadj⟩

lemma closedIn_mono {X Y : Finset V} (h : X ⊆ Y) : D.closedIn X ⊆ D.closedIn Y :=
  Finset.union_subset_union h (D.inN_mono h)

omit [DecidableEq V] in
lemma disjoint_inN_of_isIndep {S : Finset V} (hS : D.IsIndep S) : Disjoint S (D.inN S) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rcases (D.mem_inN).1 hu' with ⟨x, hx, hadj⟩
  exact hS u hu x hx hadj

lemma sum_closedIn_of_isIndep {S : Finset V} (hS : D.IsIndep S) (f : V → ℝ) :
    ∑ v ∈ D.closedIn S, f v = (∑ v ∈ S, f v) + ∑ v ∈ D.inN S, f v :=
  Finset.sum_union (D.disjoint_inN_of_isIndep hS)

lemma halfWeight_le_closedIn {S : Finset V} (hS : D.IsIndep S) {f : V → ℝ}
    (hf : ∀ v : V, 0 ≤ f v) :
    D.halfWeight f S ≤ ∑ v ∈ D.closedIn S, f v := by
  rw [halfWeight, D.sum_closedIn_of_isIndep hS]
  have hnonneg : 0 ≤ ∑ v ∈ S, f v := Finset.sum_nonneg fun v _ => hf v
  linarith

lemma hasCovGe_of_hasHalfCovGe {θ : ℝ} (h : D.HasHalfCovGe θ) : D.HasCovGe θ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  exact ⟨Q, hQ, hcov.trans (D.halfWeight_le_closedIn hQ.1 hf)⟩

lemma hasCovGe_mono {θ₁ θ₂ : ℝ} (h : D.HasCovGe θ₂) (hle : θ₁ ≤ θ₂) : D.HasCovGe θ₁ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  have hsum : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right hle hsum).trans hcov⟩

lemma hasHalfCovGe_mono {θ₁ θ₂ : ℝ} (h : D.HasHalfCovGe θ₂) (hle : θ₁ ≤ θ₂) :
    D.HasHalfCovGe θ₁ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  have hsum : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right hle hsum).trans hcov⟩

omit [Fintype V] [DecidableEq V] in
lemma isIndep_empty : D.IsIndep ∅ := by
  intro u hu
  simp at hu

omit [Fintype V] [DecidableEq V] in
lemma isIndep_singleton (v : V) : D.IsIndep {v} := by
  intro u hu w hw
  simp only [Finset.mem_singleton] at hu hw
  rw [hu, hw]
  exact D.loopless v

omit [Fintype V] [DecidableEq V] in
lemma isIndep_subset {S T : Finset V} (hT : D.IsIndep T) (hST : S ⊆ T) : D.IsIndep S :=
  fun u hu v hv => hT u (hST hu) v (hST hv)

lemma isQuasiKernel_of_isKernel {K : Finset V} (hK : D.IsKernel K) : D.IsQuasiKernel K := by
  refine ⟨hK.1, ?_⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  have hv : v ∈ D.closedIn K := by rw [hK.2]; exact Finset.mem_univ v
  exact D.subset_closedIn (D.closedIn K) hv

lemma isQuasiKernel_iff_on_univ {Q : Finset V} :
    D.IsQuasiKernel Q ↔ D.IsQuasiKernelOn Finset.univ Q := by
  constructor
  · intro ⟨hI, hC⟩
    refine ⟨Finset.subset_univ Q, hI, ?_⟩
    intro v _
    have hv : v ∈ D.closedIn (D.closedIn Q) := by rw [hC]; exact Finset.mem_univ v
    simpa [closedInOn] using hv
  · intro ⟨_, hI, hC⟩
    refine ⟨hI, ?_⟩
    apply Finset.eq_univ_iff_forall.mpr
    intro v
    have hv := hC (Finset.mem_univ v)
    simpa [closedInOn] using hv

lemma nonempty_of_isQuasiKernel [Nonempty V] {Q : Finset V} (hQ : D.IsQuasiKernel Q) :
    Q.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  subst h
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : v ∈ D.closedIn (D.closedIn ∅) := by rw [hQ.2]; exact Finset.mem_univ v
  simp [mem_closedIn] at hv

lemma hasHalfCovGe_half_of_isKernel {K : Finset V} (hK : D.IsKernel K) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  intro f hf
  refine ⟨K, D.isQuasiKernel_of_isKernel hK, ?_⟩
  have hsum : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
    rw [← D.sum_closedIn_of_isIndep hK.1, hK.2]
  have hnonneg : 0 ≤ ∑ v ∈ D.inN K, f v := Finset.sum_nonneg fun v _ => hf v
  rw [halfWeight, hsum]
  linarith

/-- Equivalence between quasi-kernels of `D.induce W` and `D.IsQuasiKernelOn W`. -/
lemma isQuasiKernel_induce_iff {W : Finset V} {Q : Finset {v : V // v ∈ W}} :
    (D.induce W).IsQuasiKernel Q ↔ D.IsQuasiKernelOn W (Q.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  let emb : {v : V // v ∈ W} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · rintro ⟨hI, hC⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_map.1 hu with ⟨x, _, rfl⟩
      exact x.2
    · intro u hu v hv
      rcases Finset.mem_map.1 hu with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.1 hv with ⟨y, hy, rfl⟩
      exact hI x hx y hy
    · intro u hu
      have hmem : (⟨u, hu⟩ : {v : V // v ∈ W}) ∈
          (D.induce W).closedIn ((D.induce W).closedIn Q) := by
        rw [hC]; exact Finset.mem_univ _
      rw [mem_closedIn] at hmem
      rw [mem_closedInOn]
      refine ⟨?_, hu⟩
      rcases hmem with h1 | ⟨y, hy, hadj⟩
      · rw [mem_closedIn] at h1
        left
        rw [mem_closedInOn]
        refine ⟨?_, hu⟩
        rcases h1 with hq | ⟨z, hz, hadj'⟩
        · exact Or.inl (Finset.mem_map.2 ⟨⟨u, hu⟩, hq, rfl⟩)
        · exact Or.inr ⟨z.1, Finset.mem_map.2 ⟨z, hz, rfl⟩, hadj'⟩
      · right
        refine ⟨y.1, ?_, hadj⟩
        rw [mem_closedIn] at hy
        rw [mem_closedInOn]
        refine ⟨?_, y.2⟩
        rcases hy with hq | ⟨z, hz, hadj'⟩
        · exact Or.inl (Finset.mem_map.2 ⟨y, hq, rfl⟩)
        · exact Or.inr ⟨z.1, Finset.mem_map.2 ⟨z, hz, rfl⟩, hadj'⟩
  · rintro ⟨_, hI, hC⟩
    refine ⟨?_, ?_⟩
    · intro x hx y hy
      exact hI x.1 (Finset.mem_map.2 ⟨x, hx, rfl⟩) y.1 (Finset.mem_map.2 ⟨y, hy, rfl⟩)
    · apply Finset.eq_univ_iff_forall.mpr
      intro x
      have hx := hC x.2
      rw [mem_closedInOn] at hx
      rw [mem_closedIn]
      rcases hx.1 with h1 | ⟨y, hy, hadj⟩
      · left
        rw [mem_closedInOn] at h1
        rw [mem_closedIn]
        rcases h1.1 with hq | ⟨z, hz, hadj'⟩
        · rcases Finset.mem_map.1 hq with ⟨a, ha, hae⟩
          have : a = x := Subtype.ext hae
          exact Or.inl (this ▸ ha)
        · rcases Finset.mem_map.1 hz with ⟨a, ha, rfl⟩
          exact Or.inr ⟨a, ha, hadj'⟩
      · rw [mem_closedInOn] at hy
        right
        refine ⟨⟨y, hy.2⟩, ?_, hadj⟩
        rw [mem_closedIn]
        rcases hy.1 with hq | ⟨z, hz, hadj'⟩
        · rcases Finset.mem_map.1 hq with ⟨a, ha, hae⟩
          have : a = ⟨y, hy.2⟩ := Subtype.ext hae
          exact Or.inl (this ▸ ha)
        · rcases Finset.mem_map.1 hz with ⟨a, ha, rfl⟩
          exact Or.inr ⟨a, ha, hadj'⟩

end FiniteBasic

/-! ### Helper lemma: elementary Cauchy–Schwarz and lexicographic maximization -/

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j ∈ s, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := by
        intro j _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := by rw [← Finset.mul_sum]
    rw [h2]
    ring
  linarith

private lemma exists_lex_max {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (g : α → ℕ) :
    ∃ x ∈ s, ∀ y ∈ s, f y < f x ∨ (f y = f x ∧ g y ≤ g x) := by
  obtain ⟨x₀, hx₀, hfmax⟩ := s.exists_max_image f hs
  let t : Finset α := s.filter fun y => f y = f x₀
  have ht : t.Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
  obtain ⟨x, hx, hgmax⟩ := t.exists_max_image g ht
  have hx_mem : x ∈ s := (Finset.mem_filter.1 hx).1
  have hfx : f x = f x₀ := (Finset.mem_filter.1 hx).2
  refine ⟨x, hx_mem, fun y hy => ?_⟩
  have hle : f y ≤ f x := by rw [hfx]; exact hfmax y hy
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · right
    refine ⟨heq, hgmax y (Finset.mem_filter.2 ⟨hy, heq.trans hfx⟩)⟩

/-! ## Section 2: Chvátal–Lovász (1974) & Universal Independent-Set Coverage Floor -/

section ChvatalLovasz

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- **Chvátal–Lovász Quasi-Kernel Existence on Induced Subsets (1974):**
Every finite subset `W` of a loopless digraph has a quasi-kernel in `D[W]`. -/
theorem chvatal_lovasz_exists_qk_on (W : Finset V) :
    ∃ Q : Finset V, D.IsQuasiKernelOn W Q := by
  classical
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hW : W = ∅
    · subst hW
      exact ⟨∅, Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hW
      let W' : Finset V := W \ D.closedIn {v}
      have hW'_sub : W' ⊆ W := Finset.sdiff_subset
      have hv_not : v ∉ W' := by
        simp [W', mem_closedIn]
      have hcard_lt : W'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hW'_sub, fun heq => hv_not (heq ▸ hv)⟩)
      obtain ⟨R, hRW', hRI, hRC⟩ := ih W'.card hcard_lt W' rfl
      by_cases hv_in : v ∈ D.inN R
      · refine ⟨R, hRW'.trans hW'_sub, hRI, ?_⟩
        intro u hu
        by_cases huW' : u ∈ W'
        · have huR := hRC huW'
          rw [mem_closedInOn] at huR ⊢
          refine ⟨?_, hu⟩
          rcases huR.1 with h1 | ⟨y, hy, hadj⟩
          · left
            rw [mem_closedInOn] at h1 ⊢
            exact ⟨h1.1, hu⟩
          · right
            rw [mem_closedInOn] at hy
            exact ⟨y, (D.mem_closedInOn).2 ⟨hy.1, hW'_sub hy.2⟩, hadj⟩
        · have hu_cl : u ∈ D.closedIn {v} := by
            by_contra hnc
            exact huW' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
          rw [mem_closedIn] at hu_cl
          rcases hu_cl with huv | ⟨x, hx, hadj⟩
          · rw [Finset.mem_singleton] at huv
            subst huv
            rw [mem_closedInOn]
            refine ⟨Or.inl ((D.mem_closedInOn).2 ⟨Or.inr ((D.mem_inN).1 hv_in), hu⟩), hu⟩
          · rw [Finset.mem_singleton] at hx
            rw [hx] at hadj
            rw [mem_closedInOn]
            refine ⟨Or.inr ⟨v, (D.mem_closedInOn).2 ⟨Or.inr ((D.mem_inN).1 hv_in), hv⟩, hadj⟩, hu⟩
      · refine ⟨insert v R, Finset.insert_subset_iff.2 ⟨hv, hRW'.trans hW'_sub⟩, ?_, ?_⟩
        · intro x hx y hy hadj
          rcases Finset.mem_insert.1 hx with hxv | hxR
          · rcases Finset.mem_insert.1 hy with hyv | hyR
            · rw [hxv, hyv] at hadj
              exact D.loopless v hadj
            · rw [hxv] at hadj
              exact hv_in ((D.mem_inN).2 ⟨y, hyR, hadj⟩)
          · rcases Finset.mem_insert.1 hy with hyv | hyR
            · rw [hyv] at hadj
              have hxW' := hRW' hxR
              have hx_not : x ∉ D.closedIn {v} := (Finset.mem_sdiff.1 hxW').2
              exact hx_not ((D.mem_closedIn).2 (Or.inr ⟨v, Finset.mem_singleton_self v, hadj⟩))
            · exact hRI x hxR y hyR hadj
        · intro u hu
          by_cases huW' : u ∈ W'
          · have huR := hRC huW'
            rw [mem_closedInOn] at huR ⊢
            refine ⟨?_, hu⟩
            have hsub : R ⊆ insert v R := Finset.subset_insert v R
            rcases huR.1 with h1 | ⟨y, hy, hadj⟩
            · left
              rw [mem_closedInOn] at h1 ⊢
              refine ⟨?_, hu⟩
              rcases h1.1 with hr | ⟨z, hz, hadj'⟩
              · exact Or.inl (hsub hr)
              · exact Or.inr ⟨z, hsub hz, hadj'⟩
            · right
              rw [mem_closedInOn] at hy
              refine ⟨y, (D.mem_closedInOn).2 ⟨?_, hW'_sub hy.2⟩, hadj⟩
              rcases hy.1 with hr | ⟨z, hz, hadj'⟩
              · exact Or.inl (hsub hr)
              · exact Or.inr ⟨z, hsub hz, hadj'⟩
          · have hu_cl : u ∈ D.closedIn {v} := by
              by_contra hnc
              exact huW' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
            rw [mem_closedIn] at hu_cl
            rw [mem_closedInOn]
            refine ⟨Or.inl ((D.mem_closedInOn).2 ⟨?_, hu⟩), hu⟩
            rcases hu_cl with huv | ⟨x, hx, hadj⟩
            · rw [Finset.mem_singleton] at huv
              exact Or.inl (huv ▸ Finset.mem_insert_self v R)
            · rw [Finset.mem_singleton] at hx
              exact Or.inr ⟨v, Finset.mem_insert_self v R, hx ▸ hadj⟩

/-- **Chvátal–Lovász Theorem (1974):** Every finite loopless digraph has a quasi-kernel. -/
theorem chvatal_lovasz_exists_qk : ∃ Q : Finset V, D.IsQuasiKernel Q := by
  obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk_on Finset.univ
  exact ⟨Q, (D.isQuasiKernel_iff_on_univ).2 hQ⟩

/-- On an empty vertex type, `HasCovGe θ` holds vacuously for every `θ : ℝ`. -/
lemma hasCovGe_of_isEmpty [IsEmpty V] (θ : ℝ) : D.HasCovGe θ := fun f _ =>
  ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => (IsEmpty.false v).elim⟩,
    by simp [closedIn, inN]⟩

/-- On an empty vertex type, `HasHalfCovGe θ` holds vacuously for every `θ : ℝ`. -/
lemma hasHalfCovGe_of_isEmpty [IsEmpty V] (θ : ℝ) : D.HasHalfCovGe θ := fun f _ =>
  ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => (IsEmpty.false v).elim⟩,
    by simp [halfWeight, inN]⟩

/-- Empty-digraph convention: `γ_cov(∅) = 1`. -/
@[simp]
theorem gammaCov_of_isEmpty [IsEmpty V] : D.gammaCov = 1 := by
  simp [gammaCov]

/-- Empty-digraph convention: `γ_cov^(1/2)(∅) = 1`. -/
@[simp]
theorem gammaHalfCov_of_isEmpty [IsEmpty V] : D.gammaHalfCov = 1 := by
  simp [gammaHalfCov]

/-- On nonempty digraphs, `gammaCov` equals the real supremum of feasible coverage thresholds. -/
lemma gammaCov_eq_sSup [Nonempty V] : D.gammaCov = sSup {θ : ℝ | D.HasCovGe θ} := by
  simp [gammaCov, not_isEmpty_of_nonempty]

/-- On nonempty digraphs, `gammaHalfCov` equals the real supremum of feasible half-credit thresholds. -/
lemma gammaHalfCov_eq_sSup [Nonempty V] : D.gammaHalfCov = sSup {θ : ℝ | D.HasHalfCovGe θ} := by
  simp [gammaHalfCov, not_isEmpty_of_nonempty]

/-- Characterization of `HasCovGe` via the real supremum `gammaCov` on nonempty digraphs. -/
theorem hasCovGe_iff_le_gammaCov [Nonempty V] (θ : ℝ) :
    D.HasCovGe θ ↔ θ ≤ D.gammaCov := by
  rw [D.gammaCov_eq_sSup]
  have hne : {t : ℝ | D.HasCovGe t}.Nonempty := by
    refine ⟨0, fun f hf => ?_⟩
    obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    exact ⟨Q, hQ, by simp [Finset.sum_nonneg fun v _ => hf v]⟩
  have hbdd : BddAbove {t : ℝ | D.HasCovGe t} := by
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨Q, _, hcov⟩ := ht (fun _ => 1) (fun _ => zero_le_one)
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hle : ∑ _v ∈ D.closedIn Q, (1 : ℝ) ≤ ∑ _v : V, (1 : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one
    have hsum1 : ∑ _v : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
    rw [hsum1] at hcov hle
    nlinarith
  constructor
  · intro h
    exact le_csSup hbdd h
  · intro hle f hf
    let qks : Finset (Finset V) := Finset.univ.filter D.IsQuasiKernel
    obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
    have hqks_ne : qks.Nonempty := ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
    obtain ⟨Qmax, hQmax_mem, hQmax⟩ :=
      qks.exists_max_image (fun Q => ∑ v ∈ D.closedIn Q, f v) hqks_ne
    have hQmax_qk : D.IsQuasiKernel Qmax := (Finset.mem_filter.1 hQmax_mem).2
    refine ⟨Qmax, hQmax_qk, ?_⟩
    have hsum_nonneg : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
    · rw [← hzero, mul_zero]
      exact Finset.sum_nonneg fun v _ => hf v
    · have hupper : sSup {t : ℝ | D.HasCovGe t} ≤ (∑ v ∈ D.closedIn Qmax, f v) / (∑ v : V, f v) := by
        apply csSup_le hne
        intro t ht
        obtain ⟨Q, hQ, hcov⟩ := ht f hf
        have hleQ : ∑ v ∈ D.closedIn Q, f v ≤ ∑ v ∈ D.closedIn Qmax, f v :=
          hQmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)
        rw [le_div_iff₀ hpos]
        exact hcov.trans hleQ
      have hθ : θ ≤ (∑ v ∈ D.closedIn Qmax, f v) / (∑ v : V, f v) := hle.trans hupper
      exact (le_div_iff₀ hpos).1 hθ

/-- Characterization of `HasHalfCovGe` via the real supremum `gammaHalfCov` on nonempty digraphs. -/
theorem hasHalfCovGe_iff_le_gammaHalfCov [Nonempty V] (θ : ℝ) :
    D.HasHalfCovGe θ ↔ θ ≤ D.gammaHalfCov := by
  rw [D.gammaHalfCov_eq_sSup]
  have hne : {t : ℝ | D.HasHalfCovGe t}.Nonempty := by
    refine ⟨0, fun f hf => ?_⟩
    obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    refine ⟨Q, hQ, ?_⟩
    rw [zero_mul, halfWeight]
    have h1 : 0 ≤ ∑ v ∈ D.inN Q, f v := Finset.sum_nonneg fun v _ => hf v
    have h2 : 0 ≤ ∑ v ∈ Q, f v := Finset.sum_nonneg fun v _ => hf v
    linarith
  have hbdd : BddAbove {t : ℝ | D.HasHalfCovGe t} := by
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨Q, hQ, hcov⟩ := ht (fun _ => 1) (fun _ => zero_le_one)
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hle : D.halfWeight (fun _ => 1) Q ≤ ∑ _v : V, (1 : ℝ) :=
      (D.halfWeight_le_closedIn hQ.1 fun _ => zero_le_one).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one)
    have hsum1 : ∑ _v : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
    rw [hsum1] at hcov hle
    nlinarith
  constructor
  · intro h
    exact le_csSup hbdd h
  · intro hle f hf
    let qks : Finset (Finset V) := Finset.univ.filter D.IsQuasiKernel
    obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
    have hqks_ne : qks.Nonempty := ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
    obtain ⟨Qmax, hQmax_mem, hQmax⟩ := qks.exists_max_image (fun Q => D.halfWeight f Q) hqks_ne
    have hQmax_qk : D.IsQuasiKernel Qmax := (Finset.mem_filter.1 hQmax_mem).2
    refine ⟨Qmax, hQmax_qk, ?_⟩
    have hsum_nonneg : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
    · rw [← hzero, mul_zero, halfWeight]
      have h1 : 0 ≤ ∑ v ∈ D.inN Qmax, f v := Finset.sum_nonneg fun v _ => hf v
      have h2 : 0 ≤ ∑ v ∈ Qmax, f v := Finset.sum_nonneg fun v _ => hf v
      linarith
    · have hupper : sSup {t : ℝ | D.HasHalfCovGe t} ≤ D.halfWeight f Qmax / (∑ v : V, f v) := by
        apply csSup_le hne
        intro t ht
        obtain ⟨Q, hQ, hcov⟩ := ht f hf
        have hleQ : D.halfWeight f Q ≤ D.halfWeight f Qmax :=
          hQmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)
        rw [le_div_iff₀ hpos]
        exact hcov.trans hleQ
      have hθ : θ ≤ D.halfWeight f Qmax / (∑ v : V, f v) := hle.trans hupper
      exact (le_div_iff₀ hpos).1 hθ

/-- Existence of a minimum-size quasi-kernel achieving `D.q2`. -/
lemma exists_isQuasiKernel_card_eq_q2 :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = D.q2 := by
  have hne : {k : ℕ | ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = k}.Nonempty := by
    obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    exact ⟨Q.card, Q, hQ, rfl⟩
  exact Nat.sInf_mem hne

lemma q2_le_of_isQuasiKernel {Q : Finset V} (hQ : D.IsQuasiKernel Q) : D.q2 ≤ Q.card :=
  Nat.sInf_le ⟨Q, hQ, rfl⟩

lemma q2_le_iff (k : ℕ) : D.q2 ≤ k ↔ ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card ≤ k := by
  constructor
  · intro h
    obtain ⟨Q, hQ, hcard⟩ := D.exists_isQuasiKernel_card_eq_q2
    exact ⟨Q, hQ, hcard.le.trans h⟩
  · rintro ⟨Q, hQ, hcard⟩
    exact (D.q2_le_of_isQuasiKernel hQ).trans hcard

end ChvatalLovasz

/-! ### Bilinear Energy Polarization and Universal Independent-Set Floor -/

section Polarization

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- In-neighborhood of `v` inside a vertex subset `U`. -/
noncomputable def inOn (U : Finset V) (v : V) : Finset V :=
  U.filter fun u => D.adj u v

/-- Asymmetric out-neighborhood of `v` inside `U`: `{u ∈ U | v → u ∧ ¬(u → v)}`. -/
noncomputable def asymOutOn (U : Finset V) (v : V) : Finset V :=
  U.filter fun u => D.adj v u ∧ ¬ D.adj u v

/-- Closed undirected neighborhood of `v` inside `U`: `{u ∈ U | u = v ∨ u → v ∨ v → u}`. -/
noncomputable def closedUndirOn (U : Finset V) (v : V) : Finset V :=
  U.filter fun u => u = v ∨ D.adj u v ∨ D.adj v u

/-- Closed in-neighborhood of `{v}` inside `U`. -/
noncomputable def closedInPtOn (U : Finset V) (v : V) : Finset V :=
  U.filter fun u => u = v ∨ D.adj u v

/-- Half-credit polarization surplus `Δ^(1/2)_{U, f}(v)`. -/
noncomputable def deltaHalf (U : Finset V) (f : V → ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ((∑ u ∈ D.inOn U v, f u) - ∑ u ∈ D.asymOutOn U v, f u)

/-- Full-ball polarization surplus `Δ_{U, f}(v)`. -/
noncomputable def deltaFull (U : Finset V) (f : V → ℝ) (v : V) : ℝ :=
  (1 / 2 : ℝ) * (f v + (∑ u ∈ D.inOn U v, f u) - ∑ u ∈ D.asymOutOn U v, f u)

omit [Fintype V] in
lemma closedUndirOn_sum_eq (U : Finset V) (f : V → ℝ) {v : V} (hv : v ∈ U) :
    ∑ u ∈ D.closedUndirOn U v, f u =
      f v + (∑ u ∈ D.inOn U v, f u) + ∑ u ∈ D.asymOutOn U v, f u := by
  have h1 : D.closedUndirOn U v = insert v (D.inOn U v ∪ D.asymOutOn U v) := by
    ext u
    simp only [closedUndirOn, inOn, asymOutOn, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_union]
    constructor
    · rintro ⟨huU, rfl | hadj1 | hadj2⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨huU, hadj1⟩)
      · by_cases hback : D.adj u v
        · exact Or.inr (Or.inl ⟨huU, hback⟩)
        · exact Or.inr (Or.inr ⟨huU, hadj2, hback⟩)
    · rintro (rfl | ⟨huU, hadj1⟩ | ⟨huU, hadj2, _⟩)
      · exact ⟨hv, Or.inl rfl⟩
      · exact ⟨huU, Or.inr (Or.inl hadj1)⟩
      · exact ⟨huU, Or.inr (Or.inr hadj2)⟩
  have hnotmem : v ∉ D.inOn U v ∪ D.asymOutOn U v := by
    simp [inOn, asymOutOn, D.loopless v]
  have hdisj : Disjoint (D.inOn U v) (D.asymOutOn U v) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_filter.1 hu2).2.2 (Finset.mem_filter.1 hu1).2
  rw [h1, Finset.sum_insert hnotmem, Finset.sum_union hdisj]
  ring

omit [Fintype V] in
lemma closedInPtOn_sum_eq (U : Finset V) (f : V → ℝ) {v : V} (hv : v ∈ U) :
    ∑ u ∈ D.closedInPtOn U v, f u = f v + ∑ u ∈ D.inOn U v, f u := by
  have h1 : D.closedInPtOn U v = insert v (D.inOn U v) := by
    ext u
    simp only [closedInPtOn, inOn, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨huU, rfl | hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨huU, hadj⟩
    · rintro (rfl | ⟨huU, hadj⟩)
      · exact ⟨hv, Or.inl rfl⟩
      · exact ⟨huU, Or.inr hadj⟩
  have hnotmem : v ∉ D.inOn U v := by simp [inOn, D.loopless v]
  rw [h1, Finset.sum_insert hnotmem]

omit [Fintype V] in
lemma inOn_add_half_eq (U : Finset V) (f : V → ℝ) {v : V} (hv : v ∈ U) :
    (∑ u ∈ D.inOn U v, f u) + (1 / 2 : ℝ) * f v =
      (1 / 2 : ℝ) * (∑ u ∈ D.closedUndirOn U v, f u) + D.deltaHalf U f v := by
  rw [D.closedUndirOn_sum_eq U f hv, deltaHalf]
  ring

omit [Fintype V] in
lemma closedInPtOn_eq_half_undir_add_deltaFull (U : Finset V) (f : V → ℝ) {v : V} (hv : v ∈ U) :
    ∑ u ∈ D.closedInPtOn U v, f u =
      (1 / 2 : ℝ) * (∑ u ∈ D.closedUndirOn U v, f u) + D.deltaFull U f v := by
  rw [D.closedInPtOn_sum_eq U f hv, D.closedUndirOn_sum_eq U f hv, deltaFull]
  ring

omit [Fintype V] [DecidableEq V] in
/-- **Bilinear Energy Polarization Cancellation (Half-Credit Form):**
Asymmetric arcs cancel identically in `∑_{v ∈ U} f(v) Δ^(1/2)_{U,f}(v)`, leaving only the
nonnegative digon energy `½ ∑_{u ↔ v} f(u) f(v)`. -/
theorem sum_mul_deltaHalf_eq_digons (U : Finset V) (f : V → ℝ) :
    ∑ v ∈ U, f v * D.deltaHalf U f v =
      (1 / 2 : ℝ) * ∑ v ∈ U, ∑ u ∈ U, if D.adj u v ∧ D.adj v u then f v * f u else 0 := by
  have hrew : ∀ v ∈ U,
      f v * D.deltaHalf U f v =
        (1 / 2 : ℝ) *
          ((∑ u ∈ U, if D.adj u v ∧ D.adj v u then f v * f u else 0) +
           (∑ u ∈ U, if D.adj u v ∧ ¬ D.adj v u then f v * f u else 0) -
           (∑ u ∈ U, if D.adj v u ∧ ¬ D.adj u v then f v * f u else 0)) := by
    intro v _
    have hin : ∑ u ∈ D.inOn U v, f u =
        (∑ u ∈ U, if D.adj u v ∧ D.adj v u then f u else 0) +
        (∑ u ∈ U, if D.adj u v ∧ ¬ D.adj v u then f u else 0) := by
      rw [inOn, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h1 : D.adj u v <;> by_cases h2 : D.adj v u <;> simp [h1, h2]
    have hout : ∑ u ∈ D.asymOutOn U v, f u =
        ∑ u ∈ U, if D.adj v u ∧ ¬ D.adj u v then f u else 0 := by
      rw [asymOutOn, Finset.sum_filter]
    rw [deltaHalf, hin, hout]
    have hm1 : f v * ∑ u ∈ U, (if D.adj u v ∧ D.adj v u then f u else 0) =
        ∑ u ∈ U, if D.adj u v ∧ D.adj v u then f v * f u else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    have hm2 : f v * ∑ u ∈ U, (if D.adj u v ∧ ¬ D.adj v u then f u else 0) =
        ∑ u ∈ U, if D.adj u v ∧ ¬ D.adj v u then f v * f u else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    have hm3 : f v * ∑ u ∈ U, (if D.adj v u ∧ ¬ D.adj u v then f u else 0) =
        ∑ u ∈ U, if D.adj v u ∧ ¬ D.adj u v then f v * f u else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    linarith
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hcancel :
      (∑ v ∈ U, ∑ u ∈ U, if D.adj u v ∧ ¬ D.adj v u then f v * f u else 0) =
      (∑ v ∈ U, ∑ u ∈ U, if D.adj v u ∧ ¬ D.adj u v then f v * f u else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [hcancel]
  ring

omit [Fintype V] [DecidableEq V] in
/-- **Bilinear Energy Polarization Cancellation (Full-Ball Form):**
`∑_{v ∈ U} f(v) Δ_{U,f}(v) = ½ ∑_{v ∈ U} f(v)² + ½ ∑_{u ↔ v} f(u) f(v)`. -/
theorem sum_mul_deltaFull_eq_sq_add_digons (U : Finset V) (f : V → ℝ) :
    ∑ v ∈ U, f v * D.deltaFull U f v =
      (1 / 2 : ℝ) * (∑ v ∈ U, (f v) ^ 2) +
      (1 / 2 : ℝ) * ∑ v ∈ U, ∑ u ∈ U, if D.adj u v ∧ D.adj v u then f v * f u else 0 := by
  have hrel : ∀ v ∈ U, f v * D.deltaFull U f v =
      (1 / 2 : ℝ) * (f v) ^ 2 + f v * D.deltaHalf U f v := by
    intro v _
    rw [deltaFull, deltaHalf]
    ring
  rw [Finset.sum_congr rfl hrel, Finset.sum_add_distrib, ← Finset.mul_sum,
    D.sum_mul_deltaHalf_eq_digons]

omit [Fintype V] [DecidableEq V] in
lemma sum_mul_deltaHalf_nonneg (U : Finset V) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v) :
    0 ≤ ∑ v ∈ U, f v * D.deltaHalf U f v := by
  rw [D.sum_mul_deltaHalf_eq_digons]
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact mul_nonneg (hf v) (hf u)
  · exact le_rfl

omit [Fintype V] [DecidableEq V] in
lemma sum_mul_deltaFull_ge_half_sq (U : Finset V) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v) :
    (1 / 2 : ℝ) * (∑ v ∈ U, (f v) ^ 2) ≤ ∑ v ∈ U, f v * D.deltaFull U f v := by
  rw [D.sum_mul_deltaFull_eq_sq_add_digons]
  have hdig : 0 ≤ (1 / 2 : ℝ) *
      ∑ v ∈ U, ∑ u ∈ U, if D.adj u v ∧ D.adj v u then f v * f u else 0 := by
    refine mul_nonneg (by norm_num) ?_
    refine Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun u _ => ?_
    split_ifs
    · exact mul_nonneg (hf v) (hf u)
    · exact le_rfl
  linarith

omit [Fintype V] [DecidableEq V] in
lemma deltaHalf_nonneg_of_max {U : Finset V} {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v)
    {v : V} (hmax : ∀ u ∈ U, D.deltaHalf U f u ≤ D.deltaHalf U f v) :
    0 ≤ D.deltaHalf U f v := by
  have hsum_nonneg : 0 ≤ ∑ u ∈ U, f u := Finset.sum_nonneg fun u _ => hf u
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · have hall : ∀ u ∈ U, f u = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hf u).1 hzero.symm
    have hin0 : ∑ u ∈ D.inOn U v, f u = 0 :=
      Finset.sum_eq_zero fun u hu => hall u (Finset.mem_filter.1 hu).1
    have hout0 : ∑ u ∈ D.asymOutOn U v, f u = 0 :=
      Finset.sum_eq_zero fun u hu => hall u (Finset.mem_filter.1 hu).1
    rw [deltaHalf, hin0, hout0]
    norm_num
  · have h1 : 0 ≤ ∑ u ∈ U, f u * D.deltaHalf U f u := D.sum_mul_deltaHalf_nonneg U hf
    have h2 : ∑ u ∈ U, f u * D.deltaHalf U f u ≤ (∑ u ∈ U, f u) * D.deltaHalf U f v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hmax u hu) (hf u)
    nlinarith

omit [Fintype V] [DecidableEq V] in
lemma deltaFull_ge_of_max {U : Finset V} (hU : U.Nonempty) {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v)
    {v : V} (hv : v ∈ U) (hmax : ∀ u ∈ U, D.deltaFull U f u ≤ D.deltaFull U f v) :
    (1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) ≤ D.deltaFull U f v := by
  have hcard_pos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU.card_pos
  have hsum_nonneg : 0 ≤ ∑ u ∈ U, f u := Finset.sum_nonneg fun u _ => hf u
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · have hall : ∀ u ∈ U, f u = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hf u).1 hzero.symm
    have hfv : f v = 0 := hall v hv
    have hin0 : ∑ u ∈ D.inOn U v, f u = 0 :=
      Finset.sum_eq_zero fun u hu => hall u (Finset.mem_filter.1 hu).1
    have hout0 : ∑ u ∈ D.asymOutOn U v, f u = 0 :=
      Finset.sum_eq_zero fun u hu => hall u (Finset.mem_filter.1 hu).1
    rw [← hzero, mul_zero, deltaFull, hfv, hin0, hout0]
    norm_num
  · have hcs : (∑ u ∈ U, f u) ^ 2 ≤ (U.card : ℝ) * ∑ u ∈ U, (f u) ^ 2 :=
      sq_sum_le_card_mul_sum_sq U f
    have h1 : (1 / 2 : ℝ) * (∑ u ∈ U, (f u) ^ 2) ≤ ∑ u ∈ U, f u * D.deltaFull U f u :=
      D.sum_mul_deltaFull_ge_half_sq U hf
    have h2 : ∑ u ∈ U, f u * D.deltaFull U f u ≤ (∑ u ∈ U, f u) * D.deltaFull U f v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hmax u hu) (hf u)
    have h3 : (1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) ^ 2 ≤
        (∑ u ∈ U, f u) * D.deltaFull U f v := by
      have hdiv : (1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) ^ 2 ≤
          (1 / 2 : ℝ) * (∑ u ∈ U, (f u) ^ 2) := by
        have h2c : (0 : ℝ) < 2 * (U.card : ℝ) := by positivity
        rw [one_div_mul_eq_div, div_le_iff₀ h2c]
        linarith
      exact hdiv.trans (h1.trans h2)
    nlinarith

/-- Greedy polarization peeling producing an independent set `S ⊆ U` satisfying the half-credit
floor, and simultaneously certifying `D.IsQuasiKernelOn U S` when `D` is HAQT. -/
private lemma greedy_peel_half_aux (U : Finset V) (f : V → ℝ) (hf : ∀ v : V, 0 ≤ f v)
    (hHAQT_or_true : Prop)
    (hstep : ∀ (W : Finset V) (v : V), v ∈ W →
      (∀ w ∈ W, D.deltaHalf W f w < D.deltaHalf W f v ∨
        (D.deltaHalf W f w = D.deltaHalf W f v ∧
          (D.closedInPtOn W w).card ≤ (D.closedInPtOn W v).card)) →
      hHAQT_or_true →
      ∀ w ∈ D.asymOutOn W v, w ∈ D.closedInOn W (D.closedInOn W {v})) :
    ∃ S : Finset V, S ⊆ U ∧ D.IsIndep S ∧
      (1 / 2 : ℝ) * (∑ u ∈ U, f u) ≤
        (∑ u ∈ D.inN S ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ S, f u) ∧
      (hHAQT_or_true → D.IsQuasiKernelOn U S) := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hU : U = ∅
    · subst hU
      refine ⟨∅, Finset.Subset.refl _, D.isIndep_empty, by simp, fun _ =>
        ⟨Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩⟩
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.2 hU
      obtain ⟨v, hv, hlex⟩ :=
        exists_lex_max U hUne (fun w => D.deltaHalf U f w) (fun w => (D.closedInPtOn U w).card)
      have hmax : ∀ w ∈ U, D.deltaHalf U f w ≤ D.deltaHalf U f v := fun w hw => by
        rcases hlex w hw with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hdelta : 0 ≤ D.deltaHalf U f v := D.deltaHalf_nonneg_of_max hf hmax
      let Nv : Finset V := D.closedUndirOn U v
      let U' : Finset V := U \ Nv
      have hNv_sub : Nv ⊆ U := Finset.filter_subset _ U
      have hv_Nv : v ∈ Nv := Finset.mem_filter.2 ⟨hv, Or.inl rfl⟩
      have hU'_sub : U' ⊆ U := Finset.sdiff_subset
      have hcard_lt : U'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hU'_sub, fun heq => (Finset.mem_sdiff.1 (heq ▸ hv)).2 hv_Nv⟩)
      obtain ⟨S', hS'U', hS'I, hS'cov, hS'qk⟩ := ih U'.card hcard_lt U' rfl
      let S : Finset V := insert v S'
      have hv_not_S' : v ∉ S' := fun hv' => (Finset.mem_sdiff.1 (hS'U' hv')).2 hv_Nv
      have hS_sub : S ⊆ U := Finset.insert_subset_iff.2 ⟨hv, hS'U'.trans hU'_sub⟩
      have hS_ind : D.IsIndep S := by
        intro x hx y hy hadj
        rcases Finset.mem_insert.1 hx with hxv | hxS'
        · rcases Finset.mem_insert.1 hy with hyv | hyS'
          · rw [hxv, hyv] at hadj
            exact D.loopless v hadj
          · rw [hxv] at hadj
            exact (Finset.mem_sdiff.1 (hS'U' hyS')).2
              (Finset.mem_filter.2 ⟨hU'_sub (hS'U' hyS'), Or.inr (Or.inr hadj)⟩)
        · rcases Finset.mem_insert.1 hy with hyv | hyS'
          · rw [hyv] at hadj
            exact (Finset.mem_sdiff.1 (hS'U' hxS')).2
              (Finset.mem_filter.2 ⟨hU'_sub (hS'U' hxS'), Or.inr (Or.inl hadj)⟩)
          · exact hS'I x hxS' y hyS' hadj
      have hpart : ∑ u ∈ U, f u = (∑ u ∈ Nv, f u) + ∑ u ∈ U', f u := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hNv_sub]
      have hin_disj : Disjoint (D.inOn U v) (D.inN S' ∩ U') := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have huNv : u ∈ Nv := Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hu1).1, Or.inr (Or.inl (Finset.mem_filter.1 hu1).2)⟩
        exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hu2).2).2 huNv
      have hin_sub : D.inOn U v ∪ (D.inN S' ∩ U') ⊆ D.inN S ∩ U := by
        intro u hu
        rcases Finset.mem_union.1 hu with hu1 | hu2
        · rcases Finset.mem_filter.1 hu1 with ⟨huU, hadj⟩
          exact Finset.mem_inter.2 ⟨(D.mem_inN).2 ⟨v, Finset.mem_insert_self v S', hadj⟩, huU⟩
        · rcases Finset.mem_inter.1 hu2 with ⟨huin, huU'⟩
          rcases (D.mem_inN).1 huin with ⟨s, hs, hadj⟩
          exact Finset.mem_inter.2
            ⟨(D.mem_inN).2 ⟨s, Finset.mem_insert_of_mem hs, hadj⟩, hU'_sub huU'⟩
      have hsum_in : (∑ u ∈ D.inOn U v, f u) + (∑ u ∈ D.inN S' ∩ U', f u) ≤
          ∑ u ∈ D.inN S ∩ U, f u := by
        rw [← Finset.sum_union hin_disj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hin_sub fun u _ _ => hf u
      have hsum_S : ∑ u ∈ S, f u = f v + ∑ u ∈ S', f u := Finset.sum_insert hv_not_S'
      have hcov : (1 / 2 : ℝ) * (∑ u ∈ U, f u) ≤
          (∑ u ∈ D.inN S ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ S, f u) := by
        have hstep_v := D.inOn_add_half_eq U f hv
        rw [hpart, hsum_S]
        linarith
      refine ⟨S, hS_sub, hS_ind, hcov, fun hH => ?_⟩
      refine ⟨hS_sub, hS_ind, ?_⟩
      intro u hu
      by_cases huU' : u ∈ U'
      · have hqk' := (hS'qk hH).2.2 huU'
        rw [mem_closedInOn] at hqk' ⊢
        refine ⟨?_, hu⟩
        have hS'sub : S' ⊆ S := Finset.subset_insert v S'
        rcases hqk'.1 with h1 | ⟨y, hy, hadj⟩
        · left
          rw [mem_closedInOn] at h1 ⊢
          refine ⟨?_, hu⟩
          rcases h1.1 with hs | ⟨z, hz, hadj'⟩
          · exact Or.inl (hS'sub hs)
          · exact Or.inr ⟨z, hS'sub hz, hadj'⟩
        · right
          rw [mem_closedInOn] at hy
          refine ⟨y, (D.mem_closedInOn).2 ⟨?_, hU'_sub hy.2⟩, hadj⟩
          rcases hy.1 with hs | ⟨z, hz, hadj'⟩
          · exact Or.inl (hS'sub hs)
          · exact Or.inr ⟨z, hS'sub hz, hadj'⟩
      · have huNv : u ∈ Nv := by
          by_contra hnot
          exact huU' (Finset.mem_sdiff.2 ⟨hu, hnot⟩)
        rcases (Finset.mem_filter.1 huNv).2 with rfl | hadj_in | hadj_out
        · exact (D.mem_closedInOn).2
            ⟨Or.inl ((D.mem_closedInOn).2 ⟨Or.inl (Finset.mem_insert_self u S'), hu⟩), hu⟩
        · exact (D.mem_closedInOn).2
            ⟨Or.inl ((D.mem_closedInOn).2
              ⟨Or.inr ⟨v, Finset.mem_insert_self v S', hadj_in⟩, hu⟩), hu⟩
        · by_cases hback : D.adj u v
          · exact (D.mem_closedInOn).2
              ⟨Or.inl ((D.mem_closedInOn).2
                ⟨Or.inr ⟨v, Finset.mem_insert_self v S', hback⟩, hu⟩), hu⟩
          · have hu_ao : u ∈ D.asymOutOn U v := Finset.mem_filter.2 ⟨hu, hadj_out, hback⟩
            have hu2 := hstep U v hv hlex hH u hu_ao
            rw [mem_closedInOn] at hu2 ⊢
            refine ⟨?_, hu⟩
            have hvS : ({v} : Finset V) ⊆ S := Finset.singleton_subset_iff.2
              (Finset.mem_insert_self v S')
            rcases hu2.1 with h1 | ⟨y, hy, hadj⟩
            · left
              rw [mem_closedInOn] at h1 ⊢
              refine ⟨?_, hu⟩
              rcases h1.1 with hvv | ⟨z, hz, hadj'⟩
              · exact Or.inl (hvS hvv)
              · exact Or.inr ⟨z, hvS hz, hadj'⟩
            · right
              rw [mem_closedInOn] at hy
              refine ⟨y, (D.mem_closedInOn).2 ⟨?_, hy.2⟩, hadj⟩
              rcases hy.1 with hvv | ⟨z, hz, hadj'⟩
              · exact Or.inl (hvS hvv)
              · exact Or.inr ⟨z, hvS hz, hadj'⟩

/-- Greedy polarization peeling for full closed-neighborhood coverage `f(B(S))`, certifying both
the universal `(1/2 + 1/(2n))` floor and `IsQuasiKernelOn` on HAQT digraphs. -/
private lemma greedy_peel_full_aux (U : Finset V) (f : V → ℝ) (hf : ∀ v : V, 0 ≤ f v)
    (hHAQT_or_true : Prop)
    (hstep : ∀ (W : Finset V) (v : V), v ∈ W →
      (∀ w ∈ W, D.deltaFull W f w < D.deltaFull W f v ∨
        (D.deltaFull W f w = D.deltaFull W f v ∧
          (D.closedInPtOn W w).card ≤ (D.closedInPtOn W v).card)) →
      hHAQT_or_true →
      ∀ w ∈ D.asymOutOn W v, w ∈ D.closedInOn W (D.closedInOn W {v})) :
    ∃ S : Finset V, S ⊆ U ∧ (U.Nonempty → S.Nonempty) ∧ D.IsIndep S ∧
      (U.Nonempty →
        (1 / 2 + 1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) ≤
          ∑ u ∈ D.closedInOn U S, f u) ∧
      (1 / 2 : ℝ) * (∑ u ∈ U, f u) ≤ ∑ u ∈ D.closedInOn U S, f u ∧
      (hHAQT_or_true → D.IsQuasiKernelOn U S) := by
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hU : U = ∅
    · subst hU
      refine ⟨∅, Finset.Subset.refl _, fun hne => (hne.ne_empty rfl).elim,
        D.isIndep_empty, fun hne => (hne.ne_empty rfl).elim, by simp [closedInOn],
        fun _ => ⟨Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩⟩
    · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.2 hU
      obtain ⟨v, hv, hlex⟩ :=
        exists_lex_max U hUne (fun w => D.deltaFull U f w) (fun w => (D.closedInPtOn U w).card)
      have hmax : ∀ w ∈ U, D.deltaFull U f w ≤ D.deltaFull U f v := fun w hw => by
        rcases hlex w hw with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.le
      have hdelta : (1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) ≤ D.deltaFull U f v :=
        D.deltaFull_ge_of_max hUne hf hv hmax
      let Nv : Finset V := D.closedUndirOn U v
      let U' : Finset V := U \ Nv
      have hNv_sub : Nv ⊆ U := Finset.filter_subset _ U
      have hv_Nv : v ∈ Nv := Finset.mem_filter.2 ⟨hv, Or.inl rfl⟩
      have hU'_sub : U' ⊆ U := Finset.sdiff_subset
      have hcard_lt : U'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hU'_sub, fun heq => (Finset.mem_sdiff.1 (heq ▸ hv)).2 hv_Nv⟩)
      obtain ⟨S', hS'U', _, hS'I, _, hS'half, hS'qk⟩ := ih U'.card hcard_lt U' rfl
      let S : Finset V := insert v S'
      have hS_sub : S ⊆ U := Finset.insert_subset_iff.2 ⟨hv, hS'U'.trans hU'_sub⟩
      have hS_ind : D.IsIndep S := by
        intro x hx y hy hadj
        rcases Finset.mem_insert.1 hx with hxv | hxS'
        · rcases Finset.mem_insert.1 hy with hyv | hyS'
          · rw [hxv, hyv] at hadj
            exact D.loopless v hadj
          · rw [hxv] at hadj
            exact (Finset.mem_sdiff.1 (hS'U' hyS')).2
              (Finset.mem_filter.2 ⟨hU'_sub (hS'U' hyS'), Or.inr (Or.inr hadj)⟩)
        · rcases Finset.mem_insert.1 hy with hyv | hyS'
          · rw [hyv] at hadj
            exact (Finset.mem_sdiff.1 (hS'U' hxS')).2
              (Finset.mem_filter.2 ⟨hU'_sub (hS'U' hxS'), Or.inr (Or.inl hadj)⟩)
          · exact hS'I x hxS' y hyS' hadj
      have hpart : ∑ u ∈ U, f u = (∑ u ∈ Nv, f u) + ∑ u ∈ U', f u := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hNv_sub]
      have hdisj_cl : Disjoint (D.closedInPtOn U v) (D.closedInOn U' S') := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rcases Finset.mem_filter.1 hu1 with ⟨huU, rfl | hadj⟩
        · exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hu2).2).2 hv_Nv
        · exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hu2).2).2
            (Finset.mem_filter.2 ⟨huU, Or.inr (Or.inl hadj)⟩)
      have hsub_cl : D.closedInPtOn U v ∪ D.closedInOn U' S' ⊆ D.closedInOn U S := by
        intro u hu
        rcases Finset.mem_union.1 hu with hu1 | hu2
        · rcases Finset.mem_filter.1 hu1 with ⟨huU, rfl | hadj⟩
          · exact (D.mem_closedInOn).2 ⟨Or.inl (Finset.mem_insert_self u S'), huU⟩
          · exact (D.mem_closedInOn).2 ⟨Or.inr ⟨v, Finset.mem_insert_self v S', hadj⟩, huU⟩
        · rcases (D.mem_closedInOn).1 hu2 with ⟨h1, huU'⟩
          refine (D.mem_closedInOn).2 ⟨?_, hU'_sub huU'⟩
          rcases h1 with hs | ⟨s, hs, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem hs)
          · exact Or.inr ⟨s, Finset.mem_insert_of_mem hs, hadj⟩
      have hsum_cl : (∑ u ∈ D.closedInPtOn U v, f u) + (∑ u ∈ D.closedInOn U' S', f u) ≤
          ∑ u ∈ D.closedInOn U S, f u := by
        rw [← Finset.sum_union hdisj_cl]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_cl fun u _ _ => hf u
      have hcov_strong : (1 / 2 + 1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) ≤
          ∑ u ∈ D.closedInOn U S, f u := by
        have hstep_v := D.closedInPtOn_eq_half_undir_add_deltaFull U f hv
        rw [hpart] at hdelta ⊢
        linarith
      have hcov_half : (1 / 2 : ℝ) * (∑ u ∈ U, f u) ≤ ∑ u ∈ D.closedInOn U S, f u := by
        have hsum_nonneg : 0 ≤ ∑ u ∈ U, f u := Finset.sum_nonneg fun u _ => hf u
        have hpos_term : 0 ≤ (1 / (2 * (U.card : ℝ))) * (∑ u ∈ U, f u) := by
          positivity
        linarith
      refine ⟨S, hS_sub, fun _ => Finset.insert_nonempty v S', hS_ind,
        fun _ => by rw [← hcard]; exact hcov_strong, hcov_half, fun hH => ?_⟩
      refine ⟨hS_sub, hS_ind, ?_⟩
      intro u hu
      by_cases huU' : u ∈ U'
      · have hqk' := (hS'qk hH).2.2 huU'
        rw [mem_closedInOn] at hqk' ⊢
        refine ⟨?_, hu⟩
        have hS'sub : S' ⊆ S := Finset.subset_insert v S'
        rcases hqk'.1 with h1 | ⟨y, hy, hadj⟩
        · left
          rw [mem_closedInOn] at h1 ⊢
          refine ⟨?_, hu⟩
          rcases h1.1 with hs | ⟨z, hz, hadj'⟩
          · exact Or.inl (hS'sub hs)
          · exact Or.inr ⟨z, hS'sub hz, hadj'⟩
        · right
          rw [mem_closedInOn] at hy
          refine ⟨y, (D.mem_closedInOn).2 ⟨?_, hU'_sub hy.2⟩, hadj⟩
          rcases hy.1 with hs | ⟨z, hz, hadj'⟩
          · exact Or.inl (hS'sub hs)
          · exact Or.inr ⟨z, hS'sub hz, hadj'⟩
      · have huNv : u ∈ Nv := by
          by_contra hnot
          exact huU' (Finset.mem_sdiff.2 ⟨hu, hnot⟩)
        rcases (Finset.mem_filter.1 huNv).2 with rfl | hadj_in | hadj_out
        · exact (D.mem_closedInOn).2
            ⟨Or.inl ((D.mem_closedInOn).2 ⟨Or.inl (Finset.mem_insert_self u S'), hu⟩), hu⟩
        · exact (D.mem_closedInOn).2
            ⟨Or.inl ((D.mem_closedInOn).2
              ⟨Or.inr ⟨v, Finset.mem_insert_self v S', hadj_in⟩, hu⟩), hu⟩
        · by_cases hback : D.adj u v
          · exact (D.mem_closedInOn).2
              ⟨Or.inl ((D.mem_closedInOn).2
                ⟨Or.inr ⟨v, Finset.mem_insert_self v S', hback⟩, hu⟩), hu⟩
          · have hu_ao : u ∈ D.asymOutOn U v := Finset.mem_filter.2 ⟨hu, hadj_out, hback⟩
            have hu2 := hstep U v hv hlex hH u hu_ao
            rw [mem_closedInOn] at hu2 ⊢
            refine ⟨?_, hu⟩
            have hvS : ({v} : Finset V) ⊆ S := Finset.singleton_subset_iff.2
              (Finset.mem_insert_self v S')
            rcases hu2.1 with h1 | ⟨y, hy, hadj⟩
            · left
              rw [mem_closedInOn] at h1 ⊢
              refine ⟨?_, hu⟩
              rcases h1.1 with hvv | ⟨z, hz, hadj'⟩
              · exact Or.inl (hvS hvv)
              · exact Or.inr ⟨z, hvS hz, hadj'⟩
            · right
              rw [mem_closedInOn] at hy
              refine ⟨y, (D.mem_closedInOn).2 ⟨?_, hy.2⟩, hadj⟩
              rcases hy.1 with hvv | ⟨z, hz, hadj'⟩
              · exact Or.inl (hvS hvv)
              · exact Or.inr ⟨z, hvS hz, hadj'⟩

/-- **Universal Independent-Set Coverage Floor:**
Every finite nonempty loopless digraph of order `n` satisfies both
`HasIndCovGe D (1 / 2 + 1 / (2 * n))` and `HasIndHalfCovGe D (1 / 2)`. -/
theorem universal_ind_cov_floor [Nonempty V] :
    D.HasIndCovGe (1 / 2 + 1 / (2 * (Fintype.card V : ℝ))) ∧ D.HasIndHalfCovGe (1 / 2 : ℝ) := by
  constructor
  · intro f hf
    obtain ⟨S, _, hSne, hSI, hcov, _, _⟩ :=
      D.greedy_peel_full_aux Finset.univ f hf False (fun _ _ _ _ hF => hF.elim)
    refine ⟨S, ⟨hSne Finset.univ_nonempty, hSI⟩, ?_⟩
    have h1 := hcov Finset.univ_nonempty
    simpa [closedInOn] using h1
  · intro f hf
    obtain ⟨S, _, hSI, hcov, _⟩ :=
      D.greedy_peel_half_aux Finset.univ f hf False (fun _ _ _ _ hF => hF.elim)
    by_cases hSne : S.Nonempty
    · refine ⟨S, ⟨hSne, hSI⟩, ?_⟩
      simpa [halfWeight] using hcov
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      obtain ⟨v⟩ := ‹Nonempty V›
      refine ⟨{v}, ⟨Finset.singleton_nonempty v, D.isIndep_singleton v⟩, ?_⟩
      have h0 : (1 / 2 : ℝ) * (∑ u : V, f u) ≤ 0 := by simpa [inN] using hcov
      have hpos : 0 ≤ D.halfWeight f {v} := by
        rw [halfWeight]
        have h1 : 0 ≤ ∑ u ∈ D.inN {v}, f u := Finset.sum_nonneg fun u _ => hf u
        have h2 : 0 ≤ ∑ u ∈ ({v} : Finset V), f u := Finset.sum_nonneg fun u _ => hf u
        linarith
      exact h0.trans hpos

end Polarization

/-! ## Section 3: Bilinear Energy Polarization Closures & Landau's King Theorem -/

section Closures

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- Half-asymmetric quasi-transitive (HAQT) digraph:
whenever `a → b → c` with `a ≠ c` and `¬(c → b)`, vertices `a` and `c` are adjacent. -/
def IsHAQT : Prop :=
  ∀ a b c : V, D.adj a b → D.adj b c → a ≠ c → ¬ D.adj c b → D.adj a c ∨ D.adj c a

/-- Quasi-transitive digraph: whenever `a → b → c` with `a ≠ c`, `a` and `c` are adjacent. -/
def IsQuasiTransitive : Prop :=
  ∀ a b c : V, D.adj a b → D.adj b c → a ≠ c → D.adj a c ∨ D.adj c a

/-- Semicomplete digraph (digons allowed): every pair of distinct vertices is adjacent. -/
def IsSemicomplete : Prop :=
  ∀ u v : V, u ≠ v → D.adj u v ∨ D.adj v u

/-- Tournament: every pair of distinct vertices has a unique directed arc between them. -/
def IsTournament : Prop :=
  ∀ u v : V, u ≠ v → (D.adj u v ∧ ¬ D.adj v u) ∨ (D.adj v u ∧ ¬ D.adj u v)

omit [Fintype V] [DecidableEq V] in
lemma IsTournament.isSemicomplete {D : Digraph V} (h : D.IsTournament) : D.IsSemicomplete := by
  intro u v huv
  rcases h u v huv with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl h1
  · exact Or.inr h2

omit [Fintype V] [DecidableEq V] in
lemma IsSemicomplete.isQuasiTransitive {D : Digraph V} (h : D.IsSemicomplete) :
    D.IsQuasiTransitive :=
  fun a _ c _ _ hac => h a c hac

omit [Fintype V] [DecidableEq V] in
lemma IsQuasiTransitive.isHAQT {D : Digraph V} (h : D.IsQuasiTransitive) : D.IsHAQT :=
  fun a b c hab hbc hac _ => h a b c hab hbc hac

omit [Fintype V] [DecidableEq V] in
lemma IsTournament.op {D : Digraph V} (h : D.IsTournament) : D.op.IsTournament := by
  intro u v huv
  rcases h u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

/-- Core structural lemma for HAQT greedy peeling: if `v` maximizes `(Δ, |B_W(v)|)` lexicographically
(for either `deltaHalf` or `deltaFull`), every `w ∈ O_W(v) \ I_W(v)` reaches `v` in `≤ 2` steps
within `W`. -/
private lemma haqt_asymOut_in_twoBall (hHAQT : D.IsHAQT) (W : Finset V) (f : V → ℝ)
    (hf : ∀ u : V, 0 ≤ f u) {v : V} (hv : v ∈ W)
    {w : V} (hw : w ∈ D.asymOutOn W v)
    (hnot2 : w ∉ D.closedInOn W (D.closedInOn W {v})) :
    D.deltaHalf W f v ≤ D.deltaHalf W f w ∧
    D.deltaFull W f v ≤ D.deltaFull W f w ∧
    (D.closedInPtOn W v).card < (D.closedInPtOn W w).card := by
  rcases Finset.mem_filter.1 hw with ⟨hwW, hvw, hnwv⟩
  have hno2 : ∀ u ∈ W, D.adj w u → ¬ D.adj u v := by
    intro u huW hwu huv
    apply hnot2
    exact (D.mem_closedInOn).2
      ⟨Or.inr ⟨u, (D.mem_closedInOn).2 ⟨Or.inr ⟨v, Finset.mem_singleton_self v, huv⟩, huW⟩, hwu⟩,
        hwW⟩
  have hBv_sub_Iw : D.closedInPtOn W v ⊆ D.inOn W w := by
    intro u hu
    rcases Finset.mem_filter.1 hu with ⟨huW, rfl | huv⟩
    · exact Finset.mem_filter.2 ⟨huW, hvw⟩
    · have huw_ne : u ≠ w := by
        intro heq; subst heq; exact hnwv huv
      rcases hHAQT u v w huv hvw huw_ne hnwv with huw | hwu
      · exact Finset.mem_filter.2 ⟨huW, huw⟩
      · exact (hno2 u huW hwu huv).elim
  have hIw_sub_Bw : D.inOn W w ⊆ D.closedInPtOn W w := by
    intro u hu
    rcases Finset.mem_filter.1 hu with ⟨huW, huw⟩
    exact Finset.mem_filter.2 ⟨huW, Or.inr huw⟩
  have hIv_sub_Bv : D.inOn W v ⊆ D.closedInPtOn W v := by
    intro u hu
    rcases Finset.mem_filter.1 hu with ⟨huW, huv⟩
    exact Finset.mem_filter.2 ⟨huW, Or.inr huv⟩
  have hcard_lt : (D.closedInPtOn W v).card < (D.closedInPtOn W w).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hBv_sub_Iw.trans hIw_sub_Bw, ?_⟩
    intro heq
    have hw_in : w ∈ D.closedInPtOn W w := Finset.mem_filter.2 ⟨hwW, Or.inl rfl⟩
    have hw_in_Iw : w ∈ D.inOn W w := hBv_sub_Iw (heq ▸ hw_in)
    exact D.loopless w (Finset.mem_filter.1 hw_in_Iw).2
  have hao_sub : D.asymOutOn W w ⊆ D.asymOutOn W v := by
    intro z hz
    rcases Finset.mem_filter.1 hz with ⟨hzW, hwz, hnzw⟩
    have hvz_ne : v ≠ z := by
      intro heq; subst heq; exact hnzw hvw
    rcases hHAQT v w z hvw hwz hvz_ne hnzw with hvz | hzv
    · by_cases hzv' : D.adj z v
      · have hzIw : z ∈ D.inOn W w := hBv_sub_Iw (Finset.mem_filter.2 ⟨hzW, Or.inr hzv'⟩)
        exact (hnzw (Finset.mem_filter.1 hzIw).2).elim
      · exact Finset.mem_filter.2 ⟨hzW, hvz, hzv'⟩
    · have hzIw : z ∈ D.inOn W w := hBv_sub_Iw (Finset.mem_filter.2 ⟨hzW, Or.inr hzv⟩)
      exact (hnzw (Finset.mem_filter.1 hzIw).2).elim
  have hsum_in_le : ∑ u ∈ D.inOn W v, f u ≤ ∑ u ∈ D.inOn W w, f u :=
    Finset.sum_le_sum_of_subset_of_nonneg (hIv_sub_Bv.trans hBv_sub_Iw) fun u _ _ => hf u
  have hsum_B_le : ∑ u ∈ D.closedInPtOn W v, f u ≤ ∑ u ∈ D.inOn W w, f u :=
    Finset.sum_le_sum_of_subset_of_nonneg hBv_sub_Iw fun u _ _ => hf u
  have hsum_ao_le : ∑ u ∈ D.asymOutOn W w, f u ≤ ∑ u ∈ D.asymOutOn W v, f u :=
    Finset.sum_le_sum_of_subset_of_nonneg hao_sub fun u _ _ => hf u
  have hBv_eq := D.closedInPtOn_sum_eq W f hv
  have hfw_nonneg : 0 ≤ f w := hf w
  refine ⟨?_, ?_, hcard_lt⟩
  · rw [deltaHalf, deltaHalf]
    linarith
  · rw [deltaFull, deltaFull]
    linarith

/-- **Greedy-King Polarization Coverage Closure (Full-Ball Form):**
Every nonempty half-asymmetric quasi-transitive digraph of order `n` satisfies
`HasCovGe D (1 / 2 + 1 / (2 * n))`. -/
theorem haqt_greedy_king_cov [Nonempty V] (hHAQT : D.IsHAQT) :
    D.HasCovGe (1 / 2 + 1 / (2 * (Fintype.card V : ℝ))) := by
  intro f hf
  obtain ⟨S, _, _, _, hcov, _, hqk⟩ :=
    D.greedy_peel_full_aux Finset.univ f hf D.IsHAQT fun W v hv hlex hH w hw => by
      by_contra hnot2
      obtain ⟨_, hdf, hcard⟩ := D.haqt_asymOut_in_twoBall hH W f hf hv hw hnot2
      rcases hlex w (Finset.mem_filter.1 hw).1 with hlt | ⟨_, hle⟩
      · linarith
      · omega
  refine ⟨S, (D.isQuasiKernel_iff_on_univ).2 (hqk hHAQT), ?_⟩
  have h1 := hcov Finset.univ_nonempty
  simpa [closedInOn] using h1

/-- **Greedy-King Polarization Renormalization Closure (Half-Credit Form):**
Every half-asymmetric quasi-transitive digraph satisfies `HasHalfCovGe D (1 / 2)`. -/
theorem haqt_greedy_king_halfCov (hHAQT : D.IsHAQT) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  intro f hf
  obtain ⟨S, _, _, hcov, hqk⟩ :=
    D.greedy_peel_half_aux Finset.univ f hf D.IsHAQT fun W v hv hlex hH w hw => by
      by_contra hnot2
      obtain ⟨hdh, _, hcard⟩ := D.haqt_asymOut_in_twoBall hH W f hf hv hw hnot2
      rcases hlex w (Finset.mem_filter.1 hw).1 with hlt | ⟨_, hle⟩
      · linarith
      · omega
  refine ⟨S, (D.isQuasiKernel_iff_on_univ).2 (hqk hHAQT), ?_⟩
  simpa [halfWeight] using hcov

omit [Fintype V] in
lemma semicomplete_indep_card_le_one (hSemi : D.IsSemicomplete) {S : Finset V}
    (hS : D.IsIndep S) : S.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra huv
  rcases hSemi u v huv with h1 | h2
  · exact hS u hu v hv h1
  · exact hS v hv u hu h2

/-- **Landau's Absorbing King Theorem (1953) with Exact Coverage Floor (Corollary of Thm 3.1):**
Every nonempty finite semicomplete digraph (in particular, every tournament) has an absorbing king
`k` with `2 * |B({k})| ≥ n + 1`. -/
theorem landau_absorbing_king_theorem [Nonempty V] (hSemi : D.IsSemicomplete) :
    ∃ k : V, D.IsKing k ∧ Fintype.card V + 1 ≤ 2 * (D.closedIn {k}).card := by
  obtain ⟨Q, hQ, hcov⟩ := D.haqt_greedy_king_cov hSemi.isQuasiTransitive.isHAQT
    (fun _ => 1) (fun _ => zero_le_one)
  have hQne : Q.Nonempty := D.nonempty_of_isQuasiKernel hQ
  have hQcard : Q.card = 1 :=
    le_antisymm (D.semicomplete_indep_card_le_one hSemi hQ.1) hQne.card_pos
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hQcard
  refine ⟨k, hQ, ?_⟩
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum_univ : ∑ _v : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
  have hsum_cl : ∑ _v ∈ D.closedIn {k}, (1 : ℝ) = ((D.closedIn {k}).card : ℝ) := by simp
  rw [hsum_univ, hsum_cl] at hcov
  have hreal : (Fintype.card V : ℝ) + 1 ≤ 2 * ((D.closedIn {k}).card : ℝ) := by
    have hmul : (1 / 2 + 1 / (2 * (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) =
        ((Fintype.card V : ℝ) + 1) / 2 := by
      field_simp
    linarith
  exact_mod_cast hreal

/-- **Landau's King Theorem (1953) as a DATG Corollary:**
Every nonempty finite tournament `D` has an out-king `k` (every vertex is reachable from `k` in
at most `2` directed steps) whose closed out-neighborhood has size at least `(n + 1) / 2`. -/
theorem landau_king_theorem [Nonempty V] (hT : D.IsTournament) :
    ∃ k : V, D.IsOutKing k ∧ Fintype.card V + 1 ≤ 2 * ((D.outN {k}).card + 1) := by
  obtain ⟨k, hking, hcard⟩ := D.op.landau_absorbing_king_theorem hT.op.isSemicomplete
  refine ⟨k, hking, ?_⟩
  have hcl : D.op.closedIn {k} = insert k (D.outN {k}) := by
    ext u
    simp [closedIn, inN, outN, op]
  have hk_not : k ∉ D.outN {k} := by simp [outN, D.loopless k]
  rw [hcl, Finset.card_insert_of_notMem hk_not] at hcard
  exact hcard

/-- **Weighted Anchor-`v` Identity (exact, all finite loopless digraphs):**
`∑ v, f(v) * (f(B_D(v)) - f(O_D(v) \ B_D(v))) = ∑ v, f(v)^2 + ∑ v, ∑ u, 1[u ↔ v] * f(v) * f(u)`. -/
theorem weighted_anchor_identity (f : V → ℝ) :
    ∑ v : V, f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u) =
      (∑ v : V, (f v) ^ 2) +
      ∑ v : V, ∑ u : V, if D.adj u v ∧ D.adj v u then f v * f u else 0 := by
  have hbase := D.sum_mul_deltaFull_eq_sq_add_digons Finset.univ f
  have hterm : ∀ v : V,
      2 * (f v * D.deltaFull Finset.univ f v) =
        f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u) := by
    intro v
    have hcl : D.closedIn {v} = D.closedInPtOn Finset.univ v := by
      ext u
      simp [mem_closedIn, closedInPtOn]
    have hout : D.outN {v} \ D.closedIn {v} = D.asymOutOn Finset.univ v := by
      ext u
      simp only [Finset.mem_sdiff, mem_outN, mem_closedIn,
        Finset.mem_singleton, exists_eq_left, asymOutOn, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun h => D.loopless v (h ▸ h1), h2⟩⟩
    rw [hout, hcl]
    have hcl_sum := D.closedInPtOn_sum_eq Finset.univ f (Finset.mem_univ v)
    rw [hcl_sum]
    dsimp only [deltaFull, inOn]
    ring
  calc ∑ v : V, f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u)
      = ∑ v : V, 2 * (f v * D.deltaFull Finset.univ f v) :=
        Finset.sum_congr rfl fun v _ => (hterm v).symm
    _ = 2 * ∑ v : V, f v * D.deltaFull Finset.univ f v := (Finset.mul_sum _ _ _).symm
    _ = (∑ v : V, (f v) ^ 2) +
        ∑ v : V, ∑ u : V, if D.adj u v ∧ D.adj v u then f v * f u else 0 := by
        rw [hbase]; ring

/-- **Weighted Tournament Absorbing King Theorem:**
For every finite nonempty tournament `D` and every probability distribution `f` on `V`,
there exists an absorbing king `q` (`D.IsKing q`) satisfying
`(1 / 2) + (1 / 2) * ∑ v, (f v)^2 ≤ ∑ u ∈ D.closedIn {q}, f u` (and strictly `> 1 / 2`). -/
theorem tournament_weighted_absorbing_king [Nonempty V] (hT : D.IsTournament)
    (f : V → ℝ) (hf_nn : ∀ v : V, 0 ≤ f v) (hf_sum : ∑ v : V, f v = 1) :
    ∃ q : V,
      D.IsKing q ∧
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ v : V, (f v) ^ 2) ≤ ∑ u ∈ D.closedIn {q}, f u ∧
      (1 / 2 : ℝ) < ∑ u ∈ D.closedIn {q}, f u := by
  obtain ⟨q, _, hq_max⟩ := exists_lex_max Finset.univ Finset.univ_nonempty
    (fun v => ∑ u ∈ D.closedIn {v}, f u) (fun v => (D.inN {v}).card)
  have hking : D.IsKing q := by
    refine ⟨D.isIndep_singleton q, ?_⟩
    ext y
    refine ⟨fun _ => Finset.mem_univ y, fun _ => ?_⟩
    by_contra hy_not
    have hy_not_cl : y ∉ D.closedIn {q} := fun h => hy_not (D.subset_closedIn _ h)
    have hy_ne_q : y ≠ q := fun h => hy_not_cl (by simp [h])
    have hnot_yq : ¬ D.adj y q := fun h =>
      hy_not_cl ((D.mem_closedIn).mpr (Or.inr ⟨q, Finset.mem_singleton_self q, h⟩))
    have hqy : D.adj q y := (hT y q hy_ne_q).elim (fun h => False.elim (hnot_yq h.1)) (fun h => h.1)
    have hsub_in : D.inN {q} ⊆ D.inN {y} := by
      intro x hx
      rcases (D.mem_inN).mp hx with ⟨z, hz, hxz⟩
      rw [Finset.mem_singleton.mp hz] at hxz
      have hxy_ne : x ≠ y := fun h => hy_not_cl (h ▸ (D.mem_closedIn).mpr
        (Or.inr ⟨q, Finset.mem_singleton_self q, hxz⟩))
      have hnot_yx : ¬ D.adj y x := fun hyx => hy_not ((D.mem_closedIn).mpr
        (Or.inr ⟨x, (D.mem_closedIn).mpr
          (Or.inr ⟨q, Finset.mem_singleton_self q, hxz⟩), hyx⟩))
      exact (D.mem_inN).mpr
        ⟨y, Finset.mem_singleton_self y,
          (hT y x hxy_ne.symm).elim (fun h => False.elim (hnot_yx h.1)) (fun h => h.1)⟩
    have hq_in_y : q ∈ D.inN {y} := (D.mem_inN).mpr ⟨y, Finset.mem_singleton_self y, hqy⟩
    have hq_not_in_q : q ∉ D.inN {q} := by simp [D.loopless q]
    have hdeg_lt : (D.inN {q}).card < (D.inN {y}).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_in, fun h => hq_not_in_q (h ▸ hq_in_y)⟩)
    have hcl_sub : D.closedIn {q} ⊆ D.closedIn {y} := fun x hx => by
      rcases (D.mem_closedIn).mp hx with hx_eq | ⟨z, hz, hxz⟩
      · rw [Finset.mem_singleton.mp hx_eq]
        exact (D.mem_closedIn).mpr (Or.inr ⟨y, Finset.mem_singleton_self y, hqy⟩)
      · rw [Finset.mem_singleton.mp hz] at hxz
        exact D.inN_subset_closedIn {y}
          (hsub_in ((D.mem_inN).mpr ⟨q, Finset.mem_singleton_self q, hxz⟩))
    have hf_le : ∑ u ∈ D.closedIn {q}, f u ≤ ∑ u ∈ D.closedIn {y}, f u :=
      Finset.sum_le_sum_of_subset_of_nonneg hcl_sub fun u _ _ => hf_nn u
    rcases hq_max y (Finset.mem_univ y) with hlt | ⟨_, hgle⟩
    · linarith
    · omega
  have hpart : ∀ v : V,
      ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u = 1 - ∑ u ∈ D.closedIn {v}, f u := by
    intro v
    have hunion : D.closedIn {v} ∪ (D.outN {v} \ D.closedIn {v}) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      by_cases hu : u ∈ D.closedIn {v}
      · exact Or.inl hu
      · right
        refine ⟨?_, hu⟩
        have huv : u ≠ v := fun h => hu (by simp [h])
        have hnot : ¬ D.adj u v := fun h =>
          hu ((D.mem_closedIn).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, h⟩))
        exact (D.mem_outN).mpr
          ⟨v, Finset.mem_singleton_self v,
            (hT u v huv).elim (fun h => False.elim (hnot h.1)) (fun h => h.1)⟩
    have hdisj_co : Disjoint (D.closedIn {v}) (D.outN {v} \ D.closedIn {v}) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hsum := Finset.sum_union hdisj_co (f := f)
    rw [hunion, hf_sum] at hsum
    linarith
  have hid := D.weighted_anchor_identity f
  have hdig0 : ∑ v : V, ∑ u : V, (if D.adj u v ∧ D.adj v u then f v * f u else 0) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => by
      have : ¬ (D.adj u v ∧ D.adj v u) := fun ⟨h1, h2⟩ =>
        (hT u v (fun h => D.loopless u (h ▸ h1))).elim (fun h => h.2 h2) (fun h => h.2 h1)
      simp [this]
  rw [hdig0, add_zero] at hid
  have hbound : ∑ v : V, (f v) ^ 2 ≤ 2 * (∑ u ∈ D.closedIn {q}, f u) - 1 := by
    have hstep : ∀ v : V,
        f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u) ≤
          f v * (2 * (∑ u ∈ D.closedIn {q}, f u) - 1) := by
      intro v
      rw [hpart v]
      have hmax_v : ∑ u ∈ D.closedIn {v}, f u ≤ ∑ u ∈ D.closedIn {q}, f u := by
        rcases hq_max v (Finset.mem_univ v) with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact mul_le_mul_of_nonneg_left (by linarith) (hf_nn v)
    calc ∑ v : V, (f v) ^ 2
        = ∑ v : V, f v * ((∑ u ∈ D.closedIn {v}, f u) - ∑ u ∈ D.outN {v} \ D.closedIn {v}, f u) := hid.symm
      _ ≤ ∑ v : V, f v * (2 * (∑ u ∈ D.closedIn {q}, f u) - 1) :=
          Finset.sum_le_sum fun v _ => hstep v
      _ = (∑ v : V, f v) * (2 * (∑ u ∈ D.closedIn {q}, f u) - 1) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (∑ u ∈ D.closedIn {q}, f u) - 1 := by rw [hf_sum, one_mul]
  have hsq_pos : 0 < ∑ v : V, (f v) ^ 2 := by
    have hex_pos : ∃ v : V, 0 < f v := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ v : V, f v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hnone v) (hf_nn v)
      linarith
    rcases hex_pos with ⟨v₀, hv₀⟩
    exact Finset.sum_pos' (fun v _ => sq_nonneg (f v)) ⟨v₀, Finset.mem_univ v₀, by positivity⟩
  exact ⟨q, hking, by linarith, by linarith⟩

/-! ### Target Lemma, Bipartite Kernel-Perfection, & Chromatic / KP-Cover Closures -/

/-- **Target Lemma:**
For any kernel-perfect subset `T`, there exists a quasi-kernel `Q` covering `T` directly
(`T ⊆ B(Q)`) and avoiding `I(T) \ T`. -/
theorem target_lemma {T : Finset V} (hKP : D.IsKP T) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ T ⊆ D.closedIn Q ∧ Disjoint Q (D.inN T \ T) := by
  let W : Finset V := Finset.univ \ D.closedIn T
  obtain ⟨R, hRW, hRI, hRC⟩ := D.chvatal_lovasz_exists_qk_on W
  let T' : Finset V := T \ D.inN R
  obtain ⟨K, hKT', hKI, hKC⟩ := hKP T' Finset.sdiff_subset
  let Q : Finset V := K ∪ R
  have hKT : K ⊆ T := hKT'.trans Finset.sdiff_subset
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxK | hxR
    · rcases Finset.mem_union.1 hy with hyK | hyR
      · exact hKI x hxK y hyK hadj
      · exact (Finset.mem_sdiff.1 (hKT' hxK)).2 ((D.mem_inN).2 ⟨y, hyR, hadj⟩)
    · rcases Finset.mem_union.1 hy with hyK | hyR
      · exact (Finset.mem_sdiff.1 (hRW hxR)).2
          ((D.mem_closedIn).2 (Or.inr ⟨y, hKT hyK, hadj⟩))
      · exact hRI x hxR y hyR hadj
  have hT_sub : T ⊆ D.closedIn Q := by
    intro t ht
    by_cases htr : t ∈ D.inN R
    · exact D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_right htr)
    · exact D.closedIn_mono Finset.subset_union_left (hKC (Finset.mem_sdiff.2 ⟨ht, htr⟩))
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hv : v ∈ D.closedIn T
    · rcases (D.mem_closedIn).1 hv with hvT | ⟨t, htT, hvt⟩
      · exact D.subset_closedIn _ (hT_sub hvT)
      · exact (D.mem_closedIn).2 (Or.inr ⟨t, hT_sub htT, hvt⟩)
    · have hvW : v ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hvR := hRC hvW
      rw [mem_closedInOn] at hvR
      rcases hvR.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _ (D.closedIn_mono Finset.subset_union_right
          ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 hy.1), hvy⟩)
  have hdisj : Disjoint Q (D.inN T \ T) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_sdiff.1 hx2 with ⟨hxin, hxnotT⟩
    rcases Finset.mem_union.1 hx with hxK | hxR
    · exact hxnotT (hKT hxK)
    · exact (Finset.mem_sdiff.1 (hRW hxR)).2 (D.inN_subset_closedIn T hxin)
  exact ⟨Q, hQ_qk, hT_sub, hdisj⟩

/-- **Bipartite Kernel-Perfection (Richardson's Theorem for Bipartite Digraphs, Digons Allowed):**
The union of any two independent sets in a finite loopless digraph (even with digons) is
kernel-perfect. -/
theorem isKP_of_bipartite {A B : Finset V} (hA : D.IsIndep A) (hB : D.IsIndep B) :
    D.IsKP (A ∪ B) := by
  intro T' hT'
  induction hcard : T'.card using Nat.strong_induction_on generalizing T' with
  | _ n ih =>
    by_cases hsink : ∃ s ∈ T', ∀ u ∈ T', ¬ D.adj s u
    · obtain ⟨s, hs, hs_sink⟩ := hsink
      let T'' : Finset V := T' \ D.closedIn {s}
      have hsub : T'' ⊆ T' := Finset.sdiff_subset
      have hs_not : s ∉ T'' := by simp [T'', mem_closedIn]
      have hlt : T''.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hsub, fun heq => hs_not (heq ▸ hs)⟩)
      obtain ⟨K', hK'T'', hK'I, hK'C⟩ := ih T''.card hlt T'' (hsub.trans hT') rfl
      refine ⟨insert s K', Finset.insert_subset_iff.2 ⟨hs, hK'T''.trans hsub⟩, ?_, ?_⟩
      · intro x hx y hy hadj
        rcases Finset.mem_insert.1 hx with hxs | hx'
        · rcases Finset.mem_insert.1 hy with hys | hy'
          · rw [hxs, hys] at hadj
            exact D.loopless s hadj
          · rw [hxs] at hadj
            exact hs_sink y (hsub (hK'T'' hy')) hadj
        · rcases Finset.mem_insert.1 hy with hys | hy'
          · rw [hys] at hadj
            exact (Finset.mem_sdiff.1 (hK'T'' hx')).2
              ((D.mem_closedIn).2 (Or.inr ⟨s, Finset.mem_singleton_self s, hadj⟩))
          · exact hK'I x hx' y hy' hadj
      · intro u hu
        by_cases hu'' : u ∈ T''
        · exact D.closedIn_mono (Finset.subset_insert s K') (hK'C hu'')
        · have hucl : u ∈ D.closedIn {s} := by
            by_contra hnc; exact hu'' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
          exact D.closedIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self s K')) hucl
    · push Not at hsink
      refine ⟨A ∩ T', Finset.inter_subset_right, D.isIndep_subset hA Finset.inter_subset_left, ?_⟩
      intro u hu
      by_cases huA : u ∈ A
      · exact D.subset_closedIn _ (Finset.mem_inter.2 ⟨huA, hu⟩)
      · have huB : u ∈ B := by
          rcases Finset.mem_union.1 (hT' hu) with h | h
          · exact (huA h).elim
          · exact h
        obtain ⟨w, hwT', huw⟩ := hsink u hu
        have hwA : w ∈ A := by
          rcases Finset.mem_union.1 (hT' hwT') with h | h
          · exact h
          · exact (hB u huB w h huw).elim
        exact (D.mem_closedIn).2 (Or.inr ⟨w, Finset.mem_inter.2 ⟨hwA, hwT'⟩, huw⟩)

end Closures

/-! ## Section 4: Complementary-Kernel Lift, Hereditary Bridge, Round Digraphs, & Renormalization -/

section LiftAndBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- **Complementary-Kernel Lift:**
Given any independent set `Q`, let `W = V \ B(Q)` and let `Q'` be a quasi-kernel of `D[W]`.
Then `Q̃ = Q' ∪ (Q \ I(Q'))` is a quasi-kernel of `D` whose closed in-neighborhood contains the
disjoint union `Q ⊔ B_{D[W]}(Q')`, and whose half-credit dominates `h_{D[W]}(Q') + ½ f(Q)`. -/
theorem complementary_kernel_lift {Q Q' : Finset V} (hQ : D.IsIndep Q)
    (hQ' : D.IsQuasiKernelOn (Finset.univ \ D.closedIn Q) Q') :
    let W := Finset.univ \ D.closedIn Q
    let Qtilde := Q' ∪ (Q \ D.inN Q')
    D.IsQuasiKernel Qtilde ∧
    Disjoint Q (D.closedInOn W Q') ∧
    Q ∪ D.closedInOn W Q' ⊆ D.closedIn Qtilde ∧
    (∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      (∑ v ∈ D.inN Q' ∩ W, f v) + (1 / 2 : ℝ) * (∑ v ∈ Q', f v) +
        (1 / 2 : ℝ) * (∑ v ∈ Q, f v) ≤ D.halfWeight f Qtilde) := by
  intro W Qtilde
  rcases hQ' with ⟨hQ'W, hQ'I, hQ'C⟩
  have hQtilde_ind : D.IsIndep Qtilde := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · exact hQ'I x hx1 y hy1 hadj
      · exact (Finset.mem_sdiff.1 (hQ'W hx1)).2
          ((D.mem_closedIn).2 (Or.inr ⟨y, (Finset.mem_sdiff.1 hy2).1, hadj⟩))
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · exact (Finset.mem_sdiff.1 hx2).2 ((D.mem_inN).2 ⟨y, hy1, hadj⟩)
      · exact hQ x (Finset.mem_sdiff.1 hx2).1 y (Finset.mem_sdiff.1 hy2).1 hadj
  have hQ_sub : Q ⊆ D.closedIn Qtilde := by
    intro q hq
    by_cases hqin : q ∈ D.inN Q'
    · exact D.inN_subset_closedIn Qtilde (D.inN_mono Finset.subset_union_left hqin)
    · exact D.subset_closedIn Qtilde
        (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hq, hqin⟩))
  have hQtilde_qk : D.IsQuasiKernel Qtilde := by
    refine ⟨hQtilde_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hv : v ∈ D.closedIn Q
    · rcases (D.mem_closedIn).1 hv with hvQ | ⟨q, hqQ, hvq⟩
      · exact D.subset_closedIn _ (hQ_sub hvQ)
      · exact (D.mem_closedIn).2 (Or.inr ⟨q, hQ_sub hqQ, hvq⟩)
    · have hvW : v ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hvR := hQ'C hvW
      rw [mem_closedInOn] at hvR
      rcases hvR.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 hy.1), hvy⟩)
  have hdisj_QW : Disjoint Q W := by
    rw [Finset.disjoint_left]
    intro q hq hqW
    exact (Finset.mem_sdiff.1 hqW).2 (D.subset_closedIn Q hq)
  have hdisj_Q_cl : Disjoint Q (D.closedInOn W Q') :=
    hdisj_QW.mono_right Finset.inter_subset_right
  have hsub_cl : Q ∪ D.closedInOn W Q' ⊆ D.closedIn Qtilde := by
    refine Finset.union_subset hQ_sub ?_
    exact Finset.inter_subset_left.trans (D.closedIn_mono Finset.subset_union_left)
  refine ⟨hQtilde_qk, hdisj_Q_cl, hsub_cl, fun f hf => ?_⟩
  have hdisj_in : Disjoint (D.inN Q' ∩ W) (Q ∩ D.inN Q') :=
    (hdisj_QW.symm).mono Finset.inter_subset_right Finset.inter_subset_left
  have hsub_in : (D.inN Q' ∩ W) ∪ (Q ∩ D.inN Q') ⊆ D.inN Qtilde := by
    refine Finset.union_subset ?_ ?_
    · exact Finset.inter_subset_left.trans (D.inN_mono Finset.subset_union_left)
    · exact Finset.inter_subset_right.trans (D.inN_mono Finset.subset_union_left)
  have hsum_in : (∑ v ∈ D.inN Q' ∩ W, f v) + (∑ v ∈ Q ∩ D.inN Q', f v) ≤
      ∑ v ∈ D.inN Qtilde, f v := by
    rw [← Finset.sum_union hdisj_in]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun v _ _ => hf v
  have hdisj_Qt : Disjoint Q' (Q \ D.inN Q') :=
    (hdisj_QW.symm).mono hQ'W Finset.sdiff_subset
  have hsum_Qt : ∑ v ∈ Qtilde, f v = (∑ v ∈ Q', f v) + ∑ v ∈ Q \ D.inN Q', f v :=
    Finset.sum_union hdisj_Qt
  have hdisj_Q : Disjoint (Q ∩ D.inN Q') (Q \ D.inN Q') :=
    Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
  have hunion_Q : (Q ∩ D.inN Q') ∪ (Q \ D.inN Q') = Q := by
    ext v; by_cases h : v ∈ D.inN Q' <;> simp [h]
  have hsum_Q : ∑ v ∈ Q, f v = (∑ v ∈ Q ∩ D.inN Q', f v) + ∑ v ∈ Q \ D.inN Q', f v := by
    rw [← Finset.sum_union hdisj_Q, hunion_Q]
  have hnonneg_Q_in : 0 ≤ ∑ v ∈ Q ∩ D.inN Q', f v := Finset.sum_nonneg fun v _ => hf v
  rw [halfWeight, hsum_Qt]
  linarith

/-- When `D[V \ B(Q)]` has a kernel `K`, the Complementary-Kernel Lift yields a second quasi-kernel
`Q̃` such that `B(Q) ∪ B(Q̃) = V` and `Q ⊆ B(Q) ∩ B(Q̃)`. -/
theorem complementary_kernel_lift_of_kernel {Q K : Finset V} (hQ : D.IsIndep Q)
    (hK : D.IsKernelOn (Finset.univ \ D.closedIn Q) K) :
    let Qtilde := K ∪ (Q \ D.inN K)
    D.IsQuasiKernel Qtilde ∧
    D.closedIn Q ∪ D.closedIn Qtilde = Finset.univ ∧
    Q ⊆ D.closedIn Q ∩ D.closedIn Qtilde := by
  intro Qtilde
  let W : Finset V := Finset.univ \ D.closedIn Q
  have hK_qk : D.IsQuasiKernelOn W K := by
    refine ⟨hK.1, hK.2.1, fun w hw => ?_⟩
    have hw1 : w ∈ D.closedInOn W K := Finset.mem_inter.2 ⟨hK.2.2 hw, hw⟩
    exact (D.mem_closedInOn).2 ⟨Or.inl hw1, hw⟩
  obtain ⟨hQt_qk, _, hsub, _⟩ := D.complementary_kernel_lift hQ hK_qk
  refine ⟨hQt_qk, ?_, ?_⟩
  · apply Finset.eq_univ_iff_forall.mpr
    intro v
    by_cases hv : v ∈ D.closedIn Q
    · exact Finset.mem_union_left _ hv
    · have hvW : v ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hv_cl : v ∈ D.closedInOn W K := Finset.mem_inter.2 ⟨hK.2.2 hvW, hvW⟩
      exact Finset.mem_union_right _ (hsub (Finset.mem_union_right _ hv_cl))
  · intro q hq
    exact Finset.mem_inter.2 ⟨D.subset_closedIn Q hq, hsub (Finset.mem_union_left _ hq)⟩

/-- Helper transferring `HasCovGe` on `D.induce W` to subset form on `W : Finset V`. -/
lemma hasCovGe_induce_iff {W : Finset V} {θ : ℝ} :
    (D.induce W).HasCovGe θ ↔
      ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
        ∃ Q : Finset V, D.IsQuasiKernelOn W Q ∧
          θ * (∑ v ∈ W, f v) ≤ ∑ v ∈ D.closedInOn W Q, f v := by
  let emb : {v : V // v ∈ W} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun x => f x.1) (fun x => hf x.1)
    let Q' : Finset V := Q.map emb
    refine ⟨Q', (D.isQuasiKernel_induce_iff).1 hQ, ?_⟩
    have hsumW : ∑ x : {v : V // v ∈ W}, f x.1 = ∑ v ∈ W, f v := by
      simpa using Finset.sum_attach W f
    have hsumQ : ∑ x ∈ (D.induce W).closedIn Q, f x.1 = ∑ v ∈ D.closedInOn W Q', f v := by
      have hmap : ((D.induce W).closedIn Q).map emb = D.closedInOn W Q' := by
        ext v
        simp only [Finset.mem_map, mem_closedIn, mem_closedInOn, Q', emb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨u, hu⟩, h1 | ⟨y, hy, hadj⟩, rfl⟩
          · exact ⟨Or.inl ⟨⟨u, hu⟩, h1, rfl⟩, hu⟩
          · exact ⟨Or.inr ⟨y.1, ⟨y, hy, rfl⟩, hadj⟩, hu⟩
        · rintro ⟨⟨a, ha, rfl⟩ | ⟨y, ⟨a, ha, rfl⟩, hadj⟩, hvW⟩
          · exact ⟨a, Or.inl ha, rfl⟩
          · exact ⟨⟨v, hvW⟩, Or.inr ⟨a, ha, hadj⟩, rfl⟩
      rw [← hmap, Finset.sum_map]
      rfl
    rw [← hsumW, ← hsumQ]
    exact hcov
  · intro h f hf
    let g : V → ℝ := fun v => if hv : v ∈ W then f ⟨v, hv⟩ else 0
    have hg : ∀ v : V, 0 ≤ g v := fun v => by
      dsimp only [g]
      split_ifs with hv
      · exact hf ⟨v, hv⟩
      · exact le_rfl
    obtain ⟨Q', hQ', hcov⟩ := h g hg
    let Q : Finset {v : V // v ∈ W} := W.attach.filter fun x => x.1 ∈ Q'
    have hQmap : Q.map emb = Q' := by
      ext v
      simp only [Finset.mem_map, Q, emb, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hv; exact ⟨⟨v, hQ'.1 hv⟩, hv, rfl⟩
    have hQ : (D.induce W).IsQuasiKernel Q := (D.isQuasiKernel_induce_iff).2 (hQmap ▸ hQ')
    refine ⟨Q, hQ, ?_⟩
    have hsumW : ∑ v ∈ W, g v = ∑ x : {v : V // v ∈ W}, f x := by
      rw [← Finset.sum_attach W g]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g, x.2]
    have hsumQ : ∑ v ∈ D.closedInOn W Q', g v = ∑ x ∈ (D.induce W).closedIn Q, f x := by
      have hmap : ((D.induce W).closedIn Q).map emb = D.closedInOn W Q' := by
        ext v
        simp only [Finset.mem_map, mem_closedIn, mem_closedInOn, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨u, hu⟩, h1 | ⟨y, hy, hadj⟩, rfl⟩
          · exact ⟨Or.inl (hQmap ▸ Finset.mem_map.2 ⟨⟨u, hu⟩, h1, rfl⟩), hu⟩
          · exact ⟨Or.inr ⟨y.1, hQmap ▸ Finset.mem_map.2 ⟨y, hy, rfl⟩, hadj⟩, hu⟩
        · rintro ⟨hq | ⟨y, hy, hadj⟩, hvW⟩
          · refine ⟨⟨v, hvW⟩, Or.inl ?_, rfl⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hq⟩
          · refine ⟨⟨v, hvW⟩, Or.inr ⟨⟨y, hQ'.1 hy⟩, ?_, hadj⟩, rfl⟩
            exact Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hy⟩
      rw [← hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g, emb, x.2]
    rw [← hsumW, ← hsumQ]
    exact hcov

/-- Helper transferring `HasHalfCovGe` on `D.induce W` to subset form on `W : Finset V`. -/
lemma hasHalfCovGe_induce_iff {W : Finset V} {θ : ℝ} :
    (D.induce W).HasHalfCovGe θ ↔
      ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
        ∃ Q : Finset V, D.IsQuasiKernelOn W Q ∧
          θ * (∑ v ∈ W, f v) ≤ (∑ v ∈ D.inN Q ∩ W, f v) + (1 / 2 : ℝ) * (∑ v ∈ Q, f v) := by
  let emb : {v : V // v ∈ W} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun x => f x.1) (fun x => hf x.1)
    let Q' : Finset V := Q.map emb
    refine ⟨Q', (D.isQuasiKernel_induce_iff).1 hQ, ?_⟩
    have hsumW : ∑ x : {v : V // v ∈ W}, f x.1 = ∑ v ∈ W, f v := by
      simpa using Finset.sum_attach W f
    have hsumIn : ∑ x ∈ (D.induce W).inN Q, f x.1 = ∑ v ∈ D.inN Q' ∩ W, f v := by
      have hmap : ((D.induce W).inN Q).map emb = D.inN Q' ∩ W := by
        ext v
        simp only [Finset.mem_map, mem_inN, Finset.mem_inter, Q', emb,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨u, hu⟩, ⟨y, hy, hadj⟩, rfl⟩
          exact ⟨⟨y.1, ⟨y, hy, rfl⟩, hadj⟩, hu⟩
        · rintro ⟨⟨y, ⟨a, ha, rfl⟩, hadj⟩, hvW⟩
          exact ⟨⟨v, hvW⟩, ⟨a, ha, hadj⟩, rfl⟩
      rw [← hmap, Finset.sum_map]
      rfl
    have hsumQ : ∑ x ∈ Q, f x.1 = ∑ v ∈ Q', f v := by
      rw [Finset.sum_map]
      rfl
    rw [halfWeight] at hcov
    rw [← hsumW, ← hsumIn, ← hsumQ]
    exact hcov
  · intro h f hf
    let g : V → ℝ := fun v => if hv : v ∈ W then f ⟨v, hv⟩ else 0
    have hg : ∀ v : V, 0 ≤ g v := fun v => by
      dsimp only [g]
      split_ifs with hv
      · exact hf ⟨v, hv⟩
      · exact le_rfl
    obtain ⟨Q', hQ', hcov⟩ := h g hg
    let Q : Finset {v : V // v ∈ W} := W.attach.filter fun x => x.1 ∈ Q'
    have hQmap : Q.map emb = Q' := by
      ext v
      simp only [Finset.mem_map, Q, emb, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hv; exact ⟨⟨v, hQ'.1 hv⟩, hv, rfl⟩
    have hQ : (D.induce W).IsQuasiKernel Q := (D.isQuasiKernel_induce_iff).2 (hQmap ▸ hQ')
    refine ⟨Q, hQ, ?_⟩
    have hsumW : ∑ v ∈ W, g v = ∑ x : {v : V // v ∈ W}, f x := by
      rw [← Finset.sum_attach W g]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g, x.2]
    have hsumIn : ∑ v ∈ D.inN Q' ∩ W, g v = ∑ x ∈ (D.induce W).inN Q, f x := by
      have hmap : ((D.induce W).inN Q).map emb = D.inN Q' ∩ W := by
        ext v
        simp only [Finset.mem_map, mem_inN, Finset.mem_inter, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨u, hu⟩, ⟨y, hy, hadj⟩, rfl⟩
          exact ⟨⟨y.1, hQmap ▸ Finset.mem_map.2 ⟨y, hy, rfl⟩, hadj⟩, hu⟩
        · rintro ⟨⟨y, hy, hadj⟩, hvW⟩
          exact ⟨⟨v, hvW⟩, ⟨⟨y, hQ'.1 hy⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hy⟩, hadj⟩,
            rfl⟩
      rw [← hmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g, emb, x.2]
    have hsumQ : ∑ v ∈ Q', g v = ∑ x ∈ Q, f x := by
      rw [← hQmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [g, emb, x.2]
    rw [halfWeight, ← hsumW, ← hsumIn, ← hsumQ]
    exact hcov

lemma le_one_of_hasCovGe [Nonempty V] {θ : ℝ} (h : D.HasCovGe θ) : θ ≤ 1 := by
  obtain ⟨Q, _, hcov⟩ := h (fun _ => 1) (fun _ => zero_le_one)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hle : ∑ _v ∈ D.closedIn Q, (1 : ℝ) ≤ ∑ _v : V, (1 : ℝ) :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one
  have hsum1 : ∑ _v : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
  rw [hsum1] at hcov hle
  nlinarith

/-- **Universal Hereditary Renormalization Bridge:**
If `0 ≤ η` and every nonempty induced subdigraph `D[W]` satisfies `HasCovGe (D[W]) η`, then
`D` satisfies `HasHalfCovGe D (η / (1 + η))`. -/
theorem hereditary_renormalization_bridge {η : ℝ} (hη : 0 ≤ η)
    (hher : ∀ W : Finset V, W.Nonempty → (D.induce W).HasCovGe η) :
    D.HasHalfCovGe (η / (1 + η)) := by
  have hmain : ∀ U : Finset V, (D.induce U).HasHalfCovGe (η / (1 + η)) := by
    intro U
    induction hcard : U.card using Nat.strong_induction_on generalizing U with
    | _ n ih =>
      rw [D.hasHalfCovGe_induce_iff]
      intro f hf
      by_cases hU : U = ∅
      · subst hU
        exact ⟨∅, ⟨Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩, by simp⟩
      · have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.2 hU
        have hUcov := (D.hasCovGe_induce_iff).1 (hher U hUne)
        obtain ⟨Q₁, hQ₁, hcov₁⟩ := hUcov f hf
        have hη_le1 : η ≤ 1 := by
          have : Nonempty {v : V // v ∈ U} := ⟨⟨hUne.choose, hUne.choose_spec⟩⟩
          exact (D.induce U).le_one_of_hasCovGe (hher U hUne)
        have h1η_pos : (0 : ℝ) < 1 + η := by linarith
        set γ : ℝ := η / (1 + η)
        have hγ_le_half : γ ≤ 1 / 2 := by
          dsimp only [γ]
          rw [div_le_div_iff₀ h1η_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        let S : ℝ := ∑ u ∈ U, f u
        let W : Finset V := U \ D.closedInOn U Q₁
        let x : ℝ := ∑ u ∈ W, f u
        let y : ℝ := ∑ u ∈ Q₁, f u
        have hQ₁_sub : Q₁ ⊆ U := hQ₁.1
        have hQ₁_ind : D.IsIndep Q₁ := hQ₁.2.1
        have hcl_eq : D.closedInOn U Q₁ = Q₁ ∪ (D.inN Q₁ ∩ U) := by
          ext u
          simp only [closedInOn, closedIn, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hu1 | hu2, huU⟩
            · exact Or.inl hu1
            · exact Or.inr ⟨hu2, huU⟩
          · rintro (hu1 | ⟨hu2, huU⟩)
            · exact ⟨Or.inl hu1, hQ₁_sub hu1⟩
            · exact ⟨Or.inr hu2, huU⟩
        have hdisj_Q₁_in : Disjoint Q₁ (D.inN Q₁ ∩ U) :=
          (D.disjoint_inN_of_isIndep hQ₁_ind).mono_right Finset.inter_subset_left
        have hsum_cl : ∑ u ∈ D.closedInOn U Q₁, f u = y + ∑ u ∈ D.inN Q₁ ∩ U, f u := by
          rw [hcl_eq, Finset.sum_union hdisj_Q₁_in]
        have hsum_U : S = x + ∑ u ∈ D.closedInOn U Q₁, f u := by
          dsimp only [S, x, W]
          have hsub_clU : D.closedInOn U Q₁ ⊆ U := Finset.inter_subset_right
          rw [add_comm, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hsub_clU]
        have hQ₁_half : (∑ u ∈ D.inN Q₁ ∩ U, f u) + (1 / 2 : ℝ) * y = S - x - (1 / 2 : ℝ) * y := by
          linarith
        have hx_le : x ≤ (1 - η) * S := by linarith
        by_cases hW : W = ∅
        · refine ⟨Q₁, hQ₁, ?_⟩
          have hx0 : x = 0 := by simp [x, hW]
          have hy_le : y ≤ S := Finset.sum_le_sum_of_subset_of_nonneg hQ₁_sub fun u _ _ => hf u
          have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun u _ => hf u
          have hhalf_ge : γ * S ≤ (1 / 2 : ℝ) * S :=
            mul_le_mul_of_nonneg_right hγ_le_half hS_nonneg
          linarith
        · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
          have hQ₁_ne : Q₁.Nonempty := by
            by_contra hq0
            rw [Finset.not_nonempty_iff_eq_empty] at hq0
            obtain ⟨u₀, hu₀⟩ := hUne
            have := hQ₁.2.2 hu₀
            simp [hq0, closedInOn, closedIn, inN] at this
          obtain ⟨q₀, hq₀⟩ := hQ₁_ne
          have hW_lt : W.card < n := by
            rw [← hcard]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
            have hq_in : q₀ ∈ D.closedInOn U Q₁ :=
              Finset.mem_inter.2 ⟨D.subset_closedIn Q₁ hq₀, hQ₁_sub hq₀⟩
            exact (Finset.mem_sdiff.1 (heq ▸ hQ₁_sub hq₀)).2 hq_in
          have hW_half := (D.hasHalfCovGe_induce_iff).1 (ih W.card hW_lt W rfl)
          obtain ⟨Q', hQ', hcov'⟩ := hW_half f hf
          let emb : {v : V // v ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          let Q₁_sub : Finset {v : V // v ∈ U} := U.attach.filter fun u => u.1 ∈ Q₁
          let Q'_sub : Finset {v : V // v ∈ U} := U.attach.filter fun u => u.1 ∈ Q'
          have hQ₁_map : Q₁_sub.map emb = Q₁ := by
            ext v
            simp only [Finset.mem_map, Q₁_sub, emb, Finset.mem_filter, Finset.mem_attach,
              true_and, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hv => ⟨⟨v, hQ₁_sub hv⟩, hv, rfl⟩⟩
          have hQ'_map : Q'_sub.map emb = Q' := by
            ext v
            simp only [Finset.mem_map, Q'_sub, emb, Finset.mem_filter, Finset.mem_attach,
              true_and, Function.Embedding.coeFn_mk]
            exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha,
              fun hv => ⟨⟨v, Finset.sdiff_subset (hQ'.1 hv)⟩, hv, rfl⟩⟩
          let Qtilde : Finset V := Q' ∪ (Q₁ \ D.inN Q')
          have hQtilde_sub : Qtilde ⊆ U :=
            Finset.union_subset (hQ'.1.trans Finset.sdiff_subset)
              (Finset.sdiff_subset.trans hQ₁_sub)
          have hQtilde_ind : D.IsIndep Qtilde := by
            intro a ha b hb hadj
            rcases Finset.mem_union.1 ha with ha1 | ha2
            · rcases Finset.mem_union.1 hb with hb1 | hb2
              · exact hQ'.2.1 a ha1 b hb1 hadj
              · exact (Finset.mem_sdiff.1 (hQ'.1 ha1)).2
                  (Finset.mem_inter.2
                    ⟨(D.mem_closedIn).2 (Or.inr ⟨b, (Finset.mem_sdiff.1 hb2).1, hadj⟩),
                      Finset.sdiff_subset (hQ'.1 ha1)⟩)
            · rcases Finset.mem_union.1 hb with hb1 | hb2
              · exact (Finset.mem_sdiff.1 ha2).2 ((D.mem_inN).2 ⟨b, hb1, hadj⟩)
              · exact hQ₁_ind a (Finset.mem_sdiff.1 ha2).1 b (Finset.mem_sdiff.1 hb2).1 hadj
          have hQ₁_in_clQt : Q₁ ⊆ D.closedInOn U Qtilde := by
            intro q hq
            refine Finset.mem_inter.2 ⟨?_, hQ₁_sub hq⟩
            by_cases hqin : q ∈ D.inN Q'
            · exact D.inN_subset_closedIn Qtilde (D.inN_mono Finset.subset_union_left hqin)
            · exact D.subset_closedIn Qtilde
                (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hq, hqin⟩))
          have hQtilde_qk : D.IsQuasiKernelOn U Qtilde := by
            refine ⟨hQtilde_sub, hQtilde_ind, fun u hu => ?_⟩
            by_cases hucl : u ∈ D.closedInOn U Q₁
            · rcases (D.mem_closedInOn).1 hucl with ⟨hu1 | ⟨q, hq, huq⟩, _⟩
              · exact (D.mem_closedInOn).2 ⟨Or.inl (hQ₁_in_clQt hu1), hu⟩
              · exact (D.mem_closedInOn).2 ⟨Or.inr ⟨q, hQ₁_in_clQt hq, huq⟩, hu⟩
            · have huW : u ∈ W := Finset.mem_sdiff.2 ⟨hu, hucl⟩
              have huR := hQ'.2.2 huW
              rw [mem_closedInOn] at huR ⊢
              refine ⟨?_, hu⟩
              rcases huR.1 with h1 | ⟨z, hz, huz⟩
              · left
                rw [mem_closedInOn] at h1 ⊢
                refine ⟨?_, hu⟩
                exact (D.mem_closedIn).1
                  (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 h1.1))
              · right
                rw [mem_closedInOn] at hz
                refine ⟨z, (D.mem_closedInOn).2 ⟨?_, Finset.sdiff_subset hz.2⟩, huz⟩
                exact (D.mem_closedIn).1
                  (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 hz.1))
          have hdisj_Q₁W : Disjoint Q₁ W := by
            rw [Finset.disjoint_left]
            intro q hq hqW
            exact (Finset.mem_sdiff.1 hqW).2
              (Finset.mem_inter.2 ⟨D.subset_closedIn Q₁ hq, hQ₁_sub hq⟩)
          have hdisj_in : Disjoint (D.inN Q' ∩ W) (Q₁ ∩ D.inN Q') :=
            hdisj_Q₁W.symm.mono Finset.inter_subset_right Finset.inter_subset_left
          have hsub_in : (D.inN Q' ∩ W) ∪ (Q₁ ∩ D.inN Q') ⊆ D.inN Qtilde ∩ U := by
            refine Finset.union_subset ?_ ?_
            · exact Finset.inter_subset_inter
                (D.inN_mono Finset.subset_union_left) Finset.sdiff_subset
            · intro q hq
              exact Finset.mem_inter.2
                ⟨D.inN_mono Finset.subset_union_left (Finset.mem_inter.1 hq).2,
                  hQ₁_sub (Finset.mem_inter.1 hq).1⟩
          have hsum_in_Qt : (∑ u ∈ D.inN Q' ∩ W, f u) + (∑ u ∈ Q₁ ∩ D.inN Q', f u) ≤
              ∑ u ∈ D.inN Qtilde ∩ U, f u := by
            rw [← Finset.sum_union hdisj_in]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun u _ _ => hf u
          have hdisj_Qt : Disjoint Q' (Q₁ \ D.inN Q') :=
            hdisj_Q₁W.symm.mono hQ'.1 Finset.sdiff_subset
          have hsum_Qt : ∑ u ∈ Qtilde, f u = (∑ u ∈ Q', f u) + ∑ u ∈ Q₁ \ D.inN Q', f u :=
            Finset.sum_union hdisj_Qt
          have hdisj_Q₁_split : Disjoint (Q₁ ∩ D.inN Q') (Q₁ \ D.inN Q') :=
            Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
          have hunion_Q₁_split : (Q₁ ∩ D.inN Q') ∪ (Q₁ \ D.inN Q') = Q₁ := by
            ext u; by_cases h : u ∈ D.inN Q' <;> simp [h]
          have hsum_Q₁_split : y = (∑ u ∈ Q₁ ∩ D.inN Q', f u) + ∑ u ∈ Q₁ \ D.inN Q', f u := by
            dsimp only [y]
            rw [← Finset.sum_union hdisj_Q₁_split, hunion_Q₁_split]
          have hnonneg_Q₁in : 0 ≤ ∑ u ∈ Q₁ ∩ D.inN Q', f u :=
            Finset.sum_nonneg fun u _ => hf u
          have hQt_half : γ * x + (1 / 2 : ℝ) * y ≤
              (∑ u ∈ D.inN Qtilde ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Qtilde, f u) := by
            rw [hsum_Qt]
            linarith
          have havg : 2 * (γ * S) ≤
              ((∑ u ∈ D.inN Q₁ ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Q₁, f u)) +
              ((∑ u ∈ D.inN Qtilde ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Qtilde, f u)) := by
            have h1γ_nonneg : 0 ≤ 1 - γ := by
              dsimp only [γ]
              have : η / (1 + η) ≤ 1 := by
                rw [div_le_one h1η_pos]; linarith
              linarith
            have hbound_x : (1 - γ) * x ≤ (1 - γ) * ((1 - η) * S) :=
              mul_le_mul_of_nonneg_left hx_le h1γ_nonneg
            have halg : S - (1 - γ) * ((1 - η) * S) = 2 * (γ * S) := by
              dsimp only [γ]
              field_simp
              ring
            have hsum_two : S - (1 - γ) * x ≤
                ((∑ u ∈ D.inN Q₁ ∩ U, f u) + (1 / 2 : ℝ) * y) +
                ((∑ u ∈ D.inN Qtilde ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Qtilde, f u)) := by
              linarith
            linarith
          by_cases h1 : γ * S ≤ (∑ u ∈ D.inN Q₁ ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Q₁, f u)
          · exact ⟨Q₁, hQ₁, h1⟩
          · exact ⟨Qtilde, hQtilde_qk, by linarith⟩
  have hfull := (D.hasHalfCovGe_induce_iff).1 (hmain Finset.univ)
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := hfull f hf
  refine ⟨Q, (D.isQuasiKernel_iff_on_univ).2 hQ, ?_⟩
  simpa [halfWeight] using hcov

/-- **Exact Integral Hereditary-KP Chromatic Bound for `HasHalfCovGe`:**
If `V` is covered by `m ≥ 1` kernel-perfect sets, then
`HasHalfCovGe D ((1 - (1 / 2) ^ m) / m)` (giving `1 / 2` for `m = 1`, `3 / 8` for `m = 2`, etc.). -/
theorem hereditary_kp_hasHalfCovGe {m : ℕ} (hm : 1 ≤ m) (T : Fin m → Finset V)
    (hcover : ∀ v : V, ∃ i : Fin m, v ∈ T i) (hKP : ∀ i : Fin m, D.IsKP (T i)) :
    D.HasHalfCovGe ((1 - (1 / 2 : ℝ) ^ m) / (m : ℝ)) := by
  have hmain : ∀ (k : ℕ), 1 ≤ k → ∀ (U : Finset V) (S : Fin k → Finset V),
      (∀ u ∈ U, ∃ i : Fin k, u ∈ S i) → (∀ i : Fin k, D.IsKP (S i)) →
      (D.induce U).HasHalfCovGe ((1 - (1 / 2 : ℝ) ^ k) / (k : ℝ)) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k' ih =>
      intro _ U S hcovU hKPU
      rw [D.hasHalfCovGe_induce_iff]
      intro f hf
      by_cases hk' : k' = 0
      · subst hk'
        have hU_sub : U ⊆ S ⟨0, by omega⟩ := fun u hu => by
          obtain ⟨i, hi⟩ := hcovU u hu
          have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
          exact hi0 ▸ hi
        obtain ⟨K, hKU, hKI, hKC⟩ := hKPU ⟨0, by omega⟩ U hU_sub
        have hK_qk : D.IsQuasiKernelOn U K :=
          ⟨hKU, hKI, fun u hu => (D.mem_closedInOn).2
            ⟨Or.inl (Finset.mem_inter.2 ⟨hKC hu, hu⟩), hu⟩⟩
        refine ⟨K, hK_qk, ?_⟩
        have hpart : U = K ∪ (D.inN K ∩ U) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_inter, mem_inN]
          constructor
          · intro hu
            rcases (D.mem_closedIn).1 (hKC hu) with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h, hu⟩
          · rintro (hu | ⟨_, hu⟩)
            · exact hKU hu
            · exact hu
        have hdisj : Disjoint K (D.inN K ∩ U) :=
          (D.disjoint_inN_of_isIndep hKI).mono_right Finset.inter_subset_left
        have hsumU : ∑ u ∈ U, f u = (∑ u ∈ K, f u) + ∑ u ∈ D.inN K ∩ U, f u := by
          nth_rw 1 [hpart]
          exact Finset.sum_union hdisj
        have hnonneg : 0 ≤ ∑ u ∈ D.inN K ∩ U, f u := Finset.sum_nonneg fun u _ => hf u
        norm_num
        linarith
      · have hk'_pos : 1 ≤ k' := by omega
        have : Nonempty (Fin (k' + 1)) := ⟨⟨0, by omega⟩⟩
        have hsum_ge : ∑ u ∈ U, f u ≤ ∑ i : Fin (k' + 1), ∑ u ∈ U ∩ S i, f u := by
          have h1 : ∀ i : Fin (k' + 1),
              ∑ u ∈ U ∩ S i, f u = ∑ u ∈ U, if u ∈ S i then f u else 0 := fun i => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
          rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨i₀, hi₀⟩ := hcovU u hu
          have hle : (if u ∈ S i₀ then f u else 0) ≤
              ∑ i : Fin (k' + 1), if u ∈ S i then f u else 0 :=
            Finset.single_le_sum (f := fun i : Fin (k' + 1) => if u ∈ S i then f u else 0)
              (fun i _ => by split_ifs; exact hf u; exact le_rfl) (Finset.mem_univ i₀)
          simpa [hi₀] using hle
        obtain ⟨i₀, _, hmax⟩ := (Finset.univ : Finset (Fin (k' + 1))).exists_max_image
          (fun i => ∑ u ∈ U ∩ S i, f u) Finset.univ_nonempty
        have hS_heavy : (∑ u ∈ U, f u) ≤ ((k' + 1 : ℕ) : ℝ) * ∑ u ∈ U ∩ S i₀, f u := by
          calc ∑ u ∈ U, f u
              ≤ ∑ i : Fin (k' + 1), ∑ u ∈ U ∩ S i, f u := hsum_ge
            _ ≤ ∑ _i : Fin (k' + 1), ∑ u ∈ U ∩ S i₀, f u :=
                Finset.sum_le_sum fun i _ => hmax i (Finset.mem_univ i)
            _ = ((k' + 1 : ℕ) : ℝ) * ∑ u ∈ U ∩ S i₀, f u := by simp
        -- Target lemma inside `D[U]` for KP subset `U ∩ S i₀`
        let emb : {v : V // v ∈ U} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let Tsub : Finset {v : V // v ∈ U} := U.attach.filter fun u => u.1 ∈ S i₀
        have hTsub_KP : (D.induce U).IsKP Tsub := by
          intro A hA
          let Av : Finset V := A.map emb
          have hAv_sub : Av ⊆ S i₀ := by
            intro u hu
            rcases Finset.mem_map.1 hu with ⟨a, ha, rfl⟩
            exact (Finset.mem_filter.1 (hA ha)).2
          obtain ⟨K, hKAv, hKI, hKC⟩ := hKPU i₀ Av hAv_sub
          let Ksub : Finset {v : V // v ∈ U} := A.filter fun a => a.1 ∈ K
          refine ⟨Ksub, Finset.filter_subset _ A, ?_, ?_⟩
          · intro x hx y hy hadj
            exact hKI x.1 (Finset.mem_filter.1 hx).2 y.1 (Finset.mem_filter.1 hy).2 hadj
          · intro a ha
            have haAv : a.1 ∈ Av := Finset.mem_map.2 ⟨a, ha, rfl⟩
            rcases (D.mem_closedIn).1 (hKC haAv) with haK | ⟨y, hyK, hay⟩
            · exact (D.induce U).subset_closedIn Ksub (Finset.mem_filter.2 ⟨ha, haK⟩)
            · rcases Finset.mem_map.1 (hKAv hyK) with ⟨b, hbA, rfl⟩
              exact ((D.induce U).mem_closedIn).2
                (Or.inr ⟨b, Finset.mem_filter.2 ⟨hbA, hyK⟩, hay⟩)
        obtain ⟨Q₁sub, hQ₁sub_qk, hT_in_Q₁sub, _⟩ := (D.induce U).target_lemma hTsub_KP
        let Q₁ : Finset V := Q₁sub.map emb
        have hQ₁ : D.IsQuasiKernelOn U Q₁ := (D.isQuasiKernel_induce_iff).1 hQ₁sub_qk
        have hUS_in_cl : U ∩ S i₀ ⊆ D.closedInOn U Q₁ := by
          intro u hu
          rcases Finset.mem_inter.1 hu with ⟨huU, huS⟩
          have hmem : (⟨u, huU⟩ : {v : V // v ∈ U}) ∈ (D.induce U).closedIn Q₁sub :=
            hT_in_Q₁sub (Finset.mem_filter.2 ⟨Finset.mem_attach _ _, huS⟩)
          refine (D.mem_closedInOn).2 ⟨?_, huU⟩
          rcases ((D.induce U).mem_closedIn).1 hmem with hq | ⟨y, hy, hadj⟩
          · exact Or.inl (Finset.mem_map.2 ⟨⟨u, huU⟩, hq, rfl⟩)
          · exact Or.inr ⟨y.1, Finset.mem_map.2 ⟨y, hy, rfl⟩, hadj⟩
        let W : Finset V := U \ D.closedInOn U Q₁
        let S' : Fin k' → Finset V := fun j => S (i₀.succAbove j)
        have hcovW : ∀ w ∈ W, ∃ j : Fin k', w ∈ S' j := by
          intro w hw
          rcases Finset.mem_sdiff.1 hw with ⟨hwU, hw_not⟩
          obtain ⟨i, hi⟩ := hcovU w hwU
          have hine : i ≠ i₀ := fun heq =>
            hw_not (hUS_in_cl (Finset.mem_inter.2 ⟨hwU, heq ▸ hi⟩))
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hine
          exact ⟨j, hi⟩
        have hW_half := (D.hasHalfCovGe_induce_iff).1
          (ih hk'_pos W S' hcovW fun j => hKPU (i₀.succAbove j))
        obtain ⟨Q', hQ', hcov'⟩ := hW_half f hf
        let Qtilde : Finset V := Q' ∪ (Q₁ \ D.inN Q')
        have hQtilde_sub : Qtilde ⊆ U :=
          Finset.union_subset (hQ'.1.trans Finset.sdiff_subset)
            (Finset.sdiff_subset.trans hQ₁.1)
        have hQtilde_ind : D.IsIndep Qtilde := by
          intro a ha b hb hadj
          rcases Finset.mem_union.1 ha with ha1 | ha2
          · rcases Finset.mem_union.1 hb with hb1 | hb2
            · exact hQ'.2.1 a ha1 b hb1 hadj
            · exact (Finset.mem_sdiff.1 (hQ'.1 ha1)).2
                (Finset.mem_inter.2
                  ⟨(D.mem_closedIn).2 (Or.inr ⟨b, (Finset.mem_sdiff.1 hb2).1, hadj⟩),
                    Finset.sdiff_subset (hQ'.1 ha1)⟩)
          · rcases Finset.mem_union.1 hb with hb1 | hb2
            · exact (Finset.mem_sdiff.1 ha2).2 ((D.mem_inN).2 ⟨b, hb1, hadj⟩)
            · exact hQ₁.2.1 a (Finset.mem_sdiff.1 ha2).1 b (Finset.mem_sdiff.1 hb2).1 hadj
        have hQ₁_in_clQt : Q₁ ⊆ D.closedInOn U Qtilde := by
          intro q hq
          refine Finset.mem_inter.2 ⟨?_, hQ₁.1 hq⟩
          by_cases hqin : q ∈ D.inN Q'
          · exact D.inN_subset_closedIn Qtilde (D.inN_mono Finset.subset_union_left hqin)
          · exact D.subset_closedIn Qtilde
              (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hq, hqin⟩))
        have hQtilde_qk : D.IsQuasiKernelOn U Qtilde := by
          refine ⟨hQtilde_sub, hQtilde_ind, fun u hu => ?_⟩
          by_cases hucl : u ∈ D.closedInOn U Q₁
          · rcases (D.mem_closedInOn).1 hucl with ⟨hu1 | ⟨q, hq, huq⟩, _⟩
            · exact (D.mem_closedInOn).2 ⟨Or.inl (hQ₁_in_clQt hu1), hu⟩
            · exact (D.mem_closedInOn).2 ⟨Or.inr ⟨q, hQ₁_in_clQt hq, huq⟩, hu⟩
          · have huW : u ∈ W := Finset.mem_sdiff.2 ⟨hu, hucl⟩
            have huR := hQ'.2.2 huW
            rw [mem_closedInOn] at huR ⊢
            refine ⟨?_, hu⟩
            rcases huR.1 with h1 | ⟨z, hz, huz⟩
            · left
              rw [mem_closedInOn] at h1 ⊢
              refine ⟨?_, hu⟩
              exact (D.mem_closedIn).1
                (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 h1.1))
            · right
              rw [mem_closedInOn] at hz
              refine ⟨z, (D.mem_closedInOn).2 ⟨?_, Finset.sdiff_subset hz.2⟩, huz⟩
              exact (D.mem_closedIn).1
                (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 hz.1))
        -- Combine `Q₁` and `Qtilde` half-credit bounds
        let α : ℝ := (1 - (1 / 2 : ℝ) ^ k') / (k' : ℝ)
        let tot : ℝ := ∑ u ∈ U, f u
        let x : ℝ := ∑ u ∈ W, f u
        let y : ℝ := ∑ u ∈ Q₁, f u
        have hcl_eq : D.closedInOn U Q₁ = Q₁ ∪ (D.inN Q₁ ∩ U) := by
          ext u
          simp only [closedInOn, closedIn, Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨h, hu⟩ => h.elim Or.inl (fun h2 => Or.inr ⟨h2, hu⟩),
            fun h => h.elim (fun h1 => ⟨Or.inl h1, hQ₁.1 h1⟩) (fun ⟨h2, hu⟩ => ⟨Or.inr h2, hu⟩)⟩
        have hsum_cl : ∑ u ∈ D.closedInOn U Q₁, f u = y + ∑ u ∈ D.inN Q₁ ∩ U, f u := by
          rw [hcl_eq, Finset.sum_union
            ((D.disjoint_inN_of_isIndep hQ₁.2.1).mono_right Finset.inter_subset_left)]
        have hsum_U : tot = x + ∑ u ∈ D.closedInOn U Q₁, f u := by
          dsimp only [tot, x, W]
          have hsub_clU : D.closedInOn U Q₁ ⊆ U := Finset.inter_subset_right
          rw [add_comm, ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset hsub_clU]
        have hdisj_Q₁W : Disjoint Q₁ W := by
          rw [Finset.disjoint_left]
          intro q hq hqW
          exact (Finset.mem_sdiff.1 hqW).2
            (Finset.mem_inter.2 ⟨D.subset_closedIn Q₁ hq, hQ₁.1 hq⟩)
        have hdisj_in : Disjoint (D.inN Q' ∩ W) (Q₁ ∩ D.inN Q') :=
          hdisj_Q₁W.symm.mono Finset.inter_subset_right Finset.inter_subset_left
        have hsub_in : (D.inN Q' ∩ W) ∪ (Q₁ ∩ D.inN Q') ⊆ D.inN Qtilde ∩ U := by
          refine Finset.union_subset
            (Finset.inter_subset_inter (D.inN_mono Finset.subset_union_left) Finset.sdiff_subset) ?_
          intro q hq
          exact Finset.mem_inter.2
            ⟨D.inN_mono Finset.subset_union_left (Finset.mem_inter.1 hq).2,
              hQ₁.1 (Finset.mem_inter.1 hq).1⟩
        have hsum_in_Qt : (∑ u ∈ D.inN Q' ∩ W, f u) + (∑ u ∈ Q₁ ∩ D.inN Q', f u) ≤
            ∑ u ∈ D.inN Qtilde ∩ U, f u := by
          rw [← Finset.sum_union hdisj_in]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun u _ _ => hf u
        have hsum_Qt : ∑ u ∈ Qtilde, f u = (∑ u ∈ Q', f u) + ∑ u ∈ Q₁ \ D.inN Q', f u :=
          Finset.sum_union (hdisj_Q₁W.symm.mono hQ'.1 Finset.sdiff_subset)
        have hdisj_Q₁s : Disjoint (Q₁ ∩ D.inN Q') (Q₁ \ D.inN Q') :=
          Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
        have hunion_Q₁s : (Q₁ ∩ D.inN Q') ∪ (Q₁ \ D.inN Q') = Q₁ := by
          ext u; by_cases h : u ∈ D.inN Q' <;> simp [h]
        have hsum_Q₁s : y = (∑ u ∈ Q₁ ∩ D.inN Q', f u) + ∑ u ∈ Q₁ \ D.inN Q', f u := by
          dsimp only [y]; rw [← Finset.sum_union hdisj_Q₁s, hunion_Q₁s]
        have hnonneg_Q₁in : 0 ≤ ∑ u ∈ Q₁ ∩ D.inN Q', f u := Finset.sum_nonneg fun u _ => hf u
        have hQt_half : α * x + (1 / 2 : ℝ) * y ≤
            (∑ u ∈ D.inN Qtilde ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Qtilde, f u) := by
          rw [hsum_Qt]; linarith
        have hcl_ge_S : ∑ u ∈ U ∩ S i₀, f u ≤ ∑ u ∈ D.closedInOn U Q₁, f u :=
          Finset.sum_le_sum_of_subset_of_nonneg hUS_in_cl fun u _ _ => hf u
        have hk1_pos : (0 : ℝ) < (k' : ℝ) + 1 := by positivity
        have hk'_real_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast hk'_pos
        have hx_le : x ≤ ((k' : ℝ) / ((k' : ℝ) + 1)) * tot := by
          have hk1_cast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
          rw [hk1_cast] at hS_heavy
          have h1 : tot / ((k' : ℝ) + 1) ≤ ∑ u ∈ D.closedInOn U Q₁, f u := by
            rw [div_le_iff₀ hk1_pos]; nlinarith
          have halg : tot - tot / ((k' : ℝ) + 1) = ((k' : ℝ) / ((k' : ℝ) + 1)) * tot := by
            field_simp; ring
          linarith
        have h1α_nonneg : 0 ≤ 1 - α := by
          dsimp only [α]
          have hpow : 0 ≤ (1 / 2 : ℝ) ^ k' := by positivity
          have hk1 : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'_pos
          have hle1 : (1 - (1 / 2 : ℝ) ^ k') / (k' : ℝ) ≤ 1 := by
            rw [div_le_one hk'_real_pos]; linarith
          linarith
        have hrec : 2 * (((1 - (1 / 2 : ℝ) ^ (k' + 1)) / ((k' + 1 : ℕ) : ℝ)) * tot) =
            tot - (1 - α) * (((k' : ℝ) / ((k' : ℝ) + 1)) * tot) := by
          dsimp only [α]
          have hk1_cast : ((k' + 1 : ℕ) : ℝ) = (k' : ℝ) + 1 := by push_cast; ring
          rw [hk1_cast, pow_succ]
          field_simp
          ring
        have hbound_x : (1 - α) * x ≤ (1 - α) * (((k' : ℝ) / ((k' : ℝ) + 1)) * tot) :=
          mul_le_mul_of_nonneg_left hx_le h1α_nonneg
        have havg : 2 * (((1 - (1 / 2 : ℝ) ^ (k' + 1)) / ((k' + 1 : ℕ) : ℝ)) * tot) ≤
            ((∑ u ∈ D.inN Q₁ ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Q₁, f u)) +
            ((∑ u ∈ D.inN Qtilde ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Qtilde, f u)) := by
          linarith
        by_cases h1 : ((1 - (1 / 2 : ℝ) ^ (k' + 1)) / ((k' + 1 : ℕ) : ℝ)) * tot ≤
            (∑ u ∈ D.inN Q₁ ∩ U, f u) + (1 / 2 : ℝ) * (∑ u ∈ Q₁, f u)
        · exact ⟨Q₁, hQ₁, h1⟩
        · exact ⟨Qtilde, hQtilde_qk, by linarith⟩
  have hfull := (D.hasHalfCovGe_induce_iff).1
    (hmain m hm Finset.univ T (fun u _ => hcover u) hKP)
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := hfull f hf
  refine ⟨Q, (D.isQuasiKernel_iff_on_univ).2 hQ, ?_⟩
  simpa [halfWeight] using hcov

/-- Any subset of `D` admitting a strict topological order (DAG) has a kernel. -/
lemma dag_has_kernel_on {W : Finset V} (rank : V → ℕ)
    (hdag : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → rank u < rank v) :
    ∃ K : Finset V, D.IsKernelOn W K := by
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hW : W = ∅
    · subst hW
      exact ⟨∅, Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩
    · have hWne : W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
      obtain ⟨s, hs, hsmax⟩ := W.exists_max_image rank hWne
      have hs_sink : ∀ u ∈ W, ¬ D.adj s u := fun u hu hsu => by
        have hlt := hdag s hs u hu hsu
        have hle := hsmax u hu
        omega
      let W' : Finset V := W \ D.closedIn {s}
      have hsub : W' ⊆ W := Finset.sdiff_subset
      have hs_not : s ∉ W' := by simp [W', mem_closedIn]
      have hlt : W'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hsub, fun heq => hs_not (heq ▸ hs)⟩)
      obtain ⟨K', hK'W', hK'I, hK'C⟩ :=
        ih W'.card hlt (fun u hu v hv hadj => hdag u (hsub hu) v (hsub hv) hadj) rfl
      refine ⟨insert s K', Finset.insert_subset_iff.2 ⟨hs, hK'W'.trans hsub⟩, ?_, ?_⟩
      · intro x hx y hy hadj
        rcases Finset.mem_insert.1 hx with hxs | hx'
        · rcases Finset.mem_insert.1 hy with hys | hy'
          · rw [hxs, hys] at hadj; exact D.loopless s hadj
          · rw [hxs] at hadj; exact hs_sink y (hsub (hK'W' hy')) hadj
        · rcases Finset.mem_insert.1 hy with hys | hy'
          · rw [hys] at hadj
            exact (Finset.mem_sdiff.1 (hK'W' hx')).2
              ((D.mem_closedIn).2 (Or.inr ⟨s, Finset.mem_singleton_self s, hadj⟩))
          · exact hK'I x hx' y hy' hadj
      · intro u hu
        by_cases hu' : u ∈ W'
        · exact D.closedIn_mono (Finset.subset_insert s K') (hK'C hu')
        · have hucl : u ∈ D.closedIn {s} := by
            by_contra hnc; exact hu' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
          exact D.closedIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self s K')) hucl

end LiftAndBridge

section RoundDigraphs

/-- A digraph on `Fin n` is **round** if every out-neighborhood is a forward cyclic interval
`{x + 1, ..., x + d⁺(x)} mod n` and every in-neighborhood is a backward cyclic interval
`{x - d⁻(x), ..., x - 1} mod n` (arbitrary non-uniform degrees, digons and sinks allowed). -/
def IsRound {n : ℕ} (D : Digraph (Fin n)) : Prop :=
  ∃ dOut dIn : Fin n → ℕ,
    (∀ x : Fin n, dOut x < n) ∧ (∀ x : Fin n, dIn x < n) ∧
    (∀ x y : Fin n, D.adj x y ↔
      1 ≤ (y.val + n - x.val) % n ∧ (y.val + n - x.val) % n ≤ dOut x) ∧
    (∀ x y : Fin n, D.adj x y ↔
      1 ≤ (y.val + n - x.val) % n ∧ (y.val + n - x.val) % n ≤ dIn y)

private lemma mod_dist_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
  split_ifs with h
  · have h1 : b + n - a = (b - a) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_add_eq {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have h1 : a + b = (a + b - n) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega


end RoundDigraphs

/-! ## Section 5: Isomorphism Invariance, Condensation, Lexicographic Closure, & Blow-Up Sandwich -/

section Renormalization

section ComapInvariance

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma comap_isIndep (D : Digraph W) (e : V ≃ W) {S : Finset V} :
    (D.comap e).IsIndep S ↔ D.IsIndep (S.map e.toEmbedding) := by
  constructor
  · intro h u hu v hv hadj
    rcases Finset.mem_map.1 hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.1 hv with ⟨y, hy, rfl⟩
    exact h x hx y hy hadj
  · intro h x hx y hy hadj
    exact h (e x) (Finset.mem_map.2 ⟨x, hx, rfl⟩) (e y) (Finset.mem_map.2 ⟨y, hy, rfl⟩) hadj

omit [DecidableEq V] [DecidableEq W] in
lemma comap_inN_map (D : Digraph W) (e : V ≃ W) (X : Finset V) :
    ((D.comap e).inN X).map e.toEmbedding = D.inN (X.map e.toEmbedding) := by
  ext w
  simp only [Finset.mem_map, mem_inN, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨u, ⟨x, hx, hadj⟩, rfl⟩
    exact ⟨e x, ⟨x, hx, rfl⟩, hadj⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, hadj⟩
    refine ⟨e.symm w, ⟨x, hx, ?_⟩, e.apply_symm_apply w⟩
    simpa [comap] using hadj

lemma comap_closedIn_map (D : Digraph W) (e : V ≃ W) (X : Finset V) :
    ((D.comap e).closedIn X).map e.toEmbedding = D.closedIn (X.map e.toEmbedding) := by
  rw [closedIn, Finset.map_union, D.comap_inN_map e X, closedIn]

lemma comap_isQuasiKernel (D : Digraph W) (e : V ≃ W) {Q : Finset V} :
    (D.comap e).IsQuasiKernel Q ↔ D.IsQuasiKernel (Q.map e.toEmbedding) := by
  constructor
  · rintro ⟨hI, hC⟩
    refine ⟨(D.comap_isIndep e).1 hI, ?_⟩
    rw [← D.comap_closedIn_map e Q, ← D.comap_closedIn_map e ((D.comap e).closedIn Q), hC]
    ext w
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, Equiv.toEmbedding_apply]
    exact ⟨e.symm w, e.apply_symm_apply w⟩
  · rintro ⟨hI, hC⟩
    refine ⟨(D.comap_isIndep e).2 hI, ?_⟩
    apply Finset.eq_univ_iff_forall.mpr
    intro v
    have hv : e v ∈ D.closedIn (D.closedIn (Q.map e.toEmbedding)) := by
      rw [hC]; exact Finset.mem_univ _
    rw [← D.comap_closedIn_map e Q, ← D.comap_closedIn_map e ((D.comap e).closedIn Q)] at hv
    rcases Finset.mem_map.1 hv with ⟨u, hu, heq⟩
    exact (e.injective heq) ▸ hu

lemma comap_hasCovGe (D : Digraph W) (e : V ≃ W) {θ : ℝ} :
    (D.comap e).HasCovGe θ ↔ D.HasCovGe θ := by
  constructor
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun v => f (e v)) (fun v => hf (e v))
    refine ⟨Q.map e.toEmbedding, (D.comap_isQuasiKernel e).1 hQ, ?_⟩
    have h1 : ∑ v : V, f (e v) = ∑ w : W, f w := Equiv.sum_comp e f
    have h2 : ∑ v ∈ (D.comap e).closedIn Q, f (e v) =
        ∑ w ∈ D.closedIn (Q.map e.toEmbedding), f w := by
      rw [← D.comap_closedIn_map e Q, Finset.sum_map]
      rfl
    rw [← h1, ← h2]
    exact hcov
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun w => f (e.symm w)) (fun w => hf (e.symm w))
    let Q' : Finset V := Q.map e.symm.toEmbedding
    have hQ'map : Q'.map e.toEmbedding = Q := by
      ext w
      simp [Q']
    refine ⟨Q', (D.comap_isQuasiKernel e).2 (hQ'map.symm ▸ hQ), ?_⟩
    have h1 : ∑ w : W, f (e.symm w) = ∑ v : V, f v := Equiv.sum_comp e.symm f
    have h2 : ∑ w ∈ D.closedIn Q, f (e.symm w) = ∑ v ∈ (D.comap e).closedIn Q', f v := by
      rw [← hQ'map, ← D.comap_closedIn_map e Q', Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp
    rw [← h1, ← h2]
    exact hcov

lemma comap_hasHalfCovGe (D : Digraph W) (e : V ≃ W) {θ : ℝ} :
    (D.comap e).HasHalfCovGe θ ↔ D.HasHalfCovGe θ := by
  constructor
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun v => f (e v)) (fun v => hf (e v))
    refine ⟨Q.map e.toEmbedding, (D.comap_isQuasiKernel e).1 hQ, ?_⟩
    have h1 : ∑ v : V, f (e v) = ∑ w : W, f w := Equiv.sum_comp e f
    have h2 : ∑ v ∈ (D.comap e).inN Q, f (e v) = ∑ w ∈ D.inN (Q.map e.toEmbedding), f w := by
      rw [← D.comap_inN_map e Q, Finset.sum_map]
      rfl
    have h3 : ∑ v ∈ Q, f (e v) = ∑ w ∈ Q.map e.toEmbedding, f w := by
      rw [Finset.sum_map]
      rfl
    rw [halfWeight] at hcov ⊢
    rw [← h1, ← h2, ← h3]
    exact hcov
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun w => f (e.symm w)) (fun w => hf (e.symm w))
    let Q' : Finset V := Q.map e.symm.toEmbedding
    have hQ'map : Q'.map e.toEmbedding = Q := by
      ext w
      simp [Q']
    refine ⟨Q', (D.comap_isQuasiKernel e).2 (hQ'map.symm ▸ hQ), ?_⟩
    have h1 : ∑ w : W, f (e.symm w) = ∑ v : V, f v := Equiv.sum_comp e.symm f
    have h2 : ∑ w ∈ D.inN Q, f (e.symm w) = ∑ v ∈ (D.comap e).inN Q', f v := by
      rw [← hQ'map, ← D.comap_inN_map e Q', Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp
    have h3 : ∑ w ∈ Q, f (e.symm w) = ∑ v ∈ Q', f v := by
      rw [← hQ'map, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp
    rw [halfWeight] at hcov ⊢
    rw [← h1, ← h2, ← h3]
    exact hcov

lemma comap_q2 (D : Digraph W) (e : V ≃ W) : (D.comap e).q2 = D.q2 := by
  have hset : {k : ℕ | ∃ Q : Finset V, (D.comap e).IsQuasiKernel Q ∧ Q.card = k} =
      {k : ℕ | ∃ Q : Finset W, D.IsQuasiKernel Q ∧ Q.card = k} := by
    ext k
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Q.map e.toEmbedding, (D.comap_isQuasiKernel e).1 hQ, Finset.card_map _⟩
    · rintro ⟨Q, hQ, rfl⟩
      let Q' : Finset V := Q.map e.symm.toEmbedding
      have hQ'map : Q'.map e.toEmbedding = Q := by ext w; simp [Q']
      exact ⟨Q', (D.comap_isQuasiKernel e).2 (hQ'map.symm ▸ hQ), Finset.card_map _⟩
  simp only [q2, hset]

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma comap_sinkFree (D : Digraph W) (e : V ≃ W) : (D.comap e).SinkFree ↔ D.SinkFree := by
  constructor
  · intro h w
    obtain ⟨u, hu⟩ := h (e.symm w)
    exact ⟨e u, by simpa [comap] using hu⟩
  · intro h v
    obtain ⟨w, hw⟩ := h (e v)
    exact ⟨e.symm w, by simpa [comap] using hw⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma comap_reaches (D : Digraph W) (e : V ≃ W) {u v : V} :
    (D.comap e).Reaches u v ↔ D.Reaches (e u) (e v) := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih hstep
  · intro h
    have hgen : ∀ a b : W, D.Reaches a b → (D.comap e).Reaches (e.symm a) (e.symm b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine Relation.ReflTransGen.tail ih ?_
        simpa [comap] using hstep
    simpa using hgen (e u) (e v) h

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
lemma comap_isStronglyConnected (D : Digraph W) (e : V ≃ W) :
    (D.comap e).IsStronglyConnected ↔ D.IsStronglyConnected := by
  constructor
  · intro h a b
    simpa using (D.comap_reaches e).1 (h (e.symm a) (e.symm b))
  · intro h u v
    exact (D.comap_reaches e).2 (h (e u) (e v))

end ComapInvariance

section StructuralClosures

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- **Sink-Core Reduction (Full-Ball Form):**
Deleting the closed in-neighborhood `B(Z)` of the sink set `Z` never lowers full-ball coverage
(up to `1`). -/
theorem sink_core_reduction_cov {θ : ℝ} (hθ : θ ≤ 1)
    (hcore : (D.induce (Finset.univ \ D.closedIn D.sinks)).HasCovGe θ) :
    D.HasCovGe θ := by
  let Z : Finset V := D.sinks
  let W : Finset V := Finset.univ \ D.closedIn Z
  have hWcov := (D.hasCovGe_induce_iff).1 hcore
  intro f hf
  obtain ⟨Q', hQ', hcov'⟩ := hWcov f hf
  let Q : Finset V := Z ∪ Q'
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxZ | hxQ'
    · exact (Finset.mem_filter.1 hxZ).2 y hadj
    · rcases Finset.mem_union.1 hy with hyZ | hyQ'
      · exact (Finset.mem_sdiff.1 (hQ'.1 hxQ')).2
          ((D.mem_closedIn).2 (Or.inr ⟨y, hyZ, hadj⟩))
      · exact hQ'.2.1 x hxQ' y hyQ' hadj
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hv : v ∈ D.closedIn Z
    · exact D.subset_closedIn _ (D.closedIn_mono Finset.subset_union_left hv)
    · have hvW : v ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hvR := hQ'.2.2 hvW
      rw [mem_closedInOn] at hvR
      rcases hvR.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 hy.1), hvy⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hdisj : Disjoint (D.closedIn Z) (D.closedInOn W Q') := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).2).2 hv1
  have hsub : D.closedIn Z ∪ D.closedInOn W Q' ⊆ D.closedIn Q := by
    refine Finset.union_subset (D.closedIn_mono Finset.subset_union_left) ?_
    exact Finset.inter_subset_left.trans (D.closedIn_mono Finset.subset_union_right)
  have hpart : ∑ v : V, f v = (∑ v ∈ D.closedIn Z, f v) + ∑ v ∈ W, f v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hsum_cl : (∑ v ∈ D.closedIn Z, f v) + ∑ v ∈ D.closedInOn W Q', f v ≤
      ∑ v ∈ D.closedIn Q, f v := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hf v
  have hBZ_nonneg : 0 ≤ ∑ v ∈ D.closedIn Z, f v := Finset.sum_nonneg fun v _ => hf v
  rw [hpart]
  nlinarith

/-- **Sink-Core Reduction (Half-Credit Form):**
If `θ ≤ 1 / 2` and `D - B(Z)` satisfies `HasHalfCovGe θ`, then `D` satisfies `HasHalfCovGe θ`. -/
theorem sink_core_reduction_halfCov {θ : ℝ} (hθ : θ ≤ 1 / 2)
    (hcore : (D.induce (Finset.univ \ D.closedIn D.sinks)).HasHalfCovGe θ) :
    D.HasHalfCovGe θ := by
  let Z : Finset V := D.sinks
  let W : Finset V := Finset.univ \ D.closedIn Z
  have hWcov := (D.hasHalfCovGe_induce_iff).1 hcore
  intro f hf
  obtain ⟨Q', hQ', hcov'⟩ := hWcov f hf
  let Q : Finset V := Z ∪ Q'
  have hZ_ind : D.IsIndep Z := fun x hx y _ hadj => (Finset.mem_filter.1 hx).2 y hadj
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxZ | hxQ'
    · exact (Finset.mem_filter.1 hxZ).2 y hadj
    · rcases Finset.mem_union.1 hy with hyZ | hyQ'
      · exact (Finset.mem_sdiff.1 (hQ'.1 hxQ')).2
          ((D.mem_closedIn).2 (Or.inr ⟨y, hyZ, hadj⟩))
      · exact hQ'.2.1 x hxQ' y hyQ' hadj
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hv : v ∈ D.closedIn Z
    · exact D.subset_closedIn _ (D.closedIn_mono Finset.subset_union_left hv)
    · have hvW : v ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hvR := hQ'.2.2 hvW
      rw [mem_closedInOn] at hvR
      rcases hvR.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 hy.1), hvy⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hdisj_ZQ' : Disjoint Z Q' := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (hQ'.1 hv2)).2 (D.subset_closedIn Z hv1)
  have hdisj_in : Disjoint (D.inN Z) (D.inN Q' ∩ W) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).2).2 (D.inN_subset_closedIn Z hv1)
  have hsub_in : D.inN Z ∪ (D.inN Q' ∩ W) ⊆ D.inN Q := by
    refine Finset.union_subset (D.inN_mono Finset.subset_union_left) ?_
    exact Finset.inter_subset_left.trans (D.inN_mono Finset.subset_union_right)
  have hsum_in : (∑ v ∈ D.inN Z, f v) + ∑ v ∈ D.inN Q' ∩ W, f v ≤ ∑ v ∈ D.inN Q, f v := by
    rw [← Finset.sum_union hdisj_in]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun v _ _ => hf v
  have hsum_Q : ∑ v ∈ Q, f v = (∑ v ∈ Z, f v) + ∑ v ∈ Q', f v := Finset.sum_union hdisj_ZQ'
  have hpart : ∑ v : V, f v = (∑ v ∈ Z, f v) + (∑ v ∈ D.inN Z, f v) + ∑ v ∈ W, f v := by
    have h1 : ∑ v : V, f v = (∑ v ∈ D.closedIn Z, f v) + ∑ v ∈ W, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [h1, D.sum_closedIn_of_isIndep hZ_ind]
  have hZ_nonneg : 0 ≤ ∑ v ∈ Z, f v := Finset.sum_nonneg fun v _ => hf v
  have hIZ_nonneg : 0 ≤ ∑ v ∈ D.inN Z, f v := Finset.sum_nonneg fun v _ => hf v
  rw [halfWeight, hsum_Q, hpart]
  nlinarith

/-- **Out-Closed / Strong-Component Condensation Closure (Full-Ball Form):**
If `C` is out-closed, `θ ≤ 1`, `D[C]` satisfies `HasCovGe θ`, and every subset `X ⊆ V \ C`
satisfies `HasCovGe (D[X]) θ`, then `D` satisfies `HasCovGe θ`. -/
theorem outClosed_condensation_cov {C : Finset V} (hC : D.IsOutClosed C) {θ : ℝ} (hθ : θ ≤ 1)
    (hC_cov : (D.induce C).HasCovGe θ)
    (hR_cov : ∀ X : Finset V, X ⊆ Finset.univ \ C → (D.induce X).HasCovGe θ) :
    D.HasCovGe θ := by
  intro f hf
  obtain ⟨Q₁, hQ₁, hcov₁⟩ := (D.hasCovGe_induce_iff).1 hC_cov f hf
  let M : Finset V := (Finset.univ \ C) ∩ D.inN Q₁
  let R₁ : Finset V := (Finset.univ \ C) \ M
  have hR₁_sub : R₁ ⊆ Finset.univ \ C := Finset.sdiff_subset
  obtain ⟨Q₂, hQ₂, hcov₂⟩ := (D.hasCovGe_induce_iff).1 (hR_cov R₁ hR₁_sub) f hf
  let Q : Finset V := Q₁ ∪ Q₂
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · exact hQ₁.2.1 x hx1 y hy1 hadj
      · have hyC : y ∈ C := hC x (hQ₁.1 hx1) y hadj
        exact (Finset.mem_sdiff.1 (hR₁_sub (hQ₂.1 hy2))).2 hyC
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · have hxM : x ∈ M := Finset.mem_inter.2
          ⟨hR₁_sub (hQ₂.1 hx2), (D.mem_inN).2 ⟨y, hy1, hadj⟩⟩
        exact (Finset.mem_sdiff.1 (hQ₂.1 hx2)).2 hxM
      · exact hQ₂.2.1 x hx2 y hy2 hadj
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hvC : v ∈ C
    · have hv1 := hQ₁.2.2 hvC
      rw [mem_closedInOn] at hv1
      rcases hv1.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 hy.1), hvy⟩)
    · by_cases hvM : v ∈ M
      · exact D.subset_closedIn _
          (D.inN_subset_closedIn Q
            (D.inN_mono Finset.subset_union_left (Finset.mem_inter.1 hvM).2))
      · have hvR₁ : v ∈ R₁ := Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvC⟩, hvM⟩
        have hv2 := hQ₂.2.2 hvR₁
        rw [mem_closedInOn] at hv2
        rcases hv2.1 with h1 | ⟨y, hy, hvy⟩
        · rw [mem_closedInOn] at h1
          exact D.subset_closedIn _
            (D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 h1.1))
        · rw [mem_closedInOn] at hy
          exact (D.mem_closedIn).2 (Or.inr
            ⟨y, D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 hy.1), hvy⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hpart : ∑ v : V, f v = (∑ v ∈ C, f v) + (∑ v ∈ M, f v) + ∑ v ∈ R₁, f v := by
    have h1 : ∑ v : V, f v = (∑ v ∈ C, f v) + ∑ v ∈ Finset.univ \ C, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h2 : ∑ v ∈ Finset.univ \ C, f v = (∑ v ∈ M, f v) + ∑ v ∈ R₁, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset Finset.inter_subset_left]
    linarith
  have hdisj1 : Disjoint (D.closedInOn C Q₁) M := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).1).2 (Finset.mem_inter.1 hv1).2
  have hdisj2 : Disjoint (D.closedInOn C Q₁ ∪ M) (D.closedInOn R₁ Q₂) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvR₁ : v ∈ R₁ := (Finset.mem_inter.1 hv2).2
    rcases Finset.mem_union.1 hv1 with hvc | hvm
    · exact (Finset.mem_sdiff.1 (hR₁_sub hvR₁)).2 (Finset.mem_inter.1 hvc).2
    · exact (Finset.mem_sdiff.1 hvR₁).2 hvm
  have hsub : (D.closedInOn C Q₁ ∪ M) ∪ D.closedInOn R₁ Q₂ ⊆ D.closedIn Q := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.inter_subset_left.trans (D.closedIn_mono Finset.subset_union_left)
    · exact Finset.inter_subset_right.trans
        ((D.inN_mono Finset.subset_union_left).trans (D.inN_subset_closedIn Q))
    · exact Finset.inter_subset_left.trans (D.closedIn_mono Finset.subset_union_right)
  have hsum_cl : (∑ v ∈ D.closedInOn C Q₁, f v) + (∑ v ∈ M, f v) +
      ∑ v ∈ D.closedInOn R₁ Q₂, f v ≤ ∑ v ∈ D.closedIn Q, f v := by
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hf v
  have hM_nonneg : 0 ≤ ∑ v ∈ M, f v := Finset.sum_nonneg fun v _ => hf v
  rw [hpart]
  nlinarith

/-- **Out-Closed / Strong-Component Condensation Closure (Half-Credit Form):**
If `C` is out-closed, `θ ≤ 1`, `D[C]` satisfies `HasHalfCovGe θ`, and every `X ⊆ V \ C` satisfies
`HasHalfCovGe (D[X]) θ`, then `D` satisfies `HasHalfCovGe θ`. -/
theorem outClosed_condensation_halfCov {C : Finset V} (hC : D.IsOutClosed C) {θ : ℝ} (hθ : θ ≤ 1)
    (hC_cov : (D.induce C).HasHalfCovGe θ)
    (hR_cov : ∀ X : Finset V, X ⊆ Finset.univ \ C → (D.induce X).HasHalfCovGe θ) :
    D.HasHalfCovGe θ := by
  intro f hf
  obtain ⟨Q₁, hQ₁, hcov₁⟩ := (D.hasHalfCovGe_induce_iff).1 hC_cov f hf
  let M : Finset V := (Finset.univ \ C) ∩ D.inN Q₁
  let R₁ : Finset V := (Finset.univ \ C) \ M
  have hR₁_sub : R₁ ⊆ Finset.univ \ C := Finset.sdiff_subset
  obtain ⟨Q₂, hQ₂, hcov₂⟩ := (D.hasHalfCovGe_induce_iff).1 (hR_cov R₁ hR₁_sub) f hf
  let Q : Finset V := Q₁ ∪ Q₂
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · exact hQ₁.2.1 x hx1 y hy1 hadj
      · have hyC : y ∈ C := hC x (hQ₁.1 hx1) y hadj
        exact (Finset.mem_sdiff.1 (hR₁_sub (hQ₂.1 hy2))).2 hyC
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · have hxM : x ∈ M := Finset.mem_inter.2
          ⟨hR₁_sub (hQ₂.1 hx2), (D.mem_inN).2 ⟨y, hy1, hadj⟩⟩
        exact (Finset.mem_sdiff.1 (hQ₂.1 hx2)).2 hxM
      · exact hQ₂.2.1 x hx2 y hy2 hadj
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hvC : v ∈ C
    · have hv1 := hQ₁.2.2 hvC
      rw [mem_closedInOn] at hv1
      rcases hv1.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 hy.1), hvy⟩)
    · by_cases hvM : v ∈ M
      · exact D.subset_closedIn _
          (D.inN_subset_closedIn Q
            (D.inN_mono Finset.subset_union_left (Finset.mem_inter.1 hvM).2))
      · have hvR₁ : v ∈ R₁ := Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvC⟩, hvM⟩
        have hv2 := hQ₂.2.2 hvR₁
        rw [mem_closedInOn] at hv2
        rcases hv2.1 with h1 | ⟨y, hy, hvy⟩
        · rw [mem_closedInOn] at h1
          exact D.subset_closedIn _
            (D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 h1.1))
        · rw [mem_closedInOn] at hy
          exact (D.mem_closedIn).2 (Or.inr
            ⟨y, D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 hy.1), hvy⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hpart : ∑ v : V, f v = (∑ v ∈ C, f v) + (∑ v ∈ M, f v) + ∑ v ∈ R₁, f v := by
    have h1 : ∑ v : V, f v = (∑ v ∈ C, f v) + ∑ v ∈ Finset.univ \ C, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h2 : ∑ v ∈ Finset.univ \ C, f v = (∑ v ∈ M, f v) + ∑ v ∈ R₁, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset Finset.inter_subset_left]
    linarith
  have hdisj_Q : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (hR₁_sub (hQ₂.1 hv2))).2 (hQ₁.1 hv1)
  have hdisj_in1 : Disjoint (D.inN Q₁ ∩ C) M := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).1).2 (Finset.mem_inter.1 hv1).2
  have hdisj_in2 : Disjoint ((D.inN Q₁ ∩ C) ∪ M) (D.inN Q₂ ∩ R₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvR₁ : v ∈ R₁ := (Finset.mem_inter.1 hv2).2
    rcases Finset.mem_union.1 hv1 with hvc | hvm
    · exact (Finset.mem_sdiff.1 (hR₁_sub hvR₁)).2 (Finset.mem_inter.1 hvc).2
    · exact (Finset.mem_sdiff.1 hvR₁).2 hvm
  have hsub_in : ((D.inN Q₁ ∩ C) ∪ M) ∪ (D.inN Q₂ ∩ R₁) ⊆ D.inN Q := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.inter_subset_left.trans (D.inN_mono Finset.subset_union_left)
    · exact Finset.inter_subset_right.trans (D.inN_mono Finset.subset_union_left)
    · exact Finset.inter_subset_left.trans (D.inN_mono Finset.subset_union_right)
  have hsum_in : (∑ v ∈ D.inN Q₁ ∩ C, f v) + (∑ v ∈ M, f v) + ∑ v ∈ D.inN Q₂ ∩ R₁, f v ≤
      ∑ v ∈ D.inN Q, f v := by
    rw [← Finset.sum_union hdisj_in1, ← Finset.sum_union hdisj_in2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun v _ _ => hf v
  have hsum_Q : ∑ v ∈ Q, f v = (∑ v ∈ Q₁, f v) + ∑ v ∈ Q₂, f v := Finset.sum_union hdisj_Q
  have hM_nonneg : 0 ≤ ∑ v ∈ M, f v := Finset.sum_nonneg fun v _ => hf v
  rw [halfWeight, hsum_Q, hpart]
  nlinarith

omit [DecidableEq V] in
/-- If `D` is not strongly connected, then it admits a nonempty proper out-closed subset. -/
lemma exists_proper_nonempty_outClosed_of_not_strong (hnot : ¬ D.IsStronglyConnected) :
    ∃ C : Finset V, D.IsOutClosed C ∧ C.Nonempty ∧ C.card < Fintype.card V := by
  rw [IsStronglyConnected] at hnot
  push Not at hnot
  obtain ⟨u, v, huv⟩ := hnot
  let C : Finset V := Finset.univ.filter fun w => D.Reaches u w
  refine ⟨C, ?_, ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩⟩, ?_⟩
  · intro x hx y hxy
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ y, Relation.ReflTransGen.tail (Finset.mem_filter.1 hx).2 hxy⟩
  · apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ C, fun heq => ?_⟩
    have hvC : v ∈ C := by rw [heq]; exact Finset.mem_univ v
    exact huv (Finset.mem_filter.1 hvC).2

end StructuralClosures

section LexicographicClosure

/-- **Lexicographic Substitution Closure of `HasHalfCovGe`:**
If `B` satisfies `HasHalfCovGe B θ` and every nonempty fiber `H i` satisfies
`HasHalfCovGe (H i) (1 / 2)`, then the lexicographic substitution `B[H]` satisfies
`HasHalfCovGe (B.lex H) θ` (in particular, `HasHalfCovGe (1 / 2)` is closed under arbitrary
lexicographic substitution!). -/
theorem lex_hasHalfCovGe {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Digraph ι)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i, Digraph (α i)) {θ : ℝ}
    (hB : B.HasHalfCovGe θ) (hH : ∀ i : ι, (H i).HasHalfCovGe (1 / 2 : ℝ)) :
    (B.lex H).HasHalfCovGe θ := by
  intro f hf
  let g : ι → ℝ := fun i => ∑ v : α i, f ⟨i, v⟩
  have hg : ∀ i : ι, 0 ≤ g i := fun i => Finset.sum_nonneg fun v _ => hf ⟨i, v⟩
  obtain ⟨A, hA, hBcov⟩ := hB g hg
  have hchoice : ∀ i : ι, ∃ Qi : Finset (α i),
      (H i).IsQuasiKernel Qi ∧ (1 / 2 : ℝ) * g i ≤ (H i).halfWeight (fun v => f ⟨i, v⟩) Qi :=
    fun i => hH i (fun v => f ⟨i, v⟩) (fun v => hf ⟨i, v⟩)
  choose Q_fib hQ_fib_qk hQ_fib_cov using hchoice
  let Q : Finset (Σ i, α i) := A.sigma Q_fib
  have hQ_ind : (B.lex H).IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_sigma.1 hx with ⟨hxA, hxQ⟩
    rcases Finset.mem_sigma.1 hy with ⟨hyA, hyQ⟩
    rcases hadj with hBadj | ⟨heq, hHadj⟩
    · exact hA.1 x.1 hxA y.1 hyA hBadj
    · cases x with
      | mk xi xv =>
        cases y with
        | mk yi yv =>
          dsimp only at heq hHadj hxQ hyQ
          subst heq
          exact (hQ_fib_qk xi).1 xv hxQ yv hyQ hHadj
  have hQ_qk : (B.lex H).IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun x => ?_⟩
    cases x with
    | mk i u =>
      have hi : i ∈ B.closedIn (B.closedIn A) := by rw [hA.2]; exact Finset.mem_univ i
      rcases (B.mem_closedIn).1 hi with hi1 | ⟨j, hj, hij⟩
      · rcases (B.mem_closedIn).1 hi1 with hiA | ⟨j, hjA, hij⟩
        · have hu : u ∈ (H i).closedIn ((H i).closedIn (Q_fib i)) := by
            rw [(hQ_fib_qk i).2]; exact Finset.mem_univ u
          rcases (H i).mem_closedIn.1 hu with hu1 | ⟨w, hw, huw⟩
          · rcases (H i).mem_closedIn.1 hu1 with huQ | ⟨w, hwQ, huw⟩
            · exact (B.lex H).subset_closedIn _ ((B.lex H).subset_closedIn _
                (Finset.mem_sigma.2 ⟨hiA, huQ⟩))
            · exact (B.lex H).subset_closedIn _ (((B.lex H).mem_closedIn).2
                (Or.inr ⟨⟨i, w⟩, Finset.mem_sigma.2 ⟨hiA, hwQ⟩, Or.inr ⟨rfl, huw⟩⟩))
          · refine ((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨i, w⟩, ?_, Or.inr ⟨rfl, huw⟩⟩)
            rcases (H i).mem_closedIn.1 hw with hwQ | ⟨z, hzQ, hwz⟩
            · exact (B.lex H).subset_closedIn _ (Finset.mem_sigma.2 ⟨hiA, hwQ⟩)
            · exact ((B.lex H).mem_closedIn).2
                (Or.inr ⟨⟨i, z⟩, Finset.mem_sigma.2 ⟨hiA, hzQ⟩, Or.inr ⟨rfl, hwz⟩⟩)
        · obtain ⟨v, hv⟩ := (H j).nonempty_of_isQuasiKernel (hQ_fib_qk j)
          exact (B.lex H).subset_closedIn _ (((B.lex H).mem_closedIn).2
            (Or.inr ⟨⟨j, v⟩, Finset.mem_sigma.2 ⟨hjA, hv⟩, Or.inl hij⟩))
      · rcases (B.mem_closedIn).1 hj with hjA | ⟨k, hkA, hjk⟩
        · obtain ⟨v, hv⟩ := (H j).nonempty_of_isQuasiKernel (hQ_fib_qk j)
          exact (B.lex H).subset_closedIn _ (((B.lex H).mem_closedIn).2
            (Or.inr ⟨⟨j, v⟩, Finset.mem_sigma.2 ⟨hjA, hv⟩, Or.inl hij⟩))
        · obtain ⟨w⟩ := ‹∀ i, Nonempty (α i)› j
          obtain ⟨v, hv⟩ := (H k).nonempty_of_isQuasiKernel (hQ_fib_qk k)
          refine ((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨j, w⟩, ?_, Or.inl hij⟩)
          exact ((B.lex H).mem_closedIn).2
            (Or.inr ⟨⟨k, v⟩, Finset.mem_sigma.2 ⟨hkA, hv⟩, Or.inl hjk⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hsum_tot : ∑ x : (Σ i, α i), f x = ∑ i : ι, g i := by
    rw [Fintype.sum_sigma]
  let S_inB : Finset (Σ i, α i) := (B.inN A).sigma fun _ => Finset.univ
  let S_inA : Finset (Σ i, α i) := A.sigma fun i => (H i).inN (Q_fib i)
  have hdisj_in : Disjoint S_inB S_inA := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.disjoint_left.1 (B.disjoint_inN_of_isIndep hA.1))
      (Finset.mem_sigma.1 hx2).1 (Finset.mem_sigma.1 hx1).1
  have hsub_in : S_inB ∪ S_inA ⊆ (B.lex H).inN Q := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases (B.mem_inN).1 (Finset.mem_sigma.1 hx1).1 with ⟨j, hjA, hij⟩
      obtain ⟨v, hv⟩ := (H j).nonempty_of_isQuasiKernel (hQ_fib_qk j)
      exact ((B.lex H).mem_inN).2 ⟨⟨j, v⟩, Finset.mem_sigma.2 ⟨hjA, hv⟩, Or.inl hij⟩
    · rcases Finset.mem_sigma.1 hx2 with ⟨hxA, hxin⟩
      rcases (H x.1).mem_inN.1 hxin with ⟨v, hvQ, hadj⟩
      exact ((B.lex H).mem_inN).2
        ⟨⟨x.1, v⟩, Finset.mem_sigma.2 ⟨hxA, hvQ⟩, Or.inr ⟨rfl, hadj⟩⟩
  have hsum_in : (∑ i ∈ B.inN A, g i) + (∑ i ∈ A, ∑ v ∈ (H i).inN (Q_fib i), f ⟨i, v⟩) ≤
      ∑ x ∈ (B.lex H).inN Q, f x := by
    have h1 : ∑ x ∈ S_inB, f x = ∑ i ∈ B.inN A, g i := by
      simp [S_inB, g, Finset.sum_sigma]
    have h2 : ∑ x ∈ S_inA, f x = ∑ i ∈ A, ∑ v ∈ (H i).inN (Q_fib i), f ⟨i, v⟩ := by
      simp [S_inA, Finset.sum_sigma]
    rw [← h1, ← h2, ← Finset.sum_union hdisj_in]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun x _ _ => hf x
  have hsum_Q : ∑ x ∈ Q, f x = ∑ i ∈ A, ∑ v ∈ Q_fib i, f ⟨i, v⟩ := by
    simp [Q, Finset.sum_sigma]
  have hsum_A : (1 / 2 : ℝ) * (∑ i ∈ A, g i) ≤
      (∑ i ∈ A, ∑ v ∈ (H i).inN (Q_fib i), f ⟨i, v⟩) +
      (1 / 2 : ℝ) * (∑ i ∈ A, ∑ v ∈ Q_fib i, f ⟨i, v⟩) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hQ_fib_cov i
  rw [halfWeight, hsum_tot, hsum_Q]
  rw [halfWeight] at hBcov
  linarith

/-- **Lexicographic Substitution Closure at `1 / 2`:**
If `B` and all nonempty fibers `H i` satisfy `HasHalfCovGe (1 / 2)`, so does `B[H]`. -/
theorem lex_hasHalfCovGe_half {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Digraph ι)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i, Digraph (α i))
    (hB : B.HasHalfCovGe (1 / 2 : ℝ)) (hH : ∀ i : ι, (H i).HasHalfCovGe (1 / 2 : ℝ)) :
    (B.lex H).HasHalfCovGe (1 / 2 : ℝ) :=
  lex_hasHalfCovGe B H hB hH

end LexicographicClosure

/-! ### Rotational Regular Tournament & Blow-Up Renormalization Sandwich -/

section BlowUpRenormalization

/-- The rotational regular tournament `T_{2k+1}^{rot}` on `Fin (2 * k + 1)` with arcs
`x → x + 1, ..., x + k (mod 2k + 1)`. -/
def rotTournament (k : ℕ) : Digraph (Fin (2 * k + 1)) where
  adj x y :=
    1 ≤ (y.val + (2 * k + 1) - x.val) % (2 * k + 1) ∧
    (y.val + (2 * k + 1) - x.val) % (2 * k + 1) ≤ k
  loopless x h := by
    have h0 : (x.val + (2 * k + 1) - x.val) % (2 * k + 1) = 0 := by
      rw [Nat.add_sub_cancel_left]
      exact Nat.mod_self _
    omega

lemma rotTournament_isRound (k : ℕ) : (rotTournament k).IsRound :=
  ⟨fun _ => k, fun _ => k, fun _ => by dsimp only; omega, fun _ => by dsimp only; omega,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

lemma rotTournament_isTournament (k : ℕ) : (rotTournament k).IsTournament := by
  intro x y hxy
  have hval : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hd1 := mod_dist_eq x.isLt y.isLt
  have hd2 := mod_dist_eq y.isLt x.isLt
  have hsum : (y.val + (2 * k + 1) - x.val) % (2 * k + 1) +
      (x.val + (2 * k + 1) - y.val) % (2 * k + 1) = 2 * k + 1 := by
    split_ifs at hd1 hd2 <;> omega
  have hd1_pos : 1 ≤ (y.val + (2 * k + 1) - x.val) % (2 * k + 1) := by
    split_ifs at hd1 <;> omega
  have hd2_pos : 1 ≤ (x.val + (2 * k + 1) - y.val) % (2 * k + 1) := by
    split_ifs at hd2 <;> omega
  by_cases h1 : (y.val + (2 * k + 1) - x.val) % (2 * k + 1) ≤ k
  · left
    exact ⟨⟨hd1_pos, h1⟩, fun h2 => by have := h2.2; omega⟩
  · right
    exact ⟨⟨hd2_pos, by omega⟩, fun h2 => by have := h2.2; omega⟩

lemma rotTournament_sinkFree {k : ℕ} (hk : 1 ≤ k) : (rotTournament k).SinkFree := by
  intro x
  let y : Fin (2 * k + 1) := ⟨(x.val + 1) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
  refine ⟨y, ?_⟩
  have hy_eq : y.val = if x.val + 1 < 2 * k + 1 then x.val + 1 else x.val + 1 - (2 * k + 1) :=
    mod_add_eq x.isLt (by omega)
  have hdist_eq := mod_dist_eq x.isLt y.isLt
  have hdist : (y.val + (2 * k + 1) - x.val) % (2 * k + 1) = 1 := by
    split_ifs at hy_eq hdist_eq <;> omega
  exact ⟨by omega, by omega⟩

lemma rotTournament_every_singleton_king (k : ℕ) (x : Fin (2 * k + 1)) :
    (rotTournament k).IsKing x := by
  refine ⟨(rotTournament k).isIndep_singleton x, Finset.eq_univ_iff_forall.mpr fun y => ?_⟩
  by_cases hyx : y = x
  · exact (rotTournament k).subset_closedIn _
      ((rotTournament k).subset_closedIn _ (Finset.mem_singleton.2 hyx))
  · by_cases hadj : (rotTournament k).adj y x
    · exact (rotTournament k).subset_closedIn _
        (((rotTournament k).mem_closedIn).2 (Or.inr ⟨x, Finset.mem_singleton_self x, hadj⟩))
    · have hxy : (rotTournament k).adj x y := by
        rcases (rotTournament_isTournament k) x y (Ne.symm hyx) with ⟨h, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hadj h).elim
      let z : Fin (2 * k + 1) := ⟨(y.val + k) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩
      have hz_eq : z.val = if y.val + k < 2 * k + 1 then y.val + k else y.val + k - (2 * k + 1) :=
        mod_add_eq y.isLt (by omega)
      have hdyx_eq := mod_dist_eq x.isLt y.isLt
      have hdyz_eq := mod_dist_eq y.isLt z.isLt
      have hdzx_eq := mod_dist_eq z.isLt x.isLt
      have h1 := hxy.1
      have h2 := hxy.2
      have hdyz : (z.val + (2 * k + 1) - y.val) % (2 * k + 1) = k := by
        split_ifs at hz_eq hdyz_eq <;> omega
      have hdzx : (x.val + (2 * k + 1) - z.val) % (2 * k + 1) =
          k + 1 - (y.val + (2 * k + 1) - x.val) % (2 * k + 1) := by
        split_ifs at hz_eq hdyx_eq hdzx_eq <;> omega
      have hyz : (rotTournament k).adj y z := ⟨by omega, by omega⟩
      have hzx : (rotTournament k).adj z x := ⟨by omega, by omega⟩
      exact ((rotTournament k).mem_closedIn).2 (Or.inr
        ⟨z, ((rotTournament k).mem_closedIn).2 (Or.inr ⟨x, Finset.mem_singleton_self x, hzx⟩), hyz⟩)

lemma rotTournament_inN_card (k : ℕ) (x : Fin (2 * k + 1)) :
    ((rotTournament k).inN {x}).card = k := by
  let f : Fin k ↪ Fin (2 * k + 1) :=
    ⟨fun i => ⟨(x.val + (2 * k + 1) - (i.val + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩,
      fun i j h => by
        have hv : (x.val + (2 * k + 1) - (i.val + 1)) % (2 * k + 1) =
            (x.val + (2 * k + 1) - (j.val + 1)) % (2 * k + 1) := congrArg Fin.val h
        have hi := mod_dist_eq (show i.val + 1 < 2 * k + 1 by omega) x.isLt
        have hj := mod_dist_eq (show j.val + 1 < 2 * k + 1 by omega) x.isLt
        apply Fin.ext
        split_ifs at hi hj <;> omega⟩
  have himg : (Finset.univ : Finset (Fin k)).map f = (rotTournament k).inN {x} := by
    ext y
    simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_inN, Finset.mem_singleton,
      exists_eq_left]
    constructor
    · rintro ⟨i, rfl⟩
      have hfi : (f i).val = if i.val + 1 ≤ x.val then x.val - (i.val + 1)
          else x.val + (2 * k + 1) - (i.val + 1) :=
        mod_dist_eq (show i.val + 1 < 2 * k + 1 by omega) x.isLt
      have hd_eq := mod_dist_eq (f i).isLt x.isLt
      have hd : (x.val + (2 * k + 1) - (f i).val) % (2 * k + 1) = i.val + 1 := by
        split_ifs at hfi hd_eq <;> omega
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      let d : ℕ := (x.val + (2 * k + 1) - y.val) % (2 * k + 1)
      refine ⟨⟨d - 1, by omega⟩, ?_⟩
      apply Fin.ext
      have hd_eq : d = if y.val ≤ x.val then x.val - y.val else x.val + (2 * k + 1) - y.val :=
        mod_dist_eq y.isLt x.isLt
      have hfi : (f ⟨d - 1, by omega⟩).val =
          if d - 1 + 1 ≤ x.val then x.val - (d - 1 + 1)
          else x.val + (2 * k + 1) - (d - 1 + 1) :=
        mod_dist_eq (show d - 1 + 1 < 2 * k + 1 by omega) x.isLt
      split_ifs at hd_eq hfi <;> omega
  rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma rotTournament_closedIn_card (k : ℕ) (x : Fin (2 * k + 1)) :
    ((rotTournament k).closedIn {x}).card = k + 1 := by
  have hdisj : Disjoint ({x} : Finset (Fin (2 * k + 1))) ((rotTournament k).inN {x}) :=
    (rotTournament k).disjoint_inN_of_isIndep ((rotTournament k).isIndep_singleton x)
  rw [closedIn, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
    rotTournament_inN_card, add_comm]

lemma prodLex_sinkFree_of_right {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (B : Digraph V) {H : Digraph W} (hH : H.SinkFree) :
    (B.prodLex H).SinkFree := by
  intro ⟨i, x⟩
  obtain ⟨y, hy⟩ := hH x
  exact ⟨⟨i, y⟩, Or.inr ⟨rfl, hy⟩⟩

/-- Lower direction of Blow-Up Renormalization:
`B.HasHalfCovGe θ → (B.prodLex (rotTournament k)).HasCovGe θ`. -/
theorem blowup_rotTournament_lower {V : Type*} [Fintype V] [DecidableEq V]
    (B : Digraph V) (k : ℕ) {θ : ℝ} (hB : B.HasHalfCovGe θ) :
    (B.prodLex (rotTournament k)).HasCovGe θ := by
  have hlex : (B.lex (fun _ : V => rotTournament k)).HasHalfCovGe θ :=
    lex_hasHalfCovGe B (fun _ => rotTournament k) hB
      (fun _ => (rotTournament k).haqt_greedy_king_halfCov
        (rotTournament_isTournament k).isSemicomplete.isQuasiTransitive.isHAQT)
  have hcov_lex : (B.lex (fun _ : V => rotTournament k)).HasCovGe θ :=
    (B.lex (fun _ : V => rotTournament k)).hasCovGe_of_hasHalfCovGe hlex
  let e : V × Fin (2 * k + 1) ≃ Σ _ : V, Fin (2 * k + 1) :=
    (Equiv.sigmaEquivProd V (Fin (2 * k + 1))).symm
  have hcomap : B.prodLex (rotTournament k) = (B.lex (fun _ : V => rotTournament k)).comap e := by
    apply Digraph.ext
    intro ⟨i, x⟩ ⟨j, y⟩
    simp only [prodLex, comap, lex, e, Equiv.sigmaEquivProd_symm_apply]
    constructor
    · rintro (hB | ⟨rfl, hH⟩)
      · exact Or.inl hB
      · exact Or.inr ⟨rfl, hH⟩
    · rintro (hB | ⟨heq, hH⟩)
      · exact Or.inl hB
      · subst heq
        exact Or.inr ⟨rfl, hH⟩
  rw [hcomap]
  exact ((B.lex (fun _ : V => rotTournament k)).comap_hasCovGe e).2 hcov_lex

/-- Upper direction of Blow-Up Renormalization:
`(B.prodLex (rotTournament k)).HasCovGe θ → B.HasHalfCovGe (θ - 1 / (4 * k + 2))`. -/
theorem blowup_rotTournament_upper {V : Type*} [Fintype V] [DecidableEq V]
    (B : Digraph V) (k : ℕ) {θ : ℝ} (hD : (B.prodLex (rotTournament k)).HasCovGe θ) :
    B.HasHalfCovGe (θ - 1 / (4 * (k : ℝ) + 2)) := by
  let D := B.prodLex (rotTournament k)
  intro g hg
  let f : V × Fin (2 * k + 1) → ℝ := fun p => g p.1
  obtain ⟨Q, hQ, hcov⟩ := hD f (fun p => hg p.1)
  let A : Finset V := Q.image Prod.fst
  have hA_ind : B.IsIndep A := by
    intro i hi j hj hij
    rcases Finset.mem_image.1 hi with ⟨⟨i', x⟩, hxQ, rfl⟩
    rcases Finset.mem_image.1 hj with ⟨⟨j', y⟩, hyQ, rfl⟩
    exact hQ.1 (i', x) hxQ (j', y) hyQ (Or.inl hij)
  have hA_qk : B.IsQuasiKernel A := by
    refine ⟨hA_ind, Finset.eq_univ_iff_forall.mpr fun i => ?_⟩
    let p₀ : V × Fin (2 * k + 1) := (i, ⟨0, by omega⟩)
    have hp₀ : p₀ ∈ D.closedIn (D.closedIn Q) := by rw [hQ.2]; exact Finset.mem_univ p₀
    rcases (D.mem_closedIn).1 hp₀ with h1 | ⟨⟨u, z⟩, huz, hp_uz⟩
    · rcases (D.mem_closedIn).1 h1 with hpQ | ⟨⟨j, y⟩, hjQ, hp_jy⟩
      · exact B.subset_closedIn _ (B.subset_closedIn _
          (Finset.mem_image.2 ⟨p₀, hpQ, rfl⟩))
      · rcases hp_jy with hBij | ⟨hij, _⟩
        · exact B.subset_closedIn _ ((B.mem_closedIn).2
            (Or.inr ⟨j, Finset.mem_image.2 ⟨(j, y), hjQ, rfl⟩, hBij⟩))
        · dsimp only [p₀] at hij
          exact B.subset_closedIn _ (B.subset_closedIn _
            (Finset.mem_image.2 ⟨(j, y), hjQ, hij.symm⟩))
    · rcases (D.mem_closedIn).1 huz with huzQ | ⟨⟨j, y⟩, hjQ, huz_jy⟩
      · rcases hp_uz with hBiu | ⟨hiu, _⟩
        · exact B.subset_closedIn _ ((B.mem_closedIn).2
            (Or.inr ⟨u, Finset.mem_image.2 ⟨(u, z), huzQ, rfl⟩, hBiu⟩))
        · dsimp only [p₀] at hiu
          exact B.subset_closedIn _ (B.subset_closedIn _
            (Finset.mem_image.2 ⟨(u, z), huzQ, hiu.symm⟩))
      · have hjA : j ∈ A := Finset.mem_image.2 ⟨(j, y), hjQ, rfl⟩
        rcases hp_uz with hBiu | ⟨hiu, _⟩
        · rcases huz_jy with hBuj | ⟨huj, _⟩
          · exact (B.mem_closedIn).2 (Or.inr ⟨u, (B.mem_closedIn).2 (Or.inr ⟨j, hjA, hBuj⟩), hBiu⟩)
          · dsimp only at huj
            exact B.subset_closedIn _ ((B.mem_closedIn).2 (Or.inr ⟨j, hjA, huj ▸ hBiu⟩))
        · dsimp only [p₀] at hiu
          rcases huz_jy with hBuj | ⟨huj, _⟩
          · exact B.subset_closedIn _ ((B.mem_closedIn).2 (Or.inr ⟨j, hjA, hiu ▸ hBuj⟩))
          · exact B.subset_closedIn _ (B.subset_closedIn _ (hiu.trans huj ▸ hjA))
  refine ⟨A, hA_qk, ?_⟩
  have hfib_sum : ∀ i : V,
      ∑ x ∈ (Finset.univ.filter fun x : Fin (2 * k + 1) => (i, x) ∈ D.closedIn Q), g i ≤
        (if i ∈ B.inN A then ((2 * k + 1 : ℕ) : ℝ) * g i
          else if i ∈ A then ((k + 1 : ℕ) : ℝ) * g i else 0) := by
    intro i
    by_cases hi_in : i ∈ B.inN A
    · simp only [hi_in, ↓reduceIte]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun x : Fin (2 * k + 1) => (i, x) ∈ D.closedIn Q).card ≤
          2 * k + 1 := by
        simpa using Finset.card_le_univ
          (Finset.univ.filter fun x : Fin (2 * k + 1) => (i, x) ∈ D.closedIn Q)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg i)
    · by_cases hiA : i ∈ A
      · simp only [hi_in, hiA, ↓reduceIte]
        rcases Finset.mem_image.1 hiA with ⟨⟨i', x₀⟩, hx₀Q, hi_eq⟩
        dsimp only at hi_eq
        subst hi_eq
        have huniq : ∀ x : Fin (2 * k + 1), (i', x) ∈ Q → x = x₀ := by
          intro x hxQ
          by_contra hne
          rcases rotTournament_isTournament k x x₀ hne with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hQ.1 (i', x) hxQ (i', x₀) hx₀Q (Or.inr ⟨rfl, h1⟩)
          · exact hQ.1 (i', x₀) hx₀Q (i', x) hxQ (Or.inr ⟨rfl, h2⟩)
        have hsub : (Finset.univ.filter fun x : Fin (2 * k + 1) => (i', x) ∈ D.closedIn Q) ⊆
            (rotTournament k).closedIn {x₀} := by
          intro x hx
          have hmem : (i', x) ∈ D.closedIn Q := (Finset.mem_filter.1 hx).2
          rcases (D.mem_closedIn).1 hmem with hQmem | ⟨⟨j, y⟩, hjQ, hadj⟩
          · exact (rotTournament k).subset_closedIn _ (Finset.mem_singleton.2 (huniq x hQmem))
          · rcases hadj with hBij | ⟨hij, hT⟩
            · exact (hi_in ((B.mem_inN).2 ⟨j, Finset.mem_image.2 ⟨(j, y), hjQ, rfl⟩, hBij⟩)).elim
            · dsimp only at hij
              subst hij
              have hyx : y = x₀ := huniq y hjQ
              exact ((rotTournament k).mem_closedIn).2
                (Or.inr ⟨x₀, Finset.mem_singleton_self x₀, hyx ▸ hT⟩)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter fun x : Fin (2 * k + 1) => (i', x) ∈ D.closedIn Q).card ≤
            k + 1 :=
          (Finset.card_le_card hsub).trans (rotTournament_closedIn_card k x₀).le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hg i')
      · simp only [hi_in, hiA, ↓reduceIte]
        have hempty : (Finset.univ.filter fun x : Fin (2 * k + 1) => (i, x) ∈ D.closedIn Q) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hmem : (i, x) ∈ D.closedIn Q := (Finset.mem_filter.1 hx).2
          rcases (D.mem_closedIn).1 hmem with hQmem | ⟨⟨j, y⟩, hjQ, hadj⟩
          · exact hiA (Finset.mem_image.2 ⟨(i, x), hQmem, rfl⟩)
          · rcases hadj with hBij | ⟨hij, _⟩
            · exact hi_in ((B.mem_inN).2 ⟨j, Finset.mem_image.2 ⟨(j, y), hjQ, rfl⟩, hBij⟩)
            · dsimp only at hij
              exact hiA (Finset.mem_image.2 ⟨(j, y), hjQ, hij.symm⟩)
        rw [hempty]
        simp
  have hsum_cl_le : ∑ p ∈ D.closedIn Q, f p ≤
      ((2 * k + 1 : ℕ) : ℝ) * (∑ i ∈ B.inN A, g i) + ((k + 1 : ℕ) : ℝ) * (∑ i ∈ A, g i) := by
    have hsplit : ∑ p ∈ D.closedIn Q, f p =
        ∑ i : V, ∑ x ∈ (Finset.univ.filter fun x : Fin (2 * k + 1) => (i, x) ∈ D.closedIn Q), g i := by
      have h1 : ∑ p ∈ D.closedIn Q, f p =
          ∑ p : V × Fin (2 * k + 1), if p ∈ D.closedIn Q then g p.1 else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
    rw [hsplit]
    have hle1 : ∑ i : V,
        (∑ x ∈ (Finset.univ.filter fun x : Fin (2 * k + 1) => (i, x) ∈ D.closedIn Q), g i) ≤
        ∑ i : V, (if i ∈ B.inN A then ((2 * k + 1 : ℕ) : ℝ) * g i
          else if i ∈ A then ((k + 1 : ℕ) : ℝ) * g i else 0) :=
      Finset.sum_le_sum fun i _ => hfib_sum i
    have hdisj : Disjoint (B.inN A) A := (B.disjoint_inN_of_isIndep hA_ind).symm
    have hsum_rhs : ∑ i : V, (if i ∈ B.inN A then ((2 * k + 1 : ℕ) : ℝ) * g i
          else if i ∈ A then ((k + 1 : ℕ) : ℝ) * g i else 0) =
        ((2 * k + 1 : ℕ) : ℝ) * (∑ i ∈ B.inN A, g i) + ((k + 1 : ℕ) : ℝ) * (∑ i ∈ A, g i) := by
      have hsplit_if : ∀ i : V,
          (if i ∈ B.inN A then ((2 * k + 1 : ℕ) : ℝ) * g i
            else if i ∈ A then ((k + 1 : ℕ) : ℝ) * g i else 0) =
          (if i ∈ B.inN A then ((2 * k + 1 : ℕ) : ℝ) * g i else 0) +
          (if i ∈ A then ((k + 1 : ℕ) : ℝ) * g i else 0) := by
        intro i
        by_cases h1 : i ∈ B.inN A
        · have h2 : i ∉ A := Finset.disjoint_left.1 hdisj h1
          simp [h1, h2]
        · simp [h1]
      rw [Finset.sum_congr rfl fun i _ => hsplit_if i, Finset.sum_add_distrib]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum, ← Finset.mul_sum]
    exact hle1.trans hsum_rhs.le
  have hsum_f : ∑ p : V × Fin (2 * k + 1), f p = ((2 * k + 1 : ℕ) : ℝ) * ∑ i : V, g i := by
    rw [Fintype.sum_prod_type]
    simp [f, Finset.mul_sum]
  rw [hsum_f] at hcov
  have h2k1_pos : (0 : ℝ) < (2 * (k : ℝ) + 1) := by positivity
  have h2k1_cast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [h2k1_cast] at hcov
  rw [h2k1_cast, hk1_cast] at hsum_cl_le
  have hA_le_all : ∑ i ∈ A, g i ≤ ∑ i : V, g i :=
    Finset.sum_le_univ_sum_of_nonneg hg
  have hcomb : θ * (2 * (k : ℝ) + 1) * (∑ i : V, g i) ≤
      (2 * (k : ℝ) + 1) * (∑ i ∈ B.inN A, g i) + ((k : ℝ) + 1) * (∑ i ∈ A, g i) := by
    linarith
  have hdiv : (θ - 1 / (4 * (k : ℝ) + 2)) * (∑ i : V, g i) ≤ B.halfWeight g A := by
    rw [halfWeight]
    have h4k2_pos : (0 : ℝ) < 4 * (k : ℝ) + 2 := by linarith
    have hid : (4 * (k : ℝ) + 2) * ((θ - 1 / (4 * (k : ℝ) + 2)) * (∑ i : V, g i)) =
        2 * (θ * (2 * (k : ℝ) + 1) * (∑ i : V, g i)) - (∑ i : V, g i) := by
      field_simp
      ring
    have hid2 : (4 * (k : ℝ) + 2) * ((∑ i ∈ B.inN A, g i) + (1 / 2 : ℝ) * (∑ i ∈ A, g i)) =
        2 * ((2 * (k : ℝ) + 1) * (∑ i ∈ B.inN A, g i) + ((k : ℝ) + 1) * (∑ i ∈ A, g i)) -
          ∑ i ∈ A, g i := by
      ring
    nlinarith
  exact hdiv

/-- **Blow-Up Renormalization Sandwich Theorem:**
For every nonempty finite loopless digraph `B` and every `k : ℕ`,
`γ_cov^(1/2)(B) ≤ γ_cov(B[T_{2k+1}^{rot}]) ≤ γ_cov^(1/2)(B) + 1 / (4k + 2)`. -/
theorem blowup_rotTournament_sandwich {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B : Digraph V) (k : ℕ) :
    B.gammaHalfCov ≤ (B.prodLex (rotTournament k)).gammaCov ∧
    (B.prodLex (rotTournament k)).gammaCov ≤ B.gammaHalfCov + 1 / (4 * (k : ℝ) + 2) := by
  have : Nonempty (V × Fin (2 * k + 1)) := ⟨(Classical.arbitrary V, ⟨0, by omega⟩)⟩
  constructor
  · rw [← (B.prodLex (rotTournament k)).hasCovGe_iff_le_gammaCov]
    exact blowup_rotTournament_lower B k ((B.hasHalfCovGe_iff_le_gammaHalfCov _).2 le_rfl)
  · have hcov : (B.prodLex (rotTournament k)).HasCovGe (B.prodLex (rotTournament k)).gammaCov :=
      ((B.prodLex (rotTournament k)).hasCovGe_iff_le_gammaCov _).2 le_rfl
    have hhalf : B.HasHalfCovGe
        ((B.prodLex (rotTournament k)).gammaCov - 1 / (4 * (k : ℝ) + 2)) :=
      blowup_rotTournament_upper B k hcov
    have hle := (B.hasHalfCovGe_iff_le_gammaHalfCov _).1 hhalf
    linarith

/-- **Blow-Up Renormalization Limit Corollary:**
If `B[T_{2k+1}^{rot}]` satisfies `HasCovGe θ` for all `k ≥ 1`, then `B` satisfies
`HasHalfCovGe θ`. -/
theorem hasHalfCovGe_of_forall_blowup_cov {V : Type*} [Fintype V] [DecidableEq V]
    (B : Digraph V) {θ : ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → (B.prodLex (rotTournament k)).HasCovGe θ) :
    B.HasHalfCovGe θ := by
  by_cases hV : IsEmpty V
  · intro f _
    exact ⟨∅, ⟨B.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => (hV.false v).elim⟩,
      by simp [halfWeight, inN]⟩
  · rw [not_isEmpty_iff] at hV
    rw [B.hasHalfCovGe_iff_le_gammaHalfCov]
    by_contra hlt
    push Not at hlt
    have hε : 0 < θ - B.gammaHalfCov := sub_pos.2 hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (4 * (θ - B.gammaHalfCov)))
    let k' : ℕ := max k 1
    have hk'1 : 1 ≤ k' := le_max_right k 1
    have hk'_gt : 1 / (4 * (θ - B.gammaHalfCov)) < (k' : ℝ) :=
      hk.trans_le (by exact_mod_cast le_max_left k 1)
    have hupper := blowup_rotTournament_upper B k' (h k' hk'1)
    have hle := (B.hasHalfCovGe_iff_le_gammaHalfCov _).1 hupper
    have h4k2_pos : (0 : ℝ) < 4 * (k' : ℝ) + 2 := by positivity
    have hsmall : 1 / (4 * (k' : ℝ) + 2) < θ - B.gammaHalfCov := by
      rw [div_lt_iff₀ h4k2_pos]
      have h1 : 1 < (k' : ℝ) * (4 * (θ - B.gammaHalfCov)) :=
        (div_lt_iff₀ (by positivity)).1 hk'_gt
      linarith
    linarith

end BlowUpRenormalization

/-! ## Section 6: Localized Trimming & Quadruple Universal Strong-Prime Equivalence -/

section LocalizedTrimming

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- **Localized Trimming Theorem:**
Every finite loopless digraph admits a deficiency-maximizing independent set `S`, its exterior
undirected neighborhood `C = undirN(S)`, remainder `H = V \ (S ∪ C)`, and a saturating matching
`m : C ↪ S` partitioning `C = G ⊔ L` (where `G = {c ∈ C | m(c) → c}`) and free set
`J = S \ m(C)` such that:
1. Every independent subset `I ⊆ H` has `2 * |I| ≤ |H|`;
2. `|V| = |H| + 2 * |S| - |J|`;
3. For every quasi-kernel `Q` of `D`, there exists a trimmed quasi-kernel `P ⊆ Q` satisfying
   `|P| + |J_hit(Q)| + |L \ B(Q)| ≤ |Q ∩ H| + |S|`. -/
theorem localized_trimming :
    ∃ (S C H G L J : Finset V),
      D.IsIndep S ∧
      C = D.undirN S ∧
      H = Finset.univ \ (S ∪ C) ∧
      G ⊆ C ∧ L = C \ G ∧ J ⊆ S ∧
      (∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card) ∧
      Fintype.card V + J.card = H.card + 2 * S.card ∧
      (∀ Q : Finset V, D.IsQuasiKernel Q →
        ∃ P : Finset V, P ⊆ Q ∧ D.IsQuasiKernel P ∧
          P.card + (J.filter fun j => ∃ c ∈ D.closedIn Q, D.adj j c).card +
            (L \ D.closedIn Q).card ≤ (Q ∩ H).card + S.card) := by
  let indeps : Finset (Finset V) := Finset.univ.filter D.IsIndep
  have hindeps_ne : indeps.Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, D.isIndep_empty⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    indeps.exists_max_image (fun T : Finset V => (T.card : ℤ) - ((D.undirN T).card : ℤ)) hindeps_ne
  have hS_ind : D.IsIndep S := (Finset.mem_filter.1 hS_mem).2
  let C : Finset V := D.undirN S
  let H : Finset V := Finset.univ \ (S ∪ C)
  have hdisj_SC : Disjoint S C := by
    rw [Finset.disjoint_left]
    intro v hvS hvC
    exact (D.mem_undirN.1 hvC).1 hvS
  have hH_ind : ∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card := by
    intro I hIH hII
    have hdisj_SI : Disjoint S I := by
      rw [Finset.disjoint_left]
      intro v hvS hvI
      exact (Finset.mem_sdiff.1 (hIH hvI)).2 (Finset.mem_union_left _ hvS)
    have hSI_ind : D.IsIndep (S ∪ I) := by
      intro x hx y hy hadj
      rcases Finset.mem_union.1 hx with hxS | hxI
      · rcases Finset.mem_union.1 hy with hyS | hyI
        · exact hS_ind x hxS y hyS hadj
        · have hyH : y ∈ H := hIH hyI
          have hyC : y ∈ C := D.mem_undirN.2
            ⟨fun hyS => Finset.disjoint_left.1 hdisj_SI hyS hyI, x, hxS, Or.inr hadj⟩
          exact (Finset.mem_sdiff.1 hyH).2 (Finset.mem_union_right _ hyC)
      · rcases Finset.mem_union.1 hy with hyS | hyI
        · have hxH : x ∈ H := hIH hxI
          have hxC : x ∈ C := D.mem_undirN.2
            ⟨fun hxS => Finset.disjoint_left.1 hdisj_SI hxS hxI, y, hyS, Or.inl hadj⟩
          exact (Finset.mem_sdiff.1 hxH).2 (Finset.mem_union_right _ hxC)
        · exact hII x hxI y hyI hadj
    have hN_sub : D.undirN (S ∪ I) ⊆ C ∪ (H \ I) := by
      intro u hu
      rcases D.mem_undirN.1 hu with ⟨hunot, x, hxSI, hadj⟩
      have huS : u ∉ S := fun h => hunot (Finset.mem_union_left _ h)
      have huI : u ∉ I := fun h => hunot (Finset.mem_union_right _ h)
      by_cases huC : u ∈ C
      · exact Finset.mem_union_left _ huC
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨?_, huI⟩)
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ u, by simp [huS, huC]⟩
    have hdisj_CH : Disjoint C (H \ I) := by
      rw [Finset.disjoint_left]
      intro u huC huHI
      exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 huHI).1).2 (Finset.mem_union_right _ huC)
    have hN_le : (D.undirN (S ∪ I)).card ≤ C.card + (H.card - I.card) := by
      calc (D.undirN (S ∪ I)).card
          ≤ (C ∪ (H \ I)).card := Finset.card_le_card hN_sub
        _ = C.card + (H \ I).card := Finset.card_union_of_disjoint hdisj_CH
        _ = C.card + (H.card - I.card) := by rw [Finset.card_sdiff_of_subset hIH]
    have hSI_le := hS_max (S ∪ I) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSI_ind⟩)
    rw [Finset.card_union_of_disjoint hdisj_SI] at hSI_le
    have hIH_card : I.card ≤ H.card := Finset.card_le_card hIH
    dsimp only [C] at hN_le
    omega
  -- Hall's condition from `C` into `S`
  let nbrS : {c : V // c ∈ C} → Finset V :=
    fun c => S.filter fun s => D.adj c.1 s ∨ D.adj s c.1
  have hHall : ∀ X : Finset {c : V // c ∈ C}, X.card ≤ (X.biUnion nbrS).card := by
    intro X
    let N : Finset V := X.biUnion nbrS
    have hNS : N ⊆ S := by
      intro s hs
      rcases Finset.mem_biUnion.1 hs with ⟨c, _, hsc⟩
      exact (Finset.mem_filter.1 hsc).1
    let S' : Finset V := S \ N
    have hS'_ind : D.IsIndep S' := D.isIndep_subset hS_ind Finset.sdiff_subset
    let Xv : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXv_sub : Xv ⊆ C := by
      intro u hu
      rcases Finset.mem_map.1 hu with ⟨c, _, rfl⟩
      exact c.2
    have hN'_sub : D.undirN S' ⊆ C \ Xv := by
      intro u hu
      rcases D.mem_undirN.1 hu with ⟨huS', s, hsS', hadj⟩
      have hsS : s ∈ S := (Finset.mem_sdiff.1 hsS').1
      have hsN : s ∉ N := (Finset.mem_sdiff.1 hsS').2
      have huS : u ∉ S := by
        intro huS_mem
        rcases hadj with h1 | h2
        · exact hS_ind u huS_mem s hsS h1
        · exact hS_ind s hsS u huS_mem h2
      have huC : u ∈ C := D.mem_undirN.2 ⟨huS, s, hsS, hadj⟩
      refine Finset.mem_sdiff.2 ⟨huC, ?_⟩
      intro huXv
      rcases Finset.mem_map.1 huXv with ⟨c, hcX, hce⟩
      apply hsN
      refine Finset.mem_biUnion.2 ⟨c, hcX, Finset.mem_filter.2 ⟨hsS, ?_⟩⟩
      have hcu : c.1 = u := hce
      rwa [hcu]
    have hN'_le : (D.undirN S').card ≤ C.card - X.card := by
      calc (D.undirN S').card
          ≤ (C \ Xv).card := Finset.card_le_card hN'_sub
        _ = C.card - Xv.card := Finset.card_sdiff_of_subset hXv_sub
        _ = C.card - X.card := by rw [Finset.card_map]
    have hS'_card : S'.card = S.card - N.card := Finset.card_sdiff_of_subset hNS
    have hle := hS_max S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'_ind⟩)
    have hNS_card : N.card ≤ S.card := Finset.card_le_card hNS
    have hXC_card : X.card ≤ C.card := by
      calc X.card = Xv.card := (Finset.card_map _).symm
        _ ≤ C.card := Finset.card_le_card hXv_sub
    dsimp only [C, N] at hN'_le hS'_card hNS_card hXC_card
    omega
  obtain ⟨m, hm_inj, hm_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbrS).1 hHall
  have hm_S : ∀ c : {c : V // c ∈ C}, m c ∈ S := fun c => (Finset.mem_filter.1 (hm_mem c)).1
  have hm_adj : ∀ c : {c : V // c ∈ C}, D.adj c.1 (m c) ∨ D.adj (m c) c.1 :=
    fun c => (Finset.mem_filter.1 (hm_mem c)).2
  let mC : Finset V := Finset.univ.image m
  have hmC_sub : mC ⊆ S := by
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩
    exact hm_S c
  have hmC_card : mC.card = C.card := by
    rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_coe]
  let G_sub : Finset {c : V // c ∈ C} := Finset.univ.filter fun c => D.adj (m c) c.1
  let G : Finset V := G_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  let L : Finset V := C \ G
  let J : Finset V := S \ mC
  have hGC : G ⊆ C := by
    intro u hu
    rcases Finset.mem_map.1 hu with ⟨c, _, rfl⟩
    exact c.2
  have hJS : J ⊆ S := Finset.sdiff_subset
  have hcard_V : Fintype.card V + J.card = H.card + 2 * S.card := by
    have hdisj_SCH : Disjoint (S ∪ C) H := Finset.disjoint_sdiff
    have hunion_SCH : (S ∪ C) ∪ H = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hV_eq : Fintype.card V = S.card + C.card + H.card := by
      rw [← Finset.card_univ, ← hunion_SCH, Finset.card_union_of_disjoint hdisj_SCH,
        Finset.card_union_of_disjoint hdisj_SC]
    have hJ_card : J.card = S.card - C.card := by
      rw [Finset.card_sdiff_of_subset hmC_sub, hmC_card]
    have hCS_le : C.card ≤ S.card := by
      rw [← hmC_card]; exact Finset.card_le_card hmC_sub
    omega
  refine ⟨S, C, H, G, L, J, hS_ind, rfl, rfl, hGC, rfl, hJS, hH_ind, hcard_V, ?_⟩
  -- Localized trimming for any quasi-kernel `Q`
  intro Q hQ
  let L_sub : Finset {c : V // c ∈ C} := Finset.univ.filter fun c => ¬ D.adj (m c) c.1
  have hL_eq : L = L_sub.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext u
    simp only [L, G, G_sub, L_sub, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨huC, huG⟩
      refine ⟨⟨u, huC⟩, fun hadj => huG ⟨⟨u, huC⟩, hadj, rfl⟩, rfl⟩
    · rintro ⟨⟨u, huC⟩, hnadj, rfl⟩
      refine ⟨huC, ?_⟩
      rintro ⟨c, hadj, hce⟩
      have : c = ⟨u, huC⟩ := Subtype.ext hce
      exact hnadj (this ▸ hadj)
  let mL : Finset V := L_sub.image m
  have hmL_sub : mL ⊆ S := by
    intro s hs
    rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩
    exact hm_S c
  let Q₀ : Finset V := (Q \ S) ∪ (Q ∩ mL)
  let candY : Finset (Finset V) :=
    (Q ∩ (S \ mL)).powerset.filter fun Y => D.inN (Q₀ ∪ Y) = D.inN Q
  have hcandY_ne : candY.Nonempty := by
    refine ⟨Q ∩ (S \ mL), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl _), ?_⟩⟩
    congr 1
    ext v
    simp only [Q₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hvS : v ∈ S <;> by_cases hvmL : v ∈ mL
    · simp [hvS, hvmL]
    · simp [hvS, hvmL]
    · have : False := hvS (hmL_sub hvmL); exact this.elim
    · simp [hvS, hvmL]
  obtain ⟨Y, hY_mem, hY_min⟩ := candY.exists_min_image Finset.card hcandY_ne
  have hY_sub : Y ⊆ Q ∩ (S \ mL) := Finset.mem_powerset.1 (Finset.mem_filter.1 hY_mem).1
  have hY_inN : D.inN (Q₀ ∪ Y) = D.inN Q := (Finset.mem_filter.1 hY_mem).2
  let R : Finset V := Q₀ ∪ Y
  have hRQ : R ⊆ Q := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv0 | hvY
    · rcases Finset.mem_union.1 hv0 with hv1 | hv2
      · exact (Finset.mem_sdiff.1 hv1).1
      · exact (Finset.mem_inter.1 hv2).1
    · exact (Finset.mem_inter.1 (hY_sub hvY)).1
  have hQ₀_disj_Y : Disjoint Q₀ Y := by
    rw [Finset.disjoint_left]
    intro v hv0 hvY
    have hvS : v ∈ S := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hvY)).2).1
    have hvmL : v ∉ mL := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hvY)).2).2
    rcases Finset.mem_union.1 hv0 with hv1 | hv2
    · exact (Finset.mem_sdiff.1 hv1).2 hvS
    · exact hvmL (Finset.mem_inter.1 hv2).2
  -- Private predecessors for each `y ∈ Y`
  have hpriv : ∀ y ∈ Y, ∃ p : V, D.adj p y ∧ p ∉ D.inN (R.erase y) := by
    intro y hyY
    by_contra hno
    push Not at hno
    have hin_eq : D.inN (Q₀ ∪ Y.erase y) = D.inN Q := by
      apply Finset.Subset.antisymm
      · exact (D.inN_mono (Finset.union_subset_union_right (Finset.erase_subset y Y))).trans
          hY_inN.le
      · rw [← hY_inN]
        intro u hu
        rcases (D.mem_inN).1 hu with ⟨x, hxR, hux⟩
        by_cases hxy : x = y
        · subst hxy
          have h1 : u ∈ D.inN (R.erase x) := hno u hux
          have herase : R.erase x = Q₀ ∪ Y.erase x := by
            ext z
            simp only [R, Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hzx, hz0 | hzY⟩
              · exact Or.inl hz0
              · exact Or.inr ⟨hzx, hzY⟩
            · rintro (hz0 | ⟨hzx, hzY⟩)
              · refine ⟨fun h => Finset.disjoint_left.1 hQ₀_disj_Y (h ▸ hz0) hyY, Or.inl hz0⟩
              · exact ⟨hzx, Or.inr hzY⟩
          exact herase ▸ h1
        · refine (D.mem_inN).2 ⟨x, ?_, hux⟩
          rcases Finset.mem_union.1 hxR with hx0 | hxY
          · exact Finset.mem_union_left _ hx0
          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxy, hxY⟩)
    have hmem_er : Y.erase y ∈ candY := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset y Y).trans hY_sub), hin_eq⟩
    have hle := hY_min (Y.erase y) hmem_er
    have hlt : (Y.erase y).card < Y.card := Finset.card_erase_lt_of_mem hyY
    omega
  choose p hp_adj hp_priv using hpriv
  let pY : Finset V := Y.attach.image fun y => p y.1 y.2
  have hp_inj : Set.InjOn (fun y : {y : V // y ∈ Y} => p y.1 y.2) (Set.univ : Set {y // y ∈ Y}) := by
    intro y₁ _ y₂ _ heq
    dsimp only at heq
    by_contra hne
    have hy12 : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
    have hy₂_in : y₂.1 ∈ R.erase y₁.1 :=
      Finset.mem_erase.2 ⟨Ne.symm hy12, Finset.mem_union_right _ y₂.2⟩
    have : p y₁.1 y₁.2 ∈ D.inN (R.erase y₁.1) :=
      (D.mem_inN).2 ⟨y₂.1, hy₂_in, heq ▸ hp_adj y₂.1 y₂.2⟩
    exact hp_priv y₁.1 y₁.2 this
  have hpY_card : pY.card = Y.card := by
    rw [Finset.card_image_of_injOn (by intro a _ b _ h; exact hp_inj (Set.mem_univ a) (Set.mem_univ b) h),
      Finset.card_attach]
  let L_Q : Finset V := (L_sub.filter fun c => m c ∈ Q).map ⟨Subtype.val, Subtype.val_injective⟩
  have hLQ_card : L_Q.card = (Q ∩ mL).card := by
    rw [Finset.card_map]
    have himg : (L_sub.filter fun c => m c ∈ Q).image m = Q ∩ mL := by
      ext s
      simp only [mL, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨c, ⟨hcL, hmcQ⟩, rfl⟩
        exact ⟨hmcQ, c, hcL, rfl⟩
      · rintro ⟨hsQ, c, hcL, rfl⟩
        exact ⟨c, ⟨hcL, hsQ⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hm_inj]
  have hpY_sub : pY ⊆ C ∩ D.closedIn Q := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨⟨y, hyY⟩, _, rfl⟩
    have hyQ : y ∈ Q := (Finset.mem_inter.1 (hY_sub hyY)).1
    have hyS : y ∈ S := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hyY)).2).1
    have huS : p y hyY ∉ S := fun h => hS_ind (p y hyY) h y hyS (hp_adj y hyY)
    have huC : p y hyY ∈ C := D.mem_undirN.2 ⟨huS, y, hyS, Or.inl (hp_adj y hyY)⟩
    have hucl : p y hyY ∈ D.closedIn Q := (D.mem_closedIn).2 (Or.inr ⟨y, hyQ, hp_adj y hyY⟩)
    exact Finset.mem_inter.2 ⟨huC, hucl⟩
  have hLQ_sub : L_Q ⊆ C ∩ D.closedIn Q := by
    intro u hu
    rcases Finset.mem_map.1 hu with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    have hnot : ¬ D.adj (m c) c.1 := (Finset.mem_filter.1 hcL).2
    have hcm : D.adj c.1 (m c) := (hm_adj c).resolve_right hnot
    exact Finset.mem_inter.2 ⟨c.2, (D.mem_closedIn).2 (Or.inr ⟨m c, hmcQ, hcm⟩)⟩
  have hQC_sub : Q ∩ C ⊆ C ∩ D.closedIn Q := fun u hu =>
    Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hu).2, D.subset_closedIn Q (Finset.mem_inter.1 hu).1⟩
  have hdisj_QC_LQ : Disjoint (Q ∩ C) L_Q := by
    rw [Finset.disjoint_left]
    intro u huQC huLQ
    rcases Finset.mem_map.1 huLQ with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    have hcm : D.adj c.1 (m c) := (hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2
    exact hQ.1 c.1 (Finset.mem_inter.1 huQC).1 (m c) hmcQ hcm
  have hdisj_QC_pY : Disjoint (Q ∩ C) pY := by
    rw [Finset.disjoint_left]
    intro u huQC hupY
    rcases Finset.mem_image.1 hupY with ⟨⟨y, hyY⟩, _, rfl⟩
    exact hQ.1 (p y hyY) (Finset.mem_inter.1 huQC).1 y
      (Finset.mem_inter.1 (hY_sub hyY)).1 (hp_adj y hyY)
  have hdisj_LQ_pY : Disjoint L_Q pY := by
    rw [Finset.disjoint_left]
    intro u huLQ hupY
    rcases Finset.mem_map.1 huLQ with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    rcases Finset.mem_image.1 hupY with ⟨⟨y, hyY⟩, _, hpy⟩
    have hcm : D.adj c.1 (m c) := (hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2
    have hmc_mL : m c ∈ mL := Finset.mem_image.2 ⟨c, hcL, rfl⟩
    have hmc_ne_y : m c ≠ y := fun heq =>
      (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hyY)).2).2 (heq ▸ hmc_mL)
    have hmc_R : m c ∈ R.erase y := Finset.mem_erase.2
      ⟨hmc_ne_y, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hmcQ, hmc_mL⟩))⟩
    exact hp_priv y hyY ((D.mem_inN).2 ⟨m c, hmc_R, hpy.symm ▸ hcm⟩)
  have hsum_three : (Q ∩ C).card + (Q ∩ mL).card + Y.card ≤ (C ∩ D.closedIn Q).card := by
    rw [← hLQ_card, ← hpY_card, ← Finset.card_union_of_disjoint hdisj_QC_LQ,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj_QC_pY, hdisj_LQ_pY⟩)]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hQC_sub hLQ_sub) hpY_sub)
  have hQ_sdiff_S : Q \ S = (Q ∩ H) ∪ (Q ∩ C) := by
    ext v
    simp only [H, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ, true_and]
    by_cases hvS : v ∈ S <;> by_cases hvC : v ∈ C
    · exact ((Finset.disjoint_left.1 hdisj_SC) hvS hvC).elim
    · simp [hvS, hvC]
    · simp [hvS, hvC]
    · simp [hvS, hvC]
  have hdisj_QH_QC : Disjoint (Q ∩ H) (Q ∩ C) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv1).2).2
      (Finset.mem_union_right _ (Finset.mem_inter.1 hv2).2)
  have hdisj_QsS_QmL : Disjoint (Q \ S) (Q ∩ mL) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 hv1).2 (hmL_sub (Finset.mem_inter.1 hv2).2)
  have hR_card : R.card ≤ (Q ∩ H).card + (C ∩ D.closedIn Q).card := by
    have h1 : R.card = (Q ∩ H).card + (Q ∩ C).card + (Q ∩ mL).card + Y.card := by
      rw [Finset.card_union_of_disjoint hQ₀_disj_Y, Finset.card_union_of_disjoint hdisj_QsS_QmL,
        hQ_sdiff_S, Finset.card_union_of_disjoint hdisj_QH_QC]
    omega
  -- Add back vertices of `Q` not 2-absorbed by `R`
  let Z : Finset V := Q \ D.closedIn (D.closedIn R)
  let P : Finset V := R ∪ Z
  have hPQ : P ⊆ Q := Finset.union_subset hRQ Finset.sdiff_subset
  have hP_qk : D.IsQuasiKernel P := by
    refine ⟨D.isIndep_subset hQ.1 hPQ, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hvQ : v ∈ Q
    · by_cases hvR2 : v ∈ D.closedIn (D.closedIn R)
      · exact D.closedIn_mono (D.closedIn_mono Finset.subset_union_left) hvR2
      · exact D.subset_closedIn _ (D.subset_closedIn _
          (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hvQ, hvR2⟩)))
    · have hvQ2 : v ∈ D.closedIn (D.closedIn Q) := by rw [hQ.2]; exact Finset.mem_univ v
      have hvR2 : v ∈ D.closedIn (D.closedIn R) := by
        rcases (D.mem_closedIn).1 hvQ2 with hv1 | ⟨u, hu1, hvu⟩
        · rcases (D.mem_closedIn).1 hv1 with h | h
          · exact (hvQ h).elim
          · exact D.subset_closedIn _ (D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 h))
        · rcases (D.mem_closedIn).1 hu1 with huQ | huin
          · exact D.subset_closedIn _
              (D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 ⟨u, huQ, hvu⟩))
          · exact (D.mem_closedIn).2
              (Or.inr ⟨u, D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 huin), hvu⟩)
      exact D.closedIn_mono (D.closedIn_mono Finset.subset_union_left) hvR2
  -- Bound `|Z|` via three pairwise disjoint subsets of `S` avoided by `Z`
  let G_hit_sub : Finset {c : V // c ∈ C} := G_sub.filter fun c => c.1 ∈ D.closedIn Q
  let mG_hit : Finset V := G_hit_sub.image m
  let J_hit : Finset V := J.filter fun j => ∃ c ∈ D.closedIn Q, D.adj j c
  have hZ_sub_S : Z ⊆ S := by
    intro z hz
    have hzQ : z ∈ Q := (Finset.mem_sdiff.1 hz).1
    have hzR2 : z ∉ D.closedIn (D.closedIn R) := (Finset.mem_sdiff.1 hz).2
    by_contra hzS
    have hzR : z ∈ R := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hzQ, hzS⟩))
    exact hzR2 (D.subset_closedIn _ (D.subset_closedIn _ hzR))
  have hZ_disj_mL : Disjoint Z mL := by
    rw [Finset.disjoint_left]
    intro z hzZ hzmL
    have hzQ : z ∈ Q := (Finset.mem_sdiff.1 hzZ).1
    have hzR : z ∈ R := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hzQ, hzmL⟩))
    exact (Finset.mem_sdiff.1 hzZ).2 (D.subset_closedIn _ (D.subset_closedIn _ hzR))
  have hZ_disj_mG : Disjoint Z mG_hit := by
    rw [Finset.disjoint_left]
    intro z hzZ hzmG
    rcases Finset.mem_image.1 hzmG with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcG, hccl⟩
    have hmc_adj : D.adj (m c) c.1 := (Finset.mem_filter.1 hcG).2
    have hcR : c.1 ∈ D.closedIn R := by
      rcases (D.mem_closedIn).1 hccl with hcQ | hcin
      · have hcS : c.1 ∉ S := (D.mem_undirN.1 c.2).1
        exact D.subset_closedIn R
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcQ, hcS⟩)))
      · exact D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 hcin)
    exact (Finset.mem_sdiff.1 hzZ).2 ((D.mem_closedIn).2 (Or.inr ⟨c.1, hcR, hmc_adj⟩))
  have hZ_disj_Jhit : Disjoint Z J_hit := by
    rw [Finset.disjoint_left]
    intro z hzZ hzJ
    rcases Finset.mem_filter.1 hzJ with ⟨hzJ_mem, c, hccl, hzc⟩
    have hcR : c ∈ D.closedIn R := by
      rcases (D.mem_closedIn).1 hccl with hcQ | hcin
      · have hcS : c ∉ S := fun hcS_mem => hS_ind z (hJS hzJ_mem) c hcS_mem hzc
        exact D.subset_closedIn R
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hcQ, hcS⟩)))
      · exact D.inN_subset_closedIn R (hY_inN.symm ▸ (D.mem_inN).2 hcin)
    exact (Finset.mem_sdiff.1 hzZ).2 ((D.mem_closedIn).2 (Or.inr ⟨c, hcR, hzc⟩))
  have hdisj_mL_mG : Disjoint mL mG_hit := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.1 hs1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.1 hs2 with ⟨c₂, hc₂, heq⟩
    have hc12 : c₁ = c₂ := hm_inj heq.symm
    subst hc12
    exact (Finset.mem_filter.1 hc₁).2 (Finset.mem_filter.1 (Finset.mem_filter.1 hc₂).1).2
  have hdisj_mLmG_J : Disjoint (mL ∪ mG_hit) J_hit := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hsJ : s ∈ J := (Finset.mem_filter.1 hs2).1
    have hsmC : s ∉ mC := (Finset.mem_sdiff.1 hsJ).2
    rcases Finset.mem_union.1 hs1 with h | h
    · rcases Finset.mem_image.1 h with ⟨c, _, rfl⟩
      exact hsmC (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)
    · rcases Finset.mem_image.1 h with ⟨c, _, rfl⟩
      exact hsmC (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)
  have hsub_S : Z ∪ ((mL ∪ mG_hit) ∪ J_hit) ⊆ S := by
    refine Finset.union_subset hZ_sub_S (Finset.union_subset (Finset.union_subset hmL_sub ?_) ?_)
    · intro s hs
      rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩
      exact hm_S c
    · exact (Finset.filter_subset _ J).trans hJS
  have hdisj_Z_rest : Disjoint Z ((mL ∪ mG_hit) ∪ J_hit) :=
    Finset.disjoint_union_right.2
      ⟨Finset.disjoint_union_right.2 ⟨hZ_disj_mL, hZ_disj_mG⟩, hZ_disj_Jhit⟩
  have hZ_bound : Z.card + mL.card + mG_hit.card + J_hit.card ≤ S.card := by
    have h1 := Finset.card_le_card hsub_S
    rw [Finset.card_union_of_disjoint hdisj_Z_rest,
      Finset.card_union_of_disjoint hdisj_mLmG_J,
      Finset.card_union_of_disjoint hdisj_mL_mG] at h1
    omega
  have hmL_card : mL.card = L.card := by
    rw [Finset.card_image_of_injective _ hm_inj, hL_eq, Finset.card_map]
  have hmG_card : mG_hit.card = (G ∩ D.closedIn Q).card := by
    rw [Finset.card_image_of_injective _ hm_inj]
    have hmap : G_hit_sub.map ⟨Subtype.val, Subtype.val_injective⟩ = G ∩ D.closedIn Q := by
      ext u
      simp only [G_hit_sub, G, Finset.mem_map, Finset.mem_filter, Finset.mem_inter,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨c, ⟨hcG, hccl⟩, rfl⟩
        exact ⟨⟨c, hcG, rfl⟩, hccl⟩
      · rintro ⟨⟨c, hcG, rfl⟩, hccl⟩
        exact ⟨c, ⟨hcG, hccl⟩, rfl⟩
    rw [← hmap, Finset.card_map]
  have hC_split : (C ∩ D.closedIn Q).card = (G ∩ D.closedIn Q).card + (L ∩ D.closedIn Q).card := by
    have hunion : (G ∩ D.closedIn Q) ∪ (L ∩ D.closedIn Q) = C ∩ D.closedIn Q := by
      rw [← Finset.union_inter_distrib_right, Finset.union_sdiff_of_subset hGC]
    have hdisj : Disjoint (G ∩ D.closedIn Q) (L ∩ D.closedIn Q) :=
      Finset.disjoint_sdiff.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hL_split : L.card = (L ∩ D.closedIn Q).card + (L \ D.closedIn Q).card := by
    have hunion : (L ∩ D.closedIn Q) ∪ (L \ D.closedIn Q) = L := by
      ext u; by_cases h : u ∈ D.closedIn Q <;> simp [h]
    have hdisj : Disjoint (L ∩ D.closedIn Q) (L \ D.closedIn Q) :=
      Finset.disjoint_left.2 fun _ h1 h2 => (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    exact (congrArg Finset.card hunion).symm.trans (Finset.card_union_of_disjoint hdisj)
  have hP_le : P.card ≤ R.card + Z.card := Finset.card_union_le R Z
  refine ⟨P, hPQ, hP_qk, ?_⟩
  dsimp only [J_hit] at hZ_bound
  omega

/-- **Coverage-to-Cardinality Bridge on Sink-Free Digraphs:**
If a finite loopless sink-free digraph satisfies `HasCovGe D (1 / 2)`, then `2 * D.q2 ≤ |V|`. -/
theorem sinkFree_q2_le_half_of_hasCovGe_half (hSF : D.SinkFree)
    (hcov : D.HasCovGe (1 / 2 : ℝ)) :
    2 * D.q2 ≤ Fintype.card V := by
  obtain ⟨S, C, H, G, L, J, _, _, _, _, _, _, hH_ind, hcard_V, htrim⟩ := D.localized_trimming
  have hexit : ∀ j : V, ∃ u : V, D.adj j u := hSF
  choose t ht using hexit
  let f : V → ℝ := fun v => ((J.filter fun j => t j = v).card : ℝ)
  have hf : ∀ v : V, 0 ≤ f v := fun v => Nat.cast_nonneg _
  obtain ⟨Q, hQ, hQcov⟩ := hcov f hf
  obtain ⟨P, hPQ, hP_qk, hP_bound⟩ := htrim Q hQ
  have hsum_f : ∑ v : V, f v = (J.card : ℝ) := by
    have h1 : ∀ v : V, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v => by
      simp [f]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    have h2 : ∀ j ∈ J, ∑ v : V, (if t j = v then (1 : ℝ) else 0) = 1 := fun j _ => by
      simp
    rw [Finset.sum_congr rfl h2]
    simp
  have hsum_cl : ∑ v ∈ D.closedIn Q, f v = ((J.filter fun j => t j ∈ D.closedIn Q).card : ℝ) := by
    have h1 : ∀ v ∈ D.closedIn Q, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v _ => by
      simp [f]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ j ∈ J, (∑ v ∈ D.closedIn Q, if t j = v then (1 : ℝ) else 0) =
        if t j ∈ D.closedIn Q then (1 : ℝ) else 0 := fun j _ => by
      by_cases h : t j ∈ D.closedIn Q <;> simp [h]
    rw [Finset.sum_congr rfl h2, ← Finset.sum_filter]
    simp
  have hJ_sub : J.filter (fun j => t j ∈ D.closedIn Q) ⊆
      J.filter (fun j => ∃ c ∈ D.closedIn Q, D.adj j c) := fun j hj => by
    rcases Finset.mem_filter.1 hj with ⟨hjJ, htj⟩
    exact Finset.mem_filter.2 ⟨hjJ, t j, htj, ht j⟩
  have hJ_hit : J.card ≤ 2 * (J.filter fun j => ∃ c ∈ D.closedIn Q, D.adj j c).card := by
    rw [hsum_f, hsum_cl] at hQcov
    have hle1 : (J.card : ℝ) ≤ 2 * ((J.filter fun j => t j ∈ D.closedIn Q).card : ℝ) := by
      linarith
    have hle2 : J.card ≤ 2 * (J.filter fun j => t j ∈ D.closedIn Q).card := by
      exact_mod_cast hle1
    have hle3 := Finset.card_le_card hJ_sub
    omega
  have hQH_le : 2 * (Q ∩ H).card ≤ H.card :=
    hH_ind (Q ∩ H) Finset.inter_subset_right (D.isIndep_subset hQ.1 Finset.inter_subset_left)
  have h2P : 2 * P.card ≤ Fintype.card V := by omega
  exact (Nat.mul_le_mul_left 2 (D.q2_le_of_isQuasiKernel hP_qk)).trans h2P

end LocalizedTrimming

section QuadrupleEquivalence

/-- Private-source augmentation: attaching `c(v)` private sources pointing to each `v ∈ V` inside
a sink-free digraph `D`. -/
private def addSources {V : Type*} (D : Digraph V) (c : V → ℕ) :
    Digraph (V ⊕ (Σ v : V, Fin (c v))) where
  adj x y := match x, y with
    | Sum.inl u, Sum.inl v => D.adj u v
    | Sum.inr ⟨v, _⟩, Sum.inl u => u = v
    | _, Sum.inr _ => False
  loopless x := by
    cases x with
    | inl u => exact D.loopless u
    | inr s => exact id

private lemma addSources_sinkFree {V : Type*} (D : Digraph V) (c : V → ℕ) (hSF : D.SinkFree) :
    (addSources D c).SinkFree := by
  intro x
  cases x with
  | inl u =>
    obtain ⟨v, huv⟩ := hSF u
    exact ⟨Sum.inl v, huv⟩
  | inr s =>
    exact ⟨Sum.inl s.1, rfl⟩

/-- **Reverse Equivalence:**
If every finite sink-free digraph satisfies `2 * q_2 ≤ n`, then every finite sink-free digraph
satisfies `HasCovGe (1 / 2)`. -/
theorem sinkFree_hasCovGe_half_of_forall_q2
    (hES : ∀ (m : ℕ) (G : Digraph (Fin m)), G.SinkFree → 2 * G.q2 ≤ m)
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (hSF : D.SinkFree) :
    D.HasCovGe (1 / 2 : ℝ) := by
  intro f hf
  let qks : Finset (Finset V) := Finset.univ.filter D.IsQuasiKernel
  obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
  have hqks_ne : qks.Nonempty := ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
  obtain ⟨Qmax, hQmax_mem, hQmax⟩ :=
    qks.exists_max_image (fun Q => ∑ v ∈ D.closedIn Q, f v) hqks_ne
  have hQmax_qk : D.IsQuasiKernel Qmax := (Finset.mem_filter.1 hQmax_mem).2
  refine ⟨Qmax, hQmax_qk, ?_⟩
  by_contra hlt
  push Not at hlt
  set S_f : ℝ := ∑ v : V, f v
  set M : ℝ := ∑ v ∈ D.closedIn Qmax, f v
  have hε : 0 < S_f - 2 * M := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (Fintype.card V : ℝ)) / (S_f - 2 * M))
  let c : V → ℕ := fun v => Nat.floor ((K : ℝ) * f v)
  let Daug := addSources D c
  let N : ℕ := Fintype.card (V ⊕ (Σ v : V, Fin (c v)))
  let e : Fin N ≃ V ⊕ (Σ v : V, Fin (c v)) := (Fintype.equivFin _).symm
  have haug_sf : (Daug.comap e).SinkFree :=
    (Daug.comap_sinkFree e).2 (addSources_sinkFree D c hSF)
  have hq2_le : 2 * Daug.q2 ≤ N := by
    rw [← Daug.comap_q2 e]
    exact hES N (Daug.comap e) haug_sf
  obtain ⟨Qaug, hQaug, hQaug_card⟩ := Daug.exists_isQuasiKernel_card_eq_q2
  have h2Qaug : 2 * Qaug.card ≤ N := by omega
  let Q : Finset V := Finset.univ.filter fun v => Sum.inl v ∈ Qaug
  have hQ_ind : D.IsIndep Q := fun u hu v hv huv =>
    hQaug.1 (Sum.inl u) (Finset.mem_filter.1 hu).2 (Sum.inl v) (Finset.mem_filter.1 hv).2 huv
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    have hu : Sum.inl u ∈ Daug.closedIn (Daug.closedIn Qaug) := by
      rw [hQaug.2]; exact Finset.mem_univ _
    rcases (Daug.mem_closedIn).1 hu with h1 | ⟨y, hy, huy⟩
    · rcases (Daug.mem_closedIn).1 h1 with huQ | ⟨y, hyQ, huy⟩
      · exact D.subset_closedIn _ (D.subset_closedIn _
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, huQ⟩))
      · cases y with
        | inl v =>
          exact D.subset_closedIn _ ((D.mem_closedIn).2
            (Or.inr ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hyQ⟩, huy⟩))
        | inr s => exact huy.elim
    · cases y with
      | inl v =>
        rcases (Daug.mem_closedIn).1 hy with hvQ | ⟨z, hzQ, hvz⟩
        · exact D.subset_closedIn _ ((D.mem_closedIn).2
            (Or.inr ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hvQ⟩, huy⟩))
        · cases z with
          | inl w =>
            exact (D.mem_closedIn).2 (Or.inr
              ⟨v, (D.mem_closedIn).2
                (Or.inr ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hzQ⟩, hvz⟩), huy⟩)
          | inr s => exact hvz.elim
      | inr s => exact huy.elim
  -- Every private source attached to `v ∉ D.closedIn Q` must belong to `Qaug`
  let missed : Finset (V ⊕ (Σ v : V, Fin (c v))) :=
    ((Finset.univ \ D.closedIn Q).sigma fun v => (Finset.univ : Finset (Fin (c v)))).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hmissed_sub : missed ⊆ Qaug := by
    intro x hx
    rcases Finset.mem_map.1 hx with ⟨⟨v, r⟩, hvr, rfl⟩
    have hv_not : v ∉ D.closedIn Q := (Finset.mem_sdiff.1 (Finset.mem_sigma.1 hvr).1).2
    have hmem2 : Sum.inr ⟨v, r⟩ ∈ Daug.closedIn (Daug.closedIn Qaug) := by
      rw [hQaug.2]; exact Finset.mem_univ _
    rcases (Daug.mem_closedIn).1 hmem2 with h1 | ⟨y, hy, hxy⟩
    · rcases (Daug.mem_closedIn).1 h1 with hQmem | ⟨y, hyQ, hxy⟩
      · exact hQmem
      · cases y with
        | inl u =>
          dsimp only [Daug, addSources] at hxy
          subst hxy
          exact (hv_not (D.subset_closedIn Q (Finset.mem_filter.2 ⟨Finset.mem_univ u, hyQ⟩))).elim
        | inr s => exact hxy.elim
    · cases y with
      | inl u =>
        dsimp only [Daug, addSources] at hxy
        subst hxy
        rcases (Daug.mem_closedIn).1 hy with huQ | ⟨z, hzQ, huz⟩
        · exact (hv_not (D.subset_closedIn Q (Finset.mem_filter.2 ⟨Finset.mem_univ u, huQ⟩))).elim
        · cases z with
          | inl w =>
            exact (hv_not ((D.mem_closedIn).2
              (Or.inr ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hzQ⟩, huz⟩))).elim
          | inr s => exact huz.elim
      | inr s => exact hxy.elim
  have hmissed_card : missed.card = ∑ v ∈ Finset.univ \ D.closedIn Q, c v := by
    rw [Finset.card_map, Finset.card_sigma]
    simp
  have hN_eq : N = Fintype.card V + ∑ v : V, c v := by
    dsimp only [N]
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp
  have hC_split : ∑ v : V, c v =
      (∑ v ∈ D.closedIn Q, c v) + ∑ v ∈ Finset.univ \ D.closedIn Q, c v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hC_le_nat : ∑ v : V, c v ≤ Fintype.card V + 2 * ∑ v ∈ D.closedIn Q, c v := by
    have hle1 : ∑ v ∈ Finset.univ \ D.closedIn Q, c v ≤ Qaug.card := by
      rw [← hmissed_card]; exact Finset.card_le_card hmissed_sub
    omega
  have hC_le_real : ∑ v : V, (c v : ℝ) ≤ (Fintype.card V : ℝ) +
      2 * ∑ v ∈ D.closedIn Q, (c v : ℝ) := by
    exact_mod_cast hC_le_nat
  have hC_ge_real : (K : ℝ) * S_f - (Fintype.card V : ℝ) ≤ ∑ v : V, (c v : ℝ) := by
    have h1 : ∀ v : V, (K : ℝ) * f v - 1 ≤ (c v : ℝ) := fun v => by
      have := Nat.lt_floor_add_one ((K : ℝ) * f v)
      linarith
    have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 v
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    exact hsum
  have hQ_cl_le : ∑ v ∈ D.closedIn Q, (c v : ℝ) ≤ (K : ℝ) * M := by
    have h1 : ∑ v ∈ D.closedIn Q, (c v : ℝ) ≤ ∑ v ∈ D.closedIn Q, (K : ℝ) * f v :=
      Finset.sum_le_sum fun v _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hf v))
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ v ∈ D.closedIn Q, f v ≤ M :=
      hQmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ_qk⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K))
  have hK_bound : (K : ℝ) * (S_f - 2 * M) ≤ 2 * (Fintype.card V : ℝ) := by linarith
  have hK_gt : 2 * (Fintype.card V : ℝ) < (K : ℝ) * (S_f - 2 * M) :=
    (div_lt_iff₀ hε).1 hK
  linarith

/-- **Localized Trimming Universal Equivalence:**
`2 * q_2(D) ≤ n` holds for all finite sink-free digraphs if and only if `HasCovGe D (1 / 2)` holds
for all finite sink-free digraphs. -/
theorem sinkFree_hasCovGe_half_iff_q2_le_half :
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n) ↔
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → D.HasCovGe (1 / 2 : ℝ)) := by
  constructor
  · intro h n D hSF
    exact sinkFree_hasCovGe_half_of_forall_q2 h D hSF
  · intro h n D hSF
    simpa using D.sinkFree_q2_le_half_of_hasCovGe_half hSF (h n D hSF)

/-- Decomposition of a non-prime digraph via a proper nontrivial module into a strictly smaller
lexicographic substitution `B[H]`. -/
private lemma hasHalfCovGe_half_of_properNontrivialModule {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) {M : Finset V} (hM : D.IsProperNontrivialModule M)
    (hsmaller : ∀ (m : ℕ), m < Fintype.card V → ∀ (G : Digraph (Fin m)),
      G.HasHalfCovGe (1 / 2 : ℝ)) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  rcases hM with ⟨hMod, hM2, hMlt⟩
  have hMne : M.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨u₀, hu₀⟩ := hMne
  let ι : Type := Option {w : V // w ∉ M}
  let α : ι → Type := fun i => match i with
    | none => {u : V // u ∈ M}
    | some _ => PUnit
  let _ : ∀ i : ι, Fintype (α i) := fun i => match i with
    | none => inferInstanceAs (Fintype {u : V // u ∈ M})
    | some _ => inferInstanceAs (Fintype PUnit)
  let _ : ∀ i : ι, DecidableEq (α i) := fun i => match i with
    | none => inferInstanceAs (DecidableEq {u : V // u ∈ M})
    | some _ => inferInstanceAs (DecidableEq PUnit)
  have _ : ∀ i : ι, Nonempty (α i) := fun i => by
    cases i with
    | none => exact ⟨⟨u₀, hu₀⟩⟩
    | some _ => exact ⟨PUnit.unit⟩
  let B : Digraph ι :=
    { adj := fun i j => match i, j with
        | none, none => False
        | none, some w => D.adj u₀ w.1
        | some w, none => D.adj w.1 u₀
        | some w₁, some w₂ => D.adj w₁.1 w₂.1
      loopless := fun i => by
        cases i with
        | none => exact id
        | some w => exact D.loopless w.1 }
  let H : ∀ i : ι, Digraph (α i) := fun i => match i with
    | none => D.induce M
    | some _ => Digraph.empty PUnit
  let e : (Σ i : ι, α i) ≃ V :=
    { toFun := fun x => match x with
        | ⟨none, u⟩ => u.1
        | ⟨some w, _⟩ => w.1
      invFun := fun v => if hv : v ∈ M then ⟨none, ⟨v, hv⟩⟩ else ⟨some ⟨v, hv⟩, PUnit.unit⟩
      left_inv := fun x => by
        cases x with
        | mk i a =>
          cases i with
          | none => simp [a.2]
          | some w =>
            cases a
            simp [w.2]
      right_inv := fun v => by
        by_cases hv : v ∈ M <;> simp [hv] }
  have hcomap : B.lex H = D.comap e := by
    apply Digraph.ext
    intro x y
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    cases i with
    | none =>
      cases j with
      | none =>
        simp [lex, comap, B, H, induce, e]
      | some w =>
        dsimp only [lex, comap, B, e]
        constructor
        · rintro (h | ⟨heq, _⟩)
          · exact (hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.1 h
          · cases heq
        · intro h
          exact Or.inl ((hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.2 h)
    | some w₁ =>
      cases j with
      | none =>
        dsimp only [lex, comap, B, e]
        constructor
        · rintro (h | ⟨heq, _⟩)
          · exact (hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.1 h
          · cases heq
        · intro h
          exact Or.inl ((hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.2 h)
      | some w₂ =>
        cases a; cases b
        simp only [lex, comap, B, H, empty, e]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact h
          · exact h.elim
        · intro h
          exact Or.inl h
  have hι_lt : Fintype.card ι < Fintype.card V := by
    have hcard_notM : Fintype.card {w : V // w ∉ M} = Fintype.card V - M.card := by
      have h1 : (Finset.univ \ M).card = Fintype.card V - M.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
      rw [← h1]
      have h2 : Fintype.card {w : V // w ∉ M} = (Finset.univ.filter fun w : V => w ∉ M).card :=
        Fintype.card_subtype _
      rw [h2]
      congr 1
      ext w
      simp
    have hcard_opt : Fintype.card ι = Fintype.card {w : V // w ∉ M} + 1 := Fintype.card_option
    omega
  have hB_half : B.HasHalfCovGe (1 / 2 : ℝ) := by
    let eB : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    exact (B.comap_hasHalfCovGe eB).1 (hsmaller (Fintype.card ι) hι_lt (B.comap eB))
  have hH_half : ∀ i : ι, (H i).HasHalfCovGe (1 / 2 : ℝ) := fun i => by
    cases i with
    | none =>
      have hcard_M : Fintype.card (α none) < Fintype.card V := by
        simpa [α] using hMlt
      let eM : Fin (Fintype.card (α none)) ≃ α none := (Fintype.equivFin (α none)).symm
      exact ((H none).comap_hasHalfCovGe eM).1
        (hsmaller (Fintype.card (α none)) hcard_M ((H none).comap eM))
    | some w =>
      have hcard_1 : Fintype.card (α (some w)) < Fintype.card V := by
        have : Fintype.card (α (some w)) = 1 := by simp [α]
        omega
      let e1 : Fin (Fintype.card (α (some w))) ≃ α (some w) := (Fintype.equivFin _).symm
      exact ((H (some w)).comap_hasHalfCovGe e1).1
        (hsmaller (Fintype.card (α (some w))) hcard_1 ((H (some w)).comap e1))
  have hlex_half : (B.lex H).HasHalfCovGe (1 / 2 : ℝ) := lex_hasHalfCovGe_half B H hB_half hH_half
  rw [hcomap] at hlex_half
  exact (D.comap_hasHalfCovGe e).1 hlex_half

/-- **Quadruple Universal Strong-Prime Equivalence:**
The following four universal assertions over all finite loopless digraphs are equivalent:
1. **(SF-Q2):** `2 * q_2(D) ≤ |V(D)|` for every finite sink-free digraph `D`;
2. **(COV-SC):** `HasCovGe D (1 / 2)` for every finite **strongly connected** digraph `D`;
3. **(HS-ALL):** `HasHalfCovGe D (1 / 2)` for every finite digraph `D` (sinks allowed);
4. **(HS-SP):** `HasHalfCovGe D (1 / 2)` for every finite **strongly connected prime** digraph `D`. -/
theorem quadruple_universal_strong_prime_equivalence :
    let SF_Q2 := ∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n
    let COV_SC := ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsStronglyConnected → D.HasCovGe (1 / 2 : ℝ)
    let HS_ALL := ∀ (n : ℕ) (D : Digraph (Fin n)), D.HasHalfCovGe (1 / 2 : ℝ)
    let HS_SP := ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2 : ℝ)
    (SF_Q2 ↔ COV_SC) ∧ (COV_SC ↔ HS_ALL) ∧ (HS_ALL ↔ HS_SP) := by
  intro SF_Q2 COV_SC HS_ALL HS_SP
  have hSF_to_HS : SF_Q2 → HS_ALL := by
    intro hSF n D
    apply hasHalfCovGe_of_forall_blowup_cov D
    intro k hk
    let G := D.prodLex (rotTournament k)
    have hGSF : G.SinkFree := prodLex_sinkFree_of_right D (rotTournament_sinkFree hk)
    exact sinkFree_hasCovGe_half_of_forall_q2 hSF G hGSF
  have hHS_to_SP : HS_ALL → HS_SP := fun h n D _ _ => h n D
  have hSP_to_HS : HS_SP → HS_ALL := by
    intro hSP n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D
      by_cases hstrong : D.IsStronglyConnected
      · by_cases hprime : D.IsPrime
        · exact hSP n D hstrong hprime
        · rw [IsPrime] at hprime
          push Not at hprime
          obtain ⟨M, hM⟩ := hprime
          exact hasHalfCovGe_half_of_properNontrivialModule D hM
            (fun m hm G => ih m (by simpa using hm) G)
      · obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hstrong
        have hC_half : (D.induce C).HasHalfCovGe (1 / 2 : ℝ) := by
          let eC : Fin C.card ≃ {v : Fin n // v ∈ C} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
          exact ((D.induce C).comap_hasHalfCovGe eC).1
            (ih C.card (by simpa using hClt) ((D.induce C).comap eC))
        have hR_half : ∀ X : Finset (Fin n), X ⊆ Finset.univ \ C →
            (D.induce X).HasHalfCovGe (1 / 2 : ℝ) := by
          intro X hX
          have hXlt : X.card < n := by
            have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
              Fintype.card_fin] at hle
            have hCpos : 0 < C.card := hCne.card_pos
            have hClt' : C.card < n := by simpa using hClt
            omega
          let eX : Fin X.card ≃ {v : Fin n // v ∈ X} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
          exact ((D.induce X).comap_hasHalfCovGe eX).1 (ih X.card hXlt ((D.induce X).comap eX))
        exact D.outClosed_condensation_halfCov hCout (by norm_num) hC_half hR_half
  have hHS_to_COV : HS_ALL → COV_SC := fun h n D _ => D.hasCovGe_of_hasHalfCovGe (h n D)
  have hCOV_to_SF : COV_SC → SF_Q2 := by
    intro hCOV
    have hCOV_all : ∀ (n : ℕ) (D : Digraph (Fin n)), D.HasCovGe (1 / 2 : ℝ) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro D
        by_cases hstrong : D.IsStronglyConnected
        · exact hCOV n D hstrong
        · obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hstrong
          have hC_cov : (D.induce C).HasCovGe (1 / 2 : ℝ) := by
            let eC : Fin C.card ≃ {v : Fin n // v ∈ C} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
            exact ((D.induce C).comap_hasCovGe eC).1
              (ih C.card (by simpa using hClt) ((D.induce C).comap eC))
          have hR_cov : ∀ X : Finset (Fin n), X ⊆ Finset.univ \ C →
              (D.induce X).HasCovGe (1 / 2 : ℝ) := by
            intro X hX
            have hXlt : X.card < n := by
              have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
                Fintype.card_fin] at hle
              have hCpos : 0 < C.card := hCne.card_pos
              have hClt' : C.card < n := by simpa using hClt
              omega
            let eX : Fin X.card ≃ {v : Fin n // v ∈ X} :=
              (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
            exact ((D.induce X).comap_hasCovGe eX).1 (ih X.card hXlt ((D.induce X).comap eX))
          exact D.outClosed_condensation_cov hCout (by norm_num) hC_cov hR_cov
    intro n D hSF
    simpa using D.sinkFree_q2_le_half_of_hasCovGe_half hSF (hCOV_all n D)
  exact ⟨⟨fun h => hHS_to_COV (hSF_to_HS h), hCOV_to_SF⟩,
    ⟨fun h => hSF_to_HS (hCOV_to_SF h), hHS_to_COV⟩,
    ⟨hHS_to_SP, hSP_to_HS⟩⟩

end QuadrupleEquivalence

/-! ### Strong-Prime `(2n + 6)` Extension Gadget -/

section PrimeExtension

/-- Vertex type of the `2n + 6` strong-prime extension `D*`:
- `Sum.inl (Sum.inl v)` = old vertex `v ∈ V`,
- `Sum.inl (Sum.inr ())` = twin `p` of `x₀`,
- `Sum.inr (Sum.inl 0..3)` = gadget `{a, b, c, e}`,
- `Sum.inr (Sum.inr i)` = private predecessor `s_i` for `i ∈ V ⊕ Unit`. -/
abbrev PrimeExtV (V : Type*) := (V ⊕ Unit) ⊕ Fin 4 ⊕ (V ⊕ Unit)

private def primeCoreProj {V : Type*} (x₀ : V) : V ⊕ Unit → V
  | Sum.inl v => v
  | Sum.inr () => x₀

/-- The `2n + 6` strong-prime extension digraph `D*` of `D` anchored at `x₀ ∈ V`. -/
def primeExt {V : Type*} (D : Digraph V) (x₀ : V) : Digraph (PrimeExtV V) where
  adj x y := match x, y with
    | Sum.inl i, Sum.inl j => D.adj (primeCoreProj x₀ i) (primeCoreProj x₀ j)
    | Sum.inl i, Sum.inr (Sum.inl k) => i = Sum.inr () ∧ k = 0
    | Sum.inr (Sum.inl k₁), Sum.inr (Sum.inl k₂) =>
        (k₁ = 0 ∧ (k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3)) ∨ (k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 3)
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inr _) => k = 3
    | Sum.inr (Sum.inr i), Sum.inl j => i = j
    | _, _ => False
  loopless x := by
    cases x with
    | inl i => exact D.loopless (primeCoreProj x₀ i)
    | inr r =>
      cases r with
      | inl k => fin_cases k <;> simp
      | inr i => exact id

lemma primeExt_card {V : Type*} [Fintype V] :
    Fintype.card (PrimeExtV V) = 2 * Fintype.card V + 6 := by
  simp only [PrimeExtV, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

lemma primeExt_isOriented {V : Type*} (D : Digraph V) (x₀ : V)
    (hori : D.IsOriented) : (primeExt D x₀).IsOriented := by
  intro x y hxy hyx
  rcases x with i | (k₁ | i) <;> rcases y with j | (k₂ | j)
  · exact hori _ _ hxy hyx
  · exact hyx
  · exact hxy
  · exact hxy
  · fin_cases k₁ <;> fin_cases k₂ <;> simp [primeExt] at hxy hyx
  · exact hyx
  · exact hyx
  · exact hxy
  · exact hxy

lemma primeExt_isStronglyConnected {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (x₀ : V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) :
    (primeExt D x₀).IsStronglyConnected := by
  let D' := primeExt D x₀
  let p : PrimeExtV V := Sum.inl (Sum.inr ())
  let a : PrimeExtV V := Sum.inr (Sum.inl 0)
  let b : PrimeExtV V := Sum.inr (Sum.inl 1)
  let c : PrimeExtV V := Sum.inr (Sum.inl 2)
  let e : PrimeExtV V := Sum.inr (Sum.inl 3)
  have hex_pred : ∃ y₂ : V, D.adj y₂ x₀ := by
    have hex_ne : ∃ z : V, z ≠ x₀ := by
      by_contra hnone; push Not at hnone
      have hsub : (Finset.univ : Finset V) ⊆ {x₀} := fun z _ => Finset.mem_singleton.mpr (hnone z)
      have := Finset.card_le_card hsub; rw [Finset.card_univ, Finset.card_singleton] at this; omega
    rcases hex_ne with ⟨z, hzx⟩
    have hr := hstrong z x₀
    cases hr with
    | refl => exact False.elim (hzx rfl)
    | tail _ hyx => exact ⟨_, hyx⟩
  rcases hex_pred with ⟨y₂, hy₂⟩
  have hlift : ∀ u v : V, D.Reaches u v →
      D'.Reaches (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ huv ih => exact Relation.ReflTransGen.tail ih huv
  have hp_to_all : ∀ x : PrimeExtV V, D'.Reaches p x := by
    have hpa : D'.Reaches p a := Relation.ReflTransGen.single ⟨rfl, rfl⟩
    have hae : D'.Reaches a e := Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    have hpe : D'.Reaches p e := hpa.trans hae
    intro x
    rcases x with i | (k | i)
    · exact (hpe.trans (Relation.ReflTransGen.single (b := Sum.inr (Sum.inr i)) rfl)).trans
        (Relation.ReflTransGen.single rfl)
    · fin_cases k
      · exact hpa
      · exact hpa.trans (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩))
      · exact hpa.trans (Relation.ReflTransGen.single (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩))
      · exact hpe
    · exact hpe.trans (Relation.ReflTransGen.single rfl)
  have hall_to_p : ∀ x : PrimeExtV V, D'.Reaches x p := by
    have hcore_to_p : ∀ i : V ⊕ Unit, D'.Reaches (Sum.inl i) p := by
      intro i
      cases i with
      | inr u => cases u; exact Relation.ReflTransGen.refl
      | inl v =>
        exact (hlift v y₂ (hstrong v y₂)).trans (Relation.ReflTransGen.single hy₂)
    have he_to_p : D'.Reaches e p :=
      (Relation.ReflTransGen.single (r := D'.adj) (a := e) (b := Sum.inr (Sum.inr (Sum.inr ()))) rfl).trans
        (Relation.ReflTransGen.single (r := D'.adj) (a := Sum.inr (Sum.inr (Sum.inr ()))) (b := p) rfl)
    intro x
    rcases x with i | (k | i)
    · exact hcore_to_p i
    · fin_cases k
      · exact (Relation.ReflTransGen.single (b := e) (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)).trans he_to_p
      · exact (Relation.ReflTransGen.single (b := c) (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans
          ((Relation.ReflTransGen.single (b := e) (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans he_to_p)
      · exact (Relation.ReflTransGen.single (b := e) (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans he_to_p
      · exact he_to_p
    · exact (Relation.ReflTransGen.single (r := D'.adj) (a := Sum.inr (Sum.inr i)) (b := Sum.inl i) rfl).trans
        (hcore_to_p i)
  intro u v
  exact (hall_to_p u).trans (hp_to_all v)

lemma primeExt_isPrime {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (x₀ : V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) :
    (primeExt D x₀).IsPrime := by
  let D' := primeExt D x₀
  have hstr' : D'.IsStronglyConnected := primeExt_isStronglyConnected D x₀ hcard2 hstrong
  intro M ⟨hMod, hM2, hMlt⟩
  have hex_win : ∃ w : PrimeExtV V, w ∉ M ∧ ∀ x ∈ M, D'.adj w x := by
    obtain ⟨u, huM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
    have hex_out : ∃ z : PrimeExtV V, z ∉ M := by
      by_contra hnone; push Not at hnone
      have hEq : M = Finset.univ := Finset.eq_univ_iff_forall.mpr hnone
      rw [hEq, Finset.card_univ] at hMlt; omega
    rcases hex_out with ⟨z, hzNotM⟩
    have hr := hstr' z u
    have hstep : ∀ a b : PrimeExtV V, D'.Reaches a b → a ∉ M → b ∈ M →
        ∃ w ∉ M, ∃ m ∈ M, D'.adj w m := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact False.elim (ha hb)
      | @head x y hxy _ ih =>
        intro hx hb
        by_cases hy : y ∈ M
        · exact ⟨x, hx, y, hy, hxy⟩
        · exact ih hy hb
    obtain ⟨w, hwNotM, m, hmM, hwm⟩ := hstep z u hr hzNotM huM
    exact ⟨w, hwNotM, fun x hxM => (hMod m hmM x hxM w hwNotM).2.mp hwm⟩
  rcases hex_win with ⟨w_in, hw_in_notM, hw_in_all⟩
  have hex_other : ∀ x ∈ M, ∃ y ∈ M, y ≠ x := fun x hx => by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
    by_cases hax : a = x
    · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
    · exact ⟨a, ha, hax⟩
  let a : PrimeExtV V := Sum.inr (Sum.inl 0)
  let b : PrimeExtV V := Sum.inr (Sum.inl 1)
  let c : PrimeExtV V := Sum.inr (Sum.inl 2)
  let e : PrimeExtV V := Sum.inr (Sum.inl 3)
  let p : PrimeExtV V := Sum.inl (Sum.inr ())
  have hno_s : ∀ i : V ⊕ Unit, Sum.inr (Sum.inr i) ∉ M := by
    intro i hsiM
    have hwin_eq : w_in = e := by
      have h := hw_in_all (Sum.inr (Sum.inr i)) hsiM
      rcases w_in with j | (k | j)
      · exact False.elim h
      · dsimp only [D', primeExt] at h; subst h; rfl
      · exact False.elim h
    have hall_s : ∀ x ∈ M, ∃ j : V ⊕ Unit, x = Sum.inr (Sum.inr j) := by
      intro x hxM
      have h := hw_in_all x hxM; rw [hwin_eq] at h
      rcases x with j | (k | j)
      · exact False.elim h
      · fin_cases k <;> simp [D', primeExt, e] at h
      · exact ⟨j, rfl⟩
    obtain ⟨v, hvM, hvs⟩ := hex_other _ hsiM
    obtain ⟨j, rfl⟩ := hall_s v hvM
    have hij : i ≠ j := fun h => hvs (congrArg (fun t => Sum.inr (Sum.inr t)) h.symm)
    have hi_notM : Sum.inl i ∉ M := fun h => by rcases hall_s _ h with ⟨_, hc⟩; cases hc
    have hsj_i : D'.adj (Sum.inr (Sum.inr j)) (Sum.inl i) :=
      (hMod (Sum.inr (Sum.inr i)) hsiM (Sum.inr (Sum.inr j)) hvM (Sum.inl i) hi_notM).1.mp rfl
    exact hij hsj_i.symm
  have hno_e : e ∉ M := by
    intro heM
    obtain ⟨v, hvM, hve⟩ := hex_other e heM
    have hsp_notM : Sum.inr (Sum.inr (Sum.inr ())) ∉ M := hno_s (Sum.inr ())
    have hv_sp : D'.adj v (Sum.inr (Sum.inr (Sum.inr ()))) :=
      (hMod e heM v hvM _ hsp_notM).1.mp rfl
    rcases v with j | (k | j)
    · exact hv_sp
    · dsimp only [D', primeExt] at hv_sp; subst hv_sp; exact hve rfl
    · exact hv_sp
  have hno_a : a ∉ M := by
    intro haM
    have hwin_eq : w_in = p := by
      have h := hw_in_all a haM
      rcases w_in with j | (k | j)
      · dsimp only [D', primeExt, a] at h; rw [h.1]
      · fin_cases k <;> simp [D', primeExt, a] at h
      · exact False.elim h
    obtain ⟨v, hvM, hva⟩ := hex_other a haM
    have hpv : D'.adj p v := hwin_eq ▸ hw_in_all v hvM
    have hve : D'.adj v e := (hMod a haM v hvM e hno_e).1.mp (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
    rcases v with j | (k | j)
    · simp [D', primeExt, e] at hve
    · dsimp only [D', primeExt, p] at hpv; rw [hpv.2] at hva; exact hva rfl
    · exact hpv
  have hno_b : b ∉ M := by
    intro hbM
    obtain ⟨v, hvM, hvb⟩ := hex_other b hbM
    have hav : D'.adj a v := (hMod b hbM v hvM a hno_a).2.mp (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hvc : v = c := by
      rcases v with j | (k | j)
      · exact False.elim hav
      · fin_cases k
        · exact False.elim (by simp [D', primeExt, a] at hav)
        · exact False.elim (hvb rfl)
        · rfl
        · exact False.elim (hno_e hvM)
      · exact False.elim (by simp [D', primeExt, a] at hav)
    have hbe : D'.adj b e := (hMod c (hvc ▸ hvM) b hbM e hno_e).1.mp (Or.inr (Or.inr ⟨rfl, rfl⟩))
    simp [D', primeExt, b, e] at hbe
  have hno_c : c ∉ M := by
    intro hcM
    obtain ⟨v, hvM, hvc⟩ := hex_other c hcM
    have hve : D'.adj v e := (hMod c hcM v hvM e hno_e).1.mp (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases v with j | (k | j)
    · simp [D', primeExt, e] at hve
    · fin_cases k
      · exact hno_a hvM
      · exact False.elim (by simp [D', primeExt, e] at hve)
      · exact hvc rfl
      · exact hno_e hvM
    · exact hve
  obtain ⟨u, huM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
  have hu_core : ∃ i : V ⊕ Unit, u = Sum.inl i := by
    rcases u with i | (k | i)
    · exact ⟨i, rfl⟩
    · fin_cases k
      · exact False.elim (hno_a huM)
      · exact False.elim (hno_b huM)
      · exact False.elim (hno_c huM)
      · exact False.elim (hno_e huM)
    · exact False.elim (hno_s i huM)
  rcases hu_core with ⟨i, rfl⟩
  obtain ⟨v, hvM, hvu⟩ := hex_other (Sum.inl i) huM
  have hsi_v : D'.adj (Sum.inr (Sum.inr i)) v :=
    (hMod (Sum.inl i) huM v hvM (Sum.inr (Sum.inr i)) (hno_s i)).2.mp rfl
  rcases v with j | (k | j)
  · dsimp only [D', primeExt] at hsi_v; exact hvu (congrArg Sum.inl hsi_v.symm)
  · exact hsi_v
  · exact hsi_v

/-- **Strong-Prime `(2n + 6)` Extension Lemma:**
For EVERY strongly connected digraph `D` (`|V| ≥ 2`), `x₀ ∈ V`, nonnegative `f : V → ℝ`, and `λ ≥ 0`,
extending `f` by zero onto `primeExt D x₀` (`2n + 6` vertices, strongly connected, prime, and
oriented whenever `D` is oriented) preserves the exact maximum of `f(I(Q)) + λ * f(Q)` over
quasi-kernels. -/
theorem prime_extension_lemma {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (x₀ : V) (hcard2 : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected)
    (f : V → ℝ) (hf : ∀ v : V, 0 ≤ f v) (lam : ℝ) (hlam : 0 ≤ lam) :
    let D' := primeExt D x₀
    let f' : PrimeExtV V → ℝ := fun x => match x with
      | Sum.inl (Sum.inl v) => f v
      | _ => 0
    Fintype.card (PrimeExtV V) = 2 * Fintype.card V + 6 ∧
    D'.IsStronglyConnected ∧
    D'.IsPrime ∧
    (D.IsOriented → D'.IsOriented) ∧
    (∀ Q' : Finset (PrimeExtV V), D'.IsQuasiKernel Q' →
      ∃ Q : Finset V, D.IsQuasiKernel Q ∧
        (∑ x ∈ D'.inN Q', f' x) + lam * (∑ x ∈ Q', f' x) ≤
        (∑ v ∈ D.inN Q, f v) + lam * (∑ v ∈ Q, f v)) ∧
    (∀ Q : Finset V, D.IsQuasiKernel Q →
      ∃ Q' : Finset (PrimeExtV V), D'.IsQuasiKernel Q' ∧
        (∑ v ∈ D.inN Q, f v) + lam * (∑ v ∈ Q, f v) =
        (∑ x ∈ D'.inN Q', f' x) + lam * (∑ x ∈ Q', f' x)) := by
  intro D' f'
  let a : PrimeExtV V := Sum.inr (Sum.inl 0)
  let b : PrimeExtV V := Sum.inr (Sum.inl 1)
  let c : PrimeExtV V := Sum.inr (Sum.inl 2)
  let e : PrimeExtV V := Sum.inr (Sum.inl 3)
  let p : PrimeExtV V := Sum.inl (Sum.inr ())
  have hsum_f' : ∀ S : Finset (PrimeExtV V),
      ∑ x ∈ S, f' x = ∑ v ∈ Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ S), f v := by
    intro S
    let oldS : Finset (PrimeExtV V) :=
      (Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ S)).image (fun v => Sum.inl (Sum.inl v))
    have hsub : oldS ⊆ S := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2
    have hzero : ∀ x ∈ S, x ∉ oldS → f' x = 0 := by
      intro x hxS hxNot
      rcases x with (v | u) | (k | i)
      · exact False.elim (hxNot (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxS⟩, rfl⟩))
      · rfl
      · rfl
      · rfl
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_image (fun u _ v _ h => Sum.inl_injective (Sum.inl_injective h))]
  refine ⟨primeExt_card, primeExt_isStronglyConnected D x₀ hcard2 hstrong,
    primeExt_isPrime D x₀ hcard2 hstrong, primeExt_isOriented D x₀, ?_, ?_⟩
  · intro Q' hQ'
    have ha_notQ' : a ∉ Q' := by
      intro haQ'
      have hb_notQ' : b ∉ Q' := fun hbQ' => hQ'.1 a haQ' b hbQ' (Or.inl ⟨rfl, Or.inl rfl⟩)
      have hc_notQ' : c ∉ Q' := fun hcQ' => hQ'.1 a haQ' c hcQ' (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      have he_notQ' : e ∉ Q' := fun heQ' => hQ'.1 a haQ' e heQ' (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
      have hb2 : b ∈ D'.closedIn (D'.closedIn Q') := by rw [hQ'.2]; exact Finset.mem_univ b
      have hb_out : ∀ y, D'.adj b y → y = c := fun y hby => by
        rcases y with j | (k | j)
        · exact False.elim hby
        · fin_cases k <;> simp [D', primeExt, b, c] at hby ⊢
        · simp [D', primeExt, b] at hby
      have hc_out : ∀ y, D'.adj c y → y = e := fun y hcy => by
        rcases y with j | (k | j)
        · exact False.elim hcy
        · fin_cases k <;> simp [D', primeExt, c, e] at hcy ⊢
        · simp [D', primeExt, c] at hcy
      rcases (D'.mem_closedIn).1 hb2 with h1 | ⟨y, hy, hby⟩
      · rcases (D'.mem_closedIn).1 h1 with hbq | ⟨y, hyq, hby⟩
        · exact hb_notQ' hbq
        · rw [hb_out y hby] at hyq; exact hc_notQ' hyq
      · rw [hb_out y hby] at hy
        rcases (D'.mem_closedIn).1 hy with hcq | ⟨z, hzq, hcz⟩
        · exact hc_notQ' hcq
        · rw [hc_out z hcz] at hzq; exact he_notQ' hzq
    let Q : Finset V := Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q' ∨ (v = x₀ ∧ p ∈ Q'))
    have hQ_ind : D.IsIndep Q := by
      intro u hu v hv huv
      rcases (Finset.mem_filter.mp hu).2 with hu' | ⟨rfl, hp'⟩ <;>
      rcases (Finset.mem_filter.mp hv).2 with hv' | ⟨rfl, hp''⟩
      · exact hQ'.1 _ hu' _ hv' huv
      · exact hQ'.1 _ hu' p hp'' huv
      · exact hQ'.1 p hp' _ hv' huv
      · exact D.loopless _ huv
    have hQ_qk : D.IsQuasiKernel Q := by
      refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
      have hv2 : Sum.inl (Sum.inl v) ∈ D'.closedIn (D'.closedIn Q') := by rw [hQ'.2]; exact Finset.mem_univ _
      have hold_out : ∀ (u : V) (y : PrimeExtV V), D'.adj (Sum.inl (Sum.inl u)) y →
          ∃ j : V ⊕ Unit, y = Sum.inl j ∧ D.adj u (primeCoreProj x₀ j) := by
        intro u y huy
        rcases y with j | (k | j)
        · exact ⟨j, rfl, huy⟩
        · exact False.elim (by cases huy.1)
        · exact False.elim huy
      have hcore_out : ∀ (i : V ⊕ Unit) (y : PrimeExtV V), y ∈ Q' → D'.adj (Sum.inl i) y →
          ∃ w ∈ Q, D.adj (primeCoreProj x₀ i) w := by
        intro i y hyQ' hiy
        rcases y with j | (k | j)
        · refine ⟨primeCoreProj x₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hiy⟩
          cases j with
          | inl w => exact Or.inl hyQ'
          | inr u => cases u; exact Or.inr ⟨rfl, hyQ'⟩
        · exfalso; dsimp only [D', primeExt] at hiy; rw [hiy.2] at hyQ'; exact ha_notQ' hyQ'
        · exact False.elim hiy
      have hcore_memQ : ∀ i : V ⊕ Unit, Sum.inl i ∈ Q' → primeCoreProj x₀ i ∈ Q := fun i hi => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases i with
        | inl w => exact Or.inl hi
        | inr u => cases u; exact Or.inr ⟨rfl, hi⟩
      rcases (D'.mem_closedIn).1 hv2 with h1 | ⟨y, hy, hvy⟩
      · rcases (D'.mem_closedIn).1 h1 with hvQ' | ⟨y, hyQ', hvy⟩
        · exact D.subset_closedIn _ (D.subset_closedIn _ (hcore_memQ (Sum.inl v) hvQ'))
        · obtain ⟨w, hwQ, hvw⟩ := hcore_out (Sum.inl v) y hyQ' hvy
          exact D.subset_closedIn _ ((D.mem_closedIn).2 (Or.inr ⟨w, hwQ, hvw⟩))
      · obtain ⟨j, rfl, hvj⟩ := hold_out v y hvy
        rcases (D'.mem_closedIn).1 hy with hjQ' | ⟨z, hzQ', hjz⟩
        · exact D.subset_closedIn _ ((D.mem_closedIn).2 (Or.inr ⟨primeCoreProj x₀ j, hcore_memQ j hjQ', hvj⟩))
        · obtain ⟨w, hwQ, hjw⟩ := hcore_out j z hzQ' hjz
          exact (D.mem_closedIn).2 (Or.inr ⟨primeCoreProj x₀ j,
            (D.mem_closedIn).2 (Or.inr ⟨w, hwQ, hjw⟩), hvj⟩)
    refine ⟨Q, hQ_qk, ?_⟩
    rw [hsum_f' (D'.inN Q'), hsum_f' Q']
    have hin_sub : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ D'.inN Q') ⊆ D.inN Q := by
      intro v hv
      rcases (D'.mem_inN).1 (Finset.mem_filter.mp hv).2 with ⟨y, hyQ', hvy⟩
      rcases y with j | (k | j)
      · refine (D.mem_inN).2 ⟨primeCoreProj x₀ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hvy⟩
        cases j with
        | inl w => exact Or.inl hyQ'
        | inr u => cases u; exact Or.inr ⟨rfl, hyQ'⟩
      · exact False.elim (by cases hvy.1)
      · exact False.elim hvy
    have hq_sub : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q') ⊆ Q := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl (Finset.mem_filter.mp hv).2⟩
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ D'.inN Q'), f v ≤
        ∑ v ∈ D.inN Q, f v := Finset.sum_le_sum_of_subset_of_nonneg hin_sub fun v _ _ => hf v
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q'), f v ≤
        ∑ v ∈ Q, f v := Finset.sum_le_sum_of_subset_of_nonneg hq_sub fun v _ _ => hf v
    nlinarith
  · intro Q hQ
    let Q_core : Finset (PrimeExtV V) :=
      Finset.univ.filter (fun x => match x with
        | Sum.inl (Sum.inl v) => v ∈ Q
        | Sum.inl (Sum.inr ()) => x₀ ∈ Q
        | _ => False)
    let Ext : Finset (PrimeExtV V) :=
      Finset.univ.filter (fun x => match x with
        | Sum.inr (Sum.inl _) => True
        | Sum.inr (Sum.inr i) => Sum.inl i ∉ Q_core
        | _ => False)
    obtain ⟨Q_ext_sub, hQ_ext_qk⟩ := (D'.induce Ext).chvatal_lovasz_exists_qk
    let Q_ext : Finset (PrimeExtV V) := Q_ext_sub.image Subtype.val
    have hQ_ext_sub_Ext : Q_ext ⊆ Ext := fun x hx => by rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
    have hQ_ext_ind : D'.IsIndep Q_ext := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      exact hQ_ext_qk.1 u' hu' v' hv' huv
    have hQ_ext_abs : ∀ x (hx : x ∈ Ext), x ∈ D'.closedInOn Ext (D'.closedInOn Ext Q_ext) := by
      intro x hx
      have hmem : (⟨x, hx⟩ : {z // z ∈ Ext}) ∈ (D'.induce Ext).closedIn ((D'.induce Ext).closedIn Q_ext_sub) := by
        rw [hQ_ext_qk.2]; exact Finset.mem_univ _
      rcases ((D'.induce Ext).mem_closedIn).1 hmem with h1 | ⟨y, hy, hxy⟩
      · rcases ((D'.induce Ext).mem_closedIn).1 h1 with hxQ | ⟨y, hyQ, hxy⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inl ((D'.mem_closedInOn).2 ⟨Or.inl (Finset.mem_image_of_mem _ hxQ), hx⟩), hx⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inl ((D'.mem_closedInOn).2 ⟨Or.inr ⟨y.1, Finset.mem_image_of_mem _ hyQ, hxy⟩, hx⟩), hx⟩
      · rcases ((D'.induce Ext).mem_closedIn).1 hy with hyQ | ⟨z, hzQ, hyz⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inr ⟨y.1, (D'.mem_closedInOn).2 ⟨Or.inl (Finset.mem_image_of_mem _ hyQ), y.2⟩, hxy⟩, hx⟩
        · exact (D'.mem_closedInOn).2 ⟨Or.inr ⟨y.1, (D'.mem_closedInOn).2 ⟨Or.inr ⟨z.1, Finset.mem_image_of_mem _ hzQ, hyz⟩, y.2⟩, hxy⟩, hx⟩
    have ha_not_ext : a ∉ Q_ext := by
      intro haQ
      have hb_not : b ∉ Q_ext := fun hbQ => hQ_ext_ind a haQ b hbQ (Or.inl ⟨rfl, Or.inl rfl⟩)
      have hc_not : c ∉ Q_ext := fun hcQ => hQ_ext_ind a haQ c hcQ (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
      have he_not : e ∉ Q_ext := fun heQ => hQ_ext_ind a haQ e heQ (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
      have hbExt : b ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
      have hb_out : ∀ y, D'.adj b y → y = c := fun y hby => by
        rcases y with j | (k | j)
        · exact False.elim hby
        · fin_cases k <;> simp [D', primeExt, b, c] at hby ⊢
        · simp [D', primeExt, b] at hby
      have hc_out : ∀ y, D'.adj c y → y = e := fun y hcy => by
        rcases y with j | (k | j)
        · exact False.elim hcy
        · fin_cases k <;> simp [D', primeExt, c, e] at hcy ⊢
        · simp [D', primeExt, c] at hcy
      rcases ((D'.mem_closedInOn).1 (hQ_ext_abs b hbExt)).1 with h1 | ⟨y, hy, hby⟩
      · rcases ((D'.mem_closedInOn).1 h1).1 with hbq | ⟨y, hyq, hby⟩
        · exact hb_not hbq
        · rw [hb_out y hby] at hyq; exact hc_not hyq
      · rw [hb_out y hby] at hy
        rcases ((D'.mem_closedInOn).1 hy).1 with hcq | ⟨z, hzq, hcz⟩
        · exact hc_not hcq
        · rw [hc_out z hcz] at hzq; exact he_not hzq
    let Q' : Finset (PrimeExtV V) := Q_core ∪ Q_ext
    have hQ'_ind : D'.IsIndep Q' := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases x with (u | ⟨⟩) | (k | i) <;> rcases y with (v | ⟨⟩) | (k' | j) <;>
          simp only [Q_core, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hy1
        · exact hQ.1 u hx1 v hy1 hxy
        · exact hQ.1 u hx1 x₀ hy1 hxy
        · exact hQ.1 x₀ hx1 v hy1 hxy
        · exact hQ.1 x₀ hx1 x₀ hy1 hxy
      · rcases x with i | (k | i)
        · have hyExt : y ∈ Ext := hQ_ext_sub_Ext hy2
          rcases y with j | (k | j)
          · exact (Finset.mem_filter.mp hyExt).2
          · dsimp only [D', primeExt] at hxy; rw [hxy.2] at hy2; exact ha_not_ext hy2
          · exact hxy
        · exact (Finset.mem_filter.mp hx1).2
        · exact (Finset.mem_filter.mp hx1).2
      · have hxExt : x ∈ Ext := hQ_ext_sub_Ext hx2
        rcases x with i | (k | i)
        · exact (Finset.mem_filter.mp hxExt).2
        · rcases y with j | (k' | j)
          · exact hxy
          · exact (Finset.mem_filter.mp hy1).2
          · exact (Finset.mem_filter.mp hy1).2
        · rcases y with j | (k' | j)
          · dsimp only [D', primeExt] at hxy; rw [← hxy] at hy1
            exact (Finset.mem_filter.mp hxExt).2 hy1
          · exact hxy
          · exact hxy
      · exact hQ_ext_ind x hx2 y hy2 hxy
    have hQ'_qk : D'.IsQuasiKernel Q' := by
      refine ⟨hQ'_ind, Finset.eq_univ_iff_forall.mpr fun x => ?_⟩
      rcases x with i | (k | i)
      · have hproj2 : primeCoreProj x₀ i ∈ D.closedIn (D.closedIn Q) := by rw [hQ.2]; exact Finset.mem_univ _
        have hlift_mem : ∀ w ∈ Q, Sum.inl (Sum.inl w) ∈ Q' := fun w hw =>
          Finset.mem_union_left Q_ext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
        rcases (D.mem_closedIn).1 hproj2 with h1 | ⟨y, hy, hiy⟩
        · rcases (D.mem_closedIn).1 h1 with hiQ | ⟨y, hyQ, hiy⟩
          · have hiQ' : Sum.inl i ∈ Q' := Finset.mem_union_left Q_ext (by
              cases i with
              | inl v => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩
              | inr u => cases u; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩)
            exact D'.subset_closedIn _ (D'.subset_closedIn _ hiQ')
          · exact D'.subset_closedIn _ ((D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl y), hlift_mem y hyQ, hiy⟩))
        · rcases (D.mem_closedIn).1 hy with hyQ | ⟨z, hzQ, hyz⟩
          · exact D'.subset_closedIn _ ((D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl y), hlift_mem y hyQ, hiy⟩))
          · exact (D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl y),
              (D'.mem_closedIn).2 (Or.inr ⟨Sum.inl (Sum.inl z), hlift_mem z hzQ, hyz⟩), hiy⟩)
      · have hkExt : Sum.inr (Sum.inl k) ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩
        have h2 := hQ_ext_abs _ hkExt
        exact D'.closedIn_mono (Finset.inter_subset_left.trans (D'.closedIn_mono Finset.subset_union_right))
          (Finset.inter_subset_left h2)
      · by_cases hiQ : Sum.inl i ∈ Q_core
        · exact D'.subset_closedIn _ ((D'.mem_closedIn).2 (Or.inr ⟨Sum.inl i, Finset.mem_union_left Q_ext hiQ, rfl⟩))
        · have hsExt : Sum.inr (Sum.inr i) ∈ Ext := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩
          have h2 := hQ_ext_abs _ hsExt
          exact D'.closedIn_mono (Finset.inter_subset_left.trans (D'.closedIn_mono Finset.subset_union_right))
            (Finset.inter_subset_left h2)
    refine ⟨Q', hQ'_qk, ?_⟩
    rw [hsum_f' (D'.inN Q'), hsum_f' Q']
    have hq_eq : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ Q') = Q := by
      ext v; simp only [Q', Q_core, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro (hv | hv2)
        · exact hv
        · exact False.elim (Finset.mem_filter.mp (hQ_ext_sub_Ext hv2)).2
      · exact Or.inl
    have hin_eq : Finset.univ.filter (fun v : V => Sum.inl (Sum.inl v) ∈ D'.inN Q') = D.inN Q := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, D'.mem_inN, D.mem_inN]
      constructor
      · rintro ⟨y, hyQ', hvy⟩
        rcases y with j | (k | j)
        · refine ⟨primeCoreProj x₀ j, ?_, hvy⟩
          rcases Finset.mem_union.mp hyQ' with hy1 | hy2
          · cases j with
            | inl w => exact (Finset.mem_filter.mp hy1).2
            | inr u => cases u; exact (Finset.mem_filter.mp hy1).2
          · exact False.elim (Finset.mem_filter.mp (hQ_ext_sub_Ext hy2)).2
        · exact False.elim (by cases hvy.1)
        · exact False.elim hvy
      · rintro ⟨w, hwQ, hvw⟩
        exact ⟨Sum.inl (Sum.inl w), Finset.mem_union_left Q_ext (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwQ⟩), hvw⟩
    rw [hq_eq, hin_eq]

end PrimeExtension

end Renormalization

/-! ## Section 7: One-Parameter Affine Self-Credit Coverage & Coupled-Polytope Substitution -/

section AffineCoupledPolytope

/-- Finite probability distribution on a finite type `α`. -/
structure ProbLaw (α : Type*) [Fintype α] where
  /-- Coordinate probabilities. -/
  toFun : α → ℝ
  /-- Every probability is nonnegative. -/
  nonneg : ∀ a, 0 ≤ toFun a
  /-- Probabilities sum to `1`. -/
  sum_eq_one : ∑ a, toFun a = 1

namespace ProbLaw

variable {α : Type*} [Fintype α]

instance : CoeFun (ProbLaw α) (fun _ => α → ℝ) :=
  ⟨ProbLaw.toFun⟩

@[ext]
lemma ext {x y : ProbLaw α} (h : ∀ a, x a = y a) : x = y := by
  cases x
  cases y
  congr
  funext a
  exact h a

/-- Uniform probability distribution on a nonempty finite type. -/
noncomputable def uniform [Nonempty α] : ProbLaw α where
  toFun _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Point-mass (Dirac) distribution at `a`. -/
def dirac [DecidableEq α] (a : α) : ProbLaw α where
  toFun b := if b = a then 1 else 0
  nonneg b := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Convex combination `(1 - t) • x + t • y` for `t ∈ [0, 1]`. -/
def convexComb (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x y : ProbLaw α) : ProbLaw α where
  toFun a := (1 - t) * x a + t * y a
  nonneg a := by
    have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith [x.nonneg a, y.nonneg a]
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, x.sum_eq_one, y.sum_eq_one]
    ring

end ProbLaw

private def probSimplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

private lemma isClosed_probSimplexSet (α : Type*) [Fintype α] :
    IsClosed (probSimplexSet α) := by
  have h1 : IsClosed {x : α → ℝ | ∀ a, 0 ≤ x a} := by
    have : {x : α → ℝ | ∀ a, 0 ≤ x a} = ⋂ a : α, {x : α → ℝ | 0 ≤ x a} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have h2 : IsClosed {x : α → ℝ | ∑ a : α, x a = 1} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  exact h1.inter h2

private lemma isCompact_probSimplexSet (α : Type*) [Fintype α] :
    IsCompact (probSimplexSet α) := by
  refine (isCompact_univ_pi fun _ : α => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_probSimplexSet α) ?_
  intro x hx a _
  refine ⟨hx.1 a, ?_⟩
  have hle : x a ≤ ∑ b : α, x b :=
    Finset.single_le_sum (fun b _ => hx.1 b) (Finset.mem_univ a)
  linarith [hx.2]

private lemma sq_max_zero_add_le_aux (w d t : ℝ) :
    (max 0 (w + t * d)) ^ 2 ≤ (max 0 w) ^ 2 + 2 * t * max 0 w * d + t ^ 2 * d ^ 2 := by
  by_cases hw : w ≤ 0
  · rw [max_eq_left hw]
    by_cases hwd : w + t * d ≤ 0
    · rw [max_eq_left hwd]; nlinarith
    · rw [max_eq_right (le_of_not_ge hwd)]
      have h1 : 0 ≤ w + t * d := le_of_not_ge hwd
      have h2 : w + t * d ≤ t * d := by linarith
      nlinarith
  · have hw' : 0 ≤ w := le_of_not_ge hw
    rw [max_eq_right hw']
    by_cases hwd : w + t * d ≤ 0
    · rw [max_eq_left hwd]; nlinarith
    · rw [max_eq_right (le_of_not_ge hwd)]; nlinarith

/-- Self-contained finite primal–dual minimax separation via squared-hinge projection:
for any finite real payoff matrix `M : R → A → ℝ`, if every dual weighting `f ≥ 0` admits a column
`a : A` with `θ * ∑ r, f r ≤ ∑ r, f r * M r a`, then there exists a primal probability law
`x : ProbLaw A` achieving `θ ≤ ∑ a, M r a * x a` on every row `r : R`. -/
private theorem exists_probLaw_min_ge_of_forall_dual {R A : Type*}
    [Fintype R] [Fintype A] [Nonempty R] [Nonempty A]
    (M : R → A → ℝ) (θ : ℝ)
    (hdual : ∀ f : R → ℝ, (∀ r, 0 ≤ f r) → ∃ a : A, θ * (∑ r, f r) ≤ ∑ r, f r * M r a) :
    ∃ x : ProbLaw A, ∀ r : R, θ ≤ ∑ a : A, M r a * x a := by
  let F : (A → ℝ) → ℝ := fun x => ∑ r : R, (max 0 (θ - ∑ a : A, M r a * x a)) ^ 2
  have hFcont : Continuous F :=
    continuous_finsetSum _ fun r _ =>
      (continuous_const.max (continuous_const.sub
        (continuous_finsetSum _ fun a _ => continuous_const.mul (continuous_apply a)))).pow 2
  have hne : (probSimplexSet A).Nonempty :=
    ⟨ProbLaw.uniform, ProbLaw.uniform.nonneg, ProbLaw.uniform.sum_eq_one⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_probSimplexSet A).exists_isMinOn hne hFcont.continuousOn
  let x : ProbLaw A := ⟨x₀, hx₀.1, hx₀.2⟩
  refine ⟨x, fun r => ?_⟩
  by_contra hlt
  push Not at hlt
  let u : R → ℝ := fun r' => max 0 (θ - ∑ a : A, M r' a * x a)
  have hu_nn : ∀ r', 0 ≤ u r' := fun r' => le_max_left 0 _
  have hu_r_pos : 0 < u r := lt_of_lt_of_le (sub_pos.mpr hlt) (le_max_right 0 _)
  have hsq_pos : 0 < ∑ r' : R, (u r') ^ 2 :=
    Finset.sum_pos' (fun r' _ => sq_nonneg (u r')) ⟨r, Finset.mem_univ r, by positivity⟩
  have hgrad : ∀ a : A, ∑ r' : R, u r' * M r' a ≤ ∑ r' : R, u r' * (∑ b : A, M r' b * x b) := by
    intro a
    let d : R → ℝ := fun r' => (∑ b : A, M r' b * x b) - M r' a
    have hlin : 0 ≤ ∑ r' : R, u r' * d r' := by
      by_contra hneg
      have hneg' : ∑ r' : R, u r' * d r' < 0 := lt_of_not_ge hneg
      set Asum : ℝ := ∑ r' : R, u r' * d r'
      set Bsum : ℝ := ∑ r' : R, (d r') ^ 2
      have hB_nn : 0 ≤ Bsum := Finset.sum_nonneg fun r' _ => sq_nonneg (d r')
      let lam : ℝ := min 1 ((-Asum) / (1 + Bsum))
      have hlam_pos : 0 < lam := lt_min zero_lt_one (div_pos (neg_pos.mpr hneg') (by linarith))
      have hlam_le1 : lam ≤ 1 := min_le_left _ _
      have hlam_le2 : lam ≤ (-Asum) / (1 + Bsum) := min_le_right _ _
      let xlam : ProbLaw A := ProbLaw.convexComb lam (le_of_lt hlam_pos) hlam_le1 x (ProbLaw.dirac a)
      have hF_le : F x ≤ F xlam := hmin ⟨xlam.nonneg, xlam.sum_eq_one⟩
      have hstep : F xlam ≤ F x + 2 * lam * Asum + lam ^ 2 * Bsum := by
        have hsum_le : ∑ r' : R, (max 0 (θ - ∑ b : A, M r' b * xlam b)) ^ 2 ≤
            ∑ r' : R, ((u r') ^ 2 + 2 * lam * u r' * d r' + lam ^ 2 * (d r') ^ 2) := by
          refine Finset.sum_le_sum fun r' _ => ?_
          have hval : θ - ∑ b : A, M r' b * xlam b =
              (θ - ∑ b : A, M r' b * x b) + lam * d r' := by
            have hconv : ∑ b : A, M r' b * xlam b =
                (1 - lam) * (∑ b : A, M r' b * x b) + lam * M r' a := by
              have hpt : ∀ b : A, M r' b * xlam b =
                  (1 - lam) * (M r' b * x b) + lam * (if b = a then M r' b else 0) := by
                intro b
                change M r' b * ((1 - lam) * x b + lam * (if b = a then 1 else 0)) = _
                split_ifs <;> ring
              rw [Finset.sum_congr rfl fun b _ => hpt b, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
              simp
            rw [hconv]
            dsimp only [d]
            ring
          rw [hval]
          exact sq_max_zero_add_le_aux (θ - ∑ b : A, M r' b * x b) (d r') lam
        calc F xlam
            ≤ ∑ r' : R, ((u r') ^ 2 + 2 * lam * u r' * d r' + lam ^ 2 * (d r') ^ 2) := hsum_le
          _ = (∑ r' : R, (u r') ^ 2) + (∑ r' : R, 2 * lam * (u r' * d r')) +
              (∑ r' : R, lam ^ 2 * (d r') ^ 2) := by
                simp only [Finset.sum_add_distrib, mul_assoc]
          _ = F x + 2 * lam * Asum + lam ^ 2 * Bsum := by
                simp only [← Finset.mul_sum, F, u, Asum, Bsum]
      have hquad_neg : 2 * lam * Asum + lam ^ 2 * Bsum < 0 := by
        have h1 : lam * (1 + Bsum) ≤ -Asum := (le_div_iff₀ (by linarith)).mp hlam_le2
        have h2 : lam * Bsum < -Asum := by nlinarith
        nlinarith
      linarith
    have hsplit : ∑ r' : R, u r' * d r' =
        (∑ r' : R, u r' * (∑ b : A, M r' b * x b)) - ∑ r' : R, u r' * M r' a := by
      simp only [d, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hrhs_lt : ∑ r' : R, u r' * (∑ b : A, M r' b * x b) < θ * ∑ r' : R, u r' := by
    have hident : ∀ r' : R,
        u r' * (∑ b : A, M r' b * x b) = θ * u r' - (u r') ^ 2 := by
      intro r'
      by_cases h : θ - ∑ b : A, M r' b * x b ≤ 0
      · simp [u, max_eq_left h]
      · have h' : 0 ≤ θ - ∑ b : A, M r' b * x b := le_of_not_ge h
        simp only [u, max_eq_right h']
        ring
    have hsum : ∑ r' : R, u r' * (∑ b : A, M r' b * x b) =
        θ * (∑ r' : R, u r') - ∑ r' : R, (u r') ^ 2 := by
      simp only [hident, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  obtain ⟨a₀, ha₀⟩ := hdual u hu_nn
  linarith [hgrad a₀]

section AffineDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- One-parameter affine self-credit coverage functional `h_{λ, f}(Q) = f(I(Q)) + λ · f(Q)`. -/
noncomputable def affineWeight (lam : ℝ) (f : V → ℝ) (Q : Finset V) : ℝ :=
  (∑ v ∈ D.inN Q, f v) + lam * ∑ v ∈ Q, f v

/-- Pointwise affine self-credit indicator `h_{λ, Q}(v) = 1_{I(Q)}(v) + λ · 1_Q(v)`. -/
noncomputable def affineIndicator (lam : ℝ) (Q : Finset V) (v : V) : ℝ :=
  (if v ∈ D.inN Q then (1 : ℝ) else 0) + lam * (if v ∈ Q then (1 : ℝ) else 0)

/-- Weighted one-parameter affine self-credit coverage floor `γ_cov^(λ)(D) ≥ θ`. -/
def HasAffineCovGe (lam θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * (∑ v : V, f v) ≤ D.affineWeight lam f Q

/-- Independent-set bypass one-parameter affine self-credit floor `γ_ind^(λ)(D) ≥ θ`. -/
def HasIndAffineCovGe (lam θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ S : Finset V, D.IsNonemptyIndep S ∧ θ * (∑ v : V, f v) ≤ D.affineWeight lam f S

/-- Real-valued one-parameter affine self-credit coverage invariant `γ_cov^(λ)(D)`
(conventionally `1` on the empty digraph). -/
noncomputable def gammaAffineCov (lam : ℝ) : ℝ :=
  if IsEmpty V then 1 else sSup {θ : ℝ | D.HasAffineCovGe lam θ}

/-- Subtype of all quasi-kernels of `D`. -/
abbrev QKSub := {Q : Finset V // D.IsQuasiKernel Q}

/-- Subtype of all nonempty independent sets of `D`. -/
abbrev IndepSub := {S : Finset V // D.IsNonemptyIndep S}

instance nonempty_qkSub : Nonempty (D.QKSub) := by
  obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
  exact ⟨⟨Q, hQ⟩⟩

instance nonempty_indepSub [Nonempty V] : Nonempty (D.IndepSub) := by
  let v : V := Classical.arbitrary V
  exact ⟨⟨{v}, Finset.singleton_nonempty v, D.isIndep_singleton v⟩⟩

lemma affineWeight_eq_sum_indicator (lam : ℝ) (f : V → ℝ) (Q : Finset V) :
    D.affineWeight lam f Q = ∑ v : V, f v * D.affineIndicator lam Q v := by
  rw [affineWeight]
  have h1 : ∑ v ∈ D.inN Q, f v = ∑ v : V, f v * (if v ∈ D.inN Q then (1 : ℝ) else 0) := by
    symm
    calc ∑ v : V, f v * (if v ∈ D.inN Q then (1 : ℝ) else 0)
        = ∑ v : V, if v ∈ D.inN Q then f v else 0 :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      _ = ∑ v ∈ D.inN Q, f v := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ v ∈ Q, f v = ∑ v : V, f v * (if v ∈ Q then (1 : ℝ) else 0) := by
    symm
    calc ∑ v : V, f v * (if v ∈ Q then (1 : ℝ) else 0)
        = ∑ v : V, if v ∈ Q then f v else 0 :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      _ = ∑ v ∈ Q, f v := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only [affineIndicator]
  ring

lemma affineIndicator_eq_closedIn_sub {Q : Finset V} (hQ : D.IsIndep Q) (lam : ℝ) (v : V) :
    D.affineIndicator lam Q v =
      (if v ∈ D.closedIn Q then (1 : ℝ) else 0) - (1 - lam) * (if v ∈ Q then (1 : ℝ) else 0) := by
  dsimp only [affineIndicator]
  by_cases hvQ : v ∈ Q
  · have hnot : v ∉ D.inN Q := Finset.disjoint_left.1 (D.disjoint_inN_of_isIndep hQ) hvQ
    have hcl : v ∈ D.closedIn Q := D.subset_closedIn Q hvQ
    simp [hvQ, hnot, hcl]
  · by_cases hvin : v ∈ D.inN Q
    · have hcl : v ∈ D.closedIn Q := D.inN_subset_closedIn Q hvin
      simp [hvQ, hvin, hcl]
    · have hcl : v ∉ D.closedIn Q := by simp [closedIn, hvQ, hvin]
      simp [hvQ, hvin, hcl]

omit [DecidableEq V] in
lemma affineWeight_half (f : V → ℝ) (Q : Finset V) :
    D.affineWeight (1 / 2 : ℝ) f Q = D.halfWeight f Q := rfl

lemma affineWeight_one_of_isIndep {Q : Finset V} (hQ : D.IsIndep Q) (f : V → ℝ) :
    D.affineWeight 1 f Q = ∑ v ∈ D.closedIn Q, f v := by
  rw [affineWeight, one_mul, D.sum_closedIn_of_isIndep hQ, add_comm]

lemma affineWeight_le_closedIn {Q : Finset V} (hQ : D.IsIndep Q) {lam : ℝ} (hlam : lam ≤ 1)
    {f : V → ℝ} (hf : ∀ v : V, 0 ≤ f v) :
    D.affineWeight lam f Q ≤ ∑ v ∈ D.closedIn Q, f v := by
  rw [affineWeight, D.sum_closedIn_of_isIndep hQ]
  have hnn : 0 ≤ ∑ v ∈ Q, f v := Finset.sum_nonneg fun v _ => hf v
  nlinarith

lemma hasAffineCovGe_one_iff (θ : ℝ) : D.HasAffineCovGe 1 θ ↔ D.HasCovGe θ := by
  constructor <;> intro h f hf
  · obtain ⟨Q, hQ, hcov⟩ := h f hf
    exact ⟨Q, hQ, by rwa [D.affineWeight_one_of_isIndep hQ.1] at hcov⟩
  · obtain ⟨Q, hQ, hcov⟩ := h f hf
    exact ⟨Q, hQ, by rwa [D.affineWeight_one_of_isIndep hQ.1]⟩

lemma hasAffineCovGe_half_iff (θ : ℝ) : D.HasAffineCovGe (1 / 2 : ℝ) θ ↔ D.HasHalfCovGe θ :=
  Iff.rfl

lemma hasAffineCovGe_of_isEmpty [IsEmpty V] (lam θ : ℝ) : D.HasAffineCovGe lam θ := fun f _ =>
  ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => (IsEmpty.false v).elim⟩,
    by simp [affineWeight, inN]⟩

@[simp]
theorem gammaAffineCov_of_isEmpty [IsEmpty V] (lam : ℝ) : D.gammaAffineCov lam = 1 := by
  simp [gammaAffineCov]

lemma gammaAffineCov_eq_sSup [Nonempty V] (lam : ℝ) :
    D.gammaAffineCov lam = sSup {θ : ℝ | D.HasAffineCovGe lam θ} := by
  simp [gammaAffineCov, not_isEmpty_of_nonempty]

@[simp]
theorem gammaAffineCov_one : D.gammaAffineCov 1 = D.gammaCov := by
  by_cases hV : IsEmpty V
  · simp [gammaAffineCov, gammaCov, hV]
  · simp only [gammaAffineCov, gammaCov, hV, ↓reduceIte]
    congr 1
    ext θ
    exact D.hasAffineCovGe_one_iff θ

@[simp]
theorem gammaAffineCov_half : D.gammaAffineCov (1 / 2 : ℝ) = D.gammaHalfCov := rfl

lemma hasAffineCovGe_mono_theta {lam θ₁ θ₂ : ℝ} (h : D.HasAffineCovGe lam θ₂) (hle : θ₁ ≤ θ₂) :
    D.HasAffineCovGe lam θ₁ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  have hsum : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right hle hsum).trans hcov⟩

lemma hasAffineCovGe_mono_lam {lam₁ lam₂ θ : ℝ} (h : D.HasAffineCovGe lam₁ θ) (hle : lam₁ ≤ lam₂) :
    D.HasAffineCovGe lam₂ θ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  have hQnn : 0 ≤ ∑ v ∈ Q, f v := Finset.sum_nonneg fun v _ => hf v
  refine ⟨Q, hQ, hcov.trans ?_⟩
  rw [affineWeight, affineWeight]
  nlinarith

/-- Characterization of `HasAffineCovGe` via `gammaAffineCov` on nonempty digraphs
for any self-credit parameter `λ ∈ [0, 1]`. -/
theorem hasAffineCovGe_iff_le_gammaAffineCov [Nonempty V] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (θ : ℝ) :
    D.HasAffineCovGe lam θ ↔ θ ≤ D.gammaAffineCov lam := by
  rw [D.gammaAffineCov_eq_sSup]
  have hne : {t : ℝ | D.HasAffineCovGe lam t}.Nonempty := by
    refine ⟨0, fun f hf => ?_⟩
    obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    refine ⟨Q, hQ, ?_⟩
    rw [zero_mul, affineWeight]
    have h1 : 0 ≤ ∑ v ∈ D.inN Q, f v := Finset.sum_nonneg fun v _ => hf v
    have h2 : 0 ≤ ∑ v ∈ Q, f v := Finset.sum_nonneg fun v _ => hf v
    nlinarith
  have hbdd : BddAbove {t : ℝ | D.HasAffineCovGe lam t} := by
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨Q, hQ, hcov⟩ := ht (fun _ => 1) (fun _ => zero_le_one)
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hle : D.affineWeight lam (fun _ => 1) Q ≤ ∑ _v : V, (1 : ℝ) :=
      (D.affineWeight_le_closedIn hQ.1 hlam1 fun _ => zero_le_one).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le_one)
    have hsum1 : ∑ _v : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
    rw [hsum1] at hcov hle
    nlinarith
  constructor
  · intro h
    exact le_csSup hbdd h
  · intro hle f hf
    let qks : Finset (Finset V) := Finset.univ.filter D.IsQuasiKernel
    obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
    have hqks_ne : qks.Nonempty := ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
    obtain ⟨Qmax, hQmax_mem, hQmax⟩ :=
      qks.exists_max_image (fun Q => D.affineWeight lam f Q) hqks_ne
    have hQmax_qk : D.IsQuasiKernel Qmax := (Finset.mem_filter.1 hQmax_mem).2
    refine ⟨Qmax, hQmax_qk, ?_⟩
    have hsum_nn : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · rw [← hzero, mul_zero, affineWeight]
      have h1 : 0 ≤ ∑ v ∈ D.inN Qmax, f v := Finset.sum_nonneg fun v _ => hf v
      have h2 : 0 ≤ ∑ v ∈ Qmax, f v := Finset.sum_nonneg fun v _ => hf v
      nlinarith
    · have hupper : sSup {t : ℝ | D.HasAffineCovGe lam t} ≤
          D.affineWeight lam f Qmax / (∑ v : V, f v) := by
        apply csSup_le hne
        intro t ht
        obtain ⟨Q, hQ, hcov⟩ := ht f hf
        have hleQ : D.affineWeight lam f Q ≤ D.affineWeight lam f Qmax :=
          hQmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)
        rw [le_div_iff₀ hpos]
        exact hcov.trans hleQ
      have hθ : θ ≤ D.affineWeight lam f Qmax / (∑ v : V, f v) := hle.trans hupper
      exact (le_div_iff₀ hpos).1 hθ

lemma hasIndAffineCovGe_of_hasAffineCovGe [Nonempty V] {lam θ : ℝ}
    (h : D.HasAffineCovGe lam θ) : D.HasIndAffineCovGe lam θ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  exact ⟨Q, ⟨D.nonempty_of_isQuasiKernel hQ, hQ.1⟩, hcov⟩

/-- **Primal–Dual Equivalence for One-Parameter Affine Self-Credit Coverage:**
On any nonempty finite digraph `D`, `HasAffineCovGe D lam θ` holds iff there exists a probability
distribution `ν` over quasi-kernels of `D` whose expected affine payoff `E_{Q ∼ ν}[h_{λ, Q}(v)]`
is at least `θ` at every vertex `v ∈ V`. -/
theorem hasAffineCovGe_iff_exists_probLaw [Nonempty V] (lam θ : ℝ) :
    D.HasAffineCovGe lam θ ↔
      ∃ ν : ProbLaw D.QKSub, ∀ v : V, θ ≤ ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v := by
  constructor
  · intro h
    obtain ⟨ν, hν⟩ := exists_probLaw_min_ge_of_forall_dual
      (fun (v : V) (Q : D.QKSub) => D.affineIndicator lam Q.1 v) θ (fun f hf => by
        obtain ⟨Q, hQ, hcov⟩ := h f hf
        refine ⟨⟨Q, hQ⟩, ?_⟩
        rwa [← D.affineWeight_eq_sum_indicator])
    exact ⟨ν, fun v => by simpa only [mul_comm] using hν v⟩
  · rintro ⟨ν, hν⟩ f hf
    have havg : θ * (∑ v : V, f v) ≤ ∑ Q : D.QKSub, ν Q * D.affineWeight lam f Q.1 := by
      have h1 : θ * (∑ v : V, f v) ≤
          ∑ v : V, f v * (∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        calc θ * f v = f v * θ := mul_comm _ _
          _ ≤ f v * (∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v) :=
            mul_le_mul_of_nonneg_left (hν v) (hf v)
      have h2 : ∑ v : V, f v * (∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v) =
          ∑ Q : D.QKSub, ν Q * D.affineWeight lam f Q.1 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [D.affineWeight_eq_sum_indicator, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      linarith
    obtain ⟨Qmax, _, hmax⟩ := (Finset.univ : Finset D.QKSub).exists_max_image
      (fun Q => D.affineWeight lam f Q.1) Finset.univ_nonempty
    have hle : ∑ Q : D.QKSub, ν Q * D.affineWeight lam f Q.1 ≤ D.affineWeight lam f Qmax.1 := by
      calc ∑ Q : D.QKSub, ν Q * D.affineWeight lam f Q.1
          ≤ ∑ Q : D.QKSub, ν Q * D.affineWeight lam f Qmax.1 :=
            Finset.sum_le_sum fun Q _ =>
              mul_le_mul_of_nonneg_left (hmax Q (Finset.mem_univ Q)) (ν.nonneg Q)
        _ = (∑ Q : D.QKSub, ν Q) * D.affineWeight lam f Qmax.1 := (Finset.sum_mul _ _ _).symm
        _ = D.affineWeight lam f Qmax.1 := by rw [ν.sum_eq_one, one_mul]
    exact ⟨Qmax.1, Qmax.2, havg.trans hle⟩

/-- **Primal Attainment & Minimax Representation of `γ_cov^(λ)(D)`:**
For every `λ ∈ [0, 1]` and nonempty `D`, there exists an optimal quasi-kernel probability law `ν`
attaining `D.gammaAffineCov lam` uniformly at every vertex, and `D.gammaAffineCov lam` equals the
supremum of row-minima over all `ν : ProbLaw D.QKSub`. -/
theorem gammaAffineCov_eq_primal_sSup [Nonempty V] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    D.gammaAffineCov lam =
      sSup (Set.range fun ν : ProbLaw D.QKSub =>
        Finset.univ.inf' Finset.univ_nonempty fun v : V =>
          ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v) := by
  have hopt : ∃ ν : ProbLaw D.QKSub,
      ∀ v : V, D.gammaAffineCov lam ≤ ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v :=
    (D.hasAffineCovGe_iff_exists_probLaw lam (D.gammaAffineCov lam)).1
      ((D.hasAffineCovGe_iff_le_gammaAffineCov hlam0 hlam1 _).2 le_rfl)
  have hle_all : ∀ ν : ProbLaw D.QKSub,
      (Finset.univ.inf' Finset.univ_nonempty fun v : V =>
        ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v) ≤ D.gammaAffineCov lam := by
    intro ν
    rw [← D.hasAffineCovGe_iff_le_gammaAffineCov hlam0 hlam1, D.hasAffineCovGe_iff_exists_probLaw]
    exact ⟨ν, fun v => Finset.inf'_le _ (Finset.mem_univ v)⟩
  have hbdd : BddAbove (Set.range fun ν : ProbLaw D.QKSub =>
      Finset.univ.inf' Finset.univ_nonempty fun v : V =>
        ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v) := by
    refine ⟨D.gammaAffineCov lam, ?_⟩
    rintro _ ⟨ν, rfl⟩
    exact hle_all ν
  apply le_antisymm
  · obtain ⟨ν, hν⟩ := hopt
    have hinf : D.gammaAffineCov lam ≤
        Finset.univ.inf' Finset.univ_nonempty fun v : V =>
          ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v :=
      Finset.le_inf' Finset.univ_nonempty _ fun v _ => hν v
    exact hinf.trans (le_csSup hbdd ⟨ν, rfl⟩)
  · have hne : (Set.range fun ν : ProbLaw D.QKSub =>
        Finset.univ.inf' Finset.univ_nonempty fun v : V =>
          ∑ Q : D.QKSub, ν Q * D.affineIndicator lam Q.1 v).Nonempty :=
      ⟨_, ⟨ProbLaw.uniform, rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨ν, rfl⟩
    exact hle_all ν

lemma comap_hasAffineCovGe {W : Type*} [Fintype W] [DecidableEq W]
    (D : Digraph W) (e : V ≃ W) (lam θ : ℝ) :
    (D.comap e).HasAffineCovGe lam θ ↔ D.HasAffineCovGe lam θ := by
  constructor
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun v => f (e v)) (fun v => hf (e v))
    refine ⟨Q.map e.toEmbedding, (D.comap_isQuasiKernel e).1 hQ, ?_⟩
    have h1 : ∑ v : V, f (e v) = ∑ w : W, f w := Equiv.sum_comp e f
    have h2 : ∑ v ∈ (D.comap e).inN Q, f (e v) = ∑ w ∈ D.inN (Q.map e.toEmbedding), f w := by
      rw [← D.comap_inN_map e Q, Finset.sum_map]; rfl
    have h3 : ∑ v ∈ Q, f (e v) = ∑ w ∈ Q.map e.toEmbedding, f w := by
      rw [Finset.sum_map]; rfl
    rw [affineWeight] at hcov ⊢
    rw [← h1, ← h2, ← h3]
    exact hcov
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun w => f (e.symm w)) (fun w => hf (e.symm w))
    let Q' : Finset V := Q.map e.symm.toEmbedding
    have hQ'map : Q'.map e.toEmbedding = Q := by ext w; simp [Q']
    refine ⟨Q', (D.comap_isQuasiKernel e).2 (hQ'map.symm ▸ hQ), ?_⟩
    have h1 : ∑ w : W, f (e.symm w) = ∑ v : V, f v := Equiv.sum_comp e.symm f
    have h2 : ∑ w ∈ D.inN Q, f (e.symm w) = ∑ v ∈ (D.comap e).inN Q', f v := by
      rw [← hQ'map, ← D.comap_inN_map e Q', Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp
    have h3 : ∑ w ∈ Q, f (e.symm w) = ∑ v ∈ Q', f v := by
      rw [← hQ'map, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp
    rw [affineWeight] at hcov ⊢
    rw [← h1, ← h2, ← h3]
    exact hcov

lemma comap_gammaAffineCov {W : Type*} [Fintype W] [DecidableEq W]
    (D : Digraph W) (e : V ≃ W) (lam : ℝ) :
    (D.comap e).gammaAffineCov lam = D.gammaAffineCov lam := by
  by_cases hV : IsEmpty V
  · have hW : IsEmpty W := e.symm.isEmpty
    simp [gammaAffineCov, hV, hW]
  · have hW : ¬ IsEmpty W := fun h => hV e.isEmpty
    simp only [gammaAffineCov, hV, hW, ↓reduceIte]
    congr 1
    ext θ
    exact comap_hasAffineCovGe D e lam θ

end AffineDefs

/-! ### Exact Coupled-Polytope Substitution Theorem for All `λ ∈ [0, 1]` -/

section CoupledPolytopeLex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Projected base support `projSupport Q = {i | ∃ u, ⟨i, u⟩ ∈ Q}` of a set in `Σ i, α i`. -/
def projSupport (Q : Finset (Σ i, α i)) : Finset ι :=
  Q.image Sigma.fst

/-- Fiber slice `fiberSlice Q i = {u : α i | ⟨i, u⟩ ∈ Q}` of a set in `Σ i, α i`. -/
noncomputable def fiberSlice (Q : Finset (Σ i, α i)) (i : ι) : Finset (α i) :=
  Finset.univ.filter fun u => (⟨i, u⟩ : Σ j, α j) ∈ Q

omit [Fintype ι] [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
@[simp]
lemma mem_projSupport {Q : Finset (Σ i, α i)} {i : ι} :
    i ∈ projSupport Q ↔ ∃ u : α i, (⟨i, u⟩ : Σ j, α j) ∈ Q := by
  simp only [projSupport, Finset.mem_image, Sigma.exists]
  constructor
  · rintro ⟨j, u, hmem, rfl⟩
    exact ⟨u, hmem⟩
  · rintro ⟨u, hmem⟩
    exact ⟨i, u, hmem, rfl⟩

omit [Fintype ι] in
@[simp]
lemma mem_fiberSlice {Q : Finset (Σ i, α i)} {i : ι} {u : α i} :
    u ∈ fiberSlice Q i ↔ (⟨i, u⟩ : Σ j, α j) ∈ Q := by
  simp [fiberSlice]

omit [Fintype ι] in
lemma fiberSlice_nonempty_iff {Q : Finset (Σ i, α i)} {i : ι} :
    (fiberSlice Q i).Nonempty ↔ i ∈ projSupport Q := by
  simp [Finset.Nonempty, mem_fiberSlice, mem_projSupport]

omit [Fintype ι] in
lemma sigma_fiberSlice_eq (Q : Finset (Σ i, α i)) :
    (projSupport Q).sigma (fiberSlice Q) = Q := by
  ext ⟨i, u⟩
  simp only [Finset.mem_sigma, mem_projSupport, mem_fiberSlice]
  exact ⟨fun h => h.2, fun h => ⟨⟨u, h⟩, h⟩⟩

omit [Fintype ι] [(i : ι) → Fintype (α i)] [(i : ι) → DecidableEq (α i)] in
lemma projSupport_sigma_eq {A : Finset ι} {F : ∀ i, Finset (α i)}
    (hne : ∀ i ∈ A, (F i).Nonempty) :
    projSupport (A.sigma F) = A := by
  ext i
  simp only [mem_projSupport, Finset.mem_sigma]
  constructor
  · rintro ⟨_, hi, _⟩; exact hi
  · intro hi
    obtain ⟨u, hu⟩ := hne i hi
    exact ⟨u, hi, hu⟩

omit [Fintype ι] in
lemma fiberSlice_sigma_eq {A : Finset ι} {F : ∀ i, Finset (α i)} {i : ι} (hi : i ∈ A) :
    fiberSlice (A.sigma F) i = F i := by
  ext u
  simp [mem_fiberSlice, hi]

/-- External 2-step bypass set `E_B(A) = A ∩ I_B(I_B(A))`: base vertices in `A` that can reach `A`
in two base steps outside their own fiber. -/
noncomputable def qkBypassSet (B : Digraph ι) (A : Finset ι) : Finset ι :=
  A ∩ B.inN (B.inN A)

@[simp]
lemma mem_qkBypassSet (B : Digraph ι) (A : Finset ι) (i : ι) :
    i ∈ B.qkBypassSet A ↔ i ∈ A ∧ ∃ k : ι, B.adj i k ∧ ∃ j ∈ A, B.adj k j := by
  simp only [qkBypassSet, Finset.mem_inter, mem_inN]
  constructor
  · rintro ⟨hi, k, ⟨j, hj, hkj⟩, hik⟩
    exact ⟨hi, k, hik, j, hj, hkj⟩
  · rintro ⟨hi, k, hik, j, hj, hkj⟩
    exact ⟨hi, k, ⟨j, hj, hkj⟩, hik⟩

lemma qkBypassSet_subset (B : Digraph ι) (A : Finset ι) : B.qkBypassSet A ⊆ A :=
  Finset.inter_subset_left

/-- Exact structural lifting characterization of quasi-kernels in a lexicographic substitution `B[H]`
with nonempty fibers. -/
theorem lex_isQuasiKernel_iff [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (Q : Finset (Σ i, α i)) :
    (B.lex H).IsQuasiKernel Q ↔
      B.IsQuasiKernel (projSupport Q) ∧
      (∀ i ∈ projSupport Q \ B.qkBypassSet (projSupport Q), (H i).IsQuasiKernel (fiberSlice Q i)) ∧
      (∀ i ∈ B.qkBypassSet (projSupport Q), (H i).IsNonemptyIndep (fiberSlice Q i)) := by
  let A := projSupport Q
  constructor
  · rintro ⟨hQind, hQabs⟩
    have hAind : B.IsIndep A := by
      intro i hi j hj hij
      obtain ⟨u, hu⟩ := mem_projSupport.1 hi
      obtain ⟨v, hv⟩ := mem_projSupport.1 hj
      exact hQind ⟨i, u⟩ hu ⟨j, v⟩ hv (Or.inl hij)
    have hHind : ∀ i : ι, (H i).IsIndep (fiberSlice Q i) := by
      intro i u hu v hv huv
      exact hQind ⟨i, u⟩ (mem_fiberSlice.1 hu) ⟨i, v⟩ (mem_fiberSlice.1 hv) (Or.inr ⟨rfl, huv⟩)
    have hAqk : B.IsQuasiKernel A := by
      refine ⟨hAind, Finset.eq_univ_iff_forall.mpr fun i => ?_⟩
      let u : α i := Classical.arbitrary (α i)
      have hu2 : (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).closedIn ((B.lex H).closedIn Q) := by
        rw [hQabs]; exact Finset.mem_univ _
      rcases ((B.lex H).mem_closedIn).1 hu2 with h1 | ⟨⟨k, w⟩, hkw, hik⟩
      · rcases ((B.lex H).mem_closedIn).1 h1 with huQ | ⟨⟨j, v⟩, hjQ, hij⟩
        · exact B.subset_closedIn _ (B.subset_closedIn _ (mem_projSupport.2 ⟨u, huQ⟩))
        · have hjA : j ∈ A := mem_projSupport.2 ⟨v, hjQ⟩
          rcases hij with hBij | ⟨heq, _⟩
          · exact B.subset_closedIn _ ((B.mem_closedIn).2 (Or.inr ⟨j, hjA, hBij⟩))
          · dsimp only at heq; subst heq
            exact B.subset_closedIn _ (B.subset_closedIn _ hjA)
      · rcases ((B.lex H).mem_closedIn).1 hkw with hkwQ | ⟨⟨j, v⟩, hjQ, hkj⟩
        · have hkA : k ∈ A := mem_projSupport.2 ⟨w, hkwQ⟩
          rcases hik with hBik | ⟨heq, _⟩
          · exact B.subset_closedIn _ ((B.mem_closedIn).2 (Or.inr ⟨k, hkA, hBik⟩))
          · dsimp only at heq; subst heq
            exact B.subset_closedIn _ (B.subset_closedIn _ hkA)
        · have hjA : j ∈ A := mem_projSupport.2 ⟨v, hjQ⟩
          rcases hik with hBik | ⟨heq1, _⟩
          · rcases hkj with hBkj | ⟨heq2, _⟩
            · exact (B.mem_closedIn).2 (Or.inr ⟨k, (B.mem_closedIn).2 (Or.inr ⟨j, hjA, hBkj⟩), hBik⟩)
            · dsimp only at heq2; subst heq2
              exact B.subset_closedIn _ ((B.mem_closedIn).2 (Or.inr ⟨k, hjA, hBik⟩))
          · dsimp only at heq1; subst heq1
            rcases hkj with hBkj | ⟨heq2, _⟩
            · exact B.subset_closedIn _ ((B.mem_closedIn).2 (Or.inr ⟨j, hjA, hBkj⟩))
            · dsimp only at heq2; subst heq2
              exact B.subset_closedIn _ (B.subset_closedIn _ hjA)
    refine ⟨hAqk, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_sdiff.1 hi with ⟨hiA, hiNotByp⟩
      refine ⟨hHind i, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
      have hu2 : (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).closedIn ((B.lex H).closedIn Q) := by
        rw [hQabs]; exact Finset.mem_univ _
      rcases ((B.lex H).mem_closedIn).1 hu2 with h1 | ⟨⟨k, w⟩, hkw, hik⟩
      · rcases ((B.lex H).mem_closedIn).1 h1 with huQ | ⟨⟨j, v⟩, hjQ, hij⟩
        · exact (H i).subset_closedIn _ ((H i).subset_closedIn _ (mem_fiberSlice.2 huQ))
        · rcases hij with hBij | ⟨heq, hH⟩
          · exact (hAind i hiA j (mem_projSupport.2 ⟨v, hjQ⟩) hBij).elim
          · dsimp only at heq hH; subst heq
            exact (H i).subset_closedIn _
              (((H i).mem_closedIn).2 (Or.inr ⟨v, mem_fiberSlice.2 hjQ, hH⟩))
      · rcases ((B.lex H).mem_closedIn).1 hkw with hkwQ | ⟨⟨j, v⟩, hjQ, hkj⟩
        · rcases hik with hBik | ⟨heq, hH⟩
          · exact (hAind i hiA k (mem_projSupport.2 ⟨w, hkwQ⟩) hBik).elim
          · dsimp only at heq hH; subst heq
            exact (H i).subset_closedIn _
              (((H i).mem_closedIn).2 (Or.inr ⟨w, mem_fiberSlice.2 hkwQ, hH⟩))
        · have hjA : j ∈ A := mem_projSupport.2 ⟨v, hjQ⟩
          rcases hik with hBik | ⟨heq1, hH1⟩
          · rcases hkj with hBkj | ⟨heq2, _⟩
            · exact (hiNotByp ((B.mem_qkBypassSet A i).2 ⟨hiA, k, hBik, j, hjA, hBkj⟩)).elim
            · dsimp only at heq2; subst heq2
              exact (hAind i hiA k hjA hBik).elim
          · dsimp only at heq1 hH1; subst heq1
            rcases hkj with hBkj | ⟨heq2, hH2⟩
            · exact (hAind i hiA j hjA hBkj).elim
            · dsimp only at heq2 hH2; subst heq2
              exact ((H i).mem_closedIn).2
                (Or.inr ⟨w, ((H i).mem_closedIn).2 (Or.inr ⟨v, mem_fiberSlice.2 hjQ, hH2⟩), hH1⟩)
    · intro i hi
      exact ⟨fiberSlice_nonempty_iff.2 (B.qkBypassSet_subset A hi), hHind i⟩
  · rintro ⟨hAqk, hstrict, hbyp⟩
    refine ⟨?_, Finset.eq_univ_iff_forall.mpr fun ⟨i, u⟩ => ?_⟩
    · rintro ⟨i, u⟩ hu ⟨j, v⟩ hv hadj
      have hiA : i ∈ A := mem_projSupport.2 ⟨u, hu⟩
      have hjA : j ∈ A := mem_projSupport.2 ⟨v, hv⟩
      rcases hadj with hBij | ⟨heq, hH⟩
      · exact hAqk.1 i hiA j hjA hBij
      · dsimp only at heq hH; subst heq
        by_cases hb : i ∈ B.qkBypassSet A
        · exact (hbyp i hb).2 u (mem_fiberSlice.2 hu) v (mem_fiberSlice.2 hv) hH
        · exact (hstrict i (Finset.mem_sdiff.2 ⟨hiA, hb⟩)).1
            u (mem_fiberSlice.2 hu) v (mem_fiberSlice.2 hv) hH
    · by_cases hiA : i ∈ A
      · by_cases hb : i ∈ B.qkBypassSet A
        · obtain ⟨_, k, hik, j, hjA, hkj⟩ := (B.mem_qkBypassSet A i).1 hb
          let w : α k := Classical.arbitrary (α k)
          obtain ⟨v, hv⟩ := mem_projSupport.1 hjA
          exact ((B.lex H).mem_closedIn).2
            (Or.inr ⟨⟨k, w⟩, ((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨j, v⟩, hv, Or.inl hkj⟩), Or.inl hik⟩)
        · have hQi := hstrict i (Finset.mem_sdiff.2 ⟨hiA, hb⟩)
          have hu2 : u ∈ (H i).closedIn ((H i).closedIn (fiberSlice Q i)) := by
            rw [hQi.2]; exact Finset.mem_univ u
          rcases ((H i).mem_closedIn).1 hu2 with h1 | ⟨w, hw, huw⟩
          · rcases ((H i).mem_closedIn).1 h1 with huQ | ⟨v, hvQ, huv⟩
            · exact (B.lex H).subset_closedIn _ ((B.lex H).subset_closedIn _ (mem_fiberSlice.1 huQ))
            · exact (B.lex H).subset_closedIn _
                (((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨i, v⟩, mem_fiberSlice.1 hvQ, Or.inr ⟨rfl, huv⟩⟩))
          · rcases ((H i).mem_closedIn).1 hw with hwQ | ⟨v, hvQ, hwv⟩
            · exact (B.lex H).subset_closedIn _
                (((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨i, w⟩, mem_fiberSlice.1 hwQ, Or.inr ⟨rfl, huw⟩⟩))
            · exact ((B.lex H).mem_closedIn).2
                (Or.inr ⟨⟨i, w⟩,
                  ((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨i, v⟩, mem_fiberSlice.1 hvQ, Or.inr ⟨rfl, hwv⟩⟩),
                  Or.inr ⟨rfl, huw⟩⟩)
      · have hi2 : i ∈ B.closedIn (B.closedIn A) := by rw [hAqk.2]; exact Finset.mem_univ i
        rcases (B.mem_closedIn).1 hi2 with h1 | ⟨k, hk, hik⟩
        · rcases (B.mem_closedIn).1 h1 with hiA' | ⟨j, hjA, hij⟩
          · exact (hiA hiA').elim
          · obtain ⟨v, hv⟩ := mem_projSupport.1 hjA
            exact (B.lex H).subset_closedIn _
              (((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨j, v⟩, hv, Or.inl hij⟩))
        · rcases (B.mem_closedIn).1 hk with hkA | ⟨j, hjA, hkj⟩
          · obtain ⟨v, hv⟩ := mem_projSupport.1 hkA
            exact (B.lex H).subset_closedIn _
              (((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨k, v⟩, hv, Or.inl hik⟩))
          · let w : α k := Classical.arbitrary (α k)
            obtain ⟨v, hv⟩ := mem_projSupport.1 hjA
            exact ((B.lex H).mem_closedIn).2
              (Or.inr ⟨⟨k, w⟩,
                ((B.lex H).mem_closedIn).2 (Or.inr ⟨⟨j, v⟩, hv, Or.inl hkj⟩),
                Or.inl hik⟩)

/-- Exact pointwise decomposition of the one-parameter affine indicator `h_{λ, Q}(i, u)` on `B[H]`
for EVERY `λ : ℝ` and every `Q` whose projected base support is independent in `B`. -/
theorem lex_affineIndicator_eq (B : Digraph ι) (H : ∀ i, Digraph (α i))
    {Q : Finset (Σ i, α i)} (hAind : B.IsIndep (projSupport Q)) (lam : ℝ) (i : ι) (u : α i) :
    (B.lex H).affineIndicator lam Q ⟨i, u⟩ =
      (if i ∈ B.inN (projSupport Q) then (1 : ℝ) else 0) +
      (if i ∈ projSupport Q then (H i).affineIndicator lam (fiberSlice Q i) u else 0) := by
  let A := projSupport Q
  have hdisj : Disjoint A (B.inN A) := B.disjoint_inN_of_isIndep hAind
  have hin_iff : (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).inN Q ↔
      i ∈ B.inN A ∨ (i ∈ A ∧ u ∈ (H i).inN (fiberSlice Q i)) := by
    simp only [mem_inN, mem_fiberSlice]
    constructor
    · rintro ⟨⟨j, v⟩, hvQ, hB | ⟨heq, hH⟩⟩
      · exact Or.inl ⟨j, mem_projSupport.2 ⟨v, hvQ⟩, hB⟩
      · dsimp only at heq hH; subst heq
        exact Or.inr ⟨mem_projSupport.2 ⟨v, hvQ⟩, ⟨v, hvQ, hH⟩⟩
    · rintro (⟨j, hjA, hB⟩ | ⟨_, v, hvQ, hH⟩)
      · obtain ⟨v, hvQ⟩ := mem_projSupport.1 hjA
        exact ⟨⟨j, v⟩, hvQ, Or.inl hB⟩
      · exact ⟨⟨i, v⟩, hvQ, Or.inr ⟨rfl, hH⟩⟩
  by_cases hin : i ∈ B.inN A
  · have hiNotA : i ∉ A := Finset.disjoint_right.1 hdisj hin
    have hnotQ : (⟨i, u⟩ : Σ j, α j) ∉ Q := fun h => hiNotA (mem_projSupport.2 ⟨u, h⟩)
    have hinQ : (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).inN Q := hin_iff.2 (Or.inl hin)
    change ((if (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).inN Q then (1 : ℝ) else 0) +
        lam * (if (⟨i, u⟩ : Σ j, α j) ∈ Q then (1 : ℝ) else 0)) =
      (if i ∈ B.inN A then (1 : ℝ) else 0) +
        (if i ∈ A then (H i).affineIndicator lam (fiberSlice Q i) u else 0)
    simp only [hinQ, hnotQ, hin, hiNotA, ↓reduceIte, mul_zero, add_zero]
  · by_cases hiA : i ∈ A
    · have hin_eq : ((⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).inN Q) ↔ u ∈ (H i).inN (fiberSlice Q i) := by
        rw [hin_iff]; simp [hin, hiA]
      have hmem_eq : ((⟨i, u⟩ : Σ j, α j) ∈ Q) ↔ u ∈ fiberSlice Q i := (mem_fiberSlice).symm
      change ((if (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).inN Q then (1 : ℝ) else 0) +
          lam * (if (⟨i, u⟩ : Σ j, α j) ∈ Q then (1 : ℝ) else 0)) =
        (if i ∈ B.inN A then (1 : ℝ) else 0) +
          (if i ∈ A then (H i).affineIndicator lam (fiberSlice Q i) u else 0)
      simp only [hin, hiA, ↓reduceIte, zero_add, affineIndicator, hin_eq, hmem_eq]
    · have hnotQ : (⟨i, u⟩ : Σ j, α j) ∉ Q := fun h => hiA (mem_projSupport.2 ⟨u, h⟩)
      have hnotIn : (⟨i, u⟩ : Σ j, α j) ∉ (B.lex H).inN Q := by rw [hin_iff]; simp [hin, hiA]
      change ((if (⟨i, u⟩ : Σ j, α j) ∈ (B.lex H).inN Q then (1 : ℝ) else 0) +
          lam * (if (⟨i, u⟩ : Σ j, α j) ∈ Q then (1 : ℝ) else 0)) =
        (if i ∈ B.inN A then (1 : ℝ) else 0) +
          (if i ∈ A then (H i).affineIndicator lam (fiberSlice Q i) u else 0)
      simp only [hnotIn, hnotQ, hin, hiA, ↓reduceIte, mul_zero, add_zero]

/-- Base external absorption probability `c_i(μ) = Pr_{A ∼ μ}[i ∈ I_B(A)]`. -/
noncomputable def baseInProb (B : Digraph ι) (μ : ProbLaw B.QKSub) (i : ι) : ℝ :=
  ∑ A : B.QKSub, if i ∈ B.inN A.1 then μ A else 0

/-- Base strict-selection probability `a_i(μ) = Pr_{A ∼ μ}[i ∈ A \ E_B(A)]`. -/
noncomputable def baseStrictProb (B : Digraph ι) (μ : ProbLaw B.QKSub) (i : ι) : ℝ :=
  ∑ A : B.QKSub, if i ∈ A.1 \ B.qkBypassSet A.1 then μ A else 0

/-- Base bypass-selection probability `b_i(μ) = Pr_{A ∼ μ}[i ∈ E_B(A)]`. -/
noncomputable def baseBypassProb (B : Digraph ι) (μ : ProbLaw B.QKSub) (i : ι) : ℝ :=
  ∑ A : B.QKSub, if i ∈ B.qkBypassSet A.1 then μ A else 0

/-- Expected affine self-credit coverage marginal `E_{R ∼ π}[h_{λ, R}(u)]` on a fiber digraph `H`. -/
noncomputable def affineMarginal {W : Type*} [Fintype W] [DecidableEq W]
    (H : Digraph W) {P : Finset W → Prop} (lam : ℝ)
    (π : ProbLaw {R : Finset W // P R}) (u : W) : ℝ :=
  ∑ R : {R : Finset W // P R}, π R * H.affineIndicator lam R.1 u

/-- Pushforward of a global quasi-kernel law `ν` on `B[H]` to a base quasi-kernel law on `B`. -/
noncomputable def pushforwardBaseLaw [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (ν : ProbLaw (B.lex H).QKSub) : ProbLaw B.QKSub where
  toFun A := ∑ Q : (B.lex H).QKSub, if projSupport Q.1 = A.1 then ν Q else 0
  nonneg A := Finset.sum_nonneg fun Q _ => by split_ifs; exact ν.nonneg Q; exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ Q : (B.lex H).QKSub,
        (∑ A : B.QKSub, if projSupport Q.1 = A.1 then ν Q else 0) = ν Q := by
      intro Q
      let AQ : B.QKSub := ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
      rw [Finset.sum_eq_single AQ]
      · simp [AQ]
      · intro A _ hne
        have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ AQ) h
    rw [Finset.sum_congr rfl fun Q _ => hinner Q]
    exact ν.sum_eq_one

/-- Conditional strict-fiber law `π_i ∈ Δ(QK(H_i))` given `i ∈ projSupport Q \ E_B(projSupport Q)`. -/
noncomputable def condStrictLaw [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (ν : ProbLaw (B.lex H).QKSub) (i : ι) :
    ProbLaw (H i).QKSub :=
  let μ := pushforwardBaseLaw B H ν
  let a := baseStrictProb B μ i
  if ha : a = 0 then ProbLaw.uniform
  else
    { toFun := fun R =>
        a⁻¹ * ∑ Q : (B.lex H).QKSub,
          if i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
          then ν Q else 0
      nonneg := fun R => by
        have ha_pos : 0 < a := lt_of_le_of_ne
          (Finset.sum_nonneg fun A _ => by split_ifs; exact μ.nonneg A; exact le_rfl)
          (Ne.symm ha)
        exact mul_nonneg (inv_nonneg.2 ha_pos.le)
          (Finset.sum_nonneg fun Q _ => by split_ifs; exact ν.nonneg Q; exact le_rfl)
      sum_eq_one := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ Q : (B.lex H).QKSub,
            (∑ R : (H i).QKSub,
              if i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
              then ν Q else 0) =
            if i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) then ν Q else 0 := by
          intro Q
          by_cases hi : i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1)
          · simp only [hi, true_and]
            let RQ : (H i).QKSub := ⟨fiberSlice Q.1 i, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).2.1 i hi⟩
            rw [Finset.sum_eq_single RQ]
            · simp [RQ]
            · intro R _ hne
              have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ RQ) h
          · simp [hi]
        rw [Finset.sum_congr rfl fun Q _ => hinner Q]
        have hsum : (∑ Q : (B.lex H).QKSub,
            if i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) then ν Q else 0) = a := by
          dsimp only [a, baseStrictProb, μ, pushforwardBaseLaw]
          have hswap : (∑ A : B.QKSub,
              if i ∈ A.1 \ B.qkBypassSet A.1 then
                ∑ Q : (B.lex H).QKSub, if projSupport Q.1 = A.1 then ν Q else 0
              else 0) =
            ∑ Q : (B.lex H).QKSub, ∑ A : B.QKSub,
              if i ∈ A.1 \ B.qkBypassSet A.1 ∧ projSupport Q.1 = A.1 then ν Q else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases h : i ∈ A.1 \ B.qkBypassSet A.1 <;> simp [h]
          rw [hswap]
          refine Finset.sum_congr rfl fun Q _ => ?_
          let AQ : B.QKSub := ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
          rw [Finset.sum_eq_single AQ]
          · simp [AQ]
          · intro A _ hne
            have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ AQ) h
        rw [hsum, inv_mul_cancel₀ ha] }

/-- Conditional bypass-fiber law `σ_i ∈ Δ(Indep⁺(H_i))` given `i ∈ E_B(projSupport Q)`. -/
noncomputable def condBypassLaw [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (ν : ProbLaw (B.lex H).QKSub) (i : ι) :
    ProbLaw (H i).IndepSub :=
  let μ := pushforwardBaseLaw B H ν
  let b := baseBypassProb B μ i
  if hb : b = 0 then ProbLaw.uniform
  else
    { toFun := fun R =>
        b⁻¹ * ∑ Q : (B.lex H).QKSub,
          if i ∈ B.qkBypassSet (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
          then ν Q else 0
      nonneg := fun R => by
        have hb_pos : 0 < b := lt_of_le_of_ne
          (Finset.sum_nonneg fun A _ => by split_ifs; exact μ.nonneg A; exact le_rfl)
          (Ne.symm hb)
        exact mul_nonneg (inv_nonneg.2 hb_pos.le)
          (Finset.sum_nonneg fun Q _ => by split_ifs; exact ν.nonneg Q; exact le_rfl)
      sum_eq_one := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hinner : ∀ Q : (B.lex H).QKSub,
            (∑ R : (H i).IndepSub,
              if i ∈ B.qkBypassSet (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
              then ν Q else 0) =
            if i ∈ B.qkBypassSet (projSupport Q.1) then ν Q else 0 := by
          intro Q
          by_cases hi : i ∈ B.qkBypassSet (projSupport Q.1)
          · simp only [hi, true_and]
            let RQ : (H i).IndepSub := ⟨fiberSlice Q.1 i, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).2.2 i hi⟩
            rw [Finset.sum_eq_single RQ]
            · simp [RQ]
            · intro R _ hne
              have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ RQ) h
          · simp [hi]
        rw [Finset.sum_congr rfl fun Q _ => hinner Q]
        have hsum : (∑ Q : (B.lex H).QKSub,
            if i ∈ B.qkBypassSet (projSupport Q.1) then ν Q else 0) = b := by
          dsimp only [b, baseBypassProb, μ, pushforwardBaseLaw]
          have hswap : (∑ A : B.QKSub,
              if i ∈ B.qkBypassSet A.1 then
                ∑ Q : (B.lex H).QKSub, if projSupport Q.1 = A.1 then ν Q else 0
              else 0) =
            ∑ Q : (B.lex H).QKSub, ∑ A : B.QKSub,
              if i ∈ B.qkBypassSet A.1 ∧ projSupport Q.1 = A.1 then ν Q else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ => ?_
            by_cases h : i ∈ B.qkBypassSet A.1 <;> simp [h]
          rw [hswap]
          refine Finset.sum_congr rfl fun Q _ => ?_
          let AQ : B.QKSub := ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
          rw [Finset.sum_eq_single AQ]
          · simp [AQ]
          · intro A _ hne
            have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ AQ) h
        rw [hsum, inv_mul_cancel₀ hb] }

private lemma condLaw_fiber_expectation_aux [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (ν : ProbLaw (B.lex H).QKSub)
    (i : ι) (ψ : Finset (α i) → ℝ) :
    (∑ Q : (B.lex H).QKSub,
        if i ∈ projSupport Q.1 then ν Q * ψ (fiberSlice Q.1 i) else 0) =
      baseStrictProb B (pushforwardBaseLaw B H ν) i *
        (∑ R : (H i).QKSub, condStrictLaw B H ν i R * ψ R.1) +
      baseBypassProb B (pushforwardBaseLaw B H ν) i *
        (∑ R : (H i).IndepSub, condBypassLaw B H ν i R * ψ R.1) := by
  let μ := pushforwardBaseLaw B H ν
  have hpart1 :
      baseStrictProb B μ i * (∑ R : (H i).QKSub, condStrictLaw B H ν i R * ψ R.1) =
      ∑ Q : (B.lex H).QKSub,
        if i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1)
        then ν Q * ψ (fiberSlice Q.1 i) else 0 := by
    by_cases ha : baseStrictProb B μ i = 0
    · rw [ha, zero_mul]
      symm
      refine Finset.sum_eq_zero fun Q _ => ?_
      split_ifs with hi
      · let AQ : B.QKSub := ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
        have hμ0 : μ AQ = 0 := by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun A _ => by
            split_ifs; exact μ.nonneg A; exact le_rfl).1 ha AQ (Finset.mem_univ AQ)
          simpa [AQ, hi] using hterm
        have hQ0 : ν Q = 0 := by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun Q' _ => by
            split_ifs; exact ν.nonneg Q'; exact le_rfl).1 hμ0 Q (Finset.mem_univ Q)
          simpa [AQ] using hterm
        rw [hQ0, zero_mul]
      · rfl
    · have hcond : ∀ R : (H i).QKSub,
          condStrictLaw B H ν i R =
            (baseStrictProb B μ i)⁻¹ * ∑ Q : (B.lex H).QKSub,
              if i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
              then ν Q else 0 := fun R => by
        simp [condStrictLaw, μ, ha]
      simp_rw [hcond, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hi : i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1)
      · simp only [hi, true_and, ↓reduceIte]
        let RQ : (H i).QKSub := ⟨fiberSlice Q.1 i, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).2.1 i hi⟩
        rw [Finset.sum_eq_single RQ]
        · simp [RQ]
        · intro R _ hne
          have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ RQ) h
      · simp [hi]
  have hpart2 :
      baseBypassProb B μ i * (∑ R : (H i).IndepSub, condBypassLaw B H ν i R * ψ R.1) =
      ∑ Q : (B.lex H).QKSub,
        if i ∈ B.qkBypassSet (projSupport Q.1)
        then ν Q * ψ (fiberSlice Q.1 i) else 0 := by
    by_cases hb : baseBypassProb B μ i = 0
    · rw [hb, zero_mul]
      symm
      refine Finset.sum_eq_zero fun Q _ => ?_
      split_ifs with hi
      · let AQ : B.QKSub := ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
        have hμ0 : μ AQ = 0 := by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun A _ => by
            split_ifs; exact μ.nonneg A; exact le_rfl).1 hb AQ (Finset.mem_univ AQ)
          simpa [AQ, hi] using hterm
        have hQ0 : ν Q = 0 := by
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun Q' _ => by
            split_ifs; exact ν.nonneg Q'; exact le_rfl).1 hμ0 Q (Finset.mem_univ Q)
          simpa [AQ] using hterm
        rw [hQ0, zero_mul]
      · rfl
    · have hcond : ∀ R : (H i).IndepSub,
          condBypassLaw B H ν i R =
            (baseBypassProb B μ i)⁻¹ * ∑ Q : (B.lex H).QKSub,
              if i ∈ B.qkBypassSet (projSupport Q.1) ∧ fiberSlice Q.1 i = R.1
              then ν Q else 0 := fun R => by
        simp [condBypassLaw, μ, hb]
      simp_rw [hcond, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      by_cases hi : i ∈ B.qkBypassSet (projSupport Q.1)
      · simp only [hi, true_and, ↓reduceIte]
        let RQ : (H i).IndepSub := ⟨fiberSlice Q.1 i, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).2.2 i hi⟩
        rw [Finset.sum_eq_single RQ]
        · simp [RQ]
        · intro R _ hne
          have hne' : fiberSlice Q.1 i ≠ R.1 := fun h => hne (Subtype.ext h.symm)
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ RQ) h
      · simp [hi]
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  by_cases hiA : i ∈ projSupport Q.1
  · by_cases hiB : i ∈ B.qkBypassSet (projSupport Q.1)
    · have hns : i ∉ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) :=
        fun h => (Finset.mem_sdiff.1 h).2 hiB
      simp [hiA, hiB, hns]
    · have hs : i ∈ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) :=
        Finset.mem_sdiff.2 ⟨hiA, hiB⟩
      simp [hiA, hiB, hs]
  · have hnb : i ∉ B.qkBypassSet (projSupport Q.1) := fun h => hiA (B.qkBypassSet_subset _ h)
    have hns : i ∉ projSupport Q.1 \ B.qkBypassSet (projSupport Q.1) :=
      fun h => hiA (Finset.mem_sdiff.1 h).1
    simp [hiA, hnb, hns]

/-- Bijection between lifts of a fixed base quasi-kernel `A` and independent fiber choices. -/
private noncomputable def fiberLiftEquiv [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (A : B.QKSub) :
    {Q : (B.lex H).QKSub // projSupport Q.1 = A.1} ≃
      (∀ i : {i // i ∈ A.1 \ B.qkBypassSet A.1}, (H i.1).QKSub) ×
      (∀ i : {i // i ∈ B.qkBypassSet A.1}, (H i.1).IndepSub) where
  toFun Q :=
    (fun i => ⟨fiberSlice Q.1.1 i.1,
        ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩,
     fun i => ⟨fiberSlice Q.1.1 i.1,
        ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)
  invFun fg :=
    let F : ∀ i, Finset (α i) := fun i =>
      if h1 : i ∈ A.1 \ B.qkBypassSet A.1 then (fg.1 ⟨i, h1⟩).1
      else if h2 : i ∈ B.qkBypassSet A.1 then (fg.2 ⟨i, h2⟩).1
      else ∅
    have hne : ∀ i ∈ A.1, (F i).Nonempty := fun i hi => by
      dsimp only [F]
      by_cases hb : i ∈ B.qkBypassSet A.1
      · have hns : i ∉ A.1 \ B.qkBypassSet A.1 := fun h => (Finset.mem_sdiff.1 h).2 hb
        simp only [hns, hb, ↓reduceDIte]
        exact (fg.2 ⟨i, hb⟩).2.1
      · have hs : i ∈ A.1 \ B.qkBypassSet A.1 := Finset.mem_sdiff.2 ⟨hi, hb⟩
        simp only [hs, ↓reduceDIte]
        exact (H i).nonempty_of_isQuasiKernel (fg.1 ⟨i, hs⟩).2
    have hproj : projSupport (A.1.sigma F) = A.1 := projSupport_sigma_eq hne
    have hqk : (B.lex H).IsQuasiKernel (A.1.sigma F) := by
      rw [lex_isQuasiKernel_iff, hproj]
      refine ⟨A.2, ?_, ?_⟩
      · intro i hi
        rw [fiberSlice_sigma_eq (Finset.mem_sdiff.1 hi).1]
        dsimp only [F]
        simp only [hi, ↓reduceDIte]
        exact (fg.1 ⟨i, hi⟩).2
      · intro i hi
        rw [fiberSlice_sigma_eq (B.qkBypassSet_subset A.1 hi)]
        have hns : i ∉ A.1 \ B.qkBypassSet A.1 := fun h => (Finset.mem_sdiff.1 h).2 hi
        dsimp only [F]
        simp only [hns, hi, ↓reduceDIte]
        exact (fg.2 ⟨i, hi⟩).2
    ⟨⟨A.1.sigma F, hqk⟩, hproj⟩
  left_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    ext ⟨i, u⟩
    simp only [Finset.mem_sigma]
    constructor
    · rintro ⟨hiA, huF⟩
      by_cases hb : i ∈ B.qkBypassSet A.1
      · have hns : i ∉ A.1 \ B.qkBypassSet A.1 := fun h => (Finset.mem_sdiff.1 h).2 hb
        simp only [hns, hb, ↓reduceDIte, mem_fiberSlice] at huF
        exact huF
      · have hs : i ∈ A.1 \ B.qkBypassSet A.1 := Finset.mem_sdiff.2 ⟨hiA, hb⟩
        simp only [hs, ↓reduceDIte, mem_fiberSlice] at huF
        exact huF
    · intro huQ
      have hiA : i ∈ A.1 := by rw [← Q.2]; exact mem_projSupport.2 ⟨u, huQ⟩
      refine ⟨hiA, ?_⟩
      by_cases hb : i ∈ B.qkBypassSet A.1
      · have hns : i ∉ A.1 \ B.qkBypassSet A.1 := fun h => (Finset.mem_sdiff.1 h).2 hb
        simp only [hns, hb, ↓reduceDIte, mem_fiberSlice]
        exact huQ
      · have hs : i ∈ A.1 \ B.qkBypassSet A.1 := Finset.mem_sdiff.2 ⟨hiA, hb⟩
        simp only [hs, ↓reduceDIte, mem_fiberSlice]
        exact huQ
  right_inv fg := by
    rcases fg with ⟨f, g⟩
    apply Prod.ext
    · funext i
      apply Subtype.ext
      dsimp only
      rw [fiberSlice_sigma_eq (Finset.mem_sdiff.1 i.2).1]
      simp [i.2]
    · funext i
      apply Subtype.ext
      dsimp only
      rw [fiberSlice_sigma_eq (B.qkBypassSet_subset A.1 i.2)]
      have hns : i.1 ∉ A.1 \ B.qkBypassSet A.1 := fun h => (Finset.mem_sdiff.1 h).2 i.2
      simp [hns, i.2]

private lemma sum_fiberLift_prod_aux [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (A : B.QKSub)
    (φ : ∀ i, (H i).QKSub → ℝ) (ψ : ∀ i, (H i).IndepSub → ℝ) :
    (∑ Q : {Q : (B.lex H).QKSub // projSupport Q.1 = A.1},
        (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
            φ i.1 ⟨fiberSlice Q.1.1 i.1,
              ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
        (∏ i : {i // i ∈ B.qkBypassSet A.1},
            ψ i.1 ⟨fiberSlice Q.1.1 i.1,
              ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)) =
      (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1}, ∑ R : (H i.1).QKSub, φ i.1 R) *
      (∏ i : {i // i ∈ B.qkBypassSet A.1}, ∑ R : (H i.1).IndepSub, ψ i.1 R) := by
  refine (Fintype.sum_equiv (fiberLiftEquiv B H A) _
    (fun fg =>
      (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1}, φ i.1 (fg.1 i)) *
      (∏ i : {i // i ∈ B.qkBypassSet A.1}, ψ i.1 (fg.2 i)))
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Fintype.prod_sum, ← Fintype.prod_sum]

private lemma prodLiftWeight_eq_aux [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i))
    (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub)
    (Q : (B.lex H).QKSub) (A : B.QKSub) (h : projSupport Q.1 = A.1) :
    (let hQ := (lex_isQuasiKernel_iff B H Q.1).1 Q.2
     let A' : B.QKSub := ⟨projSupport Q.1, hQ.1⟩
     μ A' *
       (∏ i : {i // i ∈ A'.1 \ B.qkBypassSet A'.1}, π i.1 ⟨fiberSlice Q.1 i.1, hQ.2.1 i.1 i.2⟩) *
       (∏ i : {i // i ∈ B.qkBypassSet A'.1}, σ i.1 ⟨fiberSlice Q.1 i.1, hQ.2.2 i.1 i.2⟩)) =
    μ A *
      ((∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
          π i.1 ⟨fiberSlice Q.1 i.1,
            ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).2.1 i.1 (by rw [h]; exact i.2)⟩) *
       (∏ i : {i // i ∈ B.qkBypassSet A.1},
          σ i.1 ⟨fiberSlice Q.1 i.1,
            ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).2.2 i.1 (by rw [h]; exact i.2)⟩)) := by
  rcases A with ⟨As, hAs⟩
  dsimp only at h
  subst h
  simp only [mul_assoc]

/-- Independent-sampling product law `ν ∈ Δ(QK(B[H]))` constructed from `(μ, π, σ)`. -/
noncomputable def prodLiftProbLaw [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i))
    (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub) :
    ProbLaw (B.lex H).QKSub where
  toFun Q :=
    let hQ := (lex_isQuasiKernel_iff B H Q.1).1 Q.2
    let A : B.QKSub := ⟨projSupport Q.1, hQ.1⟩
    μ A *
      (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1}, π i.1 ⟨fiberSlice Q.1 i.1, hQ.2.1 i.1 i.2⟩) *
      (∏ i : {i // i ∈ B.qkBypassSet A.1}, σ i.1 ⟨fiberSlice Q.1 i.1, hQ.2.2 i.1 i.2⟩)
  nonneg Q := by
    refine mul_nonneg (mul_nonneg (μ.nonneg _) ?_) ?_
    · exact Finset.prod_nonneg fun i _ => (π i.1).nonneg _
    · exact Finset.prod_nonneg fun i _ => (σ i.1).nonneg _
  sum_eq_one := by
    let proj : (B.lex H).QKSub → B.QKSub :=
      fun Q => ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
    rw [← Fintype.sum_fiberwise proj]
    have hterm : ∀ A : B.QKSub,
        (∑ Q : {Q : (B.lex H).QKSub // proj Q = A},
          let hQ := (lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2
          let A' : B.QKSub := ⟨projSupport Q.1.1, hQ.1⟩
          μ A' *
            (∏ i : {i // i ∈ A'.1 \ B.qkBypassSet A'.1}, π i.1 ⟨fiberSlice Q.1.1 i.1, hQ.2.1 i.1 i.2⟩) *
            (∏ i : {i // i ∈ B.qkBypassSet A'.1}, σ i.1 ⟨fiberSlice Q.1.1 i.1, hQ.2.2 i.1 i.2⟩)) =
        μ A := by
      intro A
      let eSub : {Q : (B.lex H).QKSub // proj Q = A} ≃
          {Q : (B.lex H).QKSub // projSupport Q.1 = A.1} :=
        Equiv.subtypeEquivRight fun Q => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
      rw [Fintype.sum_equiv eSub _
        (fun Q => μ A *
          ((∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
              π i.1 ⟨fiberSlice Q.1.1 i.1,
                ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
           (∏ i : {i // i ∈ B.qkBypassSet A.1},
              σ i.1 ⟨fiberSlice Q.1.1 i.1,
                ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))
        (fun Q => prodLiftWeight_eq_aux B H μ π σ Q.1 A (congrArg Subtype.val Q.2))]
      rw [← Finset.mul_sum, sum_fiberLift_prod_aux B H A (fun i R => π i R) (fun i R => σ i R)]
      simp [ProbLaw.sum_eq_one]
    simp_rw [hterm]
    exact μ.sum_eq_one

private lemma pushforward_prodLiftProbLaw [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i))
    (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub) :
    pushforwardBaseLaw B H (prodLiftProbLaw B H μ π σ) = μ := by
  ext A
  simp only [pushforwardBaseLaw]
  let proj : (B.lex H).QKSub → B.QKSub :=
    fun Q => ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
  rw [← Fintype.sum_fiberwise proj, Finset.sum_eq_single A]
  · let eSub : {Q : (B.lex H).QKSub // proj Q = A} ≃
        {Q : (B.lex H).QKSub // projSupport Q.1 = A.1} :=
      Equiv.subtypeEquivRight fun Q => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [Fintype.sum_equiv eSub _
      (fun Q => μ A *
        ((∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
            π i.1 ⟨fiberSlice Q.1.1 i.1,
              ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
         (∏ i : {i // i ∈ B.qkBypassSet A.1},
            σ i.1 ⟨fiberSlice Q.1.1 i.1,
              ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
    · rw [← Finset.mul_sum, sum_fiberLift_prod_aux B H A (fun i R => π i R) (fun i R => σ i R)]
      simp [ProbLaw.sum_eq_one]
    · intro Q
      have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
      simp only [hproj, ↓reduceIte, eSub, Equiv.subtypeEquivRight_apply_coe]
      exact prodLiftWeight_eq_aux B H μ π σ Q.1 A hproj
  · intro A' _ hne
    refine Finset.sum_eq_zero fun Q _ => ?_
    have hne' : projSupport Q.1.1 ≠ A.1 := by
      have hproj : projSupport Q.1.1 = A'.1 := congrArg Subtype.val Q.2
      rw [hproj]
      exact fun h => hne (Subtype.ext h)
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ A) h

private lemma prodLiftProbLaw_fiber_expectation [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i))
    (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub)
    (i₀ : ι) (ψ : Finset (α i₀) → ℝ) :
    (∑ Q : (B.lex H).QKSub,
        if i₀ ∈ projSupport Q.1 then prodLiftProbLaw B H μ π σ Q * ψ (fiberSlice Q.1 i₀) else 0) =
      baseStrictProb B μ i₀ * (∑ R : (H i₀).QKSub, π i₀ R * ψ R.1) +
      baseBypassProb B μ i₀ * (∑ R : (H i₀).IndepSub, σ i₀ R * ψ R.1) := by
  let proj : (B.lex H).QKSub → B.QKSub :=
    fun Q => ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
  rw [← Fintype.sum_fiberwise proj]
  have hterm : ∀ A : B.QKSub,
      (∑ Q : {Q : (B.lex H).QKSub // proj Q = A},
        if i₀ ∈ projSupport Q.1.1 then
          prodLiftProbLaw B H μ π σ Q.1 * ψ (fiberSlice Q.1.1 i₀)
        else 0) =
      (if i₀ ∈ A.1 \ B.qkBypassSet A.1 then μ A else 0) * (∑ R : (H i₀).QKSub, π i₀ R * ψ R.1) +
      (if i₀ ∈ B.qkBypassSet A.1 then μ A else 0) * (∑ R : (H i₀).IndepSub, σ i₀ R * ψ R.1) := by
    intro A
    let eSub : {Q : (B.lex H).QKSub // proj Q = A} ≃
        {Q : (B.lex H).QKSub // projSupport Q.1 = A.1} :=
      Equiv.subtypeEquivRight fun Q => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    by_cases hiA : i₀ ∈ A.1
    · by_cases hiB : i₀ ∈ B.qkBypassSet A.1
      · have hns : i₀ ∉ A.1 \ B.qkBypassSet A.1 := fun h => (Finset.mem_sdiff.1 h).2 hiB
        simp only [hiB, hns, ↓reduceIte, zero_mul, zero_add]
        let fByp : ∀ i, (H i).IndepSub → ℝ := fun i R =>
          if h : i = i₀ then σ i R * ψ (h ▸ R.1) else σ i R
        rw [Fintype.sum_equiv eSub _
          (fun Q => μ A *
            ((∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
                π i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
             (∏ i : {i // i ∈ B.qkBypassSet A.1},
                fByp i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
        · rw [← Finset.mul_sum, sum_fiberLift_prod_aux B H A (fun i R => π i R) fByp]
          have hP1 : (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1}, ∑ R : (H i.1).QKSub, π i.1 R) = 1 :=
            Finset.prod_eq_one fun i _ => (π i.1).sum_eq_one
          have hP2 : (∏ i : {i // i ∈ B.qkBypassSet A.1}, ∑ R : (H i.1).IndepSub, fByp i.1 R) =
              ∑ R : (H i₀).IndepSub, σ i₀ R * ψ R.1 := by
            let idx : {i // i ∈ B.qkBypassSet A.1} := ⟨i₀, hiB⟩
            rw [Finset.prod_eq_single idx]
            · simp [idx, fByp]
            · intro i _ hne
              have hne' : i.1 ≠ i₀ := fun h => hne (Subtype.ext h)
              simp [fByp, hne', (σ i.1).sum_eq_one]
            · intro h; exact absurd (Finset.mem_univ idx) h
          rw [hP1, one_mul, hP2]
        · intro Q
          have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
          simp only [hproj, hiA, ↓reduceIte, eSub, Equiv.subtypeEquivRight_apply_coe]
          rw [show prodLiftProbLaw B H μ π σ Q.1 = _ from prodLiftWeight_eq_aux B H μ π σ Q.1 A hproj]
          let idx : {i // i ∈ B.qkBypassSet A.1} := ⟨i₀, hiB⟩
          have hP2eq :
              (∏ i : {i // i ∈ B.qkBypassSet A.1},
                fByp i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩) =
              (∏ i : {i // i ∈ B.qkBypassSet A.1},
                σ i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩) *
              ψ (fiberSlice Q.1.1 i₀) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
            have hrest :
                (∏ i ∈ Finset.univ.erase idx,
                  fByp i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩) =
                ∏ i ∈ Finset.univ.erase idx,
                  σ i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [hproj]; exact i.2)⟩ := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i.1 ≠ i₀ := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
              simp [fByp, hne]
            rw [hrest]
            simp only [fByp, idx, ↓reduceDIte]
            ring
          rw [hP2eq]
          ring
      · have hs : i₀ ∈ A.1 \ B.qkBypassSet A.1 := Finset.mem_sdiff.2 ⟨hiA, hiB⟩
        simp only [hiB, hs, ↓reduceIte, zero_mul, add_zero]
        let fStr : ∀ i, (H i).QKSub → ℝ := fun i R =>
          if h : i = i₀ then π i R * ψ (h ▸ R.1) else π i R
        rw [Fintype.sum_equiv eSub _
          (fun Q => μ A *
            ((∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
                fStr i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [Q.2]; exact i.2)⟩) *
             (∏ i : {i // i ∈ B.qkBypassSet A.1},
                σ i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.2 i.1 (by rw [Q.2]; exact i.2)⟩)))]
        · rw [← Finset.mul_sum, sum_fiberLift_prod_aux B H A fStr (fun i R => σ i R)]
          have hP1 : (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1}, ∑ R : (H i.1).QKSub, fStr i.1 R) =
              ∑ R : (H i₀).QKSub, π i₀ R * ψ R.1 := by
            let idx : {i // i ∈ A.1 \ B.qkBypassSet A.1} := ⟨i₀, hs⟩
            rw [Finset.prod_eq_single idx]
            · simp [idx, fStr]
            · intro i _ hne
              have hne' : i.1 ≠ i₀ := fun h => hne (Subtype.ext h)
              simp [fStr, hne', (π i.1).sum_eq_one]
            · intro h; exact absurd (Finset.mem_univ idx) h
          have hP2 : (∏ i : {i // i ∈ B.qkBypassSet A.1}, ∑ R : (H i.1).IndepSub, σ i.1 R) = 1 :=
            Finset.prod_eq_one fun i _ => (σ i.1).sum_eq_one
          rw [hP1, hP2, mul_one]
        · intro Q
          have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
          simp only [hproj, hiA, ↓reduceIte, eSub, Equiv.subtypeEquivRight_apply_coe]
          rw [show prodLiftProbLaw B H μ π σ Q.1 = _ from prodLiftWeight_eq_aux B H μ π σ Q.1 A hproj]
          let idx : {i // i ∈ A.1 \ B.qkBypassSet A.1} := ⟨i₀, hs⟩
          have hP1eq :
              (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
                fStr i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) =
              (∏ i : {i // i ∈ A.1 \ B.qkBypassSet A.1},
                π i.1 ⟨fiberSlice Q.1.1 i.1,
                  ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) *
              ψ (fiberSlice Q.1.1 i₀) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
            have hrest :
                (∏ i ∈ Finset.univ.erase idx,
                  fStr i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩) =
                ∏ i ∈ Finset.univ.erase idx,
                  π i.1 ⟨fiberSlice Q.1.1 i.1,
                    ((lex_isQuasiKernel_iff B H Q.1.1).1 Q.1.2).2.1 i.1 (by rw [hproj]; exact i.2)⟩ := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i.1 ≠ i₀ := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
              simp [fStr, hne]
            rw [hrest]
            simp only [fStr, idx, ↓reduceDIte]
            ring
          rw [hP1eq]
          ring
    · have hnb : i₀ ∉ B.qkBypassSet A.1 := fun h => hiA (B.qkBypassSet_subset A.1 h)
      have hns : i₀ ∉ A.1 \ B.qkBypassSet A.1 := fun h => hiA (Finset.mem_sdiff.1 h).1
      simp only [hnb, hns, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_eq_zero fun Q _ => ?_
      have hproj : projSupport Q.1.1 = A.1 := congrArg Subtype.val Q.2
      simp [hproj, hiA]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

private lemma affine_expectation_split [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (lam : ℝ)
    (ν : ProbLaw (B.lex H).QKSub) (i : ι) (u : α i) :
    (∑ Q : (B.lex H).QKSub, ν Q * (B.lex H).affineIndicator lam Q.1 ⟨i, u⟩) =
      baseInProb B (pushforwardBaseLaw B H ν) i +
      ∑ Q : (B.lex H).QKSub,
        if i ∈ projSupport Q.1 then ν Q * (H i).affineIndicator lam (fiberSlice Q.1 i) u else 0 := by
  have hc : baseInProb B (pushforwardBaseLaw B H ν) i =
      ∑ Q : (B.lex H).QKSub, if i ∈ B.inN (projSupport Q.1) then ν Q else 0 := by
    simp only [baseInProb, pushforwardBaseLaw]
    have hswap : (∑ A : B.QKSub,
        if i ∈ B.inN A.1 then
          ∑ Q : (B.lex H).QKSub, if projSupport Q.1 = A.1 then ν Q else 0
        else 0) =
      ∑ Q : (B.lex H).QKSub, ∑ A : B.QKSub,
        if i ∈ B.inN A.1 ∧ projSupport Q.1 = A.1 then ν Q else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      by_cases h : i ∈ B.inN A.1 <;> simp [h]
    rw [hswap]
    refine Finset.sum_congr rfl fun Q _ => ?_
    let AQ : B.QKSub := ⟨projSupport Q.1, ((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1⟩
    rw [Finset.sum_eq_single AQ]
    · simp [AQ]
    · intro A _ hne
      have hne' : projSupport Q.1 ≠ A.1 := fun h => hne (Subtype.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ AQ) h
  rw [hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have hAind : B.IsIndep (projSupport Q.1) := (((lex_isQuasiKernel_iff B H Q.1).1 Q.2).1).1
  rw [lex_affineIndicator_eq B H hAind lam i u]
  split_ifs <;> ring

omit [DecidableEq ι] [(i : ι) → DecidableEq (α i)] in
/-- Witness that `Finset.univ` on a sigma type with nonempty base and fibers is nonempty. -/
lemma univ_sigma_nonempty [Nonempty ι] [∀ i, Nonempty (α i)] :
    (Finset.univ : Finset (Σ i, α i)).Nonempty :=
  ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩, Finset.mem_univ _⟩

/-- **One-Parameter Affine Self-Credit Coupled-Polytope Substitution Theorem (Exact Equality):**
For EVERY nonempty finite loopless base `B`, EVERY family of nonempty finite loopless fibers `H i`,
and EVERY self-credit parameter `λ ∈ [0, 1]`, the affine coverage invariant `γ_cov^(λ)(B[H])` equals
the exact coupled-polytope supremum over `(μ, π, σ)`:
`sup_{μ, π, σ} min_{i, u} (c_i(μ) + a_i(μ) E_{π_i}[h_λ(u)] + b_i(μ) E_{σ_i}[h_λ(u)])`. -/
theorem lex_gammaAffineCov_coupled_polytope_eq [Nonempty ι] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (B.lex H).gammaAffineCov lam =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal (H x.1) lam (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal (H x.1) lam (σ x.1) x.2} := by
  have : Nonempty (Σ i, α i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  rw [(B.lex H).gammaAffineCov_eq_primal_sSup hlam0 hlam1]
  congr 1
  ext t
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ν, rfl⟩
    refine ⟨pushforwardBaseLaw B H ν, condStrictLaw B H ν, condBypassLaw B H ν, ?_⟩
    congr 1
    funext ⟨i, u⟩
    rw [affine_expectation_split B H lam ν i u,
      condLaw_fiber_expectation_aux B H ν i (fun R => (H i).affineIndicator lam R u), ← add_assoc]
    rfl
  · rintro ⟨μ, π, σ, ht⟩
    refine ⟨prodLiftProbLaw B H μ π σ, ?_⟩
    rw [ht]
    congr 1
    funext ⟨i, u⟩
    rw [affine_expectation_split B H lam (prodLiftProbLaw B H μ π σ) i u,
      pushforward_prodLiftProbLaw B H μ π σ,
      prodLiftProbLaw_fiber_expectation B H μ π σ i (fun R => (H i).affineIndicator lam R u),
      ← add_assoc]
    rfl

/-- **Exact Attainment of the Coupled-Polytope Optimum for All `λ ∈ [0, 1]`:**
The coupled-polytope supremum in `lex_gammaAffineCov_coupled_polytope_eq` is attained by an explicit
triple `(μ, π, σ)` of probability laws achieving `γ_cov^(λ)(B[H])` at every vertex `⟨i, u⟩`, and no
triple `(μ', π', σ')` can exceed `γ_cov^(λ)(B[H])`. -/
theorem lex_gammaAffineCov_coupled_polytope_attained [Nonempty ι] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      ∀ x : Σ i, α i,
        (B.lex H).gammaAffineCov lam ≤
          baseInProb B μ x.1 +
          baseStrictProb B μ x.1 * affineMarginal (H x.1) lam (π x.1) x.2 +
          baseBypassProb B μ x.1 * affineMarginal (H x.1) lam (σ x.1) x.2) ∧
    (∀ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      (Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
        baseInProb B μ x.1 +
        baseStrictProb B μ x.1 * affineMarginal (H x.1) lam (π x.1) x.2 +
        baseBypassProb B μ x.1 * affineMarginal (H x.1) lam (σ x.1) x.2) ≤
      (B.lex H).gammaAffineCov lam) := by
  have : Nonempty (Σ i, α i) := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  constructor
  · obtain ⟨ν, hν⟩ := ((B.lex H).hasAffineCovGe_iff_exists_probLaw lam _).1
      (((B.lex H).hasAffineCovGe_iff_le_gammaAffineCov hlam0 hlam1 _).2 le_rfl)
    refine ⟨pushforwardBaseLaw B H ν, condStrictLaw B H ν, condBypassLaw B H ν, fun ⟨i, u⟩ => ?_⟩
    have h := hν ⟨i, u⟩
    rw [affine_expectation_split B H lam ν i u,
      condLaw_fiber_expectation_aux B H ν i (fun R => (H i).affineIndicator lam R u),
      ← add_assoc] at h
    exact h
  · intro μ π σ
    rw [← (B.lex H).hasAffineCovGe_iff_le_gammaAffineCov hlam0 hlam1,
      (B.lex H).hasAffineCovGe_iff_exists_probLaw]
    refine ⟨prodLiftProbLaw B H μ π σ, fun ⟨i, u⟩ => ?_⟩
    have hinf := Finset.inf'_le (f := fun x : Σ j, α j =>
      baseInProb B μ x.1 +
      baseStrictProb B μ x.1 * affineMarginal (H x.1) lam (π x.1) x.2 +
      baseBypassProb B μ x.1 * affineMarginal (H x.1) lam (σ x.1) x.2) (Finset.mem_univ ⟨i, u⟩)
    rw [affine_expectation_split B H lam (prodLiftProbLaw B H μ π σ) i u,
      pushforward_prodLiftProbLaw B H μ π σ,
      prodLiftProbLaw_fiber_expectation B H μ π σ i (fun R => (H i).affineIndicator lam R u),
      ← add_assoc]
    exact hinf

/-- **Full-Credit Coupled-Polytope Substitution Theorem (`λ = 1`):**
Exact coupled-polytope characterization of `γ_cov(B[H])`. -/
theorem lex_gammaCov_coupled_polytope_eq [Nonempty ι] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.lex H).gammaCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal (H x.1) 1 (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal (H x.1) 1 (σ x.1) x.2} := by
  simpa only [gammaAffineCov_one] using
    lex_gammaAffineCov_coupled_polytope_eq B H zero_le_one le_rfl

/-- **Half-Credit Coupled-Polytope Substitution Theorem (`λ = 1 / 2`):**
Exact coupled-polytope characterization of `γ_cov^(1/2)(B[H])`. -/
theorem lex_gammaHalfCov_coupled_polytope_eq [Nonempty ι] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.lex H).gammaHalfCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
          t = Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (σ x.1) x.2} := by
  rw [← (B.lex H).gammaAffineCov_half]
  exact lex_gammaAffineCov_coupled_polytope_eq B H (by norm_num) (by norm_num)

/-- **Half-Credit Coupled-Polytope Exact Attainment (`λ = 1 / 2`).** -/
theorem lex_gammaHalfCov_coupled_polytope_attained [Nonempty ι] [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (∃ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      ∀ x : Σ i, α i,
        (B.lex H).gammaHalfCov ≤
          baseInProb B μ x.1 +
          baseStrictProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
          baseBypassProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (σ x.1) x.2) ∧
    (∀ (μ : ProbLaw B.QKSub) (π : ∀ i, ProbLaw (H i).QKSub) (σ : ∀ i, ProbLaw (H i).IndepSub),
      (Finset.univ.inf' univ_sigma_nonempty fun x : Σ i, α i =>
        baseInProb B μ x.1 +
        baseStrictProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (π x.1) x.2 +
        baseBypassProb B μ x.1 * affineMarginal (H x.1) (1 / 2) (σ x.1) x.2) ≤
      (B.lex H).gammaHalfCov) := by
  rw [← (B.lex H).gammaAffineCov_half]
  exact lex_gammaAffineCov_coupled_polytope_attained B H (by norm_num) (by norm_num)

/-- **Uniform Blow-Up Affine Coupled-Polytope Substitution Theorem (`B.prodLex H`, all `λ ∈ [0, 1]`):**
Exact coupled-polytope characterization of `γ_cov^(λ)(B[H])` on `V × W`. -/
theorem prodLex_gammaAffineCov_coupled_polytope_eq {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    (B : Digraph V) (H : Digraph W) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    (B.prodLex H).gammaAffineCov lam =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : V → ProbLaw H.QKSub) (σ : V → ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal H lam (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal H lam (σ x.1) x.2} := by
  let e : V × W ≃ Σ _ : V, W := (Equiv.sigmaEquivProd V W).symm
  have hcomap : B.prodLex H = (B.lex (fun _ : V => H)).comap e := by
    apply Digraph.ext
    intro ⟨i, u⟩ ⟨j, v⟩
    simp only [prodLex, comap, lex, e, Equiv.sigmaEquivProd_symm_apply]
    constructor
    · rintro (hB | ⟨rfl, hH⟩)
      · exact Or.inl hB
      · exact Or.inr ⟨rfl, hH⟩
    · rintro (hB | ⟨heq, hH⟩)
      · exact Or.inl hB
      · subst heq; exact Or.inr ⟨rfl, hH⟩
  rw [hcomap, comap_gammaAffineCov, lex_gammaAffineCov_coupled_polytope_eq B (fun _ => H) hlam0 hlam1]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨μ, π, σ, ht⟩ <;> refine ⟨μ, π, σ, ?_⟩ <;> rw [ht]
  · apply le_antisymm
    · refine Finset.le_inf' Finset.univ_nonempty _ fun x _ => ?_
      exact Finset.inf'_le _ (Finset.mem_univ (e x))
    · refine Finset.le_inf' univ_sigma_nonempty _ fun x _ => ?_
      exact Finset.inf'_le _ (Finset.mem_univ (e.symm x))
  · apply le_antisymm
    · refine Finset.le_inf' univ_sigma_nonempty _ fun x _ => ?_
      exact Finset.inf'_le _ (Finset.mem_univ (e.symm x))
    · refine Finset.le_inf' Finset.univ_nonempty _ fun x _ => ?_
      exact Finset.inf'_le _ (Finset.mem_univ (e x))

/-- **Uniform Blow-Up Full-Credit Coupled-Polytope Theorem (`λ = 1`).** -/
theorem prodLex_gammaCov_coupled_polytope_eq {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    (B : Digraph V) (H : Digraph W) :
    (B.prodLex H).gammaCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : V → ProbLaw H.QKSub) (σ : V → ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal H 1 (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal H 1 (σ x.1) x.2} := by
  rw [← (B.prodLex H).gammaAffineCov_one]
  exact prodLex_gammaAffineCov_coupled_polytope_eq B H zero_le_one le_rfl

/-- **Uniform Blow-Up Half-Credit Coupled-Polytope Theorem (`λ = 1 / 2`).** -/
theorem prodLex_gammaHalfCov_coupled_polytope_eq {V W : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W] [Nonempty W]
    (B : Digraph V) (H : Digraph W) :
    (B.prodLex H).gammaHalfCov =
      sSup {t : ℝ |
        ∃ (μ : ProbLaw B.QKSub) (π : V → ProbLaw H.QKSub) (σ : V → ProbLaw H.IndepSub),
          t = Finset.univ.inf' Finset.univ_nonempty fun x : V × W =>
            baseInProb B μ x.1 +
            baseStrictProb B μ x.1 * affineMarginal H (1 / 2) (π x.1) x.2 +
            baseBypassProb B μ x.1 * affineMarginal H (1 / 2) (σ x.1) x.2} := by
  rw [← (B.prodLex H).gammaAffineCov_half]
  exact prodLex_gammaAffineCov_coupled_polytope_eq B H (by norm_num) (by norm_num)

/-- **General One-Parameter Scalar Renormalization Lower Bound (`B[H]`):**
For ANY parameters `λ, η ∈ [0, 1]` and threshold `θ : ℝ`, if every nonempty fiber `H i` satisfies
`HasAffineCovGe (H i) lam η` and `B` satisfies `HasAffineCovGe B η θ`, then `B[H]` satisfies
`HasAffineCovGe (B.lex H) lam θ`. -/
theorem lex_hasAffineCovGe_of_fibers [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) {lam η θ : ℝ}
    (hB : B.HasAffineCovGe η θ) (hH : ∀ i : ι, (H i).HasAffineCovGe lam η) :
    (B.lex H).HasAffineCovGe lam θ := by
  intro f hf
  let g : ι → ℝ := fun i => ∑ v : α i, f ⟨i, v⟩
  have hg : ∀ i : ι, 0 ≤ g i := fun i => Finset.sum_nonneg fun v _ => hf ⟨i, v⟩
  obtain ⟨A, hA, hBcov⟩ := hB g hg
  have hchoice : ∀ i : ι, ∃ Qi : Finset (α i),
      (H i).IsQuasiKernel Qi ∧ η * g i ≤ (H i).affineWeight lam (fun v => f ⟨i, v⟩) Qi :=
    fun i => hH i (fun v => f ⟨i, v⟩) (fun v => hf ⟨i, v⟩)
  choose Q_fib hQ_fib_qk hQ_fib_cov using hchoice
  let Q : Finset (Σ i, α i) := A.sigma Q_fib
  have hproj : projSupport Q = A :=
    projSupport_sigma_eq fun i _ => (H i).nonempty_of_isQuasiKernel (hQ_fib_qk i)
  have hQ_qk : (B.lex H).IsQuasiKernel Q := by
    rw [lex_isQuasiKernel_iff, hproj]
    refine ⟨hA, ?_, ?_⟩
    · intro i hi
      rw [fiberSlice_sigma_eq (Finset.mem_sdiff.1 hi).1]
      exact hQ_fib_qk i
    · intro i hi
      rw [fiberSlice_sigma_eq (B.qkBypassSet_subset A hi)]
      exact ⟨(H i).nonempty_of_isQuasiKernel (hQ_fib_qk i), (hQ_fib_qk i).1⟩
  refine ⟨Q, hQ_qk, ?_⟩
  have hsum_tot : ∑ x : Σ i, α i, f x = ∑ i : ι, g i := Fintype.sum_sigma f
  have hweight : (B.lex H).affineWeight lam f Q =
      (∑ i ∈ B.inN A, g i) + ∑ i ∈ A, (H i).affineWeight lam (fun v => f ⟨i, v⟩) (Q_fib i) := by
    rw [(B.lex H).affineWeight_eq_sum_indicator, Fintype.sum_sigma]
    have hpt : ∀ i : ι, (∑ u : α i, f ⟨i, u⟩ * (B.lex H).affineIndicator lam Q ⟨i, u⟩) =
        (if i ∈ B.inN A then g i else 0) +
        (if i ∈ A then (H i).affineWeight lam (fun v => f ⟨i, v⟩) (Q_fib i) else 0) := by
      intro i
      have hterm : ∀ u : α i, f ⟨i, u⟩ * (B.lex H).affineIndicator lam Q ⟨i, u⟩ =
          (if i ∈ B.inN A then f ⟨i, u⟩ else 0) +
          (if i ∈ A then f ⟨i, u⟩ * (H i).affineIndicator lam (Q_fib i) u else 0) := by
        intro u
        rw [lex_affineIndicator_eq B H (hproj.symm ▸ hA.1) lam i u, hproj]
        by_cases hiA : i ∈ A
        · rw [fiberSlice_sigma_eq hiA]; split_ifs <;> ring
        · split_ifs <;> ring
      rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_add_distrib]
      congr 1
      · by_cases h : i ∈ B.inN A <;> simp [h, g]
      · by_cases h : i ∈ A <;> simp [h, affineWeight_eq_sum_indicator]
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
    congr 1 <;> rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_A : η * (∑ i ∈ A, g i) ≤
      ∑ i ∈ A, (H i).affineWeight lam (fun v => f ⟨i, v⟩) (Q_fib i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hQ_fib_cov i
  rw [hsum_tot, hweight]
  rw [affineWeight] at hBcov
  linarith

/-- Fixed-point lexicographic substitution closure: `HasAffineCovGe D λ λ` is closed under
arbitrary lexicographic substitution for every `λ : ℝ`. -/
theorem lex_hasAffineCovGe_fixedPoint [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (lam : ℝ)
    (hB : B.HasAffineCovGe lam lam) (hH : ∀ i : ι, (H i).HasAffineCovGe lam lam) :
    (B.lex H).HasAffineCovGe lam lam :=
  lex_hasAffineCovGe_of_fibers B H hB hH

end CoupledPolytopeLex

/-! ### Parametric Strong-Prime Renormalization Equivalence for Arbitrary `λ ∈ [0, 1]` -/

section ParametricStrongPrime

private lemma hasAffineCovGe_induce_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {W : Finset V} {lam θ : ℝ} :
    (D.induce W).HasAffineCovGe lam θ ↔
      ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
        ∃ Q : Finset V, D.IsQuasiKernelOn W Q ∧
          θ * (∑ v ∈ W, f v) ≤ (∑ v ∈ D.inN Q ∩ W, f v) + lam * (∑ v ∈ Q, f v) := by
  let emb : {v : V // v ∈ W} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  constructor
  · intro h f hf
    obtain ⟨Q, hQ, hcov⟩ := h (fun v => f v.1) (fun v => hf v.1)
    let Q' : Finset V := Q.map emb
    refine ⟨Q', (D.isQuasiKernel_induce_iff).1 hQ, ?_⟩
    have hsumW : ∑ v : {v : V // v ∈ W}, f v.1 = ∑ v ∈ W, f v := by
      rw [← Finset.sum_coe_sort W f]
    have hsumQ : ∑ v ∈ Q, f v.1 = ∑ v ∈ Q', f v := by
      rw [Finset.sum_map]; rfl
    have hmap_in : ((D.induce W).inN Q).map emb = D.inN Q' ∩ W := by
      ext v
      simp only [Finset.mem_map, Finset.mem_inter, mem_inN, emb, Function.Embedding.coeFn_mk, Q']
      constructor
      · rintro ⟨x, ⟨y, hyQ, hadj⟩, rfl⟩
        exact ⟨⟨y.1, ⟨y, hyQ, rfl⟩, hadj⟩, x.2⟩
      · rintro ⟨⟨y, ⟨z, hzQ, rfl⟩, hadj⟩, hvW⟩
        exact ⟨⟨v, hvW⟩, ⟨z, hzQ, hadj⟩, rfl⟩
    have hsumIn : ∑ v ∈ (D.induce W).inN Q, f v.1 = ∑ v ∈ D.inN Q' ∩ W, f v := by
      rw [← hmap_in, Finset.sum_map]; rfl
    rw [affineWeight, hsumW, hsumQ, hsumIn] at hcov
    exact hcov
  · intro h f hf
    let f' : V → ℝ := fun v => if hv : v ∈ W then f ⟨v, hv⟩ else 0
    have hf' : ∀ v : V, 0 ≤ f' v := fun v => by
      dsimp only [f']; split_ifs with hv; exact hf ⟨v, hv⟩; exact le_rfl
    obtain ⟨Q', hQ', hcov⟩ := h f' hf'
    let Q : Finset {v : V // v ∈ W} := Finset.univ.filter fun v => v.1 ∈ Q'
    have hQmap : Q.map emb = Q' := by
      ext v
      simp only [Q, emb, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hx, fun hv => ⟨⟨v, hQ'.1 hv⟩, hv, rfl⟩⟩
    refine ⟨Q, (D.isQuasiKernel_induce_iff).2 (hQmap.symm ▸ hQ'), ?_⟩
    have hsumW : ∑ v ∈ W, f' v = ∑ v : {v : V // v ∈ W}, f v := by
      rw [← Finset.sum_coe_sort W f']
      refine Finset.sum_congr rfl fun v _ => by simp [f', v.2]
    have hsumQ : ∑ v ∈ Q', f' v = ∑ v ∈ Q, f v := by
      rw [← hQmap, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp [emb, f', v.2]
    have hmap_in : ((D.induce W).inN Q).map emb = D.inN Q' ∩ W := by
      ext v
      simp only [Finset.mem_map, Finset.mem_inter, mem_inN, emb, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, ⟨y, hyQ, hadj⟩, rfl⟩
        exact ⟨⟨y.1, hQmap ▸ Finset.mem_map.2 ⟨y, hyQ, rfl⟩, hadj⟩, x.2⟩
      · rintro ⟨⟨y, hyQ', hadj⟩, hvW⟩
        rw [← hQmap] at hyQ'
        rcases Finset.mem_map.1 hyQ' with ⟨z, hzQ, rfl⟩
        exact ⟨⟨v, hvW⟩, ⟨z, hzQ, hadj⟩, rfl⟩
    have hsumIn : ∑ v ∈ D.inN Q' ∩ W, f' v = ∑ v ∈ (D.induce W).inN Q, f v := by
      rw [← hmap_in, Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ => by simp [emb, f', v.2]
    rw [affineWeight, ← hsumW, ← hsumQ, ← hsumIn]
    exact hcov

/-- **Out-Closed Condensation Closure (General One-Parameter Affine Form):**
If `C` is out-closed, `θ ≤ 1`, `D[C]` satisfies `HasAffineCovGe lam θ`, and every `X ⊆ V \ C`
satisfies `HasAffineCovGe (D[X]) lam θ`, then `D` satisfies `HasAffineCovGe lam θ`. -/
theorem outClosed_condensation_affineCov {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {C : Finset V} (hC : D.IsOutClosed C) {lam θ : ℝ} (hθ : θ ≤ 1)
    (hC_cov : (D.induce C).HasAffineCovGe lam θ)
    (hR_cov : ∀ X : Finset V, X ⊆ Finset.univ \ C → (D.induce X).HasAffineCovGe lam θ) :
    D.HasAffineCovGe lam θ := by
  intro f hf
  obtain ⟨Q₁, hQ₁, hcov₁⟩ := (hasAffineCovGe_induce_iff D).1 hC_cov f hf
  let M : Finset V := (Finset.univ \ C) ∩ D.inN Q₁
  let R₁ : Finset V := (Finset.univ \ C) \ M
  have hR₁_sub : R₁ ⊆ Finset.univ \ C := Finset.sdiff_subset
  obtain ⟨Q₂, hQ₂, hcov₂⟩ := (hasAffineCovGe_induce_iff D).1 (hR_cov R₁ hR₁_sub) f hf
  let Q : Finset V := Q₁ ∪ Q₂
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hx1 | hx2
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · exact hQ₁.2.1 x hx1 y hy1 hadj
      · have hyC : y ∈ C := hC x (hQ₁.1 hx1) y hadj
        exact (Finset.mem_sdiff.1 (hR₁_sub (hQ₂.1 hy2))).2 hyC
    · rcases Finset.mem_union.1 hy with hy1 | hy2
      · have hxM : x ∈ M := Finset.mem_inter.2
          ⟨hR₁_sub (hQ₂.1 hx2), (D.mem_inN).2 ⟨y, hy1, hadj⟩⟩
        exact (Finset.mem_sdiff.1 (hQ₂.1 hx2)).2 hxM
      · exact hQ₂.2.1 x hx2 y hy2 hadj
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hvC : v ∈ C
    · have hv1 := hQ₁.2.2 hvC
      rw [mem_closedInOn] at hv1
      rcases hv1.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 h1.1))
      · rw [mem_closedInOn] at hy
        exact (D.mem_closedIn).2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_left ((D.mem_closedIn).2 hy.1), hvy⟩)
    · by_cases hvM : v ∈ M
      · exact D.subset_closedIn _
          (D.inN_subset_closedIn Q
            (D.inN_mono Finset.subset_union_left (Finset.mem_inter.1 hvM).2))
      · have hvR₁ : v ∈ R₁ := Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvC⟩, hvM⟩
        have hv2 := hQ₂.2.2 hvR₁
        rw [mem_closedInOn] at hv2
        rcases hv2.1 with h1 | ⟨y, hy, hvy⟩
        · rw [mem_closedInOn] at h1
          exact D.subset_closedIn _
            (D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 h1.1))
        · rw [mem_closedInOn] at hy
          exact (D.mem_closedIn).2 (Or.inr
            ⟨y, D.closedIn_mono Finset.subset_union_right ((D.mem_closedIn).2 hy.1), hvy⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hpart : ∑ v : V, f v = (∑ v ∈ C, f v) + (∑ v ∈ M, f v) + ∑ v ∈ R₁, f v := by
    have h1 : ∑ v : V, f v = (∑ v ∈ C, f v) + ∑ v ∈ Finset.univ \ C, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have h2 : ∑ v ∈ Finset.univ \ C, f v = (∑ v ∈ M, f v) + ∑ v ∈ R₁, f v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset Finset.inter_subset_left]
    linarith
  have hdisj_Q : Disjoint Q₁ Q₂ := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (hR₁_sub (hQ₂.1 hv2))).2 (hQ₁.1 hv1)
  have hdisj_in1 : Disjoint (D.inN Q₁ ∩ C) M := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv2).1).2 (Finset.mem_inter.1 hv1).2
  have hdisj_in2 : Disjoint ((D.inN Q₁ ∩ C) ∪ M) (D.inN Q₂ ∩ R₁) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvR₁ : v ∈ R₁ := (Finset.mem_inter.1 hv2).2
    rcases Finset.mem_union.1 hv1 with hvc | hvm
    · exact (Finset.mem_sdiff.1 (hR₁_sub hvR₁)).2 (Finset.mem_inter.1 hvc).2
    · exact (Finset.mem_sdiff.1 hvR₁).2 hvm
  have hsub_in : ((D.inN Q₁ ∩ C) ∪ M) ∪ (D.inN Q₂ ∩ R₁) ⊆ D.inN Q := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.inter_subset_left.trans (D.inN_mono Finset.subset_union_left)
    · exact Finset.inter_subset_right.trans (D.inN_mono Finset.subset_union_left)
    · exact Finset.inter_subset_left.trans (D.inN_mono Finset.subset_union_right)
  have hsum_in : (∑ v ∈ D.inN Q₁ ∩ C, f v) + (∑ v ∈ M, f v) + ∑ v ∈ D.inN Q₂ ∩ R₁, f v ≤
      ∑ v ∈ D.inN Q, f v := by
    rw [← Finset.sum_union hdisj_in1, ← Finset.sum_union hdisj_in2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun v _ _ => hf v
  have hsum_Q : ∑ v ∈ Q, f v = (∑ v ∈ Q₁, f v) + ∑ v ∈ Q₂, f v := Finset.sum_union hdisj_Q
  have hM_nn : 0 ≤ ∑ v ∈ M, f v := Finset.sum_nonneg fun v _ => hf v
  rw [affineWeight, hsum_Q, hpart]
  nlinarith

private lemma hasAffineCovGe_of_properNontrivialModule {V : Type} [Fintype V] [DecidableEq V]
    (D : Digraph V) {lam : ℝ} {M : Finset V} (hM : D.IsProperNontrivialModule M)
    (hsmaller : ∀ (m : ℕ), m < Fintype.card V → ∀ (G : Digraph (Fin m)),
      G.HasAffineCovGe lam lam) :
    D.HasAffineCovGe lam lam := by
  rcases hM with ⟨hMod, hM2, hMlt⟩
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.1 (by omega : 0 < M.card)
  let ι : Type := Option {w : V // w ∉ M}
  let α : ι → Type := fun i => match i with
    | none => {u : V // u ∈ M}
    | some _ => PUnit
  let _ : ∀ i : ι, Fintype (α i) := fun i => match i with
    | none => inferInstanceAs (Fintype {u : V // u ∈ M})
    | some _ => inferInstanceAs (Fintype PUnit)
  let _ : ∀ i : ι, DecidableEq (α i) := fun i => match i with
    | none => inferInstanceAs (DecidableEq {u : V // u ∈ M})
    | some _ => inferInstanceAs (DecidableEq PUnit)
  have _ : ∀ i : ι, Nonempty (α i) := fun i => by
    cases i with
    | none => exact ⟨⟨u₀, hu₀⟩⟩
    | some _ => exact ⟨PUnit.unit⟩
  let B : Digraph ι :=
    { adj := fun i j => match i, j with
        | none, none => False
        | none, some w => D.adj u₀ w.1
        | some w, none => D.adj w.1 u₀
        | some w₁, some w₂ => D.adj w₁.1 w₂.1
      loopless := fun i => by
        cases i with
        | none => exact id
        | some w => exact D.loopless w.1 }
  let H : ∀ i : ι, Digraph (α i) := fun i => match i with
    | none => D.induce M
    | some _ => Digraph.empty PUnit
  let e : (Σ i : ι, α i) ≃ V :=
    { toFun := fun x => match x with
        | ⟨none, u⟩ => u.1
        | ⟨some w, _⟩ => w.1
      invFun := fun v => if hv : v ∈ M then ⟨none, ⟨v, hv⟩⟩ else ⟨some ⟨v, hv⟩, PUnit.unit⟩
      left_inv := fun x => by
        cases x with
        | mk i a =>
          cases i with
          | none => simp [a.2]
          | some w => cases a; simp [w.2]
      right_inv := fun v => by by_cases hv : v ∈ M <;> simp [hv] }
  have hcomap : B.lex H = D.comap e := by
    apply Digraph.ext
    intro x y
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    cases i with
    | none =>
      cases j with
      | none => simp [lex, comap, B, H, induce, e]
      | some w =>
        dsimp only [lex, comap, B, e]
        constructor
        · rintro (h | ⟨heq, _⟩)
          · exact (hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.1 h
          · cases heq
        · intro h
          exact Or.inl ((hMod u₀ hu₀ a.1 a.2 w.1 w.2).1.2 h)
    | some w₁ =>
      cases j with
      | none =>
        dsimp only [lex, comap, B, e]
        constructor
        · rintro (h | ⟨heq, _⟩)
          · exact (hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.1 h
          · cases heq
        · intro h
          exact Or.inl ((hMod u₀ hu₀ b.1 b.2 w₁.1 w₁.2).2.2 h)
      | some w₂ =>
        cases a; cases b
        simp only [lex, comap, B, H, empty, e]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact h
          · exact h.elim
        · intro h
          exact Or.inl h
  have hι_lt : Fintype.card ι < Fintype.card V := by
    have hcard_notM : Fintype.card {w : V // w ∉ M} = Fintype.card V - M.card := by
      have h1 : (Finset.univ \ M).card = Fintype.card V - M.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
      rw [← h1, Fintype.card_subtype]
      congr 1; ext w; simp
    have hcard_opt : Fintype.card ι = Fintype.card {w : V // w ∉ M} + 1 := Fintype.card_option
    omega
  have hB_cov : B.HasAffineCovGe lam lam := by
    let eB : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    exact (comap_hasAffineCovGe B eB lam lam).1 (hsmaller (Fintype.card ι) hι_lt (B.comap eB))
  have hH_cov : ∀ i : ι, (H i).HasAffineCovGe lam lam := fun i => by
    cases i with
    | none =>
      have hcard_M : Fintype.card (α none) < Fintype.card V := by simpa [α] using hMlt
      let eM : Fin (Fintype.card (α none)) ≃ α none := (Fintype.equivFin (α none)).symm
      exact (comap_hasAffineCovGe (H none) eM lam lam).1
        (hsmaller (Fintype.card (α none)) hcard_M ((H none).comap eM))
    | some w =>
      have hcard_1 : Fintype.card (α (some w)) < Fintype.card V := by
        have : Fintype.card (α (some w)) = 1 := by simp [α]
        omega
      let e1 : Fin (Fintype.card (α (some w))) ≃ α (some w) := (Fintype.equivFin _).symm
      exact (comap_hasAffineCovGe (H (some w)) e1 lam lam).1
        (hsmaller (Fintype.card (α (some w))) hcard_1 ((H (some w)).comap e1))
  have hlex : (B.lex H).HasAffineCovGe lam lam := lex_hasAffineCovGe_fixedPoint B H lam hB_cov hH_cov
  rw [hcomap] at hlex
  exact (comap_hasAffineCovGe D e lam lam).1 hlex

/-- **Generalized Parametric Strong-Prime Renormalization Equivalence (All `λ ≤ 1`):**
For EVERY threshold `λ ≤ 1`, the universal fixed-point affine coverage floor
`∀ n D, D.HasAffineCovGe lam lam` over all finite digraphs is equivalent to its restriction to
strongly connected module-prime digraphs! (Specializing `λ = 1 / 2` recovers the half-credit
strong-prime reduction.) -/
theorem universal_strong_prime_affine_equivalence {lam : ℝ} (hlam : lam ≤ 1) :
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.HasAffineCovGe lam lam) ↔
    (∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasAffineCovGe lam lam) := by
  constructor
  · intro h n D _ _
    exact h n D
  · intro hSP n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D
      by_cases hstrong : D.IsStronglyConnected
      · by_cases hprime : D.IsPrime
        · exact hSP n D hstrong hprime
        · rw [IsPrime] at hprime
          push Not at hprime
          obtain ⟨M, hM⟩ := hprime
          exact hasAffineCovGe_of_properNontrivialModule D hM
            (fun m hm G => ih m (by simpa using hm) G)
      · obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hstrong
        have hC_cov : (D.induce C).HasAffineCovGe lam lam := by
          let eC : Fin C.card ≃ {v : Fin n // v ∈ C} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
          exact (comap_hasAffineCovGe (D.induce C) eC lam lam).1
            (ih C.card (by simpa using hClt) ((D.induce C).comap eC))
        have hR_cov : ∀ X : Finset (Fin n), X ⊆ Finset.univ \ C →
            (D.induce X).HasAffineCovGe lam lam := by
          intro X hX
          have hXlt : X.card < n := by
            have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
              Fintype.card_fin] at hle
            have hCpos : 0 < C.card := hCne.card_pos
            have hClt' : C.card < n := by simpa using hClt
            omega
          let eX : Fin X.card ≃ {v : Fin n // v ∈ X} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
          exact (comap_hasAffineCovGe (D.induce X) eX lam lam).1
            (ih X.card hXlt ((D.induce X).comap eX))
        exact outClosed_condensation_affineCov D hCout hlam hC_cov hR_cov

/-- **Parametric Strong-Connectivity Condensation Equivalence (All `θ ≤ 1`):**
For EVERY threshold `θ ≤ 1`, full closed-neighborhood coverage `HasCovGe D θ` over all finite
digraphs is equivalent to its restriction to strongly connected digraphs. -/
theorem universal_sc_cov_equivalence {θ : ℝ} (hθ : θ ≤ 1) :
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.HasCovGe θ) ↔
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsStronglyConnected → D.HasCovGe θ) := by
  constructor
  · intro h n D _
    exact h n D
  · intro hSC n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro D
      by_cases hstrong : D.IsStronglyConnected
      · exact hSC n D hstrong
      · obtain ⟨C, hCout, hCne, hClt⟩ := D.exists_proper_nonempty_outClosed_of_not_strong hstrong
        have hC_cov : (D.induce C).HasCovGe θ := by
          let eC : Fin C.card ≃ {v : Fin n // v ∈ C} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
          exact ((D.induce C).comap_hasCovGe eC).1
            (ih C.card (by simpa using hClt) ((D.induce C).comap eC))
        have hR_cov : ∀ X : Finset (Fin n), X ⊆ Finset.univ \ C → (D.induce X).HasCovGe θ := by
          intro X hX
          have hXlt : X.card < n := by
            have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ,
              Fintype.card_fin] at hle
            have hCpos : 0 < C.card := hCne.card_pos
            have hClt' : C.card < n := by simpa using hClt
            omega
          let eX : Fin X.card ≃ {v : Fin n // v ∈ X} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
          exact ((D.induce X).comap_hasCovGe eX).1 (ih X.card hXlt ((D.induce X).comap eX))
        exact D.outClosed_condensation_cov hCout hθ hC_cov hR_cov

end ParametricStrongPrime

end AffineCoupledPolytope

/-! ## Section 8: Fractional Dichromatic Number, Exact Substitution, Cycle Formula & Coverage Transfer -/

section FractionalDichromatic

/-- Asymmetric arc subgraph `D.asym` obtained by deleting both directions of every digon. -/
def asym {V : Type*} (D : Digraph V) : Digraph V where
  adj u v := D.adj u v ∧ ¬ D.adj v u
  loopless v h := D.loopless v h.1

lemma asym_isOriented {V : Type*} (D : Digraph V) : D.asym.IsOriented :=
  fun _ _ h1 h2 => h1.2 h2.1

/-- Induced acyclicity of `S : Finset V` in `D`: no directed closed walk of length `≥ 1` inside `S`. -/
def IsAcyclicSet {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ¬ Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) v v

lemma isAcyclicSet_empty {V : Type*} (D : Digraph V) : D.IsAcyclicSet ∅ := by
  intro v hv; exact (Finset.notMem_empty v hv).elim

lemma isAcyclicSet_singleton {V : Type*} (D : Digraph V) (v : V) : D.IsAcyclicSet {v} := by
  intro u hu htr
  rw [Finset.mem_singleton] at hu
  have hstep : ∀ x y, Relation.TransGen
      (fun a b => a ∈ ({v} : Finset V) ∧ b ∈ ({v} : Finset V) ∧ D.adj a b) x y → False := by
    intro x y h
    induction h with
    | single hab =>
      rcases hab with ⟨hx, hy, hadj⟩
      rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at hadj
      exact D.loopless v hadj
    | tail _ _ ih => exact ih
  exact hstep u u htr

lemma isAcyclicSet_subset {V : Type*} {D : Digraph V} {S T : Finset V}
    (h : S ⊆ T) (hT : D.IsAcyclicSet T) : D.IsAcyclicSet S := by
  intro v hv htr
  have hlift : ∀ a b, Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) a b →
      Relation.TransGen (fun x y => x ∈ T ∧ y ∈ T ∧ D.adj x y) a b := by
    intro a b hr
    induction hr with
    | single hab => exact Relation.TransGen.single ⟨h hab.1, h hab.2.1, hab.2.2⟩
    | tail _ hbc ih => exact ih.tail ⟨h hbc.1, h hbc.2.1, hbc.2.2⟩
  exact hT v (h hv) (hlift v v htr)

lemma isAcyclicSet_of_subdigraph {V : Type*} {D₁ D₂ : Digraph V}
    (hsub : ∀ u v, D₁.adj u v → D₂.adj u v) {S : Finset V} (hA : D₂.IsAcyclicSet S) :
    D₁.IsAcyclicSet S := by
  intro v hv htr
  have hlift : ∀ a b, Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D₁.adj x y) a b →
      Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D₂.adj x y) a b := by
    intro a b hr
    induction hr with
    | single hab => exact Relation.TransGen.single ⟨hab.1, hab.2.1, hsub _ _ hab.2.2⟩
    | tail _ hbc ih => exact ih.tail ⟨hbc.1, hbc.2.1, hsub _ _ hbc.2.2⟩
  exact hA v hv (hlift v v htr)

lemma isAcyclicSet_asym_of_isAcyclicSet {V : Type*} {D : Digraph V} {S : Finset V}
    (hA : D.IsAcyclicSet S) : D.asym.IsAcyclicSet S :=
  isAcyclicSet_of_subdigraph (D₁ := D.asym) (D₂ := D) (fun _ _ h => h.1) hA

/-- Every finite nonempty acyclic vertex subset contains an induced sink. -/
lemma exists_sink_of_isAcyclicSet {V : Type*} {D : Digraph V} {S : Finset V}
    (hne : S.Nonempty) (hA : D.IsAcyclicSet S) :
    ∃ y ∈ S, ∀ z ∈ S, ¬ D.adj y z := by
  by_contra hno
  push Not at hno
  have hex : ∀ v : ↥S, ∃ w : ↥S, D.adj v.1 w.1 := fun v => by
    obtain ⟨w, hwS, hadj⟩ := hno v.1 v.2
    exact ⟨⟨w, hwS⟩, hadj⟩
  choose f hf using hex
  obtain ⟨v₀, hv₀⟩ := hne
  let orbit : ℕ → ↥S := fun k => f^[k] ⟨v₀, hv₀⟩
  have htr : ∀ m k : ℕ, 1 ≤ m →
      Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) (orbit k).1 (orbit (k + m)).1 := by
    intro m
    induction m with
    | zero => intro _ h0; omega
    | succ m ih =>
      intro k _
      have hstep : orbit (k + 1) = f (orbit k) := by
        dsimp only [orbit]; rw [Function.iterate_succ_apply']
      have hadj : D.adj (orbit k).1 (orbit (k + 1)).1 := by rw [hstep]; exact hf (orbit k)
      by_cases hm : m = 0
      · subst hm
        exact Relation.TransGen.single ⟨(orbit k).2, (orbit (k + 1)).2, hadj⟩
      · have h1 := Relation.TransGen.single (r := fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y)
          ⟨(orbit k).2, (orbit (k + 1)).2, hadj⟩
        have h2 := ih (k + 1) (by omega)
        rw [show k + (m + 1) = (k + 1) + m by omega]
        exact h1.trans h2
  have hcard : S.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => (orbit k.val).2)
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hw := htr (j.val - i.val) i.val (by omega)
    rw [Nat.add_sub_cancel' hlt.le, ← heq] at hw
    exact hA (orbit i.val).1 (orbit i.val).2 hw
  · have hw := htr (i.val - j.val) j.val (by omega)
    rw [Nat.add_sub_cancel' hgt.le, heq] at hw
    exact hA (orbit j.val).1 (orbit j.val).2 hw

/-- **Richardson's Kernel-Perfection Theorem for Asymmetric Acyclic Subsets (Digons Allowed):**
If the asymmetric arc subgraph `D.asym` is acyclic on `T`, then `T` is kernel-perfect in `D`. -/
theorem isKP_of_asym_isAcyclicSet {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {T : Finset V} (hA : D.asym.IsAcyclicSet T) : D.IsKP T := by
  intro U hUT
  have hAU : D.asym.IsAcyclicSet U := isAcyclicSet_subset hUT hA
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    by_cases hne : U.Nonempty
    · obtain ⟨x, hxU, hxsink⟩ := exists_sink_of_isAcyclicSet hne hAU
      let U' : Finset V := U.filter fun y => y ≠ x ∧ ¬ D.adj y x
      have hU'_sub : U' ⊆ U := Finset.filter_subset _ U
      have hx_not : x ∉ U' := by simp [U']
      have hlt : U'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hU'_sub, fun heq => hx_not (heq ▸ hxU)⟩)
      obtain ⟨K', hK'U', hK'I, hK'C⟩ :=
        ih U'.card hlt U' (hU'_sub.trans hUT) (isAcyclicSet_subset hU'_sub hAU) rfl
      refine ⟨insert x K', Finset.insert_subset hxU (hK'U'.trans hU'_sub), ?_, ?_⟩
      · intro u hu v hv hadj
        rcases Finset.mem_insert.1 hu with rfl | huK
        · rcases Finset.mem_insert.1 hv with rfl | hvK
          · exact D.loopless _ hadj
          · have hvU' := Finset.mem_filter.1 (hK'U' hvK)
            have hvu : D.adj v u := by
              by_contra hnot
              exact hxsink v hvU'.1 ⟨hadj, hnot⟩
            exact hvU'.2.2 hvu
        · rcases Finset.mem_insert.1 hv with rfl | hvK
          · exact (Finset.mem_filter.1 (hK'U' huK)).2.2 hadj
          · exact hK'I u huK v hvK hadj
      · intro z hzU
        by_cases hzx : z = x
        · subst hzx
          exact D.subset_closedIn _ (Finset.mem_insert_self z K')
        · by_cases hzx_adj : D.adj z x
          · exact (D.mem_closedIn).2 (Or.inr ⟨x, Finset.mem_insert_self x K', hzx_adj⟩)
          · have hzU' : z ∈ U' := Finset.mem_filter.2 ⟨hzU, hzx, hzx_adj⟩
            exact D.closedIn_mono (Finset.subset_insert x K') (hK'C hzU')
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩

theorem isKP_of_isAcyclicSet {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {T : Finset V} (hA : D.IsAcyclicSet T) : D.IsKP T :=
  D.isKP_of_asym_isAcyclicSet (isAcyclicSet_asym_of_isAcyclicSet hA)

section VecChiFDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- Weighted fractional acyclic cover of `D` meeting vertex demands `p : V → ℝ` with total weight
at most `θ`. -/
def HasWeightedFracAcyclicCover (p : V → ℝ) (θ : ℝ) : Prop :=
  ∃ z : Finset V → ℝ,
    (∀ S : Finset V, 0 ≤ z S) ∧
    (∀ S : Finset V, 0 < z S → D.IsAcyclicSet S) ∧
    (∑ S : Finset V, z S ≤ θ) ∧
    (∀ v : V, p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S)

/-- Unweighted fractional acyclic cover of `D` with total weight at most `θ`. -/
def HasFracAcyclicCover (θ : ℝ) : Prop :=
  D.HasWeightedFracAcyclicCover (fun _ => 1) θ

/-- Weighted fractional dichromatic number `vecChiFWeighted D p`. -/
noncomputable def vecChiFWeighted (p : V → ℝ) : ℝ :=
  sInf {θ : ℝ | D.HasWeightedFracAcyclicCover p θ}

/-- Fractional dichromatic number `vecChiF D` (equal to `0` on the empty digraph). -/
noncomputable def vecChiF : ℝ :=
  D.vecChiFWeighted (fun _ => 1)

lemma hasWeightedFracAcyclicCover_singleton {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    D.HasWeightedFracAcyclicCover p (∑ v : V, p v) := by
  let z : Finset V → ℝ := fun S => ∑ v : V, if S = {v} then p v else 0
  refine ⟨z, fun S => Finset.sum_nonneg fun v _ => by split_ifs; exact hp v; exact le_rfl,
    ?_, ?_, ?_⟩
  · intro S hpos
    by_contra hnot
    have hz0 : z S = 0 := Finset.sum_eq_zero fun v _ => by
      split_ifs with h
      · subst h; exact (hnot (D.isAcyclicSet_singleton v)).elim
      · rfl
    linarith
  · have hsum : ∑ S : Finset V, z S = ∑ v : V, p v := by
      dsimp only [z]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single ({v} : Finset V)]
      · simp
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ ({v} : Finset V)) h
    exact hsum.le
  · intro v
    have hmem : ({v} : Finset V) ∈ Finset.univ.filter (fun S : Finset V => v ∈ S) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self v⟩
    have hzv : p v ≤ z {v} := by
      simp [z]
    exact hzv.trans (Finset.single_le_sum (f := z)
      (fun S _ => Finset.sum_nonneg fun u _ => by split_ifs; exact hp u; exact le_rfl) hmem)

/-- Exact compactness attainment of the weighted fractional dichromatic LP for any `p ≥ 0`. -/
theorem exists_optimal_weightedFracAcyclicCover {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    ∃ z : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ z S) ∧
      z ∅ = 0 ∧
      (∀ S : Finset V, 0 < z S → D.IsAcyclicSet S) ∧
      (∑ S : Finset V, z S = D.vecChiFWeighted p) ∧
      (∀ v : V, p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S) := by
  let M : ℝ := ∑ v : V, p v
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun v _ => hp v
  let K : Set (Finset V → ℝ) :=
    {z | (∀ S, 0 ≤ z S ∧ z S ≤ M) ∧
      (∀ S, ¬ D.IsAcyclicSet S → z S = 0) ∧
      (∀ v, p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S)}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : Finset V → ℝ | ∀ S, 0 ≤ z S ∧ z S ≤ M} := by
      have : {z : Finset V → ℝ | ∀ S, 0 ≤ z S ∧ z S ≤ M} =
          ⋂ S : Finset V, ({z | 0 ≤ z S} ∩ {z | z S ≤ M}) := by ext z; simp
      rw [this]
      exact isClosed_iInter fun S =>
        (isClosed_le continuous_const (continuous_apply S)).inter
          (isClosed_le (continuous_apply S) continuous_const)
    have h2 : IsClosed {z : Finset V → ℝ | ∀ S, ¬ D.IsAcyclicSet S → z S = 0} := by
      have : {z : Finset V → ℝ | ∀ S, ¬ D.IsAcyclicSet S → z S = 0} =
          ⋂ S : Finset V, ⋂ _ : ¬ D.IsAcyclicSet S, {z | z S = 0} := by ext z; simp
      rw [this]
      exact isClosed_iInter fun S => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply S) continuous_const
    have h3 : IsClosed {z : Finset V → ℝ |
        ∀ v, p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S} := by
      have : {z : Finset V → ℝ |
          ∀ v, p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S} =
          ⋂ v : V, {z | p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S} := by
        ext z; simp
      rw [this]
      exact isClosed_iInter fun v =>
        isClosed_le continuous_const (continuous_finsetSum _ fun S _ => continuous_apply S)
    exact h1.inter (h2.inter h3)
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ : Finset V => isCompact_Icc (a := (0 : ℝ)) (b := M)).of_isClosed_subset
      hK_closed ?_
    intro z hz S _
    exact hz.1 S
  obtain ⟨z₀, hz₀_nn, hz₀_ac, hz₀_sum, hz₀_cov⟩ := D.hasWeightedFracAcyclicCover_singleton hp
  have hK_ne : K.Nonempty := by
    refine ⟨z₀, fun S => ⟨hz₀_nn S, ?_⟩, fun S hna => ?_, hz₀_cov⟩
    · exact (Finset.single_le_sum (fun T _ => hz₀_nn T) (Finset.mem_univ S)).trans hz₀_sum
    · by_contra hne
      have hpos : 0 < z₀ S := lt_of_le_of_ne (hz₀_nn S) (Ne.symm hne)
      exact hna (hz₀_ac S hpos)
  have hcont : Continuous (fun z : Finset V → ℝ => ∑ S : Finset V, z S) :=
    continuous_finsetSum _ fun S _ => continuous_apply S
  obtain ⟨z₁, hz₁K, hz₁min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  let z : Finset V → ℝ := fun S => if S = ∅ then 0 else z₁ S
  have hz_nn : ∀ S, 0 ≤ z S := fun S => by
    dsimp only [z]; split_ifs; exact le_rfl; exact (hz₁K.1 S).1
  have hz_ac : ∀ S, 0 < z S → D.IsAcyclicSet S := fun S hpos => by
    dsimp only [z] at hpos
    by_cases hE : S = ∅
    · simp [hE] at hpos
    · simp only [hE, ↓reduceIte] at hpos
      by_contra hna
      have := hz₁K.2.1 S hna
      linarith
  have hz_cov : ∀ v, p v ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S := fun v => by
    refine (hz₁K.2.2 v).trans_eq (Finset.sum_congr rfl fun S hS => ?_)
    have hvS : v ∈ S := (Finset.mem_filter.1 hS).2
    have hne : S ≠ ∅ := Finset.ne_empty_of_mem hvS
    simp [z, hne]
  have hz_le_z₁ : ∑ S : Finset V, z S ≤ ∑ S : Finset V, z₁ S :=
    Finset.sum_le_sum fun S _ => by dsimp only [z]; split_ifs; exact (hz₁K.1 S).1; exact le_rfl
  have hz_le_M : ∑ S : Finset V, z S ≤ M :=
    hz_le_z₁.trans ((hz₁min (⟨fun S => ⟨hz₀_nn S,
      (Finset.single_le_sum (fun T _ => hz₀_nn T) (Finset.mem_univ S)).trans hz₀_sum⟩,
      fun S hna => by
        by_contra hne; exact hna (hz₀_ac S (lt_of_le_of_ne (hz₀_nn S) (Ne.symm hne))),
      hz₀_cov⟩ : z₀ ∈ K)).trans hz₀_sum)
  have hbdd : BddBelow {θ : ℝ | D.HasWeightedFracAcyclicCover p θ} :=
    ⟨0, fun θ ⟨w, hw_nn, _, hw_sum, _⟩ => (Finset.sum_nonneg fun S _ => hw_nn S).trans hw_sum⟩
  have heq : ∑ S : Finset V, z S = D.vecChiFWeighted p := by
    apply le_antisymm
    · refine le_csInf ⟨M, D.hasWeightedFracAcyclicCover_singleton hp⟩ ?_
      rintro θ ⟨w, hw_nn, hw_ac, hw_sum, hw_cov⟩
      by_cases hθM : θ ≤ M
      · have hwK : w ∈ K := by
          refine ⟨fun S => ⟨hw_nn S, ?_⟩, fun S hna => ?_, hw_cov⟩
          · exact (Finset.single_le_sum (fun T _ => hw_nn T) (Finset.mem_univ S)).trans
              (hw_sum.trans hθM)
          · by_contra hne
            exact hna (hw_ac S (lt_of_le_of_ne (hw_nn S) (Ne.symm hne)))
        exact hz_le_z₁.trans ((hz₁min hwK).trans hw_sum)
      · linarith
    · exact csInf_le hbdd ⟨z, hz_nn, hz_ac, le_rfl, hz_cov⟩
  exact ⟨z, hz_nn, by simp [z], hz_ac, heq, hz_cov⟩

theorem hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (θ : ℝ) :
    D.HasWeightedFracAcyclicCover p θ ↔ D.vecChiFWeighted p ≤ θ := by
  constructor
  · intro h
    have hbdd : BddBelow {t : ℝ | D.HasWeightedFracAcyclicCover p t} :=
      ⟨0, fun t ⟨w, hw_nn, _, hw_sum, _⟩ => (Finset.sum_nonneg fun S _ => hw_nn S).trans hw_sum⟩
    exact csInf_le hbdd h
  · intro hle
    obtain ⟨z, hz_nn, _, hz_ac, hz_sum, hz_cov⟩ := D.exists_optimal_weightedFracAcyclicCover hp
    exact ⟨z, hz_nn, hz_ac, hz_sum.le.trans hle, hz_cov⟩

theorem hasFracAcyclicCover_iff_vecChiF_le (θ : ℝ) :
    D.HasFracAcyclicCover θ ↔ D.vecChiF ≤ θ :=
  D.hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le (fun _ => zero_le_one) θ

theorem vecChiF_of_isEmpty [IsEmpty V] : D.vecChiF = 0 := by
  apply le_antisymm
  · rw [← D.hasFracAcyclicCover_iff_vecChiF_le]
    exact ⟨fun _ => 0, fun _ => le_rfl, fun _ h => by linarith, by simp, fun v => (IsEmpty.false v).elim⟩
  · obtain ⟨z, hz_nn, _, _, hz_sum, _⟩ :=
      D.exists_optimal_weightedFracAcyclicCover (p := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    rw [vecChiF, ← hz_sum]
    exact Finset.sum_nonneg fun S _ => hz_nn S

theorem one_le_vecChiF [Nonempty V] : (1 : ℝ) ≤ D.vecChiF := by
  obtain ⟨z, hz_nn, _, _, hz_sum, hz_cov⟩ :=
    D.exists_optimal_weightedFracAcyclicCover (p := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  let v₀ : V := Classical.arbitrary V
  calc (1 : ℝ) ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v₀ ∈ S), z S := hz_cov v₀
    _ ≤ ∑ S : Finset V, z S :=
        Finset.sum_le_univ_sum_of_nonneg hz_nn
    _ = D.vecChiF := hz_sum

lemma vecChiF_pos [Nonempty V] : (0 : ℝ) < D.vecChiF :=
  lt_of_lt_of_le zero_lt_one D.one_le_vecChiF

lemma subdigraph_hasFracAcyclicCover {D₁ D₂ : Digraph V}
    (hsub : ∀ u v, D₁.adj u v → D₂.adj u v) {θ : ℝ} (h : D₂.HasFracAcyclicCover θ) :
    D₁.HasFracAcyclicCover θ := by
  rcases h with ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
  exact ⟨z, hz_nn, fun S hpos => isAcyclicSet_of_subdigraph hsub (hz_ac S hpos), hz_sum, hz_cov⟩

theorem vecChiF_mono_subdigraph {D₁ D₂ : Digraph V}
    (hsub : ∀ u v, D₁.adj u v → D₂.adj u v) :
    D₁.vecChiF ≤ D₂.vecChiF :=
  (D₁.hasFracAcyclicCover_iff_vecChiF_le _).1
    (subdigraph_hasFracAcyclicCover hsub ((D₂.hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl))

lemma comap_vecChiF {W : Type*} [Fintype W] [DecidableEq W] (D : Digraph W) (e : V ≃ W) :
    (D.comap e).vecChiF = D.vecChiF := by
  have hiff : ∀ θ : ℝ, (D.comap e).HasFracAcyclicCover θ ↔ D.HasFracAcyclicCover θ := by
    intro θ
    have hmap_ac : ∀ S : Finset V, (D.comap e).IsAcyclicSet S ↔ D.IsAcyclicSet (S.map e.toEmbedding) := by
      intro S
      constructor
      · intro hA w hw htr
        rcases Finset.mem_map.1 hw with ⟨v, hvS, rfl⟩
        have htr' : Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ (D.comap e).adj x y) v v := by
          have hlift : ∀ a b : W,
              Relation.TransGen (fun x y => x ∈ S.map e.toEmbedding ∧ y ∈ S.map e.toEmbedding ∧ D.adj x y) a b →
              Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ (D.comap e).adj x y) (e.symm a) (e.symm b) := by
            intro a b h
            induction h with
            | single hab =>
              rcases hab with ⟨ha, hb, hadj⟩
              rcases Finset.mem_map.1 ha with ⟨a', ha', rfl⟩
              rcases Finset.mem_map.1 hb with ⟨b', hb', rfl⟩
              exact Relation.TransGen.single (by simpa [comap] using ⟨ha', hb', hadj⟩)
            | tail _ hbc ih =>
              rcases hbc with ⟨hb, hc, hadj⟩
              rcases Finset.mem_map.1 hb with ⟨b', hb', rfl⟩
              rcases Finset.mem_map.1 hc with ⟨c', hc', rfl⟩
              exact ih.tail (by simpa [comap] using ⟨hb', hc', hadj⟩)
          simpa using hlift (e v) (e v) htr
        exact hA v hvS htr'
      · intro hA v hvS htr
        have htr' : Relation.TransGen
            (fun x y => x ∈ S.map e.toEmbedding ∧ y ∈ S.map e.toEmbedding ∧ D.adj x y) (e v) (e v) := by
          have hlift : ∀ a b : V,
              Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ (D.comap e).adj x y) a b →
              Relation.TransGen (fun x y => x ∈ S.map e.toEmbedding ∧ y ∈ S.map e.toEmbedding ∧ D.adj x y) (e a) (e b) := by
            intro a b h
            induction h with
            | single hab =>
              exact Relation.TransGen.single ⟨Finset.mem_map.2 ⟨_, hab.1, rfl⟩,
                Finset.mem_map.2 ⟨_, hab.2.1, rfl⟩, hab.2.2⟩
            | tail _ hbc ih =>
              exact ih.tail ⟨Finset.mem_map.2 ⟨_, hbc.1, rfl⟩,
                Finset.mem_map.2 ⟨_, hbc.2.1, rfl⟩, hbc.2.2⟩
          exact hlift v v htr
        exact hA (e v) (Finset.mem_map.2 ⟨v, hvS, rfl⟩) htr'
    let mapFin : Finset V ≃ Finset W := Equiv.finsetCongr e
    constructor
    · rintro ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
      refine ⟨fun T => z (mapFin.symm T), fun T => hz_nn _, ?_, ?_, ?_⟩
      · intro T hpos
        have hA := (hmap_ac (mapFin.symm T)).1 (hz_ac _ hpos)
        have hEq : (mapFin.symm T).map e.toEmbedding = T := by
          ext w
          simp only [Finset.mem_map, mapFin, Equiv.finsetCongr_symm, Equiv.finsetCongr_apply]
          constructor
          · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
            simpa using hw'
          · intro hw
            exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
        rwa [hEq] at hA
      · rw [Equiv.sum_comp mapFin.symm z]; exact hz_sum
      · intro w
        have hcov := hz_cov (e.symm w)
        refine hcov.trans_eq ?_
        refine Finset.sum_bij (fun S _ => mapFin S) ?_ ?_ ?_ (fun S _ => by simp)
        · intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapFin, Equiv.finsetCongr_apply,
            Finset.mem_map] at hS ⊢
          exact ⟨e.symm w, hS, e.apply_symm_apply w⟩
        · intro S₁ _ S₂ _ h; exact mapFin.injective h
        · intro T hT
          refine ⟨mapFin.symm T, ?_, mapFin.apply_symm_apply T⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapFin, Equiv.finsetCongr_symm,
            Equiv.finsetCongr_apply, Finset.mem_map] at hT ⊢
          exact ⟨w, hT, rfl⟩
    · rintro ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
      refine ⟨fun S => z (mapFin S), fun S => hz_nn _, ?_, ?_, ?_⟩
      · intro S hpos
        exact (hmap_ac S).2 (hz_ac _ hpos)
      · rw [Equiv.sum_comp mapFin z]; exact hz_sum
      · intro v
        have hcov := hz_cov (e v)
        refine hcov.trans_eq ?_
        refine Finset.sum_bij (fun T _ => mapFin.symm T) ?_ ?_ ?_ (fun T _ => by simp)
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapFin, Equiv.finsetCongr_symm,
            Equiv.finsetCongr_apply, Finset.mem_map] at hT ⊢
          exact ⟨e v, hT, e.symm_apply_apply v⟩
        · intro T₁ _ T₂ _ h; exact mapFin.symm.injective h
        · intro S hS
          refine ⟨mapFin S, ?_, mapFin.symm_apply_apply S⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapFin, Equiv.finsetCongr_apply,
            Finset.mem_map] at hS ⊢
          exact ⟨v, hS, rfl⟩
  apply le_antisymm
  · rw [← (D.comap e).hasFracAcyclicCover_iff_vecChiF_le, hiff]
    exact (D.hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl
  · rw [← D.hasFracAcyclicCover_iff_vecChiF_le, ← hiff]
    exact ((D.comap e).hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl

lemma vecChiFWeighted_const {c : ℝ} (hc : 0 < c) :
    D.vecChiFWeighted (fun _ => c) = c * D.vecChiF := by
  have hiff : ∀ θ : ℝ, D.HasWeightedFracAcyclicCover (fun _ => c) θ ↔ D.HasFracAcyclicCover (θ / c) := by
    intro θ
    constructor
    · rintro ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
      refine ⟨fun S => z S / c, fun S => div_nonneg (hz_nn S) hc.le, ?_, ?_, ?_⟩
      · intro S hpos
        exact hz_ac S (by rwa [div_pos_iff_of_pos_right hc] at hpos)
      · rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hz_sum hc.le
      · intro v
        rw [← Finset.sum_div, le_div_iff₀ hc, one_mul]
        exact hz_cov v
    · rintro ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
      refine ⟨fun S => c * z S, fun S => mul_nonneg hc.le (hz_nn S), ?_, ?_, ?_⟩
      · intro S hpos
        exact hz_ac S (pos_of_mul_pos_right hpos hc.le)
      · rw [← Finset.mul_sum]; exact (le_div_iff₀ hc).1 hz_sum |>.trans_eq' (mul_comm _ _)
      · intro v
        rw [← Finset.mul_sum]
        calc c = c * 1 := (mul_one c).symm
          _ ≤ c * ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S :=
            mul_le_mul_of_nonneg_left (hz_cov v) hc.le
  apply le_antisymm
  · rw [← D.hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le (fun _ => hc.le), hiff,
      mul_div_cancel_left₀ _ hc.ne']
    exact (D.hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl
  · have h1 : D.HasFracAcyclicCover (D.vecChiFWeighted (fun _ => c) / c) :=
      (hiff _).1 ((D.hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le (fun _ => hc.le) _).2 le_rfl)
    have h2 : D.vecChiF ≤ D.vecChiFWeighted (fun _ => c) / c :=
      (D.hasFracAcyclicCover_iff_vecChiF_le _).1 h1
    exact (le_div_iff₀ hc).1 h2 |>.trans_eq' (mul_comm _ _)

/-- **Coverage Transfer from Asymmetric Fractional Acyclic Cover:**
If `D.asym` has a fractional acyclic cover of weight `θ > 0`, then `D.HasCovGe (1 / θ)`. -/
theorem hasCovGe_inv_of_asym_hasFracAcyclicCover {θ : ℝ} (hθ : 0 < θ)
    (hcov : D.asym.HasFracAcyclicCover θ) :
    D.HasCovGe (1 / θ) := by
  rcases hcov with ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
  intro f hf
  let qks : Finset (Finset V) := Finset.univ.filter D.IsQuasiKernel
  obtain ⟨Q₀, hQ₀⟩ := D.chvatal_lovasz_exists_qk
  obtain ⟨Qmax, hQmax_mem, hQmax⟩ :=
    qks.exists_max_image (fun Q => ∑ v ∈ D.closedIn Q, f v)
      ⟨Q₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ₀⟩⟩
  have hQmax_qk : D.IsQuasiKernel Qmax := (Finset.mem_filter.1 hQmax_mem).2
  refine ⟨Qmax, hQmax_qk, ?_⟩
  have hsum_le : ∑ v : V, f v ≤ ∑ S : Finset V, z S * (∑ v ∈ S, f v) := by
    calc ∑ v : V, f v
        ≤ ∑ v : V, f v * (∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S) := by
          refine Finset.sum_le_sum fun v _ => ?_
          calc f v = f v * 1 := (mul_one _).symm
            _ ≤ f v * (∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S) :=
              mul_le_mul_of_nonneg_left (hz_cov v) (hf v)
      _ = ∑ v : V, ∑ S : Finset V, if v ∈ S then z S * f v else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
      _ = ∑ S : Finset V, ∑ v : V, if v ∈ S then z S * f v else 0 := Finset.sum_comm
      _ = ∑ S : Finset V, z S * (∑ v ∈ S, f v) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hterm_le : ∀ S : Finset V, z S * (∑ v ∈ S, f v) ≤ z S * (∑ v ∈ D.closedIn Qmax, f v) := by
    intro S
    by_cases hpos : 0 < z S
    · have hKP : D.IsKP S := D.isKP_of_asym_isAcyclicSet (hz_ac S hpos)
      obtain ⟨Q, hQ, hSQ, _⟩ := D.target_lemma hKP
      have h1 : ∑ v ∈ S, f v ≤ ∑ v ∈ D.closedIn Q, f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hSQ fun v _ _ => hf v
      have h2 : ∑ v ∈ D.closedIn Q, f v ≤ ∑ v ∈ D.closedIn Qmax, f v :=
        hQmax Q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩)
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hpos.le
    · have hz0 : z S = 0 := le_antisymm (le_of_not_gt hpos) (hz_nn S)
      simp [hz0]
  have hbound : ∑ v : V, f v ≤ θ * (∑ v ∈ D.closedIn Qmax, f v) := by
    have hM_nn : 0 ≤ ∑ v ∈ D.closedIn Qmax, f v := Finset.sum_nonneg fun v _ => hf v
    calc ∑ v : V, f v
        ≤ ∑ S : Finset V, z S * (∑ v ∈ S, f v) := hsum_le
      _ ≤ ∑ S : Finset V, z S * (∑ v ∈ D.closedIn Qmax, f v) :=
          Finset.sum_le_sum fun S _ => hterm_le S
      _ = (∑ S : Finset V, z S) * (∑ v ∈ D.closedIn Qmax, f v) := (Finset.sum_mul _ _ _).symm
      _ ≤ θ * (∑ v ∈ D.closedIn Qmax, f v) := mul_le_mul_of_nonneg_right hz_sum hM_nn
  rw [one_div_mul_eq_div, div_le_iff₀ hθ]
  linarith

theorem hasCovGe_inv_of_hasFracAcyclicCover {θ : ℝ} (hθ : 0 < θ)
    (hcov : D.HasFracAcyclicCover θ) :
    D.HasCovGe (1 / θ) :=
  D.hasCovGe_inv_of_asym_hasFracAcyclicCover hθ
    (subdigraph_hasFracAcyclicCover (D₁ := D.asym) (D₂ := D) (fun _ _ h => h.1) hcov)

/-- **Universal Fractional-Dichromatic Coverage Lower Bound (Asymmetric Form):**
On every nonempty finite loopless digraph `D`, `1 / D.asym.vecChiF ≤ D.gammaCov`. -/
theorem inv_vecChiF_asym_le_gammaCov [Nonempty V] :
    1 / D.asym.vecChiF ≤ D.gammaCov := by
  rw [← D.hasCovGe_iff_le_gammaCov]
  exact D.hasCovGe_inv_of_asym_hasFracAcyclicCover D.asym.vecChiF_pos
    ((D.asym.hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl)

/-- **Universal Fractional-Dichromatic Coverage Lower Bound:**
On every nonempty finite loopless digraph `D`, `1 / D.vecChiF ≤ D.gammaCov`. -/
theorem inv_vecChiF_le_gammaCov [Nonempty V] :
    1 / D.vecChiF ≤ D.gammaCov := by
  rw [← D.hasCovGe_iff_le_gammaCov]
  exact D.hasCovGe_inv_of_hasFracAcyclicCover D.vecChiF_pos
    ((D.hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl)

end VecChiFDefs

/-! ### Exact Fractional Dichromatic Substitution Theorem -/

section VecChiFSubstitution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

omit [Fintype ι] in
/-- Exact characterization of induced acyclic sets in a lexicographic substitution `B[H]`:
`U` is acyclic in `B[H]` iff its base support `projSupport U` is acyclic in `B` and every nonempty
fiber slice `fiberSlice U i` is acyclic in `H i`. -/
theorem lex_isAcyclicSet_iff (B : Digraph ι) (H : ∀ i, Digraph (α i)) (U : Finset (Σ i, α i)) :
    (B.lex H).IsAcyclicSet U ↔
      B.IsAcyclicSet (projSupport U) ∧ ∀ i ∈ projSupport U, (H i).IsAcyclicSet (fiberSlice U i) := by
  let S := projSupport U
  constructor
  · intro hU
    refine ⟨?_, ?_⟩
    · intro i hiS htr
      have hrep : ∀ j : ι, j ∈ S → ∃ u : α j, (⟨j, u⟩ : Σ k, α k) ∈ U :=
        fun j hj => mem_projSupport.1 hj
      let pick : ∀ j : ι, j ∈ S → α j := fun j hj => (hrep j hj).choose
      have hpick : ∀ (j : ι) (hj : j ∈ S), (⟨j, pick j hj⟩ : Σ k, α k) ∈ U :=
        fun j hj => (hrep j hj).choose_spec
      have hlift : ∀ a b : ι,
          Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ B.adj x y) a b →
          ∃ ha : a ∈ S, ∃ hb : b ∈ S,
            Relation.TransGen (fun x y => x ∈ U ∧ y ∈ U ∧ (B.lex H).adj x y)
              ⟨a, pick a ha⟩ ⟨b, pick b hb⟩ := by
        intro a b h
        induction h with
        | single hab =>
          exact ⟨hab.1, hab.2.1,
            Relation.TransGen.single ⟨hpick _ hab.1, hpick _ hab.2.1, Or.inl hab.2.2⟩⟩
        | tail _ hbc ih =>
          rcases ih with ⟨ha, hb, hwalk⟩
          exact ⟨ha, hbc.2.1, hwalk.tail ⟨hpick _ hb, hpick _ hbc.2.1, Or.inl hbc.2.2⟩⟩
      obtain ⟨ha, hb, hwalk⟩ := hlift i i htr
      exact hU ⟨i, pick i ha⟩ (hpick i ha) hwalk
    · intro i _ u hu htr
      have hlift : ∀ a b : α i,
          Relation.TransGen (fun x y => x ∈ fiberSlice U i ∧ y ∈ fiberSlice U i ∧ (H i).adj x y) a b →
          Relation.TransGen (fun x y => x ∈ U ∧ y ∈ U ∧ (B.lex H).adj x y) ⟨i, a⟩ ⟨i, b⟩ := by
        intro a b h
        induction h with
        | single hab =>
          exact Relation.TransGen.single
            ⟨mem_fiberSlice.1 hab.1, mem_fiberSlice.1 hab.2.1, Or.inr ⟨rfl, hab.2.2⟩⟩
        | tail _ hbc ih =>
          exact ih.tail ⟨mem_fiberSlice.1 hbc.1, mem_fiberSlice.1 hbc.2.1, Or.inr ⟨rfl, hbc.2.2⟩⟩
      exact hU ⟨i, u⟩ (mem_fiberSlice.1 hu) (hlift u u htr)
  · rintro ⟨hBS, hH⟩ x hxU htr
    have hsplit : ∀ a b : Σ i, α i,
        Relation.TransGen (fun y z => y ∈ U ∧ z ∈ U ∧ (B.lex H).adj y z) a b →
        (∃ heq : a.1 = b.1,
          Relation.TransGen (fun u v => u ∈ fiberSlice U b.1 ∧ v ∈ fiberSlice U b.1 ∧ (H b.1).adj u v)
            (heq ▸ a.2) b.2) ∨
        Relation.TransGen (fun i j => i ∈ S ∧ j ∈ S ∧ B.adj i j) a.1 b.1 := by
      intro a b h
      induction h with
      | @single b' hab =>
        rcases hab with ⟨ha, hb, hB | ⟨heq, hHadj⟩⟩
        · exact Or.inr (Relation.TransGen.single
            ⟨mem_projSupport.2 ⟨a.2, ha⟩, mem_projSupport.2 ⟨b'.2, hb⟩, hB⟩)
        · refine Or.inl ⟨heq, Relation.TransGen.single ⟨?_, mem_fiberSlice.2 hb, hHadj⟩⟩
          rcases a with ⟨ia, ua⟩
          rcases b' with ⟨ib, ub⟩
          dsimp only at heq
          subst heq
          exact mem_fiberSlice.2 ha
      | @tail z y _ hzy ih =>
        rcases hzy with ⟨hz, hy, hB | ⟨heq2, hHadj⟩⟩
        · rcases ih with ⟨heq1, _⟩ | hBwalk
          · exact Or.inr (Relation.TransGen.single
              ⟨heq1 ▸ mem_projSupport.2 ⟨z.2, hz⟩, mem_projSupport.2 ⟨y.2, hy⟩, heq1 ▸ hB⟩)
          · exact Or.inr (hBwalk.tail ⟨mem_projSupport.2 ⟨z.2, hz⟩, mem_projSupport.2 ⟨y.2, hy⟩, hB⟩)
        · rcases ih with ⟨heq1, hHwalk⟩ | hBwalk
          · refine Or.inl ⟨heq1.trans heq2, ?_⟩
            rcases a with ⟨ia, ua⟩
            rcases z with ⟨iz, uz⟩
            rcases y with ⟨iy, uy⟩
            dsimp only at heq1 heq2 hHwalk hHadj
            subst heq1; subst heq2
            exact hHwalk.tail ⟨mem_fiberSlice.2 hz, mem_fiberSlice.2 hy, hHadj⟩
          · exact Or.inr (heq2 ▸ hBwalk)
    rcases hsplit x x htr with ⟨_, hHcyc⟩ | hBcyc
    · exact hH x.1 (mem_projSupport.2 ⟨x.2, hxU⟩) x.2 (mem_fiberSlice.2 hxU) hHcyc
    · exact hBS x.1 (mem_projSupport.2 ⟨x.2, hxU⟩) hBcyc

private noncomputable def supportLiftEquiv (S : Finset ι) :
    {U : Finset (Σ i, α i) // projSupport U = S} ≃
      (∀ i : {i // i ∈ S}, {R : Finset (α i.1) // R.Nonempty}) where
  toFun U := fun i => ⟨fiberSlice U.1 i.1, fiberSlice_nonempty_iff.2 (U.2.symm ▸ i.2)⟩
  invFun f :=
    let F : ∀ i, Finset (α i) := fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else ∅
    have hne : ∀ i ∈ S, (F i).Nonempty := fun i hi => by
      dsimp only [F]; simp only [hi, ↓reduceDIte]; exact (f ⟨i, hi⟩).2
    ⟨S.sigma F, projSupport_sigma_eq hne⟩
  left_inv U := by
    apply Subtype.ext
    ext ⟨i, u⟩
    simp only [Finset.mem_sigma]
    constructor
    · rintro ⟨hiS, hu⟩
      simp only [hiS, ↓reduceDIte, mem_fiberSlice] at hu
      exact hu
    · intro huU
      have hiS : i ∈ S := U.2 ▸ mem_projSupport.2 ⟨u, huU⟩
      exact ⟨hiS, by simp [hiS, huU]⟩
  right_inv f := by
    funext i
    apply Subtype.ext
    dsimp only
    rw [fiberSlice_sigma_eq i.2]
    simp [i.2]

/-- **Exact Fractional Dichromatic Substitution Feasibility Equivalence:**
For any finite loopless base `B` and nonempty finite loopless fibers `H i`, a real threshold `θ`
is achievable as a fractional acyclic cover of `B[H]` if and only if it is achievable as a
weighted fractional acyclic cover of `B` with vertex demands `p_i = vecChiF(H_i)`. -/
theorem lex_hasFracAcyclicCover_iff [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) (θ : ℝ) :
    (B.lex H).HasFracAcyclicCover θ ↔
      B.HasWeightedFracAcyclicCover (fun i => (H i).vecChiF) θ := by
  constructor
  · rintro ⟨w, hw_nn, hw_ac, hw_sum, hw_cov⟩
    let z : Finset ι → ℝ := fun S =>
      ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S), w U
    refine ⟨z, fun S => Finset.sum_nonneg fun U _ => hw_nn U, ?_, ?_, ?_⟩
    · intro S hpos
      have hex : ∃ U ∈ Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S), 0 < w U := by
        by_contra hall
        push Not at hall
        have hz0 : z S ≤ 0 := Finset.sum_nonpos fun U hU => hall U hU
        linarith
      obtain ⟨U, hU, hUpos⟩ := hex
      have hproj : projSupport U = S := (Finset.mem_filter.1 hU).2
      exact hproj ▸ ((lex_isAcyclicSet_iff B H U).1 (hw_ac U hUpos)).1
    · have htot : ∑ S : Finset ι, z S = ∑ U : Finset (Σ i, α i), w U := by
        dsimp only [z]
        exact Finset.sum_fiberwise_of_maps_to (g := projSupport) (fun _ _ => Finset.mem_univ _) w
      rw [htot]
      exact hw_sum
    · intro i
      rw [← (H i).hasFracAcyclicCover_iff_vecChiF_le]
      let wi : Finset (α i) → ℝ := fun R =>
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U ∧ fiberSlice U i = R), w U
      refine ⟨wi, fun R => Finset.sum_nonneg fun U _ => hw_nn U, ?_, ?_, ?_⟩
      · intro R hpos
        have hex : ∃ U ∈ Finset.univ.filter
            (fun U : Finset (Σ j, α j) => i ∈ projSupport U ∧ fiberSlice U i = R), 0 < w U := by
          by_contra hall
          push Not at hall
          have h0 : wi R ≤ 0 := Finset.sum_nonpos fun U hU => hall U hU
          linarith
        obtain ⟨U, hU, hUpos⟩ := hex
        rcases (Finset.mem_filter.1 hU).2 with ⟨hiU, hR⟩
        exact hR ▸ ((lex_isAcyclicSet_iff B H U).1 (hw_ac U hUpos)).2 i hiU
      · have h1 : ∑ R : Finset (α i), wi R =
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U), w U := by
          dsimp only [wi]
          have hfilt : ∀ R : Finset (α i),
              Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U ∧ fiberSlice U i = R) =
              (Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U)).filter
                (fun U => fiberSlice U i = R) := by
            intro R; ext U; simp
          simp_rw [hfilt]
          exact Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U))
            (t := Finset.univ) (g := fun U => fiberSlice U i) (f := w)
            (fun _ _ => Finset.mem_univ _)
        have h2 : ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S), z S =
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U), w U := by
          dsimp only [z]
          have hfilt : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S),
              Finset.univ.filter (fun U : Finset (Σ j, α j) => projSupport U = S) =
              (Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U)).filter
                (fun U => projSupport U = S) := by
            intro S hS; ext U
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
            exact ⟨fun h => ⟨h.symm ▸ hS, h⟩, fun h => h.2⟩
          rw [Finset.sum_congr rfl fun S hS => by rw [hfilt S hS]]
          exact Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U))
            (t := Finset.univ.filter (fun S : Finset ι => i ∈ S))
            (g := projSupport) (f := w)
            (fun U hU => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hU).2⟩)
        rw [h1, h2]
      · intro u
        have hcov := hw_cov ⟨i, u⟩
        refine hcov.trans_eq ?_
        have h1 : ∑ R ∈ Finset.univ.filter (fun R : Finset (α i) => u ∈ R), wi R =
            ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ j, α j) => (⟨i, u⟩ : Σ j, α j) ∈ U), w U := by
          dsimp only [wi]
          have hfilt : ∀ R ∈ Finset.univ.filter (fun R : Finset (α i) => u ∈ R),
              Finset.univ.filter (fun U : Finset (Σ j, α j) => i ∈ projSupport U ∧ fiberSlice U i = R) =
              (Finset.univ.filter (fun U : Finset (Σ j, α j) => (⟨i, u⟩ : Σ j, α j) ∈ U)).filter
                (fun U => fiberSlice U i = R) := by
            intro R hR; ext U
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
            constructor
            · rintro ⟨_, hEq⟩
              exact ⟨mem_fiberSlice.1 (hEq.symm ▸ hR), hEq⟩
            · rintro ⟨hmem, hEq⟩
              exact ⟨mem_projSupport.2 ⟨u, hmem⟩, hEq⟩
          rw [Finset.sum_congr rfl fun R hR => by rw [hfilt R hR]]
          exact Finset.sum_fiberwise_of_maps_to
            (s := Finset.univ.filter (fun U : Finset (Σ j, α j) => (⟨i, u⟩ : Σ j, α j) ∈ U))
            (t := Finset.univ.filter (fun R : Finset (α i) => u ∈ R))
            (g := fun U => fiberSlice U i) (f := w)
            (fun U hU => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_fiberSlice.2 (Finset.mem_filter.1 hU).2⟩)
        exact h1.symm
  · rintro ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
    have hex : ∀ i : ι, ∃ y : Finset (α i) → ℝ,
        (∀ R, 0 ≤ y R) ∧ y ∅ = 0 ∧ (∀ R, 0 < y R → (H i).IsAcyclicSet R) ∧
        (∑ R : Finset (α i), y R = (H i).vecChiF) ∧
        (∀ u : α i, 1 ≤ ∑ R ∈ Finset.univ.filter (fun R : Finset (α i) => u ∈ R), y R) :=
      fun i => (H i).exists_optimal_weightedFracAcyclicCover (p := fun _ => 1) (fun _ => zero_le_one)
    choose y hy_nn hy_empty hy_ac hy_sum hy_cov using hex
    let q : ∀ i : ι, Finset (α i) → ℝ := fun i R => y i R / (H i).vecChiF
    have hq_nn : ∀ i R, 0 ≤ q i R := fun i R => div_nonneg (hy_nn i R) (H i).vecChiF_pos.le
    have hq_empty : ∀ i, q i ∅ = 0 := fun i => by simp [q, hy_empty i]
    have hq_sum_ne : ∀ i : ι, (∑ R : {R : Finset (α i) // R.Nonempty}, q i R.1) = 1 := by
      intro i
      have h1 : ∑ R : {R : Finset (α i) // R.Nonempty}, q i R.1 = ∑ R : Finset (α i), q i R := by
        rw [← Finset.sum_subtype (p := Finset.Nonempty) (Finset.univ.filter Finset.Nonempty)
          (fun R => by simp) (fun R => q i R)]
        refine Finset.sum_subset (Finset.subset_univ _) fun R _ hnot => ?_
        have hE : R = ∅ := by
          rw [Finset.mem_filter] at hnot
          exact Finset.not_nonempty_iff_eq_empty.1 fun hne => hnot ⟨Finset.mem_univ _, hne⟩
        rw [hE, hq_empty i]
      rw [h1]
      dsimp only [q]
      rw [← Finset.sum_div, hy_sum i, div_self (H i).vecChiF_pos.ne']
    let w : Finset (Σ i, α i) → ℝ := fun U =>
      z (projSupport U) * ∏ i ∈ projSupport U, q i (fiberSlice U i)
    refine ⟨w, fun U => mul_nonneg (hz_nn _) (Finset.prod_nonneg fun i _ => hq_nn i _), ?_, ?_, ?_⟩
    · intro U hpos
      rw [lex_isAcyclicSet_iff]
      have hzpos : 0 < z (projSupport U) := by
        by_contra hle
        have hz0 : z (projSupport U) = 0 := le_antisymm (le_of_not_gt hle) (hz_nn _)
        dsimp only [w] at hpos; rw [hz0, zero_mul] at hpos; linarith
      refine ⟨hz_ac _ hzpos, fun i hi => ?_⟩
      have hqpos : 0 < q i (fiberSlice U i) := by
        by_contra hle
        have hq0 : q i (fiberSlice U i) = 0 := le_antisymm (le_of_not_gt hle) (hq_nn i _)
        have hprod0 : ∏ j ∈ projSupport U, q j (fiberSlice U j) = 0 :=
          Finset.prod_eq_zero hi hq0
        dsimp only [w] at hpos; rw [hprod0, mul_zero] at hpos; linarith
      exact hy_ac i _ (by rwa [div_pos_iff_of_pos_right (H i).vecChiF_pos] at hqpos)
    · have hfib : ∀ S : Finset ι,
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S), w U = z S := by
        intro S
        have h1 : ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S), w U =
            ∑ U : {U : Finset (Σ i, α i) // projSupport U = S},
              z S * ∏ i : {i // i ∈ S}, q i.1 (fiberSlice U.1 i.1) := by
          rw [Finset.sum_subtype (p := fun U => projSupport U = S)
            (Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S))
            (fun U => by simp) w]
          refine Finset.sum_congr rfl fun U _ => ?_
          dsimp only [w]
          rw [U.2, Finset.prod_coe_sort S (fun i => q i (fiberSlice U.1 i))]
        rw [h1, ← Finset.mul_sum]
        have hsum_eq :
            (∑ U : {U : Finset (Σ i, α i) // projSupport U = S},
              ∏ i : {i // i ∈ S}, q i.1 (fiberSlice U.1 i.1)) =
            ∑ f : ∀ i : {i // i ∈ S}, {R : Finset (α i.1) // R.Nonempty},
              ∏ i : {i // i ∈ S}, q i.1 (f i).1 :=
          Fintype.sum_equiv (supportLiftEquiv S) _ _ (fun _ => rfl)
        rw [hsum_eq,
          ← Fintype.prod_sum (fun (i : {i // i ∈ S}) (R : {R : Finset (α i.1) // R.Nonempty}) => q i.1 R.1)]
        have hprod1 : (∏ i : {i // i ∈ S}, ∑ R : {R : Finset (α i.1) // R.Nonempty}, q i.1 R.1) = 1 :=
          Finset.prod_eq_one fun i _ => hq_sum_ne i.1
        rw [hprod1, mul_one]
      have htot : ∑ U : Finset (Σ i, α i), w U = ∑ S : Finset ι, z S := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := projSupport) (f := w) (fun _ _ => Finset.mem_univ _)]
        exact Finset.sum_congr rfl fun S _ => hfib S
      rw [htot]
      exact hz_sum
    · intro ⟨i₀, u⟩
      have hq_u : 1 / (H i₀).vecChiF ≤
          ∑ R : {R : Finset (α i₀) // R.Nonempty}, if u ∈ R.1 then q i₀ R.1 else 0 := by
        have h1 : (∑ R : {R : Finset (α i₀) // R.Nonempty}, if u ∈ R.1 then q i₀ R.1 else 0) =
            ∑ R ∈ Finset.univ.filter (fun R : Finset (α i₀) => u ∈ R), q i₀ R := by
          rw [← Finset.sum_subtype (p := Finset.Nonempty) (Finset.univ.filter Finset.Nonempty)
            (fun R => by simp) (fun R => if u ∈ R then q i₀ R else 0), ← Finset.sum_filter]
          congr 1
          ext R
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨⟨u, h⟩, h⟩⟩
        rw [h1]
        dsimp only [q]
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hy_cov i₀ u) (H i₀).vecChiF_pos.le
      have hfib_u : ∀ S : Finset ι, i₀ ∈ S →
          (∑ U ∈ (Finset.univ.filter (fun U : Finset (Σ i, α i) => (⟨i₀, u⟩ : Σ i, α i) ∈ U)).filter
            (fun U => projSupport U = S), w U) =
          z S * (∑ R : {R : Finset (α i₀) // R.Nonempty}, if u ∈ R.1 then q i₀ R.1 else 0) := by
        intro S hi₀S
        let ψ : ∀ i : {i // i ∈ S}, {R : Finset (α i.1) // R.Nonempty} → ℝ := fun i R =>
          if h : i.1 = i₀ then (if u ∈ (h ▸ R.1) then q i.1 R.1 else 0) else q i.1 R.1
        have h1 :
            (∑ U ∈ (Finset.univ.filter (fun U : Finset (Σ i, α i) => (⟨i₀, u⟩ : Σ i, α i) ∈ U)).filter
              (fun U => projSupport U = S), w U) =
            ∑ U : {U : Finset (Σ i, α i) // projSupport U = S},
              z S * ∏ i : {i // i ∈ S}, ψ i (supportLiftEquiv S U i) := by
          have hsub : (Finset.univ.filter (fun U : Finset (Σ i, α i) => (⟨i₀, u⟩ : Σ i, α i) ∈ U)).filter
              (fun U => projSupport U = S) =
            (Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S)).filter
              (fun U => (⟨i₀, u⟩ : Σ i, α i) ∈ U) := by ext U; simp [and_comm]
          rw [hsub, Finset.sum_filter,
            Finset.sum_subtype (p := fun U => projSupport U = S)
              (Finset.univ.filter (fun U : Finset (Σ i, α i) => projSupport U = S))
              (fun U => by simp) (fun U => if (⟨i₀, u⟩ : Σ i, α i) ∈ U then w U else 0)]
          refine Finset.sum_congr rfl fun U _ => ?_
          have hproj : projSupport U.1 = S := U.2
          let idx : {i // i ∈ S} := ⟨i₀, hi₀S⟩
          have hprod_eq :
              (∏ i : {i // i ∈ S}, ψ i ⟨fiberSlice U.1 i.1, fiberSlice_nonempty_iff.2 (hproj.symm ▸ i.2)⟩) =
              if (⟨i₀, u⟩ : Σ i, α i) ∈ U.1 then ∏ i ∈ S, q i (fiberSlice U.1 i) else 0 := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
            have hrest :
                (∏ i ∈ Finset.univ.erase idx,
                  ψ i ⟨fiberSlice U.1 i.1, fiberSlice_nonempty_iff.2 (hproj.symm ▸ i.2)⟩) =
                ∏ i ∈ Finset.univ.erase idx, q i.1 (fiberSlice U.1 i.1) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i.1 ≠ i₀ := fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h)
              simp [ψ, hne]
            rw [hrest]
            by_cases huU : (⟨i₀, u⟩ : Σ i, α i) ∈ U.1
            · have hmem : u ∈ fiberSlice U.1 i₀ := mem_fiberSlice.2 huU
              simp only [huU, ↓reduceIte, ψ, idx, ↓reduceDIte, hmem]
              rw [← Finset.prod_coe_sort S (fun i => q i (fiberSlice U.1 i)),
                ← Finset.mul_prod_erase Finset.univ
                  (fun i : {i // i ∈ S} => q i.1 (fiberSlice U.1 i.1)) (Finset.mem_univ idx)]
            · have hmem : u ∉ fiberSlice U.1 i₀ := fun h => huU (mem_fiberSlice.1 h)
              simp [huU, ψ, idx, hmem]
          dsimp only [w]
          change (if (⟨i₀, u⟩ : Σ i, α i) ∈ U.1 then
              z (projSupport U.1) * ∏ i ∈ projSupport U.1, q i (fiberSlice U.1 i) else 0) =
            z S * ∏ i : {i // i ∈ S},
              ψ i ⟨fiberSlice U.1 i.1, fiberSlice_nonempty_iff.2 (hproj.symm ▸ i.2)⟩
          rw [hprod_eq, hproj]
          split_ifs <;> ring
        rw [h1, ← Finset.mul_sum,
          Fintype.sum_equiv (supportLiftEquiv S) _
            (fun f => ∏ i : {i // i ∈ S}, ψ i (f i)) (fun _ => rfl),
          ← Fintype.prod_sum]
        let idx : {i // i ∈ S} := ⟨i₀, hi₀S⟩
        rw [Finset.prod_eq_single idx]
        · simp [ψ, idx]
        · intro i _ hne
          have hne' : i.1 ≠ i₀ := fun h => hne (Subtype.ext h)
          simp [ψ, hne', hq_sum_ne i.1]
        · intro h; exact absurd (Finset.mem_univ idx) h
      have htot_u :
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Σ i, α i) => (⟨i₀, u⟩ : Σ i, α i) ∈ U), w U =
          (∑ S ∈ Finset.univ.filter (fun S : Finset ι => i₀ ∈ S), z S) *
            (∑ R : {R : Finset (α i₀) // R.Nonempty}, if u ∈ R.1 then q i₀ R.1 else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun U : Finset (Σ i, α i) => (⟨i₀, u⟩ : Σ i, α i) ∈ U))
          (t := Finset.univ.filter (fun S : Finset ι => i₀ ∈ S))
          (g := projSupport) (f := w)
          (fun U hU => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_projSupport.2 ⟨u, (Finset.mem_filter.1 hU).2⟩⟩)]
        rw [Finset.sum_congr rfl fun S hS => hfib_u S (Finset.mem_filter.1 hS).2, ← Finset.sum_mul]
      rw [htot_u]
      have hcov_i := hz_cov i₀
      have hS_nn : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i₀ ∈ S), z S :=
        Finset.sum_nonneg fun S _ => hz_nn S
      have hq_u_nn : 0 ≤ 1 / (H i₀).vecChiF := div_nonneg zero_le_one (H i₀).vecChiF_pos.le
      calc (1 : ℝ) = (H i₀).vecChiF * (1 / (H i₀).vecChiF) := by
            field_simp [(H i₀).vecChiF_pos.ne']
        _ ≤ (∑ S ∈ Finset.univ.filter (fun S : Finset ι => i₀ ∈ S), z S) *
              (∑ R : {R : Finset (α i₀) // R.Nonempty}, if u ∈ R.1 then q i₀ R.1 else 0) :=
            mul_le_mul hcov_i hq_u hq_u_nn hS_nn

/-- **Exact Fractional Dichromatic Substitution Theorem:**
For every finite loopless base `B` and family of nonempty finite loopless fibers `H i`,
`vecChiF(B[H]) = vecChiFWeighted B (fun i => vecChiF (H i))`. -/
theorem lex_vecChiF_eq [∀ i, Nonempty (α i)]
    (B : Digraph ι) (H : ∀ i, Digraph (α i)) :
    (B.lex H).vecChiF = B.vecChiFWeighted (fun i => (H i).vecChiF) := by
  have hp : ∀ i, 0 ≤ (H i).vecChiF := fun i => (H i).vecChiF_pos.le
  apply le_antisymm
  · rw [← (B.lex H).hasFracAcyclicCover_iff_vecChiF_le, lex_hasFracAcyclicCover_iff]
    exact (B.hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le hp _).2 le_rfl
  · rw [← B.hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le hp, ← lex_hasFracAcyclicCover_iff]
    exact ((B.lex H).hasFracAcyclicCover_iff_vecChiF_le _).2 le_rfl

/-- **Exact Multiplicativity of `vecChiF` under Uniform Lexicographic Blow-Up:**
For every finite loopless base `B` and nonempty finite loopless fiber `H`,
`vecChiF(B[H]) = vecChiF(B) * vecChiF(H)`. -/
theorem prodLex_vecChiF_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Nonempty W]
    (B : Digraph V) (H : Digraph W) :
    (B.prodLex H).vecChiF = B.vecChiF * H.vecChiF := by
  let e : V × W ≃ Σ _ : V, W := (Equiv.sigmaEquivProd V W).symm
  have hcomap : B.prodLex H = (B.lex (fun _ : V => H)).comap e := by
    apply Digraph.ext
    intro ⟨i, u⟩ ⟨j, v⟩
    simp only [prodLex, comap, lex, e, Equiv.sigmaEquivProd_symm_apply]
    constructor
    · rintro (hB | ⟨rfl, hH⟩)
      · exact Or.inl hB
      · exact Or.inr ⟨rfl, hH⟩
    · rintro (hB | ⟨heq, hH⟩)
      · exact Or.inl hB
      · subst heq; exact Or.inr ⟨rfl, hH⟩
  rw [hcomap, comap_vecChiF, lex_vecChiF_eq, B.vecChiFWeighted_const H.vecChiF_pos, mul_comm]

end VecChiFSubstitution

/-! ### Exact Directed-Cycle Fractional Dichromatic Formula (`k ≥ 2`) -/

section DirectedCycleFormula

/-- Directed cycle `C_k` on `Fin k` (`i → i + 1 mod k` for `k ≥ 2`; edgeless for `k ≤ 1`). -/
def dirCycle (k : ℕ) : Digraph (Fin k) where
  adj i j := 2 ≤ k ∧ (i.val + 1) % k = j.val
  loopless i h := by
    have h1 : 2 ≤ k := h.1
    have h2 : (i.val + 1) % k = i.val := h.2
    by_cases hi : i.val + 1 < k
    · rw [Nat.mod_eq_of_lt hi] at h2; omega
    · have hi' : i.val + 1 = k := by omega
      rw [hi', Nat.mod_self] at h2; omega

lemma dirCycle_sinkFree {k : ℕ} (hk : 2 ≤ k) : (dirCycle k).SinkFree := by
  intro i
  exact ⟨⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩, hk, rfl⟩

/-- A subset of the directed cycle `C_k` (`k ≥ 2`) is acyclic if and only if it is proper. -/
theorem dirCycle_isAcyclicSet_iff {k : ℕ} (hk : 2 ≤ k) (S : Finset (Fin k)) :
    (dirCycle k).IsAcyclicSet S ↔ S ≠ Finset.univ := by
  constructor
  · intro hA huniv
    subst huniv
    have hwalk : ∀ m : ℕ, 1 ≤ m →
        Relation.TransGen
          (fun x y => x ∈ (Finset.univ : Finset (Fin k)) ∧ y ∈ (Finset.univ : Finset (Fin k)) ∧
            (dirCycle k).adj x y)
          ⟨0, by omega⟩ ⟨m % k, Nat.mod_lt _ (by omega)⟩ := by
      intro m
      induction m with
      | zero => intro h0; omega
      | succ m ih =>
        intro _
        by_cases hm : m = 0
        · subst hm
          exact Relation.TransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, hk, by simp⟩
        · refine (ih (by omega)).tail ⟨Finset.mem_univ _, Finset.mem_univ _, hk, ?_⟩
          simp [Nat.mod_add_mod]
    have hloop := hwalk k (by omega)
    simp only [Nat.mod_self] at hloop
    exact hA ⟨0, by omega⟩ (Finset.mem_univ _) hloop
  · intro hne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, i₀ ∉ S := by
      by_contra hall; push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    let rank : Fin k → ℕ := fun i => (i.val + k - i₀.val) % k
    have hstep : ∀ u v : Fin k, u ∈ S → v ∈ S → (dirCycle k).adj u v → rank u < rank v := by
      intro u v _ hvS hadj
      have hv_ne : v.val ≠ i₀.val := fun h => hi₀ (Fin.ext h ▸ hvS)
      have hru := mod_dist_eq i₀.isLt u.isLt
      have hrv := mod_dist_eq i₀.isLt v.isLt
      have hvval : v.val = if u.val + 1 < k then u.val + 1 else 0 := by
        rw [← hadj.2]
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · have : u.val + 1 = k := by omega
          rw [this, Nat.mod_self]
      dsimp only [rank]
      split_ifs at hru hrv hvval <;> omega
    have hlt_tr : ∀ a b : Fin k,
        Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ (dirCycle k).adj x y) a b →
        rank a < rank b := by
      intro a b h
      induction h with
      | single hab => exact hstep _ _ hab.1 hab.2.1 hab.2.2
      | tail _ hbc ih => exact ih.trans (hstep _ _ hbc.1 hbc.2.1 hbc.2.2)
    intro v _ htr
    exact lt_irrefl (rank v) (hlt_tr v v htr)

/-- Witness that `Finset.univ` on `Fin k` is nonempty whenever `2 ≤ k`. -/
lemma univ_fin_nonempty {k : ℕ} (hk : 2 ≤ k) : (Finset.univ : Finset (Fin k)).Nonempty :=
  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩

/-- **Exact Weighted Fractional Dichromatic Formula on Directed Cycles (`k ≥ 2`):**
For every `k ≥ 2` and every nonnegative demand vector `p : Fin k → ℝ`,
`vecChiFWeighted (dirCycle k) p = max (max_i p_i) ((∑_i p_i) / (k - 1))`. -/
theorem dirCycle_vecChiFWeighted_eq {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (dirCycle k).vecChiFWeighted p =
      max (Finset.univ.sup' (univ_fin_nonempty hk) p) ((∑ i : Fin k, p i) / ((k : ℝ) - 1)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set M : ℝ := Finset.univ.sup' (univ_fin_nonempty hk) p
  set T : ℝ := max M ((∑ i : Fin k, p i) / ((k : ℝ) - 1))
  have hM_nn : 0 ≤ M := (hp ⟨0, by omega⟩).trans (Finset.le_sup' p (Finset.mem_univ _))
  have hT_nn : 0 ≤ T := hM_nn.trans (le_max_left _ _)
  have hp_le_T : ∀ i : Fin k, p i ≤ T := fun i =>
    (Finset.le_sup' p (Finset.mem_univ i)).trans (le_max_left _ _)
  have hsum_le_T : ∑ i : Fin k, p i ≤ ((k : ℝ) - 1) * T := by
    have h1 : (∑ i : Fin k, p i) / ((k : ℝ) - 1) ≤ T := le_max_right _ _
    exact (div_le_iff₀ hk1_pos).1 h1 |>.trans_eq (mul_comm _ _)
  apply le_antisymm
  · rw [← (dirCycle k).hasWeightedFracAcyclicCover_iff_vecChiFWeighted_le hp]
    let d : Fin k → ℝ := fun i => T - p i
    have hd_nn : ∀ i : Fin k, 0 ≤ d i := fun i => sub_nonneg.2 (hp_le_T i)
    have hsum_d : ∑ i : Fin k, d i = (k : ℝ) * T - ∑ i : Fin k, p i := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hT_le_d : T ≤ ∑ i : Fin k, d i := by linarith
    let b : Fin k → ℝ := fun i =>
      if ∑ j : Fin k, d j = 0 then 0 else (T / ∑ j : Fin k, d j) * d i
    have hb_nn : ∀ i : Fin k, 0 ≤ b i := fun i => by
      dsimp only [b]
      split_ifs with h0
      · exact le_rfl
      · have hd_pos : 0 < ∑ j : Fin k, d j :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hd_nn j) (Ne.symm h0)
        exact mul_nonneg (div_nonneg hT_nn hd_pos.le) (hd_nn i)
    have hb_le_d : ∀ i : Fin k, b i ≤ d i := fun i => by
      dsimp only [b]
      split_ifs with h0
      · exact hd_nn i
      · have hd_pos : 0 < ∑ j : Fin k, d j :=
          lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hd_nn j) (Ne.symm h0)
        have hfrac_le : T / ∑ j : Fin k, d j ≤ 1 := (div_le_one hd_pos).2 hT_le_d
        calc (T / ∑ j : Fin k, d j) * d i ≤ 1 * d i := mul_le_mul_of_nonneg_right hfrac_le (hd_nn i)
          _ = d i := one_mul _
    have hb_sum : ∑ i : Fin k, b i = T := by
      dsimp only [b]
      by_cases h0 : ∑ j : Fin k, d j = 0
      · simp only [h0, ↓reduceIte, Finset.sum_const_zero]
        linarith
      · simp only [h0, ↓reduceIte, ← Finset.mul_sum]
        exact div_mul_cancel₀ T h0
    let z : Finset (Fin k) → ℝ := fun S =>
      ∑ i : Fin k, if S = Finset.univ.erase i then b i else 0
    refine ⟨z, fun S => Finset.sum_nonneg fun i _ => by split_ifs; exact hb_nn i; exact le_rfl,
      ?_, ?_, ?_⟩
    · intro S hpos
      rw [dirCycle_isAcyclicSet_iff hk]
      intro huniv
      have hz0 : z S = 0 := Finset.sum_eq_zero fun i _ => by
        have hne : S ≠ Finset.univ.erase i := fun h => by
          have : i ∈ S := huniv ▸ Finset.mem_univ i
          rw [h] at this
          exact Finset.notMem_erase i Finset.univ this
        simp [hne]
      linarith
    · have htot : ∑ S : Finset (Fin k), z S = ∑ i : Fin k, b i := by
        dsimp only [z]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (Finset.univ.erase i)]
        · simp
        · intro S _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [htot, hb_sum]
    · intro j
      have hcov_eq : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => j ∈ S), z S =
          (∑ i : Fin k, b i) - b j := by
        dsimp only [z]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin k,
            (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => j ∈ S),
              if S = Finset.univ.erase i then b i else 0) =
            if i = j then 0 else b i := by
          intro i
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            refine Finset.sum_eq_zero fun S hS => ?_
            have hne : S ≠ Finset.univ.erase i := fun h => by
              have hjS : i ∈ S := (Finset.mem_filter.1 hS).2
              rw [h] at hjS
              exact Finset.notMem_erase i Finset.univ hjS
            simp [hne]
          · simp only [hij, ↓reduceIte]
            have hmem : Finset.univ.erase i ∈ Finset.univ.filter (fun S : Finset (Fin k) => j ∈ S) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩⟩
            rw [Finset.sum_eq_single (Finset.univ.erase i)]
            · simp
            · intro S _ hne; simp [hne]
            · intro h; exact absurd hmem h
        rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hsum_er : ∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ℝ) else b i) =
            ∑ i ∈ Finset.univ.erase j, b i :=
          Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
        rw [hsum_er, ← Finset.add_sum_erase (Finset.univ : Finset (Fin k)) b (Finset.mem_univ j)]
        simp only [↓reduceIte, zero_add]
        ring
      rw [hcov_eq, hb_sum]
      have := hb_le_d j
      dsimp only [d] at this
      linarith
  · obtain ⟨z, hz_nn, _, hz_ac, hz_sum, hz_cov⟩ :=
      (dirCycle k).exists_optimal_weightedFracAcyclicCover hp
    rw [← hz_sum]
    apply max_le
    · refine Finset.sup'_le (univ_fin_nonempty hk) p fun i _ => ?_
      exact (hz_cov i).trans (Finset.sum_le_univ_sum_of_nonneg hz_nn)
    · rw [div_le_iff₀ hk1_pos]
      have hcard_le : ∀ S : Finset (Fin k), 0 < z S → (S.card : ℝ) ≤ (k : ℝ) - 1 := by
        intro S hpos
        have hne : S ≠ Finset.univ := (dirCycle_isAcyclicSet_iff hk S).1 (hz_ac S hpos)
        have hlt : S.card < k := by
          have := (Finset.card_lt_iff_ne_univ S).2 hne
          simpa using this
        have hnat : S.card ≤ k - 1 := by omega
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        exact (Nat.cast_le.2 hnat).trans_eq hcast
      have hsum_cov : ∑ i : Fin k, p i ≤ ∑ S : Finset (Fin k), (S.card : ℝ) * z S := by
        calc ∑ i : Fin k, p i
            ≤ ∑ i : Fin k, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S), z S :=
              Finset.sum_le_sum fun i _ => hz_cov i
          _ = ∑ i : Fin k, ∑ S : Finset (Fin k), if i ∈ S then z S else 0 := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
          _ = ∑ S : Finset (Fin k), ∑ i : Fin k, if i ∈ S then z S else 0 := Finset.sum_comm
          _ = ∑ S : Finset (Fin k), (S.card : ℝ) * z S := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
      have hupper : ∑ S : Finset (Fin k), (S.card : ℝ) * z S ≤
          (∑ S : Finset (Fin k), z S) * ((k : ℝ) - 1) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun S _ => ?_
        by_cases hpos : 0 < z S
        · calc (S.card : ℝ) * z S = z S * (S.card : ℝ) := mul_comm _ _
            _ ≤ z S * ((k : ℝ) - 1) := mul_le_mul_of_nonneg_left (hcard_le S hpos) hpos.le
        · have hz0 : z S = 0 := le_antisymm (le_of_not_gt hpos) (hz_nn S)
          simp [hz0]
      exact hsum_cov.trans hupper

/-- Exact fractional dichromatic number of a directed cycle `C_k` (`k ≥ 2`): `k / (k - 1)`. -/
theorem dirCycle_vecChiF_eq {k : ℕ} (hk : 2 ≤ k) :
    (dirCycle k).vecChiF = (k : ℝ) / ((k : ℝ) - 1) := by
  rw [vecChiF, dirCycle_vecChiFWeighted_eq hk (fun _ => zero_le_one)]
  have hsup : Finset.univ.sup' (univ_fin_nonempty hk) (fun _ : Fin k => (1 : ℝ)) = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ => le_rfl
    · exact Finset.le_sup' (fun _ : Fin k => (1 : ℝ)) (Finset.mem_univ ⟨0, by omega⟩)
  have hsum : ∑ _i : Fin k, (1 : ℝ) = (k : ℝ) := by simp
  rw [hsup, hsum, max_eq_right]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [le_div_iff₀ hk1_pos]
  linarith

/-- **Exact Directed-Cycle Blowup Formula (`k ≥ 2`):**
For every `k ≥ 2` and every family of nonempty finite loopless fibers `H_0, ..., H_{k-1}`,
`vecChiF(C_k[H_0, ..., H_{k-1}]) = max (max_i vecChiF(H_i), (∑_i vecChiF(H_i)) / (k - 1))`. -/
theorem dirCycle_lex_vecChiF_eq {k : ℕ} (hk : 2 ≤ k)
    {α : Fin k → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i : Fin k, Digraph (α i)) :
    ((dirCycle k).lex H).vecChiF =
      max (Finset.univ.sup' (univ_fin_nonempty hk) (fun i => (H i).vecChiF))
          ((∑ i : Fin k, (H i).vecChiF) / ((k : ℝ) - 1)) := by
  rw [lex_vecChiF_eq, dirCycle_vecChiFWeighted_eq hk (fun i => (H i).vecChiF_pos.le)]

end DirectedCycleFormula

end FractionalDichromatic

end Digraph

end DATG.Core.Coverage

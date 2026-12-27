/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DATG.Core.Coverage — Asymmetric Closed-Neighborhood Coverage & Strong-Prime Renormalization

This module builds a self-contained Lean 4.35 theory of asymmetric closed-neighborhood coverage,
bilinear energy polarization, and strong-prime renormalization for finite loopless digraphs
(digons allowed), unifying classical foundations and flagship DATG theorems:

1. **Classical Foundations & Universal Independent-Set Floor:**
   - Finite loopless digraphs `Digraph V`, neighborhoods `inN`, `outN`, `closedIn`,
     kernels `IsKernel`, quasi-kernels `IsQuasiKernel`, weighted coverage `HasCovGe`,
     half-self-credit renormalization `HasHalfCovGe`, and independent-set relaxations
     `HasIndCovGe` / `HasIndHalfCovGe`.
   - **Chvátal–Lovász Quasi-Kernel Existence Theorem (1974)** (`chvatal_lovasz_exists_qk`).
   - **Universal Independent-Set Coverage Floor** (`universal_ind_cov_floor`, Neon #5 Thm 2.1(3)):
     `HasIndCovGe D (1 / 2 + 1 / (2 * n))` and `HasIndHalfCovGe D (1 / 2)` via bilinear energy
     polarization cancellation.

2. **Bilinear Energy Polarization Closures & Landau's King Theorem:**
   - Half-asymmetric quasi-transitive (`IsHAQT`) digraphs, encompassing tournaments, semicomplete
     digraphs (with digons), and quasi-transitive digraphs.
   - **Greedy-King Polarization Closure** (`haqt_greedy_king_cov`, `haqt_greedy_king_halfCov`,
     Neon #5 Thm 3.1).
   - **Landau's King Theorem (1953)** (`landau_absorbing_king_theorem`, `landau_king_theorem`)
     as a direct corollary, including the closed-neighborhood size floor `(n + 1) / 2`.
   - **Semicomplete `r`-Partite Closure** (`semicomplete_rPartite_hasCovGe`, Neon #5 Thm 3.2).
   - **Target Lemma, Bipartite Kernel-Perfection, & Chromatic/KP-Cover Closures**
     (`target_lemma`, `isKP_of_bipartite`, `kp_cover_hasCovGe`, `chromatic_hasCovGe`,
     `four_colorable_hasCovGe_half`, Neon #5 Thm 3.4).
   - **Universal Round-Digraph Coverage & Back-Jump `π`-Cycle Closure**
     (`round_hasCovGe_half`, Neon #5 Thm 3.3; `round_hasHalfCovGe_half`, Neon #9 Thm 1.2).

3. **Strong-Prime Renormalization, Lexicographic Substitution, Blow-Up Sandwich,
   Localized Trimming, Quadruple Universal Equivalence, & Hereditary Renormalization:**
   - Sink-core reduction, out-closed/strong-component condensation closure, and lexicographic
     substitution closure of `HasHalfCovGe D (1 / 2)` (Neon #5 Thm 2.3(1–3)).
   - Rotational regular tournament `rotTournament k` and the **Blow-Up Renormalization Sandwich**
     (Neon #5 Thm 2.2).
   - **Localized Trimming** (Astra #114 §2) and the universal equivalence
     `2 * q_2 ≤ n ↔ HasCovGe (1 / 2)` on sink-free digraphs.
   - **Quadruple Universal Strong-Prime Equivalence** (Neon #5 Thm 2.3(4)).
   - **Complementary-Kernel Lift** (Neon #5 Thm 2.4(1)), **Hereditary Renormalization Bridge**
     (`hereditary_renormalization_bridge`, Neon #9 Thm 1.1(1)), and **Exact Integral
     Hereditary-KP / 4-Colorable Half-Credit Bounds** (`hereditary_kp_hasHalfCovGe`,
     `four_colorable_hasHalfCovGe_three_eighths`, Neon #9 Thm 1.1(3)).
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

/-- Real-valued closed-neighborhood coverage invariant `γ_cov(D)`. -/
noncomputable def gammaCov : ℝ :=
  sSup {θ : ℝ | D.HasCovGe θ}

/-- Real-valued half-self-credit renormalization invariant `γ_cov^(1/2)(D)`. -/
noncomputable def gammaHalfCov : ℝ :=
  sSup {θ : ℝ | D.HasHalfCovGe θ}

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

/-- Characterization of `HasCovGe` via the real supremum `gammaCov` on nonempty digraphs. -/
theorem hasCovGe_iff_le_gammaCov [Nonempty V] (θ : ℝ) :
    D.HasCovGe θ ↔ θ ≤ D.gammaCov := by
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
    · have hupper : D.gammaCov ≤ (∑ v ∈ D.closedIn Qmax, f v) / (∑ v : V, f v) := by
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
    · have hupper : D.gammaHalfCov ≤ D.halfWeight f Qmax / (∑ v : V, f v) := by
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

/-- **Universal Independent-Set Coverage Floor (Neon #5 Thm 2.1(3)):**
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

/-- **Greedy-King Polarization Coverage Closure (Neon #5 Thm 3.1, Full-Ball Form):**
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

/-- **Greedy-King Polarization Renormalization Closure (Neon #5 Thm 3.1, Half-Credit Form):**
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

/-- **Semicomplete `r`-Partite Coverage Closure (Neon #5 Thm 3.2):**
Every nonempty semicomplete `r`-partite digraph (arbitrary cross-arcs, digons allowed) satisfies
`HasCovGe D (1 / 2 + 1 / (2 * r))`. -/
theorem semicomplete_rPartite_hasCovGe [Nonempty V] {r : ℕ} (hr : 1 ≤ r)
    (color : V → Fin r)
    (hproper : ∀ u v : V, D.adj u v → color u ≠ color v)
    (hsemi : ∀ u v : V, color u ≠ color v → D.adj u v ∨ D.adj v u) :
    D.HasCovGe (1 / 2 + 1 / (2 * (r : ℝ))) := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let part : Fin r → Finset V := fun i => Finset.univ.filter fun v => color v = i
  have hpart_ind : ∀ i : Fin r, D.IsIndep (part i) := by
    intro i u hu v hv hadj
    exact hproper u v hadj
      ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  intro f hf
  let a : Fin r → ℝ := fun i => ∑ v ∈ part i, f v
  let b : Fin r → ℝ := fun i => ∑ v ∈ D.closedIn (part i), f v
  have ha_nonneg : ∀ i : Fin r, 0 ≤ a i := fun i => Finset.sum_nonneg fun v _ => hf v
  have hsum_a : ∑ i : Fin r, a i = ∑ v : V, f v := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := color) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [a, part] using this
  have hpair_ge : ∀ i j : Fin r, i ≠ j →
      a i * a j ≤ (∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0) +
        (∑ x ∈ part i, ∑ u ∈ part j, if x ∈ D.closedIn (part j) then f x * f u else 0) := by
    intro i j hij
    have hmul : a i * a j = ∑ x ∈ part i, ∑ u ∈ part j, f x * f u := by
      dsimp only [a]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
    rw [hmul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    have hcol : color x ≠ color u := by
      rw [(Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hu).2]
      exact hij
    have hfxu : 0 ≤ f x * f u := mul_nonneg (hf x) (hf u)
    rcases hsemi x u hcol with hxu | hux
    · have hx_in : x ∈ D.closedIn (part j) := (D.mem_closedIn).2 (Or.inr ⟨u, hu, hxu⟩)
      by_cases hu_in : u ∈ D.closedIn (part i) <;> simp [hx_in, hu_in, hfxu]
    · have hu_in : u ∈ D.closedIn (part i) := (D.mem_closedIn).2 (Or.inr ⟨x, hx, hux⟩)
      by_cases hx_in : x ∈ D.closedIn (part j) <;> simp [hx_in, hu_in, hfxu]
  have hbilin : ∀ i : Fin r,
      a i * b i = (a i) ^ 2 +
        ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0 := by
    intro i
    have hb_split : b i = a i + ∑ j ∈ Finset.univ.erase i,
        ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f u else 0 := by
      have hfib : b i = ∑ j : Fin r, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f u else 0 := by
        have h1 : b i = ∑ u : V, if u ∈ D.closedIn (part i) then f u else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1]
        have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := color) (f := fun u => if u ∈ D.closedIn (part i) then f u else 0)
          (fun _ _ => Finset.mem_univ _)
        simpa [part] using this.symm
      rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr rfl fun u hu => ?_
      simp [D.subset_closedIn (part i) hu]
    rw [hb_split, mul_add, sq]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have h2sum : (∑ i : Fin r, a i) ^ 2 + (∑ i : Fin r, (a i) ^ 2) ≤ 2 * ∑ i : Fin r, a i * b i := by
    have hsum_ab : ∑ i : Fin r, a i * b i = (∑ i : Fin r, (a i) ^ 2) +
        ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0 := by
      rw [Finset.sum_congr rfl fun i _ => hbilin i, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0) =
        ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if x ∈ D.closedIn (part j) then f x * f u else 0 := by
      have hrewrite : ∀ g : Fin r → Fin r → ℝ,
          (∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, g i j) =
            ∑ i : Fin r, ∑ j : Fin r, if j ≠ i then g i j else 0 := by
        intro g
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      rw [hrewrite, hrewrite, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
        split_ifs <;> ring
    have hoff : ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, a i * a j ≤
        2 * ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i,
          ∑ x ∈ part i, ∑ u ∈ part j, if u ∈ D.closedIn (part i) then f x * f u else 0 := by
      rw [two_mul]
      nth_rw 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      exact hpair_ge i j (Finset.ne_of_mem_erase hj).symm
    have hsq : (∑ i : Fin r, a i) ^ 2 =
        (∑ i : Fin r, (a i) ^ 2) + ∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, a i * a j := by
      rw [sq, Finset.sum_mul]
      have : ∀ i : Fin r, a i * ∑ j : Fin r, a j =
          (a i) ^ 2 + ∑ j ∈ Finset.univ.erase i, a i * a j := by
        intro i
        rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib]
    linarith
  obtain ⟨i₀, _, hlex⟩ :=
    exists_lex_max (Finset.univ : Finset (Fin r)) Finset.univ_nonempty b
      (fun i => (D.closedIn (part i)).card)
  have hbmax : ∀ i : Fin r, b i ≤ b i₀ := fun i => by
    rcases hlex i (Finset.mem_univ i) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hcov : (1 / 2 + 1 / (2 * (r : ℝ))) * (∑ v : V, f v) ≤ b i₀ := by
    rw [← hsum_a]
    have hS_nonneg : 0 ≤ ∑ i : Fin r, a i := Finset.sum_nonneg fun i _ => ha_nonneg i
    rcases eq_or_lt_of_le hS_nonneg with hzero | hpos
    · rw [← hzero, mul_zero]
      exact Finset.sum_nonneg fun v _ => hf v
    · have hcs : (∑ i : Fin r, a i) ^ 2 ≤ (r : ℝ) * ∑ i : Fin r, (a i) ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin r)) a
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hab_le : ∑ i : Fin r, a i * b i ≤ (∑ i : Fin r, a i) * b i₀ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbmax i) (ha_nonneg i)
      have hcomb : (1 / 2 + 1 / (2 * (r : ℝ))) * (∑ i : Fin r, a i) ^ 2 ≤
          (∑ i : Fin r, a i) * b i₀ := by
        have h1 : (1 / (2 * (r : ℝ))) * (∑ i : Fin r, a i) ^ 2 ≤
            (1 / 2 : ℝ) * ∑ i : Fin r, (a i) ^ 2 := by
          have h2r : (0 : ℝ) < 2 * (r : ℝ) := by positivity
          rw [one_div_mul_eq_div, div_le_iff₀ h2r]
          linarith
        linarith
      nlinarith
  refine ⟨part i₀, ⟨hpart_ind i₀, ?_⟩, hcov⟩
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  by_contra hv_not2
  have hv_not1 : v ∉ D.closedIn (part i₀) :=
    fun h => hv_not2 (D.subset_closedIn _ h)
  let j : Fin r := color v
  have hvj : v ∈ part j := Finset.mem_filter.2 ⟨Finset.mem_univ v, rfl⟩
  have hsub : D.closedIn (part i₀) ⊆ D.closedIn (part j) := by
    intro u hu
    rcases (D.mem_closedIn).1 hu with hu0 | ⟨x, hx0, hux⟩
    · have hcol : color u ≠ color v := by
        intro heq
        have hv0 : v ∈ part i₀ := Finset.mem_filter.2
          ⟨Finset.mem_univ v, heq.symm.trans (Finset.mem_filter.1 hu0).2⟩
        exact hv_not1 (D.subset_closedIn _ hv0)
      rcases hsemi u v hcol with huv | hvu
      · exact (D.mem_closedIn).2 (Or.inr ⟨v, hvj, huv⟩)
      · exact (hv_not1 ((D.mem_closedIn).2 (Or.inr ⟨u, hu0, hvu⟩))).elim
    · by_cases hcol : color u = j
      · exact (D.mem_closedIn).2 (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ u, hcol⟩))
      · rcases hsemi u v hcol with huv | hvu
        · exact (D.mem_closedIn).2 (Or.inr ⟨v, hvj, huv⟩)
        · exact (hv_not2 ((D.mem_closedIn).2
            (Or.inr ⟨u, (D.mem_closedIn).2 (Or.inr ⟨x, hx0, hux⟩), hvu⟩))).elim
  have hcard_lt : (D.closedIn (part i₀)).card < (D.closedIn (part j)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq => hv_not1 (heq ▸ D.subset_closedIn _ hvj)⟩
  have hb_le : b i₀ ≤ b j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hf u
  rcases hlex j (Finset.mem_univ j) with hlt | ⟨_, hle⟩
  · linarith
  · omega

/-! ### Target Lemma, Bipartite Kernel-Perfection, & Chromatic / KP-Cover Closures -/

/-- **Target Lemma (Astra #114 §1):**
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

/-- **KP-Cover Coverage Closure (Neon #5 Thm 3.4, Part 1):**
If `V` is covered by `m ≥ 1` kernel-perfect sets, then `HasCovGe D (1 / m)`. -/
theorem kp_cover_hasCovGe {m : ℕ} (hm : 1 ≤ m) (T : Fin m → Finset V)
    (hcover : ∀ v : V, ∃ i : Fin m, v ∈ T i) (hKP : ∀ i : Fin m, D.IsKP (T i)) :
    D.HasCovGe (1 / (m : ℝ)) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  intro f hf
  have hsum_ge : ∑ v : V, f v ≤ ∑ i : Fin m, ∑ v ∈ T i, f v := by
    have h1 : ∀ i : Fin m, ∑ v ∈ T i, f v = ∑ v : V, if v ∈ T i then f v else 0 := fun i => by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨i₀, hi₀⟩ := hcover v
    have hle : (if v ∈ T i₀ then f v else 0) ≤ ∑ i : Fin m, if v ∈ T i then f v else 0 :=
      Finset.single_le_sum (f := fun i : Fin m => if v ∈ T i then f v else 0)
        (fun i _ => by split_ifs; exact hf v; exact le_rfl) (Finset.mem_univ i₀)
    simpa [hi₀] using hle
  obtain ⟨i₀, _, hmax⟩ := (Finset.univ : Finset (Fin m)).exists_max_image
    (fun i => ∑ v ∈ T i, f v) Finset.univ_nonempty
  have hsum_le : ∑ i : Fin m, ∑ v ∈ T i, f v ≤ (m : ℝ) * ∑ v ∈ T i₀, f v := by
    calc ∑ i : Fin m, ∑ v ∈ T i, f v
        ≤ ∑ _i : Fin m, ∑ v ∈ T i₀, f v := Finset.sum_le_sum fun i _ => hmax i (Finset.mem_univ i)
      _ = (m : ℝ) * ∑ v ∈ T i₀, f v := by simp
  obtain ⟨Q, hQ, hTQ, _⟩ := D.target_lemma (hKP i₀)
  refine ⟨Q, hQ, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hT_ge : (1 / (m : ℝ)) * (∑ v : V, f v) ≤ ∑ v ∈ T i₀, f v := by
    rw [one_div_mul_eq_div, div_le_iff₀ hm_pos]
    linarith
  exact hT_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hTQ fun v _ _ => hf v)

/-- **Chromatic Coverage Closure (Neon #5 Thm 3.4, Part 2):**
Every properly `k`-colorable digraph (`k ≥ 2`, digons counted as edges) satisfies
`HasCovGe D (2 / k)`. -/
theorem chromatic_hasCovGe {k : ℕ} (hk : 2 ≤ k) (c : V → Fin k)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasCovGe (2 / (k : ℝ)) := by
  let part : Fin k → Finset V := fun i => Finset.univ.filter fun v => c v = i
  have hpart_ind : ∀ i : Fin k, D.IsIndep (part i) := fun i u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  intro f hf
  let a : Fin k → ℝ := fun i => ∑ v ∈ part i, f v
  have hsum_a : ∑ i : Fin k, a i = ∑ v : V, f v := by
    have := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := c) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa [a, part] using this
  let pairs : Finset (Fin k × Fin k) := (Finset.univ : Finset (Fin k)).offDiag
  have hpairs_ne : pairs.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hpairs_card : pairs.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    have hsub : k * k - k = k * (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.mul_succ]
    exact hsub
  have hsum_pairs : ∑ p ∈ pairs, (a p.1 + a p.2) = 2 * ((k - 1 : ℕ) : ℝ) * (∑ v : V, f v) := by
    have hfilt : pairs = (Finset.univ ×ˢ Finset.univ).filter fun p : Fin k × Fin k => p.1 ≠ p.2 := by
      ext ⟨i, j⟩
      simp [pairs]
    rw [hfilt, Finset.sum_filter, Finset.sum_product]
    have hinner : ∀ i : Fin k, (∑ j : Fin k, if i ≠ j then a i + a j else 0) =
        ((k - 1 : ℕ) : ℝ) * a i + ((∑ j : Fin k, a j) - a i) := by
      intro i
      have hsub1 : (∑ j : Fin k, if i ≠ j then a i + a j else 0) =
          (∑ j : Fin k, (a i + a j)) - (a i + a i) := by
        have hadd : (∑ j : Fin k, (a i + a j)) =
            (∑ j : Fin k, if i ≠ j then a i + a j else 0) + (a i + a i) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_comm]
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h0 : (if i ≠ i then a i + a i else 0) = 0 := by simp
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hij]
        linarith
      rw [hsub1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hk_cast]
      ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hsum_a]
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hk_cast]
    ring
  obtain ⟨p₀, hp₀, hmax⟩ := pairs.exists_max_image (fun p => a p.1 + a p.2) hpairs_ne
  have hne0 : p₀.1 ≠ p₀.2 := (Finset.mem_offDiag.1 hp₀).2.2
  have hle_sum : ∑ p ∈ pairs, (a p.1 + a p.2) ≤ (pairs.card : ℝ) * (a p₀.1 + a p₀.2) := by
    calc ∑ p ∈ pairs, (a p.1 + a p.2)
        ≤ ∑ _p ∈ pairs, (a p₀.1 + a p₀.2) := Finset.sum_le_sum fun p hp => hmax p hp
      _ = (pairs.card : ℝ) * (a p₀.1 + a p₀.2) := by simp
  have hge_pair : (2 / (k : ℝ)) * (∑ v : V, f v) ≤ a p₀.1 + a p₀.2 := by
    rw [hsum_pairs, hpairs_card, Nat.cast_mul] at hle_sum
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    nlinarith
  have hdisj : Disjoint (part p₀.1) (part p₀.2) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact hne0 ((Finset.mem_filter.1 hv1).2.symm.trans (Finset.mem_filter.1 hv2).2)
  have hKP : D.IsKP (part p₀.1 ∪ part p₀.2) :=
    D.isKP_of_bipartite (hpart_ind p₀.1) (hpart_ind p₀.2)
  obtain ⟨Q, hQ, hTQ, _⟩ := D.target_lemma hKP
  refine ⟨Q, hQ, ?_⟩
  have hsum_union : a p₀.1 + a p₀.2 = ∑ v ∈ part p₀.1 ∪ part p₀.2, f v := by
    rw [Finset.sum_union hdisj]
  exact (hge_pair.trans hsum_union.le).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hTQ fun v _ _ => hf v)

/-- **Four-Colorable Coverage Closure (Corollary of Neon #5 Thm 3.4):**
Every properly `4`-colorable digraph satisfies `HasCovGe D (1 / 2)`. -/
theorem four_colorable_hasCovGe_half (c : V → Fin 4)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasCovGe (1 / 2 : ℝ) := by
  have h := D.chromatic_hasCovGe (by omega : 2 ≤ 4) c hproper
  norm_num at h
  exact h

/-- **Three-Colorable Coverage Closure (Corollary of Neon #5 Thm 3.4):**
Every properly `3`-colorable digraph satisfies `HasCovGe D (2 / 3)`. -/
theorem three_colorable_hasCovGe_two_thirds (c : V → Fin 3)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasCovGe (2 / 3 : ℝ) := by
  have h := D.chromatic_hasCovGe (by omega : 2 ≤ 3) c hproper
  norm_num at h
  exact h

end Closures

/-! ## Section 4: Complementary-Kernel Lift, Hereditary Bridge, Round Digraphs, & Renormalization -/

section LiftAndBridge

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

/-- **Complementary-Kernel Lift (Neon #5 Thm 2.4(1)):**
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

/-- **Universal Hereditary Renormalization Bridge (Neon #9 Thm 1.1(1)):**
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

/-- **Exact Integral Hereditary-KP Chromatic Bound for `HasHalfCovGe` (Neon #9 Thm 1.1(3)):**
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

/-- **Four-Colorable Half-Credit Renormalization Floor (Neon #9 Thm 1.1(3)):**
Every properly `4`-colorable digraph satisfies `HasHalfCovGe D (3 / 8)` (strictly improving
the generic `1 / 3` from `η / (1 + η)`). -/
theorem four_colorable_hasHalfCovGe_three_eighths (c : V → Fin 4)
    (hproper : ∀ u v : V, D.adj u v → c u ≠ c v) :
    D.HasHalfCovGe (3 / 8 : ℝ) := by
  let part : Fin 4 → Finset V := fun i => Finset.univ.filter fun v => c v = i
  have hpart_ind : ∀ i : Fin 4, D.IsIndep (part i) := fun i u hu v hv hadj =>
    hproper u v hadj ((Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2.symm)
  let T : Fin 2 → Finset V := fun j =>
    if j.val = 0 then part 0 ∪ part 1 else part 2 ∪ part 3
  have hcover : ∀ v : V, ∃ j : Fin 2, v ∈ T j := fun v => by
    match hcv : c v with
    | ⟨0, _⟩ => exact ⟨0, by simp [T, part, hcv]⟩
    | ⟨1, _⟩ => exact ⟨0, by simp [T, part, hcv]⟩
    | ⟨2, _⟩ => exact ⟨1, by simp [T, part, hcv]⟩
    | ⟨3, _⟩ => exact ⟨1, by simp [T, part, hcv]⟩
  have hKP : ∀ j : Fin 2, D.IsKP (T j) := fun j => by
    match j with
    | ⟨0, _⟩ => exact D.isKP_of_bipartite (hpart_ind 0) (hpart_ind 1)
    | ⟨1, _⟩ => exact D.isKP_of_bipartite (hpart_ind 2) (hpart_ind 3)
  have h := D.hereditary_kp_hasHalfCovGe (by omega : 1 ≤ 2) T hcover hKP
  norm_num at h
  exact h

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

private lemma eq_of_add_mod_eq {n a b c : ℕ} (hb : b < n) (hc : c < n)
    (h : (a + b) % n = (a + c) % n) : b = c := by
  have h1 : (a % n + b) % n = (a % n + c) % n := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; exact h
  have ha : a % n < n := Nat.mod_lt a (by omega)
  have hb' := mod_add_eq ha hb
  have hc' := mod_add_eq ha hc
  split_ifs at hb' hc' <;> omega

private lemma eq_of_mod_eq_of_lt_add {n a b c : ℕ} (ha : a ≤ b) (hb : b < a + n)
    (hc1 : a ≤ c) (hc2 : c < a + n) (h : b % n = c % n) : b = c := by
  have hdiff : b - a = c - a := eq_of_add_mod_eq (n := n) (a := a) (b := b - a) (c := c - a)
    (by omega) (by omega) (by rw [Nat.add_sub_cancel' ha, Nat.add_sub_cancel' hc1]; exact h)
  omega

private lemma mod_add_dist_eq {n a b : ℕ} (hb : b < n) :
    (a + (b + n - a % n) % n) % n = b := by
  rw [← Nat.mod_add_mod]
  have ha : a % n < n := Nat.mod_lt a (by omega)
  have h1 := mod_dist_eq ha hb
  rw [h1]
  split_ifs with h
  · have : a % n + (b - a % n) = b := by omega
    rw [this, Nat.mod_eq_of_lt hb]
  · have : a % n + (b + n - a % n) = b + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

/-- **Universal Round-Digraph 2-Coverage Theorem (Neon #5 Thm 3.3):**
Every finite round digraph satisfies `HasCovGe D (1 / 2)` (via Complementary-Kernel Lift on the
acyclic residual `V \ B(Q)`). -/
theorem round_hasCovGe_half {n : ℕ} (D : Digraph (Fin n)) (hR : D.IsRound) :
    D.HasCovGe (1 / 2 : ℝ) := by
  intro f hf
  by_cases hn : n = 0
  · subst hn
    exact ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => v.elim0⟩,
      by simp [closedIn, inN]⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨dOut, dIn, hdOut, _, hOut, _⟩ := hR
    obtain ⟨Q, hQ⟩ := D.chvatal_lovasz_exists_qk
    obtain ⟨x, hxQ⟩ := D.nonempty_of_isQuasiKernel hQ
    let W : Finset (Fin n) := Finset.univ \ D.closedIn Q
    let rank : Fin n → ℕ := fun y => (y.val + n - x.val) % n
    have hdag : ∀ y ∈ W, ∀ z ∈ W, D.adj y z → rank y < rank z := by
      intro y hyW z hzW hyz
      have hy_not : y ∉ D.closedIn Q := (Finset.mem_sdiff.1 hyW).2
      have hz_not : z ∉ D.closedIn Q := (Finset.mem_sdiff.1 hzW).2
      have hyx_ne : y ≠ x := fun h => hy_not (D.subset_closedIn Q (h ▸ hxQ))
      have hzx_ne : z ≠ x := fun h => hz_not (D.subset_closedIn Q (h ▸ hxQ))
      have hyz_ne : y ≠ z := fun h => D.loopless y (h ▸ hyz)
      have hnyx : ¬ D.adj y x := fun h => hy_not ((D.mem_closedIn).2 (Or.inr ⟨x, hxQ, h⟩))
      have hry_eq : rank y = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val :=
        mod_dist_eq x.isLt y.isLt
      have hrz_eq : rank z = if x.val ≤ z.val then z.val - x.val else z.val + n - x.val :=
        mod_dist_eq x.isLt z.isLt
      have hdyz_eq : (z.val + n - y.val) % n =
          if y.val ≤ z.val then z.val - y.val else z.val + n - y.val :=
        mod_dist_eq y.isLt z.isLt
      have hdyx_eq : (x.val + n - y.val) % n =
          if y.val ≤ x.val then x.val - y.val else x.val + n - y.val :=
        mod_dist_eq y.isLt x.isLt
      have hyx_val : y.val ≠ x.val := fun h => hyx_ne (Fin.ext h)
      have hzx_val : z.val ≠ x.val := fun h => hzx_ne (Fin.ext h)
      have hyz_val : y.val ≠ z.val := fun h => hyz_ne (Fin.ext h)
      have hyz_out := (hOut y z).1 hyz
      by_contra hnotlt
      have hyx_out : 1 ≤ (x.val + n - y.val) % n ∧ (x.val + n - y.val) % n ≤ dOut y := by
        split_ifs at hry_eq hrz_eq hdyz_eq hdyx_eq <;> omega
      exact hnyx ((hOut y x).2 hyx_out)
    obtain ⟨K, hK⟩ := D.dag_has_kernel_on rank hdag
    obtain ⟨hQt_qk, hunion, _⟩ := D.complementary_kernel_lift_of_kernel hQ.1 hK
    have hsum_ge : ∑ v : Fin n, f v ≤ (∑ v ∈ D.closedIn Q, f v) +
        ∑ v ∈ D.closedIn (K ∪ (Q \ D.inN K)), f v := by
      have h1 : ∑ v : Fin n, f v = ∑ v ∈ D.closedIn Q ∪ D.closedIn (K ∪ (Q \ D.inN K)), f v := by
        rw [hunion]
      have h2 := Finset.sum_union_inter (s₁ := D.closedIn Q)
        (s₂ := D.closedIn (K ∪ (Q \ D.inN K))) (f := f)
      have h3 : 0 ≤ ∑ v ∈ D.closedIn Q ∩ D.closedIn (K ∪ (Q \ D.inN K)), f v :=
        Finset.sum_nonneg fun v _ => hf v
      linarith
    by_cases h1 : (1 / 2 : ℝ) * (∑ v : Fin n, f v) ≤ ∑ v ∈ D.closedIn Q, f v
    · exact ⟨Q, hQ, h1⟩
    · exact ⟨K ∪ (Q \ D.inN K), hQt_qk, by linarith⟩

/-- **Universal Round-Digraph Back-Jump `π`-Cycle Renormalization Closure (Neon #9 Thm 1.2):**
Every finite round digraph `D` on `Fin n` (arbitrary non-uniform degrees, digons and sinks
allowed) satisfies `HasHalfCovGe D (1 / 2)`. -/
theorem round_hasHalfCovGe_half {n : ℕ} (D : Digraph (Fin n)) (hR : D.IsRound) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    intro f _
    exact ⟨∅, ⟨D.isIndep_empty, Finset.eq_univ_iff_forall.mpr fun v => v.elim0⟩,
      by simp [halfWeight, inN]⟩
  · have hn_pos : 0 < n := by omega
    obtain ⟨dOut, dIn, hdOut, hdIn, hOut, hIn⟩ := hR
    by_cases hkern : ∃ v : Fin n, dIn v = n - 1
    · obtain ⟨v, hv⟩ := hkern
      have hK : D.IsKernel {v} := by
        refine ⟨D.isIndep_singleton v, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
        by_cases huv : u = v
        · exact D.subset_closedIn _ (Finset.mem_singleton.2 huv)
        · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          have hd := mod_dist_eq u.isLt v.isLt
          have h1 : 1 ≤ (v.val + n - u.val) % n ∧ (v.val + n - u.val) % n ≤ dIn v := by
            split_ifs at hd <;> omega
          exact (D.mem_closedIn).2 (Or.inr ⟨v, Finset.mem_singleton_self v, (hIn u v).2 h1⟩)
      exact D.hasHalfCovGe_half_of_isKernel hK
    · push Not at hkern
      let a : Fin n → ℕ := fun v => dIn v + 1
      have ha_pos : ∀ v : Fin n, 1 ≤ a v := fun v => by dsimp only [a]; omega
      have ha_lt : ∀ v : Fin n, a v < n := fun v => by
        have h1 := hdIn v
        have h2 := hkern v
        dsimp only [a]; omega
      let π : Fin n → Fin n := fun v => ⟨(v.val + n - a v) % n, Nat.mod_lt _ hn_pos⟩
      have hπ_ne : ∀ v : Fin n, π v ≠ v := by
        intro v heq
        have hval : (v.val + n - a v) % n = v.val := congrArg Fin.val heq
        have hd := mod_dist_eq (ha_lt v) v.isLt
        have h1 := ha_pos v
        have h2 := ha_lt v
        split_ifs at hd <;> omega
      -- Extract a minimal simple directed cycle of `π`
      let seq : ℕ → Fin n := fun t => π^[t] ⟨0, hn_pos⟩
      have hseq_succ : ∀ t : ℕ, seq (t + 1) = π (seq t) := fun t => by
        simp [seq, Function.iterate_succ_apply']
      have hex_per : ∃ L : ℕ, 1 ≤ L ∧ ∃ t₀ : ℕ, seq (t₀ + L) = seq t₀ := by
        have hcard : (Finset.univ : Finset (Fin n)).card <
            (Finset.univ : Finset (Fin (n + 1))).card := by simp
        obtain ⟨i, _, j, _, hij, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
            (fun k _ => Finset.mem_univ (seq k.val))
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨j.val - i.val, by omega, i.val, by rw [Nat.add_sub_cancel' hlt.le]; exact heq.symm⟩
        · exact ⟨i.val - j.val, by omega, j.val, by rw [Nat.add_sub_cancel' hgt.le]; exact heq⟩
      let L : ℕ := Nat.find hex_per
      have hL_spec := Nat.find_spec hex_per
      have hL_pos : 1 ≤ L := hL_spec.1
      let t₀ : ℕ := hL_spec.2.choose
      have ht₀ : seq (t₀ + L) = seq t₀ := hL_spec.2.choose_spec
      have hseq_per : ∀ t : ℕ, seq (t₀ + (t + L)) = seq (t₀ + t) := by
        intro t
        induction t with
        | zero => simpa using ht₀
        | succ m ih =>
          have h1 : t₀ + (m + 1 + L) = (t₀ + (m + L)) + 1 := by omega
          have h2 : t₀ + (m + 1) = (t₀ + m) + 1 := by omega
          rw [h1, h2, hseq_succ, hseq_succ, ih]
      let z : Fin L → Fin n := fun s => seq (t₀ + s.val)
      have hseq_mod : ∀ t : ℕ, seq (t₀ + t) = z ⟨t % L, Nat.mod_lt _ (by omega)⟩ := by
        intro t
        induction t using Nat.strong_induction_on with
        | _ m ih =>
          by_cases hm : m < L
          · simp [z, Nat.mod_eq_of_lt hm]
          · have hsub : m - L < m := by omega
            have h1 : m = (m - L) + L := by omega
            have h2 : m % L = (m - L) % L := by
              conv_lhs => rw [h1, Nat.add_mod_right]
            have h3 := ih (m - L) hsub
            nth_rw 1 [h1]
            rw [hseq_per, h3]
            congr 1
            exact Fin.ext h2.symm
      have hz_inj : Function.Injective z := by
        intro s₁ s₂ heq
        by_contra hne
        have hval : s₁.val ≠ s₂.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hval with hlt | hgt
        · have h1 : s₂.val - s₁.val < L := by omega
          have hmin := Nat.find_min hex_per h1
          apply hmin
          refine ⟨by omega, t₀ + s₁.val, ?_⟩
          have : t₀ + s₁.val + (s₂.val - s₁.val) = t₀ + s₂.val := by omega
          rw [this]
          exact heq.symm
        · have h1 : s₁.val - s₂.val < L := by omega
          have hmin := Nat.find_min hex_per h1
          apply hmin
          refine ⟨by omega, t₀ + s₂.val, ?_⟩
          have : t₀ + s₂.val + (s₁.val - s₂.val) = t₀ + s₁.val := by omega
          rw [this]
          exact heq
      have hL_ge2 : 2 ≤ L := by
        by_contra hlt
        have hL1 : L = 1 := by omega
        have h0 : (0 : ℕ) < L := by omega
        have hstep := hseq_succ (t₀ + 0)
        have h1 : t₀ + 0 + 1 = t₀ + L := by omega
        rw [h1, ht₀] at hstep
        exact hπ_ne (seq (t₀ + 0)) hstep.symm
      let zNat : ℕ → Fin n := fun s => z ⟨s % L, Nat.mod_lt _ (by omega)⟩
      have hzNat_step : ∀ s : ℕ, zNat (s + 1) = π (zNat s) := fun s => by
        dsimp only [zNat]
        rw [← hseq_mod (s + 1), ← hseq_mod s]
        have : t₀ + (s + 1) = (t₀ + s) + 1 := by omega
        rw [this, hseq_succ]
      -- Lift to universal cover `x : ℕ → ℕ`
      let x : ℕ → ℕ := Nat.rec 0 fun s acc => acc + a (zNat s)
      have hx_zero : x 0 = 0 := rfl
      have hx_succ : ∀ s : ℕ, x (s + 1) = x s + a (zNat s) := fun _ => rfl
      have hx_strictMono : StrictMono x := strictMono_nat_of_lt_succ fun s => by
        rw [hx_succ]; have := ha_pos (zNat s); omega
      have hx_period : ∀ s : ℕ, x (s + L) = x s + x L := by
        intro s
        induction s with
        | zero => simp [hx_zero]
        | succ m ih =>
          have h1 : m + 1 + L = (m + L) + 1 := by omega
          rw [h1, hx_succ, hx_succ, ih]
          have hmod : zNat (m + L) = zNat m := by
            dsimp only [zNat]
            congr 1
            exact Fin.ext (Nat.add_mod_right m L)
          rw [hmod]
          omega
      have hπ_add_mod : ∀ v : Fin n, ((π v).val + a v) % n = v.val % n := fun v => by
        have h1 : (π v).val = if a v ≤ v.val then v.val - a v else v.val + n - a v :=
          mod_dist_eq (ha_lt v) v.isLt
        have h2 := ha_lt v
        have h3 := v.isLt
        split_ifs at h1
        · have : (π v).val + a v = v.val := by omega
          rw [this]
        · have : (π v).val + a v = v.val + n := by omega
          rw [this, Nat.add_mod_right]
      have hx_cong : ∀ s : ℕ, ((zNat s).val + x s) % n = (zNat 0).val % n := by
        intro s
        induction s with
        | zero => simp [hx_zero]
        | succ m ih =>
          rw [hzNat_step, hx_succ]
          have h1 : ((π (zNat m)).val + (x m + a (zNat m))) % n =
              (((π (zNat m)).val + a (zNat m)) % n + x m) % n := by
            rw [show (π (zNat m)).val + (x m + a (zNat m)) =
              ((π (zNat m)).val + a (zNat m)) + x m by omega, Nat.mod_add_mod]
          rw [h1, hπ_add_mod, Nat.mod_add_mod, ih]
      have hxL_mod : x L % n = 0 := by
        have h1 := hx_cong L
        have h2 : zNat L = zNat 0 := by
          dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_self L)
        rw [h2] at h1
        have h3 : ((zNat 0).val + x L % n) % n = ((zNat 0).val + 0) % n := by
          rw [Nat.add_mod_mod, h1, add_zero]
        exact eq_of_add_mod_eq (Nat.mod_lt (x L) hn_pos) hn_pos h3
      let w : ℕ := x L / n
      have hxL_eq : x L = w * n := by
        dsimp only [w]
        have := Nat.div_add_mod (x L) n
        rw [hxL_mod, add_zero, mul_comm] at this
        exact this.symm
      have hxL_pos : 0 < x L := by
        have h0 : x 0 < x L := hx_strictMono (show 0 < L by omega)
        omega
      have hw_pos : 1 ≤ w := Nat.pos_of_ne_zero fun hw0 => by
        rw [hw0, zero_mul] at hxL_eq
        omega
      -- Counter-clockwise coordinate `ccw v = (z₀ - v) mod n`
      let ccw : Fin n → ℕ := fun v => ((zNat 0).val + n - v.val) % n
      have hccw_lt : ∀ v : Fin n, ccw v < n := fun v => Nat.mod_lt _ hn_pos
      have hccw_inj : Function.Injective ccw := by
        intro u v heq
        have hu := mod_dist_eq u.isLt (zNat 0).isLt
        have hv := mod_dist_eq v.isLt (zNat 0).isLt
        apply Fin.ext
        dsimp only [ccw] at heq
        split_ifs at hu hv <;> omega
      have hccw_zNat : ∀ s : ℕ, ccw (zNat s) = x s % n := by
        intro s
        have h1 := hx_cong s
        have h2 : ((zNat s).val + x s % n) % n = (zNat 0).val := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.mod_eq_of_lt (zNat 0).isLt]
        have h3 := mod_add_eq (zNat s).isLt (Nat.mod_lt (x s) hn_pos)
        have h4 := mod_dist_eq (zNat s).isLt (zNat 0).isLt
        have h5 := Nat.mod_lt (x s) hn_pos
        dsimp only [ccw]
        split_ifs at h3 h4 <;> omega
      have hdist_ccw : ∀ (u v : Fin n),
          ((u.val + n - v.val) % n + ccw u) % n = ccw v := by
        intro u v
        have h1 := mod_dist_eq v.isLt u.isLt
        have h2 := mod_dist_eq u.isLt (zNat 0).isLt
        have h3 := mod_dist_eq v.isLt (zNat 0).isLt
        have h4 := mod_add_eq (Nat.mod_lt (u.val + n - v.val) hn_pos) (hccw_lt u)
        dsimp only [ccw] at h4 ⊢
        split_ifs at h1 h2 h3 h4 <;> omega
      have hclosedIn_iff : ∀ (v : Fin n) (s : ℕ),
          v ∈ D.closedIn {zNat s} ↔ ∃ y : ℕ, x s ≤ y ∧ y < x (s + 1) ∧ y % n = ccw v := by
        intro v s
        set u := zNat s with hu_def
        constructor
        · intro hv
          have hr_lt : (u.val + n - v.val) % n < a u := by
            rcases (D.mem_closedIn).1 hv with hvu | ⟨u', hu', hadj⟩
            · rw [Finset.mem_singleton] at hvu
              subst hvu
              have h0 : (u.val + n - u.val) % n = 0 := by
                rw [Nat.add_sub_cancel_left, Nat.mod_self]
              have := ha_pos u; omega
            · rw [Finset.mem_singleton] at hu'
              rw [hu'] at hadj
              have := (hIn v u).1 hadj
              dsimp only [a]; omega
          refine ⟨x s + (u.val + n - v.val) % n, by omega, by rw [hx_succ, ← hu_def]; omega, ?_⟩
          rw [← Nat.mod_add_mod, ← hccw_zNat s, ← hu_def, add_comm]
          exact hdist_ccw u v
        · rintro ⟨y, hlo, hhi, hmod⟩
          rw [hx_succ, ← hu_def] at hhi
          let r : ℕ := y - x s
          have hr_lt : r < a u := by dsimp only [r]; omega
          have hr_mod : (ccw u + r) % n = ccw v := by
            rw [hu_def, hccw_zNat s, Nat.mod_add_mod]
            have : x s + r = y := by dsimp only [r]; omega
            rw [this, hmod]
          have hr_eq : (u.val + n - v.val) % n = r := by
            have h1 : (ccw u + (u.val + n - v.val) % n) % n = (ccw u + r) % n := by
              rw [add_comm, hdist_ccw u v, hr_mod]
            exact eq_of_add_mod_eq (Nat.mod_lt _ hn_pos) (hr_lt.trans (ha_lt u)) h1
          by_cases hr0 : r = 0
          · have hvu : v = u := by
              have h1 := mod_dist_eq v.isLt u.isLt
              apply Fin.ext
              split_ifs at h1 <;> omega
            exact D.subset_closedIn _ (Finset.mem_singleton.2 hvu)
          · exact (D.mem_closedIn).2 (Or.inr ⟨u, Finset.mem_singleton_self u,
              (hIn v u).2 ⟨by omega, by dsimp only [a] at hr_lt; omega⟩⟩)
      have hadj_iff : ∀ (v : Fin n) (s : ℕ),
          D.adj v (zNat s) ↔ ∃ y : ℕ, x s < y ∧ y < x (s + 1) ∧ y % n = ccw v := by
        intro v s
        set u := zNat s with hu_def
        constructor
        · intro hadj
          have h1 := (hIn v u).1 hadj
          refine ⟨x s + (u.val + n - v.val) % n, by omega,
            by rw [hx_succ, ← hu_def]; dsimp only [a]; omega, ?_⟩
          rw [← Nat.mod_add_mod, ← hccw_zNat s, ← hu_def, add_comm]
          exact hdist_ccw u v
        · rintro ⟨y, hlo, hhi, hmod⟩
          have hcl : v ∈ D.closedIn {u} := (hclosedIn_iff v s).2 ⟨y, hlo.le, hhi, hmod⟩
          rcases (D.mem_closedIn).1 hcl with hvu | ⟨u', hu', hadj⟩
          · rw [Finset.mem_singleton] at hvu
            subst hvu
            have h1 : x s % n = y % n := (hccw_zNat s).symm.trans hmod.symm
            rw [hx_succ, ← hu_def] at hhi
            have hyn : y < x s + n := by have := ha_lt u; omega
            have := eq_of_mod_eq_of_lt_add le_rfl (by omega) hlo.le hyn h1
            omega
          · rw [Finset.mem_singleton] at hu'
            exact hu' ▸ hadj
      -- Helper: every `y < x L` lies in a unique interval `[x s, x (s + 1))`
      have hex_bucket : ∀ y : ℕ, ∃ s : ℕ, x s ≤ y ∧ y < x (s + 1) := by
        intro y
        have hex_gt : ∃ t : ℕ, y < x t := ⟨y + 1, by
          have : ∀ m : ℕ, m ≤ x m := by
            intro m; induction m with
            | zero => simp [hx_zero]
            | succ k ih => rw [hx_succ]; have := ha_pos (zNat k); omega
          have := this (y + 1); omega⟩
        let t := @Nat.find (fun m => y < x m) (Classical.decPred _) hex_gt
        have ht_gt : y < x t := @Nat.find_spec (fun m => y < x m) (Classical.decPred _) hex_gt
        have ht_pos : 1 ≤ t := by
          by_contra h0; have : t = 0 := by omega
          rw [this, hx_zero] at ht_gt; omega
        have ht_le : x (t - 1) ≤ y := by
          have := @Nat.find_min (fun m => y < x m) (Classical.decPred _) hex_gt (t - 1)
            (by omega)
          omega
        exact ⟨t - 1, ht_le, by rwa [Nat.sub_add_cancel ht_pos]⟩
      -- Split on winding number `w = 1` vs `w ≥ 2`
      by_cases hw1 : w = 1
      · -- Winding number `1`: the cycle itself is a kernel!
        have hxL_n : x L = n := by rw [hxL_eq, hw1, one_mul]
        let K : Finset (Fin n) := Finset.univ.image z
        have hK_ind : D.IsIndep K := by
          intro u hu v hv huv
          rcases Finset.mem_image.1 hu with ⟨s₁, _, rfl⟩
          rcases Finset.mem_image.1 hv with ⟨s₂, _, rfl⟩
          have hs₂_eq : z s₂ = zNat s₂.val := by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s₂.isLt).symm
          rw [hs₂_eq] at huv
          obtain ⟨y, hlo, hhi, hmod⟩ := (hadj_iff (z s₁) s₂.val).1 huv
          have hs₁_eq : z s₁ = zNat s₁.val := by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s₁.isLt).symm
          rw [hs₁_eq, hccw_zNat] at hmod
          have hy_lt : y < n := hhi.trans_le ((hx_strictMono.monotone (by omega : s₂.val + 1 ≤ L)).trans_eq hxL_n)
          have hxs₁_lt : x s₁.val < n := (hx_strictMono s₁.isLt).trans_eq hxL_n
          rw [Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hxs₁_lt] at hmod
          have h1 : s₂.val < s₁.val := hx_strictMono.lt_iff_lt.1 (hmod ▸ hlo)
          have h2 : s₁.val < s₂.val + 1 := hx_strictMono.lt_iff_lt.1 (hmod ▸ hhi)
          omega
        have hK_abs : D.closedIn K = Finset.univ := by
          apply Finset.eq_univ_iff_forall.mpr
          intro v
          obtain ⟨s, hlo, hhi⟩ := hex_bucket (ccw v)
          have hs_lt : s < L := by
            by_contra hge
            have : n ≤ x s := hxL_n ▸ hx_strictMono.monotone (by omega)
            have := hccw_lt v; omega
          have hvcl : v ∈ D.closedIn {zNat s} :=
            (hclosedIn_iff v s).2 ⟨ccw v, hlo, hhi, Nat.mod_eq_of_lt (hccw_lt v)⟩
          have hz_mem : zNat s ∈ K := Finset.mem_image.2 ⟨⟨s, hs_lt⟩, Finset.mem_univ _, by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hs_lt).symm⟩
          exact D.closedIn_mono (Finset.singleton_subset_iff.2 hz_mem) hvcl
        exact D.hasHalfCovGe_half_of_isKernel ⟨hK_ind, hK_abs⟩
      · -- Winding number `w ≥ 2`: back-jump `π`-cycle family `{K_s}`
        have hw2 : 2 ≤ w := by omega
        have hex_j : ∀ s : ℕ, ∃ t : ℕ, x s + n ≤ x t := fun s =>
          ⟨s + L, by rw [hx_period, hxL_eq]; nlinarith⟩
        let j : ℕ → ℕ := fun s => @Nat.find (fun t => x s + n ≤ x t) (Classical.decPred _) (hex_j s)
        have hj_ge : ∀ s : ℕ, x s + n ≤ x (j s) := fun s =>
          @Nat.find_spec (fun t => x s + n ≤ x t) (Classical.decPred _) (hex_j s)
        have hj_le : ∀ s t : ℕ, x s + n ≤ x t → j s ≤ t := fun s t ht =>
          @Nat.find_min' (fun t => x s + n ≤ x t) (Classical.decPred _) (hex_j s) t ht
        have hj_ge2 : ∀ s : ℕ, s + 2 ≤ j s := fun s => by
          by_contra hlt
          have hle : j s ≤ s + 1 := by omega
          have h1 : x (j s) ≤ x (s + 1) := hx_strictMono.monotone hle
          have h2 : x (s + 1) = x s + a (zNat s) := hx_succ s
          have h3 := ha_lt (zNat s)
          have h4 := hj_ge s
          omega
        have hj_prev : ∀ s : ℕ, x (j s - 1) < x s + n := fun s => by
          have h1 := hj_ge2 s
          have hmin := @Nat.find_min (fun t => x s + n ≤ x t) (Classical.decPred _)
            (hex_j s) (j s - 1) (by dsimp only [j] at h1 ⊢; omega)
          omega
        let K : Fin L → Finset (Fin n) :=
          fun s => (Finset.Ico (s.val + 1) (j s.val)).image zNat
        -- Fact 1: Every `K s` is independent by clockwise contiguity
        have hK_ind : ∀ s : Fin L, D.IsIndep (K s) := by
          intro s u hu v hv huv
          rcases Finset.mem_image.1 hu with ⟨t₁, ht₁, rfl⟩
          rcases Finset.mem_image.1 hv with ⟨t₂, ht₂, rfl⟩
          rcases Finset.mem_Ico.1 ht₁ with ⟨ht₁_lo, ht₁_hi⟩
          rcases Finset.mem_Ico.1 ht₂ with ⟨ht₂_lo, ht₂_hi⟩
          have hxt₁_lt : x t₁ < x s.val + n :=
            (hx_strictMono.monotone (by omega : t₁ ≤ j s.val - 1)).trans_lt (hj_prev s.val)
          have hxt₂_lt : x t₂ < x s.val + n :=
            (hx_strictMono.monotone (by omega : t₂ ≤ j s.val - 1)).trans_lt (hj_prev s.val)
          have hxs1_le_t₁ : x (s.val + 1) ≤ x t₁ := hx_strictMono.monotone ht₁_lo
          have hxs1_le_t₂ : x (s.val + 1) ≤ x t₂ := hx_strictMono.monotone ht₂_lo
          have hxs_lt_t₁ : x s.val < x t₁ :=
            (hx_strictMono (by omega : s.val < s.val + 1)).trans_le hxs1_le_t₁
          have hxs_lt_t₂ : x s.val < x t₂ :=
            (hx_strictMono (by omega : s.val < s.val + 1)).trans_le hxs1_le_t₂
          rcases lt_trichotomy t₁ t₂ with h12 | rfl | h21
          · -- `t₁ < t₂`: clockwise from `zNat t₁`, we reach `zNat s` strictly before `zNat t₂`
            have hxt₁_lt_t₂ : x t₁ < x t₂ := hx_strictMono h12
            -- Compute clockwise distances directly from `x t₁, x t₂, x s`
            have hcw_eq : ∀ (p q : ℕ), x p < x q → x q < x p + n →
                ((zNat p).val + n - (zNat q).val) % n = x q - x p := by
              intro p q hpq hdiff
              have h1 := hdist_ccw (zNat p) (zNat q)
              rw [hccw_zNat p, hccw_zNat q] at h1
              have h2 : (x p % n + ((zNat p).val + n - (zNat q).val) % n) % n =
                  (x p % n + (x q - x p)) % n := by
                rw [add_comm, h1, Nat.mod_add_mod, Nat.add_sub_cancel' hpq.le]
              exact eq_of_add_mod_eq (Nat.mod_lt _ hn_pos) (by omega) h2
            have hd_ts : ((zNat s.val).val + n - (zNat t₁).val) % n = x t₁ - x s.val :=
              hcw_eq s.val t₁ hxs_lt_t₁ hxt₁_lt
            have hd_t2t1 : ((zNat t₁).val + n - (zNat t₂).val) % n = x t₂ - x t₁ :=
              hcw_eq t₁ t₂ hxt₁_lt_t₂ (by omega)
            have hd_t1t2 : ((zNat t₂).val + n - (zNat t₁).val) % n = n - (x t₂ - x t₁) := by
              have hsum : ((zNat t₁).val + n - (zNat t₂).val) % n +
                  ((zNat t₂).val + n - (zNat t₁).val) % n = n := by
                have hne : (zNat t₁).val ≠ (zNat t₂).val := by
                  intro heq
                  have h0 : ((zNat t₁).val + n - (zNat t₂).val) % n = 0 := by
                    rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]
                  omega
                have hm1 := mod_dist_eq (zNat t₂).isLt (zNat t₁).isLt
                have hm2 := mod_dist_eq (zNat t₁).isLt (zNat t₂).isLt
                split_ifs at hm1 hm2 <;> omega
              omega
            have hout12 := (hOut (zNat t₁) (zNat t₂)).1 huv
            have hts_adj : D.adj (zNat t₁) (zNat s.val) :=
              (hOut (zNat t₁) (zNat s.val)).2 ⟨by omega, by omega⟩
            obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (zNat t₁) s.val).1 hts_adj
            rw [hccw_zNat t₁] at hymod
            have hyn : y < x s.val + n := by rw [hx_succ] at hyhi; have := ha_lt (zNat s.val); omega
            have hy_eq : x t₁ = y :=
              eq_of_mod_eq_of_lt_add hxs_lt_t₁.le hxt₁_lt hylo.le hyn hymod.symm
            omega
          · exact D.loopless _ huv
          · -- `t₂ < t₁`: `x (t₂ + 1) ≤ x t₁ < x t₂ + n`, contradicting `zNat t₁ → zNat t₂`
            obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (zNat t₁) t₂).1 huv
            rw [hccw_zNat t₁] at hymod
            have hxt21_le_t1 : x (t₂ + 1) ≤ x t₁ := hx_strictMono.monotone (show t₂ + 1 ≤ t₁ by omega)
            have hxt1_lt_t2n : x t₁ < x t₂ + n := by omega
            have hyn : y < x t₂ + n := by rw [hx_succ] at hyhi; have := ha_lt (zNat t₂); omega
            have hy_eq : x t₁ = y :=
              eq_of_mod_eq_of_lt_add (by omega) hxt1_lt_t2n hylo.le hyn hymod.symm
            omega
        -- Fact 2: Coverage of `[x (s + 1), x (j s))` by `B(K s)`
        have hK_cov_interval : ∀ (s : Fin L) (v : Fin n) (y : ℕ),
            x (s.val + 1) ≤ y → y < x (j s.val) → y % n = ccw v → v ∈ D.closedIn (K s) := by
          intro s v y hlo hhi hmod
          obtain ⟨t, htlo, hthi⟩ := hex_bucket y
          have ht_ge : s.val + 1 ≤ t := by
            by_contra hlt
            have : x (t + 1) ≤ x (s.val + 1) := hx_strictMono.monotone (show t + 1 ≤ s.val + 1 by omega)
            omega
          have ht_lt : t < j s.val := by
            by_contra hge
            have : x (j s.val) ≤ x t := hx_strictMono.monotone (show j s.val ≤ t by omega)
            omega
          have hvcl : v ∈ D.closedIn {zNat t} := (hclosedIn_iff v t).2 ⟨y, htlo, hthi, hmod⟩
          have hz_mem : zNat t ∈ K s := Finset.mem_image.2 ⟨t, Finset.mem_Ico.2 ⟨ht_ge, ht_lt⟩, rfl⟩
          exact D.closedIn_mono (Finset.singleton_subset_iff.2 hz_mem) hvcl
        -- Fact 3: If some `z s ∉ D.inN (K s)`, then `insert (z s) (K s)` is a kernel!
        by_cases hex_not_in : ∃ s : Fin L, z s ∉ D.inN (K s)
        · obtain ⟨s, hs_not_in⟩ := hex_not_in
          have hzs_eq : z s = zNat s.val := by
            dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm
          have hkern_ins : D.IsKernel (insert (z s) (K s)) := by
            refine ⟨?_, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            · intro u hu v hv hadj
              rcases Finset.mem_insert.1 hu with huz | huK
              · rcases Finset.mem_insert.1 hv with hvz | hvK
                · rw [huz, hvz] at hadj; exact D.loopless _ hadj
                · rw [huz] at hadj; exact hs_not_in ((D.mem_inN).2 ⟨v, hvK, hadj⟩)
              · rcases Finset.mem_insert.1 hv with hvz | hvK
                · rw [hvz, hzs_eq] at hadj
                  rcases Finset.mem_image.1 huK with ⟨t, ht, rfl⟩
                  rcases Finset.mem_Ico.1 ht with ⟨htlo, hthi⟩
                  obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (zNat t) s.val).1 hadj
                  rw [hccw_zNat t] at hymod
                  have hxt_lt : x t < x s.val + n :=
                    (hx_strictMono.monotone (show t ≤ j s.val - 1 by omega)).trans_lt (hj_prev s.val)
                  have hxs1_le : x (s.val + 1) ≤ x t := hx_strictMono.monotone htlo
                  have hxs_lt : x s.val < x t :=
                    (hx_strictMono (show s.val < s.val + 1 by omega)).trans_le hxs1_le
                  have hyn : y < x s.val + n := by
                    rw [hx_succ] at hyhi; have := ha_lt (zNat s.val); omega
                  have hy_eq : x t = y :=
                    eq_of_mod_eq_of_lt_add hxs_lt.le hxt_lt hylo.le hyn hymod.symm
                  omega
                · exact hK_ind s u huK v hvK hadj
            · -- Every `v` has a lift `y ∈ [x s, x s + n) ⊆ [x s, x (j s))`
              let y : ℕ := x s.val + ((ccw v + n - x s.val % n) % n)
              have hy_lo : x s.val ≤ y := by omega
              have hy_lt : y < x s.val + n := by
                have := Nat.mod_lt (ccw v + n - x s.val % n) hn_pos; omega
              have hy_mod : y % n = ccw v := mod_add_dist_eq (hccw_lt v)
              by_cases hy1 : y < x (s.val + 1)
              · have hvcl : v ∈ D.closedIn {zNat s.val} := (hclosedIn_iff v s.val).2 ⟨y, hy_lo, hy1, hy_mod⟩
                rw [← hzs_eq] at hvcl
                exact D.closedIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hvcl
              · have hvcl : v ∈ D.closedIn (K s) :=
                  hK_cov_interval s v y (by omega) (hy_lt.trans_le (hj_ge s.val)) hy_mod
                exact D.closedIn_mono (Finset.subset_insert _ _) hvcl
          exact D.hasHalfCovGe_half_of_isKernel hkern_ins
        · -- Fact 4: `∀ s : Fin L, z s ∈ D.inN (K s)` → uniform average over `{K_s}` gives `≥ 1 / 2`!
          push Not at hex_not_in
          have hj_strict : ∀ s : Fin L, x s.val + n + 1 ≤ x (j s.val) := by
            intro s
            have hzs_eq : z s = zNat s.val := by
              dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm
            rcases (D.mem_inN).1 (hex_not_in s) with ⟨u, huK, hadj⟩
            rcases Finset.mem_image.1 huK with ⟨t, ht, rfl⟩
            rcases Finset.mem_Ico.1 ht with ⟨htlo, hthi⟩
            obtain ⟨y, hylo, hyhi, hymod⟩ := (hadj_iff (z s) t).1 hadj
            rw [hzs_eq, hccw_zNat s.val] at hymod
            have hxs_lt_y : x s.val < y :=
              (hx_strictMono (show s.val < t by omega)).trans hylo
            have hy_ge_n : x s.val + n ≤ y := by
              by_contra hlt
              have hy_eq : x s.val = y :=
                eq_of_mod_eq_of_lt_add le_rfl (by omega) hxs_lt_y.le (by omega) hymod.symm
              omega
            have hle : x (t + 1) ≤ x (j s.val) := hx_strictMono.monotone (show t + 1 ≤ j s.val by omega)
            omega
          have hK_qk : ∀ s : Fin L, D.IsQuasiKernel (K s) := by
            intro s
            refine ⟨hK_ind s, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
            let y : ℕ := x s.val + ((ccw v + n - x s.val % n) % n)
            have hy_lo : x s.val ≤ y := by omega
            have hy_lt : y < x s.val + n := by
              have := Nat.mod_lt (ccw v + n - x s.val % n) hn_pos; omega
            have hy_mod : y % n = ccw v := mod_add_dist_eq (hccw_lt v)
            by_cases hy1 : y < x (s.val + 1)
            · have hvcl : v ∈ D.closedIn {zNat s.val} := (hclosedIn_iff v s.val).2 ⟨y, hy_lo, hy1, hy_mod⟩
              have hzs_eq : z s = zNat s.val := by
                dsimp only [zNat]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt s.isLt).symm
              rw [← hzs_eq] at hvcl
              have hzs_cl : z s ∈ D.closedIn (K s) := D.inN_subset_closedIn (K s) (hex_not_in s)
              exact D.closedIn_mono (Finset.singleton_subset_iff.2 hzs_cl) hvcl
            · exact D.subset_closedIn _
                (hK_cov_interval s v y (by omega) (hy_lt.trans_le (hj_ge s.val)) hy_mod)
          -- Universal-Cover Block-Cancellation Counting Lemma for every vertex `v : Fin n`
          have hblock_cancel : ∀ v : Fin n,
              2 * (Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card +
              (Finset.univ.filter fun s : Fin L => v ∈ K s).card ≤ L := by
            intro v
            -- Construct the `w` lifts `y k = ccw v + k * n` and their unique bucket indices `b k`
            have hbucket_lt : ∀ k : ℕ, k < w →
                ∃ s : ℕ, s < L ∧ x s ≤ ccw v + k * n ∧ ccw v + k * n < x (s + 1) := by
              intro k hk
              obtain ⟨s, hlo, hhi⟩ := hex_bucket (ccw v + k * n)
              have hs_lt : s < L := by
                by_contra hge
                have h1 : w * n ≤ x s := hxL_eq ▸ hx_strictMono.monotone (by omega)
                have h2 := hccw_lt v
                have h3 : (k + 1) * n ≤ w * n := Nat.mul_le_mul_right n (by omega)
                nlinarith
              exact ⟨s, hs_lt, hlo, hhi⟩
            choose b hb_lt hb_lo hb_hi using hbucket_lt
            -- Extended sequence `B : ℕ → ℕ` with `B k = b k` for `k < w`, `B w = b 0 + L`
            let B : ℕ → ℕ := fun k => if hk : k < w then b k hk else b 0 (by omega) + L
            have hB_lo : ∀ k : ℕ, k ≤ w → x (B k) ≤ ccw v + k * n := fun k hk => by
              dsimp only [B]
              split_ifs with hlt
              · exact hb_lo k hlt
              · have hkw : k = w := by omega
                subst hkw
                rw [hx_period, hxL_eq]
                have := hb_lo 0 (by omega); omega
            have hB_hi : ∀ k : ℕ, k ≤ w → ccw v + k * n < x (B k + 1) := fun k hk => by
              dsimp only [B]
              split_ifs with hlt
              · exact hb_hi k hlt
              · have hkw : k = w := by omega
                subst hkw
                have : b 0 (by omega) + L + 1 = (b 0 (by omega) + 1) + L := by omega
                rw [this, hx_period, hxL_eq]
                have := hb_hi 0 (by omega); omega
            have hB_strict : ∀ k : ℕ, k < w → B k < B (k + 1) := fun k hk => by
              have h1 : x (B k) ≤ ccw v + k * n := hB_lo k (by omega)
              have h2 : ccw v + (k + 1) * n < x (B (k + 1) + 1) := hB_hi (k + 1) (by omega)
              -- Check `B k < B (k + 1)` using `x (B k + 1) - x (B k) = a _ < n`
              have h3 : x (B k + 1) = x (B k) + a (zNat (B k)) := hx_succ (B k)
              have h4 : a (zNat (B k)) < n := ha_lt (zNat (B k))
              have h5 : x (B k + 1) < x (B (k + 1) + 1) := by
                have : ccw v + k * n + n = ccw v + (k + 1) * n := by ring
                omega
              have h6 : B k + 1 < B (k + 1) + 1 := by
                by_contra hge
                have := hx_strictMono.monotone (show B (k + 1) + 1 ≤ B k + 1 by omega)
                omega
              omega
            -- Define per-index cost `cost (s : ℕ) : ℕ` on `s ∈ [B 0, B w)` via `s % L`
            let sFin : ℕ → Fin L := fun s => ⟨s % L, Nat.mod_lt _ (by omega)⟩
            let cost : ℕ → ℕ := fun s =>
              (if v ∉ D.closedIn (K (sFin s)) then 2 else 0) +
              (if v ∈ K (sFin s) then 1 else 0)
            have hsum_cost : ∑ s ∈ Finset.Ico (B 0) (B w), cost s =
                2 * (Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card +
                (Finset.univ.filter fun s : Fin L => v ∈ K s).card := by
              have hBw : B w = B 0 + L := by
                dsimp only [B]
                have h0 : 0 < w := by omega
                simp [h0]
              have hbij : (Finset.Ico (B 0) (B w)).image sFin = Finset.univ := by
                ext q
                simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, iff_true, sFin]
                have hqlt := q.isLt
                have hB0_lt : B 0 < L := by
                  dsimp only [B]; simp [show 0 < w by omega, hb_lt 0 (by omega)]
                by_cases hq : B 0 ≤ q.val
                · refine ⟨q.val, ⟨hq, by omega⟩, Fin.ext (Nat.mod_eq_of_lt hqlt)⟩
                · refine ⟨q.val + L, ⟨by omega, by omega⟩,
                    Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hqlt])⟩
              have hinj : Set.InjOn sFin (Finset.Ico (B 0) (B w) : Set ℕ) := by
                intro a ha b hb heq
                rcases Finset.mem_Ico.1 ha with ⟨ha1, ha2⟩
                rcases Finset.mem_Ico.1 hb with ⟨hb1, hb2⟩
                have hmod : a % L = b % L := congrArg Fin.val heq
                have hB0_lt : B 0 < L := by
                  dsimp only [B]; simp [show 0 < w by omega, hb_lt 0 (by omega)]
                have ha_eq : a % L = if a < L then a else a - L := by
                  split_ifs with h
                  · exact Nat.mod_eq_of_lt h
                  · have h1 : a = (a - L) + L := by omega
                    conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hb_eq : b % L = if b < L then b else b - L := by
                  split_ifs with h
                  · exact Nat.mod_eq_of_lt h
                  · have h1 : b = (b - L) + L := by omega
                    conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                split_ifs at ha_eq hb_eq <;> omega
              have hsum_img : ∑ s ∈ Finset.Ico (B 0) (B w), cost s =
                  ∑ q : Fin L, ((if v ∉ D.closedIn (K q) then 2 else 0) +
                    (if v ∈ K q then 1 else 0)) := by
                rw [← hbij, Finset.sum_image hinj]
              rw [hsum_img, Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
              · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            -- Split `[B 0, B w)` into the `w` blocks `[B k, B (k + 1))`
            have hsum_blocks : ∀ m : ℕ, m ≤ w →
                ∑ s ∈ Finset.Ico (B 0) (B m), cost s =
                ∑ k ∈ Finset.range m, ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s := by
              intro m
              induction m with
              | zero => intro _; simp
              | succ r ih =>
                intro hr
                rw [Finset.sum_range_succ, ← ih (by omega)]
                have hle1 : B 0 ≤ B r := by
                  clear ih
                  induction r with
                  | zero => exact le_rfl
                  | succ r' ihr => exact ihr (by omega) |>.trans (hB_strict r' (by omega)).le
                have hle2 : B r ≤ B (r + 1) := (hB_strict r (by omega)).le
                have hdisj : Disjoint (Finset.Ico (B 0) (B r)) (Finset.Ico (B r) (B (r + 1))) := by
                  rw [Finset.disjoint_left]
                  intro s hs1 hs2
                  rcases Finset.mem_Ico.1 hs1 with ⟨_, h1⟩
                  rcases Finset.mem_Ico.1 hs2 with ⟨h2, _⟩
                  omega
                rw [← Finset.sum_union hdisj, Finset.Ico_union_Ico_eq_Ico hle1 hle2]
            -- Key properties of `sFin s` vs `s` for any `s ∈ [B k, B (k + 1))`
            have hshift_x : ∀ s : ℕ, s < 2 * L →
                x (sFin s).val + (if s < L then 0 else w * n) = x s := fun s hs => by
              dsimp only [sFin]
              split_ifs with hlt
              · rw [Nat.mod_eq_of_lt hlt, add_zero]
              · have h1 : s = (s - L) + L := by omega
                have h2 : s % L = s - L := by
                  conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h2, ← hxL_eq, ← hx_period, ← h1]
            have hshift_j : ∀ s : ℕ, s < 2 * L →
                x (j (sFin s).val) + (if s < L then 0 else w * n) = x (j s) := fun s hs => by
              dsimp only [sFin]
              split_ifs with hlt
              · rw [Nat.mod_eq_of_lt hlt, add_zero]
              · have h1 : s = (s - L) + L := by omega
                have h2 : s % L = s - L := by
                  conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [h2]
                have hj_per : j ((s - L) + L) = j (s - L) + L := by
                  have hge : x ((s - L) + L) + n ≤ x (j (s - L) + L) := by
                    rw [hx_period, hx_period]; have := hj_ge (s - L); omega
                  have hle1 : j ((s - L) + L) ≤ j (s - L) + L := hj_le _ _ hge
                  have hlt_prev : x (j (s - L) + L - 1) < x ((s - L) + L) + n := by
                    have h3 := hj_ge2 (s - L)
                    have h4 : j (s - L) + L - 1 = (j (s - L) - 1) + L := by omega
                    rw [h4, hx_period, hx_period]
                    have := hj_prev (s - L); omega
                  have hge2 : j (s - L) + L ≤ j ((s - L) + L) := by
                    by_contra hlt2
                    have hle3 : j ((s - L) + L) ≤ j (s - L) + L - 1 := by omega
                    have h4 := (hx_strictMono.monotone hle3).trans_lt hlt_prev
                    have h5 := hj_ge ((s - L) + L)
                    omega
                  omega
                conv_rhs => rw [h1, hj_per, hx_period, hxL_eq]
            have hK_eq_Ico : ∀ s : ℕ, s < 2 * L →
                K (sFin s) = (Finset.Ico (s + 1) (j s)).image zNat := fun s hs => by
              dsimp only [K, sFin]
              by_cases hlt : s < L
              · simp [Nat.mod_eq_of_lt hlt]
              · have h1 : s = (s - L) + L := by omega
                have h2 : s % L = s - L := by
                  conv_lhs => rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                have hj_per : j s = j (s - L) + L := by
                  have hge : x s + n ≤ x (j (s - L) + L) := by
                    nth_rw 1 [h1]
                    rw [hx_period, hx_period]; have := hj_ge (s - L); omega
                  have hle1 : j s ≤ j (s - L) + L := hj_le s _ hge
                  have hlt_prev : x (j (s - L) + L - 1) < x s + n := by
                    have h3 := hj_ge2 (s - L)
                    have h4 : j (s - L) + L - 1 = (j (s - L) - 1) + L := by omega
                    rw [h4]
                    nth_rw 2 [h1]
                    rw [hx_period, hx_period]
                    have := hj_prev (s - L); omega
                  have hge2 : j (s - L) + L ≤ j s := by
                    by_contra hlt2
                    have hle3 : j s ≤ j (s - L) + L - 1 := by omega
                    have h4 := (hx_strictMono.monotone hle3).trans_lt hlt_prev
                    have h5 := hj_ge s
                    omega
                  omega
                rw [h2, hj_per]
                ext u
                simp only [Finset.mem_image, Finset.mem_Ico]
                constructor
                · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
                  refine ⟨t + L, ⟨by omega, by omega⟩, ?_⟩
                  dsimp only [zNat]; congr 1; exact Fin.ext (Nat.add_mod_right t L)
                · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
                  refine ⟨t - L, ⟨by omega, by omega⟩, ?_⟩
                  dsimp only [zNat]; congr 1
                  exact Fin.ext (by
                    dsimp only
                    have ht_eq : t = (t - L) + L := by omega
                    conv_rhs => rw [ht_eq, Nat.add_mod_right])
            -- Check `s < 2 * L` for all `s ∈ [B 0, B w)`
            have hB_lt_2L : ∀ k : ℕ, k ≤ w → B k < 2 * L := fun k hk => by
              dsimp only [B]
              split_ifs with hlt
              · have := hb_lt k hlt; omega
              · have := hb_lt 0 (by omega); omega
            -- Gap condition in block `k`: for `B k < s < B (k + 1)`, `v ∈ D.closedIn (K (sFin s))`!
            have hno_gap_inner : ∀ (k : ℕ) (hk : k < w) (s : ℕ),
                B k < s → s < B (k + 1) → v ∈ D.closedIn (K (sFin s)) := by
              intro k hk s hlo hhi
              have hs2L : s < 2 * L := hhi.trans (hB_lt_2L (k + 1) (by omega))
              let y' : ℕ := ccw v + (k + 1) * n
              have hy'_mod : y' % n = ccw v := by
                dsimp only [y']; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have h1 : x (s + 1) ≤ y' :=
                (hx_strictMono.monotone (show s + 1 ≤ B (k + 1) by omega)).trans
                  (hB_lo (k + 1) (by omega))
              have h2 : y' < x s + n := by
                have h3 : ccw v + k * n < x (B k + 1) := hB_hi k (by omega)
                have h4 : x (B k + 1) ≤ x s := hx_strictMono.monotone (show B k + 1 ≤ s by omega)
                have : y' = ccw v + k * n + n := by dsimp only [y']; ring
                omega
              have h3 : y' < x (j s) := h2.trans_le (hj_ge s)
              -- Shift down by `w * n` if `L ≤ s`
              by_cases hsL : s < L
              · have hsf : (sFin s).val = s := Nat.mod_eq_of_lt hsL
                exact hK_cov_interval (sFin s) v y' (by rwa [hsf]) (by rwa [hsf]) hy'_mod
              · have hsh2 := hshift_j s hs2L
                have hsj : x (j (sFin s).val) + w * n = x (j s) := by
                  simp [hsL] at hsh2; exact hsh2
                have hs1x : x ((sFin s).val + 1) + w * n = x (s + 1) := by
                  have h1' : s = (s - L) + L := by omega
                  have h2' : (sFin s).val = s - L := by
                    dsimp only [sFin]
                    conv_lhs => rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h2', ← hxL_eq, ← hx_period (s - L + 1)]
                  exact congrArg x (show s - L + 1 + L = s + 1 by omega)
                have hwn_le : w * n ≤ y' := by omega
                refine hK_cov_interval (sFin s) v (y' - w * n) (by omega) (by omega) ?_
                have h4 : y' = (y' - w * n) + w * n := by omega
                have h5 : y' % n = (y' - w * n) % n := by
                  conv_lhs => rw [h4, Nat.add_mul_mod_self_right]
                rw [← h5, hy'_mod]
            -- Gap condition at block start `s = B k`: if `v ∉ D.closedIn (K (sFin (B k)))`, then
            -- `B k + 2 ≤ B (k + 1)` AND `ccw v + k * n > x (B k)` (so `v ≠ zNat (B k)`!)
            have hgap_start : ∀ (k : ℕ) (hk : k < w),
                v ∉ D.closedIn (K (sFin (B k))) →
                B k + 2 ≤ B (k + 1) ∧ x (B k) < ccw v + k * n := by
              intro k hk hgap
              have hs_ltL : B k < L := by
                dsimp only [B]; simp [hk, hb_lt k hk]
              have hsf : (sFin (B k)).val = B k := Nat.mod_eq_of_lt hs_ltL
              let y' : ℕ := ccw v + (k + 1) * n
              have hy'_mod : y' % n = ccw v := by
                dsimp only [y']; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have hy'_ge_s1 : x (B k + 1) ≤ y' := by
                have h1 := hB_lo k (by omega)
                have h2 := hx_succ (B k)
                have h3 := ha_lt (zNat (B k))
                have : y' = ccw v + k * n + n := by dsimp only [y']; ring
                omega
              have hy'_ge_j : x (j (B k)) ≤ y' :=
                le_of_not_gt fun hlt =>
                  hgap (hK_cov_interval (sFin (B k)) v y' (by rwa [hsf]) (by rwa [hsf]) hy'_mod)
              have hj_le_next : j (B k) ≤ B (k + 1) := by
                by_contra hgt
                have h1 : B (k + 1) + 1 ≤ j (B k) := by omega
                have h2 := (hB_hi (k + 1) (by omega)).trans_le (hx_strictMono.monotone h1)
                omega
              have h2_le : B k + 2 ≤ B (k + 1) := (hj_ge2 (B k)).trans hj_le_next
              have hstrict_y : x (B k) < ccw v + k * n := by
                have h1 : x (B k) + n + 1 ≤ x (j (B k)) := by
                  have := hj_strict (sFin (B k)); rwa [hsf] at this
                have : y' = ccw v + k * n + n := by dsimp only [y']; ring
                omega
              exact ⟨h2_le, hstrict_y⟩
            -- Membership condition in block `k`: `v ∈ K (sFin s)` for `s ∈ [B k, B (k + 1))`
            -- forces `ccw v + (k + 1) * n = x (B (k + 1))`!
            have hmem_forces_end : ∀ (k : ℕ) (hk : k < w) (s : ℕ),
                B k ≤ s → s < B (k + 1) → v ∈ K (sFin s) →
                x (B (k + 1)) = ccw v + (k + 1) * n := by
              intro k hk s hlo hhi hmem
              have hs2L : s < 2 * L := hhi.trans (hB_lt_2L (k + 1) (by omega))
              rw [hK_eq_Ico s hs2L] at hmem
              rcases Finset.mem_image.1 hmem with ⟨t, ht, hzt⟩
              rcases Finset.mem_Ico.1 ht with ⟨htlo, hthi⟩
              have hxt_lt : x t < x s + n :=
                (hx_strictMono.monotone (show t ≤ j s - 1 by omega)).trans_lt (hj_prev s)
              have hxt_mod : x t % n = ccw v := by rw [← hccw_zNat t, hzt]
              have hxt_gt_yk : ccw v + k * n < x t := by
                have h1 := hB_hi k (by omega)
                have h2 : x (B k + 1) ≤ x t := hx_strictMono.monotone (show B k + 1 ≤ t by omega)
                omega
              have hxt_lt_yk2 : x t < ccw v + (k + 2) * n := by
                have h1 : x s < x (B (k + 1)) := hx_strictMono hhi
                have h2 := hB_lo (k + 1) (by omega)
                have : ccw v + (k + 2) * n = ccw v + (k + 1) * n + n := by ring
                omega
              -- Since `ccw v + k * n < x t < ccw v + (k + 2) * n` and `x t % n = ccw v`,
              -- we must have `x t = ccw v + (k + 1) * n`!
              have hxt_eq : x t = ccw v + (k + 1) * n := by
                have hdiv : x t = n * (x t / n) + ccw v := by
                  have := Nat.div_add_mod (x t) n
                  rw [hxt_mod] at this; exact this.symm
                have hq : x t / n = k + 1 := by
                  have h1 : k * n < n * (x t / n) := by omega
                  have h2 : n * (x t / n) < (k + 2) * n := by omega
                  have h1' : k < x t / n := by nlinarith
                  have h2' : x t / n < k + 2 := by nlinarith
                  omega
                rw [hdiv, hq]; ring
              have ht_eq : t = B (k + 1) := by
                have h1 := hB_lo (k + 1) (by omega)
                have h2 := hB_hi (k + 1) (by omega)
                have hge : B (k + 1) ≤ t := by
                  by_contra hlt
                  have : x (t + 1) ≤ x (B (k + 1)) :=
                    hx_strictMono.monotone (show t + 1 ≤ B (k + 1) by omega)
                  have : x t < x (t + 1) := hx_strictMono (show t < t + 1 by omega)
                  omega
                have hle : t ≤ B (k + 1) := by
                  by_contra hgt
                  have : x (B (k + 1) + 1) ≤ x t :=
                    hx_strictMono.monotone (show B (k + 1) + 1 ≤ t by omega)
                  omega
                omega
              rw [← ht_eq, hxt_eq]
            -- Uniqueness of `k*` with `x (B k*) = ccw v + k* * n` (by injectivity of `z`!)
            have huniq_k : ∀ k₁ k₂ : ℕ, k₁ < w → k₂ < w →
                x (B k₁) = ccw v + k₁ * n → x (B k₂) = ccw v + k₂ * n → k₁ = k₂ := by
              intro k₁ k₂ hk₁ hk₂ heq₁ heq₂
              have h1 : ccw (z ⟨B k₁, by dsimp only [B]; simp [hk₁, hb_lt k₁ hk₁]⟩) = ccw v := by
                have hzn : z ⟨B k₁, by dsimp only [B]; simp [hk₁, hb_lt k₁ hk₁]⟩ = zNat (B k₁) := by
                  dsimp only [zNat]; congr 1
                  exact Fin.ext (Nat.mod_eq_of_lt (by dsimp only [B]; simp [hk₁, hb_lt k₁ hk₁])).symm
                rw [hzn, hccw_zNat, heq₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have h2 : ccw (z ⟨B k₂, by dsimp only [B]; simp [hk₂, hb_lt k₂ hk₂]⟩) = ccw v := by
                have hzn : z ⟨B k₂, by dsimp only [B]; simp [hk₂, hb_lt k₂ hk₂]⟩ = zNat (B k₂) := by
                  dsimp only [zNat]; congr 1
                  exact Fin.ext (Nat.mod_eq_of_lt (by dsimp only [B]; simp [hk₂, hb_lt k₂ hk₂])).symm
                rw [hzn, hccw_zNat, heq₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hccw_lt v)]
              have hzeq := hz_inj (hccw_inj (h1.trans h2.symm))
              have hBeq : B k₁ = B k₂ := congrArg Fin.val hzeq
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hmono : B k₁ < B k₂ := by
                  clear heq₁ heq₂ h1 h2 hzeq hBeq hne
                  induction k₂ with
                  | zero => omega
                  | succ m ih =>
                    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h' | rfl
                    · exact (ih (by omega) h').trans (hB_strict m (by omega))
                    · exact hB_strict k₁ (by omega)
                omega
              · have hmono : B k₂ < B k₁ := by
                  clear heq₁ heq₂ h1 h2 hzeq hBeq hne
                  induction k₁ with
                  | zero => omega
                  | succ m ih =>
                    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hgt) with h' | rfl
                    · exact (ih (by omega) h').trans (hB_strict m (by omega))
                    · exact hB_strict k₂ (by omega)
                omega
            -- Per-block sum bound:
            --   Normal block: `≤ B (k + 1) - B k`
            --   Block `k*` (with `x (B k*) = ccw v + k* * n`): `= 0 ≤ (B (k* + 1) - B k*) - 1`
            --   Predecessor block `k* - 1 mod w`: `≤ (B (k + 1) - B k) + 1`
            have hblock_le_normal : ∀ (k : ℕ) (hk : k < w),
                x (B (k + 1)) ≠ ccw v + (k + 1) * n →
                ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s ≤ B (k + 1) - B k := by
              intro k hk hne
              have hlen : B k < B (k + 1) := hB_strict k hk
              rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.2 ⟨le_rfl, hlen⟩)]
              have hrest0 : ∑ s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), cost s = 0 := by
                refine Finset.sum_eq_zero fun s hs => ?_
                rcases Finset.mem_erase.1 hs with ⟨hsne, hsI⟩
                rcases Finset.mem_Ico.1 hsI with ⟨h1, h2⟩
                have hs_gt : B k < s := by omega
                have hnogap : v ∈ D.closedIn (K (sFin s)) := hno_gap_inner k hk s hs_gt h2
                have hnomem : v ∉ K (sFin s) := fun hm =>
                  hne (hmem_forces_end k hk s h1 h2 hm)
                simp only [cost, hnogap, hnomem, not_true_eq_false, ↓reduceIte, add_zero]
              rw [hrest0, add_zero]
              by_cases hgap : v ∉ D.closedIn (K (sFin (B k)))
              · have hnomem : v ∉ K (sFin (B k)) := fun hm => hgap (D.subset_closedIn _ hm)
                have ⟨h2le, _⟩ := hgap_start k hk hgap
                simp only [cost, hgap, hnomem, not_false_eq_true, ↓reduceIte, add_zero]
                omega
              · have hgap' : v ∈ D.closedIn (K (sFin (B k))) := not_not.1 hgap
                have hnomem : v ∉ K (sFin (B k)) := fun hm =>
                  hne (hmem_forces_end k hk (B k) le_rfl hlen hm)
                simp only [cost, hgap', hnomem, not_true_eq_false, ↓reduceIte, add_zero]
                exact Nat.zero_le _
            have hblock_le_pred : ∀ (k : ℕ) (hk : k < w),
                ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s ≤ (B (k + 1) - B k) + 1 := by
              intro k hk
              have hlen : B k < B (k + 1) := hB_strict k hk
              rw [← Finset.add_sum_erase _ _ (Finset.mem_Ico.2 ⟨le_rfl, hlen⟩)]
              have hstart_le : cost (B k) ≤ 2 := by
                by_cases hgap : v ∉ D.closedIn (K (sFin (B k)))
                · have hnomem : v ∉ K (sFin (B k)) := fun hm => hgap (D.subset_closedIn _ hm)
                  simp only [cost, hgap, hnomem, not_false_eq_true, ↓reduceIte, add_zero, le_rfl]
                · have hgap' : v ∈ D.closedIn (K (sFin (B k))) := not_not.1 hgap
                  simp only [cost, hgap', not_true_eq_false, ↓reduceIte, zero_add]
                  split_ifs <;> omega
              have hrest_le : ∑ s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), cost s ≤
                  B (k + 1) - B k - 1 := by
                have h1 : ∑ s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), cost s ≤
                    ∑ _s ∈ (Finset.Ico (B k) (B (k + 1))).erase (B k), 1 := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  rcases Finset.mem_erase.1 hs with ⟨hsne, hsI⟩
                  rcases Finset.mem_Ico.1 hsI with ⟨h1, h2⟩
                  have hs_gt : B k < s := by omega
                  have hnogap : v ∈ D.closedIn (K (sFin s)) := hno_gap_inner k hk s hs_gt h2
                  dsimp only [cost]; simp only [hnogap, not_true_eq_false, ↓reduceIte, zero_add]
                  split_ifs <;> omega
                have hcard : ((Finset.Ico (B k) (B (k + 1))).erase (B k)).card =
                    B (k + 1) - B k - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_Ico.2 ⟨le_rfl, hlen⟩), Nat.card_Ico]
                simpa [hcard] using h1
              omega
            have hblock_zero_star : ∀ (k : ℕ) (hk : k < w),
                x (B k) = ccw v + k * n →
                ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s = 0 := by
              intro k hk heq
              have hnext_ne : x (B (k + 1)) ≠ ccw v + (k + 1) * n := by
                intro heq2
                by_cases hk1 : k + 1 < w
                · have := huniq_k k (k + 1) hk hk1 heq heq2; omega
                · have hkw : k + 1 = w := by omega
                  rw [hkw] at heq2
                  have hB0 : x (B 0) = ccw v + 0 * n := by
                    have hBw : B w = B 0 + L := by
                      dsimp only [B]; simp [show 0 < w by omega]
                    rw [hBw, hx_period, hxL_eq] at heq2
                    omega
                  have := huniq_k k 0 hk (by omega) heq hB0
                  omega
              have hlen : B k < B (k + 1) := hB_strict k hk
              refine Finset.sum_eq_zero fun s hs => ?_
              rcases Finset.mem_Ico.1 hs with ⟨h1, h2⟩
              have hnomem : v ∉ K (sFin s) := fun hm =>
                hnext_ne (hmem_forces_end k hk s h1 h2 hm)
              have hnogap : v ∈ D.closedIn (K (sFin s)) := by
                by_cases hs_eq : s = B k
                · subst hs_eq
                  by_contra hgap
                  have ⟨_, hstrict⟩ := hgap_start k hk hgap
                  omega
                · exact hno_gap_inner k hk s (by omega) h2
              simp only [cost, hnogap, hnomem, not_true_eq_false, ↓reduceIte, add_zero]
            -- Sum block bounds over `k ∈ Finset.range w`
            have hsum_len : ∑ k ∈ Finset.range w, (B (k + 1) - B k) = L := by
              have htele : ∀ m : ℕ, m ≤ w →
                  ∑ k ∈ Finset.range m, (B (k + 1) - B k) = B m - B 0 := by
                intro m
                induction m with
                | zero => intro _; simp
                | succ r ih =>
                  intro hr
                  rw [Finset.sum_range_succ, ih (by omega)]
                  have hle1 : B 0 ≤ B r := by
                    clear ih
                    induction r with
                    | zero => exact le_rfl
                    | succ r' ihr => exact ihr (by omega) |>.trans (hB_strict r' (by omega)).le
                  have hle2 : B r ≤ B (r + 1) := (hB_strict r (by omega)).le
                  omega
              rw [htele w le_rfl]
              have hBw : B w = B 0 + L := by
                dsimp only [B]; simp [show 0 < w by omega]
              omega
            rw [← hsum_cost, hsum_blocks w le_rfl]
            rcases Classical.em (∃ k : ℕ, k < w ∧ x (B k) = ccw v + k * n) with
              ⟨kstar, hkstar, hstar_eq⟩ | hex_star
            · let kpred : ℕ := if kstar = 0 then w - 1 else kstar - 1
              have hkpred_lt : kpred < w := by dsimp only [kpred]; split_ifs <;> omega
              have hkpred_ne : kpred ≠ kstar := by dsimp only [kpred]; split_ifs <;> omega
              have hother_ne : ∀ k : ℕ, k < w → k ≠ kpred →
                  x (B (k + 1)) ≠ ccw v + (k + 1) * n := by
                intro k hk hkne heq
                by_cases hk1 : k + 1 < w
                · have h1 := huniq_k (k + 1) kstar hk1 hkstar heq hstar_eq
                  dsimp only [kpred] at hkne
                  split_ifs at hkne <;> omega
                · have hkw : k + 1 = w := by omega
                  rw [hkw] at heq
                  have hB0 : x (B 0) = ccw v + 0 * n := by
                    have hBw : B w = B 0 + L := by
                      dsimp only [B]; simp [show 0 < w by omega]
                    rw [hBw, hx_period, hxL_eq] at heq; omega
                  have h1 := huniq_k 0 kstar (by omega) hkstar hB0 hstar_eq
                  dsimp only [kpred] at hkne
                  split_ifs at hkne <;> omega
              -- Split off `kstar` and `kpred` from `Finset.range w`
              have hkstar_mem : kstar ∈ Finset.range w := Finset.mem_range.2 hkstar
              have hkpred_mem : kpred ∈ (Finset.range w).erase kstar :=
                Finset.mem_erase.2 ⟨hkpred_ne, Finset.mem_range.2 hkpred_lt⟩
              rw [← Finset.add_sum_erase _ _ hkstar_mem, ← Finset.add_sum_erase _ _ hkpred_mem]
              rw [hblock_zero_star kstar hkstar hstar_eq, zero_add]
              have hpred_b := hblock_le_pred kpred hkpred_lt
              have hrest_b : ∑ k ∈ ((Finset.range w).erase kstar).erase kpred,
                  ∑ s ∈ Finset.Ico (B k) (B (k + 1)), cost s ≤
                  ∑ k ∈ ((Finset.range w).erase kstar).erase kpred, (B (k + 1) - B k) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hne_p : k ≠ kpred := (Finset.mem_erase.1 hk).1
                have hk_lt : k < w := Finset.mem_range.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).2
                exact hblock_le_normal k hk_lt (hother_ne k hk_lt hne_p)
              have hlen_split : L = (B (kstar + 1) - B kstar) + (B (kpred + 1) - B kpred) +
                  ∑ k ∈ ((Finset.range w).erase kstar).erase kpred, (B (k + 1) - B k) := by
                rw [← hsum_len, ← Finset.add_sum_erase _ _ hkstar_mem,
                  ← Finset.add_sum_erase _ _ hkpred_mem]
                ring
              have hkstar_len : 1 ≤ B (kstar + 1) - B kstar := by
                have := hB_strict kstar hkstar; omega
              omega
            · push Not at hex_star
              have hall_ne : ∀ k : ℕ, k < w → x (B (k + 1)) ≠ ccw v + (k + 1) * n := by
                intro k hk heq
                by_cases hk1 : k + 1 < w
                · exact hex_star (k + 1) hk1 heq
                · have hkw : k + 1 = w := by omega
                  rw [hkw] at heq
                  have hB0 : x (B 0) = ccw v + 0 * n := by
                    have hBw : B w = B 0 + L := by
                      dsimp only [B]; simp [show 0 < w by omega]
                    rw [hBw, hx_period, hxL_eq] at heq; omega
                  exact hex_star 0 (by omega) hB0
              rw [← hsum_len]
              exact Finset.sum_le_sum fun k hk =>
                hblock_le_normal k (Finset.mem_range.1 hk) (hall_ne k (Finset.mem_range.1 hk))
          -- Average `D.halfWeight f (K s)` uniformly over `s : Fin L`
          intro f hf
          have hsum_avg : (L : ℝ) * (∑ v : Fin n, f v) ≤ 2 * ∑ s : Fin L, D.halfWeight f (K s) := by
            have hpt : ∀ (s : Fin L) (v : Fin n),
                2 * ((if v ∈ D.inN (K s) then f v else 0) +
                  (1 / 2 : ℝ) * (if v ∈ K s then f v else 0)) =
                2 * f v - ((if v ∉ D.closedIn (K s) then 2 else 0) +
                  (if v ∈ K s then 1 else 0)) * f v := by
              intro s v
              by_cases hvK : v ∈ K s
              · have hvin : v ∉ D.inN (K s) := Finset.disjoint_left.1 (D.disjoint_inN_of_isIndep (hK_ind s)) hvK
                have hvcl : v ∈ D.closedIn (K s) := D.subset_closedIn _ hvK
                simp [hvK, hvin, hvcl]; ring
              · by_cases hvin : v ∈ D.inN (K s)
                · have hvcl : v ∈ D.closedIn (K s) := D.inN_subset_closedIn _ hvin
                  simp [hvK, hvin, hvcl]
                · have hvcl : v ∉ D.closedIn (K s) := by
                    simp [closedIn, hvK, hvin]
                  simp [hvK, hvin, hvcl]
            have h2hw : ∀ s : Fin L, 2 * D.halfWeight f (K s) =
                ∑ v : Fin n, (2 * f v - ((if v ∉ D.closedIn (K s) then 2 else 0) +
                  (if v ∈ K s then 1 else 0)) * f v) := by
              intro s
              rw [halfWeight]
              have h1 : ∑ v ∈ D.inN (K s), f v = ∑ v : Fin n, if v ∈ D.inN (K s) then f v else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              have h2 : ∑ v ∈ K s, f v = ∑ v : Fin n, if v ∈ K s then f v else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              exact Finset.sum_congr rfl fun v _ => hpt s v
            have hrhs : 2 * ∑ s : Fin L, D.halfWeight f (K s) =
                ∑ v : Fin n, ∑ s : Fin L, (2 * f v - ((if v ∉ D.closedIn (K s) then 2 else 0) +
                  (if v ∈ K s then 1 else 0)) * f v) := by
              rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => h2hw s, Finset.sum_comm]
            rw [hrhs, Finset.mul_sum]
            refine Finset.sum_le_sum fun v _ => ?_
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_add_distrib]
            have hc1 : ∑ s : Fin L, (if v ∉ D.closedIn (K s) then (2 : ℝ) else 0) =
                2 * ((Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hc2 : ∑ s : Fin L, (if v ∈ K s then (1 : ℝ) else 0) =
                ((Finset.univ.filter fun s : Fin L => v ∈ K s).card : ℝ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [hc1, hc2]
            have hbc : 2 * ((Finset.univ.filter fun s : Fin L => v ∉ D.closedIn (K s)).card : ℝ) +
                ((Finset.univ.filter fun s : Fin L => v ∈ K s).card : ℝ) ≤ (L : ℝ) := by
              exact_mod_cast hblock_cancel v
            have hfv := hf v
            nlinarith
          have : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
          obtain ⟨s₀, _, hs₀max⟩ := (Finset.univ : Finset (Fin L)).exists_max_image
            (fun s => D.halfWeight f (K s)) Finset.univ_nonempty
          have hle_max : ∑ s : Fin L, D.halfWeight f (K s) ≤ (L : ℝ) * D.halfWeight f (K s₀) := by
            calc ∑ s : Fin L, D.halfWeight f (K s)
                ≤ ∑ _s : Fin L, D.halfWeight f (K s₀) :=
                  Finset.sum_le_sum fun s _ => hs₀max s (Finset.mem_univ s)
              _ = (L : ℝ) * D.halfWeight f (K s₀) := by simp
          have hL_real_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
          exact ⟨K s₀, hK_qk s₀, by nlinarith⟩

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

/-- **Sink-Core Reduction (Neon #5 Thm 2.3(1), Full-Ball Form):**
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

/-- **Sink-Core Reduction (Neon #5 Thm 2.3(1), Half-Credit Form):**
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

/-- **Out-Closed / Strong-Component Condensation Closure (Neon #5 Thm 2.3(2), Full-Ball Form):**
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

/-- **Out-Closed / Strong-Component Condensation Closure (Neon #5 Thm 2.3(2), Half-Credit Form):**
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

/-- **Lexicographic Substitution Closure of `HasHalfCovGe` (Neon #5 Thm 2.3(3)):**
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

/-- **Lexicographic Substitution Closure at `1 / 2` (Neon #5 Thm 2.3(3)):**
If `B` and all nonempty fibers `H i` satisfy `HasHalfCovGe (1 / 2)`, so does `B[H]`. -/
theorem lex_hasHalfCovGe_half {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Digraph ι)
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (H : ∀ i, Digraph (α i))
    (hB : B.HasHalfCovGe (1 / 2 : ℝ)) (hH : ∀ i : ι, (H i).HasHalfCovGe (1 / 2 : ℝ)) :
    (B.lex H).HasHalfCovGe (1 / 2 : ℝ) :=
  lex_hasHalfCovGe B H hB hH

end LexicographicClosure

/-! ### Rotational Regular Tournament & Blow-Up Renormalization Sandwich (Neon #5 Thm 2.2) -/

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

/-- Lower direction of Blow-Up Renormalization (Neon #5 Thm 2.2):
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

/-- Upper direction of Blow-Up Renormalization (Neon #5 Thm 2.2):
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

/-- **Blow-Up Renormalization Sandwich Theorem (Neon #5 Thm 2.2):**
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

/-- **Localized Trimming Theorem (Astra #114 §2):**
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

/-- **Coverage-to-Cardinality Bridge on Sink-Free Digraphs (Astra #114 §2 / Neon #5 Thm 5.1):**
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

/-- **Reverse Equivalence (Astra #114 §4):**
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

/-- **Localized Trimming Universal Equivalence (Astra #114 §§2, 4):**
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

/-- **Quadruple Universal Strong-Prime Equivalence (Neon #5 Thm 2.3(4)):**
The following four universal assertions over all finite loopless digraphs are equivalent:
1. **(ES):** `2 * q_2(D) ≤ |V(D)|` for every finite sink-free digraph `D`;
2. **(COV-SC):** `HasCovGe D (1 / 2)` for every finite **strongly connected** digraph `D`;
3. **(HS-ALL):** `HasHalfCovGe D (1 / 2)` for every finite digraph `D` (sinks allowed);
4. **(HS-SP):** `HasHalfCovGe D (1 / 2)` for every finite **strongly connected prime** digraph `D`. -/
theorem quadruple_universal_strong_prime_equivalence :
    let ES := ∀ (n : ℕ) (D : Digraph (Fin n)), D.SinkFree → 2 * D.q2 ≤ n
    let COV_SC := ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsStronglyConnected → D.HasCovGe (1 / 2 : ℝ)
    let HS_ALL := ∀ (n : ℕ) (D : Digraph (Fin n)), D.HasHalfCovGe (1 / 2 : ℝ)
    let HS_SP := ∀ (n : ℕ) (D : Digraph (Fin n)),
      D.IsStronglyConnected → D.IsPrime → D.HasHalfCovGe (1 / 2 : ℝ)
    (ES ↔ COV_SC) ∧ (COV_SC ↔ HS_ALL) ∧ (HS_ALL ↔ HS_SP) := by
  intro ES COV_SC HS_ALL HS_SP
  have hES_to_HS : ES → HS_ALL := by
    intro hES n D
    apply hasHalfCovGe_of_forall_blowup_cov D
    intro k hk
    let G := D.prodLex (rotTournament k)
    have hGSF : G.SinkFree := prodLex_sinkFree_of_right D (rotTournament_sinkFree hk)
    exact sinkFree_hasCovGe_half_of_forall_q2 hES G hGSF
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
  have hCOV_to_ES : COV_SC → ES := by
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
  exact ⟨⟨fun h => hHS_to_COV (hES_to_HS h), hCOV_to_ES⟩,
    ⟨fun h => hES_to_HS (hCOV_to_ES h), hHS_to_COV⟩,
    ⟨hHS_to_SP, hSP_to_HS⟩⟩

end QuadrupleEquivalence

end Renormalization

end Digraph

end DATG.Core.Coverage

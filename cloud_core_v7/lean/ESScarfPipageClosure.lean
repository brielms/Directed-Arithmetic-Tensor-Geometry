/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# DATG.Targets.ES.ScarfPipageClosure — Scarf × Pipage / Beck–Fiala Closures for `ES-QK`

Standalone, pure-Mathlib Lean 4.35.0 formalization of Compound Strike `S1`
(`Scarf × Pipage / Beck–Fiala Closures for Erdős–Székely Small Quasi-Kernels`,
completely unbounded `Δ⁻` and `Δ⁺`, arbitrary digons allowed):

1. **Section 1 — Digraphs, Kernels, 2-Quasi-Kernels, Coverage, `halfWeight`,
   Chvátal–Lovász, Kernel-Perfect Target Lemma, `HasQKLoadLe`, & Coverage-to-`q₂` Bridge.**
2. **Section 2 — Theorem 1.1: Universal Half-Integral Scarf Edge-Kernel Reduction,
   Minimal Private-Predecessor Trimming, Hall/FPM No-Trimming, Full Richardson 1953,
   Iterated Scarf `1/2`-Core `H_∞`, Directed Odd-Cycle In-Forest, & Obstruction O1.**
3. **Section 3 — Theorem 1.2: 3-Line Nemhauser–Trotter Maximal-Deficiency Decomposition,
   Kernel-Perfect Separator Closure, & `K₃`-Free Small-Separator (`|S*| ≤ 4`) Closure.**
4. **Section 4 — Theorems 2.1–2.3: Fractional KP Cover `χ_f^{KP} ≤ 2`, Self-Contained
   Sign-Guided Beck–Fiala & Deterministic/Randomized Partition Pipage, Scarf Core × Beck–Fiala
   Odd-Cycle & Asymmetric-Cycle 2-KP Closures, and Scarf Core × Pipage Kraft Closure.**
5. **Section 5 — Theorems 3.1–3.2: Unconditional Scarf Fractional 2-Quasi-Kernel, Exact `STAB` /
   Perfect Zero-Gap Decomposition, 15-Line Zero-PGT Chordal Integrality, General Clique-Block
   Pipage Rounding + Negative-Cylinder / AM-GM `(1 - (1 - 1/r_u)^{r_u})` / `1 - 1/e` Floor,
   and Sharp Minimal Obstructions (O2 `C₅` gap `5/4`, O4 7-vertex chordal sunflower `23/2 < 14`).**
-/

namespace DATG.Targets.ES.ScarfPipageClosure

open Finset
open scoped BigOperators

/-! ## Section 1: Digraphs, Kernels, 2-Quasi-Kernels, Coverage, & Core Bridges -/

/-- A loopless directed graph on vertex type `V` (digons `u → v` and `v → u` are allowed). -/
structure Digraph (V : Type*) where
  /-- Directed adjacency relation (`adj u v` means `u → v`). -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

section BasicDefs

variable {V : Type*} (D : Digraph V)

/-- Underlying undirected adjacency `u → v ∨ v → u`. -/
def undirAdj (u v : V) : Prop := D.adj u v ∨ D.adj v u

/-- Asymmetric (non-digon) subdigraph `u → v ∧ ¬(v → u)`. -/
def asym : Digraph V where
  adj u v := D.adj u v ∧ ¬ D.adj v u
  loopless v h := D.loopless v h.1

/-- An undirected clique of `D`: any two distinct vertices have an arc in at least one direction. -/
def IsUndirClique (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → D.adj u v ∨ D.adj v u

/-- Independent set in `D` (no arcs between members in either direction). -/
def IsIndep (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ D.adj u v

/-- A digraph is sink-free if every vertex has at least one outgoing arc. -/
def IsSinkFree : Prop :=
  ∀ v : V, ∃ u : V, D.adj v u

/-- A digraph is `K₃`-free if its underlying undirected graph has no triangle. -/
def IsK3Free : Prop :=
  ∀ a b c : V, a ≠ b → b ≠ c → a ≠ c → D.undirAdj a b → D.undirAdj b c → ¬ D.undirAdj a c

/-- A directed cycle as a duplicate-free list of length `≥ 2` with cyclic arcs. -/
def IsDirectedCycle (C : List V) : Prop :=
  C.Nodup ∧ 2 ≤ C.length ∧
    ∀ i : Fin C.length,
      D.adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

/-- `S` contains a directed odd cycle (length `≥ 3`, odd). -/
def HasOddDirectedCycleOn (S : Finset V) : Prop :=
  ∃ C : List V, (∀ v ∈ C, v ∈ S) ∧ D.IsDirectedCycle C ∧ C.length % 2 = 1

/-- `S` contains a directed cycle (length `≥ 2`). -/
def HasDirectedCycleOn (S : Finset V) : Prop :=
  ∃ C : List V, (∀ v ∈ C, v ∈ S) ∧ D.IsDirectedCycle C

/-- Directed reachability inside a vertex subset `S`. -/
def ReachesOn (S : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

end BasicDefs

section FiniteDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)

open Classical in
/-- Open in-neighborhood `N⁻(X) = {u ∈ V | ∃ x ∈ X, u → x}`. -/
noncomputable def inN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ x ∈ X, D.adj u x

open Classical in
/-- Open out-neighborhood `N⁺(X) = {u ∈ V | ∃ x ∈ X, x → u}`. -/
noncomputable def outN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => ∃ x ∈ X, D.adj x u

/-- Closed in-neighborhood `N⁻[X] = X ∪ N⁻(X)`. -/
noncomputable def closedIn (X : Finset V) : Finset V :=
  X ∪ D.inN X

open Classical in
/-- Closed 2-step out-neighborhood `N^{+2}[u] = {v | v = u ∨ u → v ∨ ∃ w, u → w ∧ w → v}`. -/
noncomputable def closedTwoOut (u : V) : Finset V :=
  Finset.univ.filter fun v => v = u ∨ D.adj u v ∨ ∃ w : V, D.adj u w ∧ D.adj w v

open Classical in
/-- Open underlying undirected neighborhood of `X` outside `X`. -/
noncomputable def undirN (X : Finset V) : Finset V :=
  Finset.univ.filter fun u => u ∉ X ∧ ∃ x ∈ X, D.adj u x ∨ D.adj x u

/-- Closed in-neighborhood restricted to a subset `W : Finset V`. -/
noncomputable def closedInOn (W X : Finset V) : Finset V :=
  D.closedIn X ∩ W

/-- Kernel of `D`: an independent set `K` with `N⁻[K] = V`. -/
def IsKernel (K : Finset V) : Prop :=
  D.IsIndep K ∧ D.closedIn K = Finset.univ

/-- 2-quasi-kernel of `D`: an independent set `Q` with `N⁻[N⁻[Q]] = V`. -/
def IsQuasiKernel (Q : Finset V) : Prop :=
  D.IsIndep Q ∧ D.closedIn (D.closedIn Q) = Finset.univ

/-- Kernel of the induced subdigraph on `W ⊆ V`. -/
def IsKernelOn (W K : Finset V) : Prop :=
  K ⊆ W ∧ D.IsIndep K ∧ W ⊆ D.closedIn K

/-- 2-quasi-kernel of the induced subdigraph on `W ⊆ V`. -/
def IsQuasiKernelOn (W Q : Finset V) : Prop :=
  Q ⊆ W ∧ D.IsIndep Q ∧ W ⊆ D.closedInOn W (D.closedInOn W Q)

/-- Hereditary kernel-perfect subset: every subset of `T` has a 1-kernel. -/
def IsKernelPerfect (T : Finset V) : Prop :=
  ∀ U : Finset V, U ⊆ T → ∃ K : Finset V, D.IsKernelOn U K

/-- Half-self-credit functional `h_f(Q) = f(N⁻(Q) \ Q) + (1 / 2) * f(Q)`.
When `Q` is independent, `N⁻(Q) \ Q = N⁻(Q)`. -/
noncomputable def halfWeight (f : V → ℝ) (Q : Finset V) : ℝ :=
  (∑ v ∈ D.inN Q \ Q, f v) + (1 / 2 : ℝ) * ∑ v ∈ Q, f v

/-- Weighted closed-neighborhood coverage floor `γ_cov(D) ≥ θ`. -/
def HasCovGe (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * (∑ v : V, f v) ≤ ∑ v ∈ D.closedIn Q, f v

/-- Weighted half-self-credit coverage floor `γ_cov^(1/2)(D) ≥ θ`. -/
def HasHalfCovGe (θ : ℝ) : Prop :=
  ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ θ * (∑ v : V, f v) ≤ D.halfWeight f Q

/-- Minimum cardinality `q₂(D)` of a 2-quasi-kernel of `D`. -/
noncomputable def q2 : ℕ :=
  sInf {k : ℕ | ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = k}

/-- Finite probability distribution supported on `F : Finset (Finset V)`. -/
def IsProbDist (F : Finset (Finset V)) (μ : Finset V → ℝ) : Prop :=
  (∀ X ∈ F, 0 ≤ μ X) ∧ (∀ X, X ∉ F → μ X = 0) ∧ ∑ X ∈ F, μ X = 1

open Classical in
/-- The finset of all 2-quasi-kernels of `D`. -/
noncomputable def qkFinset : Finset (Finset V) :=
  Finset.univ.filter D.IsQuasiKernel

/-- `D` admits a 2-QK probability distribution assigning marginal load `≤ θ` to every vertex. -/
def HasQKLoadLe (θ : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ, IsProbDist D.qkFinset μ ∧
    ∀ v : V, ∑ Q ∈ D.qkFinset, (if v ∈ Q then μ Q else 0) ≤ θ

open Classical in
/-- `T` has a probability distribution over its kernel-perfect subsets covering every `v ∈ T`
with probability at least `κ`. -/
def HasKPCoverProb (T : Finset V) (κ : ℝ) : Prop :=
  ∃ μ : Finset V → ℝ,
    IsProbDist (T.powerset.filter D.IsKernelPerfect) μ ∧
    ∀ v ∈ T, κ ≤ ∑ K ∈ T.powerset.filter D.IsKernelPerfect, (if v ∈ K then μ K else 0)

/-! ### Basic Membership & Monotonicity Lemmas -/

omit [DecidableEq V] in
@[simp]
lemma mem_inN {X : Finset V} {u : V} : u ∈ D.inN X ↔ ∃ x ∈ X, D.adj u x := by
  simp [inN]

omit [DecidableEq V] in
@[simp]
lemma mem_outN {X : Finset V} {u : V} : u ∈ D.outN X ↔ ∃ x ∈ X, D.adj x u := by
  simp [outN]

@[simp]
lemma mem_closedIn {X : Finset V} {u : V} :
    u ∈ D.closedIn X ↔ u ∈ X ∨ ∃ x ∈ X, D.adj u x := by
  simp [closedIn, mem_inN]

@[simp]
lemma mem_closedTwoOut {u v : V} :
    v ∈ D.closedTwoOut u ↔ v = u ∨ D.adj u v ∨ ∃ w : V, D.adj u w ∧ D.adj w v := by
  simp [closedTwoOut]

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
  rcases D.mem_inN.1 hu with ⟨x, hx, hadj⟩
  exact D.mem_inN.2 ⟨x, h hx, hadj⟩

lemma closedIn_mono {X Y : Finset V} (h : X ⊆ Y) : D.closedIn X ⊆ D.closedIn Y :=
  Finset.union_subset_union h (D.inN_mono h)

omit [DecidableEq V] in
lemma disjoint_inN_of_isIndep {S : Finset V} (hS : D.IsIndep S) : Disjoint S (D.inN S) := by
  rw [Finset.disjoint_left]
  intro u hu hu'
  rcases D.mem_inN.1 hu' with ⟨x, hx, hadj⟩
  exact hS u hu x hx hadj

lemma inN_sdiff_eq_of_isIndep {S : Finset V} (hS : D.IsIndep S) : D.inN S \ S = D.inN S :=
  Finset.sdiff_eq_self_of_disjoint (D.disjoint_inN_of_isIndep hS).symm

lemma sum_closedIn_of_isIndep {S : Finset V} (hS : D.IsIndep S) (f : V → ℝ) :
    ∑ v ∈ D.closedIn S, f v = (∑ v ∈ S, f v) + ∑ v ∈ D.inN S, f v :=
  Finset.sum_union (D.disjoint_inN_of_isIndep hS)

lemma halfWeight_eq_of_isIndep {S : Finset V} (hS : D.IsIndep S) (f : V → ℝ) :
    D.halfWeight f S = (∑ v ∈ D.inN S, f v) + (1 / 2 : ℝ) * ∑ v ∈ S, f v := by
  rw [halfWeight, D.inN_sdiff_eq_of_isIndep hS]

lemma halfWeight_le_closedIn {S : Finset V} (hS : D.IsIndep S) {f : V → ℝ}
    (hf : ∀ v : V, 0 ≤ f v) :
    D.halfWeight f S ≤ ∑ v ∈ D.closedIn S, f v := by
  rw [D.halfWeight_eq_of_isIndep hS, D.sum_closedIn_of_isIndep hS]
  have hnonneg : 0 ≤ ∑ v ∈ S, f v := Finset.sum_nonneg fun v _ => hf v
  linarith

omit [Fintype V] [DecidableEq V] in
lemma isIndep_empty : D.IsIndep ∅ := fun _ hu => (Finset.notMem_empty _ hu).elim

omit [Fintype V] [DecidableEq V] in
lemma isIndep_singleton (v : V) : D.IsIndep {v} := by
  intro u hu w hw
  rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hw]
  exact D.loopless v

omit [Fintype V] [DecidableEq V] in
lemma isIndep_subset {S T : Finset V} (hT : D.IsIndep T) (hST : S ⊆ T) : D.IsIndep S :=
  fun u hu v hv => hT u (hST hu) v (hST hv)

lemma isQuasiKernel_of_isKernel {K : Finset V} (hK : D.IsKernel K) : D.IsQuasiKernel K := by
  refine ⟨hK.1, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
  have hv : v ∈ D.closedIn K := by rw [hK.2]; exact Finset.mem_univ v
  exact D.subset_closedIn (D.closedIn K) hv

lemma isQuasiKernel_iff_on_univ {Q : Finset V} :
    D.IsQuasiKernel Q ↔ D.IsQuasiKernelOn Finset.univ Q := by
  constructor
  · intro ⟨hI, hC⟩
    refine ⟨Finset.subset_univ Q, hI, fun v _ => ?_⟩
    have hv : v ∈ D.closedIn (D.closedIn Q) := by rw [hC]; exact Finset.mem_univ v
    simpa [closedInOn] using hv
  · intro ⟨_, hI, hC⟩
    refine ⟨hI, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    simpa [closedInOn] using hC (Finset.mem_univ v)

lemma mem_closedIn_closedIn_iff {S : Finset V} {u : V} :
    u ∈ D.closedIn (D.closedIn S) ↔ ∃ v ∈ S, v ∈ D.closedTwoOut u := by
  rw [mem_closedIn]
  constructor
  · rintro (h1 | ⟨w, hw, huw⟩)
    · rcases D.mem_closedIn.1 h1 with huS | ⟨v, hvS, huv⟩
      · exact ⟨u, huS, D.mem_closedTwoOut.2 (Or.inl rfl)⟩
      · exact ⟨v, hvS, D.mem_closedTwoOut.2 (Or.inr (Or.inl huv))⟩
    · rcases D.mem_closedIn.1 hw with hwS | ⟨v, hvS, hwv⟩
      · exact ⟨w, hwS, D.mem_closedTwoOut.2 (Or.inr (Or.inl huw))⟩
      · exact ⟨v, hvS, D.mem_closedTwoOut.2 (Or.inr (Or.inr ⟨w, huw, hwv⟩))⟩
  · rintro ⟨v, hvS, hv2⟩
    rcases D.mem_closedTwoOut.1 hv2 with rfl | huv | ⟨w, huw, hwv⟩
    · exact Or.inl (D.subset_closedIn S hvS)
    · exact Or.inl (D.mem_closedIn.2 (Or.inr ⟨v, hvS, huv⟩))
    · exact Or.inr ⟨w, D.mem_closedIn.2 (Or.inr ⟨v, hvS, hwv⟩), huw⟩

lemma hasCovGe_mono {θ₁ θ₂ : ℝ} (h : D.HasCovGe θ₂) (hle : θ₁ ≤ θ₂) : D.HasCovGe θ₁ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  have hsum : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right hle hsum).trans hcov⟩

lemma isKernelPerfect_subset {T₁ T₂ : Finset V} (h : D.IsKernelPerfect T₂) (hsub : T₁ ⊆ T₂) :
    D.IsKernelPerfect T₁ :=
  fun U hU => h U (hU.trans hsub)

/-- **Monotonicity (`hasCovGe_of_hasHalfCovGe`):** Half-self-credit coverage implies
standard closed-neighborhood coverage (`HasHalfCovGe θ → HasCovGe θ`). -/
theorem hasCovGe_of_hasHalfCovGe {θ : ℝ} (h : D.HasHalfCovGe θ) : D.HasCovGe θ := by
  intro f hf
  obtain ⟨Q, hQ, hcov⟩ := h f hf
  exact ⟨Q, hQ, hcov.trans (D.halfWeight_le_closedIn hQ.1 hf)⟩

/-- Any global 1-kernel immediately achieves half-self-credit coverage `1 / 2`. -/
theorem hasHalfCovGe_half_of_isKernel {K : Finset V} (hK : D.IsKernel K) :
    D.HasHalfCovGe (1 / 2 : ℝ) := by
  intro f hf
  refine ⟨K, D.isQuasiKernel_of_isKernel hK, ?_⟩
  have hsum : ∑ v : V, f v = (∑ v ∈ K, f v) + ∑ v ∈ D.inN K, f v := by
    rw [← D.sum_closedIn_of_isIndep hK.1, hK.2]
  have hnonneg : 0 ≤ ∑ v ∈ D.inN K, f v := Finset.sum_nonneg fun v _ => hf v
  rw [D.halfWeight_eq_of_isIndep hK.1, hsum]
  linarith

/-- **Chvátal–Lovász 2-Quasi-Kernel Existence on Induced Subsets (1974):**
Every finite subset `W` of a loopless digraph has a 2-quasi-kernel in `D[W]`. -/
theorem exists_quasiKernelOn (W : Finset V) : ∃ Q : Finset V, D.IsQuasiKernelOn W Q := by
  induction hcard : W.card using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    by_cases hW : W = ∅
    · subst hW
      exact ⟨∅, Finset.Subset.refl _, D.isIndep_empty, Finset.empty_subset _⟩
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hW
      let W' : Finset V := W \ D.closedIn {v}
      have hW'_sub : W' ⊆ W := Finset.sdiff_subset
      have hv_not : v ∉ W' := by simp [W', mem_closedIn]
      have hcard_lt : W'.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hW'_sub, fun heq => hv_not (heq ▸ hv)⟩)
      obtain ⟨R, hRW', hRI, hRC⟩ := ih W'.card hcard_lt W' rfl
      by_cases hv_in : v ∈ D.inN R
      · refine ⟨R, hRW'.trans hW'_sub, hRI, fun u hu => ?_⟩
        by_cases huW' : u ∈ W'
        · have huR := hRC huW'
          rw [mem_closedInOn] at huR ⊢
          refine ⟨?_, hu⟩
          rcases huR.1 with h1 | ⟨y, hy, hadj⟩
          · rw [mem_closedInOn] at h1
            exact Or.inl (D.mem_closedInOn.2 ⟨h1.1, hu⟩)
          · rw [mem_closedInOn] at hy
            exact Or.inr ⟨y, D.mem_closedInOn.2 ⟨hy.1, hW'_sub hy.2⟩, hadj⟩
        · have hu_cl : u ∈ D.closedIn {v} := by
            by_contra hnc; exact huW' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
          rcases D.mem_closedIn.1 hu_cl with huv | ⟨x, hx, hadj⟩
          · rw [Finset.mem_singleton] at huv; subst huv
            exact D.mem_closedInOn.2
              ⟨Or.inl (D.mem_closedInOn.2 ⟨Or.inr (D.mem_inN.1 hv_in), hu⟩), hu⟩
          · rw [Finset.mem_singleton] at hx; rw [hx] at hadj
            exact D.mem_closedInOn.2
              ⟨Or.inr ⟨v, D.mem_closedInOn.2 ⟨Or.inr (D.mem_inN.1 hv_in), hv⟩, hadj⟩, hu⟩
      · refine ⟨insert v R, Finset.insert_subset_iff.2 ⟨hv, hRW'.trans hW'_sub⟩, ?_, ?_⟩
        · intro x hx y hy hadj
          rcases Finset.mem_insert.1 hx with hxv | hxR
          · rcases Finset.mem_insert.1 hy with hyv | hyR
            · rw [hxv, hyv] at hadj; exact D.loopless v hadj
            · rw [hxv] at hadj; exact hv_in (D.mem_inN.2 ⟨y, hyR, hadj⟩)
          · rcases Finset.mem_insert.1 hy with hyv | hyR
            · rw [hyv] at hadj
              exact (Finset.mem_sdiff.1 (hRW' hxR)).2
                (D.mem_closedIn.2 (Or.inr ⟨v, Finset.mem_singleton_self v, hadj⟩))
            · exact hRI x hxR y hyR hadj
        · intro u hu
          by_cases huW' : u ∈ W'
          · have huR := hRC huW'
            rw [mem_closedInOn] at huR ⊢
            refine ⟨?_, hu⟩
            have hsub : R ⊆ insert v R := Finset.subset_insert v R
            rcases huR.1 with h1 | ⟨y, hy, hadj⟩
            · rw [mem_closedInOn] at h1
              refine Or.inl (D.mem_closedInOn.2 ⟨?_, hu⟩)
              rcases h1.1 with hr | ⟨z, hz, hadj'⟩
              · exact Or.inl (hsub hr)
              · exact Or.inr ⟨z, hsub hz, hadj'⟩
            · rw [mem_closedInOn] at hy
              refine Or.inr ⟨y, D.mem_closedInOn.2 ⟨?_, hW'_sub hy.2⟩, hadj⟩
              rcases hy.1 with hr | ⟨z, hz, hadj'⟩
              · exact Or.inl (hsub hr)
              · exact Or.inr ⟨z, hsub hz, hadj'⟩
          · have hu_cl : u ∈ D.closedIn {v} := by
              by_contra hnc; exact huW' (Finset.mem_sdiff.2 ⟨hu, hnc⟩)
            rw [mem_closedIn] at hu_cl
            refine D.mem_closedInOn.2 ⟨Or.inl (D.mem_closedInOn.2 ⟨?_, hu⟩), hu⟩
            rcases hu_cl with huv | ⟨x, hx, hadj⟩
            · rw [Finset.mem_singleton] at huv
              exact Or.inl (huv ▸ Finset.mem_insert_self v R)
            · rw [Finset.mem_singleton] at hx
              exact Or.inr ⟨v, Finset.mem_insert_self v R, hx ▸ hadj⟩

/-- **Chvátal–Lovász Theorem (1974):** Every finite loopless digraph has a 2-quasi-kernel. -/
theorem exists_quasiKernel : ∃ Q : Finset V, D.IsQuasiKernel Q := by
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernelOn Finset.univ
  exact ⟨Q, D.isQuasiKernel_iff_on_univ.2 hQ⟩

lemma q2_le_of_isQuasiKernel {Q : Finset V} (hQ : D.IsQuasiKernel Q) : D.q2 ≤ Q.card :=
  Nat.sInf_le ⟨Q, hQ, rfl⟩

lemma exists_isQuasiKernel_card_eq_q2 : ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = D.q2 := by
  obtain ⟨Q, hQ⟩ := D.exists_quasiKernel
  have hne : {k : ℕ | ∃ Q : Finset V, D.IsQuasiKernel Q ∧ Q.card = k}.Nonempty :=
    ⟨Q.card, Q, hQ, rfl⟩
  exact Nat.sInf_mem hne

/-- **Kernel-Perfect Target Lemma (`exists_quasiKernel_absorbing_kp`):**
For every kernel-perfect subset `K ⊆ V`, there exists a 2-quasi-kernel `Q` of `D`
directly absorbing `K` (`K ⊆ N⁻[Q]`) and disjoint from `N⁻(K) \ K`. -/
theorem exists_quasiKernel_absorbing_kp {K : Finset V} (hKP : D.IsKernelPerfect K) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ K ⊆ D.closedIn Q ∧ Disjoint Q (D.inN K \ K) := by
  let W : Finset V := Finset.univ \ D.closedIn K
  obtain ⟨R, hRW, hRI, hRC⟩ := D.exists_quasiKernelOn W
  let K' : Finset V := K \ D.inN R
  obtain ⟨L, hLK', hLI, hLC⟩ := hKP K' Finset.sdiff_subset
  let Q : Finset V := L ∪ R
  have hLK : L ⊆ K := hLK'.trans Finset.sdiff_subset
  have hQ_ind : D.IsIndep Q := by
    intro x hx y hy hadj
    rcases Finset.mem_union.1 hx with hxL | hxR
    · rcases Finset.mem_union.1 hy with hyL | hyR
      · exact hLI x hxL y hyL hadj
      · exact (Finset.mem_sdiff.1 (hLK' hxL)).2 (D.mem_inN.2 ⟨y, hyR, hadj⟩)
    · rcases Finset.mem_union.1 hy with hyL | hyR
      · exact (Finset.mem_sdiff.1 (hRW hxR)).2
          (D.mem_closedIn.2 (Or.inr ⟨y, hLK hyL, hadj⟩))
      · exact hRI x hxR y hyR hadj
  have hK_sub : K ⊆ D.closedIn Q := by
    intro t ht
    by_cases htr : t ∈ D.inN R
    · exact D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_right htr)
    · exact D.closedIn_mono Finset.subset_union_left (hLC (Finset.mem_sdiff.2 ⟨ht, htr⟩))
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hv : v ∈ D.closedIn K
    · rcases D.mem_closedIn.1 hv with hvK | ⟨t, htK, hvt⟩
      · exact D.subset_closedIn _ (hK_sub hvK)
      · exact D.mem_closedIn.2 (Or.inr ⟨t, hK_sub htK, hvt⟩)
    · have hvW : v ∈ W := Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hv⟩
      have hvR := hRC hvW
      rw [mem_closedInOn] at hvR
      rcases hvR.1 with h1 | ⟨y, hy, hvy⟩
      · rw [mem_closedInOn] at h1
        exact D.subset_closedIn _
          (D.closedIn_mono Finset.subset_union_right (D.mem_closedIn.2 h1.1))
      · rw [mem_closedInOn] at hy
        exact D.mem_closedIn.2 (Or.inr
          ⟨y, D.closedIn_mono Finset.subset_union_right (D.mem_closedIn.2 hy.1), hvy⟩)
  have hdisj : Disjoint Q (D.inN K \ K) := by
    rw [Finset.disjoint_left]
    intro x hx hx2
    rcases Finset.mem_sdiff.1 hx2 with ⟨hxin, hxnotK⟩
    rcases Finset.mem_union.1 hx with hxL | hxR
    · exact hxnotK (hLK hxL)
    · exact (Finset.mem_sdiff.1 (hRW hxR)).2 (D.inN_subset_closedIn K hxin)
  exact ⟨Q, hQ_qk, hK_sub, hdisj⟩

/-! ### Asymmetric-Acyclic Kernel-Perfection (Arbitrary Digons Allowed) -/

omit [Fintype V] [DecidableEq V] in
private lemma exists_sink_of_no_directedCycle {S : Finset V} (hne : S.Nonempty)
    (hno : ¬ D.HasDirectedCycleOn S) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ D.adj x y := by
  classical
  by_contra hall
  push Not at hall
  have hstep : ∀ u : {v : V // v ∈ S}, ∃ w : {v : V // v ∈ S}, D.adj u.1 w.1 := fun u => by
    obtain ⟨w, hwS, huw⟩ := hall u.1 u.2
    exact ⟨⟨w, hwS⟩, huw⟩
  choose f hf using hstep
  obtain ⟨u₀, hu₀⟩ := hne
  let start : {v : V // v ∈ S} := ⟨u₀, hu₀⟩
  let seq : Fin (S.card + 1) → {v : V // v ∈ S} := fun k => f^[k.1] start
  have hcard_lt : Fintype.card {v : V // v ∈ S} < Fintype.card (Fin (S.card + 1)) := by
    simp
  obtain ⟨a, b, hab, hseq_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt seq hcard_lt
  have hpair : ∃ p q : ℕ, p < q ∧ f^[p] start = f^[q] start := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.1, b.1, hlt, hseq_eq⟩
    · exact ⟨b.1, a.1, hgt, hseq_eq.symm⟩
  let P : ℕ → Prop := fun d => 0 < d ∧ ∃ p : ℕ, f^[p] start = f^[p + d] start
  have hP_ex : ∃ d, P d := by
    obtain ⟨p, q, hpq, heq⟩ := hpair
    refine ⟨q - p, by omega, p, ?_⟩
    have : p + (q - p) = q := by omega
    rwa [this]
  let d := Nat.find hP_ex
  obtain ⟨hd_pos, p, hp_eq⟩ := Nat.find_spec hP_ex
  have hd_min : ∀ d', 0 < d' → d' < d → ∀ p', f^[p'] start ≠ f^[p' + d'] start := by
    intro d' hd'_pos hd'_lt p' heq'
    exact Nat.find_min hP_ex hd'_lt ⟨hd'_pos, p', heq'⟩
  let base := f^[p] start
  have hbase_per : f^[d] base = base := by
    dsimp [base]
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact hp_eq.symm
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by omega
    have h1 : f base = base := by simpa [hd1] using hbase_per
    have h2 := hf base
    rw [h1] at h2
    exact D.loopless base.1 h2
  let C : List V := (List.finRange d).map fun i => (f^[i.1] base).1
  have hC_len : C.length = d := by simp [C]
  have hC_nodup : C.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange d)]
    intro i _ j _ hij
    by_contra hne
    have hsub : f^[i.1] base = f^[j.1] base := Subtype.ext hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : f^[p + i.1] start = f^[p + i.1 + (j.1 - i.1)] start := by
        have hadd : p + i.1 + (j.1 - i.1) = p + j.1 := by omega
        rw [hadd]
        dsimp [base] at hsub
        simpa [← Function.iterate_add_apply, Nat.add_comm] using hsub
      exact hd_min (j.1 - i.1) (by omega) (by have := j.2; omega) (p + i.1) h1
    · have h1 : f^[p + j.1] start = f^[p + j.1 + (i.1 - j.1)] start := by
        have hadd : p + j.1 + (i.1 - j.1) = p + i.1 := by omega
        rw [hadd]
        dsimp [base] at hsub
        simpa [← Function.iterate_add_apply, Nat.add_comm] using hsub.symm
      exact hd_min (i.1 - j.1) (by omega) (by have := i.2; omega) (p + j.1) h1
  apply hno
  refine ⟨C, ?_, hC_nodup, by omega, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨i, _, rfl⟩
    exact (f^[i.1] base).2
  · intro i
    have hi_lt : i.1 < d := by rw [← hC_len]; exact i.2
    have hget : ∀ (k : ℕ) (hk : k < C.length),
        C.get ⟨k, hk⟩ = (f^[k] base).1 := fun k hk => by simp [C]
    rw [hget i.1 i.2, hget ((i.1 + 1) % C.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))]
    by_cases hlast : i.1 + 1 < d
    · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, Function.iterate_succ_apply']
      exact hf (f^[i.1] base)
    · have heq : i.1 + 1 = d := by omega
      have hmod : (i.1 + 1) % C.length = 0 := by
        have hlen : i.1 + 1 = C.length := by omega
        rw [hlen, Nat.mod_self]
      rw [hmod, Function.iterate_zero_apply]
      have hnext : f (f^[i.1] base) = base := by
        rw [← Function.iterate_succ_apply' f i.1 base, Nat.succ_eq_add_one, heq, hbase_per]
      have hstep' := hf (f^[i.1] base)
      rw [hnext] at hstep'
      exact hstep'

/-- Every finite subset whose asymmetric subdigraph has no directed cycle admits a 1-kernel
(arbitrary digons allowed). -/
theorem exists_kernelOn_of_asym_isAcyclic (S : Finset V)
    (hA : ¬ D.asym.HasDirectedCycleOn S) : ∃ K : Finset V, D.IsKernelOn S K := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x, hxS, hxsink⟩ := D.asym.exists_sink_of_no_directedCycle hne hA
      let S' : Finset V := S.filter fun y => y ≠ x ∧ ¬ D.adj y x
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ S
      have hx_not : x ∉ S' := by simp [S']
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hS'_sub, fun heq => hx_not (heq ▸ hxS)⟩)
      have hA' : ¬ D.asym.HasDirectedCycleOn S' := fun ⟨C, hCS', hC⟩ =>
        hA ⟨C, fun v hv => hS'_sub (hCS' v hv), hC⟩
      obtain ⟨K', hK'_sub, hK'_ind, hK'_abs⟩ := ih S'.card hcard_lt S' hA' rfl
      refine ⟨insert x K', Finset.insert_subset hxS (hK'_sub.trans hS'_sub), ?_, ?_⟩
      · intro u hu v hv hadj
        rcases Finset.mem_insert.1 hu with hux | huK
        · rcases Finset.mem_insert.1 hv with hvx | hvK
          · rw [hux, hvx] at hadj; exact D.loopless x hadj
          · rw [hux] at hadj
            have hvS' := Finset.mem_filter.1 (hK'_sub hvK)
            have hvu : D.adj v x := by
              by_contra hnot
              exact hxsink v hvS'.1 ⟨hadj, hnot⟩
            exact hvS'.2.2 hvu
        · rcases Finset.mem_insert.1 hv with hvx | hvK
          · rw [hvx] at hadj
            exact (Finset.mem_filter.1 (hK'_sub huK)).2.2 hadj
          · exact hK'_ind u huK v hvK hadj
      · intro z hzS
        by_cases hzx : z = x
        · subst hzx; exact D.subset_closedIn _ (Finset.mem_insert_self z K')
        · by_cases hzx_adj : D.adj z x
          · exact D.mem_closedIn.2 (Or.inr ⟨x, Finset.mem_insert_self x K', hzx_adj⟩)
          · have hzS' : z ∈ S' := Finset.mem_filter.2 ⟨hzS, hzx, hzx_adj⟩
            exact D.closedIn_mono (Finset.subset_insert x K') (hK'_abs hzS')
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.rfl, D.isIndep_empty, Finset.empty_subset _⟩

/-- Every subset whose asymmetric part is acyclic is hereditarily kernel-perfect
(digons and bidirected cliques allowed). -/
theorem isKernelPerfect_of_asym_isAcyclic (T : Finset V)
    (hA : ¬ D.asym.HasDirectedCycleOn T) : D.IsKernelPerfect T :=
  fun U hUT => D.exists_kernelOn_of_asym_isAcyclic U fun ⟨C, hCU, hC⟩ =>
    hA ⟨C, fun v hv => hUT (hCU v hv), hC⟩

/-! ### Localized Trimming & Coverage-to-Cardinality Bridge (`HasCovGe (1/2) → 2 * q₂ ≤ |V|`) -/

open Classical in
private theorem localized_trimming :
    ∃ (S C H G L J : Finset V),
      D.IsIndep S ∧ C = D.undirN S ∧ H = Finset.univ \ (S ∪ C) ∧
      G ⊆ C ∧ L = C \ G ∧ J ⊆ S ∧
      (∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card) ∧
      Fintype.card V + J.card = H.card + 2 * S.card ∧
      (∀ Q : Finset V, D.IsQuasiKernel Q →
        ∃ P : Finset V, P ⊆ Q ∧ D.IsQuasiKernel P ∧
          P.card + (J.filter fun j => ∃ c ∈ D.closedIn Q, D.adj j c).card +
            (L \ D.closedIn Q).card ≤ (Q ∩ H).card + S.card) := by
  classical
  let indeps : Finset (Finset V) := Finset.univ.filter D.IsIndep
  have hindeps_ne : indeps.Nonempty :=
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, D.isIndep_empty⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ :=
    indeps.exists_max_image (fun T : Finset V => (T.card : ℤ) - ((D.undirN T).card : ℤ))
      hindeps_ne
  have hS_ind : D.IsIndep S := (Finset.mem_filter.1 hS_mem).2
  let C : Finset V := D.undirN S
  let H : Finset V := Finset.univ \ (S ∪ C)
  have hdisj_SC : Disjoint S C := Finset.disjoint_left.2 fun _ hvS hvC =>
    (D.mem_undirN.1 hvC).1 hvS
  have hH_ind : ∀ I : Finset V, I ⊆ H → D.IsIndep I → 2 * I.card ≤ H.card := by
    intro I hIH hII
    have hdisj_SI : Disjoint S I := Finset.disjoint_left.2 fun _ hvS hvI =>
      (Finset.mem_sdiff.1 (hIH hvI)).2 (Finset.mem_union_left _ hvS)
    have hSI_ind : D.IsIndep (S ∪ I) := by
      intro x hx y hy hadj
      rcases Finset.mem_union.1 hx with hxS | hxI
      · rcases Finset.mem_union.1 hy with hyS | hyI
        · exact hS_ind x hxS y hyS hadj
        · exact (Finset.mem_sdiff.1 (hIH hyI)).2 (Finset.mem_union_right _
            (D.mem_undirN.2 ⟨fun hyS => Finset.disjoint_left.1 hdisj_SI hyS hyI,
              x, hxS, Or.inr hadj⟩))
      · rcases Finset.mem_union.1 hy with hyS | hyI
        · exact (Finset.mem_sdiff.1 (hIH hxI)).2 (Finset.mem_union_right _
            (D.mem_undirN.2 ⟨fun hxS => Finset.disjoint_left.1 hdisj_SI hxS hxI,
              y, hyS, Or.inl hadj⟩))
        · exact hII x hxI y hyI hadj
    have hN_sub : D.undirN (S ∪ I) ⊆ C ∪ (H \ I) := by
      intro u hu
      rcases D.mem_undirN.1 hu with ⟨hunot, _, _, _⟩
      have huS : u ∉ S := fun h => hunot (Finset.mem_union_left _ h)
      have huI : u ∉ I := fun h => hunot (Finset.mem_union_right _ h)
      by_cases huC : u ∈ C
      · exact Finset.mem_union_left _ huC
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2
          ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ u, by simp [huS, huC]⟩, huI⟩)
    have hdisj_CH : Disjoint C (H \ I) := Finset.disjoint_left.2 fun _ huC huHI =>
      (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 huHI).1).2 (Finset.mem_union_right _ huC)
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
  let nbrS : {c : V // c ∈ C} → Finset V :=
    fun c => S.filter fun s => D.adj c.1 s ∨ D.adj s c.1
  have hHall : ∀ X : Finset {c : V // c ∈ C}, X.card ≤ (X.biUnion nbrS).card := by
    intro X
    let N : Finset V := X.biUnion nbrS
    have hNS : N ⊆ S := fun s hs => by
      rcases Finset.mem_biUnion.1 hs with ⟨_, _, hsc⟩
      exact (Finset.mem_filter.1 hsc).1
    let S' : Finset V := S \ N
    have hS'_ind : D.IsIndep S' := D.isIndep_subset hS_ind Finset.sdiff_subset
    let Xv : Finset V := X.map ⟨Subtype.val, Subtype.val_injective⟩
    have hXv_sub : Xv ⊆ C := fun u hu => by
      rcases Finset.mem_map.1 hu with ⟨c, _, rfl⟩; exact c.2
    have hN'_sub : D.undirN S' ⊆ C \ Xv := by
      intro u hu
      rcases D.mem_undirN.1 hu with ⟨huS', s, hsS', hadj⟩
      have hsS : s ∈ S := (Finset.mem_sdiff.1 hsS').1
      have hsN : s ∉ N := (Finset.mem_sdiff.1 hsS').2
      have huS : u ∉ S := fun huS_mem =>
        hadj.elim (hS_ind u huS_mem s hsS) (hS_ind s hsS u huS_mem)
      refine Finset.mem_sdiff.2 ⟨D.mem_undirN.2 ⟨huS, s, hsS, hadj⟩, fun huXv => ?_⟩
      rcases Finset.mem_map.1 huXv with ⟨c, hcX, hce⟩
      have hcu : c.1 = u := hce
      exact hsN (Finset.mem_biUnion.2 ⟨c, hcX, Finset.mem_filter.2 ⟨hsS, by rwa [hcu]⟩⟩)
    have hN'_le : (D.undirN S').card ≤ C.card - X.card := by
      calc (D.undirN S').card ≤ (C \ Xv).card := Finset.card_le_card hN'_sub
        _ = C.card - Xv.card := Finset.card_sdiff_of_subset hXv_sub
        _ = C.card - X.card := by rw [Finset.card_map]
    have hS'_card : S'.card = S.card - N.card := Finset.card_sdiff_of_subset hNS
    have hle := hS_max S' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS'_ind⟩)
    have hNS_card : N.card ≤ S.card := Finset.card_le_card hNS
    have hXC_card : X.card ≤ C.card :=
      (Finset.card_map _).symm.le.trans (Finset.card_le_card hXv_sub)
    dsimp only [C, N] at hN'_le hS'_card hNS_card hXC_card
    omega
  obtain ⟨m, hm_inj, hm_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbrS).1 hHall
  have hm_S : ∀ c : {c : V // c ∈ C}, m c ∈ S := fun c => (Finset.mem_filter.1 (hm_mem c)).1
  have hm_adj : ∀ c : {c : V // c ∈ C}, D.adj c.1 (m c) ∨ D.adj (m c) c.1 :=
    fun c => (Finset.mem_filter.1 (hm_mem c)).2
  let mC : Finset V := Finset.univ.image m
  have hmC_sub : mC ⊆ S := fun s hs => by
    rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩; exact hm_S c
  have hmC_card : mC.card = C.card := by
    rw [Finset.card_image_of_injective _ hm_inj, Finset.card_univ, Fintype.card_coe]
  let G_sub : Finset {c : V // c ∈ C} := Finset.univ.filter fun c => D.adj (m c) c.1
  let G : Finset V := G_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  let L : Finset V := C \ G
  let J : Finset V := S \ mC
  have hGC : G ⊆ C := fun u hu => by rcases Finset.mem_map.1 hu with ⟨c, _, rfl⟩; exact c.2
  have hJS : J ⊆ S := Finset.sdiff_subset
  have hcard_V : Fintype.card V + J.card = H.card + 2 * S.card := by
    have hV_eq : Fintype.card V = S.card + C.card + H.card := by
      rw [← Finset.card_univ, ← Finset.union_sdiff_of_subset (Finset.subset_univ (S ∪ C)),
        Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.card_union_of_disjoint hdisj_SC]
    have hJ_card : J.card = S.card - C.card := by
      rw [Finset.card_sdiff_of_subset hmC_sub, hmC_card]
    have hCS_le : C.card ≤ S.card := by rw [← hmC_card]; exact Finset.card_le_card hmC_sub
    omega
  refine ⟨S, C, H, G, L, J, hS_ind, rfl, rfl, hGC, rfl, hJS, hH_ind, hcard_V, fun Q hQ => ?_⟩
  let L_sub : Finset {c : V // c ∈ C} := Finset.univ.filter fun c => ¬ D.adj (m c) c.1
  have hL_eq : L = L_sub.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext u
    simp only [L, G, G_sub, L_sub, Finset.mem_sdiff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨huC, huG⟩
      exact ⟨⟨u, huC⟩, fun hadj => huG ⟨⟨u, huC⟩, hadj, rfl⟩, rfl⟩
    · rintro ⟨⟨u, huC⟩, hnadj, rfl⟩
      exact ⟨huC, fun ⟨c, hadj, hce⟩ => hnadj ((Subtype.ext hce) ▸ hadj)⟩
  let mL : Finset V := L_sub.image m
  have hmL_sub : mL ⊆ S := fun s hs => by
    rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩; exact hm_S c
  let Q₀ : Finset V := (Q \ S) ∪ (Q ∩ mL)
  let candY : Finset (Finset V) :=
    (Q ∩ (S \ mL)).powerset.filter fun Y => D.inN (Q₀ ∪ Y) = D.inN Q
  have hcandY_ne : candY.Nonempty := by
    refine ⟨Q ∩ (S \ mL), Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, ?_⟩⟩
    congr 1; ext v
    simp only [Q₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    by_cases hvS : v ∈ S <;> by_cases hvmL : v ∈ mL
    · simp [hvS, hvmL]
    · simp [hvS, hvmL]
    · exact (hvS (hmL_sub hvmL)).elim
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
  have hQ₀_disj_Y : Disjoint Q₀ Y := Finset.disjoint_left.2 fun v hv0 hvY => by
    have hvS := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hvY)).2).1
    have hvmL := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hvY)).2).2
    rcases Finset.mem_union.1 hv0 with hv1 | hv2
    · exact (Finset.mem_sdiff.1 hv1).2 hvS
    · exact hvmL (Finset.mem_inter.1 hv2).2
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
        rcases D.mem_inN.1 hu with ⟨x, hxR, hux⟩
        by_cases hxy : x = y
        · subst hxy
          have herase : R.erase x = Q₀ ∪ Y.erase x := by
            ext z; simp only [R, Finset.mem_erase, Finset.mem_union]
            constructor
            · rintro ⟨hzx, hz0 | hzY⟩
              · exact Or.inl hz0
              · exact Or.inr ⟨hzx, hzY⟩
            · rintro (hz0 | ⟨hzx, hzY⟩)
              · exact ⟨fun h => Finset.disjoint_left.1 hQ₀_disj_Y (h ▸ hz0) hyY, Or.inl hz0⟩
              · exact ⟨hzx, Or.inr hzY⟩
          exact herase ▸ hno u hux
        · refine D.mem_inN.2 ⟨x, ?_, hux⟩
          rcases Finset.mem_union.1 hxR with hx0 | hxY
          · exact Finset.mem_union_left _ hx0
          · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hxy, hxY⟩)
    have hmem_er : Y.erase y ∈ candY := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset y Y).trans hY_sub), hin_eq⟩
    have hle := hY_min (Y.erase y) hmem_er
    have hlt := Finset.card_erase_lt_of_mem hyY
    omega
  choose p hp_adj hp_priv using hpriv
  let pY : Finset V := Y.attach.image fun y => p y.1 y.2
  have hp_inj : Set.InjOn (fun y : {y : V // y ∈ Y} => p y.1 y.2) Set.univ := by
    intro y₁ _ y₂ _ heq
    dsimp only at heq
    by_contra hne
    have hy12 : y₁.1 ≠ y₂.1 := fun h => hne (Subtype.ext h)
    have hy₂_in : y₂.1 ∈ R.erase y₁.1 :=
      Finset.mem_erase.2 ⟨Ne.symm hy12, Finset.mem_union_right _ y₂.2⟩
    exact hp_priv y₁.1 y₁.2 (D.mem_inN.2 ⟨y₂.1, hy₂_in, heq ▸ hp_adj y₂.1 y₂.2⟩)
  have hpY_card : pY.card = Y.card := by
    rw [Finset.card_image_of_injOn (fun a _ b _ h => hp_inj (Set.mem_univ a) (Set.mem_univ b) h),
      Finset.card_attach]
  let L_Q : Finset V := (L_sub.filter fun c => m c ∈ Q).map ⟨Subtype.val, Subtype.val_injective⟩
  have hLQ_card : L_Q.card = (Q ∩ mL).card := by
    rw [Finset.card_map]
    have himg : (L_sub.filter fun c => m c ∈ Q).image m = Q ∩ mL := by
      ext s; simp only [mL, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨c, ⟨hcL, hmcQ⟩, rfl⟩; exact ⟨hmcQ, c, hcL, rfl⟩
      · rintro ⟨hsQ, c, hcL, rfl⟩; exact ⟨c, ⟨hcL, hsQ⟩, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hm_inj]
  have hpY_sub : pY ⊆ C ∩ D.closedIn Q := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨⟨y, hyY⟩, _, rfl⟩
    have hyQ := (Finset.mem_inter.1 (hY_sub hyY)).1
    have hyS := (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hyY)).2).1
    have huS : p y hyY ∉ S := fun h => hS_ind (p y hyY) h y hyS (hp_adj y hyY)
    exact Finset.mem_inter.2 ⟨D.mem_undirN.2 ⟨huS, y, hyS, Or.inl (hp_adj y hyY)⟩,
      D.mem_closedIn.2 (Or.inr ⟨y, hyQ, hp_adj y hyY⟩)⟩
  have hLQ_sub : L_Q ⊆ C ∩ D.closedIn Q := by
    intro u hu
    rcases Finset.mem_map.1 hu with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    have hcm := (hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2
    exact Finset.mem_inter.2 ⟨c.2, D.mem_closedIn.2 (Or.inr ⟨m c, hmcQ, hcm⟩)⟩
  have hQC_sub : Q ∩ C ⊆ C ∩ D.closedIn Q := fun _ hu =>
    Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hu).2, D.subset_closedIn Q (Finset.mem_inter.1 hu).1⟩
  have hdisj_QC_LQ : Disjoint (Q ∩ C) L_Q := Finset.disjoint_left.2 fun _ huQC huLQ => by
    rcases Finset.mem_map.1 huLQ with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    exact hQ.1 c.1 (Finset.mem_inter.1 huQC).1 (m c) hmcQ
      ((hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2)
  have hdisj_QC_pY : Disjoint (Q ∩ C) pY := Finset.disjoint_left.2 fun _ huQC hupY => by
    rcases Finset.mem_image.1 hupY with ⟨⟨y, hyY⟩, _, rfl⟩
    exact hQ.1 (p y hyY) (Finset.mem_inter.1 huQC).1 y
      (Finset.mem_inter.1 (hY_sub hyY)).1 (hp_adj y hyY)
  have hdisj_LQ_pY : Disjoint L_Q pY := Finset.disjoint_left.2 fun _ huLQ hupY => by
    rcases Finset.mem_map.1 huLQ with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcL, hmcQ⟩
    rcases Finset.mem_image.1 hupY with ⟨⟨y, hyY⟩, _, hpy⟩
    have hcm := (hm_adj c).resolve_right (Finset.mem_filter.1 hcL).2
    have hmc_ne_y : m c ≠ y := fun heq =>
      (Finset.mem_sdiff.1 (Finset.mem_inter.1 (hY_sub hyY)).2).2
        (heq ▸ Finset.mem_image.2 ⟨c, hcL, rfl⟩)
    have hmc_R : m c ∈ R.erase y := Finset.mem_erase.2
      ⟨hmc_ne_y, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.2 ⟨hmcQ, Finset.mem_image.2 ⟨c, hcL, rfl⟩⟩))⟩
    exact hp_priv y hyY (D.mem_inN.2 ⟨m c, hmc_R, hpy.symm ▸ hcm⟩)
  have hsum_three : (Q ∩ C).card + (Q ∩ mL).card + Y.card ≤ (C ∩ D.closedIn Q).card := by
    rw [← hLQ_card, ← hpY_card, ← Finset.card_union_of_disjoint hdisj_QC_LQ,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdisj_QC_pY, hdisj_LQ_pY⟩)]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hQC_sub hLQ_sub) hpY_sub)
  have hQ_sdiff_S : Q \ S = (Q ∩ H) ∪ (Q ∩ C) := by
    ext v; simp only [H, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
      true_and]
    by_cases hvS : v ∈ S <;> by_cases hvC : v ∈ C
    · exact ((Finset.disjoint_left.1 hdisj_SC) hvS hvC).elim
    · simp [hvS, hvC]
    · simp [hvS, hvC]
    · simp [hvS, hvC]
  have hdisj_QH_QC : Disjoint (Q ∩ H) (Q ∩ C) := Finset.disjoint_left.2 fun _ hv1 hv2 =>
    (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv1).2).2
      (Finset.mem_union_right _ (Finset.mem_inter.1 hv2).2)
  have hdisj_QsS_QmL : Disjoint (Q \ S) (Q ∩ mL) := Finset.disjoint_left.2 fun _ hv1 hv2 =>
    (Finset.mem_sdiff.1 hv1).2 (hmL_sub (Finset.mem_inter.1 hv2).2)
  have hR_card : R.card ≤ (Q ∩ H).card + (C ∩ D.closedIn Q).card := by
    have h1 : R.card = (Q ∩ H).card + (Q ∩ C).card + (Q ∩ mL).card + Y.card := by
      rw [Finset.card_union_of_disjoint hQ₀_disj_Y, Finset.card_union_of_disjoint hdisj_QsS_QmL,
        hQ_sdiff_S, Finset.card_union_of_disjoint hdisj_QH_QC]
    omega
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
        rcases D.mem_closedIn.1 hvQ2 with hv1 | ⟨u, hu1, hvu⟩
        · rcases D.mem_closedIn.1 hv1 with h | h
          · exact (hvQ h).elim
          · exact D.subset_closedIn _ (D.inN_subset_closedIn R (hY_inN.symm ▸ D.mem_inN.2 h))
        · rcases D.mem_closedIn.1 hu1 with huQ | huin
          · exact D.subset_closedIn _
              (D.inN_subset_closedIn R (hY_inN.symm ▸ D.mem_inN.2 ⟨u, huQ, hvu⟩))
          · exact D.mem_closedIn.2
              (Or.inr ⟨u, D.inN_subset_closedIn R (hY_inN.symm ▸ D.mem_inN.2 huin), hvu⟩)
      exact D.closedIn_mono (D.closedIn_mono Finset.subset_union_left) hvR2
  let G_hit_sub : Finset {c : V // c ∈ C} := G_sub.filter fun c => c.1 ∈ D.closedIn Q
  let mG_hit : Finset V := G_hit_sub.image m
  let J_hit : Finset V := J.filter fun j => ∃ c ∈ D.closedIn Q, D.adj j c
  have hZ_sub_S : Z ⊆ S := fun z hz => by
    by_contra hzS
    exact (Finset.mem_sdiff.1 hz).2 (D.subset_closedIn _ (D.subset_closedIn _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hz).1, hzS⟩)))))
  have hZ_disj_mL : Disjoint Z mL := Finset.disjoint_left.2 fun z hzZ hzmL =>
    (Finset.mem_sdiff.1 hzZ).2 (D.subset_closedIn _ (D.subset_closedIn _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hzZ).1, hzmL⟩)))))
  have hZ_disj_mG : Disjoint Z mG_hit := Finset.disjoint_left.2 fun z hzZ hzmG => by
    rcases Finset.mem_image.1 hzmG with ⟨c, hc, rfl⟩
    rcases Finset.mem_filter.1 hc with ⟨hcG, hccl⟩
    have hcR : c.1 ∈ D.closedIn R := by
      rcases D.mem_closedIn.1 hccl with hcQ | hcin
      · exact D.subset_closedIn R (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.2 ⟨hcQ, (D.mem_undirN.1 c.2).1⟩)))
      · exact D.inN_subset_closedIn R (hY_inN.symm ▸ D.mem_inN.2 hcin)
    exact (Finset.mem_sdiff.1 hzZ).2
      (D.mem_closedIn.2 (Or.inr ⟨c.1, hcR, (Finset.mem_filter.1 hcG).2⟩))
  have hZ_disj_Jhit : Disjoint Z J_hit := Finset.disjoint_left.2 fun z hzZ hzJ => by
    rcases Finset.mem_filter.1 hzJ with ⟨hzJ_mem, c, hccl, hzc⟩
    have hcR : c ∈ D.closedIn R := by
      rcases D.mem_closedIn.1 hccl with hcQ | hcin
      · exact D.subset_closedIn R (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.2 ⟨hcQ, fun hcS => hS_ind z (hJS hzJ_mem) c hcS hzc⟩)))
      · exact D.inN_subset_closedIn R (hY_inN.symm ▸ D.mem_inN.2 hcin)
    exact (Finset.mem_sdiff.1 hzZ).2 (D.mem_closedIn.2 (Or.inr ⟨c, hcR, hzc⟩))
  have hdisj_mL_mG : Disjoint mL mG_hit := Finset.disjoint_left.2 fun _ hs1 hs2 => by
    rcases Finset.mem_image.1 hs1 with ⟨c₁, hc₁, rfl⟩
    rcases Finset.mem_image.1 hs2 with ⟨c₂, hc₂, heq⟩
    have := hm_inj heq.symm; subst this
    exact (Finset.mem_filter.1 hc₁).2 (Finset.mem_filter.1 (Finset.mem_filter.1 hc₂).1).2
  have hdisj_mLmG_J : Disjoint (mL ∪ mG_hit) J_hit := Finset.disjoint_left.2 fun _ hs1 hs2 => by
    have hsmC := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hs2).1).2
    rcases Finset.mem_union.1 hs1 with h | h <;>
      · rcases Finset.mem_image.1 h with ⟨c, _, rfl⟩
        exact hsmC (Finset.mem_image.2 ⟨c, Finset.mem_univ c, rfl⟩)
  have hsub_S : Z ∪ ((mL ∪ mG_hit) ∪ J_hit) ⊆ S :=
    Finset.union_subset hZ_sub_S (Finset.union_subset
      (Finset.union_subset hmL_sub fun _ hs => by
        rcases Finset.mem_image.1 hs with ⟨c, _, rfl⟩; exact hm_S c)
      ((Finset.filter_subset _ J).trans hJS))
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
      ext u; simp only [G_hit_sub, G, Finset.mem_map, Finset.mem_filter, Finset.mem_inter,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨c, ⟨hcG, hccl⟩, rfl⟩; exact ⟨⟨c, hcG, rfl⟩, hccl⟩
      · rintro ⟨⟨c, hcG, rfl⟩, hccl⟩; exact ⟨c, ⟨hcG, hccl⟩, rfl⟩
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

/-- **Coverage-to-Cardinality Bridge (`sinkFree_q2_le_half_of_hasCovGe_half`):**
On every finite loopless sink-free digraph `D`, `HasCovGe (1 / 2)` implies `2 * q₂(D) ≤ |V|`. -/
theorem sinkFree_q2_le_half_of_hasCovGe_half (hSF : D.IsSinkFree)
    (hcov : D.HasCovGe (1 / 2 : ℝ)) : 2 * D.q2 ≤ Fintype.card V := by
  classical
  obtain ⟨S, C, H, G, L, J, _, _, _, _, _, _, hH_ind, hcard_V, htrim⟩ := D.localized_trimming
  choose t ht using hSF
  let f : V → ℝ := fun v => ((J.filter fun j => t j = v).card : ℝ)
  obtain ⟨Q, hQ, hQcov⟩ := hcov f fun _ => Nat.cast_nonneg _
  obtain ⟨P, _, hP_qk, hP_bound⟩ := htrim Q hQ
  have hsum_f : ∑ v : V, f v = (J.card : ℝ) := by
    have h1 : ∀ v : V, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 := fun v => by simp [f]
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
    simp
  have hsum_cl : ∑ v ∈ D.closedIn Q, f v =
      ((J.filter fun j => t j ∈ D.closedIn Q).card : ℝ) := by
    have h1 : ∀ v ∈ D.closedIn Q, f v = ∑ j ∈ J, if t j = v then (1 : ℝ) else 0 :=
      fun v _ => by simp [f]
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
    have hle2 : J.card ≤ 2 * (J.filter fun j => t j ∈ D.closedIn Q).card := by exact_mod_cast hle1
    have hle3 := Finset.card_le_card hJ_sub
    omega
  have hQH_le : 2 * (Q ∩ H).card ≤ H.card :=
    hH_ind (Q ∩ H) Finset.inter_subset_right (D.isIndep_subset hQ.1 Finset.inter_subset_left)
  have h2P : 2 * P.card ≤ Fintype.card V := by omega
  exact (Nat.mul_le_mul_left 2 (D.q2_le_of_isQuasiKernel hP_qk)).trans h2P

/-- Half-self-credit coverage `1 / 2` on a sink-free digraph yields `2 * q₂(D) ≤ |V|`. -/
theorem sinkFree_q2_le_half_of_hasHalfCovGe_half (hSF : D.IsSinkFree)
    (hcov : D.HasHalfCovGe (1 / 2 : ℝ)) : 2 * D.q2 ≤ Fintype.card V :=
  D.sinkFree_q2_le_half_of_hasCovGe_half hSF (D.hasCovGe_of_hasHalfCovGe hcov)

/-! ### Independent Support Principle & Exit-Set KP-Cover to `HasQKLoadLe` Bridge -/

private lemma max_zero_add_sq_le (a d ε : ℝ) :
    (max (0 : ℝ) (a + ε * d)) ^ 2 ≤ (max (0 : ℝ) a + ε * d) ^ 2 := by
  by_cases h : a + ε * d ≤ 0
  · rw [max_eq_left h, zero_pow (by norm_num)]
    exact sq_nonneg _
  · have hpos : 0 < a + ε * d := lt_of_not_ge h
    rw [max_eq_right (le_of_lt hpos)]
    have hle : a ≤ max (0 : ℝ) a := le_max_right 0 a
    nlinarith

omit [Fintype V] in
/-- **Independent Support Principle (All `c ≥ 1 / 2`):**
If `F` is a nonempty family of independent sets and for every independent set `S` there is a
probability distribution on `F` with marginal load `≤ c` on `S`, then there exists a single global
distribution on `F` with marginal load `≤ c` on all of `V`. -/
theorem indep_support_principle [Finite V] (F : Finset (Finset V))
    (hF_ne : F.Nonempty) (hF_ind : ∀ Q ∈ F, D.IsIndep Q)
    {c : ℝ} (hc : (1 : ℝ) / 2 ≤ c)
    (htrace : ∀ S : Finset V, D.IsIndep S →
      ∃ ν : Finset V → ℝ, IsProbDist F ν ∧
        ∀ s ∈ S, ∑ Q ∈ F, (if s ∈ Q then ν Q else 0) ≤ c) :
    ∃ μ : Finset V → ℝ, IsProbDist F μ ∧
      ∀ v : V, ∑ Q ∈ F, (if v ∈ Q then μ Q else 0) ≤ c := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let ι := {Q : Finset V // Q ∈ F}
  let Δ : Set (ι → ℝ) := {μ | (∀ i : ι, 0 ≤ μ i) ∧ ∑ i : ι, μ i = 1}
  have hΔ_closed : IsClosed Δ := by
    have hEq : Δ = (⋂ i : ι, {μ : ι → ℝ | (0 : ℝ) ≤ μ i}) ∩
        {μ : ι → ℝ | ∑ i : ι, μ i = 1} := by ext μ; simp [Δ]
    rw [hEq]
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1) := fun μ hμ i _ =>
    ⟨hμ.1 i, (Finset.single_le_sum (fun j _ => hμ.1 j) (Finset.mem_univ i)).trans_eq hμ.2⟩
  have hΔ_comp : IsCompact Δ :=
    (isCompact_univ_pi fun _ : ι => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    rcases hF_ne with ⟨Q0, hQ0⟩
    refine ⟨fun i => if i = ⟨Q0, hQ0⟩ then 1 else 0, fun i => ?_, ?_⟩
    · dsimp only; split_ifs <;> norm_num
    · dsimp only
      rw [Finset.sum_ite_eq' Finset.univ (⟨Q0, hQ0⟩ : ι) (fun _ => (1 : ℝ))]
      simp
  let load (μ : ι → ℝ) (v : V) : ℝ := ∑ i : ι, if v ∈ i.1 then μ i else 0
  let obj (μ : ι → ℝ) : ℝ := ∑ v : V, (max (0 : ℝ) (load μ v - c)) ^ 2
  have hload_cont : ∀ v : V, Continuous (fun μ : ι → ℝ => load μ v) := fun v =>
    continuous_finsetSum _ fun i _ => by
      by_cases hv : v ∈ i.1 <;> [simpa [hv] using continuous_apply i;
        simpa [hv] using continuous_const]
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun v _ =>
      ((continuous_const.max ((hload_cont v).sub continuous_const)).pow 2)
  obtain ⟨μs, hμs_mem, hμs_min⟩ := hΔ_comp.exists_isMinOn hΔ_ne hobj_cont.continuousOn
  have hsum_attach : ∀ (μ : ι → ℝ) (v : V),
      ∑ Q ∈ F, (if v ∈ Q then (if hQ : Q ∈ F then μ ⟨Q, hQ⟩ else 0) else 0) = load μ v := by
    intro μ v; rw [← Finset.sum_attach F]
    exact Finset.sum_congr rfl fun i _ => by simp [i.2]
  by_cases hall : ∀ v : V, load μs v ≤ c
  · refine ⟨fun Q => if hQ : Q ∈ F then μs ⟨Q, hQ⟩ else 0, ⟨?_, ?_, ?_⟩, fun v => ?_⟩
    · intro Q hQ; simp only [hQ, ↓reduceDIte]; exact hμs_mem.1 ⟨Q, hQ⟩
    · intro Q hQ; simp [hQ]
    · rw [← Finset.sum_attach F]
      calc ∑ i ∈ F.attach, (if hQ : i.1 ∈ F then μs ⟨i.1, hQ⟩ else 0)
          = ∑ i : ι, μs i := Finset.sum_congr rfl fun i _ => by simp [i.2]
        _ = 1 := hμs_mem.2
    · rw [hsum_attach]; exact hall v
  exfalso
  push Not at hall
  rcases hall with ⟨v0, hv0⟩
  let w : V → ℝ := fun v => max (0 : ℝ) (load μs v - c)
  let S : Finset V := Finset.univ.filter fun v => c < load μs v
  have hw_pos : 0 < w v0 := lt_max_of_lt_right (by linarith)
  have hS_ind : D.IsIndep S := by
    intro u hu v hv hadj
    have hu_gt : c < load μs u := (Finset.mem_filter.mp hu).2
    have hv_gt : c < load μs v := (Finset.mem_filter.mp hv).2
    have hpair : ∀ i : ι,
        (if u ∈ i.1 then μs i else 0) + (if v ∈ i.1 then μs i else 0) ≤ μs i := fun i => by
      by_cases hui : u ∈ i.1
      · have hvi : v ∉ i.1 := fun h => hF_ind i.1 i.2 u hui v h hadj
        simp [hui, hvi]
      · by_cases hvi : v ∈ i.1
        · simp [hui, hvi]
        · simp [hui, hvi, hμs_mem.1 i]
    have hsum_uv : load μs u + load μs v ≤ 1 := by
      calc load μs u + load μs v
          = ∑ i : ι, ((if u ∈ i.1 then μs i else 0) + (if v ∈ i.1 then μs i else 0)) :=
              Finset.sum_add_distrib.symm
        _ ≤ ∑ i : ι, μs i := Finset.sum_le_sum fun i _ => hpair i
        _ = 1 := hμs_mem.2
    linarith
  obtain ⟨ν_ext, hν_prob, hν_le⟩ := htrace S hS_ind
  let ν : ι → ℝ := fun i => ν_ext i.1
  have hν_mem : ν ∈ Δ :=
    ⟨fun i => hν_prob.1 i.1 i.2, (Finset.sum_attach F ν_ext).trans hν_prob.2.2⟩
  have hν_load : ∀ s ∈ S, load ν s ≤ c := fun s hs => by
    rw [show load ν s = ∑ Q ∈ F, (if s ∈ Q then ν_ext Q else 0) from
      Finset.sum_attach F fun Q => if s ∈ Q then ν_ext Q else 0]
    exact hν_le s hs
  have hterm_ge : ∀ v : V, (w v) ^ 2 ≤ w v * (load μs v - load ν v) := fun v => by
    by_cases hvS : v ∈ S
    · have hgt : c < load μs v := (Finset.mem_filter.mp hvS).2
      have hw_eq : w v = load μs v - c := max_eq_right (by linarith)
      have hle : load ν v ≤ c := hν_load v hvS
      nlinarith
    · have hle : load μs v ≤ c := by
        have := Finset.mem_filter.not.mp hvS
        simp only [Finset.mem_univ, true_and, not_lt] at this
        exact this
      have hw0 : w v = 0 := max_eq_left (by linarith)
      simp [hw0]
  let δ : ℝ := ∑ v : V, w v * (load μs v - load ν v)
  let M : ℝ := ∑ v : V, (load ν v - load μs v) ^ 2
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hδ_pos : 0 < δ := by
    have hsq_pos : 0 < ∑ v : V, (w v) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨v0, Finset.mem_univ v0, by positivity⟩
    have hle : ∑ v : V, (w v) ^ 2 ≤ δ := Finset.sum_le_sum fun v _ => hterm_ge v
    linarith
  let ε : ℝ := min 1 (δ / (M + 1))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left 1 _
  have hε_bound : ε * M ≤ δ := by
    have h1 : ε * (M + 1) ≤ δ := (le_div_iff₀ (by linarith)).mp (min_le_right 1 _)
    nlinarith
  let με : ι → ℝ := fun i => (1 - ε) * μs i + ε * ν i
  have hμε_mem : με ∈ Δ := by
    refine ⟨fun i => by have := hμs_mem.1 i; have := hν_mem.1 i; nlinarith, ?_⟩
    calc ∑ i : ι, ((1 - ε) * μs i + ε * ν i)
        = (1 - ε) * ∑ i : ι, μs i + ε * ∑ i : ι, ν i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hμs_mem.2, hν_mem.2]; ring
  have hload_με : ∀ v : V, load με v = load μs v + ε * (load ν v - load μs v) := fun v => by
    have hlin : ∀ i : ι,
        (if v ∈ i.1 then (1 - ε) * μs i + ε * ν i else 0) =
        (1 - ε) * (if v ∈ i.1 then μs i else 0) + ε * (if v ∈ i.1 then ν i else 0) :=
      fun i => by split_ifs <;> ring
    dsimp only [load, με]
    rw [Finset.sum_congr rfl fun i _ => hlin i, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hobj_lt : obj με < obj μs := by
    have hsum_le : obj με ≤
        ∑ v : V, ((w v) ^ 2 + 2 * ε * w v * (load ν v - load μs v) +
          ε ^ 2 * (load ν v - load μs v) ^ 2) := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [hload_με v, show load μs v + ε * (load ν v - load μs v) - c =
        (load μs v - c) + ε * (load ν v - load μs v) by ring]
      calc (max (0 : ℝ) ((load μs v - c) + ε * (load ν v - load μs v))) ^ 2
          ≤ (w v + ε * (load ν v - load μs v)) ^ 2 := max_zero_add_sq_le _ _ _
        _ = (w v) ^ 2 + 2 * ε * w v * (load ν v - load μs v) +
              ε ^ 2 * (load ν v - load μs v) ^ 2 := by ring
    have hexpand : ∑ v : V, ((w v) ^ 2 + 2 * ε * w v * (load ν v - load μs v) +
          ε ^ 2 * (load ν v - load μs v) ^ 2) = obj μs - 2 * ε * δ + ε ^ 2 * M := by
      have hneg : ∑ v : V, 2 * ε * w v * (load ν v - load μs v) = -(2 * ε * δ) := by
        dsimp only [δ]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hneg, ← Finset.mul_sum]
      ring
    rw [hexpand] at hsum_le
    nlinarith
  exact not_lt_of_ge (hμs_min hμε_mem) hobj_lt

/-- **Exit-Set KP-Cover to `HasQKLoadLe` Bridge:**
On sink-free `D`, if every exit target image `S.image ex` of an independent set `S` admits a
kernel-perfect cover distribution at floor `κ ≤ 1 / 2`, then `D.HasQKLoadLe (1 - κ)`. -/
theorem kp_cover_exit_hasQKLoadLe (hsf : D.IsSinkFree) {κ : ℝ} (hκ : κ ≤ 1 / 2)
    (hcover : ∀ S : Finset V, D.IsIndep S → ∀ ex : V → V,
      (∀ v, D.adj v (ex v)) → D.HasKPCoverProb (S.image ex) κ) :
    D.HasQKLoadLe (1 - κ) := by
  classical
  have hne : D.qkFinset.Nonempty := by
    obtain ⟨Q, hQ⟩ := D.exists_quasiKernel
    exact ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩⟩
  refine D.indep_support_principle D.qkFinset hne
    (fun Q hQ => (Finset.mem_filter.1 hQ).2.1) (by linarith) fun S hS => ?_
  choose ex hex using hsf
  let T : Finset V := S.image ex
  have hdisj_ST : Disjoint S T := Finset.disjoint_left.2 fun s hs hT => by
    rcases Finset.mem_image.1 hT with ⟨s', hs', heq⟩
    exact hS s' hs' s hs (heq ▸ hex s')
  obtain ⟨ρ, hρ_prob, hρ_cov⟩ := hcover S hS ex hex
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hex_Q : ∀ K : Finset V, ∃ Q : Finset V, D.IsQuasiKernel Q ∧
      (K ∈ KP → Disjoint Q (D.inN K \ K)) := fun K => by
    by_cases hK : K ∈ KP
    · obtain ⟨Q, hQ, _, hdisj⟩ := D.exists_quasiKernel_absorbing_kp (Finset.mem_filter.1 hK).2
      exact ⟨Q, hQ, fun _ => hdisj⟩
    · obtain ⟨Q, hQ⟩ := D.exists_quasiKernel
      exact ⟨Q, hQ, fun h => (hK h).elim⟩
  choose Qof hQof_qk hQof_disj using hex_Q
  let ν : Finset V → ℝ := fun Q => ∑ K ∈ KP.filter (fun K => Qof K = Q), ρ K
  have hν_prob : IsProbDist D.qkFinset ν := by
    refine ⟨fun Q _ => Finset.sum_nonneg fun K hK => hρ_prob.1 K (Finset.filter_subset _ KP hK),
      fun Q hQ => ?_, ?_⟩
    · have hemp : KP.filter (fun K => Qof K = Q) = ∅ := by
        ext K; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hEq; exact hQ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq ▸ hQof_qk K⟩)
      simp [ν, hemp]
    · have hdisj : Set.PairwiseDisjoint (↑D.qkFinset : Set (Finset V))
          (fun Q => KP.filter fun K => Qof K = Q) := fun _ _ _ _ hne =>
        Finset.disjoint_left.2 fun _ h1 h2 =>
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      have hpart : D.qkFinset.biUnion (fun Q => KP.filter fun K => Qof K = Q) = KP := by
        ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hK, _⟩ => hK,
          fun hK => ⟨Qof K, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQof_qk K⟩, hK, rfl⟩⟩
      rw [← Finset.sum_biUnion hdisj, hpart, hρ_prob.2.2]
  refine ⟨ν, hν_prob, fun s hsS => ?_⟩
  have hload_eq : ∑ Q ∈ D.qkFinset, (if s ∈ Q then ν Q else 0) =
      ∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K := by
    rw [← Finset.sum_filter]
    have hdisj : Set.PairwiseDisjoint (↑(D.qkFinset.filter fun Q => s ∈ Q) : Set (Finset V))
        (fun Q => KP.filter fun K => Qof K = Q) := fun _ _ _ _ hne =>
      Finset.disjoint_left.2 fun _ h1 h2 =>
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hpart : (D.qkFinset.filter fun Q => s ∈ Q).biUnion
        (fun Q => KP.filter fun K => Qof K = Q) = KP.filter fun K => s ∈ Qof K := by
      ext K; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hsQ⟩, hK, hEq⟩ => ⟨hK, hEq.symm ▸ hsQ⟩,
        fun ⟨hK, hsQ⟩ =>
          ⟨Qof K, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hQof_qk K⟩, hsQ⟩, hK, rfl⟩⟩
    rw [← Finset.sum_biUnion hdisj, hpart]
  have hdisj_K : Disjoint (KP.filter fun K => s ∈ Qof K) (KP.filter fun K => ex s ∈ K) := by
    rw [Finset.disjoint_left]
    intro K h1 h2
    rcases Finset.mem_filter.1 h1 with ⟨hK, hsQ⟩
    have hexK : ex s ∈ K := (Finset.mem_filter.1 h2).2
    have hKT : K ⊆ T := Finset.mem_powerset.1 (Finset.mem_filter.1 hK).1
    have hs_notK : s ∉ K := fun h => Finset.disjoint_left.1 hdisj_ST hsS (hKT h)
    have hs_diff : s ∈ D.inN K \ K :=
      Finset.mem_sdiff.2 ⟨D.mem_inN.2 ⟨ex s, hexK, hex s⟩, hs_notK⟩
    exact Finset.disjoint_left.1 (hQof_disj K hK) hsQ hs_diff
  have hsum_le1 : (∑ K ∈ KP.filter (fun K => s ∈ Qof K), ρ K) +
      (∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K) ≤ 1 := by
    rw [← Finset.sum_union hdisj_K, ← hρ_prob.2.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset (Finset.filter_subset _ KP) (Finset.filter_subset _ KP))
      fun K hK _ => hρ_prob.1 K hK
  have hcov_s : κ ≤ ∑ K ∈ KP.filter (fun K => ex s ∈ K), ρ K := by
    rw [Finset.sum_filter]; exact hρ_cov (ex s) (Finset.mem_image_of_mem ex hsS)
  rw [hload_eq]; linarith

/-- Averaging a 2-QK probability distribution with marginal load `≤ θ` gives `(D.q2 : ℝ) ≤ θ * |V|`.
-/
theorem q2_le_of_hasQKLoadLe {θ : ℝ} (hdist : D.HasQKLoadLe θ) :
    (D.q2 : ℝ) ≤ θ * (Fintype.card V : ℝ) := by
  classical
  rcases hdist with ⟨μ, hprob, hload⟩
  have havg : ∑ Q ∈ D.qkFinset, μ Q * (Q.card : ℝ) ≤ θ * (Fintype.card V : ℝ) := by
    have hswap : ∑ Q ∈ D.qkFinset, μ Q * (Q.card : ℝ) =
        ∑ v : V, ∑ Q ∈ D.qkFinset, (if v ∈ Q then μ Q else 0) := by
      have hcard : ∀ Q : Finset V, μ Q * (Q.card : ℝ) =
          ∑ v : V, (if v ∈ Q then μ Q else 0) := fun Q => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl fun Q _ => hcard Q, Finset.sum_comm]
    rw [hswap]
    calc ∑ v : V, ∑ Q ∈ D.qkFinset, (if v ∈ Q then μ Q else 0)
        ≤ ∑ _v : V, θ := Finset.sum_le_sum fun v _ => hload v
      _ = θ * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hne : D.qkFinset.Nonempty := by
    obtain ⟨Q, hQ⟩ := D.exists_quasiKernel
    exact ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQ⟩⟩
  obtain ⟨Q₀, hQ₀, hmin⟩ := D.qkFinset.exists_min_image (fun Q => (Q.card : ℝ)) hne
  have hlow : (Q₀.card : ℝ) ≤ ∑ Q ∈ D.qkFinset, μ Q * (Q.card : ℝ) := by
    calc (Q₀.card : ℝ) = (∑ Q ∈ D.qkFinset, μ Q) * (Q₀.card : ℝ) := by rw [hprob.2.2, one_mul]
      _ = ∑ Q ∈ D.qkFinset, μ Q * (Q₀.card : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ Q ∈ D.qkFinset, μ Q * (Q.card : ℝ) :=
          Finset.sum_le_sum fun Q hQ => mul_le_mul_of_nonneg_left (hmin Q hQ) (hprob.1 Q hQ)
  have hq2_le : (D.q2 : ℝ) ≤ (Q₀.card : ℝ) := by
    exact_mod_cast D.q2_le_of_isQuasiKernel (Finset.mem_filter.1 hQ₀).2
  exact hq2_le.trans (hlow.trans havg)

end FiniteDefs

end Digraph

section Section1Axioms

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.hasCovGe_of_hasHalfCovGe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.hasCovGe_of_hasHalfCovGe

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.hasHalfCovGe_half_of_isKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.hasHalfCovGe_half_of_isKernel

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.exists_quasiKernelOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.exists_quasiKernelOn

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.exists_quasiKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.exists_quasiKernel

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.exists_quasiKernel_absorbing_kp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.exists_quasiKernel_absorbing_kp

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.exists_kernelOn_of_asym_isAcyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.exists_kernelOn_of_asym_isAcyclic

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.isKernelPerfect_of_asym_isAcyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.isKernelPerfect_of_asym_isAcyclic

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.sinkFree_q2_le_half_of_hasCovGe_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.sinkFree_q2_le_half_of_hasCovGe_half

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.sinkFree_q2_le_half_of_hasHalfCovGe_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.sinkFree_q2_le_half_of_hasHalfCovGe_half

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.indep_support_principle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.indep_support_principle

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.kp_cover_exit_hasQKLoadLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.kp_cover_exit_hasQKLoadLe

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.Digraph.q2_le_of_hasQKLoadLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Digraph.q2_le_of_hasQKLoadLe

end Section1Axioms

/-! ## Section 2: Theorem 1.1 — Half-Integral Scarf Edge-Kernel Reduction & Full Richardson -/

section HalfIntegralScarfReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- **Minimal Private-Predecessor Trimming Lemma (`exists_minimal_absorbing_trim`):**
Given `R ⊆ N⁻(K₁)`, there exists an inclusion-minimal absorbing subset `K₁' ⊆ K₁` with
`R ⊆ N⁻(K₁')` and `|K₁'| ≤ min |K₁| |R|` (hence `2 * |K₁'| ≤ |K₁| + |R|`). -/
theorem exists_minimal_absorbing_trim (D : Digraph V) {K₁ R : Finset V}
    (habs : R ⊆ D.inN K₁) :
    ∃ K₁' : Finset V, K₁' ⊆ K₁ ∧ R ⊆ D.inN K₁' ∧
      K₁'.card ≤ min K₁.card R.card ∧ 2 * K₁'.card ≤ K₁.card + R.card := by
  classical
  let cands : Finset (Finset V) := K₁.powerset.filter fun S => R ⊆ D.inN S
  have hcands_ne : cands.Nonempty :=
    ⟨K₁, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, habs⟩⟩
  obtain ⟨K₁', hK₁'_mem, hK₁'_min⟩ := cands.exists_min_image Finset.card hcands_ne
  have hK₁'_sub : K₁' ⊆ K₁ := Finset.mem_powerset.1 (Finset.mem_filter.1 hK₁'_mem).1
  have hK₁'_abs : R ⊆ D.inN K₁' := (Finset.mem_filter.1 hK₁'_mem).2
  have hpriv : ∀ k ∈ K₁', ∃ r ∈ R, D.adj r k ∧ r ∉ D.inN (K₁'.erase k) := by
    intro k hk
    have hnot : ¬ (R ⊆ D.inN (K₁'.erase k)) := by
      intro hsub
      have hmem : K₁'.erase k ∈ cands := Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 ((Finset.erase_subset k K₁').trans hK₁'_sub), hsub⟩
      have hle := hK₁'_min (K₁'.erase k) hmem
      have hlt := Finset.card_erase_lt_of_mem hk
      omega
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨r, hrR, hr_not⟩
    rcases D.mem_inN.1 (hK₁'_abs hrR) with ⟨k', hk', hrk'⟩
    have hk'eq : k' = k := by
      by_contra hne
      exact hr_not (D.mem_inN.2 ⟨k', Finset.mem_erase.2 ⟨hne, hk'⟩, hrk'⟩)
    exact ⟨r, hrR, hk'eq ▸ hrk', hr_not⟩
  have hpriv_all : ∀ k : V, ∃ r : V, k ∈ K₁' → r ∈ R ∧ D.adj r k ∧ r ∉ D.inN (K₁'.erase k) :=
    fun k => by
      by_cases hk : k ∈ K₁'
      · obtain ⟨r, hr⟩ := hpriv k hk; exact ⟨r, fun _ => hr⟩
      · exact ⟨k, fun h => (hk h).elim⟩
  choose priv hpriv_spec using hpriv_all
  have hcard_le_R : K₁'.card ≤ R.card := by
    refine Finset.card_le_card_of_injOn priv (fun k hk => (hpriv_spec k hk).1) ?_
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hne
    have h2 := hpriv_spec k₂ hk₂
    have hk₂_er : k₂ ∈ K₁'.erase k₁ := Finset.mem_erase.2 ⟨Ne.symm hne, hk₂⟩
    exact (hpriv_spec k₁ hk₁).2.2 (D.mem_inN.2 ⟨k₂, hk₂_er, heq ▸ h2.2.1⟩)
  have hcard_le_K₁ : K₁'.card ≤ K₁.card := Finset.card_le_card hK₁'_sub
  exact ⟨K₁', hK₁'_sub, hK₁'_abs, le_min hcard_le_K₁ hcard_le_R, by omega⟩

/-- **Exact Hall / Fractional-Perfect-Matching No-Trimming Criterion:**
If `G(D)` admits a fractional perfect matching `y`, then any independent `K₁` having no arcs in
either direction to `H` satisfies raw `|K₁| ≤ |R|` without trimming. -/
theorem hall_no_trim_of_fractional_perfect_matching (D : Digraph V)
    {K₁ H R : Finset V} (hcov : K₁ ∪ H ∪ R = Finset.univ)
    (hK₁_ind : D.IsIndep K₁) (hno : ∀ u ∈ K₁, ∀ v ∈ H, ¬ D.adj u v ∧ ¬ D.adj v u)
    {y : V → V → ℝ} (hy_nonneg : ∀ u v, 0 ≤ y u v) (hy_symm : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, 0 < y u v → D.undirAdj u v)
    (hy_sum : ∀ v : V, ∑ u : V, y v u = 1) :
    K₁.card ≤ R.card := by
  have hzero_out : ∀ u ∈ K₁, ∀ v : V, v ∉ R → y u v = 0 := by
    intro u hu v hvR
    by_contra hne
    have hpos : 0 < y u v := lt_of_le_of_ne (hy_nonneg u v) (Ne.symm hne)
    have hadj : D.adj u v ∨ D.adj v u := hy_supp u v hpos
    have hv_univ : v ∈ K₁ ∪ H ∪ R := hcov.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.1 hv_univ with hvKH | hvR'
    · rcases Finset.mem_union.1 hvKH with hvK₁ | hvH
      · exact hadj.elim (hK₁_ind u hu v hvK₁) (hK₁_ind v hvK₁ u hu)
      · exact hadj.elim (hno u hu v hvH).1 (hno u hu v hvH).2
    · exact hvR hvR'
  have hsum_K₁ : (K₁.card : ℝ) = ∑ u ∈ K₁, ∑ v ∈ R, y u v := by
    have h1 : ∀ u ∈ K₁, ∑ v ∈ R, y u v = (1 : ℝ) := fun u hu => by
      rw [Finset.sum_subset (Finset.subset_univ R) fun v _ hvR => hzero_out u hu v hvR]
      exact hy_sum u
    rw [Finset.sum_congr rfl h1]
    simp
  have hle_R : ∑ u ∈ K₁, ∑ v ∈ R, y u v ≤ (R.card : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ v ∈ R, ∑ u ∈ K₁, y u v
        = ∑ v ∈ R, ∑ u ∈ K₁, y v u :=
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hy_symm u v
      _ ≤ ∑ v ∈ R, ∑ u : V, y v u :=
            Finset.sum_le_sum fun v _ =>
              Finset.sum_le_univ_sum_of_nonneg fun u => hy_nonneg v u
      _ = ∑ _v ∈ R, (1 : ℝ) := Finset.sum_congr rfl fun v _ => hy_sum v
      _ = (R.card : ℝ) := by simp
  have hreal : (K₁.card : ℝ) ≤ (R.card : ℝ) := hsum_K₁.le.trans hle_R
  exact_mod_cast hreal

/-! ### Full Richardson's Theorem (1953, Arbitrary Digons, Non-Bipartite, Non-TU) -/

/-- Directed walk of exact length `k` inside `S`. -/
def Digraph.WalkOn {W : Type*} (D : Digraph W) (S : Finset W) : ℕ → W → W → Prop
  | 0, u, v => u ∈ S ∧ u = v
  | k + 1, u, v => u ∈ S ∧ ∃ w ∈ S, D.adj u w ∧ D.WalkOn S k w v

omit [Fintype V] [DecidableEq V] in
private lemma walkOn_trans {D : Digraph V} {S : Finset V} :
    ∀ {k₁ k₂ : ℕ} {u v w : V},
      D.WalkOn S k₁ u v → D.WalkOn S k₂ v w → D.WalkOn S (k₁ + k₂) u w
  | 0, _, _, _, _, ⟨_, rfl⟩, h2 => by simpa using h2
  | k₁ + 1, k₂, u, v, w, ⟨hu, x, hx, hux, hrest⟩, h2 => by
      have hrec := walkOn_trans hrest h2
      rw [Nat.succ_add]
      exact ⟨hu, x, hx, hux, hrec⟩

omit [Fintype V] [DecidableEq V] in
private lemma walkOn_of_reachesOn {D : Digraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (h : D.ReachesOn S u v) : ∃ k : ℕ, D.WalkOn S k u v := by
  induction h with
  | refl => exact ⟨0, hu, rfl⟩
  | @tail b c _ hstep ih =>
    obtain ⟨k, hk⟩ := ih
    rcases hstep with ⟨hb, hc, hbc⟩
    exact ⟨k + 1, walkOn_trans hk ⟨hb, c, hc, hbc, hc, rfl⟩⟩

omit [Fintype V] [DecidableEq V] in
private lemma walkOn_to_fn {D : Digraph V} {S : Finset V} :
    ∀ {k : ℕ} {u v : V}, D.WalkOn S k u v →
      ∃ w : Fin (k + 1) → V, w 0 = u ∧ w ⟨k, Nat.lt_succ_self k⟩ = v ∧
        (∀ i, w i ∈ S) ∧
        ∀ i : Fin k, D.adj (w ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (w ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
  | 0, u, v, ⟨hu, huv⟩ =>
    ⟨fun _ => u, rfl, huv, fun _ => hu, fun i => (Nat.not_lt_zero _ i.2).elim⟩
  | k + 1, u, v, ⟨hu, x, _, hux, hrest⟩ => by
    obtain ⟨w, hw0, hwk, hwS, hwadj⟩ := walkOn_to_fn hrest
    refine ⟨fun i => if h0 : i.1 = 0 then u else w ⟨i.1 - 1, by omega⟩, by simp, ?_, ?_, ?_⟩
    · simp [hwk]
    · intro i
      by_cases h0 : i.1 = 0
      · simp [h0, hu]
      · simp [h0, hwS]
    · intro i
      have hi_lt : i.1 < k + 1 := i.2
      by_cases h0 : i.1 = 0
      · simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have hz : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := Fin.ext rfl
        rw [hz, hw0]
        exact hux
      · have hne1 : i.1 + 1 ≠ 0 := by omega
        have hi_sub : i.1 - 1 < k := by omega
        simp only [h0, hne1, ↓reduceDIte]
        have heq1 : (⟨i.1 - 1, by omega⟩ : Fin (k + 1)) =
            ⟨(⟨i.1 - 1, hi_sub⟩ : Fin k).1, Nat.lt_succ_of_lt hi_sub⟩ := rfl
        have heq2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin (k + 1)) =
            ⟨(⟨i.1 - 1, hi_sub⟩ : Fin k).1 + 1, Nat.succ_lt_succ hi_sub⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq1, heq2]
        exact hwadj ⟨i.1 - 1, hi_sub⟩

omit [Fintype V] [DecidableEq V] in
private lemma exists_oddDirectedCycle_of_odd_closed_fn {D : Digraph V} {S : Finset V} :
    ∀ k : ℕ, k % 2 = 1 →
      ∀ c : Fin k → V, (∀ i, c i ∈ S) →
        (∀ i : Fin k, D.adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) →
        D.HasOddDirectedCycleOn S := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk_odd c hcS hc_adj
    have hk_pos : 0 < k := by omega
    by_cases hinj : Function.Injective c
    · have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        have hstep := hc_adj ⟨0, hk_pos⟩
        have hmod : (0 + 1) % k = 0 := by rw [hk1]
        have hidx : (⟨(0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ := Fin.ext hmod
        rw [hidx] at hstep
        exact D.loopless _ hstep
      let C : List V := (List.finRange k).map c
      have hC_len : C.length = k := by simp [C]
      have hC_nodup : C.Nodup :=
        (List.nodup_map_iff_inj_on (List.nodup_finRange k)).2 fun i _ j _ h => hinj h
      refine ⟨C, ?_, ⟨hC_nodup, by omega, ?_⟩, by omega⟩
      · intro v hv
        rcases List.mem_map.1 hv with ⟨i, _, rfl⟩
        exact hcS i
      · intro i
        have hget : ∀ (m : ℕ) (hm : m < C.length),
            C.get ⟨m, hm⟩ = c ⟨m, by omega⟩ := fun m hm => by simp [C]
        rw [hget i.1 i.2, hget ((i.1 + 1) % C.length) (Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))]
        have hmod : (i.1 + 1) % C.length = (i.1 + 1) % k := congrArg ((i.1 + 1) % ·) hC_len
        have hlt_k : (i.1 + 1) % C.length < k := by rw [hmod]; exact Nat.mod_lt _ hk_pos
        have hfin : (⟨(i.1 + 1) % C.length, hlt_k⟩ : Fin k) =
            ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hmod
        have hi_lt : i.1 < k := by rw [← hC_len]; exact i.2
        have hstep := hc_adj ⟨i.1, hi_lt⟩
        rw [← hfin] at hstep
        exact hstep
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨a, b, hcab, hab⟩
      have hpair : ∃ p q : Fin k, p.1 < q.1 ∧ c p = c q := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
        · exact ⟨a, b, hlt, hcab⟩
        · exact ⟨b, a, hgt, hcab.symm⟩
      rcases hpair with ⟨p, q, hpq, hcpq⟩
      let L₁ : ℕ := q.1 - p.1
      let L₂ : ℕ := k - L₁
      have hL₁_lt : L₁ < k := by have := q.2; omega
      have hL₂_lt : L₂ < k := by omega
      by_cases h1 : L₁ % 2 = 1
      · let c₁ : Fin L₁ → V := fun i => c ⟨p.1 + i.1, by omega⟩
        refine ih L₁ hL₁_lt h1 c₁ (fun i => hcS _) fun i => ?_
        by_cases hlast : i.1 + 1 < L₁
        · have hmod : (i.1 + 1) % L₁ = i.1 + 1 := Nat.mod_eq_of_lt hlast
          have hidx : (⟨(i.1 + 1) % L₁, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin L₁) =
              ⟨i.1 + 1, hlast⟩ := Fin.ext hmod
          rw [hidx]
          dsimp only [c₁]
          have hstep := hc_adj ⟨p.1 + i.1, by omega⟩
          have hm : (p.1 + i.1 + 1) % k = p.1 + (i.1 + 1) :=
            Nat.mod_eq_of_lt (by have := q.2; omega)
          have hf : (⟨(p.1 + i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨p.1 + (i.1 + 1), by omega⟩ := Fin.ext hm
          rwa [hf] at hstep
        · have heq : i.1 + 1 = L₁ := by omega
          have hmod : (i.1 + 1) % L₁ = 0 := by rw [heq, Nat.mod_self]
          have hidx : (⟨(i.1 + 1) % L₁, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin L₁) =
              ⟨0, by omega⟩ := Fin.ext hmod
          rw [hidx]
          dsimp only [c₁]
          have hstep := hc_adj ⟨p.1 + i.1, by omega⟩
          have hm : (p.1 + i.1 + 1) % k = q.1 := by
            have : p.1 + i.1 + 1 = q.1 := by omega
            rw [this, Nat.mod_eq_of_lt q.2]
          have hf : (⟨(p.1 + i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = q := Fin.ext hm
          rw [hf, ← hcpq] at hstep
          have hp0 : (⟨p.1 + 0, by omega⟩ : Fin k) = p := Fin.ext (by simp)
          rwa [hp0]
      · have h2 : L₂ % 2 = 1 := by omega
        let c₂ : Fin L₂ → V := fun i => c ⟨(q.1 + i.1) % k, Nat.mod_lt _ hk_pos⟩
        refine ih L₂ hL₂_lt h2 c₂ (fun i => hcS _) fun i => ?_
        by_cases hlast : i.1 + 1 < L₂
        · have hmod : (i.1 + 1) % L₂ = i.1 + 1 := Nat.mod_eq_of_lt hlast
          have hidx : (⟨(i.1 + 1) % L₂, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin L₂) =
              ⟨i.1 + 1, hlast⟩ := Fin.ext hmod
          rw [hidx]
          dsimp only [c₂]
          have hstep := hc_adj ⟨(q.1 + i.1) % k, Nat.mod_lt _ hk_pos⟩
          have hm : ((q.1 + i.1) % k + 1) % k = (q.1 + (i.1 + 1)) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hf : (⟨((q.1 + i.1) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨(q.1 + (i.1 + 1)) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext hm
          rwa [hf] at hstep
        · have heq : i.1 + 1 = L₂ := by omega
          have hmod : (i.1 + 1) % L₂ = 0 := by rw [heq, Nat.mod_self]
          have hidx : (⟨(i.1 + 1) % L₂, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin L₂) =
              ⟨0, by omega⟩ := Fin.ext hmod
          rw [hidx]
          dsimp only [c₂]
          have hstep := hc_adj ⟨(q.1 + i.1) % k, Nat.mod_lt _ hk_pos⟩
          have hm : ((q.1 + i.1) % k + 1) % k = p.1 := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum : q.1 + i.1 + 1 = k + p.1 := by omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt p.2]
          have hf : (⟨((q.1 + i.1) % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = p :=
            Fin.ext hm
          rw [hf, hcpq] at hstep
          have hq0 : (⟨(q.1 + 0) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = q :=
            Fin.ext (by simp [Nat.mod_eq_of_lt q.2])
          rwa [hq0]

omit [Fintype V] [DecidableEq V] in
private lemma exists_oddDirectedCycle_of_odd_walk {D : Digraph V} {S : Finset V} {k : ℕ} {v : V}
    (hk : k % 2 = 1) (hw : D.WalkOn S k v v) : D.HasOddDirectedCycleOn S := by
  have hk_pos : 0 < k := by omega
  obtain ⟨w, hw0, hwk, hwS, hwadj⟩ := walkOn_to_fn hw
  let c : Fin k → V := fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩
  refine exists_oddDirectedCycle_of_odd_closed_fn k hk c (fun i => hwS _) fun i => ?_
  by_cases hlast : i.1 + 1 < k
  · have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlast
    have hidx : (⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin k) =
        ⟨i.1 + 1, hlast⟩ := Fin.ext hmod
    rw [hidx]
    exact hwadj i
  · have heq : i.1 + 1 = k := by omega
    have hmod : (i.1 + 1) % k = 0 := by rw [heq, Nat.mod_self]
    have hidx : (⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩ : Fin k) =
        ⟨0, hk_pos⟩ := Fin.ext hmod
    rw [hidx]
    dsimp only [c]
    have hstep := hwadj i
    have hfin : (⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
      Fin.ext heq
    rw [hfin, hwk, ← hw0] at hstep
    exact hstep

/-- **Full Richardson's Theorem (1953, Arbitrary Digons, Non-Bipartite, Non-TU):**
Every induced subset `S` containing no directed odd cycle admits an exact 1-kernel. -/
theorem exists_kernelOn_of_no_oddDirectedCycle (D : Digraph V) (S : Finset V)
    (hno : ¬ D.HasOddDirectedCycleOn S) : ∃ K : Finset V, D.IsKernelOn S K := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hne : S.Nonempty
    · let reach : V → Finset V := fun u => S.filter fun v => D.ReachesOn S u v
      obtain ⟨r, hrS, hr_min⟩ := S.exists_min_image (fun u => (reach u).card) hne
      let C : Finset V := reach r
      have hrC : r ∈ C := Finset.mem_filter.2 ⟨hrS, Relation.ReflTransGen.refl⟩
      have hCS : C ⊆ S := Finset.filter_subset _ S
      have hC_out : ∀ u ∈ C, ∀ v ∈ S, D.adj u v → v ∈ C := fun u hu v hv huv =>
        Finset.mem_filter.2 ⟨hv, (Finset.mem_filter.1 hu).2.tail ⟨hCS hu, hv, huv⟩⟩
      have hC_sc : ∀ u ∈ C, D.ReachesOn C u r ∧ D.ReachesOn C r u := by
        intro u hu
        have hsub : reach u ⊆ C := fun v hv =>
          Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hv).1,
            (Finset.mem_filter.1 hu).2.trans (Finset.mem_filter.1 hv).2⟩
        have heq : reach u = C :=
          Finset.eq_of_subset_of_card_le hsub (hr_min u (hCS hu))
        have hur_S : D.ReachesOn S u r := (Finset.mem_filter.1 (heq.symm ▸ hrC)).2
        have hru_S : D.ReachesOn S r u := (Finset.mem_filter.1 hu).2
        have hlift : ∀ {a b : V}, a ∈ C → D.ReachesOn S a b → D.ReachesOn C a b := by
          intro a b ha hab
          induction hab with
          | refl => exact Relation.ReflTransGen.refl
          | @tail x y hax hxy ih' =>
            have hxC : x ∈ C := Finset.mem_filter.2 ⟨hxy.1, (Finset.mem_filter.1 ha).2.trans hax⟩
            have hyC : y ∈ C := hC_out x hxC y hxy.2.1 hxy.2.2
            exact ih'.tail ⟨hxC, hyC, hxy.2.2⟩
        exact ⟨hlift hu hur_S, hlift hrC hru_S⟩
      have hno_C : ¬ D.HasOddDirectedCycleOn C := fun ⟨L, hLC, hL, hodd⟩ =>
        hno ⟨L, fun v hv => hCS (hLC v hv), hL, hodd⟩
      let A : Finset V := C.filter fun u => ∃ k : ℕ, k % 2 = 0 ∧ D.WalkOn C k r u
      let B : Finset V := C \ A
      have hrA : r ∈ A := Finset.mem_filter.2 ⟨hrC, 0, by simp, hrC, rfl⟩
      have hAC : A ⊆ C := Finset.filter_subset _ C
      have hA_ind : D.IsIndep A := by
        intro u hu v hv huv
        obtain ⟨k₁, hk₁, hw₁⟩ := (Finset.mem_filter.1 hu).2
        obtain ⟨k₂, hk₂, hw₂⟩ := (Finset.mem_filter.1 hv).2
        obtain ⟨m, hwm⟩ := walkOn_of_reachesOn (hAC hv) (hC_sc v (hAC hv)).1
        have hc1 : D.WalkOn C (k₂ + m) r r := walkOn_trans hw₂ hwm
        have hc2 : D.WalkOn C (k₁ + (m + 1)) r r :=
          walkOn_trans hw₁ ⟨hAC hu, v, hAC hv, huv, hwm⟩
        by_cases hm : m % 2 = 0
        · exact hno_C (exists_oddDirectedCycle_of_odd_walk (by omega) hc2)
        · exact hno_C (exists_oddDirectedCycle_of_odd_walk (by omega) hc1)
      have hB_odd : ∀ u ∈ B, ∃ k : ℕ, k % 2 = 1 ∧ D.WalkOn C k r u := by
        intro u hu
        have huC : u ∈ C := (Finset.mem_sdiff.1 hu).1
        have huA : u ∉ A := (Finset.mem_sdiff.1 hu).2
        obtain ⟨k, hwk⟩ := walkOn_of_reachesOn hrC (hC_sc u huC).2
        refine ⟨k, ?_, hwk⟩
        by_contra hnot
        exact huA (Finset.mem_filter.2 ⟨huC, k, by omega, hwk⟩)
      have hB_ind : D.IsIndep B := by
        intro u hu v hv huv
        obtain ⟨k₁, hk₁, hw₁⟩ := hB_odd u hu
        obtain ⟨k₂, hk₂, hw₂⟩ := hB_odd v hv
        have hvC : v ∈ C := (Finset.mem_sdiff.1 hv).1
        have huC : u ∈ C := (Finset.mem_sdiff.1 hu).1
        obtain ⟨m, hwm⟩ := walkOn_of_reachesOn hvC (hC_sc v hvC).1
        have hc1 : D.WalkOn C (k₂ + m) r r := walkOn_trans hw₂ hwm
        have hc2 : D.WalkOn C (k₁ + (m + 1)) r r := walkOn_trans hw₁ ⟨huC, v, hvC, huv, hwm⟩
        by_cases hm : m % 2 = 0
        · exact hno_C (exists_oddDirectedCycle_of_odd_walk (by omega) hc1)
        · exact hno_C (exists_oddDirectedCycle_of_odd_walk (by omega) hc2)
      have hC_sub_clA : C ⊆ D.closedIn A := by
        intro u huC
        by_cases huA : u ∈ A
        · exact D.subset_closedIn A huA
        · have huB : u ∈ B := Finset.mem_sdiff.2 ⟨huC, huA⟩
          have hur_ne : u ≠ r := fun h => huA (h ▸ hrA)
          have hreach := (hC_sc u huC).1
          rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨b, hab, _⟩
          · exact (hur_ne rfl).elim
          · have hbC : b ∈ C := hab.2.1
            have hbA : b ∈ A := by
              by_contra hbnot
              exact hB_ind u huB b (Finset.mem_sdiff.2 ⟨hbC, hbnot⟩) hab.2.2
            exact D.mem_closedIn.2 (Or.inr ⟨b, hbA, hab.2.2⟩)
      let S' : Finset V := S \ D.closedIn A
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hr_not : r ∉ S' := fun h =>
        (Finset.mem_sdiff.1 h).2 (D.subset_closedIn A hrA)
      have hcard_lt : S'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hS'_sub, fun heq => hr_not (heq ▸ hrS)⟩)
      have hno' : ¬ D.HasOddDirectedCycleOn S' := fun ⟨L, hLS', hL, hodd⟩ =>
        hno ⟨L, fun v hv => hS'_sub (hLS' v hv), hL, hodd⟩
      obtain ⟨K', hK'_sub, hK'_ind, hK'_abs⟩ := ih S'.card hcard_lt S' hno' rfl
      refine ⟨A ∪ K', Finset.union_subset (hAC.trans hCS) (hK'_sub.trans hS'_sub), ?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_union.1 hu with huA | huK'
        · rcases Finset.mem_union.1 hv with hvA | hvK'
          · exact hA_ind u huA v hvA huv
          · have hvS' := hK'_sub hvK'
            exact (Finset.mem_sdiff.1 hvS').2 (hC_sub_clA (hC_out u (hAC huA) v (hS'_sub hvS') huv))
        · rcases Finset.mem_union.1 hv with hvA | hvK'
          · exact (Finset.mem_sdiff.1 (hK'_sub huK')).2 (D.mem_closedIn.2 (Or.inr ⟨v, hvA, huv⟩))
          · exact hK'_ind u huK' v hvK' huv
      · intro z hzS
        by_cases hz : z ∈ D.closedIn A
        · exact D.closedIn_mono Finset.subset_union_left hz
        · exact D.closedIn_mono Finset.subset_union_right (hK'_abs (Finset.mem_sdiff.2 ⟨hzS, hz⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.rfl, D.isIndep_empty, Finset.empty_subset _⟩

/-- Every subset containing no directed odd cycle is hereditarily kernel-perfect (Richardson 1953).
-/
theorem isKernelPerfect_of_no_oddDirectedCycle (D : Digraph V) (T : Finset V)
    (hno : ¬ D.HasOddDirectedCycleOn T) : D.IsKernelPerfect T :=
  fun U hUT => exists_kernelOn_of_no_oddDirectedCycle D U fun ⟨C, hCU, hC, hodd⟩ =>
    hno ⟨C, fun v hv => hUT (hCU v hv), hC, hodd⟩

/-- **Full Richardson's Theorem (Global Corollary):**
If `D` has no odd directed cycle (allowing arbitrary digons, even cycles, and non-bipartite
cliques), then `D` admits an exact 1-kernel, `HasHalfCovGe (1 / 2)`, `HasCovGe (1 / 2)`,
and (when sink-free) `2 * q₂(D) ≤ |V|`. -/
theorem full_richardson_theorem (D : Digraph V)
    (hno : ¬ D.HasOddDirectedCycleOn Finset.univ) :
    (∃ K : Finset V, D.IsKernel K) ∧ D.HasHalfCovGe (1 / 2 : ℝ) ∧ D.HasCovGe (1 / 2 : ℝ) ∧
      (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  obtain ⟨K, _, hK_ind, hK_abs⟩ := exists_kernelOn_of_no_oddDirectedCycle D Finset.univ hno
  have hK : D.IsKernel K :=
    ⟨hK_ind, Finset.eq_univ_iff_forall.2 fun v => hK_abs (Finset.mem_univ v)⟩
  have hhalf : D.HasHalfCovGe (1 / 2 : ℝ) := D.hasHalfCovGe_half_of_isKernel hK
  have hcov : D.HasCovGe (1 / 2 : ℝ) := D.hasCovGe_of_hasHalfCovGe hhalf
  exact ⟨⟨K, hK⟩, hhalf, hcov, fun hsf => D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov⟩

/-! ### Half-Integral Edge-Kernel Lifting, Pure Scarf Core, & Odd-Unicyclic In-Forest -/

/-- A half-integral edge-kernel decomposition `V = K₁ ⊔ H ⊔ R` (`x = 1_{K₁} + (1/2) 1_H`). -/
def Digraph.IsHalfIntegralEdgeKernel (D : Digraph V) (K₁ H R : Finset V) : Prop :=
  K₁ ∪ H ∪ R = Finset.univ ∧ Disjoint K₁ H ∧ Disjoint K₁ R ∧ Disjoint H R ∧
  D.IsIndep K₁ ∧ (∀ u ∈ K₁, ∀ v ∈ H, ¬ D.adj u v ∧ ¬ D.adj v u) ∧
  R ⊆ D.inN K₁ ∧ ∀ u ∈ H, ∃ v ∈ H, D.adj u v

/-- A pure Scarf `1/2`-core `H ⊆ V`: every vertex of `H` reaches an odd directed cycle inside `H`.
-/
def Digraph.IsPureScarfCore (D : Digraph V) (H : Finset V) : Prop :=
  ∀ u ∈ H, ∃ C : List V, (∀ v ∈ C, v ∈ H) ∧ D.IsDirectedCycle C ∧ C.length % 2 = 1 ∧
    ∃ c ∈ C, D.ReachesOn H u c

/-- Spanning functional odd-unicyclic in-forest on `H`: a map `f : H → H` along arcs of `D[H]`
with zero digons whose every forward orbit enters a simple directed odd cycle of length `≥ 3`. -/
def Digraph.HasSpanningOddUnicyclicForest (D : Digraph V) (H : Finset V) : Prop :=
  ∃ f : V → V,
    (∀ u ∈ H, f u ∈ H ∧ D.adj u (f u)) ∧
    (∀ a ∈ H, ∀ b ∈ H, f a = b → f b ≠ a) ∧
    ∀ u ∈ H, ∃ k t : ℕ, t % 2 = 1 ∧ 3 ≤ t ∧
      (∀ i < t, ∀ j < t, i ≠ j → f^[k + i] u ≠ f^[k + j] u) ∧
      f^[k + t] u = f^[k] u

/-- **Universal Half-Integral Edge-Kernel Lifting (`halfIntegral_es_lifting`):**
From ANY half-integral edge-kernel partition `V = K₁ ⊔ H ⊔ R`:
1. On sink-free `D`, minimal private-predecessor trimming lifts every 2-QK `Q_H` of `D[H]` to a
   2-QK `Q` of `D` with `|Q| ≤ min |K₁| |R| + |Q_H|` and `2 * |Q| ≤ |K₁| + |R| + 2 * |Q_H|`.
2. Unconditionally (even WITH sinks), `HasCovGe θ` on `D[H]` lifts to `D.HasCovGe θ` for `θ ≤ 1`.
3. Unconditionally (even WITH sinks), `HasHalfCovGe θ` on `D[H]` lifts to `D.HasHalfCovGe θ`
   for `θ ≤ 1 / 2`. -/
theorem halfIntegral_es_lifting (D : Digraph V) {K₁ H R : Finset V}
    (hker : D.IsHalfIntegralEdgeKernel K₁ H R) :
    (D.IsSinkFree → ∀ Q_H : Finset V, D.IsQuasiKernelOn H Q_H →
      ∃ Q : Finset V, D.IsQuasiKernel Q ∧
        Q.card ≤ min K₁.card R.card + Q_H.card ∧
        2 * Q.card ≤ K₁.card + R.card + 2 * Q_H.card) ∧
    (∀ θ : ℝ, θ ≤ 1 →
      (∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
        ∃ Q_H : Finset V, D.IsQuasiKernelOn H Q_H ∧
          θ * ∑ v ∈ H, f v ≤ ∑ v ∈ D.closedInOn H Q_H, f v) →
      D.HasCovGe θ) ∧
    (∀ θ : ℝ, θ ≤ 1 / 2 →
      (∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
        ∃ Q_H : Finset V, D.IsQuasiKernelOn H Q_H ∧
          θ * ∑ v ∈ H, f v ≤
            (∑ v ∈ H ∩ (D.inN Q_H \ Q_H), f v) + (1 / 2 : ℝ) * ∑ v ∈ Q_H, f v) →
      D.HasHalfCovGe θ) := by
  classical
  rcases hker with ⟨hcov, hdisj_KH, hdisj_KR, hdisj_HR, hK₁_ind, hno_KH, hR_abs, _⟩
  have hQ_ind_lift : ∀ {S Q_H : Finset V}, S ⊆ K₁ → Q_H ⊆ H → D.IsIndep Q_H →
      D.IsIndep (S ∪ Q_H) := by
    intro S Q_H hSK₁ hQH hQH_ind u hu v hv huv
    rcases Finset.mem_union.1 hu with huS | huQ
    · rcases Finset.mem_union.1 hv with hvS | hvQ
      · exact hK₁_ind u (hSK₁ huS) v (hSK₁ hvS) huv
      · exact (hno_KH u (hSK₁ huS) v (hQH hvQ)).1 huv
    · rcases Finset.mem_union.1 hv with hvS | hvQ
      · exact (hno_KH v (hSK₁ hvS) u (hQH huQ)).2 huv
      · exact hQH_ind u huQ v hvQ huv
  have hH_reach : ∀ {S Q_H : Finset V}, D.IsQuasiKernelOn H Q_H →
      H ⊆ D.closedIn (D.closedIn (S ∪ Q_H)) := by
    intro S Q_H hQH u huH
    have hu2 := hQH.2.2 huH
    rw [Digraph.mem_closedInOn] at hu2
    rcases hu2.1 with h1 | ⟨y, hy, huy⟩
    · rw [Digraph.mem_closedInOn] at h1
      exact D.subset_closedIn _
        (D.closedIn_mono Finset.subset_union_right (D.mem_closedIn.2 h1.1))
    · rw [Digraph.mem_closedInOn] at hy
      exact D.mem_closedIn.2 (Or.inr
        ⟨y, D.closedIn_mono Finset.subset_union_right (D.mem_closedIn.2 hy.1), huy⟩)
  refine ⟨?_, ?_, ?_⟩
  · intro hsf Q_H hQH
    obtain ⟨K₁', hK₁'_sub, hK₁'_abs, hK₁'_min, hK₁'_2⟩ := exists_minimal_absorbing_trim D hR_abs
    let Q := K₁' ∪ Q_H
    have hQ_ind : D.IsIndep Q := hQ_ind_lift hK₁'_sub hQH.1 hQH.2.1
    have hQ_qk : D.IsQuasiKernel Q := by
      refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
      have hv_u : v ∈ K₁ ∪ H ∪ R := hcov.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.1 hv_u with hvKH | hvR
      · rcases Finset.mem_union.1 hvKH with hvK₁ | hvH
        · by_cases hv' : v ∈ K₁'
          · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_union_left _ hv'))
          · obtain ⟨u, hvu⟩ := hsf v
            have hu_u : u ∈ K₁ ∪ H ∪ R := hcov.symm ▸ Finset.mem_univ u
            have huR : u ∈ R := by
              rcases Finset.mem_union.1 hu_u with huKH | huR
              · rcases Finset.mem_union.1 huKH with huK₁ | huH
                · exact (hK₁_ind v hvK₁ u huK₁ hvu).elim
                · exact ((hno_KH v hvK₁ u huH).1 hvu).elim
              · exact huR
            have hu_cl : u ∈ D.closedIn Q :=
              D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_left (hK₁'_abs huR))
            exact D.mem_closedIn.2 (Or.inr ⟨u, hu_cl, hvu⟩)
        · exact hH_reach hQH hvH
      · exact D.subset_closedIn _
          (D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_left (hK₁'_abs hvR)))
    have hQ_card : Q.card ≤ K₁'.card + Q_H.card := Finset.card_union_le K₁' Q_H
    exact ⟨Q, hQ_qk, by omega, by omega⟩
  · intro θ hθ hHcov f hf
    obtain ⟨Q_H, hQH, hbound⟩ := hHcov f hf
    let Q := K₁ ∪ Q_H
    have hQ_ind : D.IsIndep Q := hQ_ind_lift Finset.Subset.rfl hQH.1 hQH.2.1
    have hQ_qk : D.IsQuasiKernel Q := by
      refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
      have hv_u : v ∈ K₁ ∪ H ∪ R := hcov.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.1 hv_u with hvKH | hvR
      · rcases Finset.mem_union.1 hvKH with hvK₁ | hvH
        · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_union_left _ hvK₁))
        · exact hH_reach hQH hvH
      · exact D.subset_closedIn _
          (D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_left (hR_abs hvR)))
    have hsub_cl : (K₁ ∪ R) ∪ D.closedInOn H Q_H ⊆ D.closedIn Q := by
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · exact (Finset.subset_union_left).trans (D.subset_closedIn Q)
      · exact hR_abs.trans ((D.inN_mono Finset.subset_union_left).trans (D.inN_subset_closedIn Q))
      · intro v hv
        exact D.closedIn_mono Finset.subset_union_right (Finset.mem_inter.1 hv).1
    have hdisj_KR_Hcl : Disjoint (K₁ ∪ R) (D.closedInOn H Q_H) := by
      refine Finset.disjoint_left.2 fun v hvKR hvHcl => ?_
      have hvH : v ∈ H := (Finset.mem_inter.1 hvHcl).2
      rcases Finset.mem_union.1 hvKR with hvK₁ | hvR
      · exact Finset.disjoint_left.1 hdisj_KH hvK₁ hvH
      · exact Finset.disjoint_left.1 hdisj_HR hvH hvR
    have htot : ∑ v : V, f v = (∑ v ∈ K₁ ∪ R, f v) + ∑ v ∈ H, f v := by
      have hpart : (K₁ ∪ R) ∪ H = Finset.univ := by
        rw [← hcov]; ext v; simp only [Finset.mem_union]; tauto
      have hdisj : Disjoint (K₁ ∪ R) H :=
        Finset.disjoint_union_left.2 ⟨hdisj_KH, hdisj_HR.symm⟩
      rw [← hpart, Finset.sum_union hdisj]
    have hKR_nonneg : 0 ≤ ∑ v ∈ K₁ ∪ R, f v := Finset.sum_nonneg fun v _ => hf v
    refine ⟨Q, hQ_qk, ?_⟩
    calc θ * ∑ v : V, f v
        = θ * (∑ v ∈ K₁ ∪ R, f v) + θ * ∑ v ∈ H, f v := by rw [htot, mul_add]
      _ ≤ (∑ v ∈ K₁ ∪ R, f v) + ∑ v ∈ D.closedInOn H Q_H, f v := by nlinarith
      _ = ∑ v ∈ (K₁ ∪ R) ∪ D.closedInOn H Q_H, f v := (Finset.sum_union hdisj_KR_Hcl).symm
      _ ≤ ∑ v ∈ D.closedIn Q, f v := Finset.sum_le_sum_of_subset_of_nonneg hsub_cl fun v _ _ => hf v
  · intro θ hθ hHcov f hf
    obtain ⟨Q_H, hQH, hbound⟩ := hHcov f hf
    let Q := K₁ ∪ Q_H
    have hQ_ind : D.IsIndep Q := hQ_ind_lift Finset.Subset.rfl hQH.1 hQH.2.1
    have hQ_qk : D.IsQuasiKernel Q := by
      refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
      have hv_u : v ∈ K₁ ∪ H ∪ R := hcov.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.1 hv_u with hvKH | hvR
      · rcases Finset.mem_union.1 hvKH with hvK₁ | hvH
        · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_union_left _ hvK₁))
        · exact hH_reach hQH hvH
      · exact D.subset_closedIn _
          (D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_left (hR_abs hvR)))
    have hdisj_K₁_QH : Disjoint K₁ Q_H := hdisj_KH.mono_right hQH.1
    have hdisj_R_inH : Disjoint R (H ∩ (D.inN Q_H \ Q_H)) :=
      hdisj_HR.symm.mono_right Finset.inter_subset_left
    have hsub_in : R ∪ (H ∩ (D.inN Q_H \ Q_H)) ⊆ D.inN Q := by
      refine Finset.union_subset (hR_abs.trans (D.inN_mono Finset.subset_union_left)) ?_
      intro v hv
      exact D.inN_mono Finset.subset_union_right (Finset.mem_sdiff.1 (Finset.mem_inter.1 hv).2).1
    have htot : ∑ v : V, f v = (∑ v ∈ K₁, f v) + (∑ v ∈ R, f v) + ∑ v ∈ H, f v := by
      have hpart : (K₁ ∪ R) ∪ H = Finset.univ := by
        rw [← hcov]; ext v; simp only [Finset.mem_union]; tauto
      have hdisj : Disjoint (K₁ ∪ R) H :=
        Finset.disjoint_union_left.2 ⟨hdisj_KH, hdisj_HR.symm⟩
      rw [← hpart, Finset.sum_union hdisj, Finset.sum_union hdisj_KR]
    have hK₁_nn : 0 ≤ ∑ v ∈ K₁, f v := Finset.sum_nonneg fun v _ => hf v
    have hR_nn : 0 ≤ ∑ v ∈ R, f v := Finset.sum_nonneg fun v _ => hf v
    refine ⟨Q, hQ_qk, ?_⟩
    rw [D.halfWeight_eq_of_isIndep hQ_ind, Finset.sum_union hdisj_K₁_QH]
    have hin_ge : (∑ v ∈ R, f v) + ∑ v ∈ H ∩ (D.inN Q_H \ Q_H), f v ≤ ∑ v ∈ D.inN Q, f v := by
      rw [← Finset.sum_union hdisj_R_inH]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun v _ _ => hf v
    rw [htot]
    nlinarith

omit [Fintype V] [DecidableEq V] in
/-- **Directed Odd-Cycle In-Forest Characterization (`scarf_core_directed_odd_unicyclic`):**
Every pure Scarf `1/2`-core `H` carries a spanning functional subdigraph `f : H → H` (zero digons)
whose every connected component is a directed odd cycle `C_{2ℓ+1}` (`ℓ ≥ 1`) with directed
in-trees pointing into it. -/
theorem scarf_core_directed_odd_unicyclic (D : Digraph V) {H : Finset V}
    (hpure : D.IsPureScarfCore H) : D.HasSpanningOddUnicyclicForest H := by
  classical
  induction hn : H.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hne : H.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hne
      obtain ⟨C, hCH, ⟨hC_nodup, hC_len2, hC_adj⟩, hC_odd, _, _, _⟩ := hpure u₀ hu₀
      have hC_ge3 : 3 ≤ C.length := by omega
      let Cset : Finset V := C.toFinset
      have hCset_sub : Cset ⊆ H := fun v hv => hCH v (List.mem_toFinset.1 hv)
      let S₁ : Finset V := H.filter fun u => ∃ c ∈ Cset, D.ReachesOn H u c
      have hS₁_sub : S₁ ⊆ H := Finset.filter_subset _ H
      have hCset_sub_S₁ : Cset ⊆ S₁ := fun c hc =>
        Finset.mem_filter.2 ⟨hCset_sub hc, c, hc, Relation.ReflTransGen.refl⟩
      have hS₁_ne : S₁.Nonempty := by
        have hc0 : C.get ⟨0, by omega⟩ ∈ Cset := List.mem_toFinset.2 (List.get_mem C _)
        exact ⟨_, hCset_sub_S₁ hc0⟩
      let H' : Finset V := H \ S₁
      have hH'_sub : H' ⊆ H := Finset.sdiff_subset
      have hH'_out : ∀ u ∈ H', ∀ v ∈ H, D.adj u v → v ∈ H' := by
        intro u hu v hv huv
        refine Finset.mem_sdiff.2 ⟨hv, fun hvS₁ => ?_⟩
        obtain ⟨c, hc, hvc⟩ := (Finset.mem_filter.1 hvS₁).2
        exact (Finset.mem_sdiff.1 hu).2
          (Finset.mem_filter.2 ⟨hH'_sub hu, c, hc, hvc.head ⟨hH'_sub hu, hv, huv⟩⟩)
      have hH'_pure : D.IsPureScarfCore H' := by
        intro u hu
        obtain ⟨C', hC'H, hC'cyc, hC'odd, c', hc'C', huc'⟩ := hpure u (hH'_sub hu)
        have hlift : ∀ {a b : V}, a ∈ H' → D.ReachesOn H a b → b ∈ H' ∧ D.ReachesOn H' a b := by
          intro a b ha hab
          induction hab with
          | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
          | @tail x y _ hxy ih' =>
            obtain ⟨hxH', hax'⟩ := ih'
            have hyH' := hH'_out x hxH' y hxy.2.1 hxy.2.2
            exact ⟨hyH', hax'.tail ⟨hxH', hyH', hxy.2.2⟩⟩
        obtain ⟨hc'H', huc'_H'⟩ := hlift hu huc'
        have hC'_in_H' : ∀ v ∈ C', v ∈ H' := by
          intro v hv
          obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hv
          obtain ⟨j, hj⟩ := List.mem_iff_get.1 hc'C'
          have hreach_C' : ∀ d : ℕ,
              D.ReachesOn H (C'.get j)
                (C'.get ⟨(j.1 + d) % C'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩) := by
            intro d
            induction d with
            | zero =>
              have : (⟨(j.1 + 0) % C'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :
                  Fin C'.length) = j := Fin.ext (by simp [Nat.mod_eq_of_lt j.2])
              rw [this]; exact Relation.ReflTransGen.refl
            | succ d ihd =>
              set idx : Fin C'.length :=
                ⟨(j.1 + d) % C'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩
              have hstep := hC'cyc.2.2 idx
              have hm : (idx.1 + 1) % C'.length = (j.1 + (d + 1)) % C'.length := by
                dsimp [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              have hfin : (⟨(idx.1 + 1) % C'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt idx.2)⟩ :
                  Fin C'.length) =
                  ⟨(j.1 + (d + 1)) % C'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :=
                Fin.ext hm
              rw [hfin] at hstep
              exact ihd.tail ⟨hC'H _ (List.get_mem _ _), hC'H _ (List.get_mem _ _), hstep⟩
          let d := (i.1 + C'.length - j.1) % C'.length
          have hji : (j.1 + d) % C'.length = i.1 := by
            dsimp [d]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have hsum : j.1 + (i.1 + C'.length - j.1) = i.1 + C'.length := by
              have := j.2; omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
          have hreach := hreach_C' d
          have hfin : (⟨(j.1 + d) % C'.length, Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)⟩ :
              Fin C'.length) = i := Fin.ext hji
          rw [hfin, hj] at hreach
          exact (hlift hc'H' hreach).1
        exact ⟨C', hC'_in_H', hC'cyc, hC'odd, c', hc'C', huc'_H'⟩
      have hcard_lt : H'.card < n := by
        rw [← hn]
        obtain ⟨x, hxS₁⟩ := hS₁_ne
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hH'_sub, fun heq => (Finset.mem_sdiff.1 (heq ▸ hS₁_sub hxS₁)).2 hxS₁⟩)
      obtain ⟨f', hf'_mem, _, hf'_orb⟩ := ih H'.card hcard_lt hH'_pure rfl
      have hidx_ex : ∀ u : V, ∃ i : Fin C.length, u ∈ Cset → C.get i = u := fun u => by
        by_cases hu : u ∈ Cset
        · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hu)
          exact ⟨i, fun _ => hi⟩
        · exact ⟨⟨0, by omega⟩, fun h => (hu h).elim⟩
      choose cIdx hcIdx using hidx_ex
      have hdist_ex : ∀ u ∈ S₁, ∃ d : ℕ, ∃ c ∈ Cset, D.WalkOn H d u c := fun u hu => by
        obtain ⟨c, hc, huc⟩ := (Finset.mem_filter.1 hu).2
        obtain ⟨d, hd⟩ := walkOn_of_reachesOn (hS₁_sub hu) huc
        exact ⟨d, c, hc, hd⟩
      let dist : V → ℕ := fun u => if hu : u ∈ S₁ then Nat.find (hdist_ex u hu) else 0
      have hdist_spec : ∀ u (hu : u ∈ S₁), ∃ c ∈ Cset, D.WalkOn H (dist u) u c := fun u hu => by
        simpa [dist, hu] using Nat.find_spec (hdist_ex u hu)
      have hdist_min : ∀ u (hu : u ∈ S₁) d, d < dist u → ¬ ∃ c ∈ Cset, D.WalkOn H d u c :=
        fun u hu d hd => by
          simp only [dist, hu, ↓reduceDIte] at hd
          exact Nat.find_min (hdist_ex u hu) hd
      have hdist_pos : ∀ u ∈ S₁, u ∉ Cset → 0 < dist u := by
        intro u hu huC
        by_contra h0
        have hd0 : dist u = 0 := by omega
        obtain ⟨c, hc, hw⟩ := hdist_spec u hu
        rw [hd0] at hw
        exact huC (hw.2.symm ▸ hc)
      have hreach_of_walk : ∀ {k : ℕ} {a b : V}, D.WalkOn H k a b → D.ReachesOn H a b := by
        intro k
        induction k with
        | zero =>
          intro a b ⟨_, hab⟩
          rw [hab]; exact Relation.ReflTransGen.refl
        | succ k ihk =>
          intro a b ⟨ha, w, hw, haw, hrest⟩
          exact (ihk hrest).head ⟨ha, hw, haw⟩
      have hstep_ex : ∀ u : V, ∃ w : V,
          (u ∈ S₁ ∧ u ∉ Cset) → w ∈ S₁ ∧ D.adj u w ∧ dist w < dist u := fun u => by
        by_cases h : u ∈ S₁ ∧ u ∉ Cset
        · obtain ⟨c, hc, hw⟩ := hdist_spec u h.1
          have hpos := hdist_pos u h.1 h.2
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          rw [hd] at hw
          rcases hw with ⟨_, w, hwH, huw, hwc⟩
          have hwS₁ : w ∈ S₁ := Finset.mem_filter.2 ⟨hwH, c, hc, hreach_of_walk hwc⟩
          have hdw_le : dist w ≤ d := by
            by_contra hgt
            exact hdist_min w hwS₁ d (by omega) ⟨c, hc, hwc⟩
          exact ⟨w, fun _ => ⟨hwS₁, huw, by omega⟩⟩
        · exact ⟨u, fun h' => (h h').elim⟩
      choose step hstep using hstep_ex
      let f : V → V := fun u =>
        if u ∈ S₁ then
          if u ∈ Cset then
            C.get ⟨((cIdx u).1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩
          else step u
        else f' u
      have hcIdx_get : ∀ i : Fin C.length, cIdx (C.get i) = i := fun i => by
        have hmem : C.get i ∈ Cset := List.mem_toFinset.2 (List.get_mem C i)
        exact (List.Nodup.get_inj_iff hC_nodup).1 (hcIdx (C.get i) hmem)
      have hf_get : ∀ i : Fin C.length,
          f (C.get i) = C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := fun i => by
        have hmemC : C.get i ∈ Cset := List.mem_toFinset.2 (List.get_mem C i)
        have hmemS : C.get i ∈ S₁ := hCset_sub_S₁ hmemC
        simp only [f, hmemS, hmemC, ↓reduceIte, hcIdx_get i]
      have hf_iter_get : ∀ (m : ℕ) (i : Fin C.length),
          f^[m] (C.get i) = C.get ⟨(i.1 + m) % C.length, Nat.mod_lt _ (by omega)⟩ := by
        intro m
        induction m with
        | zero =>
          intro i
          simp only [Function.iterate_zero_apply, add_zero, Nat.mod_eq_of_lt i.2]
        | succ m ihm =>
          intro i
          rw [Function.iterate_succ_apply', ihm i, hf_get]
          congr 1
          apply Fin.ext
          dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hf_mem : ∀ u ∈ H, f u ∈ H ∧ D.adj u (f u) := by
        intro u hu
        by_cases huS : u ∈ S₁
        · by_cases huC : u ∈ Cset
          · have hfu : f u = C.get ⟨((cIdx u).1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ := by
              simp [f, huS, huC]
            rw [hfu]
            refine ⟨hCH _ (List.get_mem C _), ?_⟩
            have h1 := hC_adj (cIdx u)
            rwa [hcIdx u huC] at h1
          · have hfu : f u = step u := by simp [f, huS, huC]
            rw [hfu]
            obtain ⟨hwS, huw, _⟩ := hstep u ⟨huS, huC⟩
            exact ⟨hS₁_sub hwS, huw⟩
        · have huH' : u ∈ H' := Finset.mem_sdiff.2 ⟨hu, huS⟩
          have hfu : f u = f' u := by simp [f, huS]
          rw [hfu]
          obtain ⟨hwH', huw⟩ := hf'_mem u huH'
          exact ⟨hH'_sub hwH', huw⟩
      have hf_S₁_hits : ∀ u ∈ S₁, ∃ k : ℕ, f^[k] u ∈ Cset := by
        intro u hu
        induction hd : dist u using Nat.strong_induction_on generalizing u with
        | _ d ihd =>
          by_cases huC : u ∈ Cset
          · exact ⟨0, huC⟩
          · obtain ⟨hwS, _, hlt⟩ := hstep u ⟨hu, huC⟩
            have hfu : f u = step u := by simp [f, hu, huC]
            obtain ⟨k, hk⟩ := ihd (dist (step u)) (by omega) (step u) hwS rfl
            exact ⟨k + 1, by rw [Function.iterate_succ_apply, hfu]; exact hk⟩
      have hf_H'_iter : ∀ (m : ℕ) {u : V}, u ∈ H' → f^[m] u = f'^[m] u ∧ f'^[m] u ∈ H' := by
        intro m
        induction m with
        | zero => intro u hu; exact ⟨rfl, hu⟩
        | succ m ihm =>
          intro u hu
          obtain ⟨heq, hmem⟩ := ihm hu
          have hnotS : f'^[m] u ∉ S₁ := (Finset.mem_sdiff.1 hmem).2
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq]
          exact ⟨by simp [f, hnotS], (hf'_mem _ hmem).1⟩
      have hf_orb : ∀ u ∈ H, ∃ k t : ℕ, t % 2 = 1 ∧ 3 ≤ t ∧
          (∀ i < t, ∀ j < t, i ≠ j → f^[k + i] u ≠ f^[k + j] u) ∧ f^[k + t] u = f^[k] u := by
        intro u hu
        by_cases huS : u ∈ S₁
        · obtain ⟨k, hk⟩ := hf_S₁_hits u huS
          let i₀ := cIdx (f^[k] u)
          have hi₀ : C.get i₀ = f^[k] u := hcIdx (f^[k] u) hk
          refine ⟨k, C.length, hC_odd, hC_ge3, ?_, ?_⟩
          · intro i hi j hj hij hEq
            have h1 : f^[k + i] u = C.get ⟨(i₀.1 + i) % C.length, Nat.mod_lt _ (by omega)⟩ := by
              rw [Nat.add_comm, Function.iterate_add_apply, ← hi₀, hf_iter_get]
            have h2 : f^[k + j] u = C.get ⟨(i₀.1 + j) % C.length, Nat.mod_lt _ (by omega)⟩ := by
              rw [Nat.add_comm, Function.iterate_add_apply, ← hi₀, hf_iter_get]
            rw [h1, h2] at hEq
            have hfin := (List.Nodup.get_inj_iff hC_nodup).1 hEq
            have hval := congrArg Fin.val hfin
            dsimp at hval
            have hmod_cases : ∀ x < C.length,
                (i₀.1 + x) % C.length =
                  if i₀.1 + x < C.length then i₀.1 + x else i₀.1 + x - C.length := by
              intro x hx
              have hlt1 := i₀.2
              split_ifs with hlt
              · exact Nat.mod_eq_of_lt hlt
              · have hsub : i₀.1 + x = C.length + (i₀.1 + x - C.length) := by omega
                conv_lhs => rw [hsub]
                rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hmod_cases i hi, hmod_cases j hj] at hval
            have : i = j := by split_ifs at hval <;> omega
            exact hij this
          · rw [Nat.add_comm, Function.iterate_add_apply, ← hi₀, hf_iter_get]
            have hfin : (⟨(i₀.1 + C.length) % C.length, Nat.mod_lt _ (by omega)⟩ :
                Fin C.length) = i₀ :=
              Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
            rw [hfin]
        · have huH' : u ∈ H' := Finset.mem_sdiff.2 ⟨hu, huS⟩
          obtain ⟨k, t, hodd, hge3, hdist, hper⟩ := hf'_orb u huH'
          refine ⟨k, t, hodd, hge3, fun i hi j hj hij => ?_, ?_⟩
          · rw [(hf_H'_iter (k + i) huH').1, (hf_H'_iter (k + j) huH').1]
            exact hdist i hi j hj hij
          · rw [(hf_H'_iter (k + t) huH').1, (hf_H'_iter k huH').1]
            exact hper
      have hf_nodigon : ∀ a ∈ H, ∀ b ∈ H, f a = b → f b ≠ a := by
        intro a ha b _ hab hba
        obtain ⟨k, t, _, hge3, hdist, _⟩ := hf_orb a ha
        have hf2 : f^[2] a = a := by simp [Function.iterate_succ_apply, hab, hba]
        have hEq : f^[k + 2] a = f^[k + 0] a := by
          rw [add_zero, Function.iterate_add_apply, hf2]
        exact hdist 2 (by omega) 0 (by omega) (by omega) hEq
      exact ⟨f, hf_mem, hf_nodigon, hf_orb⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨id, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩

private lemma exists_peeled_core_on (D : Digraph V) (S : Finset V) :
    ∃ (K₁ H R : Finset V),
      K₁ ∪ H ∪ R = S ∧ Disjoint K₁ H ∧ Disjoint K₁ R ∧ Disjoint H R ∧
      D.IsIndep K₁ ∧ (∀ u ∈ K₁, ∀ v ∈ H, ¬ D.adj u v ∧ ¬ D.adj v u) ∧
      R ⊆ D.inN K₁ ∧ D.IsPureScarfCore H ∧
      (¬ D.HasOddDirectedCycleOn S → H = ∅) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    let H_r : Finset V := S.filter fun u =>
      ∃ C : List V, (∀ v ∈ C, v ∈ S) ∧ D.IsDirectedCycle C ∧ C.length % 2 = 1 ∧
        ∃ c ∈ C, D.ReachesOn S u c
    let W : Finset V := S \ H_r
    have hHr_sub : H_r ⊆ S := Finset.filter_subset _ S
    have hW_sub : W ⊆ S := Finset.sdiff_subset
    have hW_out : ∀ u ∈ W, ∀ v ∈ S, D.adj u v → v ∈ W := by
      intro u hu v hv huv
      refine Finset.mem_sdiff.2 ⟨hv, fun hvHr => ?_⟩
      obtain ⟨C, hCS, hC, hodd, c, hcC, hvc⟩ := (Finset.mem_filter.1 hvHr).2
      exact (Finset.mem_sdiff.1 hu).2
        (Finset.mem_filter.2 ⟨hW_sub hu, C, hCS, hC, hodd, c, hcC, hvc.head ⟨hW_sub hu, hv, huv⟩⟩)
    have hW_no_odd : ¬ D.HasOddDirectedCycleOn W := by
      rintro ⟨C, hCW, hC, hodd⟩
      have hlen : 0 < C.length := by have := hC.2.1; omega
      let c₀ := C.get ⟨0, hlen⟩
      have hc₀W : c₀ ∈ W := hCW c₀ (List.get_mem C _)
      exact (Finset.mem_sdiff.1 hc₀W).2 (Finset.mem_filter.2
        ⟨hW_sub hc₀W, C, fun v hv => hW_sub (hCW v hv), hC, hodd,
          c₀, List.get_mem C _, Relation.ReflTransGen.refl⟩)
    by_cases hW_emp : W = ∅
    · have hHr_eq : H_r = S := by
        apply Finset.Subset.antisymm hHr_sub
        intro u hu
        by_contra huHr
        have : u ∈ W := Finset.mem_sdiff.2 ⟨hu, huHr⟩
        rw [hW_emp] at this
        exact Finset.notMem_empty u this
      have hpure : D.IsPureScarfCore S := fun u hu => by
        have huHr : u ∈ H_r := hHr_eq.symm ▸ hu
        exact (Finset.mem_filter.1 huHr).2
      refine ⟨∅, S, ∅, by simp, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _,
        Finset.disjoint_empty_right _, D.isIndep_empty, fun _ h => (Finset.notMem_empty _ h).elim,
        Finset.empty_subset _, hpure, fun hno => ?_⟩
      by_contra hne
      obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 hne
      obtain ⟨C, hCS, hC, hodd, _⟩ := hpure u hu
      exact hno ⟨C, hCS, hC, hodd⟩
    · obtain ⟨w₀, hw₀⟩ := Finset.nonempty_iff_ne_empty.2 hW_emp
      obtain ⟨K_w, hKw_sub, hKw_ind, hKw_abs⟩ :=
        exists_kernelOn_of_no_oddDirectedCycle D W hW_no_odd
      have hKw_ne : K_w.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        subst hem
        have := hKw_abs hw₀
        simp [Digraph.mem_closedIn] at this
      let R_w : Finset V := S ∩ D.inN K_w
      let S' : Finset V := S \ (K_w ∪ R_w)
      have hKw_S : K_w ⊆ S := hKw_sub.trans hW_sub
      have hRw_S : R_w ⊆ S := Finset.inter_subset_left
      have hS'_sub : S' ⊆ S := Finset.sdiff_subset
      have hS'_lt : S'.card < n := by
        rw [← hn]
        obtain ⟨k₀, hk₀⟩ := hKw_ne
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hS'_sub, fun heq => (Finset.mem_sdiff.1 (heq ▸ hKw_S hk₀)).2
            (Finset.mem_union_left _ hk₀)⟩)
      have hno_Kw_S' : ∀ u ∈ K_w, ∀ v ∈ S', ¬ D.adj u v ∧ ¬ D.adj v u := by
        intro u hu v hv
        constructor
        · intro huv
          have hvW : v ∈ W := hW_out u (hKw_sub hu) v (hS'_sub hv) huv
          have hvcl : v ∈ D.closedIn K_w := hKw_abs hvW
          rcases D.mem_closedIn.1 hvcl with hvK | hvIn
          · exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_left _ hvK)
          · exact (Finset.mem_sdiff.1 hv).2
              (Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hS'_sub hv, D.mem_inN.2 hvIn⟩))
        · intro hvu
          exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_right _
            (Finset.mem_inter.2 ⟨hS'_sub hv, D.mem_inN.2 ⟨u, hu, hvu⟩⟩))
      obtain ⟨K₁', H, R', hcov', hdKH', hdKR', hdHR', hK₁'_ind, hno', hR'_abs, hpure, hrich'⟩ :=
        ih S'.card hS'_lt S' rfl
      have hK₁'_S' : K₁' ⊆ S' := by
        rw [← hcov']; exact Finset.subset_union_left.trans Finset.subset_union_left
      have hH_S' : H ⊆ S' := by
        rw [← hcov']; exact Finset.subset_union_right.trans Finset.subset_union_left
      have hR'_S' : R' ⊆ S' := by rw [← hcov']; exact Finset.subset_union_right
      have hd_Kw_Rw : Disjoint K_w R_w :=
        (D.disjoint_inN_of_isIndep hKw_ind).mono_right Finset.inter_subset_right
      have hd_Kw_S' : Disjoint K_w S' :=
        Finset.disjoint_sdiff.mono_left Finset.subset_union_left
      have hd_Rw_S' : Disjoint R_w S' :=
        Finset.disjoint_sdiff.mono_left Finset.subset_union_right
      refine ⟨K_w ∪ K₁', H, R_w ∪ R', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpure, ?_⟩
      · have h1 : (K_w ∪ R_w) ∪ S' = S :=
          Finset.union_sdiff_of_subset (Finset.union_subset hKw_S hRw_S)
        rw [← h1, ← hcov']
        ext x; simp only [Finset.mem_union]; tauto
      · exact Finset.disjoint_union_left.2 ⟨hd_Kw_S'.mono_right hH_S', hdKH'⟩
      · exact Finset.disjoint_union_left.2
          ⟨Finset.disjoint_union_right.2 ⟨hd_Kw_Rw, hd_Kw_S'.mono_right hR'_S'⟩,
            Finset.disjoint_union_right.2 ⟨hd_Rw_S'.symm.mono_left hK₁'_S', hdKR'⟩⟩
      · exact Finset.disjoint_union_right.2 ⟨hd_Rw_S'.symm.mono_left hH_S', hdHR'⟩
      · intro u hu v hv huv
        rcases Finset.mem_union.1 hu with hu1 | hu2
        · rcases Finset.mem_union.1 hv with hv1 | hv2
          · exact hKw_ind u hu1 v hv1 huv
          · exact (hno_Kw_S' u hu1 v (hK₁'_S' hv2)).1 huv
        · rcases Finset.mem_union.1 hv with hv1 | hv2
          · exact (hno_Kw_S' v hv1 u (hK₁'_S' hu2)).2 huv
          · exact hK₁'_ind u hu2 v hv2 huv
      · intro u hu v hv
        rcases Finset.mem_union.1 hu with hu1 | hu2
        · exact hno_Kw_S' u hu1 v (hH_S' hv)
        · exact hno' u hu2 v hv
      · exact Finset.union_subset
          (Finset.inter_subset_right.trans (D.inN_mono Finset.subset_union_left))
          (hR'_abs.trans (D.inN_mono Finset.subset_union_right))
      · intro hno_S
        exact hrich' fun ⟨C, hCS', hC, hodd⟩ => hno_S ⟨C, fun v hv => hS'_sub (hCS' v hv), hC, hodd⟩

private lemma exists_scarfCore_decomp (D : Digraph V) :
    ∃ H : Finset V, ∃ K₁ R : Finset V,
      D.IsHalfIntegralEdgeKernel K₁ H R ∧ D.IsPureScarfCore H ∧
      (¬ D.HasOddDirectedCycleOn Finset.univ → H = ∅) := by
  obtain ⟨K₁, H, R, hcov, hdKH, hdKR, hdHR, hK₁_ind, hno, hR_abs, hpure, hrich⟩ :=
    exists_peeled_core_on D Finset.univ
  have hH_sf : ∀ u ∈ H, ∃ v ∈ H, D.adj u v := by
    obtain ⟨f, hf_mem, _, _⟩ := scarf_core_directed_odd_unicyclic D hpure
    intro u hu
    exact ⟨f u, (hf_mem u hu).1, (hf_mem u hu).2⟩
  exact ⟨H, K₁, R, ⟨hcov, hdKH, hdKR, hdHR, hK₁_ind, hno, hR_abs, hH_sf⟩, hpure, hrich⟩

/-- The canonical iterated pure Scarf `1/2`-core `H_∞(D)` obtained by peeling odd-cycle-free
sink regions down to the pure odd-cycle-reaching core. -/
noncomputable def scarfCore (D : Digraph V) : Finset V :=
  Classical.choose (exists_scarfCore_decomp D)

/-- **Iterated Scarf `1/2`-Core Reduction (`iterated_scarf_core_reduction`):**
`H_∞ := scarfCore D` is a pure Scarf `1/2`-core equipped with a half-integral edge-kernel
partition `V = K₁ ⊔ H_∞ ⊔ R`, a trimmed union `K_acc ⊆ K₁` (`2 * |K_acc| ≤ |V| - |H_∞|`),
a spanning odd-unicyclic in-forest on `H_∞`, full `q₂` / `HasCovGe` / `HasHalfCovGe` lifting,
and Full Richardson collapse (`no odd directed cycle → H_∞ = ∅`). -/
theorem iterated_scarf_core_reduction (D : Digraph V) :
    ∃ K₁ R K_acc : Finset V,
      D.IsHalfIntegralEdgeKernel K₁ (scarfCore D) R ∧
      D.IsPureScarfCore (scarfCore D) ∧
      D.HasSpanningOddUnicyclicForest (scarfCore D) ∧
      K_acc ⊆ K₁ ∧ R ⊆ D.inN K_acc ∧
      2 * K_acc.card + (scarfCore D).card ≤ Fintype.card V ∧
      (D.IsSinkFree → ∀ Q_H : Finset V, D.IsQuasiKernelOn (scarfCore D) Q_H →
        D.IsQuasiKernel (K_acc ∪ Q_H) ∧
        2 * (K_acc ∪ Q_H).card ≤ Fintype.card V - (scarfCore D).card + 2 * Q_H.card) ∧
      (¬ D.HasOddDirectedCycleOn Finset.univ → scarfCore D = ∅) := by
  obtain ⟨K₁, R, hker, hpure, hrich⟩ := Classical.choose_spec (exists_scarfCore_decomp D)
  have hforest := scarf_core_directed_odd_unicyclic D hpure
  rcases hker with ⟨hcov, hdKH, hdKR, hdHR, hK₁_ind, hno_KH, hR_abs, hH_sf⟩
  obtain ⟨K_acc, hKacc_sub, hKacc_abs, _, hKacc_2⟩ := exists_minimal_absorbing_trim D hR_abs
  have hcard_tot : K₁.card + (scarfCore D).card + R.card = Fintype.card V := by
    have hu := congrArg Finset.card hcov
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdKR, hdHR⟩),
      Finset.card_union_of_disjoint hdKH, Finset.card_univ] at hu
    exact hu
  refine ⟨K₁, R, K_acc, ⟨hcov, hdKH, hdKR, hdHR, hK₁_ind, hno_KH, hR_abs, hH_sf⟩,
    hpure, hforest, hKacc_sub, hKacc_abs, by omega, ?_, hrich⟩
  intro hsf Q_H hQH
  have hQ_ind : D.IsIndep (K_acc ∪ Q_H) := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with hu1 | hu2
    · rcases Finset.mem_union.1 hv with hv1 | hv2
      · exact hK₁_ind u (hKacc_sub hu1) v (hKacc_sub hv1) huv
      · exact (hno_KH u (hKacc_sub hu1) v (hQH.1 hv2)).1 huv
    · rcases Finset.mem_union.1 hv with hv1 | hv2
      · exact (hno_KH v (hKacc_sub hv1) u (hQH.1 hu2)).2 huv
      · exact hQH.2.1 u hu2 v hv2 huv
  have hQ_qk : D.IsQuasiKernel (K_acc ∪ Q_H) := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    have hv_u : v ∈ K₁ ∪ scarfCore D ∪ R := hcov.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.1 hv_u with hvKH | hvR
    · rcases Finset.mem_union.1 hvKH with hvK₁ | hvH
      · by_cases hv' : v ∈ K_acc
        · exact D.subset_closedIn _ (D.subset_closedIn _ (Finset.mem_union_left _ hv'))
        · obtain ⟨u, hvu⟩ := hsf v
          have hu_u : u ∈ K₁ ∪ scarfCore D ∪ R := hcov.symm ▸ Finset.mem_univ u
          have huR : u ∈ R := by
            rcases Finset.mem_union.1 hu_u with huKH | huR
            · rcases Finset.mem_union.1 huKH with huK₁ | huH
              · exact (hK₁_ind v hvK₁ u huK₁ hvu).elim
              · exact ((hno_KH v hvK₁ u huH).1 hvu).elim
            · exact huR
          exact D.mem_closedIn.2 (Or.inr ⟨u,
            D.inN_subset_closedIn _ (D.inN_mono Finset.subset_union_left (hKacc_abs huR)), hvu⟩)
      · have hu2 := hQH.2.2 hvH
        rw [Digraph.mem_closedInOn] at hu2
        rcases hu2.1 with h1 | ⟨y, hy, hvy⟩
        · rw [Digraph.mem_closedInOn] at h1
          exact D.subset_closedIn _
            (D.closedIn_mono Finset.subset_union_right (D.mem_closedIn.2 h1.1))
        · rw [Digraph.mem_closedInOn] at hy
          exact D.mem_closedIn.2 (Or.inr
            ⟨y, D.closedIn_mono Finset.subset_union_right (D.mem_closedIn.2 hy.1), hvy⟩)
    · exact D.subset_closedIn _
        (D.inN_subset_closedIn _ (D.inN_mono Finset.subset_union_left (hKacc_abs hvR)))
  have hcard_u : (K_acc ∪ Q_H).card ≤ K_acc.card + Q_H.card := Finset.card_union_le K_acc Q_H
  exact ⟨hQ_qk, by omega⟩

/-- **Theorem 1.1 (`scarf_half_integral_es_reduction`):**
Every finite loopless digraph `D` (unbounded `Δ⁻, Δ⁺`, arbitrary digons and `C₃`'s) admits a
half-integral edge-kernel decomposition `V = K₁ ⊔ H ⊔ R` with:
1. Sink-free cardinality lifting `2 * |Q| ≤ |K₁| + |R| + 2 * |Q_H|`,
2. Unconditional weighted coverage `HasCovGe θ` (`θ ≤ 1`) and half-credit `HasHalfCovGe θ`
   (`θ ≤ 1/2`) transfer from `D[H]` to `D`,
3. Spanning functional odd-unicyclic in-forest on `D[H]`, and
4. Full Richardson recovery (`no odd directed cycle → H = ∅ ∧ IsKernel K₁` and
   `IsSinkFree → 2 * q₂ ≤ |V|`). -/
theorem scarf_half_integral_es_reduction (D : Digraph V) :
    ∃ K₁ H R : Finset V,
      D.IsHalfIntegralEdgeKernel K₁ H R ∧
      D.HasSpanningOddUnicyclicForest H ∧
      (D.IsSinkFree → ∀ Q_H : Finset V, D.IsQuasiKernelOn H Q_H →
        ∃ Q : Finset V, D.IsQuasiKernel Q ∧
          Q.card ≤ min K₁.card R.card + Q_H.card ∧
          2 * Q.card ≤ K₁.card + R.card + 2 * Q_H.card) ∧
      (∀ θ : ℝ, θ ≤ 1 →
        (∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
          ∃ Q_H : Finset V, D.IsQuasiKernelOn H Q_H ∧
            θ * ∑ v ∈ H, f v ≤ ∑ v ∈ D.closedInOn H Q_H, f v) →
        D.HasCovGe θ) ∧
      (∀ θ : ℝ, θ ≤ 1 / 2 →
        (∀ f : V → ℝ, (∀ v, 0 ≤ f v) →
          ∃ Q_H : Finset V, D.IsQuasiKernelOn H Q_H ∧
            θ * ∑ v ∈ H, f v ≤
              (∑ v ∈ H ∩ (D.inN Q_H \ Q_H), f v) + (1 / 2 : ℝ) * ∑ v ∈ Q_H, f v) →
        D.HasHalfCovGe θ) ∧
      (¬ D.HasOddDirectedCycleOn Finset.univ →
        H = ∅ ∧ D.IsKernel K₁ ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V)) := by
  obtain ⟨K₁, R, _, hker, _, hforest, _, _, _, _, hrich⟩ := iterated_scarf_core_reduction D
  obtain ⟨hlift_q, hlift_cov, hlift_half⟩ := halfIntegral_es_lifting D hker
  refine ⟨K₁, scarfCore D, R, hker, hforest, hlift_q, hlift_cov, hlift_half, fun hno => ?_⟩
  have hH_emp : scarfCore D = ∅ := hrich hno
  have hK₁_kern : D.IsKernel K₁ := by
    refine ⟨hker.2.2.2.2.1, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    have hv : v ∈ K₁ ∪ scarfCore D ∪ R := hker.1.symm ▸ Finset.mem_univ v
    rw [hH_emp, Finset.union_empty] at hv
    rcases Finset.mem_union.1 hv with hvK | hvR
    · exact D.subset_closedIn K₁ hvK
    · exact D.inN_subset_closedIn K₁ (hker.2.2.2.2.2.2.1 hvR)
  exact ⟨hH_emp, hK₁_kern, (full_richardson_theorem D hno).2.2.2⟩

/-! ### Obstruction O1: Bidirected Star `K_{1, m}` (`|K₁| = m > 1 = |R|` Without Trimming) -/

/-- The bidirected star `K_{1, m}` on `Fin (m + 1)` with hub `0` and leaves `1, ..., m`. -/
def bidirStar (m : ℕ) : Digraph (Fin (m + 1)) where
  adj u v := (u.1 = 0 ∧ v.1 ≠ 0) ∨ (u.1 ≠ 0 ∧ v.1 = 0)
  loopless v h := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2

/-- **Obstruction O1 (`obstruction_O1_bidirected_star`):**
For every `m ≥ 2`, the bidirected star `K_{1, m}` admits a valid half-integral edge-kernel
`K₁ = {leaves}`, `H = ∅`, `R = {hub}` with raw `|K₁| = m > 1 = |R|` (proving minimal
private-predecessor trimming is strictly necessary), while trimming reduces `|K₁'|` to `1 = |R|`
and yields a 2-quasi-kernel of size `1 ≤ (m + 1) / 2`. -/
theorem obstruction_O1_bidirected_star {m : ℕ} (hm : 2 ≤ m) :
    let D := bidirStar m
    let K₁ : Finset (Fin (m + 1)) := Finset.univ.erase 0
    let R : Finset (Fin (m + 1)) := {0}
    D.IsSinkFree ∧ D.IsHalfIntegralEdgeKernel K₁ ∅ R ∧
      R.card < K₁.card ∧ K₁.card = m ∧ R.card = 1 ∧
      ∃ K₁' : Finset (Fin (m + 1)),
        K₁' ⊆ K₁ ∧ R ⊆ D.inN K₁' ∧ D.IsQuasiKernel K₁' ∧
        K₁'.card = 1 ∧ 2 * K₁'.card ≤ Fintype.card (Fin (m + 1)) := by
  intro D K₁ R
  have h1_lt : 1 < m + 1 := by omega
  let leaf : Fin (m + 1) := ⟨1, h1_lt⟩
  have hleaf_val : leaf.1 ≠ 0 := Nat.one_ne_zero
  have hleaf_ne : leaf ≠ 0 := fun h => hleaf_val (congrArg Fin.val h)
  have hsf : D.IsSinkFree := fun v => by
    by_cases hv : v.1 = 0
    · exact ⟨leaf, Or.inl ⟨hv, hleaf_val⟩⟩
    · exact ⟨0, Or.inr ⟨hv, rfl⟩⟩
  have hcov : K₁ ∪ ∅ ∪ R = Finset.univ := by
    ext v; simp only [K₁, R, Finset.union_empty, Finset.mem_union, Finset.mem_erase,
      Finset.mem_univ, Finset.mem_singleton, and_true, iff_true]
    exact (em (v = 0)).symm
  have hK₁_ind : D.IsIndep K₁ := by
    intro u hu v hv huv
    have hu0 : u.1 ≠ 0 := fun h => (Finset.mem_erase.1 hu).1 (Fin.ext h)
    have hv0 : v.1 ≠ 0 := fun h => (Finset.mem_erase.1 hv).1 (Fin.ext h)
    rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hu0 h1
    · exact hv0 h2
  have hR_abs : R ⊆ D.inN K₁ := by
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact D.mem_inN.2 ⟨leaf, Finset.mem_erase.2 ⟨hleaf_ne, Finset.mem_univ _⟩,
      Or.inl ⟨rfl, hleaf_val⟩⟩
  have hker : D.IsHalfIntegralEdgeKernel K₁ ∅ R :=
    ⟨hcov, Finset.disjoint_empty_right _,
      Finset.disjoint_singleton_right.2 (Finset.notMem_erase _ _),
      Finset.disjoint_empty_left _, hK₁_ind, fun _ _ _ h => (Finset.notMem_empty _ h).elim,
      hR_abs, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hK₁_card : K₁.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hR_card : R.card = 1 := Finset.card_singleton 0
  let K₁' : Finset (Fin (m + 1)) := {leaf}
  have hK₁'_sub : K₁' ⊆ K₁ := Finset.singleton_subset_iff.2
    (Finset.mem_erase.2 ⟨hleaf_ne, Finset.mem_univ _⟩)
  have hK₁'_abs : R ⊆ D.inN K₁' := by
    intro v hv
    rw [Finset.mem_singleton.1 hv]
    exact D.mem_inN.2 ⟨leaf, Finset.mem_singleton_self _, Or.inl ⟨rfl, hleaf_val⟩⟩
  have hK₁'_qk : D.IsQuasiKernel K₁' := by
    refine ⟨D.isIndep_singleton leaf, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hv : v.1 = 0
    · have hv0 : v = 0 := Fin.ext hv
      exact D.subset_closedIn _
        (D.inN_subset_closedIn _ (hK₁'_abs (hv0 ▸ Finset.mem_singleton_self 0)))
    · have h0_cl : (0 : Fin (m + 1)) ∈ D.closedIn K₁' :=
        D.inN_subset_closedIn _ (hK₁'_abs (Finset.mem_singleton_self 0))
      exact D.mem_closedIn.2 (Or.inr ⟨0, h0_cl, Or.inr ⟨hv, rfl⟩⟩)
  refine ⟨hsf, hker, by omega, hK₁_card, hR_card, K₁', hK₁'_sub, hK₁'_abs, hK₁'_qk,
    Finset.card_singleton _, by rw [Finset.card_singleton, Fintype.card_fin]; omega⟩

end HalfIntegralScarfReduction

section Section2Axioms

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.exists_minimal_absorbing_trim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_minimal_absorbing_trim

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.hall_no_trim_of_fractional_perfect_matching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hall_no_trim_of_fractional_perfect_matching

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.exists_kernelOn_of_no_oddDirectedCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_kernelOn_of_no_oddDirectedCycle

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.isKernelPerfect_of_no_oddDirectedCycle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKernelPerfect_of_no_oddDirectedCycle

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.full_richardson_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms full_richardson_theorem

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.halfIntegral_es_lifting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms halfIntegral_es_lifting

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_directed_odd_unicyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_directed_odd_unicyclic

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.iterated_scarf_core_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iterated_scarf_core_reduction

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_half_integral_es_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_half_integral_es_reduction

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.obstruction_O1_bidirected_star' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obstruction_O1_bidirected_star

end Section2Axioms

/-! ## Section 3: Theorem 1.2 — Nemhauser–Trotter Maximal-Deficiency KP Separator Closure -/

section NemhauserTrotterKPSeparator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **3-Line Elementary Nemhauser–Trotter Maximal-Deficiency Bound (Zero LP Duality!):**
If `I*` is an independent set maximizing `|I| - |N_G(I)|`, `S* := N_G(I*)`, and
`H* := V \ (I* ⊔ S*)`, then `|S*| ≤ |I*|` and every independent set `J ⊆ H*` satisfies
`2 * |J| ≤ |H*|`. -/
theorem nemhauser_trotter_max_deficiency_bound (D : Digraph V)
    (I_star : Finset V) (hI_ind : D.IsIndep I_star)
    (hI_max : ∀ I : Finset V, D.IsIndep I →
      (I.card : ℤ) - ((D.undirN I).card : ℤ) ≤
        (I_star.card : ℤ) - ((D.undirN I_star).card : ℤ)) :
    let S_star := D.undirN I_star
    let H_star := Finset.univ \ (I_star ∪ S_star)
    S_star.card ≤ I_star.card ∧
    ∀ J : Finset V, J ⊆ H_star → D.IsIndep J → 2 * J.card ≤ H_star.card := by
  intro S_star H_star
  have h0 : (0 : ℤ) ≤ (I_star.card : ℤ) - (S_star.card : ℤ) := by
    have h := hI_max ∅ D.isIndep_empty
    have hemp : D.undirN ∅ = ∅ := by ext v; simp [Digraph.mem_undirN]
    rw [Finset.card_empty, hemp, Finset.card_empty] at h
    simpa using h
  refine ⟨by omega, fun J hJH hJ_ind => ?_⟩
  have hdisj_IJ : Disjoint I_star J := Finset.disjoint_left.2 fun v hvI hvJ =>
    (Finset.mem_sdiff.1 (hJH hvJ)).2 (Finset.mem_union_left _ hvI)
  have hIJ_ind : D.IsIndep (I_star ∪ J) := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with huI | huJ
    · rcases Finset.mem_union.1 hv with hvI | hvJ
      · exact hI_ind u huI v hvI huv
      · exact (Finset.mem_sdiff.1 (hJH hvJ)).2 (Finset.mem_union_right _
          (D.mem_undirN.2 ⟨fun h => Finset.disjoint_left.1 hdisj_IJ h hvJ, u, huI, Or.inr huv⟩))
    · rcases Finset.mem_union.1 hv with hvI | hvJ
      · exact (Finset.mem_sdiff.1 (hJH huJ)).2 (Finset.mem_union_right _
          (D.mem_undirN.2 ⟨fun h => Finset.disjoint_left.1 hdisj_IJ h huJ, v, hvI, Or.inl huv⟩))
      · exact hJ_ind u huJ v hvJ huv
  have hN_sub : D.undirN (I_star ∪ J) ⊆ S_star ∪ (H_star \ J) := by
    intro u hu
    rcases D.mem_undirN.1 hu with ⟨hunot, _, _, _⟩
    have huI : u ∉ I_star := fun h => hunot (Finset.mem_union_left _ h)
    have huJ : u ∉ J := fun h => hunot (Finset.mem_union_right _ h)
    by_cases huS : u ∈ S_star
    · exact Finset.mem_union_left _ huS
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2
        ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ u, by simp [huI, huS]⟩, huJ⟩)
  have hdisj_SH : Disjoint S_star (H_star \ J) := Finset.disjoint_left.2 fun u huS huHJ =>
    (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 huHJ).1).2 (Finset.mem_union_right _ huS)
  have hN_le : (D.undirN (I_star ∪ J)).card ≤ S_star.card + (H_star.card - J.card) := by
    calc (D.undirN (I_star ∪ J)).card
        ≤ (S_star ∪ (H_star \ J)).card := Finset.card_le_card hN_sub
      _ = S_star.card + (H_star \ J).card := Finset.card_union_of_disjoint hdisj_SH
      _ = S_star.card + (H_star.card - J.card) := by rw [Finset.card_sdiff_of_subset hJH]
  have hmax := hI_max (I_star ∪ J) hIJ_ind
  rw [Finset.card_union_of_disjoint hdisj_IJ] at hmax
  have hJH_le : J.card ≤ H_star.card := Finset.card_le_card hJH
  dsimp only [S_star] at hN_le
  omega

/-- **Theorem 1.2 (`nemhauser_trotter_kp_separator_es_qk`):**
On any sink-free loopless digraph `D` (unbounded `Δ⁻, Δ⁺, χ(G)`), if the separator
`S* = N_G(I*)` of a maximal-deficiency independent set `I*` is kernel-perfect, then
`∃ Q, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ |V|` (and hence `2 * D.q2 ≤ |V|`). -/
theorem nemhauser_trotter_kp_separator_es_qk (D : Digraph V) (hsf : D.IsSinkFree)
    (I_star : Finset V) (hI_ind : D.IsIndep I_star)
    (hI_max : ∀ I : Finset V, D.IsIndep I →
      (I.card : ℤ) - ((D.undirN I).card : ℤ) ≤
        (I_star.card : ℤ) - ((D.undirN I_star).card : ℤ))
    (hS_kp : D.IsKernelPerfect (D.undirN I_star)) :
    (∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V) ∧
      2 * D.q2 ≤ Fintype.card V := by
  let S_star := D.undirN I_star
  let H_star := Finset.univ \ (I_star ∪ S_star)
  obtain ⟨hS_le_I, hH_ind⟩ := nemhauser_trotter_max_deficiency_bound D I_star hI_ind hI_max
  let W : Finset V := S_star ∪ H_star
  let U : Finset V := W \ D.closedIn S_star
  have hU_sub_H : U ⊆ H_star := by
    intro u hu
    rcases Finset.mem_sdiff.1 hu with ⟨huW, hunot⟩
    rcases Finset.mem_union.1 huW with huS | huH
    · exact (hunot (D.subset_closedIn S_star huS)).elim
    · exact huH
  obtain ⟨Q_U, hQU_sub, hQU_ind, hQU_abs⟩ := D.exists_quasiKernelOn U
  let S' : Finset V := S_star \ D.inN Q_U
  obtain ⟨K_S, hKS_sub, hKS_ind, hKS_abs⟩ := hS_kp S' Finset.sdiff_subset
  let Q : Finset V := Q_U ∪ K_S
  have hKS_S : K_S ⊆ S_star := hKS_sub.trans Finset.sdiff_subset
  have hQ_ind : D.IsIndep Q := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with huQ | huK
    · rcases Finset.mem_union.1 hv with hvQ | hvK
      · exact hQU_ind u huQ v hvQ huv
      · exact (Finset.mem_sdiff.1 (hQU_sub huQ)).2 (D.mem_closedIn.2 (Or.inr ⟨v, hKS_S hvK, huv⟩))
    · rcases Finset.mem_union.1 hv with hvQ | hvK
      · exact (Finset.mem_sdiff.1 (hKS_sub huK)).2 (D.mem_inN.2 ⟨v, hvQ, huv⟩)
      · exact hKS_ind u huK v hvK huv
  have hS_sub_clQ : S_star ⊆ D.closedIn Q := by
    intro s hs
    by_cases hsq : s ∈ D.inN Q_U
    · exact D.inN_subset_closedIn Q (D.inN_mono Finset.subset_union_left hsq)
    · exact D.closedIn_mono Finset.subset_union_right (hKS_abs (Finset.mem_sdiff.2 ⟨hs, hsq⟩))
  have hQ_qk : D.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun v => ?_⟩
    by_cases hvI : v ∈ I_star
    · obtain ⟨u, hvu⟩ := hsf v
      have huI : u ∉ I_star := fun h => hI_ind v hvI u h hvu
      have huS : u ∈ S_star := D.mem_undirN.2 ⟨huI, v, hvI, Or.inr hvu⟩
      exact D.mem_closedIn.2 (Or.inr ⟨u, hS_sub_clQ huS, hvu⟩)
    · have hvW : v ∈ W := by
        by_cases hvS : v ∈ S_star
        · exact Finset.mem_union_left _ hvS
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.2 ⟨Finset.mem_univ v, by simp [hvI, hvS]⟩)
      by_cases hvcl : v ∈ D.closedIn S_star
      · rcases D.mem_closedIn.1 hvcl with hvS | ⟨s, hsS, hvs⟩
        · exact D.subset_closedIn _ (hS_sub_clQ hvS)
        · exact D.mem_closedIn.2 (Or.inr ⟨s, hS_sub_clQ hsS, hvs⟩)
      · have hvU : v ∈ U := Finset.mem_sdiff.2 ⟨hvW, hvcl⟩
        have hv2 := hQU_abs hvU
        rw [Digraph.mem_closedInOn] at hv2
        rcases hv2.1 with h1 | ⟨y, hy, hvy⟩
        · rw [Digraph.mem_closedInOn] at h1
          exact D.subset_closedIn _
            (D.closedIn_mono Finset.subset_union_left (D.mem_closedIn.2 h1.1))
        · rw [Digraph.mem_closedInOn] at hy
          exact D.mem_closedIn.2 (Or.inr
            ⟨y, D.closedIn_mono Finset.subset_union_left (D.mem_closedIn.2 hy.1), hvy⟩)
  have hdisj_IS : Disjoint I_star S_star := Finset.disjoint_left.2 fun _ hvI hvS =>
    (D.mem_undirN.1 hvS).1 hvI
  have hcard_V : Fintype.card V = I_star.card + S_star.card + H_star.card := by
    rw [← Finset.card_univ, ← Finset.union_sdiff_of_subset (Finset.subset_univ (I_star ∪ S_star)),
      Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_union_of_disjoint hdisj_IS]
  have h2QU : 2 * Q_U.card ≤ H_star.card := hH_ind Q_U (hQU_sub.trans hU_sub_H) hQU_ind
  have hKS_le : K_S.card ≤ S_star.card := Finset.card_le_card hKS_S
  have hQ_le : Q.card ≤ Q_U.card + K_S.card := Finset.card_union_le Q_U K_S
  have hS_le_I' : S_star.card ≤ I_star.card := hS_le_I
  have h2Q : 2 * Q.card ≤ Fintype.card V := by omega
  exact ⟨⟨Q, hQ_qk, h2Q⟩, (Nat.mul_le_mul_left 2 (D.q2_le_of_isQuasiKernel hQ_qk)).trans h2Q⟩

/-- Any union of two independent sets is bipartite, hence contains no odd directed cycle and is
hereditarily kernel-perfect (arbitrary digons allowed). -/
theorem isKernelPerfect_of_bipartite (D : Digraph V) {A B : Finset V}
    (hA : D.IsIndep A) (hB : D.IsIndep B) : D.IsKernelPerfect (A ∪ B) := by
  refine isKernelPerfect_of_no_oddDirectedCycle D (A ∪ B) ?_
  rintro ⟨C, hCAB, ⟨_, hlen2, hadj⟩, hodd⟩
  have hlen_pos : 0 < C.length := by omega
  have halt : ∀ i : ℕ, (hi : i < C.length) →
      (C.get ⟨0, hlen_pos⟩ ∈ A → (i % 2 = 0 → C.get ⟨i, hi⟩ ∈ A) ∧
        (i % 2 = 1 → C.get ⟨i, hi⟩ ∈ B)) ∧
      (C.get ⟨0, hlen_pos⟩ ∉ A → (i % 2 = 0 → C.get ⟨i, hi⟩ ∈ B) ∧
        (i % 2 = 1 → C.get ⟨i, hi⟩ ∈ A)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hmem := hCAB _ (List.get_mem C ⟨0, hlen_pos⟩)
      refine ⟨fun h0 => ⟨fun _ => h0, fun h => by omega⟩,
        fun h0 => ⟨fun _ => (Finset.mem_union.1 hmem).resolve_left h0, fun h => by omega⟩⟩
    | succ i ihi =>
      intro hi
      have hi' : i < C.length := by omega
      have hstep := hadj ⟨i, hi'⟩
      have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hi
      have hfin : (⟨(i + 1) % C.length, Nat.mod_lt _ hlen_pos⟩ : Fin C.length) = ⟨i + 1, hi⟩ :=
        Fin.ext hmod
      rw [hfin] at hstep
      have hmem := hCAB _ (List.get_mem C ⟨i + 1, hi⟩)
      obtain ⟨hA0, hB0⟩ := ihi hi'
      constructor
      · intro h0
        constructor
        · intro hev
          have hiB : C.get ⟨i, hi'⟩ ∈ B := (hA0 h0).2 (by omega)
          exact (Finset.mem_union.1 hmem).resolve_right fun h => hB _ hiB _ h hstep
        · intro h1
          have hiA : C.get ⟨i, hi'⟩ ∈ A := (hA0 h0).1 (by omega)
          exact (Finset.mem_union.1 hmem).resolve_left fun h => hA _ hiA _ h hstep
      · intro h0
        constructor
        · intro hev
          have hiA : C.get ⟨i, hi'⟩ ∈ A := (hB0 h0).2 (by omega)
          exact (Finset.mem_union.1 hmem).resolve_left fun h => hA _ hiA _ h hstep
        · intro h1
          have hiB : C.get ⟨i, hi'⟩ ∈ B := (hB0 h0).1 (by omega)
          exact (Finset.mem_union.1 hmem).resolve_right fun h => hB _ hiB _ h hstep
  have hlast_step := hadj ⟨C.length - 1, by omega⟩
  have hmod_last : (C.length - 1 + 1) % C.length = 0 := by
    have : C.length - 1 + 1 = C.length := by omega
    rw [this, Nat.mod_self]
  have hfin_last : (⟨(C.length - 1 + 1) % C.length, Nat.mod_lt _ hlen_pos⟩ : Fin C.length) =
      ⟨0, hlen_pos⟩ := Fin.ext hmod_last
  rw [hfin_last] at hlast_step
  have hpar_last : (C.length - 1) % 2 = 0 := by omega
  obtain ⟨hA0, hB0⟩ := halt (C.length - 1) (by omega)
  by_cases h0 : C.get ⟨0, hlen_pos⟩ ∈ A
  · exact hA _ ((hA0 h0).1 hpar_last) _ h0 hlast_step
  · have h0B : C.get ⟨0, hlen_pos⟩ ∈ B :=
      (Finset.mem_union.1 (hCAB _ (List.get_mem C ⟨0, hlen_pos⟩))).resolve_left h0
    exact hB _ ((hB0 h0).1 hpar_last) _ h0B hlast_step

/-- Every `K₃`-free vertex subset of size `≤ 4` is bipartite, hence kernel-perfect. -/
theorem k3_free_card_le_four_isKernelPerfect (D : Digraph V) (hk3 : D.IsK3Free)
    {S : Finset V} (hcard : S.card ≤ 4) : D.IsKernelPerfect S := by
  classical
  let nbrOn : V → Finset V := fun a => S.filter fun v => v ≠ a ∧ D.undirAdj a v
  by_cases hex : ∃ a ∈ S, 2 ≤ (nbrOn a).card
  · obtain ⟨a, haS, hdeg⟩ := hex
    let A : Finset V := nbrOn a
    let B : Finset V := S \ A
    have hA_ind : D.IsIndep A := by
      intro u hu v hv huv
      have hu' := Finset.mem_filter.1 hu
      have hv' := Finset.mem_filter.1 hv
      have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
      exact hk3 a u v hu'.2.1.symm hne hv'.2.1.symm hu'.2.2 (Or.inl huv) hv'.2.2
    have hB_ind : D.IsIndep B := by
      intro x hx y hy hxy
      have hxS : x ∈ S := (Finset.mem_sdiff.1 hx).1
      have hyS : y ∈ S := (Finset.mem_sdiff.1 hy).1
      have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
      have haB : a ∈ B := Finset.mem_sdiff.2 ⟨haS, fun h => (Finset.mem_filter.1 h).2.1 rfl⟩
      have hxa : x ≠ a := fun h => (Finset.mem_sdiff.1 hy).2
        (Finset.mem_filter.2 ⟨hyS, fun hya => hxy_ne (h.trans hya.symm), h ▸ Or.inl hxy⟩)
      have hya : y ≠ a := fun h => (Finset.mem_sdiff.1 hx).2
        (Finset.mem_filter.2 ⟨hxS, fun hxa' => hxy_ne (hxa'.trans h.symm), h ▸ Or.inr hxy⟩)
      have hsub : ({a, x, y} : Finset V) ⊆ B := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have h3 : 3 ≤ B.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hxa.symm, hya.symm]),
          Finset.card_pair hxy_ne] at h1
        exact h1
      have hA_sub : A ⊆ S := Finset.filter_subset _ S
      have hB_card : B.card = S.card - A.card := Finset.card_sdiff_of_subset hA_sub
      have hA_ge : 2 ≤ A.card := hdeg
      omega
    have hS_eq : S = A ∪ B := (Finset.union_sdiff_of_subset (Finset.filter_subset _ S)).symm
    rw [hS_eq]
    exact isKernelPerfect_of_bipartite D hA_ind hB_ind
  · push Not at hex
    let indeps : Finset (Finset V) := S.powerset.filter D.IsIndep
    have hne : indeps.Nonempty :=
      ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), D.isIndep_empty⟩⟩
    obtain ⟨A, hA_mem, hA_max⟩ := indeps.exists_max_image Finset.card hne
    have hA_sub : A ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hA_mem).1
    have hA_ind : D.IsIndep A := (Finset.mem_filter.1 hA_mem).2
    let B : Finset V := S \ A
    have hB_ind : D.IsIndep B := by
      intro x hx y hy hxy
      have hxS : x ∈ S := (Finset.mem_sdiff.1 hx).1
      have hxA : x ∉ A := (Finset.mem_sdiff.1 hx).2
      have hyS : y ∈ S := (Finset.mem_sdiff.1 hy).1
      have hyA : y ∉ A := (Finset.mem_sdiff.1 hy).2
      have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
      have hnot_ind : ¬ D.IsIndep (insert x A) := by
        intro hind
        have hmem : insert x A ∈ indeps := Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.insert_subset hxS hA_sub), hind⟩
        have hle := hA_max (insert x A) hmem
        rw [Finset.card_insert_of_notMem hxA] at hle
        omega
      unfold Digraph.IsIndep at hnot_ind
      push Not at hnot_ind
      rcases hnot_ind with ⟨p, hp, q, hq, hpq⟩
      have hex_u : ∃ u ∈ A, D.undirAdj x u := by
        rcases Finset.mem_insert.1 hp with hpx | hpA
        · rcases Finset.mem_insert.1 hq with hqx | hqA
          · rw [hpx, hqx] at hpq; exact (D.loopless x hpq).elim
          · rw [hpx] at hpq; exact ⟨q, hqA, Or.inl hpq⟩
        · rcases Finset.mem_insert.1 hq with hqx | hqA
          · rw [hqx] at hpq; exact ⟨p, hpA, Or.inr hpq⟩
          · exact (hA_ind p hpA q hqA hpq).elim
      obtain ⟨u, huA, hxu⟩ := hex_u
      have huy : u ≠ y := fun h => hyA (h ▸ huA)
      have hux : u ≠ x := fun h => hxA (h ▸ huA)
      have hpair_sub : ({u, y} : Finset V) ⊆ nbrOn x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hA_sub huA, hux, hxu⟩
        · exact Finset.mem_filter.2 ⟨hyS, hxy_ne.symm, Or.inl hxy⟩
      have h2 : 2 ≤ (nbrOn x).card := by
        have h1 := Finset.card_le_card hpair_sub
        rwa [Finset.card_pair huy] at h1
      have hlt := hex x hxS
      omega
    have hS_eq : S = A ∪ B := (Finset.union_sdiff_of_subset hA_sub).symm
    rw [hS_eq]
    exact isKernelPerfect_of_bipartite D hA_ind hB_ind

/-- **Theorem 1.2 Corollary (`nemhauser_trotter_k3_free_small_separator_es_qk`):**
On every `K₃`-free sink-free digraph whose maximal-deficiency separator has `|S*| ≤ 4`,
`G[S*]` is bipartite hence kernel-perfect, giving `2 * D.q2 ≤ |V|`. -/
theorem nemhauser_trotter_k3_free_small_separator_es_qk (D : Digraph V)
    (hsf : D.IsSinkFree) (hk3 : D.IsK3Free)
    (I_star : Finset V) (hI_ind : D.IsIndep I_star)
    (hI_max : ∀ I : Finset V, D.IsIndep I →
      (I.card : ℤ) - ((D.undirN I).card : ℤ) ≤
        (I_star.card : ℤ) - ((D.undirN I_star).card : ℤ))
    (hS_small : (D.undirN I_star).card ≤ 4) :
    2 * D.q2 ≤ Fintype.card V :=
  (nemhauser_trotter_kp_separator_es_qk D hsf I_star hI_ind hI_max
    (k3_free_card_le_four_isKernelPerfect D hk3 hS_small)).2

end NemhauserTrotterKPSeparator

section Section3Axioms

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.nemhauser_trotter_max_deficiency_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nemhauser_trotter_max_deficiency_bound

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.nemhauser_trotter_kp_separator_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nemhauser_trotter_kp_separator_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.isKernelPerfect_of_bipartite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isKernelPerfect_of_bipartite

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.k3_free_card_le_four_isKernelPerfect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k3_free_card_le_four_isKernelPerfect

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.nemhauser_trotter_k3_free_small_separator_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nemhauser_trotter_k3_free_small_separator_es_qk

end Section3Axioms

/-! ## Section 4: Theorems 2.1–2.3 — KP Cover, Beck–Fiala, & Pipage Scarf-Core Closures -/

section FractionalKPCoverAndCoreLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Restricted Kernel-Perfect Target Lemma on any subset `H`: if `K ⊆ H` is kernel-perfect,
there exists a 2-quasi-kernel `Q_H` of `D[H]` satisfying `K ⊆ D.closedInOn H Q_H`. -/
private theorem exists_quasiKernelOn_absorbing_kp (D : Digraph V) {H K : Finset V}
    (hKH : K ⊆ H) (hK : D.IsKernelPerfect K) :
    ∃ Q_H : Finset V, D.IsQuasiKernelOn H Q_H ∧ K ⊆ D.closedInOn H Q_H := by
  classical
  let R : Finset V := H \ D.closedIn K
  have hRH : R ⊆ H := Finset.sdiff_subset
  obtain ⟨Q_R, hQR_sub, hQR_ind, hQR_abs⟩ := D.exists_quasiKernelOn R
  let K' : Finset V := K \ D.inN Q_R
  obtain ⟨K₀, hK₀_sub, hK₀_ind, hK₀_abs⟩ := hK K' Finset.sdiff_subset
  have hK₀_K : K₀ ⊆ K := hK₀_sub.trans Finset.sdiff_subset
  let Q_H : Finset V := Q_R ∪ K₀
  have hQH_sub : Q_H ⊆ H := Finset.union_subset (hQR_sub.trans hRH) (hK₀_K.trans hKH)
  have hQH_ind : D.IsIndep Q_H := by
    intro u hu v hv huv
    rcases Finset.mem_union.1 hu with huR | huK
    · rcases Finset.mem_union.1 hv with hvR | hvK
      · exact hQR_ind u huR v hvR huv
      · exact (Finset.mem_sdiff.1 (hQR_sub huR)).2 (D.mem_closedIn.2 (Or.inr ⟨v, hK₀_K hvK, huv⟩))
    · rcases Finset.mem_union.1 hv with hvR | hvK
      · exact (Finset.mem_sdiff.1 (hK₀_sub huK)).2 (D.mem_inN.2 ⟨v, hvR, huv⟩)
      · exact hK₀_ind u huK v hvK huv
  have hK_cl : K ⊆ D.closedInOn H Q_H := by
    intro x hxK
    rw [Digraph.mem_closedInOn]
    refine ⟨?_, hKH hxK⟩
    by_cases hxQ : x ∈ D.inN Q_R
    · rcases D.mem_inN.1 hxQ with ⟨q, hq, hxq⟩
      exact Or.inr ⟨q, Finset.mem_union_left _ hq, hxq⟩
    · have hxcl := hK₀_abs (Finset.mem_sdiff.2 ⟨hxK, hxQ⟩)
      rcases D.mem_closedIn.1 hxcl with hx0 | ⟨k, hk, hxk⟩
      · exact Or.inl (Finset.mem_union_right _ hx0)
      · exact Or.inr ⟨k, Finset.mem_union_right _ hk, hxk⟩
  refine ⟨Q_H, ⟨hQH_sub, hQH_ind, ?_⟩, hK_cl⟩
  intro v hvH
  by_cases hvcl : v ∈ D.closedIn K
  · rw [Digraph.mem_closedInOn]
    refine ⟨?_, hvH⟩
    rcases D.mem_closedIn.1 hvcl with hvK | ⟨k, hkK, hvk⟩
    · exact Or.inl (hK_cl hvK)
    · exact Or.inr ⟨k, hK_cl hkK, hvk⟩
  · have hvR : v ∈ R := Finset.mem_sdiff.2 ⟨hvH, hvcl⟩
    have hv2 := hQR_abs hvR
    rw [Digraph.mem_closedInOn] at hv2 ⊢
    refine ⟨?_, hvH⟩
    rcases hv2.1 with h1 | ⟨y, hy, hvy⟩
    · rw [Digraph.mem_closedInOn] at h1
      refine Or.inl (D.mem_closedInOn.2 ⟨?_, hvH⟩)
      rcases h1.1 with hvQ | ⟨q, hq, hvq⟩
      · exact Or.inl (Finset.mem_union_left _ hvQ)
      · exact Or.inr ⟨q, Finset.mem_union_left _ hq, hvq⟩
    · rw [Digraph.mem_closedInOn] at hy
      refine Or.inr ⟨y, D.mem_closedInOn.2 ⟨?_, hRH hy.2⟩, hvy⟩
      rcases hy.1 with hyQ | ⟨q, hq, hyq⟩
      · exact Or.inl (Finset.mem_union_left _ hyQ)
      · exact Or.inr ⟨q, Finset.mem_union_left _ hq, hyq⟩

/-- **Theorem 2.1a (`fractional_kp_cover_hasCovGe`):**
Every probability distribution over kernel-perfect subsets of `V` covering each vertex with
probability `≥ κ` yields weighted closed-neighborhood coverage `D.HasCovGe κ`. -/
theorem fractional_kp_cover_hasCovGe (D : Digraph V) {κ : ℝ}
    (hcov : D.HasKPCoverProb Finset.univ κ) : D.HasCovGe κ := by
  classical
  rcases hcov with ⟨μ, hμ_prob, hμ_cov⟩
  let KP : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter D.IsKernelPerfect
  intro f hf
  have hKP_ne : KP.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsum := hμ_prob.2.2
    change ∑ K ∈ KP, μ K = 1 at hsum
    rw [h, Finset.sum_empty] at hsum
    norm_num at hsum
  obtain ⟨K₀, hK₀_mem, hK₀_max⟩ := KP.exists_max_image (fun K => ∑ v ∈ K, f v) hKP_ne
  have hK₀_kp : D.IsKernelPerfect K₀ := (Finset.mem_filter.1 hK₀_mem).2
  have havg : κ * ∑ v : V, f v ≤ ∑ K ∈ KP, μ K * ∑ v ∈ K, f v := by
    have hswap : ∑ K ∈ KP, μ K * ∑ v ∈ K, f v =
        ∑ v : V, f v * ∑ K ∈ KP, (if v ∈ K then μ K else 0) := by
      have h1 : ∀ K ∈ KP, μ K * ∑ v ∈ K, f v = ∑ v : V, (if v ∈ K then f v * μ K else 0) := by
        intro K _
        rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := hμ_cov v (Finset.mem_univ v)
    change κ ≤ ∑ K ∈ KP, (if v ∈ K then μ K else 0) at hv
    have hfv := hf v
    nlinarith
  have hmax_ge : ∑ K ∈ KP, μ K * ∑ v ∈ K, f v ≤ ∑ v ∈ K₀, f v := by
    calc ∑ K ∈ KP, μ K * ∑ v ∈ K, f v
        ≤ ∑ K ∈ KP, μ K * ∑ v ∈ K₀, f v :=
          Finset.sum_le_sum fun K hK =>
            mul_le_mul_of_nonneg_left (hK₀_max K hK) (hμ_prob.1 K hK)
      _ = (∑ K ∈ KP, μ K) * ∑ v ∈ K₀, f v := (Finset.sum_mul _ _ _).symm
      _ = ∑ v ∈ K₀, f v := by rw [hμ_prob.2.2, one_mul]
  obtain ⟨Q, hQ_qk, hK₀_cl, _⟩ := D.exists_quasiKernel_absorbing_kp hK₀_kp
  have hcl_ge : ∑ v ∈ K₀, f v ≤ ∑ v ∈ D.closedIn Q, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg hK₀_cl fun v _ _ => hf v
  exact ⟨Q, hQ_qk, havg.trans (hmax_ge.trans hcl_ge)⟩

/-- **Theorem 2.1b (`two_kp_partition_es_qk`):**
Any 2-kernel-perfect cover `K₁ ∪ K₂ = Finset.univ` unconditionally gives `D.HasCovGe (1 / 2)`
and, on sink-free `D`, gives fractional QK load `D.HasQKLoadLe (1 / 2)` (`vQK(D) ≤ 1 / 2`)
and `2 * D.q2 ≤ |V|`. -/
theorem two_kp_partition_es_qk (D : Digraph V) {K₁ K₂ : Finset V}
    (hcov : K₁ ∪ K₂ = Finset.univ) (hKP₁ : D.IsKernelPerfect K₁) (hKP₂ : D.IsKernelPerfect K₂) :
    D.HasCovGe (1 / 2 : ℝ) ∧
    (D.IsSinkFree → D.HasQKLoadLe (1 / 2 : ℝ) ∧ 2 * D.q2 ≤ Fintype.card V) := by
  classical
  have hT : ∀ T : Finset V, D.HasKPCoverProb T (1 / 2 : ℝ) := by
    intro T
    let A : Finset V := K₁ ∩ T
    let B : Finset V := K₂ ∩ T
    let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
    have hA_mem : A ∈ KP := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
        fun U hU => hKP₁ U (hU.trans Finset.inter_subset_left)⟩
    have hB_mem : B ∈ KP := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 Finset.inter_subset_right,
        fun U hU => hKP₂ U (hU.trans Finset.inter_subset_left)⟩
    let μ : Finset V → ℝ := fun X =>
      (if X = A then (1 / 2 : ℝ) else 0) + (if X = B then (1 / 2 : ℝ) else 0)
    refine ⟨μ, ⟨fun X _ => by dsimp [μ]; split_ifs <;> norm_num, fun X hX => ?_, ?_⟩, ?_⟩
    · have hXA : X ≠ A := fun h => hX (h ▸ hA_mem)
      have hXB : X ≠ B := fun h => hX (h ▸ hB_mem)
      simp [μ, hXA, hXB]
    · change ∑ X ∈ KP, μ X = 1
      dsimp only [μ]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' KP A, Finset.sum_ite_eq' KP B,
        ite_eq_left_iff.2 fun h => (h hA_mem).elim, ite_eq_left_iff.2 fun h => (h hB_mem).elim]
      norm_num
    · intro v hvT
      change (1 / 2 : ℝ) ≤ ∑ X ∈ KP, (if v ∈ X then μ X else 0)
      have hsplit : ∑ X ∈ KP, (if v ∈ X then μ X else 0) =
          (∑ X ∈ KP, if X = A then (if v ∈ X then (1 / 2 : ℝ) else 0) else 0) +
          (∑ X ∈ KP, if X = B then (if v ∈ X then (1 / 2 : ℝ) else 0) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun X _ => ?_
        dsimp only [μ]
        split_ifs <;> ring
      rw [hsplit, Finset.sum_ite_eq' KP A, Finset.sum_ite_eq' KP B,
        ite_eq_left_iff.2 fun h => (h hA_mem).elim, ite_eq_left_iff.2 fun h => (h hB_mem).elim]
      have hv_u : v ∈ K₁ ∪ K₂ := hcov.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.1 hv_u with hv1 | hv2
      · have hvA : v ∈ A := Finset.mem_inter.2 ⟨hv1, hvT⟩
        rw [ite_eq_left_iff.2 fun h => (h hvA).elim]
        split_ifs <;> norm_num
      · have hvB : v ∈ B := Finset.mem_inter.2 ⟨hv2, hvT⟩
        rw [ite_eq_left_iff.2 fun h => (h hvB).elim]
        split_ifs <;> norm_num
  refine ⟨fractional_kp_cover_hasCovGe D (hT Finset.univ), fun hsf => ?_⟩
  have hload : D.HasQKLoadLe (1 / 2 : ℝ) := by
    have h := D.kp_cover_exit_hasQKLoadLe hsf (le_refl (1 / 2 : ℝ))
      (fun S _ ex _ => hT (S.image ex))
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rwa [hhalf] at h
  have hq2_real : (D.q2 : ℝ) ≤ (1 / 2 : ℝ) * (Fintype.card V : ℝ) :=
    D.q2_le_of_hasQKLoadLe hload
  have hq2_nat : 2 * D.q2 ≤ Fintype.card V := by
    have h2 : ((2 * D.q2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  exact ⟨hload, hq2_nat⟩

/-- Lifting any `k`-KP cover of the iterated Scarf `1/2`-core `scarfCore D` to global weighted
coverage `D.HasCovGe (1 / k)`. -/
theorem scarfCore_k_kp_hasCovGe (D : Digraph V) {k : ℕ} (hk : 1 ≤ k)
    (K : Fin k → Finset V) (hcov : ∀ v ∈ scarfCore D, ∃ c : Fin k, v ∈ K c)
    (hkp : ∀ c : Fin k, D.IsKernelPerfect (K c)) :
    D.HasCovGe (1 / (k : ℝ)) := by
  classical
  obtain ⟨K₁, R, _, hker, _⟩ := iterated_scarf_core_reduction D
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hinv_le1 : (1 / (k : ℝ)) ≤ 1 := by
    rw [div_le_one hk_pos]; exact_mod_cast hk
  refine (halfIntegral_es_lifting D hker).2.1 (1 / (k : ℝ)) hinv_le1 fun f hf => ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_max⟩ :=
    (Finset.univ : Finset (Fin k)).exists_max_image (fun c => ∑ v ∈ K c ∩ scarfCore D, f v) hne
  have hsum_le : ∑ v ∈ scarfCore D, f v ≤ ∑ c : Fin k, ∑ v ∈ K c ∩ scarfCore D, f v := by
    have hrew : ∑ c : Fin k, ∑ v ∈ K c ∩ scarfCore D, f v =
        ∑ v ∈ scarfCore D, ∑ c : Fin k, (if v ∈ K c then f v else 0) := by
      have h1 : ∀ c : Fin k, ∑ v ∈ K c ∩ scarfCore D, f v =
          ∑ v ∈ scarfCore D, (if v ∈ K c then f v else 0) := fun c => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
      rw [Finset.sum_congr rfl fun c _ => h1 c, Finset.sum_comm]
    rw [hrew]
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨c, hvc⟩ := hcov v hv
    calc f v = (if v ∈ K c then f v else 0) := by simp [hvc]
      _ ≤ ∑ c' : Fin k, (if v ∈ K c' then f v else 0) :=
          Finset.single_le_sum (f := fun c' : Fin k => if v ∈ K c' then f v else 0)
            (fun c' _ => by split_ifs <;> [exact hf v; exact le_rfl]) (Finset.mem_univ c)
  have havg : (1 / (k : ℝ)) * ∑ v ∈ scarfCore D, f v ≤ ∑ v ∈ K c₀ ∩ scarfCore D, f v := by
    have hup : ∑ c : Fin k, ∑ v ∈ K c ∩ scarfCore D, f v ≤
        (k : ℝ) * ∑ v ∈ K c₀ ∩ scarfCore D, f v := by
      calc ∑ c : Fin k, ∑ v ∈ K c ∩ scarfCore D, f v
          ≤ ∑ _c : Fin k, ∑ v ∈ K c₀ ∩ scarfCore D, f v :=
            Finset.sum_le_sum fun c _ => hc₀_max c (Finset.mem_univ c)
        _ = (k : ℝ) * ∑ v ∈ K c₀ ∩ scarfCore D, f v := by simp
    rw [one_div, inv_mul_le_iff₀ hk_pos]
    exact hsum_le.trans hup
  have hKc₀_kp : D.IsKernelPerfect (K c₀ ∩ scarfCore D) :=
    fun U hU => hkp c₀ U (hU.trans Finset.inter_subset_left)
  obtain ⟨Q_H, hQH, hcl⟩ := exists_quasiKernelOn_absorbing_kp D Finset.inter_subset_right hKc₀_kp
  have hcl_ge : ∑ v ∈ K c₀ ∩ scarfCore D, f v ≤ ∑ v ∈ D.closedInOn (scarfCore D) Q_H, f v :=
    Finset.sum_le_sum_of_subset_of_nonneg hcl fun v _ _ => hf v
  exact ⟨Q_H, hQH, havg.trans hcl_ge⟩

/-- Lifting any 2-KP cover of `scarfCore D` to `D.HasCovGe (1 / 2)` and (when sink-free)
`2 * D.q2 ≤ |V|`. -/
theorem scarfCore_two_kp_es_qk (D : Digraph V) {K₁ K₂ : Finset V}
    (hcov : scarfCore D ⊆ K₁ ∪ K₂) (hkp₁ : D.IsKernelPerfect K₁) (hkp₂ : D.IsKernelPerfect K₂) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  let K : Fin 2 → Finset V := Fin.cases K₁ (fun _ => K₂)
  have hcov2 : ∀ v ∈ scarfCore D, ∃ c : Fin 2, v ∈ K c := by
    intro v hv
    rcases Finset.mem_union.1 (hcov hv) with h1 | h2
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
  have hkp2 : ∀ c : Fin 2, D.IsKernelPerfect (K c) := by
    intro c
    fin_cases c
    · exact hkp₁
    · exact hkp₂
  have hcov_half : D.HasCovGe (1 / 2 : ℝ) := by
    simpa using scarfCore_k_kp_hasCovGe D (by omega : 1 ≤ 2) K hcov2 hkp2
  exact ⟨hcov_half, fun hsf => D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov_half⟩

end FractionalKPCoverAndCoreLifting

section BeckFialaEngine

open Classical in
/-- Strictly fractional ("floating") coordinates of `x : α → ℝ` in `(0, 1)`. -/
noncomputable def floatingSet {α : Type*} [Fintype α] (x : α → ℝ) : Finset α :=
  Finset.univ.filter fun a => 0 < x a ∧ x a < 1

private lemma exists_ne_zero_ker_of_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (T : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (hcard : Fintype.card β < Fintype.card α) :
    ∃ d : α → ℝ, d ≠ 0 ∧ T d = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker T
  have h2 : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (β → ℝ) :=
    Submodule.finrank_le (LinearMap.range T)
  rw [Module.finrank_fintype_fun_eq_card ℝ] at h1 h2
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨d, hd_ne, LinearMap.mem_ker.mp hd_mem⟩

private lemma box_step_exists {α : Type*} [Fintype α]
    (x : α → ℝ) (hx : ∀ a, 0 ≤ x a ∧ x a ≤ 1) (c : α → ℝ)
    (d : α → ℝ) (hd_ne : d ≠ 0) (hd_supp : ∀ a, a ∉ floatingSet x → d a = 0) :
    ∃ s : ℝ,
      (∀ a, 0 ≤ x a + s * d a ∧ x a + s * d a ≤ 1) ∧
      (∀ a, a ∉ floatingSet x → x a + s * d a = x a) ∧
      (floatingSet (fun a => x a + s * d a)).card < (floatingSet x).card ∧
      (∑ a, c a * (x a + s * d a) ≤ ∑ a, c a * x a) := by
  classical
  let sign : ℝ := if ∑ a, c a * d a ≤ 0 then 1 else -1
  let d' : α → ℝ := fun a => sign * d a
  have hsign_ne : sign ≠ 0 := by dsimp [sign]; split_ifs <;> norm_num
  have hd'_ne : d' ≠ 0 := by
    intro h
    apply hd_ne
    funext a
    have ha := congrFun h a
    dsimp [d'] at ha
    exact (mul_eq_zero.mp ha).resolve_left hsign_ne
  have hd'_supp : ∀ a, a ∉ floatingSet x → d' a = 0 := fun a ha => by simp [d', hd_supp a ha]
  have hcost_le : ∑ a, c a * d' a ≤ 0 := by
    have hmul : ∑ a, c a * d' a = sign * ∑ a, c a * d a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by dsimp [d']; ring
    rw [hmul]; dsimp [sign]; split_ifs with h <;> linarith
  let K : Finset α := Finset.univ.filter fun a => d' a ≠ 0
  have hK_ne : K.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hd'_ne; funext a; by_contra hne
    have : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
    rw [hempty] at this; exact Finset.notMem_empty a this
  let step : α → ℝ := fun a => if 0 < d' a then (1 - x a) / d' a else (-x a) / d' a
  obtain ⟨a₀, ha₀_mem, ha₀_min⟩ := K.exists_min_image step hK_ne
  let t : ℝ := step a₀
  have hstep_pos : ∀ a ∈ K, 0 < step a := by
    intro a ha
    have hda : d' a ≠ 0 := (Finset.mem_filter.mp ha).2
    have haF : a ∈ floatingSet x := by
      by_contra hnot; exact hda (hd'_supp a hnot)
    have hxa : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
    dsimp [step]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · exact div_pos_of_neg_of_neg (by linarith) (lt_of_le_of_ne (not_lt.mp hpos) hda)
  have ht_pos : 0 < t := hstep_pos a₀ ha₀_mem
  refine ⟨t * sign, ?_, ?_, ?_, ?_⟩
  · intro a
    have heq : x a + t * sign * d a = x a + t * d' a := by dsimp [d']; ring
    rw [heq]
    by_cases hda : d' a = 0
    · simp [hda, hx a]
    · have haK : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hda⟩
      have ht_le : t ≤ step a := ha₀_min a haK
      have hxa := hx a
      by_cases hpos : 0 < d' a
      · have hle : t * d' a ≤ 1 - x a := by
          have hs : step a = (1 - x a) / d' a := by simp [step, hpos]
          rw [hs] at ht_le; exact (le_div_iff₀ hpos).mp ht_le
        constructor <;> nlinarith
      · have hneg : d' a < 0 := lt_of_le_of_ne (not_lt.mp hpos) hda
        have hle : -x a ≤ t * d' a := by
          have hs : step a = (-x a) / d' a := by simp [step, hpos]
          rw [hs] at ht_le; exact (le_div_iff_of_neg hneg).mp ht_le
        constructor <;> nlinarith
  · intro a ha; simp [hd_supp a ha]
  · have hsub : floatingSet (fun a => x a + t * sign * d a) ⊆ (floatingSet x).erase a₀ := by
      intro a ha
      have ha_flt := (Finset.mem_filter.mp ha).2
      have ha_ne : a ≠ a₀ := by
        intro heq_a; rw [heq_a] at ha_flt; dsimp only at ha_flt
        have hda₀ : d' a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
        have hval : x a₀ + t * sign * d a₀ = x a₀ + t * d' a₀ := by dsimp [d']; ring
        rw [hval] at ha_flt; dsimp [t, step] at ha_flt
        split_ifs at ha_flt with hpos
        · have h1 : (1 - x a₀) / d' a₀ * d' a₀ = 1 - x a₀ := div_mul_cancel₀ _ hda₀
          linarith
        · have h0 : (-x a₀) / d' a₀ * d' a₀ = -x a₀ := div_mul_cancel₀ _ hda₀
          linarith
      have ha_in : a ∈ floatingSet x := by
        by_contra hnot
        have hda : d a = 0 := hd_supp a hnot
        simp only [hda, mul_zero, add_zero] at ha_flt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha_flt⟩)
      exact Finset.mem_erase.mpr ⟨ha_ne, ha_in⟩
    have ha₀_flt : a₀ ∈ floatingSet x := by
      by_contra hnot; exact (Finset.mem_filter.mp ha₀_mem).2 (hd'_supp a₀ hnot)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem ha₀_flt)
  · have hsum : ∑ a, c a * (x a + t * sign * d a) =
        (∑ a, c a * x a) + t * (∑ a, c a * d' a) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by dsimp [d']; ring
    rw [hsum]; nlinarith

open Classical in
/-- **Self-Contained Sign-Guided Matrix Beck–Fiala Rounding (`matrix_beck_fiala_rounding`):**
For any column-`Δ`-sparse matrix `A : I → V → ℝ`, `x₀ ∈ [0, 1]^V`, and linear objective `c`,
deterministically produces `χ ∈ {0, 1}^V` with zero objective loss and strict discrepancy
`< Δ · M` on every row. -/
theorem matrix_beck_fiala_rounding {V I : Type*} [Fintype V] [Fintype I]
    (A : I → V → ℝ) (Δ : ℕ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun i : I => A i v ≠ 0).card ≤ Δ)
    (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1) (c : V → ℝ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∑ v, c v * χ v ≤ ∑ v, c v * x₀ v) ∧
      (∀ i : I, ∀ M : ℝ, (∀ v, |A i v| ≤ M) →
        (∑ v, A i v * (χ v - x₀ v) = 0) ∨
        |∑ v, A i v * (χ v - x₀ v)| < (Δ : ℝ) * M) := by
  classical
  have hstrong :
      ∀ n : ℕ, ∀ x : V → ℝ, (floatingSet x).card = n → (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
        ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
          (∀ v, v ∉ floatingSet x → χ v = x v) ∧
          (∑ v, c v * χ v ≤ ∑ v, c v * x v) ∧
          (∀ i : I, ∀ M : ℝ, (∀ v, |A i v| ≤ M) →
            let Si := (floatingSet x).filter fun v => A i v ≠ 0
            (Si.card = 0 ∧ ∑ v, A i v * (χ v - x v) = 0) ∨
            (0 < Si.card ∧ |∑ v, A i v * (χ v - x v)| < ((min Si.card Δ : ℕ) : ℝ) * M)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx
      by_cases hF : (floatingSet x).card = 0
      · refine ⟨x, ?_, fun _ _ => rfl, le_rfl, ?_⟩
        · intro v
          have hv : v ∉ floatingSet x := by
            rw [Finset.card_eq_zero.mp hF]; exact Finset.notMem_empty v
          have hxv := hx v
          simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_lt] at hv
          by_cases h0 : x v = 0
          · exact Or.inl h0
          · exact Or.inr (by linarith [hv (lt_of_le_of_ne hxv.1 (Ne.symm h0)), hxv.2])
        · intro i M _
          left; rw [Finset.card_eq_zero] at hF; simp [hF]
      · let F := floatingSet x
        have hF_pos : 0 < F.card := Nat.pos_of_ne_zero hF
        let B : Finset I := Finset.univ.filter fun i : I =>
          Δ < (F.filter fun v => A i v ≠ 0).card
        have hB_lt_F : B.card < F.card := by
          have hlow : (Δ + 1) * B.card ≤ ∑ i ∈ B, (F.filter fun v => A i v ≠ 0).card := by
            have h1 : B.card • (Δ + 1) ≤ ∑ i ∈ B, (F.filter fun v => A i v ≠ 0).card :=
              Finset.card_nsmul_le_sum B _ (Δ + 1) fun i hi => (Finset.mem_filter.mp hi).2
            simpa [smul_eq_mul, mul_comm] using h1
          have hswap : ∑ i ∈ B, (F.filter fun v => A i v ≠ 0).card =
              ∑ v ∈ F, (B.filter fun i => A i v ≠ 0).card := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
          have hup : ∑ v ∈ F, (B.filter fun i => A i v ≠ 0).card ≤ Δ * F.card := by
            calc ∑ v ∈ F, (B.filter fun i => A i v ≠ 0).card
                ≤ ∑ v ∈ F, (Finset.univ.filter fun i : I => A i v ≠ 0).card :=
                  Finset.sum_le_sum fun v _ =>
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
              _ ≤ ∑ _v ∈ F, Δ := Finset.sum_le_sum fun v _ => hdeg v
              _ = Δ * F.card := by simp [mul_comm]
          have hstrict : (Δ + 1) * B.card < (Δ + 1) * F.card := by nlinarith
          exact Nat.lt_of_mul_lt_mul_left hstrict
        let T : ({v : V // v ∈ F} → ℝ) →ₗ[ℝ] ({i : I // i ∈ B} → ℝ) :=
          { toFun := fun d i => ∑ v : {v : V // v ∈ F}, A i.1 v.1 * d v
            map_add' := fun d₁ d₂ => by funext i; simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun r d => by funext i; simp [Finset.mul_sum, mul_left_comm] }
        have hcard_lt : Fintype.card {i : I // i ∈ B} < Fintype.card {v : V // v ∈ F} := by
          simpa [Fintype.card_coe] using hB_lt_F
        obtain ⟨d₀, hd₀_ne, hd₀_ker⟩ := exists_ne_zero_ker_of_card_lt T hcard_lt
        let d : V → ℝ := fun v => if hv : v ∈ F then d₀ ⟨v, hv⟩ else 0
        have hd_ne : d ≠ 0 := by
          intro h; apply hd₀_ne; funext v
          simpa [d, v.2] using congrFun h v.1
        have hd_supp : ∀ v, v ∉ F → d v = 0 := fun v hv =>
          dite_eq_right_iff.mpr fun h => absurd h hv
        obtain ⟨s, hx'_box, hx'_frz, hx'_card, hx'_cost⟩ := box_step_exists x hx c d hd_ne hd_supp
        let x' : V → ℝ := fun v => x v + s * d v
        have hx'_lt : (floatingSet x').card < n := by rw [← hcard]; exact hx'_card
        obtain ⟨χ, hχ_bin, hχ_frz, hχ_cost, hχ_disc⟩ := ih _ hx'_lt x' rfl hx'_box
        refine ⟨χ, hχ_bin, ?_, le_trans hχ_cost hx'_cost, ?_⟩
        · intro v hv
          have hv' : v ∉ floatingSet x' := by
            intro hmem
            have h1 := (Finset.mem_filter.mp hmem).2
            dsimp only [x'] at h1; rw [hx'_frz v hv] at h1
            exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
          rw [hχ_frz v hv']; exact hx'_frz v hv
        · intro i M hM
          let Si := (floatingSet x).filter fun v => A i v ≠ 0
          change (Si.card = 0 ∧ ∑ v, A i v * (χ v - x v) = 0) ∨
            (0 < Si.card ∧ |∑ v, A i v * (χ v - x v)| < ((min Si.card Δ : ℕ) : ℝ) * M)
          by_cases hiB : i ∈ B
          · have hSi_gt : Δ < Si.card := (Finset.mem_filter.mp hiB).2
            have hSi_pos : 0 < Si.card := by omega
            have hmin_eq : min Si.card Δ = Δ := Nat.min_eq_right (le_of_lt hSi_gt)
            have hpres : ∑ v, A i v * (x' v - x v) = 0 := by
              have hstep : ∑ v, A i v * (x' v - x v) = s * ∑ v ∈ F, A i v * d v := by
                rw [Finset.mul_sum]
                have hsplit : ∑ v : V, A i v * (x' v - x v) =
                    ∑ v ∈ F, A i v * (x' v - x v) := by
                  symm
                  refine Finset.sum_subset (Finset.subset_univ F) fun v _ hv => ?_
                  simp [x', hd_supp v hv]
                rw [hsplit]
                exact Finset.sum_congr rfl fun v _ => by dsimp [x']; ring
              have hker_i : ∑ v ∈ F, A i v * d v = 0 := by
                have h0 := congrFun hd₀_ker ⟨i, hiB⟩
                dsimp [T] at h0
                rw [← Finset.sum_coe_sort F (fun v => A i v * d v), ← h0]
                exact Finset.sum_congr rfl fun v _ => by simp [d, v.2]
              rw [hstep, hker_i, mul_zero]
            have hdiff : ∑ v, A i v * (χ v - x v) = ∑ v, A i v * (χ v - x' v) := by
              have hadd : ∑ v, A i v * (χ v - x v) =
                  (∑ v, A i v * (χ v - x' v)) + ∑ v, A i v * (x' v - x v) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun v _ => by ring
              rw [hadd, hpres, add_zero]
            rw [hdiff]
            rcases hχ_disc i M hM with ⟨_, hzero⟩ | ⟨_, hlt'⟩
            · right; refine ⟨hSi_pos, ?_⟩
              rw [hzero, abs_zero, hmin_eq]
              obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hSi_pos
              have hne0 : A i v₀ ≠ 0 := (Finset.mem_filter.mp hv₀).2
              have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hne0) (hM v₀)
              have hΔ_pos : 0 < Δ := by
                have h1 : 1 ≤ (Finset.univ.filter fun j : I => A j v₀ ≠ 0).card :=
                  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne0⟩⟩
                exact lt_of_lt_of_le (by omega) (hdeg v₀)
              exact mul_pos (Nat.cast_pos.mpr hΔ_pos) hM_pos
            · right; refine ⟨hSi_pos, ?_⟩
              obtain ⟨v₀, _⟩ := Finset.card_pos.mp hSi_pos
              have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (A i v₀)) (hM v₀)
              have hmin_le : ((min ((floatingSet x').filter fun v => A i v ≠ 0).card Δ : ℕ) : ℝ) ≤
                  ((min Si.card Δ : ℕ) : ℝ) := by
                rw [hmin_eq]; exact_mod_cast Nat.min_le_right _ _
              exact lt_of_lt_of_le hlt' (mul_le_mul_of_nonneg_right hmin_le hM_nonneg)
          · have hSi_le : Si.card ≤ Δ := not_lt.mp fun hgt =>
              hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)
            have hmin_eq : min Si.card Δ = Si.card := Nat.min_eq_left hSi_le
            have hsum_eq : ∑ v, A i v * (χ v - x v) = ∑ v ∈ Si, A i v * (χ v - x v) := by
              symm
              refine Finset.sum_subset (Finset.subset_univ Si) fun v _ hv => ?_
              by_cases hA : A i v = 0
              · simp [hA]
              · have hvF : v ∉ floatingSet x := fun hmem => hv (Finset.mem_filter.mpr ⟨hmem, hA⟩)
                have hv' : v ∉ floatingSet x' := by
                  intro hmem; have h1 := (Finset.mem_filter.mp hmem).2
                  dsimp only [x'] at h1; rw [hx'_frz v hvF] at h1
                  exact hvF (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
                have hx'eq : x' v = x v := hx'_frz v hvF
                rw [hχ_frz v hv', hx'eq, sub_self, mul_zero]
            by_cases hSi0 : Si.card = 0
            · left; refine ⟨hSi0, ?_⟩
              rw [hsum_eq, Finset.card_eq_zero.mp hSi0, Finset.sum_empty]
            · right
              have hSi_pos : 0 < Si.card := Nat.pos_of_ne_zero hSi0
              refine ⟨hSi_pos, ?_⟩
              rw [hsum_eq, hmin_eq]
              have hterm : ∀ v ∈ Si, |A i v * (χ v - x v)| < M := by
                intro v hv
                have hvF : v ∈ floatingSet x := (Finset.mem_filter.mp hv).1
                have hA : A i v ≠ 0 := (Finset.mem_filter.mp hv).2
                have hxv := (Finset.mem_filter.mp hvF).2
                have hdiff_lt : |χ v - x v| < 1 := by
                  rcases hχ_bin v with h0 | h1
                  · rw [h0, zero_sub, abs_neg, abs_of_pos hxv.1]; exact hxv.2
                  · rw [h1, abs_of_pos (by linarith)]; linarith
                rw [abs_mul]
                have h1 : |A i v| * |χ v - x v| < |A i v| * 1 :=
                  mul_lt_mul_of_pos_left hdiff_lt (abs_pos.mpr hA)
                linarith [hM v]
              calc |∑ v ∈ Si, A i v * (χ v - x v)|
                  ≤ ∑ v ∈ Si, |A i v * (χ v - x v)| := Finset.abs_sum_le_sum_abs _ _
                _ < ∑ _v ∈ Si, M :=
                  Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hSi_pos) hterm
                _ = (Si.card : ℝ) * M := by simp
  obtain ⟨χ, hbin, _, hcost, hdisc⟩ := hstrong (floatingSet x₀).card x₀ rfl hx₀
  refine ⟨χ, hbin, hcost, fun i M hM => ?_⟩
  rcases hdisc i M hM with ⟨_, h0⟩ | ⟨hpos, hlt⟩
  · exact Or.inl h0
  · right
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp hpos
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (A i v₀)) (hM v₀)
    have hle : ((min ((floatingSet x₀).filter fun v => A i v ≠ 0).card Δ : ℕ) : ℝ) ≤ (Δ : ℝ) := by
      exact_mod_cast Nat.min_le_right _ _
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hle hM_nonneg)

open Classical in
/-- **Self-Contained Sign-Guided `{-1, +1}` Beck–Fiala Two-Coloring (`beck_fiala_two_color`):**
Every hypergraph of max degree `≤ Δ` (`Δ ≥ 1`) admits `σ : V → {-1, +1}` with discrepancy
`≤ 2Δ - 1` on every edge, tightening to `≤ 2Δ - 2` on every even-cardinality edge, and
balanced `+1`-class `|σ⁻¹(+1)| ≤ ⌊|V|/2⌋`. -/
theorem beck_fiala_two_color {V E : Type*} [Fintype V] [Fintype E]
    (H : E → Finset V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ v : V, (Finset.univ.filter fun e : E => v ∈ H e).card ≤ Δ) :
    ∃ σ : V → ℤ, (∀ v, σ v = -1 ∨ σ v = 1) ∧
      (Finset.univ.filter fun v => σ v = 1).card ≤ Fintype.card V / 2 ∧
      (∀ e : E, |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 1) ∧
      (∀ e : E, Even (H e).card → |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 2) := by
  classical
  let A : E → V → ℝ := fun e v => if v ∈ H e then 1 else 0
  have hA_deg : ∀ v : V, (Finset.univ.filter fun e : E => A e v ≠ 0).card ≤ Δ := by
    intro v
    have heq : (Finset.univ.filter fun e : E => A e v ≠ 0) =
        (Finset.univ.filter fun e : E => v ∈ H e) := by ext e; simp [A]
    rw [heq]; exact hdeg v
  obtain ⟨χ, hχ_bin, hχ_cost, hχ_disc⟩ :=
    matrix_beck_fiala_rounding A Δ hA_deg (fun _ => (1 / 2 : ℝ))
      (fun _ => ⟨by norm_num, by norm_num⟩) (fun _ => (1 : ℝ))
  let σ : V → ℤ := fun v => if χ v = 1 then 1 else -1
  have hσ_pm : ∀ v, σ v = -1 ∨ σ v = 1 := fun v => by dsimp [σ]; split_ifs <;> simp
  have hσ_cast : ∀ v, (σ v : ℝ) = 2 * (χ v - 1 / 2) := fun v => by
    rcases hχ_bin v with h0 | h1
    · simp only [σ, h0]; norm_num
    · simp only [σ, h1]; norm_num
  have hbal : (Finset.univ.filter fun v => σ v = 1).card ≤ Fintype.card V / 2 := by
    have hsum_chi : ∑ v : V, χ v = ((Finset.univ.filter fun v => σ v = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rcases hχ_bin v with h0 | h1
      · simp [σ, h0]
      · simp [σ, h1]
    have hcost' : ((Finset.univ.filter fun v => σ v = 1).card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have h1 : ∑ v : V, (1 : ℝ) * χ v = ∑ v : V, χ v := by simp
      have h2 : ∑ _v : V, (1 : ℝ) * (1 / 2 : ℝ) = (Fintype.card V : ℝ) / 2 := by
        simp [div_eq_mul_inv]
      rw [h1, h2, hsum_chi] at hχ_cost; exact hχ_cost
    have hnat : 2 * (Finset.univ.filter fun v => σ v = 1).card ≤ Fintype.card V := by
      have hreal : (2 * (Finset.univ.filter fun v => σ v = 1).card : ℝ) ≤ (Fintype.card V : ℝ) := by
        linarith
      exact_mod_cast hreal
    omega
  have hdisc_int : ∀ e : E, |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 1 := by
    intro e
    have hM : ∀ v : V, |A e v| ≤ (1 : ℝ) := fun v => by dsimp [A]; split_ifs <;> norm_num
    have hsum_eq : ((∑ v ∈ H e, σ v : ℤ) : ℝ) = 2 * ∑ v : V, A e v * (χ v - 1 / 2) := by
      have h1 : ∑ v : V, A e v * (χ v - 1 / 2) = ∑ v ∈ H e, (χ v - 1 / 2) := by simp [A]
      rw [h1, Finset.mul_sum, Int.cast_sum]
      exact Finset.sum_congr rfl fun v _ => hσ_cast v
    have hlt_real : |((∑ v ∈ H e, σ v : ℤ) : ℝ)| < ((2 * (Δ : ℤ) : ℤ) : ℝ) := by
      rw [hsum_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast
      rcases hχ_disc e 1 hM with h0 | hlt
      · rw [h0, abs_zero, mul_zero]
        have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        linarith
      · linarith
    have hlt_int : |∑ v ∈ H e, σ v| < 2 * (Δ : ℤ) := by
      have hcast : ((|∑ v ∈ H e, σ v| : ℤ) : ℝ) < ((2 * (Δ : ℤ) : ℤ) : ℝ) := by
        simpa [Int.cast_abs] using hlt_real
      exact_mod_cast hcast
    omega
  have heven : ∀ e : E, Even (H e).card → |∑ v ∈ H e, σ v| ≤ 2 * (Δ : ℤ) - 2 := by
    intro e ⟨m, hm⟩
    have hparity :
        ∑ v ∈ H e, σ v = 2 * (((H e).filter fun v => σ v = 1).card : ℤ) - ((H e).card : ℤ) := by
      have hrewrite :
          ∑ v ∈ H e, σ v = ∑ v ∈ H e, (2 * (if σ v = 1 then (1 : ℤ) else 0) - 1) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rcases hσ_pm v with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      rw [hrewrite, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
      simp
    have hbound := hdisc_int e
    have h2 : ∑ v ∈ H e, σ v = 2 * ((((H e).filter fun v => σ v = 1).card : ℤ) - (m : ℤ)) := by
      rw [hparity, hm]; push_cast; ring
    set k : ℤ := (((H e).filter fun v => σ v = 1).card : ℤ) - (m : ℤ)
    rw [h2] at hbound ⊢
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg (by omega)] at hbound ⊢; omega
    · rw [abs_of_neg (by omega)] at hbound ⊢; omega
  exact ⟨σ, hσ_pm, hbal, hdisc_int, heven⟩

end BeckFialaEngine

section PipageEngine

/-- Exact algebraic 1D pair-swap quadratic identity:
`t₂ q(t₁) + t₁ q(-t₂) - (t₁ + t₂) q(0) = C t₁ t₂ (t₁ + t₂)`. -/
theorem pipage_algebraic_convex_step (A B C t₁ t₂ : ℝ) :
    t₂ * (A + B * t₁ + C * t₁ ^ 2) + t₁ * (A + B * (-t₂) + C * (-t₂) ^ 2) -
      (t₁ + t₂) * A = C * t₁ * t₂ * (t₁ + t₂) := by
  ring

/-- Pure algebraic pair-concavity along intra-block swaps `e_u - e_v` (`u ≠ v` in the same block).
-/
def IsPairConcaveOn {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (Φ : (V → ℝ) → ℝ) : Prop :=
  ∀ x : V → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
  ∀ B ∈ blocks, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
  ∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
    (∀ w, 0 ≤ (x + t₁ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ∧
          (x + t₁ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ≤ 1) →
    (∀ w, 0 ≤ (x - t₂ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ∧
          (x - t₂ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1) : V → ℝ) w ≤ 1) →
    t₂ * Φ (x + t₁ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1)) +
    t₁ * Φ (x - t₂ • ((Pi.single u (1 : ℝ) : V → ℝ) - Pi.single v 1)) ≤ (t₁ + t₂) * Φ x

private lemma isPairConcaveOn_add {V : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} {Φ₁ Φ₂ : (V → ℝ) → ℝ}
    (h1 : IsPairConcaveOn blocks Φ₁) (h2 : IsPairConcaveOn blocks Φ₂) :
    IsPairConcaveOn blocks (fun x => Φ₁ x + Φ₂ x) := by
  intro x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  have h1' := h1 x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  have h2' := h2 x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  linarith

private lemma isPairConcaveOn_sum {V ι : Type*} [DecidableEq V]
    {blocks : Finset (Finset V)} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (Φ : ι → (V → ℝ) → ℝ) (hΦ : ∀ i ∈ s, IsPairConcaveOn blocks (Φ i)) :
    IsPairConcaveOn blocks (fun x => ∑ i ∈ s, w i * Φ i x) := by
  intro x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hstep := hΦ i hi x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
  have hwi := hw i hi
  nlinarith

private lemma isPairConcaveOn_prod_affine {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (S : Finset V) (a b : V → ℝ)
    (h0 : ∀ w ∈ S, 0 ≤ a w) (h1 : ∀ w ∈ S, 0 ≤ a w + b w)
    (hsign : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ b u * b v) :
    IsPairConcaveOn blocks (fun x => ∏ w ∈ S, (a w + b w * x w)) := by
  intro x hx B _ u _ v _ huv t₁ t₂ ht₁ ht₂ _ _
  let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
  have heval : ∀ t : ℝ, ∀ w : V,
      (x + t • d) w = x w + (if w = u then t else 0) - (if w = v then t else 0) := by
    intro t w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> ring
  have hneg : x - t₂ • d = x + (-t₂) • d := by funext w; simp [sub_eq_add_neg]
  rw [hneg]
  change t₂ * (∏ w ∈ S, (a w + b w * (x + t₁ • d) w)) +
      t₁ * (∏ w ∈ S, (a w + b w * (x + (-t₂) • d) w)) ≤
    (t₁ + t₂) * (∏ w ∈ S, (a w + b w * x w))
  have hprod_nonneg : ∀ T : Finset V, T ⊆ S → 0 ≤ ∏ w ∈ T, (a w + b w * x w) := by
    intro T hTS
    refine Finset.prod_nonneg fun w hw => ?_
    have hxw := hx w; have ha0 := h0 w (hTS hw); have ha1 := h1 w (hTS hw)
    have hlin : a w + b w * x w = (1 - x w) * a w + x w * (a w + b w) := by ring
    rw [hlin]; nlinarith
  by_cases huS : u ∈ S
  · by_cases hvS : v ∈ S
    · let S' := (S.erase u).erase v
      have hv_in_erase : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      have hsplit : ∀ y : V → ℝ,
          ∏ w ∈ S, (a w + b w * y w) =
            (a u + b u * y u) * (a v + b v * y v) * ∏ w ∈ S', (a w + b w * y w) := fun y => by
        rw [← Finset.mul_prod_erase S _ huS, ← Finset.mul_prod_erase (S.erase u) _ hv_in_erase]
        ring
      have hrest : ∀ t : ℝ,
          ∏ w ∈ S', (a w + b w * (x + t • d) w) = ∏ w ∈ S', (a w + b w * x w) := fun t => by
        refine Finset.prod_congr rfl fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp only [heval t w, hwu, hwv, ↓reduceIte]; ring
      set P := ∏ w ∈ S', (a w + b w * x w)
      have hP_nonneg : 0 ≤ P := hprod_nonneg S'
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      have hquad : ∀ t : ℝ,
          ∏ w ∈ S, (a w + b w * (x + t • d) w) =
            P * (a u + b u * x u) * (a v + b v * x v) +
            P * (b u * (a v + b v * x v) - b v * (a u + b u * x u)) * t +
            (-P * (b u * b v)) * t ^ 2 := fun t => by
        rw [hsplit (x + t • d), hrest t]
        have htu : (x + t • d) u = x u + t := by simp only [heval t u, huv, ↓reduceIte]; ring
        have htv : (x + t • d) v = x v - t := by simp only [heval t v, huv.symm, ↓reduceIte]; ring
        rw [htu, htv]; ring
      have h0eq : ∏ w ∈ S, (a w + b w * x w) = P * (a u + b u * x u) * (a v + b v * x v) := by
        rw [hsplit x]; ring
      rw [hquad t₁, hquad (-t₂), h0eq]
      have hstep := pipage_algebraic_convex_step
        (P * (a u + b u * x u) * (a v + b v * x v))
        (P * (b u * (a v + b v * x v) - b v * (a u + b u * x u)))
        (-P * (b u * b v)) t₁ t₂
      have hC_nonpos : -P * (b u * b v) ≤ 0 := by have := hsign u huS v hvS; nlinarith
      have hprod_nonpos : -P * (b u * b v) * t₁ * t₂ * (t₁ + t₂) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hC_nonpos (le_of_lt ht₁)) (le_of_lt ht₂))
          (by linarith)
      linarith
    · let S' := S.erase u
      have hlin : ∀ t : ℝ, ∏ w ∈ S, (a w + b w * (x + t • d) w) =
          (∏ w ∈ S', (a w + b w * x w)) * (a u + b u * x u) +
          (∏ w ∈ S', (a w + b w * x w)) * b u * t := fun t => by
        rw [← Finset.mul_prod_erase S _ huS]
        have htu : (x + t • d) u = x u + t := by simp only [heval t u, huv, ↓reduceIte]; ring
        have hrest : ∏ w ∈ S', (a w + b w * (x + t • d) w) = ∏ w ∈ S', (a w + b w * x w) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
          have hwv : w ≠ v := fun h => hvS (h ▸ Finset.mem_of_mem_erase hw)
          simp only [heval t w, hwu, hwv, ↓reduceIte]; ring
        rw [htu, hrest]; ring
      have h0eq : ∏ w ∈ S, (a w + b w * x w) =
          (∏ w ∈ S', (a w + b w * x w)) * (a u + b u * x u) := by
        rw [← Finset.mul_prod_erase S _ huS]; ring
      rw [hlin t₁, hlin (-t₂), h0eq]; linarith
  · by_cases hvS : v ∈ S
    · let S' := S.erase v
      have hlin : ∀ t : ℝ, ∏ w ∈ S, (a w + b w * (x + t • d) w) =
          (∏ w ∈ S', (a w + b w * x w)) * (a v + b v * x v) -
          (∏ w ∈ S', (a w + b w * x w)) * b v * t := fun t => by
        rw [← Finset.mul_prod_erase S _ hvS]
        have htv : (x + t • d) v = x v - t := by simp only [heval t v, huv.symm, ↓reduceIte]; ring
        have hrest : ∏ w ∈ S', (a w + b w * (x + t • d) w) = ∏ w ∈ S', (a w + b w * x w) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := fun h => huS (h ▸ Finset.mem_of_mem_erase hw)
          simp only [heval t w, hwu, hwv, ↓reduceIte]; ring
        rw [htv, hrest]; ring
      have h0eq : ∏ w ∈ S, (a w + b w * x w) =
          (∏ w ∈ S', (a w + b w * x w)) * (a v + b v * x v) := by
        rw [← Finset.mul_prod_erase S _ hvS]; ring
      rw [hlin t₁, hlin (-t₂), h0eq]; linarith
    · have hconst : ∀ t : ℝ,
          ∏ w ∈ S, (a w + b w * (x + t • d) w) = ∏ w ∈ S, (a w + b w * x w) := fun t => by
        refine Finset.prod_congr rfl fun w hw => ?_
        have hwu : w ≠ u := fun h => huS (h ▸ hw)
        have hwv : w ≠ v := fun h => hvS (h ▸ hw)
        simp only [heval t w, hwu, hwv, ↓reduceIte]; ring
      rw [hconst t₁, hconst (-t₂)]; linarith

private lemma pipage_find_pair_and_step {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x : V → ℝ) (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x v = (k B : ℝ))
    (hF_pos : 0 < (floatingSet x).card) :
    ∃ B ∈ blocks, ∃ u ∈ B, ∃ v ∈ B, ∃ _huv : u ≠ v, ∃ t₁ t₂ : ℝ,
      0 < t₁ ∧ 0 < t₂ ∧
      let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
      let x₁ := x + t₁ • d
      let x₂ := x - t₂ • d
      (∀ w, 0 ≤ x₁ w ∧ x₁ w ≤ 1) ∧ (∀ w, 0 ≤ x₂ w ∧ x₂ w ≤ 1) ∧
      (∀ B' ∈ blocks, ∑ w ∈ B', x₁ w = (k B' : ℝ)) ∧
      (∀ B' ∈ blocks, ∑ w ∈ B', x₂ w = (k B' : ℝ)) ∧
      (floatingSet x₁).card < (floatingSet x).card ∧
      (floatingSet x₂).card < (floatingSet x).card := by
  classical
  obtain ⟨u, huF⟩ := Finset.card_pos.mp hF_pos
  have hu_mem : u ∈ blocks.biUnion id := by rw [hcover]; exact Finset.mem_univ u
  obtain ⟨B, hB_mem, huB'⟩ := Finset.mem_biUnion.mp hu_mem
  have huB : u ∈ B := huB'
  have hex_v : ∃ v ∈ B, v ≠ u ∧ v ∈ floatingSet x := by
    by_contra hnone; push Not at hnone
    have hbin : ∀ w ∈ B.erase u, x w = 0 ∨ x w = 1 := by
      intro w hw
      have hnotF : w ∉ floatingSet x :=
        hnone w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
      simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        not_lt] at hnotF
      by_cases h0 : x w = 0
      · exact Or.inl h0
      · exact Or.inr (by linarith [hnotF (lt_of_le_of_ne (hx w).1 (Ne.symm h0)), (hx w).2])
    have hint : ∑ w ∈ B.erase u, x w = (((B.erase u).filter fun w => x w = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rcases hbin w hw with h0 | h1
      · simp [h0]
      · simp [h1]
    have hsumB := hsum B hB_mem
    rw [← Finset.add_sum_erase _ _ huB, hint] at hsumB
    set m : ℕ := ((B.erase u).filter fun w => x w = 1).card
    have hxu := (Finset.mem_filter.mp huF).2
    have hm_lt : m < k B := by exact_mod_cast (by linarith : (m : ℝ) < (k B : ℝ))
    have hk_lt : k B < m + 1 := by exact_mod_cast (by linarith : (k B : ℝ) < (m : ℝ) + 1)
    omega
  obtain ⟨v, hvB, hvu, hvF⟩ := hex_v
  have huv : u ≠ v := hvu.symm
  have hxu := (Finset.mem_filter.mp huF).2
  have hxv := (Finset.mem_filter.mp hvF).2
  let t₁ : ℝ := min (1 - x u) (x v)
  let t₂ : ℝ := min (x u) (1 - x v)
  have ht₁ : 0 < t₁ := lt_min (by linarith) hxv.1
  have ht₂ : 0 < t₂ := lt_min hxu.1 (by linarith)
  let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
  have hd_u : d u = 1 := by simp [d, huv]
  have hd_v : d v = -1 := by simp [d, huv.symm]
  have hd_other : ∀ w, w ≠ u → w ≠ v → d w = 0 := fun w hwu hwv => by simp [d, hwu, hwv]
  have hbox₁ : ∀ w, 0 ≤ (x + t₁ • d) w ∧ (x + t₁ • d) w ≤ 1 := by
    intro w; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwu : w = u
    · subst hwu; rw [hd_u, mul_one]; have := min_le_left (1 - x w) (x v); constructor <;> linarith
    · by_cases hwv : w = v
      · subst hwv; rw [hd_v]; have := min_le_right (1 - x u) (x w); constructor <;> linarith
      · rw [hd_other w hwu hwv, mul_zero, add_zero]; exact hx w
  have hbox₂ : ∀ w, 0 ≤ (x - t₂ • d) w ∧ (x - t₂ • d) w ≤ 1 := by
    intro w; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hwu : w = u
    · subst hwu; rw [hd_u, mul_one]; have := min_le_left (x w) (1 - x v); constructor <;> linarith
    · by_cases hwv : w = v
      · subst hwv; rw [hd_v]; have := min_le_right (x u) (1 - x w); constructor <;> linarith
      · rw [hd_other w hwu hwv, mul_zero, sub_zero]; exact hx w
  have hsum_d : ∀ B' ∈ blocks, ∑ w ∈ B', d w = 0 := by
    intro B' hB'
    by_cases hEq : B' = B
    · subst hEq
      have hsub : ({u, v} : Finset V) ⊆ B' := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair huv, hd_u, hd_v]; ring
      · intro w _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hd_other w hnot.1 hnot.2
    · refine Finset.sum_eq_zero fun w hw => ?_
      have hdis := hdisj hB' hB_mem hEq
      exact hd_other w (fun h => Finset.disjoint_left.mp hdis hw (h ▸ huB))
        (fun h => Finset.disjoint_left.mp hdis hw (h ▸ hvB))
  have hsum₁ : ∀ B' ∈ blocks, ∑ w ∈ B', (x + t₁ • d) w = (k B' : ℝ) := by
    intro B' hB'
    have hsplit : ∑ w ∈ B', (x + t₁ • d) w = (∑ w ∈ B', x w) + t₁ * ∑ w ∈ B', d w := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w _ => by simp
    rw [hsplit, hsum B' hB', hsum_d B' hB', mul_zero, add_zero]
  have hsum₂ : ∀ B' ∈ blocks, ∑ w ∈ B', (x - t₂ • d) w = (k B' : ℝ) := by
    intro B' hB'
    have hsplit : ∑ w ∈ B', (x - t₂ • d) w = (∑ w ∈ B', x w) - t₂ * ∑ w ∈ B', d w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by simp
    rw [hsplit, hsum B' hB', hsum_d B' hB', mul_zero, sub_zero]
  have hcard₁ : (floatingSet (x + t₁ • d)).card < (floatingSet x).card := by
    rcases le_total (1 - x u) (x v) with hle | hle
    · have ht₁_eq : t₁ = 1 - x u := min_eq_left hle
      have hsub : floatingSet (x + t₁ • d) ⊆ (floatingSet x).erase u := by
        intro w hw; have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwu : w ≠ u := fun h => by subst h; rw [hd_u, mul_one, ht₁_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwu, ?_⟩
        by_cases hwv : w = v
        · subst hwv; exact hvF
        · rw [hd_other w hwu hwv, mul_zero, add_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem huF)
    · have ht₁_eq : t₁ = x v := min_eq_right hle
      have hsub : floatingSet (x + t₁ • d) ⊆ (floatingSet x).erase v := by
        intro w hw; have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwv : w ≠ v := fun h => by subst h; rw [hd_v, ht₁_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwv, ?_⟩
        by_cases hwu : w = u
        · subst hwu; exact huF
        · rw [hd_other w hwu hwv, mul_zero, add_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvF)
  have hcard₂ : (floatingSet (x - t₂ • d)).card < (floatingSet x).card := by
    rcases le_total (x u) (1 - x v) with hle | hle
    · have ht₂_eq : t₂ = x u := min_eq_left hle
      have hsub : floatingSet (x - t₂ • d) ⊆ (floatingSet x).erase u := by
        intro w hw; have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwu : w ≠ u := fun h => by subst h; rw [hd_u, mul_one, ht₂_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwu, ?_⟩
        by_cases hwv : w = v
        · subst hwv; exact hvF
        · rw [hd_other w hwu hwv, mul_zero, sub_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem huF)
    · have ht₂_eq : t₂ = 1 - x v := min_eq_right hle
      have hsub : floatingSet (x - t₂ • d) ⊆ (floatingSet x).erase v := by
        intro w hw; have hflt := (Finset.mem_filter.mp hw).2
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hflt
        have hwv : w ≠ v := fun h => by subst h; rw [hd_v, ht₂_eq] at hflt; linarith
        refine Finset.mem_erase.mpr ⟨hwv, ?_⟩
        by_cases hwu : w = u
        · subst hwu; exact huF
        · rw [hd_other w hwu hwv, mul_zero, sub_zero] at hflt
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hflt⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hvF)
  exact ⟨B, hB_mem, u, huB, v, hvB, huv, t₁, t₂, ht₁, ht₂, hbox₁, hbox₂, hsum₁, hsum₂,
    hcard₁, hcard₂⟩

/-- **Self-Contained Deterministic Partition-Polytope Pipage (`pipage_partition_deterministic`):**
Deterministically rounds `x₀ ∈ [0, 1]^V` to `χ ∈ {0, 1}^V`, preserving exact block sums
`∑_{v ∈ B} χ v = k B` and improving every pair-concave objective `Φ χ ≤ Φ x₀`. -/
theorem pipage_partition_deterministic {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x₀ v = (k B : ℝ))
    (Φ : (V → ℝ) → ℝ) (hΦ : IsPairConcaveOn blocks Φ) :
    ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
      (∀ B ∈ blocks, ∑ v ∈ B, χ v = (k B : ℝ)) ∧ Φ χ ≤ Φ x₀ := by
  classical
  have hmain :
      ∀ n : ℕ, ∀ x : V → ℝ, (floatingSet x).card = n →
        (∀ v, 0 ≤ x v ∧ x v ≤ 1) → (∀ B ∈ blocks, ∑ v ∈ B, x v = (k B : ℝ)) →
        ∃ χ : V → ℝ, (∀ v, χ v = 0 ∨ χ v = 1) ∧
          (∀ B ∈ blocks, ∑ v ∈ B, χ v = (k B : ℝ)) ∧ Φ χ ≤ Φ x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx hx_sum
      by_cases hF : (floatingSet x).card = 0
      · refine ⟨x, ?_, hx_sum, le_rfl⟩
        intro v
        have hv : v ∉ floatingSet x := by
          rw [Finset.card_eq_zero.mp hF]; exact Finset.notMem_empty v
        simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
          not_lt] at hv
        by_cases h0 : x v = 0
        · exact Or.inl h0
        · exact Or.inr (by linarith [hv (lt_of_le_of_ne (hx v).1 (Ne.symm h0)), (hx v).2])
      · obtain ⟨B, hB, u, hu, v, hv, huv, t₁, t₂, ht₁, ht₂, hbox₁, hbox₂, hsum₁, hsum₂,
            hcard₁, hcard₂⟩ :=
          pipage_find_pair_and_step blocks hdisj hcover k x hx hx_sum (Nat.pos_of_ne_zero hF)
        have hineq := hΦ x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
        have hbranch :
            Φ (x + t₁ • (Pi.single u (1 : ℝ) - Pi.single v 1)) ≤ Φ x ∨
            Φ (x - t₂ • (Pi.single u (1 : ℝ) - Pi.single v 1)) ≤ Φ x := by
          by_contra hboth; push Not at hboth; nlinarith
        rcases hbranch with hle₁ | hle₂
        · obtain ⟨χ, hbin, hksum, hΦχ⟩ :=
            ih _ (by rw [← hcard]; exact hcard₁) _ rfl hbox₁ hsum₁
          exact ⟨χ, hbin, hksum, le_trans hΦχ hle₁⟩
        · obtain ⟨χ, hbin, hksum, hΦχ⟩ :=
            ih _ (by rw [← hcard]; exact hcard₂) _ rfl hbox₂ hsum₂
          exact ⟨χ, hbin, hksum, le_trans hΦχ hle₂⟩
  exact hmain (floatingSet x₀).card x₀ rfl hx₀ hsum

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp [ih, mul_add]

/-- **Self-Contained Randomized Partition Pipage (`pipage_randomized_negative_dependence`):**
Produces a finite-support distribution `μ` on `{0, 1}^V` with exact block sums `k B`,
exact marginals `E_μ[χ v] = x₀ v`, pair-concave expectation domination `E_μ[Φ χ] ≤ Φ x₀`,
and two-sided negative cylinder dependence. -/
theorem pipage_randomized_negative_dependence {V : Type*} [Fintype V] [DecidableEq V]
    (blocks : Finset (Finset V)) (hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id)
    (hcover : blocks.biUnion id = Finset.univ)
    (k : Finset V → ℕ) (x₀ : V → ℝ) (hx₀ : ∀ v, 0 ≤ x₀ v ∧ x₀ v ≤ 1)
    (hsum : ∀ B ∈ blocks, ∑ v ∈ B, x₀ v = (k B : ℝ)) :
    ∃ μ : List ((V → ℝ) × ℝ),
      (∀ p ∈ μ, 0 ≤ p.2 ∧ (∀ v, p.1 v = 0 ∨ p.1 v = 1) ∧
        (∀ B ∈ blocks, ∑ v ∈ B, p.1 v = (k B : ℝ))) ∧
      (μ.map Prod.snd).sum = 1 ∧
      (∀ v, (μ.map fun p => p.2 * p.1 v).sum = x₀ v) ∧
      (∀ Φ : (V → ℝ) → ℝ, IsPairConcaveOn blocks Φ →
        (μ.map fun p => p.2 * Φ p.1).sum ≤ Φ x₀) ∧
      (∀ S : Finset V,
        (μ.map fun p => p.2 * ∏ v ∈ S, p.1 v).sum ≤ ∏ v ∈ S, x₀ v ∧
        (μ.map fun p => p.2 * ∏ v ∈ S, (1 - p.1 v)).sum ≤ ∏ v ∈ S, (1 - x₀ v)) := by
  classical
  have hmain :
      ∀ n : ℕ, ∀ x : V → ℝ, (floatingSet x).card = n →
        (∀ v, 0 ≤ x v ∧ x v ≤ 1) → (∀ B ∈ blocks, ∑ v ∈ B, x v = (k B : ℝ)) →
        ∃ μ : List ((V → ℝ) × ℝ),
          (∀ p ∈ μ, 0 ≤ p.2 ∧ (∀ v, p.1 v = 0 ∨ p.1 v = 1) ∧
            (∀ B ∈ blocks, ∑ v ∈ B, p.1 v = (k B : ℝ))) ∧
          (μ.map Prod.snd).sum = 1 ∧
          (∀ v, (μ.map fun p => p.2 * p.1 v).sum = x v) ∧
          (∀ Φ : (V → ℝ) → ℝ, IsPairConcaveOn blocks Φ →
            (μ.map fun p => p.2 * Φ p.1).sum ≤ Φ x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard hx hx_sum
      by_cases hF : (floatingSet x).card = 0
      · have hx_bin : ∀ v, x v = 0 ∨ x v = 1 := by
          intro v
          have hv : v ∉ floatingSet x := by
            rw [Finset.card_eq_zero.mp hF]; exact Finset.notMem_empty v
          simp only [floatingSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
            not_lt] at hv
          by_cases h0 : x v = 0
          · exact Or.inl h0
          · exact Or.inr (by linarith [hv (lt_of_le_of_ne (hx v).1 (Ne.symm h0)), (hx v).2])
        refine ⟨[(x, 1)], ?_, by simp, fun v => by simp, fun Φ _ => by simp⟩
        intro p hp; simp only [List.mem_singleton] at hp; subst hp
        exact ⟨zero_le_one, hx_bin, hx_sum⟩
      · obtain ⟨B, hB, u, hu, v, hv, huv, t₁, t₂, ht₁, ht₂, hbox₁, hbox₂, hsum₁, hsum₂,
            hcard₁, hcard₂⟩ :=
          pipage_find_pair_and_step blocks hdisj hcover k x hx hx_sum (Nat.pos_of_ne_zero hF)
        let d : V → ℝ := Pi.single u (1 : ℝ) - Pi.single v 1
        let x₁ := x + t₁ • d
        let x₂ := x - t₂ • d
        obtain ⟨μ₁, hμ₁_supp, hμ₁_tot, hμ₁_marg, hμ₁_conc⟩ :=
          ih _ (by rw [← hcard]; exact hcard₁) x₁ rfl hbox₁ hsum₁
        obtain ⟨μ₂, hμ₂_supp, hμ₂_tot, hμ₂_marg, hμ₂_conc⟩ :=
          ih _ (by rw [← hcard]; exact hcard₂) x₂ rfl hbox₂ hsum₂
        have hsum_t_pos : 0 < t₁ + t₂ := by linarith
        let p₁ : ℝ := t₂ / (t₁ + t₂)
        let p₂ : ℝ := t₁ / (t₁ + t₂)
        have hp₁ : 0 ≤ p₁ := div_nonneg (le_of_lt ht₂) (le_of_lt hsum_t_pos)
        have hp₂ : 0 ≤ p₂ := div_nonneg (le_of_lt ht₁) (le_of_lt hsum_t_pos)
        have hp_sum : p₁ + p₂ = 1 := by
          dsimp [p₁, p₂]; field_simp [ne_of_gt hsum_t_pos]; ring
        let μ : List ((V → ℝ) × ℝ) :=
          (μ₁.map fun q => (q.1, p₁ * q.2)) ++ (μ₂.map fun q => (q.1, p₂ * q.2))
        refine ⟨μ, ?_, ?_, ?_, ?_⟩
        · intro q hq
          simp only [μ, List.mem_append, List.mem_map] at hq
          rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
          · exact ⟨mul_nonneg hp₁ (hμ₁_supp r hr).1, (hμ₁_supp r hr).2⟩
          · exact ⟨mul_nonneg hp₂ (hμ₂_supp r hr).1, (hμ₂_supp r hr).2⟩
        · simp only [μ, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          rw [list_sum_map_mul_left μ₁ p₁ Prod.snd, list_sum_map_mul_left μ₂ p₂ Prod.snd,
            hμ₁_tot, hμ₂_tot, mul_one, mul_one, hp_sum]
        · intro w
          simp only [μ, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          have h1 : (μ₁.map fun q => p₁ * q.2 * q.1 w).sum =
              p₁ * (μ₁.map fun q => q.2 * q.1 w).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₁ * q.2 * q.1 w) =
                (fun q => p₁ * (q.2 * q.1 w)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          have h2 : (μ₂.map fun q => p₂ * q.2 * q.1 w).sum =
              p₂ * (μ₂.map fun q => q.2 * q.1 w).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₂ * q.2 * q.1 w) =
                (fun q => p₂ * (q.2 * q.1 w)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          rw [h1, h2, hμ₁_marg w, hμ₂_marg w]
          dsimp [p₁, p₂, x₁, x₂]
          field_simp [ne_of_gt hsum_t_pos]; ring
        · intro Φ hΦ
          simp only [μ, List.map_append, List.sum_append, List.map_map, Function.comp_def]
          have h1 : (μ₁.map fun q => p₁ * q.2 * Φ q.1).sum =
              p₁ * (μ₁.map fun q => q.2 * Φ q.1).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₁ * q.2 * Φ q.1) =
                (fun q => p₁ * (q.2 * Φ q.1)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          have h2 : (μ₂.map fun q => p₂ * q.2 * Φ q.1).sum =
              p₂ * (μ₂.map fun q => q.2 * Φ q.1).sum := by
            have hrew : (fun q : (V → ℝ) × ℝ => p₂ * q.2 * Φ q.1) =
                (fun q => p₂ * (q.2 * Φ q.1)) := by funext q; ring
            rw [hrew, list_sum_map_mul_left]
          rw [h1, h2]
          have hle1 : p₁ * (μ₁.map fun q => q.2 * Φ q.1).sum ≤ p₁ * Φ x₁ :=
            mul_le_mul_of_nonneg_left (hμ₁_conc Φ hΦ) hp₁
          have hle2 : p₂ * (μ₂.map fun q => q.2 * Φ q.1).sum ≤ p₂ * Φ x₂ :=
            mul_le_mul_of_nonneg_left (hμ₂_conc Φ hΦ) hp₂
          have hsec := hΦ x hx B hB u hu v hv huv t₁ t₂ ht₁ ht₂ hbox₁ hbox₂
          have hcomb : p₁ * Φ x₁ + p₂ * Φ x₂ ≤ Φ x := by
            dsimp [p₁, p₂, x₁, x₂, d]
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hsum_t_pos]
            linarith
          linarith
  obtain ⟨μ, hsupp, htot, hmarg, hconc⟩ := hmain (floatingSet x₀).card x₀ rfl hx₀ hsum
  refine ⟨μ, hsupp, htot, hmarg, hconc, fun S => ⟨?_, ?_⟩⟩
  · have h1 : IsPairConcaveOn blocks (fun x => ∏ v ∈ S, x v) := by
      simpa using isPairConcaveOn_prod_affine blocks S (fun _ => 0) (fun _ => 1)
        (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    exact hconc _ h1
  · have h2 : IsPairConcaveOn blocks (fun x => ∏ v ∈ S, (1 - x v)) := by
      simpa [sub_eq_add_neg] using isPairConcaveOn_prod_affine blocks S (fun _ => 1) (fun _ => -1)
        (fun _ _ => zero_le_one) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    exact hconc _ h2

end PipageEngine

section ScarfCoreBeckFialaAndPipageClosures

variable {V : Type*}

open Classical in
/-- Inclusion-minimal vertex subsets of `H` supporting an odd directed cycle of `D`. -/
noncomputable def minOddCyclesOn (D : Digraph V) (H : Finset V) : Finset (Finset V) :=
  H.powerset.filter fun S =>
    D.HasOddDirectedCycleOn S ∧ ∀ T : Finset V, T ⊂ S → ¬ D.HasOddDirectedCycleOn T

open Classical in
/-- Inclusion-minimal vertex subsets of `H` supporting an asymmetric directed cycle of `D`. -/
noncomputable def minAsymCyclesOn (D : Digraph V) (H : Finset V) : Finset (Finset V) :=
  H.powerset.filter fun S =>
    D.asym.HasDirectedCycleOn S ∧ ∀ T : Finset V, T ⊂ S → ¬ D.asym.HasDirectedCycleOn T

private lemma mem_minOddCyclesOn {D : Digraph V} {H S : Finset V} :
    S ∈ minOddCyclesOn D H ↔
      S ⊆ H ∧ D.HasOddDirectedCycleOn S ∧ ∀ T : Finset V, T ⊂ S → ¬ D.HasOddDirectedCycleOn T := by
  simp [minOddCyclesOn]

private lemma mem_minAsymCyclesOn {D : Digraph V} {H S : Finset V} :
    S ∈ minAsymCyclesOn D H ↔
      S ⊆ H ∧ D.asym.HasDirectedCycleOn S ∧
        ∀ T : Finset V, T ⊂ S → ¬ D.asym.HasDirectedCycleOn T := by
  simp [minAsymCyclesOn]

private lemma hasOddDirectedCycleOn_iff_exists_minOddCyclesOn (D : Digraph V) {H U : Finset V}
    (hUH : U ⊆ H) :
    D.HasOddDirectedCycleOn U ↔ ∃ S ∈ minOddCyclesOn D H, S ⊆ U := by
  classical
  constructor
  · intro hU
    let cands : Finset (Finset V) := U.powerset.filter D.HasOddDirectedCycleOn
    have hne : cands.Nonempty :=
      ⟨U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hU⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := cands.exists_min_image Finset.card hne
    have hSU : S ⊆ U := Finset.mem_powerset.1 (Finset.mem_filter.1 hS_mem).1
    have hS_odd : D.HasOddDirectedCycleOn S := (Finset.mem_filter.1 hS_mem).2
    refine ⟨S, mem_minOddCyclesOn.2 ⟨hSU.trans hUH, hS_odd, ?_⟩, hSU⟩
    intro T hTS hTodd
    have hT_mem : T ∈ cands := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (hTS.1.trans hSU), hTodd⟩
    have hle := hS_min T hT_mem
    have hlt := Finset.card_lt_card hTS
    omega
  · rintro ⟨S, hS, hSU⟩
    rcases (mem_minOddCyclesOn.1 hS).2.1 with ⟨C, hCS, hCcyc, hCodd⟩
    exact ⟨C, fun v hv => hSU (hCS v hv), hCcyc, hCodd⟩

private lemma card_minOddCyclesOn_odd_ge_three [DecidableEq V] (D : Digraph V) {H S : Finset V}
    (hS : S ∈ minOddCyclesOn D H) :
    S.card % 2 = 1 ∧ 3 ≤ S.card ∧
    ∃ C : List V, C.toFinset = S ∧ D.IsDirectedCycle C ∧ C.length = S.card := by
  rcases (mem_minOddCyclesOn.1 hS).2 with ⟨⟨C, hCS, hCcyc, hCodd⟩, hmin⟩
  have hsub : C.toFinset ⊆ S := fun v hv => hCS v (List.mem_toFinset.1 hv)
  have heq : C.toFinset = S := by
    by_contra hne
    exact hmin C.toFinset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      ⟨C, fun v hv => List.mem_toFinset.2 hv, hCcyc, hCodd⟩
  have hcard : C.length = S.card := by
    rw [← heq, List.toFinset_card_of_nodup hCcyc.1]
  have hlen2 := hCcyc.2.1
  exact ⟨by omega, by omega, C, heq, hCcyc, hcard⟩

private lemma no_C3_of_isK3Free (D : Digraph V) (hk3 : D.IsK3Free)
    (C : List V) (hC : D.IsDirectedCycle C) : C.length ≠ 3 := by
  intro h3
  have h01 := hC.2.2 ⟨0, by omega⟩
  have h12 := hC.2.2 ⟨1, by omega⟩
  have h20 := hC.2.2 ⟨2, by omega⟩
  have hm0 : (0 + 1) % C.length = 1 := by rw [h3]
  have hm1 : (1 + 1) % C.length = 2 := by rw [h3]
  have hm2 : (2 + 1) % C.length = 0 := by rw [h3]
  have hf0 : (⟨(0 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨1, by omega⟩ :=
    Fin.ext hm0
  have hf1 : (⟨(1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨2, by omega⟩ :=
    Fin.ext hm1
  have hf2 : (⟨(2 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨0, by omega⟩ :=
    Fin.ext hm2
  rw [hf0] at h01; rw [hf1] at h12; rw [hf2] at h20
  have hne01 : C.get ⟨0, by omega⟩ ≠ C.get ⟨1, by omega⟩ := fun h => by
    have := (List.Nodup.get_inj_iff hC.1).1 h; simp at this
  have hne12 : C.get ⟨1, by omega⟩ ≠ C.get ⟨2, by omega⟩ := fun h => by
    have := (List.Nodup.get_inj_iff hC.1).1 h; simp at this
  have hne02 : C.get ⟨0, by omega⟩ ≠ C.get ⟨2, by omega⟩ := fun h => by
    have := (List.Nodup.get_inj_iff hC.1).1 h; simp at this
  exact hk3 _ _ _ hne01 hne12 hne02 (Or.inl h01) (Or.inl h12) (Or.inr h20)

private lemma hasAsymDirectedCycleOn_iff_exists_minAsymCyclesOn (D : Digraph V) {H U : Finset V}
    (hUH : U ⊆ H) :
    D.asym.HasDirectedCycleOn U ↔ ∃ S ∈ minAsymCyclesOn D H, S ⊆ U := by
  classical
  constructor
  · intro hU
    let cands : Finset (Finset V) := U.powerset.filter D.asym.HasDirectedCycleOn
    have hne : cands.Nonempty :=
      ⟨U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hU⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := cands.exists_min_image Finset.card hne
    have hSU : S ⊆ U := Finset.mem_powerset.1 (Finset.mem_filter.1 hS_mem).1
    have hS_cyc : D.asym.HasDirectedCycleOn S := (Finset.mem_filter.1 hS_mem).2
    refine ⟨S, mem_minAsymCyclesOn.2 ⟨hSU.trans hUH, hS_cyc, ?_⟩, hSU⟩
    intro T hTS hTcyc
    have hT_mem : T ∈ cands := Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (hTS.1.trans hSU), hTcyc⟩
    have hle := hS_min T hT_mem
    have hlt := Finset.card_lt_card hTS
    omega
  · rintro ⟨S, hS, hSU⟩
    rcases (mem_minAsymCyclesOn.1 hS).2.1 with ⟨C, hCS, hCcyc⟩
    exact ⟨C, fun v hv => hSU (hCS v hv), hCcyc⟩

private lemma card_minAsymCyclesOn_ge_three [DecidableEq V] (D : Digraph V) {H S : Finset V}
    (hS : S ∈ minAsymCyclesOn D H) :
    3 ≤ S.card ∧ ∃ C : List V, C.toFinset = S ∧ D.asym.IsDirectedCycle C ∧ C.length = S.card := by
  rcases (mem_minAsymCyclesOn.1 hS).2 with ⟨⟨C, hCS, hCcyc⟩, hmin⟩
  have hsub : C.toFinset ⊆ S := fun v hv => hCS v (List.mem_toFinset.1 hv)
  have heq : C.toFinset = S := by
    by_contra hne
    exact hmin C.toFinset (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
      ⟨C, fun v hv => List.mem_toFinset.2 hv, hCcyc⟩
  have hcard : C.length = S.card := by
    rw [← heq, List.toFinset_card_of_nodup hCcyc.1]
  have hlen2 := hCcyc.2.1
  have hne2 : C.length ≠ 2 := by
    intro h2
    have h01 := hCcyc.2.2 ⟨0, by omega⟩
    have h10 := hCcyc.2.2 ⟨1, by omega⟩
    have hm0 : (0 + 1) % C.length = 1 := by rw [h2]
    have hm1 : (1 + 1) % C.length = 0 := by rw [h2]
    have hf0 : (⟨(0 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨1, by omega⟩ :=
      Fin.ext hm0
    have hf1 : (⟨(1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length) = ⟨0, by omega⟩ :=
      Fin.ext hm1
    rw [hf0] at h01; rw [hf1] at h10
    exact h01.2 h10.1
  exact ⟨by omega, C, heq, hCcyc, hcard⟩

variable [Fintype V] [DecidableEq V]

/-- **Theorem 2.2A (`scarf_core_beck_fiala_odd_cycle_es_qk`):**
On any finite loopless digraph `D` (arbitrary digons, arbitrary even directed cycles, unbounded
`Δ⁻` & `Δ⁺`), if the minimal odd directed cycles of the iterated Scarf `1/2`-core `H_∞` satisfy
max vertex degree `≤ Δ_odd` and odd girth `g_odd ≥ 2 * Δ_odd + 1`, then Sign-Guided Beck–Fiala
partitions `H_∞ = K₁ ⊔ K₂` into two kernel-perfect sets (by Full Richardson), giving
`D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_beck_fiala_odd_cycle_es_qk (D : Digraph V) (Δ_odd : ℕ)
    (hdeg : ∀ v ∈ scarfCore D,
      ((minOddCyclesOn D (scarfCore D)).filter (fun C => v ∈ C)).card ≤ Δ_odd)
    (hgirth : ∀ C ∈ minOddCyclesOn D (scarfCore D), 2 * Δ_odd + 1 ≤ C.card) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  classical
  let H := scarfCore D
  let ℱ := minOddCyclesOn D H
  by_cases hΔ0 : Δ_odd = 0
  · subst hΔ0
    have hno : ¬ D.HasOddDirectedCycleOn H := by
      intro hodd
      rcases (hasOddDirectedCycleOn_iff_exists_minOddCyclesOn D Finset.Subset.rfl).1 hodd with
        ⟨C, hC, _⟩
      have h3 := (card_minOddCyclesOn_odd_ge_three D hC).2.1
      obtain ⟨v, hvC⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
      have hvH : v ∈ H := (mem_minOddCyclesOn.1 hC).1 hvC
      have hpos : 1 ≤ (ℱ.filter fun C' => v ∈ C').card :=
        Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC, hvC⟩⟩
      have hd0 : (ℱ.filter fun C' => v ∈ C').card ≤ 0 := hdeg v hvH
      omega
    exact scarfCore_two_kp_es_qk D (by simp [H])
      (isKernelPerfect_of_no_oddDirectedCycle D H hno)
      (isKernelPerfect_of_no_oddDirectedCycle D ∅ fun ⟨C, hC, hCcyc, _⟩ => by
        have hpos : 0 < C.length := by have := hCcyc.2.1; omega
        exact Finset.notMem_empty _ (hC _ (List.get_mem C ⟨0, hpos⟩)))
  · have hΔ1 : 1 ≤ Δ_odd := by omega
    let VH := {v : V // v ∈ H}
    let EH := {C : Finset V // C ∈ ℱ}
    let inc : EH → Finset VH := fun e => Finset.univ.filter fun v : VH => v.1 ∈ e.1
    have hinc_card : ∀ e : EH, (inc e).card = e.1.card := fun e => by
      have hsub : e.1 ⊆ H := (mem_minOddCyclesOn.1 e.2).1
      refine Finset.card_bij (fun (v : VH) _ => v.1) (fun v hv => (Finset.mem_filter.1 hv).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hsub hv⟩, ?_, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    have hdeg' : ∀ v : VH, (Finset.univ.filter fun e : EH => v ∈ inc e).card ≤ Δ_odd := fun v => by
      have hle : (Finset.univ.filter fun e : EH => v ∈ inc e).card ≤
          (ℱ.filter fun C => v.1 ∈ C).card := by
        refine Finset.card_le_card_of_injOn (fun e : EH => e.1)
          (fun e he => Finset.mem_filter.2
            ⟨e.2, (Finset.mem_filter.1 (Finset.mem_filter.1 he).2).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      exact hle.trans (hdeg v.1 v.2)
    obtain ⟨σ, hσ_pm, _, hσ_disc, _⟩ :=
      beck_fiala_two_color inc Δ_odd hΔ1 (fun v => by convert hdeg' v)
    let K₁ : Finset V := H.filter fun v => ∃ hv : v ∈ H, σ ⟨v, hv⟩ = 1
    let K₂ : Finset V := H \ K₁
    have hcov : H ⊆ K₁ ∪ K₂ := fun v hv => by
      by_cases h1 : v ∈ K₁
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, h1⟩)
    have hno1 : ¬ D.HasOddDirectedCycleOn K₁ := by
      intro hodd
      rcases (hasOddDirectedCycleOn_iff_exists_minOddCyclesOn D (Finset.filter_subset _ H)).1
          hodd with ⟨C, hC, hCK₁⟩
      let e : EH := ⟨C, hC⟩
      have hsum : ∑ v ∈ inc e, σ v = (C.card : ℤ) := by
        have h1 : ∀ v ∈ inc e, σ v = 1 := fun v hv => by
          have hvC : v.1 ∈ C := (Finset.mem_filter.1 hv).2
          obtain ⟨_, hσ1⟩ := (Finset.mem_filter.1 (hCK₁ hvC)).2
          exact hσ1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hinc_card e]
      have hd := hσ_disc e
      have hg := hgirth C hC
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg _)] at hd
      omega
    have hno2 : ¬ D.HasOddDirectedCycleOn K₂ := by
      intro hodd
      rcases (hasOddDirectedCycleOn_iff_exists_minOddCyclesOn D Finset.sdiff_subset).1
          hodd with ⟨C, hC, hCK₂⟩
      let e : EH := ⟨C, hC⟩
      have hsum : ∑ v ∈ inc e, σ v = -(C.card : ℤ) := by
        have h1 : ∀ v ∈ inc e, σ v = -1 := fun v hv => by
          have hvC : v.1 ∈ C := (Finset.mem_filter.1 hv).2
          have hvnot : v.1 ∉ K₁ := (Finset.mem_sdiff.1 (hCK₂ hvC)).2
          rcases hσ_pm v with hneg | hpos
          · exact hneg
          · exact (hvnot (Finset.mem_filter.2 ⟨v.2, v.2, hpos⟩)).elim
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hinc_card e]; ring
      have hd := hσ_disc e
      have hg := hgirth C hC
      rw [hsum, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hd
      omega
    exact scarfCore_two_kp_es_qk D hcov
      (isKernelPerfect_of_no_oddDirectedCycle D K₁ hno1)
      (isKernelPerfect_of_no_oddDirectedCycle D K₂ hno2)

/-- **Theorem 2.2A Corollary 1 (`scarf_core_delta_odd_le_one_es_qk`):**
Every finite digraph (arbitrary directed `C₃`'s, digons, unbounded `Δ⁻, Δ⁺, χ(G)`) whose
Scarf `1/2`-core `H_∞` has vertex-disjoint minimal odd directed cycles (`Δ_odd ≤ 1`) satisfies
`D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_delta_odd_le_one_es_qk (D : Digraph V)
    (hdeg : ∀ v ∈ scarfCore D,
      ((minOddCyclesOn D (scarfCore D)).filter (fun C => v ∈ C)).card ≤ 1) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) :=
  scarf_core_beck_fiala_odd_cycle_es_qk D 1 hdeg fun _ hC =>
    (card_minOddCyclesOn_odd_ge_three D hC).2.1

/-- **Theorem 2.2A Corollary 2 (`scarf_core_c3_free_delta_odd_le_two_es_qk`):**
Every `C₃`-free (in particular every `K₃`-free) finite digraph whose Scarf `1/2`-core `H_∞`
has `Δ_odd ≤ 2` satisfies `D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_c3_free_delta_odd_le_two_es_qk (D : Digraph V)
    (hnoC3 : ∀ C : List V, (∀ v ∈ C, v ∈ scarfCore D) → D.IsDirectedCycle C → C.length ≠ 3)
    (hdeg : ∀ v ∈ scarfCore D,
      ((minOddCyclesOn D (scarfCore D)).filter (fun C => v ∈ C)).card ≤ 2) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  refine scarf_core_beck_fiala_odd_cycle_es_qk D 2 hdeg fun S hS => ?_
  obtain ⟨hodd, hge3, C, hCS, hCcyc, hlen⟩ := card_minOddCyclesOn_odd_ge_three D hS
  have hSsub : S ⊆ scarfCore D := (mem_minOddCyclesOn.1 hS).1
  have hne3 : C.length ≠ 3 :=
    hnoC3 C (fun v hv => hSsub (hCS ▸ List.mem_toFinset.2 hv)) hCcyc
  omega

/-- Specialization of `scarf_core_c3_free_delta_odd_le_two_es_qk` to all `K₃`-free digraphs. -/
theorem scarf_core_k3_free_delta_odd_le_two_es_qk (D : Digraph V) (hk3 : D.IsK3Free)
    (hdeg : ∀ v ∈ scarfCore D,
      ((minOddCyclesOn D (scarfCore D)).filter (fun C => v ∈ C)).card ≤ 2) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) :=
  scarf_core_c3_free_delta_odd_le_two_es_qk D (fun C _ hC => no_C3_of_isK3Free D hk3 C hC) hdeg

/-- **Theorem 2.2B (`scarf_core_beck_fiala_asym_cycle_es_qk`):**
On any finite loopless digraph `D` (allowing arbitrary bidirected cliques `K_m` and digons even
on triangles!), if the minimal asymmetric directed cycles of `scarfCore D` satisfy max vertex
degree `≤ Δ_asym` and girth `g_asym ≥ 2 * Δ_asym`, then even-cardinality Beck–Fiala tightening
partitions `scarfCore D` into two asymmetric-acyclic (hence kernel-perfect) sets, giving
`D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_beck_fiala_asym_cycle_es_qk (D : Digraph V) (Δ_asym : ℕ)
    (hdeg : ∀ v ∈ scarfCore D,
      ((minAsymCyclesOn D (scarfCore D)).filter (fun C => v ∈ C)).card ≤ Δ_asym)
    (hgirth : ∀ C ∈ minAsymCyclesOn D (scarfCore D), 2 * Δ_asym ≤ C.card) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  classical
  let H := scarfCore D
  let ℱ := minAsymCyclesOn D H
  by_cases hΔ0 : Δ_asym = 0
  · subst hΔ0
    have hno : ¬ D.asym.HasDirectedCycleOn H := by
      intro hcyc
      rcases (hasAsymDirectedCycleOn_iff_exists_minAsymCyclesOn D Finset.Subset.rfl).1 hcyc with
        ⟨C, hC, _⟩
      have h3 := (card_minAsymCyclesOn_ge_three D hC).1
      obtain ⟨v, hvC⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
      have hvH : v ∈ H := (mem_minAsymCyclesOn.1 hC).1 hvC
      have hpos : 1 ≤ (ℱ.filter fun C' => v ∈ C').card :=
        Finset.card_pos.2 ⟨C, Finset.mem_filter.2 ⟨hC, hvC⟩⟩
      have hd0 : (ℱ.filter fun C' => v ∈ C').card ≤ 0 := hdeg v hvH
      omega
    exact scarfCore_two_kp_es_qk D (by simp [H])
      (D.isKernelPerfect_of_asym_isAcyclic H hno)
      (D.isKernelPerfect_of_asym_isAcyclic ∅ fun ⟨C, hC, hCcyc⟩ => by
        have hpos : 0 < C.length := by have := hCcyc.2.1; omega
        exact Finset.notMem_empty _ (hC _ (List.get_mem C ⟨0, hpos⟩)))
  · have hΔ1 : 1 ≤ Δ_asym := by omega
    let VH := {v : V // v ∈ H}
    let EH := {C : Finset V // C ∈ ℱ}
    let inc : EH → Finset VH := fun e => Finset.univ.filter fun v : VH => v.1 ∈ e.1
    have hinc_card : ∀ e : EH, (inc e).card = e.1.card := fun e => by
      have hsub : e.1 ⊆ H := (mem_minAsymCyclesOn.1 e.2).1
      refine Finset.card_bij (fun (v : VH) _ => v.1) (fun v hv => (Finset.mem_filter.1 hv).2)
        (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v, hsub hv⟩, ?_, rfl⟩)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
    have hdeg' : ∀ v : VH, (Finset.univ.filter fun e : EH => v ∈ inc e).card ≤ Δ_asym := fun v => by
      have hle : (Finset.univ.filter fun e : EH => v ∈ inc e).card ≤
          (ℱ.filter fun C => v.1 ∈ C).card := by
        refine Finset.card_le_card_of_injOn (fun e : EH => e.1)
          (fun e he => Finset.mem_filter.2
            ⟨e.2, (Finset.mem_filter.1 (Finset.mem_filter.1 he).2).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
      exact hle.trans (hdeg v.1 v.2)
    obtain ⟨σ, hσ_pm, _, hσ_disc, hσ_even⟩ :=
      beck_fiala_two_color inc Δ_asym hΔ1 (fun v => by convert hdeg' v)
    have hstrict_lt : ∀ e : EH, |∑ v ∈ inc e, σ v| < (e.1.card : ℤ) := fun e => by
      have hg := hgirth e.1 e.2
      by_cases hev : Even e.1.card
      · have hev' : Even (inc e).card := by rwa [hinc_card e]
        have hd := hσ_even e hev'
        omega
      · have hodd : e.1.card % 2 = 1 := by
          rw [Nat.even_iff] at hev; omega
        have hd := hσ_disc e
        omega
    let K₁ : Finset V := H.filter fun v => ∃ hv : v ∈ H, σ ⟨v, hv⟩ = 1
    let K₂ : Finset V := H \ K₁
    have hcov : H ⊆ K₁ ∪ K₂ := fun v hv => by
      by_cases h1 : v ∈ K₁
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, h1⟩)
    have hno1 : ¬ D.asym.HasDirectedCycleOn K₁ := by
      intro hcyc
      rcases (hasAsymDirectedCycleOn_iff_exists_minAsymCyclesOn D (Finset.filter_subset _ H)).1
          hcyc with ⟨C, hC, hCK₁⟩
      let e : EH := ⟨C, hC⟩
      have hsum : ∑ v ∈ inc e, σ v = (C.card : ℤ) := by
        have h1 : ∀ v ∈ inc e, σ v = 1 := fun v hv => by
          obtain ⟨_, hσ1⟩ := (Finset.mem_filter.1 (hCK₁ (Finset.mem_filter.1 hv).2)).2
          exact hσ1
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hinc_card e]
      have hlt := hstrict_lt e
      rw [hsum, abs_of_nonneg (Nat.cast_nonneg _)] at hlt
      exact lt_irrefl _ hlt
    have hno2 : ¬ D.asym.HasDirectedCycleOn K₂ := by
      intro hcyc
      rcases (hasAsymDirectedCycleOn_iff_exists_minAsymCyclesOn D Finset.sdiff_subset).1
          hcyc with ⟨C, hC, hCK₂⟩
      let e : EH := ⟨C, hC⟩
      have hsum : ∑ v ∈ inc e, σ v = -(C.card : ℤ) := by
        have h1 : ∀ v ∈ inc e, σ v = -1 := fun v hv => by
          have hvnot : v.1 ∉ K₁ := (Finset.mem_sdiff.1 (hCK₂ (Finset.mem_filter.1 hv).2)).2
          rcases hσ_pm v with hneg | hpos
          · exact hneg
          · exact (hvnot (Finset.mem_filter.2 ⟨v.2, v.2, hpos⟩)).elim
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, hinc_card e]; ring
      have hlt := hstrict_lt e
      rw [hsum, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hlt
      exact lt_irrefl _ hlt
    exact scarfCore_two_kp_es_qk D hcov
      (D.isKernelPerfect_of_asym_isAcyclic K₁ hno1)
      (D.isKernelPerfect_of_asym_isAcyclic K₂ hno2)

omit [Fintype V] in
/-- **Deterministic Partition Pipage Kraft 2-Coloring (`pipage_kraft_two_color_hypergraph`):**
On any finite vertex set `H` and hypergraph `ℱ` on `H` (`∀ C ∈ ℱ, C ⊆ H ∧ 1 ≤ C.card`), if
`∑ C ∈ ℱ, (1 / 2) ^ (C.card - 1) < 1`, then deterministic Partition Pipage on the doubled
single-block space `H ⊕ H` at `x₀ ≡ 1/2` yields a 2-partition `H = K₁ ⊔ K₂` with zero
monochromatic hyperedges. -/
theorem pipage_kraft_two_color_hypergraph (H : Finset V) (ℱ : Finset (Finset V))
    (hsub : ∀ C ∈ ℱ, C ⊆ H) (hne : ∀ C ∈ ℱ, 1 ≤ C.card)
    (hkraft : ∑ C ∈ ℱ, (1 / 2 : ℝ) ^ (C.card - 1) < 1) :
    ∃ K₁ K₂ : Finset V, K₁ ∪ K₂ = H ∧ Disjoint K₁ K₂ ∧
      ∀ C ∈ ℱ, ¬ (C ⊆ K₁) ∧ ¬ (C ⊆ K₂) := by
  classical
  let VH := {v : V // v ∈ H}
  let W := VH ⊕ VH
  let blocks : Finset (Finset W) := {Finset.univ}
  have hdisj : (blocks : Set (Finset W)).PairwiseDisjoint id := by
    intro A hA B hB hne'
    simp only [blocks, Finset.coe_singleton, Set.mem_singleton_iff] at hA hB
    exact (hne' (hA.trans hB.symm)).elim
  have hcover : blocks.biUnion id = Finset.univ := by simp [blocks]
  let k : Finset W → ℕ := fun _ => H.card
  let x₀ : W → ℝ := fun _ => (1 / 2 : ℝ)
  have hsum : ∀ B ∈ blocks, ∑ w ∈ B, x₀ w = (k B : ℝ) := by
    intro B hB
    rw [Finset.mem_singleton.1 hB]
    simp only [x₀, k, W, VH, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_coe, nsmul_eq_mul]
    push_cast; ring
  let lift : Finset V → Finset W := fun C =>
    Finset.univ.filter fun w : W => match w with | Sum.inl v => v.1 ∈ C | Sum.inr _ => False
  have hlift_card : ∀ C ∈ ℱ, (lift C).card = C.card := fun C hC => by
    refine Finset.card_bij (fun (w : W) _ => match w with | Sum.inl v => v.1 | Sum.inr v => v.1)
      (fun w hw => by
        cases w with
        | inl v => exact (Finset.mem_filter.1 hw).2
        | inr v => exact (Finset.mem_filter.1 hw).2.elim)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        cases w₁ with
        | inl v₁ =>
          cases w₂ with
          | inl v₂ => exact congrArg Sum.inl (Subtype.ext heq)
          | inr v₂ => exact (Finset.mem_filter.1 hw₂).2.elim
        | inr v₁ => exact (Finset.mem_filter.1 hw₁).2.elim)
      (fun v hv => ⟨Sum.inl ⟨v, hsub C hC hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, rfl⟩)
  let Ψ : (W → ℝ) → ℝ := fun x =>
    ∑ C ∈ ℱ, ((∏ w ∈ lift C, x w) + ∏ w ∈ lift C, (1 - x w))
  have hΨ_pc : IsPairConcaveOn blocks Ψ := by
    have h1 : IsPairConcaveOn blocks (fun x => ∑ C ∈ ℱ, (1 : ℝ) *
        ((∏ w ∈ lift C, x w) + ∏ w ∈ lift C, (1 - x w))) := by
      refine isPairConcaveOn_sum ℱ (fun _ => 1) (fun _ _ => zero_le_one) _ fun C _ => ?_
      have ha : IsPairConcaveOn blocks (fun x => ∏ w ∈ lift C, x w) := by
        simpa using isPairConcaveOn_prod_affine blocks (lift C) (fun _ => 0) (fun _ => 1)
          (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
      have hb : IsPairConcaveOn blocks (fun x => ∏ w ∈ lift C, (1 - x w)) := by
        simpa [sub_eq_add_neg] using isPairConcaveOn_prod_affine blocks (lift C) (fun _ => 1)
          (fun _ => -1) (fun _ _ => zero_le_one) (fun _ _ => by norm_num)
          (fun _ _ _ _ => by norm_num)
      exact isPairConcaveOn_add ha hb
    simpa [Ψ] using h1
  have hΨ_x₀ : Ψ x₀ = ∑ C ∈ ℱ, (1 / 2 : ℝ) ^ (C.card - 1) := by
    refine Finset.sum_congr rfl fun C hC => ?_
    simp only [x₀, Finset.prod_const, hlift_card C hC]
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by have := hne C hC; omega : C.card ≠ 0)
    rw [hm, Nat.succ_sub_one, pow_succ]
    ring
  obtain ⟨χ, hχ_bin, _, hΨ_le⟩ :=
    pipage_partition_deterministic blocks hdisj hcover k x₀
      (fun _ => ⟨by norm_num, by norm_num⟩) hsum Ψ hΨ_pc
  have hΨ_lt1 : Ψ χ < 1 := lt_of_le_of_lt hΨ_le (by rwa [hΨ_x₀])
  let K₁ : Finset V := H.filter fun v => ∃ hv : v ∈ H, χ (Sum.inl ⟨v, hv⟩) = 1
  let K₂ : Finset V := H \ K₁
  have hpart : K₁ ∪ K₂ = H := Finset.union_sdiff_of_subset (Finset.filter_subset _ H)
  have hdisjK : Disjoint K₁ K₂ := Finset.disjoint_sdiff
  have h01 : ∀ w : W, 0 ≤ χ w ∧ 0 ≤ 1 - χ w := fun w => by
    rcases hχ_bin w with h0 | h1
    · rw [h0]; constructor <;> norm_num
    · rw [h1]; constructor <;> norm_num
  have hterm_nonneg : ∀ C ∈ ℱ, 0 ≤ (∏ w ∈ lift C, χ w) + ∏ w ∈ lift C, (1 - χ w) := fun C _ =>
    add_nonneg (Finset.prod_nonneg fun w _ => (h01 w).1)
      (Finset.prod_nonneg fun w _ => (h01 w).2)
  refine ⟨K₁, K₂, hpart, hdisjK, fun C hC => ⟨?_, ?_⟩⟩
  · intro hCK₁
    have hp1 : ∏ w ∈ lift C, χ w = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      cases w with
      | inl v =>
        obtain ⟨_, h1⟩ := (Finset.mem_filter.1 (hCK₁ (Finset.mem_filter.1 hw).2)).2
        exact h1
      | inr v => exact (Finset.mem_filter.1 hw).2.elim
    have hp0_nn : 0 ≤ ∏ w ∈ lift C, (1 - χ w) := Finset.prod_nonneg fun w _ => (h01 w).2
    have hge1 : (1 : ℝ) ≤ (∏ w ∈ lift C, χ w) + ∏ w ∈ lift C, (1 - χ w) := by linarith
    have hle := Finset.single_le_sum hterm_nonneg hC
    linarith
  · intro hCK₂
    have hp0 : ∏ w ∈ lift C, (1 - χ w) = 1 := by
      refine Finset.prod_eq_one fun w hw => ?_
      cases w with
      | inl v =>
        have hvnot : v.1 ∉ K₁ := (Finset.mem_sdiff.1 (hCK₂ (Finset.mem_filter.1 hw).2)).2
        rcases hχ_bin (Sum.inl v) with h0 | h1
        · rw [h0]; ring
        · exact (hvnot (Finset.mem_filter.2 ⟨v.2, v.2, h1⟩)).elim
      | inr v => exact (Finset.mem_filter.1 hw).2.elim
    have hp1_nn : 0 ≤ ∏ w ∈ lift C, χ w := Finset.prod_nonneg fun w _ => (h01 w).1
    have hge1 : (1 : ℝ) ≤ (∏ w ∈ lift C, χ w) + ∏ w ∈ lift C, (1 - χ w) := by linarith
    have hle := Finset.single_le_sum hterm_nonneg hC
    linarith

/-- **Theorem 2.3 (`scarf_core_pipage_kraft_odd_cycle_es_qk`):**
On any finite loopless digraph `D` (UNBOUNDED `Δ_odd`, UNBOUNDED `Δ⁻, Δ⁺, χ(G)`, arbitrary
digons), if the minimal odd directed cycles on the iterated Scarf `1/2`-core satisfy the Kraft
condition `∑_{C ∈ O(H_∞)} (1/2)^{|C| - 1} < 1`, then deterministic Partition Pipage extracts a
2-KP partition of `H_∞`, giving `D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_pipage_kraft_odd_cycle_es_qk (D : Digraph V)
    (hkraft : ∑ C ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (C.card - 1) < 1) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  let H := scarfCore D
  let ℱ := minOddCyclesOn D H
  obtain ⟨K₁, K₂, hcov, _, hnomono⟩ := pipage_kraft_two_color_hypergraph H ℱ
    (fun C hC => (mem_minOddCyclesOn.1 hC).1)
    (fun C hC => by have := (card_minOddCyclesOn_odd_ge_three D hC).2.1; omega) hkraft
  have hK₁_sub : K₁ ⊆ H := hcov ▸ Finset.subset_union_left
  have hK₂_sub : K₂ ⊆ H := hcov ▸ Finset.subset_union_right
  have hno1 : ¬ D.HasOddDirectedCycleOn K₁ := fun hodd => by
    rcases (hasOddDirectedCycleOn_iff_exists_minOddCyclesOn D hK₁_sub).1 hodd with ⟨C, hC, hCK⟩
    exact (hnomono C hC).1 hCK
  have hno2 : ¬ D.HasOddDirectedCycleOn K₂ := fun hodd => by
    rcases (hasOddDirectedCycleOn_iff_exists_minOddCyclesOn D hK₂_sub).1 hodd with ⟨C, hC, hCK⟩
    exact (hnomono C hC).2 hCK
  exact scarfCore_two_kp_es_qk D (by rw [hcov])
    (isKernelPerfect_of_no_oddDirectedCycle D K₁ hno1)
    (isKernelPerfect_of_no_oddDirectedCycle D K₂ hno2)

/-- **Theorem 2.3 (Asymmetric-Cycle Version):**
Kraft condition on `minAsymCyclesOn D (scarfCore D)` (arbitrary bidirected cliques & digons,
unbounded `Δ_asym`) yields `D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_pipage_kraft_asym_cycle_es_qk (D : Digraph V)
    (hkraft : ∑ C ∈ minAsymCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (C.card - 1) < 1) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  let H := scarfCore D
  let ℱ := minAsymCyclesOn D H
  obtain ⟨K₁, K₂, hcov, _, hnomono⟩ := pipage_kraft_two_color_hypergraph H ℱ
    (fun C hC => (mem_minAsymCyclesOn.1 hC).1)
    (fun C hC => by have := (card_minAsymCyclesOn_ge_three D hC).1; omega) hkraft
  have hK₁_sub : K₁ ⊆ H := hcov ▸ Finset.subset_union_left
  have hK₂_sub : K₂ ⊆ H := hcov ▸ Finset.subset_union_right
  have hno1 : ¬ D.asym.HasDirectedCycleOn K₁ := fun hcyc => by
    rcases (hasAsymDirectedCycleOn_iff_exists_minAsymCyclesOn D hK₁_sub).1 hcyc with ⟨C, hC, hCK⟩
    exact (hnomono C hC).1 hCK
  have hno2 : ¬ D.asym.HasDirectedCycleOn K₂ := fun hcyc => by
    rcases (hasAsymDirectedCycleOn_iff_exists_minAsymCyclesOn D hK₂_sub).1 hcyc with ⟨C, hC, hCK⟩
    exact (hnomono C hC).2 hCK
  exact scarfCore_two_kp_es_qk D (by rw [hcov])
    (D.isKernelPerfect_of_asym_isAcyclic K₁ hno1)
    (D.isKernelPerfect_of_asym_isAcyclic K₂ hno2)

/-- **Theorem 2.3 Corollary 1 (`scarf_core_pipage_at_most_15_c3_free_es_qk`):**
Every `C₃`-free (or `K₃`-free) finite digraph whose Scarf `1/2`-core `H_∞` contains at most `15`
minimal odd directed cycles (arbitrary hub overlaps up to `Δ_odd = 15`, escaping Beck–Fiala!)
satisfies `D.HasCovGe (1 / 2)` and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_pipage_at_most_15_c3_free_es_qk (D : Digraph V)
    (hnoC3 : ∀ C : List V, (∀ v ∈ C, v ∈ scarfCore D) → D.IsDirectedCycle C → C.length ≠ 3)
    (hcnt : (minOddCyclesOn D (scarfCore D)).card ≤ 15) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  refine scarf_core_pipage_kraft_odd_cycle_es_qk D ?_
  have hterm : ∀ S ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (S.card - 1) ≤ (1 / 16 : ℝ) := by
    intro S hS
    obtain ⟨hodd, hge3, C, hCS, hCcyc, hlen⟩ := card_minOddCyclesOn_odd_ge_three D hS
    have hSsub : S ⊆ scarfCore D := (mem_minOddCyclesOn.1 hS).1
    have hne3 : C.length ≠ 3 :=
      hnoC3 C (fun v hv => hSsub (hCS ▸ List.mem_toFinset.2 hv)) hCcyc
    have hge4 : 4 ≤ S.card - 1 := by omega
    calc (1 / 2 : ℝ) ^ (S.card - 1)
        ≤ (1 / 2 : ℝ) ^ (4 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge4
      _ = 1 / 16 := by norm_num
  have hsum : ∑ S ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (S.card - 1) ≤
      ((minOddCyclesOn D (scarfCore D)).card : ℝ) * (1 / 16 : ℝ) := by
    calc ∑ S ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (S.card - 1)
        ≤ ∑ _S ∈ minOddCyclesOn D (scarfCore D), (1 / 16 : ℝ) := Finset.sum_le_sum hterm
      _ = ((minOddCyclesOn D (scarfCore D)).card : ℝ) * (1 / 16 : ℝ) := by simp
  have hcntR : ((minOddCyclesOn D (scarfCore D)).card : ℝ) ≤ 15 := by exact_mod_cast hcnt
  linarith

/-- **Theorem 2.3 Corollary 2 (`scarf_core_pipage_at_most_3_general_es_qk`):**
Every general finite digraph (arbitrary directed `C₃`'s & digons) whose Scarf `1/2`-core `H_∞`
contains at most `3` minimal odd directed cycles satisfies `D.HasCovGe (1 / 2)` and
(when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem scarf_core_pipage_at_most_3_general_es_qk (D : Digraph V)
    (hcnt : (minOddCyclesOn D (scarfCore D)).card ≤ 3) :
    D.HasCovGe (1 / 2 : ℝ) ∧ (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  refine scarf_core_pipage_kraft_odd_cycle_es_qk D ?_
  have hterm : ∀ S ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (S.card - 1) ≤ (1 / 4 : ℝ) := by
    intro S hS
    have hge3 := (card_minOddCyclesOn_odd_ge_three D hS).2.1
    calc (1 / 2 : ℝ) ^ (S.card - 1)
        ≤ (1 / 2 : ℝ) ^ (2 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hsum : ∑ S ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (S.card - 1) ≤
      ((minOddCyclesOn D (scarfCore D)).card : ℝ) * (1 / 4 : ℝ) := by
    calc ∑ S ∈ minOddCyclesOn D (scarfCore D), (1 / 2 : ℝ) ^ (S.card - 1)
        ≤ ∑ _S ∈ minOddCyclesOn D (scarfCore D), (1 / 4 : ℝ) := Finset.sum_le_sum hterm
      _ = ((minOddCyclesOn D (scarfCore D)).card : ℝ) * (1 / 4 : ℝ) := by simp
  have hcntR : ((minOddCyclesOn D (scarfCore D)).card : ℝ) ≤ 3 := by exact_mod_cast hcnt
  linarith

end ScarfCoreBeckFialaAndPipageClosures

section Section4Axioms

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.fractional_kp_cover_hasCovGe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fractional_kp_cover_hasCovGe

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.two_kp_partition_es_qk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_kp_partition_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarfCore_k_kp_hasCovGe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scarfCore_k_kp_hasCovGe

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarfCore_two_kp_es_qk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms scarfCore_two_kp_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.matrix_beck_fiala_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_beck_fiala_rounding

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.beck_fiala_two_color' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms beck_fiala_two_color

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.pipage_algebraic_convex_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_algebraic_convex_step

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.pipage_partition_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_partition_deterministic

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.pipage_randomized_negative_dependence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_randomized_negative_dependence

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_beck_fiala_odd_cycle_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_beck_fiala_odd_cycle_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_delta_odd_le_one_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_delta_odd_le_one_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_c3_free_delta_odd_le_two_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_c3_free_delta_odd_le_two_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_k3_free_delta_odd_le_two_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_k3_free_delta_odd_le_two_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_beck_fiala_asym_cycle_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_beck_fiala_asym_cycle_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.pipage_kraft_two_color_hypergraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pipage_kraft_two_color_hypergraph

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_pipage_kraft_odd_cycle_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_pipage_kraft_odd_cycle_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_pipage_kraft_asym_cycle_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_pipage_kraft_asym_cycle_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_pipage_at_most_15_c3_free_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_pipage_at_most_15_c3_free_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_core_pipage_at_most_3_general_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_core_pipage_at_most_3_general_es_qk

end Section4Axioms

/-! ## Section 5: Theorems 3.1 & 3.2 — `STAB`/Chordal, Clique-Block Pipage, & Obstructions -/

section ScarfStabAndChordal

/-- **Landau 2-Sink Peeling Order (`exists_landau_twoSink_order`):**
Every finite undirected clique `C` of `D` (arbitrary directed `C₃`'s & digons allowed) admits a
peeling rank `rank : V → ℕ` such that `u ≠ v` and `rank u ≤ rank v` implies `u` reaches `v` in
at most `2` directed steps inside `C`. -/
theorem exists_landau_twoSink_order {V : Type*} (D : Digraph V)
    {C : Finset V} (hC : D.IsUndirClique C) :
    ∃ rank : V → ℕ, ∀ u ∈ C, ∀ v ∈ C, u ≠ v → rank u ≤ rank v →
      D.adj u v ∨ ∃ w ∈ C, D.adj u w ∧ D.adj w v := by
  classical
  induction hn : C.card generalizing C with
  | zero =>
    have hCemp : C = ∅ := Finset.card_eq_zero.mp hn
    subst hCemp
    exact ⟨fun _ => 0, fun _ hu => (Finset.notMem_empty _ hu).elim⟩
  | succ n ih =>
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    let inDeg : V → ℕ := fun v => (C.filter fun x => x ≠ v ∧ D.adj x v).card
    obtain ⟨vStar, hvStarC, hvStar_max⟩ := C.exists_max_image inDeg hCne
    have hvStar_twoSink : ∀ u ∈ C, u ≠ vStar →
        D.adj u vStar ∨ ∃ w ∈ C, D.adj u w ∧ D.adj w vStar := by
      intro u huC hne
      by_contra hno
      push Not at hno
      rcases hno with ⟨hno1, hno2⟩
      have hvu : D.adj vStar u := (hC u huC vStar hvStarC hne).resolve_left hno1
      let Sstar : Finset V := C.filter fun x => x ≠ vStar ∧ D.adj x vStar
      let Su : Finset V := C.filter fun x => x ≠ u ∧ D.adj x u
      have hsub : insert vStar Sstar ⊆ Su := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Finset.mem_filter.mpr ⟨hvStarC, Ne.symm hne, hvu⟩
        · rcases Finset.mem_filter.mp hxS with ⟨hxC, _, hxv⟩
          have hxu : x ≠ u := fun h => hno1 (h ▸ hxv)
          have hux : ¬ D.adj u x := fun h => hno2 x hxC h hxv
          have hdir : D.adj x u := (hC x hxC u huC hxu).resolve_right hux
          exact Finset.mem_filter.mpr ⟨hxC, hxu, hdir⟩
      have hv_not : vStar ∉ Sstar := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hcard_le : inDeg vStar + 1 ≤ inDeg u := by
        have h1 := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem hv_not] at h1
      have hmax := hvStar_max u huC
      omega
    let C' : Finset V := C.erase vStar
    have hC'card : C'.card = n := by rw [Finset.card_erase_of_mem hvStarC, hn]; omega
    have hC'clq : D.IsUndirClique C' := fun u hu v hv hne =>
      hC u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hne
    obtain ⟨rank', hrank'⟩ := ih hC'clq hC'card
    let M : ℕ := C'.sup rank' + 1
    refine ⟨fun v => if v = vStar then M else rank' v, fun u hu v hv hne hle => ?_⟩
    by_cases hvStar : v = vStar
    · subst hvStar; exact hvStar_twoSink u hu hne
    · have hvC' : v ∈ C' := Finset.mem_erase.mpr ⟨hvStar, hv⟩
      have hrv_lt : rank' v < M := Nat.lt_succ_of_le (Finset.le_sup hvC')
      have huStar : u ≠ vStar := fun h => by
        simp only [h, hvStar, ↓reduceIte] at hle; omega
      have huC' : u ∈ C' := Finset.mem_erase.mpr ⟨huStar, hu⟩
      simp only [huStar, hvStar, ↓reduceIte] at hle
      rcases hrank' u huC' v hvC' hne hle with h1 | ⟨w, hw, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w, Finset.mem_of_mem_erase hw, h1, h2⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Scarf fractional 2-quasi-kernel `x : V → ℝ` on digraph `D`:
nonnegative, clique-packing (`∑_{v ∈ C} x v ≤ 1`), and every vertex `u` has a tight clique
`C ∋ u` whose active support lies in `N^{+2}[u]`. -/
def IsScarfFractionalQK (D : Digraph V) (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧
  (∀ C : Finset V, D.IsUndirClique C → ∑ v ∈ C, x v ≤ 1) ∧
  ∀ u : V, ∃ C : Finset V, D.IsUndirClique C ∧ u ∈ C ∧ ∑ v ∈ C, x v = 1 ∧
    ∀ v ∈ C, 0 < x v → v ∈ D.closedTwoOut u

/-- A Scarf fractional 1-kernel `x : V → ℝ` on digraph `D`:
nonnegative, clique-packing, and every vertex `u` has a tight clique `C ∋ u` whose active
support lies in `N^+[u]`. -/
def IsScarfFractionalKernel (D : Digraph V) (x : V → ℝ) : Prop :=
  (∀ v : V, 0 ≤ x v) ∧
  (∀ C : Finset V, D.IsUndirClique C → ∑ v ∈ C, x v ≤ 1) ∧
  ∀ u : V, ∃ C : Finset V, D.IsUndirClique C ∧ u ∈ C ∧ ∑ v ∈ C, x v = 1 ∧
    ∀ v ∈ C, 0 < x v → v = u ∨ D.adj u v

private lemma scarfFractionalQK_twoOut_ge_one {D : Digraph V} {x : V → ℝ}
    (hScarf : IsScarfFractionalQK D x) (u : V) :
    1 ≤ ∑ v ∈ D.closedTwoOut u, x v := by
  classical
  rcases hScarf with ⟨hx_nn, _, htight⟩
  obtain ⟨C, _, _, hCsum, hCsupp⟩ := htight u
  have hzero : ∑ v ∈ C.filter (fun v => ¬ 0 < x v), x v = 0 :=
    Finset.sum_eq_zero fun v hv => le_antisymm (not_lt.1 (Finset.mem_filter.1 hv).2) (hx_nn v)
  have hpos_sum : ∑ v ∈ C.filter (fun v => 0 < x v), x v = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not C (fun v => 0 < x v) x
    linarith
  rw [← hpos_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun v _ _ => hx_nn v)
  exact hCsupp v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2

omit [DecidableEq V] in
/-- On any digraph admitting a fractional perfect matching `y`, every clique-packing `x` satisfies
`∑ v, x v ≤ |V| / 2`. -/
theorem fractional_qk_sum_le_half_card (D : Digraph V) {x : V → ℝ}
    (hx_clq : ∀ C : Finset V, D.IsUndirClique C → ∑ v ∈ C, x v ≤ 1)
    {y : V → V → ℝ} (hy_nn : ∀ u v, 0 ≤ y u v) (hy_sym : ∀ u v, y u v = y v u)
    (hy_supp : ∀ u v, 0 < y u v → u ≠ v ∧ D.undirAdj u v)
    (hy_sum : ∀ v : V, ∑ u : V, y v u = 1) :
    ∑ v : V, x v ≤ (Fintype.card V : ℝ) / 2 := by
  classical
  have hterm : ∀ u v : V, y u v * (x u + x v) ≤ y u v := fun u v => by
    by_cases hpos : 0 < y u v
    · rcases hy_supp u v hpos with ⟨hne, hedge⟩
      have hclq : D.IsUndirClique ({u, v} : Finset V) := by
        intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with rfl | ha'
        · have hb' : b = v :=
            Finset.mem_singleton.1 ((Finset.mem_insert.1 hb).resolve_left hab.symm)
          exact hb' ▸ hedge
        · have ha'' : a = v := Finset.mem_singleton.1 ha'
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact ha'' ▸ hedge.symm
          · exact (hab (ha''.trans (Finset.mem_singleton.1 hb').symm)).elim
      have hpair : x u + x v ≤ 1 := by
        have h1 := hx_clq ({u, v} : Finset V) hclq
        rwa [Finset.sum_pair hne] at h1
      calc y u v * (x u + x v) ≤ y u v * 1 := mul_le_mul_of_nonneg_left hpair (le_of_lt hpos)
        _ = y u v := mul_one _
    · have hy0 : y u v = 0 := le_antisymm (not_lt.1 hpos) (hy_nn u v)
      simp [hy0]
  have hsum1 : ∑ u : V, ∑ v : V, y u v * x u = ∑ u : V, x u := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, hy_sum u, one_mul]
  have hsum2 : ∑ u : V, ∑ v : V, y u v * x v = ∑ v : V, x v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hsym : ∑ u : V, y u v * x v = (∑ u : V, y v u) * x v := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => by rw [hy_sym u v]
    rw [hsym, hy_sum v, one_mul]
  have hdouble : 2 * ∑ v : V, x v = ∑ u : V, ∑ v : V, y u v * (x u + x v) := by
    have hdist : ∑ u : V, ∑ v : V, y u v * (x u + x v) =
        (∑ u : V, ∑ v : V, y u v * x u) + (∑ u : V, ∑ v : V, y u v * x v) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hdist, hsum1, hsum2, two_mul]
  have hle : ∑ u : V, ∑ v : V, y u v * (x u + x v) ≤ (Fintype.card V : ℝ) := by
    calc ∑ u : V, ∑ v : V, y u v * (x u + x v)
        ≤ ∑ u : V, ∑ v : V, y u v :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hterm u v
      _ = ∑ _u : V, (1 : ℝ) := Finset.sum_congr rfl fun u _ => hy_sum u
      _ = (Fintype.card V : ℝ) := by simp
  linarith

/-- **Theorem 3.1a (`scarf_stab_convex_qk_decomposition`):**
Whenever a Scarf fractional 2-quasi-kernel `x` lies in `STAB(G(D))` (`x = ∑ λ_j · 1_{I_j}` with
`λ_j > 0`, `∑ λ_j = 1`, `I_j` independent — automatic on every perfect graph!), EVERY
independent set `I_j` in the support is an exact integral 2-quasi-kernel of `D`. -/
theorem scarf_stab_convex_qk_decomposition (D : Digraph V) (x : V → ℝ)
    (hScarf : IsScarfFractionalQK D x)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (I : ι → Finset V)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1)
    (hI_ind : ∀ j, D.IsIndep (I j))
    (hconv : ∀ v, x v = ∑ j, if v ∈ I j then lam j else 0) :
    ∀ j, D.IsQuasiKernel (I j) := by
  classical
  intro j₀
  refine ⟨hI_ind j₀, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
  obtain ⟨C, hC_clq, _, hC_tight, hC_supp⟩ := hScarf.2.2 u
  have hinter_le1 : ∀ j : ι, (I j ∩ C).card ≤ 1 := fun j => by
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hne
    rcases hC_clq a (Finset.mem_inter.1 ha).2 b (Finset.mem_inter.1 hb).2 hne with hab | hba
    · exact hI_ind j a (Finset.mem_inter.1 ha).1 b (Finset.mem_inter.1 hb).1 hab
    · exact hI_ind j b (Finset.mem_inter.1 hb).1 a (Finset.mem_inter.1 ha).1 hba
  have hsum_inter : ∑ j : ι, lam j * ((I j ∩ C).card : ℝ) = 1 := by
    have h1 : ∑ v ∈ C, x v = ∑ j : ι, lam j * ((I j ∩ C).card : ℝ) := by
      have hrew : ∑ v ∈ C, x v = ∑ v ∈ C, ∑ j : ι, (if v ∈ I j then lam j else 0) :=
        Finset.sum_congr rfl fun v _ => hconv v
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← h1, hC_tight]
  have hcard_pos : 0 < (I j₀ ∩ C).card := by
    by_contra h0
    have hcard0 : (I j₀ ∩ C).card = 0 := by omega
    have hlt : ∑ j : ι, lam j * ((I j ∩ C).card : ℝ) < ∑ j : ι, lam j := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
      · have hle : ((I j ∩ C).card : ℝ) ≤ 1 := by exact_mod_cast hinter_le1 j
        have hpos := hlam_pos j
        nlinarith
      · rw [hcard0, Nat.cast_zero, mul_zero]; exact hlam_pos j₀
    linarith
  obtain ⟨v, hv⟩ := Finset.card_pos.1 hcard_pos
  have hvI : v ∈ I j₀ := (Finset.mem_inter.1 hv).1
  have hvC : v ∈ C := (Finset.mem_inter.1 hv).2
  have hxv_pos : 0 < x v := by
    rw [hconv v]
    refine lt_of_lt_of_le (hlam_pos j₀) ?_
    calc lam j₀ = (if v ∈ I j₀ then lam j₀ else 0) := by simp [hvI]
      _ ≤ ∑ j : ι, (if v ∈ I j then lam j else 0) :=
        Finset.single_le_sum (f := fun j : ι => if v ∈ I j then lam j else 0)
          (fun j _ => by split_ifs <;> [exact le_of_lt (hlam_pos j); exact le_rfl])
          (Finset.mem_univ j₀)
  exact D.mem_closedIn_closedIn_iff.2 ⟨v, hvI, hC_supp v hvC hxv_pos⟩

/-- **Theorem 3.1b (`scarf_stab_q2_and_weighted_bounds`):**
Under the `STAB` convex decomposition of a Scarf fractional 2-QK `x`:
1. Zero-gap cardinality floor: `(D.q2 : ℝ) ≤ ∑ v, x v` and `D.q2 ≤ Nat.floor (∑ v, x v)`;
2. Weighted 2-QK bound: for EVERY `w : V → ℝ`, `∃ Q ∈ QK(D)` with `∑_{v ∈ Q} w v ≤ ∑ v, w v * x v`;
3. Load bound: if `∀ v, x v ≤ θ`, then `D.HasQKLoadLe θ` (`vQK(D) ≤ max_v x_v`). -/
theorem scarf_stab_q2_and_weighted_bounds (D : Digraph V) (x : V → ℝ)
    (hScarf : IsScarfFractionalQK D x)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (I : ι → Finset V)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1)
    (hI_ind : ∀ j, D.IsIndep (I j))
    (hconv : ∀ v, x v = ∑ j, if v ∈ I j then lam j else 0) :
    (D.q2 : ℝ) ≤ ∑ v : V, x v ∧
    D.q2 ≤ Nat.floor (∑ v : V, x v) ∧
    (∀ w : V → ℝ, ∃ Q : Finset V, D.IsQuasiKernel Q ∧ ∑ v ∈ Q, w v ≤ ∑ v : V, w v * x v) ∧
    (∀ θ : ℝ, (∀ v : V, x v ≤ θ) → D.HasQKLoadLe θ) := by
  classical
  have hqk := scarf_stab_convex_qk_decomposition D x hScarf lam I hlam_pos hlam_sum hI_ind hconv
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hlam_sum
    norm_num at hlam_sum
  have hw_bound : ∀ w : V → ℝ, ∃ Q : Finset V, D.IsQuasiKernel Q ∧
      ∑ v ∈ Q, w v ≤ ∑ v : V, w v * x v := by
    intro w
    have hswap : ∑ v : V, w v * x v = ∑ j : ι, lam j * ∑ v ∈ I j, w v := by
      have h1 : ∀ v : V, w v * x v = ∑ j : ι, (if v ∈ I j then lam j * w v else 0) := fun v => by
        rw [hconv v, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    obtain ⟨j₀, _, hj₀_min⟩ :=
      (Finset.univ : Finset ι).exists_min_image (fun j => ∑ v ∈ I j, w v) hne
    refine ⟨I j₀, hqk j₀, ?_⟩
    rw [hswap]
    calc ∑ v ∈ I j₀, w v
        = (∑ j : ι, lam j) * ∑ v ∈ I j₀, w v := by rw [hlam_sum, one_mul]
      _ = ∑ j : ι, lam j * ∑ v ∈ I j₀, w v := Finset.sum_mul _ _ _
      _ ≤ ∑ j : ι, lam j * ∑ v ∈ I j, w v :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hj₀_min j (Finset.mem_univ j)) (le_of_lt (hlam_pos j))
  obtain ⟨Q₀, hQ₀_qk, hQ₀_le⟩ := hw_bound (fun _ => 1)
  have hq2_real : (D.q2 : ℝ) ≤ ∑ v : V, x v := by
    have h1 : (D.q2 : ℝ) ≤ (Q₀.card : ℝ) := by exact_mod_cast D.q2_le_of_isQuasiKernel hQ₀_qk
    have h2 : (Q₀.card : ℝ) ≤ ∑ v : V, x v := by simpa using hQ₀_le
    exact h1.trans h2
  refine ⟨hq2_real, Nat.le_floor hq2_real, hw_bound, fun θ hθ => ?_⟩
  let μ : Finset V → ℝ := fun Q => ∑ j ∈ Finset.univ.filter (fun j : ι => I j = Q), lam j
  have hdisj : Set.PairwiseDisjoint (↑D.qkFinset : Set (Finset V))
      (fun Q => Finset.univ.filter fun j : ι => I j = Q) := fun _ _ _ _ hne' =>
    Finset.disjoint_left.2 fun _ h1 h2 =>
      hne' ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hpart : D.qkFinset.biUnion (fun Q => Finset.univ.filter fun j : ι => I j = Q) =
      Finset.univ := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨I j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hqk j⟩, rfl⟩
  have hprob : Digraph.IsProbDist D.qkFinset μ := by
    refine ⟨fun Q _ => Finset.sum_nonneg fun j _ => le_of_lt (hlam_pos j), fun Q hQ => ?_, ?_⟩
    · have hemp : Finset.univ.filter (fun j : ι => I j = Q) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hEq; exact hQ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq ▸ hqk j⟩)
      simp [μ, hemp]
    · change ∑ Q ∈ D.qkFinset, ∑ j ∈ Finset.univ.filter (fun j : ι => I j = Q), lam j = 1
      rw [← Finset.sum_biUnion hdisj, hpart, hlam_sum]
  refine ⟨μ, hprob, fun v => ?_⟩
  have hload_eq : ∑ Q ∈ D.qkFinset, (if v ∈ Q then μ Q else 0) = x v := by
    rw [← Finset.sum_filter, hconv v, ← Finset.sum_filter]
    have hdisj' : Set.PairwiseDisjoint (↑(D.qkFinset.filter fun Q => v ∈ Q) : Set (Finset V))
        (fun Q => Finset.univ.filter fun j : ι => I j = Q) :=
      hdisj.subset (Finset.filter_subset _ D.qkFinset)
    have hpart' : (D.qkFinset.filter fun Q => v ∈ Q).biUnion
        (fun Q => Finset.univ.filter fun j : ι => I j = Q) =
        Finset.univ.filter fun j : ι => v ∈ I j := by
      ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨_, hvQ⟩, hEq⟩ => hEq.symm ▸ hvQ,
        fun hvI => ⟨I j, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hqk j⟩, hvI⟩, rfl⟩⟩
    rw [← Finset.sum_biUnion hdisj', hpart']
  rw [hload_eq]; exact hθ v

/-- **Theorem 3.1c (`boros_gurvich_scarf_es_qk`):**
Whenever a Scarf fractional 1-kernel `x` lies in `STAB(G(D))` (e.g. every normal /
clique-kernelled perfect digraph, unbounded `Δ⁻, Δ⁺, ω(G)`!), every support independent set
`I_j` is an exact integral 1-kernel of `D`, yielding `D.HasHalfCovGe (1 / 2)`,
`D.HasCovGe (1 / 2)`, and (when sink-free) `2 * D.q2 ≤ |V|`. -/
theorem boros_gurvich_scarf_es_qk (D : Digraph V) (x : V → ℝ)
    (hScarf : IsScarfFractionalKernel D x)
    {ι : Type*} [Fintype ι] (lam : ι → ℝ) (I : ι → Finset V)
    (hlam_pos : ∀ j, 0 < lam j) (hlam_sum : ∑ j, lam j = 1)
    (hI_ind : ∀ j, D.IsIndep (I j))
    (hconv : ∀ v, x v = ∑ j, if v ∈ I j then lam j else 0) :
    (∀ j, D.IsKernel (I j)) ∧
    D.HasHalfCovGe (1 / 2 : ℝ) ∧ D.HasCovGe (1 / 2 : ℝ) ∧
    (D.IsSinkFree → 2 * D.q2 ≤ Fintype.card V) := by
  classical
  have hker : ∀ j, D.IsKernel (I j) := by
    intro j₀
    refine ⟨hI_ind j₀, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    obtain ⟨C, hC_clq, _, hC_tight, hC_supp⟩ := hScarf.2.2 u
    have hinter_le1 : ∀ j : ι, (I j ∩ C).card ≤ 1 := fun j => by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      by_contra hne
      rcases hC_clq a (Finset.mem_inter.1 ha).2 b (Finset.mem_inter.1 hb).2 hne with hab | hba
      · exact hI_ind j a (Finset.mem_inter.1 ha).1 b (Finset.mem_inter.1 hb).1 hab
      · exact hI_ind j b (Finset.mem_inter.1 hb).1 a (Finset.mem_inter.1 ha).1 hba
    have hsum_inter : ∑ j : ι, lam j * ((I j ∩ C).card : ℝ) = 1 := by
      have h1 : ∑ v ∈ C, x v = ∑ j : ι, lam j * ((I j ∩ C).card : ℝ) := by
        have hrew : ∑ v ∈ C, x v = ∑ v ∈ C, ∑ j : ι, (if v ∈ I j then lam j else 0) :=
          Finset.sum_congr rfl fun v _ => hconv v
        rw [hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [← h1, hC_tight]
    have hcard_pos : 0 < (I j₀ ∩ C).card := by
      by_contra h0
      have hcard0 : (I j₀ ∩ C).card = 0 := by omega
      have hlt : ∑ j : ι, lam j * ((I j ∩ C).card : ℝ) < ∑ j : ι, lam j := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
        · have hle : ((I j ∩ C).card : ℝ) ≤ 1 := by exact_mod_cast hinter_le1 j
          have hpos := hlam_pos j
          nlinarith
        · rw [hcard0, Nat.cast_zero, mul_zero]; exact hlam_pos j₀
      linarith
    obtain ⟨v, hv⟩ := Finset.card_pos.1 hcard_pos
    have hvI : v ∈ I j₀ := (Finset.mem_inter.1 hv).1
    have hvC : v ∈ C := (Finset.mem_inter.1 hv).2
    have hxv_pos : 0 < x v := by
      rw [hconv v]
      refine lt_of_lt_of_le (hlam_pos j₀) ?_
      calc lam j₀ = (if v ∈ I j₀ then lam j₀ else 0) := by simp [hvI]
        _ ≤ ∑ j : ι, (if v ∈ I j then lam j else 0) :=
          Finset.single_le_sum (f := fun j : ι => if v ∈ I j then lam j else 0)
            (fun j _ => by split_ifs <;> [exact le_of_lt (hlam_pos j); exact le_rfl])
            (Finset.mem_univ j₀)
    rcases hC_supp v hvC hxv_pos with rfl | huv
    · exact D.subset_closedIn _ hvI
    · exact D.mem_closedIn.2 (Or.inr ⟨v, hvI, huv⟩)
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hlam_sum
    norm_num at hlam_sum
  obtain ⟨j₀, _⟩ := hne
  have hhalf := D.hasHalfCovGe_half_of_isKernel (hker j₀)
  have hcov := D.hasCovGe_of_hasHalfCovGe hhalf
  exact ⟨hker, hhalf, hcov, fun hsf => D.sinkFree_q2_le_half_of_hasCovGe_half hsf hcov⟩

omit [DecidableEq V] in
/-- **Theorem 3.1d (`chordal_clique_polytope_integral` — 15-Line Zero-PGT Elementary Proof):**
For every chordal graph `G` (given by a simplicial elimination ordering `elim : Fin |V| ≃ V`)
and every real weight `w : V → ℝ`, simplicial forward dual-fitting + backward greedy
independent set extraction yields an independent set `I` maximizing `⟨w, x⟩` over the entire
clique polytope `{x ≥ 0 : ∀ C clique, ∑_{v ∈ C} x v ≤ 1}`. -/
theorem chordal_clique_polytope_integral (G : SimpleGraph V)
    (elim : Fin (Fintype.card V) ≃ V)
    (hsimplicial : ∀ i j k : Fin (Fintype.card V), i < j → i < k →
      G.Adj (elim i) (elim j) → G.Adj (elim i) (elim k) → j ≠ k → G.Adj (elim j) (elim k))
    (w : V → ℝ) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      ∀ x : V → ℝ, (∀ v, 0 ≤ x v) →
        (∀ C : Finset V, G.IsClique (C : Set V) → ∑ v ∈ C, x v ≤ 1) →
        ∑ v : V, w v * x v ≤ ∑ v ∈ I, w v := by
  classical
  let n : ℕ := Fintype.card V
  let clq : Fin n → Finset V := fun i =>
    insert (elim i) (Finset.univ.filter fun v : V => i < elim.symm v ∧ G.Adj (elim i) v)
  have hclq_isClique : ∀ i : Fin n, G.IsClique (clq i : Set V) := by
    intro i u hu v hv huv
    have hu' : u ∈ clq i := hu
    have hv' : v ∈ clq i := hv
    rcases Finset.mem_insert.1 hu' with rfl | huF
    · rcases Finset.mem_insert.1 hv' with rfl | hvF
      · exact (huv rfl).elim
      · exact (Finset.mem_filter.1 hvF).2.2
    · rcases Finset.mem_insert.1 hv' with rfl | hvF
      · exact (G.adj_comm (elim i) u).1 (Finset.mem_filter.1 huF).2.2
      · have hiu : i < elim.symm u := (Finset.mem_filter.1 huF).2.1
        have hiv : i < elim.symm v := (Finset.mem_filter.1 hvF).2.1
        have hau : G.Adj (elim i) (elim (elim.symm u)) := by
          simpa using (Finset.mem_filter.1 huF).2.2
        have hav : G.Adj (elim i) (elim (elim.symm v)) := by
          simpa using (Finset.mem_filter.1 hvF).2.2
        have hne' : elim.symm u ≠ elim.symm v := fun h => huv (by simpa using congrArg elim h)
        simpa using hsimplicial i (elim.symm u) (elim.symm v) hiu hiv hau hav hne'
  have hclq_le : ∀ i j : Fin n, elim j ∈ clq i → i ≤ j := by
    intro i j hmem
    rcases Finset.mem_insert.1 hmem with heq | hF
    · have hij : j = i := elim.injective heq
      exact le_of_eq hij.symm
    · have hlt := (Finset.mem_filter.1 hF).2.1
      simpa using le_of_lt hlt
  let nextY : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k y =>
    if hk : k < n then
      let idx : Fin n := ⟨k, hk⟩
      Function.update y idx
        (max (0 : ℝ) (w (elim idx) -
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < k ∧ elim idx ∈ clq j), y j))
    else y
  let yAt : ℕ → (Fin n → ℝ) := Nat.rec (fun _ => 0) nextY
  have hyAt_stable : ∀ (k m : ℕ) (j : Fin n), j.1 < k → k ≤ m → yAt m j = yAt k j := by
    intro k m j hjk hkm
    induction hkm with
    | refl => rfl
    | @step m' hm' ih =>
      rw [← ih]
      change nextY m' (yAt m') j = yAt m' j
      dsimp only [nextY]
      split_ifs with hm_lt
      · have hne : j ≠ ⟨m', hm_lt⟩ := fun h => by
          have hk_le : k ≤ m' := hm'
          have hv : j.1 = m' := congrArg Fin.val h
          omega
        exact Function.update_of_ne hne _ _
      · rfl
  let y : Fin n → ℝ := yAt n
  have hy_eq : ∀ i : Fin n,
      y i = max (0 : ℝ) (w (elim i) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1 ∧ elim i ∈ clq j), y j) := by
    intro i
    have hst : y i = yAt (i.1 + 1) i := hyAt_stable (i.1 + 1) n i (by omega) i.2
    rw [hst]
    change nextY i.1 (yAt i.1) i = _
    dsimp only [nextY]
    simp only [i.2, ↓reduceDIte]
    have hidx : (⟨i.1, i.2⟩ : Fin n) = i := Fin.ext rfl
    rw [hidx, Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j.1 < i.1 := (Finset.mem_filter.1 hj).2.1
    exact (hyAt_stable i.1 n j hj_lt (le_of_lt i.2)).symm
  have hy_nn : ∀ i : Fin n, 0 ≤ y i := fun i => by rw [hy_eq i]; exact le_max_left _ _
  have hsum_split : ∀ i : Fin n,
      (∑ j : Fin n, if elim i ∈ clq j then y j else 0) =
        y i + ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1 ∧ elim i ∈ clq j), y j := by
    intro i
    rw [← Finset.sum_filter]
    have hmem_i : i ∈ Finset.univ.filter (fun j : Fin n => elim i ∈ clq j) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ i, Finset.mem_insert_self _ _⟩
    rw [← Finset.add_sum_erase _ _ hmem_i]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hmem⟩
      have hle := hclq_le j i hmem
      have hlt : j.1 < i.1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      exact ⟨hlt, hmem⟩
    · rintro ⟨hlt, hmem⟩
      exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, hmem⟩
  have hy_cover : ∀ i : Fin n, w (elim i) ≤ ∑ j : Fin n, if elim i ∈ clq j then y j else 0 := by
    intro i
    rw [hsum_split i]
    have hge : w (elim i) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1 ∧ elim i ∈ clq j), y j ≤ y i := by
      rw [hy_eq i]; exact le_max_right _ _
    linarith
  have hy_tight : ∀ i : Fin n, 0 < y i →
      (∑ j : Fin n, if elim i ∈ clq j then y j else 0) = w (elim i) := by
    intro i hpos
    rw [hsum_split i]
    have heq := hy_eq i
    have hmax : max (0 : ℝ) (w (elim i) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1 ∧ elim i ∈ clq j), y j) =
        w (elim i) -
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.1 < i.1 ∧ elim i ∈ clq j), y j := by
      rw [max_eq_right_iff]
      by_contra hlt
      push Not at hlt
      rw [max_eq_left (le_of_lt hlt)] at heq
      linarith
    rw [hmax] at heq; linarith
  let stepI : ℕ → Finset V → Finset V := fun t S =>
    if ht : t < n then
      let idx : Fin n :=
        ⟨n - 1 - t, Nat.lt_of_le_of_lt (Nat.sub_le (n - 1) t)
          (Nat.sub_lt (Nat.zero_lt_of_lt ht) Nat.one_pos)⟩
      @ite (Finset V) (0 < y idx ∧ ∀ u ∈ S, ¬ G.Adj (elim idx) u) (Classical.propDecidable _)
        (insert (elim idx) S) S
    else S
  let IAt : ℕ → Finset V := Nat.rec ∅ stepI
  have hIAt : ∀ t : ℕ, t ≤ n →
      G.IsIndepSet (SetLike.coe (IAt t)) ∧
      (∀ u ∈ IAt t, n - t ≤ (elim.symm u).1 ∧ 0 < y (elim.symm u)) ∧
      (∀ i : Fin n, n - t ≤ i.1 → 0 < y i → ∃ u ∈ IAt t, u ∈ clq i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨by simp [IAt], fun _ hu => (Finset.notMem_empty _ hu).elim, fun i hi => ?_⟩
      have := i.2; omega
    | succ t iht =>
      intro ht1
      obtain ⟨hInd, hMem, hHit⟩ := iht (by omega)
      have ht_lt : t < n := by omega
      let idx : Fin n := ⟨n - 1 - t, by omega⟩
      have hstep_eq : IAt (t + 1) =
          @ite (Finset V) (0 < y idx ∧ ∀ u ∈ IAt t, ¬ G.Adj (elim idx) u)
            (Classical.propDecidable _) (insert (elim idx) (IAt t)) (IAt t) := by
        change stepI t (IAt t) = _
        dsimp only [stepI]
        simp only [ht_lt, ↓reduceDIte]
        rfl
      rcases Classical.em (0 < y idx ∧ ∀ u ∈ IAt t, ¬ G.Adj (elim idx) u) with hcond | hcond
      · rw [hstep_eq.trans ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).2
          fun hn => (hn hcond).elim)]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha b hb hab
          have ha' : a ∈ insert (elim idx) (IAt t) := ha
          have hb' : b ∈ insert (elim idx) (IAt t) := hb
          rcases Finset.mem_insert.1 ha' with rfl | haS
          · rcases Finset.mem_insert.1 hb' with rfl | hbS
            · exact (hab rfl).elim
            · exact hcond.2 b hbS
          · rcases Finset.mem_insert.1 hb' with rfl | hbS
            · exact fun h => hcond.2 a haS ((G.adj_comm a (elim idx)).1 h)
            · exact hInd (Finset.mem_coe.2 haS) (Finset.mem_coe.2 hbS) hab
        · intro u hu
          rcases Finset.mem_insert.1 hu with rfl | huS
          · simp only [Equiv.symm_apply_apply]
            exact ⟨by dsimp [idx]; omega, hcond.1⟩
          · obtain ⟨hge, hypos⟩ := hMem u huS
            exact ⟨by omega, hypos⟩
        · intro i hi hyi
          by_cases heq : i.1 = n - 1 - t
          · have hi_idx : i = idx := Fin.ext heq
            rw [hi_idx]
            exact ⟨elim idx, Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
          · obtain ⟨u, huS, huC⟩ := hHit i (by omega) hyi
            exact ⟨u, Finset.mem_insert_of_mem huS, huC⟩
      · rw [hstep_eq.trans ((@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).2
          fun hp => (hcond hp).elim)]
        refine ⟨hInd, fun u hu => ?_, fun i hi hyi => ?_⟩
        · obtain ⟨hge, hypos⟩ := hMem u hu
          exact ⟨by omega, hypos⟩
        · by_cases heq : i.1 = n - 1 - t
          · have hi_idx : i = idx := Fin.ext heq
            rw [hi_idx] at hyi ⊢
            have hnot_all : ¬ ∀ u ∈ IAt t, ¬ G.Adj (elim idx) u := fun hall => hcond ⟨hyi, hall⟩
            push Not at hnot_all
            obtain ⟨u, huS, hadj⟩ := hnot_all
            have hu_ge := (hMem u huS).1
            have hidx_lt : idx < elim.symm u := by
              change idx.1 < (elim.symm u).1; dsimp [idx]; omega
            exact ⟨u, huS, Finset.mem_insert_of_mem (Finset.mem_filter.2
              ⟨Finset.mem_univ u, hidx_lt, hadj⟩)⟩
          · exact hHit i (by omega) hyi
  obtain ⟨hI_ind, hI_mem, hI_hit⟩ := hIAt n le_rfl
  let I : Finset V := IAt n
  have hI_inter : ∀ j : Fin n, 0 < y j → (I ∩ clq j).card = 1 := fun j hyj => by
    obtain ⟨u, huI, huC⟩ := hI_hit j (by omega) hyj
    have hge1 : 1 ≤ (I ∩ clq j).card := Finset.card_pos.2 ⟨u, Finset.mem_inter.2 ⟨huI, huC⟩⟩
    have hle1 : (I ∩ clq j).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      by_contra hne
      exact hI_ind (Finset.mem_coe.2 (Finset.mem_inter.1 ha).1)
        (Finset.mem_coe.2 (Finset.mem_inter.1 hb).1) hne
        (hclq_isClique j (Finset.mem_coe.2 (Finset.mem_inter.1 ha).2)
          (Finset.mem_coe.2 (Finset.mem_inter.1 hb).2) hne)
    omega
  refine ⟨I, hI_ind, fun x hx_nn hx_clq => ?_⟩
  have hstep1 : ∑ v : V, w v * x v ≤ ∑ j : Fin n, y j * ∑ v ∈ clq j, x v := by
    have hcov_v : ∀ v : V, w v ≤ ∑ j : Fin n, if v ∈ clq j then y j else 0 := fun v => by
      simpa using hy_cover (elim.symm v)
    calc ∑ v : V, w v * x v
        ≤ ∑ v : V, (∑ j : Fin n, if v ∈ clq j then y j else 0) * x v :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcov_v v) (hx_nn v)
      _ = ∑ v : V, ∑ j : Fin n, (if v ∈ clq j then y j * x v else 0) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = ∑ j : Fin n, ∑ v : V, (if v ∈ clq j then y j * x v else 0) := Finset.sum_comm
      _ = ∑ j : Fin n, y j * ∑ v ∈ clq j, x v := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hstep2 : ∑ j : Fin n, y j * ∑ v ∈ clq j, x v ≤ ∑ j : Fin n, y j := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc y j * ∑ v ∈ clq j, x v ≤ y j * 1 :=
          mul_le_mul_of_nonneg_left (hx_clq (clq j) (hclq_isClique j)) (hy_nn j)
      _ = y j := mul_one _
  have hstep3 : ∑ j : Fin n, y j = ∑ v ∈ I, w v := by
    have h1 : ∑ j : Fin n, y j = ∑ j : Fin n, y j * ((I ∩ clq j).card : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_lt_of_le (hy_nn j) with hy0 | hypos
      · rw [← hy0]; ring
      · rw [hI_inter j hypos, Nat.cast_one, mul_one]
    have h2 : ∑ j : Fin n, y j * ((I ∩ clq j).card : ℝ) =
        ∑ v ∈ I, ∑ j : Fin n, (if v ∈ clq j then y j else 0) := by
      have hcard : ∀ j : Fin n, y j * ((I ∩ clq j).card : ℝ) =
          ∑ v ∈ I, (if v ∈ clq j then y j else 0) := fun j => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
          mul_comm]
      rw [Finset.sum_congr rfl fun j _ => hcard j, Finset.sum_comm]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun v hv => ?_
    simpa using hy_tight (elim.symm v) (hI_mem v hv).2
  exact hstep1.trans (hstep2.trans (le_of_eq hstep3))

omit [DecidableEq V] in
/-- **Theorem 3.1d Corollary (`chordal_clique_polytope_unique_max_integral`):**
Every strict linear maximizer (extreme point / Scarf BFS) of the clique polytope of a chordal
graph `G` is already `{0, 1}`-integral (zero PGT!). -/
theorem chordal_clique_polytope_unique_max_integral (G : SimpleGraph V)
    (elim : Fin (Fintype.card V) ≃ V)
    (hsimplicial : ∀ i j k : Fin (Fintype.card V), i < j → i < k →
      G.Adj (elim i) (elim j) → G.Adj (elim i) (elim k) → j ≠ k → G.Adj (elim j) (elim k))
    (x : V → ℝ) (hx_nn : ∀ v, 0 ≤ x v)
    (hx_clq : ∀ C : Finset V, G.IsClique (C : Set V) → ∑ v ∈ C, x v ≤ 1)
    (w : V → ℝ)
    (huniq : ∀ y : V → ℝ, (∀ v, 0 ≤ y v) →
      (∀ C : Finset V, G.IsClique (C : Set V) → ∑ v ∈ C, y v ≤ 1) →
      y ≠ x → ∑ v : V, w v * y v < ∑ v : V, w v * x v) :
    ∀ v : V, x v = 0 ∨ x v = 1 := by
  classical
  let w' : V → ℝ := fun v => max 0 (w v)
  obtain ⟨I, hI_ind, hI_max⟩ :=
    chordal_clique_polytope_integral G elim hsimplicial w'
  let I' : Finset V := I.filter fun v => 0 < w v
  have hI'_ind : G.IsIndepSet (I' : Set V) :=
    fun a ha b hb hab => hI_ind (Finset.mem_coe.2 (Finset.filter_subset _ I ha))
      (Finset.mem_coe.2 (Finset.filter_subset _ I hb)) hab
  let yI : V → ℝ := fun v => if v ∈ I' then 1 else 0
  have hyI_nn : ∀ v, 0 ≤ yI v := fun v => by dsimp [yI]; split_ifs <;> norm_num
  have hyI_clq : ∀ C : Finset V, G.IsClique (C : Set V) → ∑ v ∈ C, yI v ≤ 1 := by
    intro C hC
    have hcard : (I' ∩ C).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      by_contra hne
      exact hI'_ind (Finset.mem_coe.2 (Finset.mem_inter.1 ha).1)
        (Finset.mem_coe.2 (Finset.mem_inter.1 hb).1) hne
        (hC (Finset.mem_coe.2 (Finset.mem_inter.1 ha).2)
          (Finset.mem_coe.2 (Finset.mem_inter.1 hb).2) hne)
    have hsum : ∑ v ∈ C, yI v = ((I' ∩ C).card : ℝ) := by
      dsimp only [yI]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]; exact_mod_cast hcard
  have hle : ∑ v : V, w v * x v ≤ ∑ v : V, w v * yI v := by
    have h1 : ∑ v : V, w v * x v ≤ ∑ v : V, w' v * x v :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (le_max_right 0 (w v)) (hx_nn v)
    have h2 : ∑ v : V, w' v * x v ≤ ∑ v ∈ I, w' v := hI_max x hx_nn hx_clq
    have h3 : ∑ v ∈ I, w' v = ∑ v ∈ I', w v := by
      rw [← Finset.sum_filter_add_sum_filter_not I (fun v => 0 < w v) w']
      have hzero : ∑ v ∈ I.filter (fun v => ¬ 0 < w v), w' v = 0 :=
        Finset.sum_eq_zero fun v hv => max_eq_left (not_lt.1 (Finset.mem_filter.1 hv).2)
      rw [hzero, add_zero]
      exact Finset.sum_congr rfl fun v hv => max_eq_right (le_of_lt (Finset.mem_filter.1 hv).2)
    have h4 : ∑ v : V, w v * yI v = ∑ v ∈ I', w v := by
      have hrew : ∀ v : V, w v * yI v = if v ∈ I' then w v else 0 := fun v => by
        dsimp [yI]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun v _ => hrew v, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    linarith
  have heq : yI = x := by
    by_contra hne
    exact not_lt_of_ge hle (huniq yI hyI_nn hyI_clq hne)
  intro v; rw [← heq]; dsimp [yI]; split_ifs <;> simp

end ScarfStabAndChordal

section ScarfCliqueBlockPipage

variable {V : Type*} [DecidableEq V]

open Classical in
/-- Unordered undirected edges of `D` induced on `S` (as 2-element finsets). -/
noncomputable def undirEdges (D : Digraph V) (S : Finset V) : Finset (Finset V) :=
  (S.powersetCard 2).filter fun e => ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ D.undirAdj u v

variable [Fintype V]

/-- A partition `V = ⊔_{i : Fin m} C i` of `V` into undirected cliques of `D`. -/
def IsCliquePartition (D : Digraph V) {m : ℕ} (C : Fin m → Finset V) : Prop :=
  (∀ i : Fin m, D.IsUndirClique (C i)) ∧
  (∀ i j : Fin m, i ≠ j → Disjoint (C i) (C j)) ∧
  Finset.univ.biUnion C = Finset.univ

/-- Exact block-factored 2-quasi-kernel miss potential
`Ψ_miss^{blk}(x) = ∑_u ∏_i (1 - ∑_{v ∈ N^{+2}[u] ∩ C_i} x_v)`. -/
noncomputable def blockMissPotential (D : Digraph V) {m : ℕ} (C : Fin m → Finset V)
    (x : V → ℝ) : ℝ :=
  ∑ u : V, ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v)

open Classical in
/-- Undirected edges of `D` joining vertices in distinct clique blocks of `C`. -/
noncomputable def crossUndirEdges (D : Digraph V) {m : ℕ} (C : Fin m → Finset V) :
    Finset (Finset V) :=
  (undirEdges D Finset.univ).filter fun e => ∀ i : Fin m, ¬ (e ⊆ C i)

/-- Cross-block conflict quadratic `Q_G^{cross}(x) = ∑_{uv ∈ E_cross} x_u x_v`. -/
noncomputable def crossEdgeQuadratic (D : Digraph V) {m : ℕ} (C : Fin m → Finset V)
    (x : V → ℝ) : ℝ :=
  ∑ e ∈ crossUndirEdges D C, ∏ v ∈ e, x v

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha iht =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- Equal-weight AM-GM inequality `∏_{i ∈ s} z_i ≤ ((∑_{i ∈ s} z_i) / |s|)^{|s|}`, proved
elementarily from `Real.add_one_le_exp`. -/
private lemma prod_le_avg_pow {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z : ι → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∏ i ∈ s, z i ≤ ((∑ i ∈ s, z i) / (s.card : ℝ)) ^ s.card := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  set A : ℝ := (∑ i ∈ s, z i) / (s.card : ℝ)
  have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg hz) (le_of_lt hcard_pos)
  by_cases hA0 : A = 0
  · have hsum0 : ∑ i ∈ s, z i = 0 := by
      have : A * (s.card : ℝ) = ∑ i ∈ s, z i := div_mul_cancel₀ _ (ne_of_gt hcard_pos)
      rw [hA0, zero_mul] at this; exact this.symm
    obtain ⟨i₀, hi₀⟩ := hs
    have hzi₀ : z i₀ = 0 := (Finset.sum_eq_zero_iff_of_nonneg hz).1 hsum0 i₀ hi₀
    have hprod0 : ∏ i ∈ s, z i = 0 := Finset.prod_eq_zero hi₀ hzi₀
    rw [hprod0, hA0]
    exact pow_nonneg le_rfl _
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hpow_pos : 0 < A ^ s.card := pow_pos hA_pos _
    have hterm : ∀ i ∈ s, z i / A ≤ Real.exp (z i / A - 1) := fun i _ => by
      have h := Real.add_one_le_exp (z i / A - 1)
      linarith
    have hprod_le : ∏ i ∈ s, (z i / A) ≤ ∏ i ∈ s, Real.exp (z i / A - 1) :=
      prod_le_prod_of_nonneg s (fun i => z i / A) (fun i => Real.exp (z i / A - 1))
        (fun i hi => div_nonneg (hz i hi) (le_of_lt hA_pos)) hterm
    have hsum_exp : ∑ i ∈ s, (z i / A - 1) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_eq : ∑ i ∈ s, z i = A * (s.card : ℝ) :=
        (div_mul_cancel₀ (∑ i ∈ s, z i) (ne_of_gt hcard_pos)).symm
      rw [hsum_eq, mul_div_cancel_left₀ _ (ne_of_gt hA_pos), sub_self]
    have hexp_eq : ∏ i ∈ s, Real.exp (z i / A - 1) = 1 := by
      rw [← Real.exp_sum, hsum_exp, Real.exp_zero]
    have hprod_div : ∏ i ∈ s, (z i / A) = (∏ i ∈ s, z i) / A ^ s.card := by
      rw [Finset.prod_div_distrib, Finset.prod_const]
    rw [hprod_div, hexp_eq, div_le_one hpow_pos] at hprod_le
    exact hprod_le

/-- Elementary exponential floor `(1 - 1 / r)^r ≤ (Real.exp 1)⁻¹` for all `r ≥ 1`. -/
private lemma one_sub_inv_pow_le_inv_exp {r : ℕ} (hr : 1 ≤ r) :
    (1 - 1 / (r : ℝ)) ^ r ≤ (Real.exp 1)⁻¹ := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : 1 / (r : ℝ) ≤ 1 := by rw [div_le_one hr_pos]; exact_mod_cast hr
    linarith
  have h2 : 1 - 1 / (r : ℝ) ≤ Real.exp (-(1 / (r : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (r : ℝ)))
    linarith
  calc (1 - 1 / (r : ℝ)) ^ r
      ≤ (Real.exp (-(1 / (r : ℝ)))) ^ r := pow_le_pow_left₀ h1 h2 r
    _ = Real.exp ((r : ℝ) * (-(1 / (r : ℝ)))) := (Real.exp_nat_mul _ r).symm
    _ = Real.exp (-1) := by
        congr 1; field_simp [ne_of_gt hr_pos]
    _ = (Real.exp 1)⁻¹ := Real.exp_neg 1

/-- Padded block `C i ⊔ {dummy i}` on `V ⊕ Fin m`. -/
private def padBlock {m : ℕ} (C : Fin m → Finset V) (i : Fin m) : Finset (V ⊕ Fin m) :=
  (C i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ {Sum.inr i}

private lemma padBlocks_partition {D : Digraph V} {m : ℕ} {C : Fin m → Finset V}
    (hpart : IsCliquePartition D C) :
    let blocks : Finset (Finset (V ⊕ Fin m)) := Finset.univ.image (padBlock C)
    (blocks : Set (Finset (V ⊕ Fin m))).PairwiseDisjoint id ∧
    blocks.biUnion id = Finset.univ := by
  intro blocks
  refine ⟨?_, ?_⟩
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases Finset.mem_image.1 hB₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hB₂ with ⟨j, _, rfl⟩
    have hij : i ≠ j := fun h => hne (congrArg (padBlock C) h)
    refine Finset.disjoint_left.2 fun w hw₁ hw₂ => ?_
    rcases Finset.mem_union.1 hw₁ with h1L | h1R <;> rcases Finset.mem_union.1 hw₂ with h2L | h2R
    · rcases Finset.mem_map.1 h1L with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.1 h2L with ⟨v, hv, heq⟩
      exact Finset.disjoint_left.1 (hpart.2.1 i j hij) hu (Sum.inl.inj heq ▸ hv)
    · rcases Finset.mem_map.1 h1L with ⟨_, _, h⟩
      exact Sum.inl_ne_inr (h.trans (Finset.mem_singleton.1 h2R))
    · rcases Finset.mem_map.1 h2L with ⟨_, _, h⟩
      exact Sum.inl_ne_inr (h.trans (Finset.mem_singleton.1 h1R))
    · exact hij (Sum.inr.inj ((Finset.mem_singleton.1 h1R).symm.trans (Finset.mem_singleton.1 h2R)))
  · ext w
    simp only [blocks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq,
      iff_true]
    cases w with
    | inl v =>
      have hv : v ∈ Finset.univ.biUnion C := by rw [hpart.2.2]; exact Finset.mem_univ v
      rcases Finset.mem_biUnion.1 hv with ⟨i, _, hvi⟩
      exact ⟨padBlock C i, ⟨i, rfl⟩,
        Finset.mem_union_left _ (Finset.mem_map.2 ⟨v, hvi, rfl⟩)⟩
    | inr i =>
      exact ⟨padBlock C i, ⟨i, rfl⟩, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩

/-- Exact intra-block pair-affinity (`C = 0`) of each vertex `u`'s block-factored miss product
`Φ_u(y) = ∏ i, (1 - ∑_{v ∈ N^{+2}[u] ∩ C i} y (inl v))`: BOTH `Φ_u` and `-Φ_u` are
pair-concave on the padded clique blocks! -/
private lemma blockMissFactor_pair_affine (D : Digraph V) {m : ℕ} {C : Fin m → Finset V}
    (hpart : IsCliquePartition D C) (u : V) :
    let blocks : Finset (Finset (V ⊕ Fin m)) := Finset.univ.image (padBlock C)
    let Φu : (V ⊕ Fin m → ℝ) → ℝ := fun y =>
      ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, y (Sum.inl v))
    IsPairConcaveOn blocks Φu ∧ IsPairConcaveOn blocks (fun y => -Φu y) := by
  intro blocks Φu
  have haff : ∀ y : V ⊕ Fin m → ℝ, ∀ B ∈ blocks, ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ∀ t₁ t₂ : ℝ,
        t₂ * Φu (y + t₁ • (Pi.single a (1 : ℝ) - Pi.single b 1)) +
        t₁ * Φu (y - t₂ • (Pi.single a (1 : ℝ) - Pi.single b 1)) =
        (t₁ + t₂) * Φu y := by
    intro y B hB a ha b hb _ t₁ t₂
    rcases Finset.mem_image.1 hB with ⟨j, _, rfl⟩
    let d : V ⊕ Fin m → ℝ := Pi.single a (1 : ℝ) - Pi.single b 1
    change t₂ * Φu (y + t₁ • d) + t₁ * Φu (y - t₂ • d) = (t₁ + t₂) * Φu y
    have hconst_i : ∀ i : Fin m, i ≠ j → ∀ t : ℝ,
        (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, (y + t • d) (Sum.inl v)) =
        (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, y (Sum.inl v)) := by
      intro i hij t
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvCi : v ∈ C i := (Finset.mem_inter.1 hv).2
      have hne_a : (Sum.inl v : V ⊕ Fin m) ≠ a := by
        intro heq
        have ha' : (Sum.inl v : V ⊕ Fin m) ∈ padBlock C j := heq ▸ ha
        rcases Finset.mem_union.1 ha' with hL | hR
        · rcases Finset.mem_map.1 hL with ⟨w, hw, hvw⟩
          exact Finset.disjoint_left.1 (hpart.2.1 i j hij) hvCi (Sum.inl.inj hvw ▸ hw)
        · exact Sum.inl_ne_inr (Finset.mem_singleton.1 hR)
      have hne_b : (Sum.inl v : V ⊕ Fin m) ≠ b := by
        intro heq
        have hb' : (Sum.inl v : V ⊕ Fin m) ∈ padBlock C j := heq ▸ hb
        rcases Finset.mem_union.1 hb' with hL | hR
        · rcases Finset.mem_map.1 hL with ⟨w, hw, hvw⟩
          exact Finset.disjoint_left.1 (hpart.2.1 i j hij) hvCi (Sum.inl.inj hvw ▸ hw)
        · exact Sum.inl_ne_inr (Finset.mem_singleton.1 hR)
      have hd0 : d (Sum.inl v) = 0 := by
        change (Pi.single a (1 : ℝ) : V ⊕ Fin m → ℝ) (Sum.inl v) -
          (Pi.single b (1 : ℝ) : V ⊕ Fin m → ℝ) (Sum.inl v) = 0
        rw [Pi.single_eq_of_ne hne_a, Pi.single_eq_of_ne hne_b, sub_self]
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd0, mul_zero, add_zero]
    let P : ℝ := ∏ i ∈ Finset.univ.erase j, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, y (Sum.inl v))
    let A₀ : ℝ := 1 - ∑ v ∈ D.closedTwoOut u ∩ C j, y (Sum.inl v)
    let B₀ : ℝ := -(∑ v ∈ D.closedTwoOut u ∩ C j, d (Sum.inl v))
    have hΦ_lin : ∀ t : ℝ, Φu (y + t • d) = P * (A₀ + B₀ * t) := fun t => by
      dsimp only [Φu]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j,
          (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, (y + t • d) (Sum.inl v)) = P :=
        Finset.prod_congr rfl fun i hi => hconst_i i (Finset.mem_erase.1 hi).1 t
      have hj_lin : (1 - ∑ v ∈ D.closedTwoOut u ∩ C j, (y + t • d) (Sum.inl v)) = A₀ + B₀ * t := by
        have hsum : ∑ v ∈ D.closedTwoOut u ∩ C j, (y + t • d) (Sum.inl v) =
            (∑ v ∈ D.closedTwoOut u ∩ C j, y (Sum.inl v)) +
            t * ∑ v ∈ D.closedTwoOut u ∩ C j, d (Sum.inl v) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => by simp
        rw [hsum]; dsimp only [A₀, B₀]; ring
      rw [hrest, hj_lin]; ring
    have hneg : y - t₂ • d = y + (-t₂) • d := by funext w; simp [sub_eq_add_neg]
    have h0 : Φu y = P * A₀ := by
      have := hΦ_lin 0; simpa using this
    rw [hneg, hΦ_lin t₁, hΦ_lin (-t₂), h0]
    ring
  refine ⟨fun y _ B hB a ha b hb hab t₁ t₂ _ _ _ _ => le_of_eq (haff y B hB a ha b hb hab t₁ t₂),
    fun y _ B hB a ha b hb hab t₁ t₂ _ _ _ _ => ?_⟩
  have h := haff y B hB a ha b hb hab t₁ t₂
  linarith

private lemma padBlock_binary_eval (D : Digraph V) {m : ℕ} {C : Fin m → Finset V}
    (hpart : IsCliquePartition D C) (χ : V ⊕ Fin m → ℝ)
    (hbin : ∀ w, χ w = 0 ∨ χ w = 1)
    (hsum1 : ∀ i : Fin m, ∑ w ∈ padBlock C i, χ w = 1) :
    let S : Finset V := Finset.univ.filter fun v : V => χ (Sum.inl v) = 1
    (∀ i : Fin m, (S ∩ C i).card ≤ 1) ∧
    (∀ u : V, (∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, χ (Sum.inl v))) =
      if u ∈ D.closedIn (D.closedIn S) then 0 else 1) ∧
    crossEdgeQuadratic D C (fun v => χ (Sum.inl v)) = ((undirEdges D S).card : ℝ) := by
  classical
  intro S
  have hχ_ite : ∀ v : V, χ (Sum.inl v) = if v ∈ S then 1 else 0 := fun v => by
    rcases hbin (Sum.inl v) with h0 | h1
    · have hnot : v ∉ S := by simp [S, h0]
      simp [h0, hnot]
    · have hmem : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, h1⟩
      simp [h1, hmem]
  have hcard_le1 : ∀ i : Fin m, (S ∩ C i).card ≤ 1 := by
    intro i
    have hdisj : Disjoint ((C i).map ⟨Sum.inl, Sum.inl_injective⟩) {Sum.inr i} := by
      refine Finset.disjoint_singleton_right.2 fun h => ?_
      rcases Finset.mem_map.1 h with ⟨_, _, heq⟩; exact Sum.inl_ne_inr heq
    have htot := hsum1 i
    rw [padBlock, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_singleton] at htot
    have hd_nn : 0 ≤ χ (Sum.inr i) := by
      rcases hbin (Sum.inr i) with h0 | h1
      · rw [h0]
      · rw [h1]; norm_num
    have hCi_le1 : ∑ v ∈ C i, χ (Sum.inl v) ≤ 1 := by
      have : ∑ v ∈ C i, χ (Sum.inl v) =
          ∑ x ∈ C i, χ ((⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin m) x) := rfl
      linarith
    have hsum_card : ∑ v ∈ C i, χ (Sum.inl v) = ((S ∩ C i).card : ℝ) := by
      rw [Finset.sum_congr rfl fun v _ => hχ_ite v, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_comm, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_card] at hCi_le1
    exact_mod_cast hCi_le1
  have hmiss : ∀ u : V, (∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, χ (Sum.inl v))) =
      if u ∈ D.closedIn (D.closedIn S) then 0 else 1 := by
    intro u
    have hfac : ∀ i : Fin m,
        1 - ∑ v ∈ D.closedTwoOut u ∩ C i, χ (Sum.inl v) =
          if (S ∩ (D.closedTwoOut u ∩ C i)).Nonempty then 0 else 1 := fun i => by
      have hcard_eq : ∑ v ∈ D.closedTwoOut u ∩ C i, χ (Sum.inl v) =
          ((S ∩ (D.closedTwoOut u ∩ C i)).card : ℝ) := by
        rw [Finset.sum_congr rfl fun v _ => hχ_ite v, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_comm, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_eq]
      have hle : (S ∩ (D.closedTwoOut u ∩ C i)).card ≤ 1 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left Finset.inter_subset_right)).trans
          (hcard_le1 i)
      by_cases hne : (S ∩ (D.closedTwoOut u ∩ C i)).Nonempty
      · have hpos : 0 < (S ∩ (D.closedTwoOut u ∩ C i)).card := Finset.card_pos.2 hne
        have heq1 : (S ∩ (D.closedTwoOut u ∩ C i)).card = 1 := by omega
        simp [hne, heq1]
      · have heq0 : (S ∩ (D.closedTwoOut u ∩ C i)).card = 0 :=
          Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hne)
        simp [hne, heq0]
    rw [Finset.prod_congr rfl fun i _ => hfac i]
    by_cases hu : u ∈ D.closedIn (D.closedIn S)
    · rw [ite_eq_left_iff.2 fun h => (h hu).elim]
      obtain ⟨v, hvS, hv2⟩ := D.mem_closedIn_closedIn_iff.1 hu
      have hv_u : v ∈ Finset.univ.biUnion C := by rw [hpart.2.2]; exact Finset.mem_univ v
      rcases Finset.mem_biUnion.1 hv_u with ⟨i, _, hvi⟩
      have hne : (S ∩ (D.closedTwoOut u ∩ C i)).Nonempty :=
        ⟨v, Finset.mem_inter.2 ⟨hvS, Finset.mem_inter.2 ⟨hv2, hvi⟩⟩⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hne])
    · rw [ite_eq_right_iff.2 fun h => (hu h).elim]
      refine Finset.prod_eq_one fun i _ => ?_
      have hnot : ¬ (S ∩ (D.closedTwoOut u ∩ C i)).Nonempty := fun ⟨v, hv⟩ =>
        hu (D.mem_closedIn_closedIn_iff.2
          ⟨v, (Finset.mem_inter.1 hv).1, (Finset.mem_inter.1 (Finset.mem_inter.1 hv).2).1⟩)
      simp [hnot]
  have hcross : crossEdgeQuadratic D C (fun v => χ (Sum.inl v)) = ((undirEdges D S).card : ℝ) := by
    have hprod_e : ∀ e : Finset V, ∏ v ∈ e, χ (Sum.inl v) = if e ⊆ S then 1 else 0 := fun e => by
      by_cases heS : e ⊆ S
      · rw [ite_eq_left_iff.2 fun h => (h heS).elim]
        exact Finset.prod_eq_one fun v hv => by rw [hχ_ite v]; simp [heS hv]
      · rw [ite_eq_right_iff.2 fun h => (heS h).elim]
        rw [Finset.not_subset] at heS
        rcases heS with ⟨v, hve, hvnot⟩
        exact Finset.prod_eq_zero hve (by rw [hχ_ite v]; simp [hvnot])
    have heq_set : (crossUndirEdges D C).filter (fun e => e ⊆ S) = undirEdges D S := by
      ext e
      simp only [crossUndirEdges, undirEdges, Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨⟨_, hcard⟩, hadj⟩, _⟩, heS⟩
        exact ⟨⟨heS, hcard⟩, hadj⟩
      · rintro ⟨⟨heS, hcard⟩, hadj⟩
        refine ⟨⟨⟨⟨Finset.subset_univ e, hcard⟩, hadj⟩, fun i heC => ?_⟩, heS⟩
        have hle := (Finset.card_le_card (Finset.subset_inter heS heC)).trans (hcard_le1 i)
        omega
    dsimp only [crossEdgeQuadratic]
    rw [Finset.sum_congr rfl fun e _ => hprod_e e, ← Finset.sum_filter, heq_set,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ⟨hcard_le1, hmiss, hcross⟩

/-- **Theorem 3.2a (`scarf_clique_block_pipage_rounding`):**
For ANY finite loopless digraph `D` (non-perfect, arbitrary `C₃`'s & digons, unbounded `Δ⁻, Δ⁺`),
any Scarf fractional 2-QK `x`, and any clique partition `V = ⊔ C_i`, deterministic Partition Pipage
on the padded clique blocks extracts `S ⊆ V` with `|S ∩ C_i| ≤ 1` for all `i` and
`|V \ N^{-2}[S]| + |E(G[S])| ≤ ⌊Ψ_miss^{blk}(x) + Q_G^{cross}(x)⌋`!
In particular, whenever `Ψ_miss^{blk}(x) + Q_G^{cross}(x) < 1`, `S` is an EXACT integral
2-quasi-kernel of `D` with `|S| ≤ m`. -/
theorem scarf_clique_block_pipage_rounding (D : Digraph V) (x : V → ℝ)
    (hScarf : IsScarfFractionalQK D x) {m : ℕ} (C : Fin m → Finset V)
    (hpart : IsCliquePartition D C) :
    ∃ S : Finset V, (∀ i : Fin m, (S ∩ C i).card ≤ 1) ∧
      ((Finset.univ \ D.closedIn (D.closedIn S)).card + (undirEdges D S).card : ℝ) ≤
        blockMissPotential D C x + crossEdgeQuadratic D C x ∧
      (Finset.univ \ D.closedIn (D.closedIn S)).card + (undirEdges D S).card ≤
        Nat.floor (blockMissPotential D C x + crossEdgeQuadratic D C x) ∧
      (blockMissPotential D C x + crossEdgeQuadratic D C x < 1 →
        D.IsQuasiKernel S ∧ S.card ≤ m) := by
  classical
  let blocks : Finset (Finset (V ⊕ Fin m)) := Finset.univ.image (padBlock C)
  obtain ⟨hdisj, hcover⟩ := padBlocks_partition hpart
  let xPad : V ⊕ Fin m → ℝ := Sum.elim x (fun i => 1 - ∑ v ∈ C i, x v)
  have hxPad_box : ∀ w : V ⊕ Fin m, 0 ≤ xPad w ∧ xPad w ≤ 1 := by
    intro w
    cases w with
    | inl v =>
      have hsing : D.IsUndirClique ({v} : Finset V) := fun a ha b hb hab =>
        (hab ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm)).elim
      have hle1 : x v ≤ 1 := by simpa using hScarf.2.1 {v} hsing
      exact ⟨hScarf.1 v, hle1⟩
    | inr i =>
      have hsum_nn : 0 ≤ ∑ v ∈ C i, x v := Finset.sum_nonneg fun v _ => hScarf.1 v
      have hsum_le1 : ∑ v ∈ C i, x v ≤ 1 := hScarf.2.1 (C i) (hpart.1 i)
      dsimp only [xPad, Sum.elim_inr]
      exact ⟨by linarith, by linarith⟩
  have hxPad_sum : ∀ B ∈ blocks, ∑ w ∈ B, xPad w = ((1 : ℕ) : ℝ) := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨i, _, rfl⟩
    have hdisj' : Disjoint ((C i).map ⟨Sum.inl, Sum.inl_injective⟩) {Sum.inr i} := by
      refine Finset.disjoint_singleton_right.2 fun h => ?_
      rcases Finset.mem_map.1 h with ⟨_, _, heq⟩; exact Sum.inl_ne_inr heq
    rw [padBlock, Finset.sum_union hdisj', Finset.sum_map, Finset.sum_singleton]
    simp [xPad]
  let Φ : (V ⊕ Fin m → ℝ) → ℝ := fun y =>
    blockMissPotential D C (fun v => y (Sum.inl v)) +
    crossEdgeQuadratic D C (fun v => y (Sum.inl v))
  have hΦ_pc : IsPairConcaveOn blocks Φ := by
    have hmiss_pc : IsPairConcaveOn blocks
        (fun y => blockMissPotential D C (fun v => y (Sum.inl v))) := by
      have h1 : IsPairConcaveOn blocks (fun y => ∑ u : V, (1 : ℝ) *
          ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, y (Sum.inl v))) :=
        isPairConcaveOn_sum Finset.univ (fun _ => 1) (fun _ _ => zero_le_one) _
          fun u _ => (blockMissFactor_pair_affine D hpart u).1
      simpa [blockMissPotential] using h1
    have hcross_pc : IsPairConcaveOn blocks
        (fun y => crossEdgeQuadratic D C (fun v => y (Sum.inl v))) := by
      have h1 : IsPairConcaveOn blocks (fun y => ∑ e ∈ crossUndirEdges D C, (1 : ℝ) *
          ∏ w ∈ e.map ⟨Sum.inl, Sum.inl_injective⟩, y w) :=
        isPairConcaveOn_sum (crossUndirEdges D C) (fun _ => 1) (fun _ _ => zero_le_one) _
          fun e _ => by
            simpa using isPairConcaveOn_prod_affine blocks
              (e.map ⟨Sum.inl, Sum.inl_injective⟩) (fun _ => 0) (fun _ => 1)
              (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
      convert h1 using 1
      funext y
      dsimp only [crossEdgeQuadratic]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [one_mul, Finset.prod_map]; rfl
    exact isPairConcaveOn_add hmiss_pc hcross_pc
  obtain ⟨χ, hχ_bin, hχ_sum, hΦ_le⟩ :=
    pipage_partition_deterministic blocks hdisj hcover (fun _ => 1) xPad hxPad_box hxPad_sum
      Φ hΦ_pc
  have hsum1 : ∀ i : Fin m, ∑ w ∈ padBlock C i, χ w = 1 := fun i => by
    simpa using hχ_sum (padBlock C i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨hcard_le1, hmiss_eval, hcross_eval⟩ := padBlock_binary_eval D hpart χ hχ_bin hsum1
  let S : Finset V := Finset.univ.filter fun v : V => χ (Sum.inl v) = 1
  have hmiss_sum : blockMissPotential D C (fun v => χ (Sum.inl v)) =
      ((Finset.univ \ D.closedIn (D.closedIn S)).card : ℝ) := by
    dsimp only [blockMissPotential]
    rw [Finset.sum_congr rfl fun u _ => hmiss_eval u]
    have hrew : (∑ u : V, if u ∈ D.closedIn (D.closedIn S) then (0 : ℝ) else 1) =
        ∑ u : V, if u ∉ D.closedIn (D.closedIn S) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
    rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext u; simp
  have hΦ_chi :
      Φ χ = ((Finset.univ \ D.closedIn (D.closedIn S)).card + (undirEdges D S).card : ℝ) := by
    dsimp only [Φ]
    rw [hmiss_sum, hcross_eval]
  have hΦ_xPad : Φ xPad = blockMissPotential D C x + crossEdgeQuadratic D C x := rfl
  rw [hΦ_chi, hΦ_xPad] at hΦ_le
  have hfloor : (Finset.univ \ D.closedIn (D.closedIn S)).card + (undirEdges D S).card ≤
      Nat.floor (blockMissPotential D C x + crossEdgeQuadratic D C x) := by
    have hcast : (((Finset.univ \ D.closedIn (D.closedIn S)).card +
        (undirEdges D S).card : ℕ) : ℝ) ≤
        blockMissPotential D C x + crossEdgeQuadratic D C x := by
      push_cast; exact hΦ_le
    exact Nat.le_floor hcast
  refine ⟨S, hcard_le1, hΦ_le, hfloor, fun hlt1 => ?_⟩
  have hsum0 : (Finset.univ \ D.closedIn (D.closedIn S)).card + (undirEdges D S).card = 0 := by
    have hfl0 : Nat.floor (blockMissPotential D C x + crossEdgeQuadratic D C x) = 0 :=
      Nat.floor_eq_zero.2 hlt1
    omega
  have hmiss0 : Finset.univ \ D.closedIn (D.closedIn S) = ∅ :=
    Finset.card_eq_zero.1 (by omega)
  have hedge0 : undirEdges D S = ∅ := Finset.card_eq_zero.1 (by omega)
  have hS_ind : D.IsIndep S := by
    intro a ha b hb hab
    have hne : a ≠ b := fun h => D.loopless a (h ▸ hab)
    have hmem : ({a, b} : Finset V) ∈ undirEdges D S := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hne⟩,
        a, Finset.mem_insert_self _ _, b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        hne, Or.inl hab⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [hedge0] at hmem; exact Finset.notMem_empty _ hmem
  have hS_cov : D.closedIn (D.closedIn S) = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    by_contra hnot
    have hmem : v ∈ Finset.univ \ D.closedIn (D.closedIn S) :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hnot⟩
    rw [hmiss0] at hmem; exact Finset.notMem_empty _ hmem
  have hS_card : S.card ≤ m := by
    have hsub : S ⊆ Finset.univ.biUnion (fun i : Fin m => S ∩ C i) := by
      intro v hvS
      have hv_u : v ∈ Finset.univ.biUnion C := by rw [hpart.2.2]; exact Finset.mem_univ v
      rcases Finset.mem_biUnion.1 hv_u with ⟨i, _, hvi⟩
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_inter.2 ⟨hvS, hvi⟩⟩
    calc S.card ≤ (Finset.univ.biUnion (fun i : Fin m => S ∩ C i)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ i : Fin m, (S ∩ C i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hcard_le1 i
      _ = m := by simp
  exact ⟨⟨hS_ind, hS_cov⟩, hS_card⟩

/-- **Theorem 3.2b (`scarf_clique_block_pipage_randomized_floor`):**
Randomized Pair-Swap Pipage on padded clique blocks produces a finite-support distribution `μ`
over subsets `S ⊆ V` with:
1. Zero intra-block conflicts (`|S ∩ C_i| ≤ 1`),
2. Exact total probability `1` and exact marginals `ℙ_μ[v ∈ S] = x v`,
3. Negative cylinder dependence `ℙ_μ[S ∩ A = ∅] ≤ ∏_{v ∈ A} (1 - x v)`, and
4. Exact block-product 2-absorption probability and universal AM-GM / `1 - 1 / e` floor:
   `1 - (Real.exp 1)⁻¹ ≤ 1 - (1 - 1 / r_u)^{r_u} ≤ ℙ_μ[u ∈ N^{-2}[S]]` for every `u : V`! -/
theorem scarf_clique_block_pipage_randomized_floor (D : Digraph V) (x : V → ℝ)
    (hScarf : IsScarfFractionalQK D x) {m : ℕ} (C : Fin m → Finset V)
    (hpart : IsCliquePartition D C) :
    ∃ μ : List (Finset V × ℝ),
      (∀ p ∈ μ, 0 ≤ p.2 ∧ ∀ i : Fin m, (p.1 ∩ C i).card ≤ 1) ∧
      (μ.map Prod.snd).sum = 1 ∧
      (∀ v : V, (μ.map fun p => if v ∈ p.1 then p.2 else 0).sum = x v) ∧
      (∀ A : Finset V,
        (μ.map fun p => if Disjoint p.1 A then p.2 else 0).sum ≤ ∏ v ∈ A, (1 - x v)) ∧
      (∀ u : V,
        let r_u := (Finset.univ.filter fun i : Fin m => (D.closedTwoOut u ∩ C i).Nonempty).card
        1 ≤ r_u ∧
        (μ.map fun p => if u ∈ D.closedIn (D.closedIn p.1) then p.2 else 0).sum =
          1 - ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) ∧
        1 - (1 - 1 / (r_u : ℝ)) ^ r_u ≤
          (μ.map fun p => if u ∈ D.closedIn (D.closedIn p.1) then p.2 else 0).sum ∧
        1 - (Real.exp 1)⁻¹ ≤ 1 - (1 - 1 / (r_u : ℝ)) ^ r_u) := by
  classical
  let blocks : Finset (Finset (V ⊕ Fin m)) := Finset.univ.image (padBlock C)
  obtain ⟨hdisj, hcover⟩ := padBlocks_partition hpart
  let xPad : V ⊕ Fin m → ℝ := Sum.elim x (fun i => 1 - ∑ v ∈ C i, x v)
  have hxPad_box : ∀ w : V ⊕ Fin m, 0 ≤ xPad w ∧ xPad w ≤ 1 := by
    intro w
    cases w with
    | inl v =>
      have hsing : D.IsUndirClique ({v} : Finset V) := fun a ha b hb hab =>
        (hab ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm)).elim
      have hle1 : x v ≤ 1 := by simpa using hScarf.2.1 {v} hsing
      exact ⟨hScarf.1 v, hle1⟩
    | inr i =>
      have h1 : 0 ≤ ∑ v ∈ C i, x v := Finset.sum_nonneg fun v _ => hScarf.1 v
      have h2 : ∑ v ∈ C i, x v ≤ 1 := hScarf.2.1 (C i) (hpart.1 i)
      dsimp only [xPad, Sum.elim_inr]
      exact ⟨by linarith, by linarith⟩
  have hxPad_sum : ∀ B ∈ blocks, ∑ w ∈ B, xPad w = ((1 : ℕ) : ℝ) := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨i, _, rfl⟩
    have hdisj' : Disjoint ((C i).map ⟨Sum.inl, Sum.inl_injective⟩) {Sum.inr i} := by
      refine Finset.disjoint_singleton_right.2 fun h => ?_
      rcases Finset.mem_map.1 h with ⟨_, _, heq⟩; exact Sum.inl_ne_inr heq
    rw [padBlock, Finset.sum_union hdisj', Finset.sum_map, Finset.sum_singleton]
    simp [xPad]
  obtain ⟨μ₀, hμ₀_supp, hμ₀_tot, hμ₀_marg, hμ₀_conc, hμ₀_ncd⟩ :=
    pipage_randomized_negative_dependence blocks hdisj hcover (fun _ => 1) xPad hxPad_box hxPad_sum
  let toSet : (V ⊕ Fin m → ℝ) → Finset V := fun χ =>
    Finset.univ.filter fun v : V => χ (Sum.inl v) = 1
  let μ : List (Finset V × ℝ) := μ₀.map fun p => (toSet p.1, p.2)
  have hmap_eq : ∀ (f g : ((V ⊕ Fin m → ℝ) × ℝ) → ℝ), (∀ a ∈ μ₀, f a = g a) →
      (μ₀.map f).sum = (μ₀.map g).sum := fun f g hfg =>
    congrArg List.sum (List.map_congr_left hfg)
  have hlist_add : ∀ (l : List ((V ⊕ Fin m → ℝ) × ℝ)) (f g : ((V ⊕ Fin m → ℝ) × ℝ) → ℝ),
      (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons hd tl ih => simp [ih]; ring
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.1 hq with ⟨p, hp, rfl⟩
    obtain ⟨hp_nn, hp_bin, hp_sum⟩ := hμ₀_supp p hp
    have hsum1 : ∀ i : Fin m, ∑ w ∈ padBlock C i, p.1 w = 1 := fun i => by
      simpa using hp_sum (padBlock C i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨hp_nn, (padBlock_binary_eval D hpart p.1 hp_bin hsum1).1⟩
  · simp only [μ, List.map_map, Function.comp_def]; exact hμ₀_tot
  · intro v
    simp only [μ, List.map_map, Function.comp_def]
    rw [hmap_eq (fun p => if v ∈ toSet p.1 then p.2 else 0) (fun p => p.2 * p.1 (Sum.inl v))
      (fun p hp => by
        rcases (hμ₀_supp p hp).2.1 (Sum.inl v) with h0 | h1
        · have hnot : v ∉ toSet p.1 := by simp [toSet, h0]
          simp [h0, hnot]
        · have hmem : v ∈ toSet p.1 := Finset.mem_filter.2 ⟨Finset.mem_univ v, h1⟩
          simp [h1, hmem])]
    exact hμ₀_marg (Sum.inl v)
  · intro A
    simp only [μ, List.map_map, Function.comp_def]
    let Alift : Finset (V ⊕ Fin m) := A.map ⟨Sum.inl, Sum.inl_injective⟩
    rw [hmap_eq (fun p => if Disjoint (toSet p.1) A then p.2 else 0)
      (fun p => p.2 * ∏ w ∈ Alift, (1 - p.1 w)) (fun p hp => by
      have hprod : ∏ w ∈ Alift, (1 - p.1 w) = if Disjoint (toSet p.1) A then 1 else 0 := by
        rw [Finset.prod_map]
        by_cases hd : Disjoint (toSet p.1) A
        · rw [ite_eq_left_iff.2 fun h => (h hd).elim]
          refine Finset.prod_eq_one fun v hvA => ?_
          have hvnot : v ∉ toSet p.1 := Finset.disjoint_right.1 hd hvA
          rcases (hμ₀_supp p hp).2.1 (Sum.inl v) with h0 | h1
          · simp [h0]
          · exact (hvnot (Finset.mem_filter.2 ⟨Finset.mem_univ v, h1⟩)).elim
        · rw [ite_eq_right_iff.2 fun h => (hd h).elim]
          rw [Finset.not_disjoint_iff] at hd
          rcases hd with ⟨v, hvS, hvA⟩
          have hv1 : p.1 (Sum.inl v) = 1 := (Finset.mem_filter.1 hvS).2
          exact Finset.prod_eq_zero hvA (by simp [hv1])
      rw [hprod]; split_ifs <;> ring)]
    have hncd := (hμ₀_ncd Alift).2
    simpa [Alift, xPad] using hncd
  · intro u
    let Ru : Finset (Fin m) := Finset.univ.filter fun i : Fin m =>
      (D.closedTwoOut u ∩ C i).Nonempty
    have hRu_ne : Ru.Nonempty := by
      have hu_u : u ∈ Finset.univ.biUnion C := by rw [hpart.2.2]; exact Finset.mem_univ u
      rcases Finset.mem_biUnion.1 hu_u with ⟨i, _, hui⟩
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
        ⟨u, Finset.mem_inter.2 ⟨D.mem_closedTwoOut.2 (Or.inl rfl), hui⟩⟩⟩⟩
    have hr_ge1 : 1 ≤ Ru.card := Finset.card_pos.2 hRu_ne
    let Φu : (V ⊕ Fin m → ℝ) → ℝ := fun y =>
      ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, y (Sum.inl v))
    have hΦu_eq : (μ₀.map fun p => p.2 * Φu p.1).sum = Φu xPad := by
      have hle := hμ₀_conc Φu (blockMissFactor_pair_affine D hpart u).1
      have hge_neg := hμ₀_conc (fun y => -Φu y) (blockMissFactor_pair_affine D hpart u).2
      have hneg_sum :
          (μ₀.map fun p => p.2 * -Φu p.1).sum = -(μ₀.map fun p => p.2 * Φu p.1).sum := by
        have hrew : (fun p : (V ⊕ Fin m → ℝ) × ℝ => p.2 * -Φu p.1) =
            (fun p => (-1 : ℝ) * (p.2 * Φu p.1)) := by funext p; ring
        rw [hrew, list_sum_map_mul_left]; ring
      linarith
    have hhit_eq : (μ.map fun p => if u ∈ D.closedIn (D.closedIn p.1) then p.2 else 0).sum =
        1 - ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) := by
      simp only [μ, List.map_map, Function.comp_def]
      have hrew : ∀ p ∈ μ₀,
          (if u ∈ D.closedIn (D.closedIn (toSet p.1)) then p.2 else 0) =
            p.2 + (-1 : ℝ) * (p.2 * Φu p.1) := fun p hp => by
        obtain ⟨_, hp_bin, hp_sum⟩ := hμ₀_supp p hp
        have hsum1 : ∀ i : Fin m, ∑ w ∈ padBlock C i, p.1 w = 1 := fun i => by
          simpa using hp_sum (padBlock C i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have heval := (padBlock_binary_eval D hpart p.1 hp_bin hsum1).2.1 u
        change (if u ∈ D.closedIn (D.closedIn (toSet p.1)) then p.2 else 0) = _
        have heval' : Φu p.1 = if u ∈ D.closedIn (D.closedIn (toSet p.1)) then 0 else 1 := heval
        rw [heval']
        split_ifs <;> ring
      rw [hmap_eq (fun p => if u ∈ D.closedIn (D.closedIn (toSet p.1)) then p.2 else 0)
        (fun p => p.2 + (-1 : ℝ) * (p.2 * Φu p.1)) hrew,
        hlist_add μ₀ Prod.snd (fun p => (-1 : ℝ) * (p.2 * Φu p.1)),
        list_sum_map_mul_left, hμ₀_tot, hΦu_eq]
      dsimp only [Φu, xPad, Sum.elim_inl]
      ring
    have hprod_Ru : ∏ i : Fin m, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) =
        ∏ i ∈ Ru, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ Ru) fun i _ hi => ?_
      have hemp : D.closedTwoOut u ∩ C i = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 fun hne =>
          hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
      simp [hemp]
    have hs_sum : ∑ i ∈ Ru, (∑ v ∈ D.closedTwoOut u ∩ C i, x v) =
        ∑ v ∈ D.closedTwoOut u, x v := by
      have hdisj_u : Set.PairwiseDisjoint (↑Ru : Set (Fin m)) (fun i => D.closedTwoOut u ∩ C i) :=
        fun i _ j _ hij => (hpart.2.1 i j hij).mono Finset.inter_subset_right
          Finset.inter_subset_right
      have hpart_u : Ru.biUnion (fun i => D.closedTwoOut u ∩ C i) = D.closedTwoOut u := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_inter, Ru, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, _, hv2, _⟩; exact hv2
        · intro hv2
          have hv_u : v ∈ Finset.univ.biUnion C := by rw [hpart.2.2]; exact Finset.mem_univ v
          rcases Finset.mem_biUnion.1 hv_u with ⟨i, _, hvi⟩
          exact ⟨i, ⟨v, Finset.mem_inter.2 ⟨hv2, hvi⟩⟩, hv2, hvi⟩
      rw [← Finset.sum_biUnion hdisj_u, hpart_u]
    have hsum_comp_le : ∑ i ∈ Ru, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) ≤ (Ru.card : ℝ) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hs_sum]
      linarith [scarfFractionalQK_twoOut_ge_one hScarf u]
    have hprod_le : ∏ i ∈ Ru, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) ≤
        (1 - 1 / (Ru.card : ℝ)) ^ Ru.card := by
      have hnn : ∀ i ∈ Ru, 0 ≤ 1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v := fun i _ => by
        have h1 : ∑ v ∈ D.closedTwoOut u ∩ C i, x v ≤ ∑ v ∈ C i, x v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ => hScarf.1 v
        linarith [hScarf.2.1 (C i) (hpart.1 i)]
      have hamgm := prod_le_avg_pow Ru hRu_ne
        (fun i => 1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v) hnn
      have hcard_pos : (0 : ℝ) < (Ru.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hRu_ne)
      have hdiv_le : (∑ i ∈ Ru, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v)) / (Ru.card : ℝ) ≤
          1 - 1 / (Ru.card : ℝ) := by
        have h1 : ((Ru.card : ℝ) - 1) / (Ru.card : ℝ) = 1 - 1 / (Ru.card : ℝ) := by
          field_simp [ne_of_gt hcard_pos]
        rw [← h1]
        exact div_le_div_of_nonneg_right hsum_comp_le (le_of_lt hcard_pos)
      have havg_nn : 0 ≤ (∑ i ∈ Ru, (1 - ∑ v ∈ D.closedTwoOut u ∩ C i, x v)) / (Ru.card : ℝ) :=
        div_nonneg (Finset.sum_nonneg hnn) (le_of_lt hcard_pos)
      exact hamgm.trans (pow_le_pow_left₀ havg_nn hdiv_le Ru.card)
    refine ⟨hr_ge1, hhit_eq, ?_, ?_⟩
    · rw [hhit_eq, hprod_Ru]; linarith
    · linarith [one_sub_inv_pow_le_inv_exp hr_ge1]

/-- **Theorem 3.2c (`single_block_phiQK_pipage`):**
At any cardinality budget `k : ℕ` and fractional `y ∈ [0, 1]^V` with `∑ v, y v = k`,
single-block deterministic Pipage on the exact 2-QK defect potential
`Φ_QK(y) = ∑_u ∏_{v ∈ N^{+2}[u]} (1 - y v) + ∑_{e ∈ E(G)} ∏_{v ∈ e} y v` outputs `S ⊆ V`
with `|S| = k` and `|V \ N^{-2}[S]| + |E(G[S])| ≤ Φ_QK(y)`. -/
theorem single_block_phiQK_pipage (D : Digraph V) (k : ℕ) (y : V → ℝ)
    (hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1) (hy_sum : ∑ v : V, y v = (k : ℝ)) :
    ∃ S : Finset V, S.card = k ∧
      ((Finset.univ \ D.closedIn (D.closedIn S)).card + (undirEdges D S).card : ℝ) ≤
        (∑ u : V, ∏ v ∈ D.closedTwoOut u, (1 - y v)) +
        ∑ e ∈ undirEdges D Finset.univ, ∏ v ∈ e, y v := by
  classical
  let blocks : Finset (Finset V) := {Finset.univ}
  have hdisj : (blocks : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    simp only [blocks, Finset.coe_singleton, Set.mem_singleton_iff] at hA hB
    exact (hne (hA.trans hB.symm)).elim
  have hcover : blocks.biUnion id = Finset.univ := by simp [blocks]
  let Φ : (V → ℝ) → ℝ := fun z =>
    (∑ u : V, ∏ v ∈ D.closedTwoOut u, (1 - z v)) +
    ∑ e ∈ undirEdges D Finset.univ, ∏ v ∈ e, z v
  have hΦ_pc : IsPairConcaveOn blocks Φ := by
    have h1 : IsPairConcaveOn blocks (fun z => ∑ u : V, (1 : ℝ) *
        ∏ v ∈ D.closedTwoOut u, (1 - z v)) :=
      isPairConcaveOn_sum Finset.univ (fun _ => 1) (fun _ _ => zero_le_one) _ fun u _ => by
        simpa [sub_eq_add_neg] using isPairConcaveOn_prod_affine blocks (D.closedTwoOut u)
          (fun _ => 1) (fun _ => -1) (fun _ _ => zero_le_one) (fun _ _ => by norm_num)
          (fun _ _ _ _ => by norm_num)
    have h2 : IsPairConcaveOn blocks (fun z => ∑ e ∈ undirEdges D Finset.univ, (1 : ℝ) *
        ∏ v ∈ e, z v) :=
      isPairConcaveOn_sum (undirEdges D Finset.univ) (fun _ => 1) (fun _ _ => zero_le_one) _
        fun e _ => by
          simpa using isPairConcaveOn_prod_affine blocks e (fun _ => 0) (fun _ => 1)
            (fun _ _ => le_refl 0) (fun _ _ => by norm_num) (fun _ _ _ _ => by norm_num)
    have h1' : IsPairConcaveOn blocks (fun z => ∑ u : V, ∏ v ∈ D.closedTwoOut u, (1 - z v)) := by
      simpa using h1
    have h2' : IsPairConcaveOn blocks (fun z => ∑ e ∈ undirEdges D Finset.univ, ∏ v ∈ e, z v) := by
      simpa using h2
    exact isPairConcaveOn_add h1' h2'
  obtain ⟨χ, hχ_bin, hχ_sum, hΦ_le⟩ :=
    pipage_partition_deterministic blocks hdisj hcover (fun _ => k) y hy_box
      (fun B hB => by rw [Finset.mem_singleton.1 hB]; exact hy_sum) Φ hΦ_pc
  let S : Finset V := Finset.univ.filter fun v : V => χ v = 1
  have hχ_ite : ∀ v : V, χ v = if v ∈ S then 1 else 0 := fun v => by
    rcases hχ_bin v with h0 | h1
    · have hnot : v ∉ S := by simp [S, h0]
      simp [h0, hnot]
    · have hmem : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, h1⟩
      simp [h1, hmem]
  have hScard : S.card = k := by
    have hsum := hχ_sum Finset.univ (Finset.mem_singleton_self _)
    have h1 : ∑ v : V, χ v = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl fun v _ => hχ_ite v, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1] at hsum; exact_mod_cast hsum
  have hmiss : ∑ u : V, ∏ v ∈ D.closedTwoOut u, (1 - χ v) =
      ((Finset.univ \ D.closedIn (D.closedIn S)).card : ℝ) := by
    have hterm : ∀ u : V, ∏ v ∈ D.closedTwoOut u, (1 - χ v) =
        if u ∉ D.closedIn (D.closedIn S) then 1 else 0 := fun u => by
      by_cases hu : u ∈ D.closedIn (D.closedIn S)
      · rw [ite_eq_right_iff.2 fun h => (h hu).elim]
        obtain ⟨v, hvS, hv2⟩ := D.mem_closedIn_closedIn_iff.1 hu
        exact Finset.prod_eq_zero hv2 (by rw [hχ_ite v]; simp [hvS])
      · rw [ite_eq_left_iff.2 fun h => (h hu).elim]
        refine Finset.prod_eq_one fun v hv2 => ?_
        have hvnot : v ∉ S := fun hvS => hu (D.mem_closedIn_closedIn_iff.2 ⟨v, hvS, hv2⟩)
        rw [hχ_ite v]; simp [hvnot]
    rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    congr 2; ext u; simp
  have hedge : ∑ e ∈ undirEdges D Finset.univ, ∏ v ∈ e, χ v = ((undirEdges D S).card : ℝ) := by
    have hterm : ∀ e : Finset V, ∏ v ∈ e, χ v = if e ⊆ S then 1 else 0 := fun e => by
      by_cases heS : e ⊆ S
      · rw [ite_eq_left_iff.2 fun h => (h heS).elim]
        exact Finset.prod_eq_one fun v hv => by rw [hχ_ite v]; simp [heS hv]
      · rw [ite_eq_right_iff.2 fun h => (heS h).elim]
        rw [Finset.not_subset] at heS
        rcases heS with ⟨v, hve, hvnot⟩
        exact Finset.prod_eq_zero hve (by rw [hχ_ite v]; simp [hvnot])
    have hset : (undirEdges D Finset.univ).filter (fun e => e ⊆ S) = undirEdges D S := by
      ext e; simp only [undirEdges, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨⟨_, hc⟩, ha⟩, hs⟩ => ⟨⟨hs, hc⟩, ha⟩,
        fun ⟨⟨hs, hc⟩, ha⟩ => ⟨⟨⟨Finset.subset_univ e, hc⟩, ha⟩, hs⟩⟩
    rw [Finset.sum_congr rfl fun e _ => hterm e, ← Finset.sum_filter, hset, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  refine ⟨S, hScard, ?_⟩
  dsimp only [Φ] at hΦ_le
  rw [hmiss, hedge] at hΦ_le
  exact hΦ_le

end ScarfCliqueBlockPipage

section SharpObstructions

/-- Directed 5-cycle `C₅` on `Fin 5` (`i → (i + 1) % 5`). -/
def dirC5 : Digraph (Fin 5) where
  adj u v := (u.1 + 1) % 5 = v.1
  loopless v h := by have := v.2; omega

/-- **Sharp Obstruction O2 (`obstruction_O2_dirC5_integrality_gap`):**
On the directed 5-cycle `dirC5` (sink-free, `K₃`-free):
1. `x ≡ 1 / 2` is a Scarf fractional 2-QK of weight `∑ x = 5 / 2`;
2. Every independent set has card `≤ 2`, so `x ∉ STAB(C₅)` (exact integrality gap `5 / 4`);
3. Yet single-block Pipage `Φ_QK(2 / 5) = 47 / 25 < 2` and `2 * dirC5.q2 ≤ 5`. -/
theorem obstruction_O2_dirC5_integrality_gap :
    dirC5.IsSinkFree ∧ dirC5.IsK3Free ∧
    IsScarfFractionalQK dirC5 (fun _ => (1 / 2 : ℝ)) ∧
    (∑ _v : Fin 5, (1 / 2 : ℝ)) = 5 / 2 ∧
    (∀ I : Finset (Fin 5), dirC5.IsIndep I → I.card ≤ 2) ∧
    (¬ ∃ (ι : Type) (_ : Fintype ι) (lam : ι → ℝ) (I : ι → Finset (Fin 5)),
      (∀ j, 0 < lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, dirC5.IsIndep (I j)) ∧
      (∀ v, (1 / 2 : ℝ) = ∑ j, if v ∈ I j then lam j else 0)) ∧
    (∑ u : Fin 5, ∏ _v ∈ dirC5.closedTwoOut u, (1 - (2 / 5 : ℝ))) +
      (∑ e ∈ undirEdges dirC5 Finset.univ, ∏ _v ∈ e, (2 / 5 : ℝ)) = 47 / 25 ∧
    2 * dirC5.q2 ≤ 5 := by
  classical
  have hsf : dirC5.IsSinkFree := fun v =>
    ⟨⟨(v.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩, rfl⟩
  have hk3 : dirC5.IsK3Free := by
    intro a b c hab hbc hac h1 h2 h3
    dsimp only [Digraph.undirAdj, dirC5] at h1 h2 h3
    have ha := a.2; have hb := b.2; have hc := c.2
    have h1' : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    have h2' : b.1 ≠ c.1 := fun h => hbc (Fin.ext h)
    have h3' : a.1 ≠ c.1 := fun h => hac (Fin.ext h)
    omega
  have hclq_le2 : ∀ C : Finset (Fin 5), dirC5.IsUndirClique C → C.card ≤ 2 := by
    intro C hC
    by_contra hgt
    have hpos0 : 0 < C.card := by omega
    obtain ⟨a, haC⟩ := Finset.card_pos.1 hpos0
    have hpos1 : 0 < (C.erase a).card := by rw [Finset.card_erase_of_mem haC]; omega
    obtain ⟨b, hb1⟩ := Finset.card_pos.1 hpos1
    have hba : b ≠ a := (Finset.mem_erase.1 hb1).1
    have hbC : b ∈ C := (Finset.mem_erase.1 hb1).2
    have hpos2 : 0 < ((C.erase a).erase b).card := by
      rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem haC]; omega
    obtain ⟨c, hc2⟩ := Finset.card_pos.1 hpos2
    have hcb : c ≠ b := (Finset.mem_erase.1 hc2).1
    have hc1 : c ∈ C.erase a := (Finset.mem_erase.1 hc2).2
    have hca : c ≠ a := (Finset.mem_erase.1 hc1).1
    have hcC : c ∈ C := (Finset.mem_erase.1 hc1).2
    exact hk3 a b c hba.symm hcb.symm hca.symm
      (hC a haC b hbC hba.symm) (hC b hbC c hcC hcb.symm) (hC a haC c hcC hca.symm)
  have hScarf : IsScarfFractionalQK dirC5 (fun _ => (1 / 2 : ℝ)) := by
    refine ⟨fun _ => by norm_num, fun C hC => ?_, fun u => ?_⟩
    · simp only [Finset.sum_const, nsmul_eq_mul]
      have hle : (C.card : ℝ) ≤ 2 := by exact_mod_cast hclq_le2 C hC
      linarith
    · let v : Fin 5 := ⟨(u.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      have huv : u ≠ v := fun h => by
        have hv := congrArg Fin.val h; dsimp [v] at hv; have := u.2; omega
      refine ⟨{u, v}, ?_, Finset.mem_insert_self _ _, ?_, fun w hw _ => ?_⟩
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hab rfl).elim
      · rw [Finset.sum_pair huv]; norm_num
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact dirC5.mem_closedTwoOut.2 (Or.inl rfl)
        · exact dirC5.mem_closedTwoOut.2 (Or.inr (Or.inl rfl))
  have hind_le2 : ∀ I : Finset (Fin 5), dirC5.IsIndep I → I.card ≤ 2 := by
    intro I hI
    let b : Fin 5 → ℕ := fun i => if i ∈ I then 1 else 0
    have hcard : I.card = b 0 + b 1 + b 2 + b 3 + b 4 := by
      have h1 : I.card = ∑ i : Fin 5, b i := by
        dsimp only [b]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp
      rw [h1, Fin.sum_univ_five]
    have hedge : ∀ i j : Fin 5, (i.1 + 1) % 5 = j.1 → b i + b j ≤ 1 := fun i j hij => by
      dsimp only [b]
      split_ifs with hi hj
      · exact (hI i hi j hj hij).elim
      · omega
      · omega
      · omega
    have h01 := hedge 0 1 rfl
    have h12 := hedge 1 2 rfl
    have h23 := hedge 2 3 rfl
    have h34 := hedge 3 4 rfl
    have h40 := hedge 4 0 rfl
    omega
  have hnot_stab : ¬ ∃ (ι : Type) (_ : Fintype ι) (lam : ι → ℝ) (I : ι → Finset (Fin 5)),
      (∀ j, 0 < lam j) ∧ (∑ j, lam j = 1) ∧ (∀ j, dirC5.IsIndep (I j)) ∧
      (∀ v, (1 / 2 : ℝ) = ∑ j, if v ∈ I j then lam j else 0) := by
    rintro ⟨ι, _, lam, I, hpos, hsum1, hIind, hconv⟩
    have h1 : (5 / 2 : ℝ) = ∑ j : ι, lam j * ((I j).card : ℝ) := by
      have ha : (5 / 2 : ℝ) = ∑ _v : Fin 5, (1 / 2 : ℝ) := by simp; norm_num
      rw [ha, Finset.sum_congr rfl fun v _ => hconv v, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ j : ι, lam j * ((I j).card : ℝ) ≤ 2 := by
      calc ∑ j : ι, lam j * ((I j).card : ℝ)
          ≤ ∑ j : ι, lam j * 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
              (by exact_mod_cast hind_le2 (I j) (hIind j)) (le_of_lt (hpos j))
        _ = (∑ j : ι, lam j) * 2 := (Finset.sum_mul _ _ _).symm
        _ = 2 := by rw [hsum1, one_mul]
    linarith
  have hphi47 : (∑ u : Fin 5, ∏ _v ∈ dirC5.closedTwoOut u, (1 - (2 / 5 : ℝ))) +
      (∑ e ∈ undirEdges dirC5 Finset.univ, ∏ _v ∈ e, (2 / 5 : ℝ)) = 47 / 25 := by
    have hcard_n2 : ∀ u : Fin 5, (dirC5.closedTwoOut u).card = 3 := fun u => by
      let v1 : Fin 5 := ⟨(u.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
      let v2 : Fin 5 := ⟨(u.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
      have heq : dirC5.closedTwoOut u = {u, v1, v2} := by
        ext w; rw [dirC5.mem_closedTwoOut]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | h1 | ⟨z, hz1, hz2⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Fin.ext h1.symm))
          · right; right; apply Fin.ext
            dsimp only [dirC5] at hz1 hz2
            dsimp only [v2]; have := u.2; have := z.2; have := w.2; omega
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨v1, rfl, ?_⟩)
            dsimp only [dirC5, v1, v2]; have := u.2; omega
      rw [heq]
      have h12 : v1 ≠ v2 := fun h => by
        have := congrArg Fin.val h; dsimp [v1, v2] at this; have := u.2; omega
      have h01 : u ≠ v1 := fun h => by
        have := congrArg Fin.val h; dsimp [v1] at this; have := u.2; omega
      have h02 : u ≠ v2 := fun h => by
        have := congrArg Fin.val h; dsimp [v2] at this; have := u.2; omega
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    have hcard_e : (undirEdges dirC5 Finset.univ).card = 5 := by
      let edgeOf : Fin 5 → Finset (Fin 5) := fun u =>
        {u, ⟨(u.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩}
      have himg : undirEdges dirC5 Finset.univ = Finset.univ.image edgeOf := by
        ext e; simp only [undirEdges, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_image, Finset.mem_univ]
        constructor
        · rintro ⟨hcard, a, ha, b, hb, hab, hdir⟩
          have heq : e = {a, b} := (Finset.eq_of_subset_of_card_le
            (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption)
            (by rw [Finset.card_pair hab, hcard])).symm
          rcases hdir with h1 | h2
          · refine ⟨a, ?_⟩
            rw [heq]; dsimp only [edgeOf]
            have hbe : (⟨(a.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = b := Fin.ext h1
            rw [hbe]
          · refine ⟨b, ?_⟩
            rw [heq]; dsimp only [edgeOf]
            have hae : (⟨(b.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = a := Fin.ext h2
            rw [hae, Finset.pair_comm]
        · rintro ⟨u, rfl⟩
          let v : Fin 5 := ⟨(u.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
          have huv : u ≠ v := fun h => by
            have := congrArg Fin.val h; dsimp [v] at this; have := u.2; omega
          exact ⟨Finset.card_pair huv, u, Finset.mem_insert_self _ _,
            v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), huv, Or.inl rfl⟩
      rw [himg, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have ha : a ∈ edgeOf b := hab ▸ Finset.mem_insert_self a _
        have hb : b ∈ edgeOf a := hab.symm ▸ Finset.mem_insert_self b _
        simp only [edgeOf, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with h1 | h1
        · exact h1
        · rcases hb with h2 | h2
          · exact h2.symm
          · exfalso
            have h1v := congrArg Fin.val h1; have h2v := congrArg Fin.val h2
            dsimp at h1v h2v; have := a.2; have := b.2; omega
    have hcard_each_e : ∀ e ∈ undirEdges dirC5 Finset.univ, e.card = 2 := fun e he => by
      simp only [undirEdges, Finset.mem_filter, Finset.mem_powersetCard] at he
      exact he.1.2
    have hs1 : ∑ u : Fin 5, ∏ _v ∈ dirC5.closedTwoOut u, (1 - (2 / 5 : ℝ)) = 27 / 25 := by
      have h1 : ∀ u : Fin 5,
          ∏ _v ∈ dirC5.closedTwoOut u, (1 - (2 / 5 : ℝ)) = 27 / 125 := fun u => by
        rw [Finset.prod_const, hcard_n2 u]; norm_num
      rw [Finset.sum_congr rfl fun u _ => h1 u]; simp; norm_num
    have hs2 : ∑ e ∈ undirEdges dirC5 Finset.univ, ∏ _v ∈ e, (2 / 5 : ℝ) = 4 / 5 := by
      have h2 : ∀ e ∈ undirEdges dirC5 Finset.univ, ∏ _v ∈ e, (2 / 5 : ℝ) = 4 / 25 := fun e he => by
        rw [Finset.prod_const, hcard_each_e e he]; norm_num
      rw [Finset.sum_congr rfl h2, Finset.sum_const, hcard_e]; norm_num
    rw [hs1, hs2]; norm_num
  have hq2 : 2 * dirC5.q2 ≤ 5 := by
    let Q : Finset (Fin 5) := {0, 2}
    have hQ : dirC5.IsQuasiKernel Q := by
      refine ⟨?_, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
      · intro a ha b hb hab
        simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha hb
        dsimp only [dirC5] at hab
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab
      · rw [dirC5.mem_closedIn_closedIn_iff]
        fin_cases u
        · exact ⟨0, by simp [Q], dirC5.mem_closedTwoOut.2 (Or.inl rfl)⟩
        · exact ⟨2, by simp [Q], dirC5.mem_closedTwoOut.2 (Or.inr (Or.inl rfl))⟩
        · exact ⟨2, by simp [Q], dirC5.mem_closedTwoOut.2 (Or.inl rfl)⟩
        · exact ⟨0, by simp [Q], dirC5.mem_closedTwoOut.2 (Or.inr (Or.inr ⟨4, rfl, rfl⟩))⟩
        · exact ⟨0, by simp [Q], dirC5.mem_closedTwoOut.2 (Or.inr (Or.inl rfl))⟩
    have hle := dirC5.q2_le_of_isQuasiKernel hQ
    have hcardQ : Q.card = 2 := Finset.card_pair (by decide)
    omega
  exact ⟨hsf, hk3, hScarf, by simp; norm_num, hind_le2, hnot_stab, hphi47, hq2⟩

/-- 7-vertex chordal 3-triangle sunflower `S₇` (`0 → 1 → 2 → 0`, `0 → 3 → 4 → 0`, `0 → 5 → 6 → 0`).
-/
def sunflowerS7 : Digraph (Fin 7) where
  adj u v :=
    (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 3 ∨ v.1 = 5)) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 0) ∨
    (u.1 = 3 ∧ v.1 = 4) ∨ (u.1 = 4 ∧ v.1 = 0) ∨
    (u.1 = 5 ∧ v.1 = 6) ∨ (u.1 = 6 ∧ v.1 = 0)
  loopless v h := by rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Sharp Obstruction O4 (`obstruction_O4_chordal_sunflower_S7`):**
The 7-vertex 3-triangle sunflower `sunflowerS7` is chordal (explicit simplicial elimination order
`[1, 2, 3, 4, 5, 6, 0]`), yet for weight `f = (10, 1, 5, 1, 5, 1, 5)` (`∑ f = 28`), the naive
`f`-weighted Landau-Scarf 2-QK `Q = {1, 3, 5}` gives `halfWeight = 23 / 2 < 14` and
`f(N⁻[Q]) = 13 < 14`, while `Q* = {0}` is a 2-QK achieving `halfWeight = 20 ≥ 14`. -/
theorem obstruction_O4_chordal_sunflower_S7 :
    let G : SimpleGraph (Fin 7) :=
      { Adj := fun u v => sunflowerS7.undirAdj u v
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun v h => h.elim (sunflowerS7.loopless v) (sunflowerS7.loopless v)⟩ }
    let f : Fin 7 → ℝ := fun v =>
      match v.1 with | 0 => 10 | 1 => 1 | 2 => 5 | 3 => 1 | 4 => 5 | 5 => 1 | _ => 5
    (∃ elim : Fin 7 ≃ Fin 7, ∀ i j k : Fin 7, i < j → i < k →
      G.Adj (elim i) (elim j) → G.Adj (elim i) (elim k) → j ≠ k → G.Adj (elim j) (elim k)) ∧
    (∑ v : Fin 7, f v) = 28 ∧
    sunflowerS7.IsQuasiKernel ({1, 3, 5} : Finset (Fin 7)) ∧
    sunflowerS7.halfWeight f ({1, 3, 5} : Finset (Fin 7)) = 23 / 2 ∧
    (∑ v ∈ sunflowerS7.closedIn ({1, 3, 5} : Finset (Fin 7)), f v) = 13 ∧
    sunflowerS7.IsQuasiKernel ({0} : Finset (Fin 7)) ∧
    sunflowerS7.halfWeight f ({0} : Finset (Fin 7)) = 20 := by
  classical
  intro G f
  let elim : Fin 7 ≃ Fin 7 :=
    { toFun := fun i => ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩
      invFun := fun v => ⟨(v.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => Fin.ext (by dsimp; have := i.2; omega)
      right_inv := fun v => Fin.ext (by dsimp; have := v.2; omega) }
  have helim_val : ∀ x : Fin 7, (elim x).1 = if x.1 = 6 then 0 else x.1 + 1 := fun x => by
    dsimp [elim]; have := x.2; split_ifs <;> omega
  have hnbr : ∀ a b : Fin 7, G.Adj a b →
      b.1 = 0 ∨ (a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 1) ∨
      (a.1 = 3 ∧ b.1 = 4) ∨ (a.1 = 4 ∧ b.1 = 3) ∨
      (a.1 = 5 ∧ b.1 = 6) ∨ (a.1 = 6 ∧ b.1 = 5) ∨ a.1 = 0 := by
    intro a b hab
    rcases hab with h | h <;>
      rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      omega
  have hchordal : ∀ i j k : Fin 7, i < j → i < k →
      G.Adj (elim i) (elim j) → G.Adj (elim i) (elim k) → j ≠ k → G.Adj (elim j) (elim k) := by
    intro i j k hij hik h1 h2 hjk
    have hij' : i.1 < j.1 := hij
    have hik' : i.1 < k.1 := hik
    have hjk' : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    have hj_lt : j.1 < 7 := j.2
    have hk_lt : k.1 < 7 := k.2
    have hnj := hnbr (elim i) (elim j) h1
    have hnk := hnbr (elim i) (elim k) h2
    have hvi := helim_val i
    have hvj := helim_val j
    have hvk := helim_val k
    clear h1 h2 hnbr helim_val hij hik hjk
    have ha : (elim i).1 = i.1 + 1 := by clear hnj hnk hvj hvk; split_ifs at hvi <;> omega
    have hne : (elim j).1 ≠ (elim k).1 := by clear hnj hnk hvi; split_ifs at hvj hvk <;> omega
    have hi_cases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by
      clear hnj hnk hvi hvj hvk hne; omega
    rcases hi_cases with hi | hi | hi | hi | hi | hi
    · have hj1 : (elim j).1 = 0 ∨ (elim j).1 = 2 := by clear hnk hvi hvj hvk hne; omega
      have hk1 : (elim k).1 = 0 ∨ (elim k).1 = 2 := by clear hnj hvi hvj hvk hne; omega
      rcases hj1 with hj0 | hj2 <;> rcases hk1 with hk0 | hk2
      · exact absurd (hj0.trans hk0.symm) hne
      · dsimp only [G, Digraph.undirAdj, sunflowerS7]
        right; right; right; left; exact ⟨hk2, hj0⟩
      · dsimp only [G, Digraph.undirAdj, sunflowerS7]
        left; right; right; left; exact ⟨hj2, hk0⟩
      · exact absurd (hj2.trans hk2.symm) hne
    · have hj0 : (elim j).1 = 0 := by clear hnk hvi hvk hne; split_ifs at hvj <;> omega
      have hk0 : (elim k).1 = 0 := by clear hnj hvi hvj hne; split_ifs at hvk <;> omega
      exact absurd (hj0.trans hk0.symm) hne
    · have hj1 : (elim j).1 = 0 ∨ (elim j).1 = 4 := by clear hnk hvi hvj hvk hne; omega
      have hk1 : (elim k).1 = 0 ∨ (elim k).1 = 4 := by clear hnj hvi hvj hvk hne; omega
      rcases hj1 with hj0 | hj4 <;> rcases hk1 with hk0 | hk4
      · exact absurd (hj0.trans hk0.symm) hne
      · dsimp only [G, Digraph.undirAdj, sunflowerS7]
        right; right; right; right; right; left; exact ⟨hk4, hj0⟩
      · dsimp only [G, Digraph.undirAdj, sunflowerS7]
        left; right; right; right; right; left; exact ⟨hj4, hk0⟩
      · exact absurd (hj4.trans hk4.symm) hne
    · have hj0 : (elim j).1 = 0 := by clear hnk hvi hvk hne; split_ifs at hvj <;> omega
      have hk0 : (elim k).1 = 0 := by clear hnj hvi hvj hne; split_ifs at hvk <;> omega
      exact absurd (hj0.trans hk0.symm) hne
    · have hj1 : (elim j).1 = 0 ∨ (elim j).1 = 6 := by clear hnk hvi hvj hvk hne; omega
      have hk1 : (elim k).1 = 0 ∨ (elim k).1 = 6 := by clear hnj hvi hvj hvk hne; omega
      rcases hj1 with hj0 | hj6 <;> rcases hk1 with hk0 | hk6
      · exact absurd (hj0.trans hk0.symm) hne
      · dsimp only [G, Digraph.undirAdj, sunflowerS7]
        right; right; right; right; right; right; right; exact ⟨hk6, hj0⟩
      · dsimp only [G, Digraph.undirAdj, sunflowerS7]
        left; right; right; right; right; right; right; exact ⟨hj6, hk0⟩
      · exact absurd (hj6.trans hk6.symm) hne
    · have hj0 : (elim j).1 = 0 := by clear hnk hvi hvk hne; split_ifs at hvj <;> omega
      have hk0 : (elim k).1 = 0 := by clear hnj hvi hvj hne; split_ifs at hvk <;> omega
      exact absurd (hj0.trans hk0.symm) hne
  have hf_sum : ∑ v : Fin 7, f v = 28 := by
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero, f]
    norm_num
  let Q : Finset (Fin 7) := {1, 3, 5}
  have hQ_ind : sunflowerS7.IsIndep Q := by
    intro a ha b hb hab
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      (dsimp only [sunflowerS7] at hab; omega)
  have hQ_inN : sunflowerS7.inN Q = {0} := by
    ext u; rw [sunflowerS7.mem_inN, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hxQ, hux⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
      dsimp only [sunflowerS7] at hux
      rcases hxQ with rfl | rfl | rfl <;> (apply Fin.ext; omega)
    · rintro rfl
      exact ⟨1, by simp [Q], Or.inl ⟨rfl, Or.inl rfl⟩⟩
  have hQ_cl : sunflowerS7.closedIn Q = {0, 1, 3, 5} := by
    rw [Digraph.closedIn, hQ_inN]; ext u
    simp only [Q, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hQ_qk : sunflowerS7.IsQuasiKernel Q := by
    refine ⟨hQ_ind, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    rw [sunflowerS7.mem_closedIn, hQ_cl]
    fin_cases u
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    · exact Or.inl (by decide)
    · exact Or.inr ⟨0, by decide, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
  have hQ_hw : sunflowerS7.halfWeight f Q = 23 / 2 := by
    rw [sunflowerS7.halfWeight_eq_of_isIndep hQ_ind, hQ_inN, Finset.sum_singleton]
    have hsumQ : ∑ v ∈ Q, f v = 3 := by
      dsimp only [Q]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [f]
    rw [hsumQ]; norm_num [f]
  have hQ_cov : ∑ v ∈ sunflowerS7.closedIn Q, f v = 13 := by
    rw [hQ_cl, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [f]
  let Q0 : Finset (Fin 7) := {0}
  have hQ0_inN : sunflowerS7.inN Q0 = {2, 4, 6} := by
    ext u; rw [sunflowerS7.mem_inN]
    simp only [Q0, Finset.mem_insert, Finset.mem_singleton, exists_eq_left]
    dsimp only [sunflowerS7]
    constructor
    · intro h; rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> first | (exfalso; omega) | (left; exact Fin.ext h1) |
        (right; left; exact Fin.ext h1) | (right; right; exact Fin.ext h1)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
  have hQ0_qk : sunflowerS7.IsQuasiKernel Q0 := by
    refine ⟨sunflowerS7.isIndep_singleton 0, Finset.eq_univ_iff_forall.mpr fun u => ?_⟩
    rw [sunflowerS7.mem_closedIn, Digraph.closedIn, hQ0_inN]
    fin_cases u
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
    · exact Or.inr ⟨2, Finset.mem_union_right _ (by decide), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact Or.inl (Finset.mem_union_right _ (by decide))
    · exact Or.inr ⟨4, Finset.mem_union_right _ (by decide),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    · exact Or.inl (Finset.mem_union_right _ (by decide))
    · exact Or.inr ⟨6, Finset.mem_union_right _ (by decide),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
    · exact Or.inl (Finset.mem_union_right _ (by decide))
  have hQ0_hw : sunflowerS7.halfWeight f Q0 = 20 := by
    rw [sunflowerS7.halfWeight_eq_of_isIndep (sunflowerS7.isIndep_singleton 0), hQ0_inN,
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    norm_num [f]
  exact ⟨⟨elim, hchordal⟩, hf_sum, hQ_qk, hQ_hw, hQ_cov, hQ0_qk, hQ0_hw⟩

end SharpObstructions

section Section5Axioms

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.exists_landau_twoSink_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_landau_twoSink_order

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.fractional_qk_sum_le_half_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fractional_qk_sum_le_half_card

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_stab_convex_qk_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_stab_convex_qk_decomposition

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_stab_q2_and_weighted_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_stab_q2_and_weighted_bounds

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.boros_gurvich_scarf_es_qk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boros_gurvich_scarf_es_qk

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.chordal_clique_polytope_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordal_clique_polytope_integral

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.chordal_clique_polytope_unique_max_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chordal_clique_polytope_unique_max_integral

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_clique_block_pipage_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_clique_block_pipage_rounding

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.scarf_clique_block_pipage_randomized_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scarf_clique_block_pipage_randomized_floor

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.single_block_phiQK_pipage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_block_phiQK_pipage

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.obstruction_O2_dirC5_integrality_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obstruction_O2_dirC5_integrality_gap

/--
info: 'DATG.Targets.ES.ScarfPipageClosure.obstruction_O4_chordal_sunflower_S7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obstruction_O4_chordal_sunflower_S7

end Section5Axioms

end DATG.Targets.ES.ScarfPipageClosure

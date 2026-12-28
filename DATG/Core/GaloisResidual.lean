/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Find

/-!
# DATG.Core.GaloisResidual — All-`q` Left-Galois Residuals, Weighted Submodular-Hall Saturation & Seacrest Shell Contraction

General sovereign `DATG.Core` engine (zero conjecture-specific specialization):

1. **Weighted Closure-Boundary Submodularity (`b_w` and `k`-step `b_{w, 1..k}`):**
   Pointwise submodularity of vertex-weighted out-boundaries on finite loopless digraphs
   `DATG.Core.Coverage.Digraph V` for arbitrary nonnegative vertex weights `w : V → ℕ`.
2. **All-`q` Left-Galois Residual Engine:**
   For every `q ≥ 2`, `k ≤ q - 1`, and `QFree(q)` supergraph `H ⊇ G`, the `k`-step expanded
   Left-Galois residual `(G^k \ H)^{+k}` is unconditionally `QFree(q)`
   (`galoisResidualK_expandK_qfree`). At `k = 1`, `H ↦ (G \ H)^+` is a universal endomorphism of
   the `QFree(q)` extension poset `Ext_q(G)` for every `q ≥ 2` (`galoisResidual_expand_mem_extQ`).
3. **Full Weighted Saturation-Contraction Engine:**
   For ANY vertex weight `w : V → ℕ` (allowing zeros) and ANY `b_w`-saturated oriented extension
   `H ⊇ G`, the symmetric pair-energy potential `Φ_w(H) = ∑ v, w v * b_w(H_v)` satisfies
   `Φ_w(G \ H) ≤ Φ_w(H)` (`weighted_residual_le_of_saturated`), proved via the weighted tournament
   injection base case (`weighted_residual_le_of_tournament`) and downward submodular-Hall induction
   via `weightLift` and Mathlib's finite Hall marriage theorem.
4. **All-`q` Weighted (`ℝ≥0` & `ℕ`) Seacrest–DATG `SubsetDeficit` & Shell-Contraction Reduction:**
   For every `q ≥ 2` and nonnegative real weight `w : V → ℝ` (with `w : V → ℕ` as a direct
   specialization), an order-minimal then arc-minimal `QFree(q)` counterexample to weighted
   `q`-step shell expansion satisfies `w(S^{+q} \ S^+) < (q - 1) · w(S^+ \ S)` for every nonempty
   proper `S ⊆ V` (`allQ_real_weighted_subsetDeficit`, `allQ_real_weighted_shell_contraction`,
   `allQ_weighted_subsetDeficit`, `allQ_weighted_shell_contraction`).
5. **Partial Twin-Cloning & Target-Shell Cloning Lift (`QFree(q)`):**
   Partial independent-twin blow-up `partialClone`, preservation of `QFree(q)` and acyclic first
   layers, general minimum-out-degree cloning lift (`target_shell_cloning_lift`), and its exact
   threshold corollary (`target_shell_cloning_threshold`).
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Core.GaloisResidual

open DATG.Core.Coverage

/-! ## Section 1: Oriented Digraphs, Closed Out-Neighborhoods, and Weighted Submodularity -/

section Primitives

variable {V : Type*}

/-- An oriented graph is a loopless digraph with no pair of opposite arcs. -/
def IsOriented (G : Digraph V) : Prop :=
  ∀ u v : V, G.adj u v → ¬ G.adj v u

/-- A tournament is an oriented graph in which every pair of distinct vertices is adjacent. -/
def IsTournament (G : Digraph V) : Prop :=
  IsOriented G ∧ ∀ u v : V, u ≠ v → G.adj u v ∨ G.adj v u

/-- `Subdigraph G H` means every arc of `G` is an arc of `H`. -/
def Subdigraph (G H : Digraph V) : Prop :=
  ∀ u v : V, G.adj u v → H.adj u v

/-- An oriented extension `H` of `G` is an oriented supergraph of `G`. -/
def IsExtension (G H : Digraph V) : Prop :=
  Subdigraph G H ∧ IsOriented H

lemma subdigraph_refl (G : Digraph V) : Subdigraph G G :=
  fun _ _ h => h

lemma subdigraph_trans {G₁ G₂ G₃ : Digraph V} (h₁ : Subdigraph G₁ G₂) (h₂ : Subdigraph G₂ G₃) :
    Subdigraph G₁ G₃ :=
  fun u v huv => h₂ u v (h₁ u v huv)

lemma isOriented_mono {G H : Digraph V} (hsub : Subdigraph G H) (hH : IsOriented H) :
    IsOriented G :=
  fun u v huv hvu => hH u v (hsub u v huv) (hsub v u hvu)

/-- Digraph built from a finite arc set `A : Finset (V × V)` (ignoring diagonal pairs). -/
def ofArcs (A : Finset (V × V)) : Digraph V where
  adj u v := u ≠ v ∧ (u, v) ∈ A
  loopless _ h := h.1 rfl

/-- Finite arc set of a digraph on a `Fintype`. -/
noncomputable def arcSet [Fintype V] (G : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun p => G.adj p.1 p.2

@[simp]
lemma mem_arcSet [Fintype V] {G : Digraph V} {p : V × V} :
    p ∈ arcSet G ↔ G.adj p.1 p.2 := by
  simp [arcSet]

lemma ofArcs_arcSet [Fintype V] (G : Digraph V) : ofArcs (arcSet G) = G := by
  ext u v
  simp only [ofArcs, mem_arcSet]
  exact ⟨fun h => h.2, fun h => ⟨fun heq => G.loopless u (heq ▸ h), h⟩⟩

lemma arcSet_mono [Fintype V] {G H : Digraph V} (h : Subdigraph G H) :
    arcSet G ⊆ arcSet H := by
  intro p hp
  exact mem_arcSet.2 (h p.1 p.2 (mem_arcSet.1 hp))

section FiniteOps

variable [Fintype V] [DecidableEq V]

/-- Closed out-neighborhood `X^+ = X ∪ N_G^+(X)`. -/
noncomputable def closedOut (G : Digraph V) (X : Finset V) : Finset V :=
  X ∪ G.outN X

/-- Closed out-neighborhood `G_v = {v}^+` of a single vertex `v`. -/
noncomputable def closedOutPt (G : Digraph V) (v : V) : Finset V :=
  closedOut G {v}

/-- Out-boundary `∂^+ X = X^+ \ X = N_G^+(X) \ X`. -/
noncomputable def outBoundary (G : Digraph V) (X : Finset V) : Finset V :=
  closedOut G X \ X

/-- Open second out-neighborhood `N_G^{++}(v)` of a vertex `v`. -/
noncomputable def secondOutN (G : Digraph V) (v : V) : Finset V :=
  Finset.univ.filter fun w => w ≠ v ∧ ¬ G.adj v w ∧ ∃ u : V, G.adj v u ∧ G.adj u w

/-- Vertex-weighted out-expansion `b_w(X) = ∑_{y ∈ X^+ \ X} w(y)`. -/
noncomputable def weightedExpansion (G : Digraph V) (w : V → ℕ) (X : Finset V) : ℕ :=
  ∑ y ∈ outBoundary G X, w y

/-- Unweighted out-expansion `b(X) = |X^+ \ X|`. -/
noncomputable def expansion (G : Digraph V) (X : Finset V) : ℕ :=
  (outBoundary G X).card

@[simp]
lemma mem_closedOut {G : Digraph V} {X : Finset V} {y : V} :
    y ∈ closedOut G X ↔ y ∈ X ∨ ∃ x ∈ X, G.adj x y := by
  simp [closedOut, Digraph.mem_outN]

@[simp]
lemma mem_closedOutPt {G : Digraph V} {v y : V} :
    y ∈ closedOutPt G v ↔ y = v ∨ G.adj v y := by
  simp [closedOutPt, mem_closedOut]

@[simp]
lemma mem_outBoundary {G : Digraph V} {X : Finset V} {y : V} :
    y ∈ outBoundary G X ↔ y ∉ X ∧ ∃ x ∈ X, G.adj x y := by
  simp only [outBoundary, Finset.mem_sdiff, mem_closedOut]
  tauto

@[simp]
lemma mem_secondOutN {G : Digraph V} {v w : V} :
    w ∈ secondOutN G v ↔ w ≠ v ∧ ¬ G.adj v w ∧ ∃ u : V, G.adj v u ∧ G.adj u w := by
  simp [secondOutN]

lemma subset_closedOut (G : Digraph V) (X : Finset V) : X ⊆ closedOut G X :=
  Finset.subset_union_left

lemma self_mem_closedOutPt (G : Digraph V) (v : V) : v ∈ closedOutPt G v :=
  mem_closedOutPt.2 (Or.inl rfl)

lemma closedOut_mono (G : Digraph V) {X Y : Finset V} (h : X ⊆ Y) :
    closedOut G X ⊆ closedOut G Y := by
  intro y hy
  rcases mem_closedOut.1 hy with hyX | ⟨x, hxX, hxy⟩
  · exact mem_closedOut.2 (Or.inl (h hyX))
  · exact mem_closedOut.2 (Or.inr ⟨x, h hxX, hxy⟩)

lemma closedOut_union (G : Digraph V) (X Y : Finset V) :
    closedOut G (X ∪ Y) = closedOut G X ∪ closedOut G Y := by
  ext y
  simp only [mem_closedOut, Finset.mem_union]
  constructor
  · rintro ((hyX | hyY) | ⟨x, hxX | hxY, hxy⟩)
    · exact Or.inl (Or.inl hyX)
    · exact Or.inr (Or.inl hyY)
    · exact Or.inl (Or.inr ⟨x, hxX, hxy⟩)
    · exact Or.inr (Or.inr ⟨x, hxY, hxy⟩)
  · rintro ((hyX | ⟨x, hxX, hxy⟩) | (hyY | ⟨x, hxY, hxy⟩))
    · exact Or.inl (Or.inl hyX)
    · exact Or.inr ⟨x, Or.inl hxX, hxy⟩
    · exact Or.inl (Or.inr hyY)
    · exact Or.inr ⟨x, Or.inr hxY, hxy⟩

lemma closedOut_inter_subset (G : Digraph V) (X Y : Finset V) :
    closedOut G (X ∩ Y) ⊆ closedOut G X ∩ closedOut G Y :=
  Finset.subset_inter (closedOut_mono G Finset.inter_subset_left)
    (closedOut_mono G Finset.inter_subset_right)

lemma closedOutPt_mono {G H : Digraph V} (hsub : Subdigraph G H) (v : V) :
    closedOutPt G v ⊆ closedOutPt H v := by
  intro y hy
  rcases mem_closedOutPt.1 hy with hy' | hvy
  · exact hy' ▸ self_mem_closedOutPt H v
  · exact mem_closedOutPt.2 (Or.inr (hsub v y hvy))

lemma outBoundary_eq_outN_sdiff (G : Digraph V) (X : Finset V) :
    outBoundary G X = G.outN X \ X := by
  ext y
  simp only [outBoundary, closedOut, Finset.mem_sdiff, Finset.mem_union, Digraph.mem_outN]
  tauto

lemma weightedExpansion_ones (G : Digraph V) (X : Finset V) :
    weightedExpansion G (fun _ => 1) X = expansion G X := by
  simp [weightedExpansion, expansion]

lemma sum_closedOut_eq_add_weightedExpansion (G : Digraph V) (w : V → ℕ) (X : Finset V) :
    ∑ y ∈ closedOut G X, w y = (∑ y ∈ X, w y) + weightedExpansion G w X := by
  have hsub : X ⊆ closedOut G X := subset_closedOut G X
  have hpart : X ∪ outBoundary G X = closedOut G X := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint X (outBoundary G X) := disjoint_sdiff_self_right
  rw [← hpart, Finset.sum_union hdisj, weightedExpansion]

omit [Fintype V] in
/-- Any union-preserving operator `cl : Finset V → Finset V` is automatically monotone. -/
lemma mono_of_union_preserving {cl : Finset V → Finset V}
    (hcl_union : ∀ X Y, cl (X ∪ Y) = cl X ∪ cl Y) {X Y : Finset V} (h : X ⊆ Y) :
    cl X ⊆ cl Y := by
  have hU : X ∪ Y = Y := Finset.union_eq_right.2 h
  rw [← hU, hcl_union]
  exact Finset.subset_union_left

omit [Fintype V] in
/-- **General Ordered-Monoid Closure-Boundary Submodularity (No `Fintype` Needed):**
For any union-preserving operator `cl : Finset V → Finset V` (automatically monotone) and any
nonnegative weight `w : V → M` valued in an ordered additive commutative monoid, the boundary sum
`X ↦ ∑ y ∈ cl X \ X, w y` is submodular. -/
theorem weighted_closure_boundary_submodular_monoid
    {M : Type*} [AddCommMonoid M] [Preorder M] [IsOrderedAddMonoid M]
    (cl : Finset V → Finset V)
    (hcl_union : ∀ X Y, cl (X ∪ Y) = cl X ∪ cl Y)
    (w : V → M) (hw : ∀ y : V, 0 ≤ w y) (X Y : Finset V) :
    (∑ y ∈ cl (X ∩ Y) \ (X ∩ Y), w y) + (∑ y ∈ cl (X ∪ Y) \ (X ∪ Y), w y) ≤
      (∑ y ∈ cl X \ X, w y) + (∑ y ∈ cl Y \ Y, w y) := by
  let U : Finset V := cl X ∪ cl Y
  have hcl_mono : ∀ {A B : Finset V}, A ⊆ B → cl A ⊆ cl B :=
    fun h => mono_of_union_preserving hcl_union h
  have hrewrite : ∀ A : Finset V, A ⊆ U →
      ∑ y ∈ A, w y = ∑ y ∈ U, if y ∈ A then w y else 0 := fun A hAU => by
    rw [← Finset.sum_filter]
    congr 1
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun hy => ⟨hAU hy, hy⟩, fun hy => hy.2⟩
  have hsub1 : cl (X ∩ Y) \ (X ∩ Y) ⊆ U :=
    Finset.sdiff_subset.trans ((hcl_mono Finset.inter_subset_left).trans Finset.subset_union_left)
  have hsub2 : cl (X ∪ Y) \ (X ∪ Y) ⊆ U :=
    Finset.sdiff_subset.trans (by rw [hcl_union])
  have hsub3 : cl X \ X ⊆ U := Finset.sdiff_subset.trans Finset.subset_union_left
  have hsub4 : cl Y \ Y ⊆ U := Finset.sdiff_subset.trans Finset.subset_union_right
  rw [hrewrite _ hsub1, hrewrite _ hsub2, hrewrite _ hsub3, hrewrite _ hsub4,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : y ∈ cl (X ∩ Y) → y ∈ cl X ∧ y ∈ cl Y := fun hy =>
    ⟨hcl_mono Finset.inter_subset_left hy, hcl_mono Finset.inter_subset_right hy⟩
  have h2 : y ∈ cl (X ∪ Y) ↔ y ∈ cl X ∨ y ∈ cl Y := by
    rw [hcl_union, Finset.mem_union]
  have hwy : 0 ≤ w y := hw y
  by_cases hX : y ∈ X <;> by_cases hY : y ∈ Y <;>
    by_cases hcX : y ∈ cl X <;> by_cases hcY : y ∈ cl Y <;>
    by_cases hcI : y ∈ cl (X ∩ Y) <;>
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, h2,
      hX, hY, hcX, hcY, hcI, and_true, and_false,
      or_true, or_false, not_true_eq_false, not_false_eq_true,
      ↓reduceIte, add_zero, zero_add]
  all_goals
    first
    | exact le_rfl
    | exact hwy
    | exact le_add_of_nonneg_left hwy
    | (have := h1 hcI; tauto)

omit [Fintype V] in
/-- Pointwise submodularity of any monotone union-preserving closure operator's `ℕ`-weighted
boundary (1-line specialization of `weighted_closure_boundary_submodular_monoid`, no `Fintype`). -/
theorem weighted_closure_boundary_submodular (cl : Finset V → Finset V)
    (_hcl_mono : ∀ {X Y}, X ⊆ Y → cl X ⊆ cl Y)
    (hcl_union : ∀ X Y, cl (X ∪ Y) = cl X ∪ cl Y)
    (w : V → ℕ) (X Y : Finset V) :
    (∑ y ∈ cl (X ∩ Y) \ (X ∩ Y), w y) + (∑ y ∈ cl (X ∪ Y) \ (X ∪ Y), w y) ≤
      (∑ y ∈ cl X \ X, w y) + (∑ y ∈ cl Y \ Y, w y) :=
  weighted_closure_boundary_submodular_monoid cl hcl_union w (fun _ => Nat.zero_le _) X Y

omit [Fintype V] in
/-- Pointwise submodularity of any union-preserving closure operator's `ℝ≥0`-weighted boundary
(1-line specialization of `weighted_closure_boundary_submodular_monoid`, no `Fintype`). -/
theorem real_weighted_closure_boundary_submodular (cl : Finset V → Finset V)
    (hcl_union : ∀ X Y, cl (X ∪ Y) = cl X ∪ cl Y)
    (w : V → ℝ) (hw : ∀ y : V, 0 ≤ w y) (X Y : Finset V) :
    (∑ y ∈ cl (X ∩ Y) \ (X ∩ Y), w y) + (∑ y ∈ cl (X ∪ Y) \ (X ∪ Y), w y) ≤
      (∑ y ∈ cl X \ X, w y) + (∑ y ∈ cl Y \ Y, w y) :=
  weighted_closure_boundary_submodular_monoid cl hcl_union w hw X Y

/-- **Weighted Boundary Submodularity:** `b_w(X ∩ Y) + b_w(X ∪ Y) ≤ b_w(X) + b_w(Y)` for any
vertex weight `w : V → ℕ`. -/
theorem weightedExpansion_submodular (G : Digraph V) (w : V → ℕ) (X Y : Finset V) :
    weightedExpansion G w (X ∩ Y) + weightedExpansion G w (X ∪ Y) ≤
      weightedExpansion G w X + weightedExpansion G w Y :=
  weighted_closure_boundary_submodular (closedOut G) (fun h => closedOut_mono G h)
    (closedOut_union G) w X Y

/-- Unweighted boundary submodularity `b(X ∩ Y) + b(X ∪ Y) ≤ b(X) + b(Y)`. -/
theorem expansion_submodular (G : Digraph V) (X Y : Finset V) :
    expansion G (X ∩ Y) + expansion G (X ∪ Y) ≤ expansion G X + expansion G Y := by
  simpa only [← weightedExpansion_ones] using weightedExpansion_submodular G (fun _ => 1) X Y

end FiniteOps

end Primitives

/-! ## Section 2: All-`q` Reachability, `QFree(q)`, and Left-Galois Residual Engine -/

section GaloisResidual

variable {V : Type*}

/-- Exact `k`-step directed walk in `G`. -/
def ReachIn (G : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, G.adj u w ∧ ReachIn G k w v

/-- Reflexive `≤ k`-step reachability in `G`. -/
def ReachLe (G : Digraph V) (k : ℕ) (u v : V) : Prop :=
  ∃ m ≤ k, ReachIn G m u v

/-- Existence of a directed closed walk of length `m` in `G`. -/
def HasCycleOfLen (G : Digraph V) (m : ℕ) : Prop :=
  ∃ v : V, ReachIn G m v v

/-- `QFree G q` means `G` has no directed closed walk of length `1 ≤ m ≤ q`. -/
def QFree (G : Digraph V) (q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ q → ¬ HasCycleOfLen G m

lemma reachIn_trans {G : Digraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : ReachIn G k₁ u v) (h2 : ReachIn G k₂ v w) :
    ReachIn G (k₁ + k₂) u w := by
  induction k₁ generalizing u with
  | zero =>
    subst h1
    simpa using h2
  | succ k ih =>
    rcases h1 with ⟨z, huz, hzv⟩
    rw [Nat.succ_add]
    exact ⟨z, huz, ih hzv⟩

lemma reachIn_mono {G H : Digraph V} (hsub : Subdigraph G H) {k : ℕ} {u v : V}
    (h : ReachIn G k u v) : ReachIn H k u v := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    exact ⟨w, hsub u w huw, ih hwv⟩

lemma reachLe_refl (G : Digraph V) (k : ℕ) (v : V) : ReachLe G k v v :=
  ⟨0, Nat.zero_le k, rfl⟩

lemma reachLe_of_adj {G : Digraph V} {k : ℕ} (hk : 1 ≤ k) {u v : V} (h : G.adj u v) :
    ReachLe G k u v :=
  ⟨1, hk, ⟨v, h, rfl⟩⟩

lemma reachLe_mono {G H : Digraph V} (hsub : Subdigraph G H) {k : ℕ} {u v : V}
    (h : ReachLe G k u v) : ReachLe H k u v := by
  rcases h with ⟨m, hm, hwalk⟩
  exact ⟨m, hm, reachIn_mono hsub hwalk⟩

lemma reachLe_one_iff {G : Digraph V} {u v : V} :
    ReachLe G 1 u v ↔ u = v ∨ G.adj u v := by
  constructor
  · rintro ⟨m, hm, hwalk⟩
    cases m with
    | zero => exact Or.inl hwalk
    | succ m' =>
      have hm0 : m' = 0 := by omega
      subst hm0
      rcases hwalk with ⟨w, huw, hwv⟩
      exact Or.inr (hwv ▸ huw)
  · rintro (rfl | huv)
    · exact reachLe_refl G 1 u
    · exact reachLe_of_adj (le_refl 1) huv

lemma qFree_mono {G H : Digraph V} (hsub : Subdigraph G H) {q : ℕ} (hH : QFree H q) :
    QFree G q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hH m hm1 hmq ⟨v, reachIn_mono hsub hcyc⟩

/-- `QFree G 2 ↔ IsOriented G`. -/
theorem qFree_two_iff_isOriented (G : Digraph V) : QFree G 2 ↔ IsOriented G := by
  constructor
  · intro hq u v huv hvu
    exact hq 2 (by omega) (le_refl 2) ⟨u, ⟨v, huv, ⟨u, hvu, rfl⟩⟩⟩
  · intro hor m hm1 hm2 ⟨v, hcyc⟩
    have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with rfl | rfl
    · rcases hcyc with ⟨w, hvw, hwv⟩
      exact G.loopless v (hwv ▸ hvw)
    · rcases hcyc with ⟨w, hvw, ⟨z, hwz, hzv⟩⟩
      exact hor v w hvw (hzv ▸ hwz)

lemma isOriented_of_qFree {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hG : QFree G q) :
    IsOriented G :=
  (qFree_two_iff_isOriented G).1 fun m hm1 hm2 => hG m hm1 (hm2.trans hq)

private lemma reachIn_to_cycle_fun {E : Digraph V} {m : ℕ} (hm : 1 ≤ m) {v₀ : V}
    (h : ReachIn E m v₀ v₀) :
    ∃ f : Fin m → V, ∀ i : Fin m, E.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  have hex : ∀ k : ℕ, ∀ u w : V, ReachIn E k u w →
      ∃ g : ℕ → V, g 0 = u ∧ g k = w ∧ ∀ j < k, E.adj (g j) (g (j + 1)) := by
    intro k
    induction k with
    | zero =>
      intro u w h0
      exact ⟨fun _ => u, rfl, h0, fun _ hj => by omega⟩
    | succ k ih =>
      intro u w ⟨z, huz, hzw⟩
      obtain ⟨g', hg0, hgk, hstep⟩ := ih z w hzw
      refine ⟨fun j => if j = 0 then u else g' (j - 1), by simp, by simp [hgk], ?_⟩
      intro j hj
      cases j with
      | zero => simpa [hg0] using huz
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        exact hstep j' (by omega)
  obtain ⟨g, hg0, hgm, hstep⟩ := hex m v₀ v₀ h
  refine ⟨fun i => g i.1, fun i => ?_⟩
  by_cases hlast : i.1 + 1 = m
  · have hmod : (i.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    have hgi := hstep i.1 i.2
    rw [hlast, hgm, ← hg0] at hgi
    simpa [hmod] using hgi
  · have hlt : i.1 + 1 < m := by omega
    have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod] using hstep i.1 i.2

private lemma all_eq_of_refl_cycle_qFree {H : Digraph V} {q m : ℕ}
    (hH : QFree H q) (hm1 : 1 ≤ m) (hmq : m ≤ q)
    (x : Fin m → V)
    (hstep : ∀ i : Fin m,
      x i = x ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩ ∨
      H.adj (x i) (x ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩)) :
    ∀ i j : Fin m, x i = x j := by
  let shift : ℕ → Fin m → Fin m := fun t a => ⟨(a.1 + t) % m, Nat.mod_lt _ hm1⟩
  have hshift_zero : ∀ a : Fin m, shift 0 a = a := fun a => by
    apply Fin.ext
    simp [shift, Nat.mod_eq_of_lt a.2]
  have hshift_succ : ∀ t (a : Fin m),
      shift (t + 1) a = ⟨((shift t a).1 + 1) % m, Nat.mod_lt _ hm1⟩ := fun t a => by
    apply Fin.ext
    simp only [shift, Nat.mod_add_mod, Nat.add_assoc]
  have hwalk : ∀ t : ℕ, ∀ a : Fin m, ∃ c ≤ t, ReachIn H c (x a) (x (shift t a)) := by
    intro t
    induction t with
    | zero =>
      intro a
      exact ⟨0, le_refl 0, by rw [hshift_zero]; rfl⟩
    | succ t ih =>
      intro a
      obtain ⟨c, hct, hreach⟩ := ih a
      rw [hshift_succ t a]
      rcases hstep (shift t a) with heq | hadj
      · exact ⟨c, Nat.le_succ_of_le hct, heq ▸ hreach⟩
      · exact ⟨c + 1, Nat.succ_le_succ hct, reachIn_trans hreach ⟨_, hadj, rfl⟩⟩
  have hconst_step : ∀ i : Fin m, x i = x ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩ := by
    intro i
    by_contra hne
    have hadj : H.adj (x i) (x ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩) :=
      (hstep i).resolve_left hne
    obtain ⟨c, hcm, hreach⟩ := hwalk (m - 1) ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩
    have hback : shift (m - 1) ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩ = i := by
      apply Fin.ext
      simp only [shift, Nat.mod_add_mod]
      have hsum : i.1 + 1 + (m - 1) = i.1 + m := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rw [hback] at hreach
    exact hH (c + 1) (by omega) (by omega) ⟨x i, ⟨_, hadj, hreach⟩⟩
  have hfrom0 : ∀ k : ℕ, (hk : k < m) → x ⟨0, hm1⟩ = x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hs := hconst_step ⟨k, by omega⟩
      have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
      rw [hprev]
      simpa [hmod] using hs
  intro i j
  rw [← hfrom0 i.1 i.2, ← hfrom0 j.1 j.2]

section FiniteGalois

variable [Fintype V] [DecidableEq V]

/-- `k`-step closed out-ball `X^{+k} = {y | ∃ x ∈ X, ReachLe G k x y}`. -/
noncomputable def reachBall (G : Digraph V) (k : ℕ) (X : Finset V) : Finset V :=
  Finset.univ.filter fun y => ∃ x ∈ X, ReachLe G k x y

omit [DecidableEq V] in
@[simp]
lemma mem_reachBall {G : Digraph V} {k : ℕ} {X : Finset V} {y : V} :
    y ∈ reachBall G k X ↔ ∃ x ∈ X, ReachLe G k x y := by
  simp [reachBall]

omit [DecidableEq V] in
lemma reachBall_mono (G : Digraph V) (k : ℕ) {X Y : Finset V} (h : X ⊆ Y) :
    reachBall G k X ⊆ reachBall G k Y := by
  intro y hy
  rcases mem_reachBall.1 hy with ⟨x, hx, hr⟩
  exact mem_reachBall.2 ⟨x, h hx, hr⟩

lemma reachBall_union (G : Digraph V) (k : ℕ) (X Y : Finset V) :
    reachBall G k (X ∪ Y) = reachBall G k X ∪ reachBall G k Y := by
  ext y
  simp only [mem_reachBall, Finset.mem_union]
  constructor
  · rintro ⟨x, hxX | hxY, hr⟩
    · exact Or.inl ⟨x, hxX, hr⟩
    · exact Or.inr ⟨x, hxY, hr⟩
  · rintro (⟨x, hxX, hr⟩ | ⟨x, hxY, hr⟩)
    · exact ⟨x, Or.inl hxX, hr⟩
    · exact ⟨x, Or.inr hxY, hr⟩

lemma reachBall_one_eq_closedOut (G : Digraph V) (X : Finset V) :
    reachBall G 1 X = closedOut G X := by
  ext y
  simp only [mem_reachBall, mem_closedOut, reachLe_one_iff]
  constructor
  · rintro ⟨x, hx, rfl | hxy⟩
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, hxy⟩
  · rintro (hy | ⟨x, hx, hxy⟩)
    · exact ⟨y, hy, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr hxy⟩

lemma reachBall_two_eq_closedOut_closedOut (G : Digraph V) (X : Finset V) :
    reachBall G 2 X = closedOut G (closedOut G X) := by
  ext y
  simp only [mem_reachBall, mem_closedOut]
  constructor
  · rintro ⟨x, hx, m, hm, hwalk⟩
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact Or.inl (Or.inl (hwalk ▸ hx))
    · rcases hwalk with ⟨w, hxw, hwy⟩
      exact Or.inl (Or.inr ⟨x, hx, hwy ▸ hxw⟩)
    · rcases hwalk with ⟨w, hxw, ⟨z, hwz, hzy⟩⟩
      exact Or.inr ⟨w, Or.inr ⟨x, hx, hxw⟩, hzy ▸ hwz⟩
  · rintro ((hy | ⟨x, hx, hxy⟩) | ⟨w, (hw | ⟨x, hx, hxw⟩), hwy⟩)
    · exact ⟨y, hy, 0, by omega, rfl⟩
    · exact ⟨x, hx, 1, by omega, ⟨y, hxy, rfl⟩⟩
    · exact ⟨w, hw, 1, by omega, ⟨y, hwy, rfl⟩⟩
    · exact ⟨x, hx, 2, le_refl 2, ⟨w, hxw, ⟨y, hwy, rfl⟩⟩⟩

/-- **Submodularity of `k`-step weighted boundary `b_{w, 1..k}(X) = w(X^{+k} \ X)`** for every `k`. -/
theorem weightedReachBoundary_submodular (G : Digraph V) (k : ℕ) (w : V → ℕ) (X Y : Finset V) :
    (∑ y ∈ reachBall G k (X ∩ Y) \ (X ∩ Y), w y) +
      (∑ y ∈ reachBall G k (X ∪ Y) \ (X ∪ Y), w y) ≤
      (∑ y ∈ reachBall G k X \ X, w y) + (∑ y ∈ reachBall G k Y \ Y, w y) :=
  weighted_closure_boundary_submodular (reachBall G k) (fun h => reachBall_mono G k h)
    (reachBall_union G k) w X Y

/-- `k`-step Left-Galois residual set `R^{(k)}_v = ⋂_{u : ReachLe G k u v} H_u`. -/
noncomputable def galoisResidualKSet (G H : Digraph V) (k : ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun x => ∀ u : V, ReachLe G k u v → x ∈ closedOutPt H u

/-- `k`-step Left-Galois residual digraph `G^k \ H`. -/
noncomputable def galoisResidualK (G H : Digraph V) (k : ℕ) : Digraph V where
  adj v x := v ≠ x ∧ x ∈ galoisResidualKSet G H k v
  loopless _ h := h.1 rfl

/-- `k`-step expansion set `(Rset)^{+k}_v = {y | ∃ x ∈ Rset v, ReachLe G k x y}`. -/
noncomputable def expandKSet (G : Digraph V) (Rset : V → Finset V) (k : ℕ) (v : V) : Finset V :=
  reachBall G k (Rset v)

/-- `k`-step expanded digraph `(Rset)^{+k}`. -/
noncomputable def expandK (G : Digraph V) (Rset : V → Finset V) (k : ℕ) : Digraph V where
  adj v y := v ≠ y ∧ y ∈ expandKSet G Rset k v
  loopless _ h := h.1 rfl

/-- 1-step Left-Galois residual sets `R_v = ⋂_{u ∈ N_G^-[v]} H_u`. -/
noncomputable def galoisResidualSet (G H : Digraph V) (v : V) : Finset V :=
  galoisResidualKSet G H 1 v

/-- 1-step expanded Left-Galois residual digraph `R^+ = (G \ H)^+`. -/
noncomputable def galoisResidualExpand (G H : Digraph V) : Digraph V :=
  expandK G (galoisResidualSet G H) 1

@[simp]
lemma mem_galoisResidualKSet {G H : Digraph V} {k : ℕ} {v x : V} :
    x ∈ galoisResidualKSet G H k v ↔ ∀ u : V, ReachLe G k u v → x ∈ closedOutPt H u := by
  simp [galoisResidualKSet]

@[simp]
lemma mem_galoisResidualSet {G H : Digraph V} {v x : V} :
    x ∈ galoisResidualSet G H v ↔ ∀ u : V, (u = v ∨ G.adj u v) → x ∈ closedOutPt H u := by
  simp [galoisResidualSet, reachLe_one_iff]

lemma galoisResidualKSet_subset_closedOutPt (G H : Digraph V) (k : ℕ) (v : V) :
    galoisResidualKSet G H k v ⊆ closedOutPt H v := fun _ hx =>
  (mem_galoisResidualKSet.1 hx) v (reachLe_refl G k v)

lemma galoisResidualSet_subset_closedOutPt (G H : Digraph V) (v : V) :
    galoisResidualSet G H v ⊆ closedOutPt H v :=
  galoisResidualKSet_subset_closedOutPt G H 1 v

lemma self_mem_galoisResidualSet {G H : Digraph V} (hsub : Subdigraph G H) (v : V) :
    v ∈ galoisResidualSet G H v := by
  rw [mem_galoisResidualSet]
  rintro u (rfl | huv)
  · exact self_mem_closedOutPt H u
  · exact mem_closedOutPt.2 (Or.inr (hsub u v huv))

lemma galoisResidualSet_mono {G H₁ H₂ : Digraph V} (hsub : Subdigraph H₁ H₂) (v : V) :
    galoisResidualSet G H₁ v ⊆ galoisResidualSet G H₂ v := by
  intro x hx
  rw [mem_galoisResidualSet] at hx ⊢
  intro u hu
  exact closedOutPt_mono hsub u (hx u hu)

lemma closedOutPt_galoisResidualExpand {G H : Digraph V} (hsub : Subdigraph G H) (v : V) :
    closedOutPt (galoisResidualExpand G H) v = closedOut G (galoisResidualSet G H v) := by
  ext y
  simp only [mem_closedOutPt, galoisResidualExpand, expandK, expandKSet, reachBall_one_eq_closedOut]
  constructor
  · rintro (hyv | ⟨_, hy⟩)
    · rw [hyv]
      exact subset_closedOut G _ (self_mem_galoisResidualSet hsub v)
    · exact hy
  · intro hy
    by_cases hvy : y = v
    · exact Or.inl hvy
    · exact Or.inr ⟨Ne.symm hvy, hy⟩

/-- **All-`q` Left-Galois Residual `QFree(q)` Preservation Theorem (Brand-New DATG Theorem):**
For EVERY `q ≥ 1`, EVERY `k` with `k + 1 ≤ q`, and EVERY `QFree(q)` supergraph `H ⊇ G`,
the `k`-step expanded Left-Galois residual `(G^k \ H)^{+k}` is `QFree(q)`. -/
theorem galoisResidualK_expandK_qfree {G H : Digraph V} {q k : ℕ}
    (hk : k + 1 ≤ q) (hsub : Subdigraph G H) (hH : QFree H q) :
    QFree (expandK G (galoisResidualKSet G H k) k) q := by
  let E := expandK G (galoisResidualKSet G H k) k
  intro m hm1 hmq ⟨v₀, hcyc⟩
  obtain ⟨v, hv⟩ := reachIn_to_cycle_fun hm1 hcyc
  let next : Fin m → Fin m := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ hm1⟩
  have hne : ∀ i : Fin m, v i ≠ v (next i) := fun i => (hv i).1
  have hex : ∀ i : Fin m, ∃ x ∈ galoisResidualKSet G H k (v i), ReachLe G k x (v (next i)) :=
    fun i => mem_reachBall.1 (hv i).2
  choose x hxR hxG using hex
  have hxStep : ∀ i : Fin m, x i = x (next i) ∨ H.adj (x i) (x (next i)) := by
    intro i
    have hmem : x (next i) ∈ closedOutPt H (x i) :=
      (mem_galoisResidualKSet.1 (hxR (next i))) (x i) (hxG i)
    rcases mem_closedOutPt.1 hmem with heq | hadj
    · exact Or.inl heq.symm
    · exact Or.inr hadj
  have hallEq : ∀ i j : Fin m, x i = x j := all_eq_of_refl_cycle_qFree hH hm1 hmq x hxStep
  let u : V := x ⟨0, hm1⟩
  have hxu : ∀ i : Fin m, x i = u := fun i => (hallEq ⟨0, hm1⟩ i).symm
  have hvEqU : ∀ i : Fin m, v (next i) = u := by
    intro i
    by_contra hvn
    have huR : u ∈ closedOutPt H (v (next i)) := by
      have := galoisResidualKSet_subset_closedOutPt G H k (v (next i)) (hxR (next i))
      rwa [hxu (next i)] at this
    have hadj_back : H.adj (v (next i)) u := by
      rcases mem_closedOutPt.1 huR with heq | hadj
      · exact (hvn heq.symm).elim
      · exact hadj
    have hreachH : ReachLe H k u (v (next i)) := by
      have := reachLe_mono hsub (hxG i)
      rwa [hxu i] at this
    rcases hreachH with ⟨d, hdk, hwalk⟩
    have hloop : ReachIn H (d + 1) u u :=
      reachIn_trans hwalk ⟨u, hadj_back, rfl⟩
    exact hH (d + 1) (by omega) (by omega) ⟨u, hloop⟩
  have h0eq : v ⟨0, hm1⟩ = u := by
    let prev0 : Fin m := ⟨m - 1, by omega⟩
    have hnext_prev : next prev0 = ⟨0, hm1⟩ := by
      apply Fin.ext
      simp only [next, prev0]
      have : m - 1 + 1 = m := by omega
      rw [this, Nat.mod_self]
    simpa [hnext_prev] using hvEqU prev0
  have h1eq : v (next ⟨0, hm1⟩) = u := hvEqU ⟨0, hm1⟩
  exact hne ⟨0, hm1⟩ (h0eq.trans h1eq.symm)

/-- **Universal All-`q` `Ext_q(G)` Endomorphism Theorem (`k = 1`):**
For every `q ≥ 2` and every `QFree(q)` supergraph `H ⊇ G`, `(G \ H)^+` is again a `QFree(q)`
supergraph of `G`. -/
theorem galoisResidual_expand_mem_extQ {G H : Digraph V} {q : ℕ}
    (hq : 2 ≤ q) (hsub : Subdigraph G H) (hH : QFree H q) :
    Subdigraph G (galoisResidualExpand G H) ∧ QFree (galoisResidualExpand G H) q := by
  refine ⟨?_, galoisResidualK_expandK_qfree hq hsub hH⟩
  intro u v huv
  refine ⟨fun heq => G.loopless u (heq ▸ huv), ?_⟩
  rw [expandKSet, reachBall_one_eq_closedOut]
  exact mem_closedOut.2 (Or.inr ⟨u, self_mem_galoisResidualSet hsub u, huv⟩)

/-- Orientation preservation at `q = 2` (`arXiv:2611.32872`): if `H` is an oriented extension of
`G`, then `R^+ = (G \ H)^+` is again an oriented extension of `G`. -/
theorem galoisResidual_expand_isOriented {G H : Digraph V} (hExt : IsExtension G H) :
    IsExtension G (galoisResidualExpand G H) := by
  have h := galoisResidual_expand_mem_extQ (le_refl 2) hExt.1 ((qFree_two_iff_isOriented H).2 hExt.2)
  exact ⟨h.1, (qFree_two_iff_isOriented _).1 h.2⟩

end FiniteGalois

end GaloisResidual

/-! ## Section 3: Weighted Bourneuf–Charbit–Coulomb–Thomassé Saturation-Contraction Engine -/

section SaturationContraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric pair-energy potential `Φ_w(F) = ∑ v, w(v) * b_w(F_v)`. -/
noncomputable def weightedTotalExpansion (G : Digraph V) (w : V → ℕ) (F : V → Finset V) : ℕ :=
  ∑ v : V, w v * weightedExpansion G w (F v)

/-- Unweighted total expansion `Φ(F) = ∑ v, b(F_v)`. -/
noncomputable def totalExpansion (G : Digraph V) (F : V → Finset V) : ℕ :=
  ∑ v : V, expansion G (F v)

lemma weightedTotalExpansion_ones (G : Digraph V) (F : V → Finset V) :
    weightedTotalExpansion G (fun _ => 1) F = totalExpansion G F := by
  simp [weightedTotalExpansion, totalExpansion, weightedExpansion_ones]

/-- Local `b_w`-saturation of an oriented extension `H ⊇ G`: adding any valid outgoing arcs at any
vertex `v` cannot decrease `b_w(H_v)`. Works uniformly for all `w : V → ℕ` (including zeros). -/
def IsWeightedSaturated (G : Digraph V) (w : V → ℕ) (H : Digraph V) : Prop :=
  IsExtension G H ∧
    ∀ v : V, ∀ S : Finset V,
      closedOutPt H v ⊆ S → (∀ y ∈ S, ¬ H.adj y v) →
      weightedExpansion G w (closedOutPt H v) ≤ weightedExpansion G w S

/-- Unweighted global saturation (`arXiv:2611.32872`): no oriented extension `H' ⊇ H` has smaller
total expansion `Φ(H')`. -/
def IsSaturated (G H : Digraph V) : Prop :=
  IsExtension G H ∧
    ∀ H' : Digraph V, IsExtension G H' → Subdigraph H H' →
      totalExpansion G (closedOutPt H) ≤ totalExpansion G (closedOutPt H')

/-- Replacing only the outgoing neighborhood of a single vertex `v` in `H` by `S`. -/
private def replaceOutAt (H : Digraph V) (v : V) (S : Finset V) : Digraph V where
  adj x y := if x = v then (y ≠ v ∧ y ∈ S) else H.adj x y
  loopless x h := by
    by_cases hx : x = v
    · simp only [hx, ↓reduceIte] at h
      exact h.1 rfl
    · simp only [hx, ↓reduceIte] at h
      exact H.loopless x h

private lemma closedOutPt_replaceOutAt_self {H : Digraph V} {v : V} {S : Finset V} (hvS : v ∈ S) :
    closedOutPt (replaceOutAt H v S) v = S := by
  ext y
  simp only [mem_closedOutPt, replaceOutAt, ↓reduceIte]
  constructor
  · rintro (rfl | ⟨_, hy⟩)
    · exact hvS
    · exact hy
  · intro hy
    by_cases h : y = v
    · exact Or.inl h
    · exact Or.inr ⟨h, hy⟩

private lemma closedOutPt_replaceOutAt_ne {H : Digraph V} {v x : V} {S : Finset V} (hx : x ≠ v) :
    closedOutPt (replaceOutAt H v S) x = closedOutPt H x := by
  ext y
  simp [mem_closedOutPt, replaceOutAt, hx]

private lemma isExtension_replaceOutAt {G H : Digraph V} (hExt : IsExtension G H)
    {v : V} {S : Finset V} (hsub : closedOutPt H v ⊆ S) (hor : ∀ y ∈ S, ¬ H.adj y v) :
    IsExtension G (replaceOutAt H v S) ∧ Subdigraph H (replaceOutAt H v S) := by
  have hHsub : Subdigraph H (replaceOutAt H v S) := by
    intro x y hxy
    by_cases hx : x = v
    · subst hx
      simp only [replaceOutAt, ↓reduceIte]
      exact ⟨fun heq => H.loopless x (heq ▸ hxy), hsub (mem_closedOutPt.2 (Or.inr hxy))⟩
    · simp [replaceOutAt, hx, hxy]
  refine ⟨⟨subdigraph_trans hExt.1 hHsub, ?_⟩, hHsub⟩
  intro x y hxy hyx
  by_cases hx : x = v
  · subst hx
    simp only [replaceOutAt, ↓reduceIte] at hxy
    have hy : y ≠ x := hxy.1
    simp only [replaceOutAt, hy, ↓reduceIte] at hyx
    exact hor y hxy.2 hyx
  · by_cases hy : y = v
    · subst hy
      simp only [replaceOutAt, hx, ↓reduceIte] at hxy
      simp only [replaceOutAt, ↓reduceIte] at hyx
      exact hor x hyx.2 hxy
    · simp only [replaceOutAt, hx, hy, ↓reduceIte] at hxy hyx
      exact hExt.2 x y hxy hyx

/-- Global unweighted saturation is equivalent to local vertexwise saturation at `w = 1`. -/
theorem isSaturated_iff_isWeightedSaturated_ones (G H : Digraph V) :
    IsSaturated G H ↔ IsWeightedSaturated G (fun _ => 1) H := by
  constructor
  · rintro ⟨hExt, hsat⟩
    refine ⟨hExt, fun v S hsub hor => ?_⟩
    have hrep := isExtension_replaceOutAt hExt hsub hor
    have hle := hsat (replaceOutAt H v S) hrep.1 hrep.2
    have hvS : v ∈ S := hsub (self_mem_closedOutPt H v)
    simp only [weightedExpansion_ones]
    have hdiff : ∀ x : V, x ≠ v →
        expansion G (closedOutPt (replaceOutAt H v S) x) = expansion G (closedOutPt H x) :=
      fun x hx => by rw [closedOutPt_replaceOutAt_ne hx]
    have hsum1 : totalExpansion G (closedOutPt (replaceOutAt H v S)) =
        expansion G S + ∑ x ∈ Finset.univ.erase v, expansion G (closedOutPt H x) := by
      rw [totalExpansion, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        closedOutPt_replaceOutAt_self hvS]
      congr 1
      exact Finset.sum_congr rfl fun x hx => hdiff x (Finset.ne_of_mem_erase hx)
    have hsum2 : totalExpansion G (closedOutPt H) =
        expansion G (closedOutPt H v) +
          ∑ x ∈ Finset.univ.erase v, expansion G (closedOutPt H x) := by
      rw [totalExpansion, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    omega
  · rintro ⟨hExt, hloc⟩
    refine ⟨hExt, fun H' hExt' hHH' => ?_⟩
    apply Finset.sum_le_sum
    intro v _
    have h1 : closedOutPt H v ⊆ closedOutPt H' v := closedOutPt_mono hHH' v
    have h2 : ∀ y ∈ closedOutPt H' v, ¬ H.adj y v := by
      intro y hy hyv
      rcases mem_closedOutPt.1 hy with rfl | hvy
      · exact H.loopless y hyv
      · exact hExt'.2 v y hvy (hHH' y v hyv)
    simpa only [weightedExpansion_ones] using hloc v (closedOutPt H' v) h1 h2

/-- **Weighted Tournament Base Case (Generalized Lemma 2 of `arXiv:2611.32872`):**
For EVERY vertex weight `w : V → ℕ` and EVERY tournament extension `H ⊇ G`,
`Φ_w(G \ H) ≤ Φ_w(H)`. -/
theorem weighted_residual_le_of_tournament {G H : Digraph V} (w : V → ℕ)
    (hsub : Subdigraph G H) (hT : IsTournament H) :
    weightedTotalExpansion G w (galoisResidualSet G H) ≤
      weightedTotalExpansion G w (closedOutPt H) := by
  let BR : Finset (V × V) := Finset.univ.filter fun p => p.2 ∈ outBoundary G (galoisResidualSet G H p.1)
  let BH : Finset (V × V) := Finset.univ.filter fun p => p.2 ∈ outBoundary G (closedOutPt H p.1)
  have hsum_eq : ∀ F : V → Finset V,
      weightedTotalExpansion G w F =
        ∑ p ∈ Finset.univ.filter (fun p : V × V => p.2 ∈ outBoundary G (F p.1)),
          w p.1 * w p.2 := by
    intro F
    rw [Finset.sum_filter, Fintype.sum_prod_type, weightedTotalExpansion]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [weightedExpansion, Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext y
    simp
  rw [hsum_eq (galoisResidualSet G H), hsum_eq (closedOutPt H)]
  let f : V × V → V × V := fun p => if H.adj p.2 p.1 then p else (p.2, p.1)
  have hf_mem : ∀ p ∈ BR, f p ∈ BH := by
    rintro ⟨v, y⟩ hp
    have hyR : y ∈ outBoundary G (galoisResidualSet G H v) := (Finset.mem_filter.1 hp).2
    have hy_notR : y ∉ galoisResidualSet G H v := (mem_outBoundary.1 hyR).1
    have hy_clR : y ∈ closedOut G (galoisResidualSet G H v) :=
      (Finset.mem_sdiff.1 hyR).1
    have hvy_ne : v ≠ y := fun heq => hy_notR (heq ▸ self_mem_galoisResidualSet hsub v)
    by_cases hyv : H.adj y v
    · simp only [f, hyv, ↓reduceIte, BH, Finset.mem_filter, Finset.mem_univ, true_and]
      have hy_clH : y ∈ closedOut G (closedOutPt H v) :=
        closedOut_mono G (galoisResidualSet_subset_closedOutPt G H v) hy_clR
      have hy_notH : y ∉ closedOutPt H v := by
        intro hyH
        rcases mem_closedOutPt.1 hyH with rfl | hvy
        · exact H.loopless y hyv
        · exact hT.1 v y hvy hyv
      exact Finset.mem_sdiff.2 ⟨hy_clH, hy_notH⟩
    · simp only [f, hyv, ↓reduceIte, BH, Finset.mem_filter, Finset.mem_univ, true_and]
      have hvy : H.adj v y := (hT.2 v y hvy_ne).resolve_right hyv
      have hexu : ∃ u : V, (u = v ∨ G.adj u v) ∧ y ∉ closedOutPt H u := by
        by_contra hall
        push Not at hall
        exact hy_notR (mem_galoisResidualSet.2 hall)
      rcases hexu with ⟨u, huv, hy_notHu⟩
      have huv_adj : G.adj u v := by
        rcases huv with rfl | hguv
        · exact (hy_notHu (mem_closedOutPt.2 (Or.inr hvy))).elim
        · exact hguv
      have hyu_ne : y ≠ u := fun heq => hy_notHu (heq ▸ self_mem_closedOutPt H u)
      have hyu : H.adj y u := by
        rcases hT.2 y u hyu_ne with h1 | h2
        · exact h1
        · exact (hy_notHu (mem_closedOutPt.2 (Or.inr h2))).elim
      have hv_notHy : v ∉ closedOutPt H y := by
        intro hvHy
        rcases mem_closedOutPt.1 hvHy with rfl | hyv'
        · exact hvy_ne rfl
        · exact hyv hyv'
      exact mem_outBoundary.2 ⟨hv_notHy, ⟨u, mem_closedOutPt.2 (Or.inr hyu), huv_adj⟩⟩
  have hRp_or : IsOriented (galoisResidualExpand G H) :=
    (galoisResidual_expand_isOriented ⟨hsub, hT.1⟩).2
  have hf_inj : Set.InjOn f BR := by
    rintro ⟨v₁, y₁⟩ hp₁ ⟨v₂, y₂⟩ hp₂ hfeq
    have hBR_adj : ∀ p ∈ BR, (galoisResidualExpand G H).adj p.1 p.2 := by
      rintro ⟨v, y⟩ hp
      have hyR : y ∈ outBoundary G (galoisResidualSet G H v) := (Finset.mem_filter.1 hp).2
      have hvy_ne : v ≠ y := fun heq =>
        (mem_outBoundary.1 hyR).1 (heq ▸ self_mem_galoisResidualSet hsub v)
      exact ⟨hvy_ne, by rw [expandKSet, reachBall_one_eq_closedOut]; exact (Finset.mem_sdiff.1 hyR).1⟩
    by_cases h1 : H.adj y₁ v₁ <;> by_cases h2 : H.adj y₂ v₂
    · simpa [f, h1, h2] using hfeq
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at hfeq
      rcases hfeq with ⟨rfl, rfl⟩
      exact (hRp_or v₁ y₁ (hBR_adj _ hp₁) (hBR_adj _ hp₂)).elim
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at hfeq
      rcases hfeq with ⟨rfl, rfl⟩
      exact (hRp_or y₁ v₁ (hBR_adj _ hp₂) (hBR_adj _ hp₁)).elim
    · simp only [f, h1, h2, ↓reduceIte, Prod.mk.injEq] at hfeq
      rcases hfeq with ⟨rfl, rfl⟩
      rfl
  have hf_wt : ∀ p ∈ BR, w p.1 * w p.2 = w (f p).1 * w (f p).2 := by
    rintro ⟨v, y⟩ _
    by_cases h : H.adj y v
    · simp [f, h]
    · simp [f, h, mul_comm]
  calc ∑ p ∈ BR, w p.1 * w p.2
      = ∑ p ∈ BR, w (f p).1 * w (f p).2 := Finset.sum_congr rfl hf_wt
    _ = ∑ q ∈ BR.image f, w q.1 * w q.2 :=
        (Finset.sum_image (f := fun q : V × V => w q.1 * w q.2) hf_inj).symm
    _ ≤ ∑ q ∈ BH, w q.1 * w q.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro q hq
        rcases Finset.mem_image.1 hq with ⟨p, hp, rfl⟩
        exact hf_mem p hp

/-- Unweighted tournament base case (`Lemma 2` of `arXiv:2611.32872`). -/
theorem residual_le_of_tournament {G H : Digraph V} (hsub : Subdigraph G H) (hT : IsTournament H) :
    totalExpansion G (galoisResidualSet G H) ≤ totalExpansion G (closedOutPt H) := by
  simpa only [← weightedTotalExpansion_ones] using
    weighted_residual_le_of_tournament (fun _ => 1) hsub hT

/-! ### `weightLift` Helper for Weighted Hall Transport -/

private def weightLift (w : V → ℕ) (A : Finset V) : Finset (V × ℕ) :=
  A.biUnion fun x => (Finset.range (w x)).image fun i => (x, i)

omit [Fintype V] in
private lemma mem_weightLift {w : V → ℕ} {A : Finset V} {p : V × ℕ} :
    p ∈ weightLift w A ↔ p.1 ∈ A ∧ p.2 < w p.1 := by
  rcases p with ⟨x, i⟩
  simp only [weightLift, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, j, hj, rfl, rfl⟩
    exact ⟨ha, hj⟩
  · rintro ⟨hx, hi⟩
    exact ⟨x, hx, i, hi, rfl, rfl⟩

omit [Fintype V] in
private lemma card_weightLift (w : V → ℕ) (A : Finset V) :
    (weightLift w A).card = ∑ x ∈ A, w x := by
  rw [weightLift, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.1 hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hp2 with ⟨j, _, hj⟩
    exact hxy (Prod.mk.inj hj).1.symm

omit [Fintype V] in
private lemma sum_weightLift (w : V → ℕ) (A : Finset V) (f : V → ℕ) :
    ∑ p ∈ weightLift w A, f p.1 = ∑ x ∈ A, w x * f x := by
  rw [weightLift, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image (f := fun p : V × ℕ => f p.1) (fun a _ b _ h => (Prod.mk.inj h).2)]
    simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.1 hp1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.1 hp2 with ⟨j, _, hj⟩
    exact hxy (Prod.mk.inj hj).1.symm

/-- Number of ordered non-adjacent distinct pairs in `H`. -/
private noncomputable def nonAdjCount (H : Digraph V) : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ H.adj p.1 p.2 ∧ ¬ H.adj p.2 p.1).card

/-- Interval monotonicity claim for weighted boundaries: for any `b_w`-saturated `H` and any
oriented extension `H' ⊇ H`, every `T` with `R_x ⊆ T ⊆ R'_x` satisfies `b_w(R_x) ≤ b_w(T)`. -/
private lemma weightedExpansion_galoisResidual_le_of_between {G H H' : Digraph V} {w : V → ℕ}
    (hH : IsWeightedSaturated G w H) (hH' : IsExtension G H') (hHH' : Subdigraph H H')
    (x : V) {T₀ : Finset V}
    (hlo : galoisResidualSet G H x ⊆ T₀) (hhi : T₀ ⊆ galoisResidualSet G H' x) :
    weightedExpansion G w (galoisResidualSet G H x) ≤ weightedExpansion G w T₀ := by
  let ivl : Finset (Finset V) :=
    (galoisResidualSet G H' x).powerset.filter fun T => galoisResidualSet G H x ⊆ T
  have hT₀_mem : T₀ ∈ ivl := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hhi, hlo⟩
  obtain ⟨T₁, hT₁_mem, hT₁_min⟩ := ivl.exists_min_image (weightedExpansion G w) ⟨T₀, hT₀_mem⟩
  let mins : Finset (Finset V) :=
    ivl.filter fun T => weightedExpansion G w T = weightedExpansion G w T₁
  have hT₁_mins : T₁ ∈ mins := Finset.mem_filter.2 ⟨hT₁_mem, rfl⟩
  obtain ⟨T, hT_mins, hT_card_min⟩ := mins.exists_min_image Finset.card ⟨T₁, hT₁_mins⟩
  have hT_ivl : T ∈ ivl := (Finset.mem_filter.1 hT_mins).1
  have hT_val : weightedExpansion G w T = weightedExpansion G w T₁ := (Finset.mem_filter.1 hT_mins).2
  have hT_sub_R' : T ⊆ galoisResidualSet G H' x :=
    Finset.mem_powerset.1 (Finset.mem_filter.1 hT_ivl).1
  have hR_sub_T : galoisResidualSet G H x ⊆ T := (Finset.mem_filter.1 hT_ivl).2
  have hT_sub_R : T ⊆ galoisResidualSet G H x := by
    intro a haT
    rw [mem_galoisResidualSet]
    intro y hy
    have hT_sub_H'y : T ⊆ closedOutPt H' y := fun b hb =>
      (mem_galoisResidualSet.1 (hT_sub_R' hb)) y hy
    have hvalid : ∀ b ∈ T ∪ closedOutPt H y, ¬ H.adj b y := by
      intro b hb hby
      rcases Finset.mem_union.1 hb with hbT | hbHy
      · rcases mem_closedOutPt.1 (hT_sub_H'y hbT) with rfl | hyb
        · exact H.loopless b hby
        · exact hH'.2 y b hyb (hHH' b y hby)
      · rcases mem_closedOutPt.1 hbHy with rfl | hyb
        · exact H.loopless b hby
        · exact hH.1.2 y b hyb hby
    have hsat_y : weightedExpansion G w (closedOutPt H y) ≤
        weightedExpansion G w (T ∪ closedOutPt H y) :=
      hH.2 y (T ∪ closedOutPt H y) Finset.subset_union_right hvalid
    have hsubm := weightedExpansion_submodular G w T (closedOutPt H y)
    have hinter_le : weightedExpansion G w (T ∩ closedOutPt H y) ≤ weightedExpansion G w T := by
      omega
    have hinter_ivl : T ∩ closedOutPt H y ∈ ivl := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.inter_subset_left.trans hT_sub_R'), Finset.subset_inter hR_sub_T ?_⟩
      intro b hbR
      exact (mem_galoisResidualSet.1 hbR) y hy
    have hinter_ge : weightedExpansion G w T ≤ weightedExpansion G w (T ∩ closedOutPt H y) := by
      rw [hT_val]
      exact hT₁_min _ hinter_ivl
    have hinter_mins : T ∩ closedOutPt H y ∈ mins :=
      Finset.mem_filter.2 ⟨hinter_ivl, by omega⟩
    have hcard_le : T.card ≤ (T ∩ closedOutPt H y).card := hT_card_min _ hinter_mins
    have heq_inter : T ∩ closedOutPt H y = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
    have ha_in : a ∈ T ∩ closedOutPt H y := by rwa [heq_inter]
    exact (Finset.mem_inter.1 ha_in).2
  have hTeq : T = galoisResidualSet G H x := Finset.Subset.antisymm hT_sub_R hR_sub_T
  rw [← hTeq, hT_val]
  exact hT₁_min T₀ hT₀_mem

/-- **Full Weighted Saturation-Contraction Theorem (Brand-New Weighted Generalization of
`arXiv:2611.32872` Theorem 1):**
For EVERY vertex weight `w : V → ℕ` (allowing zeros) and EVERY `b_w`-saturated oriented extension
`H ⊇ G`, the symmetric pair-energy potential satisfies `Φ_w(G \ H) ≤ Φ_w(H)`. -/
theorem weighted_residual_le_of_saturated {G H : Digraph V} (w : V → ℕ)
    (hH : IsWeightedSaturated G w H) :
    weightedTotalExpansion G w (galoisResidualSet G H) ≤
      weightedTotalExpansion G w (closedOutPt H) := by
  induction hm : nonAdjCount H using Nat.strong_induction_on generalizing H with
  | _ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hT : IsTournament H := by
        refine ⟨hH.1.2, fun u v huv => ?_⟩
        by_contra hnone
        push Not at hnone
        have hpos : 0 < nonAdjCount H := Finset.card_pos.2
          ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hnone.1, hnone.2⟩⟩
        omega
      exact weighted_residual_le_of_tournament w hH.1.1 hT
    · have hnonempty : (Finset.univ.filter fun p : V × V =>
          p.1 ≠ p.2 ∧ ¬ H.adj p.1 p.2 ∧ ¬ H.adj p.2 p.1).Nonempty :=
        Finset.card_pos.1 (by rw [← nonAdjCount, hm]; omega)
      obtain ⟨⟨z, u₀⟩, hzu₀⟩ := hnonempty
      have hzu₀' := (Finset.mem_filter.1 hzu₀).2
      let U : Finset V := Finset.univ.filter fun u => u ≠ z ∧ ¬ H.adj z u ∧ ¬ H.adj u z
      have hu₀U : u₀ ∈ U := Finset.mem_filter.2 ⟨Finset.mem_univ _, hzu₀'.1.symm, hzu₀'.2.1, hzu₀'.2.2⟩
      -- Family of extensions `H' ⊇ H` fixing `H'_v = H_v` for `v ∉ U` and adding `u → z` for `u ∈ U`
      let feasibleArcs : Finset (Finset (V × V)) :=
        (Finset.univ : Finset (V × V)).powerset.filter fun A =>
          IsExtension G (ofArcs A) ∧ Subdigraph H (ofArcs A) ∧
          (∀ v : V, v ∉ U → closedOutPt (ofArcs A) v = closedOutPt H v) ∧
          (∀ u ∈ U, z ∈ closedOutPt (ofArcs A) u)
      let baseArcs : Finset (V × V) := arcSet H ∪ U.image (fun u => (u, z))
      have hbase_mem : baseArcs ∈ feasibleArcs := by
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
        · have hsubH : Subdigraph H (ofArcs baseArcs) := fun x y hxy =>
            ⟨fun heq => H.loopless x (heq ▸ hxy),
              Finset.mem_union_left _ (mem_arcSet.2 hxy)⟩
          refine ⟨subdigraph_trans hH.1.1 hsubH, ?_⟩
          intro x y hxy hyx
          rcases Finset.mem_union.1 hxy.2 with hxyH | hxyU <;>
            rcases Finset.mem_union.1 hyx.2 with hyxH | hyxU
          · exact hH.1.2 x y (mem_arcSet.1 hxyH) (mem_arcSet.1 hyxH)
          · rcases Finset.mem_image.1 hyxU with ⟨u, huU, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.1 huU).2.2.1 (mem_arcSet.1 hxyH)
          · rcases Finset.mem_image.1 hxyU with ⟨u, huU, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact (Finset.mem_filter.1 huU).2.2.1 (mem_arcSet.1 hyxH)
          · rcases Finset.mem_image.1 hxyU with ⟨u₁, hu₁, heq₁⟩
            rcases Finset.mem_image.1 hyxU with ⟨u₂, _, heq₂⟩
            rcases Prod.mk.inj heq₁ with ⟨rfl, rfl⟩
            rcases Prod.mk.inj heq₂ with ⟨_, hzu₁⟩
            exact (Finset.mem_filter.1 hu₁).2.1 hzu₁.symm
        · intro x y hxy
          exact ⟨fun heq => H.loopless x (heq ▸ hxy), Finset.mem_union_left _ (mem_arcSet.2 hxy)⟩
        · intro v hvU
          ext y
          simp only [mem_closedOutPt, ofArcs, baseArcs, Finset.mem_union, mem_arcSet,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro (rfl | ⟨_, hvy | ⟨u, huU, rfl, rfl⟩⟩)
            · exact Or.inl rfl
            · exact Or.inr hvy
            · exact (hvU huU).elim
          · rintro (rfl | hvy)
            · exact Or.inl rfl
            · exact Or.inr ⟨fun heq => H.loopless v (heq ▸ hvy), Or.inl hvy⟩
        · intro u huU
          exact mem_closedOutPt.2 (Or.inr ⟨(Finset.mem_filter.1 huU).2.1,
            Finset.mem_union_right _ (Finset.mem_image.2 ⟨u, huU, rfl⟩)⟩)
      -- Minimize the unweighted sum `Ψ_w(H') = ∑ v, b_w(H'_v)` so `H'` is `b_w`-saturated everywhere!
      let psi : Finset (V × V) → ℕ := fun A => ∑ v : V, weightedExpansion G w (closedOutPt (ofArcs A) v)
      obtain ⟨A', hA'_mem, hA'_min⟩ := feasibleArcs.exists_min_image psi ⟨baseArcs, hbase_mem⟩
      let H' : Digraph V := ofArcs A'
      have hA'_props := (Finset.mem_filter.1 hA'_mem).2
      have hH'_ext : IsExtension G H' := hA'_props.1
      have hHH' : Subdigraph H H' := hA'_props.2.1
      have hH'_fix : ∀ v : V, v ∉ U → closedOutPt H' v = closedOutPt H v := hA'_props.2.2.1
      have hH'_z : ∀ u ∈ U, z ∈ closedOutPt H' u := hA'_props.2.2.2
      -- `H'` is `b_w`-saturated at every vertex `v`
      have hH'_sat : IsWeightedSaturated G w H' := by
        refine ⟨hH'_ext, fun v S hsubS horS => ?_⟩
        by_cases hvU : v ∈ U
        · let H'' := replaceOutAt H' v S
          have hrep := isExtension_replaceOutAt hH'_ext hsubS horS
          have hA''_mem : arcSet H'' ∈ feasibleArcs := by
            refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
            · rw [ofArcs_arcSet]; exact hrep.1
            · rw [ofArcs_arcSet]; exact subdigraph_trans hHH' hrep.2
            · intro x hxU
              rw [ofArcs_arcSet]
              have hxv : x ≠ v := fun heq => hxU (heq ▸ hvU)
              rw [closedOutPt_replaceOutAt_ne hxv]
              exact hH'_fix x hxU
            · intro u huU
              rw [ofArcs_arcSet]
              exact closedOutPt_mono hrep.2 u (hH'_z u huU)
          have hpsi_le : psi A' ≤ psi (arcSet H'') := hA'_min _ hA''_mem
          have hpsi_eq : psi (arcSet H'') =
              weightedExpansion G w S +
                ∑ x ∈ Finset.univ.erase v, weightedExpansion G w (closedOutPt H' x) := by
            simp only [psi, ofArcs_arcSet]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
              closedOutPt_replaceOutAt_self (hsubS (self_mem_closedOutPt H' v))]
            congr 1
            exact Finset.sum_congr rfl fun x hx => by
              rw [closedOutPt_replaceOutAt_ne (Finset.ne_of_mem_erase hx)]
          have hpsi_A' : psi A' =
              weightedExpansion G w (closedOutPt H' v) +
                ∑ x ∈ Finset.univ.erase v, weightedExpansion G w (closedOutPt H' x) := by
            simp only [psi]
            exact (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
          omega
        · rw [hH'_fix v hvU] at hsubS ⊢
          exact hH.2 v S hsubS fun y hy hyv => horS y hy (hHH' y v hyv)
      -- Strictly fewer non-adjacent pairs in `H'`
      have hnonAdj_lt : nonAdjCount H' < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro p hp
          have hp' := (Finset.mem_filter.1 hp).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp'.1,
            fun h => hp'.2.1 (hHH' _ _ h), fun h => hp'.2.2 (hHH' _ _ h)⟩
        · intro heq
          have hmem : (z, u₀) ∈ Finset.univ.filter (fun p : V × V =>
              p.1 ≠ p.2 ∧ ¬ H'.adj p.1 p.2 ∧ ¬ H'.adj p.2 p.1) := by
            rw [heq]; exact hzu₀
          have hnu : ¬ H'.adj u₀ z := (Finset.mem_filter.1 hmem).2.2.2
          rcases mem_closedOutPt.1 (hH'_z u₀ hu₀U) with heq' | hadj'
          · exact hzu₀'.1 heq'
          · exact hnu hadj'
      have hIH : weightedTotalExpansion G w (galoisResidualSet G H') ≤
          weightedTotalExpansion G w (closedOutPt H') :=
        ih (nonAdjCount H') hnonAdj_lt hH'_sat rfl
      -- Weighted Hall matching from `weightLift w U` into `weightLift w V`
      let Hz := closedOutPt H z
      let L : Finset (V × ℕ) := weightLift w U
      let nbr : {p : V × ℕ // p ∈ L} → Finset (V × ℕ) :=
        fun p => weightLift w (closedOut G {p.1.1} \ closedOut G Hz)
      have hHall : ∀ X : Finset {p : V × ℕ // p ∈ L}, X.card ≤ (X.biUnion nbr).card := by
        intro X
        let S : Finset V := X.image (fun p => p.1.1)
        have hSU : S ⊆ U := by
          intro u hu
          rcases Finset.mem_image.1 hu with ⟨p, _, rfl⟩
          exact (mem_weightLift.1 p.2).1
        have hX_le : X.card ≤ ∑ u ∈ S, w u := by
          rw [← card_weightLift]
          have hsub : X.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ weightLift w S := by
            intro q hq
            rcases Finset.mem_map.1 hq with ⟨p, hpX, rfl⟩
            exact mem_weightLift.2 ⟨Finset.mem_image.2 ⟨p, hpX, rfl⟩, (mem_weightLift.1 p.2).2⟩
          simpa only [Finset.card_map] using Finset.card_le_card hsub
        have hbiU_eq : X.biUnion nbr = weightLift w (closedOut G S \ closedOut G Hz) := by
          ext q
          simp only [Finset.mem_biUnion, nbr, mem_weightLift, Finset.mem_sdiff, mem_closedOut,
            Finset.mem_singleton, S, Finset.mem_image]
          constructor
          · rintro ⟨p, hpX, ⟨(hqeq | ⟨x, hx, hxq⟩), hnot⟩, hlt⟩
            · exact ⟨⟨Or.inl ⟨p, hpX, hqeq.symm⟩, hnot⟩, hlt⟩
            · exact ⟨⟨Or.inr ⟨x, ⟨p, hpX, hx.symm⟩, hxq⟩, hnot⟩, hlt⟩
          · rintro ⟨⟨⟨p, hpX, hpeq⟩ | ⟨x, ⟨p, hpX, hpeq⟩, hxq⟩, hnot⟩, hlt⟩
            · exact ⟨p, hpX, ⟨Or.inl hpeq.symm, hnot⟩, hlt⟩
            · exact ⟨p, hpX, ⟨Or.inr ⟨x, hpeq.symm, hxq⟩, hnot⟩, hlt⟩
        rw [hbiU_eq, card_weightLift]
        have hdisj_SHz : Disjoint S Hz := by
          rw [Finset.disjoint_left]
          intro u huS huHz
          have huU := (Finset.mem_filter.1 (hSU huS)).2
          rcases mem_closedOutPt.1 huHz with rfl | hzu
          · exact huU.1 rfl
          · exact huU.2.1 hzu
        have hvalid_z : ∀ y ∈ Hz ∪ S, ¬ H.adj y z := by
          intro y hy hyz
          rcases Finset.mem_union.1 hy with hyHz | hyS
          · rcases mem_closedOutPt.1 hyHz with rfl | hzy
            · exact H.loopless y hyz
            · exact hH.1.2 z y hzy hyz
          · exact (Finset.mem_filter.1 (hSU hyS)).2.2.2 hyz
        have hsat_z : weightedExpansion G w Hz ≤ weightedExpansion G w (Hz ∪ S) :=
          hH.2 z (Hz ∪ S) Finset.subset_union_left hvalid_z
        have hcl_part : closedOut G Hz ∪ (closedOut G S \ closedOut G Hz) = closedOut G (Hz ∪ S) := by
          rw [closedOut_union, Finset.union_sdiff_self_eq_union]
        have hsum_cl : (∑ y ∈ closedOut G Hz, w y) +
            (∑ y ∈ closedOut G S \ closedOut G Hz, w y) = ∑ y ∈ closedOut G (Hz ∪ S), w y := by
          rw [← Finset.sum_union disjoint_sdiff_self_right, hcl_part]
        rw [sum_closedOut_eq_add_weightedExpansion, sum_closedOut_eq_add_weightedExpansion,
          Finset.sum_union hdisj_SHz.symm] at hsum_cl
        omega
      obtain ⟨matchFn, hmatch_inj, hmatch_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).1 hHall
      -- Pointwise transport inequality for every matched pair `p = (u, i) ↦ (x, j)`
      have hpair_bound : ∀ p : {p : V × ℕ // p ∈ L},
          weightedExpansion G w (closedOutPt H' p.1.1) - weightedExpansion G w (closedOutPt H p.1.1) ≤
            weightedExpansion G w (galoisResidualSet G H' (matchFn p).1) -
              weightedExpansion G w (galoisResidualSet G H (matchFn p).1) := by
        intro p
        set u := p.1.1
        set x := (matchFn p).1
        have huU : u ∈ U := (mem_weightLift.1 p.2).1
        have hx_in : x ∈ closedOut G {u} \ closedOut G Hz := (mem_weightLift.1 (hmatch_mem p)).1
        have hx_cl_u : x ∈ closedOut G {u} := (Finset.mem_sdiff.1 hx_in).1
        have hx_not_Hz : x ∉ closedOut G Hz := (Finset.mem_sdiff.1 hx_in).2
        have hux : u = x ∨ G.adj u x := by
          rcases mem_closedOut.1 hx_cl_u with h1 | ⟨a, ha, hax⟩
          · exact Or.inl (Finset.mem_singleton.1 h1).symm
          · exact Or.inr ((Finset.mem_singleton.1 ha) ▸ hax)
        have hz_R'x : z ∈ galoisResidualSet G H' x := by
          rw [mem_galoisResidualSet]
          intro y hy
          have hy_not_Hz : y ∉ Hz := by
            intro hyHz
            apply hx_not_Hz
            rcases hy with rfl | hyx
            · exact subset_closedOut G Hz hyHz
            · exact mem_closedOut.2 (Or.inr ⟨y, hyHz, hyx⟩)
          have hyz_ne : y ≠ z := fun heq => hy_not_Hz (heq ▸ self_mem_closedOutPt H z)
          have hnot_zy : ¬ H.adj z y := fun hzy => hy_not_Hz (mem_closedOutPt.2 (Or.inr hzy))
          by_cases hyz : H.adj y z
          · exact mem_closedOutPt.2 (Or.inr (hHH' y z hyz))
          · exact hH'_z y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyz_ne, hnot_zy, hyz⟩)
        have hRx_Hu : galoisResidualSet G H x ⊆ closedOutPt H u := fun a ha =>
          (mem_galoisResidualSet.1 ha) u hux
        have hR'x_H'u : galoisResidualSet G H' x ⊆ closedOutPt H' u := fun a ha =>
          (mem_galoisResidualSet.1 ha) u hux
        have hclaim : weightedExpansion G w (galoisResidualSet G H x) ≤
            weightedExpansion G w (galoisResidualSet G H' x ∩ closedOutPt H u) :=
          weightedExpansion_galoisResidual_le_of_between hH hH'_ext hHH' x
            (Finset.subset_inter (galoisResidualSet_mono hHH' x) hRx_Hu)
            Finset.inter_subset_left
        -- Minimality of `H'` at `u`: replacing `H'_u` by `H_u ∪ R'_x` stays in `feasibleArcs`
        have hmin_u : weightedExpansion G w (closedOutPt H' u) ≤
            weightedExpansion G w (closedOutPt H u ∪ galoisResidualSet G H' x) := by
          let S_u := closedOutPt H u ∪ galoisResidualSet G H' x
          have hSu_sub : S_u ⊆ closedOutPt H' u :=
            Finset.union_subset (closedOutPt_mono hHH' u) hR'x_H'u
          let Hstar := replaceOutAt H' u S_u
          have hHstar_sub_H' : Subdigraph Hstar H' := by
            intro a b hab
            by_cases ha : a = u
            · subst ha
              simp only [Hstar, replaceOutAt, ↓reduceIte] at hab
              rcases mem_closedOutPt.1 (hSu_sub hab.2) with hba | h_adj
              · exact (hab.1 hba).elim
              · exact h_adj
            · simpa [Hstar, replaceOutAt, ha] using hab
          have hH_sub_Hstar : Subdigraph H Hstar := by
            intro a b hab
            by_cases ha : a = u
            · subst ha
              simp only [Hstar, replaceOutAt, ↓reduceIte]
              exact ⟨fun heq => H.loopless u (heq ▸ hab),
                Finset.mem_union_left _ (mem_closedOutPt.2 (Or.inr hab))⟩
            · simp only [Hstar, replaceOutAt, ha, ↓reduceIte]
              exact hHH' a b hab
          have hHstar_mem : arcSet Hstar ∈ feasibleArcs := by
            refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩
            · rw [ofArcs_arcSet]
              exact ⟨subdigraph_trans hH.1.1 hH_sub_Hstar, isOriented_mono hHstar_sub_H' hH'_ext.2⟩
            · rw [ofArcs_arcSet]; exact hH_sub_Hstar
            · intro v hvU
              rw [ofArcs_arcSet]
              have hvu : v ≠ u := fun heq => hvU (heq ▸ huU)
              rw [closedOutPt_replaceOutAt_ne hvu]
              exact hH'_fix v hvU
            · intro v hvU
              rw [ofArcs_arcSet]
              by_cases hvu : v = u
              · subst hvu
                rw [closedOutPt_replaceOutAt_self
                  (Finset.mem_union_left _ (self_mem_closedOutPt H u))]
                exact Finset.mem_union_right _ hz_R'x
              · rw [closedOutPt_replaceOutAt_ne hvu]
                exact hH'_z v hvU
          have hpsi_le : psi A' ≤ psi (arcSet Hstar) := hA'_min _ hHstar_mem
          have hpsi_star : psi (arcSet Hstar) =
              weightedExpansion G w S_u +
                ∑ v ∈ Finset.univ.erase u, weightedExpansion G w (closedOutPt H' v) := by
            simp only [psi, ofArcs_arcSet]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
              closedOutPt_replaceOutAt_self (Finset.mem_union_left _ (self_mem_closedOutPt H u))]
            congr 1
            exact Finset.sum_congr rfl fun v hv => by
              rw [closedOutPt_replaceOutAt_ne (Finset.ne_of_mem_erase hv)]
          have hpsi_A' : psi A' =
              weightedExpansion G w (closedOutPt H' u) +
                ∑ v ∈ Finset.univ.erase u, weightedExpansion G w (closedOutPt H' v) := by
            simp only [psi]
            exact (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
          dsimp only [S_u] at hpsi_star
          omega
        have hsubm := weightedExpansion_submodular G w (galoisResidualSet G H' x) (closedOutPt H u)
        rw [Finset.union_comm] at hsubm
        have hR_le : weightedExpansion G w (galoisResidualSet G H x) ≤
            weightedExpansion G w (galoisResidualSet G H' x) :=
          weightedExpansion_galoisResidual_le_of_between hH hH'_ext hHH' x
            (galoisResidualSet_mono hHH' x) (Finset.Subset.refl _)
        have hH_le : weightedExpansion G w (closedOutPt H u) ≤
            weightedExpansion G w (closedOutPt H' u) :=
          hH.2 u (closedOutPt H' u) (closedOutPt_mono hHH' u) fun y hy hyu => by
            rcases mem_closedOutPt.1 hy with rfl | huy
            · exact H.loopless u hyu
            · exact hH'_ext.2 u y huy (hHH' y u hyu)
        omega
      -- Sum pointwise transport over `weightLift w U` into `weightLift w Finset.univ`
      have hH_mono_v : ∀ v : V,
          weightedExpansion G w (closedOutPt H v) ≤ weightedExpansion G w (closedOutPt H' v) :=
        fun v => hH.2 v (closedOutPt H' v) (closedOutPt_mono hHH' v) fun y hy hyv => by
          rcases mem_closedOutPt.1 hy with hyv' | hvy
          · exact H.loopless v (hyv' ▸ hyv)
          · exact hH'_ext.2 v y hvy (hHH' y v hyv)
      have hR_mono_x : ∀ x : V,
          weightedExpansion G w (galoisResidualSet G H x) ≤
            weightedExpansion G w (galoisResidualSet G H' x) :=
        fun x => weightedExpansion_galoisResidual_le_of_between hH hH'_ext hHH' x
          (galoisResidualSet_mono hHH' x) (Finset.Subset.refl _)
      have hdiff_H : weightedTotalExpansion G w (closedOutPt H') =
          weightedTotalExpansion G w (closedOutPt H) +
            ∑ u ∈ U, w u * (weightedExpansion G w (closedOutPt H' u) -
              weightedExpansion G w (closedOutPt H u)) := by
        simp only [weightedTotalExpansion]
        have hsplit : ∀ v : V,
            w v * weightedExpansion G w (closedOutPt H' v) =
              w v * weightedExpansion G w (closedOutPt H v) +
                if v ∈ U then
                  w v * (weightedExpansion G w (closedOutPt H' v) -
                    weightedExpansion G w (closedOutPt H v))
                else 0 := by
          intro v
          by_cases hv : v ∈ U
          · simp only [hv, ↓reduceIte]
            have hle := hH_mono_v v
            rw [← Nat.mul_add, Nat.add_sub_of_le hle]
          · simp only [hv, ↓reduceIte, add_zero, hH'_fix v hv]
        rw [Finset.sum_congr rfl (fun v _ => hsplit v), Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp
      have hdiff_R : weightedTotalExpansion G w (galoisResidualSet G H') =
          weightedTotalExpansion G w (galoisResidualSet G H) +
            ∑ x : V, w x * (weightedExpansion G w (galoisResidualSet G H' x) -
              weightedExpansion G w (galoisResidualSet G H x)) := by
        simp only [weightedTotalExpansion]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Nat.mul_add, Nat.add_sub_of_le (hR_mono_x x)]
      have hsum_transport :
          ∑ u ∈ U, w u * (weightedExpansion G w (closedOutPt H' u) -
            weightedExpansion G w (closedOutPt H u)) ≤
          ∑ x : V, w x * (weightedExpansion G w (galoisResidualSet G H' x) -
            weightedExpansion G w (galoisResidualSet G H x)) := by
        rw [← sum_weightLift w U, ← sum_weightLift w Finset.univ]
        let gH : V × ℕ → ℕ := fun p =>
          weightedExpansion G w (closedOutPt H' p.1) - weightedExpansion G w (closedOutPt H p.1)
        let gR : V × ℕ → ℕ := fun q =>
          weightedExpansion G w (galoisResidualSet G H' q.1) -
            weightedExpansion G w (galoisResidualSet G H q.1)
        change ∑ p ∈ L, gH p ≤ ∑ q ∈ weightLift w Finset.univ, gR q
        calc ∑ p ∈ L, gH p
            = ∑ p : {p : V × ℕ // p ∈ L}, gH p.1 := (Finset.sum_coe_sort L gH).symm
          _ ≤ ∑ p : {p : V × ℕ // p ∈ L}, gR (matchFn p) :=
              Finset.sum_le_sum fun p _ => hpair_bound p
          _ = ∑ q ∈ Finset.univ.image matchFn, gR q :=
              (Finset.sum_image (fun a _ b _ h => hmatch_inj h)).symm
          _ ≤ ∑ q ∈ weightLift w Finset.univ, gR q := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro q hq
              rcases Finset.mem_image.1 hq with ⟨p, _, rfl⟩
              exact mem_weightLift.2 ⟨Finset.mem_univ _, (mem_weightLift.1 (hmatch_mem p)).2⟩
      omega

/-- Unweighted saturation-contraction theorem (`Theorem 1` of `arXiv:2611.32872`). -/
theorem residual_le_of_saturated {G H : Digraph V} (hH : IsSaturated G H) :
    totalExpansion G (galoisResidualSet G H) ≤ totalExpansion G (closedOutPt H) := by
  simpa only [← weightedTotalExpansion_ones] using
    weighted_residual_le_of_saturated (fun _ => 1)
      ((isSaturated_iff_isWeightedSaturated_ones G H).1 hH)

/-- **Weighted Set-Expansion Core Theorem (Positive Indegree):**
Every nonempty oriented graph `G` with positive indegree and every vertex weight `w : V → ℕ`
admits a nonempty proper subset `X ⊆ V` with `b_w(X^+) ≥ b_w(X)`. -/
theorem exists_weighted_expanding_subset_of_posIndeg [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) (hind : ∀ v : V, ∃ u : V, G.adj u v) (w : V → ℕ) :
    ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧
      weightedExpansion G w X ≤ weightedExpansion G w (closedOut G X) := by
  by_contra hcontra
  push Not at hcontra
  let M : ℕ := Fintype.card V + 1
  let w' : V → ℕ := fun v => M * w v + 1
  have hw'_pos : ∀ v : V, 0 < w' v := fun v => by simp [w']
  have hstrict' : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      weightedExpansion G w' (closedOut G X) < weightedExpansion G w' X := by
    intro X hXne hXprop
    have hlt := hcontra X hXne hXprop
    have hexp : ∀ A : Finset V,
        weightedExpansion G w' A = M * weightedExpansion G w A + expansion G A := by
      intro A
      simp only [weightedExpansion, expansion, w', Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [hexp, hexp]
    have hcard_le : expansion G (closedOut G X) ≤ Fintype.card V :=
      (Finset.card_le_univ _).trans (le_refl _)
    have h1 : M * weightedExpansion G w (closedOut G X) + M ≤ M * weightedExpansion G w X := by
      have : weightedExpansion G w (closedOut G X) + 1 ≤ weightedExpansion G w X := hlt
      calc M * weightedExpansion G w (closedOut G X) + M
          = M * (weightedExpansion G w (closedOut G X) + 1) := by ring
        _ ≤ M * weightedExpansion G w X := Nat.mul_le_mul_left M this
    omega
  -- Pick `H` minimizing `Φ_{w'}(H)` among all oriented extensions of `G`
  let exts : Finset (Finset (V × V)) :=
    (Finset.univ : Finset (V × V)).powerset.filter fun A => IsExtension G (ofArcs A)
  have hG_mem : arcSet G ∈ exts := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    rw [ofArcs_arcSet]
    exact ⟨subdigraph_refl G, hG⟩
  obtain ⟨A, hA_mem, hA_min⟩ :=
    exts.exists_min_image (fun A => weightedTotalExpansion G w' (closedOutPt (ofArcs A)))
      ⟨arcSet G, hG_mem⟩
  let H : Digraph V := ofArcs A
  have hH_ext : IsExtension G H := (Finset.mem_filter.1 hA_mem).2
  have hH_sat : IsWeightedSaturated G w' H := by
    refine ⟨hH_ext, fun v S hsubS horS => ?_⟩
    let Hrep := replaceOutAt H v S
    have hrep := isExtension_replaceOutAt hH_ext hsubS horS
    have hmem : arcSet Hrep ∈ exts := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
      rw [ofArcs_arcSet]; exact hrep.1
    have hle : weightedTotalExpansion G w' (closedOutPt H) ≤
        weightedTotalExpansion G w' (closedOutPt Hrep) := by
      have := hA_min (arcSet Hrep) hmem
      simpa only [ofArcs_arcSet] using this
    have h1 : weightedTotalExpansion G w' (closedOutPt H) =
        w' v * weightedExpansion G w' (closedOutPt H v) +
          ∑ x ∈ Finset.univ.erase v, w' x * weightedExpansion G w' (closedOutPt H x) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
    have h2 : weightedTotalExpansion G w' (closedOutPt Hrep) =
        w' v * weightedExpansion G w' S +
          ∑ x ∈ Finset.univ.erase v, w' x * weightedExpansion G w' (closedOutPt H x) := by
      rw [weightedTotalExpansion, ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
        closedOutPt_replaceOutAt_self (hsubS (self_mem_closedOutPt H v))]
      congr 1
      exact Finset.sum_congr rfl fun x hx => by
        rw [closedOutPt_replaceOutAt_ne (Finset.ne_of_mem_erase hx)]
    have hmul : w' v * weightedExpansion G w' (closedOutPt H v) ≤
        w' v * weightedExpansion G w' S := by omega
    exact Nat.le_of_mul_le_mul_left hmul (hw'_pos v)
  have hres_le : weightedTotalExpansion G w' (galoisResidualSet G H) ≤
      weightedTotalExpansion G w' (closedOutPt H) :=
    weighted_residual_le_of_saturated w' hH_sat
  let Rp := galoisResidualExpand G H
  have hRp_ext : IsExtension G Rp := galoisResidual_expand_isOriented hH_ext
  have hRp_mem : arcSet Rp ∈ exts := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩
    rw [ofArcs_arcSet]; exact hRp_ext
  have hRp_ge : weightedTotalExpansion G w' (closedOutPt H) ≤
      weightedTotalExpansion G w' (closedOutPt Rp) := by
    have := hA_min (arcSet Rp) hRp_mem
    rwa [ofArcs_arcSet] at this
  have hRp_lt : weightedTotalExpansion G w' (closedOutPt Rp) <
      weightedTotalExpansion G w' (galoisResidualSet G H) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro v _
    rw [closedOutPt_galoisResidualExpand hH_ext.1 v]
    have hRne : (galoisResidualSet G H v).Nonempty := ⟨v, self_mem_galoisResidualSet hH_ext.1 v⟩
    have hRprop : galoisResidualSet G H v ≠ Finset.univ := by
      obtain ⟨u, huv⟩ := hind v
      intro heq
      have hu : u ∈ galoisResidualSet G H v := heq.symm ▸ Finset.mem_univ u
      have huH : u ∈ closedOutPt H v := galoisResidualSet_subset_closedOutPt G H v hu
      rcases mem_closedOutPt.1 huH with rfl | hvu
      · exact G.loopless u huv
      · exact hH_ext.2 u v (hH_ext.1 u v huv) hvu
    exact Nat.mul_lt_mul_of_pos_left (hstrict' _ hRne hRprop) (hw'_pos v)
  omega

/-- **Weighted Set-Expansion Theorem (All Nontrivial Oriented Graphs):**
Every oriented graph on `|V| ≥ 2` vertices and every weight `w : V → ℕ` has a nonempty proper
subset `X ⊆ V` with `b_w(X^+) ≥ b_w(X)`. -/
theorem exists_weighted_expanding_subset {G : Digraph V} (hG : IsOriented G)
    (hcard : 2 ≤ Fintype.card V) (w : V → ℕ) :
    ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧
      weightedExpansion G w X ≤ weightedExpansion G w (closedOut G X) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  by_cases hind : ∀ v : V, ∃ u : V, G.adj u v
  · exact exists_weighted_expanding_subset_of_posIndeg hG hind w
  · push Not at hind
    obtain ⟨v₀, hv₀⟩ := hind
    by_cases hout : ∃ u : V, G.adj v₀ u
    · -- `X = V \ {v₀}` is nonempty proper; since `v₀` has no in-neighbors, `X^+ = X` so `b_w(X) = 0`!
      let X : Finset V := Finset.univ.erase v₀
      obtain ⟨u, hu⟩ := hout
      have huv₀ : u ≠ v₀ := fun heq => G.loopless u (heq ▸ hu)
      have hXne : X.Nonempty := ⟨u, Finset.mem_erase.2 ⟨huv₀, Finset.mem_univ u⟩⟩
      have hXprop : X ≠ Finset.univ := fun heq => by
        have hv0 : v₀ ∈ X := by rw [heq]; exact Finset.mem_univ v₀
        exact Finset.notMem_erase v₀ Finset.univ hv0
      have hXb : outBoundary G X = ∅ := by
        ext y
        simp only [mem_outBoundary, X, Finset.mem_erase, Finset.mem_univ, and_true,
          not_not, Finset.notMem_empty, iff_false, not_and]
        rintro rfl ⟨x, _, hxv⟩
        exact hv₀ x hxv
      exact ⟨X, hXne, hXprop, by simp [weightedExpansion, hXb]⟩
    · -- `v₀` is isolated/sink: `X = {v₀}` is nonempty proper and `b_w({v₀}) = 0`!
      push Not at hout
      have hprop : ({v₀} : Finset V) ≠ Finset.univ := by
        intro heq
        have hc := congrArg Finset.card heq
        simp only [Finset.card_singleton, Finset.card_univ] at hc
        omega
      have hb : outBoundary G {v₀} = ∅ := by
        ext y
        simp only [mem_outBoundary, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro _ ⟨x, rfl, hxy⟩
        exact hout y hxy
      exact ⟨{v₀}, Finset.singleton_nonempty v₀, hprop, by simp [weightedExpansion, hb]⟩

/-- **Unweighted Set-Expansion Theorem (`arXiv:2611.32872` Abstract):**
Every oriented graph on `|V| ≥ 2` vertices contains a nonempty proper subset `X` with
`b(X^+) ≥ b(X)`. -/
theorem exists_expanding_subset {G : Digraph V} (hG : IsOriented G)
    (hcard : 2 ≤ Fintype.card V) :
    ∃ X : Finset V, X.Nonempty ∧ X ≠ Finset.univ ∧
      expansion G X ≤ expansion G (closedOut G X) := by
  simpa only [← weightedExpansion_ones] using exists_weighted_expanding_subset hG hcard (fun _ => 1)

end SaturationContraction

/-! ## Section 4: All-`q` Weighted Seacrest–DATG `SubsetDeficit` & Shell Contraction -/

section AllQReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices at directed distance `2 ≤ d ≤ q` from `v`: `B_q^+(v) \ B_1^+(v)`. -/
noncomputable def qOutShell (G : Digraph V) (q : ℕ) (v : V) : Finset V :=
  reachBall G q {v} \ closedOutPt G v

/-- `q = 2` shell coincides with `secondOutN G v`. -/
lemma qOutShell_two_eq_secondOutN (G : Digraph V) (v : V) :
    qOutShell G 2 v = secondOutN G v := by
  ext w
  simp only [qOutShell, reachBall_two_eq_closedOut_closedOut, Finset.mem_sdiff,
    mem_closedOut, mem_closedOutPt, mem_secondOutN, Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨(hw | ⟨u, hu, huw⟩), hnot⟩
    · exact (hnot hw).elim
    · have hne : w ≠ v := fun heq => hnot (Or.inl heq)
      have hnv : ¬ G.adj v w := fun hvw => hnot (Or.inr hvw)
      rcases hu with rfl | hvu
      · exact (hnv huw).elim
      · exact ⟨hne, hnv, u, hvu, huw⟩
  · rintro ⟨hne, hnv, u, hvu, huw⟩
    refine ⟨Or.inr ⟨u, Or.inr hvu, huw⟩, ?_⟩
    rintro (rfl | hvw)
    · exact hne rfl
    · exact hnv hvw

/-- Positive-step reachability image `F_k(X) = {y | ∃ x ∈ X, ∃ m, 1 ≤ m ≤ k ∧ ReachIn G m x y}`. -/
noncomputable def posReachImage (G : Digraph V) (k : ℕ) (X : Finset V) : Finset V :=
  Finset.univ.filter fun y => ∃ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ ReachIn G m x y

omit [DecidableEq V] in
@[simp]
lemma mem_posReachImage {G : Digraph V} {k : ℕ} {X : Finset V} {y : V} :
    y ∈ posReachImage G k X ↔ ∃ x ∈ X, ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ ReachIn G m x y := by
  simp [posReachImage]

omit [DecidableEq V] in
lemma posReachImage_empty (G : Digraph V) (k : ℕ) : posReachImage G k ∅ = ∅ := by
  ext y; simp

lemma posReachImage_union (G : Digraph V) (k : ℕ) (X Y : Finset V) :
    posReachImage G k (X ∪ Y) = posReachImage G k X ∪ posReachImage G k Y := by
  ext y
  simp only [mem_posReachImage, Finset.mem_union]
  constructor
  · rintro ⟨x, hxX | hxY, m, hm1, hmk, hw⟩
    · exact Or.inl ⟨x, hxX, m, hm1, hmk, hw⟩
    · exact Or.inr ⟨x, hxY, m, hm1, hmk, hw⟩
  · rintro (⟨x, hxX, m, hm1, hmk, hw⟩ | ⟨x, hxY, m, hm1, hmk, hw⟩)
    · exact ⟨x, Or.inl hxX, m, hm1, hmk, hw⟩
    · exact ⟨x, Or.inr hxY, m, hm1, hmk, hw⟩

/-- Real-weighted out-expansion `b_w(X) = ∑_{y ∈ X^+ \ X} w(y)` for real weights `w : V → ℝ`. -/
noncomputable def realWeightedExpansion (G : Digraph V) (w : V → ℝ) (X : Finset V) : ℝ :=
  ∑ y ∈ outBoundary G X, w y

/-- Weighted `q`-step shell-contraction counterexample (`ℕ` weights):
every vertex has `w(B_q^+(v) \ B_1^+(v)) < (q - 1) · w(N_G^+(v))`. -/
def WeightedQCounterexample (G : Digraph V) (q : ℕ) (w : V → ℕ) : Prop :=
  ∀ v : V, ∑ y ∈ qOutShell G q v, w y < (q - 1) * ∑ y ∈ G.outN {v}, w y

/-- Real-weighted `q`-step shell-contraction counterexample (`w : V → ℝ`):
every vertex has `w(B_q^+(v) \ B_1^+(v)) < (q - 1) · w(N_G^+(v))`. -/
def RealWeightedQCounterexample (G : Digraph V) (q : ℕ) (w : V → ℝ) : Prop :=
  ∀ v : V, ∑ y ∈ qOutShell G q v, w y < ((q - 1 : ℕ) : ℝ) * ∑ y ∈ G.outN {v}, w y

/-- Arc-minimality among `QFree(q)` counterexamples on `(V, w)` (`ℕ` weights). -/
def ArcMinimalQ (G : Digraph V) (q : ℕ) (w : V → ℕ) : Prop :=
  ∀ G' : Digraph V, QFree G' q → WeightedQCounterexample G' q w →
    (arcSet G).card ≤ (arcSet G').card

/-- Arc-minimality among `QFree(q)` counterexamples on `(V, w)` (`ℝ` weights). -/
def RealArcMinimalQ (G : Digraph V) (q : ℕ) (w : V → ℝ) : Prop :=
  ∀ G' : Digraph V, QFree G' q → RealWeightedQCounterexample G' q w →
    (arcSet G).card ≤ (arcSet G').card

/-- Every nonempty proper subset has nonempty out-boundary (`G` is strongly connected). -/
def NonemptyBoundary (G : Digraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → (outBoundary G S).Nonempty

/-- Real-weighted boundary submodularity (1-line specialization of
`weighted_closure_boundary_submodular_monoid`). -/
theorem realWeightedExpansion_submodular (G : Digraph V) {w : V → ℝ} (hw : ∀ y : V, 0 ≤ w y)
    (X Y : Finset V) :
    realWeightedExpansion G w (X ∩ Y) + realWeightedExpansion G w (X ∪ Y) ≤
      realWeightedExpansion G w X + realWeightedExpansion G w Y :=
  real_weighted_closure_boundary_submodular (closedOut G) (closedOut_union G) w hw X Y

/-- Real-weighted `k`-step reach-boundary submodularity (1-line specialization of
`weighted_closure_boundary_submodular_monoid`). -/
theorem realWeightedReachBoundary_submodular (G : Digraph V) (k : ℕ) {w : V → ℝ}
    (hw : ∀ y : V, 0 ≤ w y) (X Y : Finset V) :
    (∑ y ∈ reachBall G k (X ∩ Y) \ (X ∩ Y), w y) +
      (∑ y ∈ reachBall G k (X ∪ Y) \ (X ∪ Y), w y) ≤
      (∑ y ∈ reachBall G k X \ X, w y) + (∑ y ∈ reachBall G k Y \ Y, w y) :=
  real_weighted_closure_boundary_submodular (reachBall G k) (reachBall_union G k) w hw X Y

/-- A finite digraph has nonempty out-boundary on every proper nonempty vertex subset if and only
if it is strongly connected. -/
theorem nonemptyBoundary_iff_isStronglyConnected (G : Digraph V) :
    NonemptyBoundary G ↔ G.IsStronglyConnected := by
  constructor
  · intro hbnd
    by_contra hnot
    obtain ⟨C, hCout, hCne, hClt⟩ := G.exists_proper_nonempty_outClosed_of_not_strong hnot
    have hCprop : C ≠ Finset.univ := fun heq => by
      rw [heq, Finset.card_univ] at hClt
      exact lt_irrefl _ hClt
    obtain ⟨y, hy⟩ := hbnd C hCne hCprop
    rcases mem_outBoundary.1 hy with ⟨hyNotC, x, hxC, hxy⟩
    exact hyNotC (hCout x hxC y hxy)
  · intro hstrong S hSne hSprop
    obtain ⟨u, huS⟩ := hSne
    obtain ⟨v, hvNotS⟩ : ∃ v : V, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hSprop (Finset.eq_univ_iff_forall.mpr hall)
    have hstep : ∀ a b : V, G.Reaches a b → a ∈ S → b ∉ S → (outBoundary G S).Nonempty := by
      intro a b hab
      induction hab using Relation.ReflTransGen.head_induction_on with
      | refl => intro ha hb; exact (hb ha).elim
      | @head x y hxy _ ih =>
        intro hx hb
        by_cases hy : y ∈ S
        · exact ih hy hb
        · exact ⟨y, mem_outBoundary.2 ⟨hy, x, hx, hxy⟩⟩
    exact hstep u v (hstrong u v) huS hvNotS

/-- Nonempty out-boundary on every proper nonempty subset implies strong connectivity. -/
theorem isStronglyConnected_of_nonemptyBoundary {G : Digraph V} (hbnd : NonemptyBoundary G) :
    G.IsStronglyConnected :=
  (nonemptyBoundary_iff_isStronglyConnected G).1 hbnd

/-- **Strict Shell Contraction Implies Strong Connectivity (Real Weights):**
If a finite digraph with nonnegative real weights satisfies strict `q`-step shell contraction
`w(S^{+q} \ S^+) < (q - 1) · b_w(S)` on every nonempty proper subset `S ⊆ V`, then every nonempty
proper subset has strictly positive out-boundary, so `G` is strongly connected. -/
theorem strict_contraction_implies_strongly_connected {G : Digraph V} {q : ℕ}
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hcontract : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∑ y ∈ reachBall G q S \ closedOut G S, w y <
        ((q - 1 : ℕ) : ℝ) * realWeightedExpansion G w S) :
    G.IsStronglyConnected := by
  apply isStronglyConnected_of_nonemptyBoundary
  intro S hSne hSprop
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hlt := hcontract S hSne hSprop
  have hexp0 : realWeightedExpansion G w S = 0 := by simp [realWeightedExpansion, hEmpty]
  have hnn : 0 ≤ ∑ y ∈ reachBall G q S \ closedOut G S, w y := Finset.sum_nonneg fun y _ => hw y
  rw [hexp0, mul_zero] at hlt
  linarith

/-- **Strict Shell Contraction Implies Strong Connectivity (`ℕ` Weights):**
Specialization of `strict_contraction_implies_strongly_connected` to natural-number weights. -/
theorem strict_nat_contraction_implies_strongly_connected {G : Digraph V} {q : ℕ}
    {w : V → ℕ}
    (hcontract : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∑ y ∈ reachBall G q S \ closedOut G S, w y < (q - 1) * weightedExpansion G w S) :
    G.IsStronglyConnected := by
  refine strict_contraction_implies_strongly_connected (q := q) (w := fun v => (w v : ℝ))
    (fun v => Nat.cast_nonneg (w v)) fun S hSne hSprop => ?_
  have h := hcontract S hSne hSprop
  have hcast : ((∑ y ∈ reachBall G q S \ closedOut G S, w y : ℕ) : ℝ) <
      (((q - 1) * weightedExpansion G w S : ℕ) : ℝ) := Nat.cast_lt.2 h
  simpa [realWeightedExpansion, weightedExpansion] using hcast

omit [Fintype V] in
/-- Generalized real-weighted greedy subset augmentation (Seacrest, lifted to arbitrary factor `c`
and arbitrary real weights `w : V → ℝ`). -/
theorem strict_real_weighted_deficit_of_augmentation (E : Finset V) (hE : E.Nonempty)
    (w : V → ℝ) (c : ℝ) (g : Finset V → ℝ) (hempty : g ∅ = 0)
    (step : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧ g (T ∪ Q) < g T + c * ∑ x ∈ Q, w x) :
    g E < c * ∑ x ∈ E, w x := by
  let feasible := E.powerset.filter fun T => T = ∅ ∨ g T < c * ∑ x ∈ T, w x
  have hfeasible : feasible.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset E, Or.inl rfl⟩⟩
  obtain ⟨T, hT, hmax⟩ := feasible.exists_max_image Finset.card hfeasible
  have hTE : T ⊆ E := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1
  have hinv : T = ∅ ∨ g T < c * ∑ x ∈ T, w x := (Finset.mem_filter.1 hT).2
  have hgle : g T ≤ c * ∑ x ∈ T, w x := by
    rcases hinv with rfl | hlt
    · simp [hempty]
    · exact le_of_lt hlt
  have heq : T = E := by
    by_contra hne
    obtain ⟨Q, hQne, hQsub, hstep⟩ := step T hTE hne
    have hdisj : Disjoint T Q := Finset.disjoint_left.2 fun v hvT hvQ =>
      (Finset.mem_sdiff.1 (hQsub hvQ)).2 hvT
    have hTQ_sub : T ∪ Q ⊆ E := Finset.union_subset hTE (hQsub.trans Finset.sdiff_subset)
    have hsum_TQ : ∑ x ∈ T ∪ Q, w x = (∑ x ∈ T, w x) + ∑ x ∈ Q, w x :=
      Finset.sum_union hdisj
    have hstrict : g (T ∪ Q) < c * ∑ x ∈ T ∪ Q, w x := by
      rw [hsum_TQ, mul_add]
      linarith
    have hnew : T ∪ Q ∈ feasible :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTQ_sub, Or.inr hstrict⟩
    have hle_card := hmax (T ∪ Q) hnew
    have hcard_TQ : (T ∪ Q).card = T.card + Q.card := Finset.card_union_of_disjoint hdisj
    have hQpos : 0 < Q.card := Finset.card_pos.2 hQne
    omega
  rcases hinv with hT0 | hlt
  · exact (hE.ne_empty (heq.symm.trans hT0)).elim
  · simpa only [heq] using hlt

omit [Fintype V] in
/-- Generalized integer-weighted greedy subset augmentation (specialization of
`strict_real_weighted_deficit_of_augmentation`). -/
theorem strict_weighted_deficit_of_augmentation (E : Finset V) (hE : E.Nonempty)
    (w : V → ℕ) (c : ℕ) (g : Finset V → ℕ) (hempty : g ∅ = 0)
    (step : ∀ T : Finset V, T ⊆ E → T ≠ E →
      ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ E \ T ∧ g (T ∪ Q) < g T + c * ∑ x ∈ Q, w x) :
    g E < c * ∑ x ∈ E, w x := by
  have hreal := strict_real_weighted_deficit_of_augmentation E hE
    (fun x => (w x : ℝ)) (c : ℝ) (fun T => (g T : ℝ)) (by exact_mod_cast hempty)
    (fun T hTE hne => by
      obtain ⟨Q, hQne, hQsub, hlt⟩ := step T hTE hne
      exact ⟨Q, hQne, hQsub, by exact_mod_cast hlt⟩)
  exact_mod_cast hreal

omit [Fintype V] in
private lemma real_sum_add_loss_le_sum_add_gain {w : V → ℝ} (hw : ∀ x : V, 0 ≤ w x)
    (old new loss gain : Finset V) (hloss : loss ⊆ old)
    (hdisj : Disjoint loss new) (hgain : new \ old ⊆ gain) :
    (∑ x ∈ new, w x) + (∑ x ∈ loss, w x) ≤ (∑ x ∈ old, w x) + (∑ x ∈ gain, w x) := by
  have hsub : new ⊆ (old \ loss) ∪ gain := by
    intro x hx
    by_cases hxo : x ∈ old
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxo, fun hxl =>
        Finset.disjoint_left.1 hdisj hxl hx⟩)
    · exact Finset.mem_union_right _ (hgain (Finset.mem_sdiff.2 ⟨hx, hxo⟩))
  have h1 : ∑ x ∈ new, w x ≤ ∑ x ∈ (old \ loss) ∪ gain, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)
  have h2 : ∑ x ∈ (old \ loss) ∪ gain, w x ≤ (∑ x ∈ old \ loss, w x) + (∑ x ∈ gain, w x) := by
    have hui := Finset.sum_union_inter (s₁ := old \ loss) (s₂ := gain) (f := w)
    have hnn : 0 ≤ ∑ x ∈ (old \ loss) ∩ gain, w x := Finset.sum_nonneg fun x _ => hw x
    linarith
  have hpart : (∑ x ∈ old \ loss, w x) + (∑ x ∈ loss, w x) = ∑ x ∈ old, w x := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hloss]
  linarith

omit [Fintype V] in
private lemma real_weighted_image_sdiff_union_balance (F : Finset V → Finset V)
    (hF_union : ∀ A B, F (A ∪ B) = F A ∪ F B) (w : V → ℝ)
    (I T Q : Finset V) (hdisj : Disjoint Q (I ∪ T)) :
    (∑ x ∈ F (T ∪ Q) \ (I ∪ (T ∪ Q)), w x) + (∑ x ∈ Q ∩ F T, w x) =
      (∑ x ∈ F T \ (I ∪ T), w x) + (∑ x ∈ F Q \ (I ∪ T ∪ Q ∪ F T), w x) := by
  let A := F T \ (I ∪ T)
  let C := F Q \ (I ∪ T ∪ Q ∪ F T)
  have hsplit : F (T ∪ Q) \ (I ∪ (T ∪ Q)) = (A \ Q) ∪ C := by
    ext x
    simp only [A, C, hF_union, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hpieces : Disjoint (A \ Q) C := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [A, C, Finset.mem_sdiff, Finset.mem_union] at hx hy
    tauto
  have hinter : A ∩ Q = Q ∩ F T := by
    ext x
    simp only [A, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hxFT, _⟩, hxQ⟩
      exact ⟨hxQ, hxFT⟩
    · rintro ⟨hxQ, hxFT⟩
      exact ⟨⟨hxFT, Finset.disjoint_left.1 hdisj hxQ⟩, hxQ⟩
  have hpart : (∑ x ∈ A \ Q, w x) + (∑ x ∈ A ∩ Q, w x) = ∑ x ∈ A, w x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A Q), Finset.sdiff_union_inter]
  rw [hinter] at hpart
  rw [hsplit, Finset.sum_union hpieces]
  dsimp only [A, C] at hpart ⊢
  linarith

/-- All-`q` integer-weighted deficit potential for Seacrest–DATG augmentation. -/
noncomputable def weightedDeficitPotential (G : Digraph V) (q : ℕ) (w : V → ℕ)
    (S T : Finset V) : ℕ :=
  ∑ x ∈ posReachImage G (q - 1) T \ ((G.outN S ∩ S) ∪ T), w x

/-- All-`q` real-weighted deficit potential for Seacrest–DATG augmentation. -/
noncomputable def realWeightedDeficitPotential (G : Digraph V) (q : ℕ) (w : V → ℝ)
    (S T : Finset V) : ℝ :=
  ∑ x ∈ posReachImage G (q - 1) T \ ((G.outN S ∩ S) ∪ T), w x

/-- **All-`q` Real-Weighted Arc-Deletion Augmentation Step (`w : V → ℝ≥0`):**
For EVERY `q ≥ 2`, `QFree(q)` arc-minimal real-weighted counterexample `G`, and `T ⊊ E = N_G^+(S) \ S`,
deleting arcs `(S → E \ T)` yields nonempty `Q ⊆ E \ T` with
`g_{q, w}(T ∪ Q) < g_{q, w}(T) + (q - 1) · w(Q)`. -/
theorem allQ_real_weighted_deletion_step {G : Digraph V} {q : ℕ} {w : V → ℝ}
    (hq : 2 ≤ q) (hG : QFree G q) (hw : ∀ x : V, 0 ≤ w x)
    (hbad : RealWeightedQCounterexample G q w)
    (hmin : RealArcMinimalQ G q w) (S T : Finset V)
    (hT : T ⊆ outBoundary G S) (hproper : T ≠ outBoundary G S) :
    ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ outBoundary G S \ T ∧
      realWeightedDeficitPotential G q w S (T ∪ Q) <
        realWeightedDeficitPotential G q w S T + ((q - 1 : ℕ) : ℝ) * ∑ x ∈ Q, w x := by
  let I : Finset V := G.outN S ∩ S
  let E : Finset V := outBoundary G S
  let G' : Digraph V :=
    { adj := fun x y => G.adj x y ∧ ¬ (x ∈ S ∧ y ∈ E \ T)
      loopless := fun x h => G.loopless x h.1 }
  have hG'_sub : Subdigraph G' G := fun _ _ h => h.1
  have hG'_qfree : QFree G' q := qFree_mono hG'_sub hG
  have hrem : (E \ T).Nonempty := by
    by_contra hn
    have hET : E ⊆ T := fun y hy => by
      by_contra hyT
      exact hn ⟨y, Finset.mem_sdiff.2 ⟨hy, hyT⟩⟩
    exact hproper (Finset.Subset.antisymm hT hET)
  obtain ⟨b, hb⟩ := hrem
  have hbE : b ∈ E := (Finset.mem_sdiff.1 hb).1
  obtain ⟨_, a, haS, hab⟩ := mem_outBoundary.1 hbE
  have harc_lt : (arcSet G').card < (arcSet G).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.2 ⟨arcSet_mono hG'_sub, fun heq => ?_⟩
    have hab' : (a, b) ∈ arcSet G' := heq.symm ▸ mem_arcSet.2 hab
    exact (mem_arcSet.1 hab').2 ⟨haS, hb⟩
  have hnotBad : ¬ RealWeightedQCounterexample G' q w := fun hc =>
    (Nat.not_le_of_lt harc_lt) (hmin G' hG'_qfree hc)
  have hgood : ∃ v : V, ((q - 1 : ℕ) : ℝ) * ∑ y ∈ G'.outN {v}, w y ≤ ∑ y ∈ qOutShell G' q v, w y := by
    by_contra hall
    push Not at hall
    exact hnotBad hall
  obtain ⟨v, hvGood⟩ := hgood
  have hlost : ∃ q₀ : V, G.adj v q₀ ∧ ¬ G'.adj v q₀ := by
    by_contra hn
    push Not at hn
    have hout_eq : G'.outN {v} = G.outN {v} := by
      ext y
      simp only [Digraph.mem_outN, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, hxy.1⟩,
        fun ⟨x, hx, hxy⟩ => ⟨x, hx, by rw [hx] at hxy ⊢; exact hn y hxy⟩⟩
    have hshell_sub : qOutShell G' q v ⊆ qOutShell G q v := by
      intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hball, hnot⟩
      refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
      · rcases mem_reachBall.1 hball with ⟨x, hx, hr⟩
        exact mem_reachBall.2 ⟨x, hx, reachLe_mono hG'_sub hr⟩
      · intro hy1
        apply hnot
        rcases mem_closedOutPt.1 hy1 with rfl | hvy
        · exact self_mem_closedOutPt G' y
        · exact mem_closedOutPt.2 (Or.inr (hn y hvy))
    have hshell_le : ∑ y ∈ qOutShell G' q v, w y ≤ ∑ y ∈ qOutShell G q v, w y :=
      Finset.sum_le_sum_of_subset_of_nonneg hshell_sub (fun x _ _ => hw x)
    have hvBad := hbad v
    rw [hout_eq] at hvGood
    linarith
  obtain ⟨q₀, hvq₀, hnvq₀⟩ := hlost
  have hcut : v ∈ S ∧ q₀ ∈ E \ T := by
    by_contra hn
    exact hnvq₀ ⟨hvq₀, hn⟩
  have hvS : v ∈ S := hcut.1
  let Q : Finset V := G.outN {v} ∩ (E \ T)
  have hQne : Q.Nonempty := ⟨q₀, Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨v, Finset.mem_singleton_self v, hvq₀⟩, hcut.2⟩⟩
  have hQsub : Q ⊆ E \ T := Finset.inter_subset_right
  have hQout : Q ⊆ G.outN {v} := Finset.inter_subset_left
  have hQdisj : Disjoint Q (I ∪ T) := by
    rw [Finset.disjoint_left]
    intro x hxQ hxIT
    obtain ⟨hxE, hxnotT⟩ := Finset.mem_sdiff.1 (hQsub hxQ)
    have hxnotS : x ∉ S := (mem_outBoundary.1 hxE).1
    rcases Finset.mem_union.1 hxIT with hxI | hxT
    · exact hxnotS (Finset.mem_inter.1 hxI).2
    · exact hxnotT hxT
  have hout_sdiff : G'.outN {v} = G.outN {v} \ Q := by
    ext x
    rw [Finset.mem_sdiff, Digraph.mem_outN, Digraph.mem_outN]
    constructor
    · rintro ⟨a, ha, hax, hnot⟩
      have hav : a = v := Finset.mem_singleton.1 ha
      rw [hav] at hax hnot
      refine ⟨⟨v, Finset.mem_singleton_self v, hax⟩, fun hxQ => ?_⟩
      exact hnot ⟨hvS, (Finset.mem_inter.1 hxQ).2⟩
    · rintro ⟨⟨a, ha, hax⟩, hnotQ⟩
      have hav : a = v := Finset.mem_singleton.1 ha
      rw [hav] at hax
      refine ⟨v, Finset.mem_singleton_self v, hax, fun ⟨_, hxET⟩ => ?_⟩
      exact hnotQ (Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨v, Finset.mem_singleton_self v, hax⟩, hxET⟩)
  have hout_sum : (∑ x ∈ G'.outN {v}, w x) + (∑ x ∈ Q, w x) = ∑ x ∈ G.outN {v}, w x := by
    rw [hout_sdiff, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hQout]
  have hout_cover : G.outN {v} ⊆ (I ∪ T) ∪ Q := by
    intro x hx
    rcases G.mem_outN.1 hx with ⟨a, ha, hax⟩
    have hav : a = v := Finset.mem_singleton.1 ha
    rw [hav] at hax
    have hxS_out : x ∈ G.outN S := G.mem_outN.2 ⟨v, hvS, hax⟩
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hxS_out, hxS⟩))
    · by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxT)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2
          ⟨hx, Finset.mem_sdiff.2 ⟨mem_outBoundary.2 ⟨hxS, ⟨v, hvS, hax⟩⟩, hxT⟩⟩)
  have hsource_cover : ∀ u ∈ S, ∀ x : V, G'.adj u x → x ∈ I ∪ T := by
    intro u huS x hux
    have hx_out : x ∈ G.outN S := G.mem_outN.2 ⟨u, huS, hux.1⟩
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx_out, hxS⟩)
    · by_cases hxT : x ∈ T
      · exact Finset.mem_union_right _ hxT
      · exact (hux.2 ⟨huS, Finset.mem_sdiff.2
          ⟨mem_outBoundary.2 ⟨hxS, ⟨u, huS, hux.1⟩⟩, hxT⟩⟩).elim
  have hwalk_cover : ∀ m : ℕ, 1 ≤ m → m ≤ q → ∀ u ∈ S, ∀ x : V,
      ReachIn G' m u x → x ∈ (I ∪ T) ∪ posReachImage G (q - 1) T := by
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m' ih =>
      intro _ hm'q u huS x ⟨y, huy, hyx⟩
      have hyIT := hsource_cover u huS y huy
      cases m' with
      | zero =>
        subst hyx
        exact Finset.mem_union_left _ hyIT
      | succ m'' =>
        rcases Finset.mem_union.1 hyIT with hyI | hyT
        · exact ih (by omega) (by omega) y (Finset.mem_inter.1 hyI).2 x hyx
        · exact Finset.mem_union_right _
            (mem_posReachImage.2 ⟨y, hyT, m'' + 1, by omega, by omega, reachIn_mono hG'_sub hyx⟩)
  let B : Finset V := Q ∩ posReachImage G (q - 1) T
  let C : Finset V := posReachImage G (q - 1) Q \ (I ∪ T ∪ Q ∪ posReachImage G (q - 1) T)
  have hgain : qOutShell G' q v \ qOutShell G q v ⊆ B := by
    intro x hx
    rcases Finset.mem_sdiff.1 hx with ⟨hxNew, hxNotOld⟩
    rcases Finset.mem_sdiff.1 hxNew with ⟨hxBall', hxNotCl'⟩
    rcases mem_reachBall.1 hxBall' with ⟨a, ha, m, hmq, hwalk'⟩
    have hav : a = v := Finset.mem_singleton.1 ha
    rw [hav] at hwalk'
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      exact hxNotCl' (hwalk' ▸ self_mem_closedOutPt G' v)
    have hxCl : x ∈ closedOutPt G v := by
      by_contra hnotCl
      exact hxNotOld (Finset.mem_sdiff.2 ⟨mem_reachBall.2
        ⟨v, Finset.mem_singleton_self v, m, hmq, reachIn_mono hG'_sub hwalk'⟩, hnotCl⟩)
    have hxOut : x ∈ G.outN {v} := by
      rcases mem_closedOutPt.1 hxCl with hxv | hvx
      · exact (hxNotCl' (hxv ▸ self_mem_closedOutPt G' v)).elim
      · exact G.mem_outN.2 ⟨v, Finset.mem_singleton_self v, hvx⟩
    have hxQ : x ∈ Q := by
      by_contra hnotQ
      have hvx' : x ∈ G'.outN {v} := by
        rw [hout_sdiff]; exact Finset.mem_sdiff.2 ⟨hxOut, hnotQ⟩
      rcases G'.mem_outN.1 hvx' with ⟨a', ha', hax'⟩
      have ha'v : a' = v := Finset.mem_singleton.1 ha'
      rw [ha'v] at hax'
      exact hxNotCl' (mem_closedOutPt.2 (Or.inr hax'))
    refine Finset.mem_inter.2 ⟨hxQ, ?_⟩
    rcases Finset.mem_union.1 (hwalk_cover m hm1 hmq v hvS x hwalk') with hxIT | hxImg
    · exact (Finset.disjoint_left.1 hQdisj hxQ hxIT).elim
    · exact hxImg
  have hloss : C ⊆ qOutShell G q v := by
    intro x hxC
    rcases Finset.mem_sdiff.1 hxC with ⟨hxImg, hxNot⟩
    rcases mem_posReachImage.1 hxImg with ⟨u, huQ, m, hm1, hmq, hwalk⟩
    rcases G.mem_outN.1 (hQout huQ) with ⟨a, ha, hau⟩
    have hav : a = v := Finset.mem_singleton.1 ha
    rw [hav] at hau
    have hvx_walk : ReachIn G (m + 1) v x := ⟨u, hau, hwalk⟩
    refine Finset.mem_sdiff.2 ⟨mem_reachBall.2 ⟨v, Finset.mem_singleton_self v, m + 1, by omega, hvx_walk⟩, ?_⟩
    intro hxCl
    rcases mem_closedOutPt.1 hxCl with hxv | hvx
    · exact hG (m + 1) (by omega) (by omega) ⟨v, hxv ▸ hvx_walk⟩
    · have := hout_cover (G.mem_outN.2 ⟨v, Finset.mem_singleton_self v, hvx⟩)
      exact hxNot (Finset.mem_union_left _ this)
  have hloss_disj : Disjoint C (qOutShell G' q v) := by
    rw [Finset.disjoint_left]
    intro x hxC hxNew
    have hxNot := (Finset.mem_sdiff.1 hxC).2
    rcases Finset.mem_sdiff.1 hxNew with ⟨hxBall', hxNotCl'⟩
    rcases mem_reachBall.1 hxBall' with ⟨a, ha, m, hmq, hwalk'⟩
    have hav : a = v := Finset.mem_singleton.1 ha
    rw [hav] at hwalk'
    have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      exact hxNotCl' (hwalk' ▸ self_mem_closedOutPt G' v)
    rcases Finset.mem_union.1 (hwalk_cover m hm1 hmq v hvS x hwalk') with hxIT | hxImg
    · exact hxNot (Finset.mem_union_left _ (Finset.mem_union_left _ hxIT))
    · exact hxNot (Finset.mem_union_right _ hxImg)
  have hshell_bal := real_sum_add_loss_le_sum_add_gain hw (qOutShell G q v) (qOutShell G' q v)
    C B hloss hloss_disj hgain
  have hpot_bal : realWeightedDeficitPotential G q w S (T ∪ Q) + (∑ x ∈ B, w x) =
      realWeightedDeficitPotential G q w S T + (∑ x ∈ C, w x) :=
    real_weighted_image_sdiff_union_balance (posReachImage G (q - 1)) (posReachImage_union G (q - 1))
      w I T Q hQdisj
  have hvBad := hbad v
  have hmul_out : ((q - 1 : ℕ) : ℝ) * (∑ x ∈ G'.outN {v}, w x) + ((q - 1 : ℕ) : ℝ) * (∑ x ∈ Q, w x) =
      ((q - 1 : ℕ) : ℝ) * (∑ x ∈ G.outN {v}, w x) := by
    rw [← mul_add, hout_sum]
  refine ⟨Q, hQne, hQsub, ?_⟩
  linarith

private lemma realWeightedExpansion_natCast (G : Digraph V) (w : V → ℕ) (S : Finset V) :
    realWeightedExpansion G (fun x => (w x : ℝ)) S = (weightedExpansion G w S : ℝ) := by
  simp [realWeightedExpansion, weightedExpansion]

private lemma realWeightedDeficitPotential_natCast (G : Digraph V) (q : ℕ) (w : V → ℕ) (S T : Finset V) :
    realWeightedDeficitPotential G q (fun x => (w x : ℝ)) S T =
      (weightedDeficitPotential G q w S T : ℝ) := by
  simp [realWeightedDeficitPotential, weightedDeficitPotential]

/-- **All-`q` Integer-Weighted Arc-Deletion Augmentation Step** (specialization of
`allQ_real_weighted_deletion_step`). -/
theorem allQ_weighted_deletion_step {G : Digraph V} {q : ℕ} {w : V → ℕ}
    (hq : 2 ≤ q) (hG : QFree G q) (hbad : WeightedQCounterexample G q w)
    (hmin : ArcMinimalQ G q w) (S T : Finset V)
    (hT : T ⊆ outBoundary G S) (hproper : T ≠ outBoundary G S) :
    ∃ Q : Finset V, Q.Nonempty ∧ Q ⊆ outBoundary G S \ T ∧
      weightedDeficitPotential G q w S (T ∪ Q) <
        weightedDeficitPotential G q w S T + (q - 1) * ∑ x ∈ Q, w x := by
  have hbadR : RealWeightedQCounterexample G q (fun x => (w x : ℝ)) := fun v => by
    dsimp only
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr (hbad v)
  have hminR : RealArcMinimalQ G q (fun x => (w x : ℝ)) := fun G' hq' hb' =>
    hmin G' hq' (fun v => by
      have hv := hb' v
      dsimp only at hv
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul] at hv
      exact Nat.cast_lt.mp hv)
  obtain ⟨Q, hQne, hQsub, hlt⟩ := allQ_real_weighted_deletion_step hq hG
    (fun x => Nat.cast_nonneg (w x)) hbadR hminR S T hT hproper
  refine ⟨Q, hQne, hQsub, ?_⟩
  rw [realWeightedDeficitPotential_natCast, realWeightedDeficitPotential_natCast,
    ← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_add] at hlt
  exact Nat.cast_lt.mp hlt

/-- **All-`q` Real-Weighted Seacrest–DATG `SubsetDeficit` Theorem (`w : V → ℝ≥0`):**
For every `q ≥ 2`, `QFree(q)` arc-minimal real-weighted counterexample `G` with `NonemptyBoundary`,
and every nonempty proper subset `S ⊆ V`:
`w(S^{+q} \ S^+) < (q - 1) · w(S^+ \ S)`. -/
theorem allQ_real_weighted_subsetDeficit {G : Digraph V} {q : ℕ} {w : V → ℝ}
    (hq : 2 ≤ q) (hG : QFree G q) (hw : ∀ x : V, 0 ≤ w x)
    (hbad : RealWeightedQCounterexample G q w)
    (hmin : RealArcMinimalQ G q w) (hbnd : NonemptyBoundary G) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∑ y ∈ reachBall G q S \ closedOut G S, w y <
        ((q - 1 : ℕ) : ℝ) * realWeightedExpansion G w S := by
  intro S hSne hSprop
  let E := outBoundary G S
  have hEne : E.Nonempty := hbnd S hSne hSprop
  have haug : realWeightedDeficitPotential G q w S E < ((q - 1 : ℕ) : ℝ) * ∑ x ∈ E, w x :=
    strict_real_weighted_deficit_of_augmentation E hEne w ((q - 1 : ℕ) : ℝ)
      (realWeightedDeficitPotential G q w S)
      (by simp [realWeightedDeficitPotential, posReachImage_empty])
      (fun T hT hTne => allQ_real_weighted_deletion_step hq hG hw hbad hmin S T hT hTne)
  have hsub : reachBall G q S \ closedOut G S ⊆
      posReachImage G (q - 1) E \ ((G.outN S ∩ S) ∪ E) := by
    intro y hy
    rcases Finset.mem_sdiff.1 hy with ⟨hyBall, hyNotCl⟩
    have hyNotS : y ∉ S := fun hyS => hyNotCl (subset_closedOut G S hyS)
    have hyNotOut : y ∉ G.outN S := fun hyO => hyNotCl (Finset.mem_union_right _ hyO)
    refine Finset.mem_sdiff.2 ⟨?_, ?_⟩
    · rcases mem_reachBall.1 hyBall with ⟨x₀, hx₀S, m, hmq, hwalk⟩
      have hex_exit : ∀ k : ℕ, ∀ u : V, u ∈ S → ReachIn G k u y →
          ∃ e ∈ E, ∃ r : ℕ, 1 ≤ r ∧ r ≤ k - 1 ∧ ReachIn G r e y := by
        intro k
        induction k with
        | zero =>
          intro u huS h0
          exact (hyNotS (h0 ▸ huS)).elim
        | succ k' ih =>
          intro u huS ⟨z, huz, hzy⟩
          by_cases hzS : z ∈ S
          · obtain ⟨e, heE, r, hr1, hrk, hrw⟩ := ih z hzS hzy
            exact ⟨e, heE, r, hr1, by omega, hrw⟩
          · have hzE : z ∈ E := mem_outBoundary.2 ⟨hzS, ⟨u, huS, huz⟩⟩
            have hk'1 : 1 ≤ k' := by
              by_contra h0
              have hk0 : k' = 0 := by omega
              subst hk0
              exact hyNotOut (G.mem_outN.2 ⟨u, huS, hzy ▸ huz⟩)
            exact ⟨z, hzE, k', hk'1, by omega, hzy⟩
      obtain ⟨e, heE, r, hr1, hrm, hrw⟩ := hex_exit m x₀ hx₀S hwalk
      exact mem_posReachImage.2 ⟨e, heE, r, hr1, by omega, hrw⟩
    · intro hyBad
      rcases Finset.mem_union.1 hyBad with hyI | hyE
      · exact hyNotS (Finset.mem_inter.1 hyI).2
      · have hyE' : y ∈ G.outN S \ S := by rwa [← outBoundary_eq_outN_sdiff]
        exact hyNotOut (Finset.mem_sdiff.1 hyE').1
  exact lt_of_le_of_lt
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x)) haug

/-- **All-`q` Integer-Weighted Seacrest–DATG `SubsetDeficit` Theorem** (specialization of
`allQ_real_weighted_subsetDeficit`). -/
theorem allQ_weighted_subsetDeficit {G : Digraph V} {q : ℕ} {w : V → ℕ}
    (hq : 2 ≤ q) (hG : QFree G q) (hbad : WeightedQCounterexample G q w)
    (hmin : ArcMinimalQ G q w) (hbnd : NonemptyBoundary G) :
    ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∑ y ∈ reachBall G q S \ closedOut G S, w y < (q - 1) * weightedExpansion G w S := by
  intro S hSne hSprop
  have hbadR : RealWeightedQCounterexample G q (fun x => (w x : ℝ)) := fun v => by
    dsimp only
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr (hbad v)
  have hminR : RealArcMinimalQ G q (fun x => (w x : ℝ)) := fun G' hq' hb' =>
    hmin G' hq' (fun v => by
      have hv := hb' v
      dsimp only at hv
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul] at hv
      exact Nat.cast_lt.mp hv)
  have hlt := allQ_real_weighted_subsetDeficit hq hG (fun x => Nat.cast_nonneg (w x)) hbadR hminR
    hbnd S hSne hSprop
  rw [realWeightedExpansion_natCast, ← Nat.cast_sum, ← Nat.cast_mul] at hlt
  exact Nat.cast_lt.mp hlt

/-! ### Reindexing & Order-Minimal / Arc-Minimal Reduction -/

omit [Fintype V] [DecidableEq V] in
private lemma reachIn_comap {W : Type*} {G : Digraph W} (e : V ≃ W) {k : ℕ} {u v : V} :
    ReachIn (G.comap e) k u v ↔ ReachIn G k (e u) (e v) := by
  induction k generalizing u with
  | zero =>
    simp [ReachIn, e.injective.eq_iff]
  | succ k ih =>
    constructor
    · rintro ⟨w, huw, hwv⟩
      exact ⟨e w, huw, (ih.1 hwv)⟩
    · rintro ⟨w, huw, hwv⟩
      refine ⟨e.symm w, ?_, ih.2 ?_⟩
      · simpa [Digraph.comap] using huw
      · simpa using hwv

omit [Fintype V] [DecidableEq V] in
private lemma qFree_comap {W : Type*} {G : Digraph W} (e : V ≃ W) {q : ℕ} (hG : QFree G q) :
    QFree (G.comap e) q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hG m hm1 hmq ⟨e v, (reachIn_comap e).1 hcyc⟩

private lemma realWeightedQCounterexample_comap {W : Type*} [Fintype W] [DecidableEq W]
    {G : Digraph W} (e : V ≃ W) {q : ℕ} {w : W → ℝ}
    (hbad : RealWeightedQCounterexample G q w) :
    RealWeightedQCounterexample (G.comap e) q (w ∘ e) := by
  intro v
  have hout : ∑ y ∈ (G.comap e).outN {v}, w (e y) = ∑ y ∈ G.outN {e v}, w y := by
    refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases (G.comap e).mem_outN.1 hy with ⟨a, ha, hay⟩
      rw [Finset.mem_singleton.1 ha] at hay
      exact G.mem_outN.2 ⟨e v, Finset.mem_singleton_self _, hay⟩
    · intro _ _ _ _ h; exact e.injective h
    · intro y hy
      rcases G.mem_outN.1 hy with ⟨a, ha, hay⟩
      rw [Finset.mem_singleton.1 ha] at hay
      exact ⟨e.symm y, (G.comap e).mem_outN.2 ⟨v, Finset.mem_singleton_self _, by simpa [Digraph.comap] using hay⟩,
        e.apply_symm_apply y⟩
  have hshell : ∑ y ∈ qOutShell (G.comap e) q v, w (e y) = ∑ y ∈ qOutShell G q (e v), w y := by
    refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hb, hn⟩
      rcases mem_reachBall.1 hb with ⟨a, ha, m, hmq, hw⟩
      rw [Finset.mem_singleton.1 ha] at hw
      refine Finset.mem_sdiff.2 ⟨mem_reachBall.2 ⟨e v, Finset.mem_singleton_self _, m, hmq,
        (reachIn_comap e).1 hw⟩, ?_⟩
      intro hcl
      apply hn
      rcases mem_closedOutPt.1 hcl with heq | hadj
      · exact mem_closedOutPt.2 (Or.inl (e.injective heq))
      · exact mem_closedOutPt.2 (Or.inr hadj)
    · intro _ _ _ _ h; exact e.injective h
    · intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hb, hn⟩
      rcases mem_reachBall.1 hb with ⟨a, ha, m, hmq, hw⟩
      rw [Finset.mem_singleton.1 ha] at hw
      refine ⟨e.symm y, Finset.mem_sdiff.2 ⟨mem_reachBall.2 ⟨v, Finset.mem_singleton_self _, m, hmq,
        (reachIn_comap e).2 (by simpa using hw)⟩, ?_⟩, e.apply_symm_apply y⟩
      intro hcl
      apply hn
      rcases mem_closedOutPt.1 hcl with heq | hadj
      · exact mem_closedOutPt.2 (Or.inl (by rw [← e.apply_symm_apply y, heq]))
      · exact mem_closedOutPt.2 (Or.inr (by simpa [Digraph.comap] using hadj))
  simpa only [Function.comp_apply, hout, hshell] using hbad (e v)

omit [DecidableEq V] in
private lemma reachIn_induce_of_outClosed {G : Digraph V} {S : Finset V}
    (hclosed : G.outN S ⊆ S) {k : ℕ} {u v : {x : V // x ∈ S}} :
    ReachIn (G.induce S) k u v ↔ ReachIn G k u.1 v.1 := by
  induction k generalizing u with
  | zero => exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | succ k ih =>
    constructor
    · rintro ⟨w, huw, hwv⟩
      exact ⟨w.1, huw, ih.1 hwv⟩
    · rintro ⟨w, huw, hwv⟩
      have hwS : w ∈ S := hclosed (G.mem_outN.2 ⟨u.1, u.2, huw⟩)
      exact ⟨⟨w, hwS⟩, huw, ih.2 hwv⟩

omit [Fintype V] [DecidableEq V] in
private lemma qFree_induce {G : Digraph V} {q : ℕ} (hG : QFree G q) (S : Finset V) :
    QFree (G.induce S) q := by
  have hlift : ∀ k : ℕ, ∀ u v : {x : V // x ∈ S}, ReachIn (G.induce S) k u v → ReachIn G k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih w v hwv⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hG m hm1 hmq ⟨v.1, hlift m v v hcyc⟩

private lemma realWeightedQCounterexample_induce_of_outClosed {G : Digraph V} {q : ℕ} {w : V → ℝ}
    (hbad : RealWeightedQCounterexample G q w) {S : Finset V} (hclosed : G.outN S ⊆ S) :
    RealWeightedQCounterexample (G.induce S) q (fun x => w x.1) := by
  have hreach_mem : ∀ k : ℕ, ∀ u : V, u ∈ S → ∀ y : V, ReachIn G k u y → y ∈ S := by
    intro k
    induction k with
    | zero => intro u hu y h0; exact h0 ▸ hu
    | succ k ih =>
      intro u hu y ⟨z, huz, hzy⟩
      exact ih z (hclosed (G.mem_outN.2 ⟨u, hu, huz⟩)) y hzy
  intro v
  have hout : ∑ y ∈ (G.induce S).outN {v}, w y.1 = ∑ y ∈ G.outN {v.1}, w y := by
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases (G.induce S).mem_outN.1 hy with ⟨a, ha, hay⟩
      rw [Finset.mem_singleton.1 ha] at hay
      exact G.mem_outN.2 ⟨v.1, Finset.mem_singleton_self _, hay⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      rcases G.mem_outN.1 hy with ⟨a, ha, hay⟩
      rw [Finset.mem_singleton.1 ha] at hay
      have hyS : y ∈ S := hclosed (G.mem_outN.2 ⟨v.1, v.2, hay⟩)
      exact ⟨⟨y, hyS⟩, (G.induce S).mem_outN.2 ⟨v, Finset.mem_singleton_self _, hay⟩, rfl⟩
  have hshell : ∑ y ∈ qOutShell (G.induce S) q v, w y.1 = ∑ y ∈ qOutShell G q v.1, w y := by
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hb, hn⟩
      rcases mem_reachBall.1 hb with ⟨a, ha, m, hmq, hw⟩
      rw [Finset.mem_singleton.1 ha] at hw
      refine Finset.mem_sdiff.2 ⟨mem_reachBall.2 ⟨v.1, Finset.mem_singleton_self _, m, hmq,
        (reachIn_induce_of_outClosed hclosed).1 hw⟩, ?_⟩
      intro hcl
      apply hn
      rcases mem_closedOutPt.1 hcl with heq | hadj
      · exact mem_closedOutPt.2 (Or.inl (Subtype.ext heq))
      · exact mem_closedOutPt.2 (Or.inr hadj)
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hb, hn⟩
      rcases mem_reachBall.1 hb with ⟨a, ha, m, hmq, hw⟩
      rw [Finset.mem_singleton.1 ha] at hw
      have hyS : y ∈ S := hreach_mem m v.1 v.2 y hw
      refine ⟨⟨y, hyS⟩, Finset.mem_sdiff.2 ⟨mem_reachBall.2 ⟨v, Finset.mem_singleton_self _, m, hmq,
        (reachIn_induce_of_outClosed hclosed).2 hw⟩, ?_⟩, rfl⟩
      intro hcl
      apply hn
      rcases mem_closedOutPt.1 hcl with heq | hadj
      · exact mem_closedOutPt.2 (Or.inl (congrArg Subtype.val heq))
      · exact mem_closedOutPt.2 (Or.inr hadj)
  simpa only [hout, hshell] using hbad v.1

private theorem allQ_real_weighted_shell_contraction_pullback [Nonempty V] {G₀ : Digraph V}
    {q : ℕ} {w₀ : V → ℝ}
    (hq : 2 ≤ q) (hG₀ : QFree G₀ q) (hw₀ : ∀ v : V, 0 ≤ w₀ v)
    (hbad₀ : RealWeightedQCounterexample G₀ q w₀) :
    ∃ (n : ℕ) (_ : 0 < n) (G : Digraph (Fin n)) (ι : Fin n → V),
      QFree G q ∧ (∀ v : Fin n, ∃ u : Fin n, G.adj u v) ∧
      ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∑ y ∈ reachBall G q S \ closedOut G S, w₀ (ι y) <
          ((q - 1 : ℕ) : ℝ) * realWeightedExpansion G (w₀ ∘ ι) S := by
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ (G : Digraph (Fin n)) (ι : Fin n → V),
    QFree G q ∧ RealWeightedQCounterexample G q (w₀ ∘ ι)
  have hex : ∃ n, P n := by
    let e := (Fintype.equivFin V).symm
    exact ⟨Fintype.card V, Fintype.card_pos, G₀.comap e, e,
      qFree_comap e hG₀, realWeightedQCounterexample_comap e hbad₀⟩
  let n := Nat.find hex
  obtain ⟨hn, G₁, ι, hG₁q, hG₁bad⟩ := Nat.find_spec hex
  let w : Fin n → ℝ := w₀ ∘ ι
  have hw : ∀ v : Fin n, 0 ≤ w v := fun v => hw₀ (ι v)
  have harcs : ∃ a : ℕ, ∃ G : Digraph (Fin n),
      QFree G q ∧ RealWeightedQCounterexample G q w ∧ (arcSet G).card = a :=
    ⟨(arcSet G₁).card, G₁, hG₁q, hG₁bad, rfl⟩
  obtain ⟨G, hGq, hGbad, hGcard⟩ := Nat.find_spec harcs
  have hmin : RealArcMinimalQ G q w := fun G' hq' hb' => by
    rw [hGcard]
    exact Nat.find_min' harcs ⟨G', hq', hb', rfl⟩
  have hbnd : NonemptyBoundary G := by
    intro S hSne hSprop
    by_contra hEmpty
    have hclosed : G.outN S ⊆ S := by
      intro y hy
      by_contra hyS
      rcases G.mem_outN.1 hy with ⟨x, hxS, hxy⟩
      exact hEmpty ⟨y, mem_outBoundary.2 ⟨hyS, ⟨x, hxS, hxy⟩⟩⟩
    let k := Fintype.card {x : Fin n // x ∈ S}
    have hk_pos : 0 < k := by
      dsimp only [k]
      rw [Fintype.card_coe]
      exact Finset.card_pos.2 hSne
    have hk_lt : k < n := by
      dsimp only [k]
      rw [Fintype.card_coe]
      have := (Finset.card_lt_iff_ne_univ S).2 hSprop
      simpa only [Fintype.card_fin] using this
    let eS := (Fintype.equivFin {x : Fin n // x ∈ S}).symm
    have hPk : P k := ⟨hk_pos, (G.induce S).comap eS, fun i => ι (eS i).1,
      qFree_comap eS (qFree_induce hGq S),
      realWeightedQCounterexample_comap eS (realWeightedQCounterexample_induce_of_outClosed hGbad hclosed)⟩
    exact (Nat.not_le_of_gt hk_lt) (Nat.find_min' hex hPk)
  have hind : ∀ v : Fin n, ∃ u : Fin n, G.adj u v := by
    intro v
    have hout_ne : (G.outN {v}).Nonempty := by
      by_contra hE
      have h0 : ∑ y ∈ G.outN {v}, w y = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty.1 hE]; simp
      have hb := hGbad v
      rw [h0, mul_zero] at hb
      have hnn : 0 ≤ ∑ y ∈ qOutShell G q v, w y := Finset.sum_nonneg fun y _ => hw y
      linarith
    obtain ⟨z, hz⟩ := hout_ne
    rcases G.mem_outN.1 hz with ⟨a, ha, haz⟩
    have hav : a = v := Finset.mem_singleton.1 ha
    rw [hav] at haz
    have hvz : z ≠ v := fun heq => G.loopless v (heq ▸ haz)
    have hne : (Finset.univ.erase v : Finset (Fin n)).Nonempty :=
      ⟨z, Finset.mem_erase.2 ⟨hvz, Finset.mem_univ z⟩⟩
    have hprop : (Finset.univ.erase v : Finset (Fin n)) ≠ Finset.univ := fun heq =>
      Finset.notMem_erase v Finset.univ (heq.symm ▸ Finset.mem_univ v)
    obtain ⟨x, hx⟩ := hbnd (Finset.univ.erase v) hne hprop
    rcases mem_outBoundary.1 hx with ⟨hxnot, ⟨u, _, hux⟩⟩
    have hxv : x = v := by
      by_contra hne'
      exact hxnot (Finset.mem_erase.2 ⟨hne', Finset.mem_univ x⟩)
    exact ⟨u, hxv ▸ hux⟩
  exact ⟨n, hn, G, ι, hGq, hind, allQ_real_weighted_subsetDeficit hq hGq hw hGbad hmin hbnd⟩

/-- **All-`q` Minimal Real-Weighted Shell-Contraction Reduction Theorem (`w : V → ℝ≥0`):**
If ANY nonempty `QFree(q)` digraph (`q ≥ 2`) with nonnegative real vertex weights `w₀ : V → ℝ`
fails `q`-step weighted shell expansion at every vertex, then there is a strongly connected
(positive-indegree) `QFree(q)` digraph `G` on `Fin n` (`0 < n`) and nonnegative real weight
`w : Fin n → ℝ` such that EVERY nonempty proper subset `S ⊆ Fin n` satisfies
`w(S^{+q} \ S^+) < (q - 1) · w(S^+ \ S)`. -/
theorem allQ_real_weighted_shell_contraction [Nonempty V] {G₀ : Digraph V} {q : ℕ} {w₀ : V → ℝ}
    (hq : 2 ≤ q) (hG₀ : QFree G₀ q) (hw₀ : ∀ v : V, 0 ≤ w₀ v)
    (hbad₀ : RealWeightedQCounterexample G₀ q w₀) :
    ∃ (n : ℕ) (_ : 0 < n) (G : Digraph (Fin n)) (w : Fin n → ℝ),
      (∀ v : Fin n, 0 ≤ w v) ∧ QFree G q ∧ (∀ v : Fin n, ∃ u : Fin n, G.adj u v) ∧
      ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∑ y ∈ reachBall G q S \ closedOut G S, w y <
          ((q - 1 : ℕ) : ℝ) * realWeightedExpansion G w S := by
  obtain ⟨n, hn, G, ι, hGq, hind, hsub⟩ :=
    allQ_real_weighted_shell_contraction_pullback hq hG₀ hw₀ hbad₀
  exact ⟨n, hn, G, w₀ ∘ ι, fun v => hw₀ (ι v), hGq, hind, hsub⟩

/-- **All-`q` Minimal Integer-Weighted Shell-Contraction Reduction Theorem:**
If ANY nonempty `QFree(q)` digraph (`q ≥ 2`) with `ℕ` vertex weights fails `q`-step weighted shell
expansion at every vertex, then there is a strongly connected (positive-indegree) `QFree(q)`
digraph `G` on `Fin n` (`0 < n`) and weight `w : Fin n → ℕ` such that EVERY nonempty proper subset
`S ⊆ Fin n` satisfies `w(S^{+q} \ S^+) < (q - 1) · w(S^+ \ S)`.
Direct specialization of `allQ_real_weighted_shell_contraction`. -/
theorem allQ_weighted_shell_contraction [Nonempty V] {G₀ : Digraph V} {q : ℕ} {w₀ : V → ℕ}
    (hq : 2 ≤ q) (hG₀ : QFree G₀ q) (hbad₀ : WeightedQCounterexample G₀ q w₀) :
    ∃ (n : ℕ) (_ : 0 < n) (G : Digraph (Fin n)) (w : Fin n → ℕ),
      QFree G q ∧ (∀ v : Fin n, ∃ u : Fin n, G.adj u v) ∧
      ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        ∑ y ∈ reachBall G q S \ closedOut G S, w y < (q - 1) * weightedExpansion G w S := by
  have hbadR : RealWeightedQCounterexample G₀ q (fun v => (w₀ v : ℝ)) := fun v => by
    dsimp only
    rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_mul]
    exact Nat.cast_lt.mpr (hbad₀ v)
  obtain ⟨n, hn, G, ι, hGq, hind, hsub⟩ :=
    allQ_real_weighted_shell_contraction_pullback hq hG₀ (fun v => Nat.cast_nonneg (w₀ v)) hbadR
  refine ⟨n, hn, G, w₀ ∘ ι, hGq, hind, fun S hSne hSprop => ?_⟩
  have hlt := hsub S hSne hSprop
  change ∑ y ∈ reachBall G q S \ closedOut G S, ((w₀ ∘ ι) y : ℝ) <
      ((q - 1 : ℕ) : ℝ) * realWeightedExpansion G (fun x => ((w₀ ∘ ι) x : ℝ)) S at hlt
  rw [realWeightedExpansion_natCast, ← Nat.cast_sum, ← Nat.cast_mul] at hlt
  exact Nat.cast_lt.mp hlt

/-- **Integer-Weighted Oriented Second-Neighborhood Expansion:**
Every finite nonempty oriented digraph `G` and vertex weight `w : V → ℕ` admits a vertex `v`
whose second out-neighborhood weight is at least its first out-neighborhood weight:
`∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y`. -/
theorem exists_weighted_secondOutN_ge_outN [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) (w : V → ℕ) :
    ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y := by
  by_contra hcontra
  push Not at hcontra
  have hbad : WeightedQCounterexample G 2 w := fun v => by
    rw [qOutShell_two_eq_secondOutN, show 2 - 1 = 1 from rfl, one_mul]
    exact hcontra v
  obtain ⟨n, hn, G', w', hG'q, hind, hcontract⟩ :=
    allQ_weighted_shell_contraction (le_refl 2) ((qFree_two_iff_isOriented G).2 hG) hbad
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hXne, hXprop, hexp⟩ :=
    exists_weighted_expanding_subset_of_posIndeg ((qFree_two_iff_isOriented G').1 hG'q) hind w'
  have hlt := hcontract X hXne hXprop
  rw [reachBall_two_eq_closedOut_closedOut, show 2 - 1 = 1 from rfl, one_mul] at hlt
  change weightedExpansion G' w' (closedOut G' X) < weightedExpansion G' w' X at hlt
  omega

/-- **Real-Weighted Oriented Second-Neighborhood Expansion:**
For every finite nonempty oriented digraph `G` and nonnegative real weight `w : V → ℝ`,
there exists `v : V` with `∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y`. -/
theorem exists_real_weighted_secondOutN_ge_outN [Nonempty V] {G : Digraph V}
    (hG : IsOriented G) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ v : V, ∑ y ∈ G.outN {v}, w y ≤ ∑ y ∈ secondOutN G v, w y := by
  by_contra hcontra
  push Not at hcontra
  have hpos_gap : ∀ v : V, 0 < (∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y :=
    fun v => sub_pos.2 (hcontra v)
  obtain ⟨v₀, _, hv₀_min⟩ := Finset.univ.exists_min_image
    (fun v => (∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y) Finset.univ_nonempty
  set δ : ℝ := (∑ y ∈ G.outN {v₀}, w y) - ∑ y ∈ secondOutN G v₀, w y
  have hδ_pos : 0 < δ := hpos_gap v₀
  obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card V : ℝ) / δ)
  let wK : V → ℕ := fun u => Nat.floor ((K : ℝ) * w u)
  obtain ⟨v, hv⟩ := exists_weighted_secondOutN_ge_outN hG wK
  have hcast : (∑ y ∈ G.outN {v}, (wK y : ℝ)) ≤ ∑ y ∈ secondOutN G v, (wK y : ℝ) := by
    exact_mod_cast hv
  have hupper : ∑ y ∈ secondOutN G v, (wK y : ℝ) ≤ (K : ℝ) * ∑ y ∈ secondOutN G v, w y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hw y))
  have hlower : (K : ℝ) * (∑ y ∈ G.outN {v}, w y) - (Fintype.card V : ℝ) ≤
      ∑ y ∈ G.outN {v}, (wK y : ℝ) := by
    have h1 : ∀ y : V, (K : ℝ) * w y - 1 ≤ (wK y : ℝ) := fun y =>
      le_of_lt (sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _))
    have h2 : ∑ y ∈ G.outN {v}, ((K : ℝ) * w y - 1) ≤ ∑ y ∈ G.outN {v}, (wK y : ℝ) :=
      Finset.sum_le_sum fun y _ => h1 y
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h2
    have hcard : ((G.outN {v}).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ (G.outN {v})
    linarith
  have hδ_le : δ ≤ (∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y :=
    hv₀_min v (Finset.mem_univ v)
  have hKδ : (Fintype.card V : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hK
  have hK_gap : (Fintype.card V : ℝ) <
      (K : ℝ) * ((∑ y ∈ G.outN {v}, w y) - ∑ y ∈ secondOutN G v, w y) :=
    lt_of_lt_of_le hKδ (mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg K))
  linarith

end AllQReduction

/-! ## Section 5: Partial Twin-Cloning & Target-Shell Cloning Lift -/

section PartialCloning

variable {V : Type*}

/-- Exact `k`-step directed walk staying entirely inside `S : Finset V`. -/
def ReachInOn (G : Digraph V) (S : Finset V) : ℕ → V → V → Prop
  | 0, u, v => u ∈ S ∧ u = v
  | k + 1, u, v => u ∈ S ∧ ∃ w : V, G.adj u w ∧ ReachInOn G S k w v

/-- Acyclicity of the induced subdigraph `G[S]`: no positive-length closed walk inside `S`. -/
def IsAcyclicOn (G : Digraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ k : ℕ, 1 ≤ k → ¬ ReachInOn G S k v v

lemma reachInOn_mono {G : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) {k : ℕ} {u w : V}
    (hw : ReachInOn G S₁ k u w) : ReachInOn G S₂ k u w := by
  induction k generalizing u with
  | zero => exact ⟨h hw.1, hw.2⟩
  | succ k ih =>
    rcases hw with ⟨hu, z, huz, hzw⟩
    exact ⟨h hu, z, huz, ih hzw⟩

lemma isAcyclicOn_subset {G : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hAc : IsAcyclicOn G S₂) : IsAcyclicOn G S₁ :=
  fun v hv k hk hw => hAc v (h hv) k hk (reachInOn_mono h hw)

/-- Every finite nonempty acyclic subset `S` contains a sink `y ∈ S` (`∀ z ∈ S, ¬ y → z`). -/
lemma exists_sink_of_acyclicOn {G : Digraph V} {S : Finset V}
    (hne : S.Nonempty) (hAc : IsAcyclicOn G S) :
    ∃ y ∈ S, ∀ z ∈ S, ¬ G.adj y z := by
  classical
  by_contra hno
  push Not at hno
  have hex : ∀ v : ↥S, ∃ w : ↥S, G.adj v.1 w.1 := by
    intro v
    obtain ⟨w, hwS, hadj⟩ := hno v.1 v.2
    exact ⟨⟨w, hwS⟩, hadj⟩
  choose f hf using hex
  obtain ⟨v0, hv0⟩ := hne
  let orbit : ℕ → ↥S := fun k => f^[k] ⟨v0, hv0⟩
  have horbit_walk : ∀ m k : ℕ, ReachInOn G S m (orbit k).1 (orbit (k + m)).1 := by
    intro m
    induction m with
    | zero => intro k; exact ⟨(orbit k).2, rfl⟩
    | succ m ih =>
      intro k
      have hstep : orbit (k + 1) = f (orbit k) := by
        dsimp only [orbit]; rw [Function.iterate_succ_apply']
      have hadj : G.adj (orbit k).1 (orbit (k + 1)).1 := by
        rw [hstep]; exact hf (orbit k)
      have hrest : ReachInOn G S m (orbit (k + 1)).1 (orbit (k + (m + 1))).1 := by
        rw [show k + (m + 1) = (k + 1) + m by omega]
        exact ih (k + 1)
      exact ⟨(orbit k).2, (orbit (k + 1)).1, hadj, hrest⟩
  have hcard : S.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
  obtain ⟨i, _, j, _, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => (orbit k.val).2)
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact Or.inl h
    · exact False.elim (hij (Fin.ext h))
    · exact Or.inr h
  rcases hlt_or with hlt | hlt
  · have hw := horbit_walk (j.val - i.val) i.val
    rw [Nat.add_sub_cancel' (le_of_lt hlt), ← heq] at hw
    exact hAc (orbit i.val).1 (orbit i.val).2 (j.val - i.val) (by omega) hw
  · have hw := horbit_walk (i.val - j.val) j.val
    rw [Nat.add_sub_cancel' (le_of_lt hlt), heq] at hw
    exact hAc (orbit j.val).1 (orbit j.val).2 (i.val - j.val) (by omega) hw

/-- Vertex type of the partial twin blow-up replacing each vertex in `S` by `c + 1` independent
twins and each vertex outside `S` by a singleton. -/
abbrev CloneVert (V : Type*) [DecidableEq V] (S : Finset V) (c : ℕ) :=
  Σ v : V, Fin (if v ∈ S then c + 1 else 1)

/-- Partial twin blow-up `G^(c)` on `S`: complete joins `I_u ⇒ I_v` iff `u →_G v`, edgeless fibers. -/
def partialClone [DecidableEq V] (G : Digraph V) (S : Finset V) (c : ℕ) :
    Digraph (CloneVert V S c) where
  adj x y := G.adj x.1 y.1
  loopless x := G.loopless x.1

lemma partialClone_card [Fintype V] [DecidableEq V] (S : Finset V) (c : ℕ) :
    Fintype.card (CloneVert V S c) = Fintype.card V + c * S.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∀ v : V, (if v ∈ S then c + 1 else 1) = 1 + (if v ∈ S then c else 0) := by
    intro v; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
  rw [hfilt, mul_comm]

lemma partialClone_qFree [DecidableEq V] {G : Digraph V} {S : Finset V} {c q : ℕ}
    (hQ : QFree G q) : QFree (partialClone G S c) q := by
  have hproj : ∀ {k : ℕ} {x y : CloneVert V S c},
      ReachIn (partialClone G S c) k x y → ReachIn G k x.1 y.1 := by
    intro k
    induction k with
    | zero => intro x y h; exact congrArg Sigma.fst h
    | succ k ih => rintro x y ⟨z, hxz, hzy⟩; exact ⟨z.1, hxz, ih hzy⟩
  intro m hm1 hmq ⟨x, hcyc⟩
  exact hQ m hm1 hmq ⟨x.1, hproj hcyc⟩

lemma partialClone_acyclic_first_layers [Fintype V] [DecidableEq V]
    {G : Digraph V} {S : Finset V} {c : ℕ}
    (hAc : ∀ v : V, IsAcyclicOn G (G.outN {v})) :
    ∀ x : CloneVert V S c,
      IsAcyclicOn (partialClone G S c) ((partialClone G S c).outN {x}) := by
  intro x
  have hmem : ∀ {y : CloneVert V S c}, y ∈ (partialClone G S c).outN {x} → y.1 ∈ G.outN {x.1} := by
    intro y hy
    rcases ((partialClone G S c).mem_outN).1 hy with ⟨a, ha, hay⟩
    rw [Finset.mem_singleton.1 ha] at hay
    exact (G.mem_outN).2 ⟨x.1, Finset.mem_singleton_self x.1, hay⟩
  have hproj : ∀ {k : ℕ} {u w : CloneVert V S c},
      ReachInOn (partialClone G S c) ((partialClone G S c).outN {x}) k u w →
      ReachInOn G (G.outN {x.1}) k u.1 w.1 := by
    intro k
    induction k with
    | zero => intro u w h; exact ⟨hmem h.1, congrArg Sigma.fst h.2⟩
    | succ k ih => rintro u w ⟨hu, z, huz, hzw⟩; exact ⟨hmem hu, z.1, huz, ih hzw⟩
  intro y hy k hk hw
  exact hAc x.1 y.1 (hmem hy) k hk (hproj hw)

lemma partialClone_outDeg [Fintype V] [DecidableEq V]
    (G : Digraph V) (S : Finset V) (c : ℕ) (x : CloneVert V S c) :
    ((partialClone G S c).outN {x}).card = (G.outN {x.1}).card + c * (G.outN {x.1} ∩ S).card := by
  have hcard : ((partialClone G S c).outN {x}).card =
      ∑ v ∈ G.outN {x.1}, (if v ∈ S then c + 1 else 1) := by
    have heq : (partialClone G S c).outN {x} =
        (G.outN {x.1}).sigma (fun v => (Finset.univ : Finset (Fin (if v ∈ S then c + 1 else 1)))) := by
      ext y
      simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
        Finset.mem_sigma, Finset.mem_univ, and_true]
      rfl
    rw [heq, Finset.card_sigma]
    simp
  rw [hcard]
  have h1 : ∀ v : V, (if v ∈ S then c + 1 else 1) = 1 + (if v ∈ S then c else 0) := by
    intro v; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : (G.outN {x.1}).filter (· ∈ S) = G.outN {x.1} ∩ S := by ext v; simp
  rw [hfilt, mul_comm]

/-- **General Target-Shell Cloning Lift Theorem:**
Given a `QFree(q)` digraph `D` with acyclic first layers (`∀ v, IsAcyclicOn D (D.outN {v})`),
a vertex subset `U : Finset V`, a low-degree final layer `F : Finset V`, and a clone target
`S : Finset ↥U` containing every `D[U]`-out-neighbor of every vertex in `F`, if:
- every `u ∈ U \ F` satisfies `d - t ≤ |N_D^+(u) ∩ U|`,
- every `u ∈ F` satisfies `d - 2 * t ≤ |N_D^+(u) ∩ U|`,
then cloning `S` into `c + 1` independent twins inside `G = D.induce U` yields a `QFree(q)`
acyclic-first-layer digraph `Gc = partialClone G S c` of exact order `|U| + c * |S|` lifting
minimum out-degree to at least `min (d - t) ((c + 1) * (d - 2 * t))`. -/
theorem target_shell_cloning_lift [Fintype V] [DecidableEq V]
    {q d t c : ℕ} (D : Digraph V)
    (hQ : QFree D q)
    (hAc_all : ∀ v : V, IsAcyclicOn D (D.outN {v}))
    (U F : Finset V) (S : Finset ↥U)
    (hint : ∀ u ∈ U, u ∉ F → d - t ≤ (D.outN {u} ∩ U).card)
    (hfin : ∀ u ∈ U, u ∈ F → d - 2 * t ≤ (D.outN {u} ∩ U).card)
    (htarget : ∀ u : ↥U, u.1 ∈ F → (D.induce U).outN {u} ⊆ S) :
    let G : Digraph ↥U := D.induce U
    let Gc : Digraph (CloneVert ↥U S c) := partialClone G S c
    QFree Gc q ∧
    (∀ v : CloneVert ↥U S c, IsAcyclicOn Gc (Gc.outN {v})) ∧
    Fintype.card (CloneVert ↥U S c) = U.card + c * S.card ∧
    (∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ (Gc.outN {v}).card) := by
  intro G Gc
  have hG_qFree : QFree G q := qFree_induce hQ U
  have hG_ac : ∀ u : ↥U, IsAcyclicOn G (G.outN {u}) := by
    intro u
    have hmem : ∀ {v : ↥U}, v ∈ G.outN {u} → v.1 ∈ D.outN {u.1} := by
      intro v hv
      rcases (G.mem_outN).1 hv with ⟨a, ha, hav⟩
      rw [Finset.mem_singleton.1 ha] at hav
      exact (D.mem_outN).2 ⟨u.1, Finset.mem_singleton_self u.1, hav⟩
    have hproj : ∀ {k : ℕ} {v w : ↥U},
        ReachInOn G (G.outN {u}) k v w → ReachInOn D (D.outN {u.1}) k v.1 w.1 := by
      intro k
      induction k with
      | zero => intro v w h; exact ⟨hmem h.1, congrArg Subtype.val h.2⟩
      | succ k ih => rintro v w ⟨hv, z, hvz, hzw⟩; exact ⟨hmem hv, z.1, hvz, ih hzw⟩
    intro v hv k hk hw
    exact hAc_all u.1 v.1 (hmem hv) k hk (hproj hw)
  have hG_outDeg : ∀ u : ↥U, (G.outN {u}).card = (D.outN {u.1} ∩ U).card := by
    intro u
    refine Finset.card_nbij Subtype.val ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton,
        exists_eq_left] at hw ⊢
      exact ⟨hw, w.2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton,
        exists_eq_left] at hw
      exact ⟨⟨w, hw.2⟩,
        (by
          simp only [Finset.mem_coe, Digraph.mem_outN, Finset.mem_singleton, exists_eq_left]
          exact hw.1),
        rfl⟩
  have hGc_card : Fintype.card (CloneVert ↥U S c) = U.card + c * S.card := by
    rw [partialClone_card, Fintype.card_coe]
  have hGc_deg : ∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ (Gc.outN {v}).card := by
    intro v
    rw [partialClone_outDeg, hG_outDeg]
    by_cases hvF : v.1.1 ∈ F
    · have hsubS : G.outN {v.1} ⊆ S := htarget v.1 hvF
      have hinter : (G.outN {v.1} ∩ S).card = (D.outN {v.1.1} ∩ U).card := by
        rw [Finset.inter_eq_left.mpr hsubS, hG_outDeg v.1]
      rw [hinter]
      have h1 : d - 2 * t ≤ (D.outN {v.1.1} ∩ U).card := hfin v.1.1 v.1.2 hvF
      have hmul : (c + 1) * (d - 2 * t) ≤
          (D.outN {v.1.1} ∩ U).card + c * (D.outN {v.1.1} ∩ U).card := by
        have : (D.outN {v.1.1} ∩ U).card + c * (D.outN {v.1.1} ∩ U).card =
            (c + 1) * (D.outN {v.1.1} ∩ U).card := by ring
        rw [this]
        exact Nat.mul_le_mul_left (c + 1) h1
      exact (min_le_right _ _).trans hmul
    · have h1 : d - t ≤ (D.outN {v.1.1} ∩ U).card := hint v.1.1 v.1.2 hvF
      exact (min_le_left _ _).trans (h1.trans (Nat.le_add_right _ _))
  exact ⟨partialClone_qFree hG_qFree, partialClone_acyclic_first_layers hG_ac, hGc_card, hGc_deg⟩

/-- **Target-Shell Cloning Threshold Corollary:**
Given any order constant `aq > 0` satisfying `|V(H)| ≥ aq * q * δ^+(H) + 1` on `QFree(q)`
acyclic-first-layer digraphs, whenever `c : ℕ` satisfies `t ≤ (c / (2c + 1)) d` and
`t ≤ ((aq q - ⌈q/2⌉ - 2c) / (aq q + c)) d`, no collision gap `r < ⌈q/2⌉` can occur. -/
theorem target_shell_cloning_threshold {q d t c r n_Gc : ℕ} {aq : ℝ}
    (hd : 2 * t < d)
    (haq_pos : 0 < aq * (q : ℝ) + (c : ℝ))
    (ht1 : (t : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) * (d : ℝ))
    (ht2 : (t : ℝ) ≤ (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ))
    (hcard_le : n_Gc ≤ (r + 1 + 2 * c) * d + c * t - 1)
    (horder : aq * (q : ℝ) * (min (d - t) ((c + 1) * (d - 2 * t)) : ℕ) + 1 ≤ (n_Gc : ℝ)) :
    (q + 1) / 2 ≤ r := by
  have h2c1 : (0 : ℝ) < 2 * (c : ℝ) + 1 := by positivity
  have hmin_eq : min (d - t) ((c + 1) * (d - 2 * t)) = d - t := by
    apply min_eq_left
    have hreal : ((d : ℝ) - (t : ℝ)) ≤ ((c : ℝ) + 1) * ((d : ℝ) - 2 * (t : ℝ)) := by
      have h1 : (t : ℝ) * (2 * (c : ℝ) + 1) ≤ (c : ℝ) * (d : ℝ) := by
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have := (le_div_iff₀ h2c1).mp (by
          calc (t : ℝ) / (d : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) := by
                rw [div_le_iff₀ hdpos]; exact ht1)
        rw [div_mul_eq_mul_div, div_le_iff₀ hdpos] at this
        linarith
      linarith
    have hcast1 : (((d - t : ℕ) : ℝ)) = (d : ℝ) - (t : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((((c + 1) * (d - 2 * t) : ℕ) : ℝ)) = ((c : ℝ) + 1) * ((d : ℝ) - 2 * (t : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    exact_mod_cast (by linarith only [hreal, hcast1, hcast2] :
      ((d - t : ℕ) : ℝ) ≤ (((c + 1) * (d - 2 * t) : ℕ) : ℝ))
  rw [hmin_eq] at horder
  have hcast_dt : ((d - t : ℕ) : ℝ) = (d : ℝ) - (t : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hcast_dt] at horder
  have hpos_rhs : 1 ≤ (r + 1 + 2 * c) * d + c * t := by
    have : 1 ≤ d := by omega
    nlinarith
  have hcard_real : (n_Gc : ℝ) ≤ (((r : ℝ) + 1 + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) - 1 := by
    have hle : (n_Gc : ℝ) ≤ (((r + 1 + 2 * c) * d + c * t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_sub hpos_rhs] at hle
    push_cast at hle
    linarith
  by_contra hlt
  push Not at hlt
  have hr1_le : (r : ℝ) + 1 ≤ (((q + 1) / 2 : ℕ) : ℝ) := by
    have : r + 1 ≤ (q + 1) / 2 := by omega
    exact_mod_cast this
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hbound : (((r : ℝ) + 1 + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) ≤
      (((((q + 1) / 2 : ℕ) : ℝ) + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) := by
    nlinarith
  have hht2_mul : (t : ℝ) * (aq * (q : ℝ) + (c : ℝ)) ≤
      (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) * (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right ht2 (le_of_lt haq_pos)
    have hsimp : (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ) * (aq * (q : ℝ) + (c : ℝ)) =
        (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) * (d : ℝ) := by
      field_simp [ne_of_gt haq_pos]
    linarith only [hmul, hsimp]
  linarith only [horder, hcard_real, hbound, hht2_mul]

end PartialCloning

end DATG.Core.GaloisResidual

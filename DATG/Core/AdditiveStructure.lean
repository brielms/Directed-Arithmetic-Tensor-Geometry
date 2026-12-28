/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.GaloisResidual
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic

/-!
# DATG.Core.AdditiveStructure — Hamidoune Isoperimetric Atoms, Petridis–Plünnecke–Ruzsa, & Kneser's Theorem

Pure, maximum-generality additive, group-theoretic, and digraph-isoperimetric engine for
Directed Arithmetic Tensor Geometry (DATG) — zero conjecture-specific specializations:

1. **Section 1 — Hamidoune's Isoperimetric Atom Method (General Finite Digraphs & Finite Groups):**
   - `k`-separability, exterior `X⁻ = V \ X⁺`, `k`-connectivity `κ_k(G)`, `k`-fragments, `k`-atoms,
     and weighted variants built directly on `DATG.Core.GaloisResidual.expansion_submodular` and
     `weightedExpansion_submodular`.
   - Submodular Fragment Uncrossing (`kFragment_uncrossing`, `weightedFragment_uncrossing`),
     opposite-digraph connectivity duality (`isoperimetricKappa_op_eq`), and Hamidoune's
     `1`-Atom Intersection & Disjointness Theorems (`oneAtom_inter_bound`,
     `oneAtom_subset_of_le_exterior`, `oneAtom_disjoint_of_minCard_le_op`,
     `oneAtom_disjoint_self_or_op`).
   - Digraph automorphism subgroup `digraphAutSubgroup G`, vertex-transitivity, and
     **Hamidoune's Vertex-Transitive Atom Partition** (equal-cardinality imprimitivity blocks
     with `|A| ∣ |V|` and vertex-transitive induced subdigraphs of internal out-degree
     `≥ d - κ_1(G)`).
   - General **Cayley Digraphs** `cayleyDigraph Γ S` on arbitrary (possibly non-Abelian) finite
     groups `[Group Γ]`, **Hamidoune's Cayley Atom Subgroup Theorem** (unique `1`-atom containing
     `1` is a subgroup `H ≤ Γ`, all `1`-atoms are its left cosets, and `|H| ∣ κ_1`), plus
     unconditional Abelian/self-converse specialization.
   - **General `κ_1`-Connectivity Shell Expansion** (`kappa_shell_expansion_bound`,
     `k_connected_girth_outDeg_bound`), **Cayley Girth–Out-Degree Bound** for arbitrary finite
     groups (`cayley_girth_outDeg_bound`), and **Hamidoune's Vertex-Transitive Girth–Out-Degree
     Theorem (1981)** (`vertexTransitive_girth_outDeg_bound`) via the automorphism-group Cayley
     lift.

2. **Section 2 — Petridis's 1-Page Plünnecke–Ruzsa Theory (`[AddCommGroup G]` & `[CommGroup G]`):**
   - Existence of Petridis minimizers (`exists_petridis_minimizer_add`), Petridis's Lemma
     (`petridis_lemma_add`, `petridis_lemma_mul`), exact `ℕ` and `ℝ` iterated Plünnecke–Ruzsa
     inequalities (`petridis_iterated_nat`, `pluennecke_ruzsa_nat`, `pluennecke_ruzsa_real`,
     `pluennecke_ruzsa_diff_sum_nat`, `pluennecke_ruzsa_diff_sum_real`), and Ruzsa's Triangle
     Inequality (`ruzsa_triangle_sub`).
   - **Directed Expansion / Cayley Bridge** translating Petridis–Plünnecke–Ruzsa directly into
     `GaloisResidual.reachBall` growth bounds on Abelian Cayley digraphs
     (`reachBall_cayleyDigraph_eq_mul_pow`, `cayley_comm_reachBall_pluennecke_nat`,
     `cayley_comm_reachBall_pluennecke_real`).

3. **Section 3 — Kneser's Addition Theorem (1953) (Arbitrary Abelian Groups `[AddCommGroup G]`):**
   - Stabilizer subgroup `stab S` and finite stabilizer set `stabFinset S` with fundamental
     divisibility and invariance properties (`card_stabFinset_dvd_card`, `add_stabFinset_self`,
     `card_add_subgroup_eq_card_image_mul`).
   - Full **Kneser's Addition Theorem** (`kneser_add`, `kneser_add_weak`) for arbitrary
     (finite or infinite) Abelian groups via a self-contained convergent-pair induction.
   - **$h$-Fold Iterated Kneser Theorem** (`kneser_iterated_add`), **Cauchy–Davenport over
     `ZMod p`** as an instant corollary (`cauchy_davenport_of_kneser`), and a short Kneser-based
     Abelian Cayley girth–out-degree proof (`abelian_cayley_girth_outDeg_bound_via_kneser`).

4. **Section 4 — Group-Free Directed Absorbing-Tube Exact Cancellation & Cloning Lift:**
   - 2-step excess set `excessSet` and exact final-shell degree-loss cancellation
     (`absorbing_tube_degree_loss`) along minimal collision gaps of acyclic-first-layer sink-chain
     orbits in `d`-out-regular `QFree(q)` digraphs.
   - Composed tube-cloning lift (`absorbing_tube_cloning_lift`) pairing
     `absorbing_tube_degree_loss` with `DATG.Core.GaloisResidual.target_shell_cloning_lift`.
-/

open Finset
open scoped BigOperators Classical Pointwise

namespace DATG.Core.AdditiveStructure

open DATG.Core.Coverage
open DATG.Core.GaloisResidual

/-! ## Section 1: Hamidoune's Isoperimetric Atom Method (General Digraphs & Finite Groups) -/

section IsoperimetricAtoms

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exterior `X⁻ = V \ X⁺` of a vertex subset `X` in a finite loopless digraph `G`. -/
noncomputable def exterior (G : Digraph V) (X : Finset V) : Finset V :=
  Finset.univ \ closedOut G X

@[simp]
lemma mem_exterior {G : Digraph V} {X : Finset V} {y : V} :
    y ∈ exterior G X ↔ y ∉ closedOut G X := by
  simp [exterior]

lemma card_closedOut_add_card_exterior (G : Digraph V) (X : Finset V) :
    (closedOut G X).card + (exterior G X).card = Fintype.card V := by
  unfold exterior
  have hsub : closedOut G X ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.card_sdiff_add_card_eq_card hsub
  simpa [Finset.card_univ, add_comm] using h

lemma card_add_expansion_add_exterior (G : Digraph V) (X : Finset V) :
    X.card + expansion G X + (exterior G X).card = Fintype.card V := by
  have h1 : (closedOut G X).card = X.card + expansion G X := by
    have h := sum_closedOut_eq_add_weightedExpansion G (fun _ => 1) X
    simpa [weightedExpansion_ones] using h
  have h2 := card_closedOut_add_card_exterior G X
  omega

lemma exterior_anti (G : Digraph V) {X Y : Finset V} (h : X ⊆ Y) :
    exterior G Y ⊆ exterior G X := by
  intro y hy
  exact mem_exterior.2 fun hyX => (mem_exterior.1 hy) (closedOut_mono G h hyX)

/-- `k`-separability: both `X` and its exterior `V \ X⁺` have cardinality at least `k`. -/
def IsKSeparable (G : Digraph V) (k : ℕ) (X : Finset V) : Prop :=
  k ≤ X.card ∧ k ≤ (exterior G X).card

/-- Existence of at least one `k`-separable vertex subset in `G`. -/
def HasKSeparable (G : Digraph V) (k : ℕ) : Prop :=
  ∃ X : Finset V, IsKSeparable G k X

/-- Isoperimetric `k`-connectivity `κ_k(G) = min { |∂^+ X| : X is k-separable }`. -/
noncomputable def isoperimetricKappa (G : Digraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset V, IsKSeparable G k X ∧ expansion G X = m}

/-- A `k`-fragment of `G` is a `k`-separable set achieving minimum out-expansion `κ_k(G)`. -/
def IsKFragment (G : Digraph V) (k : ℕ) (X : Finset V) : Prop :=
  IsKSeparable G k X ∧ expansion G X = isoperimetricKappa G k

/-- A `k`-atom of `G` is a minimum-cardinality `k`-fragment of `G`. -/
def IsKAtom (G : Digraph V) (k : ℕ) (X : Finset V) : Prop :=
  IsKFragment G k X ∧ ∀ Y : Finset V, IsKFragment G k Y → X.card ≤ Y.card

/-- Minimum cardinality of a `1`-fragment of `G`. -/
noncomputable def minOneFragmentCard (G : Digraph V) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset V, IsKFragment G 1 X ∧ X.card = m}

/-- Vertex-weighted isoperimetric `k`-connectivity `κ_{k,w}(G)`. -/
noncomputable def weightedKappa (G : Digraph V) (w : V → ℕ) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset V, IsKSeparable G k X ∧ weightedExpansion G w X = m}

/-- A weighted `k`-fragment of `(G, w)`. -/
def IsWeightedKFragment (G : Digraph V) (w : V → ℕ) (k : ℕ) (X : Finset V) : Prop :=
  IsKSeparable G k X ∧ weightedExpansion G w X = weightedKappa G w k

lemma isoperimetricKappa_le {G : Digraph V} {k : ℕ} {X : Finset V} (hX : IsKSeparable G k X) :
    isoperimetricKappa G k ≤ expansion G X :=
  Nat.sInf_le ⟨X, hX, rfl⟩

lemma weightedKappa_le {G : Digraph V} {w : V → ℕ} {k : ℕ} {X : Finset V}
    (hX : IsKSeparable G k X) :
    weightedKappa G w k ≤ weightedExpansion G w X :=
  Nat.sInf_le ⟨X, hX, rfl⟩

lemma exists_isKFragment {G : Digraph V} {k : ℕ} (hsep : HasKSeparable G k) :
    ∃ X : Finset V, IsKFragment G k X := by
  have hne : {m : ℕ | ∃ X : Finset V, IsKSeparable G k X ∧ expansion G X = m}.Nonempty := by
    rcases hsep with ⟨X, hX⟩
    exact ⟨expansion G X, X, hX, rfl⟩
  exact Nat.sInf_mem hne

lemma exists_isKAtom {G : Digraph V} {k : ℕ} (hsep : HasKSeparable G k) :
    ∃ A : Finset V, IsKAtom G k A := by
  let frags : Finset (Finset V) := Finset.univ.filter (IsKFragment G k)
  obtain ⟨X₀, hX₀⟩ := exists_isKFragment hsep
  have hne : frags.Nonempty := ⟨X₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hX₀⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := frags.exists_min_image Finset.card hne
  refine ⟨A, (Finset.mem_filter.1 hA_mem).2, fun Y hY => ?_⟩
  exact hA_min Y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hY⟩)

lemma isKAtom_card_eq_minOneFragmentCard {G : Digraph V} {A : Finset V} (hA : IsKAtom G 1 A) :
    A.card = minOneFragmentCard G := by
  apply le_antisymm
  · have hne : {m : ℕ | ∃ X : Finset V, IsKFragment G 1 X ∧ X.card = m}.Nonempty :=
      ⟨A.card, A, hA.1, rfl⟩
    obtain ⟨X, hX, hXcard⟩ := Nat.sInf_mem hne
    unfold minOneFragmentCard
    rw [← hXcard]
    exact hA.2 X hX
  · exact Nat.sInf_le ⟨A, hA.1, rfl⟩

lemma isKAtom_card_eq {G : Digraph V} {k : ℕ} {A B : Finset V}
    (hA : IsKAtom G k A) (hB : IsKAtom G k B) : A.card = B.card :=
  le_antisymm (hA.2 B hB.1) (hB.2 A hA.1)

/-- **Weighted Submodular Fragment Uncrossing Theorem:**
If `X` and `Y` are weighted `k`-fragments whose intersection has size `≥ k` and whose union
has exterior of size `≥ k`, then both `X ∩ Y` and `X ∪ Y` are weighted `k`-fragments. -/
theorem weightedFragment_uncrossing {G : Digraph V} {w : V → ℕ} {k : ℕ} {X Y : Finset V}
    (hX : IsWeightedKFragment G w k X) (hY : IsWeightedKFragment G w k Y)
    (hinter : k ≤ (X ∩ Y).card) (hunion_ext : k ≤ (exterior G (X ∪ Y)).card) :
    IsWeightedKFragment G w k (X ∩ Y) ∧ IsWeightedKFragment G w k (X ∪ Y) := by
  have hsep_inter : IsKSeparable G k (X ∩ Y) :=
    ⟨hinter, hX.1.2.trans (Finset.card_le_card (exterior_anti G Finset.inter_subset_left))⟩
  have hsep_union : IsKSeparable G k (X ∪ Y) :=
    ⟨hX.1.1.trans (Finset.card_le_card Finset.subset_union_left), hunion_ext⟩
  have hle_inter := weightedKappa_le (w := w) hsep_inter
  have hle_union := weightedKappa_le (w := w) hsep_union
  have hsub := weightedExpansion_submodular G w X Y
  rw [hX.2, hY.2] at hsub
  exact ⟨⟨hsep_inter, by omega⟩, ⟨hsep_union, by omega⟩⟩

/-- **Submodular Fragment Uncrossing Theorem:**
If `X` and `Y` are `k`-fragments with `k ≤ |X ∩ Y|` and `k ≤ |V \ (X ∪ Y)⁺|`, then both
`X ∩ Y` and `X ∪ Y` are `k`-fragments. -/
theorem kFragment_uncrossing {G : Digraph V} {k : ℕ} {X Y : Finset V}
    (hX : IsKFragment G k X) (hY : IsKFragment G k Y)
    (hinter : k ≤ (X ∩ Y).card) (hunion_ext : k ≤ (exterior G (X ∪ Y)).card) :
    IsKFragment G k (X ∩ Y) ∧ IsKFragment G k (X ∪ Y) := by
  have hsep_inter : IsKSeparable G k (X ∩ Y) :=
    ⟨hinter, hX.1.2.trans (Finset.card_le_card (exterior_anti G Finset.inter_subset_left))⟩
  have hsep_union : IsKSeparable G k (X ∪ Y) :=
    ⟨hX.1.1.trans (Finset.card_le_card Finset.subset_union_left), hunion_ext⟩
  have hle_inter := isoperimetricKappa_le hsep_inter
  have hle_union := isoperimetricKappa_le hsep_union
  have hsub := expansion_submodular G X Y
  rw [hX.2, hY.2] at hsub
  exact ⟨⟨hsep_inter, by omega⟩, ⟨hsep_union, by omega⟩⟩

/-! ### Duality with the opposite digraph `G.op` -/

omit [Fintype V] [DecidableEq V] in
lemma op_op (G : Digraph V) : G.op.op = G := by
  ext u v; rfl

lemma outBoundary_op_exterior_subset (G : Digraph V) (X : Finset V) :
    outBoundary G.op (exterior G X) ⊆ outBoundary G X := by
  intro u hu
  rcases mem_outBoundary.1 hu with ⟨hu_not_ext, y, hy_ext, huy⟩
  have hu_cl : u ∈ closedOut G X := by
    by_contra hnc
    exact hu_not_ext (mem_exterior.2 hnc)
  have hu_not_X : u ∉ X := by
    intro huX
    exact (mem_exterior.1 hy_ext) (mem_closedOut.2 (Or.inr ⟨u, huX, huy⟩))
  exact Finset.mem_sdiff.2 ⟨hu_cl, hu_not_X⟩

lemma subset_exterior_op_exterior (G : Digraph V) (X : Finset V) :
    X ⊆ exterior G.op (exterior G X) := by
  intro x hx
  rw [mem_exterior, mem_closedOut]
  rintro (hx_ext | ⟨y, hy_ext, hxy⟩)
  · exact (mem_exterior.1 hx_ext) (subset_closedOut G X hx)
  · exact (mem_exterior.1 hy_ext) (mem_closedOut.2 (Or.inr ⟨x, hx, hxy⟩))

lemma isKSeparable_op_exterior {G : Digraph V} {k : ℕ} {X : Finset V}
    (hX : IsKSeparable G k X) : IsKSeparable G.op k (exterior G X) :=
  ⟨hX.2, hX.1.trans (Finset.card_le_card (subset_exterior_op_exterior G X))⟩

lemma expansion_op_exterior_le (G : Digraph V) (X : Finset V) :
    expansion G.op (exterior G X) ≤ expansion G X :=
  Finset.card_le_card (outBoundary_op_exterior_subset G X)

lemma hasKSeparable_op_iff (G : Digraph V) (k : ℕ) :
    HasKSeparable G.op k ↔ HasKSeparable G k := by
  constructor
  · rintro ⟨X, hX⟩
    have h := isKSeparable_op_exterior hX
    rw [op_op] at h
    exact ⟨exterior G.op X, h⟩
  · rintro ⟨X, hX⟩
    exact ⟨exterior G X, isKSeparable_op_exterior hX⟩

/-- **Opposite-Digraph Connectivity Duality:** `κ_k(G.op) = κ_k(G)` for every finite digraph `G`. -/
theorem isoperimetricKappa_op_eq (G : Digraph V) (k : ℕ) :
    isoperimetricKappa G.op k = isoperimetricKappa G k := by
  by_cases hsep : HasKSeparable G k
  · apply le_antisymm
    · obtain ⟨X, hX⟩ := exists_isKFragment hsep
      have h1 := isoperimetricKappa_le (isKSeparable_op_exterior hX.1)
      have h2 := expansion_op_exterior_le G X
      rw [hX.2] at h2
      exact h1.trans h2
    · obtain ⟨Y, hY⟩ := exists_isKFragment ((hasKSeparable_op_iff G k).2 hsep)
      have h1 := isoperimetricKappa_le (isKSeparable_op_exterior hY.1)
      have h2 := expansion_op_exterior_le G.op Y
      rw [op_op] at h1 h2
      rw [hY.2] at h2
      exact h1.trans h2
  · have hsep_op : ¬ HasKSeparable G.op k := by rwa [hasKSeparable_op_iff]
    have hempty1 : {m : ℕ | ∃ X : Finset V, IsKSeparable G k X ∧ expansion G X = m} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨X, hX, _⟩; exact hsep ⟨X, hX⟩
    have hempty2 : {m : ℕ | ∃ X : Finset V, IsKSeparable G.op k X ∧ expansion G.op X = m} = ∅ := by
      ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨X, hX, _⟩; exact hsep_op ⟨X, hX⟩
    simp [isoperimetricKappa, hempty1, hempty2]

lemma isKFragment_op_exterior {G : Digraph V} {k : ℕ} {X : Finset V}
    (hX : IsKFragment G k X) : IsKFragment G.op k (exterior G X) := by
  have hsep := isKSeparable_op_exterior hX.1
  have hle := isoperimetricKappa_le hsep
  have hge := expansion_op_exterior_le G X
  rw [hX.2, ← isoperimetricKappa_op_eq G k] at hge
  exact ⟨hsep, le_antisymm hge hle⟩

/-! ### Hamidoune's 1-Atom Intersection & Disjointness Theorems -/

/-- **General 1-Atom Intersection Bound:**
If `A` is a `1`-atom and `F` is any `1`-fragment of `G` with `(A ∩ F).Nonempty` and `¬ A ⊆ F`,
then `|A ∩ F| + |V \ F⁺| + 1 ≤ |A|`. -/
theorem oneAtom_inter_bound {G : Digraph V} {A F : Finset V}
    (hA : IsKAtom G 1 A) (hF : IsKFragment G 1 F)
    (hne : (A ∩ F).Nonempty) (hnsub : ¬ A ⊆ F) :
    (A ∩ F).card + (exterior G F).card + 1 ≤ A.card := by
  have hlt : (A ∩ F).card < A.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, ?_⟩)
    intro heq
    exact hnsub (heq ▸ Finset.inter_subset_right)
  have hsep_inter : IsKSeparable G 1 (A ∩ F) :=
    ⟨Finset.card_pos.2 hne,
      hA.1.1.2.trans (Finset.card_le_card (exterior_anti G Finset.inter_subset_left))⟩
  have hgt_exp : isoperimetricKappa G 1 + 1 ≤ expansion G (A ∩ F) := by
    by_contra hle
    have heq : expansion G (A ∩ F) = isoperimetricKappa G 1 := by
      have hge := isoperimetricKappa_le hsep_inter
      omega
    have hfrag : IsKFragment G 1 (A ∩ F) := ⟨hsep_inter, heq⟩
    have hmin := hA.2 (A ∩ F) hfrag
    omega
  -- If `exterior G (A ∪ F)` were nonempty, uncrossing would make `A ∩ F` a `1`-fragment.
  have hext_empty : (exterior G (A ∪ F)).card = 0 := by
    by_contra hpos
    have hge1 : 1 ≤ (exterior G (A ∪ F)).card := by omega
    have hunc := kFragment_uncrossing hA.1 hF (Finset.card_pos.2 hne) hge1
    have hmin := hA.2 (A ∩ F) hunc.1
    omega
  have hunion_cl : (closedOut G A ∪ closedOut G F).card = Fintype.card V := by
    have h := card_closedOut_add_card_exterior G (A ∪ F)
    rw [hext_empty, add_zero, closedOut_union] at h
    exact h
  have hinter_cl : (closedOut G (A ∩ F)).card ≤ (closedOut G A ∩ closedOut G F).card :=
    Finset.card_le_card (closedOut_inter_subset G A F)
  have hcl_inter_eq : (closedOut G (A ∩ F)).card = (A ∩ F).card + expansion G (A ∩ F) := by
    have h := sum_closedOut_eq_add_weightedExpansion G (fun _ => 1) (A ∩ F)
    simpa [weightedExpansion_ones] using h
  have hcl_A : (closedOut G A).card = A.card + isoperimetricKappa G 1 := by
    have h := sum_closedOut_eq_add_weightedExpansion G (fun _ => 1) A
    simpa [weightedExpansion_ones, hA.1.2] using h
  have hcl_F : (closedOut G F).card + (exterior G F).card = Fintype.card V :=
    card_closedOut_add_card_exterior G F
  have hinc := Finset.card_union_add_card_inter (closedOut G A) (closedOut G F)
  omega

/-- **Hamidoune's Atom–Fragment Inclusion Theorem:**
If `A` is a `1`-atom, `F` is a `1`-fragment with `|A| ≤ |V \ F⁺|`, and `A ∩ F ≠ ∅`, then `A ⊆ F`. -/
theorem oneAtom_subset_of_le_exterior {G : Digraph V} {A F : Finset V}
    (hA : IsKAtom G 1 A) (hF : IsKFragment G 1 F)
    (hne : (A ∩ F).Nonempty) (hle : A.card ≤ (exterior G F).card) : A ⊆ F := by
  by_contra hnsub
  have h := oneAtom_inter_bound hA hF hne hnsub
  omega

/-- **Hamidoune's 1-Atom Disjointness Theorem (Cardinality Criterion):**
Distinct `1`-atoms `A, B` with `2 * |A| + κ_1(G) ≤ |V|` are disjoint. -/
theorem oneAtom_disjoint_of_two_mul_add_kappa_le {G : Digraph V} {A B : Finset V}
    (hA : IsKAtom G 1 A) (hB : IsKAtom G 1 B) (hcard : 2 * A.card + isoperimetricKappa G 1 ≤ Fintype.card V)
    (hne : A ≠ B) : Disjoint A B := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hinter
  have hne_inter : (A ∩ B).Nonempty := Finset.nonempty_iff_ne_empty.2 hinter
  have hAB : A.card = B.card := isKAtom_card_eq hA hB
  have hBext : B.card + isoperimetricKappa G 1 + (exterior G B).card = Fintype.card V := by
    have h := card_add_expansion_add_exterior G B
    rwa [hB.1.2] at h
  have hsub : A ⊆ B := oneAtom_subset_of_le_exterior hA hB.1 hne_inter (by omega)
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

/-- **Hamidoune's 1-Atom Disjointness Theorem (Minimal-Side Criterion):**
Whenever `a(G) ≤ a(G.op)` (minimum positive `1`-fragment size ≤ minimum negative `1`-fragment size),
any two distinct `1`-atoms of `G` are disjoint, and any `1`-atom meeting a `1`-fragment is contained
in it. -/
theorem oneAtom_disjoint_of_minCard_le_op {G : Digraph V}
    (hmin : minOneFragmentCard G ≤ minOneFragmentCard G.op)
    {A B : Finset V} (hA : IsKAtom G 1 A) (hB : IsKAtom G 1 B) (hne : A ≠ B) :
    Disjoint A B := by
  have hBext_frag : IsKFragment G.op 1 (exterior G B) := isKFragment_op_exterior hB.1
  have hmin_op_le : minOneFragmentCard G.op ≤ (exterior G B).card :=
    Nat.sInf_le ⟨exterior G B, hBext_frag, rfl⟩
  have hA_le_ext : A.card ≤ (exterior G B).card := by
    rw [isKAtom_card_eq_minOneFragmentCard hA]
    exact hmin.trans hmin_op_le
  have hAB : A.card = B.card := isKAtom_card_eq hA hB
  have hBext : B.card + isoperimetricKappa G 1 + (exterior G B).card = Fintype.card V := by
    have h := card_add_expansion_add_exterior G B
    rwa [hB.1.2] at h
  exact oneAtom_disjoint_of_two_mul_add_kappa_le hA hB (by omega) hne

/-- **Universal 1-Atom Disjointness Dichotomy:**
On EVERY finite loopless digraph `G`, either all distinct `1`-atoms of `G` are pairwise disjoint
or all distinct `1`-atoms of `G.op` are pairwise disjoint. -/
theorem oneAtom_disjoint_self_or_op (G : Digraph V) :
    (∀ A B : Finset V, IsKAtom G 1 A → IsKAtom G 1 B → A ≠ B → Disjoint A B) ∨
    (∀ A B : Finset V, IsKAtom G.op 1 A → IsKAtom G.op 1 B → A ≠ B → Disjoint A B) := by
  rcases le_total (minOneFragmentCard G) (minOneFragmentCard G.op) with h | h
  · exact Or.inl fun A B hA hB hne => oneAtom_disjoint_of_minCard_le_op h hA hB hne
  · right
    intro A B hA hB hne
    have h' : minOneFragmentCard G.op ≤ minOneFragmentCard G.op.op := by rwa [op_op]
    exact oneAtom_disjoint_of_minCard_le_op h' hA hB hne

/-! ### Digraph Automorphisms, Self-Converse Digraphs, & Vertex-Transitive Atom Partition -/

/-- A permutation `σ : Equiv.Perm V` is a digraph automorphism of `G` iff it preserves `G.adj`. -/
def IsDigraphAut (G : Digraph V) (σ : Equiv.Perm V) : Prop :=
  ∀ u v : V, G.adj u v ↔ G.adj (σ u) (σ v)

/-- The automorphism subgroup `Aut(G) ≤ Equiv.Perm V` of a digraph `G`. -/
def digraphAutSubgroup (G : Digraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | IsDigraphAut G σ}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ u v => (hτ u v).trans (hσ (τ u) (τ v))
  inv_mem' := fun {σ} hσ u v => by
    have h := hσ (σ⁻¹ u) (σ⁻¹ v)
    simpa using h.symm

/-- A digraph `G` is vertex-transitive iff `Aut(G)` acts transitively on `V`. -/
def IsVertexTransitive (G : Digraph V) : Prop :=
  ∀ u v : V, ∃ σ : digraphAutSubgroup G, σ.1 u = v

/-- A digraph `G` is self-converse iff there is a bijection `φ : V ≃ V` with `G ≃ G.op`. -/
def IsSelfConverse (G : Digraph V) : Prop :=
  ∃ φ : V ≃ V, ∀ u v : V, G.adj u v ↔ G.adj (φ v) (φ u)

omit [Fintype V] [DecidableEq V] in
lemma isVertexTransitive_op {G : Digraph V} (hvt : IsVertexTransitive G) :
    IsVertexTransitive G.op := by
  intro u v
  obtain ⟨⟨σ, hσ⟩, huv⟩ := hvt u v
  exact ⟨⟨σ, fun x y => hσ y x⟩, huv⟩

lemma isomorph_closedOut {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) (X : Finset V₁) :
    closedOut G₂ (X.image φ) = (closedOut G₁ X).image φ := by
  ext y
  simp only [mem_closedOut, Finset.mem_image]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨z, ⟨x, hx, rfl⟩, hzy⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · refine ⟨φ.symm y, Or.inr ⟨x, hx, (hφ x (φ.symm y)).2 ?_⟩, φ.apply_symm_apply y⟩
      simpa using hzy
  · rintro ⟨x, hx | ⟨u, hu, hux⟩, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨φ u, ⟨u, hu, rfl⟩, (hφ u x).1 hux⟩

lemma isomorph_exterior {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) (X : Finset V₁) :
    exterior G₂ (X.image φ) = (exterior G₁ X).image φ := by
  ext y
  simp only [mem_exterior, isomorph_closedOut φ hφ X, Finset.mem_image]
  constructor
  · intro hy
    exact ⟨φ.symm y, fun hcl => hy ⟨φ.symm y, hcl, φ.apply_symm_apply y⟩, φ.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩ ⟨z, hz, hzx⟩
    exact hx (φ.injective hzx ▸ hz)

lemma isomorph_expansion {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) (X : Finset V₁) :
    expansion G₂ (X.image φ) = expansion G₁ X := by
  have h1 : (closedOut G₂ (X.image φ)).card = (closedOut G₁ X).card := by
    rw [isomorph_closedOut φ hφ X, Finset.card_image_of_injective _ φ.injective]
  have h2 : (X.image φ).card = X.card := Finset.card_image_of_injective _ φ.injective
  have hs1 := sum_closedOut_eq_add_weightedExpansion G₁ (fun _ => 1) X
  have hs2 := sum_closedOut_eq_add_weightedExpansion G₂ (fun _ => 1) (X.image φ)
  simp only [weightedExpansion_ones, Finset.sum_const, smul_eq_mul, mul_one] at hs1 hs2
  omega

lemma isomorph_isKSeparable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) {k : ℕ} {X : Finset V₁} :
    IsKSeparable G₂ k (X.image φ) ↔ IsKSeparable G₁ k X := by
  unfold IsKSeparable
  rw [isomorph_exterior φ hφ X, Finset.card_image_of_injective _ φ.injective,
    Finset.card_image_of_injective _ φ.injective]

lemma isomorph_kappa_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) (k : ℕ) :
    isoperimetricKappa G₂ k = isoperimetricKappa G₁ k := by
  unfold isoperimetricKappa
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Y, hY, hexp⟩
    refine ⟨Y.image φ.symm, ?_, ?_⟩
    · have hφinv : ∀ u v : V₂, G₂.adj u v ↔ G₁.adj (φ.symm u) (φ.symm v) := fun u v => by
        simpa using (hφ (φ.symm u) (φ.symm v)).symm
      exact (isomorph_isKSeparable φ.symm hφinv).2 hY
    · have hφinv : ∀ u v : V₂, G₂.adj u v ↔ G₁.adj (φ.symm u) (φ.symm v) := fun u v => by
        simpa using (hφ (φ.symm u) (φ.symm v)).symm
      rw [isomorph_expansion φ.symm hφinv Y, hexp]
  · rintro ⟨X, hX, hexp⟩
    exact ⟨X.image φ, (isomorph_isKSeparable φ hφ).2 hX, by rw [isomorph_expansion φ hφ X, hexp]⟩

lemma isomorph_isKFragment {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) {k : ℕ} {X : Finset V₁} :
    IsKFragment G₂ k (X.image φ) ↔ IsKFragment G₁ k X := by
  unfold IsKFragment
  rw [isomorph_isKSeparable φ hφ, isomorph_expansion φ hφ, isomorph_kappa_eq φ hφ]

lemma isomorph_minOneFragmentCard_eq {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : Digraph V₁} {G₂ : Digraph V₂} (φ : V₁ ≃ V₂)
    (hφ : ∀ u v : V₁, G₁.adj u v ↔ G₂.adj (φ u) (φ v)) :
    minOneFragmentCard G₂ = minOneFragmentCard G₁ := by
  unfold minOneFragmentCard
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Y, hY, hcard⟩
    have hφinv : ∀ u v : V₂, G₂.adj u v ↔ G₁.adj (φ.symm u) (φ.symm v) := fun u v => by
      simpa using (hφ (φ.symm u) (φ.symm v)).symm
    exact ⟨Y.image φ.symm, (isomorph_isKFragment φ.symm hφinv).2 hY,
      by rw [Finset.card_image_of_injective _ φ.symm.injective, hcard]⟩
  · rintro ⟨X, hX, hcard⟩
    exact ⟨X.image φ, (isomorph_isKFragment φ hφ).2 hX,
      by rw [Finset.card_image_of_injective _ φ.injective, hcard]⟩

lemma aut_preserves_isKAtom {G : Digraph V} (σ : digraphAutSubgroup G) {k : ℕ} {A : Finset V}
    (hA : IsKAtom G k A) : IsKAtom G k (A.image σ.1) := by
  refine ⟨(isomorph_isKFragment σ.1 σ.2).2 hA.1, fun Y hY => ?_⟩
  rw [Finset.card_image_of_injective _ σ.1.injective]
  exact hA.2 Y hY

/-- On any self-converse digraph `G`, `minOneFragmentCard G = minOneFragmentCard G.op`, so all
distinct `1`-atoms of `G` are unconditionally pairwise disjoint. -/
theorem selfConverse_oneAtom_disjoint {G : Digraph V} (hsc : IsSelfConverse G)
    {A B : Finset V} (hA : IsKAtom G 1 A) (hB : IsKAtom G 1 B) (hne : A ≠ B) :
    Disjoint A B := by
  rcases hsc with ⟨φ, hφ⟩
  have hmin : minOneFragmentCard G.op = minOneFragmentCard G :=
    isomorph_minOneFragmentCard_eq φ hφ
  exact oneAtom_disjoint_of_minCard_le_op (le_of_eq hmin.symm) hA hB hne

omit [DecidableEq V] in
lemma vertexTransitive_outDeg_const {G : Digraph V} (hvt : IsVertexTransitive G) (u v : V) :
    (G.outN {u}).card = (G.outN {v}).card := by
  obtain ⟨⟨σ, hσ⟩, huv⟩ := hvt u v
  refine Finset.card_nbij σ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Digraph.mem_outN, Finset.mem_singleton] at hx ⊢
    rcases hx with ⟨a, rfl, hax⟩
    exact ⟨v, rfl, huv ▸ (hσ a x).1 hax⟩
  · intro x₁ _ x₂ _ h; exact σ.injective h
  · intro y hy
    simp only [Finset.mem_coe, Digraph.mem_outN, Finset.mem_singleton] at hy
    rcases hy with ⟨a, rfl, hay⟩
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    simp only [Finset.mem_coe, Digraph.mem_outN, Finset.mem_singleton]
    refine ⟨u, rfl, (hσ u (σ.symm y)).2 ?_⟩
    simpa [huv] using hay

omit [DecidableEq V] in
lemma vertexTransitive_inDeg_const {G : Digraph V} (hvt : IsVertexTransitive G) (u v : V) :
    (G.inN {u}).card = (G.inN {v}).card := by
  have h1 : ∀ x : V, G.inN {x} = G.op.outN {x} := fun x => by
    ext y; simp [Digraph.mem_inN, Digraph.mem_outN, Digraph.op]
  rw [h1 u, h1 v]
  exact vertexTransitive_outDeg_const (isVertexTransitive_op hvt) u v

omit [DecidableEq V] in
/-- On any finite nonempty vertex-transitive digraph, uniform in-degree equals uniform out-degree. -/
theorem vertexTransitive_inDeg_eq_outDeg [Nonempty V] {G : Digraph V}
    (hvt : IsVertexTransitive G) (v : V) :
    (G.inN {v}).card = (G.outN {v}).card := by
  have hsum_eq : ∑ u : V, (G.outN {u}).card = ∑ u : V, (G.inN {u}).card := by
    have hL : ∑ u : V, (G.outN {u}).card =
        (Finset.univ.filter fun p : V × V => G.adj p.1 p.2).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext w; simp [Digraph.mem_outN]
    have hR : ∑ u : V, (G.inN {u}).card =
        (Finset.univ.filter fun p : V × V => G.adj p.1 p.2).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext w; simp [Digraph.mem_inN]
    rw [hL, hR]
  have hconst_out : ∑ u : V, (G.outN {u}).card = Fintype.card V * (G.outN {v}).card := by
    rw [Finset.sum_congr rfl fun u _ => vertexTransitive_outDeg_const hvt u v,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hconst_in : ∑ u : V, (G.inN {u}).card = Fintype.card V * (G.inN {v}).card := by
    rw [Finset.sum_congr rfl fun u _ => vertexTransitive_inDeg_const hvt u v,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hconst_out, hconst_in] at hsum_eq
  exact (Nat.mul_left_cancel Fintype.card_pos hsum_eq).symm

/-- **Hamidoune's Vertex-Transitive Atom Partition Theorem:**
On any `1`-separable vertex-transitive digraph `G` with `a(G) ≤ a(G.op)`, the `1`-atoms
partition `Finset.univ` into pairwise disjoint equal-cardinality blocks (`|A| ∣ |V|`),
and for every `1`-atom `A`, the induced subdigraph `G.induce A` is vertex-transitive with
internal out-degree `≥ d - κ_1(G)`. -/
theorem vertexTransitive_atom_partition_of_minCard_le_op {G : Digraph V}
    (hvt : IsVertexTransitive G) (hsep : HasKSeparable G 1)
    (hmin : minOneFragmentCard G ≤ minOneFragmentCard G.op) :
    let atoms : Finset (Finset V) := Finset.univ.filter (IsKAtom G 1)
    atoms.Nonempty ∧
    Set.PairwiseDisjoint (atoms : Set (Finset V)) id ∧
    atoms.biUnion id = Finset.univ ∧
    (∀ A ∈ atoms, A.card ∣ Fintype.card V) ∧
    (∀ A ∈ atoms, IsVertexTransitive (G.induce A)) ∧
    (∀ A ∈ atoms, ∀ u : {v : V // v ∈ A},
      (G.outN {u.1}).card ≤ ((G.induce A).outN {u}).card + isoperimetricKappa G 1) := by
  intro atoms
  obtain ⟨A₀, hA₀⟩ := exists_isKAtom hsep
  have hatoms_ne : atoms.Nonempty := ⟨A₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hA₀⟩⟩
  have hpw : Set.PairwiseDisjoint (atoms : Set (Finset V)) id := by
    intro A hA B hB hne
    exact oneAtom_disjoint_of_minCard_le_op hmin
      (Finset.mem_filter.1 hA).2 (Finset.mem_filter.1 hB).2 hne
  have hcover : atoms.biUnion id = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 (show 0 < A₀.card by have := hA₀.1.1.1; omega)
    obtain ⟨σ, hσ⟩ := hvt a₀ v
    refine ⟨A₀.image σ.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, aut_preserves_isKAtom σ hA₀⟩, ?_⟩
    exact Finset.mem_image.2 ⟨a₀, ha₀, hσ⟩
  have hdvd : ∀ A ∈ atoms, A.card ∣ Fintype.card V := by
    intro A hA
    have hA_atom := (Finset.mem_filter.1 hA).2
    have hcard : Fintype.card V = ∑ B ∈ atoms, B.card := by
      rw [← Finset.card_univ, ← hcover, Finset.card_biUnion hpw]
      rfl
    have heq : ∑ B ∈ atoms, B.card = atoms.card * A.card := by
      rw [Finset.sum_congr rfl fun B hB =>
        isKAtom_card_eq (Finset.mem_filter.1 hB).2 hA_atom,
        Finset.sum_const, smul_eq_mul]
    rw [hcard, heq]
    exact dvd_mul_left A.card atoms.card
  have hind_vt : ∀ A ∈ atoms, IsVertexTransitive (G.induce A) := by
    intro A hA u v
    have hA_atom := (Finset.mem_filter.1 hA).2
    obtain ⟨σ, hσ⟩ := hvt u.1 v.1
    have hσA_atom : IsKAtom G 1 (A.image σ.1) := aut_preserves_isKAtom σ hA_atom
    have hσA_eq : A.image σ.1 = A := by
      by_contra hne
      have hdisj := oneAtom_disjoint_of_minCard_le_op hmin hσA_atom hA_atom hne
      have hv_in : v.1 ∈ A.image σ.1 := Finset.mem_image.2 ⟨u.1, u.2, hσ⟩
      exact Finset.disjoint_left.1 hdisj hv_in v.2
    have hmem_iff : ∀ x : V, σ.1 x ∈ A ↔ x ∈ A := fun x => by
      constructor
      · intro hx
        rw [← hσA_eq] at hx
        rcases Finset.mem_image.1 hx with ⟨y, hy, hyx⟩
        exact σ.1.injective hyx ▸ hy
      · intro hx
        rw [← hσA_eq]
        exact Finset.mem_image.2 ⟨x, hx, rfl⟩
    let τ : Equiv.Perm {x : V // x ∈ A} :=
      { toFun := fun x => ⟨σ.1 x.1, (hmem_iff x.1).2 x.2⟩
        invFun := fun x => ⟨σ.1.symm x.1, (hmem_iff (σ.1.symm x.1)).1 (by simp [x.2])⟩
        left_inv := fun x => Subtype.ext (σ.1.symm_apply_apply x.1)
        right_inv := fun x => Subtype.ext (σ.1.apply_symm_apply x.1) }
    refine ⟨⟨τ, fun x y => σ.2 x.1 y.1⟩, Subtype.ext hσ⟩
  have hind_deg : ∀ A ∈ atoms, ∀ u : {v : V // v ∈ A},
      (G.outN {u.1}).card ≤ ((G.induce A).outN {u}).card + isoperimetricKappa G 1 := by
    intro A hA u
    have hA_atom := (Finset.mem_filter.1 hA).2
    have hint_eq : ((G.induce A).outN {u}).card = (G.outN {u.1} ∩ A).card := by
      refine Finset.card_nbij Subtype.val ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Digraph.mem_outN, Finset.mem_singleton, Finset.mem_inter] at hx ⊢
        rcases hx with ⟨a, ha, hax⟩
        rw [ha] at hax
        exact ⟨⟨u.1, rfl, hax⟩, x.2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton] at hy
        rcases hy with ⟨⟨a, rfl, hay⟩, hyA⟩
        exact ⟨⟨y, hyA⟩, by simp [Digraph.mem_outN, Digraph.induce, hay], rfl⟩
    have hext_sub : G.outN {u.1} \ A ⊆ outBoundary G A := by
      intro y hy
      rcases Finset.mem_sdiff.1 hy with ⟨hyN, hyNotA⟩
      rcases (Digraph.mem_outN G).1 hyN with ⟨a, ha, hay⟩
      rw [Finset.mem_singleton] at ha
      subst ha
      exact mem_outBoundary.2 ⟨hyNotA, u.1, u.2, hay⟩
    have hsplit := Finset.card_sdiff_add_card_inter (G.outN {u.1}) A
    have hle := Finset.card_le_card hext_sub
    have hexp : (outBoundary G A).card = isoperimetricKappa G 1 := hA_atom.1.2
    omega
  exact ⟨hatoms_ne, hpw, hcover, hdvd, hind_vt, hind_deg⟩

/-- **Unconditional Vertex-Transitive Atom Partition Dichotomy:**
On every `1`-separable vertex-transitive digraph `G`, either `G` or `G.op` admits a
vertex-transitive `1`-atom block partition with `|A| ∣ |V|` and internal out-degree `≥ d - κ_1(G)`. -/
theorem vertexTransitive_atom_partition_self_or_op {G : Digraph V}
    (hvt : IsVertexTransitive G) (hsep : HasKSeparable G 1) :
    (minOneFragmentCard G ≤ minOneFragmentCard G.op ∧
      ∃ A : Finset V, IsKAtom G 1 A ∧ A.card ∣ Fintype.card V ∧
        IsVertexTransitive (G.induce A)) ∨
    (minOneFragmentCard G.op ≤ minOneFragmentCard G ∧
      ∃ A : Finset V, IsKAtom G.op 1 A ∧ A.card ∣ Fintype.card V ∧
        IsVertexTransitive (G.op.induce A)) := by
  rcases le_total (minOneFragmentCard G) (minOneFragmentCard G.op) with h | h
  · left
    have hp := vertexTransitive_atom_partition_of_minCard_le_op hvt hsep h
    obtain ⟨A, hA⟩ := hp.1
    exact ⟨h, A, (Finset.mem_filter.1 hA).2, hp.2.2.2.1 A hA, hp.2.2.2.2.1 A hA⟩
  · right
    have h' : minOneFragmentCard G.op ≤ minOneFragmentCard G.op.op := by rwa [op_op]
    have hp := vertexTransitive_atom_partition_of_minCard_le_op
      (isVertexTransitive_op hvt) ((hasKSeparable_op_iff G 1).2 hsep) h'
    obtain ⟨A, hA⟩ := hp.1
    exact ⟨h, A, (Finset.mem_filter.1 hA).2, hp.2.2.2.1 A hA, hp.2.2.2.2.1 A hA⟩

end IsoperimetricAtoms

/-! ### Cayley Digraphs on Arbitrary Finite Groups & Hamidoune's Cayley Atom Subgroup Theorem -/

section CayleyDigraphs

/-- Right-multiplication Cayley digraph `Cay(Γ, S)` on an arbitrary group `Γ`:
`x → y` iff `x ≠ y` and `x⁻¹ * y ∈ S`. -/
def cayleyDigraph (Γ : Type*) [Group Γ] (S : Finset Γ) : Digraph Γ where
  adj x y := x ≠ y ∧ x⁻¹ * y ∈ S
  loopless _ h := h.1 rfl

lemma cayleyDigraph_op_eq_inv {Γ : Type*} [Group Γ] [DecidableEq Γ] (S : Finset Γ) :
    (cayleyDigraph Γ S).op = cayleyDigraph Γ S⁻¹ := by
  ext x y
  simp only [Digraph.op, cayleyDigraph, Finset.mem_inv]
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨Ne.symm hne, y⁻¹ * x, hmem, by simp [mul_inv_rev]⟩
  · rintro ⟨hne, z, hz, hzeq⟩
    refine ⟨Ne.symm hne, ?_⟩
    have : y⁻¹ * x = z := by rw [← inv_inv z, hzeq, mul_inv_rev, inv_inv]
    exact this ▸ hz

/-- Left multiplication by `g : Γ` is an automorphism of `cayleyDigraph Γ S`. -/
def cayleyLeftMulAut {Γ : Type*} [Group Γ] (S : Finset Γ) (g : Γ) :
    digraphAutSubgroup (cayleyDigraph Γ S) :=
  ⟨Equiv.mulLeft g, fun x y => by
    change (x ≠ y ∧ x⁻¹ * y ∈ S) ↔ (g * x ≠ g * y ∧ (g * x)⁻¹ * (g * y) ∈ S)
    simp [mul_inv_rev, mul_assoc]⟩

/-- Every Cayley digraph `cayleyDigraph Γ S` is vertex-transitive. -/
theorem cayleyDigraph_isVertexTransitive {Γ : Type*} [Group Γ] (S : Finset Γ) :
    IsVertexTransitive (cayleyDigraph Γ S) := by
  intro u v
  exact ⟨cayleyLeftMulAut S (v * u⁻¹), by simp [cayleyLeftMulAut]⟩

/-- Every Abelian Cayley digraph (`[CommGroup Γ]`) is self-converse via `x ↦ x⁻¹`. -/
theorem cayleyDigraph_commGroup_isSelfConverse {Γ : Type*} [CommGroup Γ] (S : Finset Γ) :
    IsSelfConverse (cayleyDigraph Γ S) := by
  refine ⟨Equiv.inv Γ, fun u v => ?_⟩
  simp only [cayleyDigraph, Equiv.inv_apply, ne_eq, inv_inj, inv_inv]
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨Ne.symm hne, by rwa [mul_comm]⟩
  · rintro ⟨hne, hmem⟩
    exact ⟨Ne.symm hne, by rwa [mul_comm]⟩

section FiniteCayley

variable {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]

lemma cayleyDigraph_outN_eq (S : Finset Γ) (h1 : (1 : Γ) ∉ S) (x : Γ) :
    (cayleyDigraph Γ S).outN {x} = x • S := by
  ext y
  simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, cayleyDigraph,
    Finset.mem_smul_finset, smul_eq_mul]
  constructor
  · rintro ⟨_, hmem⟩
    exact ⟨x⁻¹ * y, hmem, mul_inv_cancel_left x y⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨?_, by simpa using hs⟩
    intro heq
    have hs1 : s = 1 := by simpa using heq.symm
    exact h1 (hs1 ▸ hs)

lemma cayleyDigraph_outDeg (S : Finset Γ) (h1 : (1 : Γ) ∉ S) (x : Γ) :
    ((cayleyDigraph Γ S).outN {x}).card = S.card := by
  rw [cayleyDigraph_outN_eq S h1 x, Finset.card_smul_finset]

lemma cayleyDigraph_inDeg (S : Finset Γ) (h1 : (1 : Γ) ∉ S) (x : Γ) :
    ((cayleyDigraph Γ S).inN {x}).card = S.card := by
  rw [vertexTransitive_inDeg_eq_outDeg (cayleyDigraph_isVertexTransitive S) x,
    cayleyDigraph_outDeg S h1 x]

lemma cayleyDigraph_closedOut_eq_mul (S : Finset Γ) (X : Finset Γ) :
    closedOut (cayleyDigraph Γ S) X = X * insert 1 S := by
  ext y
  simp only [mem_closedOut, cayleyDigraph, Finset.mem_mul, Finset.mem_insert]
  constructor
  · rintro (hy | ⟨x, hx, _, hxy⟩)
    · exact ⟨y, hy, 1, Or.inl rfl, mul_one y⟩
    · exact ⟨x, hx, x⁻¹ * y, Or.inr hxy, mul_inv_cancel_left x y⟩
  · rintro ⟨x, hx, s, rfl | hs, rfl⟩
    · exact Or.inl (by simpa using hx)
    · by_cases hx1 : x = x * s
      · exact Or.inl (hx1 ▸ hx)
      · exact Or.inr ⟨x, hx, hx1, by simpa using hs⟩

/-- **Hamidoune's Cayley Atom Subgroup Theorem (Arbitrary Finite Groups, Minimal Side):**
On any `1`-separable `cayleyDigraph Γ S` with `a(G) ≤ a(G.op)`, there is a unique `1`-atom `H`
containing `1 : Γ`, `H` is a subgroup of `Γ`, the `1`-atoms of `G` are precisely its left cosets
`g • H`, and `|H| ∣ κ_1(G)`. -/
theorem cayley_oneAtom_is_subgroup_of_minCard_le_op (S : Finset Γ)
    (hsep : HasKSeparable (cayleyDigraph Γ S) 1)
    (hmin : minOneFragmentCard (cayleyDigraph Γ S) ≤ minOneFragmentCard (cayleyDigraph Γ S).op) :
    ∃ (H : Finset Γ) (H_sub : Subgroup Γ),
      IsKAtom (cayleyDigraph Γ S) 1 H ∧
      (1 : Γ) ∈ H ∧
      (H : Set Γ) = (H_sub : Set Γ) ∧
      (∀ A : Finset Γ, IsKAtom (cayleyDigraph Γ S) 1 A ↔ ∃ g : Γ, A = g • H) ∧
      H.card ∣ isoperimetricKappa (cayleyDigraph Γ S) 1 := by
  let G := cayleyDigraph Γ S
  have hpart := vertexTransitive_atom_partition_of_minCard_le_op
    (cayleyDigraph_isVertexTransitive S) hsep hmin
  have h1_mem : (1 : Γ) ∈ (Finset.univ.filter (IsKAtom G 1)).biUnion id := by
    rw [hpart.2.2.1]; exact Finset.mem_univ 1
  rcases Finset.mem_biUnion.1 h1_mem with ⟨H, hH_filt, h1H⟩
  have hH_atom : IsKAtom G 1 H := (Finset.mem_filter.1 hH_filt).2
  have hsmul_atom : ∀ g : Γ, IsKAtom G 1 (g • H) := fun g => by
    have h := aut_preserves_isKAtom (cayleyLeftMulAut S g) hH_atom
    have himg : H.image (cayleyLeftMulAut S g).1 = g • H := by
      ext x
      simp only [Finset.mem_image, Finset.mem_smul_finset, smul_eq_mul]
      rfl
    rwa [himg] at h
  have hmul_closed : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
    intro a ha b hb
    have haH_atom : IsKAtom G 1 (a • H) := hsmul_atom a
    have haH_eq : a • H = H := by
      by_contra hne
      have hdisj := oneAtom_disjoint_of_minCard_le_op hmin haH_atom hH_atom hne
      have ha_in : a ∈ a • H := Finset.mem_smul_finset.2 ⟨1, h1H, mul_one a⟩
      exact Finset.disjoint_left.1 hdisj ha_in ha
    rw [← haH_eq]
    exact Finset.mem_smul_finset.2 ⟨b, hb, rfl⟩
  have hinv_closed : ∀ a ∈ H, a⁻¹ ∈ H := by
    intro a ha
    have ha_atom : IsKAtom G 1 (a⁻¹ • H) := hsmul_atom a⁻¹
    have ha_eq : a⁻¹ • H = H := by
      by_contra hne
      have hdisj := oneAtom_disjoint_of_minCard_le_op hmin ha_atom hH_atom hne
      have h1_in : (1 : Γ) ∈ a⁻¹ • H := Finset.mem_smul_finset.2 ⟨a, ha, inv_mul_cancel a⟩
      exact Finset.disjoint_left.1 hdisj h1_in h1H
    rw [← ha_eq]
    exact Finset.mem_smul_finset.2 ⟨1, h1H, mul_one a⁻¹⟩
  let H_sub : Subgroup Γ :=
    { carrier := (H : Set Γ)
      one_mem' := h1H
      mul_mem' := fun ha hb => hmul_closed _ ha _ hb
      inv_mem' := fun ha => hinv_closed _ ha }
  have hcosets : ∀ A : Finset Γ, IsKAtom G 1 A ↔ ∃ g : Γ, A = g • H := by
    intro A
    constructor
    · intro hA
      obtain ⟨g, hg⟩ := Finset.card_pos.1 (show 0 < A.card by have := hA.1.1.1; omega)
      refine ⟨g, ?_⟩
      by_contra hne
      have hdisj := oneAtom_disjoint_of_minCard_le_op hmin hA (hsmul_atom g) hne
      have hg_in : g ∈ g • H := Finset.mem_smul_finset.2 ⟨1, h1H, mul_one g⟩
      exact Finset.disjoint_left.1 hdisj hg hg_in
    · rintro ⟨g, rfl⟩
      exact hsmul_atom g
  -- Prove `|H| ∣ κ_1(G)`: `outBoundary G H` is a disjoint union of right cosets `H * y`.
  have hdvd_kappa : H.card ∣ isoperimetricKappa G 1 := by
    let B : Finset Γ := outBoundary G H
    have hB_card : B.card = isoperimetricKappa G 1 := hH_atom.1.2
    -- Every right coset `H_y = H * {y}` for `y ∈ B` lies inside `B` and has size `|H|`.
    let rcoset : Γ → Finset Γ := fun y => H.image (· * y)
    let fam : Finset (Finset Γ) := B.image rcoset
    have hrcoset_sub : ∀ y ∈ B, rcoset y ⊆ B := by
      intro y hy z hz
      rcases Finset.mem_image.1 hz with ⟨h, hh, rfl⟩
      rcases mem_outBoundary.1 hy with ⟨hy_notH, x, hxH, hxy⟩
      refine mem_outBoundary.2 ⟨?_, h * x, hmul_closed h hh x hxH, ?_⟩
      · intro hhy
        exact hy_notH (by simpa [mul_assoc] using hmul_closed h⁻¹ (hinv_closed h hh) (h * y) hhy)
      · exact (cayleyLeftMulAut S h).2 x y |>.1 hxy
    have hrcoset_card : ∀ y : Γ, (rcoset y).card = H.card := fun y =>
      Finset.card_image_of_injective H (mul_left_injective y)
    have hpw : Set.PairwiseDisjoint (fam : Set (Finset Γ)) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hC₁) with ⟨y₁, _, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hC₂) with ⟨y₂, _, rfl⟩
      change Disjoint (rcoset y₁) (rcoset y₂)
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_image.1 hz₁ with ⟨h₁, hh₁, rfl⟩
      rcases Finset.mem_image.1 hz₂ with ⟨h₂, hh₂, heq⟩
      apply hne
      ext w
      simp only [rcoset, Finset.mem_image]
      constructor
      · rintro ⟨h, hh, rfl⟩
        have hy₁_eq : y₁ = (h₁⁻¹ * h₂) * y₂ := by
          have := congrArg (h₁⁻¹ * ·) heq.symm
          simpa [mul_assoc] using this
        refine ⟨h * (h₁⁻¹ * h₂), hmul_closed h hh _ (hmul_closed _ (hinv_closed h₁ hh₁) h₂ hh₂), ?_⟩
        rw [hy₁_eq, mul_assoc]
      · rintro ⟨h, hh, rfl⟩
        have hy₂_eq : y₂ = (h₂⁻¹ * h₁) * y₁ := by
          have := congrArg (h₂⁻¹ * ·) heq
          simpa [mul_assoc] using this
        refine ⟨h * (h₂⁻¹ * h₁), hmul_closed h hh _ (hmul_closed _ (hinv_closed h₂ hh₂) h₁ hh₁), ?_⟩
        rw [hy₂_eq, mul_assoc]
    have hcover_B : fam.biUnion id = B := by
      ext y
      simp only [Finset.mem_biUnion, id_eq, fam, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hzB, rfl⟩, hy⟩
        exact hrcoset_sub z hzB hy
      · intro hyB
        exact ⟨rcoset y, ⟨y, hyB, rfl⟩, Finset.mem_image.2 ⟨1, h1H, one_mul y⟩⟩
    have hB_eq : B.card = fam.card * H.card := by
      rw [← hcover_B, Finset.card_biUnion hpw]
      have hconst : ∀ C ∈ fam, C.card = H.card := by
        intro C hC
        rcases Finset.mem_image.1 hC with ⟨y, _, rfl⟩
        exact hrcoset_card y
      simp only [id_eq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rw [← hB_card, hB_eq]
    exact dvd_mul_left H.card fam.card
  exact ⟨H, H_sub, hH_atom, h1H, rfl, hcosets, hdvd_kappa⟩

/-- **Unconditional Abelian Cayley Atom Subgroup Theorem (`[CommGroup Γ]`):**
On EVERY `1`-separable Abelian Cayley digraph `cayleyDigraph Γ S`, the unique `1`-atom `H`
containing `1` is a subgroup of `Γ`, all `1`-atoms are its cosets, and `|H| ∣ κ_1`. -/
theorem cayley_commGroup_oneAtom_is_subgroup {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hsep : HasKSeparable (cayleyDigraph Γ S) 1) :
    ∃ (H : Finset Γ) (H_sub : Subgroup Γ),
      IsKAtom (cayleyDigraph Γ S) 1 H ∧
      (1 : Γ) ∈ H ∧
      (H : Set Γ) = (H_sub : Set Γ) ∧
      (∀ A : Finset Γ, IsKAtom (cayleyDigraph Γ S) 1 A ↔ ∃ g : Γ, A = g • H) ∧
      H.card ∣ isoperimetricKappa (cayleyDigraph Γ S) 1 := by
  obtain ⟨φ, hφ⟩ := cayleyDigraph_commGroup_isSelfConverse S
  have hmin : minOneFragmentCard (cayleyDigraph Γ S) ≤ minOneFragmentCard (cayleyDigraph Γ S).op :=
    le_of_eq (isomorph_minOneFragmentCard_eq φ hφ).symm
  exact cayley_oneAtom_is_subgroup_of_minCard_le_op S hsep hmin

/-- **Unconditional Non-Abelian Cayley Atom Subgroup Dichotomy:**
On EVERY `1`-separable Cayley digraph `cayleyDigraph Γ S` over an arbitrary finite group `Γ`,
either `cayleyDigraph Γ S` or `cayleyDigraph Γ S⁻¹` has its unique `1`-atom containing `1`
equal to a subgroup `H ≤ Γ` whose left cosets are all its `1`-atoms. -/
theorem cayley_oneAtom_subgroup_self_or_inv (S : Finset Γ)
    (hsep : HasKSeparable (cayleyDigraph Γ S) 1) :
    (∃ (H : Finset Γ) (H_sub : Subgroup Γ),
      IsKAtom (cayleyDigraph Γ S) 1 H ∧ (1 : Γ) ∈ H ∧ (H : Set Γ) = (H_sub : Set Γ)) ∨
    (∃ (H : Finset Γ) (H_sub : Subgroup Γ),
      IsKAtom (cayleyDigraph Γ S⁻¹) 1 H ∧ (1 : Γ) ∈ H ∧ (H : Set Γ) = (H_sub : Set Γ)) := by
  rcases le_total (minOneFragmentCard (cayleyDigraph Γ S))
      (minOneFragmentCard (cayleyDigraph Γ S).op) with h | h
  · obtain ⟨H, H_sub, hA, h1, heq, _, _⟩ := cayley_oneAtom_is_subgroup_of_minCard_le_op S hsep h
    exact Or.inl ⟨H, H_sub, hA, h1, heq⟩
  · have hsep_inv : HasKSeparable (cayleyDigraph Γ S⁻¹) 1 := by
      rw [← cayleyDigraph_op_eq_inv]
      exact (hasKSeparable_op_iff _ 1).2 hsep
    have hmin_inv : minOneFragmentCard (cayleyDigraph Γ S⁻¹) ≤
        minOneFragmentCard (cayleyDigraph Γ S⁻¹).op := by
      rw [← cayleyDigraph_op_eq_inv, op_op]
      exact h
    obtain ⟨H, H_sub, hA, h1, heq, _, _⟩ :=
      cayley_oneAtom_is_subgroup_of_minCard_le_op S⁻¹ hsep_inv hmin_inv
    exact Or.inr ⟨H, H_sub, hA, h1, heq⟩

end FiniteCayley

end CayleyDigraphs

/-! ### General Digraph Connectivity & Girth–Out-Degree Bounds (Hamidoune 1981) -/

section GirthExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma reachIn_op {G : Digraph V} {k : ℕ} {u v : V} (h : ReachIn G k u v) :
    ReachIn G.op k v u := by
  induction k generalizing u v with
  | zero => exact h.symm
  | succ k ih =>
    rcases h with ⟨w, huw, hwv⟩
    exact reachIn_trans (ih hwv) ⟨u, huw, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma qFree_op {G : Digraph V} {q : ℕ} (hQ : QFree G q) : QFree G.op q := by
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨v, by simpa [op_op] using reachIn_op hcyc⟩

omit [DecidableEq V] in
lemma reachBall_zero (G : Digraph V) (X : Finset V) : reachBall G 0 X = X := by
  ext y
  simp only [mem_reachBall, ReachLe, Nat.le_zero, exists_eq_left, ReachIn]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hy; exact ⟨y, hy, rfl⟩

lemma reachBall_succ_eq_closedOut (G : Digraph V) (k : ℕ) (X : Finset V) :
    reachBall G (k + 1) X = closedOut G (reachBall G k X) := by
  ext y
  simp only [mem_reachBall, mem_closedOut]
  constructor
  · rintro ⟨x, hx, m, hm, hwalk⟩
    by_cases hmk : m ≤ k
    · exact Or.inl ⟨x, hx, m, hmk, hwalk⟩
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      -- Split a `(k+1)`-walk into a `k`-walk followed by a single last edge.
      have hlast : ∀ (n : ℕ) (a b : V), ReachIn G (n + 1) a b →
          ∃ z : V, ReachIn G n a z ∧ G.adj z b := by
        intro n
        induction n with
        | zero =>
          intro a b ⟨w, haw, hwb⟩
          exact ⟨a, rfl, hwb ▸ haw⟩
        | succ n ih =>
          intro a b ⟨w, haw, hwb⟩
          obtain ⟨z, hwz, hzb⟩ := ih w b hwb
          exact ⟨z, ⟨w, haw, hwz⟩, hzb⟩
      obtain ⟨z, hxz, hzy⟩ := hlast k x y hwalk
      exact Or.inr ⟨z, ⟨x, hx, k, le_rfl, hxz⟩, hzy⟩
  · rintro (⟨x, hx, m, hm, hwalk⟩ | ⟨z, ⟨x, hx, m, hm, hwalk⟩, hzy⟩)
    · exact ⟨x, hx, m, by omega, hwalk⟩
    · exact ⟨x, hx, m + 1, by omega, reachIn_trans hwalk ⟨y, hzy, rfl⟩⟩

omit [DecidableEq V] in
lemma reachBall_disjoint_inN_of_qFree {G : Digraph V} {q k : ℕ}
    (hQ : QFree G q) (hk : k + 1 ≤ q) (v : V) :
    Disjoint (reachBall G k {v}) (G.inN {v}) := by
  rw [Finset.disjoint_left]
  intro w hw_ball hw_in
  rcases mem_reachBall.1 hw_ball with ⟨x, hx, m, hm, hwalk⟩
  rw [Finset.mem_singleton] at hx
  subst x
  rcases (Digraph.mem_inN G).1 hw_in with ⟨y, hy, hwy⟩
  rw [Finset.mem_singleton] at hy
  subst y
  have hcyc : ReachIn G (m + 1) v v := reachIn_trans hwalk ⟨v, hwy, rfl⟩
  exact hQ (m + 1) (by omega) (by omega) ⟨v, hcyc⟩

/-- Direct degree bound for every `QFree G q` (`q ≥ 2`): `1 + d^+(v) + d^-(v) ≤ |V|`. -/
theorem girth_two_deg_bound {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree G q) (v : V) :
    1 + (G.outN {v}).card + (G.inN {v}).card ≤ Fintype.card V := by
  have hdisj := reachBall_disjoint_inN_of_qFree hQ hq v
  have hcard_ball : (reachBall G 1 {v}).card = 1 + (G.outN {v}).card := by
    rw [reachBall_one_eq_closedOut, closedOut]
    have hv_not : v ∉ G.outN {v} := by
      simp [Digraph.mem_outN, G.loopless v]
    rw [Finset.singleton_union, Finset.card_insert_of_notMem hv_not, add_comm]
  have hle : (reachBall G 1 {v} ∪ G.inN {v}).card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ (reachBall G 1 {v} ∪ G.inN {v})
  rw [Finset.card_union_of_disjoint hdisj, hcard_ball] at hle
  exact hle

/-- **General `κ_1`-Connectivity Shell Expansion Bound (Hamidoune 1981):**
On any finite loopless `QFree G q` (`q ≥ 2`) digraph, for every vertex `v` with `d^-(v) ≥ 1`,
`1 + d^+(v) + d^-(v) + (q - 2) * κ_1(G) ≤ |V|`. -/
theorem kappa_shell_expansion_bound {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree G q)
    (v : V) (hin : 1 ≤ (G.inN {v}).card) :
    1 + (G.outN {v}).card + (G.inN {v}).card + (q - 2) * isoperimetricKappa G 1 ≤
      Fintype.card V := by
  have hball_lb : ∀ t : ℕ, t ≤ q - 2 →
      1 + (G.outN {v}).card + t * isoperimetricKappa G 1 ≤ (reachBall G (1 + t) {v}).card := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [add_zero, zero_mul, add_zero, reachBall_one_eq_closedOut, closedOut]
      have hv_not : v ∉ G.outN {v} := by simp [Digraph.mem_outN, G.loopless v]
      rw [Finset.singleton_union, Finset.card_insert_of_notMem hv_not, add_comm]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep_eq : reachBall G (1 + (t + 1)) {v} = closedOut G (reachBall G (1 + t) {v}) := by
        rw [show 1 + (t + 1) = (1 + t) + 1 by omega, reachBall_succ_eq_closedOut]
      have hcard_step : (reachBall G (1 + (t + 1)) {v}).card =
          (reachBall G (1 + t) {v}).card + expansion G (reachBall G (1 + t) {v}) := by
        rw [hstep_eq]
        have h := sum_closedOut_eq_add_weightedExpansion G (fun _ => 1) (reachBall G (1 + t) {v})
        simpa [weightedExpansion_ones] using h
      have hsep : IsKSeparable G 1 (reachBall G (1 + t) {v}) := by
        refine ⟨Finset.card_pos.2 ⟨v, mem_reachBall.2 ⟨v, Finset.mem_singleton_self v, reachLe_refl G _ v⟩⟩, ?_⟩
        have hdisj := reachBall_disjoint_inN_of_qFree hQ (k := 1 + (t + 1)) (by omega) v
        have hsub : G.inN {v} ⊆ exterior G (reachBall G (1 + t) {v}) := by
          intro w hw
          rw [mem_exterior, ← hstep_eq]
          exact Finset.disjoint_right.1 hdisj hw
        exact hin.trans (Finset.card_le_card hsub)
      have hkappa_le := isoperimetricKappa_le hsep
      rw [hcard_step, Nat.succ_mul]
      omega
  have hlast := hball_lb (q - 2) le_rfl
  have h1q : 1 + (q - 2) = q - 1 := by omega
  rw [h1q] at hlast
  have hdisj := reachBall_disjoint_inN_of_qFree hQ (k := q - 1) (by omega) v
  have hle : (reachBall G (q - 1) {v} ∪ G.inN {v}).card ≤ Fintype.card V := by
    simpa [Finset.card_univ] using Finset.card_le_univ (reachBall G (q - 1) {v} ∪ G.inN {v})
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- **`κ_1`-Connected Girth–Out-Degree Bound:**
If `G` is `QFree G q` (`q ≥ 2`) with `δ^+(G) ≥ d`, `δ^-(G) ≥ d`, and `κ_1(G) ≥ d` (`d ≥ 1`),
then `q * d + 1 ≤ |V|`. -/
theorem k_connected_girth_outDeg_bound [Nonempty V] {G : Digraph V} {q d : ℕ}
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hQ : QFree G q)
    (hout : ∀ v : V, d ≤ (G.outN {v}).card) (hin : ∀ v : V, d ≤ (G.inN {v}).card)
    (hkap : d ≤ isoperimetricKappa G 1) :
    q * d + 1 ≤ Fintype.card V := by
  let v : V := Classical.arbitrary V
  have h1 := kappa_shell_expansion_bound hq hQ v (hd.trans (hin v))
  have h2 := hout v
  have h3 := hin v
  have hmul : (q - 2) * d ≤ (q - 2) * isoperimetricKappa G 1 := Nat.mul_le_mul_left (q - 2) hkap
  have hqd : q * d = 2 * d + (q - 2) * d := by
    have : q = 2 + (q - 2) := by omega
    conv_lhs => rw [this, add_mul]
  omega

/-- **Hamidoune's Cayley Girth–Out-Degree Theorem (Arbitrary Finite Groups — Non-Abelian Included!):**
For every finite group `Γ` (Abelian or non-Abelian) and nonempty `S ⊆ Γ` with `1 ∉ S`, if
`cayleyDigraph Γ S` has no directed closed walk of length `1 ≤ m ≤ q` (`q ≥ 2`), then
`q * |S| + 1 ≤ |Γ|`. -/
theorem cayley_girth_outDeg_bound :
    ∀ (n : ℕ) {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ],
      Fintype.card Γ = n →
      ∀ (S : Finset Γ) {q : ℕ}, 2 ≤ q → (1 : Γ) ∉ S → S.Nonempty →
      QFree (cayleyDigraph Γ S) q →
      q * S.card + 1 ≤ Fintype.card Γ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Γ _ _ _ hcard S q hq h1 hSne hQ
    -- Helper proving the bound under the minimal-side assumption `a(G) ≤ a(G.op)`.
    have hmain : ∀ (T : Finset Γ), (1 : Γ) ∉ T → T.Nonempty → QFree (cayleyDigraph Γ T) q →
        minOneFragmentCard (cayleyDigraph Γ T) ≤ minOneFragmentCard (cayleyDigraph Γ T).op →
        q * T.card + 1 ≤ Fintype.card Γ := by
      intro T h1T hTne hQT hmin
      let G := cayleyDigraph Γ T
      have hd_pos : 1 ≤ T.card := Finset.card_pos.2 hTne
      have hout : ∀ v : Γ, (G.outN {v}).card = T.card := cayleyDigraph_outDeg T h1T
      have hin : ∀ v : Γ, (G.inN {v}).card = T.card := cayleyDigraph_inDeg T h1T
      -- `G` is `1`-separable because `{1}` has exterior containing every in-neighbor of `1`.
      have hsep : HasKSeparable G 1 := by
        obtain ⟨s, hs⟩ := hTne
        have hs_ne : s ≠ 1 := fun heq => h1T (heq ▸ hs)
        refine ⟨{s}, le_rfl, Finset.card_pos.2 ⟨1, ?_⟩⟩
        rw [mem_exterior, mem_closedOut]
        rintro (h1s | ⟨x, hx, hne, hx1⟩)
        · exact hs_ne (Finset.mem_singleton.1 h1s).symm
        · rw [Finset.mem_singleton] at hx
          subst x
          have hcyc : ReachIn G 2 1 1 :=
            ⟨s, ⟨hs_ne.symm, by simpa using hs⟩, ⟨1, ⟨hs_ne, hx1⟩, rfl⟩⟩
          exact hQT 2 (by omega) hq ⟨1, hcyc⟩
      let κ := isoperimetricKappa G 1
      by_cases hkap : T.card ≤ κ
      · exact k_connected_girth_outDeg_bound hq hd_pos hQT
          (fun v => le_of_eq (hout v).symm) (fun v => le_of_eq (hin v).symm) hkap
      · -- Case `κ < |T|`: use the `1`-atom subgroup `H_sub ≤ Γ`!
        obtain ⟨H, H_sub, hH_atom, h1H, hH_eq, _, hdvd_kap⟩ :=
          cayley_oneAtom_is_subgroup_of_minCard_le_op T hsep hmin
        have hH_pos : 1 ≤ H.card := Finset.card_pos.2 ⟨1, h1H⟩
        have hH_lt : H.card < Fintype.card Γ := by
          have := card_add_expansion_add_exterior G H
          have hext : 1 ≤ (exterior G H).card := hH_atom.1.1.2
          omega
        have hH_card_eq : Fintype.card H_sub = H.card := by
          have : (Finset.univ : Finset H_sub).card = H.card := by
            refine Finset.card_nbij Subtype.val ?_ ?_ ?_
            · intro x _
              have hx : (x : Γ) ∈ (H_sub : Set Γ) := x.2
              rw [← hH_eq] at hx
              exact hx
            · intro x₁ _ x₂ _ h; exact Subtype.ext h
            · intro y hy
              have hy' : y ∈ (H_sub : Set Γ) := by rw [← hH_eq]; exact hy
              exact ⟨⟨y, hy'⟩, Finset.mem_univ _, rfl⟩
          simpa using this
        have hH_dvd_n : H.card ∣ Fintype.card Γ := by
          rw [← hH_card_eq]
          simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H_sub
        -- Restrict `T` to `T_in : Finset H_sub`.
        let T_in : Finset H_sub := Finset.univ.filter fun x : H_sub => (x : Γ) ∈ T
        have hT_in_card : T_in.card = (T ∩ H).card := by
          refine Finset.card_nbij Subtype.val ?_ ?_ ?_
          · intro x hx
            have hxT : (x : Γ) ∈ T := (Finset.mem_filter.1 hx).2
            have hxH : (x : Γ) ∈ H := by
              have : (x : Γ) ∈ (H_sub : Set Γ) := x.2
              rwa [← hH_eq] at this
            exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨hxT, hxH⟩)
          · intro x₁ _ x₂ _ h; exact Subtype.ext h
          · intro y hy
            rcases Finset.mem_inter.1 (Finset.mem_coe.1 hy) with ⟨hyT, hyH⟩
            have hy' : y ∈ (H_sub : Set Γ) := by rw [← hH_eq]; exact hyH
            exact ⟨⟨y, hy'⟩, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyT⟩), rfl⟩
        have hT_ext_sub : T \ H ⊆ outBoundary G H := by
          intro t ht
          rcases Finset.mem_sdiff.1 ht with ⟨htT, htNotH⟩
          refine mem_outBoundary.2 ⟨htNotH, 1, h1H, ?_, by simpa using htT⟩
          intro h1t; exact h1T (h1t ▸ htT)
        have hT_ext_le : (T \ H).card ≤ κ := by
          have := Finset.card_le_card hT_ext_sub
          rwa [show (outBoundary G H).card = κ from hH_atom.1.2] at this
        have hT_split : (T \ H).card + (T ∩ H).card = T.card :=
          Finset.card_sdiff_add_card_inter T H
        have hT_in_ne : T_in.Nonempty := Finset.card_pos.1 (by omega)
        have h1_not_Tin : (1 : H_sub) ∉ T_in := by
          intro hmem
          exact h1T (Finset.mem_filter.1 hmem).2
        have hQ_sub : QFree (cayleyDigraph H_sub T_in) q := by
          have hlift : ∀ {k : ℕ} {x y : H_sub},
              ReachIn (cayleyDigraph H_sub T_in) k x y → ReachIn G k (x : Γ) (y : Γ) := by
            intro k
            induction k with
            | zero => intro x y h; exact congrArg Subtype.val h
            | succ k ihk =>
              intro x y ⟨z, ⟨hne, hmem⟩, hrest⟩
              refine ⟨(z : Γ), ⟨fun h => hne (Subtype.ext h), ?_⟩, ihk hrest⟩
              simpa [Subgroup.coe_mul, Subgroup.coe_inv] using (Finset.mem_filter.1 hmem).2
          intro m hm1 hmq ⟨x, hcyc⟩
          exact hQT m hm1 hmq ⟨(x : Γ), hlift hcyc⟩
        -- Apply strong induction to `H_sub` (strictly smaller order `|H| < n`)!
        have hIH : q * T_in.card + 1 ≤ Fintype.card H_sub :=
          ih (Fintype.card H_sub) (by omega) rfl T_in hq h1_not_Tin hT_in_ne hQ_sub
        rw [hH_card_eq, hT_in_card] at hIH
        -- Combine divisibility `|H| ∣ κ`, `|H| ∣ |Γ|`, and shell expansion!
        have hshell := kappa_shell_expansion_bound hq hQT (1 : Γ) (by rw [hin]; exact hd_pos)
        rw [hout, hin] at hshell
        change 1 + T.card + T.card + (q - 2) * κ ≤ Fintype.card Γ at hshell
        rcases hdvd_kap with ⟨r, hr⟩
        change κ = H.card * r at hr
        rcases hH_dvd_n with ⟨m, hm⟩
        -- Show `q * r + 1 ≤ m` from `1 + 2 * |T| + (q - 2) * (r * |H|) ≤ m * |H|` and `r * |H| < |T|`.
        have hqr_lt_m : q * r < m := by
          have h1 : q * (H.card * r) = 2 * (H.card * r) + (q - 2) * (H.card * r) := by
            have : q = 2 + (q - 2) := by omega
            conv_lhs => rw [this, add_mul]
          have hlt_prod : H.card * (q * r) < H.card * m := by
            have hcomm : H.card * (q * r) = q * (H.card * r) := by ring
            have hkap_lt : κ < T.card := by omega
            rw [hcomm, h1, ← hr, ← hm]
            omega
          exact (Nat.mul_lt_mul_left hH_pos).1 hlt_prod
        have hqr_le : (q * r + 1) * H.card ≤ Fintype.card Γ := by
          rw [hm, mul_comm H.card m]
          exact Nat.mul_le_mul_right H.card hqr_lt_m
        have hfin : q * T.card + 1 ≤ (q * r + 1) * H.card := by
          have hmul_ext : q * (T \ H).card ≤ q * (H.card * r) := by
            rw [← hr]; exact Nat.mul_le_mul_left q hT_ext_le
          have hexp : (q * r + 1) * H.card = q * (H.card * r) + H.card := by ring
          have hT_mul : q * T.card = q * (T \ H).card + q * (T ∩ H).card := by
            rw [← hT_split, mul_add]
          omega
        exact hfin.trans hqr_le
    -- Reduce to minimal side by passing from `S` to `S⁻¹` if necessary.
    rcases le_total (minOneFragmentCard (cayleyDigraph Γ S))
        (minOneFragmentCard (cayleyDigraph Γ S).op) with h | h
    · exact hmain S h1 hSne hQ h
    · have h1_inv : (1 : Γ) ∉ S⁻¹ := by simpa using h1
      have hSne_inv : S⁻¹.Nonempty := by
        obtain ⟨s, hs⟩ := hSne
        exact ⟨s⁻¹, Finset.mem_inv.2 (by simpa using hs)⟩
      have hQ_inv : QFree (cayleyDigraph Γ S⁻¹) q := by
        rw [← cayleyDigraph_op_eq_inv]
        exact qFree_op hQ
      have hmin_inv : minOneFragmentCard (cayleyDigraph Γ S⁻¹) ≤
          minOneFragmentCard (cayleyDigraph Γ S⁻¹).op := by
        rw [← cayleyDigraph_op_eq_inv, op_op]
        exact h
      have hres := hmain S⁻¹ h1_inv hSne_inv hQ_inv hmin_inv
      simpa using hres

/-- **Hamidoune's Vertex-Transitive Girth–Out-Degree Theorem (1981):**
Every finite nonempty vertex-transitive loopless digraph `G` of uniform out-degree `d ≥ 1`
with no directed closed walk of length `1 ≤ m ≤ q` (`q ≥ 2`) satisfies `q * d + 1 ≤ |V|`. -/
theorem vertexTransitive_girth_outDeg_bound [Nonempty V] {G : Digraph V} {q d : ℕ}
    (hvt : IsVertexTransitive G) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hreg : ∀ v : V, (G.outN {v}).card = d) (hQ : QFree G q) :
    q * d + 1 ≤ Fintype.card V := by
  let v₀ : V := Classical.arbitrary V
  let Γ := digraphAutSubgroup G
  let S : Finset Γ := Finset.univ.filter fun σ : Γ => G.adj v₀ (σ.1 v₀)
  let K : Finset Γ := Finset.univ.filter fun σ : Γ => σ.1 v₀ = v₀
  have hK_pos : 1 ≤ K.card := Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  -- Every vertex fiber `{σ : Γ | σ v₀ = w}` has exact cardinality `|K|`.
  have hfiber_card : ∀ w : V, (Finset.univ.filter fun σ : Γ => σ.1 v₀ = w).card = K.card := by
    intro w
    obtain ⟨τ, hτ⟩ := hvt v₀ w
    refine Finset.card_nbij (fun σ : Γ => τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hσw : σ.1 v₀ = w := (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      change (τ.1.symm) (σ.1 v₀) = v₀
      rw [hσw, ← hτ, τ.1.symm_apply_apply]
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      have hσ0 : σ.1 v₀ = v₀ := (Finset.mem_filter.1 (Finset.mem_coe.1 hσ)).2
      refine ⟨τ * σ, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩),
        by simp⟩
      change τ.1 (σ.1 v₀) = w
      rw [hσ0, hτ]
  have hcard_Γ : Fintype.card Γ = Fintype.card V * K.card := by
    have hpart : (Finset.univ : Finset Γ) =
        Finset.univ.biUnion (fun w : V => Finset.univ.filter fun σ : Γ => σ.1 v₀ = w) := by
      ext σ; simp
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V)
        (fun w : V => Finset.univ.filter fun σ : Γ => σ.1 v₀ = w) := by
      intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [← Finset.card_univ, hpart, Finset.card_biUnion hpw,
      Finset.sum_congr rfl fun w _ => hfiber_card w, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  have hcard_S : S.card = d * K.card := by
    have hpart : S = (G.outN {v₀}).biUnion
        (fun w : V => Finset.univ.filter fun σ : Γ => σ.1 v₀ = w) := by
      ext σ
      simp [S, Digraph.mem_outN]
    have hpw : Set.PairwiseDisjoint (G.outN {v₀} : Set V)
        (fun w : V => Finset.univ.filter fun σ : Γ => σ.1 v₀ = w) := by
      intro w₁ _ w₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart, Finset.card_biUnion hpw, Finset.sum_congr rfl fun w _ => hfiber_card w,
      Finset.sum_const, hreg v₀, smul_eq_mul]
  have h1S : (1 : Γ) ∉ S := by
    intro hmem
    exact G.loopless v₀ (Finset.mem_filter.1 hmem).2
  have hSne : S.Nonempty := Finset.card_pos.1 (by rw [hcard_S]; exact Nat.mul_pos hd hK_pos)
  have hQ_cay : QFree (cayleyDigraph Γ S) q := by
    have hproj : ∀ {k : ℕ} {τ ρ : Γ},
        ReachIn (cayleyDigraph Γ S) k τ ρ → ReachIn G k (τ.1 v₀) (ρ.1 v₀) := by
      intro k
      induction k with
      | zero => intro τ ρ h; subst h; rfl
      | succ k ihk =>
        intro τ ρ ⟨η, ⟨_, hmem⟩, hrest⟩
        have hadj0 : G.adj v₀ ((τ⁻¹ * η).1 v₀) := (Finset.mem_filter.1 hmem).2
        have hadj : G.adj (τ.1 v₀) (η.1 v₀) := by
          have h := (τ.2 v₀ ((τ⁻¹ * η).1 v₀)).1 hadj0
          simpa [Equiv.Perm.mul_apply] using h
        exact ⟨η.1 v₀, hadj, ihk hrest⟩
    intro m hm1 hmq ⟨τ, hcyc⟩
    exact hQ m hm1 hmq ⟨τ.1 v₀, hproj hcyc⟩
  have hcay := cayley_girth_outDeg_bound (Fintype.card Γ) rfl S hq h1S hSne hQ_cay
  rw [hcard_S, hcard_Γ] at hcay
  have hlt : (q * d) * K.card < Fintype.card V * K.card := by
    have : q * (d * K.card) = (q * d) * K.card := by ring
    omega
  have hqd_lt : q * d < Fintype.card V := (Nat.mul_lt_mul_right hK_pos).1 hlt
  omega

end GirthExpansion

/-! ## Section 2: Petridis's 1-Page Plünnecke–Ruzsa Theory & Abelian Cayley Expansion Bridge -/

section PetridisPluenneckeRuzsa

/-- Existence of a Petridis ratio-minimizing nonempty subset `X ⊆ A` (additive form). -/
theorem exists_petridis_minimizer_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) :
    ∃ X ⊆ A, X.Nonempty ∧
      (∀ Y ⊆ A, Y.Nonempty → (X + B).card * Y.card ≤ (Y + B).card * X.card) := by
  let fam : Finset (Finset G) := A.powerset.erase ∅
  have hA_mem : A ∈ fam := Finset.mem_erase.2 ⟨hA.ne_empty, Finset.mem_powerset_self A⟩
  obtain ⟨X, hX_mem, hX_min⟩ :=
    fam.exists_min_image (fun U => ((U + B).card : ℚ) / (U.card : ℚ)) ⟨A, hA_mem⟩
  have hX_ne : X.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hX_mem).1
  have hXA : X ⊆ A := Finset.mem_powerset.1 (Finset.mem_erase.1 hX_mem).2
  refine ⟨X, hXA, hX_ne, fun Y hYA hYne => ?_⟩
  have hY_mem : Y ∈ fam := Finset.mem_erase.2 ⟨hYne.ne_empty, Finset.mem_powerset.2 hYA⟩
  have hq := hX_min Y hY_mem
  have hXpos : (0 : ℚ) < (X.card : ℚ) := by exact_mod_cast hX_ne.card_pos
  have hYpos : (0 : ℚ) < (Y.card : ℚ) := by exact_mod_cast hYne.card_pos
  have hmul : ((X + B).card : ℚ) * (Y.card : ℚ) ≤ ((Y + B).card : ℚ) * (X.card : ℚ) :=
    (div_le_div_iff₀ hXpos hYpos).1 hq
  exact_mod_cast hmul

/-- **Petridis's Lemma (2012) — Additive Form:**
If `X` minimizes `|Y + B| / |Y|` among nonempty subsets `Y ⊆ X`, then for EVERY finite `C`,
`|X| * |X + B + C| ≤ |X + B| * |X + C|`. -/
theorem petridis_lemma_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X B : Finset G}
    (hmin : ∀ Y ⊆ X, Y.Nonempty → (X + B).card * Y.card ≤ (Y + B).card * X.card)
    (C : Finset G) :
    X.card * (X + B + C).card ≤ (X + B).card * (X + C).card := by
  have hAll : ∀ Y ⊆ X, (X + B).card * Y.card ≤ (Y + B).card * X.card := by
    intro Y hYX
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · simp
    · exact hmin Y hYX hYne
  have h := Finset.pluennecke_petridis_inequality_add (A := X) (B := B) C hAll
  have h1 : C + X + B = X + B + C := by ac_rfl
  have h2 : C + X = X + C := add_comm C X
  rw [h1, h2, mul_comm (X + B + C).card X.card] at h
  exact h

/-- **Petridis's Lemma (2012) — Multiplicative Form:**
If `X` minimizes `|Y * B| / |Y|` among nonempty subsets `Y ⊆ X` in a commutative group, then for
EVERY finite `C`, `|X| * |X * B * C| ≤ |X * B| * |X * C|`. -/
theorem petridis_lemma_mul {G : Type*} [CommGroup G] [DecidableEq G]
    {X B : Finset G}
    (hmin : ∀ Y ⊆ X, Y.Nonempty → (X * B).card * Y.card ≤ (Y * B).card * X.card)
    (C : Finset G) :
    X.card * (X * B * C).card ≤ (X * B).card * (X * C).card := by
  have hAll : ∀ Y ⊆ X, (X * B).card * Y.card ≤ (Y * B).card * X.card := by
    intro Y hYX
    rcases Y.eq_empty_or_nonempty with rfl | hYne
    · simp
    · exact hmin Y hYX hYne
  have h := Finset.pluennecke_petridis_inequality_mul (A := X) (B := B) C hAll
  have h1 : C * X * B = X * B * C := by ac_rfl
  have h2 : C * X = X * C := mul_comm C X
  rw [h1, h2, mul_comm (X * B * C).card X.card] at h
  exact h

/-- **Iterated Petridis Inequality (Exact `ℕ` Form):**
For a Petridis minimizer `X` and all `h : ℕ`, `|X|^h * |X + h • B| ≤ |X + B|^h * |X|`. -/
theorem petridis_iterated_nat {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X B : Finset G}
    (hmin : ∀ Y ⊆ X, Y.Nonempty → (X + B).card * Y.card ≤ (Y + B).card * X.card)
    (h : ℕ) :
    X.card ^ h * (X + h • B).card ≤ (X + B).card ^ h * X.card := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hstep := petridis_lemma_add hmin (h • B)
    have hre : X + (h + 1) • B = X + B + h • B := by
      rw [succ_nsmul, add_assoc, add_comm (h • B) B, ← add_assoc]
    rw [hre]
    calc
      X.card ^ (h + 1) * (X + B + h • B).card
          = X.card ^ h * (X.card * (X + B + h • B).card) := by ring
      _ ≤ X.card ^ h * ((X + B).card * (X + h • B).card) :=
          Nat.mul_le_mul_left _ hstep
      _ = (X + B).card * (X.card ^ h * (X + h • B).card) := by ring
      _ ≤ (X + B).card * ((X + B).card ^ h * X.card) :=
          Nat.mul_le_mul_left _ ih
      _ = (X + B).card ^ (h + 1) * X.card := by ring

/-- **Ruzsa Triangle Inequality (`|A - B| * |C| ≤ |A - C| * |C - B|`):** -/
theorem ruzsa_triangle_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    (A - B).card * C.card ≤ (A - C).card * (C - B).card := by
  have h := Finset.ruzsa_triangle_inequality_sub_sub_sub A C B
  have hsym : (B - C).card = (C - B).card := by
    rw [← Finset.card_neg (B - C), neg_sub]
  rwa [hsym] at h

/-- **Plünnecke–Ruzsa Difference–Sum Inequality (Exact `ℕ` Form):**
For nonempty `A` and all `m, n : ℕ`, `|A|^(m+n) * |m • B - n • B| ≤ |A + B|^(m+n) * |A|`. -/
theorem pluennecke_ruzsa_diff_sum_nat {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) (m n : ℕ) :
    A.card ^ (m + n) * (m • B - n • B).card ≤ (A + B).card ^ (m + n) * A.card := by
  have hq := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n
  have hpos : (0 : ℚ≥0) < (A.card : ℚ≥0) ^ (m + n) := by
    exact pow_pos (Nat.cast_pos.2 hA.card_pos) _
  have hmul : ((m • B - n • B).card : ℚ≥0) * (A.card : ℚ≥0) ^ (m + n) ≤
      ((A + B).card : ℚ≥0) ^ (m + n) * (A.card : ℚ≥0) := by
    calc
      ((m • B - n • B).card : ℚ≥0) * (A.card : ℚ≥0) ^ (m + n)
          ≤ (((A + B).card : ℚ≥0) / (A.card : ℚ≥0)) ^ (m + n) * (A.card : ℚ≥0) *
              (A.card : ℚ≥0) ^ (m + n) := mul_le_mul_of_nonneg_right hq (le_of_lt hpos)
      _ = ((A + B).card : ℚ≥0) ^ (m + n) * (A.card : ℚ≥0) := by
          rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hpos)]
  rw [mul_comm] at hmul
  exact_mod_cast hmul

/-- **Plünnecke–Ruzsa Sumset Inequality (Exact `ℕ` Form):**
For nonempty `A` and all `h : ℕ`, `|A|^h * |h • B| ≤ |A + B|^h * |A|`. -/
theorem pluennecke_ruzsa_nat {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) (h : ℕ) :
    A.card ^ h * (h • B).card ≤ (A + B).card ^ h * A.card := by
  simpa using pluennecke_ruzsa_diff_sum_nat hA B h 0

/-- **Plünnecke–Ruzsa Difference–Sum Inequality (`ℝ` Form):**
`|m • B - n • B| ≤ (|A + B| / |A|)^(m + n) * |A|`. -/
theorem pluennecke_ruzsa_diff_sum_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) (m n : ℕ) :
    ((m • B - n • B).card : ℝ) ≤
      (((A + B).card : ℝ) / (A.card : ℝ)) ^ (m + n) * (A.card : ℝ) := by
  have hnat : ((A.card ^ (m + n) * (m • B - n • B).card : ℕ) : ℝ) ≤
      (((A + B).card ^ (m + n) * A.card : ℕ) : ℝ) :=
    Nat.cast_le.2 (pluennecke_ruzsa_diff_sum_nat hA B m n)
  push_cast at hnat
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
  have hpowpos : (0 : ℝ) < (A.card : ℝ) ^ (m + n) := pow_pos hApos _
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpowpos, mul_comm]
  exact hnat

/-- **Plünnecke–Ruzsa Sumset Inequality (`ℝ` Form):**
`|h • B| ≤ (|A + B| / |A|)^h * |A|`. -/
theorem pluennecke_ruzsa_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) (h : ℕ) :
    ((h • B).card : ℝ) ≤ (((A + B).card : ℝ) / (A.card : ℝ)) ^ h * (A.card : ℝ) := by
  simpa using pluennecke_ruzsa_diff_sum_real hA B h 0

/-- **Iterated Petridis Bound for a Subset `X ⊆ A` (`ℝ` Form):**
There exists nonempty `X ⊆ A` such that for all `h : ℕ`, `|X + h • B| ≤ (|A + B| / |A|)^h * |X|`. -/
theorem exists_petridis_iterated_real {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) (B : Finset G) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ h : ℕ,
      ((X + h • B).card : ℝ) ≤ (((A + B).card : ℝ) / (A.card : ℝ)) ^ h * (X.card : ℝ) := by
  obtain ⟨X, hXA, hXne, hXmin⟩ := exists_petridis_minimizer_add hA B
  refine ⟨X, hXA, hXne, fun h => ?_⟩
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.2 hXne.card_pos
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 hA.card_pos
  have hratio : ((X + B).card : ℝ) / (X.card : ℝ) ≤ ((A + B).card : ℝ) / (A.card : ℝ) := by
    rw [div_le_div_iff₀ hXpos hApos]
    exact_mod_cast hXmin A Subset.rfl hA
  have hnat : ((X.card ^ h * (X + h • B).card : ℕ) : ℝ) ≤
      (((X + B).card ^ h * X.card : ℕ) : ℝ) :=
    Nat.cast_le.2 (petridis_iterated_nat (fun Y hYX hYne => hXmin Y (hYX.trans hXA) hYne) h)
  push_cast at hnat
  have hpowpos : (0 : ℝ) < (X.card : ℝ) ^ h := pow_pos hXpos h
  have h1 : ((X + h • B).card : ℝ) ≤ (((X + B).card : ℝ) / (X.card : ℝ)) ^ h * (X.card : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpowpos, mul_comm]
    exact hnat
  have h2 : (((X + B).card : ℝ) / (X.card : ℝ)) ^ h ≤ (((A + B).card : ℝ) / (A.card : ℝ)) ^ h :=
    pow_le_pow_left₀ (by positivity) hratio h
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hXpos))

/-! ### Directed Expansion / Abelian Cayley Reach-Ball Bridge -/

/-- For any group `Γ` (even non-Abelian), the `k`-step closed out-ball `X^{+k}` in
`cayleyDigraph Γ S` is exact pointwise multiplication `X * (insert 1 S)^k`. -/
theorem reachBall_cayleyDigraph_eq_mul_pow {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (S X : Finset Γ) (k : ℕ) :
    reachBall (cayleyDigraph Γ S) k X = X * (insert (1 : Γ) S) ^ k := by
  induction k with
  | zero =>
    rw [reachBall_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [reachBall_succ_eq_closedOut, ih, cayleyDigraph_closedOut_eq_mul, pow_succ, mul_assoc]

/-- **Abelian Cayley Reach-Ball Plünnecke–Ruzsa Bound (Exact `ℕ` Form):**
On any finite commutative Cayley digraph `G = cayleyDigraph Γ S`, any nonempty `X ⊆ Γ` controls
the `k`-step closed out-ball from `1`:
`|X|^k * |reachBall G k {1}| ≤ |closedOut G X|^k * |X|`. -/
theorem cayley_comm_reachBall_pluennecke_nat {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) {X : Finset Γ} (hX : X.Nonempty) (k : ℕ) :
    X.card ^ k * (reachBall (cayleyDigraph Γ S) k {1}).card ≤
      (closedOut (cayleyDigraph Γ S) X).card ^ k * X.card := by
  rw [reachBall_cayleyDigraph_eq_mul_pow, cayleyDigraph_closedOut_eq_mul]
  have h1 : ({1} : Finset Γ) * (insert (1 : Γ) S) ^ k = (insert (1 : Γ) S) ^ k := by
    rw [Finset.singleton_mul, one_smul]
  rw [h1]
  have hq := Finset.pluennecke_ruzsa_inequality_pow_mul hX (insert (1 : Γ) S) k
  have hpos : (0 : ℚ≥0) < (X.card : ℚ≥0) ^ k := pow_pos (Nat.cast_pos.2 hX.card_pos) k
  have hmul : (((insert (1 : Γ) S) ^ k).card : ℚ≥0) * (X.card : ℚ≥0) ^ k ≤
      ((X * insert (1 : Γ) S).card : ℚ≥0) ^ k * (X.card : ℚ≥0) := by
    calc
      (((insert (1 : Γ) S) ^ k).card : ℚ≥0) * (X.card : ℚ≥0) ^ k
          ≤ (((X * insert (1 : Γ) S).card : ℚ≥0) / (X.card : ℚ≥0)) ^ k * (X.card : ℚ≥0) *
              (X.card : ℚ≥0) ^ k := mul_le_mul_of_nonneg_right hq (le_of_lt hpos)
      _ = ((X * insert (1 : Γ) S).card : ℚ≥0) ^ k * (X.card : ℚ≥0) := by
          rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hpos)]
  rw [mul_comm] at hmul
  exact_mod_cast hmul

/-- **Abelian Cayley Reach-Ball Plünnecke–Ruzsa Bound (`ℝ` Form):**
`|reachBall G k {1}| ≤ (|closedOut G X| / |X|)^k * |X|`. -/
theorem cayley_comm_reachBall_pluennecke_real {Γ : Type*} [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) {X : Finset Γ} (hX : X.Nonempty) (k : ℕ) :
    ((reachBall (cayleyDigraph Γ S) k {1}).card : ℝ) ≤
      (((closedOut (cayleyDigraph Γ S) X).card : ℝ) / (X.card : ℝ)) ^ k * (X.card : ℝ) := by
  have hnat : ((X.card ^ k * (reachBall (cayleyDigraph Γ S) k {1}).card : ℕ) : ℝ) ≤
      (((closedOut (cayleyDigraph Γ S) X).card ^ k * X.card : ℕ) : ℝ) :=
    Nat.cast_le.2 (cayley_comm_reachBall_pluennecke_nat S hX k)
  push_cast at hnat
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.2 hX.card_pos
  have hpowpos : (0 : ℝ) < (X.card : ℝ) ^ k := pow_pos hXpos k
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpowpos, mul_comm]
  exact hnat

end PetridisPluenneckeRuzsa

/-! ## Section 3: Kneser's Addition Theorem (1953) & Corollaries -/

section KneserTheorem

section StabilizerPrimitives

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Additive stabilizer subgroup `stab S = {g ∈ G | g +ᵥ S = S}` of a finite subset `S ⊆ G`. -/
def stab (S : Finset G) : AddSubgroup G :=
  AddAction.stabilizer G S

lemma mem_stab_iff {S : Finset G} {g : G} : g ∈ stab S ↔ g +ᵥ S = S :=
  AddAction.mem_stabilizer_iff

lemma mem_stab_iff_forall {S : Finset G} {g : G} : g ∈ stab S ↔ ∀ x : G, g + x ∈ S ↔ x ∈ S :=
  AddAction.mem_stabilizer_finset

lemma mem_stab_iff_forall_mem {S : Finset G} {g : G} : g ∈ stab S ↔ ∀ ⦃x : G⦄, x ∈ S → g + x ∈ S :=
  AddAction.mem_stabilizer_finset'

lemma stab_finite {S : Finset G} (hS : S.Nonempty) : (stab S : Set G).Finite := by
  rw [stab, ← AddAction.stabilizer_coe_finset]
  exact AddAction.stabilizer_finite (Finset.coe_nonempty.2 hS) S.finite_toSet

/-- Finite stabilizer set `stabFinset S : Finset G` (defined for all `S`, exact for nonempty `S`). -/
noncomputable def stabFinset (S : Finset G) : Finset G :=
  if h : S.Nonempty then (stab_finite h).toFinset else ∅

lemma mem_stabFinset {S : Finset G} (hS : S.Nonempty) {g : G} :
    g ∈ stabFinset S ↔ g ∈ stab S := by
  simp [stabFinset, hS]

lemma zero_mem_stabFinset {S : Finset G} (hS : S.Nonempty) : (0 : G) ∈ stabFinset S :=
  (mem_stabFinset hS).2 (stab S).zero_mem

lemma stabFinset_nonempty {S : Finset G} (hS : S.Nonempty) : (stabFinset S).Nonempty :=
  ⟨0, zero_mem_stabFinset hS⟩

lemma stabFinset_card_pos {S : Finset G} (hS : S.Nonempty) : 1 ≤ (stabFinset S).card :=
  Finset.card_pos.2 (stabFinset_nonempty hS)

lemma stab_le_stab_add_left (A B : Finset G) : stab B ≤ stab (A + B) := by
  intro g hg
  rw [mem_stab_iff] at hg ⊢
  rw [add_comm A B, ← vadd_add_assoc, hg, add_comm]

lemma stab_le_stab_add_right (A B : Finset G) : stab A ≤ stab (A + B) := by
  rw [add_comm A B]
  exact stab_le_stab_add_left B A

lemma stab_vadd (g : G) (S : Finset G) : stab (g +ᵥ S) = stab S := by
  ext x
  simp only [mem_stab_iff]
  constructor
  · intro h
    have h1 := congrArg ((-g) +ᵥ ·) h
    simpa [vadd_comm x g, neg_vadd_vadd] using h1
  · intro h
    rw [vadd_comm x g, h]

lemma add_stabFinset_self {S : Finset G} (hS : S.Nonempty) : S + stabFinset S = S := by
  ext y
  rw [Finset.mem_add]
  constructor
  · rintro ⟨x, hx, h, hh, rfl⟩
    rw [add_comm]
    exact (mem_stab_iff_forall_mem.1 ((mem_stabFinset hS).1 hh)) hx
  · intro hy
    exact ⟨y, hy, 0, zero_mem_stabFinset hS, add_zero y⟩

lemma subset_add_of_zero_mem {A H : Finset G} (h0 : (0 : G) ∈ H) : A ⊆ A + H := by
  intro a ha
  exact Finset.mem_add.2 ⟨a, ha, 0, h0, add_zero a⟩

/-- Coset-fiber cardinality formula: for any finite subgroup `H : AddSubgroup G` with finset `Hfin`,
`|S + Hfin| = |(S.image π)| * |Hfin|` where `π : G →+ G ⧸ H` is the quotient map. -/
lemma card_add_subgroup_eq_card_image_mul (H : AddSubgroup G) (hH : (H : Set G).Finite)
    (S : Finset G) :
    (S + hH.toFinset).card = (S.image (QuotientAddGroup.mk' H)).card * hH.toFinset.card := by
  let π := QuotientAddGroup.mk' H
  let Hfin := hH.toFinset
  have hmem_Hfin : ∀ x : G, x ∈ Hfin ↔ x ∈ H := fun x => Set.Finite.mem_toFinset hH
  -- Partition `S + Hfin` by quotient fibers `q ↦ rep(q) +ᵥ Hfin`.
  let fiber : G ⧸ H → Finset G := fun q => (S + Hfin).filter fun x => π x = q
  have hpart : S + Hfin = (S.image π).biUnion fiber := by
    ext x
    simp only [Finset.mem_biUnion, fiber, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hx
      rcases Finset.mem_add.1 hx with ⟨s, hs, h, hh, rfl⟩
      refine ⟨π s, ⟨s, hs, rfl⟩, hx, ?_⟩
      have hπh : π h = 0 := (QuotientAddGroup.eq_zero_iff h).2 ((hmem_Hfin h).1 hh)
      rw [map_add, hπh, add_zero]
    · rintro ⟨_, _, hx, _⟩
      exact hx
  have hpw : Set.PairwiseDisjoint (S.image π : Set (G ⧸ H)) fiber := by
    intro q₁ _ q₂ _ hne
    change Disjoint (fiber q₁) (fiber q₂)
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  have hfiber_card : ∀ q ∈ S.image π, (fiber q).card = Hfin.card := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨s, hs, rfl⟩
    have hfib_eq : fiber (π s) = s +ᵥ Hfin := by
      ext x
      simp only [fiber, Finset.mem_filter, Finset.mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨_, hπ⟩
        have hdiff : x - s ∈ H := by
          have : π (x - s) = 0 := by rw [map_sub, hπ, sub_self]
          exact (QuotientAddGroup.eq_zero_iff _).1 this
        exact ⟨x - s, (hmem_Hfin _).2 hdiff, by abel⟩
      · rintro ⟨h, hh, rfl⟩
        refine ⟨Finset.mem_add.2 ⟨s, hs, h, hh, rfl⟩, ?_⟩
        have hπh : π h = 0 := (QuotientAddGroup.eq_zero_iff h).2 ((hmem_Hfin h).1 hh)
        rw [map_add, hπh, add_zero]
    rw [hfib_eq, Finset.card_vadd_finset]
  rw [hpart, Finset.card_biUnion hpw, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
    smul_eq_mul]

/-- If `H ≤ stab S` and `H` is finite, then `|H| ∣ |S|`. -/
lemma card_subgroup_dvd_card_of_le_stab {H : AddSubgroup G} (hH : (H : Set G).Finite)
    {S : Finset G} (hle : H ≤ stab S) : hH.toFinset.card ∣ S.card := by
  have heq : S + hH.toFinset = S := by
    ext y
    rw [Finset.mem_add]
    constructor
    · rintro ⟨x, hx, h, hh, rfl⟩
      rw [add_comm]
      exact (mem_stab_iff_forall_mem.1 (hle ((Set.Finite.mem_toFinset hH).1 hh))) hx
    · intro hy
      exact ⟨y, hy, 0, (Set.Finite.mem_toFinset hH).2 H.zero_mem, add_zero y⟩
  rw [← heq, card_add_subgroup_eq_card_image_mul H hH S]
  exact dvd_mul_left _ _

/-- **Stabilizer Divisibility:** For any nonempty `S : Finset G`, `|stabFinset S| ∣ |S|`. -/
theorem card_stabFinset_dvd_card {S : Finset G} (hS : S.Nonempty) :
    (stabFinset S).card ∣ S.card := by
  simpa [stabFinset, hS] using card_subgroup_dvd_card_of_le_stab (stab_finite hS) (le_refl (stab S))

private lemma add_le_of_dvd_of_lt {d x y : ℕ} (hdx : d ∣ x) (hdy : d ∣ y) (hlt : x < y) :
    x + d ≤ y := by
  rcases hdx with ⟨p, rfl⟩
  rcases hdy with ⟨q, rfl⟩
  have hdpos : 0 < d := by
    by_contra h0
    have : d = 0 := by omega
    subst this; simp at hlt
  have hpq : p < q := (Nat.mul_lt_mul_left hdpos).1 hlt
  have h1 : d * (p + 1) ≤ d * q := Nat.mul_le_mul_left d hpq
  linarith [mul_add d p 1]

private lemma subgroup_toFinset_add_self (H : AddSubgroup G) (hH : (H : Set G).Finite) :
    hH.toFinset + hH.toFinset = hH.toFinset := by
  ext x
  simp only [Finset.mem_add, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact H.add_mem ha hb
  · intro hx; exact ⟨x, hx, 0, H.zero_mem, add_zero x⟩

private lemma stabFinset_eq_singleton_zero_of_bot {S : Finset G} (hS : S.Nonempty)
    (hbot : stab S = ⊥) : stabFinset S = {0} := by
  ext g
  rw [mem_stabFinset hS, hbot, AddSubgroup.mem_bot, Finset.mem_singleton]

end StabilizerPrimitives

/-- Core inductive proof of Kneser's Addition Theorem for arbitrary Abelian groups (finite or
infinite), by strong induction on `|A + B| + |A|` via convergent pairs `(C, H)`. -/
private theorem kneser_add_aux.{u} :
    ∀ (n : ℕ) {G : Type u} [AddCommGroup G] [DecidableEq G] (A B : Finset G),
      A.Nonempty → B.Nonempty → (A + B).card + A.card ≤ n →
      (A + stabFinset (A + B)).card + (B + stabFinset (A + B)).card ≤
        (A + B).card + (stabFinset (A + B)).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ A B hA hB hbound
    have hAB_ne : (A + B).Nonempty := hA.add hB
    let Ksub : AddSubgroup G := stab (A + B)
    let Kfin : Finset G := stabFinset (A + B)
    -- Step 1: If `stab (A + B) ≠ ⊥`, pass to the quotient `G ⧸ stab (A + B)`!
    by_cases hKbot : Ksub ≠ ⊥
    · have hK_fin : (Ksub : Set G).Finite := stab_finite hAB_ne
      have hKfin_eq : Kfin = hK_fin.toFinset := by simp [Kfin, stabFinset, hAB_ne]
      have hK_ge2 : 2 ≤ Kfin.card := by
        have hne_zero : ∃ g : G, g ∈ Ksub ∧ g ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hKbot
          ext g
          simp only [AddSubgroup.mem_bot]
          exact ⟨fun hg => hall g hg, fun hg => hg ▸ Ksub.zero_mem⟩
        rcases hne_zero with ⟨g, hg, hg0⟩
        have hsub : ({0, g} : Finset G) ⊆ Kfin := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxg
          · exact zero_mem_stabFinset hAB_ne
          · rw [Finset.mem_singleton.1 hxg]; exact (mem_stabFinset hAB_ne).2 hg
        have h2 : ({0, g} : Finset G).card = 2 := by
          rw [Finset.card_pair hg0.symm]
        exact h2 ▸ Finset.card_le_card hsub
      let π := QuotientAddGroup.mk' Ksub
      let A' : Finset (G ⧸ Ksub) := A.image π
      let B' : Finset (G ⧸ Ksub) := B.image π
      have hA'ne : A'.Nonempty := hA.image π
      have hB'ne : B'.Nonempty := hB.image π
      have hsum_img : A' + B' = (A + B).image π := by
        ext q
        simp only [A', B', Finset.mem_add, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add π a b⟩
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨π a, ⟨a, ha, rfl⟩, π b, ⟨b, hb, rfl⟩, (map_add π a b).symm⟩
      have hAB_card : (A + B).card = (A' + B').card * Kfin.card := by
        have h1 : A + B + Kfin = A + B := add_stabFinset_self hAB_ne
        rw [← h1, hKfin_eq,
          card_add_subgroup_eq_card_image_mul Ksub hK_fin (A + B), ← hsum_img]
      have hAK_card : (A + Kfin).card = A'.card * Kfin.card := by
        rw [hKfin_eq, card_add_subgroup_eq_card_image_mul Ksub hK_fin A]
      have hBK_card : (B + Kfin).card = B'.card * Kfin.card := by
        rw [hKfin_eq, card_add_subgroup_eq_card_image_mul Ksub hK_fin B]
      have hAB'_pos : 1 ≤ (A' + B').card := Finset.card_pos.2 (hA'ne.add hB'ne)
      have hlt_sum : (A' + B').card < (A + B).card := by
        rw [hAB_card]
        nlinarith
      have hle_A' : A'.card ≤ A.card := Finset.card_image_le
      have hlt_n : (A' + B').card + A'.card < n := by omega
      have hIH := ih ((A' + B').card + A'.card) hlt_n A' B' hA'ne hB'ne le_rfl
      have hstab_quot : stab (A' + B') = ⊥ := by
        ext q
        simp only [AddSubgroup.mem_bot, mem_stab_iff_forall_mem]
        constructor
        · intro hq
          induction q using QuotientAddGroup.induction_on with
          | H g =>
            refine (QuotientAddGroup.eq_zero_iff g).2 (mem_stab_iff_forall_mem.2 fun z hz => ?_)
            have hqz : π (g + z) ∈ A' + B' := by
              rw [map_add]
              exact hq (by rw [hsum_img]; exact Finset.mem_image.2 ⟨z, hz, rfl⟩)
            rw [hsum_img] at hqz
            rcases Finset.mem_image.1 hqz with ⟨w, hw, hπeq⟩
            have hdiff : g + z - w ∈ Ksub := by
              have : π (g + z - w) = 0 := by rw [map_sub, hπeq, sub_self]
              exact (QuotientAddGroup.eq_zero_iff _).1 this
            have hgz : g + z = (g + z - w) + w := by abel
            rw [hgz]
            exact (mem_stab_iff_forall_mem.1 hdiff) hw
        · rintro rfl x hx; simpa using hx
      have hstab_qfin : stabFinset (A' + B') = {0} :=
        stabFinset_eq_singleton_zero_of_bot (hA'ne.add hB'ne) hstab_quot
      rw [hstab_qfin] at hIH
      have hIH' : A'.card + B'.card ≤ (A' + B').card + 1 := by simpa using hIH
      rw [hAK_card, hBK_card, hAB_card]
      have := Nat.mul_le_mul_right Kfin.card hIH'
      linarith [add_mul A'.card B'.card Kfin.card, add_mul (A' + B').card 1 Kfin.card]
    -- Step 2: Now `stab (A + B) = ⊥`, so we only need `|A| + |B| ≤ |A + B| + 1`.
    · push Not at hKbot
      have hK0 : Kfin = {0} := stabFinset_eq_singleton_zero_of_bot hAB_ne hKbot
      suffices hgoal : A.card + B.card ≤ (A + B).card + 1 by
        simpa [Kfin, hK0] using hgoal
      by_cases hA1 : A.card = 1
      · rcases Finset.card_eq_one.1 hA1 with ⟨a, rfl⟩
        have : ({a} + B).card = B.card := by
          rw [Finset.singleton_add, Finset.card_vadd_finset]
        omega
      · have hA_ge2 : 2 ≤ A.card := by have := hA.card_pos; omega
        obtain ⟨a₁, ha₁, a₂, ha₂, hne12⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
        -- Find `b₀ ∈ B` with `(a₁ - a₂) + b₀ ∉ B` since `stab B ≤ stab (A + B) = ⊥`.
        have hnot_stabB : a₁ - a₂ ∉ stab B := by
          intro hmem
          have h0 : a₁ - a₂ = 0 := AddSubgroup.mem_bot.1 (hKbot ▸ stab_le_stab_add_left A B hmem)
          exact hne12 (sub_eq_zero.1 h0)
        have hex_b : ∃ b₀ ∈ B, (a₁ - a₂) + b₀ ∉ B := by
          by_contra hall
          push Not at hall
          exact hnot_stabB (mem_stab_iff_forall_mem.2 fun b hb => hall b hb)
        obtain ⟨b₀, hb₀, hnotB⟩ := hex_b
        -- Translate `B` by `a₂ - b₀` so `a₂ ∈ A ∩ B'` and `a₁ ∉ B'`.
        let B₁ : Finset G := (a₂ - b₀) +ᵥ B
        have hB₁_card : B₁.card = B.card := Finset.card_vadd_finset _ _
        have hAB₁_eq : A + B₁ = (a₂ - b₀) +ᵥ (A + B) := by
          show A + ((a₂ - b₀) +ᵥ B) = (a₂ - b₀) +ᵥ (A + B)
          rw [add_comm A ((a₂ - b₀) +ᵥ B), vadd_add_assoc, add_comm B A]
        have hAB₁_card : (A + B₁).card = (A + B).card := by
          rw [hAB₁_eq, Finset.card_vadd_finset]
        have hstab_AB₁ : stab (A + B₁) = ⊥ := by
          rw [hAB₁_eq, stab_vadd]; exact hKbot
        rw [← hB₁_card, ← hAB₁_card]
        have ha₂_in : a₂ ∈ A ∩ B₁ := Finset.mem_inter.2 ⟨ha₂,
          Finset.mem_vadd_finset.2 ⟨b₀, hb₀, by simp [vadd_eq_add]⟩⟩
        have ha₁_not : a₁ ∉ B₁ := by
          intro hmem
          rcases Finset.mem_vadd_finset.1 hmem with ⟨b, hb, heq⟩
          have : (a₁ - a₂) + b₀ = b := by
            simp only [vadd_eq_add] at heq
            rw [← heq]; abel
          exact hnotB (this ▸ hb)
        have hinter_ne : (A ∩ B₁).Nonempty := ⟨a₂, ha₂_in⟩
        have hinter_lt : (A ∩ B₁).card < A.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, ?_⟩)
          intro heq
          have : a₁ ∈ A ∩ B₁ := heq.symm ▸ ha₁
          exact ha₁_not (Finset.mem_inter.1 this).2
        -- Step 3: Convergent pairs `(C, H)` with `C.Nonempty`, `C ⊆ A + B₁`, `H ≤ stab C`.
        let U : Finset G := A ∪ B₁
        let IsConv : Finset G → AddSubgroup G → Prop := fun C H =>
          ∃ (hCne : C.Nonempty) (_ : C ⊆ A + B₁) (hHle : H ≤ stab C),
            let hHfin : (H : Set G).Finite := (stab_finite hCne).subset hHle
            (A ∩ B₁).card + (U + hHfin.toFinset).card ≤ C.card + hHfin.toFinset.card
        -- Base convergent `(C₀, stab C₀)` where `C₀ = (A ∩ B₁) + (A ∪ B₁)`.
        let C₀ : Finset G := (A ∩ B₁) + U
        have hC₀_sub : C₀ ⊆ A + B₁ := by
          intro z hz
          rcases Finset.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
          rcases Finset.mem_inter.1 hx with ⟨hxA, hxB⟩
          rcases Finset.mem_union.1 hy with hyA | hyB
          · exact Finset.mem_add.2 ⟨y, hyA, x, hxB, add_comm y x⟩
          · exact Finset.mem_add.2 ⟨x, hxA, y, hyB, rfl⟩
        have hU_ne : U.Nonempty := hA.mono Finset.subset_union_left
        have hC₀_ne : C₀.Nonempty := hinter_ne.add hU_ne
        have hC₀_lt : C₀.card + (A ∩ B₁).card < n := by
          have := Finset.card_le_card hC₀_sub
          omega
        have hIH₀ := ih (C₀.card + (A ∩ B₁).card) hC₀_lt (A ∩ B₁) U hinter_ne hU_ne le_rfl
        have hConv_exists : ∃ m : ℕ, ∃ (C : Finset G) (H : AddSubgroup G)
            (hCne : C.Nonempty) (_ : C ⊆ A + B₁) (hHle : H ≤ stab C),
            let hHfin : (H : Set G).Finite := (stab_finite hCne).subset hHle
            (A ∩ B₁).card + (U + hHfin.toFinset).card ≤ C.card + hHfin.toFinset.card ∧
            hHfin.toFinset.card = m := by
          refine ⟨(stab_finite hC₀_ne).toFinset.card, C₀, stab C₀, hC₀_ne, hC₀_sub, le_refl _, ?_, rfl⟩
          have h0 : (0 : G) ∈ (stab_finite hC₀_ne).toFinset :=
            (Set.Finite.mem_toFinset _).2 (stab C₀).zero_mem
          have hle_inter : (A ∩ B₁).card ≤ ((A ∩ B₁) + (stab_finite hC₀_ne).toFinset).card :=
            Finset.card_le_card (subset_add_of_zero_mem h0)
          have hsf : stabFinset C₀ = (stab_finite hC₀_ne).toFinset := by
            simp [stabFinset, hC₀_ne]
          rw [hsf] at hIH₀
          exact (Nat.add_le_add_right hle_inter _).trans hIH₀
        -- Pick a convergent pair `(C, H)` minimizing `|Hfin|`.
        let mMin : ℕ := Nat.find hConv_exists
        obtain ⟨C, H, hCne, hCsub, hHle, hConv_ineq, hHcard⟩ := Nat.find_spec hConv_exists
        let hHfin : (H : Set G).Finite := (stab_finite hCne).subset hHle
        let Hfin : Finset G := hHfin.toFinset
        have hHcard_eq : Hfin.card = mMin := hHcard
        have hmem_Hfin : ∀ x : G, x ∈ Hfin ↔ x ∈ H := fun x => Set.Finite.mem_toFinset hHfin
        have h0H : (0 : G) ∈ Hfin := (hmem_Hfin 0).2 H.zero_mem
        have hHpos : 1 ≤ Hfin.card := Finset.card_pos.2 ⟨0, h0H⟩
        -- Step 4: If `|Hfin| = 1`, then `Hfin = {0}` and we immediately conclude!
        by_cases hH1 : Hfin.card = 1
        · have hH_eq0 : Hfin = {0} := by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hH1
            have : (0 : G) ∈ ({x} : Finset G) := hx ▸ h0H
            rw [Finset.mem_singleton] at this
            subst this; exact hx
          have hU0 : U + Hfin = U := by
            rw [hH_eq0]
            exact add_zero U
          have hconv1 : (A ∩ B₁).card + (A ∪ B₁).card ≤ C.card + 1 := by
            have h1 : (A ∩ B₁).card + (U + Hfin).card ≤ C.card + Hfin.card := hConv_ineq
            rw [hU0, hH1] at h1
            exact h1
          have hUC := Finset.card_union_add_card_inter A B₁
          have hCle : C.card ≤ (A + B₁).card := Finset.card_le_card hCsub
          change A.card + B₁.card ≤ (A + B₁).card + 1
          omega
        -- Step 5: `2 ≤ |Hfin|`; derive a contradiction against minimality of `mMin = |Hfin|`!
        · exfalso
          have hH_ge2 : 2 ≤ Hfin.card := by omega
          have hnot_le : ¬ (H ≤ stab (A + B₁)) := by
            intro hle
            rw [hstab_AB₁] at hle
            have hH_eq0 : Hfin = {0} := by
              ext x
              rw [hmem_Hfin, Finset.mem_singleton]
              exact ⟨fun hx => AddSubgroup.mem_bot.1 (hle hx), fun hx => hx ▸ H.zero_mem⟩
            have : Hfin.card = 1 := by rw [hH_eq0]; simp
            omega
          -- Pick `a ∈ A`, `b ∈ B₁`, `h ∈ H` with `a + b + h ∉ A + B₁`.
          have hex_ab : ∃ a ∈ A, ∃ b ∈ B₁, ¬ ((a + b) +ᵥ Hfin ⊆ A + B₁) := by
            by_contra hall
            push Not at hall
            apply hnot_le
            intro h hh
            refine mem_stab_iff_forall_mem.2 fun z hz => ?_
            rcases Finset.mem_add.1 hz with ⟨a, ha, b, hb, rfl⟩
            have hsub := hall a ha b hb
            have hmem : h + (a + b) ∈ (a + b) +ᵥ Hfin :=
              Finset.mem_vadd_finset.2 ⟨h, (hmem_Hfin h).2 hh, by simp [vadd_eq_add, add_comm]⟩
            exact hsub hmem
          obtain ⟨a, haA, b, hbB, hnot_coset⟩ := hex_ab
          -- `C` is completely disjoint from `(a + b) +ᵥ Hfin`.
          have hC_disj : Disjoint C ((a + b) +ᵥ Hfin) := by
            rw [Finset.disjoint_left]
            intro c hcC hc_cos
            apply hnot_coset
            rcases Finset.mem_vadd_finset.1 hc_cos with ⟨h₀, hh₀, hc_eq⟩
            intro z hz
            rcases Finset.mem_vadd_finset.1 hz with ⟨h, hh, rfl⟩
            have hdiff : h - h₀ ∈ H := H.sub_mem ((hmem_Hfin h).1 hh) ((hmem_Hfin h₀).1 hh₀)
            have hz_eq : (a + b) +ᵥ h = (h - h₀) + c := by
              simp only [vadd_eq_add] at hc_eq ⊢
              rw [← hc_eq]; abel
            rw [hz_eq]
            exact hCsub ((mem_stab_iff_forall_mem.1 (hHle hdiff)) hcC)
          -- Helper: for ANY nonempty `X ⊆ A ∩ (x +ᵥ Hfin)`, `Y ⊆ B₁ ∩ (y +ᵥ Hfin)` with
          -- `x + y = a + b`, `X + Y` lies in `(a + b) +ᵥ Hfin`, is disjoint from `C`, and yields
          -- `H_XY := stab (X + Y) ≤ H`, `|H_XY| < |H|`, IH, and failure of both `(C ∪ (X+Y), H_XY)`
          -- and `(C ∪ (X+Y), ⊥)` to be convergent!
          have hslice : ∀ (X Y : Finset G) (x y : G),
              X.Nonempty → Y.Nonempty → X ⊆ A → Y ⊆ B₁ →
              X ⊆ x +ᵥ Hfin → Y ⊆ y +ᵥ Hfin → x + y = a + b →
              ∃ (K : AddSubgroup G) (hKfin : (K : Set G).Finite),
                K ≤ H ∧
                hKfin.toFinset.card < Hfin.card ∧
                hKfin.toFinset.card ∣ Hfin.card ∧
                hKfin.toFinset.card ∣ (X + hKfin.toFinset).card ∧
                hKfin.toFinset.card ∣ (Y + hKfin.toFinset).card ∧
                (X + hKfin.toFinset).card + (Y + hKfin.toFinset).card ≤
                  (X + Y).card + hKfin.toFinset.card ∧
                (X + hKfin.toFinset).card + (Y + hKfin.toFinset).card + (U + Hfin).card <
                  Hfin.card + (U + hKfin.toFinset).card ∧
                (X + Y).card + 1 + (U + Hfin).card < Hfin.card + U.card := by
            intro X Y x y hXne hYne hXA hYB hXx hYy hxy
            have hXY_ne : (X + Y).Nonempty := hXne.add hYne
            have hXY_sub_AB : X + Y ⊆ A + B₁ := Finset.add_subset_add hXA hYB
            have hXY_sub_cos : X + Y ⊆ (a + b) +ᵥ Hfin := by
              intro z hz
              rcases Finset.mem_add.1 hz with ⟨u, hu, v, hv, rfl⟩
              rcases Finset.mem_vadd_finset.1 (hXx hu) with ⟨h₁, hh₁, rfl⟩
              rcases Finset.mem_vadd_finset.1 (hYy hv) with ⟨h₂, hh₂, rfl⟩
              refine Finset.mem_vadd_finset.2 ⟨h₁ + h₂,
                (hmem_Hfin _).2 (H.add_mem ((hmem_Hfin _).1 hh₁) ((hmem_Hfin _).1 hh₂)), ?_⟩
              simp only [vadd_eq_add, ← hxy]; abel
            have hC_disj_XY : Disjoint C (X + Y) := hC_disj.mono_right hXY_sub_cos
            have hXY_lt_AB : (X + Y).card < (A + B₁).card := by
              have hdisj_union : (C ∪ (X + Y)).card = C.card + (X + Y).card :=
                Finset.card_union_of_disjoint hC_disj_XY
              have hle_AB : (C ∪ (X + Y)).card ≤ (A + B₁).card :=
                Finset.card_le_card (Finset.union_subset hCsub hXY_sub_AB)
              have hCpos : 1 ≤ C.card := Finset.card_pos.2 hCne
              omega
            have hXY_lt_n : (X + Y).card + X.card < n := by
              have := Finset.card_le_card hXA
              omega
            have hIH_XY := ih ((X + Y).card + X.card) hXY_lt_n X Y hXne hYne le_rfl
            let K : AddSubgroup G := stab (X + Y)
            have hKfin : (K : Set G).Finite := stab_finite hXY_ne
            have hK_eq_sf : stabFinset (X + Y) = hKfin.toFinset := by
              simp [stabFinset, hXY_ne, K]
            rw [hK_eq_sf] at hIH_XY
            have hK_le_H : K ≤ H := by
              intro g hg
              obtain ⟨w, hw⟩ := hXY_ne
              have hgw : g + w ∈ X + Y := (mem_stab_iff_forall_mem.1 hg) hw
              rcases Finset.mem_vadd_finset.1 (hXY_sub_cos hw) with ⟨h₁, hh₁, hw_eq⟩
              rcases Finset.mem_vadd_finset.1 (hXY_sub_cos hgw) with ⟨h₂, hh₂, hgw_eq⟩
              have hg_eq : g = h₂ - h₁ := by
                simp only [vadd_eq_add] at hw_eq hgw_eq
                have : g + (a + b + h₁) = a + b + h₂ := by rw [hw_eq, hgw_eq]
                calc g = g + (a + b + h₁) - (a + b + h₁) := by abel
                  _ = (a + b + h₂) - (a + b + h₁) := by rw [this]
                  _ = h₂ - h₁ := by abel
              rw [hg_eq]
              exact H.sub_mem ((hmem_Hfin _).1 hh₂) ((hmem_Hfin _).1 hh₁)
            have hXY_lt_H : (X + Y).card < Hfin.card := by
              refine lt_of_lt_of_le (Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.2 ⟨hXY_sub_cos, ?_⟩))
                (le_of_eq (Finset.card_vadd_finset (a + b) Hfin))
              intro heq
              exact hnot_coset (heq ▸ hXY_sub_AB)
            have hK_lt_H : hKfin.toFinset.card < Hfin.card := by
              have hdvd_XY : hKfin.toFinset.card ∣ (X + Y).card :=
                card_subgroup_dvd_card_of_le_stab hKfin (le_refl K)
              have hle_XY : hKfin.toFinset.card ≤ (X + Y).card :=
                Nat.le_of_dvd (Finset.card_pos.2 hXY_ne) hdvd_XY
              exact lt_of_le_of_lt hle_XY hXY_lt_H
            have hdvd_H : hKfin.toFinset.card ∣ Hfin.card := by
              have hle_stabH : K ≤ stab Hfin := by
                intro g hg
                refine mem_stab_iff_forall_mem.2 fun h hh => ?_
                exact (hmem_Hfin _).2 (H.add_mem (hK_le_H hg) ((hmem_Hfin h).1 hh))
              exact card_subgroup_dvd_card_of_le_stab hKfin hle_stabH
            have hdvd_XK : hKfin.toFinset.card ∣ (X + hKfin.toFinset).card := by
              rw [card_add_subgroup_eq_card_image_mul K hKfin X]
              exact dvd_mul_left _ _
            have hdvd_YK : hKfin.toFinset.card ∣ (Y + hKfin.toFinset).card := by
              rw [card_add_subgroup_eq_card_image_mul K hKfin Y]
              exact dvd_mul_left _ _
            -- `C_new := C ∪ (X + Y)` has `K ≤ stab C_new` and `⊥ ≤ stab C_new`.
            let C_new : Finset G := C ∪ (X + Y)
            have hC_new_ne : C_new.Nonempty := hCne.mono Finset.subset_union_left
            have hC_new_sub : C_new ⊆ A + B₁ := Finset.union_subset hCsub hXY_sub_AB
            have hC_new_card : C_new.card = C.card + (X + Y).card :=
              Finset.card_union_of_disjoint hC_disj_XY
            have hK_le_Cnew : K ≤ stab C_new := by
              intro g hg
              refine mem_stab_iff_forall_mem.2 fun z hz => ?_
              rcases Finset.mem_union.1 hz with hzC | hzXY
              · exact Finset.mem_union_left _ ((mem_stab_iff_forall_mem.1 (hHle (hK_le_H hg))) hzC)
              · exact Finset.mem_union_right _ ((mem_stab_iff_forall_mem.1 hg) hzXY)
            have hnot_conv_K :
                C_new.card + hKfin.toFinset.card < (A ∩ B₁).card + (U + hKfin.toFinset).card := by
              by_contra hge
              push Not at hge
              have hle_min : mMin ≤ hKfin.toFinset.card :=
                Nat.find_min' hConv_exists ⟨C_new, K, hC_new_ne, hC_new_sub, hK_le_Cnew,
                  by convert hge, rfl⟩
              omega
            have hnot_conv_bot :
                C_new.card + 1 < (A ∩ B₁).card + U.card := by
              by_contra hge
              push Not at hge
              have hbot_le : (⊥ : AddSubgroup G) ≤ stab C_new := bot_le
              have hbot_fin : ((⊥ : AddSubgroup G) : Set G).Finite :=
                (stab_finite hC_new_ne).subset hbot_le
              have hbot_eq : hbot_fin.toFinset = {0} := by
                ext z; simp
              have hle_min : mMin ≤ 1 := by
                refine Nat.find_min' hConv_exists (m := 1)
                  ⟨C_new, ⊥, hC_new_ne, hC_new_sub, hbot_le, ?_, ?_⟩
                · change (A ∩ B₁).card + (U + hbot_fin.toFinset).card ≤
                    C_new.card + hbot_fin.toFinset.card
                  have hU0 : U + ({0} : Finset G) = U := by
                    ext z; simp [Finset.mem_add]
                  rw [hbot_eq, hU0, Finset.card_singleton]
                  exact hge
                · change hbot_fin.toFinset.card = 1
                  rw [hbot_eq, Finset.card_singleton]
              omega
            have hdag : (X + hKfin.toFinset).card + (Y + hKfin.toFinset).card + (U + Hfin).card <
                Hfin.card + (U + hKfin.toFinset).card := by
              have h1 : (A ∩ B₁).card + (U + Hfin).card ≤ C.card + Hfin.card := hConv_ineq
              rw [hC_new_card] at hnot_conv_K
              omega
            have hddag : (X + Y).card + 1 + (U + Hfin).card < Hfin.card + U.card := by
              have h1 : (A ∩ B₁).card + (U + Hfin).card ≤ C.card + Hfin.card := hConv_ineq
              rw [hC_new_card] at hnot_conv_bot
              omega
            exact ⟨K, hKfin, hK_le_H, hK_lt_H, hdvd_H, hdvd_XK, hdvd_YK, hIH_XY, hdag, hddag⟩
          -- Define the four localized coset slices `A₁, B₁', A₂, B₂`.
          let A₁ : Finset G := A ∩ (a +ᵥ Hfin)
          let B₁' : Finset G := B₁ ∩ (b +ᵥ Hfin)
          let A₂ : Finset G := A ∩ (b +ᵥ Hfin)
          let B₂ : Finset G := B₁ ∩ (a +ᵥ Hfin)
          have hA₁_ne : A₁.Nonempty := ⟨a, Finset.mem_inter.2 ⟨haA,
            Finset.mem_vadd_finset.2 ⟨0, h0H, by simp⟩⟩⟩
          have hB₁'_ne : B₁'.Nonempty := ⟨b, Finset.mem_inter.2 ⟨hbB,
            Finset.mem_vadd_finset.2 ⟨0, h0H, by simp⟩⟩⟩
          obtain ⟨H₁, hH₁fin, hH₁le, hH₁_lt, hH₁_dvd_H, hH₁_dvd_A₁, hH₁_dvd_B₁,
            hIH₁, hdag₁, hddag₁⟩ :=
            hslice A₁ B₁' a b hA₁_ne hB₁'_ne Finset.inter_subset_left Finset.inter_subset_left
              Finset.inter_subset_right Finset.inter_subset_right rfl
          set H₁fin := hH₁fin.toFinset
          have hH₁_sub_H : H₁fin ⊆ Hfin := fun x hx =>
            (hmem_Hfin x).2 (hH₁le ((Set.Finite.mem_toFinset hH₁fin).1 hx))
          -- Helper: intersection of `U + H₁fin` with a coset `x +ᵥ Hfin`.
          have hinter_UH₁ : ∀ x : G,
              (U + H₁fin) ∩ (x +ᵥ Hfin) ⊆
                ((A ∩ (x +ᵥ Hfin)) + H₁fin) ∪ ((B₁ ∩ (x +ᵥ Hfin)) + H₁fin) := by
            intro x z hz
            rcases Finset.mem_inter.1 hz with ⟨hzU, hzC⟩
            rcases Finset.mem_add.1 hzU with ⟨u, huU, k, hk, rfl⟩
            rcases Finset.mem_vadd_finset.1 hzC with ⟨h, hh, heq⟩
            have hu_cos : u ∈ x +ᵥ Hfin := by
              refine Finset.mem_vadd_finset.2 ⟨h - k,
                (hmem_Hfin _).2 (H.sub_mem ((hmem_Hfin h).1 hh)
                  (hH₁le ((Set.Finite.mem_toFinset hH₁fin).1 hk))), ?_⟩
              simp only [vadd_eq_add] at heq ⊢
              calc x + (h - k) = (x + h) - k := by abel
                _ = (u + k) - k := by rw [heq]
                _ = u := by abel
            rcases Finset.mem_union.1 huU with huA | huB
            · exact Finset.mem_union_left _
                (Finset.mem_add.2 ⟨u, Finset.mem_inter.2 ⟨huA, hu_cos⟩, k, hk, rfl⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_add.2 ⟨u, Finset.mem_inter.2 ⟨huB, hu_cos⟩, k, hk, rfl⟩)
          have hcoset_sub_UH : ∀ x ∈ U, x +ᵥ Hfin ⊆ U + Hfin := fun x hx z hz => by
            rcases Finset.mem_vadd_finset.1 hz with ⟨h, hh, rfl⟩
            exact Finset.mem_add.2 ⟨x, hx, h, hh, rfl⟩
          -- Case 5a: `a +ᵥ Hfin = b +ᵥ Hfin` (same coset of `H`).
          by_cases hsame : a +ᵥ Hfin = b +ᵥ Hfin
          · have hB₂_eq : B₂ = B₁' := by simp [B₂, B₁', hsame]
            have h1 : (U + H₁fin) \ (a +ᵥ Hfin) ⊆ (U + Hfin) \ (a +ᵥ Hfin) :=
              Finset.sdiff_subset_sdiff (Finset.add_subset_add_left hH₁_sub_H) Subset.rfl
            have h2 : (U + Hfin) ∩ (a +ᵥ Hfin) = a +ᵥ Hfin :=
              Finset.inter_eq_right.2 (hcoset_sub_UH a (Finset.mem_union_left _ haA))
            have h3 : ((U + H₁fin) ∩ (a +ᵥ Hfin)).card ≤ (A₁ + H₁fin).card + (B₁' + H₁fin).card := by
              have hsub := hinter_UH₁ a
              rw [show B₁ ∩ (a +ᵥ Hfin) = B₁' from hB₂_eq] at hsub
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hs1 := Finset.card_sdiff_add_card_inter (U + H₁fin) (a +ᵥ Hfin)
            have hs2 := Finset.card_sdiff_add_card_inter (U + Hfin) (a +ᵥ Hfin)
            have hle1 := Finset.card_le_card h1
            rw [h2, Finset.card_vadd_finset] at hs2
            omega
          -- Case 5b: `a +ᵥ Hfin ≠ b +ᵥ Hfin` (disjoint cosets of `H`).
          · have hab_disj : Disjoint (a +ᵥ Hfin) (b +ᵥ Hfin) := by
              rw [Finset.disjoint_left]
              intro z hza hzb
              apply hsame
              rcases Finset.mem_vadd_finset.1 hza with ⟨h₁, hh₁, rfl⟩
              rcases Finset.mem_vadd_finset.1 hzb with ⟨h₂, hh₂, heq⟩
              have hba : b - a ∈ H := by
                have hdiff : b - a = h₁ - h₂ := by
                  simp only [vadd_eq_add] at heq
                  calc b - a = (b + h₂) - (a + h₂) := by abel
                    _ = (a + h₁) - (a + h₂) := by rw [heq]
                    _ = h₁ - h₂ := by abel
                rw [hdiff]
                exact H.sub_mem ((hmem_Hfin _).1 hh₁) ((hmem_Hfin _).1 hh₂)
              ext w
              simp only [Finset.mem_vadd_finset, vadd_eq_add]
              constructor
              · rintro ⟨h, hh, rfl⟩
                exact ⟨h - (b - a), (hmem_Hfin _).2 (H.sub_mem ((hmem_Hfin h).1 hh) hba), by abel⟩
              · rintro ⟨h, hh, rfl⟩
                exact ⟨h + (b - a), (hmem_Hfin _).2 (H.add_mem ((hmem_Hfin h).1 hh) hba), by abel⟩
            let W : Finset G := (a +ᵥ Hfin) ∪ (b +ᵥ Hfin)
            have hW_card : W.card = 2 * Hfin.card := by
              rw [Finset.card_union_of_disjoint hab_disj, Finset.card_vadd_finset,
                Finset.card_vadd_finset, two_mul]
            have hW_sub_UH : W ⊆ U + Hfin := Finset.union_subset
              (hcoset_sub_UH a (Finset.mem_union_left _ haA))
              (hcoset_sub_UH b (Finset.mem_union_right _ hbB))
            have hUH_W : (U + Hfin) ∩ W = W := Finset.inter_eq_right.2 hW_sub_UH
            have hUH₁_sdiff : (U + H₁fin) \ W ⊆ (U + Hfin) \ W :=
              Finset.sdiff_subset_sdiff (Finset.add_subset_add_left hH₁_sub_H) Subset.rfl
            -- Subcase 5b(i): Either `B₂ = ∅` or `A₂ = ∅`.
            by_cases hB₂_empty : B₂ = ∅
            · have hWa : ((U + H₁fin) ∩ (a +ᵥ Hfin)).card ≤ (A₁ + H₁fin).card := by
                have hsub := hinter_UH₁ a
                have hB20 : B₁ ∩ (a +ᵥ Hfin) = ∅ := hB₂_empty
                rw [hB20] at hsub
                simpa using Finset.card_le_card hsub
              have hWb : ((U + H₁fin) ∩ (b +ᵥ Hfin)).card ≤ Hfin.card := by
                exact (Finset.card_le_card Finset.inter_subset_right).trans
                  (le_of_eq (Finset.card_vadd_finset b Hfin))
              have hsplit_W : (U + H₁fin) ∩ W =
                  ((U + H₁fin) ∩ (a +ᵥ Hfin)) ∪ ((U + H₁fin) ∩ (b +ᵥ Hfin)) :=
                Finset.inter_union_distrib_left _ _ _
              have hW_le : ((U + H₁fin) ∩ W).card ≤ (A₁ + H₁fin).card + Hfin.card := by
                rw [hsplit_W]
                exact (Finset.card_union_le _ _).trans (Nat.add_le_add hWa hWb)
              have hs1 := Finset.card_sdiff_add_card_inter (U + H₁fin) W
              have hs2 := Finset.card_sdiff_add_card_inter (U + Hfin) W
              have hle1 := Finset.card_le_card hUH₁_sdiff
              rw [hUH_W, hW_card] at hs2
              omega
            · by_cases hA₂_empty : A₂ = ∅
              · have hWb : ((U + H₁fin) ∩ (b +ᵥ Hfin)).card ≤ (B₁' + H₁fin).card := by
                  have hsub := hinter_UH₁ b
                  have hA20 : A ∩ (b +ᵥ Hfin) = ∅ := hA₂_empty
                  rw [hA20] at hsub
                  simpa using Finset.card_le_card hsub
                have hWa : ((U + H₁fin) ∩ (a +ᵥ Hfin)).card ≤ Hfin.card := by
                  exact (Finset.card_le_card Finset.inter_subset_right).trans
                    (le_of_eq (Finset.card_vadd_finset a Hfin))
                have hsplit_W : (U + H₁fin) ∩ W =
                    ((U + H₁fin) ∩ (a +ᵥ Hfin)) ∪ ((U + H₁fin) ∩ (b +ᵥ Hfin)) :=
                  Finset.inter_union_distrib_left _ _ _
                have hW_le : ((U + H₁fin) ∩ W).card ≤ Hfin.card + (B₁' + H₁fin).card := by
                  rw [hsplit_W]
                  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hWa hWb)
                have hs1 := Finset.card_sdiff_add_card_inter (U + H₁fin) W
                have hs2 := Finset.card_sdiff_add_card_inter (U + Hfin) W
                have hle1 := Finset.card_le_card hUH₁_sdiff
                rw [hUH_W, hW_card] at hs2
                omega
              -- Subcase 5b(ii): BOTH `A₂` and `B₂` are nonempty!
              · have hA₂_ne : A₂.Nonempty := Finset.nonempty_iff_ne_empty.2 hA₂_empty
                have hB₂_ne : B₂.Nonempty := Finset.nonempty_iff_ne_empty.2 hB₂_empty
                obtain ⟨H₂, hH₂fin, hH₂le, hH₂_lt, hH₂_dvd_H, hH₂_dvd_A₂, hH₂_dvd_B₂,
                  hIH₂, hdag₂, hddag₂⟩ :=
                  hslice A₂ B₂ b a hA₂_ne hB₂_ne Finset.inter_subset_left Finset.inter_subset_left
                    Finset.inter_subset_right Finset.inter_subset_right (add_comm b a)
                set H₂fin := hH₂fin.toFinset
                have hH₂_sub_H : H₂fin ⊆ Hfin := fun x hx =>
                  (hmem_Hfin x).2 (hH₂le ((Set.Finite.mem_toFinset hH₂fin).1 hx))
                -- Upper bound `(U + H_i) ≤ (U + H)` gives `|A_i + H_i| + |B_i + H_i| + |H_i| ≤ |H|`.
                have hle_UH₁ : (U + H₁fin).card ≤ (U + Hfin).card :=
                  Finset.card_le_card (Finset.add_subset_add_left hH₁_sub_H)
                have hle_UH₂ : (U + H₂fin).card ≤ (U + Hfin).card :=
                  Finset.card_le_card (Finset.add_subset_add_left hH₂_sub_H)
                have hI₁ : (A₁ + H₁fin).card + (B₁' + H₁fin).card + H₁fin.card ≤ Hfin.card :=
                  add_le_of_dvd_of_lt (dvd_add hH₁_dvd_A₁ hH₁_dvd_B₁) hH₁_dvd_H (by omega)
                have hI₂ : (A₂ + H₂fin).card + (B₂ + H₂fin).card + H₂fin.card ≤ Hfin.card :=
                  add_le_of_dvd_of_lt (dvd_add hH₂_dvd_A₂ hH₂_dvd_B₂) hH₂_dvd_H (by omega)
                -- Lower bound on `|U + H| - |U|` across the two disjoint cosets `a + H, b + H`.
                have hU_gap : U.card + 2 * Hfin.card ≤
                    (U + Hfin).card + A₁.card + B₂.card + A₂.card + B₁'.card := by
                  have hU_sdiff : U \ W ⊆ (U + Hfin) \ W :=
                    Finset.sdiff_subset_sdiff (subset_add_of_zero_mem h0H) Subset.rfl
                  have hU_W : (U ∩ W).card ≤ (A₁.card + B₂.card) + (A₂.card + B₁'.card) := by
                    have hsplit : U ∩ W = (U ∩ (a +ᵥ Hfin)) ∪ (U ∩ (b +ᵥ Hfin)) :=
                      Finset.inter_union_distrib_left _ _ _
                    have ha_eq : U ∩ (a +ᵥ Hfin) = A₁ ∪ B₂ := Finset.union_inter_distrib_right _ _ _
                    have hb_eq : U ∩ (b +ᵥ Hfin) = A₂ ∪ B₁' := Finset.union_inter_distrib_right _ _ _
                    rw [hsplit, ha_eq, hb_eq]
                    exact (Finset.card_union_le _ _).trans
                      (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _))
                  have hs1 := Finset.card_sdiff_add_card_inter U W
                  have hs2 := Finset.card_sdiff_add_card_inter (U + Hfin) W
                  have hle1 := Finset.card_le_card hU_sdiff
                  rw [hUH_W, hW_card] at hs2
                  omega
                have h0H₁ : (0 : G) ∈ H₁fin := (Set.Finite.mem_toFinset hH₁fin).2 H₁.zero_mem
                have h0H₂ : (0 : G) ∈ H₂fin := (Set.Finite.mem_toFinset hH₂fin).2 H₂.zero_mem
                have hA₁_le : A₁.card ≤ (A₁ + H₁fin).card :=
                  Finset.card_le_card (subset_add_of_zero_mem h0H₁)
                have hB₁_le : B₁'.card ≤ (B₁' + H₁fin).card :=
                  Finset.card_le_card (subset_add_of_zero_mem h0H₁)
                have hA₂_le : A₂.card ≤ (A₂ + H₂fin).card :=
                  Finset.card_le_card (subset_add_of_zero_mem h0H₂)
                have hB₂_le : B₂.card ≤ (B₂ + H₂fin).card :=
                  Finset.card_le_card (subset_add_of_zero_mem h0H₂)
                -- Final symmetric knockout: `|H₁| + 2 ≤ |H₂|` AND `|H₂| + 2 ≤ |H₁|`!
                omega

/-- **Kneser's Addition Theorem (1953) — Strong Form:**
For any finite nonempty subsets `A, B` of an arbitrary Abelian group `G`, letting
`H = stabFinset (A + B)`,
`|A + H| + |B + H| - |H| ≤ |A + B|` (stated cleanly without `ℕ`-subtraction as
`|A + H| + |B + H| ≤ |A + B| + |H|`). -/
theorem kneser_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A + stabFinset (A + B)).card + (B + stabFinset (A + B)).card ≤
      (A + B).card + (stabFinset (A + B)).card :=
  kneser_add_aux ((A + B).card + A.card) A B hA hB le_rfl

/-- **Kneser's Addition Theorem (1953) — Weak / Subtraction Form:**
`|A| + |B| - |stabFinset (A + B)| ≤ |A + B|`. -/
theorem kneser_add_weak {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - (stabFinset (A + B)).card ≤ (A + B).card := by
  have h0 : (0 : G) ∈ stabFinset (A + B) := zero_mem_stabFinset (hA.add hB)
  have h1 : A.card ≤ (A + stabFinset (A + B)).card :=
    Finset.card_le_card (subset_add_of_zero_mem h0)
  have h2 : B.card ≤ (B + stabFinset (A + B)).card :=
    Finset.card_le_card (subset_add_of_zero_mem h0)
  have hk := kneser_add hA hB
  omega

/-- **$h$-Fold Iterated Kneser Addition Theorem:**
For `h ≥ 1` and nonempty finite subsets `A 0, ..., A (h - 1)` of an arbitrary Abelian group `G`,
letting `S = ∑ i : Fin h, A i` and `H = stabFinset S`,
`∑ i : Fin h, |A i + H| ≤ |S| + (h - 1) * |H|`. -/
theorem kneser_iterated_add {G : Type*} [AddCommGroup G] [DecidableEq G] :
    ∀ (h : ℕ), 1 ≤ h → ∀ (A : Fin h → Finset G), (∀ i, (A i).Nonempty) →
      let S : Finset G := ∑ i : Fin h, A i
      let H : Finset G := stabFinset S
      ∑ i : Fin h, (A i + H).card ≤ S.card + (h - 1) * H.card := by
  intro h
  induction h with
  | zero => intro h0; omega
  | succ h ih =>
    intro _ A hAne
    cases h with
    | zero =>
      intro S H
      have hS_eq : S = A 0 := by simp [S]
      have hA0H : A 0 + H = A 0 := by
        simpa [H, hS_eq] using add_stabFinset_self (hAne 0)
      simp [hS_eq, hA0H]
    | succ h' =>
      intro S H
      let Aprev : Fin (h' + 1) → Finset G := fun i => A i.castSucc
      let Sprev : Finset G := ∑ i : Fin (h' + 1), Aprev i
      let B : Finset G := A (Fin.last (h' + 1))
      have hS_eq : S = Sprev + B := by
        simpa [S, Sprev, Aprev, B] using Fin.sum_univ_castSucc A
      have hSprev_ne : Sprev.Nonempty := by
        have hne_sum : ∀ (m : ℕ) (F : Fin (m + 1) → Finset G),
            (∀ i, (F i).Nonempty) → (∑ i : Fin (m + 1), F i).Nonempty := by
          intro m
          induction m with
          | zero => intro F hF; simpa using hF 0
          | succ m ihm =>
            intro F hF
            rw [Fin.sum_univ_castSucc]
            exact (ihm (fun i => F i.castSucc) (fun i => hF _)).add (hF _)
        exact hne_sum h' Aprev (fun i => hAne _)
      have hB_ne : B.Nonempty := hAne _
      have hS_ne : S.Nonempty := hS_eq ▸ hSprev_ne.add hB_ne
      have h0H : (0 : G) ∈ H := zero_mem_stabFinset hS_ne
      have hHH : H + H = H := by
        have hsf : H = (stab_finite hS_ne).toFinset := by simp [H, stabFinset, hS_ne]
        rw [hsf]
        exact subgroup_toFinset_add_self (stab S) (stab_finite hS_ne)
      -- Apply IH to `i ↦ Aprev i + H`, whose sum is `Sprev + H` with exact stabilizer `H`!
      let AprevH : Fin (h' + 1) → Finset G := fun i => Aprev i + H
      have hAprevH_ne : ∀ i, (AprevH i).Nonempty := fun i =>
        (hAne i.castSucc).add (stabFinset_nonempty hS_ne)
      have hsum_AprevH : ∑ i : Fin (h' + 1), AprevH i = Sprev + H := by
        have hsum_shift : ∀ (m : ℕ) (F : Fin (m + 1) → Finset G),
            ∑ i : Fin (m + 1), (F i + H) = (∑ i : Fin (m + 1), F i) + H := by
          intro m
          induction m with
          | zero => intro F; simp
          | succ m ihm =>
            intro F
            rw [Fin.sum_univ_castSucc (f := fun i => F i + H),
              Fin.sum_univ_castSucc (f := F), ihm (fun i => F i.castSucc)]
            calc
              (∑ i : Fin (m + 1), F i.castSucc) + H + (F (Fin.last (m + 1)) + H)
                  = (∑ i : Fin (m + 1), F i.castSucc) + F (Fin.last (m + 1)) + (H + H) := by ac_rfl
              _ = (∑ i : Fin (m + 1), F i.castSucc) + F (Fin.last (m + 1)) + H := by rw [hHH]
        exact hsum_shift h' Aprev
      have hstab_prevH : stab (Sprev + H) = stab S := by
        apply le_antisymm
        · intro g hg
          have h1 := stab_le_stab_add_right (Sprev + H) B hg
          have h2 : Sprev + H + B = S := by
            rw [add_right_comm, ← hS_eq]
            exact add_stabFinset_self hS_ne
          rwa [h2] at h1
        · intro g hg
          refine mem_stab_iff_forall_mem.2 fun z hz => ?_
          rcases Finset.mem_add.1 hz with ⟨x, hx, h, hh, rfl⟩
          refine Finset.mem_add.2 ⟨x, hx, g + h,
            (mem_stabFinset hS_ne).2 ((stab S).add_mem hg ((mem_stabFinset hS_ne).1 hh)), ?_⟩
          abel
      have hstabFin_prevH : stabFinset (Sprev + H) = H := by
        have hne1 : (Sprev + H).Nonempty := hSprev_ne.add (stabFinset_nonempty hS_ne)
        ext g
        rw [mem_stabFinset hne1, hstab_prevH, ← mem_stabFinset hS_ne]
      have hIH_prev := ih (by omega) AprevH hAprevH_ne
      simp only [hsum_AprevH, hstabFin_prevH] at hIH_prev
      have hAprevH_simp : ∀ i : Fin (h' + 1), AprevH i + H = A i.castSucc + H := fun i => by
        simp [AprevH, Aprev, add_assoc, hHH]
      rw [Finset.sum_congr rfl fun i _ => congrArg Finset.card (hAprevH_simp i)] at hIH_prev
      have hsub1 : h' + 1 - 1 = h' := rfl
      rw [hsub1] at hIH_prev
      have h2fold : (Sprev + H).card + (B + H).card ≤ S.card + H.card := by
        have := kneser_add hSprev_ne hB_ne
        rwa [← hS_eq] at this
      rw [Fin.sum_univ_castSucc]
      change (∑ i : Fin (h' + 1), (A i.castSucc + H).card) + (B + H).card ≤
        S.card + (h' + 1) * H.card
      have hmul : (h' + 1) * H.card = h' * H.card + H.card := by ring
      omega

/-- **Cauchy–Davenport Theorem over `ZMod p` (Instant Corollary of Kneser's Theorem):**
For any prime `p` and nonempty `A, B ⊆ ZMod p`, `min p (|A| + |B| - 1) ≤ |A + B|`. -/
theorem cauchy_davenport_of_kneser {p : ℕ} [Fact p.Prime]
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card := by
  have hp : p.Prime := Fact.out
  have hAB_ne : (A + B).Nonempty := hA.add hB
  let H : AddSubgroup (ZMod p) := stab (A + B)
  have hdvd_p : (stabFinset (A + B)).card ∣ p := by
    have hle_univ : H ≤ stab (Finset.univ : Finset (ZMod p)) := fun _ _ => by simp [stab]
    have h1 := card_subgroup_dvd_card_of_le_stab (stab_finite hAB_ne) hle_univ
    simpa [stabFinset, hAB_ne, Finset.card_univ, ZMod.card p] using h1
  rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | hp_eq
  · have hk := kneser_add_weak hA hB
    rw [h1] at hk
    exact (min_le_right _ _).trans hk
  · have hdvd_AB := card_stabFinset_dvd_card hAB_ne
    rw [hp_eq] at hdvd_AB
    have hp_le : p ≤ (A + B).card := Nat.le_of_dvd (Finset.card_pos.2 hAB_ne) hdvd_AB
    exact (min_le_left _ _).trans hp_le

/-- **Abelian Cayley Girth–Out-Degree Bound via Iterated Kneser (Cross-Engine Showcase):**
For any finite Abelian group `G` (`[AddCommGroup G] [Fintype G] [DecidableEq G]`) and any
`S ⊆ G`, if `0 ∉ m • S` for all `1 ≤ m ≤ q` (`q ≥ 2`), then `q * |S| + 1 ≤ |G|`. -/
theorem abelian_cayley_girth_outDeg_bound_via_kneser {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) {q : ℕ} (hq : 2 ≤ q)
    (hQ : ∀ m : ℕ, 1 ≤ m → m ≤ q → (0 : G) ∉ m • S) :
    q * S.card + 1 ≤ Fintype.card G := by
  let S₀ : Finset G := insert 0 S
  have hS₀_ne : S₀.Nonempty := ⟨0, Finset.mem_insert_self 0 S⟩
  let B : Finset G := ∑ _i : Fin (q - 1), S₀
  have hB_eq : B = (q - 1) • S₀ := by
    simp [B, Finset.sum_const]
  -- Every element of `B = (q - 1) • S₀` is a sum of `≤ q - 1` elements of `S`, so `B ∩ (-S) = ∅`!
  have hmem_nsmul_S₀ : ∀ (k : ℕ) (x : G), x ∈ k • S₀ → ∃ m ≤ k, x ∈ m • S := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [zero_nsmul, Finset.mem_zero] at hx
      exact ⟨0, le_rfl, by rw [zero_nsmul, Finset.mem_zero]; exact hx⟩
    | succ k ihk =>
      intro x hx
      rw [succ_nsmul] at hx
      rcases Finset.mem_add.1 hx with ⟨y, hy, s, hs, rfl⟩
      obtain ⟨m, hm, hym⟩ := ihk y hy
      rcases Finset.mem_insert.1 hs with rfl | hsS
      · exact ⟨m, by omega, by simpa using hym⟩
      · refine ⟨m + 1, by omega, ?_⟩
        rw [succ_nsmul]
        exact Finset.mem_add.2 ⟨y, hym, s, hsS, rfl⟩
  have hB_disj_negS : Disjoint B (-S) := by
    rw [Finset.disjoint_left]
    intro x hxB hxneg
    rw [hB_eq] at hxB
    obtain ⟨m, hm, hxm⟩ := hmem_nsmul_S₀ (q - 1) x hxB
    have hneg : -x ∈ S := by simpa using hxneg
    have h0mem : (0 : G) ∈ (m + 1) • S := by
      rw [succ_nsmul]
      exact Finset.mem_add.2 ⟨x, hxm, -x, hneg, add_neg_cancel x⟩
    exact hQ (m + 1) (by omega) (by omega) h0mem
  have h0B : (0 : G) ∈ B := by
    rw [hB_eq]
    have : ∀ k : ℕ, (0 : G) ∈ k • S₀ := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul]
        exact Finset.mem_add.2 ⟨0, ih, 0, Finset.mem_insert_self 0 S, add_zero 0⟩
    exact this (q - 1)
  let H : Finset G := stabFinset B
  have hB_ne : B.Nonempty := ⟨0, h0B⟩
  have hH_pos : 1 ≤ H.card := stabFinset_card_pos hB_ne
  -- Since `B + H = B` and `B ∩ (-S) = ∅`, we have `Disjoint B (-S + H)` and `Disjoint H (S + H)`!
  have hB_disj_negSH : Disjoint B (-S + H) := by
    rw [Finset.disjoint_left]
    intro x hxB hxSH
    rcases Finset.mem_add.1 hxSH with ⟨y, hy, h, hh, rfl⟩
    have hyB : y ∈ B := by
      have hneg_h : -h ∈ stab B := (stab B).neg_mem ((mem_stabFinset hB_ne).1 hh)
      have := (mem_stab_iff_forall_mem.1 hneg_h) hxB
      simpa [add_comm] using this
    exact Finset.disjoint_left.1 hB_disj_negS hyB hy
  have hS_disj_H : Disjoint H (S + H) := by
    rw [Finset.disjoint_left]
    intro x hxH hxSH
    rcases Finset.mem_add.1 hxSH with ⟨s, hs, h, hh, rfl⟩
    have hs_in_H : s ∈ stab B := by
      have h1 := (mem_stabFinset hB_ne).1 hxH
      have h2 := (mem_stabFinset hB_ne).1 hh
      have := (stab B).sub_mem h1 h2
      simpa using this
    have hnegs_in_B : -s ∈ B := by
      have := (mem_stab_iff_forall_mem.1 ((stab B).neg_mem hs_in_H)) h0B
      simpa using this
    exact Finset.disjoint_left.1 hB_disj_negS hnegs_in_B (by simpa using hs)
  have hS₀H_eq : S₀ + H = H ∪ (S + H) := by
    ext x
    simp only [S₀, Finset.insert_eq, Finset.union_add, Finset.singleton_add,
      zero_vadd, Finset.mem_union]
  have hS₀H_card : (S₀ + H).card = H.card + (S + H).card := by
    rw [hS₀H_eq, Finset.card_union_of_disjoint hS_disj_H]
  have hnegSH_card : (-S + H).card = (S + H).card := by
    have hnegH : -H = H := by
      ext x
      simp only [Finset.mem_neg, H, mem_stabFinset hB_ne]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (stab B).neg_mem hy
      · intro hx; exact ⟨-x, (stab B).neg_mem hx, neg_neg x⟩
    rw [← Finset.card_neg (S + H), neg_add, hnegH]
  have hSH_ge_S : S.card ≤ (S + H).card :=
    Finset.card_le_card (subset_add_of_zero_mem (zero_mem_stabFinset hB_ne))
  -- Apply `(q - 1)`-fold Kneser to `B = ∑ _ : Fin (q - 1), S₀`!
  have hknes : (q - 1) * (S₀ + H).card ≤ B.card + (q - 1 - 1) * H.card := by
    have h1 := kneser_iterated_add (q - 1) (by omega) (fun _ => S₀) (fun _ => hS₀_ne)
    dsimp only at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact h1
  rw [hS₀H_card, mul_add] at hknes
  have hle_univ : (B ∪ (-S + H)).card ≤ Fintype.card G := by
    simpa [Finset.card_univ] using Finset.card_le_univ (B ∪ (-S + H))
  rw [Finset.card_union_of_disjoint hB_disj_negSH, hnegSH_card] at hle_univ
  have hmul_q : q * (S + H).card = (q - 1) * (S + H).card + (S + H).card := by
    have : q = (q - 1) + 1 := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  have hmul_H : (q - 1) * H.card = (q - 1 - 1) * H.card + H.card := by
    have : q - 1 = (q - 1 - 1) + 1 := by omega
    conv_lhs => rw [this, add_mul, one_mul]
  have hqS : q * S.card ≤ q * (S + H).card := Nat.mul_le_mul_left q hSH_ge_S
  omega

end KneserTheorem

/-! ## Section 4: Group-Free Directed Absorbing-Tube Exact Cancellation & Cloning Lift -/

section AbsorbingTube

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 2-step excess set `E(x, fx) = H_2(x) \ (O_x ∪ O_{fx})` relative to a sink `fx ∈ O_x`. -/
noncomputable def excessSet (D : Digraph V) (x fx : V) : Finset V :=
  posReachImage D 2 {x} \ (D.outN {x} ∪ D.outN {fx})

omit [DecidableEq V] in
lemma outN_subset_posReachImage_two (D : Digraph V) (x : V) :
    D.outN {x} ⊆ posReachImage D 2 {x} := by
  intro y hy
  rcases (D.mem_outN).1 hy with ⟨a, ha, hay⟩
  rw [Finset.mem_singleton.1 ha] at hay
  exact mem_posReachImage.2 ⟨x, Finset.mem_singleton_self x, 1, le_rfl, by decide, ⟨y, hay, rfl⟩⟩

omit [DecidableEq V] in
lemma outN_next_subset_posReachImage_two {D : Digraph V} {x u : V} (hu : u ∈ D.outN {x}) :
    D.outN {u} ⊆ posReachImage D 2 {x} := by
  intro z hz
  rcases (D.mem_outN).1 hu with ⟨a, ha, hau⟩
  rw [Finset.mem_singleton.1 ha] at hau
  rcases (D.mem_outN).1 hz with ⟨b, hb, hbz⟩
  rw [Finset.mem_singleton.1 hb] at hbz
  exact mem_posReachImage.2 ⟨x, Finset.mem_singleton_self x, 2, by decide, le_rfl,
    ⟨u, hau, ⟨z, hbz, rfl⟩⟩⟩

lemma outN_subset_excess_partition {D : Digraph V} {x fx u : V} (hu : u ∈ D.outN {x}) :
    D.outN {u} ⊆ D.outN {x} ∪ D.outN {fx} ∪ excessSet D x fx := by
  intro z hz
  have hz2 : z ∈ posReachImage D 2 {x} := outN_next_subset_posReachImage_two hu hz
  by_cases h1 : z ∈ D.outN {x} ∪ D.outN {fx}
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, h1⟩)

lemma card_posReachImage_two_eq {D : Digraph V} {x fx : V}
    (hfx : fx ∈ D.outN {x}) (hsink : ∀ z ∈ D.outN {x}, ¬ D.adj fx z) :
    (posReachImage D 2 {x}).card =
      (D.outN {x}).card + (D.outN {fx}).card + (excessSet D x fx).card := by
  have hsub : D.outN {x} ∪ D.outN {fx} ⊆ posReachImage D 2 {x} :=
    Finset.union_subset (outN_subset_posReachImage_two D x) (outN_next_subset_posReachImage_two hfx)
  have hdisj : Disjoint (D.outN {x}) (D.outN {fx}) := by
    rw [Finset.disjoint_left]
    intro z hzx hzfx
    rcases (D.mem_outN).1 hzfx with ⟨a, ha, haz⟩
    rw [Finset.mem_singleton.1 ha] at haz
    exact hsink z hzx haz
  have hunion : (D.outN {x} ∪ D.outN {fx}) ∪ excessSet D x fx = posReachImage D 2 {x} :=
    Finset.union_sdiff_of_subset hsub
  have hdisj2 : Disjoint (D.outN {x} ∪ D.outN {fx}) (excessSet D x fx) := Finset.disjoint_sdiff
  rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj]

/-- **Absorbing-Tube Exact Cancellation Theorem:**
Along a minimal collision gap `r = b - a` of an acyclic-first-layer sink-chain orbit
`x_0 → x_1 → ... → x_L → x_{L+1}` (`1 ≤ L ≤ q - 1`) in a `d`-out-regular `QFree(q)` digraph,
the sink-chain tube `U = ⋃_{s=a}^b O(x_s)` satisfies:
1. `2 ≤ r ∧ r ≤ L`;
2. `x_a ∉ U`;
3. `|U| = (r + 1) d - |O(x_a) ∩ O(x_b)| ≤ (r + 1) d - 1`;
4. Every interior vertex `u ∈ O(x_s)` (`a ≤ s < b`) keeps internal out-degree
   `|O(u) ∩ U| ≥ d - |E(x_s, x_{s+1})|`;
5. Every final-shell vertex `u ∈ O(x_b)` keeps internal out-degree
   `|O(u) ∩ U| ≥ d - |E(x_a, x_{a+1})| - |E(x_b, x_{b+1})|` (exact set-partition cancellation). -/
theorem absorbing_tube_degree_loss {q d L a b : ℕ} (D : Digraph V)
    (hQ : QFree D q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, (D.outN {v}).card = d)
    (x : ℕ → V)
    (hAc : ∀ s ≤ L, IsAcyclicOn D (D.outN {x s}))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ D.outN {x s})
    (hsink : ∀ s ≤ L, ∀ z ∈ D.outN {x s}, ¬ D.adj (x (s + 1)) z)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (D.outN {x a} ∩ D.outN {x b}).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (D.outN {x a'} ∩ D.outN {x b'}).Nonempty → b - a ≤ b' - a') :
    let r := b - a
    let U := (Finset.Icc a b).biUnion fun s => D.outN {x s}
    2 ≤ r ∧ r ≤ L ∧ x a ∉ U ∧
    U.card = (r + 1) * d - (D.outN {x a} ∩ D.outN {x b}).card ∧
    U.card ≤ (r + 1) * d - 1 ∧
    (∀ s, a ≤ s → s < b → ∀ u ∈ D.outN {x s},
      d ≤ (D.outN {u} ∩ U).card + (excessSet D (x s) (x (s + 1))).card) ∧
    (∀ u ∈ D.outN {x b},
      d ≤ (D.outN {u} ∩ U).card + (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card) := by
  intro r U
  have hmem_out : ∀ {u w : V}, w ∈ D.outN {u} ↔ D.adj u w := fun {u w} => by
    simp [Digraph.mem_outN]
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have heq : b = a + 1 := by omega
    subst heq
    obtain ⟨w, hw⟩ := hcoll
    rw [Finset.mem_inter] at hw
    exact hsink a (by omega) w hw.1 (hmem_out.mp hw.2)
  have hrL : r ≤ L := by omega
  have hwalk_orbit : ∀ m : ℕ, ∀ s : ℕ, s + m ≤ L + 1 → ReachIn D m (x s) (x (s + m)) := by
    intro m
    induction m with
    | zero => intro s _; rfl
    | succ m ih =>
      intro s hs
      have h1 : D.adj (x s) (x (s + 1)) := hmem_out.mp (hstep s (by omega))
      have h2 : ReachIn D m (x (s + 1)) (x (s + (m + 1))) := by
        rw [show s + (m + 1) = (s + 1) + m by omega]
        exact ih (s + 1) (by omega)
      exact ⟨x (s + 1), h1, h2⟩
  have hxa_not : x a ∉ U := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨s, hsIcc, hxs⟩
    rw [Finset.mem_Icc] at hsIcc
    have hw1 : ReachIn D (s - a) (x a) (x s) := by
      have := hwalk_orbit (s - a) a (by omega)
      rwa [Nat.add_sub_cancel' hsIcc.1] at this
    have hw2 : ReachIn D 1 (x s) (x a) := ⟨x a, hmem_out.mp hxs, rfl⟩
    have hw := reachIn_trans hw1 hw2
    exact hQ (s - a + 1) (by omega) (by omega) ⟨x a, hw⟩
  have hdisj_lt : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b → ¬ (s₁ = a ∧ s₂ = b) →
      Disjoint (D.outN {x s₁}) (D.outN {x s₂}) := by
    intro s₁ s₂ hs1 h12 hs2 hnot
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hge := hmin s₁ s₂ h12 (by omega) (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  let Uprev : Finset V := (Finset.Ico a b).biUnion fun s => D.outN {x s}
  have hU_eq : U = Uprev ∪ D.outN {x b} := by
    ext v
    simp only [U, Uprev, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨s, ⟨hsa, hsb⟩, hv⟩
      by_cases h : s = b
      · subst h; exact Or.inr hv
      · exact Or.inl ⟨s, ⟨hsa, by omega⟩, hv⟩
    · rintro (⟨s, ⟨hsa, hsb⟩, hv⟩ | hv)
      · exact ⟨s, ⟨hsa, by omega⟩, hv⟩
      · exact ⟨b, ⟨by omega, le_rfl⟩, hv⟩
  have hUprev_card : Uprev.card = r * d := by
    have hpw : Set.PairwiseDisjoint (Finset.Ico a b : Set ℕ) (fun s => D.outN {x s}) := by
      intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt s₁ s₂ hs₁.1 hlt (by omega) (by omega)
      · exact (hdisj_lt s₂ s₁ hs₂.1 hgt (by omega) (by omega)).symm
    rw [Finset.card_biUnion hpw]
    have hconst : ∀ s ∈ Finset.Ico a b, (D.outN {x s}).card = d := fun s _ => hreg (x s)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hinter_eq : Uprev ∩ D.outN {x b} = D.outN {x a} ∩ D.outN {x b} := by
    ext v
    simp only [Uprev, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨s, ⟨hsa, hsb⟩, hvs⟩, hvb⟩
      by_cases h : s = a
      · subst h; exact ⟨hvs, hvb⟩
      · exfalso
        have hdisj := hdisj_lt s b hsa hsb le_rfl (fun hc => h hc.1)
        exact Finset.disjoint_left.mp hdisj hvs hvb
    · rintro ⟨hva, hvb⟩
      exact ⟨⟨a, ⟨le_rfl, hab⟩, hva⟩, hvb⟩
  have hU_card : U.card = (r + 1) * d - (D.outN {x a} ∩ D.outN {x b}).card := by
    have h1 := Finset.card_union_add_card_inter Uprev (D.outN {x b})
    rw [← hU_eq, hinter_eq, hUprev_card, hreg (x b)] at h1
    have hadd : r * d + d = (r + 1) * d := by ring
    omega
  have hW_pos : 1 ≤ (D.outN {x a} ∩ D.outN {x b}).card := Finset.card_pos.mpr hcoll
  have hU_card_le : U.card ≤ (r + 1) * d - 1 := by omega
  have hint_deg : ∀ s, a ≤ s → s < b → ∀ u ∈ D.outN {x s},
      d ≤ (D.outN {u} ∩ U).card + (excessSet D (x s) (x (s + 1))).card := by
    intro s hsa hsb u hu
    have hsub : D.outN {u} \ U ⊆ excessSet D (x s) (x (s + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_excess_partition (fx := x (s + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzs | hzs1) | hze
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hsa, by omega⟩, hzs⟩)
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzs1⟩)
      · exact hze
    have hpart_card := Finset.card_sdiff_add_card_inter (D.outN {u}) U
    have hle := Finset.card_le_card hsub
    have hdeg_u : (D.outN {u}).card = d := hreg u
    omega
  have hfinal_deg : ∀ u ∈ D.outN {x b},
      d ≤ (D.outN {u} ∩ U).card + (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card := by
    let W := D.outN {x a} ∩ D.outN {x b}
    let Z := (D.outN {x (b + 1)} ∪ excessSet D (x b) (x (b + 1))) \ U
    have hW_ac : IsAcyclicOn D W := isAcyclicOn_subset Finset.inter_subset_left (hAc a (by omega))
    obtain ⟨y, hyW, hysink⟩ := exists_sink_of_acyclicOn hcoll hW_ac
    have hya : y ∈ D.outN {x a} := (Finset.mem_inter.mp hyW).1
    have hyb : y ∈ D.outN {x b} := (Finset.mem_inter.mp hyW).2
    let Aset := D.outN {y} ∩ D.outN {x (b + 1)} ∩ U
    let Cin := D.outN {y} ∩ excessSet D (x b) (x (b + 1)) ∩ U
    have hAC_disj : Disjoint Aset Cin := by
      rw [Finset.disjoint_left]
      intro z hzA hzC
      have h1 : z ∈ D.outN {x (b + 1)} := (Finset.mem_inter.mp (Finset.mem_inter.mp hzA).1).2
      have h2 : z ∈ excessSet D (x b) (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzC).1).2
      rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at h2
      exact h2.2 (Or.inr h1)
    have hy_sub : D.outN {y} \ (Aset ∪ Cin) ⊆ excessSet D (x a) (x (a + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hz
      have hpa := outN_subset_excess_partition (fx := x (a + 1)) hya hz.1
      have hpb := outN_subset_excess_partition (fx := x (b + 1)) hyb hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpa hpb
      by_cases hzb : z ∈ D.outN {x b}
      · rcases hpa with (hza | hza1) | hzea
        · exfalso; exact hysink z (Finset.mem_inter.mpr ⟨hza, hzb⟩) (hmem_out.mp hz.1)
        · exfalso
          have hdisj := hdisj_lt (a + 1) b (by omega) (by omega) le_rfl (by omega)
          exact Finset.disjoint_left.mp hdisj hza1 hzb
        · exact hzea
      · have hnotU : z ∉ U := by
          intro hzU
          rcases hpb with (hzb' | hzb1) | hzeb
          · exact hzb hzb'
          · exact hz.2.1 (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzb1⟩, hzU⟩)
          · exact hz.2.2 (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzeb⟩, hzU⟩)
        rcases hpa with (hza | hza1) | hzea
        · exfalso; exact hnotU (Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hza⟩)
        · exfalso; exact hnotU (Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hza1⟩)
        · exact hzea
    have hy_card : d ≤ Aset.card + Cin.card + (excessSet D (x a) (x (a + 1))).card := by
      have h1 : (D.outN {y}).card ≤ (D.outN {y} \ (Aset ∪ Cin)).card + (Aset ∪ Cin).card := by
        have := Finset.card_sdiff_add_card_inter (D.outN {y}) (Aset ∪ Cin)
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.outN {y}) (s₂ := Aset ∪ Cin))
        omega
      have h2 := Finset.card_le_card hy_sub
      have h3 := Finset.card_union_of_disjoint hAC_disj
      have hdy : (D.outN {y}).card = d := hreg y
      omega
    have hZ_card : Z.card ≤ (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card := by
      have hOE_disj : Disjoint (D.outN {x (b + 1)}) (excessSet D (x b) (x (b + 1))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at hz2
        exact hz2.2 (Or.inr hz1)
      have hZ_split : Z = (D.outN {x (b + 1)} \ U) ∪ (excessSet D (x b) (x (b + 1)) \ U) :=
        Finset.union_sdiff_distrib _ _ _
      have hZ_disj : Disjoint (D.outN {x (b + 1)} \ U) (excessSet D (x b) (x (b + 1)) \ U) :=
        hOE_disj.mono Finset.sdiff_subset Finset.sdiff_subset
      have h1 := Finset.card_sdiff_add_card_inter (D.outN {x (b + 1)}) U
      have h2 := Finset.card_sdiff_add_card_inter (excessSet D (x b) (x (b + 1))) U
      have hA_le : Aset.card ≤ (D.outN {x (b + 1)} ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hC_le : Cin.card ≤ (excessSet D (x b) (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hdb1 : (D.outN {x (b + 1)}).card = d := hreg (x (b + 1))
      rw [hZ_split, Finset.card_union_of_disjoint hZ_disj]
      omega
    intro u hu
    have hu_sub : D.outN {u} \ U ⊆ Z := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_excess_partition (fx := x (b + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzb | hzb1) | hzeb
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hzb⟩)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzb1, hz.2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hzeb, hz.2⟩
    have hpart_card := Finset.card_sdiff_add_card_inter (D.outN {u}) U
    have hle := Finset.card_le_card hu_sub
    have hdu : (D.outN {u}).card = d := hreg u
    omega
  exact ⟨hr2, hrL, hxa_not, hU_card, hU_card_le, hint_deg, hfinal_deg⟩

/-- **Absorbing-Tube Target-Shell Cloning Lift Theorem:**
Composes `absorbing_tube_degree_loss` with `DATG.Core.GaloisResidual.target_shell_cloning_lift`:
cloning `S = H_2(x_b) ∩ U` inside the absorbing tube `G = D[U]` into `c + 1` independent twins
yields a `QFree(q)` acyclic-first-layer digraph `G^(c)` of exact order
`|U| + c |S| ≤ (b - a + 1 + 2 c) d + c t - 1` lifting minimum out-degree to
`min (d - t) ((c + 1) * (d - 2 * t))`. -/
theorem absorbing_tube_cloning_lift {q d t L a b c : ℕ} (D : Digraph V)
    (hQ : QFree D q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, (D.outN {v}).card = d)
    (x : ℕ → V)
    (hAc_all : ∀ v : V, IsAcyclicOn D (D.outN {v}))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ D.outN {x s})
    (hsink : ∀ s ≤ L, ∀ z ∈ D.outN {x s}, ¬ D.adj (x (s + 1)) z)
    (hexcess : ∀ s ≤ L, (excessSet D (x s) (x (s + 1))).card ≤ t)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (D.outN {x a} ∩ D.outN {x b}).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (D.outN {x a'} ∩ D.outN {x b'}).Nonempty → b - a ≤ b' - a') :
    let U : Finset V := (Finset.Icc a b).biUnion fun s => D.outN {x s}
    let G : Digraph ↥U := D.induce U
    let S : Finset ↥U := Finset.univ.filter fun u : ↥U => u.1 ∈ posReachImage D 2 {x b}
    let Gc : Digraph (CloneVert ↥U S c) := partialClone G S c
    QFree Gc q ∧
    (∀ v : CloneVert ↥U S c, IsAcyclicOn Gc (Gc.outN {v})) ∧
    Fintype.card (CloneVert ↥U S c) = U.card + c * S.card ∧
    Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 ∧
    (∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ (Gc.outN {v}).card) := by
  intro U G S Gc
  have htube := absorbing_tube_degree_loss D hQ hL hreg x (fun s _ => hAc_all (x s))
    hstep hsink hab hbL hcoll hmin
  rcases htube with ⟨_, _, _, _, hU_card_le, hint_deg, hfinal_deg⟩
  let F : Finset V := D.outN {x b}
  have hint' : ∀ u ∈ U, u ∉ F → d - t ≤ (D.outN {u} ∩ U).card := by
    intro u huU huF
    rw [Finset.mem_biUnion] at huU
    rcases huU with ⟨s, hsIcc, hus⟩
    rw [Finset.mem_Icc] at hsIcc
    have hsb : s < b := by
      by_contra hge
      have heq : s = b := by omega
      subst heq
      exact huF hus
    have hdeg : d ≤ (D.outN {u} ∩ U).card + (excessSet D (x s) (x (s + 1))).card :=
      hint_deg s hsIcc.1 hsb u hus
    have hes := hexcess s (by omega)
    omega
  have hfin' : ∀ u ∈ U, u ∈ F → d - 2 * t ≤ (D.outN {u} ∩ U).card := by
    intro u _ huF
    have hdeg : d ≤ (D.outN {u} ∩ U).card + (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card := hfinal_deg u huF
    have hea := hexcess a (by omega)
    have heb := hexcess b hbL
    omega
  have htarget' : ∀ u : ↥U, u.1 ∈ F → G.outN {u} ⊆ S := by
    intro u huF w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ w, ?_⟩
    rcases (G.mem_outN).1 hw with ⟨a', ha', haw⟩
    rw [Finset.mem_singleton.1 ha'] at haw
    exact outN_next_subset_posReachImage_two huF
      ((D.mem_outN).2 ⟨u.1, Finset.mem_singleton_self u.1, haw⟩)
  obtain ⟨hGc_qFree, hGc_ac, hGc_card, hGc_deg⟩ :=
    target_shell_cloning_lift D hQ hAc_all U F S hint' hfin' htarget'
  have hS_le : S.card ≤ 2 * d + t := by
    have h1 : S.card ≤ (posReachImage D 2 {x b}).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
    have h2 := card_posReachImage_two_eq (hstep b hbL) (hsink b hbL)
    have hdb : (D.outN {x b}).card = d := hreg (x b)
    have hdb1 : (D.outN {x (b + 1)}).card = d := hreg (x (b + 1))
    have heb : (excessSet D (x b) (x (b + 1))).card ≤ t := hexcess b hbL
    omega
  have hGc_card_le : Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 := by
    rw [hGc_card]
    have hmul : c * S.card ≤ c * (2 * d + t) := Nat.mul_le_mul_left c hS_le
    have hU_le : U.card ≤ (b - a + 1) * d - 1 := hU_card_le
    have hstep1 : U.card + c * S.card ≤ ((b - a + 1) * d - 1) + c * (2 * d + t) :=
      Nat.add_le_add hU_le hmul
    have hpos : 1 ≤ (b - a + 1) * d := by
      have hUpos : 1 ≤ U.card := by
        obtain ⟨w, hw⟩ := hcoll
        exact Finset.card_pos.mpr ⟨w, Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          (Finset.mem_inter.mp hw).1⟩⟩
      omega
    have heq : (b - a + 1) * d + c * (2 * d + t) = (b - a + 1 + 2 * c) * d + c * t := by ring
    omega
  exact ⟨hGc_qFree, hGc_ac, hGc_card, hGc_card_le, hGc_deg⟩

end AbsorbingTube

end DATG.Core.AdditiveStructure

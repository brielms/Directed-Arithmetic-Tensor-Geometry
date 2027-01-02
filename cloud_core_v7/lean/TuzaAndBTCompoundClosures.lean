/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Relation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# TuzaAndBTCompoundClosures — DATG Core v7 Compound Strike S4 (`Tuza` & `BT`)

Standalone, pure-`Mathlib.*` Lean 4.35.0 formalization of all core theorems of Compound Strike `S4`:

1. **Section 1 — Strike 4A.1 (Alternating 3-Tensor Spaces, `K_6^(3)` Disproof, Uncoupled `L_tri`,
   & `TriBook_m` Separation over Every Field `K`):**
   - `K6_3_alt3Tensor_ncRank_lt_three_nu`
   - `shadowAltSpace_three_mul_packing_le_ncRank`
   - `alt3Tensor_induced_packing_and_sliced_sandwich`
   - `triBook_exact_ncRank_separation`

2. **Section 2 — Strike 4A.2 (Linear-Hypergraph Exact Diagonalization & Zero-Square-Root Gurvits
   Trace Bound over Any Linearly Ordered Field `K`):**
   - `linear_alt3Slice_gram_diagonal`
   - `linear_alt3Tensor_gurvits_trace_lower_bound`
   - `linear_alt3Tensor_unweighted_degree_bound`
   - `shadowAltSpace_fractional_packing_lower_bound`

3. **Section 3 — Strike 4A.3 (Depth-`L` Local Search, Unbounded-Multiplicity `K_5^reg`-Free
   Double-Drop `C_both` (`7/3`), & Matching-Seeded `ℚ`-Pipage):**
   - `localOpt_one_private_arc_and_cutDropCover`
   - `doubleDropCover_isTriCover_of_no_regFiveTour`
   - `k5RegFree_seven_thirds_cover_of_localOpt3`
   - `matching_seeded_pipage_cutDrop_bound`

4. **Section 4 — Strike 4B.1–4B.4 (Exact `dtw ≤ 1` Erdős–Pósa Equality, Double-Strength All-`k`
   BT, Tournament Haven Lift, `dtw ≤ 2` Structure, & Sharp `mwl ≤ 2τ + 1`):**
   - `path_descent_guard_forcing`
   - `dtw_le_one_erdos_posa_exact`, `dtw_le_one_bt_double_strength`
   - `dtw_le_fvs_card`, `intercyclic_fvs_ge_three_implies_haven_four`, `haven_le_three_bt_k2`
   - `dtw_le_two_no_triple_intersecting_cycles_in_subtree`,
     `dtw_le_two_case3_disjoint_pair_extraction`
   - `mwl_le_two_mul_fvs_add_one`, `completeBidirectedBipartite_exact_mwl_sharpness`,
     `girth_le_implies_low_k2_thresholds`, `dtw_le_one_mwl_exact_cycles`
-/

namespace DATG.Core.TuzaAndBTCompoundClosures

open scoped BigOperators Matrix Kronecker

/-! ## Section 1: Strike 4A.1 — Alternating 3-Tensor Spaces, `K_6^(3)`, `L_tri`, & `TriBook_m` -/

section NoncommutativeRankCore

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module K E]
variable {F : Type*} [AddCommGroup F] [Module K F]

/-- Image of a subspace `V ≤ E` under an operator space `L ≤ Hom_K(E, F)`:
`L · V = ⨆ f ∈ L, f(V)`. -/
def spaceImg (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : Submodule K F :=
  ⨆ f ∈ L, V.map f

private lemma mem_spaceImg_of_mem {L : Submodule K (E →ₗ[K] F)} {V : Submodule K E}
    {f : E →ₗ[K] F} (hf : f ∈ L) {v : E} (hv : v ∈ V) :
    f v ∈ spaceImg L V :=
  Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem hf (Submodule.mem_map_of_mem hv))

private lemma spaceImg_bot (L : Submodule K (E →ₗ[K] F)) : spaceImg L ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  exact iSup₂_le fun _ _ => by simp

private lemma spaceImg_span (s : Set (E →ₗ[K] F)) (V : Submodule K E) :
    spaceImg (Submodule.span K s) V = ⨆ f ∈ s, V.map f := by
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rintro _ ⟨v, hv, rfl⟩
    refine Submodule.span_induction (p := fun g _ => g v ∈ ⨆ h ∈ s, V.map h) ?_ ?_ ?_ ?_ hf
    · intro g hg
      exact Submodule.mem_iSup_of_mem g (Submodule.mem_iSup_of_mem hg (Submodule.mem_map_of_mem hv))
    · simp
    · intro g₁ g₂ _ _ h₁ h₂
      simpa using Submodule.add_mem _ h₁ h₂
    · intro c g _ hg
      simpa using Submodule.smul_mem _ c hg
  · exact iSup₂_le fun f hf => le_iSup₂_of_le f (Submodule.subset_span hf) le_rfl

/-- Shrunk-subspace score `dim E - dim V + dim(L · V)`. -/
noncomputable def shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : ℕ :=
  Module.finrank K E - Module.finrank K V + Module.finrank K (spaceImg L V)

/-- Noncommutative rank `ncRank L = min_{V ≤ E} (dim E - dim V + dim(L · V))`. -/
noncomputable def ncRank [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) : ℕ :=
  sInf (Set.range (shrunkScore L))

private lemma ncRank_le_shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) :
    ncRank L ≤ shrunkScore L V :=
  Nat.sInf_le ⟨V, rfl⟩

private lemma exists_optimalShrunk [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    ∃ V : Submodule K E, shrunkScore L V = ncRank L := by
  have hne : (Set.range (shrunkScore L)).Nonempty := ⟨shrunkScore L ⊥, ⊥, rfl⟩
  exact Nat.sInf_mem hne

private lemma ncRank_le_finrank_dom [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    ncRank L ≤ Module.finrank K E := by
  calc ncRank L ≤ shrunkScore L ⊥ := ncRank_le_shrunkScore L ⊥
    _ = Module.finrank K E := by simp [shrunkScore, spaceImg_bot]

private lemma finrank_range_le_shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    {L : Submodule K (E →ₗ[K] F)} {f : E →ₗ[K] F} (hf : f ∈ L) (V : Submodule K E) :
    Module.finrank K (LinearMap.range f) ≤ shrunkScore L V := by
  have hrn_all := LinearMap.finrank_range_add_finrank_ker f
  have hrn_res := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  have hrange_res : LinearMap.range (f.domRestrict V) = V.map f := by
    ext y; simp [Submodule.mem_map]
  have hker_le : Module.finrank K (LinearMap.ker (f.domRestrict V)) ≤
      Module.finrank K (LinearMap.ker f) := by
    let incl : LinearMap.ker (f.domRestrict V) →ₗ[K] LinearMap.ker f :=
      { toFun := fun x => ⟨x.val.val, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := incl) fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.val) hxy))
  have hmap_le : Module.finrank K (V.map f) ≤ Module.finrank K (spaceImg L V) :=
    Submodule.finrank_mono (le_iSup₂_of_le f hf le_rfl)
  have hV_le : Module.finrank K V ≤ Module.finrank K E := Submodule.finrank_le V
  rw [hrange_res] at hrn_res
  unfold shrunkScore
  omega

private lemma finrank_range_le_ncRank [FiniteDimensional K E] [FiniteDimensional K F]
    {L : Submodule K (E →ₗ[K] F)} {f : E →ₗ[K] F} (hf : f ∈ L) :
    Module.finrank K (LinearMap.range f) ≤ ncRank L := by
  obtain ⟨V, hV⟩ := exists_optimalShrunk L
  rw [← hV]
  exact finrank_range_le_shrunkScore hf V

/-- The `d`-blowup matrix `∑ i, A i ⊗ₖ X i ∈ M_{(P × D) × (Q × D)}(R)`. -/
def blowupMat {R : Type*} [Semiring R] {ι P Q D : Type*} [Fintype ι]
    (A : ι → Matrix P Q R) (X : ι → Matrix D D R) :
    Matrix (P × D) (Q × D) R :=
  ∑ i : ι, A i ⊗ₖ X i

/-- Linear span of a tuple of matrices inside `Hom_K(K^Q, K^P)`. -/
def matSpan {ι P Q : Type*} [Fintype Q] (A : ι → Matrix P Q K) :
    Submodule K ((Q → K) →ₗ[K] (P → K)) :=
  Submodule.span K (Set.range fun i => (A i).mulVecLin)

private def liftSub {Q D : Type*} (V : Submodule K (Q → K)) : Submodule K (Q × D → K) where
  carrier := { f | ∀ d : D, (fun q => f (q, d)) ∈ V }
  zero_mem' _ := V.zero_mem
  add_mem' h₁ h₂ d := V.add_mem (h₁ d) (h₂ d)
  smul_mem' c _ h d := V.smul_mem c (h d)

private def liftSubEquiv {Q D : Type*} (V : Submodule K (Q → K)) :
    liftSub (D := D) V ≃ₗ[K] (D → V) where
  toFun f d := ⟨fun q => f.val (q, d), f.2 d⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun x => (g x.2).val x.1, fun d => (g d).2⟩
  left_inv f := by ext ⟨q, d⟩; rfl
  right_inv g := by ext d q; rfl

private lemma finrank_liftSub {Q D : Type*} [Finite Q] [Fintype D] (V : Submodule K (Q → K)) :
    Module.finrank K (liftSub (D := D) V) = Fintype.card D * Module.finrank K V := by
  rw [(liftSubEquiv V).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

private lemma blowup_rank_le_mul_ncRank_of_mem {ι P Q D : Type*}
    [Fintype ι] [Finite P] [Fintype Q] [Fintype D]
    {L : Submodule K ((Q → K) →ₗ[K] (P → K))}
    (A : ι → Matrix P Q K) (hAL : ∀ i, (A i).mulVecLin ∈ L) (X : ι → Matrix D D K) :
    (blowupMat A X).rank ≤ Fintype.card D * ncRank L := by
  obtain ⟨V, hV⟩ := exists_optimalShrunk L
  let Vhat : Submodule K (Q × D → K) := liftSub V
  let What : Submodule K (P × D → K) := liftSub (spaceImg L V)
  let T : (Q × D → K) →ₗ[K] (P × D → K) := (blowupMat A X).mulVecLin
  have hmaps : Vhat.map T ≤ What := by
    rintro _ ⟨f, hf, rfl⟩ d₁
    have hvec : (fun p => (T f) (p, d₁)) =
        ∑ i : ι, ∑ d₂ : D, X i d₁ d₂ • ((A i) *ᵥ (fun q => f (q, d₂))) := by
      ext p
      change ∑ x : Q × D, (∑ i : ι, A i ⊗ₖ X i) (p, d₁) x * f x =
        (∑ i : ι, ∑ d₂ : D, X i d₁ d₂ • ((A i) *ᵥ (fun q => f (q, d₂)))) p
      rw [Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, Finset.sum_mul, Matrix.kronecker_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      calc ∑ d₂ : D, ∑ q : Q, ∑ i : ι, A i p q * X i d₁ d₂ * f (q, d₂)
          = ∑ d₂ : D, ∑ i : ι, ∑ q : Q, A i p q * X i d₁ d₂ * f (q, d₂) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ d₂ : D, ∑ q : Q, A i p q * X i d₁ d₂ * f (q, d₂) := Finset.sum_comm
        _ = ∑ i : ι, ∑ d₂ : D, X i d₁ d₂ * ∑ q : Q, A i p q * f (q, d₂) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by ring
    change (fun p => (T f) (p, d₁)) ∈ spaceImg L V
    rw [hvec]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun d₂ _ =>
      Submodule.smul_mem _ _ (mem_spaceImg_of_mem (hAL i) (hf d₂))
  let π : (P × D → K) →ₗ[K] (P × D → K) ⧸ What := What.mkQ
  have hV_le_ker : Vhat ≤ LinearMap.ker (π.comp T) := by
    intro f hf
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmaps ⟨f, hf, rfl⟩
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (π.comp T)
  have hdom : Module.finrank K (Q × D → K) = Fintype.card D * Fintype.card Q := by
    rw [Module.finrank_pi, Fintype.card_prod, mul_comm]
  have hker_ge : Fintype.card D * Module.finrank K V ≤
      Module.finrank K (LinearMap.ker (π.comp T)) := by
    rw [← finrank_liftSub (D := D) V]
    exact Submodule.finrank_mono hV_le_ker
  let R := LinearMap.range T
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict R)
  have hrange_eq : LinearMap.range (π.domRestrict R) = LinearMap.range (π.comp T) := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, LinearMap.comp_apply, R]
    constructor
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩; exact ⟨⟨T x, x, rfl⟩, rfl⟩
  have hker2_le : Module.finrank K (LinearMap.ker (π.domRestrict R)) ≤
      Fintype.card D * Module.finrank K (spaceImg L V) := by
    rw [← finrank_liftSub (D := D) (spaceImg L V)]
    let incl : LinearMap.ker (π.domRestrict R) →ₗ[K] What :=
      { toFun := fun y =>
          ⟨y.val.val, by
            have hy := y.2
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hy
            exact (Submodule.Quotient.mk_eq_zero What).mp hy⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := incl) fun x y hxy => ?_
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.val) hxy))
  have hV_le_q : Module.finrank K V ≤ Fintype.card Q := by
    simpa [Module.finrank_pi] using Submodule.finrank_le V
  rw [← hV]
  unfold shrunkScore
  rw [Module.finrank_pi, mul_add, Nat.mul_sub]
  change Module.finrank K R ≤ _
  rw [hdom] at hrn1
  rw [hrange_eq] at hrn2
  omega

/-- Coordinate subspace `K^S = { x : U → K | ∀ i ∉ S, x i = 0 }`. -/
def coordSub {U : Type*} (S : Finset U) : Submodule K (U → K) where
  carrier := { x | ∀ i, i ∉ S → x i = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c _ hx i hi := by simp [hx i hi]

private lemma finrank_coordSub {U : Type*} (S : Finset U) :
    Module.finrank K (coordSub (K := K) S) = S.card := by
  classical
  let e : coordSub (K := K) S ≃ₗ[K] (↥S → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y =>
        ⟨fun i => if hi : i ∈ S then y ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩
      left_inv := fun x => Subtype.ext <| funext fun i => by
        dsimp
        split_ifs with hi
        · rfl
        · exact (x.2 i hi).symm
      right_inv := fun y => funext fun ⟨i, hi⟩ => by simp [hi] }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_coe]

/-- Lower bound on matrix rank via injectivity of `B *ᵥ ·` on a coordinate subspace `K^S`. -/
private lemma card_le_rank_of_mulVec_inj_coordSub {P Q : Type*} [Fintype Q]
    (B : Matrix P Q K) (S : Finset Q)
    (hinj : ∀ x : Q → K, (∀ q, q ∉ S → x q = 0) → B *ᵥ x = 0 → ∀ q ∈ S, x q = 0) :
    S.card ≤ B.rank := by
  let f : coordSub (K := K) S →ₗ[K] LinearMap.range B.mulVecLin :=
    { toFun := fun x => ⟨B *ᵥ x.1, x.1, rfl⟩
      map_add' := fun x y => Subtype.ext (Matrix.mulVec_add B x.1 y.1)
      map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul B c x.1) }
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hdiff : B *ᵥ (x.1 - y.1) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    have hsupp : ∀ q, q ∉ S → (x.1 - y.1) q = 0 := fun q hq => by
      simp [x.2 q hq, y.2 q hq]
    have hzero := hinj (x.1 - y.1) hsupp hdiff
    apply Subtype.ext
    funext q
    by_cases hq : q ∈ S
    · exact sub_eq_zero.mp (hzero q hq)
    · rw [x.2 q hq, y.2 q hq]
  have hle := LinearMap.finrank_le_finrank_of_injective hf_inj
  rw [finrank_coordSub] at hle
  exact hle

end NoncommutativeRankCore

section HypergraphTensorSpaces

/-- A finite 3-uniform hypergraph `H = (U, E)` on ground type `U`. -/
structure Uniform3Hypergraph (U : Type*) where
  /-- Collection of 3-element hyperedges. -/
  edges : Finset (Finset U)
  /-- Every hyperedge has cardinality 3. -/
  card_three : ∀ e ∈ edges, e.card = 3

/-- A 3-uniform hypergraph is linear iff any two distinct hyperedges meet in at most 1 vertex. -/
def Uniform3Hypergraph.IsLinear {U : Type*} [DecidableEq U] (H : Uniform3Hypergraph U) : Prop :=
  ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- A transversal (hitting set) `C ⊆ U` of a 3-uniform hypergraph `H`. -/
def Uniform3Hypergraph.IsTransversal {U : Type*} [DecidableEq U]
    (H : Uniform3Hypergraph U) (C : Finset U) : Prop :=
  ∀ e ∈ H.edges, (e ∩ C).Nonempty

/-- A pairwise vertex-disjoint hyperedge packing `M ⊆ H.edges`. -/
def Uniform3Hypergraph.IsPacking {U : Type*} [DecidableEq U]
    (H : Uniform3Hypergraph U) (M : Finset (Finset U)) : Prop :=
  M ⊆ H.edges ∧ (M : Set (Finset U)).PairwiseDisjoint id

/-- An induced packing: no outside hyperedge is contained in the union of `M`. -/
def Uniform3Hypergraph.IsInducedPacking {U : Type*} [DecidableEq U]
    (H : Uniform3Hypergraph U) (M : Finset (Finset U)) : Prop :=
  H.IsPacking M ∧ ∀ e ∈ H.edges, e ⊆ M.biUnion id → e ∈ M

/-- Canonical alternating 3-index Levi-Civita sign `sgn(i, j, k) ∈ {-1, 0, 1}`. -/
def altSign {U : Type*} [LinearOrder U] (i j k : U) : ℤ :=
  if i = j ∨ j = k ∨ i = k then 0
  else
    (if i < j then 1 else -1) *
    (if i < k then 1 else -1) *
    (if j < k then 1 else -1)

private lemma altSign_diag13 {U : Type*} [LinearOrder U] (i j : U) : altSign i j i = 0 := by
  simp [altSign]

private lemma altSign_swap12 {U : Type*} [LinearOrder U] (i j k : U) :
    altSign j i k = -altSign i j k := by
  unfold altSign
  by_cases h : i = j ∨ j = k ∨ i = k
  · have h' : j = i ∨ i = k ∨ j = k := by rcases h with rfl | rfl | rfl <;> tauto
    simp [h, h']
  · have hnot := h
    push Not at hnot
    rcases hnot with ⟨hij, hjk, hik⟩
    have h' : ¬ (j = i ∨ i = k ∨ j = k) := by push Not; exact ⟨hij.symm, hik, hjk⟩
    simp only [h, h', ↓reduceIte]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnotlt : ¬ j < i := not_lt_of_gt hlt
      simp only [hlt, hnotlt, ↓reduceIte]; ring
    · have hnotlt : ¬ i < j := not_lt_of_gt hgt
      simp only [hgt, hnotlt, ↓reduceIte]; ring

private lemma altSign_swap13 {U : Type*} [LinearOrder U] (i j k : U) :
    altSign k j i = -altSign i j k := by
  unfold altSign
  by_cases h : i = j ∨ j = k ∨ i = k
  · have h' : k = j ∨ j = i ∨ k = i := by rcases h with rfl | rfl | rfl <;> tauto
    simp [h, h']
  · have hnot := h
    push Not at hnot
    rcases hnot with ⟨hij, hjk, hik⟩
    have h' : ¬ (k = j ∨ j = i ∨ k = i) := by
      push Not; exact ⟨hjk.symm, hij.symm, hik.symm⟩
    simp only [h, h', ↓reduceIte]
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
      rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
      rcases lt_or_gt_of_ne hik with h3 | h3
    · simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]
    · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
    · simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]
    · simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]
    · simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]
    · simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]
    · exact absurd (lt_trans h2 h1) (not_lt_of_gt h3)
    · simp [h1, h2, h3, not_lt_of_gt h1, not_lt_of_gt h2, not_lt_of_gt h3]

private lemma altSign_sq_eq_one {U : Type*} [LinearOrder U] {i j k : U}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    altSign i j k * altSign i j k = 1 := by
  have h : ¬ (i = j ∨ j = k ∨ i = k) := by push Not; exact ⟨hij, hjk, hik⟩
  unfold altSign
  simp only [h, ↓reduceIte]
  split_ifs <;> ring

private lemma altSign_cast_ne_zero {U K : Type*} [LinearOrder U] [Field K] {i j k : U}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (altSign i j k : K) ≠ 0 := by
  intro h0
  have hsq : ((altSign i j k : K) * (altSign i j k : K)) = 1 := by
    rw [← Int.cast_mul, altSign_sq_eq_one hij hjk hik, Int.cast_one]
  rw [h0, zero_mul] at hsq
  exact zero_ne_one hsq

private lemma altSign_of_lt {U : Type*} [LinearOrder U] {a b c : U} (hab : a < b) (hbc : b < c) :
    altSign a b c = 1 ∧ altSign b a c = -1 ∧
    altSign b c a = 1 ∧ altSign c b a = -1 ∧
    altSign c a b = 1 ∧ altSign a c b = -1 := by
  have hac : a < c := lt_trans hab hbc
  have h1 : altSign a b c = 1 := by
    simp [altSign, ne_of_lt hab, ne_of_lt hbc, ne_of_lt hac, hab, hbc, hac]
  have h2 : altSign b a c = -1 := by rw [altSign_swap12, h1]
  have h3 : altSign b c a = 1 := by
    simp [altSign, ne_of_lt hbc, ne_of_gt hab, ne_of_gt hac, hbc,
      not_lt_of_gt hab, not_lt_of_gt hac]
  have h4 : altSign c b a = -1 := by rw [altSign_swap12, h3]
  have h5 : altSign c a b = 1 := by
    simp [altSign, ne_of_lt hab, ne_of_gt hbc, ne_of_gt hac, hab,
      not_lt_of_gt hbc, not_lt_of_gt hac]
  have h6 : altSign a c b = -1 := by rw [altSign_swap12, h5]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Contracted alternating 3-tensor slice `(A_k)_{i,j} = sgn(i, j, k)` if `{i, j, k} ∈ H.edges`. -/
def alt3Slice {U : Type*} [LinearOrder U] (H : Uniform3Hypergraph U) (K : Type*) [Ring K]
    (k : U) : Matrix U U K :=
  Matrix.of fun i j =>
    if ({i, j, k} : Finset U) ∈ H.edges then (altSign i j k : K) else 0

/-- Full alternating 3-tensor contraction space `L_∧(H) = span { A_k | k ∈ U }`. -/
def alt3TensorSpace {U : Type*} [LinearOrder U] [Fintype U] (H : Uniform3Hypergraph U)
    (K : Type*) [Field K] : Submodule K ((U → K) →ₗ[K] (U → K)) :=
  matSpan (alt3Slice H K)

/-- Transversal-complement slice space `L_∧(H; U \ C) = span { A_k | k ∉ C }`. -/
def alt3TensorSpaceOutside {U : Type*} [LinearOrder U] [Fintype U] (H : Uniform3Hypergraph U)
    (K : Type*) [Field K] (C : Finset U) : Submodule K ((U → K) →ₗ[K] (U → K)) :=
  Submodule.span K ((fun k => (alt3Slice H K k).mulVecLin) '' { k : U | k ∉ C })

/-- Elementary skew-symmetric matrix `E_{u,v} - E_{v,u}`. -/
def skewPairMat {U K : Type*} [DecidableEq U] [Ring K] (u v : U) : Matrix U U K :=
  Matrix.single u v (1 : K) - Matrix.single v u (1 : K)

/-- Uncoupled shadow-alternating space `L_tri(H)` spanned by `E_{u,v} - E_{v,u}` for
`{u, v} ⊆ e ∈ H.edges`. -/
def shadowAltSpace {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (H : Uniform3Hypergraph U) : Submodule K ((U → K) →ₗ[K] (U → K)) :=
  Submodule.span K
    { f | ∃ e ∈ H.edges, ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ f = (skewPairMat (K := K) u v).mulVecLin }

/-- Lovász packing generator `S_e` for a 3-element hyperedge `e = {a < b < c}`. -/
def lovaszGen {U K : Type*} [LinearOrder U] [Ring K] (e : Finset U) : Matrix U U K :=
  Matrix.of fun i j =>
    if i ∈ e ∧ j ∈ e ∧ i ≠ j then
      let s := e.filter (fun x => x ≠ i ∧ x ≠ j)
      if h : s.Nonempty then (altSign i j (s.min' h) : K) else 0
    else 0

/-- Lovász packing matrix space `L_pack(H) = span { S_e | e ∈ H.edges }`. -/
def lovaszPackSpace {U : Type*} [LinearOrder U] [Fintype U] (H : Uniform3Hypergraph U)
    (K : Type*) [Field K] : Submodule K ((U → K) →ₗ[K] (U → K)) :=
  Submodule.span K ((fun e => (lovaszGen (K := K) e).mulVecLin) '' (H.edges : Set (Finset U)))

/-- Complete 3-uniform hypergraph `K_n^(3)` on `Fin n`. -/
def complete3Hypergraph (n : ℕ) : Uniform3Hypergraph (Fin n) where
  edges := (Finset.univ : Finset (Fin n)).powersetCard 3
  card_three _ he := (Finset.mem_powersetCard.mp he).2

/-- The `t`-th triangle `{0, 2t + 1, 2t + 2}` of `TriBook_m`. -/
def triBookEdge (m : ℕ) (t : Fin m) : Finset (Fin (2 * m + 1)) :=
  {⟨0, by omega⟩, ⟨2 * t.1 + 1, by omega⟩, ⟨2 * t.1 + 2, by omega⟩}

/-- The `m`-triangle book hypergraph `TriBook_m` on `Fin (2 * m + 1)`. -/
def triBookHypergraph (m : ℕ) : Uniform3Hypergraph (Fin (2 * m + 1)) where
  edges := Finset.univ.image (triBookEdge m)
  card_three e he := by
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    have h01 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * t.1 + 1, by omega⟩ := by
      simp [Fin.ext_iff]
    have h02 : (⟨0, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * t.1 + 2, by omega⟩ := by
      simp [Fin.ext_iff]
    have h12 : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ ⟨2 * t.1 + 2, by omega⟩ := by
      simp [Fin.ext_iff]
    have hnot : (⟨0, by omega⟩ : Fin (2 * m + 1)) ∉
        ({⟨2 * t.1 + 1, by omega⟩, ⟨2 * t.1 + 2, by omega⟩} : Finset (Fin (2 * m + 1))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h01, h02⟩
    rw [triBookEdge, Finset.card_insert_of_notMem hnot, Finset.card_pair h12]

/-- Extract the unique strictly ordered triple `a < b < c` of a 3-element finset. -/
private lemma exists_ordered_triple_of_card_three {U : Type*} [LinearOrder U]
    {e : Finset U} (hcard : e.card = 3) :
    ∃ a b c : U, a < b ∧ b < c ∧ e = {a, b, c} := by
  have h1 : e.Nonempty := Finset.card_pos.mp (by omega)
  let a := e.min' h1
  have ha : a ∈ e := Finset.min'_mem e h1
  let e₁ := e.erase a
  have hcard1 : e₁.card = 2 := by rw [Finset.card_erase_of_mem ha, hcard]
  have h2 : e₁.Nonempty := Finset.card_pos.mp (by omega)
  let b := e₁.min' h2
  have hb1 : b ∈ e₁ := Finset.min'_mem e₁ h2
  have hb : b ∈ e := Finset.mem_of_mem_erase hb1
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le e b hb) (Finset.ne_of_mem_erase hb1).symm
  let e₂ := e₁.erase b
  have hcard2 : e₂.card = 1 := by rw [Finset.card_erase_of_mem hb1, hcard1]
  obtain ⟨c, hc2⟩ := Finset.card_eq_one.mp hcard2
  have hc_in2 : c ∈ e₂ := by rw [hc2]; exact Finset.mem_singleton_self c
  have hc1 : c ∈ e₁ := Finset.mem_of_mem_erase hc_in2
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le e₁ c hc1) (Finset.ne_of_mem_erase hc_in2).symm
  refine ⟨a, b, c, hab, hbc, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · have hx1 : x ∈ e₁ := Finset.mem_erase.mpr ⟨hxa, hx⟩
      by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hx2 : x ∈ e₂ := Finset.mem_erase.mpr ⟨hxb, hx1⟩
        rw [hc2, Finset.mem_singleton] at hx2
        exact Or.inr (Or.inr hx2)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact Finset.mem_of_mem_erase hc1

/-- Alternating prefix sum `∑_{j < r} (-1)^j = if r % 2 = 0 then 0 else 1` over ANY ring `K`. -/
private lemma sum_neg_one_pow_range {K : Type*} [Ring K] (r : ℕ) :
    ∑ j ∈ Finset.range r, (-1 : K) ^ j = if r % 2 = 0 then 0 else 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (t + t) % 2 = 0 := by omega
      have h2 : (t + t + 1) % 2 ≠ 0 := by omega
      have hpow : (-1 : K) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
      simp [h1, h2, hpow]
    · have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
      have hpow : (-1 : K) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [h2, hpow]

/-- Over EVERY field `K` and EVERY even `N = 2 * m`, the alternating boundary vector
`v_alt j = (-1)^j` lies in the kernel of EVERY slice `A_k` of `K_{2m}^(3)`. -/
private lemma complete3_even_altVec_in_ker (K : Type*) [Field K] (m : ℕ) (k : Fin (2 * m)) :
    alt3Slice (complete3Hypergraph (2 * m)) K k *ᵥ (fun j : Fin (2 * m) => (-1 : K) ^ j.1) = 0 := by
  have hlt_case : ∀ i k' : Fin (2 * m), i < k' →
      (alt3Slice (complete3Hypergraph (2 * m)) K k' *ᵥ
        (fun j : Fin (2 * m) => (-1 : K) ^ j.1)) i = 0 := by
    intro i k' hik
    change ∑ j : Fin (2 * m),
      alt3Slice (complete3Hypergraph (2 * m)) K k' i j * (-1 : K) ^ j.1 = 0
    have hterm : ∀ j : Fin (2 * m),
        alt3Slice (complete3Hypergraph (2 * m)) K k' i j * (-1 : K) ^ j.1 =
        (if j.1 < i.1 then -((-1 : K) ^ j.1)
         else if i.1 < j.1 ∧ j.1 < k'.1 then (-1 : K) ^ j.1
         else if k'.1 < j.1 then -((-1 : K) ^ j.1)
         else 0) := by
      intro j
      unfold alt3Slice
      simp only [Matrix.of_apply]
      by_cases hji : j = i
      · subst hji
        have hlt3 : ¬ k'.1 < j.1 := not_lt_of_gt hik
        simp [altSign, hlt3]
      · by_cases hjk : j = k'
        · subst hjk
          have hlt1 : ¬ j.1 < i.1 := not_lt_of_gt hik
          simp [altSign, hlt1]
        · have hcard3 : ({i, j, k'} : Finset (Fin (2 * m))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hji, ne_of_lt hik]),
              Finset.card_pair hjk]
          have hmem : ({i, j, k'} : Finset (Fin (2 * m))) ∈ (complete3Hypergraph (2 * m)).edges :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard3⟩
          simp only [hmem, ↓reduceIte]
          rcases lt_or_gt_of_ne hji with hlt1 | hgt1
          · have hlt1' : j.1 < i.1 := hlt1
            have hs := (altSign_of_lt hlt1 hik).2.1
            simp only [hs, Int.cast_neg, Int.cast_one, neg_mul, one_mul, hlt1', ↓reduceIte]
          · rcases lt_or_gt_of_ne hjk with hlt2 | hgt2
            · have hs := (altSign_of_lt hgt1 hlt2).1
              have h1 : ¬ j.1 < i.1 := not_lt_of_gt hgt1
              have h2 : i.1 < j.1 ∧ j.1 < k'.1 := ⟨hgt1, hlt2⟩
              simp only [hs, Int.cast_one, one_mul, h1, h2, and_self, ↓reduceIte]
            · have hs := (altSign_of_lt hik hgt2).2.2.2.2.2
              have h1 : ¬ j.1 < i.1 := not_lt_of_gt hgt1
              have h2 : ¬ (i.1 < j.1 ∧ j.1 < k'.1) := fun h => not_lt_of_gt hgt2 h.2
              have h3 : k'.1 < j.1 := hgt2
              simp only [hs, Int.cast_neg, Int.cast_one, neg_mul, one_mul, h1, h2, h3, ↓reduceIte]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun n =>
      if n < i.1 then -((-1 : K) ^ n)
      else if i.1 < n ∧ n < k'.1 then (-1 : K) ^ n
      else if k'.1 < n then -((-1 : K) ^ n)
      else 0)]
    let S : ℕ → K := fun r => ∑ n ∈ Finset.range r, (-1 : K) ^ n
    have hik_nat : i.1 < k'.1 := hik
    have hsplit : ∀ r : ℕ,
        (∑ n ∈ Finset.range r,
          (if n < i.1 then -((-1 : K) ^ n)
           else if i.1 < n ∧ n < k'.1 then (-1 : K) ^ n
           else if k'.1 < n then -((-1 : K) ^ n)
           else 0)) =
        if r ≤ i.1 then -S r
        else if r ≤ k'.1 then -S i.1 + (S r - S (i.1 + 1))
        else -S i.1 + (S k'.1 - S (i.1 + 1)) - (S r - S (k'.1 + 1)) := by
      intro r
      induction r with
      | zero => simp [S]
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]
        have hSsucc : S (r + 1) = S r + (-1 : K) ^ r := Finset.sum_range_succ _ r
        by_cases h1 : r < i.1
        · have ha : r ≤ i.1 := by omega
          have hb : r + 1 ≤ i.1 := by omega
          simp only [h1, ha, hb, ↓reduceIte, hSsucc]
          ring
        · by_cases h2 : r = i.1
          · have ha : r ≤ i.1 := by omega
            have hb : ¬ r + 1 ≤ i.1 := by omega
            have hc : r + 1 ≤ k'.1 := by omega
            have hd : ¬ (i.1 < r ∧ r < k'.1) := by omega
            have he : ¬ k'.1 < r := by omega
            simp only [h1, ha, hb, hc, hd, he, ↓reduceIte]
            rw [h2]; ring
          · by_cases h3 : r < k'.1
            · have ha : ¬ r ≤ i.1 := by omega
              have hb : ¬ r + 1 ≤ i.1 := by omega
              have hc : r ≤ k'.1 := by omega
              have hd : r + 1 ≤ k'.1 := by omega
              have he : i.1 < r ∧ r < k'.1 := ⟨by omega, h3⟩
              simp only [h1, ha, hb, hc, hd, he, and_self, ↓reduceIte, hSsucc]
              ring
            · by_cases h4 : r = k'.1
              · have ha : ¬ r ≤ i.1 := by omega
                have hb : ¬ r + 1 ≤ i.1 := by omega
                have hc : r ≤ k'.1 := by omega
                have hd : ¬ r + 1 ≤ k'.1 := by omega
                have he : ¬ (i.1 < r ∧ r < k'.1) := by omega
                have hf : ¬ k'.1 < r := by omega
                simp only [h1, ha, hb, hc, hd, he, hf, ↓reduceIte]
                rw [h4]; ring
              · have ha : ¬ r ≤ i.1 := by omega
                have hb : ¬ r + 1 ≤ i.1 := by omega
                have hc : ¬ r ≤ k'.1 := by omega
                have hd : ¬ r + 1 ≤ k'.1 := by omega
                have he : ¬ (i.1 < r ∧ r < k'.1) := by omega
                have hf : k'.1 < r := by omega
                simp only [h1, ha, hb, hc, hd, he, hf, ↓reduceIte, hSsucc]
                ring
    rw [hsplit (2 * m)]
    have hni : ¬ 2 * m ≤ i.1 := not_le_of_gt i.2
    have hnk : ¬ 2 * m ≤ k'.1 := not_le_of_gt k'.2
    simp only [hni, hnk, ↓reduceIte]
    have hS2m : S (2 * m) = 0 := by
      dsimp only [S]
      rw [sum_neg_one_pow_range]
      simp
    have hSadj : ∀ r : ℕ, S r + S (r + 1) = 1 := fun r => by
      simp only [S, sum_neg_one_pow_range]
      rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have h1 : (t + t) % 2 = 0 := by omega
        have h2 : (t + t + 1) % 2 ≠ 0 := by omega
        simp [h1, h2]
      · have h2 : (2 * t + 1 + 1) % 2 = 0 := by omega
        simp [h2]
    have h1 := hSadj i.1
    have h2 := hSadj k'.1
    rw [hS2m]
    linear_combination h2 - h1
  ext i
  simp only [Pi.zero_apply]
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · exact hlt_case i k hlt
  · change ∑ j : Fin (2 * m), alt3Slice (complete3Hypergraph (2 * m)) K i i j * _ = 0
    exact Finset.sum_eq_zero fun j _ => by simp [alt3Slice, altSign_diag13]
  · have hskew : ∀ j : Fin (2 * m),
        alt3Slice (complete3Hypergraph (2 * m)) K k i j =
        -(alt3Slice (complete3Hypergraph (2 * m)) K i k j) := by
      intro j
      unfold alt3Slice
      have hset : ({i, j, k} : Finset (Fin (2 * m))) = {k, j, i} := by ext x; simp; tauto
      simp only [Matrix.of_apply, hset]
      split_ifs
      · rw [← Int.cast_neg, ← altSign_swap13 k j i]
      · simp
    have h0 := hlt_case k i hgt
    change ∑ j : Fin (2 * m), alt3Slice (complete3Hypergraph (2 * m)) K k i j *
      (-1 : K) ^ j.1 = 0
    simp_rw [hskew, neg_mul, Finset.sum_neg_distrib]
    exact neg_eq_zero.mpr h0

/-- **Theorem 4A.1(1) (`K6_3_alt3Tensor_ncRank_lt_three_nu`):**
Exact disproof of naive `3 * ν ≤ ncRank(L_∧)` on non-linear `K_6^(3)` over EVERY field `K`
(including `F_2`), certified by the alternating boundary kernel `v_alt`
(`ncRank ≤ 5 < 6 = 3 * ν`). -/
theorem K6_3_alt3Tensor_ncRank_lt_three_nu (K : Type*) [Field K] :
    ∃ M : Finset (Finset (Fin 6)),
      (complete3Hypergraph 6).IsPacking M ∧ M.card = 2 ∧
      ncRank (alt3TensorSpace (complete3Hypergraph 6) K) ≤ 5 := by
  let e₁ : Finset (Fin 6) := {0, 1, 2}
  let e₂ : Finset (Fin 6) := {3, 4, 5}
  have he12 : e₁ ≠ e₂ := by decide
  refine ⟨{e₁, e₂}, ⟨?_, ?_⟩, Finset.card_pair he12, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · decide
    · decide
    · exact (hxy rfl).elim
  · let v : Fin 6 → K := fun j => (-1 : K) ^ j.1
    have hv0 : v ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      simp [v] at h0
    let V : Submodule K (Fin 6 → K) := Submodule.span K ({v} : Set (Fin 6 → K))
    have hdimV : Module.finrank K V = 1 := finrank_span_singleton hv0
    have himg : spaceImg (alt3TensorSpace (complete3Hypergraph 6) K) V = ⊥ := by
      rw [alt3TensorSpace, matSpan, spaceImg_span, Submodule.eq_bot_iff]
      intro y hy
      have hle : (⨆ f ∈ Set.range fun k => (alt3Slice (complete3Hypergraph 6) K k).mulVecLin,
          V.map f) ≤ ⊥ := by
        refine iSup₂_le fun f hf => ?_
        rcases hf with ⟨k, rfl⟩
        rintro _ ⟨x, hx, rfl⟩
        change x ∈ Submodule.span K ({v} : Set (Fin 6 → K)) at hx
        rw [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        rw [Submodule.mem_bot, LinearMap.map_smul]
        change c • (alt3Slice (complete3Hypergraph 6) K k *ᵥ v) = 0
        rw [complete3_even_altVec_in_ker K 3 k, smul_zero]
      exact hle hy
    have hle := ncRank_le_shrunkScore (alt3TensorSpace (complete3Hypergraph 6) K) V
    unfold shrunkScore at hle
    rw [Module.finrank_pi, Fintype.card_fin, hdimV, himg, finrank_bot] at hle
    exact hle

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.K6_3_alt3Tensor_ncRank_lt_three_nu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms K6_3_alt3Tensor_ncRank_lt_three_nu

/-- Canonical `2 × 2` blowup coefficient matrices `I_2, E_{01}, E_{10}` over any ring `R`. -/
private def matI2 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := 1
private def matE01 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
private def matE10 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R := Matrix.single 1 0 1

/-- Universal `6 × 6` `B_3` block injectivity over EVERY ring `K` (including `F_2`). -/
private lemma b3_block_eq_zero {K : Type*} [Ring K]
    {xa0 xa1 xb0 xb1 xc0 xc1 : K}
    (ha0 : xb0 = 0)
    (ha1 : xb1 - xc0 = 0)
    (hb0 : -xa0 + xc1 = 0)
    (hb1 : -xa1 = 0)
    (hc0 : -xb1 = 0)
    (hc1 : xa0 = 0) :
    xa0 = 0 ∧ xa1 = 0 ∧ xb0 = 0 ∧ xb1 = 0 ∧ xc0 = 0 ∧ xc1 = 0 := by
  have hxa1 : xa1 = 0 := neg_eq_zero.mp hb1
  have hxb1 : xb1 = 0 := neg_eq_zero.mp hc0
  have hxc0 : xc0 = 0 := by rw [hxb1, zero_sub] at ha1; exact neg_eq_zero.mp ha1
  have hxc1 : xc1 = 0 := by rw [hc1, neg_zero, zero_add] at hb0; exact hb0
  exact ⟨hc1, hxa1, ha0, hxb1, hxc0, hxc1⟩

/-- **Theorem 4A.1(2) (`shadowAltSpace_three_mul_packing_le_ncRank`):**
Unconditional `3 * |M| ≤ ncRank(L_tri)` for EVERY 3-uniform hypergraph `H` (linear or non-linear)
and EVERY field `K` (including `F_2`), certified by the universal unit-det `d = 2` blowup `B_3`. -/
theorem shadowAltSpace_three_mul_packing_le_ncRank
    {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (H : Uniform3Hypergraph U) (M : Finset (Finset U)) (hM : H.IsPacking M) :
    3 * M.card ≤ ncRank (shadowAltSpace H (K := K)) := by
  have hord : ∀ e : {e // e ∈ M}, ∃ a b c : U, a < b ∧ b < c ∧ e.1 = {a, b, c} :=
    fun e => exists_ordered_triple_of_card_three (H.card_three e.1 (hM.1 e.2))
  choose a b c hab hbc heq using hord
  let ι := {e // e ∈ M} × Fin 3
  let A : ι → Matrix U U K := fun ⟨e, r⟩ =>
    match r with
    | ⟨0, _⟩ => skewPairMat (a e) (b e)
    | ⟨1, _⟩ => skewPairMat (b e) (c e)
    | ⟨2, _⟩ => skewPairMat (c e) (a e)
  let X : ι → Matrix (Fin 2) (Fin 2) K := fun ⟨_, r⟩ =>
    match r with
    | ⟨0, _⟩ => matI2 K
    | ⟨1, _⟩ => matE01 K
    | ⟨2, _⟩ => matE10 K
  have hAL : ∀ i : ι, (A i).mulVecLin ∈ shadowAltSpace H (K := K) := by
    rintro ⟨e, r⟩
    have hae : a e ∈ e.1 := by rw [heq e]; simp
    have hbe : b e ∈ e.1 := by rw [heq e]; simp
    have hce : c e ∈ e.1 := by rw [heq e]; simp
    fin_cases r
    · exact Submodule.subset_span ⟨e.1, hM.1 e.2, a e, hae, b e, hbe, ne_of_lt (hab e), rfl⟩
    · exact Submodule.subset_span ⟨e.1, hM.1 e.2, b e, hbe, c e, hce, ne_of_lt (hbc e), rfl⟩
    · exact Submodule.subset_span
        ⟨e.1, hM.1 e.2, c e, hce, a e, hae, ne_of_gt (lt_trans (hab e) (hbc e)), rfl⟩
  let UM : Finset U := M.biUnion id
  let S : Finset (U × Fin 2) := UM ×ˢ Finset.univ
  have hUM_card : UM.card = 3 * M.card := by
    rw [Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => hM.2 h1 h2 hne)]
    calc ∑ e ∈ M, e.card = ∑ _e ∈ M, 3 := Finset.sum_congr rfl fun e he => H.card_three e (hM.1 he)
      _ = 3 * M.card := by simp [mul_comm]
  have hS_card : S.card = 2 * (3 * M.card) := by
    rw [Finset.card_product, hUM_card, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hrank : S.card ≤ (blowupMat A X).rank := by
    refine card_le_rank_of_mulVec_inj_coordSub (blowupMat A X) S fun x _ hBx => ?_
    have hzero_on : ∀ e : {e // e ∈ M},
        x (a e, 0) = 0 ∧ x (a e, 1) = 0 ∧ x (b e, 0) = 0 ∧ x (b e, 1) = 0 ∧
        x (c e, 0) = 0 ∧ x (c e, 1) = 0 := by
      intro e
      have hdisj : ∀ e' : {e // e ∈ M}, e' ≠ e → ∀ u ∈ e.1, u ∉ e'.1 := by
        intro e' hne u hu hu'
        exact Finset.disjoint_left.mp (hM.2 e.2 e'.2 (fun h => hne (Subtype.ext h.symm))) hu hu'
      have hrow : ∀ (u : U) (d : Fin 2), u ∈ e.1 →
          (blowupMat A X *ᵥ x) (u, d) =
          ∑ r : Fin 3, ((A (e, r) ⊗ₖ X (e, r)) *ᵥ x) (u, d) := by
        intro u d hu
        have h1 : (blowupMat A X *ᵥ x) (u, d) =
            ∑ i : ι, ((A i ⊗ₖ X i) *ᵥ x) (u, d) := by
          simp only [blowupMat, Matrix.sum_mulVec, Finset.sum_apply]
        rw [h1, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single e]
        · intro e' _ hne
          refine Finset.sum_eq_zero fun r _ => ?_
          change ∑ y : U × Fin 2, (A (e', r) u y.1 * X (e', r) d y.2) * x y = 0
          refine Finset.sum_eq_zero fun y _ => ?_
          have hnot : u ∉ e'.1 := hdisj e' hne u hu
          have hA0 : A (e', r) u y.1 = 0 := by
            have ha' : a e' ≠ u := fun h => hnot (by rw [← h, heq e']; simp)
            have hb' : b e' ≠ u := fun h => hnot (by rw [← h, heq e']; simp)
            have hc' : c e' ≠ u := fun h => hnot (by rw [← h, heq e']; simp)
            fin_cases r <;> simp [A, skewPairMat, Matrix.single, ha', hb', hc']
          simp [hA0]
        · intro he_not; exact (he_not (Finset.mem_univ e)).elim
      have hmul_skew : ∀ (p q u : U) (M2 : Matrix (Fin 2) (Fin 2) K) (d : Fin 2),
          ((skewPairMat (K := K) p q ⊗ₖ M2) *ᵥ x) (u, d) =
          (if u = p then M2 d 0 * x (q, 0) + M2 d 1 * x (q, 1) else 0) -
          (if u = q then M2 d 0 * x (p, 0) + M2 d 1 * x (p, 1) else 0) := by
        intro p q u M2 d
        change ∑ y : U × Fin 2,
          (skewPairMat (K := K) p q u y.1 * M2 d y.2) * x y = _
        rw [Fintype.sum_prod_type]
        simp only [skewPairMat, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
          Fin.sum_univ_two]
        congr 1
        · rw [Finset.sum_eq_single q]
          · by_cases hup : u = p
            · subst hup; simp [Matrix.single]
            · simp [Matrix.single, hup, Ne.symm hup]
          · intro y _ hyq; simp [Matrix.single, Ne.symm hyq]
          · intro h; exact (h (Finset.mem_univ q)).elim
        · rw [Finset.sum_eq_single p]
          · by_cases huq : u = q
            · subst huq; simp [Matrix.single]
            · simp [Matrix.single, huq, Ne.symm huq]
          · intro y _ hyp; simp [Matrix.single, Ne.symm hyp]
          · intro h; exact (h (Finset.mem_univ p)).elim
      have hab_ne : a e ≠ b e := ne_of_lt (hab e)
      have hbc_ne : b e ≠ c e := ne_of_lt (hbc e)
      have hac_ne : a e ≠ c e := ne_of_lt (lt_trans (hab e) (hbc e))
      have hae : a e ∈ e.1 := by rw [heq e]; simp
      have hbe : b e ∈ e.1 := by rw [heq e]; simp
      have hce : c e ∈ e.1 := by rw [heq e]; simp
      have eq_a0 := congrFun hBx (a e, 0)
      have eq_a1 := congrFun hBx (a e, 1)
      have eq_b0 := congrFun hBx (b e, 0)
      have eq_b1 := congrFun hBx (b e, 1)
      have eq_c0 := congrFun hBx (c e, 0)
      have eq_c1 := congrFun hBx (c e, 1)
      rw [hrow (a e) 0 hae, Fin.sum_univ_three] at eq_a0
      rw [hrow (a e) 1 hae, Fin.sum_univ_three] at eq_a1
      rw [hrow (b e) 0 hbe, Fin.sum_univ_three] at eq_b0
      rw [hrow (b e) 1 hbe, Fin.sum_univ_three] at eq_b1
      rw [hrow (c e) 0 hce, Fin.sum_univ_three] at eq_c0
      rw [hrow (c e) 1 hce, Fin.sum_univ_three] at eq_c1
      simp only [A, X, hmul_skew, matI2, matE01, matE10, Matrix.one_apply, Matrix.single,
        Matrix.of_apply, hab_ne, hab_ne.symm, hbc_ne, hbc_ne.symm, hac_ne, hac_ne.symm,
        ↓reduceIte, Fin.reduceEq, and_false, false_and, and_self, one_mul, zero_mul,
        add_zero, zero_add, sub_zero, zero_sub,
        Pi.zero_apply] at eq_a0 eq_a1 eq_b0 eq_b1 eq_c0 eq_c1
      have h_a1 : x (b e, 1) - x (c e, 0) = 0 := by linear_combination eq_a1
      have h_b0 : -x (a e, 0) + x (c e, 1) = 0 := by linear_combination eq_b0
      exact b3_block_eq_zero eq_a0 h_a1 h_b0 eq_b1 eq_c0 eq_c1
    rintro ⟨u, d⟩ hud
    have huM : u ∈ UM := (Finset.mem_product.mp hud).1
    rcases Finset.mem_biUnion.mp huM with ⟨e, heM, hue⟩
    change u ∈ e at hue
    have h0 := hzero_on ⟨e, heM⟩
    have heq_e : e = {a ⟨e, heM⟩, b ⟨e, heM⟩, c ⟨e, heM⟩} := heq ⟨e, heM⟩
    rw [heq_e] at hue
    simp only [Finset.mem_insert, Finset.mem_singleton] at hue
    rcases hue with rfl | rfl | rfl <;> fin_cases d <;> simp [h0]
  have hup := blowup_rank_le_mul_ncRank_of_mem A hAL X
  rw [Fintype.card_fin] at hup
  rw [hS_card] at hrank
  omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.shadowAltSpace_three_mul_packing_le_ncRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shadowAltSpace_three_mul_packing_le_ncRank

/-- Universal transversal-sliced upper bound `ncRank(L_∧(H; U \ C)) ≤ 2 * |C|`. -/
private lemma alt3TensorSpaceOutside_le_two_card {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (H : Uniform3Hypergraph U) (C : Finset U) (hC : H.IsTransversal C) :
    ncRank (alt3TensorSpaceOutside H K C) ≤ 2 * C.card := by
  let V : Submodule K (U → K) := coordSub (Finset.univ \ C)
  have himg_le : spaceImg (alt3TensorSpaceOutside H K C) V ≤ coordSub C := by
    rw [alt3TensorSpaceOutside, spaceImg_span]
    refine iSup₂_le fun f hf => ?_
    rcases hf with ⟨k, hk, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ i hi
    change (alt3Slice H K k *ᵥ x) i = 0
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ C
    · rw [hx j (by simp [hj]), mul_zero]
    · have hnot : ({i, j, k} : Finset U) ∉ H.edges := fun hedge => by
        rcases hC {i, j, k} hedge with ⟨u, hu⟩
        rw [Finset.mem_inter] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu.1 with rfl | rfl | rfl
        · exact hi hu.2
        · exact hj hu.2
        · exact hk hu.2
      simp [alt3Slice, hnot]
  have hle := ncRank_le_shrunkScore (alt3TensorSpaceOutside H K C) V
  have hV_fin : Module.finrank K V = Fintype.card U - C.card := by
    rw [finrank_coordSub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have himg_fin : Module.finrank K (spaceImg (alt3TensorSpaceOutside H K C) V) ≤ C.card := by
    rw [← finrank_coordSub (K := K) C]
    exact Submodule.finrank_mono himg_le
  have hC_le : C.card ≤ Fintype.card U := Finset.card_le_univ C
  unfold shrunkScore at hle
  rw [Module.finrank_pi, hV_fin] at hle
  omega

/-- **Theorem 4A.1(3)–(4) (`alt3Tensor_induced_packing_and_sliced_sandwich`):**
For EVERY 3-uniform hypergraph `H`, EVERY induced packing `M`, EVERY transversal `C`, and EVERY
field `K`: `3 * |M| ≤ ncRank(L_∧)` and `2 * |M_{≤2}(C)| ≤ ncRank(L_∧(H; U \ C)) ≤ 2 * |C|`. -/
theorem alt3Tensor_induced_packing_and_sliced_sandwich
    {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (H : Uniform3Hypergraph U) (M : Finset (Finset U)) (hM : H.IsInducedPacking M)
    (C : Finset U) (hC : H.IsTransversal C) :
    3 * M.card ≤ ncRank (alt3TensorSpace H K) ∧
    2 * (M.filter (fun e => (e ∩ C).card ≤ 2)).card ≤ ncRank (alt3TensorSpaceOutside H K C) ∧
    ncRank (alt3TensorSpaceOutside H K C) ≤ 2 * C.card := by
  let UM : Finset U := M.biUnion id
  have hind_eq : ∀ {e : Finset U}, e ∈ M → ∀ {k i j : U}, k ∈ e → i ∈ UM → j ∈ UM →
      ({i, j, k} : Finset U) ∈ H.edges → ({i, j, k} : Finset U) = e := by
    intro e heM k i j hke hiM hjM hedge
    have hsub : ({i, j, k} : Finset U) ⊆ UM := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hiM
      · exact hjM
      · exact Finset.mem_biUnion.mpr ⟨e, heM, hke⟩
    have hmemM : ({i, j, k} : Finset U) ∈ M := hM.2 _ hedge hsub
    by_contra hne
    exact Finset.disjoint_left.mp (hM.1.2 hmemM heM hne) (by simp) hke
  refine ⟨?_, ?_, alt3TensorSpaceOutside_le_two_card H C hC⟩
  · -- Part 1: `3 * |M| ≤ ncRank(L_∧)` via `d = 2` blowup `B_3`.
    have hord : ∀ e : {e // e ∈ M}, ∃ a b c : U, a < b ∧ b < c ∧ e.1 = {a, b, c} :=
      fun e => exists_ordered_triple_of_card_three (H.card_three e.1 (hM.1.1 e.2))
    choose a b c hab hbc heq using hord
    let ι := {e // e ∈ M} × Fin 3
    let A : ι → Matrix U U K := fun ⟨e, r⟩ =>
      match r with
      | ⟨0, _⟩ => alt3Slice H K (c e)
      | ⟨1, _⟩ => alt3Slice H K (a e)
      | ⟨2, _⟩ => alt3Slice H K (b e)
    let X : ι → Matrix (Fin 2) (Fin 2) K := fun ⟨_, r⟩ =>
      match r with
      | ⟨0, _⟩ => matI2 K
      | ⟨1, _⟩ => matE01 K
      | ⟨2, _⟩ => matE10 K
    have hAL : ∀ i : ι, (A i).mulVecLin ∈ alt3TensorSpace H K := by
      rintro ⟨e, r⟩
      fin_cases r <;> exact Submodule.subset_span ⟨_, rfl⟩
    let S : Finset (U × Fin 2) := UM ×ˢ Finset.univ
    have hUM_card : UM.card = 3 * M.card := by
      rw [Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => hM.1.2 h1 h2 hne)]
      calc ∑ e ∈ M, e.card = ∑ _e ∈ M, 3 :=
            Finset.sum_congr rfl fun e he => H.card_three e (hM.1.1 he)
        _ = 3 * M.card := by simp [mul_comm]
    have hS_card : S.card = 2 * (3 * M.card) := by
      rw [Finset.card_product, hUM_card, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hrank : S.card ≤ (blowupMat A X).rank := by
      refine card_le_rank_of_mulVec_inj_coordSub (blowupMat A X) S fun x hxSupp hBx => ?_
      have hx_out : ∀ j : U, j ∉ UM → ∀ d : Fin 2, x (j, d) = 0 := fun j hj d =>
        hxSupp (j, d) (by simp [S, hj])
      have hslice_on : ∀ (e : {e // e ∈ M}) (k u : U) (M2 : Matrix (Fin 2) (Fin 2) K) (d : Fin 2),
          k ∈ e.1 → u ∈ UM →
          ((alt3Slice H K k ⊗ₖ M2) *ᵥ x) (u, d) =
          if u ∈ e.1 then
            ∑ j ∈ e.1, (altSign u j k : K) * (M2 d 0 * x (j, 0) + M2 d 1 * x (j, 1))
          else 0 := by
        intro e k u M2 d hke huM
        change ∑ y : U × Fin 2, (alt3Slice H K k u y.1 * M2 d y.2) * x y = _
        rw [Fintype.sum_prod_type]
        have hsum_UM : ∀ j : U, j ∉ e.1 →
            ∑ d₂ : Fin 2, (alt3Slice H K k u j * M2 d d₂) * x (j, d₂) = 0 := by
          intro j hje
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          by_cases hjM : j ∈ UM
          · have hnot : ({u, j, k} : Finset U) ∉ H.edges := fun hedge =>
              hje (hind_eq e.2 hke huM hjM hedge ▸ by simp)
            simp [alt3Slice, hnot]
          · rw [hx_out j hjM d₂, mul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ e.1) (fun j _ hj => hsum_UM j hj)]
        split_ifs with hue
        · refine Finset.sum_congr rfl fun j hje => ?_
          rw [Fin.sum_univ_two]
          by_cases hdist : u = j ∨ j = k ∨ u = k
          · have hs0 : altSign u j k = 0 := by simp [altSign, hdist]
            simp [alt3Slice, hs0]
          · push Not at hdist
            have hcard3 : ({u, j, k} : Finset U).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hdist.1, hdist.2.2]),
                Finset.card_pair hdist.2.1]
            have hsub : ({u, j, k} : Finset U) ⊆ e.1 := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl <;> assumption
            have hset_eq : ({u, j, k} : Finset U) = e.1 :=
              Finset.eq_of_subset_of_card_le hsub (by rw [H.card_three e.1 (hM.1.1 e.2), hcard3])
            have hedge : ({u, j, k} : Finset U) ∈ H.edges := hset_eq ▸ hM.1.1 e.2
            simp only [alt3Slice, Matrix.of_apply, hedge, ↓reduceIte]
            ring
        · refine Finset.sum_eq_zero fun j hje => ?_
          refine Finset.sum_eq_zero fun d₂ _ => ?_
          have hjM : j ∈ UM := Finset.mem_biUnion.mpr ⟨e.1, e.2, hje⟩
          have hnot : ({u, j, k} : Finset U) ∉ H.edges := fun hedge =>
            hue (hind_eq e.2 hke huM hjM hedge ▸ by simp)
          simp [alt3Slice, hnot]
      have hzero_on : ∀ e : {e // e ∈ M},
          x (a e, 0) = 0 ∧ x (a e, 1) = 0 ∧ x (b e, 0) = 0 ∧ x (b e, 1) = 0 ∧
          x (c e, 0) = 0 ∧ x (c e, 1) = 0 := by
        intro e
        have hae : a e ∈ e.1 := by rw [heq e]; simp
        have hbe : b e ∈ e.1 := by rw [heq e]; simp
        have hce : c e ∈ e.1 := by rw [heq e]; simp
        have hrow : ∀ (u : U) (d : Fin 2), u ∈ e.1 →
            (blowupMat A X *ᵥ x) (u, d) =
            ∑ r : Fin 3, ((A (e, r) ⊗ₖ X (e, r)) *ᵥ x) (u, d) := by
          intro u d hue
          have huM : u ∈ UM := Finset.mem_biUnion.mpr ⟨e.1, e.2, hue⟩
          have h1 : (blowupMat A X *ᵥ x) (u, d) = ∑ i : ι, ((A i ⊗ₖ X i) *ᵥ x) (u, d) := by
            simp only [blowupMat, Matrix.sum_mulVec, Finset.sum_apply]
          rw [h1, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single e]
          · intro e' _ hne
            refine Finset.sum_eq_zero fun r _ => ?_
            have hunot : u ∉ e'.1 :=
              Finset.disjoint_left.mp (hM.1.2 e.2 e'.2 (fun h => hne (Subtype.ext h.symm))) hue
            have ha' : a e' ∈ e'.1 := by rw [heq e']; simp
            have hb' : b e' ∈ e'.1 := by rw [heq e']; simp
            have hc' : c e' ∈ e'.1 := by rw [heq e']; simp
            fin_cases r
            · rw [hslice_on e' (c e') u _ d hc' huM]; simp [hunot]
            · rw [hslice_on e' (a e') u _ d ha' huM]; simp [hunot]
            · rw [hslice_on e' (b e') u _ d hb' huM]; simp [hunot]
          · intro he_not; exact (he_not (Finset.mem_univ e)).elim
        have hab_ne : a e ≠ b e := ne_of_lt (hab e)
        have hbc_ne : b e ≠ c e := ne_of_lt (hbc e)
        have hac_ne : a e ≠ c e := ne_of_lt (lt_trans (hab e) (hbc e))
        have hs := altSign_of_lt (hab e) (hbc e)
        have hsum_e : ∀ (f : U → K), ∑ j ∈ e.1, f j = f (a e) + f (b e) + f (c e) := fun f => by
          rw [heq e, Finset.sum_insert (by simp [hab_ne, hac_ne]),
            Finset.sum_insert (by simp [hbc_ne]), Finset.sum_singleton, add_assoc]
        have eq_a0 := congrFun hBx (a e, 0)
        have eq_a1 := congrFun hBx (a e, 1)
        have eq_b0 := congrFun hBx (b e, 0)
        have eq_b1 := congrFun hBx (b e, 1)
        have eq_c0 := congrFun hBx (c e, 0)
        have eq_c1 := congrFun hBx (c e, 1)
        rw [hrow (a e) 0 hae, Fin.sum_univ_three] at eq_a0
        rw [hrow (a e) 1 hae, Fin.sum_univ_three] at eq_a1
        rw [hrow (b e) 0 hbe, Fin.sum_univ_three] at eq_b0
        rw [hrow (b e) 1 hbe, Fin.sum_univ_three] at eq_b1
        rw [hrow (c e) 0 hce, Fin.sum_univ_three] at eq_c0
        rw [hrow (c e) 1 hce, Fin.sum_univ_three] at eq_c1
        have haM : a e ∈ UM := Finset.mem_biUnion.mpr ⟨e.1, e.2, hae⟩
        have hbM : b e ∈ UM := Finset.mem_biUnion.mpr ⟨e.1, e.2, hbe⟩
        have hcM : c e ∈ UM := Finset.mem_biUnion.mpr ⟨e.1, e.2, hce⟩
        simp only [A, X, hslice_on e (c e) _ _ _ hce, hslice_on e (a e) _ _ _ hae,
          hslice_on e (b e) _ _ _ hbe, haM, hbM, hcM, hae, hbe, hce, ↓reduceIte, hsum_e,
          altSign_diag13, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2,
          matI2, matE01, matE10, Matrix.one_apply, Matrix.single, Matrix.of_apply, Fin.reduceEq,
          and_false, false_and, and_self, Pi.zero_apply] at eq_a0 eq_a1 eq_b0 eq_b1 eq_c0 eq_c1
        have h1 : x (b e, 0) = 0 := by
          simp only [altSign, true_or, or_true, ↓reduceIte, Int.cast_zero, Int.cast_one,
            Int.cast_neg, one_mul, neg_mul, zero_mul, neg_zero, add_zero, zero_add] at eq_a0
          exact eq_a0
        have h2 : x (b e, 1) - x (c e, 0) = 0 := by
          simp only [altSign, true_or, or_true, ↓reduceIte, Int.cast_zero, Int.cast_one,
            Int.cast_neg, one_mul, neg_mul, zero_mul, add_zero, zero_add] at eq_a1
          linear_combination eq_a1
        have h3 : -x (a e, 0) + x (c e, 1) = 0 := by
          simp only [altSign, true_or, or_true, ↓reduceIte, Int.cast_zero, Int.cast_one,
            Int.cast_neg, one_mul, neg_mul, zero_mul, add_zero, zero_add] at eq_b0
          linear_combination eq_b0
        have h4 : -x (a e, 1) = 0 := by
          simp only [altSign, true_or, or_true, ↓reduceIte, Int.cast_zero, Int.cast_one,
            Int.cast_neg, one_mul, neg_mul, zero_mul, add_zero, zero_add] at eq_b1
          exact eq_b1
        have h5 : -x (b e, 1) = 0 := by
          simp only [altSign, true_or, or_true, ↓reduceIte, Int.cast_zero, Int.cast_one,
            Int.cast_neg, one_mul, neg_mul, zero_mul, add_zero, zero_add] at eq_c0
          exact eq_c0
        have h6 : x (a e, 0) = 0 := by
          simp only [altSign, true_or, or_true, ↓reduceIte, Int.cast_zero, Int.cast_one,
            Int.cast_neg, one_mul, neg_mul, zero_mul, neg_zero, add_zero, zero_add] at eq_c1
          exact eq_c1
        exact b3_block_eq_zero h1 h2 h3 h4 h5 h6
      rintro ⟨u, d⟩ hud
      have huM : u ∈ UM := (Finset.mem_product.mp hud).1
      rcases Finset.mem_biUnion.mp huM with ⟨e, heM, hue⟩
      change u ∈ e at hue
      have h0 := hzero_on ⟨e, heM⟩
      have heq_e : e = {a ⟨e, heM⟩, b ⟨e, heM⟩, c ⟨e, heM⟩} := heq ⟨e, heM⟩
      rw [heq_e] at hue
      simp only [Finset.mem_insert, Finset.mem_singleton] at hue
      rcases hue with rfl | rfl | rfl <;> fin_cases d <;> simp [h0]
    have hup := blowup_rank_le_mul_ncRank_of_mem A hAL X
    rw [Fintype.card_fin] at hup
    rw [hS_card] at hrank
    omega
  · -- Part 2: `2 * |M_{≤2}(C)| ≤ ncRank(L_∧(H; U \ C))` via `d = 1` sum of slices outside `C`.
    let M' : Finset (Finset U) := M.filter (fun e => (e ∩ C).card ≤ 2)
    have hex_k : ∀ e : {e // e ∈ M'}, ∃ k : U, k ∈ e.1 ∧ k ∉ C := by
      intro ⟨e, he⟩
      have heM : e ∈ M := (Finset.mem_filter.mp he).1
      have hle2 : (e ∩ C).card ≤ 2 := (Finset.mem_filter.mp he).2
      have hcard3 : e.card = 3 := H.card_three e (hM.1.1 heM)
      have hpos : 0 < (e \ C).card := by
        have hsum := Finset.card_sdiff_add_card_inter e C
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      exact ⟨k, (Finset.mem_sdiff.mp hk).1, (Finset.mem_sdiff.mp hk).2⟩
    choose k hk_mem hk_notC using hex_k
    let A : Matrix U U K := ∑ e : {e // e ∈ M'}, alt3Slice H K (k e)
    have hA_mem : A.mulVecLin ∈ alt3TensorSpaceOutside H K C := by
      have hlin : A.mulVecLin = ∑ e : {e // e ∈ M'}, (alt3Slice H K (k e)).mulVecLin := by
        ext x i; simp [A]
      rw [hlin]
      exact Submodule.sum_mem _ fun e _ => Submodule.subset_span ⟨k e, hk_notC e, rfl⟩
    let S' : Finset U := (Finset.univ : Finset {e // e ∈ M'}).biUnion (fun e => e.1.erase (k e))
    have hS'_sub_UM : S' ⊆ UM := by
      intro u hu
      rcases Finset.mem_biUnion.mp hu with ⟨e, _, hue⟩
      exact Finset.mem_biUnion.mpr ⟨e.1, (Finset.mem_filter.mp e.2).1, Finset.mem_of_mem_erase hue⟩
    have hS'_card : S'.card = 2 * M'.card := by
      have hdisj : Set.PairwiseDisjoint
          (↑(Finset.univ : Finset {e // e ∈ M'}) : Set {e // e ∈ M'})
          (fun e => e.1.erase (k e)) := by
        intro e₁ _ e₂ _ hne
        have he1 : e₁.1 ∈ M := (Finset.mem_filter.mp e₁.2).1
        have he2 : e₂.1 ∈ M := (Finset.mem_filter.mp e₂.2).1
        exact (hM.1.2 he1 he2 (fun h => hne (Subtype.ext h))).mono
          (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      rw [Finset.card_biUnion hdisj]
      have h2 : ∀ e : {e // e ∈ M'}, (e.1.erase (k e)).card = 2 := fun e => by
        have h3 := H.card_three e.1 (hM.1.1 (Finset.mem_filter.mp e.2).1)
        rw [Finset.card_erase_of_mem (hk_mem e), h3]
      simp [h2, mul_comm]
    have hrank : S'.card ≤ A.rank := by
      refine card_le_rank_of_mulVec_inj_coordSub A S' fun x hxSupp hAx => ?_
      intro u huS'
      rcases Finset.mem_biUnion.mp huS' with ⟨e, _, hue_er⟩
      have heM : e.1 ∈ M := (Finset.mem_filter.mp e.2).1
      have hcard2 : (e.1.erase (k e)).card = 2 := by
        rw [Finset.card_erase_of_mem (hk_mem e), H.card_three e.1 (hM.1.1 heM)]
      have hcard1 : ((e.1.erase (k e)).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem hue_er, hcard2]
      obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard1
      have hv_in : v ∈ (e.1.erase (k e)).erase u := by rw [hv_eq]; exact Finset.mem_singleton_self v
      have hvu : v ≠ u := Finset.ne_of_mem_erase hv_in
      have hv_er : v ∈ e.1.erase (k e) := Finset.mem_of_mem_erase hv_in
      have hvk : v ≠ k e := Finset.ne_of_mem_erase hv_er
      have huk : u ≠ k e := Finset.ne_of_mem_erase hue_er
      have hvS' : v ∈ S' := Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e, hv_er⟩
      have hvM : v ∈ UM := hS'_sub_UM hvS'
      have hrow_v := congrFun hAx v
      simp only [A, Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply] at hrow_v
      have hsingle_e : ∀ e' : {e // e ∈ M'}, e' ≠ e → (alt3Slice H K (k e') *ᵥ x) v = 0 := by
        intro e' hne
        change ∑ j : U, alt3Slice H K (k e') v j * x j = 0
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hjS : j ∈ S'
        · have hjM : j ∈ UM := hS'_sub_UM hjS
          have hnot : ({v, j, k e'} : Finset U) ∉ H.edges := fun hedge => by
            have heq' := hind_eq (Finset.mem_filter.mp e'.2).1 (hk_mem e') hvM hjM hedge
            have hv_in_e' : v ∈ e'.1 := heq' ▸ by simp
            exact Finset.disjoint_left.mp
              (hM.1.2 heM (Finset.mem_filter.mp e'.2).1 (fun h => hne (Subtype.ext h.symm)))
              (Finset.mem_of_mem_erase hv_er) hv_in_e'
          simp [alt3Slice, hnot]
        · rw [hxSupp j hjS, mul_zero]
      rw [Finset.sum_eq_single e (fun e' _ hne => hsingle_e e' hne)
        (fun h => (h (Finset.mem_univ e)).elim)] at hrow_v
      change ∑ j : U, alt3Slice H K (k e) v j * x j = 0 at hrow_v
      have hsingle_u : ∀ j : U, j ≠ u → alt3Slice H K (k e) v j * x j = 0 := by
        intro j hju
        by_cases hjS : j ∈ S'
        · by_cases hjk : j = k e
          · subst hjk; simp [alt3Slice, altSign]
          · by_cases hjv : j = v
            · subst hjv; simp [alt3Slice, altSign]
            · have hnot : ({v, j, k e} : Finset U) ∉ H.edges := fun hedge => by
                have heq' := hind_eq heM (hk_mem e) hvM (hS'_sub_UM hjS) hedge
                have hj_in_e : j ∈ e.1 := heq' ▸ by simp
                have hj_er : j ∈ (e.1.erase (k e)).erase u :=
                  Finset.mem_erase.mpr ⟨hju, Finset.mem_erase.mpr ⟨hjk, hj_in_e⟩⟩
                rw [hv_eq, Finset.mem_singleton] at hj_er
                exact hjv hj_er
              simp [alt3Slice, hnot]
        · rw [hxSupp j hjS, mul_zero]
      rw [Finset.sum_eq_single u (fun j _ hju => hsingle_u j hju)
        (fun h => (h (Finset.mem_univ u)).elim)] at hrow_v
      have hcard_vuk : ({v, u, k e} : Finset U).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvu, hvk]), Finset.card_pair huk]
      have hsub_vuk : ({v, u, k e} : Finset U) ⊆ e.1 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_of_mem_erase hv_er
        · exact Finset.mem_of_mem_erase hue_er
        · exact hk_mem e
      have hvuk_eq : ({v, u, k e} : Finset U) = e.1 :=
        Finset.eq_of_subset_of_card_le hsub_vuk (by rw [H.card_three e.1 (hM.1.1 heM), hcard_vuk])
      have hvuk_edge : ({v, u, k e} : Finset U) ∈ H.edges := hvuk_eq ▸ hM.1.1 heM
      simp only [alt3Slice, Matrix.of_apply, hvuk_edge, ↓reduceIte] at hrow_v
      exact (mul_eq_zero.mp hrow_v).resolve_left (altSign_cast_ne_zero hvu huk hvk)
    rw [hS'_card] at hrank
    exact hrank.trans (finrank_range_le_ncRank hA_mem)

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.alt3Tensor_induced_packing_and_sliced_sandwich' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alt3Tensor_induced_packing_and_sliced_sandwich

private lemma triBook_mem_iff (m : ℕ) (t : Fin m) (x : Fin (2 * m + 1)) :
    x ∈ triBookEdge m t ↔ x.1 = 0 ∨ x.1 = 2 * t.1 + 1 ∨ x.1 = 2 * t.1 + 2 := by
  simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]

private lemma triBook_alt3_ncRank (K : Type*) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    ncRank (alt3TensorSpace (triBookHypergraph m) K) = 2 * m + 1 := by
  let H := triBookHypergraph m
  let z0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  let z1 : Fin (2 * m + 1) := ⟨1, by omega⟩
  let z2 : Fin (2 * m + 1) := ⟨2, by omega⟩
  have hmem_triBook : ∀ {i j k : Fin (2 * m + 1)},
      ({i, j, k} : Finset (Fin (2 * m + 1))) ∈ H.edges →
      ∃ t : Fin m, ({i, j, k} : Finset (Fin (2 * m + 1))) = triBookEdge m t := by
    intro i j k h; rcases Finset.mem_image.mp h with ⟨t, _, ht⟩; exact ⟨t, ht.symm⟩
  have hpair_edge : ∀ t : Fin m, triBookEdge m t ∈ H.edges := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  apply le_antisymm
  · have hdom := ncRank_le_finrank_dom (alt3TensorSpace H K)
    simpa [Module.finrank_pi, Fintype.card_fin] using hdom
  · let A : Fin 3 → Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K := fun r =>
      match r with
      | ⟨0, _⟩ => alt3Slice H K z0
      | ⟨1, _⟩ => alt3Slice H K z1
      | ⟨2, _⟩ => alt3Slice H K z2
    let X : Fin 3 → Matrix (Fin 2) (Fin 2) K := fun r =>
      match r with
      | ⟨0, _⟩ => matI2 K
      | ⟨1, _⟩ => matE01 K
      | ⟨2, _⟩ => matE10 K
    have hAL : ∀ r : Fin 3, (A r).mulVecLin ∈ alt3TensorSpace H K := by
      intro r; fin_cases r <;> exact Submodule.subset_span ⟨_, rfl⟩
    have hz_tri : ∀ a b c : Fin (2 * m + 1),
        ({a, b, c} : Finset (Fin (2 * m + 1))) = {z0, z1, z2} →
        ({a, b, c} : Finset (Fin (2 * m + 1))) ∈ H.edges := by
      intro a b c hset
      have h0 : ({z0, z1, z2} : Finset (Fin (2 * m + 1))) = triBookEdge m ⟨0, hm⟩ := rfl
      rw [hset, h0]; exact hpair_edge ⟨0, hm⟩
    have hlt01 : z0 < z1 := by simp [z0, z1, Fin.lt_def]
    have hlt12 : z1 < z2 := by simp [z1, z2, Fin.lt_def]
    have hs012 := altSign_of_lt hlt01 hlt12
    have hA1 : ∀ i j : Fin (2 * m + 1),
        alt3Slice H K z1 i j =
          if i = z2 ∧ j = z0 then 1 else if i = z0 ∧ j = z2 then -1 else 0 := by
      intro i j; unfold alt3Slice; simp only [Matrix.of_apply]
      by_cases h1 : i = z2 ∧ j = z0
      · rcases h1 with ⟨rfl, rfl⟩
        have hedge : ({z2, z0, z1} : Finset (Fin (2 * m + 1))) ∈ H.edges :=
          hz_tri z2 z0 z1 (by ext x; simp; tauto)
        simp [hedge, hs012.2.2.2.2.1]
      · by_cases h2 : i = z0 ∧ j = z2
        · rcases h2 with ⟨rfl, rfl⟩
          have hedge : ({z0, z2, z1} : Finset (Fin (2 * m + 1))) ∈ H.edges :=
            hz_tri z0 z2 z1 (by ext x; simp; tauto)
          simp [hedge, hs012.2.2.2.2.2, h1]
        · simp only [h1, h2, ↓reduceIte]
          split_ifs with hedge
          · obtain ⟨t, ht⟩ := hmem_triBook hedge
            have hz1_in : z1 ∈ triBookEdge m t := ht ▸ by simp
            have ht0 : t.1 = 0 := by rw [triBook_mem_iff] at hz1_in; dsimp [z1] at hz1_in; omega
            have hi_in : i ∈ triBookEdge m t := ht ▸ by simp
            have hj_in : j ∈ triBookEdge m t := ht ▸ by simp
            rw [triBook_mem_iff, ht0] at hi_in hj_in
            by_cases hdist : i = j ∨ j = z1 ∨ i = z1
            · simp [altSign, hdist]
            · push Not at hdist; exfalso
              have hi1 : i.1 ≠ 1 := fun h => hdist.2.2 (Fin.ext h)
              have hj1 : j.1 ≠ 1 := fun h => hdist.2.1 (Fin.ext h)
              have hij : i.1 ≠ j.1 := fun h => hdist.1 (Fin.ext h)
              have hcases : (i.1 = 2 ∧ j.1 = 0) ∨ (i.1 = 0 ∧ j.1 = 2) := by omega
              rcases hcases with ⟨hi2, hj0⟩ | ⟨hi0, hj2⟩
              · exact h1 ⟨Fin.ext hi2, Fin.ext hj0⟩
              · exact h2 ⟨Fin.ext hi0, Fin.ext hj2⟩
          · rfl
    have hA2 : ∀ i j : Fin (2 * m + 1),
        alt3Slice H K z2 i j =
          if i = z0 ∧ j = z1 then 1 else if i = z1 ∧ j = z0 then -1 else 0 := by
      intro i j; unfold alt3Slice; simp only [Matrix.of_apply]
      by_cases h1 : i = z0 ∧ j = z1
      · rcases h1 with ⟨rfl, rfl⟩
        have hedge : ({z0, z1, z2} : Finset (Fin (2 * m + 1))) ∈ H.edges := hz_tri z0 z1 z2 rfl
        simp [hedge, hs012.1]
      · by_cases h2 : i = z1 ∧ j = z0
        · rcases h2 with ⟨rfl, rfl⟩
          have hedge : ({z1, z0, z2} : Finset (Fin (2 * m + 1))) ∈ H.edges :=
            hz_tri z1 z0 z2 (by ext x; simp; tauto)
          simp [hedge, hs012.2.1, h1]
        · simp only [h1, h2, ↓reduceIte]
          split_ifs with hedge
          · obtain ⟨t, ht⟩ := hmem_triBook hedge
            have hz2_in : z2 ∈ triBookEdge m t := ht ▸ by simp
            have ht0 : t.1 = 0 := by rw [triBook_mem_iff] at hz2_in; dsimp [z2] at hz2_in; omega
            have hi_in : i ∈ triBookEdge m t := ht ▸ by simp
            have hj_in : j ∈ triBookEdge m t := ht ▸ by simp
            rw [triBook_mem_iff, ht0] at hi_in hj_in
            by_cases hdist : i = j ∨ j = z2 ∨ i = z2
            · simp [altSign, hdist]
            · push Not at hdist; exfalso
              have hi2 : i.1 ≠ 2 := fun h => hdist.2.2 (Fin.ext h)
              have hj2 : j.1 ≠ 2 := fun h => hdist.2.1 (Fin.ext h)
              have hij : i.1 ≠ j.1 := fun h => hdist.1 (Fin.ext h)
              have hcases : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by omega
              rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
              · exact h1 ⟨Fin.ext hi0, Fin.ext hj1⟩
              · exact h2 ⟨Fin.ext hi1, Fin.ext hj0⟩
          · rfl
    have hA0 : ∀ (t : Fin m) (j : Fin (2 * m + 1)),
        alt3Slice H K z0 ⟨2 * t.1 + 1, by omega⟩ j =
          (if j = ⟨2 * t.1 + 2, by omega⟩ then 1 else 0) ∧
        alt3Slice H K z0 ⟨2 * t.1 + 2, by omega⟩ j =
          (if j = ⟨2 * t.1 + 1, by omega⟩ then -1 else 0) := by
      intro t j
      let u1 : Fin (2 * m + 1) := ⟨2 * t.1 + 1, by omega⟩
      let u2 : Fin (2 * m + 1) := ⟨2 * t.1 + 2, by omega⟩
      have hlt_u01 : z0 < u1 := by simp [z0, u1, Fin.lt_def]
      have hlt_u12 : u1 < u2 := by simp [u1, u2, Fin.lt_def]
      have hs := altSign_of_lt hlt_u01 hlt_u12
      constructor
      · change alt3Slice H K z0 u1 j = if j = u2 then 1 else 0
        unfold alt3Slice; simp only [Matrix.of_apply]
        by_cases hj : j = u2
        · subst hj
          have hset : ({u1, u2, z0} : Finset (Fin (2 * m + 1))) = triBookEdge m t := by
            ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
            change x = u1 ∨ x = u2 ∨ x = z0 ↔ x = z0 ∨ x = u1 ∨ x = u2; tauto
          have hedge : ({u1, u2, z0} : Finset (Fin (2 * m + 1))) ∈ H.edges := hset ▸ hpair_edge t
          simp [hedge, hs.2.2.1]
        · simp only [hj, ↓reduceIte]
          split_ifs with hedge
          · obtain ⟨t', ht'⟩ := hmem_triBook hedge
            have hu1_in : u1 ∈ triBookEdge m t' := ht' ▸ by simp
            rw [triBook_mem_iff] at hu1_in
            have htt' : t'.1 = t.1 := by dsimp [u1] at hu1_in; omega
            have hj_in : j ∈ triBookEdge m t' := ht' ▸ by simp
            rw [triBook_mem_iff, htt'] at hj_in
            by_cases hdist : u1 = j ∨ j = z0 ∨ u1 = z0
            · simp [altSign, hdist]
            · push Not at hdist; exfalso
              have hj0 : j.1 ≠ 0 := fun h => hdist.2.1 (Fin.ext h)
              have hj1 : j.1 ≠ 2 * t.1 + 1 := fun h => hdist.1 (Fin.ext h.symm)
              have hj2 : j.1 ≠ 2 * t.1 + 2 := fun h => hj (Fin.ext h)
              omega
          · rfl
      · change alt3Slice H K z0 u2 j = if j = u1 then -1 else 0
        unfold alt3Slice; simp only [Matrix.of_apply]
        by_cases hj : j = u1
        · subst hj
          have hset : ({u2, u1, z0} : Finset (Fin (2 * m + 1))) = triBookEdge m t := by
            ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
            change x = u2 ∨ x = u1 ∨ x = z0 ↔ x = z0 ∨ x = u1 ∨ x = u2; tauto
          have hedge : ({u2, u1, z0} : Finset (Fin (2 * m + 1))) ∈ H.edges := hset ▸ hpair_edge t
          simp [hedge, hs.2.2.2.1]
        · simp only [hj, ↓reduceIte]
          split_ifs with hedge
          · obtain ⟨t', ht'⟩ := hmem_triBook hedge
            have hu2_in : u2 ∈ triBookEdge m t' := ht' ▸ by simp
            rw [triBook_mem_iff] at hu2_in
            have htt' : t'.1 = t.1 := by dsimp [u2] at hu2_in; omega
            have hj_in : j ∈ triBookEdge m t' := ht' ▸ by simp
            rw [triBook_mem_iff, htt'] at hj_in
            by_cases hdist : u2 = j ∨ j = z0 ∨ u2 = z0
            · simp [altSign, hdist]
            · push Not at hdist; exfalso
              have hj0 : j.1 ≠ 0 := fun h => hdist.2.1 (Fin.ext h)
              have hj2 : j.1 ≠ 2 * t.1 + 2 := fun h => hdist.1 (Fin.ext h.symm)
              have hj1 : j.1 ≠ 2 * t.1 + 1 := fun h => hj (Fin.ext h)
              omega
          · rfl
    have hA0_z0 : ∀ j : Fin (2 * m + 1), alt3Slice H K z0 z0 j = 0 := fun j => by
      simp [alt3Slice, altSign_diag13]
    have hrank : (Finset.univ : Finset (Fin (2 * m + 1) × Fin 2)).card ≤ (blowupMat A X).rank := by
      refine card_le_rank_of_mulVec_inj_coordSub (blowupMat A X) Finset.univ fun x _ hBx => ?_
      have hrow_eval : ∀ (i : Fin (2 * m + 1)) (d : Fin 2),
          (∑ j : Fin (2 * m + 1), alt3Slice H K z0 i j * x (j, d)) +
          (if d = 0 then ∑ j : Fin (2 * m + 1), alt3Slice H K z1 i j * x (j, 1) else 0) +
          (if d = 1 then ∑ j : Fin (2 * m + 1), alt3Slice H K z2 i j * x (j, 0) else 0) = 0 := by
        intro i d
        have h := congrFun hBx (i, d)
        simp only [blowupMat, Fin.sum_univ_three, Matrix.add_mulVec, Pi.add_apply,
          Pi.zero_apply] at h
        have hkron : ∀ (M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K)
            (N : Matrix (Fin 2) (Fin 2) K),
            ((M ⊗ₖ N) *ᵥ x) (i, d) =
            ∑ j : Fin (2 * m + 1), M i j * (N d 0 * x (j, 0) + N d 1 * x (j, 1)) := by
          intro M N
          change ∑ y : Fin (2 * m + 1) × Fin 2, (M i y.1 * N d y.2) * x y = _
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fin.sum_univ_two]; ring
        change ((alt3Slice H K z0 ⊗ₖ matI2 K) *ᵥ x) (i, d) +
          ((alt3Slice H K z1 ⊗ₖ matE01 K) *ᵥ x) (i, d) +
          ((alt3Slice H K z2 ⊗ₖ matE10 K) *ᵥ x) (i, d) = 0 at h
        rw [hkron, hkron, hkron] at h
        fin_cases d
        · simp only [matI2, matE01, matE10, Matrix.one_apply, Matrix.single, Matrix.of_apply,
            Fin.zero_eta, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, one_mul,
            zero_mul, add_zero, zero_add, mul_zero, Finset.sum_const_zero] at h ⊢
          exact h
        · simp only [matI2, matE01, matE10, Matrix.one_apply, Matrix.single, Matrix.of_apply,
            Fin.mk_one, Fin.reduceEq, ↓reduceIte, and_self, and_false, false_and, one_mul,
            zero_mul, add_zero, zero_add, mul_zero, Finset.sum_const_zero] at h ⊢
          exact h
      have h10 := hrow_eval z1 0
      have h11 := hrow_eval z1 1
      have h20 := hrow_eval z2 0
      have h21 := hrow_eval z2 1
      have h00 := hrow_eval z0 0
      have h01 := hrow_eval z0 1
      have hA0_z1 : ∀ j, alt3Slice H K z0 z1 j = if j = z2 then 1 else 0 := fun j =>
        (hA0 ⟨0, hm⟩ j).1
      have hA0_z2 : ∀ j, alt3Slice H K z0 z2 j = if j = z1 then -1 else 0 := fun j =>
        (hA0 ⟨0, hm⟩ j).2
      have hz01 : z0 ≠ z1 := ne_of_lt hlt01
      have hz02 : z0 ≠ z2 := ne_of_lt (lt_trans hlt01 hlt12)
      have hz12 : z1 ≠ z2 := ne_of_lt hlt12
      simp_rw [hA0_z0, hA0_z1, hA0_z2, hA1, hA2] at h10 h11 h20 h21 h00 h01
      simp only [↓reduceIte, Fin.reduceEq, hz01, hz01.symm, hz02, hz02.symm, hz12, hz12.symm,
        false_and, true_and, ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, Finset.sum_const_zero, add_zero, zero_add] at h10 h11 h20 h21 h00 h01
      have hx10 : x (z1, 0) = 0 := h01
      have hx11 : x (z1, 1) = 0 := neg_eq_zero.mp h21
      have hx20 : x (z2, 0) = 0 := h10
      have hx21 : x (z2, 1) = 0 := neg_eq_zero.mp h00
      have hx00 : x (z0, 0) = 0 := by linear_combination -h11 + hx21
      have hx01 : x (z0, 1) = 0 := by linear_combination h20 + hx10
      rintro ⟨i, d⟩ _
      by_cases hi0 : i.1 = 0
      · have hi : i = z0 := Fin.ext hi0
        subst hi; fin_cases d <;> first | exact hx00 | exact hx01
      · by_cases hi_odd : i.1 % 2 = 1
        · let t : Fin m := ⟨(i.1 - 1) / 2, by omega⟩
          have hi_eq : i = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          by_cases ht0 : t.1 = 0
          · have hi1 : i = z1 := Fin.ext (by dsimp [z1]; rw [hi_eq]; simp [ht0])
            subst hi1; fin_cases d <;> first | exact hx10 | exact hx11
          · have hev := hrow_eval ⟨2 * t.1 + 2, by omega⟩ d
            have hne2_z0 : (⟨2 * t.1 + 2, by omega⟩ : Fin (2 * m + 1)) ≠ z0 := by
              simp [z0, Fin.ext_iff]
            have hne2_z1 : (⟨2 * t.1 + 2, by omega⟩ : Fin (2 * m + 1)) ≠ z1 := by
              simp [z1, Fin.ext_iff]
            have hne2_z2 : (⟨2 * t.1 + 2, by omega⟩ : Fin (2 * m + 1)) ≠ z2 := by
              simp [z2, Fin.ext_iff]; omega
            have hA0_row := fun j => (hA0 t j).2
            simp_rw [hA0_row, hA1, hA2] at hev
            simp only [hne2_z0, hne2_z1, hne2_z2, false_and, ↓reduceIte, zero_mul,
              Finset.sum_const_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, add_zero, ite_self] at hev
            rw [hi_eq]
            exact neg_eq_zero.mp hev
        · let t : Fin m := ⟨(i.1 - 2) / 2, by omega⟩
          have hi_eq : i = ⟨2 * t.1 + 2, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          by_cases ht0 : t.1 = 0
          · have hi2 : i = z2 := Fin.ext (by dsimp [z2]; rw [hi_eq]; simp [ht0])
            subst hi2; fin_cases d <;> first | exact hx20 | exact hx21
          · have hev := hrow_eval ⟨2 * t.1 + 1, by omega⟩ d
            have hne1_z0 : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ z0 := by
              simp [z0, Fin.ext_iff]
            have hne1_z1 : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ z1 := by
              simp [z1, Fin.ext_iff]; omega
            have hne1_z2 : (⟨2 * t.1 + 1, by omega⟩ : Fin (2 * m + 1)) ≠ z2 := by
              simp [z2, Fin.ext_iff]
            have hA0_row := fun j => (hA0 t j).1
            simp_rw [hA0_row, hA1, hA2] at hev
            simp only [hne1_z0, hne1_z1, hne1_z2, false_and, ↓reduceIte, zero_mul,
              Finset.sum_const_zero, ite_mul, one_mul, Finset.sum_ite_eq',
              Finset.mem_univ, add_zero, ite_self] at hev
            rw [hi_eq]
            exact hev
    have hup := blowup_rank_le_mul_ncRank_of_mem A hAL X
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hrank
    rw [Fintype.card_fin] at hup
    change 2 * m + 1 ≤ ncRank (alt3TensorSpace H K)
    omega

private lemma triBook_lovaszGen_eval (K : Type*) [Field K] (m : ℕ) (t : Fin m)
    (i j : Fin (2 * m + 1)) :
    lovaszGen (K := K) (triBookEdge m t) i j =
      if (i.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨ (i.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨
         (i.1 = 2 * t.1 + 2 ∧ j.1 = 0) then 1
      else if (i.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨ (i.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨
              (i.1 = 0 ∧ j.1 = 2 * t.1 + 2) then -1
      else 0 := by
  let z0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  let u1 : Fin (2 * m + 1) := ⟨2 * t.1 + 1, by omega⟩
  let u2 : Fin (2 * m + 1) := ⟨2 * t.1 + 2, by omega⟩
  have hlt01 : z0 < u1 := by simp [z0, u1, Fin.lt_def]
  have hlt12 : u1 < u2 := by simp [u1, u2, Fin.lt_def]
  have hlt02 : z0 < u2 := lt_trans hlt01 hlt12
  have hne01 : z0 ≠ u1 := ne_of_lt hlt01
  have hne12 : u1 ≠ u2 := ne_of_lt hlt12
  have hne02 : z0 ≠ u2 := ne_of_lt hlt02
  have hs := altSign_of_lt hlt01 hlt12
  have hmin_eq : ∀ (a b c : Fin (2 * m + 1)),
      triBookEdge m t = {a, b, c} → a ≠ b → b ≠ c → a ≠ c →
      lovaszGen (K := K) (triBookEdge m t) a b = (altSign a b c : K) := by
    intro a b c hset hab hbc hac
    have ha : a ∈ triBookEdge m t := by rw [hset]; simp
    have hb : b ∈ triBookEdge m t := by rw [hset]; simp
    have hfilt : (triBookEdge m t).filter (fun x => x ≠ a ∧ x ≠ b) = {c} := by
      ext x
      rw [hset]
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, h1, h2⟩
        · exact (h1 rfl).elim
        · exact (h2 rfl).elim
        · rfl
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hac.symm, hbc.symm⟩
    unfold lovaszGen
    simp only [Matrix.of_apply, ha, hb, hab, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    have hne_s : ((triBookEdge m t).filter (fun x => x ≠ a ∧ x ≠ b)).Nonempty := by
      rw [hfilt]; exact Finset.singleton_nonempty c
    simp only [hne_s, ↓reduceDIte]
    have hmc : ((triBookEdge m t).filter (fun x => x ≠ a ∧ x ≠ b)).min' hne_s = c := by
      have hm : ((triBookEdge m t).filter (fun x => x ≠ a ∧ x ≠ b)).min' hne_s ∈
          ({c} : Finset _) :=
        hfilt ▸ Finset.min'_mem _ hne_s
      exact Finset.mem_singleton.mp hm
    rw [hmc]
  by_cases hmem : i ∈ triBookEdge m t ∧ j ∈ triBookEdge m t ∧ i ≠ j
  · rcases hmem with ⟨hi, hj, hij⟩
    have hi' : i = z0 ∨ i = u1 ∨ i = u2 := by
      simpa only [triBookEdge, Finset.mem_insert, Finset.mem_singleton] using hi
    have hj' : j = z0 ∨ j = u1 ∨ j = u2 := by
      simpa only [triBookEdge, Finset.mem_insert, Finset.mem_singleton] using hj
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · exact (hij rfl).elim
    · rw [hmin_eq z0 u1 u2 rfl hne01 hne12 hne02, hs.1, Int.cast_one]
      have hpos : (z0.1 = 0 ∧ u1.1 = 2 * t.1 + 1) ∨ (z0.1 = 2 * t.1 + 1 ∧ u1.1 = 2 * t.1 + 2) ∨
          (z0.1 = 2 * t.1 + 2 ∧ u1.1 = 0) := Or.inl ⟨rfl, rfl⟩
      simp only [hpos, ↓reduceIte]
    · have hset : triBookEdge m t = {z0, u2, u1} := by
        ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change x = z0 ∨ x = u1 ∨ x = u2 ↔ x = z0 ∨ x = u2 ∨ x = u1; tauto
      rw [hmin_eq z0 u2 u1 hset hne02 hne12.symm hne01, hs.2.2.2.2.2, Int.cast_neg, Int.cast_one]
      have h1 : ¬ ((z0.1 = 0 ∧ u2.1 = 2 * t.1 + 1) ∨ (z0.1 = 2 * t.1 + 1 ∧ u2.1 = 2 * t.1 + 2) ∨
          (z0.1 = 2 * t.1 + 2 ∧ u2.1 = 0)) := by dsimp [z0, u2]; omega
      have h2 : (z0.1 = 2 * t.1 + 1 ∧ u2.1 = 0) ∨ (z0.1 = 2 * t.1 + 2 ∧ u2.1 = 2 * t.1 + 1) ∨
          (z0.1 = 0 ∧ u2.1 = 2 * t.1 + 2) := Or.inr (Or.inr ⟨rfl, rfl⟩)
      simp only [h1, h2, ↓reduceIte]
    · have hset : triBookEdge m t = {u1, z0, u2} := by
        ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change x = z0 ∨ x = u1 ∨ x = u2 ↔ x = u1 ∨ x = z0 ∨ x = u2; tauto
      rw [hmin_eq u1 z0 u2 hset hne01.symm hne02 hne12, hs.2.1, Int.cast_neg, Int.cast_one]
      have h1 : ¬ ((u1.1 = 0 ∧ z0.1 = 2 * t.1 + 1) ∨ (u1.1 = 2 * t.1 + 1 ∧ z0.1 = 2 * t.1 + 2) ∨
          (u1.1 = 2 * t.1 + 2 ∧ z0.1 = 0)) := by dsimp [z0, u1]; omega
      have h2 : (u1.1 = 2 * t.1 + 1 ∧ z0.1 = 0) ∨ (u1.1 = 2 * t.1 + 2 ∧ z0.1 = 2 * t.1 + 1) ∨
          (u1.1 = 0 ∧ z0.1 = 2 * t.1 + 2) := Or.inl ⟨rfl, rfl⟩
      simp only [h1, h2, ↓reduceIte]
    · exact (hij rfl).elim
    · have hset : triBookEdge m t = {u1, u2, z0} := by
        ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change x = z0 ∨ x = u1 ∨ x = u2 ↔ x = u1 ∨ x = u2 ∨ x = z0; tauto
      rw [hmin_eq u1 u2 z0 hset hne12 hne02.symm hne01.symm, hs.2.2.1, Int.cast_one]
      have hpos : (u1.1 = 0 ∧ u2.1 = 2 * t.1 + 1) ∨ (u1.1 = 2 * t.1 + 1 ∧ u2.1 = 2 * t.1 + 2) ∨
          (u1.1 = 2 * t.1 + 2 ∧ u2.1 = 0) := Or.inr (Or.inl ⟨rfl, rfl⟩)
      simp only [hpos, ↓reduceIte]
    · have hset : triBookEdge m t = {u2, z0, u1} := by
        ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change x = z0 ∨ x = u1 ∨ x = u2 ↔ x = u2 ∨ x = z0 ∨ x = u1; tauto
      rw [hmin_eq u2 z0 u1 hset hne02.symm hne01 hne12.symm, hs.2.2.2.2.1, Int.cast_one]
      have hpos : (u2.1 = 0 ∧ z0.1 = 2 * t.1 + 1) ∨ (u2.1 = 2 * t.1 + 1 ∧ z0.1 = 2 * t.1 + 2) ∨
          (u2.1 = 2 * t.1 + 2 ∧ z0.1 = 0) := Or.inr (Or.inr ⟨rfl, rfl⟩)
      simp only [hpos, ↓reduceIte]
    · have hset : triBookEdge m t = {u2, u1, z0} := by
        ext x; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change x = z0 ∨ x = u1 ∨ x = u2 ↔ x = u2 ∨ x = u1 ∨ x = z0; tauto
      rw [hmin_eq u2 u1 z0 hset hne12.symm hne01.symm hne02.symm, hs.2.2.2.1,
        Int.cast_neg, Int.cast_one]
      have h1 : ¬ ((u2.1 = 0 ∧ u1.1 = 2 * t.1 + 1) ∨ (u2.1 = 2 * t.1 + 1 ∧ u1.1 = 2 * t.1 + 2) ∨
          (u2.1 = 2 * t.1 + 2 ∧ u1.1 = 0)) := by dsimp [u1, u2]; omega
      have h2 : (u2.1 = 2 * t.1 + 1 ∧ u1.1 = 0) ∨ (u2.1 = 2 * t.1 + 2 ∧ u1.1 = 2 * t.1 + 1) ∨
          (u2.1 = 0 ∧ u1.1 = 2 * t.1 + 2) := Or.inr (Or.inl ⟨rfl, rfl⟩)
      simp only [h1, h2, ↓reduceIte]
    · exact (hij rfl).elim
  · have h0 : lovaszGen (K := K) (triBookEdge m t) i j = 0 := by unfold lovaszGen; simp [hmem]
    rw [h0]
    have hnot1 : ¬ ((i.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨ (i.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨
        (i.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
        exact hmem ⟨(triBook_mem_iff m t i).mpr (by omega),
          (triBook_mem_iff m t j).mpr (by omega), fun heq => by have := congrArg Fin.val heq; omega⟩
    have hnot2 : ¬ ((i.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨ (i.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨
        (i.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
      rintro (⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩) <;>
        exact hmem ⟨(triBook_mem_iff m t i).mpr (by omega),
          (triBook_mem_iff m t j).mpr (by omega), fun heq => by have := congrArg Fin.val heq; omega⟩
    simp only [hnot1, hnot2, ↓reduceIte]

private lemma triBook_lovasz_ncRank (K : Type*) [Field K] (m : ℕ) :
    ncRank (lovaszPackSpace (triBookHypergraph m) K) = 2 * m := by
  let H := triBookHypergraph m
  let z0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  have hpair_edge : ∀ t : Fin m, triBookEdge m t ∈ H.edges := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  apply le_antisymm
  · let v1 : Fin (2 * m + 1) → K := fun _ => 1
    have hv1_ne : v1 ≠ 0 := fun h => one_ne_zero (congrFun h z0)
    let V : Submodule K (Fin (2 * m + 1) → K) := Submodule.span K ({v1} : Set _)
    have hdimV : Module.finrank K V = 1 := finrank_span_singleton hv1_ne
    have himg : spaceImg (lovaszPackSpace H K) V = ⊥ := by
      rw [lovaszPackSpace, spaceImg_span, Submodule.eq_bot_iff]
      intro y hy
      have hle : (⨆ f ∈ (fun e => (lovaszGen (K := K) e).mulVecLin) '' (H.edges : Set _),
          V.map f) ≤ ⊥ := by
        refine iSup₂_le fun f hf => ?_
        rcases hf with ⟨e, he, rfl⟩
        rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
        rintro _ ⟨x, hx, rfl⟩
        change x ∈ Submodule.span K ({v1} : Set _) at hx
        rw [Submodule.mem_span_singleton] at hx
        rcases hx with ⟨c, rfl⟩
        rw [Submodule.mem_bot, LinearMap.map_smul]
        suffices h0 : lovaszGen (K := K) (triBookEdge m t) *ᵥ v1 = 0 by
          change c • (lovaszGen (K := K) (triBookEdge m t) *ᵥ v1) = 0
          rw [h0, smul_zero]
        ext i
        change ∑ j : Fin (2 * m + 1), lovaszGen (K := K) (triBookEdge m t) i j * 1 = 0
        simp_rw [mul_one, triBook_lovaszGen_eval K m t]
        let u1 : Fin (2 * m + 1) := ⟨2 * t.1 + 1, by omega⟩
        let u2 : Fin (2 * m + 1) := ⟨2 * t.1 + 2, by omega⟩
        have hne01 : z0 ≠ u1 := by simp [z0, u1, Fin.ext_iff]
        have hne12 : u1 ≠ u2 := by simp [u1, u2, Fin.ext_iff]
        have hne02 : z0 ≠ u2 := by simp [z0, u2, Fin.ext_iff]
        by_cases hi0 : i.1 = 0
        · rw [Finset.sum_eq_add u1 u2 hne12
            (fun j _ ⟨hj1, hj2⟩ => by
              have h1 : j.1 ≠ 2 * t.1 + 1 := fun h => hj1 (Fin.ext h)
              have h2 : j.1 ≠ 2 * t.1 + 2 := fun h => hj2 (Fin.ext h)
              have ha : ¬ ((i.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨
                  (i.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
                omega
              have hb : ¬ ((i.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨
                  (i.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
                omega
              simp only [ha, hb, ↓reduceIte])
            (fun h => (h (Finset.mem_univ u1)).elim)
            (fun h => (h (Finset.mem_univ u2)).elim)]
          have h1 : (i.1 = 0 ∧ u1.1 = 2 * t.1 + 1) ∨ (i.1 = 2 * t.1 + 1 ∧ u1.1 = 2 * t.1 + 2) ∨
              (i.1 = 2 * t.1 + 2 ∧ u1.1 = 0) := Or.inl ⟨hi0, rfl⟩
          have h2a : ¬ ((i.1 = 0 ∧ u2.1 = 2 * t.1 + 1) ∨
              (i.1 = 2 * t.1 + 1 ∧ u2.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ u2.1 = 0)) := by
            dsimp [u2]; omega
          have h2b : (i.1 = 2 * t.1 + 1 ∧ u2.1 = 0) ∨
              (i.1 = 2 * t.1 + 2 ∧ u2.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ u2.1 = 2 * t.1 + 2) :=
            Or.inr (Or.inr ⟨hi0, rfl⟩)
          simp only [h1, h2a, h2b, ↓reduceIte, add_neg_cancel]
        · by_cases hi1 : i.1 = 2 * t.1 + 1
          · rw [Finset.sum_eq_add u2 z0 hne02.symm
              (fun j _ ⟨hj2, hj0⟩ => by
                have h2 : j.1 ≠ 2 * t.1 + 2 := fun h => hj2 (Fin.ext h)
                have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
                have ha : ¬ ((i.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨
                    (i.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
                  omega
                have hb : ¬ ((i.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨
                    (i.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
                  omega
                simp only [ha, hb, ↓reduceIte])
              (fun h => (h (Finset.mem_univ u2)).elim)
              (fun h => (h (Finset.mem_univ z0)).elim)]
            have h1 : (i.1 = 0 ∧ u2.1 = 2 * t.1 + 1) ∨ (i.1 = 2 * t.1 + 1 ∧ u2.1 = 2 * t.1 + 2) ∨
                (i.1 = 2 * t.1 + 2 ∧ u2.1 = 0) := Or.inr (Or.inl ⟨hi1, rfl⟩)
            have h2a : ¬ ((i.1 = 0 ∧ z0.1 = 2 * t.1 + 1) ∨
                (i.1 = 2 * t.1 + 1 ∧ z0.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ z0.1 = 0)) := by
              dsimp [z0]; omega
            have h2b : (i.1 = 2 * t.1 + 1 ∧ z0.1 = 0) ∨
                (i.1 = 2 * t.1 + 2 ∧ z0.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ z0.1 = 2 * t.1 + 2) :=
              Or.inl ⟨hi1, rfl⟩
            simp only [h1, h2a, h2b, ↓reduceIte, add_neg_cancel]
          · by_cases hi2 : i.1 = 2 * t.1 + 2
            · rw [Finset.sum_eq_add z0 u1 hne01
                (fun j _ ⟨hj0, hj1⟩ => by
                  have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
                  have h1 : j.1 ≠ 2 * t.1 + 1 := fun h => hj1 (Fin.ext h)
                  have ha : ¬ ((i.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨
                      (i.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
                    omega
                  have hb : ¬ ((i.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨
                      (i.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
                    omega
                  simp only [ha, hb, ↓reduceIte])
                (fun h => (h (Finset.mem_univ z0)).elim)
                (fun h => (h (Finset.mem_univ u1)).elim)]
              have h1 : (i.1 = 0 ∧ z0.1 = 2 * t.1 + 1) ∨ (i.1 = 2 * t.1 + 1 ∧ z0.1 = 2 * t.1 + 2) ∨
                  (i.1 = 2 * t.1 + 2 ∧ z0.1 = 0) := Or.inr (Or.inr ⟨hi2, rfl⟩)
              have h2a : ¬ ((i.1 = 0 ∧ u1.1 = 2 * t.1 + 1) ∨
                  (i.1 = 2 * t.1 + 1 ∧ u1.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ u1.1 = 0)) := by
                dsimp [u1]; omega
              have h2b : (i.1 = 2 * t.1 + 1 ∧ u1.1 = 0) ∨
                  (i.1 = 2 * t.1 + 2 ∧ u1.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ u1.1 = 2 * t.1 + 2) :=
                Or.inr (Or.inl ⟨hi2, rfl⟩)
              simp only [h1, h2a, h2b, ↓reduceIte, add_neg_cancel]
            · refine Finset.sum_eq_zero fun j _ => ?_
              have ha : ¬ ((i.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨
                  (i.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨ (i.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
                omega
              have hb : ¬ ((i.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨
                  (i.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨ (i.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
                omega
              simp only [ha, hb, ↓reduceIte]
      exact hle hy
    have hle := ncRank_le_shrunkScore (lovaszPackSpace H K) V
    unfold shrunkScore at hle
    rw [Module.finrank_pi, Fintype.card_fin, hdimV, himg, finrank_bot] at hle
    change ncRank (lovaszPackSpace H K) ≤ 2 * m
    omega
  · let A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) K :=
      ∑ t : Fin m, lovaszGen (K := K) (triBookEdge m t)
    have hA_mem : A.mulVecLin ∈ lovaszPackSpace H K := by
      have hlin : A.mulVecLin = ∑ t : Fin m, (lovaszGen (K := K) (triBookEdge m t)).mulVecLin := by
        ext x i; simp [A]
      rw [hlin]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.subset_span ⟨triBookEdge m t, hpair_edge t, rfl⟩
    let S : Finset (Fin (2 * m + 1)) := Finset.univ.erase z0
    have hS_card : S.card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
      omega
    have hrank : S.card ≤ A.rank := by
      refine card_le_rank_of_mulVec_inj_coordSub A S fun x hxSupp hAx => ?_
      have hx0 : x z0 = 0 := hxSupp z0 (by simp [S])
      intro i hiS
      have hi_ne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hiS).1 (Fin.ext h)
      by_cases hi_odd : i.1 % 2 = 1
      · let t : Fin m := ⟨(i.1 - 1) / 2, by omega⟩
        have hi_eq : i = ⟨2 * t.1 + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        let u1 : Fin (2 * m + 1) := ⟨2 * t.1 + 1, by omega⟩
        let u2 : Fin (2 * m + 1) := ⟨2 * t.1 + 2, by omega⟩
        have hrow := congrFun hAx u2
        simp only [A, Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply] at hrow
        have hsingle_t : ∀ t' : Fin m, t' ≠ t →
            (lovaszGen (K := K) (triBookEdge m t') *ᵥ x) u2 = 0 := by
          intro t' hne
          change ∑ j, lovaszGen (K := K) (triBookEdge m t') u2 j * x j = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : u2 ∉ triBookEdge m t' := by
            rw [triBook_mem_iff]; dsimp [u2]
            have hval : t'.1 ≠ t.1 := fun h => hne (Fin.ext h)
            omega
          simp [lovaszGen, hnot]
        rw [Finset.sum_eq_single t (fun t' _ hne => hsingle_t t' hne)
          (fun h => (h (Finset.mem_univ t)).elim)] at hrow
        change ∑ j, lovaszGen (K := K) (triBookEdge m t) u2 j * x j = 0 at hrow
        rw [Finset.sum_eq_single u1
          (fun j _ hju1 => by
            by_cases hj0 : j = z0
            · subst hj0; rw [hx0, mul_zero]
            · rw [triBook_lovaszGen_eval]
              have h1 : j.1 ≠ 2 * t.1 + 1 := fun h => hju1 (Fin.ext h)
              have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have ha : ¬ ((u2.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨
                  (u2.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨ (u2.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
                dsimp [u2]; omega
              have hb : ¬ ((u2.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨
                  (u2.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨ (u2.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
                dsimp [u2]; omega
              simp only [ha, hb, ↓reduceIte, zero_mul])
          (fun h => (h (Finset.mem_univ u1)).elim)] at hrow
        rw [triBook_lovaszGen_eval] at hrow
        have ha : ¬ ((u2.1 = 0 ∧ u1.1 = 2 * t.1 + 1) ∨
            (u2.1 = 2 * t.1 + 1 ∧ u1.1 = 2 * t.1 + 2) ∨ (u2.1 = 2 * t.1 + 2 ∧ u1.1 = 0)) := by
          dsimp [u1, u2]; omega
        have hb : (u2.1 = 2 * t.1 + 1 ∧ u1.1 = 0) ∨
            (u2.1 = 2 * t.1 + 2 ∧ u1.1 = 2 * t.1 + 1) ∨ (u2.1 = 0 ∧ u1.1 = 2 * t.1 + 2) :=
          Or.inr (Or.inl ⟨rfl, rfl⟩)
        simp only [ha, hb, ↓reduceIte, neg_mul, one_mul] at hrow
        rw [hi_eq]
        exact neg_eq_zero.mp hrow
      · let t : Fin m := ⟨(i.1 - 2) / 2, by omega⟩
        have hi_eq : i = ⟨2 * t.1 + 2, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        let u1 : Fin (2 * m + 1) := ⟨2 * t.1 + 1, by omega⟩
        let u2 : Fin (2 * m + 1) := ⟨2 * t.1 + 2, by omega⟩
        have hrow := congrFun hAx u1
        simp only [A, Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply] at hrow
        have hsingle_t : ∀ t' : Fin m, t' ≠ t →
            (lovaszGen (K := K) (triBookEdge m t') *ᵥ x) u1 = 0 := by
          intro t' hne
          change ∑ j, lovaszGen (K := K) (triBookEdge m t') u1 j * x j = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : u1 ∉ triBookEdge m t' := by
            rw [triBook_mem_iff]; dsimp [u1]
            have hval : t'.1 ≠ t.1 := fun h => hne (Fin.ext h)
            omega
          simp [lovaszGen, hnot]
        rw [Finset.sum_eq_single t (fun t' _ hne => hsingle_t t' hne)
          (fun h => (h (Finset.mem_univ t)).elim)] at hrow
        change ∑ j, lovaszGen (K := K) (triBookEdge m t) u1 j * x j = 0 at hrow
        rw [Finset.sum_eq_single u2
          (fun j _ hju2 => by
            by_cases hj0 : j = z0
            · subst hj0; rw [hx0, mul_zero]
            · rw [triBook_lovaszGen_eval]
              have h2 : j.1 ≠ 2 * t.1 + 2 := fun h => hju2 (Fin.ext h)
              have h0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
              have ha : ¬ ((u1.1 = 0 ∧ j.1 = 2 * t.1 + 1) ∨
                  (u1.1 = 2 * t.1 + 1 ∧ j.1 = 2 * t.1 + 2) ∨ (u1.1 = 2 * t.1 + 2 ∧ j.1 = 0)) := by
                dsimp [u1]; omega
              have hb : ¬ ((u1.1 = 2 * t.1 + 1 ∧ j.1 = 0) ∨
                  (u1.1 = 2 * t.1 + 2 ∧ j.1 = 2 * t.1 + 1) ∨ (u1.1 = 0 ∧ j.1 = 2 * t.1 + 2)) := by
                dsimp [u1]; omega
              simp only [ha, hb, ↓reduceIte, zero_mul])
          (fun h => (h (Finset.mem_univ u2)).elim)] at hrow
        rw [triBook_lovaszGen_eval] at hrow
        have ha : (u1.1 = 0 ∧ u2.1 = 2 * t.1 + 1) ∨ (u1.1 = 2 * t.1 + 1 ∧ u2.1 = 2 * t.1 + 2) ∨
            (u1.1 = 2 * t.1 + 2 ∧ u2.1 = 0) := Or.inr (Or.inl ⟨rfl, rfl⟩)
        simp only [ha, ↓reduceIte, one_mul] at hrow
        rw [hi_eq]
        exact hrow
    rw [hS_card] at hrank
    exact hrank.trans (finrank_range_le_ncRank hA_mem)

private lemma triBook_sliced_ncRank (K : Type*) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    ncRank (alt3TensorSpaceOutside (triBookHypergraph m) K {0}) = 2 := by
  let H := triBookHypergraph m
  let z0 : Fin (2 * m + 1) := ⟨0, by omega⟩
  have hpair_edge : ∀ t : Fin m, triBookEdge m t ∈ H.edges := fun t =>
    Finset.mem_image_of_mem _ (Finset.mem_univ t)
  have htrans : H.IsTransversal {z0} := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
    exact ⟨z0, Finset.mem_inter.mpr ⟨by simp [triBookEdge, z0], Finset.mem_singleton_self z0⟩⟩
  apply le_antisymm
  · have hup := alt3TensorSpaceOutside_le_two_card (K := K) H {z0} htrans
    simpa [z0] using hup
  · let z1 : Fin (2 * m + 1) := ⟨1, by omega⟩
    let z2 : Fin (2 * m + 1) := ⟨2, by omega⟩
    have hz1_not0 : z1 ∉ ({z0} : Finset (Fin (2 * m + 1))) := by simp [z0, z1, Fin.ext_iff]
    have hmem : (alt3Slice H K z1).mulVecLin ∈ alt3TensorSpaceOutside H K {z0} :=
      Submodule.subset_span ⟨z1, hz1_not0, rfl⟩
    have hne02 : z0 ≠ z2 := by simp [z0, z2, Fin.ext_iff]
    let S : Finset (Fin (2 * m + 1)) := {z0, z2}
    have hS_card : S.card = 2 := Finset.card_pair hne02
    have hrank : S.card ≤ (alt3Slice H K z1).rank := by
      refine card_le_rank_of_mulVec_inj_coordSub (alt3Slice H K z1) S fun x hxSupp hAx => ?_
      have hlt01 : z0 < z1 := by simp [z0, z1, Fin.lt_def]
      have hlt12 : z1 < z2 := by simp [z1, z2, Fin.lt_def]
      have hs := altSign_of_lt hlt01 hlt12
      have hset1 : ({z2, z0, z1} : Finset (Fin (2 * m + 1))) = triBookEdge m ⟨0, hm⟩ := by
        ext u; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change u = z2 ∨ u = z0 ∨ u = z1 ↔ u = z0 ∨ u = z1 ∨ u = z2; tauto
      have hset2 : ({z0, z2, z1} : Finset (Fin (2 * m + 1))) = triBookEdge m ⟨0, hm⟩ := by
        ext u; simp only [triBookEdge, Finset.mem_insert, Finset.mem_singleton]
        change u = z0 ∨ u = z2 ∨ u = z1 ↔ u = z0 ∨ u = z1 ∨ u = z2; tauto
      have he1 : ({z2, z0, z1} : Finset (Fin (2 * m + 1))) ∈ H.edges := hset1 ▸ hpair_edge ⟨0, hm⟩
      have he2 : ({z0, z2, z1} : Finset (Fin (2 * m + 1))) ∈ H.edges := hset2 ▸ hpair_edge ⟨0, hm⟩
      have hrow2 := congrFun hAx z2
      have hrow0 := congrFun hAx z0
      change ∑ j, alt3Slice H K z1 z2 j * x j = 0 at hrow2
      change ∑ j, alt3Slice H K z1 z0 j * x j = 0 at hrow0
      rw [Finset.sum_eq_add z0 z2 hne02
        (fun j _ ⟨hj0, hj2⟩ => by rw [hxSupp j (by simp [S, hj0, hj2]), mul_zero])
        (fun h => (h (Finset.mem_univ z0)).elim)
        (fun h => (h (Finset.mem_univ z2)).elim)] at hrow2 hrow0
      have hdiag2 : alt3Slice H K z1 z2 z2 = 0 := by simp [alt3Slice, altSign]
      have hdiag0 : alt3Slice H K z1 z0 z0 = 0 := by simp [alt3Slice, altSign]
      have hev20 : alt3Slice H K z1 z2 z0 = 1 := by simp [alt3Slice, he1, hs.2.2.2.2.1]
      have hev02 : alt3Slice H K z1 z0 z2 = -1 := by simp [alt3Slice, he2, hs.2.2.2.2.2]
      rw [hdiag2, hev20, one_mul, zero_mul, add_zero] at hrow2
      rw [hdiag0, hev02, zero_mul, zero_add, neg_mul, one_mul] at hrow0
      intro u huS
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at huS
      rcases huS with rfl | rfl
      · exact hrow2
      · exact neg_eq_zero.mp hrow0
    rw [hS_card] at hrank
    simpa [z0] using hrank.trans (finrank_range_le_ncRank hmem)

/-- **Theorem 4A.1(5) (`triBook_exact_ncRank_separation`):**
Exact unbounded separation on `TriBook_m` (`m ≥ 1`) over EVERY field `K` (including `F_2`):
unsliced `ncRank(L_∧) = 2m + 1`, `ncRank(L_pack) = 2m`, while sliced `ncRank = 2 = 2τ`. -/
theorem triBook_exact_ncRank_separation (K : Type*) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    ncRank (alt3TensorSpace (triBookHypergraph m) K) = 2 * m + 1 ∧
    ncRank (lovaszPackSpace (triBookHypergraph m) K) = 2 * m ∧
    ncRank (alt3TensorSpaceOutside (triBookHypergraph m) K {0}) = 2 :=
  ⟨triBook_alt3_ncRank K m hm, triBook_lovasz_ncRank K m, triBook_sliced_ncRank K m hm⟩

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.triBook_exact_ncRank_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triBook_exact_ncRank_separation

end HypergraphTensorSpaces

/-! ## Section 2: Strike 4A.2 — Linear-Hypergraph Diagonalization & Zero-Sqrt Gurvits Bounds -/

section LinearHypergraphGurvits

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Orthogonal complement `U⊥ = { v ∈ K^n | ∀ u ∈ U, ⟨u, v⟩ = 0 }` with respect to the
standard dot product over any field `K`. -/
private def dotOrth {n : Type*} [Fintype n] (U : Submodule K (n → K)) :
    Submodule K (n → K) where
  carrier := { v | ∀ u ∈ U, dotProduct u v = 0 }
  zero_mem' u _ := dotProduct_zero u
  add_mem' {v₁ v₂} h₁ h₂ u hu := by rw [dotProduct_add, h₁ u hu, h₂ u hu, add_zero]
  smul_mem' c {v} hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

/-- Predicate that `P ∈ M_n(K)` is the exact orthogonal projection onto `V ≤ K^n`
(symmetric, idempotent, range `V`, and trace equal to `dim V`). -/
private def IsOrthProj {n : Type*} [Fintype n] (P : Matrix n n K)
    (V : Submodule K (n → K)) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ LinearMap.range P.mulVecLin = V ∧ P.trace = (Module.finrank K V : K)

/-- Frobenius norm squared `‖B‖_F^2 = ∑_{i,j} B_{i,j}^2` over any ordered field `K`. -/
private def frobSq {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) : K :=
  ∑ i : P, ∑ j : Q, B i j * B i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma trace_mul_transpose_eq_frobSq {P Q : Type*} [Fintype P] [Fintype Q]
    (B : Matrix P Q K) :
    (B * Bᵀ).trace = frobSq B := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobSq]

private lemma frobSq_nonneg {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) :
    0 ≤ frobSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma dotProduct_self_pos {n : Type*} [Fintype n] {v : n → K} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hex : ∃ i : n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
    ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (mul_self_nonneg (v i₀))
      (Ne.symm (mul_ne_zero hi₀ hi₀))⟩

/-- Square-root-free exact algebraic Gram–Schmidt orthogonal projection over any linearly
ordered field `K` (e.g., `ℚ` or `ℝ`): every subspace `V ≤ K^n` admits an exact `IsOrthProj`. -/
private lemma exists_orthProj_orderedField {n : Type*} [Fintype n] (V : Submodule K (n → K)) :
    ∃ P : Matrix n n K, IsOrthProj P V := by
  suffices h : ∀ d : ℕ, ∀ W : Submodule K (n → K), Module.finrank K W = d →
      ∃ P : Matrix n n K, IsOrthProj P W from h (Module.finrank K V) V rfl
  intro d
  induction d with
  | zero =>
    intro W hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    refine ⟨0, by simp, by simp, ?_, by simp [hW]⟩
    rw [hbot, Matrix.mulVecLin_zero, LinearMap.range_zero]
  | succ m ih =>
    intro W hW
    have hne : W ≠ ⊥ := fun h => by
      rw [h, finrank_bot] at hW
      exact Nat.zero_ne_add_one m hW
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hvv_pos : 0 < dotProduct v v := dotProduct_self_pos hv0
    have hvv_ne : dotProduct v v ≠ 0 := ne_of_gt hvv_pos
    let Lv : Submodule K (n → K) := Submodule.span K ({v} : Set (n → K))
    let W' : Submodule K (n → K) := W ⊓ dotOrth Lv
    have hsup : Lv ⊔ W' = W := by
      apply le_antisymm
      · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)) inf_le_left
      · intro x hxW
        let c : K := dotProduct v x / dotProduct v v
        let y : n → K := x - c • v
        have hyW : y ∈ W := W.sub_mem hxW (W.smul_mem c hvW)
        have hyOrth : y ∈ dotOrth Lv := by
          intro u hu
          rw [Submodule.mem_span_singleton] at hu
          rcases hu with ⟨a, rfl⟩
          rw [smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hvv_ne, sub_self, mul_zero]
        have hx_eq : x = c • v + y := by simp [y]
        rw [hx_eq]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ⟨hyW, hyOrth⟩
    have hinf : Lv ⊓ W' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u ⟨huL, huW'⟩
      change u ∈ Submodule.span K ({v} : Set (n → K)) at huL
      rw [Submodule.mem_span_singleton] at huL
      rcases huL with ⟨a, rfl⟩
      have hdot : dotProduct v (a • v) = 0 := huW'.2 v (Submodule.subset_span rfl)
      rw [dotProduct_smul, smul_eq_mul] at hdot
      have ha : a = 0 := (mul_eq_zero.mp hdot).resolve_right hvv_ne
      simp [ha]
    have hfin_Lv : Module.finrank K Lv = 1 := finrank_span_singleton hv0
    have hfin_W' : Module.finrank K W' = m := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq Lv W'
      rw [hsup, hinf, hW, hfin_Lv, finrank_bot] at hgr
      omega
    obtain ⟨P', hP'T, hP'idem, hP'rng, hP'tr⟩ := ih W' hfin_W'
    let Q : Matrix n n K := Matrix.of fun i j => (dotProduct v v)⁻¹ * (v i * v j)
    have hQT : Qᵀ = Q := by
      ext i j
      simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
      ring
    have hQ_mulVec : ∀ x : n → K, Q *ᵥ x = ((dotProduct v v)⁻¹ * dotProduct v x) • v := by
      intro x
      ext i
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hQ_v : Q *ᵥ v = v := by
      rw [hQ_mulVec, inv_mul_cancel₀ hvv_ne, one_smul]
    have hQ_idem : Q * Q = Q := by
      ext i j
      simp only [Matrix.mul_apply, Q, Matrix.of_apply]
      have hsum : (∑ k : n, (dotProduct v v)⁻¹ * (v i * v k) *
          ((dotProduct v v)⁻¹ * (v k * v j))) =
          (dotProduct v v)⁻¹ * (v i * v j) * ((dotProduct v v)⁻¹ * dotProduct v v) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum, inv_mul_cancel₀ hvv_ne, mul_one]
    have hQ_tr : Q.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Q, Matrix.of_apply, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hvv_ne
    have hQP' : Q * P' = 0 := by
      classical
      ext i j
      have hcol : P' *ᵥ Pi.single j (1 : K) ∈ W' := by
        rw [← hP'rng]
        exact ⟨Pi.single j 1, rfl⟩
      have hdot0 : dotProduct v (P' *ᵥ Pi.single j 1) = 0 :=
        hcol.2 v (Submodule.subset_span rfl)
      have hmv : (Q * P') *ᵥ Pi.single j (1 : K) = 0 := by
        rw [← Matrix.mulVec_mulVec, hQ_mulVec, hdot0, mul_zero, zero_smul]
      have hpt := congrFun hmv i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hpt
    have hP'Q : P' * Q = 0 := by
      have h := congrArg Matrix.transpose hQP'
      rw [Matrix.transpose_mul, hP'T, hQT, Matrix.transpose_zero] at h
      exact h
    let P : Matrix n n K := Q + P'
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · simp [P, hQT, hP'T]
    · simp [P, Matrix.add_mul, Matrix.mul_add, hQ_idem, hQP', hP'Q, hP'idem]
    · apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        rw [← hsup]
        change (Q + P') *ᵥ x ∈ Lv ⊔ W'
        rw [Matrix.add_mulVec, hQ_mulVec]
        refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
        rw [← hP'rng]
        exact ⟨x, rfl⟩
      · intro x hxW
        rw [← hsup] at hxW
        rcases Submodule.mem_sup.mp hxW with ⟨u, huL, y, hyW', rfl⟩
        rw [Submodule.mem_span_singleton] at huL
        rcases huL with ⟨a, rfl⟩
        rw [← hP'rng] at hyW'
        rcases hyW' with ⟨z, rfl⟩
        refine ⟨a • v + P' *ᵥ z, ?_⟩
        change (Q + P') *ᵥ (a • v + P' *ᵥ z) = a • v + P' *ᵥ z
        rw [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_smul, hQ_v, Matrix.mulVec_mulVec, hQP', Matrix.zero_mulVec,
          Matrix.mulVec_mulVec, hP'idem]
        have hP'v : P' *ᵥ v = 0 := by
          rw [← hQ_v, Matrix.mulVec_mulVec, hP'Q, Matrix.zero_mulVec]
        rw [hP'v, smul_zero, add_zero, zero_add]
    · rw [Matrix.trace_add, hQ_tr, hP'tr, hfin_W', hW]
      push_cast
      ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma orthProj_apply_mem {n : Type*} [Fintype n] {P : Matrix n n K}
    {V : Submodule K (n → K)} (hP : IsOrthProj P V) {v : n → K} (hv : v ∈ V) :
    P *ᵥ v = v := by
  rw [← hP.2.2.1] at hv
  rcases hv with ⟨x, rfl⟩
  change P *ᵥ (P *ᵥ x) = P *ᵥ x
  rw [Matrix.mulVec_mulVec, hP.2.1]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma orthProj_mul_eq_of_map_le {P Q : Type*} [Fintype P] [Fintype Q]
    {PV : Matrix Q Q K} {PW : Matrix P P K}
    {V : Submodule K (Q → K)} {W : Submodule K (P → K)}
    (hPV : IsOrthProj PV V) (hPW : IsOrthProj PW W) (A : Matrix P Q K)
    (hmap : V.map A.mulVecLin ≤ W) :
    PW * A * PV = A * PV := by
  classical
  ext p q
  have h1 : (PW * A * PV) *ᵥ Pi.single q (1 : K) = (A * PV) *ᵥ Pi.single q 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPVx : PV *ᵥ Pi.single q (1 : K) ∈ V := by
      rw [← hPV.2.2.1]
      exact ⟨Pi.single q 1, rfl⟩
    have hAx : A *ᵥ (PV *ᵥ Pi.single q 1) ∈ W := hmap ⟨_, hPVx, rfl⟩
    rw [orthProj_apply_mem hPW hAx, Matrix.mulVec_mulVec]
  have h2 := congrFun h1 p
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2

private lemma trace_symm_mul_diagonal_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hPT : Pᵀ = P) (c : n → K) (hc : ∀ j, 0 ≤ c j) :
    0 ≤ (P * Matrix.diagonal c * P).trace := by
  have heq : (P * Matrix.diagonal c * P).trace =
      ∑ i : n, ∑ j : n, c j * (P i j * P i j) := by
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal]
    have hji : P j i = P i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hPT i) j
    rw [hji]
    ring
  rw [heq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hc j) (mul_self_nonneg _)

private lemma trace_proj_mul_diag_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n K) (hPT : Pᵀ = P) (hPidem : P * P = P) (d : n → K) (hd1 : ∀ j, d j ≤ 1) :
    (P * Matrix.diagonal d * P).trace ≤ P.trace := by
  have hsub : P.trace - (P * Matrix.diagonal d * P).trace =
      (P * Matrix.diagonal (fun j => 1 - d j) * P).trace := by
    have h1sub : (1 : Matrix n n K) - Matrix.diagonal d = Matrix.diagonal (fun j => 1 - d j) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    calc P.trace - (P * Matrix.diagonal d * P).trace
        = (P * P).trace - (P * Matrix.diagonal d * P).trace := by rw [hPidem]
      _ = (P * 1 * P - P * Matrix.diagonal d * P).trace := by rw [Matrix.mul_one, Matrix.trace_sub]
      _ = (P * (1 - Matrix.diagonal d) * P).trace := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = (P * Matrix.diagonal (fun j => 1 - d j) * P).trace := by rw [h1sub]
  have hnn : 0 ≤ P.trace - (P * Matrix.diagonal d * P).trace := by
    rw [hsub]
    exact trace_symm_mul_diagonal_nonneg P hPT (fun j => 1 - d j) fun j => sub_nonneg.mpr (hd1 j)
  linarith

/-- Master zero-square-root ordered-field Gurvits diagonal trace lower bound on `ncRank L`:
if nonnegative-weighted operator Gram sums equal a sub-identity diagonal `D = diag(d)`
(`0 ≤ d ≤ 1`), then `∑_i d_i ≤ ncRank(L)`. -/
private lemma gurvits_weighted_diagonal_ncRank_bound
    {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    (L : Submodule K ((U → K) →ₗ[K] (U → K)))
    (A : ι → Matrix U U K) (hAL : ∀ t, (A t).mulVecLin ∈ L)
    (wt : ι → K) (hwt : ∀ t, 0 ≤ wt t)
    (d : U → K) (hd1 : ∀ i, d i ≤ 1)
    (hL_eq : ∑ t : ι, wt t • (A t * (A t)ᵀ) = Matrix.diagonal d)
    (hR_eq : ∑ t : ι, wt t • ((A t)ᵀ * A t) = Matrix.diagonal d) :
    (∑ i : U, d i) ≤ (ncRank L : K) := by
  obtain ⟨V, hV⟩ := exists_optimalShrunk L
  let W : Submodule K (U → K) := spaceImg L V
  obtain ⟨PV, hPV⟩ := exists_orthProj_orderedField (K := K) V
  obtain ⟨PW, hPW⟩ := exists_orthProj_orderedField (K := K) W
  let D : Matrix U U K := Matrix.diagonal d
  let Q : Matrix U U K := 1 - PV
  have hQT : Qᵀ = Q := by simp [Q, Matrix.transpose_sub, hPV.1]
  have hQidem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPV.2.1,
      sub_self, sub_zero]
  have hD_tr : D.trace = ∑ i : U, d i := by simp [D, Matrix.trace_diagonal]
  have hD_split : D.trace = (PV * D * PV).trace + (Q * D * Q).trace := by
    have h1 : (PV * D * PV).trace = (D * PV).trace := by
      calc (PV * D * PV).trace = (PV * (D * PV)).trace := by rw [Matrix.mul_assoc]
        _ = ((D * PV) * PV).trace := Matrix.trace_mul_comm _ _
        _ = (D * (PV * PV)).trace := by rw [Matrix.mul_assoc]
        _ = (D * PV).trace := by rw [hPV.2.1]
    have h2 : (Q * D * Q).trace = (D * Q).trace := by
      calc (Q * D * Q).trace = (Q * (D * Q)).trace := by rw [Matrix.mul_assoc]
        _ = ((D * Q) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (D * (Q * Q)).trace := by rw [Matrix.mul_assoc]
        _ = (D * Q).trace := by rw [hQidem]
    rw [h1, h2, ← Matrix.trace_add, ← Matrix.mul_add]
    have hsum1 : PV + Q = 1 := by simp [Q]
    rw [hsum1, Matrix.mul_one]
  have hQ_le : (Q * D * Q).trace ≤ Q.trace :=
    trace_proj_mul_diag_le_trace Q hQT hQidem d hd1
  have hPW_le : (PW * D * PW).trace ≤ PW.trace :=
    trace_proj_mul_diag_le_trace PW hPW.1 hPW.2.1 d hd1
  have hPV_le_PW : (PV * D * PV).trace ≤ (PW * D * PW).trace := by
    have hPW_exp : (PW * D * PW).trace = ∑ t : ι, wt t * (PW * A t * (A t)ᵀ * PW).trace := by
      calc (PW * D * PW).trace
          = (PW * (∑ t : ι, wt t • (A t * (A t)ᵀ)) * PW).trace := by dsimp only [D]; rw [← hL_eq]
        _ = (∑ t : ι, wt t • (PW * A t * (A t)ᵀ * PW)).trace := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
        _ = ∑ t : ι, wt t * (PW * A t * (A t)ᵀ * PW).trace := by
            rw [Matrix.trace_sum]
            exact Finset.sum_congr rfl fun t _ => by rw [Matrix.trace_smul, smul_eq_mul]
    have hPV_exp : (PV * D * PV).trace = ∑ t : ι, wt t * (PW * A t * PV * (A t)ᵀ * PW).trace := by
      calc (PV * D * PV).trace
          = (PV * (∑ t : ι, wt t • ((A t)ᵀ * A t)) * PV).trace := by dsimp only [D]; rw [← hR_eq]
        _ = (∑ t : ι, wt t • (PV * (A t)ᵀ * A t * PV)).trace := by
            simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_assoc]
        _ = ∑ t : ι, wt t * (PV * (A t)ᵀ * A t * PV).trace := by
            rw [Matrix.trace_sum]
            exact Finset.sum_congr rfl fun t _ => by rw [Matrix.trace_smul, smul_eq_mul]
        _ = ∑ t : ι, wt t * (PW * A t * PV * (A t)ᵀ * PW).trace := by
            refine Finset.sum_congr rfl fun t _ => ?_
            congr 1
            have hmap : V.map (A t).mulVecLin ≤ W :=
              le_iSup₂_of_le (A t).mulVecLin (hAL t) le_rfl
            have hPA : PW * A t * PV = A t * PV := orthProj_mul_eq_of_map_le hPV hPW (A t) hmap
            have hAP : PV * (A t)ᵀ * PW = PV * (A t)ᵀ := by
              have h := congrArg Matrix.transpose hPA
              simpa [Matrix.transpose_mul, hPV.1, hPW.1, Matrix.mul_assoc] using h
            calc (PV * (A t)ᵀ * A t * PV).trace
                = (PV * (A t)ᵀ * (A t * PV)).trace := by simp only [Matrix.mul_assoc]
              _ = (PV * (A t)ᵀ * (PW * A t * PV)).trace := by rw [hPA]
              _ = ((PV * (A t)ᵀ * PW) * (PW * A t * PV)).trace := by rw [hAP]
              _ = ((PW * A t * PV) * (PV * (A t)ᵀ * PW)).trace := Matrix.trace_mul_comm _ _
              _ = (PW * A t * (PV * PV) * (A t)ᵀ * PW).trace := by simp only [Matrix.mul_assoc]
              _ = (PW * A t * PV * (A t)ᵀ * PW).trace := by rw [hPV.2.1]
    rw [hPW_exp, hPV_exp]
    refine Finset.sum_le_sum fun t _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hwt t)
    have hdiff : (PW * A t * (A t)ᵀ * PW).trace - (PW * A t * PV * (A t)ᵀ * PW).trace =
        frobSq (PW * A t * Q) := by
      rw [← trace_mul_transpose_eq_frobSq, ← Matrix.trace_sub]
      congr 1
      have hBT : (PW * A t * Q)ᵀ = Q * (A t)ᵀ * PW := by
        simp [Matrix.transpose_mul, hQT, hPW.1, Matrix.mul_assoc]
      rw [hBT]
      calc PW * A t * (A t)ᵀ * PW - PW * A t * PV * (A t)ᵀ * PW
          = PW * A t * Q * (A t)ᵀ * PW := by
            simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = PW * A t * (Q * Q) * (A t)ᵀ * PW := by rw [hQidem]
        _ = PW * A t * Q * (Q * (A t)ᵀ * PW) := by simp only [Matrix.mul_assoc]
    have hnn := frobSq_nonneg (PW * A t * Q)
    linarith
  have hQ_tr : Q.trace = (Fintype.card U : K) - (Module.finrank K V : K) := by
    rw [Matrix.trace_sub, Matrix.trace_one, hPV.2.2.2]
  have hPW_tr : PW.trace = (Module.finrank K W : K) := hPW.2.2.2
  have hV_le : Module.finrank K V ≤ Fintype.card U := by
    simpa [Module.finrank_pi] using Submodule.finrank_le V
  have hnc_cast : (ncRank L : K) =
      (Fintype.card U : K) - (Module.finrank K V : K) + (Module.finrank K W : K) := by
    rw [← hV, shrunkScore]
    have hdimU : Module.finrank K (U → K) = Fintype.card U := Module.finrank_pi K
    rw [hdimU, Nat.cast_add, Nat.cast_sub hV_le]
  linarith

/-- Weighted alternating 3-tensor slice `A_k(w)` for a 3-uniform hypergraph `H` and edge weights
`w : Finset U → K`: `(A_k(w))_{i,j} = w({i,j,k}) * altSign i j k` when `{i,j,k} ∈ H.edges`. -/
def weightedAlt3Slice {U K : Type*} [LinearOrder U] [Field K]
    (H : Uniform3Hypergraph U) (w : Finset U → K) (k : U) : Matrix U U K :=
  Matrix.of fun i j =>
    if ({i, j, k} : Finset U) ∈ H.edges then w ({i, j, k} : Finset U) * (altSign i j k : K) else 0

/-- Weighted alternating 3-tensor operator space restricted to slice subset `S ⊆ U`. -/
def weightedAlt3TensorSpaceOn {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (H : Uniform3Hypergraph U) (w : Finset U → K) (S : Finset U) :
    Submodule K ((U → K) →ₗ[K] (U → K)) :=
  Submodule.span K { f | ∃ k ∈ S, f = (weightedAlt3Slice H w k).mulVecLin }

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma weightedAlt3Slice_transpose {U : Type*} [LinearOrder U]
    (H : Uniform3Hypergraph U) (w : Finset U → K) (k : U) :
    (weightedAlt3Slice H w k)ᵀ = - weightedAlt3Slice H w k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, weightedAlt3Slice, Matrix.of_apply]
  have hset : ({j, i, k} : Finset U) = {i, j, k} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hset, altSign_swap12]
  by_cases he : ({i, j, k} : Finset U) ∈ H.edges
  · simp only [he, ↓reduceIte, Int.cast_neg]
    ring
  · simp only [he, ↓reduceIte, neg_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Theorem 4A.2(1) (`linear_alt3Slice_gram_diagonal`):**
On any linear 3-uniform hypergraph `H` and any edge weights `w : Finset U → K`, EVERY individual
slice Gram matrix `A_k(w) * A_k(w)ᵀ` is strictly diagonal, with `(i, i)` entry equal to
`∑_{e ∋ i, k} (w e)^2` for `i ≠ k` and `0` for `i = k`. -/
theorem linear_alt3Slice_gram_diagonal
    {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (H : Uniform3Hypergraph U) (hlin : H.IsLinear) (w : Finset U → K) (k i i' : U) :
    (weightedAlt3Slice H w k * (weightedAlt3Slice H w k)ᵀ) i i' =
      if i = i' ∧ i ≠ k then ∑ e ∈ H.edges.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hcond : i = i' ∧ i ≠ k
  · rcases hcond with ⟨rfl, hik⟩
    simp only [true_and, hik, ne_eq, not_false_eq_true, ↓reduceIte]
    let J : Finset U := Finset.univ.filter (fun j => ({i, j, k} : Finset U) ∈ H.edges)
    have hsum_J : (∑ j : U, weightedAlt3Slice H w k i j * weightedAlt3Slice H w k i j) =
        ∑ j ∈ J, (w ({i, j, k} : Finset U)) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j => ({i, j, k} : Finset U) ∈ H.edges)]
      have hzero : ∑ j ∈ Finset.univ.filter (fun j => ({i, j, k} : Finset U) ∉ H.edges),
          weightedAlt3Slice H w k i j * weightedAlt3Slice H w k i j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot := (Finset.mem_filter.mp hj).2
        simp [weightedAlt3Slice, hnot]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have he : ({i, j, k} : Finset U) ∈ H.edges := (Finset.mem_filter.mp hj).2
      have hcard3 : ({i, j, k} : Finset U).card = 3 := H.card_three _ he
      have hij : i ≠ j := fun h => by
        subst h
        have : ({i, i, k} : Finset U).card ≤ 2 := by
          have : ({i, i, k} : Finset U) = {i, k} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
      have hjk : j ≠ k := fun h => by
        subst h
        have : ({i, j, j} : Finset U).card ≤ 2 := by
          have : ({i, j, j} : Finset U) = {i, j} := by ext x; simp
          rw [this]; exact Finset.card_le_two
        omega
      simp only [weightedAlt3Slice, Matrix.of_apply, he, ↓reduceIte]
      have hsq : ((altSign i j k : K) * (altSign i j k : K)) = 1 := by
        rw [← Int.cast_mul, altSign_sq_eq_one hij hjk hik, Int.cast_one]
      calc w {i, j, k} * (altSign i j k : K) * (w {i, j, k} * (altSign i j k : K))
          = (w {i, j, k}) ^ 2 * ((altSign i j k : K) * (altSign i j k : K)) := by ring
        _ = (w {i, j, k}) ^ 2 := by rw [hsq, mul_one]
    rw [hsum_J]
    refine Finset.sum_nbij (fun j => ({i, j, k} : Finset U)) ?_ ?_ ?_ ?_
    · intro j hj
      have he : ({i, j, k} : Finset U) ∈ H.edges := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨he, by simp, by simp⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      have he₁ : ({i, j₁, k} : Finset U) ∈ H.edges := (Finset.mem_filter.mp hj₁).2
      have hcard3 : ({i, j₁, k} : Finset U).card = 3 := H.card_three _ he₁
      have hij₁ : j₁ ≠ i := fun h => by
        subst h
        have : ({j₁, j₁, k} : Finset U) = {j₁, k} := by ext x; simp
        have hle := Finset.card_le_two (a := j₁) (b := k)
        rw [← this] at hle; omega
      have hjk₁ : j₁ ≠ k := fun h => by
        subst h
        have : ({i, j₁, j₁} : Finset U) = {i, j₁} := by ext x; simp
        have hle := Finset.card_le_two (a := i) (b := j₁)
        rw [← this] at hle; omega
      have hj₁_mem : j₁ ∈ ({i, j₂, k} : Finset U) := heq ▸ (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁_mem
      rcases hj₁_mem with h | h | h
      · exact (hij₁ h).elim
      · exact h
      · exact (hjk₁ h).elim
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, hi_e, hk_e⟩
      have hcard3 : e.card = 3 := H.card_three e heE
      have hk_er : k ∈ e.erase i := Finset.mem_erase.mpr ⟨hik.symm, hk_e⟩
      have hcard1 : ((e.erase i).erase k).card = 1 := by
        rw [Finset.card_erase_of_mem hk_er, Finset.card_erase_of_mem hi_e, hcard3]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard1
      have hj_mem : j ∈ (e.erase i).erase k := hj_eq ▸ Finset.mem_singleton_self j
      have hj_e : j ∈ e := (Finset.mem_erase.mp (Finset.mem_erase.mp hj_mem).2).2
      have he_eq : ({i, j, k} : Finset U) = e := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact hi_e
          · exact hj_e
          · exact hk_e
        · intro hx
          by_cases hxi : x = i
          · exact Or.inl hxi
          · by_cases hxk : x = k
            · exact Or.inr (Or.inr hxk)
            · have hx_er : x ∈ (e.erase i).erase k :=
                Finset.mem_erase.mpr ⟨hxk, Finset.mem_erase.mpr ⟨hxi, hx⟩⟩
              rw [hj_eq, Finset.mem_singleton] at hx_er
              exact Or.inr (Or.inl hx_er)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, he_eq.symm ▸ heE⟩, he_eq⟩
    · intro _ _; rfl
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hik : i = k
    · subst hik; simp [weightedAlt3Slice, altSign]
    · have hii' : i ≠ i' := fun h => hcond ⟨h, hik⟩
      by_cases he1 : ({i, j, k} : Finset U) ∈ H.edges
      · by_cases he2 : ({i', j, k} : Finset U) ∈ H.edges
        · exfalso
          have hcard1 : ({i, j, k} : Finset U).card = 3 := H.card_three _ he1
          have hjk : j ≠ k := fun h => by
            subst h
            have : ({i, j, j} : Finset U) = {i, j} := by ext x; simp
            have hle := Finset.card_le_two (a := i) (b := j)
            rw [← this] at hle; omega
          have hij : i ≠ j := fun h => by
            subst h
            have : ({i, i, k} : Finset U) = {i, k} := by ext x; simp
            have hle := Finset.card_le_two (a := i) (b := k)
            rw [← this] at hle; omega
          have hsub : ({j, k} : Finset U) ⊆ ({i, j, k} : Finset U) ∩ ({i', j, k} : Finset U) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp
          have h2 : 2 ≤ (({i, j, k} : Finset U) ∩ ({i', j, k} : Finset U)).card := by
            calc 2 = ({j, k} : Finset U).card := (Finset.card_pair hjk).symm
              _ ≤ _ := Finset.card_le_card hsub
          have heq_e : ({i, j, k} : Finset U) = {i', j, k} := by
            by_contra hne
            have hle1 := hlin _ he1 _ he2 hne
            omega
          have hi_in : i ∈ ({i', j, k} : Finset U) := heq_e ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in
          rcases hi_in with h | h | h
          · exact hii' h
          · exact hij h
          · exact hik h
        · simp [weightedAlt3Slice, he2]
      · simp [weightedAlt3Slice, he1]

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.linear_alt3Slice_gram_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_alt3Slice_gram_diagonal

/-- Scaled master linear-hypergraph Gurvits bound over any linearly ordered field `K`:
if `∑_{e ∋ i} (w e)^2 ≤ c` (`c > 0`), then
`∑_{e ∈ E} |e ∩ S| (w e)^2 ≤ c * ncRank(weightedAlt3TensorSpaceOn H w S)`. -/
private lemma linear_alt3Tensor_scaled_gurvits_bound
    {U : Type*} [LinearOrder U] [Fintype U]
    (H : Uniform3Hypergraph U) (hlin : H.IsLinear)
    (w : Finset U → K) (S : Finset U) (c : K) (hc : 0 < c)
    (hpack : ∀ i : U, ∑ e ∈ H.edges.filter (fun e => i ∈ e), (w e) ^ 2 ≤ c) :
    (∑ e ∈ H.edges, ((e ∩ S).card : K) * (w e) ^ 2) ≤
      c * (ncRank (weightedAlt3TensorSpaceOn H w S) : K) := by
  let ι := {k : U // k ∈ S}
  let A : ι → Matrix U U K := fun k => weightedAlt3Slice H w k.1
  let wt : ι → K := fun _ => (2 * c)⁻¹
  have h2c_pos : 0 < 2 * c := by linarith
  have h2c_ne : (2 * c : K) ≠ 0 := ne_of_gt h2c_pos
  have hwt_nn : ∀ t : ι, 0 ≤ wt t := fun _ => inv_nonneg.mpr (le_of_lt h2c_pos)
  let d : U → K := fun i =>
    (2 * c)⁻¹ * ∑ e ∈ H.edges.filter (fun e => i ∈ e), (((e ∩ S).erase i).card : K) * (w e) ^ 2
  have hAL : ∀ t : ι, (A t).mulVecLin ∈ weightedAlt3TensorSpaceOn H w S := fun t =>
    Submodule.subset_span ⟨t.1, t.2, rfl⟩
  have hL_eq : ∑ t : ι, wt t • (A t * (A t)ᵀ) = Matrix.diagonal d := by
    ext i i'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, wt, A,
      linear_alt3Slice_gram_diagonal H hlin w, ← Finset.mul_sum, Matrix.diagonal_apply]
    by_cases hii' : i = i'
    · subst hii'
      simp only [true_and, ↓reduceIte, d]
      congr 1
      have hsub : (∑ t : ι, if i ≠ t.1 then
            ∑ e ∈ H.edges.filter (fun e => i ∈ e ∧ t.1 ∈ e), (w e) ^ 2 else 0) =
          ∑ k ∈ S, if i ≠ k then
            ∑ e ∈ H.edges.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0 :=
        Finset.sum_coe_sort S (fun k => if i ≠ k then
          ∑ e ∈ H.edges.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0)
      rw [hsub]
      have hswap : (∑ k ∈ S, if i ≠ k then
            ∑ e ∈ H.edges.filter (fun e => i ∈ e ∧ k ∈ e), (w e) ^ 2 else 0) =
          ∑ k ∈ S, ∑ e ∈ H.edges.filter (fun e => i ∈ e),
            if k ∈ e ∧ k ≠ i then (w e) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hik : i = k
        · subst hik; simp
        · have hki : k ≠ i := Ne.symm hik
          simp only [hik, ne_eq, not_false_eq_true, ↓reduceIte, hki, and_true]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext e; simp [and_assoc]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : S.filter (fun k => k ∈ e ∧ k ≠ i) = (e ∩ S).erase i := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter]
        tauto
      rw [hfeq]
    · simp only [hii', false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
  have hR_eq : ∑ t : ι, wt t • ((A t)ᵀ * A t) = Matrix.diagonal d := by
    rw [← hL_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    dsimp only [A]
    rw [weightedAlt3Slice_transpose]
    simp
  have hd1 : ∀ i : U, d i ≤ 1 := by
    intro i
    dsimp only [d]
    have hsum_le : (∑ e ∈ H.edges.filter (fun e => i ∈ e),
        (((e ∩ S).erase i).card : K) * (w e) ^ 2) ≤ 2 * c := by
      calc ∑ e ∈ H.edges.filter (fun e => i ∈ e),
            (((e ∩ S).erase i).card : K) * (w e) ^ 2
          ≤ ∑ e ∈ H.edges.filter (fun e => i ∈ e), (2 : K) * (w e) ^ 2 := by
            refine Finset.sum_le_sum fun e he => ?_
            rcases Finset.mem_filter.mp he with ⟨heE, hi_e⟩
            have hsub : (e ∩ S).erase i ⊆ e.erase i :=
              Finset.erase_subset_erase i Finset.inter_subset_left
            have hcard_le : ((e ∩ S).erase i).card ≤ 2 := by
              have h1 := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hi_e, H.card_three e heE] at h1
              exact h1
            have hcast : (((e ∩ S).erase i).card : K) ≤ (2 : K) := by exact_mod_cast hcard_le
            exact mul_le_mul_of_nonneg_right hcast (sq_nonneg (w e))
        _ = 2 * ∑ e ∈ H.edges.filter (fun e => i ∈ e), (w e) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 2 * c := mul_le_mul_of_nonneg_left (hpack i) (by norm_num)
    calc (2 * c)⁻¹ * ∑ e ∈ H.edges.filter (fun e => i ∈ e),
          (((e ∩ S).erase i).card : K) * (w e) ^ 2
        ≤ (2 * c)⁻¹ * (2 * c) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt h2c_pos))
      _ = 1 := inv_mul_cancel₀ h2c_ne
  have hgurv := gurvits_weighted_diagonal_ncRank_bound
    (weightedAlt3TensorSpaceOn H w S) A hAL wt hwt_nn d hd1 hL_eq hR_eq
  have htrace : (∑ i : U, d i) =
      c⁻¹ * ∑ e ∈ H.edges, ((e ∩ S).card : K) * (w e) ^ 2 := by
    simp only [d, ← Finset.mul_sum]
    have hdouble : (∑ i : U, ∑ e ∈ H.edges.filter (fun e => i ∈ e),
        (((e ∩ S).erase i).card : K) * (w e) ^ 2) =
        2 * ∑ e ∈ H.edges, ((e ∩ S).card : K) * (w e) ^ 2 := by
      have h1 : (∑ i : U, ∑ e ∈ H.edges.filter (fun e => i ∈ e),
          (((e ∩ S).erase i).card : K) * (w e) ^ 2) =
          ∑ i : U, ∑ e ∈ H.edges,
            if i ∈ e then (((e ∩ S).erase i).card : K) * (w e) ^ 2 else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hfilt : (∑ i : U,
          if i ∈ e then (((e ∩ S).erase i).card : K) * (w e) ^ 2 else 0) =
          (∑ i ∈ e, (((e ∩ S).erase i).card : K)) * (w e) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp
      rw [hfilt]
      have hcnt : ∑ i ∈ e, ((e ∩ S).erase i).card = 2 * (e ∩ S).card := by
        have hstep : ∀ i ∈ e, ((e ∩ S).erase i).card = ∑ k ∈ e ∩ S, if k ≠ i then 1 else 0 := by
          intro i _
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext k; simp [Finset.mem_erase, and_comm]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        have hinner : ∀ k ∈ e ∩ S, (∑ i ∈ e, if k ≠ i then 1 else 0) = 2 := by
          intro k hk
          have hke : k ∈ e := (Finset.mem_inter.mp hk).1
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hfeq : e.filter (fun i => k ≠ i) = e.erase k := by
            ext i; simp [Finset.mem_erase, ne_comm, and_comm]
          rw [hfeq, Finset.card_erase_of_mem hke, H.card_three e he]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      have hcntK : (∑ i ∈ e, (((e ∩ S).erase i).card : K)) = 2 * ((e ∩ S).card : K) := by
        exact_mod_cast hcnt
      rw [hcntK]; ring
    rw [hdouble]
    have h2_ne : (2 : K) ≠ 0 := by norm_num
    rw [mul_inv, mul_comm (2 : K)⁻¹ c⁻¹, mul_assoc c⁻¹, ← mul_assoc (2 : K)⁻¹,
      inv_mul_cancel₀ h2_ne, one_mul]
  rw [htrace] at hgurv
  have hmul := mul_le_mul_of_nonneg_left hgurv (le_of_lt hc)
  rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc), one_mul] at hmul

/-- **Theorem 4A.2(2)–(3) (`linear_alt3Tensor_gurvits_trace_lower_bound`):**
Zero-square-root Generalized Gurvits Fractional-Packing Trace Bound over ANY linearly ordered
field `K`: for any linear 3-uniform hypergraph `H`, edge weights `w` with `∑_{e ∋ i} (w e)^2 ≤ 1`,
and slice subset `S ⊆ U`, `∑_e |e ∩ S| (w e)^2 ≤ ncRank(weightedAlt3TensorSpaceOn H w S)`. -/
theorem linear_alt3Tensor_gurvits_trace_lower_bound
    {U K : Type*} [LinearOrder U] [Fintype U]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H : Uniform3Hypergraph U) (hlin : H.IsLinear)
    (w : Finset U → K) (S : Finset U)
    (hpack : ∀ i : U, ∑ e ∈ H.edges.filter (fun e => i ∈ e), (w e) ^ 2 ≤ 1) :
    (∑ e ∈ H.edges, ((e ∩ S).card : K) * (w e) ^ 2) ≤
      (ncRank (weightedAlt3TensorSpaceOn H w S) : K) := by
  have h := linear_alt3Tensor_scaled_gurvits_bound H hlin w S (1 : K) zero_lt_one hpack
  simpa using h

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.linear_alt3Tensor_gurvits_trace_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_alt3Tensor_gurvits_trace_lower_bound

/-- **Theorem 4A.2 Unweighted Corollary (`linear_alt3Tensor_unweighted_degree_bound`):**
Exact zero-square-root degree lower bounds on linear 3-uniform hypergraphs over any linearly
ordered field `K`: `3 * |E| ≤ Δ * ncRank(L_∧)` and sliced
`∑_e (3 - |e ∩ C|) ≤ Δ * ncRank(L_∧(H; U \ C)) ≤ 2 * Δ * |C|`. -/
theorem linear_alt3Tensor_unweighted_degree_bound
    {U K : Type*} [LinearOrder U] [Fintype U]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H : Uniform3Hypergraph U) (hlin : H.IsLinear) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ i : U, (H.edges.filter (fun e => i ∈ e)).card ≤ Δ)
    (C : Finset U) (hC : H.IsTransversal C) :
    3 * H.edges.card ≤ Δ * ncRank (alt3TensorSpace H K) ∧
    (∑ e ∈ H.edges, (3 - (e ∩ C).card)) ≤ Δ * ncRank (alt3TensorSpaceOutside H K C) ∧
    ncRank (alt3TensorSpaceOutside H K C) ≤ 2 * C.card := by
  have hΔ_pos : (0 : K) < (Δ : K) := by exact_mod_cast (by omega : 0 < Δ)
  have hslice_eq : ∀ k : U, weightedAlt3Slice H (fun _ => (1 : K)) k = alt3Slice H K k := by
    intro k; ext i j; simp [weightedAlt3Slice, alt3Slice]
  have hpack : ∀ i : U,
      ∑ e ∈ H.edges.filter (fun e => i ∈ e), ((fun _ => (1 : K)) e) ^ 2 ≤ (Δ : K) := by
    intro i
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hdeg i
  have hsp_full : weightedAlt3TensorSpaceOn H (fun _ => (1 : K)) Finset.univ =
      alt3TensorSpace H K := by
    unfold weightedAlt3TensorSpaceOn alt3TensorSpace
    congr 1; ext f; simp [hslice_eq, eq_comm]
  have hsp_out : weightedAlt3TensorSpaceOn H (fun _ => (1 : K)) (Finset.univ \ C) =
      alt3TensorSpaceOutside H K C := by
    unfold weightedAlt3TensorSpaceOn alt3TensorSpaceOutside
    congr 1; ext f; simp [hslice_eq, eq_comm]
  have h1K := linear_alt3Tensor_scaled_gurvits_bound H hlin (fun _ => (1 : K)) Finset.univ
    (Δ : K) hΔ_pos hpack
  rw [hsp_full] at h1K
  have h1_lhs : (∑ e ∈ H.edges, ((e ∩ Finset.univ).card : K) * (1 : K) ^ 2) =
      ((3 * H.edges.card : ℕ) : K) := by
    have hsum : ∑ e ∈ H.edges, (e ∩ Finset.univ).card = 3 * H.edges.card := by
      rw [Finset.sum_congr rfl fun e he => by rw [Finset.inter_univ, H.card_three e he],
        Finset.sum_const, smul_eq_mul, mul_comm]
    calc ∑ e ∈ H.edges, ((e ∩ Finset.univ).card : K) * (1 : K) ^ 2
        = ∑ e ∈ H.edges, ((e ∩ Finset.univ).card : K) := by simp
      _ = ((∑ e ∈ H.edges, (e ∩ Finset.univ).card : ℕ) : K) := by push_cast; rfl
      _ = ((3 * H.edges.card : ℕ) : K) := by rw [hsum]
  have h1 : 3 * H.edges.card ≤ Δ * ncRank (alt3TensorSpace H K) := by
    rw [h1_lhs, ← Nat.cast_mul] at h1K
    exact Nat.cast_le.mp h1K
  have h2K := linear_alt3Tensor_scaled_gurvits_bound H hlin (fun _ => (1 : K)) (Finset.univ \ C)
    (Δ : K) hΔ_pos hpack
  rw [hsp_out] at h2K
  have h2_lhs : (∑ e ∈ H.edges, ((e ∩ (Finset.univ \ C)).card : K) * (1 : K) ^ 2) =
      ((∑ e ∈ H.edges, (3 - (e ∩ C).card) : ℕ) : K) := by
    have hcard_eq : ∀ e ∈ H.edges, (e ∩ (Finset.univ \ C)).card = 3 - (e ∩ C).card := by
      intro e he
      have heq : e ∩ (Finset.univ \ C) = e \ C := by ext x; simp
      rw [heq, Finset.card_sdiff, Finset.inter_comm, H.card_three e he]
    calc ∑ e ∈ H.edges, ((e ∩ (Finset.univ \ C)).card : K) * (1 : K) ^ 2
        = ∑ e ∈ H.edges, ((e ∩ (Finset.univ \ C)).card : K) := by simp
      _ = ((∑ e ∈ H.edges, (e ∩ (Finset.univ \ C)).card : ℕ) : K) := by push_cast; rfl
      _ = ((∑ e ∈ H.edges, (3 - (e ∩ C).card) : ℕ) : K) := by
          rw [Finset.sum_congr rfl hcard_eq]
  have h2 : (∑ e ∈ H.edges, (3 - (e ∩ C).card)) ≤ Δ * ncRank (alt3TensorSpaceOutside H K C) := by
    rw [h2_lhs, ← Nat.cast_mul] at h2K
    exact Nat.cast_le.mp h2K
  exact ⟨h1, h2, alt3TensorSpaceOutside_le_two_card H C hC⟩

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.linear_alt3Tensor_unweighted_degree_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_alt3Tensor_unweighted_degree_bound

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma skewPairMat_transpose {U : Type*} [DecidableEq U] (p q : U) :
    (skewPairMat (K := K) p q)ᵀ = - skewPairMat p q := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewPairMat, Matrix.sub_apply,
    Matrix.single, Matrix.of_apply, and_comm (a := p = j), and_comm (a := q = j)]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma skewPairMat_mul_transpose {U : Type*} [Fintype U] [DecidableEq U]
    {p q : U} (hpq : p ≠ q) :
    skewPairMat (K := K) p q * (skewPairMat p q)ᵀ =
      Matrix.diagonal (fun i => (if i = p then (1 : K) else 0) + (if i = q then 1 else 0)) := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, skewPairMat, Matrix.sub_apply,
    Matrix.single, Matrix.of_apply, Matrix.diagonal_apply]
  have hterm : ∀ j : U,
      ((if p = i ∧ q = j then (1 : K) else 0) - if q = i ∧ p = j then 1 else 0) *
      ((if p = i' ∧ q = j then 1 else 0) - if q = i' ∧ p = j then 1 else 0) =
      (if j = q then (if p = i ∧ p = i' then (1 : K) else 0) else 0) +
      (if j = p then (if q = i ∧ q = i' then (1 : K) else 0) else 0) := by
    intro j
    by_cases hjp : j = p
    · subst hjp
      simp only [hpq, hpq.symm, and_false, ↓reduceIte, zero_sub, and_true, zero_add]
      by_cases hi : q = i
      · subst hi
        by_cases hi' : q = i'
        · subst hi'; simp
        · simp [hi']
      · simp [hi]
    · by_cases hjq : j = q
      · subst hjq
        simp only [hpq, hpq.symm, and_false, ↓reduceIte, sub_zero, and_true, add_zero]
        by_cases hi : p = i
        · subst hi
          by_cases hi' : p = i'
          · subst hi'; simp
          · simp [hi']
        · simp [hi]
      · have hjp' : p ≠ j := Ne.symm hjp
        have hjq' : q ≠ j := Ne.symm hjq
        simp only [hjp, hjq, hjp', hjq', and_false, ↓reduceIte, sub_zero, mul_zero, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hii' : i = i'
  · subst hii'
    simp only [↓reduceIte, and_self, eq_comm (a := p), eq_comm (a := q)]
  · have h1 : ¬ (p = i ∧ p = i') := fun ⟨a, b⟩ => hii' (a.symm.trans b)
    have h2 : ¬ (q = i ∧ q = i') := fun ⟨a, b⟩ => hii' (a.symm.trans b)
    simp [hii', h1, h2]

/-- **Theorem 4A.2(4) (`shadowAltSpace_fractional_packing_lower_bound`):**
Unconditional zero-square-root fractional packing lower bound `3 * ∑ y_e ≤ ncRank(L_tri(H))`
for EVERY (even non-linear!) 3-uniform hypergraph `H` over any linearly ordered field `K`. -/
theorem shadowAltSpace_fractional_packing_lower_bound
    {U K : Type*} [LinearOrder U] [Fintype U]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (H : Uniform3Hypergraph U) (y : Finset U → K)
    (hy0 : ∀ e ∈ H.edges, 0 ≤ y e)
    (hy1 : ∀ i : U, ∑ e ∈ H.edges.filter (fun e => i ∈ e), y e ≤ 1) :
    3 * (∑ e ∈ H.edges, y e) ≤ (ncRank (shadowAltSpace H (K := K)) : K) := by
  have hord : ∀ e : {e // e ∈ H.edges}, ∃ a b c : U, a < b ∧ b < c ∧ e.1 = {a, b, c} :=
    fun e => exists_ordered_triple_of_card_three (H.card_three e.1 e.2)
  choose a b c hab hbc heq using hord
  let ι := {e // e ∈ H.edges} × Fin 3
  let A : ι → Matrix U U K := fun ⟨e, r⟩ =>
    match r with
    | ⟨0, _⟩ => skewPairMat (a e) (b e)
    | ⟨1, _⟩ => skewPairMat (b e) (c e)
    | ⟨2, _⟩ => skewPairMat (c e) (a e)
  let wt : ι → K := fun ⟨e, _⟩ => (2 : K)⁻¹ * y e.1
  have hAL : ∀ t : ι, (A t).mulVecLin ∈ shadowAltSpace H (K := K) := by
    rintro ⟨e, r⟩
    have hae : a e ∈ e.1 := by rw [heq e]; simp
    have hbe : b e ∈ e.1 := by rw [heq e]; simp
    have hce : c e ∈ e.1 := by rw [heq e]; simp
    fin_cases r
    · exact Submodule.subset_span ⟨e.1, e.2, a e, hae, b e, hbe, ne_of_lt (hab e), rfl⟩
    · exact Submodule.subset_span ⟨e.1, e.2, b e, hbe, c e, hce, ne_of_lt (hbc e), rfl⟩
    · exact Submodule.subset_span
        ⟨e.1, e.2, c e, hce, a e, hae, ne_of_gt (lt_trans (hab e) (hbc e)), rfl⟩
  have hwt_nn : ∀ t : ι, 0 ≤ wt t := fun ⟨e, _⟩ =>
    mul_nonneg (inv_nonneg.mpr (by norm_num)) (hy0 e.1 e.2)
  let d : U → K := fun i => ∑ e ∈ H.edges.filter (fun e => i ∈ e), y e
  have hL_eq : ∑ t : ι, wt t • (A t * (A t)ᵀ) = Matrix.diagonal d := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ e : {e // e ∈ H.edges},
        ∑ r : Fin 3, wt (e, r) • (A (e, r) * (A (e, r))ᵀ) =
          Matrix.diagonal (fun i => if i ∈ e.1 then y e.1 else 0) := by
      intro e
      rw [Fin.sum_univ_three]
      have hab' : a e ≠ b e := ne_of_lt (hab e)
      have hbc' : b e ≠ c e := ne_of_lt (hbc e)
      have hca' : c e ≠ a e := ne_of_gt (lt_trans (hab e) (hbc e))
      dsimp only [A, wt]
      rw [skewPairMat_mul_transpose hab', skewPairMat_mul_transpose hbc',
        skewPairMat_mul_transpose hca']
      ext i i'
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
      by_cases hii' : i = i'
      · subst hii'
        simp only [↓reduceIte, heq e, Finset.mem_insert, Finset.mem_singleton]
        by_cases ha : i = a e
        · subst ha
          simp only [hab', hca'.symm, ↓reduceIte, add_zero, zero_add, true_or]
          ring
        · by_cases hb : i = b e
          · subst hb
            simp only [ha, hbc', ↓reduceIte, add_zero, zero_add, true_or, or_true]
            ring
          · by_cases hc : i = c e
            · subst hc
              simp only [ha, hb, ↓reduceIte, add_zero, zero_add, or_true]
              ring
            · simp [ha, hb, hc]
      · simp [hii']
    simp_rw [hinner]
    ext i i'
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    by_cases hii' : i = i'
    · subst hii'
      simp only [↓reduceIte, d]
      rw [Finset.sum_coe_sort H.edges (fun e => if i ∈ e then y e else 0), ← Finset.sum_filter]
    · simp [hii']
  have hR_eq : ∑ t : ι, wt t • ((A t)ᵀ * A t) = Matrix.diagonal d := by
    rw [← hL_eq]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    rcases t with ⟨e, r⟩
    fin_cases r <;> dsimp only [A] <;>
      rw [skewPairMat_transpose] <;> simp
  have hgurv := gurvits_weighted_diagonal_ncRank_bound
    (shadowAltSpace H (K := K)) A hAL wt hwt_nn d hy1 hL_eq hR_eq
  have hsum_d : (∑ i : U, d i) = 3 * ∑ e ∈ H.edges, y e := by
    simp only [d]
    have h1 : (∑ i : U, ∑ e ∈ H.edges.filter (fun e => i ∈ e), y e) =
        ∑ i : U, ∑ e ∈ H.edges, if i ∈ e then y e else 0 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfeq : (Finset.univ : Finset U).filter (fun i => i ∈ e) = e := by ext i; simp
    rw [hfeq, H.card_three e he]
    norm_num
  rwa [hsum_d] at hgurv

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.shadowAltSpace_fractional_packing_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shadowAltSpace_fractional_packing_lower_bound

end LinearHypergraphGurvits

/-! ## Section 3: Strike 4A.3 — Depth-`L` Local Search, `K_5^reg`-Free `C_both`, & `ℚ`-Pipage -/

section LocalSearchAndPipage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite loopless oriented graph (no loops and no digons). -/
structure OrientedGraph (V : Type*) where
  adj : V → V → Prop
  loopless : ∀ v, ¬ adj v v
  oriented : ∀ u v, adj u v → ¬ adj v u

/-- Canonical directed cyclic triangle `a → b → c → a` in an oriented graph `D`, rooted at the
unique vertex minimizing `(Fintype.equivFin V v).1`. -/
abbrev DirTri {V : Type*} [Fintype V] (D : OrientedGraph V) : Type _ :=
  {t : V × V × V //
    D.adj t.1 t.2.1 ∧ D.adj t.2.1 t.2.2 ∧ D.adj t.2.2 t.1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.1).1 ∧
    (Fintype.equivFin V t.1).1 < (Fintype.equivFin V t.2.2).1}

/-- The 3-element finset of directed arcs `(u, v) ∈ V × V` of a directed triangle `t`. -/
def triArcs {D : OrientedGraph V} (t : DirTri D) : Finset (V × V) :=
  {(t.1.1, t.1.2.1), (t.1.2.1, t.1.2.2), (t.1.2.2, t.1.1)}

omit [DecidableEq V] in
private lemma dirTri_verts_ne {D : OrientedGraph V} (t : DirTri D) :
    t.1.1 ≠ t.1.2.1 ∧ t.1.2.1 ≠ t.1.2.2 ∧ t.1.2.2 ≠ t.1.1 :=
  ⟨fun h => D.loopless _ (h ▸ t.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.1),
   fun h => D.loopless _ (h ▸ t.2.2.2.1)⟩

private lemma adj_of_mem_triArcs {D : OrientedGraph V} {t : DirTri D} {e : V × V}
    (he : e ∈ triArcs t) : D.adj e.1 e.2 := by
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact t.2.1
  · exact t.2.2.1
  · exact t.2.2.2.1

private lemma triArcs_card {D : OrientedGraph V} (t : DirTri D) : (triArcs t).card = 3 := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  have hne12 : (t.1.1, t.1.2.1) ≠ (t.1.2.1, t.1.2.2) := fun h => h12 (Prod.mk.inj h).1
  have hne13 : (t.1.1, t.1.2.1) ≠ (t.1.2.2, t.1.1) := fun h => h31.symm (Prod.mk.inj h).1
  have hne23 : (t.1.2.1, t.1.2.2) ≠ (t.1.2.2, t.1.1) := fun h => h23 (Prod.mk.inj h).1
  rw [triArcs, Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]

private lemma triArcs_nonempty {D : OrientedGraph V} (t : DirTri D) : (triArcs t).Nonempty :=
  Finset.card_pos.mp (by rw [triArcs_card]; omega)

private lemma dirTri_unique_of_two_arcs {D : OrientedGraph V} {t₁ t₂ : DirTri D}
    {e₁ e₂ : V × V} (hne : e₁ ≠ e₂)
    (h11 : e₁ ∈ triArcs t₁) (h12 : e₂ ∈ triArcs t₁)
    (h21 : e₁ ∈ triArcs t₂) (h22 : e₂ ∈ triArcs t₂) : t₁ = t₂ := by
  have hno_opp : ∀ (t : DirTri D), e₁ ∈ triArcs t → e₂ ∈ triArcs t →
      ¬ (e₁.2 = e₂.1 ∧ e₂.2 = e₁.1) := by
    intro t h1 h2 ⟨ha, hb⟩
    have ⟨h12', h23', h31'⟩ := dirTri_verts_ne t
    simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2
    · exact hne h2.symm
    · rw [h2] at hb; exact h31' hb
    · rw [h2] at ha; exact h23' ha
    · rw [h2] at ha; exact h31' ha
    · exact hne h2.symm
    · rw [h2] at hb; exact h12' hb
    · rw [h2] at hb; exact h23' hb
    · rw [h2] at ha; exact h12' ha
    · exact hne h2.symm
  have hrot : ∀ (t : DirTri D), e₁ ∈ triArcs t → e₂ ∈ triArcs t →
      (e₁.2 = e₂.1 ∧
        ((t.1.1, t.1.2.1, t.1.2.2) = (e₁.1, e₁.2, e₂.2) ∨
         (t.1.2.1, t.1.2.2, t.1.1) = (e₁.1, e₁.2, e₂.2) ∨
         (t.1.2.2, t.1.1, t.1.2.1) = (e₁.1, e₁.2, e₂.2))) ∨
      (e₂.2 = e₁.1 ∧
        ((t.1.1, t.1.2.1, t.1.2.2) = (e₂.1, e₂.2, e₁.2) ∨
         (t.1.2.1, t.1.2.2, t.1.1) = (e₂.1, e₂.2, e₁.2) ∨
         (t.1.2.2, t.1.1, t.1.2.1) = (e₂.1, e₂.2, e₁.2))) := by
    intro ⟨⟨a, b, c⟩, _⟩ h1 h2
    simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2
    · exact absurd h2.symm hne
    · left; rw [h2]; exact ⟨rfl, Or.inl rfl⟩
    · right; rw [h2]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · right; rw [h2]; exact ⟨rfl, Or.inl rfl⟩
    · exact absurd h2.symm hne
    · left; rw [h2]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · left; rw [h2]; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
    · right; rw [h2]; exact ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact absurd h2.symm hne
  let f : V → ℕ := fun v => (Fintype.equivFin V v).1
  have hcanon_eq : ∀ (x y : V × V × V),
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) →
      f x.1 < f x.2.1 → f x.1 < f x.2.2 → f y.1 < f y.2.1 → f y.1 < f y.2.2 → x = y := by
    intro ⟨a, b, c⟩ ⟨a', b', c'⟩ h h1 h2 h1' h2'
    rcases h with heq | heq | heq
    · exact heq
    · have hb : b = a' := congrArg Prod.fst heq
      have ha : a = c' := congrArg (fun p => p.2.2) heq
      dsimp only at h1 h2 h1' h2'; rw [← hb, ← ha] at h2'; omega
    · have hc : c = a' := congrArg Prod.fst heq
      have ha : a = b' := congrArg (fun p => p.2.1) heq
      dsimp only at h1 h2 h1' h2'; rw [← hc, ← ha] at h1'; omega
  have hcyc : ∀ (x y z : V × V × V),
      (x = z ∨ (x.2.1, x.2.2, x.1) = z ∨ (x.2.2, x.1, x.2.1) = z) →
      (y = z ∨ (y.2.1, y.2.2, y.1) = z ∨ (y.2.2, y.1, y.2.1) = z) →
      (x = y ∨ (x.2.1, x.2.2, x.1) = y ∨ (x.2.2, x.1, x.2.1) = y) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ ⟨p, q, r⟩ hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    · simp only [Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl, rfl⟩ := hy
      simp only [true_or, or_true]
  apply Subtype.ext
  apply hcanon_eq t₁.1 t₂.1 _ t₁.2.2.2.2.1 t₁.2.2.2.2.2 t₂.2.2.2.2.1 t₂.2.2.2.2.2
  rcases hrot t₁ h11 h12 with ⟨hs1, h1⟩ | ⟨hs1, h1⟩ <;>
    rcases hrot t₂ h21 h22 with ⟨hs2, h2⟩ | ⟨hs2, h2⟩
  · exact hcyc _ _ _ h1 h2
  · exact absurd ⟨hs1, hs2⟩ (hno_opp t₁ h11 h12)
  · exact absurd ⟨hs2, hs1⟩ (hno_opp t₁ h11 h12)
  · exact hcyc _ _ _ h1 h2

private lemma two_distinct_triArcs_head_to_tail {D : OrientedGraph V} {t : DirTri D}
    {e₁ e₂ : V × V} (hne : e₁ ≠ e₂) (h1 : e₁ ∈ triArcs t) (h2 : e₂ ∈ triArcs t) :
    e₁.2 = e₂.1 ∨ e₂.2 = e₁.1 := by
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2
  · exact absurd h2.symm hne
  · left; rw [h2]
  · right; rw [h2]
  · right; rw [h2]
  · exact absurd h2.symm hne
  · left; rw [h2]
  · left; rw [h2]
  · right; rw [h2]
  · exact absurd h2.symm hne

private lemma exists_third_vert_of_mem_triArcs {D : OrientedGraph V} {T : DirTri D}
    {e : V × V} (he : e ∈ triArcs T) :
    ∃ p : V, D.adj e.2 p ∧ D.adj p e.1 ∧ p ≠ e.1 ∧ p ≠ e.2 ∧
      triArcs T = {e, (e.2, p), (p, e.1)} := by
  have ⟨hab, hbc, hca⟩ := dirTri_verts_ne T
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · refine ⟨T.1.2.2, T.2.2.1, T.2.2.2.1, hca, hbc.symm, ?_⟩
    rfl
  · refine ⟨T.1.1, T.2.2.2.1, T.2.1, hab, hca.symm, ?_⟩
    ext f; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨T.1.2.1, T.2.1, T.2.2.1, hbc, hab.symm, ?_⟩
    ext f; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Pairwise arc-disjoint finset of directed triangles in `D`. -/
def IsArcDisjointTriPacking {D : OrientedGraph V} (M : Finset (DirTri D)) : Prop :=
  ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ → Disjoint (triArcs t₁) (triArcs t₂)

/-- Depth-`L` local optimality for arc-disjoint directed triangle packings in an oriented graph `D`:
no arc-disjoint replacement `Q` of size `≤ L + 1` contacts strictly fewer than `|Q|` triangles of
`M`. -/
def IsLocallyOptTriPacking (D : OrientedGraph V) (L : ℕ) (M : Finset (DirTri D)) : Prop :=
  IsArcDisjointTriPacking M ∧
  ∀ Q : Finset (DirTri D), IsArcDisjointTriPacking Q → Q.card ≤ L + 1 →
    (M.filter (fun I => ∃ T ∈ Q, ¬ Disjoint (triArcs I) (triArcs T))).card < Q.card → False

private lemma isLocallyOptTriPacking_mono {D : OrientedGraph V} {L₁ L₂ : ℕ}
    {M : Finset (DirTri D)} (hle : L₁ ≤ L₂) (hM : IsLocallyOptTriPacking D L₂ M) :
    IsLocallyOptTriPacking D L₁ M :=
  ⟨hM.1, fun Q hQp hQc => hM.2 Q hQp (hQc.trans (Nat.add_le_add_right hle 1))⟩

/-- Arc set `C ⊆ V × V` hitting every directed cyclic triangle of `D`. -/
def IsTriCover (D : OrientedGraph V) (C : Finset (V × V)) : Prop :=
  ∀ T : DirTri D, ¬ Disjoint (triArcs T) C

/-- Union `A(M)` of all arcs belonging to triangles in `M`. -/
def packArcs (D : OrientedGraph V) (M : Finset (DirTri D)) : Finset (V × V) :=
  M.biUnion triArcs

private lemma packArcs_card {D : OrientedGraph V} {M : Finset (DirTri D)}
    (hM : IsArcDisjointTriPacking M) :
    (packArcs D M).card = 3 * M.card := by
  rw [packArcs, Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hM t₁ h1 t₂ h2 hne)]
  simp [triArcs_card, mul_comm]

private lemma adj_of_mem_packArcs {D : OrientedGraph V} {M : Finset (DirTri D)} {e : V × V}
    (he : e ∈ packArcs D M) : D.adj e.1 e.2 := by
  obtain ⟨I, _, heI⟩ := Finset.mem_biUnion.mp he
  exact adj_of_mem_triArcs heI

/-- Contact set `contacts D M T`: all centers `I ∈ M` sharing an arc with `T`. -/
def contacts (D : OrientedGraph V) (M : Finset (DirTri D)) (T : DirTri D) :
    Finset (DirTri D) :=
  M.filter fun I => ¬ Disjoint (triArcs T) (triArcs I)

private lemma mem_contacts {D : OrientedGraph V} {M : Finset (DirTri D)} {T I : DirTri D} :
    I ∈ contacts D M T ↔ I ∈ M ∧ ¬ Disjoint (triArcs T) (triArcs I) := by
  simp [contacts]

private lemma contacts_nonempty_of_localOpt {D : OrientedGraph V} {L : ℕ}
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D L M) (T : DirTri D) :
    (contacts D M T).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hQ_pack : IsArcDisjointTriPacking ({T} : Finset (DirTri D)) := by
    intro t₁ h1 t₂ h2 hne
    rw [Finset.mem_singleton] at h1 h2
    exact (hne (h1.trans h2.symm)).elim
  have hQ_card : ({T} : Finset (DirTri D)).card ≤ L + 1 := by simp
  have hfilt_empty : M.filter (fun I => ∃ R ∈ ({T} : Finset (DirTri D)),
      ¬ Disjoint (triArcs I) (triArcs R)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro I hIM hEx
    rcases hEx with ⟨R, hR, hnd⟩
    rw [Finset.mem_singleton.mp hR] at hnd
    have hmem : I ∈ contacts D M T := mem_contacts.mpr ⟨hIM, fun hd => hnd hd.symm⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty I hmem
  exact hM.2 {T} hQ_pack hQ_card (by rw [hfilt_empty]; simp)

/-- Private competitor of center `I ∈ M`: an outside triangle `P ≠ I` whose sole contact in `M`
is `{I}`. -/
def IsPrivateComp (D : OrientedGraph V) (M : Finset (DirTri D)) (I P : DirTri D) : Prop :=
  I ∈ M ∧ P ≠ I ∧ contacts D M P = {I}

/-- Active (private-competitor-bearing) centers `M_priv`. -/
noncomputable def privCenters (D : OrientedGraph V) (M : Finset (DirTri D)) :
    Finset (DirTri D) := by
  classical
  exact M.filter fun I => ∃ P : DirTri D, IsPrivateComp D M I P

/-- Free (inactive) centers `M_free = M \ M_priv`. -/
noncomputable def freeCenters (D : OrientedGraph V) (M : Finset (DirTri D)) :
    Finset (DirTri D) :=
  M \ privCenters D M

private lemma privCenters_subset (D : OrientedGraph V) (M : Finset (DirTri D)) :
    privCenters D M ⊆ M := by
  classical exact Finset.filter_subset _ _

private lemma card_priv_add_free (D : OrientedGraph V) (M : Finset (DirTri D)) :
    (privCenters D M).card + (freeCenters D M).card = M.card := by
  rw [freeCenters, add_comm, Finset.card_sdiff_add_card_eq_card (privCenters_subset D M)]

/-- **No-Incidence-6-Cycle Exclusion:**
If two outside triangles `P₁ ≠ I` and `P₂ ≠ I` meet `I` on distinct arcs `a₁ ≠ a₂`, then `P₁`
and `P₂` cannot share any arc `f ∉ triArcs I`. -/
private lemma no_oriented_incidence_six_cycle {D : OrientedGraph V} {I P₁ P₂ : DirTri D}
    {a₁ a₂ f : V × V}
    (hP1 : P₁ ≠ I) (hP2 : P₂ ≠ I) (ha12 : a₁ ≠ a₂)
    (ha1I : a₁ ∈ triArcs I) (ha2I : a₂ ∈ triArcs I)
    (ha1P : a₁ ∈ triArcs P₁) (ha2P : a₂ ∈ triArcs P₂)
    (hf1 : f ∈ triArcs P₁) (hf2 : f ∈ triArcs P₂) (hfI : f ∉ triArcs I) :
    False := by
  have hcheck : ∀ (Q₁ Q₂ : DirTri D) (b₁ b₂ : V × V),
      Q₁ ≠ I → Q₂ ≠ I → b₁ ∈ triArcs I → b₂ ∈ triArcs I →
      b₁.2 = b₂.1 → b₁ ∈ triArcs Q₁ → b₂ ∈ triArcs Q₂ →
      f ∈ triArcs Q₁ → f ∈ triArcs Q₂ → False := by
    intro Q₁ Q₂ b₁ b₂ hQ1 _ hb1I hb2I hht hb1Q hb2Q hfQ1 hfQ2
    have hb1_adj : D.adj b₁.1 b₁.2 := adj_of_mem_triArcs hb1I
    obtain ⟨w, hbw1, hbw2, _, _, hI_eq⟩ := exists_third_vert_of_mem_triArcs hb1I
    have hb2_eq : b₂ = (b₁.2, w) := by
      have hb2m : b₂ ∈ ({b₁, (b₁.2, w), (w, b₁.1)} : Finset (V × V)) := hI_eq ▸ hb2I
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb2m
      rcases hb2m with rfl | h | h
      · exact (D.loopless _ (hht ▸ hb1_adj)).elim
      · exact h
      · rw [h] at hht; exact (D.loopless _ (hht ▸ hbw1)).elim
    obtain ⟨p₁, _, _, _, hp1_ne2, hQ1_eq⟩ := exists_third_vert_of_mem_triArcs hb1Q
    obtain ⟨p₂, _, _, _, _, hQ2_eq⟩ := exists_third_vert_of_mem_triArcs hb2Q
    have hfQ1' : f = (b₁.2, p₁) ∨ f = (p₁, b₁.1) := by
      have hm : f ∈ ({b₁, (b₁.2, p₁), (p₁, b₁.1)} : Finset (V × V)) := hQ1_eq ▸ hfQ1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h | h
      · exact (hfI hb1I).elim
      · exact Or.inl h
      · exact Or.inr h
    have hfQ2' : f = (w, p₂) ∨ f = (p₂, b₁.2) := by
      have hm : f ∈ ({b₂, (b₂.2, p₂), (p₂, b₂.1)} : Finset (V × V)) := hQ2_eq ▸ hfQ2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | h | h
      · exact (hfI hb2I).elim
      · exact Or.inl (by rw [h, hb2_eq])
      · exact Or.inr (by rw [h, hb2_eq])
    rcases hfQ1' with h1 | h1 <;> rcases hfQ2' with h2 | h2
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      exact D.loopless _ (hEq.1 ▸ hbw1)
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      exact hp1_ne2 hEq.2
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      have hpw : p₁ = w := hEq.1
      have hne_b : b₁ ≠ (w, b₁.1) := fun h => D.loopless _ ((Prod.mk.inj h).1 ▸ hbw2)
      have hf_in_I : (w, b₁.1) ∈ triArcs I := by rw [hI_eq]; simp
      have hf_in_Q1 : (w, b₁.1) ∈ triArcs Q₁ := by rw [hQ1_eq, ← hpw]; simp
      exact hQ1 (dirTri_unique_of_two_arcs hne_b hb1Q hf_in_Q1 hb1I hf_in_I)
    · have hEq := Prod.mk.inj (h1.symm.trans h2)
      exact D.loopless _ (hEq.2 ▸ hb1_adj)
  rcases two_distinct_triArcs_head_to_tail ha12 ha1I ha2I with h12 | h21
  · exact hcheck P₁ P₂ a₁ a₂ hP1 hP2 ha1I ha2I h12 ha1P ha2P hf1 hf2
  · exact hcheck P₂ P₁ a₂ a₁ hP2 hP1 ha2I ha1I h21 ha2P ha1P hf2 hf1

/-- Depth `L = 1` local optimality suffices for the Unique Private Arc Theorem! -/
private lemma private_comp_unique_arc_of_localOpt1 {D : OrientedGraph V} {M : Finset (DirTri D)}
    (hM : IsLocallyOptTriPacking D 1 M) {I P₁ P₂ : DirTri D}
    (h1 : IsPrivateComp D M I P₁) (h2 : IsPrivateComp D M I P₂)
    {a₁ a₂ : V × V}
    (ha1I : a₁ ∈ triArcs I) (ha1P : a₁ ∈ triArcs P₁)
    (ha2I : a₂ ∈ triArcs I) (ha2P : a₂ ∈ triArcs P₂) :
    a₁ = a₂ := by
  by_contra hne
  by_cases hdisj : Disjoint (triArcs P₁) (triArcs P₂)
  · have hP12_ne : P₁ ≠ P₂ := fun heq => by
      subst heq; obtain ⟨e, he⟩ := triArcs_nonempty P₁
      exact Finset.disjoint_left.mp hdisj he he
    let Q : Finset (DirTri D) := {P₁, P₂}
    have hQ_pack : IsArcDisjointTriPacking Q := by
      intro t₁ ht1 t₂ ht2 htne
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
      · exact (htne rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (htne rfl).elim
    have hQ_card : Q.card = 2 := Finset.card_pair hP12_ne
    have hfilt_sub : M.filter (fun J => ∃ T ∈ Q, ¬ Disjoint (triArcs J) (triArcs T)) ⊆ {I} := by
      intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJM, T, hTQ, hnd⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hTQ
      rcases hTQ with hT | hT
      · rw [hT] at hnd
        have hc : J ∈ contacts D M P₁ := mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
        rwa [h1.2.2] at hc
      · rw [hT] at hnd
        have hc : J ∈ contacts D M P₂ := mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
        rwa [h2.2.2] at hc
    have hfilt_le :
        (M.filter (fun J => ∃ T ∈ Q, ¬ Disjoint (triArcs J) (triArcs T))).card ≤ 1 := by
      simpa using Finset.card_le_card hfilt_sub
    exact hM.2 Q hQ_pack (by omega) (by omega)
  · obtain ⟨f, hf1, hf2⟩ := Finset.not_disjoint_iff.mp hdisj
    have hfI : f ∉ triArcs I := fun hfI' => by
      by_cases hfa1 : f = a₁
      · exact h2.2.1 (dirTri_unique_of_two_arcs hne (hfa1 ▸ hf2) ha2P ha1I ha2I)
      · exact h1.2.1 (dirTri_unique_of_two_arcs hfa1 hf1 ha1P hfI' ha1I)
    exact no_oriented_incidence_six_cycle h1.2.1 h2.2.1 hne ha1I ha2I ha1P ha2P hf1 hf2 hfI

/-- Canonical cyclic successor arc `e⁺` immediately following `a` around directed triangle `I`. -/
def nextTriArc {D : OrientedGraph V} (I : DirTri D) (a : V × V) : V × V :=
  if a = (I.1.1, I.1.2.1) then (I.1.2.1, I.1.2.2)
  else if a = (I.1.2.1, I.1.2.2) then (I.1.2.2, I.1.1)
  else (I.1.1, I.1.2.1)

/-- Canonical cyclic predecessor arc `e⁻` immediately preceding `a` around directed triangle `I`. -/
def prevTriArc {D : OrientedGraph V} (I : DirTri D) (a : V × V) : V × V :=
  if a = (I.1.1, I.1.2.1) then (I.1.2.2, I.1.1)
  else if a = (I.1.2.1, I.1.2.2) then (I.1.1, I.1.2.1)
  else (I.1.2.1, I.1.2.2)

private lemma nextTriArc_mem {D : OrientedGraph V} {I : DirTri D} (a : V × V) :
    nextTriArc I a ∈ triArcs I := by
  unfold nextTriArc; split_ifs <;> simp [triArcs]

private lemma prevTriArc_mem {D : OrientedGraph V} {I : DirTri D} (a : V × V) :
    prevTriArc I a ∈ triArcs I := by
  unfold prevTriArc; split_ifs <;> simp [triArcs]

private lemma triArcs_decomp_of_mem {D : OrientedGraph V} {I : DirTri D} {a : V × V}
    (ha : a ∈ triArcs I) :
    (nextTriArc I a).1 = a.2 ∧
    (prevTriArc I a).2 = a.1 ∧
    (nextTriArc I a).2 = (prevTriArc I a).1 ∧
    nextTriArc I a ≠ a ∧
    prevTriArc I a ≠ a ∧
    nextTriArc I a ≠ prevTriArc I a ∧
    triArcs I = {a, nextTriArc I a, prevTriArc I a} := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne I
  simp only [triArcs, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · simp only [nextTriArc, prevTriArc, ↓reduceIte, ne_eq, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun h => h12 h.1.symm, fun h => h31 h.1,
      fun h => h23 h.1, rfl⟩
  · have hne1 : (I.1.2.1, I.1.2.2) ≠ (I.1.1, I.1.2.1) := fun h => h12 (Prod.mk.inj h).1.symm
    simp only [nextTriArc, prevTriArc, hne1, ↓reduceIte, ne_eq, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun h => h23 h.1.symm, fun h => h12 h.1,
      fun h => h31 h.1, ?_⟩
    ext e; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto
  · have hne1 : (I.1.2.2, I.1.1) ≠ (I.1.1, I.1.2.1) := fun h => h31 (Prod.mk.inj h).1
    have hne2 : (I.1.2.2, I.1.1) ≠ (I.1.2.1, I.1.2.2) := fun h => h23 (Prod.mk.inj h).1.symm
    simp only [nextTriArc, prevTriArc, hne1, hne2, ↓reduceIte, ne_eq, Prod.mk.injEq]
    refine ⟨trivial, trivial, trivial, fun h => h31 h.1.symm, fun h => h23 h.1,
      fun h => h12 h.1, ?_⟩
    ext e; simp only [triArcs, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Canonical private arc `a(I)` of `I ∈ M_priv` (carrying all private competitors of `I`),
defaulting to `(I.1.1, I.1.2.1)` outside `M_priv`. -/
noncomputable def privArc (D : OrientedGraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    V × V := by
  classical
  exact if h : ∃ P : DirTri D, IsPrivateComp D M I P then
    (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M h.choose := by
        rw [h.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose
  else
    (I.1.1, I.1.2.1)

private lemma privArc_mem (D : OrientedGraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    privArc D M I ∈ triArcs I := by
  classical
  unfold privArc
  split_ifs with h
  · exact (Finset.not_disjoint_iff.mp (by
      have hc : I ∈ contacts D M h.choose := by
        rw [h.choose_spec.2.2]; exact Finset.mem_singleton_self I
      exact (mem_contacts.mp hc).2)).choose_spec.2
  · simp [triArcs]

private lemma private_comp_mem_privArc {D : OrientedGraph V} {M : Finset (DirTri D)}
    (hM : IsLocallyOptTriPacking D 1 M) {I P : DirTri D} (hP : IsPrivateComp D M I P) :
    privArc D M I ∈ triArcs P ∧
    ∀ e ∈ triArcs P, e ∈ triArcs I → e = privArc D M I := by
  classical
  have hex : ∃ Q : DirTri D, IsPrivateComp D M I Q := ⟨P, hP⟩
  have hspec := (Finset.not_disjoint_iff.mp (by
    have hc : I ∈ contacts D M hex.choose := by
      rw [hex.choose_spec.2.2]; exact Finset.mem_singleton_self I
    exact (mem_contacts.mp hc).2)).choose_spec
  have ha_eq : privArc D M I =
      (Finset.not_disjoint_iff.mp (by
        have hc : I ∈ contacts D M hex.choose := by
          rw [hex.choose_spec.2.2]; exact Finset.mem_singleton_self I
        exact (mem_contacts.mp hc).2)).choose := by
    simp [privArc, hex]
  have hI_in_c : I ∈ contacts D M P := by rw [hP.2.2]; exact Finset.mem_singleton_self I
  obtain ⟨e₀, he₀P, he₀I⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hI_in_c).2
  have heq0 : e₀ = privArc D M I := by
    rw [ha_eq]
    exact private_comp_unique_arc_of_localOpt1 hM hP hex.choose_spec he₀I he₀P hspec.2 hspec.1
  refine ⟨heq0 ▸ he₀P, fun e heP heI => ?_⟩
  rw [ha_eq]
  exact private_comp_unique_arc_of_localOpt1 hM hP hex.choose_spec heI heP hspec.2 hspec.1

/-- Canonical post-private arc `e⁺(I)` immediately following `privArc D M I` around `I`. -/
noncomputable def postPrivArc (D : OrientedGraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    V × V :=
  nextTriArc I (privArc D M I)

/-- Canonical pre-private arc `e⁻(I)` immediately preceding `privArc D M I` around `I`. -/
noncomputable def prePrivArc (D : OrientedGraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    V × V :=
  prevTriArc I (privArc D M I)

private lemma postPrivArc_mem (D : OrientedGraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    postPrivArc D M I ∈ triArcs I :=
  nextTriArc_mem _

private lemma prePrivArc_mem (D : OrientedGraph V) (M : Finset (DirTri D)) (I : DirTri D) :
    prePrivArc D M I ∈ triArcs I :=
  prevTriArc_mem _

/-- Monotone post-private drop set `S⁺ = {e⁺(I) : I ∈ M_priv}`. -/
noncomputable def postPrivDropSet (D : OrientedGraph V) (M : Finset (DirTri D)) :
    Finset (V × V) :=
  (privCenters D M).image (postPrivArc D M)

/-- Monotone pre-private drop set `S⁻ = {e⁻(I) : I ∈ M_priv}`. -/
noncomputable def prePrivDropSet (D : OrientedGraph V) (M : Finset (DirTri D)) :
    Finset (V × V) :=
  (privCenters D M).image (prePrivArc D M)

/-- Double-drop arc set `C_both = A(M) \ (S⁺ ∪ S⁻)`: keeps `a(I)` on `M_priv` and all 3 arcs
on `M_free`. -/
noncomputable def doubleDropCover (D : OrientedGraph V) (M : Finset (DirTri D)) :
    Finset (V × V) :=
  packArcs D M \ (postPrivDropSet D M ∪ prePrivDropSet D M)

/-- Non-private packing arcs eligible for bipartite cut dropping: `A(M) \ {a(I) : I ∈ M_priv}`. -/
noncomputable def eligibleDropArcs (D : OrientedGraph V) (M : Finset (DirTri D)) :
    Finset (V × V) :=
  packArcs D M \ (privCenters D M).image (privArc D M)

/-- Bipartite cut drop set `S(b)` for a vertex 2-coloring `b : V → Bool`. -/
noncomputable def cutDropSet (D : OrientedGraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    Finset (V × V) :=
  (eligibleDropArcs D M).filter fun e => b e.1 = false ∧ b e.2 = true

/-- Bipartite cut drop cover `C(b) = A(M) \ S(b)`. -/
noncomputable def cutDropCover (D : OrientedGraph V) (M : Finset (DirTri D)) (b : V → Bool) :
    Finset (V × V) :=
  packArcs D M \ cutDropSet D M b

/-- Exact induced embedding of the regular 5-tournament `K₅^reg` (`i → i+1`, `i → i+2` mod 5). -/
def HasRegFiveTour (D : OrientedGraph V) : Prop :=
  ∃ φ : Fin 5 ↪ V, ∀ i j : Fin 5, D.adj (φ i) (φ j) ↔ j = i + 1 ∨ j = i + 2

/-- Pairwise vertex-disjointness of a set of directed arcs (an arc matching). -/
def IsVertexDisjointArcs {V : Type*} (E : Finset (V × V)) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- **Theorem 4A.3(1a) (`localOpt_one_private_arc_and_cutDropCover`):**
Depth `L = 1` local optimality suffices for both the Unique Private Arc Theorem and validity of
the bipartite cut-drop cover `cutDropCover D M b` for every 2-coloring `b : V → Bool`. -/
theorem localOpt_one_private_arc_and_cutDropCover
    {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V)
    (M : Finset (DirTri D)) (hM : IsLocallyOptTriPacking D 1 M) (b : V → Bool) :
    (∀ I P₁ P₂ : DirTri D, IsPrivateComp D M I P₁ → IsPrivateComp D M I P₂ →
      ∀ a₁ a₂ : V × V, a₁ ∈ triArcs I → a₁ ∈ triArcs P₁ →
      a₂ ∈ triArcs I → a₂ ∈ triArcs P₂ → a₁ = a₂) ∧
    IsTriCover D (cutDropCover D M b) := by
  classical
  refine ⟨fun I P₁ P₂ h1 h2 a₁ a₂ ha1I ha1P ha2I ha2P =>
      private_comp_unique_arc_of_localOpt1 hM h1 h2 ha1I ha1P ha2I ha2P, ?_⟩
  intro T hdisj
  have hT_sub_S : ∀ e ∈ triArcs T, e ∈ packArcs D M → e ∈ cutDropSet D M b := fun e heT heM => by
    by_contra hnot
    exact Finset.disjoint_left.mp hdisj heT (Finset.mem_sdiff.mpr ⟨heM, hnot⟩)
  have huniq : ∀ e₁ ∈ triArcs T, e₁ ∈ packArcs D M →
      ∀ e₂ ∈ triArcs T, e₂ ∈ packArcs D M → e₁ = e₂ := by
    intro e₁ he1T he1M e₂ he2T he2M
    by_contra hne
    have hs1 := (Finset.mem_filter.mp (hT_sub_S e₁ he1T he1M)).2
    have hs2 := (Finset.mem_filter.mp (hT_sub_S e₂ he2T he2M)).2
    rcases two_distinct_triArcs_head_to_tail hne he1T he2T with h12 | h21
    · have hEq : b e₁.2 = b e₂.1 := congrArg b h12
      rw [hs1.2, hs2.1] at hEq; exact Bool.noConfusion hEq
    · have hEq : b e₂.2 = b e₁.1 := congrArg b h21
      rw [hs2.2, hs1.1] at hEq; exact Bool.noConfusion hEq
  obtain ⟨I, hIC⟩ := contacts_nonempty_of_localOpt hM T
  rcases mem_contacts.mp hIC with ⟨hIM, hnd⟩
  obtain ⟨e₀, he₀T, he₀I⟩ := Finset.not_disjoint_iff.mp hnd
  have he₀M : e₀ ∈ packArcs D M := Finset.mem_biUnion.mpr ⟨I, hIM, he₀I⟩
  have hTI_ne : T ≠ I := fun heq => by
    subst heq
    have hcard : (triArcs T).card = 3 := triArcs_card T
    have hsub : triArcs T ⊆ {e₀} := fun e he =>
      Finset.mem_singleton.mpr (huniq e he (Finset.mem_biUnion.mpr ⟨T, hIM, he⟩) e₀ he₀T he₀M)
    have hle := Finset.card_le_card hsub
    simp at hle; omega
  have hcontacts_eq : contacts D M T = {I} := by
    ext J
    simp only [mem_contacts, Finset.mem_singleton]
    constructor
    · rintro ⟨hJM, hndJ⟩
      obtain ⟨e, heT, heJ⟩ := Finset.not_disjoint_iff.mp hndJ
      have hee0 : e = e₀ := huniq e heT (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩) e₀ he₀T he₀M
      by_contra hne
      exact Finset.disjoint_left.mp (hM.1 J hJM I hIM hne) heJ (hee0 ▸ he₀I)
    · rintro rfl; exact ⟨hIM, hnd⟩
  have hP : IsPrivateComp D M I T := ⟨hIM, hTI_ne, hcontacts_eq⟩
  have hI_priv : I ∈ privCenters D M := by
    unfold privCenters; exact Finset.mem_filter.mpr ⟨hIM, T, hP⟩
  have he₀_priv : e₀ = privArc D M I := (private_comp_mem_privArc hM hP).2 e₀ he₀T he₀I
  have he₀_elig := (Finset.mem_filter.mp (hT_sub_S e₀ he₀T he₀M)).1
  exact (Finset.mem_sdiff.mp he₀_elig).2
    (Finset.mem_image.mpr ⟨I, hI_priv, he₀_priv.symm⟩)

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.localOpt_one_private_arc_and_cutDropCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms localOpt_one_private_arc_and_cutDropCover

private lemma shared_arc_private_comps_outside {D : OrientedGraph V} {M : Finset (DirTri D)}
    {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    {g : V × V} (hg1 : g ∈ triArcs P₁) (hg2 : g ∈ triArcs P₂) :
    g ∉ triArcs I₁ ∧ g ∉ triArcs I₂ := by
  constructor
  · intro hgI1
    have hc : I₁ ∈ contacts D M P₂ :=
      mem_contacts.mpr ⟨h1.1, Finset.not_disjoint_iff.mpr ⟨g, hg2, hgI1⟩⟩
    rw [h2.2.2, Finset.mem_singleton] at hc
    exact hne hc
  · intro hgI2
    have hc : I₂ ∈ contacts D M P₁ :=
      mem_contacts.mpr ⟨h2.1, Finset.not_disjoint_iff.mpr ⟨g, hg1, hgI2⟩⟩
    rw [h1.2.2, Finset.mem_singleton] at hc
    exact hne.symm hc

private lemma pentagon_rigidity_post_post {D : OrientedGraph V} {M : Finset (DirTri D)}
    (hM : IsLocallyOptTriPacking D 1 M) {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (postPrivArc D M I₁).2 = (postPrivArc D M I₂).1) :
    Disjoint (triArcs P₁) (triArcs P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, _, _, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h1).1
  obtain ⟨p₂, hp21, _, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h2).1
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  set e₁ := postPrivArc D M I₁
  set f₁ := prePrivArc D M I₁
  set e₂ := postPrivArc D M I₂
  have he1_adj : D.adj e₁.1 e₁.2 := adj_of_mem_triArcs (nextTriArc_mem _)
  have hf1_adj : D.adj f₁.1 f₁.2 := adj_of_mem_triArcs (prevTriArc_mem _)
  have ha2_adj : D.adj a₂.1 a₂.2 := adj_of_mem_triArcs (privArc_mem D M I₂)
  have hx : e₁.1 = a₁.2 := hd1.1
  have hy : e₂.1 = a₂.2 := hd2.1
  have hyw1 : f₁.1 = a₂.2 := hd1.2.2.1.symm.trans (hht.trans hy)
  have hw1 : f₁.2 = a₁.1 := hd1.2.1
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hx.trans (hEq.1.trans (hy.symm.trans hht.symm))) ▸ he1_adj)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj e₁.2 e₁.1 := by rw [hht, hy, hx, hEq.1]; exact hp21
    exact D.oriented _ _ he1_adj hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hgf1 : g = f₁ := by rw [hA, hEq.1, ← hyw1, ← hw1]
    exact hgI1 (hgf1 ▸ prevTriArc_mem _)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj a₂.2 a₂.1 := by rw [← hyw1, ← hEq.2, ← hw1]; exact hf1_adj
    exact D.oriented _ _ ha2_adj hrev

private lemma pentagon_rigidity_pre_pre {D : OrientedGraph V} {M : Finset (DirTri D)}
    (hM : IsLocallyOptTriPacking D 1 M) {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (prePrivArc D M I₁).2 = (prePrivArc D M I₂).1) :
    Disjoint (triArcs P₁) (triArcs P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, _, hp12, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h1).1
  obtain ⟨p₂, _, _, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h2).1
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  set f₁ := prePrivArc D M I₁
  set e₂ := postPrivArc D M I₂
  set f₂ := prePrivArc D M I₂
  have ha1_adj : D.adj a₁.1 a₁.2 := adj_of_mem_triArcs (privArc_mem D M I₁)
  have he2_adj : D.adj e₂.1 e₂.2 := adj_of_mem_triArcs (nextTriArc_mem _)
  have hf2_adj : D.adj f₂.1 f₂.2 := adj_of_mem_triArcs (prevTriArc_mem _)
  have hy1 : f₁.2 = a₁.1 := hd1.2.1
  have hz2 : f₂.2 = a₂.1 := hd2.2.1
  have he2_1 : e₂.1 = a₂.2 := hd2.1
  have he2_2 : e₂.2 = a₁.1 := hd2.2.2.1.trans (hht.symm.trans hy1)
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj a₁.2 a₁.1 := by rw [hEq.1, ← he2_1, ← he2_2]; exact he2_adj
    exact D.oriented _ _ ha1_adj hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hrev : D.adj f₂.2 f₂.1 := by rw [hz2, ← hEq.2, ← hht, hy1]; exact hp12
    exact D.oriented _ _ hf2_adj hrev
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hge2 : g = e₂ := by rw [hB, ← hEq.2, ← he2_1, ← he2_2]
    exact hgI2 (hge2 ▸ nextTriArc_mem _)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hht.symm.trans (hy1.trans (hEq.2.trans hz2.symm))) ▸ hf2_adj)

private lemma pentagon_rigidity_pre_post {D : OrientedGraph V} {M : Finset (DirTri D)}
    (hM : IsLocallyOptTriPacking D 1 M) {I₁ I₂ P₁ P₂ : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hht : (prePrivArc D M I₁).2 = (postPrivArc D M I₂).1) :
    Disjoint (triArcs P₁) (triArcs P₂) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, _, hp12, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h1).1
  obtain ⟨p₂, _, _, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h2).1
  set a₁ := privArc D M I₁
  set a₂ := privArc D M I₂
  have ha1_adj : D.adj a₁.1 a₁.2 := adj_of_mem_triArcs (privArc_mem D M I₁)
  have ha2_adj : D.adj a₂.1 a₂.2 := adj_of_mem_triArcs (privArc_mem D M I₂)
  have hy_eq : a₁.1 = a₂.2 := hd1.2.1.symm.trans (hht.trans hd2.1)
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.1.trans hy_eq.symm) ▸ ha1_adj)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have ha2_P1 : a₂ ∈ triArcs P₁ := by
      have hm : (p₁, a₁.1) ∈ triArcs P₁ := by rw [hP1_eq]; simp
      have hEqA : (p₁, a₁.1) = a₂ := Prod.ext hEq.2 hy_eq
      rwa [hEqA] at hm
    have hc : I₂ ∈ contacts D M P₁ :=
      mem_contacts.mpr ⟨h2.1, Finset.not_disjoint_iff.mpr ⟨a₂, ha2_P1, privArc_mem D M I₂⟩⟩
    rw [h1.2.2, Finset.mem_singleton] at hc
    exact hne.symm hc
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.1.trans hy_eq.symm) ▸ hp12)
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    exact D.loopless _ ((hEq.2.symm.trans hy_eq) ▸ ha2_adj)

omit [Fintype V] [DecidableEq V] in
private lemma hasRegFiveTour_of_ten_arcs {D : OrientedGraph V} {x u₂ y w₁ z : V}
    (h01 : D.adj x u₂) (h02 : D.adj x y) (h12 : D.adj u₂ y) (h13 : D.adj u₂ w₁)
    (h23 : D.adj y w₁) (h24 : D.adj y z) (h34 : D.adj w₁ z) (h30 : D.adj w₁ x)
    (h40 : D.adj z x) (h41 : D.adj z u₂) : HasRegFiveTour D := by
  let v : Fin 5 → V := ![x, u₂, y, w₁, z]
  have hfwd : ∀ i j : Fin 5, (j = i + 1 ∨ j = i + 2) → D.adj (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hij; decide) |
        (dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; assumption)
  have hinj : Function.Injective v := by
    intro i j heq
    by_contra hne_ij
    have htot : (j = i + 1 ∨ j = i + 2) ∨ (i = j + 1 ∨ i = j + 2) := by
      fin_cases i <;> fin_cases j <;> revert hne_ij <;> decide
    rcases htot with h | h
    · exact D.loopless _ (heq ▸ hfwd i j h)
    · exact D.loopless _ (heq ▸ hfwd j i h)
  refine ⟨⟨v, hinj⟩, fun i j => ⟨fun hadj => ?_, hfwd i j⟩⟩
  by_contra hnot
  have hor : i = j ∨ (i = j + 1 ∨ i = j + 2) := by
    fin_cases i <;> fin_cases j <;> revert hnot <;> decide
  rcases hor with rfl | hrev
  · exact D.loopless _ hadj
  · exact D.oriented _ _ hadj (hfwd j i hrev)

private lemma pentagon_rigidity_post_pre_forces_K5reg {D : OrientedGraph V}
    {M : Finset (DirTri D)} (hM : IsLocallyOptTriPacking D 1 M)
    {I₁ I₂ P₁ P₂ T : DirTri D} (hne : I₁ ≠ I₂)
    (h1 : IsPrivateComp D M I₁ P₁) (h2 : IsPrivateComp D M I₂ P₂)
    (hT1 : postPrivArc D M I₁ ∈ triArcs T) (hT2 : prePrivArc D M I₂ ∈ triArcs T)
    (hht : (postPrivArc D M I₁).2 = (prePrivArc D M I₂).1)
    (hnd : ¬ Disjoint (triArcs P₁) (triArcs P₂)) :
    HasRegFiveTour D := by
  obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.mp hnd
  have ⟨hgI1, hgI2⟩ := shared_arc_private_comps_outside hne h1 h2 hg1 hg2
  have hd1 := triArcs_decomp_of_mem (privArc_mem D M I₁)
  have hd2 := triArcs_decomp_of_mem (privArc_mem D M I₂)
  obtain ⟨p₁, hp11, hp12, _, _, hP1_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h1).1
  obtain ⟨p₂, _, hp22, _, _, hP2_eq⟩ :=
    exists_third_vert_of_mem_triArcs (private_comp_mem_privArc hM h2).1
  set a₁ := privArc D M I₁
  set e₁ := postPrivArc D M I₁
  set f₁ := prePrivArc D M I₁
  set a₂ := privArc D M I₂
  set e₂ := postPrivArc D M I₂
  set f₂ := prePrivArc D M I₂
  have ha1_adj : D.adj a₁.1 a₁.2 := adj_of_mem_triArcs (privArc_mem D M I₁)
  have he1_adj : D.adj e₁.1 e₁.2 := adj_of_mem_triArcs (postPrivArc_mem D M I₁)
  have hf1_adj : D.adj f₁.1 f₁.2 := adj_of_mem_triArcs (prePrivArc_mem D M I₁)
  have ha2_adj : D.adj a₂.1 a₂.2 := adj_of_mem_triArcs (privArc_mem D M I₂)
  have he2_adj : D.adj e₂.1 e₂.2 := adj_of_mem_triArcs (postPrivArc_mem D M I₂)
  have hf2_adj : D.adj f₂.1 f₂.2 := adj_of_mem_triArcs (prePrivArc_mem D M I₂)
  have he1_1 : e₁.1 = a₁.2 := hd1.1
  have hf1_2 : f₁.2 = a₁.1 := hd1.2.1
  have he1_2 : e₁.2 = f₁.1 := hd1.2.2.1
  have he2_1 : e₂.1 = a₂.2 := hd2.1
  have hf2_2 : f₂.2 = a₂.1 := hd2.2.1
  have he2_2 : e₂.2 = f₂.1 := hd2.2.2.1
  have hT_close : D.adj f₂.2 e₁.1 := by
    obtain ⟨q, hq1, hq2, _, _, hT_eq⟩ := exists_third_vert_of_mem_triArcs hT1
    have hf2_m : f₂ ∈ ({e₁, (e₁.2, q), (q, e₁.1)} : Finset (V × V)) := hT_eq ▸ hT2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf2_m
    rcases hf2_m with h | h | h
    · exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne) (postPrivArc_mem D M I₁)
        (by change e₁ ∈ triArcs I₂; rw [← h]; exact prePrivArc_mem D M I₂)).elim
    · have hq : f₂.2 = q := (Prod.mk.inj h).2
      rwa [hq]
    · have hloop : f₂.1 = e₁.2 := hht.symm
      rw [h] at hloop; exact (D.loopless _ (hloop ▸ hq1)).elim
  have hg1' : g = (a₁.2, p₁) ∨ g = (p₁, a₁.1) := by
    have hm : g ∈ ({a₁, (a₁.2, p₁), (p₁, a₁.1)} : Finset (V × V)) := hP1_eq ▸ hg1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI1 (privArc_mem D M I₁)).elim
    · exact Or.inl h
    · exact Or.inr h
  have hg2' : g = (a₂.2, p₂) ∨ g = (p₂, a₂.1) := by
    have hm : g ∈ ({a₂, (a₂.2, p₂), (p₂, a₂.1)} : Finset (V × V)) := hP2_eq ▸ hg2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | h | h
    · exact (hgI2 (privArc_mem D M I₂)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hg1' with hA | hA <;> rcases hg2' with hB | hB
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have he12 : e₁ = e₂ := Prod.ext (he1_1.trans (hEq.1.trans he2_1.symm)) (hht.trans he2_2.symm)
    exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne) (postPrivArc_mem D M I₁)
      (by change e₁ ∈ triArcs I₂; rw [he12]; exact postPrivArc_mem D M I₂)).elim
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hfwd : D.adj e₁.1 f₂.2 := by rw [he1_1, hf2_2, ← hEq.2]; exact hp11
    exact (D.oriented _ _ hfwd hT_close).elim
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have h01 : D.adj a₁.2 a₂.2 := by rw [← hEq.1]; exact hp11
    have h02 : D.adj a₁.2 e₁.2 := by rw [← he1_1]; exact he1_adj
    have h12 : D.adj a₂.2 e₁.2 := by rw [← he2_1, hht, ← he2_2]; exact he2_adj
    have h13 : D.adj a₂.2 a₁.1 := by rw [← hEq.1]; exact hp12
    have h23 : D.adj e₁.2 a₁.1 := by rw [he1_2, ← hf1_2]; exact hf1_adj
    have h24 : D.adj e₁.2 a₂.1 := by rw [hht, ← hf2_2]; exact hf2_adj
    have h34 : D.adj a₁.1 a₂.1 := by rw [hEq.2]; exact hp22
    have h40 : D.adj a₂.1 a₁.2 := by rw [← hf2_2, ← he1_1]; exact hT_close
    exact hasRegFiveTour_of_ten_arcs h01 h02 h12 h13 h23 h24 h34 ha1_adj h40 ha2_adj
  · have hEq := Prod.mk.inj (hA.symm.trans hB)
    have hf12 : f₁ = f₂ := Prod.ext (he1_2.symm.trans hht) (hf1_2.trans (hEq.2.trans hf2_2.symm))
    exact (Finset.disjoint_left.mp (hM.1 I₁ h1.1 I₂ h2.1 hne) (prePrivArc_mem D M I₁)
      (by change f₁ ∈ triArcs I₂; rw [hf12]; exact prePrivArc_mem D M I₂)).elim

/-- **Theorem 4A.3(2) (`doubleDropCover_isTriCover_of_no_regFiveTour`):**
Unbounded-multiplicity `K₅^reg`-free double-drop cover `C_both = A(M) \ (S⁺ ∪ S⁻)`:
under `¬ HasRegFiveTour D` and depth-`3` local optimality (`IsLocallyOptTriPacking D 3 M`),
`doubleDropCover D M` covers EVERY directed triangle of `D` with exact cardinality
`|M_priv| + 3 |M_free|`. -/
theorem doubleDropCover_isTriCover_of_no_regFiveTour
    {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V)
    (hK5 : ¬ HasRegFiveTour D) (M : Finset (DirTri D)) (hM : IsLocallyOptTriPacking D 3 M) :
    IsTriCover D (doubleDropCover D M) ∧
    (doubleDropCover D M).card = (privCenters D M).card + 3 * (freeCenters D M).card := by
  classical
  have hM1 : IsLocallyOptTriPacking D 1 M := isLocallyOptTriPacking_mono (by omega) hM
  constructor
  · intro T hdisj
    let S : Finset (V × V) := postPrivDropSet D M ∪ prePrivDropSet D M
    have hT_sub_S : ∀ e ∈ triArcs T, e ∈ packArcs D M → e ∈ S := fun e heT heM => by
      by_contra hnot
      exact Finset.disjoint_left.mp hdisj heT (Finset.mem_sdiff.mpr ⟨heM, hnot⟩)
    have hC_prop : ∀ I ∈ contacts D M T,
        I ∈ privCenters D M ∧ T ≠ I ∧
        ∃ d : V × V, d ∈ triArcs T ∧ d ∈ triArcs I ∧
          (d = postPrivArc D M I ∨ d = prePrivArc D M I) ∧
          ∀ e ∈ triArcs T, e ∈ triArcs I → e = d := by
      intro I hIC
      rcases mem_contacts.mp hIC with ⟨hIM, hnd⟩
      obtain ⟨e₀, he₀T, he₀I⟩ := Finset.not_disjoint_iff.mp hnd
      have hArc_classify : ∀ e ∈ triArcs T, e ∈ triArcs I →
          I ∈ privCenters D M ∧ (e = postPrivArc D M I ∨ e = prePrivArc D M I) := by
        intro e heT heI
        have heS : e ∈ S := hT_sub_S e heT (Finset.mem_biUnion.mpr ⟨I, hIM, heI⟩)
        rcases Finset.mem_union.mp heS with hpost | hpre
        · obtain ⟨J, hJpriv, hJe⟩ := Finset.mem_image.mp hpost
          have hIJ : I = J := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (hM.1 I hIM J (privCenters_subset D M hJpriv) hne)
              heI (hJe ▸ postPrivArc_mem D M J)
          exact ⟨hIJ ▸ hJpriv, Or.inl (hIJ ▸ hJe.symm)⟩
        · obtain ⟨J, hJpriv, hJe⟩ := Finset.mem_image.mp hpre
          have hIJ : I = J := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (hM.1 I hIM J (privCenters_subset D M hJpriv) hne)
              heI (hJe ▸ prePrivArc_mem D M J)
          exact ⟨hIJ ▸ hJpriv, Or.inr (hIJ ▸ hJe.symm)⟩
      have h0 := hArc_classify e₀ he₀T he₀I
      have hTI_ne : T ≠ I := fun heq => by
        subst heq
        have hd := triArcs_decomp_of_mem (privArc_mem D M T)
        rcases (hArc_classify (privArc D M T) (privArc_mem D M T) (privArc_mem D M T)).2 with
          h | h
        · exact hd.2.2.2.1 h.symm
        · exact hd.2.2.2.2.1 h.symm
      refine ⟨h0.1, hTI_ne, e₀, he₀T, he₀I, h0.2, fun e heT heI => ?_⟩
      by_contra hne
      exact hTI_ne (dirTri_unique_of_two_arcs hne heT he₀T heI he₀I)
    let C := contacts D M T
    have hexD : ∀ I : {I // I ∈ C}, ∃ d : V × V,
        d ∈ triArcs T ∧ d ∈ triArcs I.1 ∧
        (d = postPrivArc D M I.1 ∨ d = prePrivArc D M I.1) ∧
        ∀ e ∈ triArcs T, e ∈ triArcs I.1 → e = d := fun I => (hC_prop I.1 I.2).2.2
    choose d hdT hdI hdOr hdUniq using hexD
    have hC_card_le3 : C.card ≤ 3 := by
      have hinj : Function.Injective d := fun I₁ I₂ heq => by
        by_contra hne_sub
        have hne : I₁.1 ≠ I₂.1 := fun h => hne_sub (Subtype.ext h)
        exact Finset.disjoint_left.mp
          (hM.1 I₁.1 (mem_contacts.mp I₁.2).1 I₂.1 (mem_contacts.mp I₂.2).1 hne)
          (hdI I₁) (heq ▸ hdI I₂)
      calc C.card = Fintype.card {I // I ∈ C} := (Fintype.card_coe C).symm
        _ = ((Finset.univ : Finset {I // I ∈ C}).image d).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (triArcs T).card := Finset.card_le_card fun e he => by
            obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp he; exact hdT I
        _ = 3 := triArcs_card T
    have hexP : ∀ I : {I // I ∈ C}, ∃ P : DirTri D, IsPrivateComp D M I.1 P := fun I => by
      have hpriv := (hC_prop I.1 I.2).1
      unfold privCenters at hpriv
      exact (Finset.mem_filter.mp hpriv).2
    choose P hP using hexP
    have hP_disj_T : ∀ I : {I // I ∈ C}, Disjoint (triArcs (P I)) (triArcs T) := by
      intro I
      rw [Finset.disjoint_left]
      intro f hfP hfT
      have hd := triArcs_decomp_of_mem (privArc_mem D M I.1)
      have hne_ad : privArc D M I.1 ≠ d I := by
        rcases hdOr I with h | h
        · rw [h]; exact hd.2.2.2.1.symm
        · rw [h]; exact hd.2.2.2.2.1.symm
      have hf_not_I : f ∉ triArcs I.1 := fun hfI => by
        have h1 : f = privArc D M I.1 := (private_comp_mem_privArc hM1 (hP I)).2 f hfP hfI
        have h2 : f = d I := hdUniq I f hfT hfI
        exact hne_ad (h1.symm.trans h2)
      exact no_oriented_incidence_six_cycle (hP I).2.1 (hC_prop I.1 I.2).2.1 hne_ad
        (privArc_mem D M I.1) (hdI I) (private_comp_mem_privArc hM1 (hP I)).1 (hdT I)
        hfP hfT hf_not_I
    have hP_disj_P : ∀ I₁ I₂ : {I // I ∈ C}, I₁ ≠ I₂ →
        Disjoint (triArcs (P I₁)) (triArcs (P I₂)) := by
      intro I₁ I₂ hne_sub
      have hne : I₁.1 ≠ I₂.1 := fun h => hne_sub (Subtype.ext h)
      have hd_ne : d I₁ ≠ d I₂ := fun h =>
        Finset.disjoint_left.mp (hM.1 I₁.1 (hP I₁).1 I₂.1 (hP I₂).1 hne) (hdI I₁) (h ▸ hdI I₂)
      have hpair : ∀ (A B : {I // I ∈ C}), A.1 ≠ B.1 → (d A).2 = (d B).1 →
          Disjoint (triArcs (P A)) (triArcs (P B)) := by
        intro A B hAB hht
        rcases hdOr A with hA | hA <;> rcases hdOr B with hB | hB
        · exact pentagon_rigidity_post_post hM1 hAB (hP A) (hP B) (hA ▸ hB ▸ hht)
        · by_contra hnd
          exact hK5 (pentagon_rigidity_post_pre_forces_K5reg hM1 hAB (hP A) (hP B)
            (hA ▸ hdT A) (hB ▸ hdT B) (hA ▸ hB ▸ hht) hnd)
        · exact pentagon_rigidity_pre_post hM1 hAB (hP A) (hP B) (hA ▸ hB ▸ hht)
        · exact pentagon_rigidity_pre_pre hM1 hAB (hP A) (hP B) (hA ▸ hB ▸ hht)
      rcases two_distinct_triArcs_head_to_tail hd_ne (hdT I₁) (hdT I₂) with h12 | h21
      · exact hpair I₁ I₂ hne h12
      · exact (hpair I₂ I₁ hne.symm h21).symm
    let Ps : Finset (DirTri D) := (Finset.univ : Finset {I // I ∈ C}).image P
    have hP_inj : Function.Injective P := fun I₁ I₂ heq => by
      by_contra hne
      obtain ⟨e, he⟩ := triArcs_nonempty (P I₁)
      exact Finset.disjoint_left.mp (hP_disj_P I₁ I₂ hne) he (heq ▸ he)
    have hPs_card : Ps.card = C.card := by
      rw [Finset.card_image_of_injective _ hP_inj, Finset.card_univ, Fintype.card_coe]
    have hT_not_Ps : T ∉ Ps := fun hm => by
      obtain ⟨I, _, hPI⟩ := Finset.mem_image.mp hm
      obtain ⟨e, he⟩ := triArcs_nonempty T
      exact Finset.disjoint_left.mp (hP_disj_T I) (hPI ▸ he) he
    let Q : Finset (DirTri D) := insert T Ps
    have hQ_pack : IsArcDisjointTriPacking Q := by
      intro t₁ ht1 t₂ ht2 htne
      simp only [Q, Finset.mem_insert] at ht1 ht2
      rcases ht1 with rfl | h1P <;> rcases ht2 with rfl | h2P
      · exact (htne rfl).elim
      · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h2P; exact (hP_disj_T I).symm
      · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp h1P; exact hP_disj_T I
      · obtain ⟨I₁, _, rfl⟩ := Finset.mem_image.mp h1P
        obtain ⟨I₂, _, rfl⟩ := Finset.mem_image.mp h2P
        exact hP_disj_P I₁ I₂ (fun heq => htne (congrArg P heq))
    have hQ_card : Q.card = C.card + 1 := by
      rw [Finset.card_insert_of_notMem hT_not_Ps, hPs_card]
    have hfilt_sub : M.filter (fun J => ∃ R ∈ Q, ¬ Disjoint (triArcs J) (triArcs R)) ⊆ C := by
      intro J hJ
      rcases Finset.mem_filter.mp hJ with ⟨hJM, R, hRQ, hnd⟩
      rcases Finset.mem_insert.mp hRQ with rfl | hRPs
      · exact mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
      · obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hRPs
        have hc : J ∈ contacts D M (P I) := mem_contacts.mpr ⟨hJM, fun hd => hnd hd.symm⟩
        rw [(hP I).2.2, Finset.mem_singleton] at hc
        exact hc ▸ I.2
    have hfilt_le :
        (M.filter (fun J => ∃ R ∈ Q, ¬ Disjoint (triArcs J) (triArcs R))).card ≤ C.card :=
      Finset.card_le_card hfilt_sub
    exact hM.2 Q hQ_pack (by omega) (by omega)
  · have hsub_post : postPrivDropSet D M ⊆ packArcs D M := by
      intro e he
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, postPrivArc_mem D M I⟩
    have hsub_pre : prePrivDropSet D M ⊆ packArcs D M := by
      intro e he
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, prePrivArc_mem D M I⟩
    have hdisj_pp : Disjoint (postPrivDropSet D M) (prePrivDropSet D M) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨I₁, hI1, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨I₂, hI2, heq⟩ := Finset.mem_image.mp he2
      have hIeq : I₁ = I₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hM.1 I₁ (privCenters_subset D M hI1) I₂ (privCenters_subset D M hI2) hne)
          (postPrivArc_mem D M I₁) (heq ▸ prePrivArc_mem D M I₂)
      subst hIeq
      exact (triArcs_decomp_of_mem (privArc_mem D M I₁)).2.2.2.2.2.1 heq.symm
    have hcard_post : (postPrivDropSet D M).card = (privCenters D M).card := by
      refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
      by_contra hne
      exact Finset.disjoint_left.mp
        (hM.1 I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
        (postPrivArc_mem D M I₁) (heq ▸ postPrivArc_mem D M I₂)
    have hcard_pre : (prePrivDropSet D M).card = (privCenters D M).card := by
      refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
      by_contra hne
      exact Finset.disjoint_left.mp
        (hM.1 I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
        (prePrivArc_mem D M I₁) (heq ▸ prePrivArc_mem D M I₂)
    rw [doubleDropCover, Finset.card_sdiff_of_subset (Finset.union_subset hsub_post hsub_pre),
      Finset.card_union_of_disjoint hdisj_pp, packArcs_card hM.1, hcard_post, hcard_pre,
      ← card_priv_add_free D M]
    omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.doubleDropCover_isTriCover_of_no_regFiveTour' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doubleDropCover_isTriCover_of_no_regFiveTour

omit [Fintype V] [DecidableEq V] in
/-- Exact rational directed-cut potential `Φ(x) = ∑_{(u, v) ∈ E} (1 - x_u) x_v` over `ℚ`. -/
private def cutPhi (E : Finset (V × V)) (x : V → ℚ) : ℚ :=
  ∑ e ∈ E, (1 - x e.1) * x e.2

omit [Fintype V] in
private lemma pipage_pair_step {D : OrientedGraph V} {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) {u v : V} (huvE : (u, v) ∈ E)
    (x : V → ℚ) (hxu : x u = 1 / 2) (hxv : x v = 1 / 2) :
    let x₁ : V → ℚ := fun w => if w = u then 0 else if w = v then 1 else x w
    let x₂ : V → ℚ := fun w => if w = u then 1 else if w = v then 0 else x w
    cutPhi E x₁ + cutPhi E x₂ = 2 * cutPhi E x + 1 / 2 := by
  intro x₁ x₂
  have huv_adj : D.adj u v := hE (u, v) huvE
  have hvu_not : (v, u) ∉ E := fun h => D.oriented u v huv_adj (hE (v, u) h)
  have hdiff : cutPhi E x₁ + cutPhi E x₂ - 2 * cutPhi E x =
      ∑ e ∈ E, if e = (u, v) then (1 / 2 : ℚ) else 0 := by
    simp only [cutPhi, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rcases e with ⟨p, q⟩
    have hpq : p ≠ q := fun h => D.loopless _ (h ▸ hE (p, q) he)
    by_cases hpu : p = u
    · subst hpu
      by_cases hqv : q = v
      · subst hqv
        have hqp : q ≠ p := Ne.symm hpq
        simp only [x₁, x₂, ↓reduceIte, hqp, hxu, hxv]
        norm_num
      · have hqu : q ≠ p := Ne.symm hpq
        have hne_pair : (p, q) ≠ (p, v) := fun h => hqv (Prod.mk.inj h).2
        simp only [x₁, x₂, ↓reduceIte, hqu, hqv, hne_pair, hxu]
        ring
    · by_cases hpv : p = v
      · subst hpv
        by_cases hqu : q = u
        · subst hqu; exact (hvu_not he).elim
        · have hqv : q ≠ p := Ne.symm hpq
          have hne_pair : (p, q) ≠ (u, p) := fun h => hpu (Prod.mk.inj h).1
          simp only [x₁, x₂, ↓reduceIte, hpu, hqu, hqv, hne_pair, hxv]
          ring
      · have hne_pair : (p, q) ≠ (u, v) := fun h => hpu (Prod.mk.inj h).1
        by_cases hqu : q = u
        · subst hqu
          simp only [x₁, x₂, ↓reduceIte, hpu, hpv, hne_pair, hxu]
          ring
        · by_cases hqv : q = v
          · subst hqv
            simp only [x₁, x₂, ↓reduceIte, hpu, hpv, hqu, hne_pair, hxv]
            ring
          · simp only [x₁, x₂, ↓reduceIte, hpu, hpv, hqu, hqv, hne_pair]
            ring
  rw [Finset.sum_ite_eq'] at hdiff
  simp only [huvE, ↓reduceIte] at hdiff
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma pipage_phase1 {D : OrientedGraph V} {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) :
    ∀ L : List (V × V), L.Nodup → (∀ e ∈ L, e ∈ E) →
      (∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ →
        e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) →
      ∀ x : V → ℚ, (∀ e ∈ L, x e.1 = 1 / 2 ∧ x e.2 = 1 / 2) →
      ∃ x' : V → ℚ,
        cutPhi E x + (L.length : ℚ) / 4 ≤ cutPhi E x' ∧
        (∀ v : V, (∃ e ∈ L, v = e.1 ∨ v = e.2) → x' v = 0 ∨ x' v = 1) ∧
        (∀ v : V, (∀ e ∈ L, v ≠ e.1 ∧ v ≠ e.2) → x' v = x v) := by
  classical
  intro L
  induction L with
  | nil =>
    intro _ _ _ x _
    refine ⟨x, by simp, fun _ h => ?_, fun _ _ => rfl⟩
    rcases h with ⟨_, hmem, _⟩
    cases hmem
  | cons a rest ih =>
    intro hnd hsub hvd x hx
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hrest_nd⟩
    rcases a with ⟨u, v⟩
    have huvE : (u, v) ∈ E := hsub (u, v) (List.mem_cons_self ..)
    have huv_ne : u ≠ v := fun h => D.loopless _ (h ▸ hE (u, v) huvE)
    have hxy := hx (u, v) (List.mem_cons_self ..)
    let x₁ : V → ℚ := fun w => if w = u then 0 else if w = v then 1 else x w
    let x₂ : V → ℚ := fun w => if w = u then 1 else if w = v then 0 else x w
    have hstep := pipage_pair_step hE huvE x hxy.1 hxy.2
    have hpick : ∃ y : V → ℚ,
        cutPhi E x + 1 / 4 ≤ cutPhi E y ∧
        (y u = 0 ∨ y u = 1) ∧ (y v = 0 ∨ y v = 1) ∧
        (∀ w : V, w ≠ u → w ≠ v → y w = x w) := by
      by_cases h12 : cutPhi E x₁ ≥ cutPhi E x₂
      · refine ⟨x₁, by linarith, Or.inl (by simp [x₁]),
          Or.inr (by simp [x₁, huv_ne.symm]), fun w hwu hwv => by simp [x₁, hwu, hwv]⟩
      · refine ⟨x₂, by linarith, Or.inr (by simp [x₂]),
          Or.inl (by simp [x₂, huv_ne.symm]), fun w hwu hwv => by simp [x₂, hwu, hwv]⟩
    obtain ⟨y, hy_phi, hy_u, hy_v, hy_rest⟩ := hpick
    have hy_on_rest : ∀ e ∈ rest, y e.1 = 1 / 2 ∧ y e.2 = 1 / 2 := by
      intro e he
      have hne : (u, v) ≠ e := fun h => ha_not (h ▸ he)
      have hdisj := hvd (u, v) (List.mem_cons_self ..) e (List.mem_cons_of_mem _ he) hne
      have hxe := hx e (List.mem_cons_of_mem _ he)
      exact ⟨(hy_rest e.1 hdisj.1.symm hdisj.2.2.1.symm).trans hxe.1,
        (hy_rest e.2 hdisj.2.1.symm hdisj.2.2.2.symm).trans hxe.2⟩
    obtain ⟨x', hx'_phi, hx'_bin, hx'_fix⟩ := ih hrest_nd
      (fun e he => hsub e (List.mem_cons_of_mem _ he))
      (fun e₁ h1 e₂ h2 hne =>
        hvd e₁ (List.mem_cons_of_mem _ h1) e₂ (List.mem_cons_of_mem _ h2) hne)
      y hy_on_rest
    refine ⟨x', ?_, ?_, ?_⟩
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
    · intro w hw
      rcases hw with ⟨e, heL, hwe⟩
      rcases List.mem_cons.mp heL with rfl | heR
      · have hnot_in_rest : ∀ e' ∈ rest, w ≠ e'.1 ∧ w ≠ e'.2 := by
          intro e' he'
          have hne : (u, v) ≠ e' := fun h => ha_not (h ▸ he')
          have hd := hvd (u, v) (List.mem_cons_self ..) e' (List.mem_cons_of_mem _ he') hne
          rcases hwe with rfl | rfl
          · exact ⟨hd.1, hd.2.1⟩
          · exact ⟨hd.2.2.1, hd.2.2.2⟩
        rw [hx'_fix w hnot_in_rest]
        rcases hwe with rfl | rfl
        · exact hy_u
        · exact hy_v
      · exact hx'_bin w ⟨e, heR, hwe⟩
    · intro w hw
      have hwu : w ≠ u := (hw (u, v) (List.mem_cons_self ..)).1
      have hwv : w ≠ v := (hw (u, v) (List.mem_cons_self ..)).2
      have hrest_w : ∀ e ∈ rest, w ≠ e.1 ∧ w ≠ e.2 :=
        fun e he => hw e (List.mem_cons_of_mem _ he)
      exact (hx'_fix w hrest_w).trans (hy_rest w hwu hwv)

omit [Fintype V] in
private lemma pipage_single_step {D : OrientedGraph V} {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) (u : V) (x : V → ℚ) (hxu : x u = 1 / 2) :
    let x₀ : V → ℚ := fun w => if w = u then 0 else x w
    let x₁ : V → ℚ := fun w => if w = u then 1 else x w
    cutPhi E x₀ + cutPhi E x₁ = 2 * cutPhi E x := by
  intro x₀ x₁
  simp only [cutPhi, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases e with ⟨p, q⟩
  have hpq : p ≠ q := fun h => D.loopless _ (h ▸ hE (p, q) he)
  by_cases hpu : p = u
  · subst hpu
    have hqu : q ≠ p := Ne.symm hpq
    simp only [x₀, x₁, ↓reduceIte, hqu, hxu]
    ring
  · by_cases hqu : q = u
    · subst hqu
      simp only [x₀, x₁, ↓reduceIte, hpu, hxu]
      ring
    · simp only [x₀, x₁, ↓reduceIte, hpu, hqu]
      ring

omit [Fintype V] [DecidableEq V] in
private lemma pipage_phase2 {D : OrientedGraph V} {E : Finset (V × V)}
    (hE : ∀ e ∈ E, D.adj e.1 e.2) :
    ∀ S : Finset V, ∀ x : V → ℚ,
      (∀ v ∈ S, x v = 1 / 2) → (∀ v ∉ S, x v = 0 ∨ x v = 1) →
      ∃ x' : V → ℚ, cutPhi E x ≤ cutPhi E x' ∧ ∀ v : V, x' v = 0 ∨ x' v = 1 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro x _ hbin
    exact ⟨x, le_rfl, fun v => hbin v (Finset.notMem_empty v)⟩
  | @insert u s hu ih =>
    intro x hhalf hbin
    have hxu : x u = 1 / 2 := hhalf u (Finset.mem_insert_self u s)
    let x₀ : V → ℚ := fun w => if w = u then 0 else x w
    let x₁ : V → ℚ := fun w => if w = u then 1 else x w
    have hstep := pipage_single_step hE u x hxu
    have hpick : ∃ y : V → ℚ,
        cutPhi E x ≤ cutPhi E y ∧ (y u = 0 ∨ y u = 1) ∧ ∀ w : V, w ≠ u → y w = x w := by
      by_cases h01 : cutPhi E x₀ ≥ cutPhi E x₁
      · exact ⟨x₀, by linarith, Or.inl (by simp [x₀]), fun w hw => by simp [x₀, hw]⟩
      · exact ⟨x₁, by linarith, Or.inr (by simp [x₁]), fun w hw => by simp [x₁, hw]⟩
    obtain ⟨y, hy_phi, hy_u, hy_rest⟩ := hpick
    have hy_half : ∀ v ∈ s, y v = 1 / 2 := fun v hv => by
      have hvu : v ≠ u := fun h => hu (h ▸ hv)
      exact (hy_rest v hvu).trans (hhalf v (Finset.mem_insert_of_mem hv))
    have hy_bin : ∀ v ∉ s, y v = 0 ∨ y v = 1 := fun v hv => by
      by_cases hvu : v = u
      · exact hvu ▸ hy_u
      · rw [hy_rest v hvu]
        exact hbin v (fun hm => by
          rcases Finset.mem_insert.mp hm with h | h
          · exact hvu h
          · exact hv h)
    obtain ⟨x', hx'_phi, hx'_bin⟩ := ih y hy_half hy_bin
    exact ⟨x', hy_phi.trans hx'_phi, hx'_bin⟩

/-- **Theorem 4A.3(3) (`matching_seeded_pipage_cutDrop_bound`):**
Matching-seeded deterministic pair-convex Pipage rounding over `ℚ` (zero `ℝ`!):
for any depth-`1` locally optimal packing `M` and any vertex-disjoint arc matching
`M_arc ⊆ eligibleDropArcs D M`, there exists a vertex bipartition `b : V → Bool` whose valid
cover `cutDropCover D M b` satisfies
`4 * |C(b)| ≤ 10 * |M_priv| + 9 * |M_free| - |M_arc|`. -/
theorem matching_seeded_pipage_cutDrop_bound
    {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V)
    (M : Finset (DirTri D)) (hM : IsLocallyOptTriPacking D 1 M)
    (M_arc : Finset (V × V)) (hsub : M_arc ⊆ eligibleDropArcs D M)
    (hmatch : IsVertexDisjointArcs M_arc) :
    ∃ b : V → Bool, IsTriCover D (cutDropCover D M b) ∧
      4 * (cutDropCover D M b).card ≤
        10 * (privCenters D M).card + 9 * (freeCenters D M).card - M_arc.card := by
  classical
  let E : Finset (V × V) := eligibleDropArcs D M
  have hE_adj : ∀ e ∈ E, D.adj e.1 e.2 := fun e he =>
    adj_of_mem_packArcs (Finset.mem_sdiff.mp he).1
  have hE_card : E.card = 2 * (privCenters D M).card + 3 * (freeCenters D M).card := by
    have hsub_priv : (privCenters D M).image (privArc D M) ⊆ packArcs D M := by
      intro e he
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_biUnion.mpr ⟨I, privCenters_subset D M hI, privArc_mem D M I⟩
    have hcard_priv : ((privCenters D M).image (privArc D M)).card = (privCenters D M).card := by
      refine Finset.card_image_of_injOn fun I₁ h1 I₂ h2 heq => ?_
      by_contra hne
      exact Finset.disjoint_left.mp
        (hM.1 I₁ (privCenters_subset D M h1) I₂ (privCenters_subset D M h2) hne)
        (privArc_mem D M I₁) (heq ▸ privArc_mem D M I₂)
    rw [show E = eligibleDropArcs D M from rfl, eligibleDropArcs,
      Finset.card_sdiff_of_subset hsub_priv, packArcs_card hM.1, hcard_priv,
      ← card_priv_add_free D M]
    omega
  let x₀ : V → ℚ := fun _ => 1 / 2
  have hx₀_phi : cutPhi E x₀ = (E.card : ℚ) / 4 := by
    simp only [cutPhi, x₀]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  let L : List (V × V) := M_arc.toList
  have hL_len : L.length = M_arc.card := Finset.length_toList M_arc
  obtain ⟨x₁, hx1_phi, hx1_bin, hx1_fix⟩ := pipage_phase1 hE_adj L (Finset.nodup_toList M_arc)
    (fun e he => hsub (Finset.mem_toList.mp he))
    (fun e₁ h1 e₂ h2 hne => hmatch e₁ (Finset.mem_toList.mp h1) e₂ (Finset.mem_toList.mp h2) hne)
    x₀ (fun _ _ => ⟨rfl, rfl⟩)
  let S : Finset V := Finset.univ.filter fun v => ∀ e ∈ L, v ≠ e.1 ∧ v ≠ e.2
  have hx1_half : ∀ v ∈ S, x₁ v = 1 / 2 := fun v hv =>
    hx1_fix v (Finset.mem_filter.mp hv).2
  have hx1_out_bin : ∀ v ∉ S, x₁ v = 0 ∨ x₁ v = 1 := fun v hv => by
    have hnot : ¬ ∀ e ∈ L, v ≠ e.1 ∧ v ≠ e.2 :=
      fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    push Not at hnot
    obtain ⟨e, heL, hve⟩ := hnot
    refine hx1_bin v ⟨e, heL, ?_⟩
    by_cases h1 : v = e.1
    · exact Or.inl h1
    · exact Or.inr (hve h1)
  obtain ⟨x₂, hx2_phi, hx2_bin⟩ := pipage_phase2 hE_adj S x₁ hx1_half hx1_out_bin
  let b : V → Bool := fun v => decide (x₂ v = 1)
  have hphi_eq_card : cutPhi E x₂ = ((cutDropSet D M b).card : ℚ) := by
    have hterm : ∀ e ∈ E, (1 - x₂ e.1) * x₂ e.2 =
        if b e.1 = false ∧ b e.2 = true then (1 : ℚ) else 0 := by
      intro e _
      rcases hx2_bin e.1 with h1 | h1 <;> rcases hx2_bin e.2 with h2 | h2
      · simp [b, h1, h2]
      · simp [b, h1, h2]
      · simp [b, h1, h2]
      · simp [b, h1, h2]
    rw [cutPhi, Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rfl
  have hboundQ : ((E.card + M_arc.card : ℕ) : ℚ) ≤ ((4 * (cutDropSet D M b).card : ℕ) : ℚ) := by
    push_cast
    rw [hx₀_phi, hL_len] at hx1_phi
    rw [hphi_eq_card] at hx2_phi
    linarith
  have hboundN : E.card + M_arc.card ≤ 4 * (cutDropSet D M b).card := Nat.cast_le.mp hboundQ
  refine ⟨b, (localOpt_one_private_arc_and_cutDropCover D M hM b).2, ?_⟩
  have hsub_cut : cutDropSet D M b ⊆ packArcs D M :=
    (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have hcov_card : (cutDropCover D M b).card + (cutDropSet D M b).card = (packArcs D M).card :=
    Finset.card_sdiff_add_card_eq_card hsub_cut
  have hpack_card : (packArcs D M).card =
      3 * (privCenters D M).card + 3 * (freeCenters D M).card := by
    rw [packArcs_card hM.1, ← card_priv_add_free D M]; omega
  omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.matching_seeded_pipage_cutDrop_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matching_seeded_pipage_cutDrop_bound

/-- **Theorem 4A.3(2) Corollaries (`k5RegFree_seven_thirds_cover_of_localOpt3`):**
On every `K₅^reg`-free oriented graph `D` and depth-`3` locally optimal triangle packing `M`:
1. Blending `doubleDropCover` (`|M_priv| + 3 |M_free|`) and `matching_seeded_pipage_cutDrop_bound`
   yields a valid cover `C` with `3 * |C| ≤ 7 * |M|` (`7/3 < 12/5`).
2. Whenever `|M| ≤ 2 |M_priv|`, `doubleDropCover D M` achieves exact `|C_both| ≤ 2 |M|`! -/
theorem k5RegFree_seven_thirds_cover_of_localOpt3
    {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V)
    (hK5 : ¬ HasRegFiveTour D) (M : Finset (DirTri D)) (hM : IsLocallyOptTriPacking D 3 M) :
    (∃ C : Finset (V × V), IsTriCover D C ∧ 3 * C.card ≤ 7 * M.card) ∧
    (M.card ≤ 2 * (privCenters D M).card → (doubleDropCover D M).card ≤ 2 * M.card) := by
  have hM1 : IsLocallyOptTriPacking D 1 M := isLocallyOptTriPacking_mono (by omega) hM
  obtain ⟨hD_cov, hD_card⟩ := doubleDropCover_isTriCover_of_no_regFiveTour D hK5 M hM
  obtain ⟨b, hB_cov, hB_card⟩ := matching_seeded_pipage_cutDrop_bound D M hM1 ∅
    (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim)
  simp only [Finset.card_empty, Nat.sub_zero] at hB_card
  have hsum : (privCenters D M).card + (freeCenters D M).card = M.card := card_priv_add_free D M
  constructor
  · by_cases hle : (doubleDropCover D M).card ≤ (cutDropCover D M b).card
    · exact ⟨doubleDropCover D M, hD_cov, by omega⟩
    · exact ⟨cutDropCover D M b, hB_cov, by omega⟩
  · intro hrich
    omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.k5RegFree_seven_thirds_cover_of_localOpt3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms k5RegFree_seven_thirds_cover_of_localOpt3

end LocalSearchAndPipage

/-! ## Section 4: Strikes 4B.1–4B.4 — Exact `dtw ≤ 1` Erdős–Pósa / BT, Tournament Haven Lift,
`dtw ≤ 2` Structure, & Sharp `mwl ≤ 2τ + 1` -/

section DirectedTreewidthAndMWL

/-- A loopless directed graph on vertex type `V` (digons `u → v` and `v → u` are allowed). -/
structure Digraph (V : Type*) where
  /-- Directed adjacency relation (`adj u v` means `u → v`). -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

/-- Induced subdigraph on a finite vertex subset `W : Finset V`. -/
def induce {V : Type*} (D : Digraph V) (W : Finset V) : Digraph {v : V // v ∈ W} where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

/-- Out-neighborhood of a vertex `v` in `D`. -/
noncomputable def outNeighbors {V : Type*} [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun w => D.adj v w)

/-- Directed reachability restricted to a vertex subset `S`. -/
def ReachesIn {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

/-- Positive-length directed walk restricted to `S`. -/
def PosReachesIn {V : Type*} (D : Digraph V) (S : Finset V) (u v : V) : Prop :=
  Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) u v

/-- A vertex subset `S` is acyclic iff it contains no positive-length closed directed walk. -/
def IsAcyclicOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ u : V, ¬ D.PosReachesIn S u u

/-- `F` is a feedback vertex set of `D` (`D \ F` is acyclic). -/
def IsFVS {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (F : Finset V) : Prop :=
  D.IsAcyclicOn (Finset.univ \ F)

/-- A subset `S` is strongly connected in `D` iff it is nonempty and every pair mutually
reaches within `S`. -/
def IsStronglyConnectedOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, D.ReachesIn S u v

/-- The strongly connected component of `u` inside `D[S]`. -/
noncomputable def sccOf {V : Type*} (D : Digraph V) (S : Finset V) (u : V) : Finset V := by
  classical
  exact S.filter (fun v => D.ReachesIn S u v ∧ D.ReachesIn S v u)

/-- `C` is an SCC of `D[S]` iff `C = D.sccOf S u` for some `u ∈ S`. -/
def IsSCC {V : Type*} (D : Digraph V) (S C : Finset V) : Prop :=
  ∃ u ∈ S, C = D.sccOf S u

/-- `S` is `Z`-normal in `D` iff no directed walk in `D \ Z` leaves `S` and returns to `S`. -/
def IsZNormal {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S Z : Finset V) : Prop :=
  ∀ a ∈ S \ Z, ∀ b ∈ (Finset.univ \ Z) \ S, ∀ c ∈ S \ Z,
    ¬ (D.ReachesIn (Finset.univ \ Z) a b ∧ D.ReachesIn (Finset.univ \ Z) b c)

end Digraph

/-- A simple directed cycle in `D` of length at least `2`. -/
structure DirCycle {V : Type*} (D : Digraph V) where
  /-- Cyclic vertex sequence without repeats. -/
  seq : List V
  /-- Every simple cycle in a loopless digraph has length at least `2`. -/
  two_le_length : 2 ≤ seq.length
  /-- Distinct vertices along the cycle. -/
  nodup : seq.Nodup
  /-- Each vertex has a directed arc to the next vertex modulo `seq.length`. -/
  adj_cyclic : ∀ (i : ℕ) (hi : i < seq.length),
    D.adj (seq[i]'hi) (seq[(i + 1) % seq.length]'(Nat.mod_lt _ (by omega)))

/-- Vertex set of a simple directed cycle. -/
def DirCycle.verts {V : Type*} [DecidableEq V] {D : Digraph V} (C : DirCycle D) : Finset V :=
  C.seq.toFinset

/-- `D` contains `k` pairwise vertex-disjoint simple directed cycles (`ν_cyc(D) ≥ k`). -/
def Digraph.HasDisjointCycles {V : Type*} [DecidableEq V] (D : Digraph V) (k : ℕ) : Prop :=
  ∃ cycs : Fin k → DirCycle D, ∀ i j : Fin k, i ≠ j → Disjoint (cycs i).verts (cycs j).verts

/-- Structural rose-tree encoding of a JRST directed tree decomposition `(T, r₀, β, γ)`:
each node holds a bag `bag : Finset V` and a list of `(guard, childSubtree)` pairs. -/
inductive ArbTree (V : Type*) where
  /-- A node with vertex bag `bag` and guarded child subtrees `children`. -/
  | node (bag : Finset V) (children : List (Finset V × ArbTree V)) : ArbTree V

namespace ArbTree

/-- Vertex bag at the root of an `ArbTree`. -/
def bag {V : Type*} : ArbTree V → Finset V
  | .node b _ => b

/-- List of `(guard, child)` pairs of the root of an `ArbTree`. -/
def children {V : Type*} : ArbTree V → List (Finset V × ArbTree V)
  | .node _ ch => ch

/-- Union of all outgoing guards on edges incident to a node. -/
def outGuards {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Finset V
  | [] => ∅
  | (g, _) :: rest => g ∪ outGuards rest

mutual
/-- Union of all vertex bags in an `ArbTree`. -/
def verts {V : Type*} [DecidableEq V] : ArbTree V → Finset V
  | .node b ch => b ∪ vertsList ch

/-- Union of all vertex bags across a list of guarded child subtrees. -/
def vertsList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Finset V
  | [] => ∅
  | (_, c) :: rest => c.verts ∪ vertsList rest
end

mutual
/-- Number of nodes in an `ArbTree`. -/
def size {V : Type*} : ArbTree V → ℕ
  | .node _ ch => 1 + sizeList ch

/-- Total number of nodes across a list of child subtrees. -/
def sizeList {V : Type*} : List (Finset V × ArbTree V) → ℕ
  | [] => 0
  | (_, c) :: rest => c.size + sizeList rest
end

/-- Extended bag `Γ(t) = inGuard ∪ β(t) ∪ ⋃_{e = (t, c)} γ(e)`. -/
def gamma {V : Type*} [DecidableEq V] (inG : Finset V) : ArbTree V → Finset V
  | .node b ch => inG ∪ b ∪ outGuards ch

mutual
/-- Maximum cardinality of `Γ(t)` across all nodes `t` in the subtree (given incoming guard
`inG`). -/
def maxGamma {V : Type*} [DecidableEq V] (inG : Finset V) : ArbTree V → ℕ
  | .node b ch => max (inG ∪ b ∪ outGuards ch).card (maxGammaList ch)

/-- Maximum `maxGamma` across a list of guarded child subtrees. -/
def maxGammaList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → ℕ
  | [] => 0
  | (g, c) :: rest => max (c.maxGamma g) (maxGammaList rest)
end

mutual
/-- All vertex bags in the `ArbTree` are pairwise disjoint. -/
def IsPartition {V : Type*} [DecidableEq V] : ArbTree V → Prop
  | .node b ch => Disjoint b (vertsList ch) ∧ IsPartitionList ch

/-- Pairwise disjointness across a list of child subtrees. -/
def IsPartitionList {V : Type*} [DecidableEq V] : List (Finset V × ArbTree V) → Prop
  | [] => True
  | (_, c) :: rest => Disjoint c.verts (vertsList rest) ∧ c.IsPartition ∧ IsPartitionList rest
end

mutual
/-- Every tree edge `(g, c)` satisfies JRST guard-normality (`D.IsZNormal c.verts g`). -/
def IsNormal {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) : ArbTree V → Prop
  | .node _ ch => IsNormalList D ch

/-- Guard-normality across a list of guarded child subtrees. -/
def IsNormalList {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    List (Finset V × ArbTree V) → Prop
  | [] => True
  | (g, c) :: rest => D.IsZNormal c.verts g ∧ c.IsNormal D ∧ IsNormalList D rest
end

/-- `T` is a valid JRST directed tree decomposition of `D` partitioning vertex subset `W`. -/
def IsDirTreeDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (W : Finset V) (T : ArbTree V) : Prop :=
  T.verts = W ∧ T.IsPartition ∧ T.IsNormal D

/-- `(d, gd)` is a strict guarded descendant subtree of `T`. -/
inductive IsStrictDesc {V : Type*} : ArbTree V → Finset V → ArbTree V → Prop where
  /-- Direct guarded child `(gd, d)` of a node. -/
  | child {b : Finset V} {ch : List (Finset V × ArbTree V)} {gd : Finset V} {d : ArbTree V} :
      (gd, d) ∈ ch → IsStrictDesc (.node b ch) gd d
  /-- Strict descendant inside a guarded child `(g, c)`. -/
  | trans {b : Finset V} {ch : List (Finset V × ArbTree V)} {g gd : Finset V}
      {c d : ArbTree V} :
      (g, c) ∈ ch → IsStrictDesc c gd d → IsStrictDesc (.node b ch) gd d

end ArbTree

/-- `(T, gIn)` is a deepest cyclic subtree of a decomposition of `D`: `T.verts \ gIn` contains
a directed cycle, while `d.verts \ gd` is acyclic for every strict descendant `(d, gd)`. -/
def IsDeepestCyclic {V : Type*} [DecidableEq V]
    (D : Digraph V) (T : ArbTree V) (gIn : Finset V) : Prop :=
  ¬ D.IsAcyclicOn (T.verts \ gIn) ∧
  ∀ (d : ArbTree V) (gd : Finset V), T.IsStrictDesc gd d → D.IsAcyclicOn (d.verts \ gd)

/-- `D` has directed treewidth at most `w` (`∃` valid `ArbTree` with `max |Γ(t)| ≤ w + 1`). -/
def Digraph.dtwLe {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (w : ℕ) : Prop :=
  ∃ T : ArbTree V, T.IsDirTreeDecomp D Finset.univ ∧ T.maxGamma ∅ ≤ w + 1

/-- A directed haven of order `k` in `D` assigns to each separator `Z` of size `< k` an SCC
`h Z` of `D \ Z` monotonically (`Z₁ ⊆ Z₂ ⇒ h Z₂ ⊆ h Z₁`). -/
def Digraph.IsDirectedHaven {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (h : ∀ Z : Finset V, Z.card < k → Finset V) : Prop :=
  (∀ (Z : Finset V) (hZ : Z.card < k), D.IsSCC (Finset.univ \ Z) (h Z hZ)) ∧
  (∀ (Z₁ Z₂ : Finset V) (h₁ : Z₁.card < k) (h₂ : Z₂.card < k),
    Z₁ ⊆ Z₂ → h Z₂ h₂ ⊆ h Z₁ h₁)

/-- `D` admits a directed haven of order `k`. -/
def Digraph.HasDirectedHaven {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) : Prop :=
  ∃ h : ∀ Z : Finset V, Z.card < k → Finset V, D.IsDirectedHaven k h

/-! ### Private Reachability, Cycle, SCC, and `ArbTree` Helpers -/

private lemma mem_outNeighbors {V : Type*} [Fintype V] {D : Digraph V} {u v : V} :
    v ∈ D.outNeighbors u ↔ D.adj u v := by
  classical
  simp [Digraph.outNeighbors]

private lemma reachesIn_refl {V : Type*} {D : Digraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    D.ReachesIn S u u :=
  ⟨hu, hu, Relation.ReflTransGen.refl⟩

private lemma reachesIn_single {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) (h : D.adj u v) : D.ReachesIn S u v :=
  ⟨hu, hv, Relation.ReflTransGen.single ⟨hu, hv, h⟩⟩

private lemma reachesIn_trans {V : Type*} {D : Digraph V} {S : Finset V} {u v w : V}
    (h1 : D.ReachesIn S u v) (h2 : D.ReachesIn S v w) : D.ReachesIn S u w :=
  ⟨h1.1, h2.2.1, h1.2.2.trans h2.2.2⟩

private lemma reachesIn_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : D.ReachesIn S₁ u v) : D.ReachesIn S₂ u v := by
  rcases h with ⟨hu, hv, hgen⟩
  refine ⟨hsub hu, hsub hv, ?_⟩
  induction hgen with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (ih hstep.1).tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private lemma posReachesIn_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂)
    {u v : V} (h : D.PosReachesIn S₁ u v) : D.PosReachesIn S₂ u v := by
  induction h with
  | single hstep => exact Relation.TransGen.single ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩
  | tail _ hstep ih => exact ih.tail ⟨hsub hstep.1, hsub hstep.2.1, hstep.2.2⟩

private lemma posReachesIn_trans_reachesIn {V : Type*} {D : Digraph V} {S : Finset V} {u v w : V}
    (h1 : D.PosReachesIn S u v) (h2 : D.ReachesIn S v w) : D.PosReachesIn S u w := by
  rcases h2 with ⟨_, _, hgen⟩
  induction hgen with
  | refl => exact h1
  | tail _ hstep ih => exact (ih hstep.1).tail hstep

private lemma reachesIn_trans_posReachesIn {V : Type*} {D : Digraph V} {S : Finset V} {u v w : V}
    (h1 : D.ReachesIn S u v) (h2 : D.PosReachesIn S v w) : D.PosReachesIn S u w := by
  rcases h1 with ⟨_, _, hgen⟩
  induction hgen using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head hstep _ ih => exact Relation.TransGen.head hstep (ih hstep.2.1)

private lemma posReachesIn_of_reachesIn_ne {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (h : D.ReachesIn S u v) (hne : u ≠ v) : D.PosReachesIn S u v := by
  rcases Relation.ReflTransGen.cases_head h.2.2 with rfl | ⟨_, hstep, hrest⟩
  · exact (hne rfl).elim
  · exact Relation.TransGen.head' hstep hrest

private lemma reachesIn_subset_of_endpoints {V : Type*} {D : Digraph V} {A B : Finset V}
    {x y : V} (hxy : D.ReachesIn A x y)
    (hB : ∀ z, D.ReachesIn A x z → D.ReachesIn A z y → z ∈ B) :
    D.ReachesIn B x y := by
  have hyA : y ∈ A := hxy.2.1
  have hgen := hxy.2.2
  induction hgen using Relation.ReflTransGen.head_induction_on with
  | refl => exact reachesIn_refl (hB y (reachesIn_refl hyA) (reachesIn_refl hyA))
  | @head a b hstep hrest ih =>
    have haB : a ∈ B := hB a (reachesIn_refl hstep.1) ⟨hstep.1, hyA, hrest.head hstep⟩
    have hrestIn : D.ReachesIn A b y := ⟨hstep.2.1, hyA, hrest⟩
    have hbB : b ∈ B := hB b (reachesIn_single hstep.1 hstep.2.1 hstep.2.2) hrestIn
    have hBy : D.ReachesIn B b y := ih hrestIn (fun z hbz hzy =>
      hB z (reachesIn_trans (reachesIn_single hstep.1 hstep.2.1 hstep.2.2) hbz) hzy)
    exact reachesIn_trans (reachesIn_single haB hbB hstep.2.2) hBy

private lemma isAcyclicOn_mono {V : Type*} {D : Digraph V} {S₁ S₂ : Finset V}
    (hsub : S₁ ⊆ S₂) (h : D.IsAcyclicOn S₂) : D.IsAcyclicOn S₁ :=
  fun u hu => h u (posReachesIn_mono hsub hu)

private lemma exists_closed_walk_through_of_posReachesIn {V : Type*} {D : Digraph V}
    {S : Finset V} {u : V} (h : D.PosReachesIn S u u) :
    ∃ L : List V, ∃ hpos : 1 ≤ L.length, L[0]'(by omega) = u ∧ (∀ v ∈ L, v ∈ S) ∧
      ∀ (i : ℕ) (hi : i < L.length),
        D.adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
  have hpath : ∀ {a b : V},
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) a b →
      ∃ L : List V, (∀ v ∈ L, v ∈ S) ∧ (L = [] → a = b) ∧
        (∀ hne : 0 < L.length, L[0]'hne = a) ∧
        (∀ (i : ℕ) (hi : i < L.length),
          D.adj (L[i]'hi) (if h' : i + 1 < L.length then L[i + 1]'h' else b)) := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl =>
      refine ⟨[], by simp, fun _ => rfl, fun h => by simp at h, fun _ hi => by simp at hi⟩
    | @head x y hstep _ ih =>
      obtain ⟨L, hLS, hnil, hhead, hLadj⟩ := ih
      refine ⟨x :: L, ?_, by simp, fun _ => rfl, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvL
        · exact hstep.1
        · exact hLS v hvL
      · intro i hi
        cases i with
        | zero =>
          by_cases hL : L = []
          · subst hL
            have hyb : y = b := hnil rfl
            simpa [hyb] using hstep.2.2
          · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
            have h0 : L[0]'hpos = y := hhead hpos
            have h1 : 1 < (x :: L).length := by simp; omega
            simp only [List.getElem_cons_zero, Nat.zero_add, h1, dite_true,
              List.getElem_cons_succ, h0]
            exact hstep.2.2
        | succ j =>
          have hj : j < L.length := by simpa using hi
          have hstepJ := hLadj j hj
          by_cases hj1 : j + 1 < L.length
          · have h1 : j + 1 + 1 < (x :: L).length := by simp; omega
            simp only [List.getElem_cons_succ, h1, dite_true]
            simpa [hj1] using hstepJ
          · have h1 : ¬ (j + 1 + 1 < (x :: L).length) := by simp; omega
            simp only [List.getElem_cons_succ, h1, dite_false]
            simpa [hj1] using hstepJ
  rcases Relation.TransGen.head'_iff.mp h with ⟨w, hstep, hrest⟩
  obtain ⟨L, hLS, hnil, hhead, hLadj⟩ := hpath hrest
  refine ⟨u :: L, by simp, rfl, ?_, ?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hvL
    · exact hstep.1
    · exact hLS v hvL
  · intro i hi
    cases i with
    | zero =>
      by_cases hL : L = []
      · subst hL
        have hwu : w = u := hnil rfl
        simpa [hwu] using hstep.2.2
      · have hpos : 0 < L.length := List.length_pos_of_ne_nil hL
        have h0 : L[0]'hpos = w := hhead hpos
        have hmod : (0 + 1) % (u :: L).length = 1 := Nat.mod_eq_of_lt (by simp; omega)
        simp only [List.getElem_cons_zero, hmod, List.getElem_cons_succ, h0]
        exact hstep.2.2
    | succ j =>
      have hj : j < L.length := by simpa using hi
      have hstepJ := hLadj j hj
      by_cases hj1 : j + 1 < L.length
      · have hmod : (j + 1 + 1) % (u :: L).length = j + 1 + 1 :=
          Nat.mod_eq_of_lt (by simp; omega)
        simp only [List.getElem_cons_succ, hmod]
        simpa [hj1] using hstepJ
      · have hlen : j + 1 = L.length := by omega
        have hmod : (j + 1 + 1) % (u :: L).length = 0 := by simp [hlen]
        simp only [List.getElem_cons_succ, hmod, List.getElem_cons_zero]
        simpa [hj1] using hstepJ

private lemma exists_simpleCycle_through_of_closed_walk {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} {u : V} :
    ∀ n : ℕ, ∀ L : List V, L.length = n → ∀ hpos : 1 ≤ L.length,
      L[0]'(by omega) = u → (∀ v ∈ L, v ∈ S) →
      (∀ (i : ℕ) (hi : i < L.length),
        D.adj (L[i]'hi) (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) →
      ∃ C : DirCycle D, u ∈ C.verts ∧ C.verts ⊆ S := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hlen hpos h0 hLS hadj
    by_cases h1 : L.length = 1
    · have hloop := hadj 0 (by omega)
      have hmod : (0 + 1) % L.length = 0 := by simp [h1]
      simp only [hmod] at hloop
      exact (D.loopless _ hloop).elim
    · by_cases hnodup : L.Nodup
      · refine ⟨⟨L, by omega, hnodup, hadj⟩, ?_, ?_⟩
        · have h0mem : L[0]'(by omega) ∈ L := List.getElem_mem (show 0 < L.length by omega)
          exact List.mem_toFinset.mpr (h0 ▸ h0mem)
        · intro v hv
          exact hLS v (List.mem_toFinset.mp hv)
      · have hdup : ∃ i j : ℕ, ∃ hi : i < L.length, ∃ hj : j < L.length,
            i < j ∧ L[i]'hi = L[j]'hj := by
          by_contra hno
          push Not at hno
          apply hnodup
          rw [List.nodup_iff_injective_get]
          intro ⟨a, ha⟩ ⟨b, hb⟩ hab
          ext
          rcases lt_trichotomy a b with hlt | heq | hgt
          · exact (hno a b ha hb hlt hab).elim
          · exact heq
          · exact (hno b a hb ha hgt hab.symm).elim
        obtain ⟨i, j, hi, hj, hij, heq⟩ := hdup
        let L' : List V := L.take i ++ L.drop j
        have htake_len : (L.take i).length = i := by
          simp [List.length_take]; omega
        have hlen' : L'.length = i + (L.length - j) := by
          simp [L', List.length_append, List.length_take, List.length_drop]; omega
        have hget_lt : ∀ (t : ℕ) (ht : t < i),
            L'[t]'(by omega) = L[t]'(by omega) := by
          intro t ht
          simp only [L', List.getElem_append_left (by omega : t < (L.take i).length),
            List.getElem_take]
        have hget_ge : ∀ (t : ℕ) (hti : i ≤ t) (ht : t < L'.length),
            L'[t]'ht = L[j + (t - i)]'(by omega) := by
          intro t hti ht
          have hnot : ¬ t < (L.take i).length := by omega
          simp only [L', List.getElem_append_right (by omega : (L.take i).length ≤ t),
            List.getElem_drop, htake_len]
        have h0' : L'[0]'(by omega) = u := by
          by_cases hi0 : 0 < i
          · rw [hget_lt 0 hi0, h0]
          · have hi_eq : i = 0 := by omega
            have hg := hget_ge 0 (by omega) (by omega)
            rw [hg]
            have hidx : j + (0 - i) = j := by omega
            have hLj : L[j + (0 - i)]'(by omega) = L[j]'hj := by congr 1
            rw [hLj, ← heq]
            have hLi : L[i]'hi = L[0]'(by omega) := by congr 1
            rw [hLi, h0]
        refine ih L'.length (by omega) L' rfl (by omega) h0' ?_ ?_
        · intro v hv
          rcases List.mem_append.mp hv with hv1 | hv2
          · exact hLS v (List.mem_of_mem_take hv1)
          · exact hLS v (List.mem_of_mem_drop hv2)
        · intro t ht
          by_cases hti1 : t + 1 < i
          · have hmod : (t + 1) % L'.length = t + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod]
            rw [hget_lt t (by omega), hget_lt (t + 1) hti1]
            have hstep := hadj t (by omega)
            have hmodL : (t + 1) % L.length = t + 1 := Nat.mod_eq_of_lt (by omega)
            simp only [hmodL] at hstep
            exact hstep
          · by_cases hteq : t + 1 = i
            · have hmod : (t + 1) % L'.length = i := by
                rw [hteq]; exact Nat.mod_eq_of_lt (by omega)
              simp only [hmod]
              rw [hget_lt t (by omega), hget_ge i le_rfl (by omega)]
              have hidx : j + (i - i) = j := by omega
              have hLj : L[j + (i - i)]'(by omega) = L[j]'hj := by congr 1
              rw [hLj, ← heq]
              have hstep := hadj t (by omega)
              have hmodL : (t + 1) % L.length = i := by
                rw [hteq]; exact Nat.mod_eq_of_lt hi
              simp only [hmodL] at hstep
              exact hstep
            · have hti : i ≤ t := by omega
              by_cases hlast : t + 1 < L'.length
              · have hmod : (t + 1) % L'.length = t + 1 := Nat.mod_eq_of_lt hlast
                simp only [hmod]
                rw [hget_ge t hti ht, hget_ge (t + 1) (by omega) hlast]
                have hstep := hadj (j + (t - i)) (by omega)
                have hidx : (j + (t - i) + 1) % L.length = j + (t + 1 - i) := by
                  have h1' : j + (t - i) + 1 = j + (t + 1 - i) := by omega
                  rw [h1']; exact Nat.mod_eq_of_lt (by omega)
                simp only [hidx] at hstep
                exact hstep
              · have htlen : t + 1 = L'.length := by omega
                have hmod : (t + 1) % L'.length = 0 := by simp [htlen]
                simp only [hmod]
                rw [hget_ge t hti ht, h0', ← h0]
                have hstep := hadj (j + (t - i)) (by omega)
                have hidx : (j + (t - i) + 1) % L.length = 0 := by
                  have h1' : j + (t - i) + 1 = L.length := by omega
                  simp [h1']
                simp only [hidx] at hstep
                exact hstep

private lemma exists_simpleCycle_through_of_posReachesIn {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} {u : V} (h : D.PosReachesIn S u u) :
    ∃ C : DirCycle D, u ∈ C.verts ∧ C.verts ⊆ S := by
  obtain ⟨L, hpos, h0, hLS, hadj⟩ := exists_closed_walk_through_of_posReachesIn h
  exact exists_simpleCycle_through_of_closed_walk L.length L rfl hpos h0 hLS hadj

private lemma exists_cycle_of_not_isAcyclicOn {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} (h : ¬ D.IsAcyclicOn S) :
    ∃ C : DirCycle D, C.verts ⊆ S := by
  unfold Digraph.IsAcyclicOn at h
  push Not at h
  obtain ⟨u, hu⟩ := h
  obtain ⟨C, _, hsub⟩ := exists_simpleCycle_through_of_posReachesIn hu
  exact ⟨C, hsub⟩

private lemma dirCycle_verts_nonempty {V : Type*} [DecidableEq V]
    {D : Digraph V} (C : DirCycle D) : C.verts.Nonempty := by
  have hlen := C.two_le_length
  exact ⟨C.seq[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩

private lemma dirCycle_verts_stronglyConnectedOn {V : Type*} [DecidableEq V]
    {D : Digraph V} (C : DirCycle D) : D.IsStronglyConnectedOn C.verts := by
  have hlen := C.two_le_length
  have hstep : ∀ (i : ℕ) (hi : i < C.seq.length) (m : ℕ),
      D.ReachesIn C.verts (C.seq[i]'hi)
        (C.seq[(i + m) % C.seq.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi m
    induction m with
    | zero =>
      have hm : (i + 0) % C.seq.length = i := by rw [Nat.add_zero, Nat.mod_eq_of_lt hi]
      have heq : C.seq[(i + 0) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[i]'hi := by
        congr 1
      rw [heq]
      exact reachesIn_refl (List.mem_toFinset.mpr (List.getElem_mem hi))
    | succ m ih =>
      have hidx := C.adj_cyclic ((i + m) % C.seq.length) (Nat.mod_lt _ (by omega))
      have hmod : (((i + m) % C.seq.length + 1) % C.seq.length) =
          (i + (m + 1)) % C.seq.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have h1 : C.seq[(i + m) % C.seq.length]'(Nat.mod_lt _ (by omega)) ∈ C.verts :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      have h2 : C.seq[(i + (m + 1)) % C.seq.length]'(Nat.mod_lt _ (by omega)) ∈ C.verts :=
        List.mem_toFinset.mpr (List.getElem_mem _)
      have heq : C.seq[((i + m) % C.seq.length + 1) % C.seq.length]'(Nat.mod_lt _ (by omega)) =
          C.seq[(i + (m + 1)) % C.seq.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      rw [heq] at hidx
      exact reachesIn_trans ih (reachesIn_single h1 h2 hidx)
  refine ⟨dirCycle_verts_nonempty C, ?_⟩
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
  have hmod : (i + (C.seq.length - i + j)) % C.seq.length = j := by
    have h1 : i + (C.seq.length - i + j) = j + C.seq.length := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simpa [hmod] using hstep i hi (C.seq.length - i + j)

private lemma dirCycle_not_isAcyclicOn {V : Type*} [DecidableEq V]
    {D : Digraph V} {S : Finset V} (C : DirCycle D) (hsub : C.verts ⊆ S) :
    ¬ D.IsAcyclicOn S := by
  intro hacyc
  have hlen := C.two_le_length
  have hsc := dirCycle_verts_stronglyConnectedOn C
  have h01 := C.adj_cyclic 0 (by omega)
  have hmod : (0 + 1) % C.seq.length = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [hmod] at h01
  have hv0 : C.seq[0]'(by omega) ∈ C.verts := List.mem_toFinset.mpr (List.getElem_mem _)
  have hv1 : C.seq[1]'(by omega) ∈ C.verts := List.mem_toFinset.mpr (List.getElem_mem _)
  have hback : D.ReachesIn C.verts (C.seq[1]'(by omega)) (C.seq[0]'(by omega)) :=
    hsc.2 _ hv1 _ hv0
  have hpos : D.PosReachesIn C.verts (C.seq[0]'(by omega)) (C.seq[0]'(by omega)) :=
    posReachesIn_trans_reachesIn (Relation.TransGen.single ⟨hv0, hv1, h01⟩) hback
  exact hacyc _ (posReachesIn_mono hsub hpos)

private lemma dirCycle_reach_avoiding_one {V : Type*} [DecidableEq V]
    {D : Digraph V} (C : DirCycle D) (p : V) {x y : V}
    (hx : x ∈ C.verts) (hy : y ∈ C.verts) (hxp : x ≠ p) (hyp : y ≠ p) :
    D.ReachesIn (C.verts.erase p) x y ∨ D.ReachesIn (C.verts.erase p) y x := by
  have hlen := C.two_le_length
  by_cases hp : p ∈ C.verts
  · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hp)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hy)
    have hne_idx : ∀ k : ℕ, 0 < k → k < C.seq.length →
        C.seq[(m + k) % C.seq.length]'(Nat.mod_lt _ (by omega)) ∈
          C.verts.erase (C.seq[m]'hm) := by
      intro k hk1 hk2
      refine Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (List.getElem_mem _)⟩
      intro heq
      have hidx_eq : (m + k) % C.seq.length = m :=
        (List.Nodup.getElem_inj_iff C.nodup).mp heq
      have h1 : (m + k) % C.seq.length =
          if m + k < C.seq.length then m + k else m + k - C.seq.length := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
      split_ifs at h1 <;> omega
    have hwalk : ∀ (a d : ℕ), 0 < a → a + d < C.seq.length →
        D.ReachesIn (C.verts.erase (C.seq[m]'hm))
          (C.seq[(m + a) % C.seq.length]'(Nat.mod_lt _ (by omega)))
          (C.seq[(m + (a + d)) % C.seq.length]'(Nat.mod_lt _ (by omega))) := by
      intro a d ha had
      induction d with
      | zero =>
        simp only [Nat.add_zero]
        exact reachesIn_refl (hne_idx a ha (by omega))
      | succ d ih =>
        have hprev := ih (by omega)
        have hstep := C.adj_cyclic ((m + (a + d)) % C.seq.length) (Nat.mod_lt _ (by omega))
        have hmod : (((m + (a + d)) % C.seq.length + 1) % C.seq.length) =
            (m + (a + (d + 1))) % C.seq.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1
        have heq : C.seq[((m + (a + d)) % C.seq.length + 1) % C.seq.length]'
            (Nat.mod_lt _ (by omega)) =
            C.seq[(m + (a + (d + 1))) % C.seq.length]'(Nat.mod_lt _ (by omega)) := by
          congr 1
        rw [heq] at hstep
        exact reachesIn_trans hprev
          (reachesIn_single (hne_idx (a + d) (by omega) (by omega))
            (hne_idx (a + (d + 1)) (by omega) (by omega)) hstep)
    let di : ℕ := (i + C.seq.length - m) % C.seq.length
    let dj : ℕ := (j + C.seq.length - m) % C.seq.length
    have hdi_lt : di < C.seq.length := Nat.mod_lt _ (by omega)
    have hdj_lt : dj < C.seq.length := Nat.mod_lt _ (by omega)
    have hdi_pos : 0 < di := by
      have him : i ≠ m := fun h => hxp (by congr 1)
      have h1 : di = if m ≤ i then i - m else i + C.seq.length - m := by
        dsimp only [di]
        split_ifs with hle
        · have h2 : i + C.seq.length - m = (i - m) + C.seq.length := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      split_ifs at h1 <;> omega
    have hdj_pos : 0 < dj := by
      have hjm : j ≠ m := fun h => hyp (by congr 1)
      have h1 : dj = if m ≤ j then j - m else j + C.seq.length - m := by
        dsimp only [dj]
        split_ifs with hle
        · have h2 : j + C.seq.length - m = (j - m) + C.seq.length := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      split_ifs at h1 <;> omega
    have hmi : (m + di) % C.seq.length = i := by
      dsimp only [di]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : m + (i + C.seq.length - m) = i + C.seq.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hmj : (m + dj) % C.seq.length = j := by
      dsimp only [dj]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : m + (j + C.seq.length - m) = j + C.seq.length := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rcases le_total di dj with hle | hle
    · left
      have hw := hwalk di (dj - di) hdi_pos (by omega)
      have hadd : di + (dj - di) = dj := by omega
      simp only [hadd] at hw
      have hi' : C.seq[(m + di) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[i]'hi := by
        congr 1
      have hj' : C.seq[(m + dj) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[j]'hj := by
        congr 1
      rwa [hi', hj'] at hw
    · right
      have hw := hwalk dj (di - dj) hdj_pos (by omega)
      have hadd : dj + (di - dj) = di := by omega
      simp only [hadd] at hw
      have hi' : C.seq[(m + di) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[i]'hi := by
        congr 1
      have hj' : C.seq[(m + dj) % C.seq.length]'(Nat.mod_lt _ (by omega)) = C.seq[j]'hj := by
        congr 1
      rwa [hi', hj'] at hw
  · left
    rw [Finset.erase_eq_of_notMem hp]
    exact (dirCycle_verts_stronglyConnectedOn C).2 x hx y hy

private lemma mem_sccOf {V : Type*} {D : Digraph V} {S : Finset V} {u v : V} :
    v ∈ D.sccOf S u ↔ v ∈ S ∧ D.ReachesIn S u v ∧ D.ReachesIn S v u := by
  classical
  simp [Digraph.sccOf]

private lemma sccOf_self {V : Type*} {D : Digraph V} {S : Finset V} {u : V} (hu : u ∈ S) :
    u ∈ D.sccOf S u :=
  mem_sccOf.mpr ⟨hu, reachesIn_refl hu, reachesIn_refl hu⟩

private lemma sccOf_subset {V : Type*} {D : Digraph V} {S : Finset V} {u : V} :
    D.sccOf S u ⊆ S :=
  fun _ hv => (mem_sccOf.mp hv).1

private lemma sccOf_isStronglyConnectedOn {V : Type*} {D : Digraph V} {S : Finset V}
    {u : V} (hu : u ∈ S) : D.IsStronglyConnectedOn (D.sccOf S u) := by
  refine ⟨⟨u, sccOf_self hu⟩, ?_⟩
  intro x hx y hy
  have hx' := mem_sccOf.mp hx
  have hy' := mem_sccOf.mp hy
  have hxy : D.ReachesIn S x y := reachesIn_trans hx'.2.2 hy'.2.1
  exact reachesIn_subset_of_endpoints hxy (fun z hxz hzy =>
    mem_sccOf.mpr ⟨hxz.2.1, reachesIn_trans hx'.2.1 hxz, reachesIn_trans hzy hy'.2.2⟩)

private lemma sccOf_eq_of_mem {V : Type*} {D : Digraph V} {S : Finset V} {u v : V}
    (hv : v ∈ D.sccOf S u) : D.sccOf S v = D.sccOf S u := by
  have hv' := mem_sccOf.mp hv
  ext w
  simp only [mem_sccOf]
  exact ⟨fun ⟨hw, hvw, hwv⟩ =>
      ⟨hw, reachesIn_trans hv'.2.1 hvw, reachesIn_trans hwv hv'.2.2⟩,
    fun ⟨hw, huw, hwu⟩ =>
      ⟨hw, reachesIn_trans hv'.2.2 huw, reachesIn_trans hwu hv'.2.1⟩⟩

private lemma scc_subset_of_stronglyConnectedOn {V : Type*} [DecidableEq V]
    {D : Digraph V} {S A C : Finset V}
    (hA : D.IsStronglyConnectedOn A) (hAS : A ⊆ S) (hC : D.IsSCC S C)
    (hinter : (A ∩ C).Nonempty) : A ⊆ C := by
  obtain ⟨u, _, rfl⟩ := hC
  obtain ⟨w, hw⟩ := hinter
  rw [Finset.mem_inter] at hw
  have heq : D.sccOf S u = D.sccOf S w := (sccOf_eq_of_mem hw.2).symm
  rw [heq]
  intro x hxA
  exact mem_sccOf.mpr ⟨hAS hxA, reachesIn_mono hAS (hA.2 w hw.1 x hxA),
    reachesIn_mono hAS (hA.2 x hxA w hw.1)⟩

private lemma isZNormal_of_outClosed_in {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z : Finset V}
    (hout : ∀ x ∈ S \ Z, ∀ y ∈ Finset.univ \ Z, D.adj x y → y ∈ S) :
    D.IsZNormal S Z := by
  intro a ha b hb _ _ ⟨hab, _⟩
  have hstay : ∀ x y : V, D.ReachesIn (Finset.univ \ Z) x y → x ∈ S → y ∈ S := by
    intro x y hxy
    rcases hxy with ⟨_, _, hgen⟩
    induction hgen with
    | refl => exact id
    | tail _ hstep ih =>
      intro hxS
      exact hout _ (Finset.mem_sdiff.mpr ⟨ih hstep.1 hxS, (Finset.mem_sdiff.mp hstep.1).2⟩)
        _ hstep.2.1 hstep.2.2
  exact (Finset.mem_sdiff.mp hb).2 (hstay a b hab (Finset.mem_sdiff.mp ha).1)

private lemma isZNormal_stronglyConnectedOn_subset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z K : Finset V}
    (hnorm : D.IsZNormal S Z) (hK : D.IsStronglyConnectedOn K)
    (hdisj : Disjoint K Z) (hinter : (K ∩ S).Nonempty) : K ⊆ S := by
  obtain ⟨a, ha⟩ := hinter
  rw [Finset.mem_inter] at ha
  have hKsub : K ⊆ Finset.univ \ Z := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdisj hx⟩
  have haSZ : a ∈ S \ Z := Finset.mem_sdiff.mpr ⟨ha.2, Finset.disjoint_left.mp hdisj ha.1⟩
  intro b hbK
  by_contra hbNotS
  have hbOut : b ∈ (Finset.univ \ Z) \ S := Finset.mem_sdiff.mpr ⟨hKsub hbK, hbNotS⟩
  exact hnorm a haSZ b hbOut a haSZ
    ⟨reachesIn_mono hKsub (hK.2 a ha.1 b hbK), reachesIn_mono hKsub (hK.2 b hbK a ha.1)⟩

private lemma isZNormal_cycle_subset {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {S Z : Finset V} {C : DirCycle D}
    (hnorm : D.IsZNormal S Z) (hdisj : Disjoint C.verts Z)
    (hinter : (C.verts ∩ S).Nonempty) : C.verts ⊆ S :=
  isZNormal_stronglyConnectedOn_subset hnorm (dirCycle_verts_stronglyConnectedOn C) hdisj hinter

private lemma exists_sink_in_acyclic {V : Type*} {D : Digraph V} {S : Finset V}
    (hacyc : D.IsAcyclicOn S) (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬ D.adj v w := by
  classical
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S
    (fun x => (S.filter (fun y => D.ReachesIn S x y)).card) hne
  refine ⟨v, hvS, ?_⟩
  intro w hwS hvw
  have hsub : S.filter (fun y => D.ReachesIn S w y) ⊆ S.filter (fun y => D.ReachesIn S v y) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, reachesIn_trans (reachesIn_single hvS hwS hvw) hy.2⟩
  have hv_in : v ∈ S.filter (fun y => D.ReachesIn S v y) :=
    Finset.mem_filter.mpr ⟨hvS, reachesIn_refl hvS⟩
  have hv_not : v ∉ S.filter (fun y => D.ReachesIn S w y) := by
    intro hmem
    have hreach := (Finset.mem_filter.mp hmem).2
    exact hacyc v (Relation.TransGen.head' ⟨hvS, hwS, hvw⟩ hreach.2.2)
  have hlt : (S.filter (fun y => D.ReachesIn S w y)).card <
      (S.filter (fun y => D.ReachesIn S v y)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hv_not (heq ▸ hv_in)⟩)
  exact absurd (hmin w hwS) (not_le_of_gt hlt)

private lemma exists_source_in_acyclic {V : Type*} {D : Digraph V} {S : Finset V}
    (hacyc : D.IsAcyclicOn S) (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ w ∈ S, ¬ D.adj w v := by
  classical
  obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S
    (fun x => (S.filter (fun y => D.ReachesIn S y x)).card) hne
  refine ⟨v, hvS, ?_⟩
  intro w hwS hwv
  have hsub : S.filter (fun y => D.ReachesIn S y w) ⊆ S.filter (fun y => D.ReachesIn S y v) := by
    intro y hy
    simp only [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, reachesIn_trans hy.2 (reachesIn_single hwS hvS hwv)⟩
  have hv_in : v ∈ S.filter (fun y => D.ReachesIn S y v) :=
    Finset.mem_filter.mpr ⟨hvS, reachesIn_refl hvS⟩
  have hv_not : v ∉ S.filter (fun y => D.ReachesIn S y w) := by
    intro hmem
    have hreach := (Finset.mem_filter.mp hmem).2
    exact hacyc w (Relation.TransGen.head' ⟨hwS, hvS, hwv⟩ hreach.2.2)
  have hlt : (S.filter (fun y => D.ReachesIn S y w)).card <
      (S.filter (fun y => D.ReachesIn S y v)).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun heq => hv_not (heq ▸ hv_in)⟩)
  exact absurd (hmin w hwS) (not_le_of_gt hlt)

private lemma minOutDeg_le_fvs {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {k : ℕ} (hdeg : ∀ v : V, k ≤ (D.outNeighbors v).card)
    {F : Finset V} (hF : D.IsFVS F) : k ≤ F.card := by
  by_contra hlt
  push Not at hlt
  have hS_ne : (Finset.univ \ F).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hv₀ : V := Classical.arbitrary V
    have hsub : D.outNeighbors hv₀ ⊆ (Finset.univ : Finset V).erase hv₀ := fun w hw =>
      Finset.mem_erase.mpr ⟨fun h => by
        have h1 : D.adj hv₀ w := mem_outNeighbors.mp hw
        rw [h] at h1
        exact D.loopless hv₀ h1, Finset.mem_univ w⟩
    have hc1 := hdeg hv₀
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ hv₀)] at hc2
    have hc3 : (Finset.univ : Finset V).card ≤ F.card := Finset.card_le_card hemp
    omega
  obtain ⟨v, _, hsink⟩ := exists_sink_in_acyclic hF hS_ne
  have hsub : D.outNeighbors v ⊆ F := by
    intro w hw
    by_contra hwF
    exact hsink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwF⟩) (mem_outNeighbors.mp hw)
  have hle := Finset.card_le_card hsub
  have hdv := hdeg v
  omega

private lemma mem_vertsList {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {v : V} :
    v ∈ ArbTree.vertsList ch ↔ ∃ p ∈ ch, v ∈ p.2.verts := by
  induction ch with
  | nil => simp [ArbTree.vertsList]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.vertsList, ih]

private lemma mem_outGuards {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {v : V} :
    v ∈ ArbTree.outGuards ch ↔ ∃ p ∈ ch, v ∈ p.1 := by
  induction ch with
  | nil => simp [ArbTree.outGuards]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.outGuards, ih]

private lemma subset_outGuards {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {p : Finset V × ArbTree V} (hp : p ∈ ch) :
    p.1 ⊆ ArbTree.outGuards ch :=
  fun _ hv => mem_outGuards.mpr ⟨p, hp, hv⟩

private lemma verts_subset_vertsList {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {p : Finset V × ArbTree V} (hp : p ∈ ch) :
    p.2.verts ⊆ ArbTree.vertsList ch :=
  fun _ hv => mem_vertsList.mpr ⟨p, hp, hv⟩

private lemma arbSize_pos {V : Type*} (T : ArbTree V) : 0 < T.size := by
  cases T; simp [ArbTree.size]

private lemma arbSize_le_sizeList {V : Type*} {ch : List (Finset V × ArbTree V)}
    {p : Finset V × ArbTree V} (hp : p ∈ ch) : p.2.size ≤ ArbTree.sizeList ch := by
  induction ch with
  | nil => cases hp
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp [ArbTree.sizeList]
    · have := ih hmem; simp [ArbTree.sizeList]; omega

private lemma arbSize_lt_of_mem {V : Type*} {b : Finset V} {ch : List (Finset V × ArbTree V)}
    {p : Finset V × ArbTree V} (hp : p ∈ ch) :
    p.2.size < (ArbTree.node b ch).size := by
  have := arbSize_le_sizeList hp
  simp [ArbTree.size]
  omega

private lemma maxGammaList_le_iff {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} {m : ℕ} :
    ArbTree.maxGammaList ch ≤ m ↔ ∀ p ∈ ch, p.2.maxGamma p.1 ≤ m := by
  induction ch with
  | nil => simp [ArbTree.maxGammaList]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.maxGammaList, ih]

private lemma maxGamma_node_le_iff {V : Type*} [DecidableEq V]
    {inG b : Finset V} {ch : List (Finset V × ArbTree V)} {m : ℕ} :
    (ArbTree.node b ch).maxGamma inG ≤ m ↔
      (inG ∪ b ∪ ArbTree.outGuards ch).card ≤ m ∧ ∀ p ∈ ch, p.2.maxGamma p.1 ≤ m := by
  simp [ArbTree.maxGamma, maxGammaList_le_iff]

private lemma card_gamma_le_maxGamma {V : Type*} [DecidableEq V]
    (T : ArbTree V) (inG : Finset V) : (T.gamma inG).card ≤ T.maxGamma inG := by
  cases T with
  | node b ch => simp [ArbTree.gamma, ArbTree.maxGamma]

private lemma inG_subset_gamma {V : Type*} [DecidableEq V]
    (T : ArbTree V) (inG : Finset V) : inG ⊆ T.gamma inG := by
  cases T with
  | node b ch => exact Finset.subset_union_left.trans Finset.subset_union_left

private lemma isPartitionList_mem {V : Type*} [DecidableEq V]
    {ch : List (Finset V × ArbTree V)} (h : ArbTree.IsPartitionList ch)
    {p : Finset V × ArbTree V} (hp : p ∈ ch) : p.2.IsPartition := by
  induction ch with
  | nil => cases hp
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    rcases h with ⟨_, hc, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hc
    · exact ih hrest hmem

private lemma isNormalList_iff {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ch : List (Finset V × ArbTree V)} :
    ArbTree.IsNormalList D ch ↔ ∀ p ∈ ch, D.IsZNormal p.2.verts p.1 ∧ p.2.IsNormal D := by
  induction ch with
  | nil => simp [ArbTree.IsNormalList]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.IsNormalList, ih, and_assoc]

private lemma isStrictDesc_props {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {T d : ArbTree V} {gd : Finset V} (hdesc : T.IsStrictDesc gd d) :
    ∀ {gIn : Finset V} {m : ℕ}, T.IsNormal D → T.IsPartition → T.maxGamma gIn ≤ m →
      d.size < T.size ∧ d.IsNormal D ∧ d.IsPartition ∧ d.maxGamma gd ≤ m ∧
      D.IsZNormal d.verts gd ∧ d.verts ⊆ T.verts := by
  induction hdesc with
  | @child b ch gd d hmem =>
    intro gIn m hN hP hW
    have hNC := (isNormalList_iff.mp hN) (gd, d) hmem
    have hPC := isPartitionList_mem hP.2 hmem
    have hWC := (maxGamma_node_le_iff.mp hW).2 (gd, d) hmem
    have hsz := arbSize_lt_of_mem (b := b) hmem
    have hsub : d.verts ⊆ (ArbTree.node b ch).verts :=
      (verts_subset_vertsList hmem).trans Finset.subset_union_right
    exact ⟨hsz, hNC.2, hPC, hWC, hNC.1, hsub⟩
  | @trans b ch g gd c d hmem _ ih =>
    intro gIn m hN hP hW
    have hNC := (isNormalList_iff.mp hN) (g, c) hmem
    have hPC := isPartitionList_mem hP.2 hmem
    have hWC := (maxGamma_node_le_iff.mp hW).2 (g, c) hmem
    have hszC := arbSize_lt_of_mem (b := b) hmem
    have hsubC : c.verts ⊆ (ArbTree.node b ch).verts :=
      (verts_subset_vertsList hmem).trans Finset.subset_union_right
    obtain ⟨hsz, hdN, hdP, hdW, hdZN, hdSub⟩ := ih hNC.2 hPC hWC
    exact ⟨lt_trans hsz hszC, hdN, hdP, hdW, hdZN, hdSub.trans hsubC⟩

private lemma exists_deepest_cyclic_subtree_aux {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} :
    ∀ n : ℕ, ∀ (T : ArbTree V) (gIn : Finset V), T.size ≤ n →
      ¬ D.IsAcyclicOn (T.verts \ gIn) → T.IsNormal D → T.IsPartition →
      T.maxGamma gIn ≤ w + 1 → D.IsZNormal T.verts gIn →
      ∃ (T' : ArbTree V) (gIn' : Finset V),
        IsDeepestCyclic D T' gIn' ∧ T'.IsNormal D ∧ T'.IsPartition ∧
        T'.maxGamma gIn' ≤ w + 1 ∧ D.IsZNormal T'.verts gIn' := by
  intro n
  induction n with
  | zero => intro T _ hsz; have := arbSize_pos T; omega
  | succ n ih =>
    intro T gIn hsz hCyc hN hP hW hZN
    by_cases hAll : ∀ (d : ArbTree V) (gd : Finset V),
        T.IsStrictDesc gd d → D.IsAcyclicOn (d.verts \ gd)
    · exact ⟨T, gIn, ⟨hCyc, hAll⟩, hN, hP, hW, hZN⟩
    · push Not at hAll
      obtain ⟨d, gd, hdesc, hdCyc⟩ := hAll
      obtain ⟨hdsz, hdN, hdP, hdW, hdZN, _⟩ := isStrictDesc_props hdesc hN hP hW
      exact ih d gd (by omega) hdCyc hdN hdP hdW hdZN

private lemma exists_deepest_cyclic_subtree {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} (hdtw : D.dtwLe w) (hCyc : ¬ D.IsAcyclicOn Finset.univ) :
    ∃ (T : ArbTree V) (gIn : Finset V),
      IsDeepestCyclic D T gIn ∧ T.IsNormal D ∧ T.IsPartition ∧
      T.maxGamma gIn ≤ w + 1 ∧ D.IsZNormal T.verts gIn := by
  obtain ⟨T, ⟨hverts, hP, hN⟩, hW⟩ := hdtw
  have hCyc' : ¬ D.IsAcyclicOn (T.verts \ ∅) := by simpa [hverts] using hCyc
  have hZN : D.IsZNormal T.verts ∅ := by
    intro _ _ b hb
    rw [hverts] at hb
    simp at hb
  exact exists_deepest_cyclic_subtree_aux T.size T ∅ le_rfl hCyc' hN hP hW hZN

private def restrictSet {V : Type*} [DecidableEq V] (U A : Finset V) :
    Finset {v : V // v ∈ U} :=
  U.attach.filter (fun x => x.1 ∈ A)

private lemma mem_restrictSet {V : Type*} [DecidableEq V] {U A : Finset V}
    {x : {v : V // v ∈ U}} : x ∈ restrictSet U A ↔ x.1 ∈ A := by
  simp [restrictSet]

private lemma restrictSet_empty {V : Type*} [DecidableEq V] (U : Finset V) :
    restrictSet U ∅ = ∅ := by ext x; simp [mem_restrictSet]

private lemma restrictSet_univ {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) :
    restrictSet U Finset.univ = Finset.univ := by ext x; simp [mem_restrictSet]

private lemma restrictSet_union {V : Type*} [DecidableEq V] (U A B : Finset V) :
    restrictSet U (A ∪ B) = restrictSet U A ∪ restrictSet U B := by ext x; simp [mem_restrictSet]

private lemma restrictSet_disjoint {V : Type*} [DecidableEq V] {U A B : Finset V}
    (h : Disjoint A B) : Disjoint (restrictSet U A) (restrictSet U B) :=
  Finset.disjoint_left.mpr (fun _ hxA hxB =>
    Finset.disjoint_left.mp h (mem_restrictSet.mp hxA) (mem_restrictSet.mp hxB))

private lemma card_restrictSet_le {V : Type*} [DecidableEq V] (U A : Finset V) :
    (restrictSet U A).card ≤ A.card := by
  have hsub : (restrictSet U A).image Subtype.val ⊆ A := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact mem_restrictSet.mp hx
  calc (restrictSet U A).card = ((restrictSet U A).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ A.card := Finset.card_le_card hsub

mutual
private def ArbTree.induce {V : Type*} [DecidableEq V] (U : Finset V) :
    ArbTree V → ArbTree {v : V // v ∈ U}
  | .node b ch => .node (restrictSet U b) (ArbTree.induceList U ch)

private def ArbTree.induceList {V : Type*} [DecidableEq V] (U : Finset V) :
    List (Finset V × ArbTree V) → List (Finset {v : V // v ∈ U} × ArbTree {v : V // v ∈ U})
  | [] => []
  | (g, c) :: rest => (restrictSet U g, ArbTree.induce U c) :: ArbTree.induceList U rest
end

private lemma outGuards_induceList {V : Type*} [DecidableEq V] (U : Finset V)
    (ch : List (Finset V × ArbTree V)) :
    ArbTree.outGuards (ArbTree.induceList U ch) = restrictSet U (ArbTree.outGuards ch) := by
  induction ch with
  | nil => simp [ArbTree.induceList, ArbTree.outGuards, restrictSet_empty]
  | cons hd rest ih =>
    rcases hd with ⟨g, c⟩
    simp [ArbTree.induceList, ArbTree.outGuards, ih, restrictSet_union]

private lemma verts_induce_aux {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n →
      (ArbTree.induce U T).verts = restrictSet U T.verts := by
  intro n
  induction n with
  | zero => intro T h; have := arbSize_pos T; omega
  | succ n ih =>
    intro T hT
    cases T with
    | node b ch =>
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.vertsList (ArbTree.induceList U l) = restrictSet U (ArbTree.vertsList l) := by
        intro l
        induction l with
        | nil => intro _; simp [ArbTree.induceList, ArbTree.vertsList, restrictSet_empty]
        | cons hd rest ihL =>
          intro hl
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          simp only [ArbTree.induceList, ArbTree.vertsList, restrictSet_union]
          rw [ih c (by omega), ihL (by omega)]
      simp only [ArbTree.size] at hT
      simp only [ArbTree.induce, ArbTree.verts, restrictSet_union]
      rw [hlist ch (by omega)]

private lemma isPartition_induce_aux {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n → T.IsPartition → (ArbTree.induce U T).IsPartition := by
  intro n
  induction n with
  | zero => intro T h; have := arbSize_pos T; omega
  | succ n ih =>
    intro T hT hpart
    cases T with
    | node b ch =>
      simp only [ArbTree.size] at hT
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.IsPartitionList l →
          ArbTree.IsPartitionList (ArbTree.induceList U l) ∧
          ArbTree.vertsList (ArbTree.induceList U l) = restrictSet U (ArbTree.vertsList l) := by
        intro l
        induction l with
        | nil =>
          intro _ _
          simp [ArbTree.induceList, ArbTree.IsPartitionList, ArbTree.vertsList, restrictSet_empty]
        | cons hd rest ihL =>
          intro hl hp
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          rcases hp with ⟨hdisj, hc, hrest⟩
          obtain ⟨hrestP, hrestV⟩ := ihL (by omega) hrest
          have hcV := verts_induce_aux U c.size c le_rfl
          refine ⟨⟨?_, ih c (by omega) hc, hrestP⟩, ?_⟩
          · rw [hcV, hrestV]; exact restrictSet_disjoint hdisj
          · simp only [ArbTree.induceList, ArbTree.vertsList, restrictSet_union, hcV, hrestV]
      obtain ⟨hchP, hchV⟩ := hlist ch (by omega) hpart.2
      refine ⟨?_, hchP⟩
      rw [hchV]; exact restrictSet_disjoint hpart.1

private lemma isZNormal_induce {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {U S Z : Finset V} (hnorm : D.IsZNormal S Z) :
    (D.induce U).IsZNormal (restrictSet U S) (restrictSet U Z) := by
  intro a ha b hb c hc ⟨hab, hbc⟩
  have hlift : ∀ x y : {v : V // v ∈ U},
      (D.induce U).ReachesIn (Finset.univ \ restrictSet U Z) x y →
      D.ReachesIn (Finset.univ \ Z) x.1 y.1 := by
    intro x y hxy
    rcases hxy with ⟨hx, hy, hgen⟩
    have hx' : x.1 ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hx).2 (mem_restrictSet.mpr h)⟩
    have hy' : y.1 ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hy).2 (mem_restrictSet.mpr h)⟩
    refine ⟨hx', hy', ?_⟩
    induction hgen with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      have hp : _ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hstep.1).2 (mem_restrictSet.mpr h)⟩
      have hq : _ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp hstep.2.1).2 (mem_restrictSet.mpr h)⟩
      exact (ih hstep.1 hp).tail ⟨hp, hq, hstep.2.2⟩
  have ha' : a.1 ∈ S \ Z := Finset.mem_sdiff.mpr
    ⟨mem_restrictSet.mp (Finset.mem_sdiff.mp ha).1,
     fun h => (Finset.mem_sdiff.mp ha).2 (mem_restrictSet.mpr h)⟩
  have hc' : c.1 ∈ S \ Z := Finset.mem_sdiff.mpr
    ⟨mem_restrictSet.mp (Finset.mem_sdiff.mp hc).1,
     fun h => (Finset.mem_sdiff.mp hc).2 (mem_restrictSet.mpr h)⟩
  have hb' : b.1 ∈ (Finset.univ \ Z) \ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
       fun h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2 (mem_restrictSet.mpr h)⟩,
     fun h => (Finset.mem_sdiff.mp hb).2 (mem_restrictSet.mpr h)⟩
  exact hnorm a.1 ha' b.1 hb' c.1 hc' ⟨hlift a b hab, hlift b c hbc⟩

private lemma isNormal_induce_aux {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n → T.IsNormal D →
      (ArbTree.induce U T).IsNormal (D.induce U) := by
  intro n
  induction n with
  | zero => intro T h; have := arbSize_pos T; omega
  | succ n ih =>
    intro T hT hnorm
    cases T with
    | node b ch =>
      simp only [ArbTree.size] at hT
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.IsNormalList D l →
          ArbTree.IsNormalList (D.induce U) (ArbTree.induceList U l) := by
        intro l
        induction l with
        | nil => intro _ _; trivial
        | cons hd rest ihL =>
          intro hl hn
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          rcases hn with ⟨hzn, hcN, hrestN⟩
          refine ⟨?_, ih c (by omega) hcN, ihL (by omega) hrestN⟩
          rw [verts_induce_aux U c.size c le_rfl]
          exact isZNormal_induce hzn
      exact hlist ch (by omega) hnorm

private lemma maxGamma_induce_aux {V : Type*} [DecidableEq V] (U : Finset V) :
    ∀ n : ℕ, ∀ T : ArbTree V, T.size ≤ n → ∀ inG : Finset V,
      (ArbTree.induce U T).maxGamma (restrictSet U inG) ≤ T.maxGamma inG := by
  intro n
  induction n with
  | zero => intro T h; have := arbSize_pos T; omega
  | succ n ih =>
    intro T hT inG
    cases T with
    | node b ch =>
      simp only [ArbTree.size] at hT
      have hlist : ∀ l : List (Finset V × ArbTree V), ArbTree.sizeList l ≤ n →
          ArbTree.maxGammaList (ArbTree.induceList U l) ≤ ArbTree.maxGammaList l := by
        intro l
        induction l with
        | nil => intro _; simp [ArbTree.induceList, ArbTree.maxGammaList]
        | cons hd rest ihL =>
          intro hl
          rcases hd with ⟨g, c⟩
          simp only [ArbTree.sizeList] at hl
          simp only [ArbTree.induceList, ArbTree.maxGammaList]
          exact max_le_max (ih c (by omega) g) (ihL (by omega))
      simp only [ArbTree.induce, ArbTree.maxGamma, outGuards_induceList, ← restrictSet_union]
      exact max_le_max (card_restrictSet_le U _) (hlist ch (by omega))

private lemma dtwLe_induce {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} (U : Finset V) (h : D.dtwLe w) : (D.induce U).dtwLe w := by
  obtain ⟨T, ⟨hverts, hpart, hnorm⟩, hmax⟩ := h
  refine ⟨ArbTree.induce U T, ⟨?_, isPartition_induce_aux U T.size T le_rfl hpart,
    isNormal_induce_aux U T.size T le_rfl hnorm⟩, ?_⟩
  · rw [verts_induce_aux U T.size T le_rfl, hverts, restrictSet_univ]
  · have h1 := maxGamma_induce_aux U T.size T le_rfl ∅
    rw [restrictSet_empty] at h1
    exact h1.trans hmax

private lemma dtwLe_mono {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (h : D.dtwLe w₁) : D.dtwLe w₂ := by
  obtain ⟨T, hT, hmax⟩ := h
  exact ⟨T, hT, by omega⟩

private lemma haven_le_dtw_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} (hdtw : D.dtwLe w) : ¬ D.HasDirectedHaven (w + 2) := by
  obtain ⟨T, ⟨hverts, _, hnorm⟩, hmax⟩ := hdtw
  rintro ⟨h, hScc, hMono⟩
  have hStep : ∀ n : ℕ, ∀ (t : ArbTree V) (inG : Finset V),
      t.size ≤ n → t.IsNormal D → t.maxGamma inG ≤ w + 1 →
      (∀ (hG : inG.card < w + 2), h inG hG ⊆ t.verts) → False := by
    intro n
    induction n with
    | zero => intro t _ hsz; have := arbSize_pos t; omega
    | succ n ih =>
      intro t inG hsz htNorm htMax hsub
      cases t with
      | node b ch =>
        let Z : Finset V := inG ∪ b ∪ ArbTree.outGuards ch
        have hZle : Z.card ≤ w + 1 := (maxGamma_node_le_iff.mp htMax).1
        have hZlt : Z.card < w + 2 := by omega
        have hinGsub : inG ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
        have hinGlt : inG.card < w + 2 := lt_of_le_of_lt (Finset.card_le_card hinGsub) hZlt
        obtain ⟨u, hu, heqZ⟩ := hScc Z hZlt
        have hxmem : u ∈ h Z hZlt := heqZ ▸ sccOf_self hu
        have hxVerts : u ∈ b ∪ ArbTree.vertsList ch :=
          hsub hinGlt (hMono inG Z hinGlt hZlt hinGsub hxmem)
        have hxNotB : u ∉ b := by
          intro hbu
          have huZ : u ∈ Z := Finset.mem_union_left _ (Finset.mem_union_right _ hbu)
          exact (Finset.mem_sdiff.mp hu).2 huZ
        have hxList : u ∈ ArbTree.vertsList ch :=
          (Finset.mem_union.mp hxVerts).resolve_left hxNotB
        obtain ⟨⟨g, c⟩, hmem, hxc⟩ := mem_vertsList.mp hxList
        have hgsub : g ⊆ Z := (subset_outGuards hmem).trans Finset.subset_union_right
        have hNormC := (isNormalList_iff.mp htNorm) (g, c) hmem
        have hMaxC := (maxGamma_node_le_iff.mp htMax).2 (g, c) hmem
        have hSubC : ∀ (hG : g.card < w + 2), h g hG ⊆ c.verts := by
          intro hG
          obtain ⟨v₀, hv₀, heqG⟩ := hScc g hG
          have hSCG : D.IsStronglyConnectedOn (h g hG) := heqG ▸ sccOf_isStronglyConnectedOn hv₀
          have hDisjG : Disjoint (h g hG) g := by
            rw [heqG]
            exact Finset.disjoint_left.mpr (fun _ hx =>
              (Finset.mem_sdiff.mp (sccOf_subset hx)).2)
          have huG : u ∈ h g hG := hMono g Z hG hZlt hgsub hxmem
          exact isZNormal_stronglyConnectedOn_subset hNormC.1 hSCG hDisjG
            ⟨u, Finset.mem_inter.mpr ⟨huG, hxc⟩⟩
        exact ih c g (by
          have hlt : c.size < (ArbTree.node b ch).size := arbSize_lt_of_mem (b := b) hmem
          omega) hNormC.2 hMaxC hSubC
  exact hStep T.size T ∅ le_rfl hnorm hmax (fun _ => hverts ▸ Finset.subset_univ _)

private def DirCycle.liftInduce {V : Type*} {D : Digraph V} {U : Finset V}
    (C : DirCycle (D.induce U)) : DirCycle D where
  seq := C.seq.map Subtype.val
  two_le_length := by simp [C.two_le_length]
  nodup := C.nodup.map Subtype.val_injective
  adj_cyclic i hi := by
    have hi' : i < C.seq.length := by simpa using hi
    have hstep := C.adj_cyclic i hi'
    have hlen : (C.seq.map Subtype.val).length = C.seq.length := List.length_map _
    simp only [List.getElem_map]
    simpa [Digraph.induce, hlen] using hstep

private lemma liftInduce_verts {V : Type*} [DecidableEq V] {D : Digraph V} {U : Finset V}
    (C : DirCycle (D.induce U)) : C.liftInduce.verts = C.verts.image Subtype.val := by
  ext v
  simp [DirCycle.verts, DirCycle.liftInduce]

private lemma liftInduce_verts_subset {V : Type*} [DecidableEq V] {D : Digraph V} {U : Finset V}
    (C : DirCycle (D.induce U)) : C.liftInduce.verts ⊆ U := by
  rw [liftInduce_verts]
  intro v hv
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
  exact x.2

private lemma hasDisjointCycles_add_one {V : Type*} [DecidableEq V] {D : Digraph V}
    {U : Finset V} {m : ℕ} (C₀ : DirCycle D) (hdisj0 : Disjoint C₀.verts U)
    (hU : (D.induce U).HasDisjointCycles m) : D.HasDisjointCycles (m + 1) := by
  obtain ⟨cycs, hdisj⟩ := hU
  refine ⟨fun i => if h : i.1 < m then (cycs ⟨i.1, h⟩).liftInduce else C₀, ?_⟩
  intro i j hij
  dsimp only
  split_ifs with hi hj
  · have hne : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj⟩ := fun h =>
      hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    rw [liftInduce_verts, liftInduce_verts]
    exact Finset.disjoint_left.mpr fun v hv1 hv2 => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hv2
      have hxy' : y = x := Subtype.ext hxy
      exact Finset.disjoint_left.mp (hdisj _ _ hne) hx (hxy' ▸ hy)
  · exact (Finset.disjoint_of_subset_right (liftInduce_verts_subset _) hdisj0).symm
  · exact Finset.disjoint_of_subset_right (liftInduce_verts_subset _) hdisj0
  · exact (hij (Fin.ext (by omega))).elim

private lemma hasDisjointCycles_add_two {V : Type*} [DecidableEq V] {D : Digraph V}
    {U : Finset V} {m : ℕ} (C₁ C₂ : DirCycle D) (h12 : Disjoint C₁.verts C₂.verts)
    (h1U : Disjoint C₁.verts U) (h2U : Disjoint C₂.verts U)
    (hU : (D.induce U).HasDisjointCycles m) : D.HasDisjointCycles (m + 2) := by
  obtain ⟨cycs, hdisj⟩ := hU
  refine ⟨fun i =>
    if h : i.1 < m then (cycs ⟨i.1, h⟩).liftInduce
    else if i.1 = m then C₁ else C₂, ?_⟩
  intro i j hij
  dsimp only
  split_ifs with hi hj1 hj2 hj3 hj4
  · have hne : (⟨i.1, hi⟩ : Fin m) ≠ ⟨j.1, hj1⟩ := fun h =>
      hij (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
    rw [liftInduce_verts, liftInduce_verts]
    exact Finset.disjoint_left.mpr fun v hv1 hv2 => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hv2
      exact Finset.disjoint_left.mp (hdisj _ _ hne) hx ((Subtype.ext hxy) ▸ hy)
  · exact (Finset.disjoint_of_subset_right (liftInduce_verts_subset _) h1U).symm
  · exact (Finset.disjoint_of_subset_right (liftInduce_verts_subset _) h2U).symm
  · exact Finset.disjoint_of_subset_right (liftInduce_verts_subset _) h1U
  · exact (hij (Fin.ext (by omega))).elim
  · exact h12
  · exact Finset.disjoint_of_subset_right (liftInduce_verts_subset _) h2U
  · exact h12.symm
  · exact (hij (Fin.ext (by omega))).elim

private lemma not_cycle_in_induce_of_isFVS {V : Type*} [DecidableEq V]
    {D : Digraph V} {U : Finset V} {F' : Finset {v : V // v ∈ U}}
    (hF' : (D.induce U).IsFVS F') {C : DirCycle D}
    (hsub : C.verts ⊆ U) (hdisj : Disjoint C.verts (F'.image Subtype.val)) : False := by
  have hlift : ∀ {a b : V}, D.PosReachesIn C.verts a b →
      ∀ (ha : a ∈ C.verts) (hb : b ∈ C.verts),
        (D.induce U).PosReachesIn (Finset.univ \ F') ⟨a, hsub ha⟩ ⟨b, hsub hb⟩ := by
    intro a b hab
    induction hab with
    | @single y hstep =>
      intro ha hy
      have ha' : (⟨a, hsub ha⟩ : {v : V // v ∈ U}) ∈ Finset.univ \ F' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          Finset.disjoint_left.mp hdisj ha (Finset.mem_image.mpr ⟨⟨a, hsub ha⟩, h, rfl⟩)⟩
      have hy' : (⟨y, hsub hy⟩ : {v : V // v ∈ U}) ∈ Finset.univ \ F' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          Finset.disjoint_left.mp hdisj hy (Finset.mem_image.mpr ⟨⟨y, hsub hy⟩, h, rfl⟩)⟩
      exact Relation.TransGen.single ⟨ha', hy', hstep.2.2⟩
    | @tail y z _ hstep ih =>
      intro ha hz
      have hy' : (⟨y, hsub hstep.1⟩ : {v : V // v ∈ U}) ∈ Finset.univ \ F' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          Finset.disjoint_left.mp hdisj hstep.1 (Finset.mem_image.mpr ⟨⟨y, hsub hstep.1⟩, h, rfl⟩)⟩
      have hz' : (⟨z, hsub hz⟩ : {v : V // v ∈ U}) ∈ Finset.univ \ F' :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
          Finset.disjoint_left.mp hdisj hz (Finset.mem_image.mpr ⟨⟨z, hsub hz⟩, h, rfl⟩)⟩
      exact (ih ha hstep.1).tail ⟨hy', hz', hstep.2.2⟩
  have hnotA := dirCycle_not_isAcyclicOn C Finset.Subset.rfl
  unfold Digraph.IsAcyclicOn at hnotA
  push Not at hnotA
  obtain ⟨u, hu⟩ := hnotA
  rcases Relation.TransGen.head'_iff.mp hu with ⟨_, hstep, _⟩
  exact hF' ⟨u, hsub hstep.1⟩ (hlift hu hstep.1 hstep.1)

/-! ### Strike 4B.1 — Path-Descent Guard-Forcing, Exact `dtw ≤ 1` Erdős–Pósa, & All-`k` BT -/

private lemma path_descent_guard_forcing_aux {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (w : ℕ) :
    ∀ n : ℕ, ∀ (T : ArbTree V) (gIn : Finset V), T.size ≤ n →
      (∀ (d : ArbTree V) (gd : Finset V), T.IsStrictDesc gd d → D.IsAcyclicOn (d.verts \ gd)) →
      T.maxGamma gIn ≤ w + 1 → T.IsNormal D →
      ∀ {z : V}, z ∈ T.verts → z ∉ T.gamma gIn →
      ∃ (d : ArbTree V) (gd : Finset V),
        d.verts ⊆ T.verts ∧ z ∈ d.verts ∧ z ∉ gd ∧ gd ⊆ T.gamma gIn ∧ gd.card ≤ w ∧
        D.IsZNormal d.verts gd ∧ D.IsAcyclicOn (d.verts \ gd) := by
  intro n
  induction n with
  | zero => intro T _ hsz; have := arbSize_pos T; omega
  | succ n ih =>
    intro T gIn hsz hDesc hW hN z hz hzG
    cases T with
    | node b ch =>
      have hzb : z ∉ b := fun h =>
        hzG (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hzL : z ∈ ArbTree.vertsList ch := (Finset.mem_union.mp hz).resolve_left hzb
      obtain ⟨⟨g, c⟩, hmem, hzc⟩ := mem_vertsList.mp hzL
      have hcSub : c.verts ⊆ (ArbTree.node b ch).verts :=
        (verts_subset_vertsList hmem).trans Finset.subset_union_right
      have hgSub : g ⊆ (ArbTree.node b ch).gamma gIn :=
        (subset_outGuards hmem).trans Finset.subset_union_right
      have hzg : z ∉ g := fun h => hzG (hgSub h)
      have hNC := (isNormalList_iff.mp hN) (g, c) hmem
      have hWC := (maxGamma_node_le_iff.mp hW).2 (g, c) hmem
      have hAcycC : D.IsAcyclicOn (c.verts \ g) := hDesc c g (.child hmem)
      by_cases hgw : g.card ≤ w
      · exact ⟨c, g, hcSub, hzc, hzg, hgSub, hgw, hNC.1, hAcycC⟩
      · have hGcard : ((ArbTree.node b ch).gamma gIn).card ≤ w + 1 :=
          (maxGamma_node_le_iff.mp hW).1
        have hgEqG : g = (ArbTree.node b ch).gamma gIn :=
          Finset.eq_of_subset_of_card_le hgSub (by omega)
        have hgSubCG : g ⊆ c.gamma g := inG_subset_gamma c g
        have hCGcard : (c.gamma g).card ≤ w + 1 :=
          (card_gamma_le_maxGamma c g).trans hWC
        have hgEqCG : g = c.gamma g :=
          Finset.eq_of_subset_of_card_le hgSubCG (by omega)
        have hCG_eq : c.gamma g = (ArbTree.node b ch).gamma gIn :=
          hgEqCG.symm.trans hgEqG
        have hszC : c.size ≤ n := by
          have hlt := arbSize_lt_of_mem (b := b) hmem
          dsimp only at hlt
          omega
        obtain ⟨d, gd, hdSub, hzd, hzdg, hgdSub, hgdw, hdZN, hdAcyc⟩ :=
          ih c g hszC (fun d gd hdesc => hDesc d gd (.trans hmem hdesc)) hWC hNC.2
            hzc (by rwa [hCG_eq])
        exact ⟨d, gd, hdSub.trans hcSub, hzd, hzdg, hCG_eq ▸ hgdSub, hgdw, hdZN, hdAcyc⟩

/-- **Lemma 4B.1a (`path_descent_guard_forcing`):** Universal all-width Path-Descent Guard-Forcing
Lemma. For every deepest cyclic subtree `(T, gIn)` of width `≤ w` and every `z ∈ T.verts \ Γ`,
descending to the bag of `z` produces a strict descendant `(d, gd)` with `d.verts ⊆ T.verts`,
`z ∈ d.verts \ gd`, `gd ⊆ Γ`, `|gd| ≤ w`, `D.IsZNormal d.verts gd`, and `d.verts \ gd` acyclic. -/
theorem path_descent_guard_forcing
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (w : ℕ)
    (T : ArbTree V) (gIn : Finset V) (hDeep : IsDeepestCyclic D T gIn)
    (hW : T.maxGamma gIn ≤ w + 1) (hN : T.IsNormal D) (_hP : T.IsPartition)
    {z : V} (hz : z ∈ T.verts) (hzG : z ∉ T.gamma gIn) :
    ∃ (d : ArbTree V) (gd : Finset V),
      d.verts ⊆ T.verts ∧ z ∈ d.verts ∧ z ∉ gd ∧ gd ⊆ T.gamma gIn ∧ gd.card ≤ w ∧
      D.IsZNormal d.verts gd ∧ D.IsAcyclicOn (d.verts \ gd) :=
  path_descent_guard_forcing_aux D w T.size T gIn le_rfl hDeep.2 hW hN hz hzG

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.path_descent_guard_forcing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms path_descent_guard_forcing

private lemma no_cycle_through_in_descendant {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {dVerts gd : Finset V} {z : V} {C : DirCycle D}
    (hz : z ∈ dVerts) (hZN : D.IsZNormal dVerts gd) (hAcyc : D.IsAcyclicOn (dVerts \ gd))
    (hzC : z ∈ C.verts) (hdisj : Disjoint C.verts gd) : False := by
  have hsub : C.verts ⊆ dVerts :=
    isZNormal_cycle_subset hZN hdisj ⟨z, Finset.mem_inter.mpr ⟨hzC, hz⟩⟩
  have hsub' : C.verts ⊆ dVerts \ gd := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hsub hv, Finset.disjoint_left.mp hdisj hv⟩
  exact dirCycle_not_isAcyclicOn C hsub' hAcyc

private lemma cycle_hits_gamma_of_mem_verts {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {w : ℕ} {T : ArbTree V} {gIn : Finset V}
    (hDeep : IsDeepestCyclic D T gIn) (hW : T.maxGamma gIn ≤ w + 1)
    (hN : T.IsNormal D) (hP : T.IsPartition) {C : DirCycle D} {z : V}
    (hzT : z ∈ T.verts) (hzC : z ∈ C.verts) :
    (C.verts ∩ T.gamma gIn).Nonempty := by
  by_cases hzG : z ∈ T.gamma gIn
  · exact ⟨z, Finset.mem_inter.mpr ⟨hzC, hzG⟩⟩
  · obtain ⟨d, gd, _, hzd, _, hgdSub, _, hdZN, hdAcyc⟩ :=
      path_descent_guard_forcing D w T gIn hDeep hW hN hP hzT hzG
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisjG : Disjoint C.verts (T.gamma gIn) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzC
      (Finset.disjoint_of_subset_right hgdSub hdisjG)

private lemma dtw_le_one_erdos_posa_aux :
    ∀ k : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
      D.dtwLe 1 →
      D.HasDisjointCycles k ∨ ∃ F : Finset V, D.IsFVS F ∧ F.card + 1 ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ D hdtw
    cases k with
    | zero =>
      exact Or.inl ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    | succ m =>
      by_cases hAcyc : D.IsAcyclicOn Finset.univ
      · exact Or.inr ⟨∅, by simpa [Digraph.IsFVS] using hAcyc, by simp⟩
      · obtain ⟨T, gIn, hDeep, hN, hP, hW, hZN⟩ := exists_deepest_cyclic_subtree hdtw hAcyc
        obtain ⟨Cstar, hCstarSub⟩ := exists_cycle_of_not_isAcyclicOn hDeep.1
        obtain ⟨v0, hv0C⟩ := dirCycle_verts_nonempty Cstar
        have hv0T : v0 ∈ T.verts := (Finset.mem_sdiff.mp (hCstarSub hv0C)).1
        have hΓne : (T.gamma gIn).Nonempty := by
          obtain ⟨u, hu⟩ := cycle_hits_gamma_of_mem_verts hDeep hW hN hP hv0T hv0C
          exact ⟨u, (Finset.mem_inter.mp hu).2⟩
        have hΓle : (T.gamma gIn).card ≤ 2 := (card_gamma_le_maxGamma T gIn).trans hW
        have hΓpos : 1 ≤ (T.gamma gIn).card := Finset.card_pos.mpr hΓne
        have hΓcases : (T.gamma gIn).card = 1 ∨ (T.gamma gIn).card = 2 := by omega
        rcases hΓcases with hΓ1 | hΓ2
        · -- Case 1: |Γ*| = 1
          obtain ⟨b, hΓeq⟩ := Finset.card_eq_one.mp hΓ1
          let Wdel : Finset V := T.verts ∪ {b}
          let U : Finset V := Finset.univ \ Wdel
          rcases ih m (by omega) (D.induce U) (dtwLe_induce U hdtw) with hCycs | ⟨F', hF', hF'c⟩
          · left
            have hdisjC : Disjoint Cstar.verts U := Finset.disjoint_left.mpr fun x hx hxU =>
              (Finset.mem_sdiff.mp hxU).2
                (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hCstarSub hx)).1)
            exact hasDisjointCycles_add_one Cstar hdisjC hCycs
          · right
            refine ⟨F'.image Subtype.val ∪ {b}, ?_, ?_⟩
            · by_contra hnotA
              obtain ⟨C, hCsub⟩ := exists_cycle_of_not_isAcyclicOn hnotA
              have hbC : b ∉ C.verts := fun hb =>
                (Finset.mem_sdiff.mp (hCsub hb)).2
                  (Finset.mem_union_right _ (Finset.mem_singleton_self b))
              have hCdisjT : Disjoint C.verts T.verts :=
                Finset.disjoint_left.mpr fun z hzC hzT => by
                  obtain ⟨u, hu⟩ := cycle_hits_gamma_of_mem_verts hDeep hW hN hP hzT hzC
                  rw [Finset.mem_inter, hΓeq, Finset.mem_singleton] at hu
                  exact hbC (hu.2 ▸ hu.1)
              have hCU : C.verts ⊆ U := fun x hx =>
                Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hWmem => by
                  rcases Finset.mem_union.mp hWmem with hT | hb
                  · exact Finset.disjoint_left.mp hCdisjT hx hT
                  · exact hbC (Finset.mem_singleton.mp hb ▸ hx)⟩
              have hCF : Disjoint C.verts (F'.image Subtype.val) :=
                Finset.disjoint_left.mpr fun x hx hxf =>
                  (Finset.mem_sdiff.mp (hCsub hx)).2 (Finset.mem_union_left _ hxf)
              exact not_cycle_in_induce_of_isFVS hF' hCU hCF
            · have hle1 : (F'.image Subtype.val ∪ {b}).card ≤ (F'.image Subtype.val).card + 1 := by
                simpa using Finset.card_union_le (F'.image Subtype.val) {b}
              have hle2 : (F'.image Subtype.val).card ≤ F'.card := Finset.card_image_le
              omega
        · -- |Γ*| = 2: write Γ* = {a, b}, a ≠ b
          obtain ⟨a, b, hab, hΓeq⟩ := Finset.card_eq_two.mp hΓ2
          have hgInSub : gIn ⊆ {a, b} := hΓeq ▸ inG_subset_gamma T gIn
          by_cases hgInNe : gIn.Nonempty
          · -- Case 2: |Γ*| = 2 and gIn nonempty (must be singleton {a} or {b})
            have hgInNeΓ : gIn ≠ {a, b} := by
              intro hEq
              obtain ⟨u, hu⟩ := cycle_hits_gamma_of_mem_verts hDeep hW hN hP hv0T hv0C
              rw [Finset.mem_inter, hΓeq, ← hEq] at hu
              exact (Finset.mem_sdiff.mp (hCstarSub hu.1)).2 hu.2
            have hgInCard : gIn.card = 1 := by
              have hle : gIn.card ≤ 2 := by
                have := Finset.card_le_card hgInSub
                rw [Finset.card_pair hab] at this
                exact this
              have hne2 : gIn.card ≠ 2 := fun h2 =>
                hgInNeΓ (Finset.eq_of_subset_of_card_le hgInSub
                  (by rw [Finset.card_pair hab]; omega))
              have hpos := Finset.card_pos.mpr hgInNe
              omega
            obtain ⟨x, hxgIn⟩ := Finset.card_eq_one.mp hgInCard
            have hxab : x ∈ ({a, b} : Finset V) := hgInSub (hxgIn ▸ Finset.mem_singleton_self x)
            have hpair : ∃ y : V, y ≠ x ∧ T.gamma gIn = {x, y} := by
              rcases Finset.mem_insert.mp hxab with rfl | hxb
              · exact ⟨b, hab.symm, hΓeq⟩
              · rw [Finset.mem_singleton.mp hxb]
                exact ⟨a, hab, by rw [hΓeq, Finset.pair_comm]⟩
            obtain ⟨y, hyx, hΓxy⟩ := hpair
            have hCstar_no_x : x ∉ Cstar.verts := fun hx =>
              (Finset.mem_sdiff.mp (hCstarSub hx)).2 (hxgIn ▸ Finset.mem_singleton_self x)
            have hKeyClaim : ∀ C : DirCycle D, y ∉ C.verts → Disjoint C.verts Cstar.verts := by
              intro C hyC
              refine Finset.disjoint_left.mpr fun z hzC hzS => ?_
              have hzT : z ∈ T.verts := (Finset.mem_sdiff.mp (hCstarSub hzS)).1
              have hzG : z ∉ T.gamma gIn := by
                rw [hΓxy, Finset.mem_insert, Finset.mem_singleton]
                rintro (rfl | rfl)
                · exact hCstar_no_x hzS
                · exact hyC hzC
              obtain ⟨d, gd, _, hzd, _, hgdSub, hgd1, hdZN, hdAcyc⟩ :=
                path_descent_guard_forcing D 1 T gIn hDeep hW hN hP hzT hzG
              rw [hΓxy] at hgdSub
              have hy_mem : y ∈ gd := by
                by_contra hygd
                have hdisjS : Disjoint Cstar.verts gd :=
                  Finset.disjoint_left.mpr fun v hv hvgd => by
                    rcases Finset.mem_insert.mp (hgdSub hvgd) with rfl | hv'
                    · exact hCstar_no_x hv
                    · exact hygd (Finset.mem_singleton.mp hv' ▸ hvgd)
                exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzS hdisjS
              have hx_mem : x ∈ gd := by
                by_contra hxgd
                have hdisjC : Disjoint C.verts gd :=
                  Finset.disjoint_left.mpr fun v hv hvgd => by
                    rcases Finset.mem_insert.mp (hgdSub hvgd) with rfl | hv'
                    · exact hxgd hvgd
                    · exact hyC (Finset.mem_singleton.mp hv' ▸ hv)
                exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzC hdisjC
              have h2le : ({x, y} : Finset V).card ≤ gd.card := Finset.card_le_card (by
                intro v hv
                rcases Finset.mem_insert.mp hv with rfl | hv'
                · exact hx_mem
                · exact Finset.mem_singleton.mp hv' ▸ hy_mem)
              rw [Finset.card_pair hyx.symm] at h2le
              omega
            let Wdel : Finset V := Cstar.verts ∪ {y}
            let U : Finset V := Finset.univ \ Wdel
            rcases ih m (by omega) (D.induce U) (dtwLe_induce U hdtw) with hCycs | ⟨F', hF', hF'c⟩
            · left
              have hdisjC : Disjoint Cstar.verts U := Finset.disjoint_left.mpr fun v hv hvU =>
                (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ hv)
              exact hasDisjointCycles_add_one Cstar hdisjC hCycs
            · right
              refine ⟨F'.image Subtype.val ∪ {y}, ?_, ?_⟩
              · by_contra hnotA
                obtain ⟨C, hCsub⟩ := exists_cycle_of_not_isAcyclicOn hnotA
                have hyC : y ∉ C.verts := fun hy =>
                  (Finset.mem_sdiff.mp (hCsub hy)).2
                    (Finset.mem_union_right _ (Finset.mem_singleton_self y))
                have hCdisjS := hKeyClaim C hyC
                have hCU : C.verts ⊆ U := fun v hv =>
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hWmem => by
                    rcases Finset.mem_union.mp hWmem with hS | hy
                    · exact Finset.disjoint_left.mp hCdisjS hv hS
                    · exact hyC (Finset.mem_singleton.mp hy ▸ hv)⟩
                have hCF : Disjoint C.verts (F'.image Subtype.val) :=
                  Finset.disjoint_left.mpr fun v hv hvf =>
                    (Finset.mem_sdiff.mp (hCsub hv)).2 (Finset.mem_union_left _ hvf)
                exact not_cycle_in_induce_of_isFVS hF' hCU hCF
              · have hle1 : (F'.image Subtype.val ∪ {y}).card ≤
                    (F'.image Subtype.val).card + 1 := by
                  simpa using Finset.card_union_le (F'.image Subtype.val) {y}
                have hle2 : (F'.image Subtype.val).card ≤ F'.card := Finset.card_image_le
                omega
          · -- Case 3: |Γ*| = 2 and gIn = ∅
            have hgInEmpty : gIn = ∅ := Finset.not_nonempty_iff_eq_empty.mp hgInNe
            have hZNe : D.IsZNormal T.verts ∅ := hgInEmpty ▸ hZN
            by_cases hSubA : D.IsAcyclicOn (T.verts \ {a}) ∨ D.IsAcyclicOn (T.verts \ {b})
            · -- Subcase 3a: one of T*\a, T*\b is acyclic
              have hpick : ∃ y : V, D.IsAcyclicOn (T.verts \ {y}) := by
                rcases hSubA with ha | hb
                · exact ⟨a, ha⟩
                · exact ⟨b, hb⟩
              obtain ⟨y, hyAcyc⟩ := hpick
              let Wdel : Finset V := T.verts ∪ {y}
              let U : Finset V := Finset.univ \ Wdel
              rcases ih m (by omega) (D.induce U) (dtwLe_induce U hdtw) with
                  hCycs | ⟨F', hF', hF'c⟩
              · left
                have hdisjC : Disjoint Cstar.verts U := Finset.disjoint_left.mpr fun v hv hvU =>
                  (Finset.mem_sdiff.mp hvU).2
                    (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hCstarSub hv)).1)
                exact hasDisjointCycles_add_one Cstar hdisjC hCycs
              · right
                refine ⟨F'.image Subtype.val ∪ {y}, ?_, ?_⟩
                · by_contra hnotA
                  obtain ⟨C, hCsub⟩ := exists_cycle_of_not_isAcyclicOn hnotA
                  have hyC : y ∉ C.verts := fun hy =>
                    (Finset.mem_sdiff.mp (hCsub hy)).2
                      (Finset.mem_union_right _ (Finset.mem_singleton_self y))
                  have hCdisjT : Disjoint C.verts T.verts :=
                    Finset.disjoint_left.mpr fun z hzC hzT => by
                      have hCT : C.verts ⊆ T.verts :=
                        isZNormal_cycle_subset hZNe (Finset.disjoint_empty_right _)
                          ⟨z, Finset.mem_inter.mpr ⟨hzC, hzT⟩⟩
                      have hCTy : C.verts ⊆ T.verts \ {y} := fun v hv =>
                        Finset.mem_sdiff.mpr ⟨hCT hv, fun hvy =>
                          hyC (Finset.mem_singleton.mp hvy ▸ hv)⟩
                      exact dirCycle_not_isAcyclicOn C hCTy hyAcyc
                  have hCU : C.verts ⊆ U := fun v hv =>
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hWmem => by
                      rcases Finset.mem_union.mp hWmem with hT | hy
                      · exact Finset.disjoint_left.mp hCdisjT hv hT
                      · exact hyC (Finset.mem_singleton.mp hy ▸ hv)⟩
                  have hCF : Disjoint C.verts (F'.image Subtype.val) :=
                    Finset.disjoint_left.mpr fun v hv hvf =>
                      (Finset.mem_sdiff.mp (hCsub hv)).2 (Finset.mem_union_left _ hvf)
                  exact not_cycle_in_induce_of_isFVS hF' hCU hCF
                · have hle1 : (F'.image Subtype.val ∪ {y}).card ≤
                      (F'.image Subtype.val).card + 1 := by
                    simpa using Finset.card_union_le (F'.image Subtype.val) {y}
                  have hle2 : (F'.image Subtype.val).card ≤ F'.card := Finset.card_image_le
                  omega
            · -- Subcase 3b: both T*\a and T*\b contain cycles Cb and Ca
              push Not at hSubA
              obtain ⟨Cb, hCbSub⟩ := exists_cycle_of_not_isAcyclicOn hSubA.1
              obtain ⟨Ca, hCaSub⟩ := exists_cycle_of_not_isAcyclicOn hSubA.2
              have haCb : a ∉ Cb.verts := fun ha =>
                (Finset.mem_sdiff.mp (hCbSub ha)).2 (Finset.mem_singleton_self a)
              have hbCa : b ∉ Ca.verts := fun hb =>
                (Finset.mem_sdiff.mp (hCaSub hb)).2 (Finset.mem_singleton_self b)
              have hDisjAB : Disjoint Ca.verts Cb.verts := by
                refine Finset.disjoint_left.mpr fun z hzA hzB => ?_
                have hzT : z ∈ T.verts := (Finset.mem_sdiff.mp (hCaSub hzA)).1
                have hzG : z ∉ T.gamma gIn := by
                  rw [hΓeq, Finset.mem_insert, Finset.mem_singleton]
                  rintro (rfl | rfl)
                  · exact haCb hzB
                  · exact hbCa hzA
                obtain ⟨d, gd, _, hzd, _, hgdSub, hgd1, hdZN, hdAcyc⟩ :=
                  path_descent_guard_forcing D 1 T gIn hDeep hW hN hP hzT hzG
                rw [hΓeq] at hgdSub
                have ha_mem : a ∈ gd := by
                  by_contra hagd
                  have hdisj : Disjoint Ca.verts gd :=
                    Finset.disjoint_left.mpr fun v hv hvgd => by
                      rcases Finset.mem_insert.mp (hgdSub hvgd) with rfl | hv'
                      · exact hagd hvgd
                      · exact hbCa (Finset.mem_singleton.mp hv' ▸ hv)
                  exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzA hdisj
                have hb_mem : b ∈ gd := by
                  by_contra hbgd
                  have hdisj : Disjoint Cb.verts gd :=
                    Finset.disjoint_left.mpr fun v hv hvgd => by
                      rcases Finset.mem_insert.mp (hgdSub hvgd) with rfl | hv'
                      · exact haCb hv
                      · exact hbgd (Finset.mem_singleton.mp hv' ▸ hvgd)
                  exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzB hdisj
                have h2le : ({a, b} : Finset V).card ≤ gd.card := Finset.card_le_card (by
                  intro v hv
                  rcases Finset.mem_insert.mp hv with rfl | hv'
                  · exact ha_mem
                  · exact Finset.mem_singleton.mp hv' ▸ hb_mem)
                rw [Finset.card_pair hab] at h2le
                omega
              cases m with
              | zero =>
                exact Or.inl ⟨fun _ => Ca, fun i j hij => (hij (Fin.ext (by omega))).elim⟩
              | succ m' =>
                let Wdel : Finset V := T.verts ∪ {a, b}
                let U : Finset V := Finset.univ \ Wdel
                rcases ih m' (by omega) (D.induce U) (dtwLe_induce U hdtw) with
                    hCycs | ⟨F', hF', hF'c⟩
                · left
                  have h1U : Disjoint Ca.verts U := Finset.disjoint_left.mpr fun v hv hvU =>
                    (Finset.mem_sdiff.mp hvU).2
                      (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hCaSub hv)).1)
                  have h2U : Disjoint Cb.verts U := Finset.disjoint_left.mpr fun v hv hvU =>
                    (Finset.mem_sdiff.mp hvU).2
                      (Finset.mem_union_left _ (Finset.mem_sdiff.mp (hCbSub hv)).1)
                  exact hasDisjointCycles_add_two Ca Cb hDisjAB h1U h2U hCycs
                · right
                  refine ⟨F'.image Subtype.val ∪ {a, b}, ?_, ?_⟩
                  · by_contra hnotA
                    obtain ⟨C, hCsub⟩ := exists_cycle_of_not_isAcyclicOn hnotA
                    have habC : Disjoint C.verts {a, b} :=
                      Finset.disjoint_left.mpr fun v hv hvab =>
                        (Finset.mem_sdiff.mp (hCsub hv)).2 (Finset.mem_union_right _ hvab)
                    have hCdisjT : Disjoint C.verts T.verts :=
                      Finset.disjoint_left.mpr fun z hzC hzT => by
                        obtain ⟨u, hu⟩ := cycle_hits_gamma_of_mem_verts hDeep hW hN hP hzT hzC
                        rw [Finset.mem_inter, hΓeq] at hu
                        exact Finset.disjoint_left.mp habC hu.1 hu.2
                    have hCU : C.verts ⊆ U := fun v hv =>
                      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hWmem => by
                        rcases Finset.mem_union.mp hWmem with hT | habm
                        · exact Finset.disjoint_left.mp hCdisjT hv hT
                        · exact Finset.disjoint_left.mp habC hv habm⟩
                    have hCF : Disjoint C.verts (F'.image Subtype.val) :=
                      Finset.disjoint_left.mpr fun v hv hvf =>
                        (Finset.mem_sdiff.mp (hCsub hv)).2 (Finset.mem_union_left _ hvf)
                    exact not_cycle_in_induce_of_isFVS hF' hCU hCF
                  · have hle1 : (F'.image Subtype.val ∪ {a, b}).card ≤
                        (F'.image Subtype.val).card + ({a, b} : Finset V).card :=
                      Finset.card_union_le _ _
                    have hle2 : (F'.image Subtype.val).card ≤ F'.card := Finset.card_image_le
                    rw [Finset.card_pair hab] at hle1
                    omega

/-- **Theorem 4B.1(1) (`dtw_le_one_erdos_posa_exact`):** Exact Directed Erdős–Pósa Equality at
`dtw ≤ 1` (`τ_fvs = ν_cyc`, digons allowed, arbitrary `g_c ∩ c.verts`). -/
theorem dtw_le_one_erdos_posa_exact
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hdtw : D.dtwLe 1) (k : ℕ) :
    D.HasDisjointCycles k ∨ ∃ F : Finset V, D.IsFVS F ∧ F.card + 1 ≤ k :=
  dtw_le_one_erdos_posa_aux k D hdtw

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.dtw_le_one_erdos_posa_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw_le_one_erdos_posa_exact

/-- **Theorem 4B.1(2) (`dtw_le_one_bt_double_strength`):** Double-Strength All-`k`
Bermond–Thomassen at `dtw ≤ 1`: on every nonempty digraph with `dtw(D) ≤ 1` and `δ⁺(D) ≥ k`,
`D` contains `k` pairwise vertex-disjoint directed cycles. -/
theorem dtw_le_one_bt_double_strength
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hdtw : D.dtwLe 1) (k : ℕ) (hdeg : ∀ v : V, k ≤ (D.outNeighbors v).card) :
    D.HasDisjointCycles k := by
  rcases dtw_le_one_erdos_posa_exact D hdtw k with hCycs | ⟨F, hF, hFcard⟩
  · exact hCycs
  · have hle := minOutDeg_le_fvs hdeg hF
    omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.dtw_le_one_bt_double_strength' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw_le_one_bt_double_strength

/-! ### Strike 4B.2 — `dtw ≤ τ_fvs`, Tournament Haven Lift, & `haven ≤ 3` `k = 2` BT -/

private lemma build_linear_arbTree_of_acyclic {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {F : Finset V} (hF : D.IsFVS F) :
    ∀ n : ℕ, ∀ S : Finset V, S.card = n → S ⊆ Finset.univ \ F →
      (∀ x ∈ S, ∀ y ∈ Finset.univ \ F, D.adj x y → y ∈ S) →
      ∃ ch : List (Finset V × ArbTree V),
        ArbTree.vertsList ch = S ∧ ArbTree.IsPartitionList ch ∧ ArbTree.IsNormalList D ch ∧
        ArbTree.outGuards ch ⊆ F ∧ ArbTree.maxGammaList ch ≤ F.card + 1 := by
  intro n
  induction n with
  | zero =>
    intro S hcard _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨[], rfl, trivial, trivial, Finset.empty_subset F, by simp [ArbTree.maxGammaList]⟩
  | succ m ih =>
    intro S hcard hsub hout
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hAcycS : D.IsAcyclicOn S := isAcyclicOn_mono hsub hF
    obtain ⟨v, hvS, hsrc⟩ := exists_source_in_acyclic hAcycS hSne
    let S' : Finset V := S.erase v
    have hS'card : S'.card = m := by
      rw [Finset.card_erase_of_mem hvS, hcard]; omega
    have hS'sub : S' ⊆ Finset.univ \ F := (Finset.erase_subset v S).trans hsub
    have hS'out : ∀ x ∈ S', ∀ y ∈ Finset.univ \ F, D.adj x y → y ∈ S' := by
      intro x hx y hy hxy
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hyS : y ∈ S := hout x hxS y hy hxy
      exact Finset.mem_erase.mpr ⟨fun h => hsrc x hxS (h ▸ hxy), hyS⟩
    obtain ⟨ch', hV', hP', hN', hG', hM'⟩ := ih S' hS'card hS'sub hS'out
    let T : ArbTree V := ArbTree.node {v} ch'
    have hTV : T.verts = S := by
      simp only [T, ArbTree.verts, hV', S']
      exact Finset.insert_erase hvS
    have hZN : D.IsZNormal T.verts F := by
      rw [hTV]
      exact isZNormal_of_outClosed_in (fun x hx y hy hxy =>
        hout x (Finset.mem_sdiff.mp hx).1 y hy hxy)
    have hTP : T.IsPartition := by
      refine ⟨?_, hP'⟩
      rw [hV']
      exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v S)
    have hTM : T.maxGamma F ≤ F.card + 1 := by
      rw [maxGamma_node_le_iff]
      refine ⟨?_, fun p hp => (maxGammaList_le_iff.mp hM') p hp⟩
      have hunion : F ∪ {v} ∪ ArbTree.outGuards ch' = F ∪ {v} := by
        ext x
        simp only [Finset.mem_union]
        exact ⟨fun h => h.elim id (fun hg => Or.inl (hG' hg)), Or.inl⟩
      rw [hunion]
      have hle := Finset.card_union_le F {v}
      simpa using hle
    refine ⟨[(F, T)], ?_, ?_, ?_, ?_, ?_⟩
    · simp [ArbTree.vertsList, hTV]
    · simp [ArbTree.IsPartitionList, ArbTree.vertsList, hTP]
    · simp [ArbTree.IsNormalList, hZN, T, ArbTree.IsNormal, hN']
    · simp [ArbTree.outGuards]
    · simp [ArbTree.maxGammaList, hTM]

/-- **Theorem 4B.2(1) (`dtw_le_fvs_card`):** Universal upper bound `dtw(D) ≤ τ_fvs(D)` via a
topological linear `ArbTree`. -/
theorem dtw_le_fvs_card
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (F : Finset V) (hF : D.IsFVS F) :
    D.dtwLe F.card := by
  obtain ⟨ch, hV, hP, hN, hG, hM⟩ :=
    build_linear_arbTree_of_acyclic hF (Finset.univ \ F).card (Finset.univ \ F) rfl
      Finset.Subset.rfl (fun _ _ _ hy _ => hy)
  refine ⟨ArbTree.node F ch, ⟨?_, ?_, hN⟩, ?_⟩
  · simp [ArbTree.verts, hV]
  · exact ⟨by rw [hV]; exact Finset.disjoint_sdiff, hP⟩
  · rw [maxGamma_node_le_iff]
    refine ⟨?_, fun p hp => (maxGammaList_le_iff.mp hM) p hp⟩
    have hunion : ∅ ∪ F ∪ ArbTree.outGuards ch = F := by
      ext x
      simp only [Finset.empty_union, Finset.mem_union]
      exact ⟨fun h => h.elim id (fun hg => hG hg), Or.inl⟩
    rw [hunion]
    omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.dtw_le_fvs_card' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms dtw_le_fvs_card

/-- **Theorem 4B.2(2) (`intercyclic_fvs_ge_three_implies_haven_four`):** Tournament Middle-Vertex
Intercyclic Haven Lift: `ν_cyc(D) = 1 ∧ τ_fvs(D) ≥ 3 ⇒ HasDirectedHaven D 4 ∧ ¬ dtwLe D 2`. -/
theorem intercyclic_fvs_ge_three_implies_haven_four
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hnu : ¬ D.HasDisjointCycles 2)
    (htau : ∀ F : Finset V, D.IsFVS F → 3 ≤ F.card) :
    D.HasDirectedHaven 4 ∧ ¬ D.dtwLe 2 := by
  classical
  have hPairInter : ∀ C₁ C₂ : DirCycle D, (C₁.verts ∩ C₂.verts).Nonempty := by
    intro C₁ C₂
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint C₁.verts C₂.verts := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    apply hnu
    refine ⟨fun i => if i.1 = 0 then C₁ else C₂, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hij rfl).elim
  have hexCyc : ∀ Z : Finset V, Z.card ≤ 2 → ∃ C : DirCycle D, C.verts ⊆ Finset.univ \ Z := by
    intro Z hZ
    have hnotF : ¬ D.IsFVS Z := fun hF => by have := htau Z hF; omega
    exact exists_cycle_of_not_isAcyclicOn hnotF
  let cycOf : ∀ Z : Finset V, Z.card ≤ 2 → DirCycle D := fun Z hZ => Classical.choose (hexCyc Z hZ)
  have hcycOf : ∀ (Z : Finset V) (hZ : Z.card ≤ 2), (cycOf Z hZ).verts ⊆ Finset.univ \ Z :=
    fun Z hZ => Classical.choose_spec (hexCyc Z hZ)
  let cycSCC : ∀ Z : Finset V, Z.card ≤ 2 → Finset V := fun Z hZ =>
    let C := cycOf Z hZ
    D.sccOf (Finset.univ \ Z) (C.seq[0]'(by have := C.two_le_length; omega))
  have hcycSCC_isSCC : ∀ (Z : Finset V) (hZ : Z.card ≤ 2),
      D.IsSCC (Finset.univ \ Z) (cycSCC Z hZ) := by
    intro Z hZ
    let C := cycOf Z hZ
    have hlen := C.two_le_length
    have h0mem : C.seq[0]'(by omega) ∈ C.verts :=
      List.mem_toFinset.mpr (List.getElem_mem (show 0 < C.seq.length by omega))
    exact ⟨C.seq[0]'(by omega), hcycOf Z hZ h0mem, rfl⟩
  have hcyc_sub_cycSCC : ∀ (Z : Finset V) (hZ : Z.card ≤ 2) (C : DirCycle D),
      C.verts ⊆ Finset.univ \ Z → C.verts ⊆ cycSCC Z hZ := by
    intro Z hZ C hCsub
    let C₀ := cycOf Z hZ
    have hlen := C₀.two_le_length
    have hv0 : C₀.seq[0]'(by omega) ∈ C₀.verts :=
      List.mem_toFinset.mpr (List.getElem_mem (by omega))
    have hC₀sub : C₀.verts ⊆ cycSCC Z hZ :=
      scc_subset_of_stronglyConnectedOn (dirCycle_verts_stronglyConnectedOn C₀) (hcycOf Z hZ)
        (hcycSCC_isSCC Z hZ) ⟨_, Finset.mem_inter.mpr ⟨hv0, sccOf_self (hcycOf Z hZ hv0)⟩⟩
    obtain ⟨w, hw⟩ := hPairInter C C₀
    rw [Finset.mem_inter] at hw
    exact scc_subset_of_stronglyConnectedOn (dirCycle_verts_stronglyConnectedOn C) hCsub
      (hcycSCC_isSCC Z hZ) ⟨w, Finset.mem_inter.mpr ⟨hw.1, hC₀sub hw.2⟩⟩
  have hcycSCC_mono : ∀ (Z₁ Z₂ : Finset V) (h₁ : Z₁.card ≤ 2) (h₂ : Z₂.card ≤ 2),
      Z₁ ⊆ Z₂ → cycSCC Z₂ h₂ ⊆ cycSCC Z₁ h₁ := by
    intro Z₁ Z₂ h₁ h₂ hsub
    let C₂ := cycOf Z₂ h₂
    have hlen := C₂.two_le_length
    have hsubU : Finset.univ \ Z₂ ⊆ Finset.univ \ Z₁ :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
    have hC₂_in1 : C₂.verts ⊆ cycSCC Z₁ h₁ :=
      hcyc_sub_cycSCC Z₁ h₁ C₂ ((hcycOf Z₂ h₂).trans hsubU)
    have hv0 : C₂.seq[0]'(by omega) ∈ C₂.verts :=
      List.mem_toFinset.mpr (List.getElem_mem (by omega))
    have hSC2 : D.IsStronglyConnectedOn (cycSCC Z₂ h₂) :=
      sccOf_isStronglyConnectedOn (hcycOf Z₂ h₂ hv0)
    exact scc_subset_of_stronglyConnectedOn hSC2 (sccOf_subset.trans hsubU)
      (hcycSCC_isSCC Z₁ h₁)
      ⟨C₂.seq[0]'(by omega), Finset.mem_inter.mpr ⟨sccOf_self (hcycOf Z₂ h₂ hv0), hC₂_in1 hv0⟩⟩
  have hMidInSCC : ∀ {Z Z' : Finset V} (hsub : Z' ⊆ Z) (hZ' : Z'.card ≤ 2) (C : DirCycle D)
      (hC : C.verts ⊆ Finset.univ \ Z') {a b c : V},
      a ∈ C.verts → c ∈ C.verts →
      D.ReachesIn (Finset.univ \ Z) a b → D.ReachesIn (Finset.univ \ Z) b c →
      b ∈ cycSCC Z' hZ' := by
    intro Z Z' hsub hZ' C hC a b c ha hc hab hbc
    have hC_scc := hcyc_sub_cycSCC Z' hZ' C hC
    have hUsub : Finset.univ \ Z ⊆ Finset.univ \ Z' :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
    obtain ⟨u₀, _, heq⟩ := hcycSCC_isSCC Z' hZ'
    have ha_scc : a ∈ D.sccOf (Finset.univ \ Z') u₀ := heq ▸ hC_scc ha
    have heqa : cycSCC Z' hZ' = D.sccOf (Finset.univ \ Z') a := by
      rw [heq]; exact (sccOf_eq_of_mem ha_scc).symm
    rw [heqa]
    have hca : D.ReachesIn (Finset.univ \ Z') c a :=
      reachesIn_mono hC ((dirCycle_verts_stronglyConnectedOn C).2 c hc a ha)
    exact mem_sccOf.mpr ⟨hUsub hab.2.1, reachesIn_mono hUsub hab,
      reachesIn_trans (reachesIn_mono hUsub hbc) hca⟩
  have hMid3 : ∀ (Z : Finset V), Z.card = 3 →
      ∃ z₀ ∈ Finset.univ \ Z, ∀ (Z' : Finset V) (hZ' : Z'.card ≤ 2),
        Z' ⊆ Z → z₀ ∈ cycSCC Z' hZ' := by
    intro Z hZ3
    obtain ⟨u, v, w, huv, huw, hvw, hZeq⟩ := Finset.card_eq_three.mp hZ3
    obtain ⟨Cu, hCu⟩ := hexCyc {v, w} (by rw [Finset.card_pair hvw])
    obtain ⟨Cv, hCv⟩ := hexCyc {u, w} (by rw [Finset.card_pair huw])
    obtain ⟨Cw, hCw⟩ := hexCyc {u, v} (by rw [Finset.card_pair huv])
    obtain ⟨zw, hzw⟩ := hPairInter Cu Cv
    obtain ⟨zu, hzu⟩ := hPairInter Cv Cw
    obtain ⟨zv, hzv⟩ := hPairInter Cw Cu
    rw [Finset.mem_inter] at hzw hzu hzv
    have hnotZ : ∀ {x : V}, x ∉ ({u, v, w} : Finset V) → x ∈ Finset.univ \ Z := fun h =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by rwa [hZeq]⟩
    have hzw_out : zw ∉ ({u, v, w} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact (Finset.mem_sdiff.mp (hCv hzw.2)).2 (Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp (hCu hzw.1)).2 (Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp (hCu hzw.1)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hzu_out : zu ∉ ({u, v, w} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact (Finset.mem_sdiff.mp (hCv hzu.1)).2 (Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp (hCw hzu.2)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact (Finset.mem_sdiff.mp (hCv hzu.1)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hzv_out : zv ∉ ({u, v, w} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact (Finset.mem_sdiff.mp (hCw hzv.1)).2 (Finset.mem_insert_self _ _)
      · exact (Finset.mem_sdiff.mp (hCw hzv.1)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact (Finset.mem_sdiff.mp (hCu hzv.2)).2
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hCu_er : Cu.verts.erase u ⊆ Finset.univ \ Z := fun x hx => by
      have ⟨hxu, hxC⟩ := Finset.mem_erase.mp hx
      have hxvw := (Finset.mem_sdiff.mp (hCu hxC)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
        rw [hZeq]; intro hxZ
        rcases Finset.mem_insert.mp hxZ with rfl | hx'
        · exact hxu rfl
        · exact hxvw hx'⟩
    have hCv_er : Cv.verts.erase v ⊆ Finset.univ \ Z := fun x hx => by
      have ⟨hxv, hxC⟩ := Finset.mem_erase.mp hx
      have hxuw := (Finset.mem_sdiff.mp (hCv hxC)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
        rw [hZeq]; intro hxZ
        rcases Finset.mem_insert.mp hxZ with rfl | hx'
        · exact hxuw (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hxv rfl
          · exact hxuw (Finset.mem_insert_of_mem hx'')⟩
    have hCw_er : Cw.verts.erase w ⊆ Finset.univ \ Z := fun x hx => by
      have ⟨hxw, hxC⟩ := Finset.mem_erase.mp hx
      have hxuv := (Finset.mem_sdiff.mp (hCw hxC)).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by
        rw [hZeq]; intro hxZ
        rcases Finset.mem_insert.mp hxZ with rfl | hx'
        · exact hxuv (Finset.mem_insert_self _ _)
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact hxuv (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact hxw (Finset.mem_singleton.mp hx'')⟩
    have hR1 : D.ReachesIn (Finset.univ \ Z) zw zv ∨ D.ReachesIn (Finset.univ \ Z) zv zw := by
      rcases dirCycle_reach_avoiding_one Cu u hzw.1 hzv.2
          (fun h => hzw_out (h ▸ Finset.mem_insert_self _ _))
          (fun h => hzv_out (h ▸ Finset.mem_insert_self _ _)) with h | h
      · exact Or.inl (reachesIn_mono hCu_er h)
      · exact Or.inr (reachesIn_mono hCu_er h)
    have hR2 : D.ReachesIn (Finset.univ \ Z) zu zw ∨ D.ReachesIn (Finset.univ \ Z) zw zu := by
      rcases dirCycle_reach_avoiding_one Cv v hzu.1 hzw.2
          (fun h => hzu_out (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          (fun h => hzw_out (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) with h | h
      · exact Or.inl (reachesIn_mono hCv_er h)
      · exact Or.inr (reachesIn_mono hCv_er h)
    have hR3 : D.ReachesIn (Finset.univ \ Z) zv zu ∨ D.ReachesIn (Finset.univ \ Z) zu zv := by
      rcases dirCycle_reach_avoiding_one Cw w hzv.1 hzu.2
          (fun h => hzv_out (h ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
          (fun h => hzu_out (h ▸ Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) with h | h
      · exact Or.inl (reachesIn_mono hCw_er h)
      · exact Or.inr (reachesIn_mono hCw_er h)
    have hSubCase : ∀ (Z' : Finset V), Z'.card ≤ 2 → Z' ⊆ Z →
        Z' ⊆ {v, w} ∨ Z' ⊆ {u, w} ∨ Z' ⊆ {u, v} := by
      intro Z' hZ'c hZ'sub
      by_cases hu' : u ∈ Z'
      · by_cases hv' : v ∈ Z'
        · right; right
          have hw' : w ∉ Z' := by
            intro hwm
            have h3 : Z ⊆ Z' := by
              rw [hZeq]
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have := Finset.card_le_card h3; omega
          intro x hx
          have hxZ := hZ'sub hx
          rw [hZeq] at hxZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ ⊢
          rcases hxZ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact (hw' hx).elim
        · right; left
          intro x hx
          have hxZ := hZ'sub hx
          rw [hZeq] at hxZ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ ⊢
          rcases hxZ with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hv' hx).elim
          · exact Or.inr rfl
      · left
        intro x hx
        have hxZ := hZ'sub hx
        rw [hZeq] at hxZ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxZ ⊢
        rcases hxZ with rfl | rfl | rfl
        · exact (hu' hx).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
    have hPick_zw : (D.ReachesIn (Finset.univ \ Z) zu zw ∧ D.ReachesIn (Finset.univ \ Z) zw zv) ∨
        (D.ReachesIn (Finset.univ \ Z) zv zw ∧ D.ReachesIn (Finset.univ \ Z) zw zu) →
        ∃ z₀ ∈ Finset.univ \ Z, ∀ (Z' : Finset V) (hZ' : Z'.card ≤ 2),
          Z' ⊆ Z → z₀ ∈ cycSCC Z' hZ' := by
      intro hpath
      refine ⟨zw, hnotZ hzw_out, fun Z' hZ' hZ'sub => ?_⟩
      rcases hSubCase Z' hZ' hZ'sub with h1 | h2 | h3
      · exact hcyc_sub_cycSCC Z' hZ' Cu
          (hCu.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h1)) hzw.1
      · exact hcyc_sub_cycSCC Z' hZ' Cv
          (hCv.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h2)) hzw.2
      · have hCw' : Cw.verts ⊆ Finset.univ \ Z' :=
          hCw.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h3)
        rcases hpath with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hMidInSCC hZ'sub hZ' Cw hCw' hzu.2 hzv.1 h1 h2
        · exact hMidInSCC hZ'sub hZ' Cw hCw' hzv.1 hzu.2 h1 h2
    have hPick_zv : (D.ReachesIn (Finset.univ \ Z) zw zv ∧ D.ReachesIn (Finset.univ \ Z) zv zu) ∨
        (D.ReachesIn (Finset.univ \ Z) zu zv ∧ D.ReachesIn (Finset.univ \ Z) zv zw) →
        ∃ z₀ ∈ Finset.univ \ Z, ∀ (Z' : Finset V) (hZ' : Z'.card ≤ 2),
          Z' ⊆ Z → z₀ ∈ cycSCC Z' hZ' := by
      intro hpath
      refine ⟨zv, hnotZ hzv_out, fun Z' hZ' hZ'sub => ?_⟩
      rcases hSubCase Z' hZ' hZ'sub with h1 | h2 | h3
      · exact hcyc_sub_cycSCC Z' hZ' Cu
          (hCu.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h1)) hzv.2
      · have hCv' : Cv.verts ⊆ Finset.univ \ Z' :=
          hCv.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h2)
        rcases hpath with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hMidInSCC hZ'sub hZ' Cv hCv' hzw.2 hzu.1 h1 h2
        · exact hMidInSCC hZ'sub hZ' Cv hCv' hzu.1 hzw.2 h1 h2
      · exact hcyc_sub_cycSCC Z' hZ' Cw
          (hCw.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h3)) hzv.1
    have hPick_zu : (D.ReachesIn (Finset.univ \ Z) zw zu ∧ D.ReachesIn (Finset.univ \ Z) zu zv) ∨
        (D.ReachesIn (Finset.univ \ Z) zv zu ∧ D.ReachesIn (Finset.univ \ Z) zu zw) →
        ∃ z₀ ∈ Finset.univ \ Z, ∀ (Z' : Finset V) (hZ' : Z'.card ≤ 2),
          Z' ⊆ Z → z₀ ∈ cycSCC Z' hZ' := by
      intro hpath
      refine ⟨zu, hnotZ hzu_out, fun Z' hZ' hZ'sub => ?_⟩
      rcases hSubCase Z' hZ' hZ'sub with h1 | h2 | h3
      · have hCu' : Cu.verts ⊆ Finset.univ \ Z' :=
          hCu.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h1)
        rcases hpath with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hMidInSCC hZ'sub hZ' Cu hCu' hzw.1 hzv.2 h1 h2
        · exact hMidInSCC hZ'sub hZ' Cu hCu' hzv.2 hzw.1 h1 h2
      · exact hcyc_sub_cycSCC Z' hZ' Cv
          (hCv.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h2)) hzu.1
      · exact hcyc_sub_cycSCC Z' hZ' Cw
          (hCw.trans (Finset.sdiff_subset_sdiff Finset.Subset.rfl h3)) hzu.2
    rcases hR1 with h1 | h1 <;> rcases hR2 with h2 | h2 <;> rcases hR3 with h3 | h3
    · exact hPick_zw (Or.inl ⟨h2, h1⟩)
    · exact hPick_zw (Or.inl ⟨h2, h1⟩)
    · exact hPick_zv (Or.inl ⟨h1, h3⟩)
    · exact hPick_zu (Or.inl ⟨h2, h3⟩)
    · exact hPick_zu (Or.inr ⟨h3, h2⟩)
    · exact hPick_zv (Or.inr ⟨h3, h1⟩)
    · exact hPick_zw (Or.inr ⟨h1, h2⟩)
    · exact hPick_zw (Or.inr ⟨h1, h2⟩)
  let h : ∀ Z : Finset V, Z.card < 4 → Finset V := fun Z hZ =>
    if hle : Z.card ≤ 2 then cycSCC Z hle
    else D.sccOf (Finset.univ \ Z) (Classical.choose (hMid3 Z (by omega)))
  have hHaven : D.HasDirectedHaven 4 := by
    refine ⟨h, ?_, ?_⟩
    · intro Z hZ
      dsimp only [h]
      split_ifs with hle
      · exact hcycSCC_isSCC Z hle
      · exact ⟨Classical.choose (hMid3 Z (by omega)),
          (Classical.choose_spec (hMid3 Z (by omega))).1, rfl⟩
    · intro Z₁ Z₂ h₁ h₂ hsub
      dsimp only [h]
      split_ifs with hle2 hle1 hle1
      · exact hcycSCC_mono Z₁ Z₂ hle1 hle2 hsub
      · have := Finset.card_le_card hsub; omega
      · have hspec := Classical.choose_spec (hMid3 Z₂ (by omega))
        have hSC : D.IsStronglyConnectedOn
            (D.sccOf (Finset.univ \ Z₂) (Classical.choose (hMid3 Z₂ (by omega)))) :=
          sccOf_isStronglyConnectedOn hspec.1
        have hUsub : Finset.univ \ Z₂ ⊆ Finset.univ \ Z₁ :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
        exact scc_subset_of_stronglyConnectedOn hSC (sccOf_subset.trans hUsub)
          (hcycSCC_isSCC Z₁ hle1)
          ⟨Classical.choose (hMid3 Z₂ (by omega)),
            Finset.mem_inter.mpr ⟨sccOf_self hspec.1, hspec.2 Z₁ hle1 hsub⟩⟩
      · have hEq : Z₁ = Z₂ := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst hEq
        exact Finset.Subset.rfl
  exact ⟨hHaven, fun hdtw2 => haven_le_dtw_add_one hdtw2 hHaven⟩

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.intercyclic_fvs_ge_three_implies_haven_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intercyclic_fvs_ge_three_implies_haven_four

/-- **Theorem 4B.2(4) (`haven_le_three_bt_k2`):** `k = 2` Bermond–Thomassen for ALL digraphs
with `havenOrder(D) ≤ 3` (covering every `dtw(D) ≤ 2` digraph unconditionally, digons allowed). -/
theorem haven_le_three_bt_k2
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V)
    (hh : ¬ D.HasDirectedHaven 4) (hdeg : ∀ v : V, 3 ≤ (D.outNeighbors v).card) :
    D.HasDisjointCycles 2 := by
  by_contra hnu
  have htau : ∀ F : Finset V, D.IsFVS F → 3 ≤ F.card := fun _ hF => minOutDeg_le_fvs hdeg hF
  exact hh (intercyclic_fvs_ge_three_implies_haven_four D hnu htau).1

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.haven_le_three_bt_k2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms haven_le_three_bt_k2

/-! ### Strike 4B.3 — `dtw ≤ 2` Triple-Cycle Normality & Case III Disjoint-Pair Extraction -/

private lemma pair_guard_eq_of_dtw2 {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {T : ArbTree V} {gIn : Finset V} (hDeep : IsDeepestCyclic D T gIn)
    (hW : T.maxGamma gIn ≤ 3) (hN : T.IsNormal D) (hP : T.IsPartition)
    {x y w : V} (hxy : x ≠ y) (hΓ : T.gamma gIn = {x, y, w})
    {Cx Cy : DirCycle D} (hCx : y ∉ Cx.verts ∧ w ∉ Cx.verts)
    (hCy : x ∉ Cy.verts ∧ w ∉ Cy.verts)
    {z : V} (hzT : z ∈ T.verts) (hzx : z ∈ Cx.verts) (hzy : z ∈ Cy.verts) :
    ∃ d : ArbTree V, d.verts ⊆ T.verts ∧ z ∈ d.verts ∧ z ∉ ({x, y} : Finset V) ∧
      D.IsZNormal d.verts {x, y} ∧ D.IsAcyclicOn (d.verts \ {x, y}) := by
  have hzG : z ∉ T.gamma gIn := by
    rw [hΓ]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hCy.1 hzy
    · exact hCx.1 hzx
    · exact hCx.2 hzx
  obtain ⟨d, gd, hdSub, hzd, hzdg, hgdSub, hgd2, hdZN, hdAcyc⟩ :=
    path_descent_guard_forcing D 2 T gIn hDeep hW hN hP hzT hzG
  rw [hΓ] at hgdSub
  have hx_mem : x ∈ gd := by
    by_contra hxgd
    have hdisj : Disjoint Cx.verts gd := Finset.disjoint_left.mpr fun v hv hvgd => by
      have hvm := hgdSub hvgd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with rfl | rfl | rfl
      · exact hxgd hvgd
      · exact hCx.1 hv
      · exact hCx.2 hv
    exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzx hdisj
  have hy_mem : y ∈ gd := by
    by_contra hygd
    have hdisj : Disjoint Cy.verts gd := Finset.disjoint_left.mpr fun v hv hvgd => by
      have hvm := hgdSub hvgd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with rfl | rfl | rfl
      · exact hCy.1 hv
      · exact hygd hvgd
      · exact hCy.2 hv
    exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzy hdisj
  have hxySub : ({x, y} : Finset V) ⊆ gd := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hx_mem
    · exact Finset.mem_singleton.mp hv' ▸ hy_mem
  have hgdEq : gd = {x, y} :=
    (Finset.eq_of_subset_of_card_le hxySub (by rw [Finset.card_pair hxy]; omega)).symm
  subst hgdEq
  exact ⟨d, hdSub, hzd, hzdg, hdZN, hdAcyc⟩

private lemma no_third_cycle_through_of_pair {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {T : ArbTree V} {gIn : Finset V} (hDeep : IsDeepestCyclic D T gIn)
    (hW : T.maxGamma gIn ≤ 3) (hN : T.IsNormal D) (hP : T.IsPartition)
    {x y w : V} (hxy : x ≠ y) (hΓ : T.gamma gIn = {x, y, w})
    {Cx Cy Cw : DirCycle D} (hCx : y ∉ Cx.verts ∧ w ∉ Cx.verts)
    (hCy : x ∉ Cy.verts ∧ w ∉ Cy.verts) (hCw : x ∉ Cw.verts ∧ y ∉ Cw.verts)
    {z : V} (hzT : z ∈ T.verts) (hzx : z ∈ Cx.verts) (hzy : z ∈ Cy.verts) (hzw : z ∈ Cw.verts) :
    False := by
  obtain ⟨d, _, hzd, _, hdZN, hdAcyc⟩ :=
    pair_guard_eq_of_dtw2 hDeep hW hN hP hxy hΓ hCx hCy hzT hzx hzy
  have hdisj : Disjoint Cw.verts {x, y} := Finset.disjoint_left.mpr fun v hv hvm => by
    rcases Finset.mem_insert.mp hvm with rfl | hv'
    · exact hCw.1 hv
    · exact hCw.2 (Finset.mem_singleton.mp hv' ▸ hv)
  exact no_cycle_through_in_descendant hzd hdZN hdAcyc hzw hdisj

/-- **Theorem 4B.3(1) (`dtw_le_two_no_triple_intersecting_cycles_in_subtree`):**
Symmetric Triple-Cycle Normality Lemma at `dtw ≤ 2`: around a deepest cyclic subtree `(T, gIn)`
with `Γ = {a, b, c}`, there do not exist three cycles `Ca ⊆ D \ {b, c}`, `Cb ⊆ D \ {a, c}`,
`Cc ⊆ D \ {a, b}` that pairwise intersect inside `T.verts`. -/
theorem dtw_le_two_no_triple_intersecting_cycles_in_subtree
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (T : ArbTree V) (gIn : Finset V) (hDeep : IsDeepestCyclic D T gIn)
    (hW : T.maxGamma gIn ≤ 3) (hN : T.IsNormal D) (hP : T.IsPartition)
    {a b c : V} (hΓ : T.gamma gIn = {a, b, c})
    (Ca Cb Cc : DirCycle D)
    (hCa : b ∉ Ca.verts ∧ c ∉ Ca.verts)
    (hCb : a ∉ Cb.verts ∧ c ∉ Cb.verts)
    (hCc : a ∉ Cc.verts ∧ b ∉ Cc.verts) :
    ¬ (∃ z₁ ∈ T.verts, z₁ ∈ Ca.verts ∧ z₁ ∈ Cb.verts ∧
       ∃ z₂ ∈ T.verts, z₂ ∈ Cb.verts ∧ z₂ ∈ Cc.verts ∧
       ∃ z₃ ∈ T.verts, z₃ ∈ Cc.verts ∧ z₃ ∈ Ca.verts) := by
  rintro ⟨z₁, hz₁T, hz₁a, hz₁b, z₂, hz₂T, hz₂b, hz₂c, z₃, hz₃T, hz₃c, hz₃a⟩
  have hAvoidHit : ∀ {C : DirCycle D} {z : V}, z ∈ T.verts → z ∈ C.verts →
      a ∉ C.verts → b ∉ C.verts → c ∉ C.verts → False := by
    intro C z hzT hzC haC hbC hcC
    obtain ⟨u, hu⟩ := cycle_hits_gamma_of_mem_verts hDeep hW hN hP hzT hzC
    rw [Finset.mem_inter, hΓ] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu.2 with rfl | rfl | rfl
    · exact haC hu.1
    · exact hbC hu.1
    · exact hcC hu.1
  have hab : a ≠ b := fun h => hAvoidHit hz₁T hz₁a (h ▸ hCa.1) hCa.1 hCa.2
  have hac : a ≠ c := fun h => hAvoidHit hz₁T hz₁a (h ▸ hCa.2) hCa.1 hCa.2
  have hbc : b ≠ c := fun h => hAvoidHit hz₂T hz₂b hCb.1 (h ▸ hCb.2) hCb.2
  have hΓ_bca : T.gamma gIn = {b, c, a} := by
    rw [hΓ]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hΓ_cab : T.gamma gIn = {c, a, b} := by
    rw [hΓ]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h12 : z₁ ≠ z₂ := fun h =>
    no_third_cycle_through_of_pair hDeep hW hN hP hab hΓ hCa hCb hCc hz₁T hz₁a hz₁b (h ▸ hz₂c)
  have h23 : z₂ ≠ z₃ := fun h =>
    no_third_cycle_through_of_pair hDeep hW hN hP hbc hΓ_bca ⟨hCb.2, hCb.1⟩ ⟨hCc.2, hCc.1⟩
      ⟨hCa.1, hCa.2⟩ hz₂T hz₂b hz₂c (h ▸ hz₃a)
  have h31 : z₃ ≠ z₁ := fun h =>
    no_third_cycle_through_of_pair hDeep hW hN hP hab hΓ hCa hCb hCc hz₁T hz₁a hz₁b (h ▸ hz₃c)
  let S : Finset V := Finset.univ \ {a, b, c}
  have hCa_er : Ca.verts.erase a ⊆ S := fun x hx => by
    have ⟨hxa, hxC⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hxa rfl
    · exact hCa.1 hxC
    · exact hCa.2 hxC
  have hCb_er : Cb.verts.erase b ⊆ S := fun x hx => by
    have ⟨hxb, hxC⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hCb.1 hxC
    · exact hxb rfl
    · exact hCb.2 hxC
  have hCc_er : Cc.verts.erase c ⊆ S := fun x hx => by
    have ⟨hxc, hxC⟩ := Finset.mem_erase.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact hCc.1 hxC
    · exact hCc.2 hxC
    · exact hxc rfl
  have hR1 : D.ReachesIn S z₁ z₃ ∨ D.ReachesIn S z₃ z₁ := by
    rcases dirCycle_reach_avoiding_one Ca a hz₁a hz₃a
        (fun h => hCb.1 (h ▸ hz₁b)) (fun h => hCc.1 (h ▸ hz₃c)) with h | h
    · exact Or.inl (reachesIn_mono hCa_er h)
    · exact Or.inr (reachesIn_mono hCa_er h)
  have hR2 : D.ReachesIn S z₂ z₁ ∨ D.ReachesIn S z₁ z₂ := by
    rcases dirCycle_reach_avoiding_one Cb b hz₂b hz₁b
        (fun h => hCc.2 (h ▸ hz₂c)) (fun h => hCa.1 (h ▸ hz₁a)) with h | h
    · exact Or.inl (reachesIn_mono hCb_er h)
    · exact Or.inr (reachesIn_mono hCb_er h)
  have hR3 : D.ReachesIn S z₃ z₂ ∨ D.ReachesIn S z₂ z₃ := by
    rcases dirCycle_reach_avoiding_one Cc c hz₃c hz₂c
        (fun h => hCa.2 (h ▸ hz₃a)) (fun h => hCb.2 (h ▸ hz₂b)) with h | h
    · exact Or.inl (reachesIn_mono hCc_er h)
    · exact Or.inr (reachesIn_mono hCc_er h)
  have h3cyc : D.PosReachesIn S z₁ z₁ → False := by
    intro hpos
    obtain ⟨C₀, hz₁0, hC₀sub⟩ := exists_simpleCycle_through_of_posReachesIn hpos
    exact hAvoidHit hz₁T hz₁0
      (fun h => (Finset.mem_sdiff.mp (hC₀sub h)).2 (Finset.mem_insert_self _ _))
      (fun h => (Finset.mem_sdiff.mp (hC₀sub h)).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (fun h => (Finset.mem_sdiff.mp (hC₀sub h)).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hMid : ∀ {x y w : V}, x ≠ y → T.gamma gIn = {x, y, w} →
      ∀ {Cx Cy Cw : DirCycle D},
      (y ∉ Cx.verts ∧ w ∉ Cx.verts) → (x ∉ Cy.verts ∧ w ∉ Cy.verts) →
      (x ∉ Cw.verts ∧ y ∉ Cw.verts) →
      ∀ {z p q : V}, z ∈ T.verts → z ∈ Cx.verts → z ∈ Cy.verts →
      p ∈ Cw.verts → q ∈ Cw.verts → p ≠ z →
      D.ReachesIn S p z → D.ReachesIn S z q → False := by
    intro x y w hxy hΓ' Cx Cy Cw hCx hCy hCw z p q hzT hzx hzy hp hq hpz hpzR hzqR
    have hxy_sub : ({x, y} : Finset V) ⊆ {a, b, c} := by
      have h1 : ({x, y} : Finset V) ⊆ {x, y, w} := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mp hv' ▸ Finset.mem_insert_self _ _)
      rwa [← hΓ', hΓ] at h1
    have hSsub : S ⊆ Finset.univ \ {x, y} := Finset.sdiff_subset_sdiff Finset.Subset.rfl hxy_sub
    have hCwSub : Cw.verts ⊆ Finset.univ \ {x, y} := fun v hv =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvm => by
        rcases Finset.mem_insert.mp hvm with rfl | hv'
        · exact hCw.1 hv
        · exact hCw.2 (Finset.mem_singleton.mp hv' ▸ hv)⟩
    have hzq' : D.ReachesIn (Finset.univ \ {x, y}) z q := reachesIn_mono hSsub hzqR
    have hqp' : D.ReachesIn (Finset.univ \ {x, y}) q p :=
      reachesIn_mono hCwSub ((dirCycle_verts_stronglyConnectedOn Cw).2 q hq p hp)
    have hpz' : D.PosReachesIn (Finset.univ \ {x, y}) p z :=
      posReachesIn_of_reachesIn_ne (reachesIn_mono hSsub hpzR) hpz
    have hloop : D.PosReachesIn (Finset.univ \ {x, y}) z z :=
      reachesIn_trans_posReachesIn (reachesIn_trans hzq' hqp') hpz'
    obtain ⟨C', hzC', hC'sub⟩ := exists_simpleCycle_through_of_posReachesIn hloop
    have hC'av : x ∉ C'.verts ∧ y ∉ C'.verts :=
      ⟨fun h => (Finset.mem_sdiff.mp (hC'sub h)).2 (Finset.mem_insert_self _ _),
       fun h => (Finset.mem_sdiff.mp (hC'sub h)).2
         (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    exact no_third_cycle_through_of_pair hDeep hW hN hP hxy hΓ' hCx hCy hC'av hzT hzx hzy hzC'
  rcases hR1 with h1 | h1 <;> rcases hR2 with h2 | h2 <;> rcases hR3 with h3 | h3
  · exact h3cyc (posReachesIn_trans_reachesIn
      (posReachesIn_of_reachesIn_ne h1 h31.symm) (reachesIn_trans h3 h2))
  · exact hMid hab hΓ hCa hCb hCc hz₁T hz₁a hz₁b hz₂c hz₃c h12.symm h2 h1
  · exact hMid hac.symm hΓ_cab ⟨hCc.1, hCc.2⟩ ⟨hCa.2, hCa.1⟩ ⟨hCb.2, hCb.1⟩
      hz₃T hz₃c hz₃a hz₁b hz₂b h31.symm h1 h3
  · exact hMid hbc hΓ_bca ⟨hCb.2, hCb.1⟩ ⟨hCc.2, hCc.1⟩ ⟨hCa.1, hCa.2⟩
      hz₂T hz₂b hz₂c hz₁a hz₃a h12 h2 h3
  · exact hMid hbc hΓ_bca ⟨hCb.2, hCb.1⟩ ⟨hCc.2, hCc.1⟩ ⟨hCa.1, hCa.2⟩
      hz₂T hz₂b hz₂c hz₃a hz₁a h23.symm h3 h2
  · exact hMid hac.symm hΓ_cab ⟨hCc.1, hCc.2⟩ ⟨hCa.2, hCa.1⟩ ⟨hCb.2, hCb.1⟩
      hz₃T hz₃c hz₃a hz₂b hz₁b h23 h3 h1
  · exact hMid hab hΓ hCa hCb hCc hz₁T hz₁a hz₁b hz₃c hz₂c h31 h1 h2
  · exact h3cyc (posReachesIn_trans_reachesIn
      (posReachesIn_of_reachesIn_ne h2 h12) (reachesIn_trans h3 h1))

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.dtw_le_two_no_triple_intersecting_cycles_in_subtree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw_le_two_no_triple_intersecting_cycles_in_subtree

/-- **Theorem 4B.3(3) (`dtw_le_two_case3_disjoint_pair_extraction`):**
Case III Disjoint-Pair Extraction at `dtw ≤ 2` (`gIn = {a, b}`, `Γ* = {a, b, c}`):
either every cycle of `D \ {a, c}` avoids `Cstar`, or every cycle of `D \ {b, c}` avoids `Cstar`,
or there exist strictly vertex-disjoint cycles `C₁ ⊆ D \ {a, c}` and `C₂ ⊆ D \ {b, c}` each
intersecting `Cstar`. -/
theorem dtw_le_two_case3_disjoint_pair_extraction
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (T : ArbTree V) {a b c : V} (hDeep : IsDeepestCyclic D T {a, b})
    (hW : T.maxGamma {a, b} ≤ 3) (hN : T.IsNormal D) (hP : T.IsPartition)
    (hNormT : D.IsZNormal T.verts {a, b}) (hΓ : T.gamma {a, b} = {a, b, c})
    (Cstar : DirCycle D) (hCstar : Cstar.verts ⊆ T.verts \ {a, b}) :
    (∀ C : DirCycle D, a ∉ C.verts → c ∉ C.verts → Disjoint C.verts Cstar.verts) ∨
    (∀ C : DirCycle D, b ∉ C.verts → c ∉ C.verts → Disjoint C.verts Cstar.verts) ∨
    (∃ C₁ C₂ : DirCycle D,
      a ∉ C₁.verts ∧ c ∉ C₁.verts ∧ b ∉ C₂.verts ∧ c ∉ C₂.verts ∧
      ¬ Disjoint C₁.verts Cstar.verts ∧ ¬ Disjoint C₂.verts Cstar.verts ∧
      Disjoint C₁.verts C₂.verts) := by
  by_cases h1 : ∀ C : DirCycle D, a ∉ C.verts → c ∉ C.verts → Disjoint C.verts Cstar.verts
  · exact Or.inl h1
  · by_cases h2 : ∀ C : DirCycle D, b ∉ C.verts → c ∉ C.verts → Disjoint C.verts Cstar.verts
    · exact Or.inr (Or.inl h2)
    · right; right
      push Not at h1 h2
      obtain ⟨C₁, haC1, hcC1, hC1hit⟩ := h1
      obtain ⟨C₂, hbC2, hcC2, hC2hit⟩ := h2
      refine ⟨C₁, C₂, haC1, hcC1, hbC2, hcC2, hC1hit, hC2hit, ?_⟩
      obtain ⟨z₁, hz₁⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hC1hit
      obtain ⟨z₂, hz₂⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hC2hit
      rw [Finset.mem_inter] at hz₁ hz₂
      have hz₁T : z₁ ∈ T.verts := (Finset.mem_sdiff.mp (hCstar hz₁.2)).1
      have hz₂T : z₂ ∈ T.verts := (Finset.mem_sdiff.mp (hCstar hz₂.2)).1
      have hCstar_av : a ∉ Cstar.verts ∧ b ∉ Cstar.verts :=
        ⟨fun h => (Finset.mem_sdiff.mp (hCstar h)).2 (Finset.mem_insert_self _ _),
         fun h => (Finset.mem_sdiff.mp (hCstar h)).2
           (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
      refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
      by_cases hzT : z ∈ T.verts
      · exact dtw_le_two_no_triple_intersecting_cycles_in_subtree D T {a, b} hDeep hW hN hP hΓ
          C₂ C₁ Cstar ⟨hbC2, hcC2⟩ ⟨haC1, hcC1⟩ hCstar_av
          ⟨z, hzT, hz2, hz1, z₁, hz₁T, hz₁.1, hz₁.2, z₂, hz₂T, hz₂.2, hz₂.1⟩
      · have hAvoidHit : ∀ {C : DirCycle D} {v : V}, v ∈ T.verts → v ∈ C.verts →
            a ∉ C.verts → b ∉ C.verts → c ∉ C.verts → False := by
          intro C v hvT hvC haC hbC hcC
          obtain ⟨u, hu⟩ := cycle_hits_gamma_of_mem_verts hDeep hW hN hP hvT hvC
          rw [Finset.mem_inter, hΓ] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu.2 with rfl | rfl | rfl
          · exact haC hu.1
          · exact hbC hu.1
          · exact hcC hu.1
        have hab : a ≠ b := fun h => hAvoidHit hz₁T hz₁.1 haC1 (h ▸ haC1) hcC1
        have hac : a ≠ c := fun h => hAvoidHit hz₁T hz₁.2 hCstar_av.1 hCstar_av.2 (h ▸ hCstar_av.1)
        have hbc : b ≠ c := fun h => hAvoidHit hz₁T hz₁.2 hCstar_av.1 hCstar_av.2 (h ▸ hCstar_av.2)
        have hΓ_bca : T.gamma {a, b} = {b, c, a} := by
          rw [hΓ]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        have hΓ_acb : T.gamma {a, b} = {a, c, b} := by
          rw [hΓ]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        obtain ⟨d₁, hd1Sub, hz1d1, _, hd1ZN, _⟩ :=
          pair_guard_eq_of_dtw2 hDeep hW hN hP hbc hΓ_bca ⟨hcC1, haC1⟩
            ⟨hCstar_av.2, hCstar_av.1⟩ hz₁T hz₁.1 hz₁.2
        obtain ⟨d₂, hd2Sub, hz2d2, _, hd2ZN, _⟩ :=
          pair_guard_eq_of_dtw2 hDeep hW hN hP hac hΓ_acb ⟨hcC2, hbC2⟩
            hCstar_av hz₂T hz₂.1 hz₂.2
        let S : Finset V := Finset.univ \ {a, b, c}
        have hC1_er : C₁.verts.erase b ⊆ S := fun x hx => by
          have ⟨hxb, hxC⟩ := Finset.mem_erase.mp hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact haC1 hxC
          · exact hxb rfl
          · exact hcC1 hxC
        have hC2_er : C₂.verts.erase a ⊆ S := fun x hx => by
          have ⟨hxa, hxC⟩ := Finset.mem_erase.mp hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hxa rfl
          · exact hbC2 hxC
          · exact hcC2 hxC
        have hCs_er : Cstar.verts.erase c ⊆ S := fun x hx => by
          have ⟨hxc, hxC⟩ := Finset.mem_erase.mp hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl | rfl)
          · exact hCstar_av.1 hxC
          · exact hCstar_av.2 hxC
          · exact hxc rfl
        have hR1 : D.ReachesIn S z₁ z ∨ D.ReachesIn S z z₁ := by
          rcases dirCycle_reach_avoiding_one C₁ b hz₁.1 hz1
              (fun h => hCstar_av.2 (h ▸ hz₁.2)) (fun h => hbC2 (h ▸ hz2)) with h | h
          · exact Or.inl (reachesIn_mono hC1_er h)
          · exact Or.inr (reachesIn_mono hC1_er h)
        have hR2 : D.ReachesIn S z₂ z ∨ D.ReachesIn S z z₂ := by
          rcases dirCycle_reach_avoiding_one C₂ a hz₂.1 hz2
              (fun h => hCstar_av.1 (h ▸ hz₂.2)) (fun h => haC1 (h ▸ hz1)) with h | h
          · exact Or.inl (reachesIn_mono hC2_er h)
          · exact Or.inr (reachesIn_mono hC2_er h)
        have hRs : D.ReachesIn S z₁ z₂ ∨ D.ReachesIn S z₂ z₁ := by
          rcases dirCycle_reach_avoiding_one Cstar c hz₁.2 hz₂.2
              (fun h => hcC1 (h ▸ hz₁.1)) (fun h => hcC2 (h ▸ hz₂.1)) with h | h
          · exact Or.inl (reachesIn_mono hCs_er h)
          · exact Or.inr (reachesIn_mono hCs_er h)
        have hS_ab : S ⊆ Finset.univ \ {a, b} :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_singleton.mp hx' ▸ Finset.mem_insert_self _ _))
        have hS_ac : S ⊆ Finset.univ \ {a, c} :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'))
        have hS_bc : S ⊆ Finset.univ \ {b, c} :=
          Finset.sdiff_subset_sdiff Finset.Subset.rfl (fun x hx => Finset.mem_insert_of_mem hx)
        have hC1_ac : C₁.verts ⊆ Finset.univ \ {a, c} := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxm => by
            rcases Finset.mem_insert.mp hxm with rfl | hx'
            · exact haC1 hx
            · exact hcC1 (Finset.mem_singleton.mp hx' ▸ hx)⟩
        have hC2_bc : C₂.verts ⊆ Finset.univ \ {b, c} := fun x hx =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxm => by
            rcases Finset.mem_insert.mp hxm with rfl | hx'
            · exact hbC2 hx
            · exact hcC2 (Finset.mem_singleton.mp hx' ▸ hx)⟩
        have hz_not_ab : z ∉ ({a, b} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact haC1 hz1
          · exact hbC2 hz2
        have hz_not_ac : z ∉ ({a, c} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact haC1 hz1
          · exact hcC1 hz1
        have hz_not_bc : z ∉ ({b, c} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hbC2 hz2
          · exact hcC1 hz1
        have hz1_d1 : z₁ ∈ d₁.verts \ {b, c} := Finset.mem_sdiff.mpr ⟨hz1d1, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hCstar_av.2 hz₁.2
          · exact hcC1 hz₁.1⟩
        have hz2_d2 : z₂ ∈ d₂.verts \ {a, c} := Finset.mem_sdiff.mpr ⟨hz2d2, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hCstar_av.1 hz₂.2
          · exact hcC2 hz₂.1⟩
        have hz_out_T : z ∈ (Finset.univ \ {a, b}) \ T.verts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_ab⟩, hzT⟩
        have hz_out_d1 : z ∈ (Finset.univ \ {b, c}) \ d₁.verts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_bc⟩,
            fun h => hzT (hd1Sub h)⟩
        have hz_out_d2 : z ∈ (Finset.univ \ {a, c}) \ d₂.verts :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_ac⟩,
            fun h => hzT (hd2Sub h)⟩
        rcases hR1 with h1 | h1 <;> rcases hR2 with h2 | h2
        · rcases hRs with hs | hs
          · have hback : D.ReachesIn (Finset.univ \ {a, c}) z z₂ :=
              reachesIn_trans
                (reachesIn_mono hC1_ac ((dirCycle_verts_stronglyConnectedOn C₁).2 z hz1 z₁ hz₁.1))
                (reachesIn_mono hS_ac hs)
            exact hd2ZN z₂ hz2_d2 z hz_out_d2 z₂ hz2_d2 ⟨reachesIn_mono hS_ac h2, hback⟩
          · have hback : D.ReachesIn (Finset.univ \ {b, c}) z z₁ :=
              reachesIn_trans
                (reachesIn_mono hC2_bc ((dirCycle_verts_stronglyConnectedOn C₂).2 z hz2 z₂ hz₂.1))
                (reachesIn_mono hS_bc hs)
            exact hd1ZN z₁ hz1_d1 z hz_out_d1 z₁ hz1_d1 ⟨reachesIn_mono hS_bc h1, hback⟩
        · exact hNormT z₁ (hCstar hz₁.2) z hz_out_T z₂ (hCstar hz₂.2)
            ⟨reachesIn_mono hS_ab h1, reachesIn_mono hS_ab h2⟩
        · exact hNormT z₂ (hCstar hz₂.2) z hz_out_T z₁ (hCstar hz₁.2)
            ⟨reachesIn_mono hS_ab h2, reachesIn_mono hS_ab h1⟩
        · rcases hRs with hs | hs
          · have hfwd : D.ReachesIn (Finset.univ \ {b, c}) z₁ z :=
              reachesIn_trans (reachesIn_mono hS_bc hs)
                (reachesIn_mono hC2_bc ((dirCycle_verts_stronglyConnectedOn C₂).2 z₂ hz₂.1 z hz2))
            exact hd1ZN z₁ hz1_d1 z hz_out_d1 z₁ hz1_d1 ⟨hfwd, reachesIn_mono hS_bc h1⟩
          · have hfwd : D.ReachesIn (Finset.univ \ {a, c}) z₂ z :=
              reachesIn_trans (reachesIn_mono hS_ac hs)
                (reachesIn_mono hC1_ac ((dirCycle_verts_stronglyConnectedOn C₁).2 z₁ hz₁.1 z hz1))
            exact hd2ZN z₂ hz2_d2 z hz_out_d2 z₂ hz2_d2 ⟨hfwd, reachesIn_mono hS_ac h2⟩

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.dtw_le_two_case3_disjoint_pair_extraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw_le_two_case3_disjoint_pair_extraction

/-! ### Strike 4B.4 — Sharp `mwl ≤ 2τ + 1`, `K_{t, 2t+1}^↔`, Girth Thresholds, & `dtw ≤ 1` MWL -/

/-- `S` is a directed `(A, B)`-vertex separator in `D` iff no directed walk in `D \ S` goes from
any vertex in `A` to any vertex in `B`. -/
def IsABSeparator {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (A B S : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ D.ReachesIn (Finset.univ \ S) a b

/-- `X` is strongly Menger well-linked in `D` iff for all equal-sized `A, B ⊆ X`, every
`(A, B)`-vertex separator `S` has size at least `|A|`. -/
def Digraph.IsStronglyMWL {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (X : Finset V) : Prop :=
  ∀ A B : Finset V, A ⊆ X → B ⊆ X → A.card = B.card →
    ∀ S : Finset V, IsABSeparator D A B S → A.card ≤ S.card

private lemma exists_inClosed_subset_of_acyclic {V : Type*} [DecidableEq V]
    {D : Digraph V} {U : Finset V} (hAcyc : D.IsAcyclicOn U) :
    ∀ r : ℕ, ∀ S : Finset V, S ⊆ U → r ≤ S.card →
      ∃ B' : Finset V, B' ⊆ S ∧ B'.card = r ∧
        ∀ a ∈ S \ B', ∀ b ∈ B', ¬ D.ReachesIn U a b := by
  classical
  intro r
  induction r with
  | zero =>
    intro S _ _
    exact ⟨∅, Finset.empty_subset S, rfl, fun _ _ _ hb => (Finset.notMem_empty _ hb).elim⟩
  | succ r ih =>
    intro S hSU hle
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hmin⟩ := Finset.exists_min_image S
      (fun x => (U.filter (fun y => D.ReachesIn U y x)).card) hSne
    have hvMin : ∀ w ∈ S, w ≠ v → ¬ D.ReachesIn U w v := by
      intro w hwS hwv hreach
      have hsub : U.filter (fun y => D.ReachesIn U y w) ⊆
          U.filter (fun y => D.ReachesIn U y v) := fun y hy => by
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, reachesIn_trans hy.2 hreach⟩
      have hv_in : v ∈ U.filter (fun y => D.ReachesIn U y v) :=
        Finset.mem_filter.mpr ⟨hSU hvS, reachesIn_refl (hSU hvS)⟩
      have hv_not : v ∉ U.filter (fun y => D.ReachesIn U y w) := by
        intro hmem
        have hvw := (Finset.mem_filter.mp hmem).2
        exact hAcyc w (posReachesIn_trans_reachesIn (posReachesIn_of_reachesIn_ne hreach hwv) hvw)
      have hlt : (U.filter (fun y => D.ReachesIn U y w)).card <
          (U.filter (fun y => D.ReachesIn U y v)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq => hv_not (heq ▸ hv_in)⟩)
      exact absurd (hmin w hwS) (not_le_of_gt hlt)
    have hErCard : r ≤ (S.erase v).card := by rw [Finset.card_erase_of_mem hvS]; omega
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀no⟩ :=
      ih (S.erase v) ((Finset.erase_subset v S).trans hSU) hErCard
    have hvNotB₀ : v ∉ B₀ := fun hv => (Finset.notMem_erase v S) (hB₀sub hv)
    refine ⟨insert v B₀, Finset.insert_subset hvS (hB₀sub.trans (Finset.erase_subset v S)),
      by rw [Finset.card_insert_of_notMem hvNotB₀, hB₀card], ?_⟩
    intro a ha b hb
    have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
    have haNotB : a ∉ insert v B₀ := (Finset.mem_sdiff.mp ha).2
    have hav : a ≠ v := fun h => haNotB (h ▸ Finset.mem_insert_self v B₀)
    have haNotB₀ : a ∉ B₀ := fun h => haNotB (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hb with rfl | hb₀
    · exact hvMin a haS hav
    · exact hB₀no a (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hav, haS⟩, haNotB₀⟩) b hb₀

/-- **Theorem 4B.4(1) (`mwl_le_two_mul_fvs_add_one`):** Universal sharp `mwl(D) ≤ 2 τ_fvs(D) + 1`
bound via a topological-prefix `(A, B)` split separated by `F`. -/
theorem mwl_le_two_mul_fvs_add_one
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (F : Finset V) (hF : D.IsFVS F) (X : Finset V) (hX : D.IsStronglyMWL X) :
    X.card ≤ 2 * F.card + 1 := by
  let S : Finset V := X \ F
  let r : ℕ := S.card / 2
  have hSU : S ⊆ Finset.univ \ F := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  obtain ⟨B', hB'sub, hB'card, hB'no⟩ :=
    exists_inClosed_subset_of_acyclic hF r S hSU (Nat.div_le_self S.card 2)
  have hRemCard : r ≤ (S \ B').card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hB'sub
    omega
  obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq hRemCard
  let A : Finset V := (X ∩ F) ∪ A'
  let B : Finset V := (X ∩ F) ∪ B'
  have hAX : A ⊆ X := Finset.union_subset Finset.inter_subset_left
    ((hA'sub.trans Finset.sdiff_subset).trans Finset.sdiff_subset)
  have hBX : B ⊆ X := Finset.union_subset Finset.inter_subset_left
    (hB'sub.trans Finset.sdiff_subset)
  have hdisjA : Disjoint (X ∩ F) A' := Finset.disjoint_left.mpr fun x hxF hxA =>
    (Finset.mem_sdiff.mp (Finset.sdiff_subset (hA'sub hxA))).2 (Finset.mem_inter.mp hxF).2
  have hdisjB : Disjoint (X ∩ F) B' := Finset.disjoint_left.mpr fun x hxF hxB =>
    (Finset.mem_sdiff.mp (hB'sub hxB)).2 (Finset.mem_inter.mp hxF).2
  have hAcard : A.card = (X ∩ F).card + r := by
    rw [Finset.card_union_of_disjoint hdisjA, hA'card]
  have hBcard : B.card = (X ∩ F).card + r := by
    rw [Finset.card_union_of_disjoint hdisjB, hB'card]
  have hsep : IsABSeparator D A B F := by
    intro a ha b hb hreach
    have haNotF : a ∉ F := (Finset.mem_sdiff.mp hreach.1).2
    have hbNotF : b ∉ F := (Finset.mem_sdiff.mp hreach.2.1).2
    have haA' : a ∈ A' :=
      (Finset.mem_union.mp ha).resolve_left (fun h => haNotF (Finset.mem_inter.mp h).2)
    have hbB' : b ∈ B' :=
      (Finset.mem_union.mp hb).resolve_left (fun h => hbNotF (Finset.mem_inter.mp h).2)
    exact hB'no a (hA'sub haA') b hbB' hreach
  have hle : A.card ≤ F.card := hX A B hAX hBX (hAcard.trans hBcard.symm) F hsep
  have hXsplit : (X ∩ F).card + S.card = X.card := Finset.card_inter_add_card_sdiff X F
  omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.mwl_le_two_mul_fvs_add_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mwl_le_two_mul_fvs_add_one

/-- Complete bidirected bipartite digraph `K_{a, b}^↔` on `Fin (a + b)`, with left part
`{v | v.1 < a}` and right part `{v | a ≤ v.1}` and all cross-part arcs in both directions. -/
def K_bip_bidir (a b : ℕ) : Digraph (Fin (a + b)) where
  adj u v := (u.1 < a ∧ a ≤ v.1) ∨ (a ≤ u.1 ∧ v.1 < a)
  loopless v := by omega

/-- **Theorem 4B.4(2) (`completeBidirectedBipartite_exact_mwl_sharpness`):**
Exact all-`t` sharpness family `K_{t, 2t+1}^↔`: for every `t ≥ 1`, `K_{t, 2t+1}^↔` simultaneously
has `dtw ≤ t`, a directed haven of order `t + 1` (forcing `dtw = t` and `havenOrder = t + 1`),
and a strongly Menger well-linked set `X` of cardinality `2t + 1 = 2τ_fvs + 1`. -/
theorem completeBidirectedBipartite_exact_mwl_sharpness (t : ℕ) (ht : 1 ≤ t) :
    (K_bip_bidir t (2 * t + 1)).dtwLe t ∧
    (K_bip_bidir t (2 * t + 1)).HasDirectedHaven (t + 1) ∧
    ∃ X : Finset (Fin (t + (2 * t + 1))),
      (K_bip_bidir t (2 * t + 1)).IsStronglyMWL X ∧ X.card = 2 * t + 1 := by
  let D := K_bip_bidir t (2 * t + 1)
  let F : Finset (Fin (t + (2 * t + 1))) := Finset.univ.image (Fin.castAdd (2 * t + 1))
  let P : Finset (Fin (t + (2 * t + 1))) := Finset.univ.image (Fin.natAdd t)
  have hmemF : ∀ v : Fin (t + (2 * t + 1)), v ∈ F ↔ v.1 < t := by
    intro v
    constructor
    · intro hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      exact x.2
    · intro hv
      exact Finset.mem_image.mpr ⟨⟨v.1, hv⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hmemP : ∀ v : Fin (t + (2 * t + 1)), v ∈ P ↔ t ≤ v.1 := by
    intro v
    constructor
    · intro hv
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv
      simp [Fin.natAdd]
    · intro hv
      refine Finset.mem_image.mpr ⟨⟨v.1 - t, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp [Fin.natAdd]; omega
  have hFcard : F.card = t := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective t (2 * t + 1)),
      Finset.card_univ, Fintype.card_fin]
  have hPcard : P.card = 2 * t + 1 := by
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective (2 * t + 1) t),
      Finset.card_univ, Fintype.card_fin]
  have hF_fvs : D.IsFVS F := by
    intro u hu
    rcases Relation.TransGen.head'_iff.mp hu with ⟨w, hstep, _⟩
    have huP : t ≤ u.1 := by
      have hnot : ¬ u.1 < t := fun h => (Finset.mem_sdiff.mp hstep.1).2 ((hmemF u).mpr h)
      omega
    have hwP : t ≤ w.1 := by
      have hnot : ¬ w.1 < t := fun h => (Finset.mem_sdiff.mp hstep.2.1).2 ((hmemF w).mpr h)
      omega
    have hadj := hstep.2.2
    dsimp only [D, K_bip_bidir] at hadj
    omega
  have hdtw : D.dtwLe t := dtwLe_mono (le_of_eq hFcard) (dtw_le_fvs_card D F hF_fvs)
  let p₀ : Fin (t + (2 * t + 1)) := Fin.natAdd t ⟨0, by omega⟩
  have hp₀_notF : p₀ ∉ F := by rw [hmemF]; simp [p₀]
  let h : ∀ Z : Finset (Fin (t + (2 * t + 1))), Z.card < t + 1 →
      Finset (Fin (t + (2 * t + 1))) := fun Z _ =>
    if Z = F then {p₀} else Finset.univ \ Z
  have hHaven : D.HasDirectedHaven (t + 1) := by
    refine ⟨h, ?_, ?_⟩
    · intro Z hZ
      dsimp only [h]
      split_ifs with hZF
      · subst hZF
        refine ⟨p₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₀, hp₀_notF⟩, ?_⟩
        ext v
        simp only [Finset.mem_singleton, mem_sccOf]
        constructor
        · rintro rfl
          have hp₀S : p₀ ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₀_notF⟩
          exact ⟨hp₀S, reachesIn_refl hp₀S, reachesIn_refl hp₀S⟩
        · rintro ⟨_, hreach, _⟩
          rcases Relation.ReflTransGen.cases_head hreach.2.2 with rfl | ⟨w, hstep, _⟩
          · rfl
          · have hp0 : t ≤ p₀.1 := by simp [p₀]
            have hw : t ≤ w.1 := by
              have hnot : ¬ w.1 < t := fun h => (Finset.mem_sdiff.mp hstep.2.1).2 ((hmemF w).mpr h)
              omega
            have hadj := hstep.2.2
            dsimp only [D, K_bip_bidir] at hadj
            omega
      · have hexF : ∃ f₀ ∈ F, f₀ ∉ Z := by
          by_contra hno
          push Not at hno
          exact hZF (Finset.eq_of_subset_of_card_le hno (by omega)).symm
        have hexP : ∃ p₁ ∈ P, p₁ ∉ Z := by
          by_contra hno
          push Not at hno
          have := Finset.card_le_card hno
          omega
        obtain ⟨f₀, hf₀F, hf₀Z⟩ := hexF
        obtain ⟨p₁, hp₁P, hp₁Z⟩ := hexP
        have hf₀S : f₀ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf₀Z⟩
        have hp₁S : p₁ ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp₁Z⟩
        have hReachAll : ∀ u ∈ Finset.univ \ Z, ∀ v ∈ Finset.univ \ Z,
            D.ReachesIn (Finset.univ \ Z) u v := by
          intro u hu v hv
          have hf₀_lt : f₀.1 < t := (hmemF f₀).mp hf₀F
          have hp₁_ge : t ≤ p₁.1 := (hmemP p₁).mp hp₁P
          by_cases hu_lt : u.1 < t <;> by_cases hv_lt : v.1 < t
          · exact reachesIn_trans
              (reachesIn_single hu hp₁S (Or.inl ⟨hu_lt, hp₁_ge⟩))
              (reachesIn_single hp₁S hv (Or.inr ⟨hp₁_ge, hv_lt⟩))
          · exact reachesIn_single hu hv (Or.inl ⟨hu_lt, by omega⟩)
          · exact reachesIn_single hu hv (Or.inr ⟨by omega, hv_lt⟩)
          · exact reachesIn_trans
              (reachesIn_single hu hf₀S (Or.inr ⟨by omega, hf₀_lt⟩))
              (reachesIn_single hf₀S hv (Or.inl ⟨hf₀_lt, by omega⟩))
        refine ⟨f₀, hf₀S, ?_⟩
        ext v
        simp only [mem_sccOf]
        exact ⟨fun hv => ⟨hv, hReachAll f₀ hf₀S v hv, hReachAll v hv f₀ hf₀S⟩, fun h => h.1⟩
    · intro Z₁ Z₂ h₁ h₂ hsub
      dsimp only [h]
      split_ifs with h2F h1F h1F
      · exact Finset.Subset.rfl
      · intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ p₀, fun hp => hp₀_notF (h2F ▸ hsub hp)⟩
      · exfalso
        have hEq : Z₂ = F := (Finset.eq_of_subset_of_card_le (h1F ▸ hsub) (by omega)).symm
        exact h2F hEq
      · exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
  have hMWL : D.IsStronglyMWL P := by
    intro A B hAP hBP hABcard S hsep
    have hinterSub : A ∩ B ⊆ S := by
      intro v hv
      by_contra hvS
      rw [Finset.mem_inter] at hv
      exact hsep v hv.1 v hv.2 (reachesIn_refl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩))
    by_cases hFS : F ⊆ S
    · have hdisjIF : Disjoint (A ∩ B) F := Finset.disjoint_left.mpr fun v hvI hvF => by
        have h1 : t ≤ v.1 := (hmemP v).mp (hAP (Finset.mem_inter.mp hvI).1)
        have h2 : v.1 < t := (hmemF v).mp hvF
        omega
      have hcardS : (A ∩ B).card + F.card ≤ S.card := by
        rw [← Finset.card_union_of_disjoint hdisjIF]
        exact Finset.card_le_card (Finset.union_subset hinterSub hFS)
      have hdisjAB : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hunionP : (A \ B) ∪ (B \ A) ⊆ P :=
        Finset.union_subset (Finset.sdiff_subset.trans hAP) (Finset.sdiff_subset.trans hBP)
      have h2le : (A \ B).card + (B \ A).card ≤ P.card := by
        rw [← Finset.card_union_of_disjoint hdisjAB]
        exact Finset.card_le_card hunionP
      have hAsplit := Finset.card_inter_add_card_sdiff A B
      have hBsplit := Finset.card_inter_add_card_sdiff B A
      rw [Finset.inter_comm] at hBsplit
      omega
    · rw [Finset.not_subset] at hFS
      obtain ⟨f, hfF, hfS⟩ := hFS
      have hAS_or_BS : A ⊆ S ∨ B ⊆ S := by
        by_contra hno
        push Not at hno
        obtain ⟨hAnot, hBnot⟩ := hno
        rw [Finset.not_subset] at hAnot hBnot
        obtain ⟨a, haA, haS⟩ := hAnot
        obtain ⟨b, hbB, hbS⟩ := hBnot
        have haS' : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩
        have hfS' : f ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hfS⟩
        have hbS' : b ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbS⟩
        have haf : D.adj a f := Or.inr ⟨(hmemP a).mp (hAP haA), (hmemF f).mp hfF⟩
        have hfb : D.adj f b := Or.inl ⟨(hmemF f).mp hfF, (hmemP b).mp (hBP hbB)⟩
        exact hsep a haA b hbB
          (reachesIn_trans (reachesIn_single haS' hfS' haf) (reachesIn_single hfS' hbS' hfb))
      rcases hAS_or_BS with hAS | hBS
      · exact Finset.card_le_card hAS
      · rw [hABcard]; exact Finset.card_le_card hBS
  exact ⟨hdtw, hHaven, P, hMWL, hPcard⟩

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.completeBidirectedBipartite_exact_mwl_sharpness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms completeBidirectedBipartite_exact_mwl_sharpness

/-- **Theorem 4B.4(3) (`girth_le_implies_low_k2_thresholds`):** Unconditional zero-McCuaig
girth-`g` thresholds for `ν_cyc(D) ≥ 2`: if `D` has a cycle of length `≤ g`, then any of
`HasDirectedHaven D (g + 2)`, `¬ dtwLe D g`, or `mwl ≥ 2g + 2` forces `HasDisjointCycles D 2`. -/
theorem girth_le_implies_low_k2_thresholds
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (g : ℕ)
    (hC : ∃ C : DirCycle D, C.verts.card ≤ g)
    (hBig : D.HasDirectedHaven (g + 2) ∨ ¬ D.dtwLe g ∨
            ∃ X : Finset V, D.IsStronglyMWL X ∧ 2 * g + 2 ≤ X.card) :
    D.HasDisjointCycles 2 := by
  by_contra hnu
  obtain ⟨C, hCg⟩ := hC
  have hFVS : D.IsFVS C.verts := by
    by_contra hnotA
    obtain ⟨C', hC'sub⟩ := exists_cycle_of_not_isAcyclicOn hnotA
    have hdisj : Disjoint C.verts C'.verts :=
      Finset.disjoint_left.mpr fun v hv hv' => (Finset.mem_sdiff.mp (hC'sub hv')).2 hv
    apply hnu
    refine ⟨fun i => if i.1 = 0 then C else C', fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hij rfl).elim
  have hdtw : D.dtwLe g := dtwLe_mono hCg (dtw_le_fvs_card D C.verts hFVS)
  rcases hBig with hHav | hNdtw | ⟨X, hX, hXcard⟩
  · exact haven_le_dtw_add_one hdtw hHav
  · exact hNdtw hdtw
  · have hle := mwl_le_two_mul_fvs_add_one D C.verts hFVS X hX
    omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.girth_le_implies_low_k2_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms girth_le_implies_low_k2_thresholds

/-- **Theorem 4B.4(4) (`dtw_le_one_mwl_exact_cycles`):** Exact all-`k` MWL cycle-packing match
at `dtw ≤ 1`: `dtw(D) ≤ 1 ∧ mwl(D) ≥ 2k ⇒ ν_cyc(D) ≥ k`. -/
theorem dtw_le_one_mwl_exact_cycles
    {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    (hdtw : D.dtwLe 1) (k : ℕ)
    (hX : ∃ X : Finset V, D.IsStronglyMWL X ∧ 2 * k ≤ X.card) :
    D.HasDisjointCycles k := by
  rcases dtw_le_one_erdos_posa_exact D hdtw k with hCycs | ⟨F, hF, hFcard⟩
  · exact hCycs
  · obtain ⟨X, hX_mwl, hXcard⟩ := hX
    have hle := mwl_le_two_mul_fvs_add_one D F hF X hX_mwl
    omega

/--
info: 'DATG.Core.TuzaAndBTCompoundClosures.dtw_le_one_mwl_exact_cycles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dtw_le_one_mwl_exact_cycles

end DirectedTreewidthAndMWL

end DATG.Core.TuzaAndBTCompoundClosures

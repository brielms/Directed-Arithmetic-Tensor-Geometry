/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# DATG Core v7 — Pillar 2: Noncommutative Rank, Wong Sequences, Operator Scaling, & Quivers

This standalone, pure-Mathlib module formalizes the core noncommutative linear algebra and quiver
stability engine of Directed Arithmetic Tensor Geometry (DATG) over arbitrary fields `K`
(including finite fields and `char K = 2` wherever characteristic-free):

1. **Section 1 — Noncommutative Rank, Blowup Bounds, `rk₁ < ncRank` Separation, & Modular Lattice:**
   - Exact zero-block duality (`ncRank_eq_zeroBlock_min`) and transpose invariance
     (`ncRank_transpose`).
   - Coordinate-free tensor-lift blowup upper bound (`blowup_rank_le_mul_ncRank`) and exact blowup
     multiplicativity (`ncRank_blowup_eq_mul`).
   - Exact block-commutator determinant identity (`skew3_det_block_commutator`) over any `CommRing`
     and characteristic-free `rk₁ = 2 < 3 = rk₂ = ncRank` separation
     (`skew3_commRank_lt_ncRank_charFree`).
   - Submodularity of `shrunkScore`, modular sublattice of optimal shrunk subspaces with exact
     image intersection `L · (V₁ ⊓ V₂) = (L · V₁) ⊓ (L · V₂)`, and unique extrema `V_min`, `V_max`
     over arbitrary fields (`shrunkLattice_submodular_and_unique_extrema`).
2. **Section 2 — First & Second Wong Sequences & Field-Free Constructive Blowup Augmentation:**
   - Exact monotonicity/antitonicity and stabilization in `≤ dim` steps (`secondWong_stabilizes`,
     `firstWong_stabilizes`), plus exact orthogonal duality
     (`firstWong_orth_eq_secondWong_transpose`).
   - Four-way rank/Wong dichotomy and canonical extraction of `V_min` and `V_max`
     (`wong_fourWay_dichotomy_and_extrema`).
   - Field-free constructive strictly-upper-triangular blowup rank augmentation
     (`wong_blowup_rank_augmentation`).
3. **Section 3 — Gurvits Operator Scaling Trace-SOS & Quiver Semistability (Schofield / King):**
   - Square-root-free rational Gram–Schmidt projections over any linearly ordered field, exact
     Trace-SOS identity (`doublyStochastic_trace_sos_identity`), full `ncRank` and Kempf–Ness
     orthogonal splitting (`doublyStochastic_ncRank_full`), and quantitative `ε < 1 / (2n - 1)`
     stopping certification (`epsDoublyStochastic_ncRank_full`).
   - Kronecker semistability equivalence (`kronecker_semistable_iff_ncRank`), Schofield
     determinantal semi-invariant equivariance and semistability certification
     (`quiver_schofield_semiInvariant_semistable`), and King's 1-parameter subgroup necessity
     (`king_necessity_oneParam`).
4. **Section 4 — Cross-Target Bridges (`CH(q)` `L5 = L4` Collapse & `Tuza` Transversal Bound):**
   - Automatic slot-uniform vertex decoupling of every optimal shrunk subspace of `L_CH`
     (`ch_pencil_optimal_shrunk_automatic_decoupling`).
   - Unconditional transversal shrunk-subspace bound `ncRank(L_∧(H; U \ C)) ≤ 2 τ(H)` for every
     3-uniform hypergraph (`tuza_alt3Tensor_transversal_ncRank_bound`) and characteristic-free
     `K_4` separation witness (`tuza_K4_alt3Tensor_commRank_lt_ncRank`).
-/

namespace DATG.Core.NoncommutativeRankAndQuivers

open scoped Matrix Kronecker

/-! ## Section 1: Noncommutative Rank, Blowup Bounds, `rk₁ < ncRank`, & Modular Lattice -/

section CoreDefs

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module K E]
variable {F : Type*} [AddCommGroup F] [Module K F]

/-- Image of a subspace `V ≤ E` under a linear-operator space `L ≤ Hom_K(E, F)`:
`L · V = ⨆ f ∈ L, f(V)`. -/
def spaceImg (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : Submodule K F :=
  ⨆ f ∈ L, V.map f

lemma mem_spaceImg_of_mem {L : Submodule K (E →ₗ[K] F)} {V : Submodule K E}
    {f : E →ₗ[K] F} (hf : f ∈ L) {v : E} (hv : v ∈ V) :
    f v ∈ spaceImg L V :=
  Submodule.mem_iSup_of_mem f (Submodule.mem_iSup_of_mem hf (Submodule.mem_map_of_mem hv))

lemma spaceImg_mono {L : Submodule K (E →ₗ[K] F)} {V₁ V₂ : Submodule K E} (h : V₁ ≤ V₂) :
    spaceImg L V₁ ≤ spaceImg L V₂ := by
  refine iSup₂_le fun f hf => ?_
  exact le_trans (Submodule.map_mono h) (le_iSup₂_of_le f hf le_rfl)

lemma spaceImg_mono_left {L₁ L₂ : Submodule K (E →ₗ[K] F)} (h : L₁ ≤ L₂) (V : Submodule K E) :
    spaceImg L₁ V ≤ spaceImg L₂ V :=
  iSup₂_le fun f hf => le_iSup₂_of_le f (h hf) le_rfl

lemma spaceImg_bot (L : Submodule K (E →ₗ[K] F)) : spaceImg L ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  refine iSup₂_le fun f _ => ?_
  simp

lemma spaceImg_sup (L : Submodule K (E →ₗ[K] F)) (V₁ V₂ : Submodule K E) :
    spaceImg L (V₁ ⊔ V₂) = spaceImg L V₁ ⊔ spaceImg L V₂ := by
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rw [Submodule.map_sup]
    exact sup_le (le_sup_of_le_left (le_iSup₂_of_le f hf le_rfl))
      (le_sup_of_le_right (le_iSup₂_of_le f hf le_rfl))
  · exact sup_le (spaceImg_mono le_sup_left) (spaceImg_mono le_sup_right)

lemma spaceImg_inf_le (L : Submodule K (E →ₗ[K] F)) (V₁ V₂ : Submodule K E) :
    spaceImg L (V₁ ⊓ V₂) ≤ spaceImg L V₁ ⊓ spaceImg L V₂ :=
  le_inf (spaceImg_mono inf_le_left) (spaceImg_mono inf_le_right)

lemma spaceImg_span (s : Set (E →ₗ[K] F)) (V : Submodule K E) :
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
  · refine iSup₂_le fun f hf => ?_
    exact le_iSup₂_of_le f (Submodule.subset_span hf) le_rfl

/-- Shrunk-subspace score `f_L(V) = dim E - dim V + dim(L · V)`. -/
noncomputable def shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) : ℕ :=
  Module.finrank K E - Module.finrank K V + Module.finrank K (spaceImg L V)

/-- Noncommutative rank (Fortin–Reutenauer / Cohn inner rank):
`ncRank L = min_{V ≤ E} (dim E - dim V + dim(L · V))`. -/
noncomputable def ncRank [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) : ℕ :=
  sInf (Set.range (shrunkScore L))

/-- Commutative rank `rk₁(L) = max_{f ∈ L} rank(f)`. -/
noncomputable def commRank [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) : ℕ :=
  sSup { r : ℕ | ∃ f ∈ L, r = Module.finrank K (LinearMap.range f) }

/-- Set of optimal shrunk subspaces achieving `shrunkScore L V = ncRank L`. -/
def OptimalShrunk [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) : Set (Submodule K E) :=
  { V | shrunkScore L V = ncRank L }

lemma ncRank_le_shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (V : Submodule K E) :
    ncRank L ≤ shrunkScore L V :=
  Nat.sInf_le ⟨V, rfl⟩

lemma exists_optimalShrunk [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    ∃ V : Submodule K E, V ∈ OptimalShrunk L := by
  have hne : (Set.range (shrunkScore L)).Nonempty := ⟨shrunkScore L ⊥, ⊥, rfl⟩
  exact Nat.sInf_mem hne

lemma ncRank_le_finrank_cod [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    ncRank L ≤ Module.finrank K F := by
  calc ncRank L ≤ shrunkScore L ⊤ := ncRank_le_shrunkScore L ⊤
    _ = Module.finrank K (spaceImg L ⊤) := by simp [shrunkScore]
    _ ≤ Module.finrank K F := Submodule.finrank_le _

lemma ncRank_le_finrank_dom [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    ncRank L ≤ Module.finrank K E := by
  calc ncRank L ≤ shrunkScore L ⊥ := ncRank_le_shrunkScore L ⊥
    _ = Module.finrank K E := by simp [shrunkScore, spaceImg_bot]

lemma finrank_range_le_shrunkScore [FiniteDimensional K E] [FiniteDimensional K F]
    {L : Submodule K (E →ₗ[K] F)} {f : E →ₗ[K] F} (hf : f ∈ L) (V : Submodule K E) :
    Module.finrank K (LinearMap.range f) ≤ shrunkScore L V := by
  have hrn_all := LinearMap.finrank_range_add_finrank_ker f
  have hrn_res := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  have hrange_res : LinearMap.range (f.domRestrict V) = V.map f := by
    ext y
    simp [Submodule.mem_map]
  have hker_le : Module.finrank K (LinearMap.ker (f.domRestrict V)) ≤
      Module.finrank K (LinearMap.ker f) := by
    let incl : LinearMap.ker (f.domRestrict V) →ₗ[K] LinearMap.ker f :=
      { toFun := fun x => ⟨x.val.val, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := incl) fun x y hxy => ?_
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z => z.val) hxy
  have hmap_le : Module.finrank K (V.map f) ≤ Module.finrank K (spaceImg L V) :=
    Submodule.finrank_mono (le_iSup₂_of_le f hf le_rfl)
  have hV_le : Module.finrank K V ≤ Module.finrank K E := Submodule.finrank_le V
  rw [hrange_res] at hrn_res
  unfold shrunkScore
  omega

lemma finrank_range_le_ncRank [FiniteDimensional K E] [FiniteDimensional K F]
    {L : Submodule K (E →ₗ[K] F)} {f : E →ₗ[K] F} (hf : f ∈ L) :
    Module.finrank K (LinearMap.range f) ≤ ncRank L := by
  obtain ⟨V, hV⟩ := exists_optimalShrunk L
  rw [← hV]
  exact finrank_range_le_shrunkScore hf V

lemma commRank_le_of_forall [FiniteDimensional K E] [FiniteDimensional K F]
    {L : Submodule K (E →ₗ[K] F)} {r : ℕ}
    (h : ∀ f ∈ L, Module.finrank K (LinearMap.range f) ≤ r) :
    commRank L ≤ r := by
  apply csSup_le
  · refine ⟨0, 0, L.zero_mem, ?_⟩
    rw [LinearMap.range_zero, finrank_bot]
  · rintro _ ⟨f, hf, rfl⟩
    exact h f hf

lemma le_commRank_of_mem [FiniteDimensional K E] [FiniteDimensional K F]
    {L : Submodule K (E →ₗ[K] F)} {f : E →ₗ[K] F} (hf : f ∈ L) :
    Module.finrank K (LinearMap.range f) ≤ commRank L := by
  apply le_csSup
  · refine ⟨Module.finrank K F, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    exact Submodule.finrank_le _
  · exact ⟨f, hf, rfl⟩

lemma commRank_le_ncRank [FiniteDimensional K E] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) :
    commRank L ≤ ncRank L :=
  commRank_le_of_forall fun _ hf => finrank_range_le_ncRank hf

end CoreDefs

/-! ### Blowup Matrices (Over Any Semiring) & Matrix-Space Duality -/

/-- The `d`-blowup matrix `∑ i, A i ⊗ₖ X i ∈ M_{(P × D) × (Q × D)}(R)` over any semiring `R`. -/
def blowupMat {R : Type*} [Semiring R] {ι P Q D : Type*} [Fintype ι]
    (A : ι → Matrix P Q R) (X : ι → Matrix D D R) :
    Matrix (P × D) (Q × D) R :=
  ∑ i : ι, A i ⊗ₖ X i

section MatrixSpaces

variable {K : Type*} [Field K]

/-- Linear span of a tuple of matrices inside `Hom_K(K^Q, K^P)`. -/
def matSpan {ι P Q : Type*} [Fintype Q] (A : ι → Matrix P Q K) :
    Submodule K ((Q → K) →ₗ[K] (P → K)) :=
  Submodule.span K (Set.range fun i => (A i).mulVecLin)

lemma spaceImg_matSpan {ι P Q : Type*} [Fintype Q]
    (A : ι → Matrix P Q K) (V : Submodule K (Q → K)) :
    spaceImg (matSpan A) V = ⨆ i : ι, V.map (A i).mulVecLin := by
  rw [matSpan, spaceImg_span]
  apply le_antisymm
  · refine iSup₂_le fun f hf => ?_
    rcases hf with ⟨i, rfl⟩
    exact le_iSup (fun j => V.map (A j).mulVecLin) i
  · refine iSup_le fun i => ?_
    exact le_iSup₂_of_le (A i).mulVecLin ⟨i, rfl⟩ le_rfl

/-- Standard nondegenerate dot-product dual equivalence `(P → K) ≃ₗ[K] Dual K (P → K)`,
valid over every field `K` (including `char K = 2`). -/
noncomputable def dotDualEquiv (P : Type*) [Fintype P] :
    (P → K) ≃ₗ[K] Module.Dual K (P → K) :=
  open scoped Classical in
  { toFun := fun v =>
      { toFun := fun u => dotProduct u v
        map_add' := fun u₁ u₂ => add_dotProduct u₁ u₂ v
        map_smul' := fun c u => by simp [smul_dotProduct] }
    map_add' := fun v₁ v₂ => LinearMap.ext fun u => dotProduct_add u v₁ v₂
    map_smul' := fun c v => LinearMap.ext fun u => by simp [dotProduct_smul]
    invFun := fun φ p => φ (Pi.single p 1)
    left_inv := fun v => by
      classical
      ext p
      simp [dotProduct, Pi.single_apply]
    right_inv := fun φ => LinearMap.ext fun u => by
      classical
      have hu : u = ∑ p : P, u p • Pi.single p (1 : K) := by
        ext q
        simp [Pi.single_apply]
      conv_rhs => rw [hu]
      simp [map_sum, map_smul, dotProduct, smul_eq_mul] }

/-- Orthogonal complement `U⊥ = { v ∈ K^P | ∀ u ∈ U, ⟨u, v⟩ = 0 }` with respect to the
standard dot product over any field `K`. -/
def dotOrth {P : Type*} [Fintype P] (U : Submodule K (P → K)) : Submodule K (P → K) where
  carrier := { v | ∀ u ∈ U, dotProduct u v = 0 }
  zero_mem' u _ := dotProduct_zero u
  add_mem' {v₁ v₂} h₁ h₂ u hu := by rw [dotProduct_add, h₁ u hu, h₂ u hu, add_zero]
  smul_mem' c {v} hv u hu := by rw [dotProduct_smul, hv u hu, smul_zero]

lemma mem_dotOrth {P : Type*} [Fintype P] {U : Submodule K (P → K)} {v : P → K} :
    v ∈ dotOrth U ↔ ∀ u ∈ U, dotProduct u v = 0 :=
  Iff.rfl

lemma dotOrth_anti {P : Type*} [Fintype P] {U₁ U₂ : Submodule K (P → K)} (h : U₁ ≤ U₂) :
    dotOrth U₂ ≤ dotOrth U₁ :=
  fun _ hv u hu => hv u (h hu)

lemma le_dotOrth_dotOrth {P : Type*} [Fintype P] (U : Submodule K (P → K)) :
    U ≤ dotOrth (dotOrth U) :=
  fun u hu v hv => by rw [dotProduct_comm]; exact hv u hu

lemma dotOrth_finrank_add {P : Type*} [Fintype P] (U : Submodule K (P → K)) :
    Module.finrank K (dotOrth U) + Module.finrank K U = Fintype.card P := by
  let res : (P → K) →ₗ[K] Module.Dual K U :=
    U.subtype.dualMap.comp (dotDualEquiv (K := K) P).toLinearMap
  have hker : LinearMap.ker res = dotOrth U := by
    ext v
    simp only [LinearMap.mem_ker, mem_dotOrth, res, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · intro h u hu
      have h' := congrFun (congrArg DFunLike.coe h) ⟨u, hu⟩
      simpa [dotDualEquiv] using h'
    · intro h
      exact LinearMap.ext fun ⟨u, hu⟩ => by simpa [dotDualEquiv] using h u hu
  have hsurj : Function.Surjective res := by
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    intro ψ
    let proj : (P → K) →ₗ[K] U := U.projectionOnto W hW
    refine ⟨(dotDualEquiv (K := K) P).symm (ψ.comp proj), ?_⟩
    exact LinearMap.ext fun ⟨u, hu⟩ => by
      change (dotDualEquiv (K := K) P ((dotDualEquiv (K := K) P).symm (ψ.comp proj))) u =
        ψ ⟨u, hu⟩
      rw [LinearEquiv.apply_symm_apply]
      change ψ (U.projectionOnto W hW (⟨u, hu⟩ : U)) = ψ ⟨u, hu⟩
      rw [Submodule.projectionOnto_apply_left]
  have hrn := LinearMap.finrank_range_add_finrank_ker res
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Subspace.dual_finrank_eq,
    Module.finrank_pi] at hrn
  omega

lemma dotOrth_dotOrth {P : Type*} [Fintype P] (U : Submodule K (P → K)) :
    dotOrth (dotOrth U) = U := by
  have h1 := dotOrth_finrank_add U
  have h2 := dotOrth_finrank_add (dotOrth U)
  exact (Submodule.eq_of_le_of_finrank_eq (le_dotOrth_dotOrth U) (by omega)).symm

lemma dotOrth_top {P : Type*} [Fintype P] : dotOrth (⊤ : Submodule K (P → K)) = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext p
  have := hv (Pi.single p 1) trivial
  simpa [dotProduct, Pi.single_apply] using this

lemma dotOrth_bot {P : Type*} [Fintype P] : dotOrth (⊥ : Submodule K (P → K)) = ⊤ := by
  rw [← dotOrth_top, dotOrth_dotOrth]

lemma dotOrth_iSup {P : Type*} {α : Sort*} [Fintype P] (S : α → Submodule K (P → K)) :
    dotOrth (⨆ a, S a) = ⨅ a, dotOrth (S a) := by
  apply le_antisymm
  · exact le_iInf fun a => dotOrth_anti (le_iSup S a)
  · intro v hv
    have hle : (⨆ a, S a) ≤ LinearMap.ker (dotDualEquiv (K := K) P v) := by
      refine iSup_le fun a u hu => ?_
      rw [Submodule.mem_iInf] at hv
      exact hv a u hu
    intro u hu
    exact hle hu

lemma dotOrth_iInf {P : Type*} {α : Sort*} [Fintype P] (S : α → Submodule K (P → K)) :
    dotOrth (⨅ a, S a) = ⨆ a, dotOrth (S a) := by
  have h : ⨅ a, S a = dotOrth (⨆ a, dotOrth (S a)) := by
    rw [dotOrth_iSup]
    simp_rw [dotOrth_dotOrth]
  rw [h, dotOrth_dotOrth]

/-- Transpose of a linear map `(Q → K) →ₗ[K] (P → K)` via `LinearMap.toMatrix'`. -/
noncomputable def linTranspose {P Q : Type*} [Fintype P] [Fintype Q]
    (f : (Q → K) →ₗ[K] (P → K)) : (P → K) →ₗ[K] (Q → K) :=
  open scoped Classical in (LinearMap.toMatrix' f)ᵀ.mulVecLin

lemma dotProduct_apply_eq_linTranspose {P Q : Type*} [Fintype P] [Fintype Q]
    (f : (Q → K) →ₗ[K] (P → K)) (u : P → K) (v : Q → K) :
    dotProduct u (f v) = dotProduct (linTranspose f u) v := by
  classical
  have hf : f = (LinearMap.toMatrix' f).mulVecLin := (Matrix.toLin'_toMatrix' f).symm
  conv_lhs => rw [hf]
  change dotProduct u ((LinearMap.toMatrix' f) *ᵥ v) =
    dotProduct ((LinearMap.toMatrix' f)ᵀ *ᵥ u) v
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma linTranspose_mulVecLin {P Q : Type*} [Fintype P] [Fintype Q] (A : Matrix P Q K) :
    linTranspose A.mulVecLin = Aᵀ.mulVecLin := by
  classical
  refine LinearMap.ext fun u => ?_
  ext q
  have h1 := dotProduct_apply_eq_linTranspose A.mulVecLin u (Pi.single q 1)
  have h2 : dotProduct u (A *ᵥ Pi.single q (1 : K)) = dotProduct (Aᵀ *ᵥ u) (Pi.single q 1) := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have h3 : dotProduct (linTranspose A.mulVecLin u) (Pi.single q 1) =
      dotProduct (Aᵀ *ᵥ u) (Pi.single q 1) := h1.symm.trans h2
  have h4 : (linTranspose A.mulVecLin u) q = (Aᵀ *ᵥ u) q := by
    simpa [dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using h3
  exact h4

lemma linTranspose_linTranspose {P Q : Type*} [Fintype P] [Fintype Q]
    (f : (Q → K) →ₗ[K] (P → K)) :
    linTranspose (linTranspose f) = f := by
  classical
  refine LinearMap.ext fun v => ?_
  ext p
  have h := dotProduct_apply_eq_linTranspose (linTranspose f) v (Pi.single p 1)
  have h2 := dotProduct_apply_eq_linTranspose f (Pi.single p 1) v
  rw [dotProduct_comm] at h
  rw [dotProduct_comm] at h2
  have h3 : dotProduct (linTranspose (linTranspose f) v) (Pi.single p 1) =
      dotProduct (f v) (Pi.single p 1) := by
    rw [← h, ← h2]
  simpa [dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using h3

/-- Transpose linear equivalence on operator spaces `Hom_K(K^Q, K^P) ≃ₗ[K] Hom_K(K^P, K^Q)`. -/
noncomputable def linTransposeEquiv (P Q : Type*) [Fintype P] [Fintype Q] :
    ((Q → K) →ₗ[K] (P → K)) ≃ₗ[K] ((P → K) →ₗ[K] (Q → K)) where
  toFun := linTranspose
  map_add' f g := LinearMap.ext fun u => by
    classical
    ext q
    have h1 := dotProduct_apply_eq_linTranspose (f + g) u (Pi.single q 1)
    have h2 := dotProduct_apply_eq_linTranspose f u (Pi.single q 1)
    have h3 := dotProduct_apply_eq_linTranspose g u (Pi.single q 1)
    simp only [LinearMap.add_apply, dotProduct_add] at h1
    have h4 : dotProduct (linTranspose (f + g) u) (Pi.single q 1) =
        dotProduct (linTranspose f u) (Pi.single q 1) +
          dotProduct (linTranspose g u) (Pi.single q 1) := h1.symm.trans (by rw [h2, h3])
    simpa [dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using h4
  map_smul' c f := LinearMap.ext fun u => by
    classical
    ext q
    have h1 := dotProduct_apply_eq_linTranspose (c • f) u (Pi.single q 1)
    have h2 := dotProduct_apply_eq_linTranspose f u (Pi.single q 1)
    simp only [LinearMap.smul_apply, dotProduct_smul] at h1
    have h4 : dotProduct (linTranspose (c • f) u) (Pi.single q 1) =
        c * dotProduct (linTranspose f u) (Pi.single q 1) := by
      rw [← h1, h2, smul_eq_mul]
    simpa [dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using h4
  invFun := linTranspose
  left_inv := linTranspose_linTranspose
  right_inv := linTranspose_linTranspose

/-- Transpose of a matrix space `Lᵀ = { fᵀ | f ∈ L } ≤ Hom_K(K^P, K^Q)`. -/
noncomputable def transposeSpace {P Q : Type*} [Fintype P] [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) :
    Submodule K ((P → K) →ₗ[K] (Q → K)) :=
  L.map (linTransposeEquiv (K := K) P Q).toLinearMap

lemma mem_transposeSpace_iff {P Q : Type*} [Fintype P] [Fintype Q]
    {L : Submodule K ((Q → K) →ₗ[K] (P → K))}
    {g : (P → K) →ₗ[K] (Q → K)} :
    g ∈ transposeSpace L ↔ linTranspose g ∈ L := by
  simp only [transposeSpace, Submodule.mem_map, linTransposeEquiv]
  constructor
  · rintro ⟨f, hf, rfl⟩
    simpa [linTranspose_linTranspose] using hf
  · intro hg
    exact ⟨linTranspose g, hg, linTranspose_linTranspose g⟩

lemma dotOrth_map {P Q : Type*} [Fintype P] [Fintype Q]
    (f : (Q → K) →ₗ[K] (P → K)) (S : Submodule K (Q → K)) :
    dotOrth (S.map f) = (dotOrth S).comap (linTranspose f) := by
  ext u
  simp only [mem_dotOrth, Submodule.mem_map, Submodule.mem_comap]
  constructor
  · intro hu v hv
    rw [dotProduct_comm, ← dotProduct_apply_eq_linTranspose, dotProduct_comm]
    exact hu (f v) ⟨v, hv, rfl⟩
  · rintro hu _ ⟨v, hv, rfl⟩
    rw [dotProduct_comm, dotProduct_apply_eq_linTranspose, dotProduct_comm]
    exact hu v hv

lemma dotOrth_comap {P Q : Type*} [Fintype P] [Fintype Q]
    (f : (Q → K) →ₗ[K] (P → K)) (T : Submodule K (P → K)) :
    dotOrth (T.comap f) = (dotOrth T).map (linTranspose f) := by
  have h : T.comap f = dotOrth ((dotOrth T).map (linTranspose f)) := by
    rw [dotOrth_map, linTranspose_linTranspose, dotOrth_dotOrth]
  rw [h, dotOrth_dotOrth]

lemma dotOrth_ker {P Q : Type*} [Fintype P] [Fintype Q] (f : (Q → K) →ₗ[K] (P → K)) :
    dotOrth (LinearMap.ker f) = LinearMap.range (linTranspose f) := by
  have h := dotOrth_comap f ⊥
  rw [dotOrth_bot, Submodule.map_top] at h
  exact h

lemma dotOrth_range {P Q : Type*} [Fintype P] [Fintype Q] (f : (Q → K) →ₗ[K] (P → K)) :
    dotOrth (LinearMap.range f) = LinearMap.ker (linTranspose f) := by
  have h := dotOrth_map f ⊤
  rw [Submodule.map_top, dotOrth_top] at h
  exact h

/-- Zero-block score `p + q - dim U - dim V`. -/
noncomputable def zeroBlockScore {P Q : Type*} [Fintype P] [Fintype Q]
    (U : Submodule K (P → K)) (V : Submodule K (Q → K)) : ℕ :=
  Fintype.card P + Fintype.card Q - Module.finrank K U - Module.finrank K V

/-- **Theorem 1.1(1) — Exact Zero-Block Equivalence:**
Over every field `K` (including `char K = 2`), `ncRank L` equals the minimum zero-block score
`p + q - dim U - dim V` over all pairs `(U, V)` with `L · V ≤ U⊥`. -/
theorem ncRank_eq_zeroBlock_min {P Q : Type*} [Fintype P] [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) :
    ncRank L = sInf { z : ℕ | ∃ (U : Submodule K (P → K)) (V : Submodule K (Q → K)),
      spaceImg L V ≤ dotOrth U ∧ z = zeroBlockScore U V } := by
  let S : Set ℕ := { z : ℕ | ∃ (U : Submodule K (P → K)) (V : Submodule K (Q → K)),
    spaceImg L V ≤ dotOrth U ∧ z = zeroBlockScore U V }
  have hS_ne : S.Nonempty := by
    refine ⟨zeroBlockScore (dotOrth (spaceImg L ⊥)) ⊥, dotOrth (spaceImg L ⊥), ⊥, ?_, rfl⟩
    rw [dotOrth_dotOrth]
  apply le_antisymm
  · refine le_csInf hS_ne ?_
    rintro z ⟨U, V, hUV, rfl⟩
    have hU_le : U ≤ dotOrth (spaceImg L V) := by
      calc U = dotOrth (dotOrth U) := (dotOrth_dotOrth U).symm
        _ ≤ dotOrth (spaceImg L V) := dotOrth_anti hUV
    have hfinU : Module.finrank K U ≤ Module.finrank K (dotOrth (spaceImg L V)) :=
      Submodule.finrank_mono hU_le
    have h_orth := dotOrth_finrank_add (spaceImg L V)
    have hV_le : Module.finrank K V ≤ Fintype.card Q := by
      simpa [Module.finrank_pi] using Submodule.finrank_le V
    have hU_card : Module.finrank K U ≤ Fintype.card P := by
      simpa [Module.finrank_pi] using Submodule.finrank_le U
    calc ncRank L ≤ shrunkScore L V := ncRank_le_shrunkScore L V
      _ ≤ zeroBlockScore U V := by
        unfold shrunkScore zeroBlockScore
        rw [Module.finrank_pi]
        omega
  · obtain ⟨V, hV⟩ := exists_optimalShrunk L
    have hmem : shrunkScore L V ∈ S := by
      refine ⟨dotOrth (spaceImg L V), V, by rw [dotOrth_dotOrth], ?_⟩
      have h_orth := dotOrth_finrank_add (spaceImg L V)
      have hV_le : Module.finrank K V ≤ Fintype.card Q := by
        simpa [Module.finrank_pi] using Submodule.finrank_le V
      unfold shrunkScore zeroBlockScore
      rw [Module.finrank_pi]
      omega
    rw [← hV]
    exact Nat.sInf_le hmem

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.ncRank_eq_zeroBlock_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ncRank_eq_zeroBlock_min

/-- **Theorem 1.1(2) — Exact Transpose Invariance:**
Over every field `K` (including `char K = 2`), `ncRank (Lᵀ) = ncRank L`. -/
theorem ncRank_transpose {P Q : Type*} [Fintype P] [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) :
    ncRank (transposeSpace L) = ncRank L := by
  rw [ncRank_eq_zeroBlock_min, ncRank_eq_zeroBlock_min]
  congr 1
  ext z
  constructor
  · rintro ⟨V, U, hVU, rfl⟩
    refine ⟨U, V, ?_, ?_⟩
    · refine iSup₂_le fun f hf => ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_dotOrth]
      intro u hu
      rw [dotProduct_apply_eq_linTranspose]
      have hmem : linTranspose f u ∈ spaceImg (transposeSpace L) U :=
        mem_spaceImg_of_mem (mem_transposeSpace_iff.mpr (by rwa [linTranspose_linTranspose])) hu
      rw [dotProduct_comm]
      exact hVU hmem v hv
    · unfold zeroBlockScore
      have hU : Module.finrank K U ≤ Fintype.card P := by
        simpa [Module.finrank_pi] using Submodule.finrank_le U
      have hV : Module.finrank K V ≤ Fintype.card Q := by
        simpa [Module.finrank_pi] using Submodule.finrank_le V
      omega
  · rintro ⟨U, V, hUV, rfl⟩
    refine ⟨V, U, ?_, ?_⟩
    · refine iSup₂_le fun g hg => ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_dotOrth]
      intro v hv
      have hf : linTranspose g ∈ L := mem_transposeSpace_iff.mp hg
      have hmem : linTranspose g v ∈ spaceImg L V := mem_spaceImg_of_mem hf hv
      have hdot := hUV hmem u hu
      rw [dotProduct_apply_eq_linTranspose, linTranspose_linTranspose] at hdot
      rw [dotProduct_comm]
      exact hdot
    · unfold zeroBlockScore
      have hU : Module.finrank K U ≤ Fintype.card P := by
        simpa [Module.finrank_pi] using Submodule.finrank_le U
      have hV : Module.finrank K V ≤ Fintype.card Q := by
        simpa [Module.finrank_pi] using Submodule.finrank_le V
      omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.ncRank_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ncRank_transpose

/-! ### Blowup Upper Bound & Exact Blowup Multiplicativity -/

/-- Tensor-lifted subspace `V̂ = { f : Q × D → K | ∀ d, f(·, d) ∈ V } ≃ (D → V)`. -/
def liftSub {Q D : Type*} (V : Submodule K (Q → K)) : Submodule K (Q × D → K) where
  carrier := { f | ∀ d : D, (fun q => f (q, d)) ∈ V }
  zero_mem' _ := V.zero_mem
  add_mem' h₁ h₂ d := V.add_mem (h₁ d) (h₂ d)
  smul_mem' c _ h d := V.smul_mem c (h d)

/-- Canonical linear equivalence `liftSub V ≃ₗ[K] (D → V)`. -/
def liftSubEquiv {Q D : Type*} (V : Submodule K (Q → K)) :
    liftSub (D := D) V ≃ₗ[K] (D → V) where
  toFun f d := ⟨fun q => f.val (q, d), f.2 d⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun x => (g x.2).val x.1, fun d => (g d).2⟩
  left_inv f := by ext ⟨q, d⟩; rfl
  right_inv g := by ext d q; rfl

lemma finrank_liftSub {Q D : Type*} [Finite Q] [Fintype D] (V : Submodule K (Q → K)) :
    Module.finrank K (liftSub (D := D) V) = Fintype.card D * Module.finrank K V := by
  rw [(liftSubEquiv V).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

/-- **Theorem 1.2(1) — Universal Blowup Rank Bound (6-Line Tensor Lift):**
Over every field `K`, for any tuple `A : ι → Matrix P Q K` and any `X : ι → Matrix D D K`,
`rank(∑ i, A i ⊗ₖ X i) ≤ |D| · ncRank(matSpan A)`. -/
theorem blowup_rank_le_mul_ncRank {ι P Q D : Type*} [Fintype ι] [Finite P] [Fintype Q] [Fintype D]
    (A : ι → Matrix P Q K) (X : ι → Matrix D D K) :
    (blowupMat A X).rank ≤ Fintype.card D * ncRank (matSpan A) := by
  obtain ⟨V, hV⟩ := exists_optimalShrunk (matSpan A)
  let Vhat : Submodule K (Q × D → K) := liftSub V
  let What : Submodule K (P × D → K) := liftSub (spaceImg (matSpan A) V)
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
          = ∑ d₂ : D, ∑ i : ι, ∑ q : Q, A i p q * X i d₁ d₂ * f (q, d₂) := by
            refine Finset.sum_congr rfl fun d₂ _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ d₂ : D, ∑ q : Q, A i p q * X i d₁ d₂ * f (q, d₂) := Finset.sum_comm
        _ = ∑ i : ι, ∑ d₂ : D, X i d₁ d₂ * ∑ q : Q, A i p q * f (q, d₂) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
    change (fun p => (T f) (p, d₁)) ∈ spaceImg (matSpan A) V
    rw [hvec]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun d₂ _ => Submodule.smul_mem _ _ ?_
    have hmemA : (A i).mulVecLin ∈ matSpan A := Submodule.subset_span ⟨i, rfl⟩
    exact mem_spaceImg_of_mem hmemA (hf d₂)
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
    · rintro ⟨⟨_, x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨T x, x, rfl⟩, rfl⟩
  have hker2_le : Module.finrank K (LinearMap.ker (π.domRestrict R)) ≤
      Fintype.card D * Module.finrank K (spaceImg (matSpan A) V) := by
    rw [← finrank_liftSub (D := D) (spaceImg (matSpan A) V)]
    let incl : LinearMap.ker (π.domRestrict R) →ₗ[K] What :=
      { toFun := fun y =>
          ⟨y.val.val, by
            have hy := y.2
            rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hy
            exact (Submodule.Quotient.mk_eq_zero What).mp hy⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := incl) fun x y hxy => ?_
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z => z.val) hxy
  have hV_le_q : Module.finrank K V ≤ Fintype.card Q := by
    simpa [Module.finrank_pi] using Submodule.finrank_le V
  rw [← hV]
  unfold shrunkScore
  rw [Module.finrank_pi, mul_add, Nat.mul_sub]
  change Module.finrank K R ≤ _
  rw [hdom] at hrn1
  rw [hrange_eq] at hrn2
  omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.blowup_rank_le_mul_ncRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blowup_rank_le_mul_ncRank

/-- The `d`-blowup operator space `L ⊗ M_d(K) ≤ Hom_K(K^{Q × D}, K^{P × D})`,
spanned by `(A ⊗ₖ E_{a,b})` for `A ∈ L` and `a, b ∈ D`. -/
noncomputable def blowupSpace {P Q : Type*} [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) (D : Type*) [Fintype D] :
    Submodule K ((Q × D → K) →ₗ[K] (P × D → K)) :=
  open scoped Classical in
  Submodule.span K { g | ∃ (f : (Q → K) →ₗ[K] (P → K)) (_ : f ∈ L) (a b : D),
    g = ((LinearMap.toMatrix' f) ⊗ₖ Matrix.single a b (1 : K)).mulVecLin }

/-- **Theorem 1.3 — Exact Blowup Multiplicativity:**
Over every field `K` and every finite `D`, `ncRank (L ⊗ M_D(K)) = |D| · ncRank L`. -/
theorem ncRank_blowup_eq_mul {P Q : Type*} [Finite P] [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) (D : Type*) [Fintype D] :
    ncRank (blowupSpace L D) = Fintype.card D * ncRank L := by
  classical
  have hsingle_apply : ∀ (f : (Q → K) →ₗ[K] (P → K)) (a b d₁ : D) (x : Q × D → K) (p : P),
      (((LinearMap.toMatrix' f) ⊗ₖ Matrix.single a b (1 : K)) *ᵥ x) (p, d₁) =
        if d₁ = a then f (fun q => x (q, b)) p else 0 := by
    intro f a b d₁ x p
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]
    by_cases hda : d₁ = a
    · subst hda
      simp only [↓reduceIte]
      have hsum : (∑ q : Q, ∑ d₂ : D,
          LinearMap.toMatrix' f p q * Matrix.single d₁ b (1 : K) d₁ d₂ * x (q, d₂)) =
          ∑ q : Q, LinearMap.toMatrix' f p q * x (q, b) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro d₂ _ hd₂
          simp [Ne.symm hd₂]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      rw [hsum]
      have hf' : f = (LinearMap.toMatrix' f).mulVecLin := (Matrix.toLin'_toMatrix' f).symm
      conv_rhs => rw [hf']
      simp [Matrix.mulVec, dotProduct]
    · simp only [hda, ↓reduceIte]
      refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun d₂ _ => ?_
      have h0 : Matrix.single a b (1 : K) d₁ d₂ = 0 := by
        simp [Ne.symm hda]
      simp [h0]
  apply le_antisymm
  · obtain ⟨V, hV⟩ := exists_optimalShrunk L
    have himg : spaceImg (blowupSpace L D) (liftSub (D := D) V) ≤
        liftSub (D := D) (spaceImg L V) := by
      rw [blowupSpace, spaceImg_span]
      refine iSup₂_le ?_
      rintro g ⟨f, hf, a, b, rfl⟩
      rintro _ ⟨x, hx, rfl⟩ d₁
      have hvec : (fun p => (((LinearMap.toMatrix' f) ⊗ₖ Matrix.single a b (1 : K)) *ᵥ x) (p, d₁)) =
          if d₁ = a then f (fun q => x (q, b)) else 0 := by
        ext p
        rw [hsingle_apply]
        split_ifs <;> rfl
      change (fun p => (((LinearMap.toMatrix' f) ⊗ₖ Matrix.single a b (1 : K)) *ᵥ x) (p, d₁)) ∈
        spaceImg L V
      rw [hvec]
      split_ifs
      · exact mem_spaceImg_of_mem hf (hx b)
      · exact (spaceImg L V).zero_mem
    have hV_le : Module.finrank K V ≤ Fintype.card Q := by
      simpa [Module.finrank_pi] using Submodule.finrank_le V
    calc ncRank (blowupSpace L D)
        ≤ shrunkScore (blowupSpace L D) (liftSub (D := D) V) :=
          ncRank_le_shrunkScore _ _
      _ ≤ Fintype.card D * shrunkScore L V := by
          unfold shrunkScore
          have hdom : Module.finrank K (Q × D → K) = Fintype.card D * Fintype.card Q := by
            rw [Module.finrank_pi, Fintype.card_prod, mul_comm]
          have h1 := Submodule.finrank_mono himg
          rw [finrank_liftSub (D := D) (spaceImg L V)] at h1
          rw [finrank_liftSub (D := D) V, hdom, Module.finrank_pi, mul_add, Nat.mul_sub]
          omega
      _ = Fintype.card D * ncRank L := by rw [hV]
  · obtain ⟨Vtilde, hVt⟩ := exists_optimalShrunk (blowupSpace L D)
    rw [← hVt]
    let sliceProj : D → ((Q × D → K) →ₗ[K] (Q → K)) := fun b =>
      { toFun := fun x q => x (q, b)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let Vsum : Submodule K (Q → K) := ⨆ b : D, Vtilde.map (sliceProj b)
    have hVtilde_le : Vtilde ≤ liftSub (D := D) Vsum := by
      intro x hx b
      exact Submodule.mem_iSup_of_mem b ⟨x, hx, rfl⟩
    have hfin_le : Module.finrank K Vtilde ≤ Fintype.card D * Module.finrank K Vsum := by
      rw [← finrank_liftSub (D := D) Vsum]
      exact Submodule.finrank_mono hVtilde_le
    have hlift_img : liftSub (D := D) (spaceImg L Vsum) ≤ spaceImg (blowupSpace L D) Vtilde := by
      intro y hy
      have hdecomp : y = ∑ a : D, (fun x : P × D => if x.2 = a then y (x.1, a) else 0) := by
        ext ⟨p, d⟩
        simp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun a _ => ?_
      let insA : (P → K) →ₗ[K] (P × D → K) :=
        { toFun := fun w x => if x.2 = a then w x.1 else 0
          map_add' := fun _ _ => by ext ⟨p, d⟩; dsimp; split_ifs <;> simp
          map_smul' := fun _ _ => by ext ⟨p, d⟩; dsimp; split_ifs <;> simp }
      change insA (fun p => y (p, a)) ∈ spaceImg (blowupSpace L D) Vtilde
      have hsub : spaceImg L Vsum ≤ (spaceImg (blowupSpace L D) Vtilde).comap insA := by
        refine iSup₂_le fun f hf => ?_
        rw [Submodule.map_le_iff_le_comap]
        refine iSup_le fun b => ?_
        rintro _ ⟨x, hx, rfl⟩
        change insA (f (sliceProj b x)) ∈ spaceImg (blowupSpace L D) Vtilde
        have hgen : ((LinearMap.toMatrix' f) ⊗ₖ Matrix.single a b (1 : K)).mulVecLin ∈
            blowupSpace L D :=
          Submodule.subset_span ⟨f, hf, a, b, rfl⟩
        have heq : (((LinearMap.toMatrix' f) ⊗ₖ Matrix.single a b (1 : K)) *ᵥ x) =
            insA (f (sliceProj b x)) := by
          ext ⟨p, d₁⟩
          exact hsingle_apply f a b d₁ x p
        rw [← heq]
        exact mem_spaceImg_of_mem hgen hx
      exact hsub (hy a)
    have hfin_img : Fintype.card D * Module.finrank K (spaceImg L Vsum) ≤
        Module.finrank K (spaceImg (blowupSpace L D) Vtilde) := by
      rw [← finrank_liftSub (D := D) (spaceImg L Vsum)]
      exact Submodule.finrank_mono hlift_img
    have hVsum_le : Module.finrank K Vsum ≤ Fintype.card Q := by
      simpa [Module.finrank_pi] using Submodule.finrank_le Vsum
    have hdom : Module.finrank K (Q × D → K) = Fintype.card D * Fintype.card Q := by
      rw [Module.finrank_pi, Fintype.card_prod, mul_comm]
    calc Fintype.card D * ncRank L
        ≤ Fintype.card D * shrunkScore L Vsum :=
          Nat.mul_le_mul_left _ (ncRank_le_shrunkScore L Vsum)
      _ ≤ shrunkScore (blowupSpace L D) Vtilde := by
          unfold shrunkScore
          rw [hdom, Module.finrank_pi, mul_add, Nat.mul_sub]
          omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.ncRank_blowup_eq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ncRank_blowup_eq_mul

end MatrixSpaces

/-! ### Characteristic-Free `L_skew3` Block-Commutator Identity & `rk₁ < ncRank` Separation -/

section SkewSeparation

/-- Standard basis of `3 × 3` skew-symmetric matrices `L_skew3 = span(E₁₂-E₂₁, E₁₃-E₃₁, E₂₃-E₃₂)`
over any ring `R`. -/
def skew3Gen (R : Type*) [Ring R] : Fin 3 → Matrix (Fin 3) (Fin 3) R
  | 0 => !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  | 1 => !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  | 2 => !![0, 0, 0; 0, 0, 1; 0, -1, 0]

private lemma det_symplectic_block {R : Type*} [CommRing R] {D : Type*} [Fintype D]
    [DecidableEq D] :
    (Matrix.fromBlocks (0 : Matrix D D R) (1 : Matrix D D R) (-1) 0).det = 1 := by
  let L : Matrix (D ⊕ D) (D ⊕ D) R :=
    Matrix.fromBlocks (1 : Matrix D D R) (0 : Matrix D D R) (-1 : Matrix D D R) (1 : Matrix D D R)
  let U : Matrix (D ⊕ D) (D ⊕ D) R :=
    Matrix.fromBlocks (1 : Matrix D D R) (1 : Matrix D D R) (0 : Matrix D D R) (1 : Matrix D D R)
  have hfac : Matrix.fromBlocks (0 : Matrix D D R) (1 : Matrix D D R) (-1) 0 = L * (U * L) := by
    simp [L, U, Matrix.fromBlocks_multiply]
  rw [hfac, Matrix.det_mul, Matrix.det_mul]
  have hL : L.det = 1 := by simp [L]
  have hU : U.det = 1 := by simp [U]
  rw [hL, hU]
  ring

/-- **Theorem 1.4(1a) — Exact Block-Commutator Determinant Identity (Over Any `CommRing`):**
For every commutative ring `R`, every finite index type `D`, and all `X₂, X₃ : Matrix D D R`,
`det(A₁ ⊗ I_D + A₂ ⊗ X₂ + A₃ ⊗ X₃) = det(X₃ * X₂ - X₂ * X₃)`. -/
theorem skew3_det_block_commutator {R : Type*} [CommRing R]
    {D : Type*} [Fintype D] [DecidableEq D] (X₂ X₃ : Matrix D D R) :
    (blowupMat (skew3Gen R) ![1, X₂, X₃]).det = (X₃ * X₂ - X₂ * X₃).det := by
  let e : (D ⊕ D) ⊕ D ≃ Fin 3 × D :=
    { toFun := fun s => match s with
        | Sum.inl (Sum.inl d) => (0, d)
        | Sum.inl (Sum.inr d) => (1, d)
        | Sum.inr d => (2, d)
      invFun := fun ⟨i, d⟩ => match i with
        | ⟨0, _⟩ => Sum.inl (Sum.inl d)
        | ⟨1, _⟩ => Sum.inl (Sum.inr d)
        | ⟨2, _⟩ => Sum.inr d
      left_inv := fun s => by rcases s with (d | d) | d <;> rfl
      right_inv := fun ⟨i, d⟩ => by fin_cases i <;> rfl }
  let B : Matrix ((D ⊕ D) ⊕ D) ((D ⊕ D) ⊕ D) R :=
    (blowupMat (skew3Gen R) ![1, X₂, X₃]).submatrix e e
  have hdet_eq : (blowupMat (skew3Gen R) ![1, X₂, X₃]).det = B.det :=
    (Matrix.det_submatrix_equiv_self e _).symm
  let topR : Matrix (D ⊕ D) D R := Matrix.of fun s j => match s with
    | Sum.inl i => X₂ i j
    | Sum.inr i => X₃ i j
  let botL : Matrix D (D ⊕ D) R := Matrix.of fun i s => match s with
    | Sum.inl j => -X₂ i j
    | Sum.inr j => -X₃ i j
  have hneg_ite : ∀ (p : Prop) [Decidable p],
      (if p then (-1 : R) else 0) = -(if p then (1 : R) else 0) := fun p _ => by
    split_ifs <;> simp
  have hB : B = Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix D D R) (1 : Matrix D D R) (-1) 0) topR botL 0 := by
    ext r c
    rcases r with (i | i) | i <;> rcases c with (j | j) | j <;>
      simp [B, e, blowupMat, Fin.sum_univ_three, skew3Gen, topR, botL, Matrix.fromBlocks,
        Matrix.one_apply, hneg_ite]
  let L₂₁ : Matrix D (D ⊕ D) R := Matrix.of fun i s => match s with
    | Sum.inl j => X₃ i j
    | Sum.inr j => -X₂ i j
  let U : Matrix ((D ⊕ D) ⊕ D) ((D ⊕ D) ⊕ D) R :=
    Matrix.fromBlocks (1 : Matrix (D ⊕ D) (D ⊕ D) R) 0 L₂₁ (1 : Matrix D D R)
  have hU_det : U.det = 1 := by
    simp [U]
  have hUB : U * B = Matrix.fromBlocks
      (Matrix.fromBlocks (0 : Matrix D D R) (1 : Matrix D D R) (-1) 0) topR 0
      (X₃ * X₂ - X₂ * X₃) := by
    rw [hB]
    simp only [U, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      Matrix.mul_zero]
    congr 1
    · ext i s
      rcases s with j | j <;>
        simp [L₂₁, botL, Matrix.mul_apply, Matrix.fromBlocks, Matrix.one_apply,
          Fintype.sum_sum_type]
    · ext i j
      simp [L₂₁, topR, Matrix.mul_apply, Fintype.sum_sum_type, sub_eq_add_neg]
  have hdet_mul := Matrix.det_mul U B
  rw [hU_det, one_mul, hUB, Matrix.det_fromBlocks_zero₂₁, det_symplectic_block, one_mul] at hdet_mul
  rw [hdet_eq, ← hdet_mul]

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.skew3_det_block_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms skew3_det_block_commutator

/-- **Theorem 1.4(1b) — Characteristic-Free `rk₁ < ncRank` Separation on `L_skew3`:**
Over **every** field `K` (including `char K = 2`!), `L_skew3` satisfies:
`commRank = 2 < 3 = ncRank`, witnessed at blowup size `d = 2` by `X = ![I₂, E₁₂, E₂₁]`
with exact rank `6 = 2 · 3`. -/
theorem skew3_commRank_lt_ncRank_charFree (K : Type*) [Field K] :
    commRank (matSpan (skew3Gen K)) = 2 ∧
    ncRank (matSpan (skew3Gen K)) = 3 ∧
    commRank (matSpan (skew3Gen K)) < ncRank (matSpan (skew3Gen K)) ∧
    ∃ X : Fin 3 → Matrix (Fin 2) (Fin 2) K,
      (blowupMat (skew3Gen K) X).rank = 6 := by
  have hrk1_le : ∀ f ∈ matSpan (skew3Gen K), Module.finrank K (LinearMap.range f) ≤ 2 := by
    intro f hf
    rw [matSpan, Submodule.mem_span_range_iff_exists_fun] at hf
    rcases hf with ⟨c, rfl⟩
    let M : Matrix (Fin 3) (Fin 3) K := ∑ i : Fin 3, c i • skew3Gen K i
    have hlin : (∑ i : Fin 3, c i • (skew3Gen K i).mulVecLin) = M.mulVecLin := by
      ext v r
      simp [M, Fin.sum_univ_three]
    rw [hlin]
    by_cases hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0
    · have hM0 : M = 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [M, Fin.sum_univ_three, skew3Gen, hc.1, hc.2.1, hc.2.2]
      rw [hM0, Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le 2
    · let v : Fin 3 → K := ![c 2, -c 1, c 0]
      have hv_ne : v ≠ 0 := by
        intro hv
        apply hc
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        have h2 := congrFun hv 2
        simp only [v, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at h0 h1 h2
        exact ⟨h2, neg_eq_zero.mp h1, h0⟩
      have hv_ker : v ∈ LinearMap.ker M.mulVecLin := by
        rw [LinearMap.mem_ker]
        ext i
        fin_cases i <;>
          simp [M, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, skew3Gen] <;> ring
      have hker_pos : 1 ≤ Module.finrank K (LinearMap.ker M.mulVecLin) := by
        have hsp : Submodule.span K ({v} : Set (Fin 3 → K)) ≤ LinearMap.ker M.mulVecLin :=
          Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_ker)
        have h1 : Module.finrank K (Submodule.span K ({v} : Set (Fin 3 → K))) = 1 :=
          finrank_span_singleton hv_ne
        linarith [Submodule.finrank_mono hsp]
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      omega
  have hrk1_ge : 2 ≤ commRank (matSpan (skew3Gen K)) := by
    have hmem : (skew3Gen K 0).mulVecLin ∈ matSpan (skew3Gen K) :=
      Submodule.subset_span ⟨0, rfl⟩
    have hrk0 : Module.finrank K (LinearMap.range (skew3Gen K 0).mulVecLin) = 2 := by
      have hker : LinearMap.ker (skew3Gen K 0).mulVecLin =
          Submodule.span K ({(![0, 0, 1] : Fin 3 → K)} : Set (Fin 3 → K)) := by
        ext v
        rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
        constructor
        · intro hv
          refine ⟨v 2, ?_⟩
          have h0 := congrFun hv 0
          have h1 := congrFun hv 1
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            skew3Gen, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at h0 h1
          have hv0 : v 0 = 0 := neg_eq_zero.mp (by simpa using h1)
          have hv1 : v 1 = 0 := by simpa using h0
          ext i
          fin_cases i
          · simp [hv0]
          · simp [hv1]
          · simp
        · rintro ⟨a, rfl⟩
          ext i
          fin_cases i <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, skew3Gen]
      have hrn := LinearMap.finrank_range_add_finrank_ker (skew3Gen K 0).mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin, hker,
        finrank_span_singleton (by intro h; have := congrFun h 2; simp at this)] at hrn
      omega
    rw [← hrk0]
    exact le_commRank_of_mem hmem
  have hcomm : commRank (matSpan (skew3Gen K)) = 2 :=
    le_antisymm (commRank_le_of_forall hrk1_le) hrk1_ge
  let E₁₂ : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0]
  let E₂₁ : Matrix (Fin 2) (Fin 2) K := !![0, 0; 1, 0]
  let Xw : Fin 3 → Matrix (Fin 2) (Fin 2) K := ![1, E₁₂, E₂₁]
  have hdet : (blowupMat (skew3Gen K) Xw).det = -1 := by
    rw [skew3_det_block_commutator]
    have hcomm_mat : E₂₁ * E₁₂ - E₁₂ * E₂₁ = !![(-1 : K), 0; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E₁₂, E₂₁]
    rw [hcomm_mat, Matrix.det_fin_two]
    simp
  have hrank6 : (blowupMat (skew3Gen K) Xw).rank = 6 := by
    have hdet_ne : (blowupMat (skew3Gen K) Xw).det ≠ 0 := by
      rw [hdet]
      exact neg_ne_zero.mpr one_ne_zero
    have hunit : IsUnit (blowupMat (skew3Gen K) Xw) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    obtain ⟨Binv, hBinv⟩ := hunit.exists_right_inv
    have hsurj : Function.Surjective (blowupMat (skew3Gen K) Xw).mulVecLin := fun y =>
      ⟨Binv *ᵥ y, by simp [Matrix.mulVec_mulVec, hBinv]⟩
    unfold Matrix.rank
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hnc_le : ncRank (matSpan (skew3Gen K)) ≤ 3 := by
    simpa [Module.finrank_pi] using ncRank_le_finrank_cod (matSpan (skew3Gen K))
  have hnc_ge : 3 ≤ ncRank (matSpan (skew3Gen K)) := by
    have hbl := blowup_rank_le_mul_ncRank (skew3Gen K) Xw
    rw [hrank6, Fintype.card_fin] at hbl
    omega
  have hnc : ncRank (matSpan (skew3Gen K)) = 3 := le_antisymm hnc_le hnc_ge
  exact ⟨hcomm, hnc, by omega, Xw, hrank6⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.skew3_commRank_lt_ncRank_charFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms skew3_commRank_lt_ncRank_charFree

end SkewSeparation

/-! ### Modular Shrunk-Subspace Lattice & Unique Extrema `V_min`, `V_max` -/

section ModularLattice

variable {K : Type*} [Field K]
variable {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {F : Type*} [AddCommGroup F] [Module K F] [FiniteDimensional K F]

/-- **Theorem 1.5 — Submodularity, Modular Optimal Lattice, Exact Image Intersection, & Extrema:**
Over **every** field `K` (finite or infinite):
1. `shrunkScore L` is submodular: `f_L(V₁ ⊔ V₂) + f_L(V₁ ⊓ V₂) ≤ f_L(V₁) + f_L(V₂)`.
2. `OptimalShrunk L` is closed under `⊔` and `⊓` (hence a modular sublattice of `Submodule K E`),
   and for all `V₁, V₂ ∈ OptimalShrunk L`, `spaceImg L (V₁ ⊓ V₂) = spaceImg L V₁ ⊓ spaceImg L V₂`.
3. `OptimalShrunk L` contains a unique minimum `V_min` and a unique maximum `V_max`. -/
theorem shrunkLattice_submodular_and_unique_extrema (L : Submodule K (E →ₗ[K] F)) :
    (∀ V₁ V₂ : Submodule K E,
      shrunkScore L (V₁ ⊔ V₂) + shrunkScore L (V₁ ⊓ V₂) ≤
        shrunkScore L V₁ + shrunkScore L V₂) ∧
    (∀ V₁ ∈ OptimalShrunk L, ∀ V₂ ∈ OptimalShrunk L,
      V₁ ⊔ V₂ ∈ OptimalShrunk L ∧
      V₁ ⊓ V₂ ∈ OptimalShrunk L ∧
      spaceImg L (V₁ ⊓ V₂) = spaceImg L V₁ ⊓ spaceImg L V₂) ∧
    (∃ Vmin ∈ OptimalShrunk L, ∀ V ∈ OptimalShrunk L, Vmin ≤ V) ∧
    (∃ Vmax ∈ OptimalShrunk L, ∀ V ∈ OptimalShrunk L, V ≤ Vmax) := by
  have hsubmod : ∀ V₁ V₂ : Submodule K E,
      shrunkScore L (V₁ ⊔ V₂) + shrunkScore L (V₁ ⊓ V₂) ≤
        shrunkScore L V₁ + shrunkScore L V₂ := by
    intro V₁ V₂
    have hV := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    have hW := Submodule.finrank_sup_add_finrank_inf_eq (spaceImg L V₁) (spaceImg L V₂)
    have hinf := Submodule.finrank_mono (spaceImg_inf_le L V₁ V₂)
    have hle1 : Module.finrank K V₁ ≤ Module.finrank K E := Submodule.finrank_le V₁
    have hle2 : Module.finrank K V₂ ≤ Module.finrank K E := Submodule.finrank_le V₂
    have hlesup : Module.finrank K ↥(V₁ ⊔ V₂) ≤ Module.finrank K E := Submodule.finrank_le _
    have hleinf : Module.finrank K ↥(V₁ ⊓ V₂) ≤ Module.finrank K E := Submodule.finrank_le _
    unfold shrunkScore
    rw [spaceImg_sup]
    omega
  have hclosed : ∀ V₁ ∈ OptimalShrunk L, ∀ V₂ ∈ OptimalShrunk L,
      V₁ ⊔ V₂ ∈ OptimalShrunk L ∧
      V₁ ⊓ V₂ ∈ OptimalShrunk L ∧
      spaceImg L (V₁ ⊓ V₂) = spaceImg L V₁ ⊓ spaceImg L V₂ := by
    intro V₁ h₁ V₂ h₂
    have hs := hsubmod V₁ V₂
    have hsup_ge := ncRank_le_shrunkScore L (V₁ ⊔ V₂)
    have hinf_ge := ncRank_le_shrunkScore L (V₁ ⊓ V₂)
    have hsup_eq : shrunkScore L (V₁ ⊔ V₂) = ncRank L := by
      change shrunkScore L V₁ = ncRank L at h₁
      change shrunkScore L V₂ = ncRank L at h₂
      omega
    have hinf_eq : shrunkScore L (V₁ ⊓ V₂) = ncRank L := by
      change shrunkScore L V₁ = ncRank L at h₁
      change shrunkScore L V₂ = ncRank L at h₂
      omega
    have himg_eq : spaceImg L (V₁ ⊓ V₂) = spaceImg L V₁ ⊓ spaceImg L V₂ := by
      apply Submodule.eq_of_le_of_finrank_eq (spaceImg_inf_le L V₁ V₂)
      have hV := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
      have hW := Submodule.finrank_sup_add_finrank_inf_eq (spaceImg L V₁) (spaceImg L V₂)
      have hle1 : Module.finrank K V₁ ≤ Module.finrank K E := Submodule.finrank_le V₁
      have hle2 : Module.finrank K V₂ ≤ Module.finrank K E := Submodule.finrank_le V₂
      have hlesup : Module.finrank K ↥(V₁ ⊔ V₂) ≤ Module.finrank K E := Submodule.finrank_le _
      have hleinf : Module.finrank K ↥(V₁ ⊓ V₂) ≤ Module.finrank K E := Submodule.finrank_le _
      have h1' : shrunkScore L V₁ = ncRank L := h₁
      have h2' : shrunkScore L V₂ = ncRank L := h₂
      unfold shrunkScore at h1' h2' hsup_eq hinf_eq
      rw [spaceImg_sup] at hsup_eq
      omega
    exact ⟨hsup_eq, hinf_eq, himg_eq⟩
  have hmin : ∃ Vmin ∈ OptimalShrunk L, ∀ V ∈ OptimalShrunk L, Vmin ≤ V := by
    let D : Set ℕ := { d | ∃ V ∈ OptimalShrunk L, Module.finrank K V = d }
    have hDne : D.Nonempty := by
      obtain ⟨V, hV⟩ := exists_optimalShrunk L
      exact ⟨Module.finrank K V, V, hV, rfl⟩
    obtain ⟨Vmin, hVmin_opt, hVmin_dim⟩ := Nat.sInf_mem hDne
    refine ⟨Vmin, hVmin_opt, fun V hV => ?_⟩
    have hinf_opt : Vmin ⊓ V ∈ OptimalShrunk L := (hclosed Vmin hVmin_opt V hV).2.1
    have hge : sInf D ≤ Module.finrank K ↥(Vmin ⊓ V) := Nat.sInf_le ⟨Vmin ⊓ V, hinf_opt, rfl⟩
    have hle : Module.finrank K ↥(Vmin ⊓ V) ≤ Module.finrank K Vmin :=
      Submodule.finrank_mono inf_le_left
    have heq : Vmin ⊓ V = Vmin :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
    exact inf_eq_left.mp heq
  have hmax : ∃ Vmax ∈ OptimalShrunk L, ∀ V ∈ OptimalShrunk L, V ≤ Vmax := by
    let D : Set ℕ := { d | ∃ V ∈ OptimalShrunk L, Module.finrank K E - Module.finrank K V = d }
    have hDne : D.Nonempty := by
      obtain ⟨V, hV⟩ := exists_optimalShrunk L
      exact ⟨Module.finrank K E - Module.finrank K V, V, hV, rfl⟩
    obtain ⟨Vmax, hVmax_opt, hVmax_dim⟩ := Nat.sInf_mem hDne
    refine ⟨Vmax, hVmax_opt, fun V hV => ?_⟩
    have hsup_opt : Vmax ⊔ V ∈ OptimalShrunk L := (hclosed Vmax hVmax_opt V hV).1
    have hge : sInf D ≤ Module.finrank K E - Module.finrank K ↥(Vmax ⊔ V) :=
      Nat.sInf_le ⟨Vmax ⊔ V, hsup_opt, rfl⟩
    have hle1 : Module.finrank K Vmax ≤ Module.finrank K ↥(Vmax ⊔ V) :=
      Submodule.finrank_mono le_sup_left
    have hle2 : Module.finrank K ↥(Vmax ⊔ V) ≤ Module.finrank K E := Submodule.finrank_le _
    have heq : Vmax = Vmax ⊔ V :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (by omega)
    exact sup_eq_left.mp heq.symm
  exact ⟨hsubmod, hclosed, hmin, hmax⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.shrunkLattice_submodular_and_unique_extrema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shrunkLattice_submodular_and_unique_extrema

end ModularLattice

/-! ## Section 2: First & Second Wong Sequences & Field-Free Blowup Augmentation -/

section WongSequences

variable {K : Type*} [Field K]

/-- **Second Wong Sequence** (ascending in `F`):
`W_0(A, L) = ⊥`, `W_{k+1}(A, L) = L · A⁻¹(W_k(A, L))`. -/
def secondWong {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (L : Submodule K (E →ₗ[K] F)) (A : E →ₗ[K] F) : ℕ → Submodule K F
  | 0 => ⊥
  | k + 1 => spaceImg L ((secondWong L A k).comap A)

/-- **First Wong Sequence** (descending in `E`):
`U_0(A, L) = ⊤`, `U_{k+1}(A, L) = ⨅ B ∈ L, B⁻¹(A(U_k(A, L)))`. -/
def firstWong {E F : Type*} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    (L : Submodule K (E →ₗ[K] F)) (A : E →ₗ[K] F) : ℕ → Submodule K E
  | 0 => ⊤
  | k + 1 => ⨅ B ∈ L, ((firstWong L A k).map A).comap B

/-- **Theorem 2.1(1) — Second Wong Sequence Monotonicity & Stabilization:**
Over every field `K`, `W_0 ≤ W_1 ≤ …` is monotone, persists once fixed, and stabilizes
in at most `dim F` steps: `∀ m ≥ dim F, W_m = W_{dim F}`. -/
theorem secondWong_stabilizes {E F : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F]
    (L : Submodule K (E →ₗ[K] F)) (A : E →ₗ[K] F) :
    Monotone (secondWong L A) ∧
    (∀ k, secondWong L A k = secondWong L A (k + 1) →
      ∀ m ≥ k, secondWong L A m = secondWong L A k) ∧
    (∀ m ≥ Module.finrank K F, secondWong L A m = secondWong L A (Module.finrank K F)) := by
  have hstep : ∀ k, secondWong L A k ≤ secondWong L A (k + 1) := by
    intro k
    induction k with
    | zero => exact bot_le
    | succ k ih =>
      exact spaceImg_mono (Submodule.comap_mono ih)
  have hmono : Monotone (secondWong L A) := monotone_nat_of_le_succ hstep
  have hfix : ∀ k, secondWong L A k = secondWong L A (k + 1) →
      ∀ m ≥ k, secondWong L A m = secondWong L A k := by
    intro k hk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      change spaceImg L ((secondWong L A (k + d)).comap A) = secondWong L A k
      rw [ih (Nat.le_add_right k d)]
      exact hk.symm
  have hstab_step : secondWong L A (Module.finrank K F) =
      secondWong L A (Module.finrank K F + 1) := by
    by_contra hne
    have hlt : ∀ j ≤ Module.finrank K F, secondWong L A j < secondWong L A (j + 1) := by
      intro j hj
      refine lt_of_le_of_ne (hstep j) fun heq => hne ?_
      have h1 := hfix j heq (Module.finrank K F) hj
      have h2 := hfix j heq (Module.finrank K F + 1) (Nat.le_succ_of_le hj)
      rw [h1, h2]
    have hdim : ∀ j ≤ Module.finrank K F + 1, j ≤ Module.finrank K (secondWong L A j) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hstrict := Submodule.finrank_lt_finrank_of_lt (hlt j (Nat.lt_succ_iff.mp hj))
        omega
    have hcontra := hdim (Module.finrank K F + 1) le_rfl
    have hle := Submodule.finrank_le (secondWong L A (Module.finrank K F + 1))
    omega
  exact ⟨hmono, hfix, hfix (Module.finrank K F) hstab_step⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.secondWong_stabilizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms secondWong_stabilizes

/-- **Theorem 2.1(2) — First Wong Sequence Antitonicity & Stabilization:**
Over every field `K`, `U_0 ≥ U_1 ≥ …` is antitone, persists once fixed, and stabilizes
in at most `dim E` steps: `∀ m ≥ dim E, U_m = U_{dim E}`. -/
theorem firstWong_stabilizes {E F : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup F] [Module K F]
    (L : Submodule K (E →ₗ[K] F)) (A : E →ₗ[K] F) :
    Antitone (firstWong L A) ∧
    (∀ k, firstWong L A k = firstWong L A (k + 1) →
      ∀ m ≥ k, firstWong L A m = firstWong L A k) ∧
    (∀ m ≥ Module.finrank K E, firstWong L A m = firstWong L A (Module.finrank K E)) := by
  have hstep : ∀ k, firstWong L A (k + 1) ≤ firstWong L A k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      refine le_iInf₂ fun B hB => ?_
      exact le_trans (iInf₂_le B hB) (Submodule.comap_mono (Submodule.map_mono ih))
  have hanti : Antitone (firstWong L A) := antitone_nat_of_succ_le hstep
  have hfix : ∀ k, firstWong L A k = firstWong L A (k + 1) →
      ∀ m ≥ k, firstWong L A m = firstWong L A k := by
    intro k hk m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      change (⨅ B ∈ L, ((firstWong L A (k + d)).map A).comap B) = firstWong L A k
      rw [ih (Nat.le_add_right k d)]
      exact hk.symm
  have hstab_step : firstWong L A (Module.finrank K E) =
      firstWong L A (Module.finrank K E + 1) := by
    by_contra hne
    have hlt : ∀ j ≤ Module.finrank K E, firstWong L A (j + 1) < firstWong L A j := by
      intro j hj
      refine lt_of_le_of_ne (hstep j) fun heq => hne ?_
      have h1 := hfix j heq.symm (Module.finrank K E) hj
      have h2 := hfix j heq.symm (Module.finrank K E + 1) (Nat.le_succ_of_le hj)
      rw [h1, h2]
    have hdim : ∀ j ≤ Module.finrank K E + 1,
        Module.finrank K (firstWong L A j) + j ≤ Module.finrank K E := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [firstWong, add_zero]
        exact Submodule.finrank_le ⊤
      | succ j ih =>
        intro hj
        have hprev := ih (Nat.le_of_succ_le hj)
        have hstrict := Submodule.finrank_lt_finrank_of_lt (hlt j (Nat.lt_succ_iff.mp hj))
        omega
    have hcontra := hdim (Module.finrank K E + 1) le_rfl
    omega
  exact ⟨hanti, hfix, hfix (Module.finrank K E) hstab_step⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.firstWong_stabilizes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms firstWong_stabilizes

/-- **Theorem 2.1(3) — Exact Orthogonal Duality Between First and Second Wong Sequences:**
Over every field `K` (including `char K = 2`), for every `k : ℕ`,
`(U_k(A, L))⊥ = W_k(Aᵀ, Lᵀ)`. -/
theorem firstWong_orth_eq_secondWong_transpose {P Q : Type*} [Fintype P] [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) (A : (Q → K) →ₗ[K] (P → K)) (k : ℕ) :
    dotOrth (firstWong L A k) = secondWong (transposeSpace L) (linTranspose A) k := by
  induction k with
  | zero =>
    exact dotOrth_top
  | succ k ih =>
    change dotOrth (⨅ B, ⨅ (_ : B ∈ L), ((firstWong L A k).map A).comap B) =
      spaceImg (transposeSpace L) ((secondWong (transposeSpace L) (linTranspose A) k).comap
        (linTranspose A))
    rw [dotOrth_iInf]
    simp_rw [dotOrth_iInf, dotOrth_comap, dotOrth_map, ih]
    let V : Submodule K (P → K) :=
      (secondWong (transposeSpace L) (linTranspose A) k).comap (linTranspose A)
    apply le_antisymm
    · refine iSup₂_le fun B hB => ?_
      have hmem : linTranspose B ∈ transposeSpace L :=
        mem_transposeSpace_iff.mpr (by rwa [linTranspose_linTranspose])
      exact le_iSup₂_of_le (linTranspose B) hmem le_rfl
    · refine iSup₂_le fun g hg => ?_
      have hB : linTranspose g ∈ L := mem_transposeSpace_iff.mp hg
      have hEq : V.map g = V.map (linTranspose (linTranspose g)) := by
        rw [linTranspose_linTranspose]
      rw [hEq]
      exact le_iSup₂_of_le (linTranspose g) hB le_rfl

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.firstWong_orth_eq_secondWong_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms firstWong_orth_eq_secondWong_transpose

private lemma ker_domRestrict_finrank_eq_of_le {E F : Type*} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F]
    {A : E →ₗ[K] F} {V : Submodule K E} (hker : LinearMap.ker A ≤ V) :
    Module.finrank K (LinearMap.ker (A.domRestrict V)) = Module.finrank K (LinearMap.ker A) := by
  let e : LinearMap.ker (A.domRestrict V) ≃ₗ[K] LinearMap.ker A :=
    { toFun := fun x => ⟨x.val.val, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun x => ⟨⟨x.val, hker x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.finrank_eq

/-- **Theorem 2.2 — IQS Four-Way Rank-Certificate Dichotomy & Canonical `V_min`/`V_max`:**
Over every field `K`, for `A ∈ L ≤ Hom_K(K^Q, K^P)` with `p = |P|`, `q = |Q|`:
1. `rank(A) = ncRank(L) ↔ W_p(A, L) ≤ im(A) ↔ ker(A) ≤ U_q(A, L) ↔ W_q(Aᵀ, Lᵀ) ≤ im(Aᵀ)`.
2. Whenever `rank(A) = ncRank(L)`, `A⁻¹(W_p(A, L))` is the unique minimum optimal shrunk subspace
   `V_min(L)` and `U_q(A, L)` is the unique maximum optimal shrunk subspace `V_max(L)`. -/
theorem wong_fourWay_dichotomy_and_extrema {P Q : Type*} [Fintype P] [Fintype Q]
    (L : Submodule K ((Q → K) →ₗ[K] (P → K))) (A : (Q → K) →ₗ[K] (P → K)) (hA : A ∈ L) :
    let p := Fintype.card P
    let q := Fintype.card Q
    (Module.finrank K (LinearMap.range A) = ncRank L ↔
      secondWong L A p ≤ LinearMap.range A) ∧
    (Module.finrank K (LinearMap.range A) = ncRank L ↔
      LinearMap.ker A ≤ firstWong L A q) ∧
    (Module.finrank K (LinearMap.range A) = ncRank L ↔
      secondWong (transposeSpace L) (linTranspose A) q ≤ LinearMap.range (linTranspose A)) ∧
    (Module.finrank K (LinearMap.range A) = ncRank L →
      ((secondWong L A p).comap A ∈ OptimalShrunk L ∧
        ∀ V ∈ OptimalShrunk L, (secondWong L A p).comap A ≤ V) ∧
      (firstWong L A q ∈ OptimalShrunk L ∧
        ∀ V ∈ OptimalShrunk L, V ≤ firstWong L A q)) := by
  intro p q
  have hp : Module.finrank K (P → K) = p := Module.finrank_pi K
  have hq : Module.finrank K (Q → K) = q := Module.finrank_pi K
  have hW_stab : secondWong L A (p + 1) = secondWong L A p := by
    have h := (secondWong_stabilizes L A).2.2 (p + 1) (by rw [hp]; omega)
    rwa [hp] at h
  have hU_stab : firstWong L A (q + 1) = firstWong L A q := by
    have h := (firstWong_stabilizes L A).2.2 (q + 1) (by rw [hq]; omega)
    rwa [hq] at h
  have hopt_char : Module.finrank K (LinearMap.range A) = ncRank L →
      ∀ V ∈ OptimalShrunk L, LinearMap.ker A ≤ V ∧ spaceImg L V = V.map A := by
    intro hrk V hV
    have hrn_all := LinearMap.finrank_range_add_finrank_ker A
    have hrn_res := LinearMap.finrank_range_add_finrank_ker (A.domRestrict V)
    have hrange_res : LinearMap.range (A.domRestrict V) = V.map A := by
      ext y; simp [Submodule.mem_map]
    have hker_eq_inf : Module.finrank K (LinearMap.ker (A.domRestrict V)) =
        Module.finrank K ↥(LinearMap.ker A ⊓ V) := by
      let e : LinearMap.ker (A.domRestrict V) ≃ₗ[K] ↥(LinearMap.ker A ⊓ V) :=
        { toFun := fun x => ⟨x.val.val, ⟨x.2, x.val.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun x => ⟨⟨x.val, x.2.2⟩, x.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hker_le : Module.finrank K ↥(LinearMap.ker A ⊓ V) ≤
        Module.finrank K (LinearMap.ker A) := Submodule.finrank_mono inf_le_left
    have hmap_sub : V.map A ≤ spaceImg L V := le_iSup₂_of_le A hA le_rfl
    have hmap_le : Module.finrank K (V.map A) ≤ Module.finrank K (spaceImg L V) :=
      Submodule.finrank_mono hmap_sub
    have hV_le : Module.finrank K V ≤ Module.finrank K (Q → K) := Submodule.finrank_le V
    have hsc : shrunkScore L V = Module.finrank K (LinearMap.range A) := by
      rw [hV, hrk]
    unfold shrunkScore at hsc
    rw [hrange_res, hker_eq_inf] at hrn_res
    have hker_fin_eq : Module.finrank K ↥(LinearMap.ker A ⊓ V) =
        Module.finrank K (LinearMap.ker A) := by omega
    have hmap_fin_eq : Module.finrank K (V.map A) = Module.finrank K (spaceImg L V) := by omega
    have hker_sub : LinearMap.ker A ≤ V := by
      have heq : LinearMap.ker A ⊓ V = LinearMap.ker A :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left hker_fin_eq
      exact inf_eq_left.mp heq
    have hmap_eq : spaceImg L V = V.map A :=
      (Submodule.eq_of_le_of_finrank_eq hmap_sub hmap_fin_eq).symm
    exact ⟨hker_sub, hmap_eq⟩
  have h1_to_bounds : Module.finrank K (LinearMap.range A) = ncRank L →
      ∀ V ∈ OptimalShrunk L,
        (secondWong L A p ≤ V.map A ∧ (secondWong L A p).comap A ≤ V) ∧
        V ≤ firstWong L A q := by
    intro hrk V hV
    obtain ⟨hkerV, himgV⟩ := hopt_char hrk V hV
    have hW_le : ∀ k, secondWong L A k ≤ V.map A := by
      intro k
      induction k with
      | zero => exact bot_le
      | succ k ih =>
        have hcom : (secondWong L A k).comap A ≤ V := by
          intro x hx
          have hAx : A x ∈ V.map A := ih hx
          rcases hAx with ⟨v, hv, hAv⟩
          have hdiff : x - v ∈ LinearMap.ker A := by
            rw [LinearMap.mem_ker, map_sub, hAv, sub_self]
          have hmem : v + (x - v) ∈ V := V.add_mem hv (hkerV hdiff)
          simpa using hmem
        calc secondWong L A (k + 1) = spaceImg L ((secondWong L A k).comap A) := rfl
          _ ≤ spaceImg L V := spaceImg_mono hcom
          _ = V.map A := himgV
    have hW_com : (secondWong L A p).comap A ≤ V := by
      intro x hx
      rcases hW_le p hx with ⟨v, hv, hAv⟩
      have hdiff : x - v ∈ LinearMap.ker A := by
        rw [LinearMap.mem_ker, map_sub, hAv, sub_self]
      simpa using V.add_mem hv (hkerV hdiff)
    have hU_ge : ∀ k, V ≤ firstWong L A k := by
      intro k
      induction k with
      | zero => exact le_top
      | succ k ih =>
        refine le_iInf₂ fun B hB => ?_
        rw [← Submodule.map_le_iff_le_comap]
        calc V.map B ≤ spaceImg L V := le_iSup₂_of_le B hB le_rfl
          _ = V.map A := himgV
          _ ≤ (firstWong L A k).map A := Submodule.map_mono ih
    exact ⟨⟨hW_le p, hW_com⟩, hU_ge q⟩
  have h2_to_1 : secondWong L A p ≤ LinearMap.range A →
      Module.finrank K (LinearMap.range A) = ncRank L ∧
      (secondWong L A p).comap A ∈ OptimalShrunk L := by
    intro hW_im
    let V := (secondWong L A p).comap A
    have himgV : spaceImg L V = secondWong L A p := hW_stab
    have hmapV : V.map A = secondWong L A p := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩; exact hx
      · intro w hw
        rcases hW_im hw with ⟨x, rfl⟩
        exact ⟨x, hw, rfl⟩
    have hkerV : LinearMap.ker A ≤ V := fun x hx => by
      change A x ∈ secondWong L A p
      rw [LinearMap.mem_ker.mp hx]
      exact (secondWong L A p).zero_mem
    have hrn_all := LinearMap.finrank_range_add_finrank_ker A
    have hrn_res := LinearMap.finrank_range_add_finrank_ker (A.domRestrict V)
    have hrange_res : LinearMap.range (A.domRestrict V) = V.map A := by
      ext y; simp [Submodule.mem_map]
    rw [hrange_res, hmapV, ker_domRestrict_finrank_eq_of_le hkerV] at hrn_res
    have hV_le : Module.finrank K V ≤ Module.finrank K (Q → K) := Submodule.finrank_le V
    have hsc : shrunkScore L V = Module.finrank K (LinearMap.range A) := by
      unfold shrunkScore
      rw [himgV]
      omega
    have hle1 := finrank_range_le_ncRank hA
    have hle2 := ncRank_le_shrunkScore L V
    have hrk : Module.finrank K (LinearMap.range A) = ncRank L := by omega
    exact ⟨hrk, hsc.trans hrk⟩
  have h3_to_1 : LinearMap.ker A ≤ firstWong L A q →
      Module.finrank K (LinearMap.range A) = ncRank L ∧
      firstWong L A q ∈ OptimalShrunk L := by
    intro hkerU
    let U := firstWong L A q
    have himgU : spaceImg L U = U.map A := by
      apply le_antisymm
      · refine iSup₂_le fun B hB => ?_
        rw [Submodule.map_le_iff_le_comap]
        intro x hx
        have hx' : x ∈ firstWong L A (q + 1) := by rwa [hU_stab]
        change x ∈ ⨅ B', ⨅ (_ : B' ∈ L), ((firstWong L A q).map A).comap B' at hx'
        rw [Submodule.mem_iInf] at hx'
        have hx'' := hx' B
        rw [Submodule.mem_iInf] at hx''
        exact hx'' hB
      · exact le_iSup₂_of_le A hA le_rfl
    have hrn_all := LinearMap.finrank_range_add_finrank_ker A
    have hrn_res := LinearMap.finrank_range_add_finrank_ker (A.domRestrict U)
    have hrange_res : LinearMap.range (A.domRestrict U) = U.map A := by
      ext y; simp [Submodule.mem_map]
    rw [hrange_res, ker_domRestrict_finrank_eq_of_le hkerU] at hrn_res
    have hU_le : Module.finrank K U ≤ Module.finrank K (Q → K) := Submodule.finrank_le U
    have hsc : shrunkScore L U = Module.finrank K (LinearMap.range A) := by
      unfold shrunkScore
      rw [himgU]
      omega
    have hle1 := finrank_range_le_ncRank hA
    have hle2 := ncRank_le_shrunkScore L U
    have hrk : Module.finrank K (LinearMap.range A) = ncRank L := by omega
    exact ⟨hrk, hsc.trans hrk⟩
  have hiff12 : Module.finrank K (LinearMap.range A) = ncRank L ↔
      secondWong L A p ≤ LinearMap.range A := by
    constructor
    · intro hrk
      obtain ⟨V, hV⟩ := exists_optimalShrunk L
      refine le_trans (h1_to_bounds hrk V hV).1.1 ?_
      rintro _ ⟨v, _, rfl⟩
      exact ⟨v, rfl⟩
    · exact fun h => (h2_to_1 h).1
  have hiff13 : Module.finrank K (LinearMap.range A) = ncRank L ↔
      LinearMap.ker A ≤ firstWong L A q := by
    constructor
    · intro hrk
      obtain ⟨V, hV⟩ := exists_optimalShrunk L
      exact le_trans (hopt_char hrk V hV).1 (h1_to_bounds hrk V hV).2
    · exact fun h => (h3_to_1 h).1
  have hiff34 : LinearMap.ker A ≤ firstWong L A q ↔
      secondWong (transposeSpace L) (linTranspose A) q ≤ LinearMap.range (linTranspose A) := by
    rw [← firstWong_orth_eq_secondWong_transpose, ← dotOrth_ker]
    constructor
    · exact dotOrth_anti
    · intro h
      have h' := dotOrth_anti h
      rwa [dotOrth_dotOrth, dotOrth_dotOrth] at h'
  refine ⟨hiff12, hiff13, hiff13.trans hiff34, fun hrk => ?_⟩
  have hW_opt : (secondWong L A p).comap A ∈ OptimalShrunk L := (h2_to_1 (hiff12.mp hrk)).2
  have hU_opt : firstWong L A q ∈ OptimalShrunk L := (h3_to_1 (hiff13.mp hrk)).2
  exact ⟨⟨hW_opt, fun V hV => (h1_to_bounds hrk V hV).1.2⟩,
    ⟨hU_opt, fun V hV => (h1_to_bounds hrk V hV).2⟩⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.wong_fourWay_dichotomy_and_extrema' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wong_fourWay_dichotomy_and_extrema

/-! ### Field-Free Constructive Blowup Rank Augmentation (IQS Wong-Tree Engine) -/

/-- Strictly upper-triangular Wong-tree blowup witness for a vector `w : P → K` relative to
base operator `M₀` and spanning tuple `A_tup`:
`M = M₀ ⊗ I_{k+1} + ∑ i, A_i ⊗ N_i` with each `N_i` strictly upper triangular, `x_0 = 0`, and
`M *ᵥ x = (w, 0, …, 0)`. -/
structure WongUTWitness {ι P Q : Type*} [Fintype ι] [Fintype Q]
    (A_tup : ι → Matrix P Q K) (M₀ : Matrix P Q K) (w : P → K) where
  /-- Number of tail blocks (total blowup dimension is `d = k + 1 ≥ 1`). -/
  k : ℕ
  /-- Strictly upper-triangular blowup coefficient matrices `N_i ∈ M_{k+1}(K)`. -/
  N : ι → Matrix (Fin (k + 1)) (Fin (k + 1)) K
  /-- Strict upper-triangularity: `b ≤ a → N_i a b = 0`. -/
  hUT : ∀ (i : ι) (a b : Fin (k + 1)), b ≤ a → N i a b = 0
  /-- Witness block vector `x ∈ (K^Q)^{k+1}`. -/
  x : Q × Fin (k + 1) → K
  /-- Top block of `x` vanishes. -/
  hx0 : ∀ q : Q, x (q, 0) = 0
  /-- Exact action `(M₀ ⊗ I + ∑ A_i ⊗ N_i) *ᵥ x = (w, 0, …, 0)`. -/
  hmul : (M₀ ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) + blowupMat A_tup N) *ᵥ x =
    fun y => if y.2 = 0 then w y.1 else 0

private lemma fin_sum_split_glue {M : Type*} [AddCommMonoid M] (k₁ k₂ : ℕ)
    (f : Fin (k₁ + k₂ + 1) → M) :
    ∑ b : Fin (k₁ + k₂ + 1), f b =
      f 0 + (∑ j : Fin k₁, f ⟨j.val + 1, by omega⟩) +
        ∑ j : Fin k₂, f ⟨k₁ + j.val + 1, by omega⟩ := by
  rw [Fin.sum_univ_succ]
  have htail : (∑ j : Fin (k₁ + k₂), f j.succ) =
      (∑ j : Fin k₁, f ⟨j.val + 1, by omega⟩) +
        ∑ j : Fin k₂, f ⟨k₁ + j.val + 1, by omega⟩ := by
    rw [Fin.sum_univ_add]
    congr 1
  exact (congrArg (f 0 + ·) htail).trans (add_assoc _ _ _).symm

private lemma ut_mulVec_entry {ι P Q : Type*} [Fintype ι] [Fintype Q] {k : ℕ}
    (A_tup : ι → Matrix P Q K) (M₀ : Matrix P Q K)
    (N : ι → Matrix (Fin (k + 1)) (Fin (k + 1)) K)
    (x : Q × Fin (k + 1) → K) (p : P) (a : Fin (k + 1)) :
    ((M₀ ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) + blowupMat A_tup N) *ᵥ x) (p, a) =
      (M₀ *ᵥ (fun q => x (q, a))) p +
        ∑ b : Fin (k + 1), ∑ i : ι, N i a b * (A_tup i *ᵥ (fun q => x (q, b))) p := by
  change ∑ y : Q × Fin (k + 1),
      ((M₀ ⊗ₖ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K)) (p, a) y +
        (blowupMat A_tup N) (p, a) y) * x y = _
  rw [Fintype.sum_prod_type]
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [blowupMat, Matrix.sum_apply, Finset.sum_mul, Matrix.kronecker_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring

private def wongWitnessSubmodule {ι P Q : Type*} [Fintype ι] [Fintype Q]
    (A_tup : ι → Matrix P Q K) (M₀ : Matrix P Q K) : Submodule K (P → K) where
  carrier := { w | Nonempty (WongUTWitness A_tup M₀ w) }
  zero_mem' := ⟨{
    k := 0
    N := fun _ => 0
    hUT := fun _ _ _ _ => rfl
    x := 0
    hx0 := fun _ => rfl
    hmul := by ext ⟨p, a⟩; simp }⟩
  smul_mem' c {w} hw := by
    rcases hw with ⟨W⟩
    refine ⟨{
      k := W.k
      N := W.N
      hUT := W.hUT
      x := c • W.x
      hx0 := fun q => by simp [W.hx0 q]
      hmul := by
        rw [Matrix.mulVec_smul, W.hmul]
        ext ⟨p, a⟩
        dsimp
        split_ifs <;> simp }⟩
  add_mem' {w₁ w₂} h₁ h₂ := by
    rcases h₁ with ⟨W₁⟩
    rcases h₂ with ⟨W₂⟩
    let k₁ := W₁.k
    let k₂ := W₂.k
    let N : ι → Matrix (Fin (k₁ + k₂ + 1)) (Fin (k₁ + k₂ + 1)) K := fun i a b =>
      if a.val = 0 then
        if b.val = 0 then 0
        else if hb : b.val ≤ k₁ then W₁.N i 0 ⟨b.val, by omega⟩
        else W₂.N i 0 ⟨b.val - k₁, by omega⟩
      else if ha : a.val ≤ k₁ then
        if hb : b.val ≤ k₁ then W₁.N i ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        else 0
      else
        if hb : k₁ < b.val then W₂.N i ⟨a.val - k₁, by omega⟩ ⟨b.val - k₁, by omega⟩
        else 0
    let x : Q × Fin (k₁ + k₂ + 1) → K := fun ⟨q, a⟩ =>
      if a.val = 0 then 0
      else if ha : a.val ≤ k₁ then W₁.x (q, ⟨a.val, by omega⟩)
      else W₂.x (q, ⟨a.val - k₁, by omega⟩)
    refine ⟨{
      k := k₁ + k₂
      N := N
      hUT := fun i a b hba => by
        dsimp only [N]
        by_cases ha0 : a.val = 0
        · have hb0 : b.val = 0 := by omega
          simp [ha0, hb0]
        · by_cases ha1 : a.val ≤ k₁
          · have hb1 : b.val ≤ k₁ := by omega
            simp only [ha0, ↓reduceIte, ha1, ↓reduceDIte, hb1]
            exact W₁.hUT i ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.mk_le_mk.mpr hba)
          · simp only [ha0, ↓reduceIte, ha1, ↓reduceDIte]
            split_ifs with hb2
            · exact W₂.hUT i ⟨a.val - k₁, by omega⟩ ⟨b.val - k₁, by omega⟩
                (Fin.mk_le_mk.mpr (by omega))
            · rfl
      x := x
      hx0 := fun q => by simp [x]
      hmul := by
        ext ⟨p, a⟩
        rw [ut_mulVec_entry]
        by_cases ha0 : a.val = 0
        · have ha_eq : a = 0 := Fin.ext ha0
          subst ha_eq
          simp only [↓reduceIte]
          have hfirst : (M₀ *ᵥ fun q => x (q, 0)) p = 0 := by
            have hxzero : (fun q => x (q, 0)) = 0 := by ext q; simp [x]
            rw [hxzero, Matrix.mulVec_zero, Pi.zero_apply]
          rw [hfirst, zero_add, fin_sum_split_glue k₁ k₂]
          have hb0 : (∑ i : ι, N i 0 0 * (A_tup i *ᵥ fun q => x (q, 0)) p) = 0 := by
            refine Finset.sum_eq_zero fun i _ => by simp [N]
          rw [hb0, zero_add]
          have hm1 := congrFun W₁.hmul (p, 0)
          have hm2 := congrFun W₂.hmul (p, 0)
          rw [ut_mulVec_entry, Fin.sum_univ_succ] at hm1 hm2
          have hx10 : (fun q => W₁.x (q, 0)) = 0 := by ext q; exact W₁.hx0 q
          have hx20 : (fun q => W₂.x (q, 0)) = 0 := by ext q; exact W₂.hx0 q
          simp only [hx10, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
            zero_add, ↓reduceIte] at hm1
          simp only [hx20, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
            zero_add, ↓reduceIte] at hm2
          have hsum1 : (∑ j : Fin k₁, ∑ i : ι,
              N i 0 ⟨j.val + 1, by omega⟩ *
                (A_tup i *ᵥ fun q => x (q, ⟨j.val + 1, by omega⟩)) p) = w₁ p := by
            rw [← hm1]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hj1 : j.val + 1 ≤ k₁ := by omega
            have hN : N i 0 ⟨j.val + 1, by omega⟩ = W₁.N i 0 j.succ := by
              simp [N, hj1, Fin.succ]
            have hx_eq : (fun q => x (q, ⟨j.val + 1, by omega⟩)) = fun q => W₁.x (q, j.succ) := by
              ext q; simp [x, hj1, Fin.succ]
            rw [hN, hx_eq]
          have hsum2 : (∑ j : Fin k₂, ∑ i : ι,
              N i 0 ⟨k₁ + j.val + 1, by omega⟩ *
                (A_tup i *ᵥ fun q => x (q, ⟨k₁ + j.val + 1, by omega⟩)) p) = w₂ p := by
            rw [← hm2]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            have hj1 : ¬ k₁ + j.val + 1 ≤ k₁ := by omega
            have hj0 : k₁ + j.val + 1 ≠ 0 := by omega
            have hN : N i 0 ⟨k₁ + j.val + 1, by omega⟩ = W₂.N i 0 j.succ := by
              simp only [N, Fin.val_zero, ↓reduceIte, hj0, hj1, ↓reduceDIte]
              congr 1
              ext
              dsimp
              omega
            have hx_eq : (fun q => x (q, ⟨k₁ + j.val + 1, by omega⟩)) =
                fun q => W₂.x (q, j.succ) := by
              ext q
              simp only [x, hj0, ↓reduceIte, hj1, ↓reduceDIte]
              congr 2
              ext
              dsimp
              omega
            rw [hN, hx_eq]
          rw [hsum1, hsum2, Pi.add_apply]
        · have ha_ne : a ≠ 0 := fun h => ha0 (congrArg Fin.val h)
          simp only [ha_ne, ↓reduceIte]
          by_cases ha1 : a.val ≤ k₁
          · let a₁ : Fin (k₁ + 1) := ⟨a.val, by omega⟩
            have ha₁_ne : a₁ ≠ 0 := fun h => ha0 (congrArg Fin.val h)
            have hm1 := congrFun W₁.hmul (p, a₁)
            simp only [ha₁_ne, ↓reduceIte] at hm1
            rw [ut_mulVec_entry, Fin.sum_univ_succ] at hm1
            have hx10 : (fun q => W₁.x (q, 0)) = 0 := by ext q; exact W₁.hx0 q
            simp only [hx10, Matrix.mulVec_zero, Pi.zero_apply, mul_zero,
              Finset.sum_const_zero, zero_add] at hm1
            rw [← hm1, fin_sum_split_glue k₁ k₂]
            have hfirst : (fun q => x (q, a)) = fun q => W₁.x (q, a₁) := by
              ext q; simp [x, ha_ne, ha1, a₁]
            have hb0 : (∑ i : ι, N i a 0 * (A_tup i *ᵥ fun q => x (q, 0)) p) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hx0' : (fun q => x (q, 0)) = 0 := by ext q; simp [x]
              rw [hx0', Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
            have hpart2 : (∑ j : Fin k₂, ∑ i : ι,
                N i a ⟨k₁ + j.val + 1, by omega⟩ *
                  (A_tup i *ᵥ fun q => x (q, ⟨k₁ + j.val + 1, by omega⟩)) p) = 0 := by
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
              have hj1 : ¬ k₁ + j.val + 1 ≤ k₁ := by omega
              simp [N, ha_ne, ha1, hj1]
            have hpart1 : (∑ j : Fin k₁, ∑ i : ι,
                N i a ⟨j.val + 1, by omega⟩ *
                  (A_tup i *ᵥ fun q => x (q, ⟨j.val + 1, by omega⟩)) p) =
                ∑ j : Fin k₁, ∑ i : ι, W₁.N i a₁ j.succ *
                  (A_tup i *ᵥ fun q => W₁.x (q, j.succ)) p := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have hj1 : j.val + 1 ≤ k₁ := by omega
              have hN : N i a ⟨j.val + 1, by omega⟩ = W₁.N i a₁ j.succ := by
                simp [N, ha_ne, ha1, hj1, a₁, Fin.succ]
              have hx_eq : (fun q => x (q, ⟨j.val + 1, by omega⟩)) =
                  fun q => W₁.x (q, j.succ) := by
                ext q; simp [x, hj1, Fin.succ]
              rw [hN, hx_eq]
            rw [hfirst, hb0, zero_add, hpart2, add_zero, hpart1]
          · let a₂ : Fin (k₂ + 1) := ⟨a.val - k₁, by omega⟩
            have ha₂_ne : a₂ ≠ 0 := fun h => by
              have := congrArg Fin.val h
              dsimp [a₂] at this
              omega
            have hm2 := congrFun W₂.hmul (p, a₂)
            simp only [ha₂_ne, ↓reduceIte] at hm2
            rw [ut_mulVec_entry, Fin.sum_univ_succ] at hm2
            have hx20 : (fun q => W₂.x (q, 0)) = 0 := by ext q; exact W₂.hx0 q
            simp only [hx20, Matrix.mulVec_zero, Pi.zero_apply, mul_zero,
              Finset.sum_const_zero, zero_add] at hm2
            rw [← hm2, fin_sum_split_glue k₁ k₂]
            have hfirst : (fun q => x (q, a)) = fun q => W₂.x (q, a₂) := by
              ext q; simp [x, ha_ne, ha1, a₂]
            have hb0 : (∑ i : ι, N i a 0 * (A_tup i *ᵥ fun q => x (q, 0)) p) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              have hx0' : (fun q => x (q, 0)) = 0 := by ext q; simp [x]
              rw [hx0', Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
            have hpart1 : (∑ j : Fin k₁, ∑ i : ι,
                N i a ⟨j.val + 1, by omega⟩ *
                  (A_tup i *ᵥ fun q => x (q, ⟨j.val + 1, by omega⟩)) p) = 0 := by
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
              have hj1 : ¬ k₁ < j.val + 1 := by omega
              simp [N, ha_ne, ha1, hj1]
            have hpart2 : (∑ j : Fin k₂, ∑ i : ι,
                N i a ⟨k₁ + j.val + 1, by omega⟩ *
                  (A_tup i *ᵥ fun q => x (q, ⟨k₁ + j.val + 1, by omega⟩)) p) =
                ∑ j : Fin k₂, ∑ i : ι, W₂.N i a₂ j.succ *
                  (A_tup i *ᵥ fun q => W₂.x (q, j.succ)) p := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              have hj2 : k₁ < k₁ + j.val + 1 := by omega
              have hj1 : ¬ k₁ + j.val + 1 ≤ k₁ := by omega
              have hj0 : k₁ + j.val + 1 ≠ 0 := by omega
              have hN : N i a ⟨k₁ + j.val + 1, by omega⟩ = W₂.N i a₂ j.succ := by
                simp only [N, ha0, ↓reduceIte, ha1, ↓reduceDIte, hj2]
                congr 1
                ext
                dsimp [Fin.succ]
                omega
              have hx_eq : (fun q => x (q, ⟨k₁ + j.val + 1, by omega⟩)) =
                  fun q => W₂.x (q, j.succ) := by
                ext q
                simp only [x, hj0, ↓reduceIte, hj1, ↓reduceDIte]
                congr 2
                ext
                dsimp [Fin.succ]
                omega
              rw [hN, hx_eq]
            rw [hfirst, hb0, zero_add, hpart1, zero_add, hpart2] }⟩

private lemma wongWitness_lift_gen {ι P Q : Type*} [Fintype ι] [Fintype Q]
    (A_tup : ι → Matrix P Q K) (M₀ : Matrix P Q K) (i₀ : ι) (v : Q → K)
    (hw : M₀ *ᵥ v ∈ wongWitnessSubmodule A_tup M₀) :
    A_tup i₀ *ᵥ v ∈ wongWitnessSubmodule A_tup M₀ := by
  classical
  rcases hw with ⟨W⟩
  let k' := W.k
  let N : ι → Matrix (Fin (k' + 2)) (Fin (k' + 2)) K := fun i a b =>
    if a.val = 0 then
      if b.val = 1 ∧ i = i₀ then 1 else 0
    else if hb : b.val = 0 then 0
    else W.N i ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
  let x : Q × Fin (k' + 2) → K := fun ⟨q, a⟩ =>
    if ha : a.val = 0 then 0
    else (if a.val = 1 then v q else 0) - W.x (q, ⟨a.val - 1, by omega⟩)
  refine ⟨{
    k := k' + 1
    N := N
    hUT := fun i a b hba => by
      dsimp only [N]
      by_cases ha0 : a.val = 0
      · have hb0 : b.val = 0 := by omega
        simp [ha0, hb0]
      · simp only [ha0, ↓reduceIte]
        split_ifs with hb0
        · rfl
        · exact W.hUT i ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩
            (Fin.mk_le_mk.mpr (by omega))
    x := x
    hx0 := fun q => by simp [x]
    hmul := by
      ext ⟨p, a⟩
      rw [ut_mulVec_entry]
      by_cases ha0 : a.val = 0
      · have ha_eq : a = 0 := Fin.ext ha0
        subst ha_eq
        simp only [↓reduceIte]
        have hxzero : (fun q => x (q, 0)) = 0 := by ext q; simp [x]
        rw [hxzero, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
        let b₁ : Fin (k' + 2) := ⟨1, by omega⟩
        rw [Finset.sum_eq_single b₁]
        · rw [Finset.sum_eq_single i₀]
          · have hN1 : N i₀ 0 b₁ = 1 := by simp [N, b₁]
            have hx1 : (fun q => x (q, b₁)) = v := by
              ext q
              have h0 : W.x (q, 0) = 0 := W.hx0 q
              simp [x, b₁, h0]
            rw [hN1, one_mul, hx1]
          · intro i _ hi
            simp [N, b₁, hi]
          · intro hi; exact (hi (Finset.mem_univ i₀)).elim
        · intro b _ hb
          have hb1 : b.val ≠ 1 := fun h => hb (Fin.ext h)
          refine Finset.sum_eq_zero fun i _ => by simp [N, hb1]
        · intro hb; exact (hb (Finset.mem_univ b₁)).elim
      · have ha_ne : a ≠ 0 := fun h => ha0 (congrArg Fin.val h)
        simp only [ha_ne, ↓reduceIte]
        let a' : Fin (k' + 1) := ⟨a.val - 1, by omega⟩
        have hx_tail : ∀ b' : Fin (k' + 1),
            (fun q => x (q, b'.succ)) =
              (if b' = 0 then v else 0) - fun q => W.x (q, b') := by
          intro b'
          ext q
          by_cases hb' : b' = 0
          · subst hb'
            simp [x, Fin.succ]
          · simp [x, Fin.succ, hb']
        have ha_succ : a = a'.succ := Fin.ext (by dsimp [a', Fin.succ]; omega)
        rw [ha_succ, Fin.sum_univ_succ]
        have hb0 : (∑ i : ι, N i a'.succ 0 * (A_tup i *ᵥ fun q => x (q, 0)) p) = 0 := by
          refine Finset.sum_eq_zero fun i _ => by simp [N]
        rw [hb0, zero_add]
        have hN_succ : ∀ (i : ι) (b' : Fin (k' + 1)), N i a'.succ b'.succ = W.N i a' b' := by
          intro i b'
          simp [N, Fin.succ]
        simp_rw [hN_succ, hx_tail, Matrix.mulVec_sub, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib]
        have hW := congrFun W.hmul (p, a')
        dsimp only at hW
        rw [ut_mulVec_entry] at hW
        have hhead_v : (M₀ *ᵥ (if a' = 0 then v else 0)) p +
            ∑ b' : Fin (k' + 1), ∑ i : ι,
              W.N i a' b' * (A_tup i *ᵥ (if b' = 0 then v else 0)) p =
            if a' = 0 then (M₀ *ᵥ v) p else 0 := by
          have hsum0 : (∑ b' : Fin (k' + 1), ∑ i : ι,
              W.N i a' b' * (A_tup i *ᵥ (if b' = 0 then v else 0)) p) = 0 := by
            refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun i _ => ?_
            by_cases hb' : b' = 0
            · subst hb'
              rw [W.hUT i a' 0 (Fin.zero_le a'), zero_mul]
            · simp [hb']
          rw [hsum0, add_zero]
          split_ifs <;> simp
        linear_combination hhead_v - hW }⟩

private lemma secondWong_le_wongWitnessSubmodule {ι P Q : Type*} [Fintype ι] [Fintype Q]
    (A_tup : ι → Matrix P Q K) (M₀ : Matrix P Q K) (k : ℕ) :
    secondWong (matSpan A_tup) M₀.mulVecLin k ≤ wongWitnessSubmodule A_tup M₀ := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    change spaceImg (matSpan A_tup) ((secondWong (matSpan A_tup) M₀.mulVecLin k).comap
      M₀.mulVecLin) ≤ wongWitnessSubmodule A_tup M₀
    rw [spaceImg_matSpan]
    refine iSup_le fun i => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact wongWitness_lift_gen A_tup M₀ i v (ih hv)

private lemma blockUpperTri_rank_ge {P Q : Type*} [Finite P] [Fintype Q] :
    ∀ (k : ℕ) (M₀ : Matrix P Q K) (M : Matrix (P × Fin (k + 1)) (Q × Fin (k + 1)) K),
      (∀ (a : Fin (k + 1)) (p : P) (q : Q), M (p, a) (q, a) = M₀ p q) →
      (∀ (a b : Fin (k + 1)), b < a → ∀ (p : P) (q : Q), M (p, a) (q, b) = 0) →
      (k + 1) * M₀.rank ≤ M.rank
  | 0, M₀, M, hdiag, _ => by
    simp only [zero_add, one_mul]
    let eP : (P × Fin 1 → K) ≃ₗ[K] (P → K) :=
      { toFun := fun y p => y (p, 0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y x => y x.1
        left_inv := fun y => by ext ⟨p, a⟩; fin_cases a; rfl
        right_inv := fun _ => rfl }
    have himg :
        (LinearMap.range M.mulVecLin).map eP.toLinearMap = LinearMap.range M₀.mulVecLin := by
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨fun q => x (q, 0), ?_⟩
        ext p
        simp [eP, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hdiag 0]
      · rintro ⟨v, rfl⟩
        refine ⟨M *ᵥ (fun x => v x.1), ⟨fun x => v x.1, rfl⟩, ?_⟩
        ext p
        simp [eP, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hdiag 0]
    unfold Matrix.rank
    rw [← himg, LinearEquiv.finrank_map_eq]
  | k + 1, M₀, M, hdiag, hlow => by
    let π : (P × Fin (k + 2) → K) →ₗ[K] (P × Fin (k + 1) → K) :=
      { toFun := fun y x => y (x.1, x.2.succ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let M_tail : Matrix (P × Fin (k + 1)) (Q × Fin (k + 1)) K :=
      Matrix.of fun r c => M (r.1, r.2.succ) (c.1, c.2.succ)
    have htail_rk : (k + 1) * M₀.rank ≤ M_tail.rank :=
      blockUpperTri_rank_ge k M₀ M_tail
        (fun a p q => hdiag a.succ p q)
        (fun a b hba p q => hlow a.succ b.succ (Fin.succ_lt_succ_iff.mpr hba) p q)
    let R := LinearMap.range M.mulVecLin
    have hrange_ge : LinearMap.range M_tail.mulVecLin ≤ LinearMap.range (π.domRestrict R) := by
      rintro _ ⟨x', rfl⟩
      let x : Q × Fin (k + 2) → K := fun ⟨q, b⟩ =>
        if hb : b = 0 then 0 else x' (q, b.pred hb)
      refine ⟨⟨M *ᵥ x, ⟨x, rfl⟩⟩, ?_⟩
      ext ⟨p, a⟩
      simp only [LinearMap.domRestrict_apply, π, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
        M_tail, Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [x]
    let ι₀ : (P → K) →ₗ[K] (P × Fin (k + 2) → K) :=
      { toFun := fun u x => if x.2 = 0 then u x.1 else 0
        map_add' := fun _ _ => by ext ⟨p, a⟩; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext ⟨p, a⟩; dsimp; split_ifs <;> simp }
    have hι₀_inj : Function.Injective ι₀ := by
      intro u₁ u₂ h
      ext p
      have := congrFun h (p, 0)
      simpa [ι₀] using this
    let K₀ : Submodule K (P × Fin (k + 2) → K) := R ⊓ LinearMap.ker π
    have hker_eq : Module.finrank K (LinearMap.ker (π.domRestrict R)) = Module.finrank K K₀ := by
      let e : LinearMap.ker (π.domRestrict R) ≃ₗ[K] K₀ :=
        { toFun := fun z => ⟨z.val.val, ⟨z.val.2, z.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun z => ⟨⟨z.val, z.2.1⟩, z.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hhead_le : (LinearMap.range M₀.mulVecLin).map ι₀ ≤ K₀ := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨⟨fun ⟨q, b⟩ => if b = 0 then v q else 0, ?_⟩, ?_⟩
      · ext ⟨p, a⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          ι₀, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases ha : a = 0
        · subst ha
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single 0]
          · simp [hdiag 0]
          · intro b _ hb; simp [hb]
          · intro h0; exact (h0 (Finset.mem_univ 0)).elim
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : b = 0
          · subst hb
            have hlt : (0 : Fin (k + 2)) < a := Fin.pos_iff_ne_zero.mpr ha
            simp [hlow a 0 hlt]
          · simp [hb]
      · change π (ι₀ (M₀.mulVecLin v)) = 0
        ext ⟨p, a⟩
        simp [π, ι₀]
    have h1 : M_tail.rank ≤ Module.finrank K (LinearMap.range (π.domRestrict R)) :=
      Submodule.finrank_mono hrange_ge
    have hmap_fin : Module.finrank K ((LinearMap.range M₀.mulVecLin).map ι₀) = M₀.rank :=
      (Submodule.equivMapOfInjective ι₀ hι₀_inj (LinearMap.range M₀.mulVecLin)).finrank_eq.symm
    have h2 : M₀.rank ≤ Module.finrank K K₀ := by
      rw [← hmap_fin]
      exact Submodule.finrank_mono hhead_le
    have hrn : Module.finrank K (LinearMap.range (π.domRestrict R)) +
        Module.finrank K K₀ = M.rank := by
      rw [← hker_eq]
      exact LinearMap.finrank_range_add_finrank_ker (π.domRestrict R)
    rw [add_mul, one_mul]
    omega

private lemma blockUpperTri_rank_strict {P Q : Type*} [Finite P] [Fintype Q]
    (k : ℕ) (M₀ : Matrix P Q K) (M : Matrix (P × Fin (k + 1)) (Q × Fin (k + 1)) K)
    (hdiag : ∀ (a : Fin (k + 1)) (p : P) (q : Q), M (p, a) (q, a) = M₀ p q)
    (hlow : ∀ (a b : Fin (k + 1)), b < a → ∀ (p : P) (q : Q), M (p, a) (q, b) = 0)
    (w : P → K) (hw : w ∉ LinearMap.range M₀.mulVecLin)
    (x : Q × Fin (k + 1) → K) (hx : M *ᵥ x = fun y => if y.2 = 0 then w y.1 else 0) :
    (k + 1) * M₀.rank + 1 ≤ M.rank := by
  cases k with
  | zero =>
    exfalso
    apply hw
    refine ⟨fun q => x (q, 0), ?_⟩
    ext p
    have h := congrFun hx (p, 0)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ↓reduceIte] at h
    simpa [Matrix.mulVec, dotProduct, hdiag 0] using h
  | succ k =>
    let π : (P × Fin (k + 2) → K) →ₗ[K] (P × Fin (k + 1) → K) :=
      { toFun := fun y x => y (x.1, x.2.succ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let M_tail : Matrix (P × Fin (k + 1)) (Q × Fin (k + 1)) K :=
      Matrix.of fun r c => M (r.1, r.2.succ) (c.1, c.2.succ)
    have htail_rk : (k + 1) * M₀.rank ≤ M_tail.rank :=
      blockUpperTri_rank_ge k M₀ M_tail
        (fun a p q => hdiag a.succ p q)
        (fun a b hba p q => hlow a.succ b.succ (Fin.succ_lt_succ_iff.mpr hba) p q)
    let R := LinearMap.range M.mulVecLin
    have hrange_ge : LinearMap.range M_tail.mulVecLin ≤ LinearMap.range (π.domRestrict R) := by
      rintro _ ⟨x', rfl⟩
      let xext : Q × Fin (k + 2) → K := fun ⟨q, b⟩ =>
        if hb : b = 0 then 0 else x' (q, b.pred hb)
      refine ⟨⟨M *ᵥ xext, ⟨xext, rfl⟩⟩, ?_⟩
      ext ⟨p, a⟩
      simp only [LinearMap.domRestrict_apply, π, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ,
        M_tail, Matrix.of_apply]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [xext]
    let ι₀ : (P → K) →ₗ[K] (P × Fin (k + 2) → K) :=
      { toFun := fun u y => if y.2 = 0 then u y.1 else 0
        map_add' := fun _ _ => by ext ⟨p, a⟩; dsimp; split_ifs <;> simp
        map_smul' := fun _ _ => by ext ⟨p, a⟩; dsimp; split_ifs <;> simp }
    have hι₀_inj : Function.Injective ι₀ := by
      intro u₁ u₂ h
      ext p
      have := congrFun h (p, 0)
      simpa [ι₀] using this
    let K₀ : Submodule K (P × Fin (k + 2) → K) := R ⊓ LinearMap.ker π
    have hker_eq : Module.finrank K (LinearMap.ker (π.domRestrict R)) = Module.finrank K K₀ := by
      let e : LinearMap.ker (π.domRestrict R) ≃ₗ[K] K₀ :=
        { toFun := fun z => ⟨z.val.val, ⟨z.val.2, z.2⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun z => ⟨⟨z.val, z.2.1⟩, z.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have hhead_le : (LinearMap.range M₀.mulVecLin).map ι₀ ≤ K₀ := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨⟨fun ⟨q, b⟩ => if b = 0 then v q else 0, ?_⟩, ?_⟩
      · ext ⟨p, a⟩
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          ι₀, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases ha : a = 0
        · subst ha
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_eq_single 0]
          · simp [hdiag 0]
          · intro b _ hb; simp [hb]
          · intro h0; exact (h0 (Finset.mem_univ 0)).elim
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hb : b = 0
          · subst hb
            have hlt : (0 : Fin (k + 2)) < a := Fin.pos_iff_ne_zero.mpr ha
            simp [hlow a 0 hlt]
          · simp [hb]
      · change π (ι₀ (M₀.mulVecLin v)) = 0
        ext ⟨p, a⟩
        simp [π, ι₀]
    have hw_in_K₀ : ι₀ w ∈ K₀ := by
      refine ⟨⟨x, hx⟩, ?_⟩
      change π (ι₀ w) = 0
      ext ⟨p, a⟩
      simp [π, ι₀]
    have hw_not_in : ι₀ w ∉ (LinearMap.range M₀.mulVecLin).map ι₀ := by
      rintro ⟨u, hu, heq⟩
      exact hw (hι₀_inj heq ▸ hu)
    have hhead_lt : (LinearMap.range M₀.mulVecLin).map ι₀ < K₀ :=
      lt_of_le_of_ne hhead_le fun heq => hw_not_in (heq ▸ hw_in_K₀)
    have h1 : M_tail.rank ≤ Module.finrank K (LinearMap.range (π.domRestrict R)) :=
      Submodule.finrank_mono hrange_ge
    have hmap_fin : Module.finrank K ((LinearMap.range M₀.mulVecLin).map ι₀) = M₀.rank :=
      (Submodule.equivMapOfInjective ι₀ hι₀_inj (LinearMap.range M₀.mulVecLin)).finrank_eq.symm
    have h2 : M₀.rank < Module.finrank K K₀ := by
      rw [← hmap_fin]
      exact Submodule.finrank_lt_finrank_of_lt hhead_lt
    have hrn : Module.finrank K (LinearMap.range (π.domRestrict R)) +
        Module.finrank K K₀ = M.rank := by
      rw [← hker_eq]
      exact LinearMap.finrank_range_add_finrank_ker (π.domRestrict R)
    rw [add_mul, one_mul]
    omega

/-- **Theorem 2.3 — Unconditional Field-Free Constructive Blowup Rank Augmentation (IQS):**
Over **every** field `K` (including finite fields such as `𝔽₂`), if `M₀ ∈ matSpan A_tup` fails
the Second Wong certificate (`¬ W_p(M₀, L) ≤ im(M₀)`), then there exist `d ≥ 1` and blowup
matrices `X : ι → Matrix (Fin d) (Fin d) K` whose blowup `B = ∑ i, A_i ⊗ₖ X_i` is block
upper-triangular with diagonal `M₀` and strictly augments the normalized rank:
`rank(B) ≥ d · rank(M₀) + 1`. -/
theorem wong_blowup_rank_augmentation {ι P Q : Type*} [Fintype ι] [Fintype P] [Fintype Q]
    (A_tup : ι → Matrix P Q K) (M₀ : Matrix P Q K)
    (hM₀ : M₀.mulVecLin ∈ matSpan A_tup)
    (hfail : ¬ secondWong (matSpan A_tup) M₀.mulVecLin (Fintype.card P) ≤
      LinearMap.range M₀.mulVecLin) :
    ∃ (d : ℕ) (_ : 0 < d) (X : ι → Matrix (Fin d) (Fin d) K),
      (∀ (a : Fin d) (p : P) (q : Q), blowupMat A_tup X (p, a) (q, a) = M₀ p q) ∧
      (∀ (a b : Fin d), b < a → ∀ (p : P) (q : Q), blowupMat A_tup X (p, a) (q, b) = 0) ∧
      d * M₀.rank + 1 ≤ (blowupMat A_tup X).rank := by
  classical
  have hex : ∃ w ∈ secondWong (matSpan A_tup) M₀.mulVecLin (Fintype.card P),
      w ∉ LinearMap.range M₀.mulVecLin := by
    by_contra h
    push Not at h
    exact hfail h
  obtain ⟨w, hwW, hw_not_im⟩ := hex
  have hw_wit : w ∈ wongWitnessSubmodule A_tup M₀ :=
    secondWong_le_wongWitnessSubmodule A_tup M₀ (Fintype.card P) hwW
  rcases hw_wit with ⟨W⟩
  rw [matSpan, Submodule.mem_span_range_iff_exists_fun] at hM₀
  obtain ⟨c, hc⟩ := hM₀
  have hM₀_eq : M₀ = ∑ i : ι, c i • A_tup i := by
    ext p q
    have h1 := congrFun (congrArg DFunLike.coe hc) (Pi.single q 1)
    have h2 := congrFun h1 p
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.sum_apply,
      Finset.sum_apply] using h2.symm
  let X : ι → Matrix (Fin (W.k + 1)) (Fin (W.k + 1)) K := fun i =>
    c i • (1 : Matrix (Fin (W.k + 1)) (Fin (W.k + 1)) K) + W.N i
  have hB_eq : blowupMat A_tup X =
      M₀ ⊗ₖ (1 : Matrix (Fin (W.k + 1)) (Fin (W.k + 1)) K) + blowupMat A_tup W.N := by
    ext ⟨p, a⟩ ⟨q, b⟩
    simp only [blowupMat, X, Matrix.sum_apply, Matrix.add_apply, Matrix.kronecker_apply,
      Matrix.smul_apply, smul_eq_mul, hM₀_eq, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdiag : ∀ (a : Fin (W.k + 1)) (p : P) (q : Q),
      blowupMat A_tup X (p, a) (q, a) = M₀ p q := by
    intro a p q
    rw [hB_eq]
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one,
      blowupMat, Matrix.sum_apply]
    have hN0 : (∑ i : ι, A_tup i p q * W.N i a a) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [W.hUT i a a le_rfl, mul_zero]
    rw [hN0, add_zero]
  have hlow : ∀ (a b : Fin (W.k + 1)), b < a → ∀ (p : P) (q : Q),
      blowupMat A_tup X (p, a) (q, b) = 0 := by
    intro a b hba p q
    rw [hB_eq]
    have hne : a ≠ b := ne_of_gt hba
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply_ne hne, mul_zero,
      zero_add, blowupMat, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [W.hUT i a b (le_of_lt hba), mul_zero]
  have hrk : (W.k + 1) * M₀.rank + 1 ≤ (blowupMat A_tup X).rank :=
    blockUpperTri_rank_strict W.k M₀ (blowupMat A_tup X) hdiag hlow w hw_not_im W.x
      (by rw [hB_eq]; exact W.hmul)
  exact ⟨W.k + 1, Nat.succ_pos W.k, X, hdiag, hlow, hrk⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.wong_blowup_rank_augmentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wong_blowup_rank_augmentation

end WongSequences

/-! ## Section 3: Gurvits Operator Scaling Trace-SOS & Quiver Semistability (Schofield / King) -/

section GurvitsScaling

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Predicate that `P ∈ M_n(K)` is the exact orthogonal projection onto `V ≤ K^n`
(symmetric, idempotent, range `V`, and trace equal to `dim V`). -/
def IsOrthProj {n : Type*} [Fintype n] (P : Matrix n n K) (V : Submodule K (n → K)) : Prop :=
  Pᵀ = P ∧ P * P = P ∧ LinearMap.range P.mulVecLin = V ∧ P.trace = (Module.finrank K V : K)

/-- Frobenius norm squared `‖B‖_F^2 = ∑_{i,j} B_{i,j}^2` over any ordered field `K`. -/
def frobSq {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) : K :=
  ∑ i : P, ∑ j : Q, B i j * B i j

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma trace_mul_transpose_eq_frobSq {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) :
    (B * Bᵀ).trace = frobSq B := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, frobSq]

lemma frobSq_nonneg {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) :
    0 ≤ frobSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma frobSq_eq_zero_iff {P Q : Type*} [Fintype P] [Fintype Q] (B : Matrix P Q K) :
    frobSq B = 0 ↔ B = 0 := by
  constructor
  · intro h
    have h1 : ∀ i ∈ (Finset.univ : Finset P), ∑ j : Q, B i j * B i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (B i j)).mp h
    ext i j
    have h2 : ∀ j' ∈ (Finset.univ : Finset Q), B i j' * B i j' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => mul_self_nonneg (B i j')).mp
        (h1 i (Finset.mem_univ i))
    exact mul_self_eq_zero.mp (h2 j (Finset.mem_univ j))
  · rintro rfl
    simp [frobSq]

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

/-- Square-root-free exact rational Gram–Schmidt orthogonal projection over any linearly
ordered field `K` (e.g., `ℚ` or `ℝ`): every subspace `V ≤ K^n` admits an exact `IsOrthProj`. -/
theorem exists_orthProj_orderedField {n : Type*} [Fintype n] (V : Submodule K (n → K)) :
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
    let L_v : Submodule K (n → K) := Submodule.span K ({v} : Set (n → K))
    let W' : Submodule K (n → K) := W ⊓ dotOrth L_v
    have hsup : L_v ⊔ W' = W := by
      apply le_antisymm
      · exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW)) inf_le_left
      · intro x hxW
        let c : K := dotProduct v x / dotProduct v v
        let y : n → K := x - c • v
        have hyW : y ∈ W := W.sub_mem hxW (W.smul_mem c hvW)
        have hyOrth : y ∈ dotOrth L_v := by
          intro u hu
          rw [Submodule.mem_span_singleton] at hu
          rcases hu with ⟨a, rfl⟩
          rw [smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hvv_ne, sub_self, mul_zero]
        have hx_eq : x = c • v + y := by simp [y]
        rw [hx_eq]
        exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ⟨hyW, hyOrth⟩
    have hinf : L_v ⊓ W' = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u ⟨huL, huW'⟩
      change u ∈ Submodule.span K ({v} : Set (n → K)) at huL
      rw [Submodule.mem_span_singleton] at huL
      rcases huL with ⟨a, rfl⟩
      have hdot : dotProduct v (a • v) = 0 := huW'.2 v (Submodule.subset_span rfl)
      rw [dotProduct_smul, smul_eq_mul] at hdot
      have ha : a = 0 := (mul_eq_zero.mp hdot).resolve_right hvv_ne
      simp [ha]
    have hfin_Lv : Module.finrank K L_v = 1 := finrank_span_singleton hv0
    have hfin_W' : Module.finrank K W' = m := by
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq L_v W'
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
        change (Q + P') *ᵥ x ∈ L_v ⊔ W'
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

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.exists_orthProj_orderedField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_orthProj_orderedField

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
    {PV : Matrix Q Q K} {PW : Matrix P P K} {V : Submodule K (Q → K)} {W : Submodule K (P → K)}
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

private lemma orthProj_ker_eq_dotOrth {n : Type*} [Fintype n] {P : Matrix n n K}
    {V : Submodule K (n → K)} (hP : IsOrthProj P V) :
    LinearMap.ker P.mulVecLin = dotOrth V := by
  ext x
  rw [LinearMap.mem_ker, mem_dotOrth]
  constructor
  · intro hx v hv
    have hPx : P *ᵥ x = 0 := hx
    calc dotProduct v x = dotProduct (P *ᵥ v) x := by rw [orthProj_apply_mem hP hv]
      _ = dotProduct x (P *ᵥ v) := dotProduct_comm _ _
      _ = dotProduct (Pᵀ *ᵥ x) v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = dotProduct (P *ᵥ x) v := by rw [hP.1]
      _ = 0 := by rw [hPx, zero_dotProduct]
  · intro hx
    have hPxV : P *ᵥ x ∈ V := by rw [← hP.2.2.1]; exact ⟨x, rfl⟩
    have hsq : dotProduct (P *ᵥ x) (P *ᵥ x) = 0 := by
      calc dotProduct (P *ᵥ x) (P *ᵥ x)
          = dotProduct (Pᵀ *ᵥ (P *ᵥ x)) x := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = dotProduct (P *ᵥ x) x := by
            rw [hP.1, Matrix.mulVec_mulVec, hP.2.1]
        _ = 0 := hx (P *ᵥ x) hPxV
    change P *ᵥ x = 0
    by_contra hne
    exact ne_of_gt (dotProduct_self_pos hne) hsq

private lemma orthProj_range_one_sub {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n K}
    {V : Submodule K (n → K)} (hP : IsOrthProj P V) :
    LinearMap.range (1 - P).mulVecLin = dotOrth V := by
  rw [← orthProj_ker_eq_dotOrth hP]
  ext x
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    change P *ᵥ ((1 - P) *ᵥ y) = 0
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP.2.1, sub_self, Matrix.zero_mulVec]
  · intro hx
    refine ⟨x, ?_⟩
    change (1 - P) *ᵥ x = x
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change x - P.mulVecLin x = x
    rw [hx, sub_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Theorem 3.1(1) — Exact Gurvits Doubly-Stochastic Trace-SOS Identity:**
Over **any** linearly ordered field `K` (no square roots required!), if `∑ A_i A_iᵀ = I` and
`∑ A_iᵀ A_i = I`, then for every subspace `V ≤ K^n` and orthogonal projections `P_V, P_W` onto
`V` and `W = L · V`:
`dim W - dim V = ∑_i ‖P_W A_i (I - P_V)‖_F^2 ≥ 0`. -/
theorem doublyStochastic_trace_sos_identity {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n K)
    (hL : ∑ i : ι, A i * (A i)ᵀ = 1)
    (hR : ∑ i : ι, (A i)ᵀ * A i = 1)
    (V : Submodule K (n → K))
    (PV PW : Matrix n n K)
    (hPV : IsOrthProj PV V)
    (hPW : IsOrthProj PW (spaceImg (matSpan A) V)) :
    (Module.finrank K (spaceImg (matSpan A) V) : K) - (Module.finrank K V : K) =
      ∑ i : ι, frobSq (PW * A i * (1 - PV)) := by
  have hdimW : (Module.finrank K (spaceImg (matSpan A) V) : K) =
      ∑ i : ι, (PW * A i * (A i)ᵀ * PW).trace := by
    calc (Module.finrank K (spaceImg (matSpan A) V) : K)
        = PW.trace := hPW.2.2.2.symm
      _ = (PW * PW).trace := by rw [hPW.2.1]
      _ = (PW * 1 * PW).trace := by rw [Matrix.mul_one]
      _ = (PW * (∑ i : ι, A i * (A i)ᵀ) * PW).trace := by rw [hL]
      _ = (∑ i : ι, PW * A i * (A i)ᵀ * PW).trace := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ i : ι, (PW * A i * (A i)ᵀ * PW).trace := Matrix.trace_sum _ _
  have hdimV : (Module.finrank K V : K) =
      ∑ i : ι, (PW * A i * PV * (A i)ᵀ * PW).trace := by
    calc (Module.finrank K V : K)
        = PV.trace := hPV.2.2.2.symm
      _ = (PV * PV).trace := by rw [hPV.2.1]
      _ = (PV * 1 * PV).trace := by rw [Matrix.mul_one]
      _ = (PV * (∑ i : ι, (A i)ᵀ * A i) * PV).trace := by rw [hR]
      _ = (∑ i : ι, PV * (A i)ᵀ * A i * PV).trace := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      _ = ∑ i : ι, (PV * (A i)ᵀ * A i * PV).trace := Matrix.trace_sum _ _
      _ = ∑ i : ι, (PW * A i * PV * (A i)ᵀ * PW).trace := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmap : V.map (A i).mulVecLin ≤ spaceImg (matSpan A) V := by
            rw [spaceImg_matSpan]
            exact le_iSup (fun j => V.map (A j).mulVecLin) i
          have hPA : PW * A i * PV = A i * PV := orthProj_mul_eq_of_map_le hPV hPW (A i) hmap
          have hAP : PV * (A i)ᵀ * PW = PV * (A i)ᵀ := by
            have h := congrArg Matrix.transpose hPA
            simpa [Matrix.transpose_mul, hPV.1, hPW.1, Matrix.mul_assoc] using h
          calc (PV * (A i)ᵀ * A i * PV).trace
              = (PV * (A i)ᵀ * (A i * PV)).trace := by simp only [Matrix.mul_assoc]
            _ = (PV * (A i)ᵀ * (PW * A i * PV)).trace := by rw [hPA]
            _ = ((PV * (A i)ᵀ * PW) * (PW * A i * PV)).trace := by rw [hAP]
            _ = ((PW * A i * PV) * (PV * (A i)ᵀ * PW)).trace := Matrix.trace_mul_comm _ _
            _ = (PW * A i * (PV * PV) * (A i)ᵀ * PW).trace := by simp only [Matrix.mul_assoc]
            _ = (PW * A i * PV * (A i)ᵀ * PW).trace := by rw [hPV.2.1]
  rw [hdimW, hdimV, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← trace_mul_transpose_eq_frobSq, ← Matrix.trace_sub]
  congr 1
  have h1PV : (1 - PV) * (1 - PV)ᵀ = 1 - PV := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPV.1, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPV.2.1]
    abel
  calc PW * A i * (A i)ᵀ * PW - PW * A i * PV * (A i)ᵀ * PW
      = PW * A i * (1 - PV) * (A i)ᵀ * PW := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = PW * A i * ((1 - PV) * (1 - PV)ᵀ) * (A i)ᵀ * PW := by rw [h1PV]
    _ = PW * A i * (1 - PV) * (PW * A i * (1 - PV))ᵀ := by
        simp only [Matrix.transpose_mul, hPW.1, Matrix.mul_assoc]

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.doublyStochastic_trace_sos_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doublyStochastic_trace_sos_identity

/-- **Theorem 3.1(2–3) — Gurvits Doubly-Stochastic Full-Rank & Kempf–Ness Splitting:**
Over any linearly ordered field `K`, every doubly-stochastic tuple `A : ι → Matrix n n K`
has full noncommutative rank `ncRank (matSpan A) = |n|`. Moreover, a subspace `V` is tight
(`V ∈ OptimalShrunk`) iff `L · V⊥ ≤ (L · V)⊥`, in which case `V⊥ ∈ OptimalShrunk` as well. -/
theorem doublyStochastic_ncRank_full {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n K)
    (hL : ∑ i : ι, A i * (A i)ᵀ = 1)
    (hR : ∑ i : ι, (A i)ᵀ * A i = 1) :
    ncRank (matSpan A) = Fintype.card n ∧
    (∀ V : Submodule K (n → K),
      (V ∈ OptimalShrunk (matSpan A) ↔
        spaceImg (matSpan A) (dotOrth V) ≤ dotOrth (spaceImg (matSpan A) V)) ∧
      (V ∈ OptimalShrunk (matSpan A) → dotOrth V ∈ OptimalShrunk (matSpan A))) := by
  have hge_all : ∀ V : Submodule K (n → K),
      Module.finrank K V ≤ Module.finrank K (spaceImg (matSpan A) V) := by
    intro V
    obtain ⟨PV, hPV⟩ := exists_orthProj_orderedField V
    obtain ⟨PW, hPW⟩ := exists_orthProj_orderedField (spaceImg (matSpan A) V)
    have hsos := doublyStochastic_trace_sos_identity A hL hR V PV PW hPV hPW
    have hnonneg : (0 : K) ≤ ∑ i : ι, frobSq (PW * A i * (1 - PV)) :=
      Finset.sum_nonneg fun i _ => frobSq_nonneg _
    have hleK : (Module.finrank K V : K) ≤ (Module.finrank K (spaceImg (matSpan A) V) : K) := by
      linarith
    exact Nat.cast_le.mp hleK
  have hnc : ncRank (matSpan A) = Fintype.card n := by
    apply le_antisymm
    · simpa [Module.finrank_pi] using ncRank_le_finrank_cod (matSpan A)
    · obtain ⟨V, hV⟩ := exists_optimalShrunk (matSpan A)
      rw [← hV]
      unfold shrunkScore
      rw [Module.finrank_pi]
      have h1 := hge_all V
      have h2 : Module.finrank K V ≤ Fintype.card n := by
        simpa [Module.finrank_pi] using Submodule.finrank_le V
      omega
  refine ⟨hnc, fun V => ?_⟩
  have hopt_iff_eq : V ∈ OptimalShrunk (matSpan A) ↔
      Module.finrank K (spaceImg (matSpan A) V) = Module.finrank K V := by
    change shrunkScore (matSpan A) V = ncRank (matSpan A) ↔ _
    rw [hnc]
    unfold shrunkScore
    rw [Module.finrank_pi]
    have h1 := hge_all V
    have h2 : Module.finrank K V ≤ Fintype.card n := by
      simpa [Module.finrank_pi] using Submodule.finrank_le V
    omega
  have hsplit : V ∈ OptimalShrunk (matSpan A) ↔
      spaceImg (matSpan A) (dotOrth V) ≤ dotOrth (spaceImg (matSpan A) V) := by
    obtain ⟨PV, hPV⟩ := exists_orthProj_orderedField V
    obtain ⟨PW, hPW⟩ := exists_orthProj_orderedField (spaceImg (matSpan A) V)
    have hsos := doublyStochastic_trace_sos_identity A hL hR V PV PW hPV hPW
    rw [hopt_iff_eq]
    constructor
    · intro heq
      have hsum0 : ∑ i : ι, frobSq (PW * A i * (1 - PV)) = 0 := by
        rw [← hsos, heq, sub_self]
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => frobSq_nonneg _)] at hsum0
      rw [spaceImg_matSpan]
      refine iSup_le fun i => ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [← orthProj_range_one_sub hPV] at hu
      rcases hu with ⟨y, rfl⟩
      rw [← orthProj_ker_eq_dotOrth hPW, LinearMap.mem_ker]
      have hBi0 : PW * A i * (1 - PV) = 0 :=
        (frobSq_eq_zero_iff _).mp (hsum0 i (Finset.mem_univ i))
      change PW *ᵥ (A i *ᵥ ((1 - PV) *ᵥ y)) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hBi0, Matrix.zero_mulVec]
    · intro hle
      have hsum0 : ∑ i : ι, frobSq (PW * A i * (1 - PV)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => (frobSq_eq_zero_iff _).mpr ?_
        ext p q
        have hcol : (1 - PV) *ᵥ Pi.single q (1 : K) ∈ dotOrth V := by
          rw [← orthProj_range_one_sub hPV]
          exact ⟨Pi.single q 1, rfl⟩
        have him : A i *ᵥ ((1 - PV) *ᵥ Pi.single q 1) ∈ dotOrth (spaceImg (matSpan A) V) := by
          apply hle
          rw [spaceImg_matSpan]
          exact Submodule.mem_iSup_of_mem i ⟨_, hcol, rfl⟩
        rw [← orthProj_ker_eq_dotOrth hPW, LinearMap.mem_ker] at him
        have hmv : (PW * A i * (1 - PV)) *ᵥ Pi.single q (1 : K) = 0 := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          exact him
        have hpt := congrFun hmv p
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hpt
      have hsub0 : (Module.finrank K (spaceImg (matSpan A) V) : K) - (Module.finrank K V : K) = 0 :=
        hsos.trans hsum0
      exact Nat.cast_injective (sub_eq_zero.mp hsub0)
  refine ⟨hsplit, fun hVopt => ?_⟩
  have hle : spaceImg (matSpan A) (dotOrth V) ≤ dotOrth (spaceImg (matSpan A) V) :=
    hsplit.mp hVopt
  have hdim_eq : Module.finrank K (spaceImg (matSpan A) V) = Module.finrank K V :=
    hopt_iff_eq.mp hVopt
  have h1 := Submodule.finrank_mono hle
  have h2 := dotOrth_finrank_add V
  have h3 := dotOrth_finrank_add (spaceImg (matSpan A) V)
  have h4 := hge_all (dotOrth V)
  have hVperp_eq : Module.finrank K (spaceImg (matSpan A) (dotOrth V)) =
      Module.finrank K (dotOrth V) := by omega
  change shrunkScore (matSpan A) (dotOrth V) = ncRank (matSpan A)
  rw [hnc]
  unfold shrunkScore
  rw [Module.finrank_pi, hVperp_eq]
  have h5 : Module.finrank K (dotOrth V) ≤ Fintype.card n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (dotOrth V)
  omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.doublyStochastic_ncRank_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doublyStochastic_ncRank_full

/-- Positive semidefiniteness `∀ x, 0 ≤ ⟨x, M x⟩` over any linearly ordered field `K`. -/
def IsPSD {n : Type*} [Fintype n] (M : Matrix n n K) : Prop :=
  ∀ x : n → K, 0 ≤ dotProduct x (M *ᵥ x)

private lemma trace_symm_mul_psd_nonneg {n : Type*} [Fintype n]
    {P M : Matrix n n K} (hPT : Pᵀ = P) (hM : IsPSD M) :
    0 ≤ (P * M * P).trace := by
  have heq : (P * M * P).trace = ∑ j : n, dotProduct (P.col j) (M *ᵥ P.col j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hPja : P j a = P a j := by
      have := congrFun (congrFun hPT a) j
      simpa using this
    simp only [Matrix.transpose_apply]
    rw [hPja]
    ring
  rw [heq]
  exact Finset.sum_nonneg fun j _ => hM (P.col j)

/-- **Theorem 3.2 — Gurvits Quantitative `ε < 1 / (2n - 1)` Exact Stopping Certification:**
Over any linearly ordered field `K`, if `∑ A_iᵀ A_i ⪰ (1 - ε) I` and `∑ A_i A_iᵀ ⪯ (1 + ε) I`
with `0 ≤ ε < 1 / (2n - 1)` (`n = |n| ≥ 1`), then `ncRank (matSpan A) = n` exactly! -/
theorem epsDoublyStochastic_ncRank_full {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n K) (ε : K)
    (hn : 0 < Fintype.card n)
    (hε0 : 0 ≤ ε)
    (hε : ε < 1 / (2 * (Fintype.card n : K) - 1))
    (hR : IsPSD ((∑ i : ι, (A i)ᵀ * A i) - (1 - ε) • (1 : Matrix n n K)))
    (hL : IsPSD ((1 + ε) • (1 : Matrix n n K) - ∑ i : ι, A i * (A i)ᵀ)) :
    ncRank (matSpan A) = Fintype.card n := by
  have h2n_pos : (0 : K) < 2 * (Fintype.card n : K) - 1 := by
    have h1 : (1 : K) ≤ (Fintype.card n : K) := by exact_mod_cast hn
    linarith
  have hε_mul : ε * (2 * (Fintype.card n : K) - 1) < 1 := (lt_div_iff₀ h2n_pos).mp hε
  have hge_all : ∀ V : Submodule K (n → K),
      Module.finrank K V ≤ Module.finrank K (spaceImg (matSpan A) V) := by
    intro V
    obtain ⟨PV, hPV⟩ := exists_orthProj_orderedField V
    obtain ⟨PW, hPW⟩ := exists_orthProj_orderedField (spaceImg (matSpan A) V)
    have h1 : 0 ≤ (PV * ((∑ i : ι, (A i)ᵀ * A i) - (1 - ε) • (1 : Matrix n n K)) * PV).trace :=
      trace_symm_mul_psd_nonneg hPV.1 hR
    have h2 : 0 ≤ (PW * ((1 + ε) • (1 : Matrix n n K) - ∑ i : ι, A i * (A i)ᵀ) * PW).trace :=
      trace_symm_mul_psd_nonneg hPW.1 hL
    have hleft : (1 - ε) * (Module.finrank K V : K) ≤
        ∑ i : ι, (PW * A i * PV * (A i)ᵀ * PW).trace := by
      have htr1 : (PV * ((∑ i : ι, (A i)ᵀ * A i) - (1 - ε) • (1 : Matrix n n K)) * PV).trace =
          (∑ i : ι, (PV * (A i)ᵀ * A i * PV).trace) - (1 - ε) * (Module.finrank K V : K) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.trace_sum]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPV.2.1, Matrix.trace_smul,
          hPV.2.2.2, smul_eq_mul, Matrix.mul_assoc]
      have heq_mid : ∑ i : ι, (PV * (A i)ᵀ * A i * PV).trace =
          ∑ i : ι, (PW * A i * PV * (A i)ᵀ * PW).trace := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmap : V.map (A i).mulVecLin ≤ spaceImg (matSpan A) V := by
          rw [spaceImg_matSpan]
          exact le_iSup (fun j => V.map (A j).mulVecLin) i
        have hPA : PW * A i * PV = A i * PV := orthProj_mul_eq_of_map_le hPV hPW (A i) hmap
        calc (PV * (A i)ᵀ * A i * PV).trace
            = (PV * (A i)ᵀ * (A i * PV)).trace := by simp only [Matrix.mul_assoc]
          _ = (PV * (A i)ᵀ * (PW * A i * PV)).trace := by rw [hPA]
          _ = ((PW * A i * PV) * (PV * (A i)ᵀ * PW)).trace := by
              have hAP : PV * (A i)ᵀ * PW = PV * (A i)ᵀ := by
                have h := congrArg Matrix.transpose hPA
                simpa [Matrix.transpose_mul, hPV.1, hPW.1, Matrix.mul_assoc] using h
              calc (PV * (A i)ᵀ * (PW * A i * PV)).trace
                  = ((PV * (A i)ᵀ * PW) * (PW * A i * PV)).trace := by
                    rw [hAP]
                _ = ((PW * A i * PV) * (PV * (A i)ᵀ * PW)).trace := Matrix.trace_mul_comm _ _
          _ = (PW * A i * (PV * PV) * (A i)ᵀ * PW).trace := by simp only [Matrix.mul_assoc]
          _ = (PW * A i * PV * (A i)ᵀ * PW).trace := by rw [hPV.2.1]
      linarith
    have hmid : ∑ i : ι, (PW * A i * PV * (A i)ᵀ * PW).trace ≤
        ∑ i : ι, (PW * A i * (A i)ᵀ * PW).trace := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hdiff : (PW * A i * (A i)ᵀ * PW).trace - (PW * A i * PV * (A i)ᵀ * PW).trace =
          frobSq (PW * A i * (1 - PV)) := by
        rw [← trace_mul_transpose_eq_frobSq, ← Matrix.trace_sub]
        congr 1
        have h1PV : (1 - PV) * (1 - PV)ᵀ = 1 - PV := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, hPV.1, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hPV.2.1]
          abel
        calc PW * A i * (A i)ᵀ * PW - PW * A i * PV * (A i)ᵀ * PW
            = PW * A i * (1 - PV) * (A i)ᵀ * PW := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          _ = PW * A i * ((1 - PV) * (1 - PV)ᵀ) * (A i)ᵀ * PW := by rw [h1PV]
          _ = PW * A i * (1 - PV) * (PW * A i * (1 - PV))ᵀ := by
              simp only [Matrix.transpose_mul, hPW.1, Matrix.mul_assoc]
      linarith [frobSq_nonneg (PW * A i * (1 - PV))]
    have hright : ∑ i : ι, (PW * A i * (A i)ᵀ * PW).trace ≤
        (1 + ε) * (Module.finrank K (spaceImg (matSpan A) V) : K) := by
      have htr2 : (PW * ((1 + ε) • (1 : Matrix n n K) - ∑ i : ι, A i * (A i)ᵀ) * PW).trace =
          (1 + ε) * (Module.finrank K (spaceImg (matSpan A) V) : K) -
            ∑ i : ι, (PW * A i * (A i)ᵀ * PW).trace := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sum, Matrix.sum_mul,
          Matrix.trace_sum]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPW.2.1, Matrix.trace_smul,
          hPW.2.2.2, smul_eq_mul, Matrix.mul_assoc]
      linarith
    have hcomb : (1 - ε) * (Module.finrank K V : K) ≤
        (1 + ε) * (Module.finrank K (spaceImg (matSpan A) V) : K) := by linarith
    by_contra hlt
    push Not at hlt
    have hk_le_n : Module.finrank K V ≤ Fintype.card n := by
      simpa [Module.finrank_pi] using Submodule.finrank_le V
    have hw_le :
        (Module.finrank K (spaceImg (matSpan A) V) : K) + 1 ≤ (Module.finrank K V : K) := by
      exact_mod_cast hlt
    have hk_le_nK : (Module.finrank K V : K) ≤ (Fintype.card n : K) := by exact_mod_cast hk_le_n
    have hstep1 : (1 + ε) * ((Module.finrank K (spaceImg (matSpan A) V) : K) + 1) ≤
        (1 + ε) * (Module.finrank K V : K) :=
      mul_le_mul_of_nonneg_left hw_le (by linarith)
    have hstep2 : 1 ≤ ε * (2 * (Module.finrank K V : K) - 1) := by linarith
    have hstep3 : ε * (2 * (Module.finrank K V : K) - 1) ≤ ε * (2 * (Fintype.card n : K) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hε0
    linarith
  apply le_antisymm
  · simpa [Module.finrank_pi] using ncRank_le_finrank_cod (matSpan A)
  · obtain ⟨V, hV⟩ := exists_optimalShrunk (matSpan A)
    rw [← hV]
    unfold shrunkScore
    rw [Module.finrank_pi]
    have h1 := hge_all V
    have h2 : Module.finrank K V ≤ Fintype.card n := by
      simpa [Module.finrank_pi] using Submodule.finrank_le V
    omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.epsDoublyStochastic_ncRank_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms epsDoublyStochastic_ncRank_full

end GurvitsScaling

/-! ### Directed Quivers, Kronecker Dictionary, Schofield Semi-Invariants, & King's 1-PS -/

section Quivers

/-- A directed quiver on vertex type `Q0` and arrow type `Q1`. -/
structure QuiverData (Q0 Q1 : Type*) where
  /-- Source (tail) vertex of each arrow. -/
  tail : Q1 → Q0
  /-- Target (head) vertex of each arrow. -/
  head : Q1 → Q0

/-- A representation of quiver `Q` of dimension vector `α : Q0 → ℕ` over a ring `R`. -/
structure QuiverRep {Q0 Q1 : Type*} (Q : QuiverData Q0 Q1) (R : Type*) (α : Q0 → ℕ) where
  /-- Matrix assigned to each arrow `a : Q1`. -/
  arrow : (a : Q1) → Matrix (Fin (α (Q.head a))) (Fin (α (Q.tail a))) R

private lemma QuiverRep.ext {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {R : Type*} {α : Q0 → ℕ}
    {M₁ M₂ : QuiverRep Q R α} (h : ∀ a, M₁.arrow a = M₂.arrow a) : M₁ = M₂ := by
  cases M₁; cases M₂; congr; exact funext h

/-- A subrepresentation `N ≤ M` of a quiver representation over a field `K`. -/
structure Subrep {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {K : Type*} [Field K] {α : Q0 → ℕ}
    (M : QuiverRep Q K α) where
  /-- Subspace `N_v ≤ K^{α(v)}` at each vertex `v`. -/
  space : (v : Q0) → Submodule K (Fin (α v) → K)
  /-- Arrow invariance `M_a(N_{t(a)}) ≤ N_{h(a)}`. -/
  closed : ∀ a : Q1, (space (Q.tail a)).map (M.arrow a).mulVecLin ≤ space (Q.head a)

/-- Dimension vector of a subrepresentation `N`. -/
noncomputable def Subrep.dimVec {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {K : Type*} [Field K]
    {α : Q0 → ℕ} {M : QuiverRep Q K α} (N : Subrep M) (v : Q0) : ℕ :=
  Module.finrank K (N.space v)

/-- Linear weight pairing `θ · d = ∑ v, θ(v) * d(v)`. -/
def weightPair {Q0 : Type*} [Fintype Q0] (θ : Q0 → ℤ) (d : Q0 → ℕ) : ℤ :=
  ∑ v : Q0, θ v * (d v : ℤ)

/-- King's `θ`-semistability: `θ · α = 0` and `θ · dim(N) ≤ 0` for every subrepresentation `N`. -/
def IsThetaSemistable {Q0 Q1 : Type*} [Fintype Q0] {Q : QuiverData Q0 Q1}
    {K : Type*} [Field K] {α : Q0 → ℕ} (θ : Q0 → ℤ) (M : QuiverRep Q K α) : Prop :=
  weightPair θ α = 0 ∧ ∀ N : Subrep M, weightPair θ N.dimVec ≤ 0

/-- The `m`-arrow Kronecker quiver `K_m` (`0 → 1` with `m` parallel arrows). -/
def kroneckerQuiver (m : ℕ) : QuiverData (Fin 2) (Fin m) where
  tail _ := 0
  head _ := 1

/-- Kronecker quiver representation associated to an `m`-tuple of `n × n` matrices. -/
def kroneckerRep {K : Type*} {m n : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) K) :
    QuiverRep (kroneckerQuiver m) K (fun _ => n) where
  arrow a := A a

/-- **Theorem 3.4(1) — Exact Kronecker Quiver Semistability Dictionary:**
Over **every** field `K`, a matrix tuple `A : Fin m → M_n(K)` gives a `(1, -1)`-semistable
representation of `K_m` if and only if `ncRank (matSpan A) = n`. -/
theorem kronecker_semistable_iff_ncRank {K : Type*} [Field K] {m n : ℕ}
    (A : Fin m → Matrix (Fin n) (Fin n) K) :
    IsThetaSemistable (![1, -1] : Fin 2 → ℤ) (kroneckerRep A) ↔
      ncRank (matSpan A) = n := by
  have hzero : weightPair (![1, -1] : Fin 2 → ℤ) (fun _ => n) = 0 := by
    simp [weightPair, Fin.sum_univ_two]
  constructor
  · rintro ⟨_, hsemi⟩
    apply le_antisymm
    · simpa [Module.finrank_pi] using ncRank_le_finrank_cod (matSpan A)
    · obtain ⟨V, hV⟩ := exists_optimalShrunk (matSpan A)
      let N : Subrep (kroneckerRep A) :=
        { space := fun i => if i = 0 then V else spaceImg (matSpan A) V
          closed := fun a => by
            dsimp [kroneckerQuiver, kroneckerRep]
            rw [spaceImg_matSpan]
            exact le_iSup (fun j => V.map (A j).mulVecLin) a }
      have hN := hsemi N
      have hN' :
          (Module.finrank K V : ℤ) - (Module.finrank K (spaceImg (matSpan A) V) : ℤ) ≤ 0 := by
        simpa [weightPair, Fin.sum_univ_two, Subrep.dimVec, N] using hN
      rw [← hV]
      unfold shrunkScore
      rw [Module.finrank_pi, Fintype.card_fin]
      have hVle : Module.finrank K V ≤ n := by
        simpa [Module.finrank_pi] using Submodule.finrank_le V
      omega
  · intro hnc
    refine ⟨hzero, fun N => ?_⟩
    have himg : spaceImg (matSpan A) (N.space 0) ≤ N.space 1 := by
      rw [spaceImg_matSpan]
      exact iSup_le fun a => N.closed a
    have hfin := Submodule.finrank_mono himg
    have hle := ncRank_le_shrunkScore (matSpan A) (N.space 0)
    rw [hnc] at hle
    unfold shrunkScore at hle
    rw [Module.finrank_pi, Fintype.card_fin] at hle
    have h0le : Module.finrank K (N.space 0) ≤ n := by
      simpa [Module.finrank_pi] using Submodule.finrank_le (N.space 0)
    simp only [weightPair, Fin.sum_univ_two, Subrep.dimVec, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, neg_mul]
    omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.kronecker_semistable_iff_ncRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kronecker_semistable_iff_ncRank

/-- Change-of-basis `GL(α)` action on quiver representations:
`(g · M)_a = g_{h(a)} M_a g_{t(a)}⁻¹`. -/
def quiverAct {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {R : Type*} [CommRing R] {α : Q0 → ℕ}
    (g : (v : Q0) → Matrix.GeneralLinearGroup (Fin (α v)) R) (M : QuiverRep Q R α) :
    QuiverRep Q R α where
  arrow a := (g (Q.head a)).val * M.arrow a * (g (Q.tail a)).inv

/-- Euler–Ringel weight vector `θ_β(v) = β(v) - ∑_{h(a) = v} β(t(a))`. -/
def schofieldWeight {Q0 Q1 : Type*} [DecidableEq Q0] [Fintype Q1]
    (Q : QuiverData Q0 Q1) (β : Q0 → ℕ) (v : Q0) : ℤ :=
  (β v : ℤ) - ∑ a ∈ Finset.univ.filter (fun a => Q.head a = v), (β (Q.tail a) : ℤ)

/-- Domain `⊕_v Hom(R_v, M_v)` of Schofield's canonical map `d^R_M`. -/
abbrev SchofieldDom {Q0 Q1 : Type*} (_Q : QuiverData Q0 Q1) (K : Type*) (α β : Q0 → ℕ) :=
  (v : Q0) → Matrix (Fin (α v)) (Fin (β v)) K

/-- Codomain `⊕_a Hom(R_{t(a)}, M_{h(a)})` of Schofield's canonical map `d^R_M`. -/
abbrev SchofieldCod {Q0 Q1 : Type*} (Q : QuiverData Q0 Q1) (K : Type*) (α β : Q0 → ℕ) :=
  (a : Q1) → Matrix (Fin (α (Q.head a))) (Fin (β (Q.tail a))) K

/-- Schofield–Derksen–Weyman canonical map
`d^R_M(φ)_a = M_a * φ_{t(a)} - φ_{h(a)} * R_a`. -/
def schofieldMap {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {K : Type*} [Field K] {α β : Q0 → ℕ}
    (R : QuiverRep Q K β) (M : QuiverRep Q K α) :
    SchofieldDom Q K α β →ₗ[K] SchofieldCod Q K α β where
  toFun φ a := M.arrow a * φ (Q.tail a) - φ (Q.head a) * R.arrow a
  map_add' φ₁ φ₂ := by
    ext a i j
    simp [Matrix.mul_add, Matrix.add_mul]
    ring
  map_smul' c φ := by
    ext a i j
    simp [Matrix.mul_smul, Matrix.smul_mul]
    ring

private lemma weightPair_schofieldWeight {Q0 Q1 : Type*} [Fintype Q0] [DecidableEq Q0] [Fintype Q1]
    (Q : QuiverData Q0 Q1) (α β : Q0 → ℕ) :
    weightPair (schofieldWeight Q β) α =
      (∑ v : Q0, (β v : ℤ) * (α v : ℤ)) -
        ∑ a : Q1, (β (Q.tail a) : ℤ) * (α (Q.head a) : ℤ) := by
  unfold weightPair schofieldWeight
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Q1))
    (t := (Finset.univ : Finset Q0)) (g := Q.head)
    (f := fun a => (β (Q.tail a) : ℤ) * (α (Q.head a) : ℤ))
    (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a ha => ?_
  rw [(Finset.mem_filter.mp ha).2]

private lemma det_pi_dep {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, FiniteDimensional K (M i)] (f : ∀ i : ι, M i →ₗ[K] M i) :
    LinearMap.det (LinearMap.pi fun i : ι => (f i).comp (LinearMap.proj i)) =
      ∏ i : ι, LinearMap.det (f i) := by
  classical
  suffices h : ∀ s : Finset ι,
      LinearMap.det (LinearMap.pi fun i : s => (f i.1).comp (LinearMap.proj i)) =
        ∏ i ∈ s, LinearMap.det (f i) by
    let e : ((i : ι) → M i) ≃ₗ[K] ((i : ↥(Finset.univ : Finset ι)) → M i.1) :=
      { toFun := fun x i => x i.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x i => x ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hconj : LinearMap.pi (fun i : ι => (f i).comp (LinearMap.proj i)) =
        e.symm.toLinearMap.comp
          ((LinearMap.pi fun i : ↥(Finset.univ : Finset ι) => (f i.1).comp (LinearMap.proj i)).comp
            e.symm.symm.toLinearMap) := by
      refine LinearMap.ext fun x => ?_
      funext i
      rfl
    rw [hconj, LinearMap.det_conj _ e.symm, h Finset.univ]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : Subsingleton ((i : ↥(∅ : Finset ι)) → M i.1) :=
      ⟨fun x y => funext fun ⟨i, hi⟩ => (Finset.notMem_empty i hi).elim⟩
    have h1 : LinearMap.pi (fun i : ↥(∅ : Finset ι) => (f i.1).comp (LinearMap.proj i)) = 1 :=
      Subsingleton.elim _ _
    rw [h1, map_one, Finset.prod_empty]
  | @insert a s ha ih =>
    let e : ((i : ↥(insert a s)) → M i.1) ≃ₗ[K] M a × ((i : ↥s) → M i.1) :=
      { toFun := fun x => (x ⟨a, Finset.mem_insert_self a s⟩,
          fun i => x ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p i =>
          if h : i.1 = a then h.symm ▸ p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun x => funext fun ⟨i, hi⟩ => by
          dsimp
          split_ifs with h
          · subst h; rfl
          · rfl
        right_inv := fun ⟨y, z⟩ => Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          simp [hne]) }
    have hconj : LinearMap.pi (fun i : ↥(insert a s) => (f i.1).comp (LinearMap.proj i)) =
        e.symm.toLinearMap.comp
          ((LinearMap.prodMap (f a)
            (LinearMap.pi fun i : ↥s => (f i.1).comp (LinearMap.proj i))).comp
              e.symm.symm.toLinearMap) := by
      refine LinearMap.ext fun x => funext fun ⟨i, hi⟩ => ?_
      dsimp [e]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [hconj, LinearMap.det_conj _ e.symm, LinearMap.det_prodMap, ih, Finset.prod_insert ha]

private lemma det_leftMul_matrix {K : Type*} [Field K] {a b : ℕ} (G : Matrix (Fin a) (Fin a) K) :
    LinearMap.det
      ({ toFun := fun X : Matrix (Fin a) (Fin b) K => G * X
         map_add' := fun _ _ => Matrix.mul_add _ _ _
         map_smul' := fun _ _ => Matrix.mul_smul _ _ _ } :
        Matrix (Fin a) (Fin b) K →ₗ[K] Matrix (Fin a) (Fin b) K) =
      G.det ^ b := by
  let e : Matrix (Fin a) (Fin b) K ≃ₗ[K] (Fin b → Fin a → K) :=
    { toFun := fun X j i => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun Y i j => Y j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hconj :
      ({ toFun := fun X : Matrix (Fin a) (Fin b) K => G * X
         map_add' := fun _ _ => Matrix.mul_add _ _ _
         map_smul' := fun _ _ => Matrix.mul_smul _ _ _ } :
        Matrix (Fin a) (Fin b) K →ₗ[K] Matrix (Fin a) (Fin b) K) =
      e.symm.toLinearMap.comp
        ((LinearMap.pi fun j : Fin b => G.mulVecLin.comp (LinearMap.proj j)).comp
          e.symm.symm.toLinearMap) := by
    refine LinearMap.ext fun X => ?_
    ext i j
    change (G * X) i j = (G *ᵥ fun k => X k j) i
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hconj, LinearMap.det_conj _ e.symm, LinearMap.det_pi]
  have hdet_mulVec : LinearMap.det G.mulVecLin = G.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun K (Fin a))]
    congr 1
    ext i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simp [hdet_mulVec]

/-- Square Schofield determinantal semi-invariant `det(d^R_M)` relative to a fixed linear
equivalence `e : SchofieldCod Q K α β ≃ₗ[K] SchofieldDom Q K α β` (which exists whenever
`weightPair (schofieldWeight Q β) α = 0`). -/
noncomputable def schofieldDet {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {K : Type*} [Field K]
    {α β : Q0 → ℕ}
    (e : SchofieldCod Q K α β ≃ₗ[K] SchofieldDom Q K α β)
    (R : QuiverRep Q K β) (M : QuiverRep Q K α) : K :=
  LinearMap.det (e.toLinearMap.comp (schofieldMap R M))

/-- **Theorem 3.4(3) — Schofield–Derksen–Weyman Semi-Invariance & Semistability Certification:**
Over **every** field `K`, for any finite quiver `Q`, auxiliary representation `R` of dimension
vector `β` satisfying Euler–Ringel orthogonality `θ_β · α = 0`, and any linear identification
`e : SchofieldCod ≃ₗ SchofieldDom`:
1. **Exact `GL(α)` Semi-Invariance:** for every `g ∈ GL(α)`,
   `det(d^R_{g · M}) = (∏_v (det g_v)^{-θ_β(v)}) · det(d^R_M)`.
2. **4-Line Semistability Certification:** if `det(d^R_M) ≠ 0`, then `M` is `θ_β`-semistable! -/
theorem quiver_schofield_semiInvariant_semistable {Q0 Q1 : Type*} [Fintype Q0] [DecidableEq Q0]
    [Fintype Q1] {Q : QuiverData Q0 Q1} {K : Type*} [Field K] {α β : Q0 → ℕ}
    (e : SchofieldCod Q K α β ≃ₗ[K] SchofieldDom Q K α β)
    (hθ : weightPair (schofieldWeight Q β) α = 0)
    (R : QuiverRep Q K β) (M : QuiverRep Q K α) :
    (∀ g : (v : Q0) → Matrix.GeneralLinearGroup (Fin (α v)) K,
      schofieldDet e R (quiverAct g M) =
        (∏ v : Q0, (g v).val.det ^ (-schofieldWeight Q β v)) *
          schofieldDet e R M) ∧
    (schofieldDet e R M ≠ 0 → IsThetaSemistable (schofieldWeight Q β) M) := by
  constructor
  · intro g
    let actDom : SchofieldDom Q K α β ≃ₗ[K] SchofieldDom Q K α β :=
      { toFun := fun φ v => (g v).val * φ v
        map_add' := fun _ _ => by ext v i j; simp [Matrix.mul_add]
        map_smul' := fun _ _ => by ext v i j; simp [Matrix.mul_smul]
        invFun := fun φ v => (g v).inv * φ v
        left_inv := fun φ => by ext v i j; simp [← Matrix.mul_assoc]
        right_inv := fun φ => by ext v i j; simp [← Matrix.mul_assoc] }
    let actCod : SchofieldCod Q K α β ≃ₗ[K] SchofieldCod Q K α β :=
      { toFun := fun ψ a => (g (Q.head a)).val * ψ a
        map_add' := fun _ _ => by ext a i j; simp [Matrix.mul_add]
        map_smul' := fun _ _ => by ext a i j; simp [Matrix.mul_smul]
        invFun := fun ψ a => (g (Q.head a)).inv * ψ a
        left_inv := fun ψ => by ext a i j; simp [← Matrix.mul_assoc]
        right_inv := fun ψ => by ext a i j; simp [← Matrix.mul_assoc] }
    have hequiv : schofieldMap R (quiverAct g M) =
        actCod.toLinearMap.comp ((schofieldMap R M).comp actDom.symm.toLinearMap) := by
      refine LinearMap.ext fun φ => ?_
      ext a i j
      change ((g (Q.head a)).val * M.arrow a * (g (Q.tail a)).inv * φ (Q.tail a) -
          φ (Q.head a) * R.arrow a) i j =
        ((g (Q.head a)).val * (M.arrow a * ((g (Q.tail a)).inv * φ (Q.tail a)) -
          ((g (Q.head a)).inv * φ (Q.head a)) * R.arrow a)) i j
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, (g (Q.head a)).val_inv, Matrix.one_mul]
    have hcomp : e.toLinearMap.comp (schofieldMap R (quiverAct g M)) =
        (e.toLinearMap.comp (actCod.toLinearMap.comp e.symm.toLinearMap)).comp
          ((e.toLinearMap.comp (schofieldMap R M)).comp actDom.symm.toLinearMap) := by
      rw [hequiv]
      refine LinearMap.ext fun φ => ?_
      simp
    have hdetDom : LinearMap.det actDom.toLinearMap =
        ∏ v : Q0, (g v).val.det ^ (β v) := by
      have hpi := det_pi_dep (K := K) (ι := Q0)
        (M := fun v => Matrix (Fin (α v)) (Fin (β v)) K)
        (fun v =>
          { toFun := fun X => (g v).val * X
            map_add' := fun _ _ => Matrix.mul_add _ _ _
            map_smul' := fun _ _ => Matrix.mul_smul _ _ _ })
      have heq_f : actDom.toLinearMap =
          LinearMap.pi fun v : Q0 =>
            ({ toFun := fun X => (g v).val * X
               map_add' := fun _ _ => Matrix.mul_add _ _ _
               map_smul' := fun _ _ => Matrix.mul_smul _ _ _ } :
              Matrix (Fin (α v)) (Fin (β v)) K →ₗ[K] Matrix (Fin (α v)) (Fin (β v)) K).comp
              (LinearMap.proj v) := by
        refine LinearMap.ext fun φ => ?_
        ext v i j
        rfl
      rw [heq_f, hpi]
      exact Finset.prod_congr rfl fun v _ => det_leftMul_matrix _
    have hdetCod : LinearMap.det actCod.toLinearMap =
        ∏ a : Q1, (g (Q.head a)).val.det ^ (β (Q.tail a)) := by
      have hpi := det_pi_dep (K := K) (ι := Q1)
        (M := fun a => Matrix (Fin (α (Q.head a))) (Fin (β (Q.tail a))) K)
        (fun a =>
          { toFun := fun X => (g (Q.head a)).val * X
            map_add' := fun _ _ => Matrix.mul_add _ _ _
            map_smul' := fun _ _ => Matrix.mul_smul _ _ _ })
      have heq_f : actCod.toLinearMap =
          LinearMap.pi fun a : Q1 =>
            ({ toFun := fun X => (g (Q.head a)).val * X
               map_add' := fun _ _ => Matrix.mul_add _ _ _
               map_smul' := fun _ _ => Matrix.mul_smul _ _ _ } :
              Matrix (Fin (α (Q.head a))) (Fin (β (Q.tail a))) K →ₗ[K]
                Matrix (Fin (α (Q.head a))) (Fin (β (Q.tail a))) K).comp
              (LinearMap.proj a) := by
        refine LinearMap.ext fun ψ => ?_
        ext a i j
        rfl
      rw [heq_f, hpi]
      exact Finset.prod_congr rfl fun a _ => det_leftMul_matrix _
    have hdet_inv :
        LinearMap.det actDom.symm.toLinearMap * LinearMap.det actDom.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have h1 : actDom.symm.toLinearMap.comp actDom.toLinearMap = 1 := by
        refine LinearMap.ext fun φ => ?_
        simp
      rw [h1, map_one]
    have hdet_ne : ∀ v : Q0, (g v).val.det ≠ 0 := fun v =>
      ((Matrix.isUnit_iff_isUnit_det _).mp (g v).isUnit).ne_zero
    have hdet_symm : LinearMap.det actDom.symm.toLinearMap =
        (∏ v : Q0, (g v).val.det ^ (β v))⁻¹ := by
      rw [← hdetDom]
      exact eq_inv_of_mul_eq_one_left hdet_inv
    have hprod_eq :
        (∏ a : Q1, (g (Q.head a)).val.det ^ (β (Q.tail a))) *
          (∏ v : Q0, (g v).val.det ^ (β v))⁻¹ =
        ∏ v : Q0, (g v).val.det ^ (-schofieldWeight Q β v) := by
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset Q1))
        (t := (Finset.univ : Finset Q0)) (g := Q.head)
        (f := fun a => (g (Q.head a)).val.det ^ (β (Q.tail a)))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hinner :
          (∏ a ∈ Finset.univ.filter (fun a => Q.head a = v),
            (g (Q.head a)).val.det ^ (β (Q.tail a))) =
          (g v).val.det ^
            (∑ a ∈ Finset.univ.filter (fun a => Q.head a = v), β (Q.tail a)) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun a ha => ?_
        rw [(Finset.mem_filter.mp ha).2]
      rw [hinner]
      have hneg_w : -schofieldWeight Q β v =
          ((∑ a ∈ Finset.univ.filter (fun a => Q.head a = v), β (Q.tail a) : ℕ) : ℤ) -
            (β v : ℤ) := by
        unfold schofieldWeight
        push_cast
        ring
      rw [hneg_w, zpow_sub₀ (hdet_ne v), zpow_natCast, zpow_natCast, div_eq_mul_inv]
    unfold schofieldDet
    rw [hcomp, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, hdetCod, hdet_symm]
    calc (∏ a : Q1, (g (Q.head a)).val.det ^ (β (Q.tail a))) *
          (LinearMap.det (e.toLinearMap.comp (schofieldMap R M)) *
            (∏ v : Q0, (g v).val.det ^ (β v))⁻¹)
        = ((∏ a : Q1, (g (Q.head a)).val.det ^ (β (Q.tail a))) *
            (∏ v : Q0, (g v).val.det ^ (β v))⁻¹) *
            LinearMap.det (e.toLinearMap.comp (schofieldMap R M)) := by ring
      _ = (∏ v : Q0, (g v).val.det ^ (-schofieldWeight Q β v)) *
            LinearMap.det (e.toLinearMap.comp (schofieldMap R M)) := by rw [hprod_eq]
  · intro hdet_ne
    refine ⟨hθ, fun N => ?_⟩
    have hker_bot : LinearMap.ker (e.toLinearMap.comp (schofieldMap R M)) = ⊥ := by
      by_contra hne
      exact hdet_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hne)
    have hinj : Function.Injective (schofieldMap R M) := by
      intro φ₁ φ₂ hφ
      have hsub : φ₁ - φ₂ ∈ LinearMap.ker (e.toLinearMap.comp (schofieldMap R M)) := by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, map_sub, hφ, sub_self, map_zero]
      rw [hker_bot, Submodule.mem_bot] at hsub
      exact sub_eq_zero.mp hsub
    let DomN : Submodule K (SchofieldDom Q K α β) :=
      { carrier := { φ | ∀ (v : Q0) (j : Fin (β v)), (φ v).col j ∈ N.space v }
        zero_mem' := fun v _ => by
          change (fun _ => (0 : K)) ∈ N.space v
          exact (N.space v).zero_mem
        add_mem' := fun {φ₁ φ₂} h₁ h₂ v j => (N.space v).add_mem (h₁ v j) (h₂ v j)
        smul_mem' := fun c {φ} h v j => (N.space v).smul_mem c (h v j) }
    let CodN : Submodule K (SchofieldCod Q K α β) :=
      { carrier := { ψ | ∀ (a : Q1) (j : Fin (β (Q.tail a))), (ψ a).col j ∈ N.space (Q.head a) }
        zero_mem' := fun a _ => by
          change (fun _ => (0 : K)) ∈ N.space (Q.head a)
          exact (N.space (Q.head a)).zero_mem
        add_mem' := fun {ψ₁ ψ₂} h₁ h₂ a j => (N.space (Q.head a)).add_mem (h₁ a j) (h₂ a j)
        smul_mem' := fun c {ψ} h a j => (N.space (Q.head a)).smul_mem c (h a j) }
    have hmaps : ∀ φ ∈ DomN, schofieldMap R M φ ∈ CodN := by
      intro φ hφ a j
      have hcol : ((schofieldMap R M φ) a).col j =
          (M.arrow a) *ᵥ (φ (Q.tail a)).col j -
            ∑ l : Fin (β (Q.head a)), R.arrow a l j • (φ (Q.head a)).col l := by
        ext i
        simp only [schofieldMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col,
          Matrix.transpose_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [hcol]
      refine (N.space (Q.head a)).sub_mem ?_ ?_
      · exact N.closed a ⟨(φ (Q.tail a)).col j, hφ (Q.tail a) j, rfl⟩
      · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hφ (Q.head a) l)
    let res : DomN →ₗ[K] CodN :=
      { toFun := fun φ => ⟨schofieldMap R M φ.1, hmaps φ.1 φ.2⟩
        map_add' := fun _ _ => by apply Subtype.ext; exact map_add _ _ _
        map_smul' := fun _ _ => by apply Subtype.ext; exact map_smul _ _ _ }
    have hres_inj : Function.Injective res := fun x y hxy =>
      Subtype.ext (hinj (congrArg Subtype.val hxy))
    have hfin_le := LinearMap.finrank_le_finrank_of_injective hres_inj
    let eDom : DomN ≃ₗ[K] ((v : Q0) → Fin (β v) → N.space v) :=
      { toFun := fun φ v j => ⟨(φ.1 v).col j, φ.2 v j⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨fun v => Matrix.of fun i j => (f v j).1 i, fun v j => (f v j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eCod : CodN ≃ₗ[K] ((a : Q1) → Fin (β (Q.tail a)) → N.space (Q.head a)) :=
      { toFun := fun ψ a j => ⟨(ψ.1 a).col j, ψ.2 a j⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          ⟨fun a => Matrix.of fun i j => (f a j).1 i, fun a j => (f a j).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfinDom : Module.finrank K DomN = ∑ v : Q0, β v * N.dimVec v := by
      rw [eDom.finrank_eq]
      simp [Module.finrank_pi_fintype, Subrep.dimVec]
    have hfinCod : Module.finrank K CodN = ∑ a : Q1, β (Q.tail a) * N.dimVec (Q.head a) := by
      rw [eCod.finrank_eq]
      simp [Module.finrank_pi_fintype, Subrep.dimVec]
    rw [hfinDom, hfinCod] at hfin_le
    rw [weightPair_schofieldWeight]
    have hcast : (∑ v : Q0, (β v : ℤ) * (N.dimVec v : ℤ)) ≤
        ∑ a : Q1, (β (Q.tail a) : ℤ) * (N.dimVec (Q.head a) : ℤ) := by
      exact_mod_cast hfin_le
    omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.quiver_schofield_semiInvariant_semistable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quiver_schofield_semiInvariant_semistable

/-! ### King's Universal 1-Parameter Subgroup Necessity (Pure `K[t]` Proof Over Any Field) -/

/-- Coordinate variable index for polynomial functions on `Rep(Q, α)`. -/
abbrev RepVar {Q0 Q1 : Type*} (Q : QuiverData Q0 Q1) (α : Q0 → ℕ) :=
  Σ a : Q1, Fin (α (Q.head a)) × Fin (α (Q.tail a))

/-- Evaluate a polynomial `f ∈ K[Rep(Q, α)]` on a representation `M` over any `K`-algebra `A`. -/
noncomputable def evalRep {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {K A : Type*}
    [CommSemiring K] [CommSemiring A] [Algebra K A] {α : Q0 → ℕ}
    (f : MvPolynomial (RepVar Q α) K) (M : QuiverRep Q A α) : A :=
  MvPolynomial.aeval (fun x : RepVar Q α => M.arrow x.1 x.2.1 x.2.2) f

/-- Base change of a quiver representation along a ring homomorphism `φ : R →+* S`. -/
def mapRep {Q0 Q1 : Type*} {Q : QuiverData Q0 Q1} {R S : Type*} [Semiring R] [Semiring S]
    {α : Q0 → ℕ} (φ : R →+* S) (M : QuiverRep Q R α) : QuiverRep Q S α where
  arrow a := (M.arrow a).map φ

/-- Polynomial `GL(α)`-semi-invariance of weight `d • θ` over all field extensions `L / K`
in the same universe as `K` (including `K` itself and `K(t) = FractionRing (Polynomial K)`). -/
def IsPolySemiInvariant.{u, v, w} {Q0 : Type v} {Q1 : Type w} [Fintype Q0] {Q : QuiverData Q0 Q1}
    {K : Type u} [Field K] {α : Q0 → ℕ}
    (θ : Q0 → ℤ) (d : ℕ) (f : MvPolynomial (RepVar Q α) K) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] (M : QuiverRep Q L α)
    (g : (v : Q0) → Matrix.GeneralLinearGroup (Fin (α v)) L),
    evalRep f (quiverAct g M) =
      (∏ v : Q0, (g v).val.det ^ (-(d : ℤ) * θ v)) * evalRep f M

private lemma exists_adapted_basis_gl {K : Type*} [Field K] {n : ℕ}
    (S : Submodule K (Fin n → K)) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) K,
      (∀ (j : Fin n), j.val < Module.finrank K S →
        (P.val *ᵥ Pi.single j 1) ∈ S) ∧
      (∀ u ∈ S, ∀ (i : Fin n), Module.finrank K S ≤ i.val →
        (P.inv *ᵥ u) i = 0) := by
  classical
  let r := Module.finrank K S
  have hr_le : r ≤ n := by simpa [Module.finrank_pi] using Submodule.finrank_le S
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hfinC : Module.finrank K C = n - r := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq S C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_pi,
      Fintype.card_fin] at h1
    omega
  let bS : Module.Basis (Fin r) K S := Module.finBasisOfFinrankEq K S rfl
  let bC : Module.Basis (Fin (n - r)) K C := Module.finBasisOfFinrankEq K C hfinC
  let Pmat : Matrix (Fin n) (Fin n) K := Matrix.of fun i j =>
    if h : j.val < r then (bS ⟨j.val, h⟩).1 i else (bC ⟨j.val - r, by omega⟩).1 i
  have hcol_S : ∀ (j : Fin n) (hj : j.val < r),
      Pmat *ᵥ Pi.single j (1 : K) = (bS ⟨j.val, hj⟩).1 := by
    intro j hj
    ext i
    simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply, hj]
  have hcol_C : ∀ (j : Fin n) (hj : ¬ j.val < r),
      Pmat *ᵥ Pi.single j (1 : K) = (bC ⟨j.val - r, by omega⟩).1 := by
    intro j hj
    ext i
    simp [Pmat, Matrix.mulVec, dotProduct, Pi.single_apply, hj]
  have hsurj : Function.Surjective Pmat.mulVecLin := by
    intro x
    have hx_mem : x ∈ S ⊔ C := by rw [hC.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hx_mem with ⟨u, huS, w, hwC, rfl⟩
    let cS := bS.repr ⟨u, huS⟩
    let cC := bC.repr ⟨w, hwC⟩
    let y : Fin n → K := fun j =>
      if h : j.val < r then cS ⟨j.val, h⟩ else cC ⟨j.val - r, by omega⟩
    refine ⟨y, ?_⟩
    have hy_decomp : y = ∑ j : Fin n, y j • Pi.single j (1 : K) := by
      ext j; simp [Pi.single_apply]
    have hmul : Pmat *ᵥ y = ∑ j : Fin n, y j • (Pmat *ᵥ Pi.single j 1) := by
      conv_lhs => rw [hy_decomp]
      rw [← Matrix.mulVecLin_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp
    change Pmat *ᵥ y = u + w
    rw [hmul]
    have hsplit : (∑ j : Fin n, y j • (Pmat *ᵥ Pi.single j 1)) =
        (∑ a : Fin r, cS a • (bS a).1) + ∑ b : Fin (n - r), cC b • (bC b).1 := by
      have hcast : ∀ m (hm : m = r + (n - r)) (f : Fin m → Fin n → K),
          ∑ j : Fin m, f j =
            (∑ a : Fin r, f ⟨a.val, by omega⟩) + ∑ b : Fin (n - r), f ⟨r + b.val, by omega⟩ := by
        intro m hm f
        subst hm
        rw [Fin.sum_univ_add]
        rfl
      rw [hcast n (by omega)]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        have ha : a.val < r := a.isLt
        rw [hcol_S ⟨a.val, by omega⟩ ha]
        simp [y, ha]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have hb : ¬ r + b.val < r := by omega
        rw [hcol_C ⟨r + b.val, by omega⟩ hb]
        simp only [y, hb, ↓reduceDIte, Nat.add_sub_cancel_left]
    rw [hsplit]
    have hu_eq : ∑ a : Fin r, cS a • (bS a).1 = u := by
      have h := congrArg Subtype.val (bS.sum_repr ⟨u, huS⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    have hw_eq : ∑ b : Fin (n - r), cC b • (bC b).1 = w := by
      have h := congrArg Subtype.val (bC.sum_repr ⟨w, hwC⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    rw [hu_eq, hw_eq]
  have hbij : Function.Bijective Pmat.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let eLin : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective Pmat.mulVecLin hbij
  let Pinv : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' eLin.symm.toLinearMap
  have hPinv_mulVec : ∀ x : Fin n → K, Pinv *ᵥ x = eLin.symm x := fun x => by
    rw [← Matrix.toLin'_apply]
    exact congrFun (congrArg DFunLike.coe (Matrix.toLin'_toMatrix' eLin.symm.toLinearMap)) x
  have hP_mul_inv : Pmat * Pinv = 1 := by
    ext i j
    have h := congrFun (eLin.apply_symm_apply (Pi.single j (1 : K))) i
    change (Pmat *ᵥ eLin.symm (Pi.single j (1 : K))) i = (Pi.single j (1 : K) : Fin n → K) i at h
    rw [← hPinv_mulVec, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
  have hinv_mul_P : Pinv * Pmat = 1 := by
    ext i j
    have h := congrFun (eLin.symm_apply_apply (Pi.single j (1 : K))) i
    rw [← hPinv_mulVec] at h
    change (Pinv *ᵥ (Pmat *ᵥ Pi.single j (1 : K))) i = (Pi.single j (1 : K) : Fin n → K) i at h
    rw [Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
  let Pgl : Matrix.GeneralLinearGroup (Fin n) K := ⟨Pmat, Pinv, hP_mul_inv, hinv_mul_P⟩
  refine ⟨Pgl, fun j hj => ?_, fun u hu i hi => ?_⟩
  · change Pmat *ᵥ Pi.single j 1 ∈ S
    rw [hcol_S j hj]
    exact (bS ⟨j.val, hj⟩).2
  · let y : Fin n → K := fun j =>
      if h : j.val < r then bS.repr ⟨u, hu⟩ ⟨j.val, h⟩ else 0
    have hPy : Pmat *ᵥ y = u := by
      have hy_decomp : y = ∑ j : Fin n, y j • Pi.single j (1 : K) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hy_decomp]
      rw [← Matrix.mulVecLin_apply, map_sum]
      have hcast : ∀ m (hm : m = r + (n - r)) (f : Fin m → Fin n → K),
          ∑ j : Fin m, f j =
            (∑ a : Fin r, f ⟨a.val, by omega⟩) + ∑ b : Fin (n - r), f ⟨r + b.val, by omega⟩ := by
        intro m hm f; subst hm; rw [Fin.sum_univ_add]; rfl
      rw [hcast n (by omega)]
      have h2 : (∑ b : Fin (n - r), Pmat.mulVecLin (y ⟨r + b.val, by omega⟩ •
          Pi.single ⟨r + b.val, by omega⟩ 1)) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hb : ¬ r + b.val < r := by omega
        simp [y, hb]
      rw [h2, add_zero]
      have h1 : (∑ a : Fin r, Pmat.mulVecLin (y ⟨a.val, by omega⟩ •
          Pi.single ⟨a.val, by omega⟩ 1)) = ∑ a : Fin r, bS.repr ⟨u, hu⟩ a • (bS a).1 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have ha : a.val < r := a.isLt
        simp only [map_smul, Matrix.mulVecLin_apply, hcol_S ⟨a.val, by omega⟩ ha, y, ha,
          ↓reduceDIte]
      rw [h1]
      have h := congrArg Subtype.val (bS.sum_repr ⟨u, hu⟩)
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
    change (Pinv *ᵥ u) i = 0
    rw [← hPy, Matrix.mulVec_mulVec, hinv_mul_P, Matrix.one_mulVec]
    have hnotlt : ¬ i.val < r := by omega
    simp [y, hnotlt]

/-- **Theorem 3.4(4) — King's Universal 1-Parameter Subgroup Necessity (Pure `K[t]` Proof):**
Over **every** field `K` (including finite fields such as `𝔽₂`!), if a polynomial
`GL(α)`-semi-invariant `f ∈ K[Rep(Q, α)]` of weight `d • θ` (`d ≥ 1`, `θ · α = 0`) does not
vanish at `M`, then `M` is `θ`-semistable! -/
theorem king_necessity_oneParam {Q0 Q1 : Type*} [Fintype Q0] {Q : QuiverData Q0 Q1}
    {K : Type*} [Field K] {α : Q0 → ℕ}
    (θ : Q0 → ℤ) (d : ℕ) (hd : 0 < d) (hθ : weightPair θ α = 0)
    (f : MvPolynomial (RepVar Q α) K)
    (hf : IsPolySemiInvariant θ d f)
    (M : QuiverRep Q K α)
    (hne : evalRep f M ≠ 0) :
    IsThetaSemistable θ M := by
  classical
  refine ⟨hθ, fun N => ?_⟩
  by_contra hpos_neg
  have hpos : 0 < weightPair θ N.dimVec := by omega
  let k_int : ℤ := (d : ℤ) * weightPair θ N.dimVec
  have hk_pos_int : 0 < k_int := mul_pos (by exact_mod_cast hd) hpos
  let k : ℕ := k_int.toNat
  have hk_eq : (k : ℤ) = k_int := Int.toNat_of_nonneg (le_of_lt hk_pos_int)
  have hk_pos : 0 < k := by omega
  choose P hP_in hP_zero using fun v : Q0 => exists_adapted_basis_gl (N.space v)
  let g_adapt : (v : Q0) → Matrix.GeneralLinearGroup (Fin (α v)) K := fun v => (P v)⁻¹
  let M' : QuiverRep Q K α := quiverAct g_adapt M
  have hM'_ne : evalRep f M' ≠ 0 := by
    have hact := hf K M g_adapt
    rw [hact]
    refine mul_ne_zero ?_ hne
    refine Finset.prod_ne_zero_iff.mpr fun v _ => zpow_ne_zero _ ?_
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (g_adapt v).isUnit).ne_zero
  have hM'_block : ∀ (a : Q1) (i : Fin (α (Q.head a))) (j : Fin (α (Q.tail a))),
      N.dimVec (Q.head a) ≤ i.val → j.val < N.dimVec (Q.tail a) → M'.arrow a i j = 0 := by
    intro a i j hi hj
    have hcol_in : ((P (Q.tail a)).val *ᵥ Pi.single j 1) ∈ N.space (Q.tail a) :=
      hP_in (Q.tail a) j hj
    have himg_in : M.arrow a *ᵥ ((P (Q.tail a)).val *ᵥ Pi.single j 1) ∈
        N.space (Q.head a) := N.closed a ⟨_, hcol_in, rfl⟩
    have h0 := hP_zero (Q.head a) _ himg_in i hi
    have hmv : M'.arrow a *ᵥ Pi.single j (1 : K) =
        (P (Q.head a)).inv *ᵥ (M.arrow a *ᵥ ((P (Q.tail a)).val *ᵥ Pi.single j 1)) := by
      change ((P (Q.head a)).inv * M.arrow a * (P (Q.tail a)).val) *ᵥ Pi.single j (1 : K) = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hpt := congrFun hmv i
    rw [h0] at hpt
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hpt
  let M_poly : QuiverRep Q (Polynomial K) α :=
    { arrow := fun a => Matrix.of fun i j =>
        if i.val < N.dimVec (Q.head a) ∧ N.dimVec (Q.tail a) ≤ j.val then
          Polynomial.X * Polynomial.C (M'.arrow a i j)
        else
          Polynomial.C (M'.arrow a i j) }
  let L := FractionRing (Polynomial K)
  let ιL : Polynomial K →ₐ[K] L := IsScalarTower.toAlgHom K (Polynomial K) L
  let tL : L := ιL Polynomial.X
  have hι_inj : Function.Injective ιL := IsFractionRing.injective (Polynomial K) L
  have htL_ne : tL ≠ 0 := fun h => Polynomial.X_ne_zero (hι_inj (h.trans (map_zero ιL).symm))
  let Λ : (v : Q0) → Matrix.GeneralLinearGroup (Fin (α v)) L := fun v =>
    ⟨Matrix.diagonal (fun i : Fin (α v) => if i.val < N.dimVec v then tL else 1),
     Matrix.diagonal (fun i : Fin (α v) => if i.val < N.dimVec v then tL⁻¹ else 1),
     by
       ext i j
       rw [Matrix.diagonal_mul_diagonal]
       simp only [Matrix.diagonal_apply, Matrix.one_apply]
       by_cases hij : i = j
       · subst hij
         simp only [↓reduceIte]
         by_cases hi : i.val < N.dimVec v
         · simp only [hi, ↓reduceIte]
           exact mul_inv_cancel₀ htL_ne
         · simp [hi]
       · simp [hij],
     by
       ext i j
       rw [Matrix.diagonal_mul_diagonal]
       simp only [Matrix.diagonal_apply, Matrix.one_apply]
       by_cases hij : i = j
       · subst hij
         simp only [↓reduceIte]
         by_cases hi : i.val < N.dimVec v
         · simp only [hi, ↓reduceIte]
           exact inv_mul_cancel₀ htL_ne
         · simp [hi]
       · simp [hij]⟩
  have hΛ_act : quiverAct Λ (mapRep (algebraMap K L) M') = mapRep ιL.toRingHom M_poly := by
    apply QuiverRep.ext
    intro a
    ext i j
    change ((Matrix.diagonal (fun i : Fin (α (Q.head a)) =>
        if i.val < N.dimVec (Q.head a) then tL else 1) *
        (M'.arrow a).map (algebraMap K L)) *
      Matrix.diagonal (fun j : Fin (α (Q.tail a)) =>
        if j.val < N.dimVec (Q.tail a) then tL⁻¹ else 1)) i j =
      ιL (if i.val < N.dimVec (Q.head a) ∧ N.dimVec (Q.tail a) ≤ j.val then
        Polynomial.X * Polynomial.C (M'.arrow a i j)
      else Polynomial.C (M'.arrow a i j))
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
    have halg : ∀ c : K, algebraMap K L c = ιL (Polynomial.C c) := fun _ => rfl
    rw [halg]
    by_cases hi : i.val < N.dimVec (Q.head a) <;> by_cases hj : j.val < N.dimVec (Q.tail a)
    · have hnot : ¬ N.dimVec (Q.tail a) ≤ j.val := by omega
      simp only [hi, hj, hnot, and_false, ↓reduceIte]
      calc tL * ιL (Polynomial.C (M'.arrow a i j)) * tL⁻¹
          = (tL * tL⁻¹) * ιL (Polynomial.C (M'.arrow a i j)) := by ring
        _ = ιL (Polynomial.C (M'.arrow a i j)) := by rw [mul_inv_cancel₀ htL_ne, one_mul]
    · have hge : N.dimVec (Q.tail a) ≤ j.val := by omega
      simp only [hi, hj, hge, and_self, ↓reduceIte, mul_one, map_mul, tL]
    · have hge : N.dimVec (Q.head a) ≤ i.val := by omega
      have h0 : M'.arrow a i j = 0 := hM'_block a i j hge hj
      simp [hi, hj, h0]
    · have hge : N.dimVec (Q.tail a) ≤ j.val := by omega
      simp [hi, hj, hge]
  have hΛ_det : ∀ v : Q0, (Λ v).val.det = tL ^ (N.dimVec v) := by
    intro v
    change (Matrix.diagonal fun i : Fin (α v) => if i.val < N.dimVec v then tL else 1).det = _
    rw [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have hcard_le : N.dimVec v ≤ α v := by
      simpa [Subrep.dimVec, Module.finrank_pi] using Submodule.finrank_le (N.space v)
    have hbij : (Finset.univ.filter fun i : Fin (α v) => i.val < N.dimVec v).card =
        (Finset.univ : Finset (Fin (N.dimVec v))).card := by
      refine Finset.card_bij
        (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (N.dimVec v)))
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin (N.dimVec v) → ℕ) h))
        (fun b _ => ⟨(⟨b.val, by omega⟩ : Fin (α v)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
    simpa using hbij
  have hsemiL := hf L (mapRep (algebraMap K L) M') Λ
  rw [hΛ_act] at hsemiL
  have hLHS : evalRep f (mapRep ιL.toRingHom M_poly) = ιL (evalRep f M_poly) := by
    unfold evalRep
    have hhom :
        ιL.comp (MvPolynomial.aeval fun x : RepVar Q α => M_poly.arrow x.1 x.2.1 x.2.2) =
        MvPolynomial.aeval fun x : RepVar Q α =>
          (mapRep ιL.toRingHom M_poly).arrow x.1 x.2.1 x.2.2 := by
      apply MvPolynomial.algHom_ext
      intro x
      simp [mapRep]
    exact (congrArg (fun h => h f) hhom).symm
  have hRHS_eval : evalRep f (mapRep (algebraMap K L) M') =
      ιL (Polynomial.C (evalRep f M')) := by
    unfold evalRep
    have hhom :
        (Algebra.ofId K L).comp
          (MvPolynomial.aeval fun x : RepVar Q α => M'.arrow x.1 x.2.1 x.2.2) =
        MvPolynomial.aeval fun x : RepVar Q α =>
          (mapRep (algebraMap K L) M').arrow x.1 x.2.1 x.2.2 := by
      apply MvPolynomial.algHom_ext
      intro x
      simp [mapRep]
    exact (congrArg (fun h => h f) hhom).symm
  have hprod_zpow : ∀ (s : Finset Q0) (e : Q0 → ℤ),
      (∏ v ∈ s, tL ^ (e v)) = tL ^ (∑ v ∈ s, e v) := by
    intro s e
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ htL_ne]
  have hprod_pow :
      (∏ v : Q0, (Λ v).val.det ^ (-(d : ℤ) * θ v)) = tL ^ (-(k : ℤ)) := by
    simp_rw [hΛ_det, ← zpow_natCast tL, ← zpow_mul]
    rw [hprod_zpow]
    congr 1
    rw [hk_eq]
    dsimp only [k_int]
    unfold weightPair
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hLHS, hRHS_eval, hprod_pow] at hsemiL
  have hcleared : ιL (Polynomial.X ^ k * evalRep f M_poly) = ιL (Polynomial.C (evalRep f M')) := by
    rw [map_mul, map_pow]
    change tL ^ k * ιL (evalRep f M_poly) = _
    rw [hsemiL, ← mul_assoc, ← zpow_natCast tL k, ← zpow_add₀ htL_ne, add_neg_cancel, zpow_zero,
      one_mul]
  have hpoly_eq : Polynomial.X ^ k * evalRep f M_poly = Polynomial.C (evalRep f M') :=
    hι_inj hcleared
  have heval0 := congrArg (Polynomial.eval (0 : K)) hpoly_eq
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    zero_pow (Nat.ne_of_gt hk_pos), zero_mul] at heval0
  exact hM'_ne heval0.symm

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.king_necessity_oneParam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms king_necessity_oneParam

end Quivers

/-! ## Section 4: Cross-Target Bridges (`CH(q)` `L5 = L4` Collapse & `Tuza` Transversal Bound) -/

section CHBridge

variable {K : Type*} [Field K]
variable {V I : Type*} [Finite I]

/-- Domain `E = ∏ v : V, Fin m → W v` of the base `CH(q)` linear-operator space. -/
abbrev CHDom (W : V → Submodule K (I → K)) (m : ℕ) :=
  (v : V) → Fin m → W v

/-- Codomain `F = V → I → K` of the base `CH(q)` linear-operator space. -/
abbrev CHCod (V I K : Type*) := V → I → K

/-- Slot projection `π_{v, s} : CHDom W m →ₗ[K] (I → K)` extracting coordinate `(v, s)`. -/
def chSlotProj (W : V → Submodule K (I → K)) (m : ℕ) (v : V) (s : Fin m) :
    CHDom W m →ₗ[K] (I → K) where
  toFun x := (x v s).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Elementary generator `A_{v, z, s} : CHDom W m →ₗ[K] CHCod V I K` injecting the `(v, s)`
fiber identically into block `z` of the codomain. -/
noncomputable def chGen (W : V → Submodule K (I → K)) (m : ℕ) (v z : V) (s : Fin m) :
    CHDom W m →ₗ[K] CHCod V I K := by
  classical
  exact
    { toFun := fun x z' => if z' = z then (x v s).val else 0
      map_add' := fun x y => by ext z' i; dsimp; split_ifs <;> simp
      map_smul' := fun c x => by ext z' i; dsimp; split_ifs <;> simp }

/-- Base `CH(q)` matrix/operator space `L_CH(B, W, m) = span { A_{v, z, s} | B v z, s : Fin m }`. -/
noncomputable def chSpace (B : V → V → Prop) (W : V → Submodule K (I → K)) (m : ℕ) :
    Submodule K (CHDom W m →ₗ[K] CHCod V I K) :=
  Submodule.span K { f | ∃ (v z : V) (s : Fin m), B v z ∧ f = chGen W m v z s }

/-- Block-`z` output sum `S_z(U) = ⨆_{v : B v z} U_v ≤ K^I`. -/
def chOutputSum (B : V → V → Prop) (U : V → Submodule K (I → K)) (z : V) :
    Submodule K (I → K) :=
  ⨆ (v : V) (_ : B v z), U v

/-- `L4` subspace score `m · ∑_v dim(U_v) - ∑_z dim(S_z(U))`. -/
noncomputable def chSubspaceScore [Fintype V] (B : V → V → Prop) (m : ℕ)
    (U : V → Submodule K (I → K)) : ℤ :=
  (m : ℤ) * (∑ v : V, (Module.finrank K (U v) : ℤ)) -
    ∑ z : V, (Module.finrank K (chOutputSum B U z) : ℤ)

/-- Slot-uniform vertex-decoupled subspace `∏_{v, s} U_v ≤ CHDom W m`. -/
def chSlotUniformProd {W : V → Submodule K (I → K)} (m : ℕ) (U : V → Submodule K (I → K)) :
    Submodule K (CHDom W m) where
  carrier := { x | ∀ (v : V) (s : Fin m), (x v s).val ∈ U v }
  zero_mem' v _ := (U v).zero_mem
  add_mem' hx hy v s := (U v).add_mem (hx v s) (hy v s)
  smul_mem' c _ hx v s := (U v).smul_mem c (hx v s)

/-- Block-decoupled codomain subspace `∏_z S_z ≤ CHCod V I K`. -/
def chBlockProd (S : V → Submodule K (I → K)) : Submodule K (CHCod V I K) where
  carrier := { y | ∀ z : V, y z ∈ S z }
  zero_mem' z := (S z).zero_mem
  add_mem' hx hy z := (S z).add_mem (hx z) (hy z)
  smul_mem' c _ hx z := (S z).smul_mem c (hx z)

private lemma finrank_chSlotUniformProd [Fintype V] {W : V → Submodule K (I → K)} (m : ℕ)
    (U : V → Submodule K (I → K)) (hU : ∀ v, U v ≤ W v) :
    Module.finrank K (chSlotUniformProd (W := W) m U) =
      m * ∑ v : V, Module.finrank K (U v) := by
  let e : chSlotUniformProd (W := W) m U ≃ₗ[K] ((v : V) → Fin m → U v) :=
    { toFun := fun x v s => ⟨(x.1 v s).val, x.2 v s⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun v s => ⟨(y v s).val, hU v (y v s).2⟩, fun v s => (y v s).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Finset.mul_sum]
  simp [Module.finrank_pi_fintype]

private lemma finrank_chBlockProd [Fintype V] (S : V → Submodule K (I → K)) :
    Module.finrank K (chBlockProd S) = ∑ z : V, Module.finrank K (S z) := by
  let e : chBlockProd S ≃ₗ[K] ((z : V) → S z) :=
    { toFun := fun y z => ⟨y.1 z, y.2 z⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => ⟨fun z => (f z).val, fun z => (f z).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq]
  simp [Module.finrank_pi_fintype]

omit [Finite I] in
private lemma chSpace_img_eq_blockProd [Finite V] (B : V → V → Prop) (W : V → Submodule K (I → K))
    (m : ℕ) (V_ent : Submodule K (CHDom W m)) :
    spaceImg (chSpace B W m) V_ent =
      chBlockProd (chOutputSum B (fun v => ⨆ s : Fin m, V_ent.map (chSlotProj W m v s))) := by
  classical
  have := Fintype.ofFinite V
  let U : V → Submodule K (I → K) := fun v => ⨆ s : Fin m, V_ent.map (chSlotProj W m v s)
  apply le_antisymm
  · rw [chSpace, spaceImg_span]
    refine iSup₂_le fun f hf => ?_
    rcases hf with ⟨v, z, s, hB, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ z'
    dsimp [chGen]
    split_ifs with hz
    · subst hz
      refine Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hB ?_)
      exact Submodule.mem_iSup_of_mem s ⟨x, hx, rfl⟩
    · exact (chOutputSum B U z').zero_mem
  · intro y hy
    let blockIncl : V → (I → K) →ₗ[K] CHCod V I K := fun z =>
      { toFun := fun u z' => if z' = z then u else 0
        map_add' := fun u₁ u₂ => by ext z' i; dsimp; split_ifs <;> simp
        map_smul' := fun c u => by ext z' i; dsimp; split_ifs <;> simp }
    have hy_decomp : y = ∑ z : V, blockIncl z (y z) := by
      ext z' i
      simp only [blockIncl, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      rw [Finset.sum_eq_single z']
      · simp
      · intro c _ hc
        simp [Ne.symm hc]
      · intro h
        exact (h (Finset.mem_univ z')).elim
    rw [hy_decomp]
    refine Submodule.sum_mem _ fun z _ => ?_
    have hle : chOutputSum B U z ≤ (spaceImg (chSpace B W m) V_ent).comap (blockIncl z) := by
      refine iSup₂_le fun v hB => iSup_le fun s => ?_
      rintro _ ⟨x, hx, rfl⟩
      have hgen_mem : chGen W m v z s ∈ chSpace B W m :=
        Submodule.subset_span ⟨v, z, s, hB, rfl⟩
      have heq : blockIncl z (chSlotProj W m v s x) = chGen W m v z s x := by
        ext z' i
        simp [blockIncl, chGen, chSlotProj]
      rw [Submodule.mem_comap, heq]
      exact mem_spaceImg_of_mem hgen_mem hx
    exact hle (hy z)

/-- **Theorem 4.1 (`CH(q)` `L5 = L4` Collapse & Automatic Slot-Uniform Vertex Decoupling):**
Over **every** field `K`, for any vertex relation `B` on `V`, fiber submodules `W_v ≤ K^I`,
and slot multiplicity `m : ℕ`:
1. For **any** (possibly cross-vertex, cross-slot entangled) subspace `V_ent ≤ CHDom W m`, its
   projected tuple `U_v := ⨆ s, π_{v, s}(V_ent)` satisfies `U_v ≤ W_v`, `V_ent ≤ ∏_{v, s} U_v`,
   and exact image equality `L_CH · V_ent = L_CH · (∏_{v, s} U_v)`.
2. **Automatic Decoupling:** Every optimal shrunk subspace `V_opt ∈ OptimalShrunk (chSpace B W m)`
   equals `chSlotUniformProd m U` (automatically slot-uniform and vertex-decoupled).
3. **Exact `L5 = L4` Equality:** `q_tot - ncRank(L_CH)` upper-bounds `chSubspaceScore B m U'` for
   all `U' ≤ W`, and is attained by some `U ≤ W`. -/
theorem ch_pencil_optimal_shrunk_automatic_decoupling [Fintype V]
    (B : V → V → Prop) (W : V → Submodule K (I → K)) (m : ℕ) :
    (∀ V_ent : Submodule K (CHDom W m),
      let U : V → Submodule K (I → K) := fun v => ⨆ s : Fin m, V_ent.map (chSlotProj W m v s)
      (∀ v, U v ≤ W v) ∧
      V_ent ≤ chSlotUniformProd (W := W) m U ∧
      spaceImg (chSpace B W m) V_ent =
        spaceImg (chSpace B W m) (chSlotUniformProd (W := W) m U)) ∧
    (∀ V_opt : Submodule K (CHDom W m),
      V_opt ∈ OptimalShrunk (chSpace B W m) →
      V_opt = chSlotUniformProd (W := W) m
        (fun v => ⨆ s : Fin m, V_opt.map (chSlotProj W m v s))) ∧
    (∀ U' : V → Submodule K (I → K), (∀ v, U' v ≤ W v) →
      chSubspaceScore B m U' ≤
        (Module.finrank K (CHDom W m) : ℤ) - (ncRank (chSpace B W m) : ℤ)) ∧
    (∃ U : V → Submodule K (I → K), (∀ v, U v ≤ W v) ∧
      chSubspaceScore B m U =
        (Module.finrank K (CHDom W m) : ℤ) - (ncRank (chSpace B W m) : ℤ)) := by
  have hprod_img_le : ∀ U' : V → Submodule K (I → K),
      spaceImg (chSpace B W m) (chSlotUniformProd (W := W) m U') ≤
        chBlockProd (chOutputSum B U') := by
    intro U'
    rw [chSpace, spaceImg_span]
    refine iSup₂_le fun f hf => ?_
    rcases hf with ⟨v, z, s, hB, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ z'
    dsimp [chGen]
    split_ifs with hz
    · subst hz
      exact Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem hB (hx v s))
    · exact (chOutputSum B U' z').zero_mem
  have hpart1 : ∀ V_ent : Submodule K (CHDom W m),
      let U : V → Submodule K (I → K) := fun v => ⨆ s : Fin m, V_ent.map (chSlotProj W m v s)
      (∀ v, U v ≤ W v) ∧
      V_ent ≤ chSlotUniformProd (W := W) m U ∧
      spaceImg (chSpace B W m) V_ent =
        spaceImg (chSpace B W m) (chSlotUniformProd (W := W) m U) := by
    intro V_ent
    dsimp only
    let U : V → Submodule K (I → K) := fun v => ⨆ s : Fin m, V_ent.map (chSlotProj W m v s)
    have hUW : ∀ v, U v ≤ W v := fun v => iSup_le fun s => by
      rintro _ ⟨x, _, rfl⟩
      exact (x v s).2
    have hle : V_ent ≤ chSlotUniformProd (W := W) m U := fun x hx v s =>
      Submodule.mem_iSup_of_mem s ⟨x, hx, rfl⟩
    have himg : spaceImg (chSpace B W m) V_ent =
        spaceImg (chSpace B W m) (chSlotUniformProd (W := W) m U) := by
      apply le_antisymm (spaceImg_mono hle)
      rw [chSpace_img_eq_blockProd B W m V_ent]
      exact hprod_img_le U
    exact ⟨hUW, hle, himg⟩
  have hpart2 : ∀ V_opt : Submodule K (CHDom W m),
      V_opt ∈ OptimalShrunk (chSpace B W m) →
      V_opt = chSlotUniformProd (W := W) m
        (fun v => ⨆ s : Fin m, V_opt.map (chSlotProj W m v s)) := by
    intro V_opt hopt
    rcases hpart1 V_opt with ⟨_, hle, himg⟩
    set V_prod := chSlotUniformProd (W := W) m
      (fun v => ⨆ s : Fin m, V_opt.map (chSlotProj W m v s))
    have hscore_le : shrunkScore (chSpace B W m) V_opt ≤ shrunkScore (chSpace B W m) V_prod := by
      rw [hopt]
      exact ncRank_le_shrunkScore (chSpace B W m) V_prod
    unfold shrunkScore at hscore_le
    rw [himg] at hscore_le
    have hfin_le1 : Module.finrank K V_opt ≤ Module.finrank K V_prod :=
      Submodule.finrank_mono hle
    have hfin_prod_le : Module.finrank K V_prod ≤ Module.finrank K (CHDom W m) :=
      Submodule.finrank_le V_prod
    have hfin_eq : Module.finrank K V_opt = Module.finrank K V_prod := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq
  refine ⟨hpart1, hpart2, ?_, ?_⟩
  · intro U' hU'
    have hle_nc : ncRank (chSpace B W m) ≤
        shrunkScore (chSpace B W m) (chSlotUniformProd (W := W) m U') :=
      ncRank_le_shrunkScore _ _
    have himg_fin : Module.finrank K
        (spaceImg (chSpace B W m) (chSlotUniformProd (W := W) m U')) ≤
        ∑ z : V, Module.finrank K (chOutputSum B U' z) := by
      rw [← finrank_chBlockProd]
      exact Submodule.finrank_mono (hprod_img_le U')
    have hdom_fin : Module.finrank K (chSlotUniformProd (W := W) m U') =
        m * ∑ v : V, Module.finrank K (U' v) :=
      finrank_chSlotUniformProd m U' hU'
    have hdom_le : Module.finrank K (chSlotUniformProd (W := W) m U') ≤
        Module.finrank K (CHDom W m) := Submodule.finrank_le _
    unfold shrunkScore at hle_nc
    rw [hdom_fin] at hle_nc hdom_le
    unfold chSubspaceScore
    have hnat : ncRank (chSpace B W m) + m * ∑ v : V, Module.finrank K (U' v) ≤
        Module.finrank K (CHDom W m) + ∑ z : V, Module.finrank K (chOutputSum B U' z) := by
      omega
    have hint : (ncRank (chSpace B W m) : ℤ) +
          ((m * ∑ v : V, Module.finrank K (U' v) : ℕ) : ℤ) ≤
        (Module.finrank K (CHDom W m) : ℤ) +
          ((∑ z : V, Module.finrank K (chOutputSum B U' z) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hint
    linarith
  · obtain ⟨V_opt, hopt⟩ := exists_optimalShrunk (chSpace B W m)
    let U : V → Submodule K (I → K) := fun v => ⨆ s : Fin m, V_opt.map (chSlotProj W m v s)
    have hUW : ∀ v, U v ≤ W v := (hpart1 V_opt).1
    have hV_eq : V_opt = chSlotUniformProd (W := W) m U := hpart2 V_opt hopt
    refine ⟨U, hUW, ?_⟩
    have hdom_fin : Module.finrank K V_opt = m * ∑ v : V, Module.finrank K (U v) := by
      rw [hV_eq]
      exact finrank_chSlotUniformProd m U hUW
    have himg_fin : Module.finrank K (spaceImg (chSpace B W m) V_opt) =
        ∑ z : V, Module.finrank K (chOutputSum B U z) := by
      rw [chSpace_img_eq_blockProd B W m V_opt, finrank_chBlockProd]
    have hdom_le : Module.finrank K V_opt ≤ Module.finrank K (CHDom W m) :=
      Submodule.finrank_le V_opt
    have hnc_eq : shrunkScore (chSpace B W m) V_opt = ncRank (chSpace B W m) := hopt
    unfold shrunkScore at hnc_eq
    rw [hdom_fin] at hdom_le
    rw [hdom_fin, himg_fin] at hnc_eq
    unfold chSubspaceScore
    have hnat : ncRank (chSpace B W m) + m * ∑ v : V, Module.finrank K (U v) =
        Module.finrank K (CHDom W m) + ∑ z : V, Module.finrank K (chOutputSum B U z) := by
      omega
    have hint : (ncRank (chSpace B W m) : ℤ) +
          ((m * ∑ v : V, Module.finrank K (U v) : ℕ) : ℤ) =
        (Module.finrank K (CHDom W m) : ℤ) +
          ((∑ z : V, Module.finrank K (chOutputSum B U z) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast at hint
    linarith

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.ch_pencil_optimal_shrunk_automatic_decoupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ch_pencil_optimal_shrunk_automatic_decoupling

end CHBridge

section TuzaBridge

/-- A 3-uniform hypergraph `H = (U, E)` on ground set `U`. -/
structure Uniform3Hypergraph (U : Type*) where
  /-- Collection of 3-element hyperedges. -/
  edges : Finset (Finset U)
  /-- Every hyperedge has cardinality 3. -/
  uniform : ∀ e ∈ edges, e.card = 3

/-- A transversal (hitting set) `C ⊆ U` of a 3-uniform hypergraph `H`. -/
def IsTransversal {U : Type*} [DecidableEq U] (H : Uniform3Hypergraph U) (C : Finset U) : Prop :=
  ∀ e ∈ H.edges, (e ∩ C).Nonempty

/-- Canonical alternating 3-index Levi-Civita sign `sgn(i, j, k) ∈ {-1, 0, 1}` on a linearly
ordered index type `U`. -/
def altSign {U : Type*} [LinearOrder U] (i j k : U) : ℤ :=
  if i = j ∨ j = k ∨ i = k then 0
  else
    (if i < j then 1 else -1) *
    (if i < k then 1 else -1) *
    (if j < k then 1 else -1)

private lemma altSign_diag12 {U : Type*} [LinearOrder U] (i k : U) : altSign i i k = 0 := by
  simp [altSign]

private lemma altSign_diag23 {U : Type*} [LinearOrder U] (i j : U) : altSign i j j = 0 := by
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
    have h' : ¬ (j = i ∨ i = k ∨ j = k) := by
      push Not; exact ⟨hij.symm, hik, hjk⟩
    simp only [h, h', ↓reduceIte]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hnotlt : ¬ j < i := not_lt_of_gt hlt
      simp only [hlt, hnotlt, ↓reduceIte]
      ring
    · have hnotlt : ¬ i < j := not_lt_of_gt hgt
      simp only [hgt, hnotlt, ↓reduceIte]
      ring

private lemma altSign_swap23 {U : Type*} [LinearOrder U] (i j k : U) :
    altSign i k j = -altSign i j k := by
  unfold altSign
  by_cases h : i = j ∨ j = k ∨ i = k
  · have h' : i = k ∨ k = j ∨ i = j := by rcases h with rfl | rfl | rfl <;> tauto
    simp [h, h']
  · have hnot := h
    push Not at hnot
    rcases hnot with ⟨hij, hjk, hik⟩
    have h' : ¬ (i = k ∨ k = j ∨ i = j) := by
      push Not; exact ⟨hik, hjk.symm, hij⟩
    simp only [h, h', ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hnotlt : ¬ k < j := not_lt_of_gt hlt
      simp only [hlt, hnotlt, ↓reduceIte]
      ring
    · have hnotlt : ¬ j < k := not_lt_of_gt hgt
      simp only [hgt, hnotlt, ↓reduceIte]
      ring

/-- Contracted alternating 3-tensor slice `(A_k)_{ij} = sgn(i, j, k)` if `{i, j, k} ∈ H.edges`,
else `0`. -/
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

/-- Coordinate subspace `K^S = { x : U → K | ∀ i ∉ S, x i = 0 }`. -/
def coordSub {U K : Type*} [Field K] (S : Finset U) : Submodule K (U → K) where
  carrier := { x | ∀ i, i ∉ S → x i = 0 }
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  smul_mem' c _ hx i hi := by simp [hx i hi]

private lemma finrank_coordSub {U K : Type*} [Field K]
    (S : Finset U) : Module.finrank K (coordSub (K := K) S) = S.card := by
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

/-- **Theorem 4.3(3) — Unconditional Transversal Shrunk-Subspace Bound (`Tuza` Bridge):**
Over **every** field `K`, for every 3-uniform hypergraph `H = (U, E)` and every transversal
`C ⊆ U`, the restricted alternating 3-tensor contraction space `L_∧(H; U \ C)` satisfies
`ncRank(L_∧(H; U \ C)) ≤ 2 · |C|` (hence `≤ 2 · τ(H)` for a minimum transversal `C`). -/
theorem tuza_alt3Tensor_transversal_ncRank_bound {U K : Type*} [LinearOrder U] [Fintype U]
    [Field K] (H : Uniform3Hypergraph U) (C : Finset U) (hC : IsTransversal H C) :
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
    · have hjnot : j ∉ Finset.univ \ C := by simp [hj]
      rw [hx j hjnot, mul_zero]
    · have hnot_edge : ({i, j, k} : Finset U) ∉ H.edges := by
        intro hedge
        rcases hC {i, j, k} hedge with ⟨u, hu⟩
        rw [Finset.mem_inter] at hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu.1 with rfl | rfl | rfl
        · exact hi hu.2
        · exact hj hu.2
        · exact hk hu.2
      simp [alt3Slice, hnot_edge]
  have hle_nc := ncRank_le_shrunkScore (alt3TensorSpaceOutside H K C) V
  have hV_fin : Module.finrank K V = Fintype.card U - C.card := by
    rw [finrank_coordSub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have himg_fin : Module.finrank K (spaceImg (alt3TensorSpaceOutside H K C) V) ≤ C.card := by
    rw [← finrank_coordSub (K := K) C]
    exact Submodule.finrank_mono himg_le
  have hC_le : C.card ≤ Fintype.card U := Finset.card_le_univ C
  unfold shrunkScore at hle_nc
  rw [Module.finrank_pi, hV_fin] at hle_nc
  omega

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.tuza_alt3Tensor_transversal_ncRank_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tuza_alt3Tensor_transversal_ncRank_bound

private lemma sum_prod_skew_eq_zero {U R : Type*} [LinearOrder U] [Fintype U] [CommRing R]
    (g : U → U → R) (hdiag : ∀ i, g i i = 0) (hskew : ∀ i j, g j i = -g i j) :
    ∑ i : U, ∑ j : U, g i j = 0 := by
  rw [← Fintype.sum_prod_type']
  let s_lt : Finset (U × U) := Finset.univ.filter fun p => p.1 < p.2
  let s_gt : Finset (U × U) := Finset.univ.filter fun p => p.2 < p.1
  let s_eq : Finset (U × U) := Finset.univ.filter fun p => p.1 = p.2
  have huniv : (Finset.univ : Finset (U × U)) = s_lt ∪ (s_gt ∪ s_eq) := by
    ext ⟨i, j⟩
    simp only [s_lt, s_gt, s_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have hdisj1 : Disjoint s_lt (s_gt ∪ s_eq) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [s_lt, s_gt, s_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
      true_and] at h1 h2
    rcases h2 with h2 | h2
    · exact lt_asymm h1 h2
    · exact ne_of_lt h1 h2
  have hdisj2 : Disjoint s_gt s_eq := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [s_gt, s_eq, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact ne_of_gt h1 h2
  rw [huniv, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
  have heq0 : ∑ p ∈ s_eq, g p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun ⟨i, j⟩ hp => ?_
    simp only [s_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp ▸ hdiag i
  have hgt_eq : ∑ p ∈ s_gt, g p.1 p.2 = ∑ p ∈ s_lt, -g p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [s_gt, s_lt, Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro ⟨i, j⟩ hp
      refine ⟨(j, i), ?_, rfl⟩
      simp only [Finset.mem_coe, s_gt, s_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro ⟨i, j⟩ _
      exact hskew j i
  rw [heq0, add_zero, hgt_eq, Finset.sum_neg_distrib, add_neg_cancel]

private lemma alt3Slice_alternating {U K : Type*} [LinearOrder U] [CommRing K]
    (H : Uniform3Hypergraph U) (k : U) :
    (∀ i, alt3Slice H K k i i = 0) ∧
    (∀ i j, alt3Slice H K k j i = -alt3Slice H K k i j) := by
  constructor
  · intro i
    simp [alt3Slice, altSign_diag12]
  · intro i j
    have hset : ({j, i, k} : Finset U) = {i, j, k} := by ext x; simp; tauto
    simp only [alt3Slice, Matrix.of_apply, hset]
    split_ifs
    · rw [altSign_swap12, Int.cast_neg]
    · simp

private lemma alt3LinComb_mulVec_self {U K : Type*} [LinearOrder U] [Fintype U] [CommRing K]
    (H : Uniform3Hypergraph U) (c : U → K) :
    (∑ k : U, c k • alt3Slice H K k) *ᵥ c = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine sum_prod_skew_eq_zero (fun k j => c k * alt3Slice H K k i j * c j) ?_ ?_
  · intro j
    simp [alt3Slice, altSign_diag23]
  · intro k j
    have hset : ({i, k, j} : Finset U) = {i, j, k} := by ext x; simp; tauto
    have hswap : alt3Slice H K j i k = -alt3Slice H K k i j := by
      simp only [alt3Slice, Matrix.of_apply, hset]
      split_ifs
      · rw [altSign_swap23, Int.cast_neg]
      · simp
    rw [hswap]
    ring

private lemma even_rank_of_alternating {U K : Type*} [LinearOrder U] [Fintype U] [Field K]
    (M : Matrix U U K) (hdiag : ∀ i, M i i = 0) (hskew : ∀ i j, M j i = -M i j) :
    Even M.rank := by
  suffices ∀ r : ℕ, ∀ A : Matrix U U K,
      (∀ i, A i i = 0) → (∀ i j, A j i = -A i j) → A.rank = r → Even r from
    this M.rank M hdiag hskew rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro A hA_diag hA_skew hA_rk
    by_cases hr0 : r = 0
    · rw [hr0]; exact ⟨0, rfl⟩
    · have hA_ne : A ≠ 0 := by
        intro h0
        apply hr0
        rw [← hA_rk, h0]
        simp [Matrix.rank]
      have hex : ∃ i j : U, A i j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hA_ne
        ext i j
        exact hall i j
      rcases hex with ⟨i₀, j₀, hne⟩
      let u : U → K := Pi.single i₀ 1
      let w : U → K := Pi.single j₀ 1
      let c : K := dotProduct u (A *ᵥ w)
      have hc_eq : c = A i₀ j₀ := by
        simp [c, u, w, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hc_ne : c ≠ 0 := hc_eq ▸ hne
      have hdot_self : ∀ x : U → K, dotProduct x (A *ᵥ x) = 0 := fun x => by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine sum_prod_skew_eq_zero (fun p q => x p * (A p q * x q)) ?_ ?_
        · intro p; simp [hA_diag p]
        · intro p q; rw [hA_skew q p]; ring
      have hdot_skew : ∀ x y : U → K, dotProduct x (A *ᵥ y) = -dotProduct y (A *ᵥ x) := by
        intro x y
        have hT : Aᵀ = -A := by ext p q; simp [hA_skew p q]
        calc dotProduct x (A *ᵥ y)
            = dotProduct (Aᵀ *ᵥ x) y := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = dotProduct ((-A) *ᵥ x) y := by rw [hT]
          _ = -dotProduct y (A *ᵥ x) := by
              rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
      let A' : Matrix U U K := Matrix.of fun p q =>
        A p q - c⁻¹ * ((A *ᵥ u) p * (A *ᵥ w) q - (A *ᵥ w) p * (A *ᵥ u) q)
      have hA'_diag : ∀ p, A' p p = 0 := fun p => by
        simp only [A', Matrix.of_apply, hA_diag p]
        ring
      have hA'_skew : ∀ p q, A' q p = -A' p q := fun p q => by
        simp only [A', Matrix.of_apply, hA_skew p q]
        ring
      have hA'_mulVec : ∀ x : U → K, A' *ᵥ x =
          A *ᵥ x - (c⁻¹ * dotProduct (A *ᵥ w) x) • (A *ᵥ u) +
            (c⁻¹ * dotProduct (A *ᵥ u) x) • (A *ᵥ w) := by
        intro x
        ext p
        change ∑ q : U, (A p q - c⁻¹ * ((A *ᵥ u) p * (A *ᵥ w) q - (A *ᵥ w) p * (A *ᵥ u) q)) *
            x q =
          (A *ᵥ x) p - (c⁻¹ * ∑ q : U, (A *ᵥ w) q * x q) * (A *ᵥ u) p +
            (c⁻¹ * ∑ q : U, (A *ᵥ u) q * x q) * (A *ᵥ w) p
        have hrew : ∀ q : U,
            (A p q - c⁻¹ * ((A *ᵥ u) p * (A *ᵥ w) q - (A *ᵥ w) p * (A *ᵥ u) q)) * x q =
            A p q * x q - (c⁻¹ * (A *ᵥ u) p) * ((A *ᵥ w) q * x q) +
              (c⁻¹ * (A *ᵥ w) p) * ((A *ᵥ u) q * x q) := fun q => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (A *ᵥ x) p - (c⁻¹ * (A *ᵥ u) p) * (∑ q : U, (A *ᵥ w) q * x q) +
            (c⁻¹ * (A *ᵥ w) p) * (∑ q : U, (A *ᵥ u) q * x q) = _
        ring
      have hA'_u : A' *ᵥ u = 0 := by
        rw [hA'_mulVec]
        have h1 : dotProduct (A *ᵥ w) u = c := by rw [dotProduct_comm]
        have h2 : dotProduct (A *ᵥ u) u = 0 := by rw [dotProduct_comm]; exact hdot_self u
        rw [h1, h2, mul_zero, zero_smul, add_zero, inv_mul_cancel₀ hc_ne, one_smul, sub_self]
      have hA'_w : A' *ᵥ w = 0 := by
        rw [hA'_mulVec]
        have h1 : dotProduct (A *ᵥ w) w = 0 := by rw [dotProduct_comm]; exact hdot_self w
        have h2 : dotProduct (A *ᵥ u) w = -c := by rw [dotProduct_comm, hdot_skew]
        rw [h1, h2, mul_zero, zero_smul, sub_zero, mul_neg, inv_mul_cancel₀ hc_ne, neg_smul,
          one_smul, add_neg_cancel]
      have hA'_dot_skew : ∀ x y : U → K, dotProduct x (A' *ᵥ y) = -dotProduct y (A' *ᵥ x) := by
        intro x y
        have hT : A'ᵀ = -A' := by ext p q; simp [hA'_skew p q]
        calc dotProduct x (A' *ᵥ y)
            = dotProduct (A'ᵀ *ᵥ x) y := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = dotProduct ((-A') *ᵥ x) y := by rw [hT]
          _ = -dotProduct y (A' *ᵥ x) := by
              rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
      let P₂ : Submodule K (U → K) := Submodule.span K {A *ᵥ u, A *ᵥ w}
      have hsup : LinearMap.range A'.mulVecLin ⊔ P₂ = LinearMap.range A.mulVecLin := by
        apply le_antisymm
        · refine sup_le ?_ ?_
          · rintro _ ⟨x, rfl⟩
            refine ⟨x - (c⁻¹ * dotProduct (A *ᵥ w) x) • u +
              (c⁻¹ * dotProduct (A *ᵥ u) x) • w, ?_⟩
            change A *ᵥ _ = A' *ᵥ x
            rw [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
              hA'_mulVec]
          · refine Submodule.span_le.mpr ?_
            intro y hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
            rcases hy with rfl | rfl
            · exact ⟨u, rfl⟩
            · exact ⟨w, rfl⟩
        · rintro _ ⟨x, rfl⟩
          have hdecomp : A *ᵥ x = A' *ᵥ x +
              ((c⁻¹ * dotProduct (A *ᵥ w) x) • (A *ᵥ u) -
                (c⁻¹ * dotProduct (A *ᵥ u) x) • (A *ᵥ w)) := by
            rw [hA'_mulVec]; abel
          change A *ᵥ x ∈ _
          rw [hdecomp]
          refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
          exact Submodule.sub_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      have hinf : LinearMap.range A'.mulVecLin ⊓ P₂ = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨⟨x, rfl⟩, hyP⟩
        change A' *ᵥ x ∈ Submodule.span K {A *ᵥ u, A *ᵥ w} at hyP
        rw [Submodule.mem_span_pair] at hyP
        rcases hyP with ⟨a, b, hab⟩
        have hu0 : dotProduct u (A' *ᵥ x) = 0 := by
          rw [hA'_dot_skew, hA'_u, dotProduct_zero, neg_zero]
        have hw0 : dotProduct w (A' *ᵥ x) = 0 := by
          rw [hA'_dot_skew, hA'_w, dotProduct_zero, neg_zero]
        have hb : b = 0 := by
          rw [← hab, dotProduct_add, dotProduct_smul, dotProduct_smul, hdot_self u, smul_eq_mul,
            mul_zero, zero_add, smul_eq_mul] at hu0
          exact (mul_eq_zero.mp hu0).resolve_right hc_ne
        have ha : a = 0 := by
          rw [← hab, dotProduct_add, dotProduct_smul, dotProduct_smul, hdot_self w, smul_eq_mul,
            smul_eq_mul, mul_zero, add_zero, hdot_skew w u] at hw0
          have hneg : -(a * c) = 0 := by linear_combination hw0
          exact (mul_eq_zero.mp (neg_eq_zero.mp hneg)).resolve_right hc_ne
        rw [Submodule.mem_bot]
        change A' *ᵥ x = 0
        rw [← hab, ha, hb, zero_smul, zero_smul, add_zero]
      have hfinP₂ : Module.finrank K P₂ = 2 := by
        let e2 : (Fin 2 → K) ≃ₗ[K] P₂ :=
          { toFun := fun p => ⟨p 0 • (A *ᵥ u) + p 1 • (A *ᵥ w),
              Submodule.add_mem _
                (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
                (Submodule.smul_mem _ _
                  (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
            map_add' := fun p q => Subtype.ext <| by
              change (p 0 + q 0) • (A *ᵥ u) + (p 1 + q 1) • (A *ᵥ w) =
                (p 0 • (A *ᵥ u) + p 1 • (A *ᵥ w)) + (q 0 • (A *ᵥ u) + q 1 • (A *ᵥ w))
              rw [add_smul, add_smul]; abel
            map_smul' := fun s p => Subtype.ext <| by
              change (s * p 0) • (A *ᵥ u) + (s * p 1) • (A *ᵥ w) =
                s • (p 0 • (A *ᵥ u) + p 1 • (A *ᵥ w))
              rw [smul_add, mul_smul, mul_smul]
            invFun := fun y => ![-(c⁻¹ * dotProduct w y.1), c⁻¹ * dotProduct u y.1]
            left_inv := fun p => by
              ext k
              fin_cases k
              · simp only [Fin.zero_eta, Matrix.cons_val_zero, dotProduct_add, dotProduct_smul,
                  hdot_self w, hdot_skew w u, smul_eq_mul, mul_zero, add_zero]
                calc -(c⁻¹ * (p 0 * -c)) = (c⁻¹ * c) * p 0 := by ring
                  _ = p 0 := by rw [inv_mul_cancel₀ hc_ne, one_mul]
              · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, dotProduct_add,
                  dotProduct_smul, hdot_self u, smul_eq_mul, mul_zero, zero_add]
                calc c⁻¹ * (p 1 * c) = (c⁻¹ * c) * p 1 := by ring
                  _ = p 1 := by rw [inv_mul_cancel₀ hc_ne, one_mul]
            right_inv := fun y => Subtype.ext <| by
              rcases Submodule.mem_span_pair.mp y.2 with ⟨a, b, hab⟩
              dsimp
              rw [← hab, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
                dotProduct_smul, dotProduct_smul, hdot_self u, hdot_self w, hdot_skew w u,
                smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero,
                zero_add, add_zero]
              have ha : -(c⁻¹ * (a * -c)) = a := by
                calc -(c⁻¹ * (a * -c)) = (c⁻¹ * c) * a := by ring
                  _ = a := by rw [inv_mul_cancel₀ hc_ne, one_mul]
              have hb : c⁻¹ * (b * c) = b := by
                calc c⁻¹ * (b * c) = (c⁻¹ * c) * b := by ring
                  _ = b := by rw [inv_mul_cancel₀ hc_ne, one_mul]
              rw [ha, hb] }
        rw [← e2.finrank_eq, Module.finrank_pi, Fintype.card_fin]
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A'.mulVecLin) P₂
      rw [hsup, hinf, finrank_bot, add_zero, hfinP₂] at hgrass
      have hrk_eq : A'.rank + 2 = r := by
        rw [← hA_rk]
        exact hgrass.symm
      have hlt : A'.rank < r := by omega
      have hev' : Even A'.rank := ih A'.rank hlt A' hA'_diag hA'_skew rfl
      rw [← hrk_eq]
      exact hev'.add ⟨1, rfl⟩

/-- The triangle-edge 3-uniform hypergraph of `K_4` on `Fin 6` (edges `0..5`, triangles
`{0,1,3}, {0,2,4}, {1,2,5}, {3,4,5}`). -/
def k4Hypergraph : Uniform3Hypergraph (Fin 6) where
  edges := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}, {3, 4, 5}}
  uniform := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

private def k4HasEdge (i j k : Fin 6) : Bool :=
  let hasTriple (a b c : Fin 6) : Bool :=
    (i == a && ((j == b && k == c) || (j == c && k == b))) ||
    (i == b && ((j == a && k == c) || (j == c && k == a))) ||
    (i == c && ((j == a && k == b) || (j == b && k == a)))
  hasTriple 0 1 3 || hasTriple 0 2 4 || hasTriple 1 2 5 || hasTriple 3 4 5

private lemma finset_triple_eq_iff {α : Type*} [DecidableEq α] {a b c i j k : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ({i, j, k} : Finset α) = {a, b, c} ↔
      (i = a ∧ ((j = b ∧ k = c) ∨ (j = c ∧ k = b))) ∨
      (i = b ∧ ((j = a ∧ k = c) ∨ (j = c ∧ k = a))) ∨
      (i = c ∧ ((j = a ∧ k = b) ∨ (j = b ∧ k = a))) := by
  constructor
  · intro h
    have hi : i ∈ ({a, b, c} : Finset α) := h ▸ by simp
    have hj : j ∈ ({a, b, c} : Finset α) := h ▸ by simp
    have hk : k ∈ ({a, b, c} : Finset α) := h ▸ by simp
    have ha : a ∈ ({i, j, k} : Finset α) := h.symm ▸ by simp
    have hb : b ∈ ({i, j, k} : Finset α) := h.symm ▸ by simp
    have hc : c ∈ ({i, j, k} : Finset α) := h.symm ▸ by simp
    have hab' := hab.symm
    have hbc' := hbc.symm
    have hac' := hac.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk ha hb hc
    rcases hi with rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;>
    tauto
  · intro h
    rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    ext x <;> simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto

private lemma mem_k4Edges_iff_hasEdge (i j k : Fin 6) :
    ({i, j, k} : Finset (Fin 6)) ∈ k4Hypergraph.edges ↔ k4HasEdge i j k = true := by
  simp only [k4Hypergraph, Finset.mem_insert, Finset.mem_singleton]
  rw [finset_triple_eq_iff (by decide) (by decide) (by decide),
    finset_triple_eq_iff (by decide) (by decide) (by decide),
    finset_triple_eq_iff (by decide) (by decide) (by decide),
    finset_triple_eq_iff (by decide) (by decide) (by decide)]
  simp [k4HasEdge, or_assoc]

private def k4SliceEntry (k i j : Fin 6) : ℤ :=
  match k.val, i.val, j.val with
  | 0, 1, 3 => 1  | 0, 3, 1 => -1 | 0, 2, 4 => 1  | 0, 4, 2 => -1
  | 1, 0, 3 => -1 | 1, 3, 0 => 1  | 1, 2, 5 => 1  | 1, 5, 2 => -1
  | 2, 0, 4 => -1 | 2, 4, 0 => 1  | 2, 1, 5 => -1 | 2, 5, 1 => 1
  | 3, 0, 1 => 1  | 3, 1, 0 => -1 | 3, 4, 5 => 1  | 3, 5, 4 => -1
  | 4, 0, 2 => 1  | 4, 2, 0 => -1 | 4, 3, 5 => -1 | 4, 5, 3 => 1
  | 5, 1, 2 => 1  | 5, 2, 1 => -1 | 5, 3, 4 => 1  | 5, 4, 3 => -1
  | _, _, _ => 0

private lemma k4SliceEntry_eq_ite :
    ∀ (k i j : Fin 6), (if k4HasEdge i j k then altSign i j k else 0) = k4SliceEntry k i j := by
  decide

private def k4BlowupXEntry (k : Fin 6) (a b : Fin 2) : ℤ :=
  match k.val, a.val, b.val with
  | 0, 0, 1 => 1
  | 1, 0, 1 => 1 | 1, 1, 0 => 1
  | 2, 1, 0 => 1
  | 3, 0, 0 => 1
  | 4, 0, 0 => 1
  | 5, 0, 0 => 1 | 5, 1, 1 => 1
  | _, _, _ => 0

private def k4BlowupEntry (i : Fin 6) (a : Fin 2) (j : Fin 6) (b : Fin 2) : ℤ :=
  k4SliceEntry 0 i j * k4BlowupXEntry 0 a b +
  k4SliceEntry 1 i j * k4BlowupXEntry 1 a b +
  k4SliceEntry 2 i j * k4BlowupXEntry 2 a b +
  k4SliceEntry 3 i j * k4BlowupXEntry 3 a b +
  k4SliceEntry 4 i j * k4BlowupXEntry 4 a b +
  k4SliceEntry 5 i j * k4BlowupXEntry 5 a b

private def k4InvNat : ℕ → ℕ → ℤ
  | 0, 0 => -1 | 0, 2 => 2  | 0, 9 => 3  | 0, 11 => 1
  | 1, 1 => 3  | 1, 3 => -7 | 1, 5 => -1 | 1, 6 => 1  | 1, 8 => -5 | 1, 10 => -2
  | 2, 2 => 1  | 2, 9 => 1  | 2, 11 => 1
  | 3, 1 => 1  | 3, 3 => -3 | 3, 5 => -1 | 3, 8 => -2 | 3, 10 => -1
  | 4, 2 => 1  | 4, 9 => 1
  | 5, 1 => 1  | 5, 3 => -2 | 5, 8 => -2 | 5, 10 => -1
  | 6, 3 => -1 | 6, 8 => -1
  | 7, 0 => -1 | 7, 2 => 2  | 7, 9 => 2  | 7, 11 => 1
  | 8, 1 => -1 | 8, 3 => 1  | 8, 8 => 1
  | 9, 0 => 1  | 9, 2 => -2 | 9, 7 => 1  | 9, 9 => -3 | 9, 11 => -1
  | 10, 1 => 1 | 10, 3 => -3 | 10, 8 => -2 | 10, 10 => -1
  | 11, 0 => -2 | 11, 2 => 5 | 11, 4 => 1 | 11, 7 => -1 | 11, 9 => 7 | 11, 11 => 3
  | _, _ => 0

private def k4InvEntry (i : Fin 6) (a : Fin 2) (j : Fin 6) (b : Fin 2) : ℤ :=
  k4InvNat (2 * i.val + a.val) (2 * j.val + b.val)

private def k4ProdEntry (i : Fin 6) (a : Fin 2) (j : Fin 6) (b : Fin 2) : ℤ :=
  k4BlowupEntry i a 0 0 * k4InvEntry 0 0 j b +
  k4BlowupEntry i a 0 1 * k4InvEntry 0 1 j b +
  k4BlowupEntry i a 1 0 * k4InvEntry 1 0 j b +
  k4BlowupEntry i a 1 1 * k4InvEntry 1 1 j b +
  k4BlowupEntry i a 2 0 * k4InvEntry 2 0 j b +
  k4BlowupEntry i a 2 1 * k4InvEntry 2 1 j b +
  k4BlowupEntry i a 3 0 * k4InvEntry 3 0 j b +
  k4BlowupEntry i a 3 1 * k4InvEntry 3 1 j b +
  k4BlowupEntry i a 4 0 * k4InvEntry 4 0 j b +
  k4BlowupEntry i a 4 1 * k4InvEntry 4 1 j b +
  k4BlowupEntry i a 5 0 * k4InvEntry 5 0 j b +
  k4BlowupEntry i a 5 1 * k4InvEntry 5 1 j b

private lemma k4ProdEntry_eq_one :
    ∀ (i : Fin 6) (a : Fin 2) (j : Fin 6) (b : Fin 2),
      k4ProdEntry i a j b = if i = j ∧ a = b then 1 else 0 := by
  decide

/-- **Theorem 4.3(1–2) — Characteristic-Free `K_4` Alternating 3-Tensor Separation:**
Over **every** field `K` (including `char K = 2`!), the alternating 3-tensor contraction space
`L_∧(K_4)` on the 6 edges of `K_4` satisfies:
1. Every commutative combination `M(c) = ∑ k, c_k A_k` is alternating with `M(c) *ᵥ c = 0`,
   forcing `rank(M(c)) ≤ 4` for all `c : Fin 6 → K`.
2. `rank(A_0) = 4`, so `rk₁(L_∧(K_4)) = 4`.
3. There exists an explicit `d = 2` `{0, 1}`-blowup `B = ∑ k, A_k ⊗ X_k` that is unimodular
   over `ℤ` (hence invertible over every field `K`), achieving `rank(B) = 12 = 2 · 6` and
   certifying `rk₁(L_∧(K_4)) = 4 < 6 = ncRank(L_∧(K_4))` over every field `K`! -/
theorem tuza_K4_alt3Tensor_commRank_lt_ncRank (K : Type*) [Field K] :
    (∀ c : Fin 6 → K, (∑ k : Fin 6, c k • alt3Slice k4Hypergraph K k).rank ≤ 4) ∧
    (alt3Slice k4Hypergraph K 0).rank = 4 ∧
    (∃ X : Fin 6 → Matrix (Fin 2) (Fin 2) K,
      (blowupMat (alt3Slice k4Hypergraph K) X).rank = 12) ∧
    ncRank (alt3TensorSpace k4Hypergraph K) = 6 := by
  have hslice_eq : ∀ (k i j : Fin 6),
      alt3Slice k4Hypergraph K k i j = (k4SliceEntry k i j : K) := by
    intro k i j
    rw [← k4SliceEntry_eq_ite k i j]
    simp only [alt3Slice, Matrix.of_apply, mem_k4Edges_iff_hasEdge]
    split_ifs <;> simp
  have hupper : ∀ c : Fin 6 → K, (∑ k : Fin 6, c k • alt3Slice k4Hypergraph K k).rank ≤ 4 := by
    intro c
    set M := ∑ k : Fin 6, c k • alt3Slice k4Hypergraph K k
    have hdiag : ∀ i, M i i = 0 := fun i => by
      simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [(alt3Slice_alternating k4Hypergraph k).1 i, mul_zero]
    have hskew : ∀ i j, M j i = -M i j := fun i j => by
      simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(alt3Slice_alternating k4Hypergraph k).2 i j]
      ring
    have hev : Even M.rank := even_rank_of_alternating M hdiag hskew
    by_cases hc : c = 0
    · subst hc
      have hM0 : M = 0 := by simp [M]
      rw [hM0]
      unfold Matrix.rank
      rw [Matrix.mulVecLin_zero, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le 4
    · have hker_pos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by
        have hmem : c ∈ LinearMap.ker M.mulVecLin := by
          rw [LinearMap.mem_ker]
          exact alt3LinComb_mulVec_self k4Hypergraph c
        exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨c, hmem⟩, fun h => hc (congrArg Subtype.val h)⟩
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [Module.finrank_pi, Fintype.card_fin] at hrn
      have hle5 : M.rank ≤ 5 := by unfold Matrix.rank; omega
      rcases hev with ⟨t, ht⟩
      omega
  have hrk4 : (alt3Slice k4Hypergraph K 0).rank = 4 := by
    apply le_antisymm
    · let e0 : Fin 6 → K := Pi.single (0 : Fin 6) (1 : K)
      have h0 : alt3Slice k4Hypergraph K 0 =
          ∑ k : Fin 6, e0 k • alt3Slice k4Hypergraph K k := by
        rw [Finset.sum_eq_single 0]
        · simp [e0]
        · intro k _ hk; simp [e0, Pi.single_eq_of_ne hk]
        · intro h; exact (h (Finset.mem_univ 0)).elim
      rw [h0]
      exact hupper e0
    · have hA0 : ∀ i j : Fin 6,
          alt3Slice k4Hypergraph K 0 i j = (k4SliceEntry 0 i j : K) := hslice_eq 0
      have hsub : coordSub (K := K) ({1, 2, 3, 4} : Finset (Fin 6)) ≤
          LinearMap.range (alt3Slice k4Hypergraph K 0).mulVecLin := by
        intro y hy
        refine ⟨![0, -(y 3), -(y 4), y 1, y 2, 0], ?_⟩
        ext i
        change (alt3Slice k4Hypergraph K 0 *ᵥ ![0, -(y 3), -(y 4), y 1, y 2, 0]) i = y i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, hA0, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
        fin_cases i
        · have hy0 : y 0 = 0 := hy 0 (by decide)
          change (0 : ℤ) * 0 + (0 : ℤ) * -(y 3) + (0 : ℤ) * -(y 4) +
            (0 : ℤ) * y 1 + (0 : ℤ) * y 2 + (0 : ℤ) * 0 = y 0
          rw [hy0]; push_cast; ring
        · change (0 : ℤ) * 0 + (0 : ℤ) * -(y 3) + (0 : ℤ) * -(y 4) +
            (1 : ℤ) * y 1 + (0 : ℤ) * y 2 + (0 : ℤ) * 0 = y 1
          push_cast; ring
        · change (0 : ℤ) * 0 + (0 : ℤ) * -(y 3) + (0 : ℤ) * -(y 4) +
            (0 : ℤ) * y 1 + (1 : ℤ) * y 2 + (0 : ℤ) * 0 = y 2
          push_cast; ring
        · change (0 : ℤ) * 0 + (-1 : ℤ) * -(y 3) + (0 : ℤ) * -(y 4) +
            (0 : ℤ) * y 1 + (0 : ℤ) * y 2 + (0 : ℤ) * 0 = y 3
          push_cast; ring
        · change (0 : ℤ) * 0 + (0 : ℤ) * -(y 3) + (-1 : ℤ) * -(y 4) +
            (0 : ℤ) * y 1 + (0 : ℤ) * y 2 + (0 : ℤ) * 0 = y 4
          push_cast; ring
        · have hy5 : y 5 = 0 := hy 5 (by decide)
          change (0 : ℤ) * 0 + (0 : ℤ) * -(y 3) + (0 : ℤ) * -(y 4) +
            (0 : ℤ) * y 1 + (0 : ℤ) * y 2 + (0 : ℤ) * 0 = y 5
          rw [hy5]; push_cast; ring
      have h4 : (4 : ℕ) = ({1, 2, 3, 4} : Finset (Fin 6)).card := by decide
      rw [h4, ← finrank_coordSub (K := K)]
      exact Submodule.finrank_mono hsub
  let X_K : Fin 6 → Matrix (Fin 2) (Fin 2) K := fun k =>
    Matrix.of fun a b => (k4BlowupXEntry k a b : K)
  let B_K : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) K :=
    blowupMat (alt3Slice k4Hypergraph K) X_K
  let Binv_K : Matrix (Fin 6 × Fin 2) (Fin 6 × Fin 2) K :=
    Matrix.of fun r c => (k4InvEntry r.1 r.2 c.1 c.2 : K)
  have hB_entry : ∀ (i : Fin 6) (a : Fin 2) (j : Fin 6) (b : Fin 2),
      B_K (i, a) (j, b) = (k4BlowupEntry i a j b : K) := by
    intro i a j b
    simp only [B_K, blowupMat, Fin.sum_univ_six, Matrix.add_apply, Matrix.kronecker_apply,
      X_K, Matrix.of_apply, hslice_eq, k4BlowupEntry]
    push_cast
    rfl
  have hB_mul_inv : B_K * Binv_K = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_six, Fin.sum_univ_two, hB_entry, Binv_K, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    have hcast : ((k4ProdEntry i a j b : ℤ) : K) = if i = j ∧ a = b then 1 else 0 := by
      rw [k4ProdEntry_eq_one i a j b]
      split_ifs <;> simp
    rw [← hcast]
    unfold k4ProdEntry
    push_cast
    ring
  have hB_rk : B_K.rank = 12 := by
    have hsurj : Function.Surjective B_K.mulVecLin := fun y =>
      ⟨Binv_K *ᵥ y, by
        change B_K *ᵥ (Binv_K *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, hB_mul_inv, Matrix.one_mulVec]⟩
    have htop : LinearMap.range B_K.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    unfold Matrix.rank
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hnc6 : ncRank (alt3TensorSpace k4Hypergraph K) = 6 := by
    apply le_antisymm
    · simpa [Module.finrank_pi] using ncRank_le_finrank_cod (alt3TensorSpace k4Hypergraph K)
    · have hbd := blowup_rank_le_mul_ncRank (alt3Slice k4Hypergraph K) X_K
      rw [Fintype.card_fin] at hbd
      change B_K.rank ≤ 2 * ncRank (alt3TensorSpace k4Hypergraph K) at hbd
      omega
  exact ⟨hupper, hrk4, ⟨X_K, hB_rk⟩, hnc6⟩

/--
info: 'DATG.Core.NoncommutativeRankAndQuivers.tuza_K4_alt3Tensor_commRank_lt_ncRank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tuza_K4_alt3Tensor_commRank_lt_ncRank

end TuzaBridge

end DATG.Core.NoncommutativeRankAndQuivers

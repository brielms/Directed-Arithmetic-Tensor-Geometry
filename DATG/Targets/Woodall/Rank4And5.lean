/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Woodall.ExactK3
import DATG.Targets.Woodall
import DATG.Core.MatroidIntersection
import DATG.Core.PlanarDuality
import DATG.Core.LucchesiYounger
import DATG.Core.CutFlow

/-!
# DATG.Targets.Woodall.Rank4And5 — Paper 5 Exact Woodall `k = 3` Rank-4/5 Matroids & `G_012`

Lean 4.35 kernel-verified formalization of the Paper 5 (Astra #117 + Helium B3) theorems:

1. **Section 1 — Matroid Duality, Minor Gluing, and Universal Rank-1/Rank-2 Gluing:**
   - Transport along equivalences, `closure_inter_of_indep`, two-base partition equivalence via
     Edmonds's covering theorem, self-duality of `IsGoodMatroid`, restriction–contraction duality,
     `rank1_universal_gluing`, `rank1_universal_gluing_symm`, `rank2_universal_gluing_symm`,
     and unified tight 3-base split gluing.
2. **Section 2 — Rank-`≤ 3` Removable-Basis Theorem & `K_4` Completion Lemma:**
   - Classification of bad 6-element rank-3 residuals as `M(K_4)`, `k4_completion_lemma`
     (Astra #117 Lemma 4.2), and `rank_le_three_removable_basis`.
3. **Section 3 — Astra #117 Finite Lemma 4.3 (Strict Bad Rank-4 Classification & Replacement Table):**
   - Pure-kernel `decide +kernel` verification of the 256-seed / 7-orbit derivation trees
     (`split` & `spike`), all 98 single-extra-nonbasis refutations, and the exact deletion
     replacement table (Table 5.1).
4. **Section 4 — Astra #117 Theorem 4.1 (`rank_le_four_removable_basis_thm`) &
   Helium B3 Theorem 2 (`rank5_tight_split_reduction`):**
   - Parallel-pair elimination in rank 4, strict-type (`spike`/`split`) elimination,
     12-Hamilton-path `M(K_4)`-plane elimination, Theorem 4.1, and Rank-5 Tight-Split Reduction.
5. **Section 5 — Astra #117 Theorem A (`woodall_k3_of_rho_le_four`):**
   - Cut-vertex block reduction, residue-preserving sink-regular lift, active matroid 3-base
     decomposition, König matching realization, component-paired signed-flow thresholding,
     strong-flip projection, `N_{≠0} ≤ 9` corollary, and strictly positive weighted corollary.
6. **Section 6 — Helium B3 Proposition 6 (`g012_refutes_p2free_forest_peel`):**
   - Explicit 36-vertex, 102-arc, 68-face simple Eulerian planar combinatorial map `G012Map`
     (certified `IsPlanarMap` via `euler_poincare_formula`) and exact refutation of universal
     `P⃗_2`-free forest `(1, 2)`-peels.
-/

namespace DATG.Targets.Woodall.Rank4And5

open scoped BigOperators Matrix
open DATG.Core.CutFlow
open DATG.Core.TotalUnimodularity
open DATG.Core.LucchesiYounger
open DATG.Core.MatroidIntersection
open DATG.Core.PlanarDuality
open DATG.Targets.Woodall
open DATG.Targets.Woodall.ExactK3

/-! ## Section 1: Matroid Duality, Minor Gluing & Universal Rank-1/Rank-2 Gluing -/

section MatroidInfra

open scoped Classical

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A finite matroid partitions into three disjoint bases. -/
def HasThreeBasePartition (M : FinMatroid α) : Prop :=
  ∃ B₀ B₁ B₂ : Finset α,
    M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧ M.IsBasis B₂ Finset.univ ∧
    Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂ ∧
    B₀ ∪ B₁ ∪ B₂ = Finset.univ

/-- A finite matroid partitions into two disjoint bases. -/
def HasTwoBasePartition (M : FinMatroid α) : Prop :=
  ∃ B₀ B₁ : Finset α,
    M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
    Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ

/-- A finite matroid admits a basis whose complement is good. -/
def HasGoodBasisComplement (M : FinMatroid α) : Prop :=
  ∃ B : Finset α, M.IsBasis B Finset.univ ∧ IsGoodMatroid (matroidRestrict M (Finset.univ \ B))

private lemma disjoint_image_of_inj {γ δ : Type*} [DecidableEq δ] {f : γ → δ}
    (hf : Function.Injective f) {s t : Finset γ} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp h ha (hf hab.symm ▸ hb)

/-- Transport a `FinMatroid` along an equivalence `e : α ≃ β`. -/
def matroidTransfer (M : FinMatroid α) (e : α ≃ β) : FinMatroid β where
  Indep I := M.Indep (I.image e.symm)
  indep_empty := by simpa using M.indep_empty
  indep_subset hIJ hJ := M.indep_subset (Finset.image_subset_image hIJ) hJ
  indep_aug {I J} hI hJ hlt := by
    have hlt' : (I.image e.symm).card < (J.image e.symm).card := by
      rwa [Finset.card_image_of_injective _ e.symm.injective,
           Finset.card_image_of_injective _ e.symm.injective]
    obtain ⟨x, hx, hind⟩ := M.indep_aug hI hJ hlt'
    rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hxI⟩
    rcases Finset.mem_image.mp hxJ with ⟨b, hbJ, rfl⟩
    refine ⟨b, Finset.mem_sdiff.mpr ⟨hbJ, fun hbI => hxI (Finset.mem_image_of_mem _ hbI)⟩, ?_⟩
    simpa [Finset.image_insert] using hind

lemma matroidTransfer_rank (M : FinMatroid α) (e : α ≃ β) (S : Finset β) :
    (matroidTransfer M e).rank S = M.rank (S.image e.symm) := by
  apply le_antisymm
  · refine (matroidTransfer M e).rank_le_of_forall fun I hIS hI => ?_
    calc I.card = (I.image e.symm).card := (Finset.card_image_of_injective _ e.symm.injective).symm
      _ ≤ M.rank (S.image e.symm) := M.card_le_rank (Finset.image_subset_image hIS) hI
  · obtain ⟨B, hBS, hBind, hBcard⟩ := M.exists_indep_card_eq_rank (S.image e.symm)
    have himg : (B.image e).image e.symm = B := by
      ext x; simp
    have hsub : B.image e ⊆ S := by
      intro b hb; rcases Finset.mem_image.mp hb with ⟨a, haB, rfl⟩
      rcases Finset.mem_image.mp (hBS haB) with ⟨b', hb'S, heq⟩
      have : e a = b' := by simpa using congrArg e heq.symm
      exact this ▸ hb'S
    calc M.rank (S.image e.symm) = B.card := hBcard.symm
      _ = (B.image e).card := (Finset.card_image_of_injective _ e.injective).symm
      _ ≤ (matroidTransfer M e).rank S := (matroidTransfer M e).card_le_rank hsub
          (by change M.Indep ((B.image e).image e.symm); rw [himg]; exact hBind)

lemma matroidTransfer_isBasis_univ (M : FinMatroid α) (e : α ≃ β) (B : Finset β) :
    (matroidTransfer M e).IsBasis B Finset.univ ↔ M.IsBasis (B.image e.symm) Finset.univ := by
  have huniv : (Finset.univ : Finset β).image e.symm = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e x, e.symm_apply_apply x⟩
  constructor
  · intro hB
    have hcard : B.card = M.rank Finset.univ := by
      have := ((matroidTransfer M e).isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB
      rwa [matroidTransfer_rank, huniv] at this
    exact (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hB.2.1).mpr
      ((Finset.card_image_of_injective _ e.symm.injective).trans hcard)
  · intro hB
    have hcard : (B.image e.symm).card = M.rank Finset.univ :=
      (M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB
    rw [Finset.card_image_of_injective _ e.symm.injective] at hcard
    exact ((matroidTransfer M e).isBasis_iff_card_eq_rank (Finset.subset_univ _) hB.2.1).mpr
      (by rw [matroidTransfer_rank, huniv]; exact hcard)

lemma isGoodMatroid_transfer (M : FinMatroid α) (e : α ≃ β) :
    IsGoodMatroid (matroidTransfer M e) ↔ IsGoodMatroid M := by
  have huniv : (Finset.univ : Finset β).image e.symm = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e x, e.symm_apply_apply x⟩
  have hrank : (matroidTransfer M e).rank Finset.univ = M.rank Finset.univ := by
    rw [matroidTransfer_rank, huniv]
  have hcard : Fintype.card β = Fintype.card α := Fintype.card_congr e.symm
  constructor
  · rintro ⟨hc, hgood⟩
    refine ⟨by omega, fun P => ?_⟩
    let P' : PerfectPairing β :=
      { mate := fun b => e (P.mate (e.symm b))
        invol := fun b => by simp [P.invol]
        ne_self := fun b h => P.ne_self (e.symm b) (by simpa using congrArg e.symm h) }
    obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu, hsep⟩ := hgood P'
    refine ⟨B₀.image e.symm, B₁.image e.symm,
      (matroidTransfer_isBasis_univ M e B₀).mp hB₀,
      (matroidTransfer_isBasis_univ M e B₁).mp hB₁,
      disjoint_image_of_inj e.symm.injective hd,
      by rw [← Finset.image_union, hu, huniv], fun x => ?_⟩
    have hx : x ∈ B₀.image e.symm ↔ e x ∈ B₀ := by
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨b, hb, rfl⟩; simpa using hb
      · intro h; exact Finset.mem_image.mpr ⟨e x, h, e.symm_apply_apply x⟩
    have hm : P.mate x ∈ B₁.image e.symm ↔ P'.mate (e x) ∈ B₁ := by
      dsimp only [P']; rw [e.symm_apply_apply]
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨b, hb, heq⟩
        have : e (P.mate x) = b := by simpa using congrArg e heq.symm
        exact this ▸ hb
      · intro h; exact Finset.mem_image.mpr ⟨e (P.mate x), h, e.symm_apply_apply _⟩
    rw [hx, hm]; exact hsep (e x)
  · rintro ⟨hc, hgood⟩
    refine ⟨by omega, fun P => ?_⟩
    let P' : PerfectPairing α :=
      { mate := fun a => e.symm (P.mate (e a))
        invol := fun a => by simp [P.invol]
        ne_self := fun a h => P.ne_self (e a) (by simpa using congrArg e h) }
    obtain ⟨A₀, A₁, hA₀, hA₁, hd, hu, hsep⟩ := hgood P'
    have hiu : (Finset.univ : Finset α).image e = Finset.univ := by
      ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e.symm b, e.apply_symm_apply b⟩
    have himg_id : ∀ S : Finset α, (S.image e).image e.symm = S := fun S => by ext a; simp
    refine ⟨A₀.image e, A₁.image e,
      (matroidTransfer_isBasis_univ M e _).mpr (by rw [himg_id]; exact hA₀),
      (matroidTransfer_isBasis_univ M e _).mpr (by rw [himg_id]; exact hA₁),
      disjoint_image_of_inj e.injective hd,
      by rw [← Finset.image_union, hu, hiu], fun b => ?_⟩
    have hb : b ∈ A₀.image e ↔ e.symm b ∈ A₀ := by
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩; simpa using ha
      · intro h; exact Finset.mem_image.mpr ⟨e.symm b, h, e.apply_symm_apply b⟩
    have hm : P.mate b ∈ A₁.image e ↔ P'.mate (e.symm b) ∈ A₁ := by
      dsimp only [P']; rw [e.apply_symm_apply]
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩
        have : e.symm (P.mate b) = a := by simpa using congrArg e.symm heq.symm
        exact this ▸ ha
      · intro h; exact Finset.mem_image.mpr ⟨e.symm (P.mate b), h, e.apply_symm_apply _⟩
    rw [hb, hm]; exact hsep (e.symm b)

/-- Intersection of closures of two subsets of a common independent set (Astra #117 §2). -/
lemma closure_inter_of_indep (M : FinMatroid α) {I J K : Finset α}
    (hK : M.Indep K) (hIK : I ⊆ K) (hJK : J ⊆ K) :
    M.closure I ∩ M.closure J = M.closure (I ∩ J) := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxI, hxJ⟩
    rw [M.mem_closure] at hxI hxJ ⊢
    have hIJ_ind : M.Indep (I ∪ J) := M.indep_subset (Finset.union_subset hIK hJK) hK
    have hI_ind : M.Indep I := M.indep_subset hIK hK
    have hJ_ind : M.Indep J := M.indep_subset hJK hK
    have hint_ind : M.Indep (I ∩ J) := M.indep_subset (Finset.inter_subset_left.trans hIK) hK
    have hsub := M.rank_submodular (insert x I) (insert x J)
    have hcap : insert x I ∩ insert x J = insert x (I ∩ J) := by ext y; simp; tauto
    have hcup : insert x I ∪ insert x J = insert x (I ∪ J) := by ext y; simp
    rw [hcap, hcup, hxI, hxJ] at hsub
    have hrI : M.rank I = I.card := M.rank_eq_card_iff_indep.mpr hI_ind
    have hrJ : M.rank J = J.card := M.rank_eq_card_iff_indep.mpr hJ_ind
    have hrInt : M.rank (I ∩ J) = (I ∩ J).card := M.rank_eq_card_iff_indep.mpr hint_ind
    have hrU : (I ∪ J).card ≤ M.rank (insert x (I ∪ J)) := by
      rw [← M.rank_eq_card_iff_indep.mpr hIJ_ind]
      exact M.rank_mono (Finset.subset_insert x _)
    have hcard := Finset.card_union_add_card_inter I J
    have hge : M.rank (I ∩ J) ≤ M.rank (insert x (I ∩ J)) := M.rank_mono (Finset.subset_insert x _)
    omega
  · exact Finset.subset_inter (M.closure_mono Finset.inter_subset_left)
      (M.closure_mono Finset.inter_subset_right)

/-- Edmonds's two-base partition criterion: a matroid on `2r` elements splits into two disjoint
bases iff `|X| ≤ 2 * r(X)` for every subset `X`. -/
lemma two_bases_partition_iff (M : FinMatroid α)
    (hcard : Fintype.card α = 2 * M.rank Finset.univ) :
    HasTwoBasePartition M ↔ ∀ X : Finset α, X.card ≤ 2 * M.rank X := by
  constructor
  · rintro ⟨B₀, B₁, hB₀, hB₁, _, hu⟩ X
    have hsub : X ⊆ (X ∩ B₀) ∪ (X ∩ B₁) := fun x hx => by
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h1⟩)
    have h0 : (X ∩ B₀).card ≤ M.rank X :=
      M.card_le_rank Finset.inter_subset_left (M.indep_subset Finset.inter_subset_right hB₀.2.1)
    have h1 : (X ∩ B₁).card ≤ M.rank X :=
      M.card_le_rank Finset.inter_subset_left (M.indep_subset Finset.inter_subset_right hB₁.2.1)
    calc X.card ≤ ((X ∩ B₀) ∪ (X ∩ B₁)).card := Finset.card_le_card hsub
      _ ≤ (X ∩ B₀).card + (X ∩ B₁).card := Finset.card_union_le _ _
      _ ≤ 2 * M.rank X := by omega
  · intro hcond
    obtain ⟨f, hf_ind, hf_cov⟩ := (edmonds_matroid_covering_iff M 2).mpr hcond
    have hcov : f 0 ∪ f 1 = Finset.univ := by
      ext x; rw [hf_cov]; simp [Fin.exists_fin_two]
    have hle0 : (f 0).card ≤ M.rank Finset.univ := M.card_le_rank (Finset.subset_univ _) (hf_ind 0)
    have hle1 : (f 1).card ≤ M.rank Finset.univ := M.card_le_rank (Finset.subset_univ _) (hf_ind 1)
    have hcu := Finset.card_union_add_card_inter (f 0) (f 1)
    rw [hcov, Finset.card_univ, hcard] at hcu
    have hdisj : Disjoint (f 0) (f 1) := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (by omega))
    refine ⟨f 0, f 1,
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) (hf_ind 0)).mpr (by omega),
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) (hf_ind 1)).mpr (by omega),
      hdisj, hcov⟩

/-- Bases of the dual matroid are complements of bases of `M`. -/
lemma dual_isBasis_univ_iff (M : FinMatroid α) (B : Finset α) :
    M.dual.IsBasis B Finset.univ ↔ M.IsBasis (Finset.univ \ B) Finset.univ := by
  have hr_le : M.rank Finset.univ ≤ Fintype.card α := by
    simpa [Finset.card_univ] using M.rank_le_card Finset.univ
  have hdr : M.dual.rank Finset.univ = Fintype.card α - M.rank Finset.univ := by
    rw [M.dual_rank, Finset.sdiff_self, M.rank_empty, Finset.card_univ]; omega
  have hcomp_card : (Finset.univ \ B).card + B.card = Fintype.card α := by
    simpa [Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
  constructor
  · intro hB
    have hBc : B.card = M.dual.rank Finset.univ :=
      (M.dual.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB
    obtain ⟨C, hCbas, hdisj⟩ := M.dual_indep_iff.mp hB.2.1
    have hCsub : C ⊆ Finset.univ \ B := fun x hxC =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxB => Finset.disjoint_left.mp hdisj hxB hxC⟩
    have hCc : C.card = M.rank Finset.univ :=
      (M.isBasis_iff_card_eq_rank hCbas.1 hCbas.2.1).mp hCbas
    have hEq : C = Finset.univ \ B := Finset.eq_of_subset_of_card_le hCsub (by omega)
    exact hEq ▸ hCbas
  · intro hC
    have hCc : (Finset.univ \ B).card = M.rank Finset.univ :=
      (M.isBasis_iff_card_eq_rank hC.1 hC.2.1).mp hC
    have hind : M.dual.Indep B :=
      M.dual_indep_iff.mpr ⟨Finset.univ \ B, hC, Finset.disjoint_sdiff⟩
    exact (M.dual.isBasis_iff_card_eq_rank (Finset.subset_univ B) hind).mpr (by omega)

/-- Goodness of a 2-base matroid is self-dual: `IsGoodMatroid M.dual ↔ IsGoodMatroid M`. -/
theorem isGoodMatroid_dual_iff (M : FinMatroid α) :
    IsGoodMatroid M.dual ↔ IsGoodMatroid M := by
  have h1 : ∀ N : FinMatroid α, IsGoodMatroid N → IsGoodMatroid N.dual := by
    intro N ⟨hcard, hgood⟩
    have hdr : N.dual.rank Finset.univ = N.rank Finset.univ := by
      rw [N.dual_rank, Finset.sdiff_self, N.rank_empty, Finset.card_univ]; omega
    refine ⟨by rw [hdr]; exact hcard, fun P => ?_⟩
    obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu, hsep⟩ := hgood P
    have hB1eq : Finset.univ \ B₀ = B₁ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hx; exact (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).resolve_left hx
      · intro hx h0; exact Finset.disjoint_left.mp hd h0 hx
    have hB0eq : Finset.univ \ B₁ = B₀ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hx; exact (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).resolve_right hx
      · intro hx h1; exact Finset.disjoint_left.mp hd hx h1
    refine ⟨B₁, B₀, (dual_isBasis_univ_iff N B₁).mpr (hB0eq ▸ hB₀),
      (dual_isBasis_univ_iff N B₀).mpr (hB1eq ▸ hB₁), hd.symm, (Finset.union_comm B₁ B₀).trans hu,
      fun x => by have := hsep (P.mate x); rw [P.invol] at this; exact this.symm⟩
  exact ⟨fun h => M.dual_dual ▸ h1 M.dual h, h1 M⟩

/-- Restriction–contraction duality: `(M | F)*` equals `M* / (E \ F)` up to canonical subtype equiv. -/
lemma matroidRestrict_dual_eq_transfer_contract (M : FinMatroid α) (F : Finset α) :
    (matroidRestrict M F).dual =
      matroidTransfer (matroidContract M.dual (Finset.univ \ F))
        { toFun := fun x => ⟨x.1, by simpa using x.2⟩
          invFun := fun x => ⟨x.1, by simp [x.2]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } := by
  let e : {x : α // x ∉ Finset.univ \ F} ≃ {x : α // x ∈ F} :=
    { toFun := fun x => ⟨x.1, by simpa using x.2⟩
      invFun := fun x => ⟨x.1, by simp [x.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ext I
  rw [← (matroidRestrict M F).dual.rank_eq_card_iff_indep,
      ← (matroidTransfer (matroidContract M.dual (Finset.univ \ F)) e).rank_eq_card_iff_indep,
      (matroidRestrict M F).dual_rank, matroidTransfer_rank, matroidContract_rank,
      matroidRestrict_rank, matroidRestrict_rank, M.dual_rank, M.dual_rank]
  have h1 : (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F := by ext x; simp
  have h2 : (Finset.univ \ I).image Subtype.val = F \ I.image Subtype.val := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, haI, rfl⟩
      exact ⟨a.2, fun ⟨b, hbI, hb⟩ => haI (Subtype.ext hb ▸ hbI)⟩
    · rintro ⟨hxF, hxI⟩
      exact ⟨⟨x, hxF⟩, fun h => hxI ⟨⟨x, hxF⟩, h, rfl⟩, rfl⟩
  have h3 : (I.image e.symm).image Subtype.val = I.image Subtype.val := by
    ext x; simp [e]
  have h4 : Finset.univ \ (I.image Subtype.val ∪ (Finset.univ \ F)) = F \ I.image Subtype.val := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or, not_not]
    tauto
  have h5 : Finset.univ \ (Finset.univ \ F) = F := by ext x; simp
  have hd : Disjoint (I.image Subtype.val) (Finset.univ \ F) :=
    Finset.disjoint_left.mpr fun x h1' h2' => by
      rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩
      exact (Finset.mem_sdiff.mp h2').2 a.2
  have hc_u : (I.image Subtype.val ∪ (Finset.univ \ F)).card = I.card + (Finset.univ \ F).card := by
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub1 : M.rank Finset.univ ≤ M.rank F + (Finset.univ \ F).card := by
    have hs := M.rank_submodular F (Finset.univ \ F)
    have hu : F ∪ (Finset.univ \ F) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ F)
    have hr := M.rank_le_card (Finset.univ \ F)
    rw [hu] at hs; omega
  have hsub2 : M.rank Finset.univ ≤ M.rank (F \ I.image Subtype.val) + (I.image Subtype.val ∪ (Finset.univ \ F)).card := by
    have hs := M.rank_submodular (F \ I.image Subtype.val) (I.image Subtype.val ∪ (Finset.univ \ F))
    have hu : (F \ I.image Subtype.val) ∪ (I.image Subtype.val ∪ (Finset.univ \ F)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hxF : x ∈ F
      · by_cases hxI : x ∈ I.image Subtype.val
        · exact Or.inr (Or.inl hxI)
        · exact Or.inl ⟨hxF, hxI⟩
      · exact Or.inr (Or.inr hxF)
    have hr := M.rank_le_card (I.image Subtype.val ∪ (Finset.univ \ F))
    rw [hu] at hs; omega
  have hsub3 : M.rank F ≤ I.card + M.rank (F \ I.image Subtype.val) := by
    have hs := M.rank_submodular (I.image Subtype.val) (F \ I.image Subtype.val)
    have hu : I.image Subtype.val ∪ (F \ I.image Subtype.val) = F := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩; exact a.2
        · exact h.1
      · intro hxF; by_cases hxI : x ∈ I.image Subtype.val; exact Or.inl hxI; exact Or.inr ⟨hxF, hxI⟩
    have hr : M.rank (I.image Subtype.val) ≤ I.card := by
      simpa [Finset.card_image_of_injective _ Subtype.val_injective] using M.rank_le_card (I.image Subtype.val)
    rw [hu] at hs; omega
  rw [hc_u] at hsub2
  rw [h1, h2, h3, h4, h5, hc_u]
  omega

/-- Contraction–restriction duality: `(M / F)*` equals `M* | (E \ F)` up to canonical equiv. -/
lemma matroidContract_dual_eq_transfer_restrict (M : FinMatroid α) (F : Finset α) :
    (matroidContract M F).dual =
      matroidTransfer (matroidRestrict M.dual (Finset.univ \ F))
        { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
          invFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl } := by
  have h := matroidRestrict_dual_eq_transfer_contract M.dual (Finset.univ \ F)
  have hdd : M.dual.dual = M := M.dual_dual
  have hss : Finset.univ \ (Finset.univ \ F) = F := by ext x; simp
  let e : {x : α // x ∈ Finset.univ \ F} ≃ {x : α // x ∉ F} :=
    { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      invFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ext I
  have hI := congrArg (fun N => N.dual.Indep (I.image e.symm)) h
  rw [FinMatroid.dual_dual] at hI
  -- Direct rank comparison (5 lines) avoids dependent casts on `Finset.univ \ (Finset.univ \ F)`.
  rw [← (matroidContract M F).dual.rank_eq_card_iff_indep,
      ← (matroidTransfer (matroidRestrict M.dual (Finset.univ \ F)) e).rank_eq_card_iff_indep,
      (matroidContract M F).dual_rank, matroidTransfer_rank, matroidRestrict_rank,
      matroidContract_rank, matroidContract_rank, M.dual_rank]
  have h1 : (Finset.univ : Finset {x : α // x ∉ F}).image Subtype.val ∪ F = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases hx : x ∈ F; exact Or.inr hx; exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  have h2 : (Finset.univ \ I).image Subtype.val ∪ F = Finset.univ \ I.image Subtype.val := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, haI, rfl⟩ | hxF)
      · rintro ⟨b, hbI, hb⟩; exact haI (Subtype.ext hb ▸ hbI)
      · rintro ⟨b, _, hb⟩; exact b.2 (hb ▸ hxF)
    · intro hxI; by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · exact Or.inl ⟨⟨x, hxF⟩, fun h => hxI ⟨⟨x, hxF⟩, h, rfl⟩, rfl⟩
  have h3 : (I.image e.symm).image Subtype.val = I.image Subtype.val := by ext x; simp [e]
  have h4 : (I.image Subtype.val).card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hle1 : M.rank F ≤ M.rank Finset.univ := M.rank_mono (Finset.subset_univ F)
  have hle2 : M.rank F ≤ M.rank (Finset.univ \ I.image Subtype.val) := M.rank_mono (fun x hxF =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => by rcases Finset.mem_image.mp h with ⟨a, _, ha⟩; exact a.2 (ha ▸ hxF)⟩)
  have hsub : M.rank Finset.univ ≤ M.rank (Finset.univ \ I.image Subtype.val) + I.card := by
    have hs := M.rank_submodular (Finset.univ \ I.image Subtype.val) (I.image Subtype.val)
    have hu : (Finset.univ \ I.image Subtype.val) ∪ I.image Subtype.val = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hr := M.rank_le_card (I.image Subtype.val)
    rw [hu] at hs; rw [h4] at hr; omega
  rw [h1, h2, h3, h4]; omega

/-- Rank-0 matroid on 0 elements is vacuously good. -/
lemma isGoodMatroid_of_rank_zero (M : FinMatroid α) (hcard : Fintype.card α = 0) :
    IsGoodMatroid M := by
  have hr0 : M.rank Finset.univ = 0 := by
    have := M.rank_le_card Finset.univ; rw [Finset.card_univ, hcard] at this; omega
  have hemp : (Finset.univ : Finset α) = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_univ, hcard])
  refine ⟨by omega, fun _ => ⟨∅, ∅, ?_, ?_, Finset.disjoint_empty_left _, ?_, fun x =>
    (Finset.notMem_empty x (hemp ▸ Finset.mem_univ x)).elim⟩⟩
  · exact (M.isBasis_iff_card_eq_rank (Finset.empty_subset _) M.indep_empty).mpr (by simp [hr0])
  · exact (M.isBasis_iff_card_eq_rank (Finset.empty_subset _) M.indep_empty).mpr (by simp [hr0])
  · simpa using hemp.symm

/-- Rank-1 matroid on 2 elements splitting into 2 bases is good. -/
lemma isGoodMatroid_of_rank_one (M : FinMatroid α)
    (hcard : Fintype.card α = 2) (hrank : M.rank Finset.univ = 1)
    (hsplit : HasTwoBasePartition M) :
    IsGoodMatroid M := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu⟩ := hsplit
  have hc0 : B₀.card = 1 := ((M.isBasis_iff_card_eq_rank hB₀.1 hB₀.2.1).mp hB₀).trans hrank
  have hc1 : B₁.card = 1 := ((M.isBasis_iff_card_eq_rank hB₁.1 hB₁.2.1).mp hB₁).trans hrank
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc0
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hc1
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hd (Finset.mem_singleton_self a) (h ▸ Finset.mem_singleton_self b)
  refine ⟨by omega, fun P => ?_⟩
  have hcov : ∀ x : α, x = a ∨ x = b := fun x => by
    have := Finset.mem_union.mp (hu ▸ Finset.mem_univ x); simpa using this
  have hma : P.mate a = b := (hcov (P.mate a)).resolve_left (P.ne_self a)
  have hmb : P.mate b = a := by rw [← hma, P.invol]
  refine ⟨{a}, {b}, hB₀, hB₁, hd, hu, fun x => ?_⟩
  rcases hcov x with rfl | rfl <;> simp [hma, hmb, hab, hab.symm]

/-- Rank-2 matroid on 4 elements splitting into 2 bases is good (immediate via `rank2_universal_gluing`). -/
lemma isGoodMatroid_of_rank_two (M : FinMatroid α)
    (hcard : Fintype.card α = 4) (hrank : M.rank Finset.univ = 2)
    (hsplit : HasTwoBasePartition M) :
    IsGoodMatroid M := by
  refine rank2_universal_gluing M Finset.univ (by omega) hsplit (by rw [Finset.card_univ, hcard]) hrank ?_
  exact isGoodMatroid_of_rank_zero (matroidContract M Finset.univ) (by
    rw [Fintype.card_eq_zero_iff]; exact ⟨fun x => x.2 (Finset.mem_univ x.1)⟩)

/-- **Astra #117 Universal Rank-1 Gluing:**
If `F` is a tight rank-1 pair (`|F| = 2`, `r(F) = 1`) in a 2-base matroid `M` and `M / F` is good,
then `M` is good. -/
theorem rank1_universal_gluing (M : FinMatroid α) (F : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hsplit : HasTwoBasePartition M)
    (hF_card : F.card = 2) (hF_rank : M.rank F = 1)
    (hcontract_good : IsGoodMatroid (matroidContract M F)) :
    IsGoodMatroid M := by
  let M₁ := matroidRestrict M F
  let M₂ := matroidContract M F
  obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := exists_two_bases_of_tight M F hsplit (by omega)
  have hM₁_rank : M₁.rank Finset.univ = 1 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F by ext x; simp, hF_rank]
  have hc0 : A₀.card = 1 := ((M₁.isBasis_iff_card_eq_rank hA₀.1 hA₀.2.1).mp hA₀).trans hM₁_rank
  have hc1 : A₁.card = 1 := ((M₁.isBasis_iff_card_eq_rank hA₁.1 hA₁.2.1).mp hA₁).trans hM₁_rank
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc0
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp hc1
  have hef : e ≠ f := fun h => Finset.disjoint_left.mp hAd (Finset.mem_singleton_self e) (h ▸ Finset.mem_singleton_self f)
  have hcovF : ∀ y : {x : α // x ∈ F}, y = e ∨ y = f := fun y => by
    have := Finset.mem_union.mp (hAu ▸ Finset.mem_univ y); simpa using this
  have hglue : ∀ (P : PerfectPairing α) (F₀ F₁ : Finset {x : α // x ∈ F})
      (C₀ C₁ : Finset {x : α // x ∉ F}),
      M₁.IsBasis F₀ Finset.univ → M₁.IsBasis F₁ Finset.univ →
      Disjoint F₀ F₁ → F₀ ∪ F₁ = Finset.univ →
      M₂.IsBasis C₀ Finset.univ → M₂.IsBasis C₁ Finset.univ →
      Disjoint C₀ C₁ → C₀ ∪ C₁ = Finset.univ →
      (∀ x : α, x ∈ (F₀.image Subtype.val ∪ C₀.image Subtype.val) ↔
        P.mate x ∈ (F₁.image Subtype.val ∪ C₁.image Subtype.val)) →
      ∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
        Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧ ∀ x, x ∈ B₀ ↔ P.mate x ∈ B₁ := by
    intro P F₀ F₁ C₀ C₁ hF₀ hF₁ hFd hFu hC₀ hC₁ hCd hCu hsep
    refine ⟨F₀.image Subtype.val ∪ C₀.image Subtype.val,
            F₁.image Subtype.val ∪ C₁.image Subtype.val,
            matroid_combine_bases M F hF₀ hC₀, matroid_combine_bases M F hF₁ hC₁, ?_, ?_, hsep⟩
    · rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp hFd ha (Subtype.ext hab ▸ hb)
      · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, _, hab⟩
        exact b.2 (hab ▸ a.2)
      · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, _, hab⟩
        exact a.2 (hab.symm ▸ b.2)
      · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
        exact Finset.disjoint_left.mp hCd ha (Subtype.ext hab ▸ hb)
    · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ F
      · rcases Finset.mem_union.mp (hFu ▸ Finset.mem_univ (⟨x, hx⟩ : {y : α // y ∈ F})) with h | h
        · exact Or.inl (Or.inl ⟨⟨x, hx⟩, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨x, hx⟩, h, rfl⟩)
      · rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨x, hx⟩ : {y : α // y ∉ F})) with h | h
        · exact Or.inl (Or.inr ⟨⟨x, hx⟩, h, rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨x, hx⟩, h, rfl⟩)
  refine ⟨hcard_tot, fun P => ?_⟩
  by_cases hpair : P.mate e.1 = f.1
  · -- `e` and `f` are paired together!
    have hmf : P.mate f.1 = e.1 := by rw [← hpair, P.invol]
    have hout : ∀ z : {x : α // x ∉ F}, P.mate z.1 ∉ F := fun z hm => by
      rcases hcovF ⟨P.mate z.1, hm⟩ with h | h
      · have h1 := congrArg (fun u : {x : α // x ∈ F} => P.mate u.1) h
        dsimp only at h1; rw [P.invol, hpair] at h1; exact z.2 (h1 ▸ f.2)
      · have h1 := congrArg (fun u : {x : α // x ∈ F} => P.mate u.1) h
        dsimp only at h1; rw [P.invol, hmf] at h1; exact z.2 (h1 ▸ e.2)
    let PR : PerfectPairing {x : α // x ∉ F} :=
      { mate := fun z => ⟨P.mate z.1, hout z⟩
        invol := fun z => Subtype.ext (P.invol z.1)
        ne_self := fun z h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep⟩ := hcontract_good.2 PR
    refine hglue P {e} {f} C₀ C₁ hA₀ hA₁ hAd hAu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ F
    · rcases hcovF ⟨x, hx⟩ with h | h
      · have hx' : x = e.1 := congrArg Subtype.val h; subst hx'
        exact iff_of_true (Finset.mem_union_left _ (by simp))
          (by rw [hpair]; exact Finset.mem_union_left _ (by simp))
      · have hx' : x = f.1 := congrArg Subtype.val h; subst hx'
        have hn0 : f.1 ∉ ({e} : Finset _).image Subtype.val ∪ C₀.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or]
          exact ⟨fun ⟨a, ha, heq⟩ => hef (Subtype.ext (by rw [← ha, heq])), fun ⟨b, _, heq⟩ => b.2 (heq ▸ f.2)⟩
        have hn1 : P.mate f.1 ∉ ({f} : Finset _).image Subtype.val ∪ C₁.image Subtype.val := by
          rw [hmf]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or]
          exact ⟨fun ⟨a, ha, heq⟩ => hef (by rw [← ha]; exact Subtype.ext heq.symm), fun ⟨b, _, heq⟩ => b.2 (heq ▸ e.2)⟩
        exact iff_of_false hn0 hn1
    · have h1 : x ∈ ({e} : Finset _).image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) hx) (fun ⟨b, hb, he⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
               fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
      have h2 : P.mate x ∈ ({f} : Finset _).image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) (hout ⟨x, hx⟩))
                (fun ⟨b, hb, he⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
               fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, rfl⟩⟩
      rw [h1, h2]; exact hCsep ⟨x, hx⟩
  · -- `e` and `f` both have mates outside `F`; pair those two mates in `Fᶜ`!
    have he_out : P.mate e.1 ∉ F := fun hm => by
      rcases hcovF ⟨P.mate e.1, hm⟩ with h | h
      · exact P.ne_self e.1 (congrArg Subtype.val h)
      · exact hpair (congrArg Subtype.val h)
    have hf_out : P.mate f.1 ∉ F := fun hm => by
      rcases hcovF ⟨P.mate f.1, hm⟩ with h | h
      · exact hpair (by have := congrArg (fun u : {x : α // x ∈ F} => P.mate u.1) h; dsimp only at this; rw [P.invol] at this; exact this.symm)
      · exact P.ne_self f.1 (congrArg Subtype.val h)
    let x₁ : {x : α // x ∉ F} := ⟨P.mate e.1, he_out⟩
    let x₂ : {x : α // x ∉ F} := ⟨P.mate f.1, hf_out⟩
    have hx12 : x₁ ≠ x₂ := fun h => hef (Subtype.ext (by
      have hm := congrArg (fun z : {x : α // x ∉ F} => P.mate z.1) h
      dsimp only [x₁, x₂] at hm; rwa [P.invol, P.invol] at hm))
    let PR : PerfectPairing {x : α // x ∉ F} :=
      { mate := fun z =>
          if h1 : z = x₁ then x₂ else if h2 : z = x₂ then x₁
          else ⟨P.mate z.1, fun hm => by
            rcases hcovF ⟨P.mate z.1, hm⟩ with h | h
            · exact h1 (Subtype.ext (by simpa [x₁, P.invol] using congrArg (fun u : {x : α // x ∈ F} => P.mate u.1) h))
            · exact h2 (Subtype.ext (by simpa [x₂, P.invol] using congrArg (fun u : {x : α // x ∈ F} => P.mate u.1) h))⟩
        invol := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; simp [hx12.symm]
            · rw [dite_eq_right h1, dite_eq_right h2]
              have hn1 : P.mate z.1 ≠ x₁.1 := fun h => z.2 (by
                have hm := congrArg P.mate h; dsimp only [x₁] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ e.2)
              have hn2 : P.mate z.1 ≠ x₂.1 := fun h => z.2 (by
                have hm := congrArg P.mate h; dsimp only [x₂] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ f.2)
              rw [dite_eq_right (fun h => hn1 (congrArg Subtype.val h)),
                  dite_eq_right (fun h => hn2 (congrArg Subtype.val h))]
              exact Subtype.ext (P.invol z.1)
        ne_self := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; rw [dite_eq_right hx12.symm, dite_eq_left rfl]; exact hx12
            · rw [dite_eq_right h1, dite_eq_right h2]; exact fun h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀', C₁', hC₀', hC₁', hCd', hCu', hCsep'⟩ := hcontract_good.2 PR
    -- WLOG `x₁ ∈ C₀` and `x₂ ∈ C₁` (then put `f ∈ F₀`, `e ∈ F₁`).
    have hC_ex : ∃ C₀ C₁ : Finset {x : α // x ∉ F},
        M₂.IsBasis C₀ Finset.univ ∧ M₂.IsBasis C₁ Finset.univ ∧
        Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = Finset.univ ∧
        (∀ z, z ∈ C₀ ↔ PR.mate z ∈ C₁) ∧ x₁ ∈ C₀ ∧ x₂ ∈ C₁ := by
      have hPR12 : PR.mate x₁ = x₂ := by simp [PR]
      rcases Finset.mem_union.mp (hCu' ▸ Finset.mem_univ x₁) with h | h
      · exact ⟨C₀', C₁', hC₀', hC₁', hCd', hCu', hCsep', h, hPR12 ▸ (hCsep' x₁).mp h⟩
      · have hx20 : x₂ ∈ C₀' := by
          by_contra hn
          rcases Finset.mem_union.mp (hCu' ▸ Finset.mem_univ x₂) with h2 | h2
          · exact hn h2
          · exact Finset.disjoint_left.mp hCd' ((hCsep' x₁).mpr (hPR12.symm ▸ h2)) h
        exact ⟨C₁', C₀', hC₁', hC₀', hCd'.symm, (Finset.union_comm C₁' C₀').trans hCu',
          fun z => by have := hCsep' (PR.mate z); rw [PR.invol] at this; exact this.symm, h, hx20⟩
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep, hx1_C0, hx2_C1⟩ := hC_ex
    refine hglue P {f} {e} C₀ C₁ hA₁ hA₀ hAd.symm ((Finset.union_comm _ _).trans hAu) hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ F
    · rcases hcovF ⟨x, hx⟩ with h | h
      · have hx' : x = e.1 := congrArg Subtype.val h; subst hx'
        have hn0 : e.1 ∉ ({f} : Finset _).image Subtype.val ∪ C₀.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or]
          exact ⟨fun ⟨a, ha, heq⟩ => hef (by rw [← ha]; exact Subtype.ext heq.symm), fun ⟨b, _, heq⟩ => b.2 (heq ▸ e.2)⟩
        have hn1 : P.mate e.1 ∉ ({e} : Finset _).image Subtype.val ∪ C₁.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, not_or]
          exact ⟨fun ⟨a, _, heq⟩ => he_out (heq ▸ a.2),
                 fun ⟨b, hb, heq⟩ => Finset.disjoint_left.mp hCd hx1_C0 (by have : b = x₁ := Subtype.ext heq; rwa [← this])⟩
        exact iff_of_false hn0 hn1
      · have hx' : x = f.1 := congrArg Subtype.val h; subst hx'
        exact iff_of_true (Finset.mem_union_left _ (by simp))
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₂, hx2_C1, rfl⟩))
    · by_cases hx1 : (⟨x, hx⟩ : {y : α // y ∉ F}) = x₁
      · have hx' : x = P.mate e.1 := congrArg Subtype.val hx1; subst hx'
        exact iff_of_true (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₁, hx1_C0, rfl⟩))
          (by rw [P.invol]; exact Finset.mem_union_left _ (by simp))
      · by_cases hx2 : (⟨x, hx⟩ : {y : α // y ∉ F}) = x₂
        · have hx' : x = P.mate f.1 := congrArg Subtype.val hx2; subst hx'
          have hn0 : x₂.1 ∉ ({f} : Finset _).image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]
            exact ⟨fun ⟨a, _, heq⟩ => x₂.2 (heq ▸ a.2),
                   fun ⟨b, hb, heq⟩ => Finset.disjoint_left.mp hCd hb (by have : b = x₂ := Subtype.ext heq; rwa [this])⟩
          have hn1 : f.1 ∉ ({e} : Finset _).image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or]
            exact ⟨fun ⟨a, ha, heq⟩ => hef (Subtype.ext (by rw [← ha, heq])), fun ⟨b, _, heq⟩ => b.2 (heq ▸ f.2)⟩
          exact iff_of_false hn0 (by rw [P.invol]; exact hn1)
        · have hPR_eq : (PR.mate ⟨x, hx⟩).1 = P.mate x := by simp [PR, hx1, hx2]
          have h1 : x ∈ ({f} : Finset _).image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
            simp only [Finset.mem_union, Finset.mem_image]
            exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) hx) (fun ⟨b, hb, he⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
                   fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
          have h2 : P.mate x ∈ ({e} : Finset _).image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
            simp only [Finset.mem_union, Finset.mem_image]
            exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) (hPR_eq ▸ (PR.mate ⟨x, hx⟩).2))
                    (fun ⟨b, hb, he⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext (he.trans hPR_eq.symm); rwa [← this]),
                   fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, hPR_eq⟩⟩
          rw [h1, h2]; exact hCsep ⟨x, hx⟩

/-- Symmetric Universal Rank-1 Gluing (by matroid duality from `rank1_universal_gluing`). -/
theorem rank1_universal_gluing_symm (M : FinMatroid α) (F : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hsplit : HasTwoBasePartition M)
    (hF_card : (Finset.univ \ F).card = 2)
    (hF_rank : M.rank Finset.univ - M.rank F = 1)
    (hrestrict_good : IsGoodMatroid (matroidRestrict M F)) :
    IsGoodMatroid M := by
  rw [← isGoodMatroid_dual_iff]
  have hdr : M.dual.rank Finset.univ = M.rank Finset.univ := by
    rw [M.dual_rank, Finset.sdiff_self, M.rank_empty, Finset.card_univ]; omega
  have hsplit_dual : HasTwoBasePartition M.dual := by
    obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu⟩ := hsplit
    have h1 : Finset.univ \ B₀ = B₁ := by ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact ⟨fun h => (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).resolve_left h, fun h h0 => Finset.disjoint_left.mp hd h0 h⟩
    have h2 : Finset.univ \ B₁ = B₀ := by ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact ⟨fun h => (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).resolve_right h, fun h h1 => Finset.disjoint_left.mp hd h h1⟩
    exact ⟨B₁, B₀, (dual_isBasis_univ_iff M B₁).mpr (h2 ▸ hB₀), (dual_isBasis_univ_iff M B₀).mpr (h1 ▸ hB₁), hd.symm, (Finset.union_comm _ _).trans hu⟩
  have hFc_rank : M.dual.rank (Finset.univ \ F) = 1 := by
    rw [M.dual_rank, show Finset.univ \ (Finset.univ \ F) = F by ext x; simp, hF_card]
    have := M.rank_mono (Finset.subset_univ F); omega
  have hcg : IsGoodMatroid (matroidContract M.dual (Finset.univ \ F)) := by
    have htr := matroidRestrict_dual_eq_transfer_contract M F
    have hgd : IsGoodMatroid (matroidRestrict M F).dual := (isGoodMatroid_dual_iff _).mpr hrestrict_good
    rw [htr] at hgd
    exact (isGoodMatroid_transfer _ _).mp hgd
  exact rank1_universal_gluing M.dual (Finset.univ \ F) (by omega) hsplit_dual hF_card hFc_rank hcg

/-- **Helium B3 Theorem 1 (Symmetric Clause — Paper 5 Theorem 5.4):**
If `M` on `2r` elements partitions into two bases, `F` is a tight flat with `|E \ F| = 4`,
`r(M) - r(F) = 2`, and `M | F` is good, then `M` is good. -/
theorem rank2_universal_gluing_symm (M : FinMatroid α) (F : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hsplit : HasTwoBasePartition M)
    (hF_card : (Finset.univ \ F).card = 4)
    (hF_rank : M.rank Finset.univ - M.rank F = 2)
    (hrestrict_good : IsGoodMatroid (matroidRestrict M F)) :
    IsGoodMatroid M := by
  rw [← isGoodMatroid_dual_iff]
  have hdr : M.dual.rank Finset.univ = M.rank Finset.univ := by
    rw [M.dual_rank, Finset.sdiff_self, M.rank_empty, Finset.card_univ]; omega
  have hsplit_dual : HasTwoBasePartition M.dual := by
    obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu⟩ := hsplit
    have h1 : Finset.univ \ B₀ = B₁ := by ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact ⟨fun h => (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).resolve_left h, fun h h0 => Finset.disjoint_left.mp hd h0 h⟩
    have h2 : Finset.univ \ B₁ = B₀ := by ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]; exact ⟨fun h => (Finset.mem_union.mp (hu ▸ Finset.mem_univ x)).resolve_right h, fun h h1 => Finset.disjoint_left.mp hd h h1⟩
    exact ⟨B₁, B₀, (dual_isBasis_univ_iff M B₁).mpr (h2 ▸ hB₀), (dual_isBasis_univ_iff M B₀).mpr (h1 ▸ hB₁), hd.symm, (Finset.union_comm _ _).trans hu⟩
  have hFc_rank : M.dual.rank (Finset.univ \ F) = 2 := by
    rw [M.dual_rank, show Finset.univ \ (Finset.univ \ F) = F by ext x; simp, hF_card]
    have := M.rank_mono (Finset.subset_univ F); omega
  have hcg : IsGoodMatroid (matroidContract M.dual (Finset.univ \ F)) := by
    have htr := matroidRestrict_dual_eq_transfer_contract M F
    have hgd : IsGoodMatroid (matroidRestrict M F).dual := (isGoodMatroid_dual_iff _).mpr hrestrict_good
    rw [htr] at hgd
    exact (isGoodMatroid_transfer _ _).mp hgd
  exact rank2_universal_gluing M.dual (Finset.univ \ F) (by omega) hsplit_dual hF_card hFc_rank hcg

/-- Converse to `matroidContract_indep_of_isBasis`: if `I ∪ BF` is independent in `M` for some
basis `BF` of `F`, then `I` is independent in `matroidContract M F`. -/
lemma matroidContract_indep_iff_of_isBasis (M : FinMatroid α) (F : Finset α)
    {BF : Finset α} (hBF : M.IsBasis BF F) (I : Finset {x : α // x ∉ F}) :
    (matroidContract M F).Indep I ↔ M.Indep (I.image Subtype.val ∪ BF) := by
  constructor
  · exact matroidContract_indep_of_isBasis M F hBF
  · intro hI
    let BF₀ := (M.exists_basis F).choose
    have hBF₀ : M.IsBasis BF₀ F := (M.exists_basis F).choose_spec
    have hBFc : BF.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF.1 hBF.2.1).mp hBF
    have hBF₀c : BF₀.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF₀.1 hBF₀.2.1).mp hBF₀
    have hcl : M.closure BF = M.closure BF₀ :=
      (M.closure_eq_of_indep_subset_closure hBF.2.1 (hBF.1.trans (M.subset_closure F)) hBFc).trans
      (M.closure_eq_of_indep_subset_closure hBF₀.2.1 (hBF₀.1.trans (M.subset_closure F)) hBF₀c).symm
    have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
    have hd0 : Disjoint (I.image Subtype.val) BF₀ := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF₀.1 h2)
    have hcl_u : M.rank (I.image Subtype.val ∪ BF₀) = M.rank (I.image Subtype.val ∪ BF) := by
      have hsub1 : I.image Subtype.val ∪ BF₀ ⊆ M.closure (I.image Subtype.val ∪ BF) := fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact M.subset_closure _ (Finset.mem_union_left _ h)
        · exact M.closure_mono Finset.subset_union_right (hcl.symm ▸ M.subset_closure BF₀ h)
      have hsub2 : I.image Subtype.val ∪ BF ⊆ M.closure (I.image Subtype.val ∪ BF₀) := fun x hx => by
        rcases Finset.mem_union.mp hx with h | h
        · exact M.subset_closure _ (Finset.mem_union_left _ h)
        · exact M.closure_mono Finset.subset_union_right (hcl ▸ M.subset_closure BF h)
      exact le_antisymm ((M.rank_mono hsub1).trans (by rw [M.rank_closure]))
                        ((M.rank_mono hsub2).trans (by rw [M.rank_closure]))
    change M.Indep (I.image Subtype.val ∪ BF₀)
    rw [← M.rank_eq_card_iff_indep, hcl_u, M.rank_eq_card_iff_indep.mpr hI,
        Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hd0, hBFc, hBF₀c]

/-- Any tight 3-base subset `F` (`|F| = 3 * r(F)`) splits a 3-base partition into 3-base
partitions of both `M | F` and `M / F`. -/
lemma exists_three_bases_of_tight (M : FinMatroid α) (F : Finset α)
    (hsplit : HasThreeBasePartition M) (htight : F.card = 3 * M.rank F) :
    HasThreeBasePartition (matroidRestrict M F) ∧ HasThreeBasePartition (matroidContract M F) := by
  obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩ := hsplit
  let R₀ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₀
  let R₁ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₁
  let R₂ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₂
  have hle : ∀ (B : Finset α), M.IsBasis B Finset.univ →
      (Finset.univ.filter fun e : {x : α // x ∈ F} => e.1 ∈ B).card ≤ M.rank F := fun B hB => by
    let S := Finset.univ.filter fun e : {x : α // x ∈ F} => e.1 ∈ B
    have hi : M.Indep (S.image Subtype.val) := M.indep_subset (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB.2.1
    calc S.card = (S.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank F := M.card_le_rank (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) hi
  have hle0 : R₀.card ≤ M.rank F := hle B₀ hB₀
  have hle1 : R₁.card ≤ M.rank F := hle B₁ hB₁
  have hle2 : R₂.card ≤ M.rank F := hle B₂ hB₂
  have hRd01 : Disjoint R₀ R₁ := Finset.disjoint_filter.mpr fun e _ h0 h1 => Finset.disjoint_left.mp hd01 h0 h1
  have hRd02 : Disjoint R₀ R₂ := Finset.disjoint_filter.mpr fun e _ h0 h2 => Finset.disjoint_left.mp hd02 h0 h2
  have hRd12 : Disjoint R₁ R₂ := Finset.disjoint_filter.mpr fun e _ h1 h2 => Finset.disjoint_left.mp hd12 h1 h2
  have hRu : R₀ ∪ R₁ ∪ R₂ = Finset.univ := by
    ext e; simp only [Finset.mem_union, R₀, R₁, R₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp (hu ▸ Finset.mem_univ e.1) |> fun h => h.elim (fun h' => (Finset.mem_union.mp h').elim (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr)) Or.inr
  have hRsum : R₀.card + R₁.card + R₂.card = F.card := by
    rw [← Finset.card_union_of_disjoint hRd01, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hRd02, hRd12⟩),
        hRu, Finset.card_univ, Fintype.card_coe]
  have hRc0 : R₀.card = M.rank F := by omega
  have hRc1 : R₁.card = M.rank F := by omega
  have hRc2 : R₂.card = M.rank F := by omega
  have hRrank : (matroidRestrict M F).rank Finset.univ = M.rank F := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F by ext x; simp]
  have hRbas : ∀ (B : Finset α), M.IsBasis B Finset.univ →
      (Finset.univ.filter fun e : {x : α // x ∈ F} => e.1 ∈ B).card = M.rank F →
      (matroidRestrict M F).IsBasis (Finset.univ.filter fun e : {x : α // x ∈ F} => e.1 ∈ B) Finset.univ :=
    fun B hB hc => ((matroidRestrict M F).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (M.indep_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB.2.1)).mpr
      (hc.trans hRrank.symm)
  -- Contraction bases `Cᵢ = Bᵢ \ F`!
  let C₀ : Finset {x : α // x ∉ F} := Finset.univ.filter fun e => e.1 ∈ B₀
  let C₁ : Finset {x : α // x ∉ F} := Finset.univ.filter fun e => e.1 ∈ B₁
  let C₂ : Finset {x : α // x ∉ F} := Finset.univ.filter fun e => e.1 ∈ B₂
  have hCrank : (matroidContract M F).rank Finset.univ = M.rank Finset.univ - M.rank F := by
    rw [matroidContract_rank, show (Finset.univ : Finset {x : α // x ∉ F}).image Subtype.val ∪ F = Finset.univ by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases h : x ∈ F; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩]
  have hCbas : ∀ (B : Finset α), M.IsBasis B Finset.univ →
      (Finset.univ.filter fun e : {x : α // x ∈ F} => e.1 ∈ B).card = M.rank F →
      (matroidContract M F).IsBasis (Finset.univ.filter fun e : {x : α // x ∉ F} => e.1 ∈ B) Finset.univ := by
    intro B hB hRc
    let Rf := Finset.univ.filter fun e : {x : α // x ∈ F} => e.1 ∈ B
    let Cf := Finset.univ.filter fun e : {x : α // x ∉ F} => e.1 ∈ B
    have hRf_bas : M.IsBasis (Rf.image Subtype.val) F :=
      (M.isBasis_iff_card_eq_rank (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2)
        (M.indep_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB.2.1)).mpr
        ((Finset.card_image_of_injective _ Subtype.val_injective).trans hRc)
    have hBsplit : Cf.image Subtype.val ∪ Rf.image Subtype.val = B := by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Rf, Cf, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> exact he
      · intro hxB; by_cases hxF : x ∈ F; exact Or.inr ⟨⟨x, hxF⟩, hxB, rfl⟩; exact Or.inl ⟨⟨x, hxF⟩, hxB, rfl⟩
    have hdisj_cr : Disjoint (Cf.image Subtype.val) (Rf.image Subtype.val) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
        exact a.2 (hab ▸ b.2)
    have hCf_ind : (matroidContract M F).Indep Cf :=
      (matroidContract_indep_iff_of_isBasis M F hRf_bas Cf).mpr (hBsplit ▸ hB.2.1)
    have hBc : B.card = M.rank Finset.univ := (M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB
    have hCf_card : Cf.card = M.rank Finset.univ - M.rank F := by
      have htot := congrArg Finset.card hBsplit
      rw [Finset.card_union_of_disjoint hdisj_cr, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective, hRc, hBc] at htot
      omega
    exact ((matroidContract M F).isBasis_iff_card_eq_rank (Finset.subset_univ _) hCf_ind).mpr
      (hCf_card.trans hCrank.symm)
  refine ⟨⟨R₀, R₁, R₂, hRbas B₀ hB₀ hRc0, hRbas B₁ hB₁ hRc1, hRbas B₂ hB₂ hRc2, hRd01, hRd02, hRd12, hRu⟩,
    ⟨C₀, C₁, C₂, hCbas B₀ hB₀ hRc0, hCbas B₁ hB₁ hRc1, hCbas B₂ hB₂ hRc2,
      Finset.disjoint_filter.mpr fun e _ h0 h1 => Finset.disjoint_left.mp hd01 h0 h1,
      Finset.disjoint_filter.mpr fun e _ h0 h2 => Finset.disjoint_left.mp hd02 h0 h2,
      Finset.disjoint_filter.mpr fun e _ h1 h2 => Finset.disjoint_left.mp hd12 h1 h2, ?_⟩⟩
  ext e; simp only [Finset.mem_union, C₀, C₁, C₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Finset.mem_union.mp (hu ▸ Finset.mem_univ e.1) |> fun h => h.elim (fun h' => (Finset.mem_union.mp h').elim (Or.inl ∘ Or.inl) (Or.inl ∘ Or.inr)) Or.inr

/-- **Unified Tight 3-Base Split Gluing:**
If `F` is a tight 3-base flat (`|F| = 3 * r(F)`), `B₁` is a basis of `M | F` with 2-base-split
complement `R₁`, `B₂` is a basis of `M / F` with 2-base-split complement `R₂`, then `B := B₁ ∪ B₂`
is a basis of `M` whose residual `N := M | (E \ B)` splits into two bases with tight subset `R₁'`
satisfying `N | R₁' ≃ (M | F) | R₁` and `N / R₁' ≃ (M / F) | R₂`. -/
lemma tight_three_base_combine_residual (M : FinMatroid α) (F : Finset α)
    (hcard_tot : Fintype.card α = 3 * M.rank Finset.univ)
    (htight : F.card = 3 * M.rank F)
    {B₁ : Finset {x : α // x ∈ F}} (hB₁ : (matroidRestrict M F).IsBasis B₁ Finset.univ)
    (hR₁_split : HasTwoBasePartition (matroidRestrict (matroidRestrict M F) (Finset.univ \ B₁)))
    {B₂ : Finset {x : α // x ∉ F}} (hB₂ : (matroidContract M F).IsBasis B₂ Finset.univ)
    (hR₂_split : HasTwoBasePartition (matroidRestrict (matroidContract M F) (Finset.univ \ B₂))) :
    let B := B₁.image Subtype.val ∪ B₂.image Subtype.val
    let N := matroidRestrict M (Finset.univ \ B)
    let R₁' : Finset {x : α // x ∈ Finset.univ \ B} := Finset.univ.filter fun x => x.1 ∈ F
    M.IsBasis B Finset.univ ∧
    Fintype.card {x : α // x ∈ Finset.univ \ B} = 2 * N.rank Finset.univ ∧
    HasTwoBasePartition N ∧
    R₁'.card = 2 * M.rank F ∧ N.rank R₁' = M.rank F ∧
    (Finset.univ \ R₁').card = 2 * (M.rank Finset.univ - M.rank F) ∧
    N.rank Finset.univ - N.rank R₁' = M.rank Finset.univ - M.rank F ∧
    (IsGoodMatroid (matroidRestrict N R₁') ↔
      IsGoodMatroid (matroidRestrict (matroidRestrict M F) (Finset.univ \ B₁))) ∧
    (IsGoodMatroid (matroidContract N R₁') ↔
      IsGoodMatroid (matroidRestrict (matroidContract M F) (Finset.univ \ B₂))) := by
  intro B N R₁'
  have hB : M.IsBasis B Finset.univ := matroid_combine_bases M F hB₁ hB₂
  have hBc : B.card = M.rank Finset.univ := (M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB
  have hB1c : B₁.card = M.rank F := by
    have := ((matroidRestrict M F).isBasis_iff_card_eq_rank hB₁.1 hB₁.2.1).mp hB₁
    rwa [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F by ext x; simp] at this
  have hB2c : B₂.card = M.rank Finset.univ - M.rank F := by
    have := ((matroidContract M F).isBasis_iff_card_eq_rank hB₂.1 hB₂.2.1).mp hB₂
    rwa [matroidContract_rank, show (Finset.univ : Finset {x : α // x ∉ F}).image Subtype.val ∪ F = Finset.univ by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases h : x ∈ F; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩] at this
  have hNcard : Fintype.card {x : α // x ∈ Finset.univ \ B} = 2 * M.rank Finset.univ := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hcard_tot, hBc]; omega
  -- Lift the two bases on `R₁` and `R₂` to two bases of `N`!
  obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hR₁_split
  obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu⟩ := hR₂_split
  have hF_le : M.rank F ≤ M.rank Finset.univ := M.rank_mono (Finset.subset_univ F)
  have hR1_sub_F : ((Finset.univ \ B₁).image Subtype.val : Finset α) ⊆ F := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact a.2
  have hR1'_img : R₁'.image Subtype.val = (Finset.univ \ B₁).image Subtype.val := by
    ext x; simp only [R₁', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨a, haF, rfl⟩
      refine ⟨⟨a.1, haF⟩, fun hB1 => (Finset.mem_sdiff.mp a.2).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨a.1, haF⟩, hB1, rfl⟩)), rfl⟩
    · rintro ⟨a, ha_notB1, rfl⟩
      have hnotB : a.1 ∉ B := by
        simp only [B, Finset.mem_union, Finset.mem_image, not_or]
        exact ⟨fun ⟨b, hb, heq⟩ => ha_notB1 (Subtype.ext heq ▸ hb), fun ⟨b, _, heq⟩ => b.2 (heq ▸ a.2)⟩
      exact ⟨⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotB⟩⟩, a.2, rfl⟩
  have hR1'_card : R₁'.card = 2 * M.rank F := by
    rw [← Finset.card_image_of_injective R₁' Subtype.val_injective, hR1'_img,
        Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_sdiff_of_subset (Finset.subset_univ B₁), Finset.card_univ, Fintype.card_coe, htight, hB1c]; omega
  -- Equivalence `e₁ : {x // x ∈ R₁'} ≃ {x // x ∈ univ \ B₁}`!
  let e₁ : {x : {y : α // y ∈ Finset.univ \ B} // x ∈ R₁'} ≃
      {x : {y : α // y ∈ F} // x ∈ Finset.univ \ B₁} :=
    { toFun := fun x => ⟨⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun h => (Finset.mem_sdiff.mp x.1.2).2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))⟩⟩
      invFun := fun x => ⟨⟨x.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [B, Finset.mem_union, Finset.mem_image, not_or]
        exact ⟨fun ⟨b, hb, heq⟩ => (Finset.mem_sdiff.mp x.2).2 (Subtype.ext heq ▸ hb),
               fun ⟨b, _, heq⟩ => b.2 (heq ▸ x.1.2)⟩⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hR1_eq : matroidRestrict N R₁' =
      matroidTransfer (matroidRestrict (matroidRestrict M F) (Finset.univ \ B₁)) e₁.symm := by
    ext I
    change M.Indep ((I.image Subtype.val).image Subtype.val) ↔
      M.Indep ((((I.image e₁).image Subtype.val).image Subtype.val))
    refine iff_of_eq (congrArg M.Indep ?_)
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨b, hbI, rfl⟩, rfl⟩
      exact ⟨(e₁ b).1, ⟨e₁ b, ⟨b, hbI, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨b, ⟨c, hcI, rfl⟩, rfl⟩, rfl⟩
      exact ⟨c.1, ⟨c, hcI, rfl⟩, rfl⟩
  -- Equivalence `e₂ : {x // x ∉ R₁'} ≃ {x // x ∈ univ \ B₂}`!
  let e₂ : {x : {y : α // y ∈ Finset.univ \ B} // x ∉ R₁'} ≃
      {x : {y : α // y ∉ F} // x ∈ Finset.univ \ B₂} :=
    { toFun := fun x => ⟨⟨x.1.1, fun hF => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF⟩)⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun h => (Finset.mem_sdiff.mp x.1.2).2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, rfl⟩))⟩⟩
      invFun := fun x => ⟨⟨x.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [B, Finset.mem_union, Finset.mem_image, not_or]
        exact ⟨fun ⟨b, _, heq⟩ => x.1.2 (heq ▸ b.2),
               fun ⟨b, hb, heq⟩ => (Finset.mem_sdiff.mp x.2).2 (Subtype.ext heq ▸ hb)⟩⟩⟩,
        fun h => x.1.2 (Finset.mem_filter.mp h).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- Note `M.rank (R₁'.image Subtype.val) = M.rank F`!
  have hR1_rank_M : M.rank (R₁'.image Subtype.val) = M.rank F := by
    apply le_antisymm (M.rank_mono (hR1'_img ▸ hR1_sub_F))
    -- `A₀` and `A₁` have card `≤ M.rank (R₁'.image val)` and sum to `2 * M.rank F`!
    have hA0_le : A₀.card ≤ M.rank (R₁'.image Subtype.val) := by
      have hi : M.Indep ((A₀.image Subtype.val).image Subtype.val) := hA₀.2.1
      calc A₀.card = ((A₀.image Subtype.val).image Subtype.val).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_image_of_injective _ Subtype.val_injective]
        _ ≤ M.rank (R₁'.image Subtype.val) := M.card_le_rank (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
            rw [hR1'_img]; exact Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩) hi
    have hA1_le : A₁.card ≤ M.rank (R₁'.image Subtype.val) := by
      have hi : M.Indep ((A₁.image Subtype.val).image Subtype.val) := hA₁.2.1
      calc A₁.card = ((A₁.image Subtype.val).image Subtype.val).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_image_of_injective _ Subtype.val_injective]
        _ ≤ M.rank (R₁'.image Subtype.val) := M.card_le_rank (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
            rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩
            rw [hR1'_img]; exact Finset.mem_image.mpr ⟨b.1, b.2, rfl⟩) hi
    have hsum : A₀.card + A₁.card = 2 * M.rank F := by
      rw [← Finset.card_union_of_disjoint hAd, hAu, Finset.card_univ, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ B₁), Finset.card_univ, Fintype.card_coe, htight, hB1c]; omega
    omega
  have hN_R1_rank : N.rank R₁' = M.rank F := by
    rw [matroidRestrict_rank, hR1_rank_M]
  -- Pick a basis `BF'` of `R₁'.image Subtype.val`; it is ALSO a basis of `F` in `M`!
  have hR2_eq : matroidContract N R₁' =
      matroidTransfer (matroidRestrict (matroidContract M F) (Finset.univ \ B₂)) e₂.symm := by
    obtain ⟨BF', hBF'sub, hBF'ind, hBF'c⟩ := M.exists_indep_card_eq_rank (R₁'.image Subtype.val)
    have hBF'_F : M.IsBasis BF' F :=
      (M.isBasis_iff_card_eq_rank (hBF'sub.trans (hR1'_img ▸ hR1_sub_F)) hBF'ind).mpr (hBF'c.trans hR1_rank_M)
    let BF'_N : Finset {x : α // x ∈ Finset.univ \ B} := R₁'.filter fun x => x.1 ∈ BF'
    have hBF'_N_img : BF'_N.image Subtype.val = BF' := by
      ext x; simp only [BF'_N, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
      · intro hx; rcases Finset.mem_image.mp (hBF'sub hx) with ⟨a, ha, rfl⟩; exact ⟨a, ⟨ha, hx⟩, rfl⟩
    have hBF'_N_bas : N.IsBasis BF'_N R₁' := by
      refine (N.isBasis_iff_card_eq_rank (Finset.filter_subset _ _) (by change M.Indep (BF'_N.image Subtype.val); rw [hBF'_N_img]; exact hBF'ind)).mpr ?_
      rw [hN_R1_rank, ← Finset.card_image_of_injective BF'_N Subtype.val_injective, hBF'_N_img, hBF'c, hR1_rank_M]
    ext I
    rw [matroidContract_indep_iff_of_isBasis N R₁' hBF'_N_bas I]
    change M.Indep ((I.image Subtype.val ∪ BF'_N).image Subtype.val) ↔
      (matroidContract M F).Indep ((I.image e₂).image Subtype.val)
    rw [matroidContract_indep_iff_of_isBasis M F hBF'_F, Finset.image_union, hBF'_N_img]
    refine iff_of_eq (congrArg (fun S => M.Indep (S ∪ BF')) ?_)
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨b, hbI, rfl⟩, rfl⟩
      exact ⟨(e₂ b).1, ⟨e₂ b, ⟨b, hbI, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨b, ⟨c, hcI, rfl⟩, rfl⟩, rfl⟩
      exact ⟨c.1, ⟨c, hcI, rfl⟩, rfl⟩
  -- Compute `N.rank Finset.univ = M.rank Finset.univ` and `HasTwoBasePartition N`!
  have hC0_le : C₀.card = M.rank Finset.univ - M.rank F := by
    have h1 : (matroidRestrict (matroidContract M F) (Finset.univ \ B₂)).rank Finset.univ ≤ M.rank Finset.univ - M.rank F := by
      rw [matroidRestrict_rank, matroidContract_rank]
      have h2 := M.rank_mono (Finset.subset_univ (((Finset.univ : Finset {x : {y : α // y ∉ F} // x ∈ Finset.univ \ B₂}).image Subtype.val).image Subtype.val ∪ F))
      omega
    have hc0' := ((matroidRestrict (matroidContract M F) (Finset.univ \ B₂)).isBasis_iff_card_eq_rank hC₀.1 hC₀.2.1).mp hC₀
    have hc1' := ((matroidRestrict (matroidContract M F) (Finset.univ \ B₂)).isBasis_iff_card_eq_rank hC₁.1 hC₁.2.1).mp hC₁
    have hsum : C₀.card + C₁.card = 2 * (M.rank Finset.univ - M.rank F) := by
      rw [← Finset.card_union_of_disjoint hCd, hCu, Finset.card_univ, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ B₂), Finset.card_univ]
      have hFc : (Finset.univ \ F).card = Fintype.card α - F.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
      have hnotF : Fintype.card {x : α // x ∉ F} = (Finset.univ \ F).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [hnotF, hFc, hcard_tot, htight, hB2c]; omega
    omega
  have himg1 : ∀ S : Finset {x : {y : α // y ∈ F} // x ∈ Finset.univ \ B₁}, (S.image e₁.symm).image e₁.symm.symm = S := fun S => by
    rw [Finset.image_image, show (e₁.symm.symm ∘ e₁.symm) = id from funext (fun x => e₁.apply_symm_apply x), Finset.image_id]
  have himg2 : ∀ S : Finset {x : {y : α // y ∉ F} // x ∈ Finset.univ \ B₂}, (S.image e₂.symm).image e₂.symm.symm = S := fun S => by
    rw [Finset.image_image, show (e₂.symm.symm ∘ e₂.symm) = id from funext (fun x => e₂.apply_symm_apply x), Finset.image_id]
  have hA0_N : (matroidRestrict N R₁').IsBasis (A₀.image e₁.symm) Finset.univ := by
    rw [hR1_eq, matroidTransfer_isBasis_univ, himg1]; exact hA₀
  have hA1_N : (matroidRestrict N R₁').IsBasis (A₁.image e₁.symm) Finset.univ := by
    rw [hR1_eq, matroidTransfer_isBasis_univ, himg1]; exact hA₁
  have hC0_N : (matroidContract N R₁').IsBasis (C₀.image e₂.symm) Finset.univ := by
    rw [hR2_eq, matroidTransfer_isBasis_univ, himg2]; exact hC₀
  have hC1_N : (matroidContract N R₁').IsBasis (C₁.image e₂.symm) Finset.univ := by
    rw [hR2_eq, matroidTransfer_isBasis_univ, himg2]; exact hC₁
  have hNB₀ : N.IsBasis ((A₀.image e₁.symm).image Subtype.val ∪ (C₀.image e₂.symm).image Subtype.val) Finset.univ :=
    matroid_combine_bases N R₁' hA0_N hC0_N
  have hNB₁ : N.IsBasis ((A₁.image e₁.symm).image Subtype.val ∪ (C₁.image e₂.symm).image Subtype.val) Finset.univ :=
    matroid_combine_bases N R₁' hA1_N hC1_N
  have hN_rank : N.rank Finset.univ = M.rank Finset.univ := by
    apply le_antisymm
    · rw [matroidRestrict_rank]; exact M.rank_mono (Finset.subset_univ _)
    · have hc0 := (N.isBasis_iff_card_eq_rank hNB₀.1 hNB₀.2.1).mp hNB₀
      have hA0c : A₀.card = M.rank F := by
        have := ((matroidRestrict N R₁').isBasis_iff_card_eq_rank hA0_N.1 hA0_N.2.1).mp hA0_N
        rw [Finset.card_image_of_injective _ e₁.symm.injective, matroidRestrict_rank,
            show (Finset.univ : Finset {x // x ∈ R₁'}).image Subtype.val = R₁' by ext x; simp, hN_R1_rank] at this
        exact this
      have hd0 : Disjoint ((A₀.image e₁.symm).image Subtype.val) ((C₀.image e₂.symm).image Subtype.val) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨b, _, hab⟩
          exact b.2 (hab ▸ a.2)
      rw [Finset.card_union_of_disjoint hd0, Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_image_of_injective _ e₁.symm.injective,
          Finset.card_image_of_injective _ e₂.symm.injective, hA0c, hC0_le] at hc0
      omega
  have hN_split : HasTwoBasePartition N := by
    refine ⟨_, _, hNB₀, hNB₁, ?_, ?_⟩
    · rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
        have : a = b := Subtype.ext hab.symm; subst this
        exact Finset.disjoint_left.mp (disjoint_image_of_inj e₁.symm.injective hAd) ha hb
      · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, _, hab⟩
        exact b.2 (hab ▸ a.2)
      · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, _, hab⟩
        exact a.2 (hab.symm ▸ b.2)
      · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
        have : a = b := Subtype.ext hab.symm; subst this
        exact Finset.disjoint_left.mp (disjoint_image_of_inj e₂.symm.injective hCd) ha hb
    · ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hx : x ∈ R₁'
      · rcases Finset.mem_union.mp (hAu ▸ Finset.mem_univ (e₁ ⟨x, hx⟩)) with h | h
        · exact Or.inl (Or.inl ⟨⟨x, hx⟩, ⟨e₁ ⟨x, hx⟩, h, e₁.symm_apply_apply _⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨x, hx⟩, ⟨e₁ ⟨x, hx⟩, h, e₁.symm_apply_apply _⟩, rfl⟩)
      · rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (e₂ ⟨x, hx⟩)) with h | h
        · exact Or.inl (Or.inr ⟨⟨x, hx⟩, ⟨e₂ ⟨x, hx⟩, h, e₂.symm_apply_apply _⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨x, hx⟩, ⟨e₂ ⟨x, hx⟩, h, e₂.symm_apply_apply _⟩, rfl⟩)
  have hcomp_card : (Finset.univ \ R₁').card = 2 * (M.rank Finset.univ - M.rank F) := by
    have huc : (Finset.univ : Finset {x : α // x ∈ Finset.univ \ B}).card = 2 * M.rank Finset.univ := by
      rw [Finset.card_univ]; convert hNcard
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R₁'), huc, hR1'_card]; omega
  refine ⟨hB, by rw [hNcard, hN_rank], hN_split, hR1'_card, hN_R1_rank, hcomp_card,
    by rw [hN_rank, hN_R1_rank], ?_, ?_⟩
  · rw [hR1_eq]; exact isGoodMatroid_transfer _ _
  · rw [hR2_eq]; exact isGoodMatroid_transfer _ _

/-- Any good matroid on `2r` elements splits into two bases (construct any perfect pairing on `Fin (2r)`). -/
lemma hasTwoBasePartition_of_isGoodMatroid (M : FinMatroid α) (hgood : IsGoodMatroid M) :
    HasTwoBasePartition M := by
  let r := M.rank Finset.univ
  let e : Fin (2 * r) ≃ α := (Fintype.equivFinOfCardEq hgood.1).symm
  let sw : Fin (2 * r) → Fin (2 * r) := fun i =>
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.isLt; split_ifs <;> omega⟩
  have hsw_inv : ∀ i : Fin (2 * r), sw (sw i) = i := fun i => by
    apply Fin.ext; dsimp only [sw]; split_ifs <;> omega
  have hsw_ne : ∀ i : Fin (2 * r), sw i ≠ i := fun i h => by
    have hv := congrArg Fin.val h; dsimp only [sw] at hv; split_ifs at hv <;> omega
  let P : PerfectPairing α :=
    { mate := fun x => e (sw (e.symm x))
      invol := fun x => by simp [hsw_inv]
      ne_self := fun x h => hsw_ne (e.symm x) (by simpa using congrArg e.symm h) }
  obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu, _⟩ := hgood.2 P
  exact ⟨B₀, B₁, hB₀, hB₁, hd, hu⟩

lemma card_eq_three_mul_rank_of_three_bases (M : FinMatroid α) (hsplit : HasThreeBasePartition M) :
    Fintype.card α = 3 * M.rank Finset.univ := by
  obtain ⟨B₀, B₁, B₂, h0, h1, h2, hd01, hd02, hd12, hu⟩ := hsplit
  have hc0 := (M.isBasis_iff_card_eq_rank h0.1 h0.2.1).mp h0
  have hc1 := (M.isBasis_iff_card_eq_rank h1.1 h1.2.1).mp h1
  have hc2 := (M.isBasis_iff_card_eq_rank h2.1 h2.2.1).mp h2
  calc Fintype.card α = (B₀ ∪ B₁ ∪ B₂).card := by rw [hu, Finset.card_univ]
    _ = (B₀ ∪ B₁).card + B₂.card :=
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩)
    _ = B₀.card + B₁.card + B₂.card := by rw [Finset.card_union_of_disjoint hd01]
    _ = 3 * M.rank Finset.univ := by omega

lemma hasTwoBasePartition_of_remove_basis (M : FinMatroid α)
    {B₀ B₁ B₂ : Finset α}
    (hB₁ : M.IsBasis B₁ Finset.univ) (hB₂ : M.IsBasis B₂ Finset.univ)
    (hd01 : Disjoint B₀ B₁) (hd02 : Disjoint B₀ B₂) (hd12 : Disjoint B₁ B₂)
    (hu : B₀ ∪ B₁ ∪ B₂ = Finset.univ) :
    HasTwoBasePartition (matroidRestrict M (Finset.univ \ B₀)) := by
  have hcomp : Finset.univ \ B₀ = B₁ ∪ B₂ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hx; rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h01 | h2
      · exact Or.inl ((Finset.mem_union.mp h01).resolve_left hx)
      · exact Or.inr h2
    · rintro (h1 | h2) h0
      · exact Finset.disjoint_left.mp hd01 h0 h1
      · exact Finset.disjoint_left.mp hd02 h0 h2
  let A₁ : Finset {x : α // x ∈ Finset.univ \ B₀} := Finset.univ.filter fun e => e.1 ∈ B₁
  let A₂ : Finset {x : α // x ∈ Finset.univ \ B₀} := Finset.univ.filter fun e => e.1 ∈ B₂
  have hA1img : A₁.image Subtype.val = B₁ := by
    ext x; simp only [A₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hx => ⟨⟨x, hcomp ▸ Finset.mem_union_left _ hx⟩, hx, rfl⟩⟩
  have hA2img : A₂.image Subtype.val = B₂ := by
    ext x; simp only [A₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hx => ⟨⟨x, hcomp ▸ Finset.mem_union_right _ hx⟩, hx, rfl⟩⟩
  have hc1 : A₁.card = M.rank Finset.univ := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hA1img]
    exact (M.isBasis_iff_card_eq_rank hB₁.1 hB₁.2.1).mp hB₁
  have hc2 : A₂.card = M.rank Finset.univ := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hA2img]
    exact (M.isBasis_iff_card_eq_rank hB₂.1 hB₂.2.1).mp hB₂
  have hr : (matroidRestrict M (Finset.univ \ B₀)).rank Finset.univ = M.rank Finset.univ := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ Finset.univ \ B₀}).image Subtype.val = Finset.univ \ B₀ by
      ext x; simp]
    apply le_antisymm (M.rank_mono (Finset.subset_univ _))
    calc M.rank Finset.univ = B₁.card := ((M.isBasis_iff_card_eq_rank hB₁.1 hB₁.2.1).mp hB₁).symm
      _ ≤ M.rank (Finset.univ \ B₀) := M.card_le_rank (hcomp ▸ Finset.subset_union_left) hB₁.2.1
  refine ⟨A₁, A₂,
    ((matroidRestrict M (Finset.univ \ B₀)).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (by change M.Indep (A₁.image Subtype.val); rw [hA1img]; exact hB₁.2.1)).mpr (hc1.trans hr.symm),
    ((matroidRestrict M (Finset.univ \ B₀)).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (by change M.Indep (A₂.image Subtype.val); rw [hA2img]; exact hB₂.2.1)).mpr (hc2.trans hr.symm),
    Finset.disjoint_filter.mpr fun e _ h1 h2 => Finset.disjoint_left.mp hd12 h1 h2, ?_⟩
  ext e; simp only [Finset.mem_union, A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact Finset.mem_union.mp (hcomp ▸ e.2)

/-- Tight 3-base split with a rank-1 factor (`r(F) = 1`) and a good-complement contraction `M / F`. -/
lemma good_basis_of_tight_rank_one (M : FinMatroid α) (F : Finset α)
    (hsplit : HasThreeBasePartition M) (hF_card : F.card = 3) (hF_rank : M.rank F = 1)
    (hC : HasGoodBasisComplement (matroidContract M F)) :
    HasGoodBasisComplement M := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  obtain ⟨⟨R₀, R₁, R₂, hR₀, hR₁, hR₂, hd01, hd02, hd12, hRu⟩, _⟩ :=
    exists_three_bases_of_tight M F hsplit (by omega)
  obtain ⟨B₂, hB₂, hB₂_good⟩ := hC
  have hR₁_split := hasTwoBasePartition_of_remove_basis (matroidRestrict M F) hR₁ hR₂ hd01 hd02 hd12 hRu
  have hcomb := tight_three_base_combine_residual M F hcard_tot (by omega) hR₀ hR₁_split hB₂
    (hasTwoBasePartition_of_isGoodMatroid _ hB₂_good)
  rcases hcomb with ⟨hB, hNcard, hNsplit, hR1c, hN_R1r, _, _, _, hC_iff⟩
  refine ⟨R₀.image Subtype.val ∪ B₂.image Subtype.val, hB, ?_⟩
  exact rank1_universal_gluing _ _ (by convert hNcard) hNsplit (by omega) (by omega) (hC_iff.mpr hB₂_good)

/-- Tight 3-base split with a corank-1 factor (`r(M) - r(F) = 1`) and a good-complement restriction `M | F`. -/
lemma good_basis_of_tight_codim_one (M : FinMatroid α) (F : Finset α)
    (hsplit : HasThreeBasePartition M)
    (hF_card : F.card = 3 * M.rank F) (hcodim : M.rank Finset.univ - M.rank F = 1)
    (hR : HasGoodBasisComplement (matroidRestrict M F)) :
    HasGoodBasisComplement M := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  obtain ⟨_, ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hd01, hd02, hd12, hCu⟩⟩ :=
    exists_three_bases_of_tight M F hsplit hF_card
  obtain ⟨B₁, hB₁, hB₁_good⟩ := hR
  have hR₂_split := hasTwoBasePartition_of_remove_basis (matroidContract M F) hC₁ hC₂ hd01 hd02 hd12 hCu
  have hcomb := tight_three_base_combine_residual M F hcard_tot hF_card hB₁
    (hasTwoBasePartition_of_isGoodMatroid _ hB₁_good) hC₀ hR₂_split
  rcases hcomb with ⟨hB, hNcard, hNsplit, _, _, hcompc, hN_codim, hR_iff, _⟩
  refine ⟨B₁.image Subtype.val ∪ C₀.image Subtype.val, hB, ?_⟩
  exact rank1_universal_gluing_symm _ _ (by convert hNcard) hNsplit (by omega) (by omega) (hR_iff.mpr hB₁_good)

/-- Tight 3-base split with a rank-2 factor (`r(F) = 2`) and a good-complement contraction `M / F`. -/
lemma good_basis_of_tight_rank_two (M : FinMatroid α) (F : Finset α)
    (hsplit : HasThreeBasePartition M) (hF_card : F.card = 6) (hF_rank : M.rank F = 2)
    (hC : HasGoodBasisComplement (matroidContract M F)) :
    HasGoodBasisComplement M := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  obtain ⟨⟨R₀, R₁, R₂, hR₀, hR₁, hR₂, hd01, hd02, hd12, hRu⟩, _⟩ :=
    exists_three_bases_of_tight M F hsplit (by omega)
  obtain ⟨B₂, hB₂, hB₂_good⟩ := hC
  have hR₁_split := hasTwoBasePartition_of_remove_basis (matroidRestrict M F) hR₁ hR₂ hd01 hd02 hd12 hRu
  have hcomb := tight_three_base_combine_residual M F hcard_tot (by omega) hR₀ hR₁_split hB₂
    (hasTwoBasePartition_of_isGoodMatroid _ hB₂_good)
  rcases hcomb with ⟨hB, hNcard, hNsplit, hR1c, hN_R1r, _, _, _, hC_iff⟩
  refine ⟨R₀.image Subtype.val ∪ B₂.image Subtype.val, hB, ?_⟩
  exact rank2_universal_gluing _ _ (by convert hNcard) hNsplit (by omega) (by omega) (hC_iff.mpr hB₂_good)

/-- Tight 3-base split with a corank-2 factor (`r(M) - r(F) = 2`) and a good-complement restriction `M | F`. -/
lemma good_basis_of_tight_codim_two (M : FinMatroid α) (F : Finset α)
    (hsplit : HasThreeBasePartition M)
    (hF_card : F.card = 3 * M.rank F) (hcodim : M.rank Finset.univ - M.rank F = 2)
    (hR : HasGoodBasisComplement (matroidRestrict M F)) :
    HasGoodBasisComplement M := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  obtain ⟨_, ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hd01, hd02, hd12, hCu⟩⟩ :=
    exists_three_bases_of_tight M F hsplit hF_card
  obtain ⟨B₁, hB₁, hB₁_good⟩ := hR
  have hR₂_split := hasTwoBasePartition_of_remove_basis (matroidContract M F) hC₁ hC₂ hd01 hd02 hd12 hCu
  have hcomb := tight_three_base_combine_residual M F hcard_tot hF_card hB₁
    (hasTwoBasePartition_of_isGoodMatroid _ hB₁_good) hC₀ hR₂_split
  rcases hcomb with ⟨hB, hNcard, hNsplit, _, _, hcompc, hN_codim, hR_iff, _⟩
  refine ⟨B₁.image Subtype.val ∪ C₀.image Subtype.val, hB, ?_⟩
  exact rank2_universal_gluing_symm _ _ (by convert hNcard) hNsplit (by omega) (by omega) (hR_iff.mpr hB₁_good)

end MatroidInfra

/-! ## Section 2: Rank-`≤ 3` Removable-Basis Theorem & `K_4` Completion Lemma -/

section K4Computable

/-- The 4 triangles of `M(K_4)` on `Fin 6` with opposite pairs `{0,1}, {2,3}, {4,5}`. -/
def k4Triangles : Finset (Finset (Fin 6)) :=
  {{0, 2, 4}, {0, 3, 5}, {1, 2, 5}, {1, 3, 4}}

/-- The 3 opposite edge pairs of `M(K_4)` on `Fin 6`. -/
def k4Pair : Fin 3 → Finset (Fin 6)
  | 0 => {0, 1}
  | 1 => {2, 3}
  | 2 => {4, 5}

/-- Opposite mate of `i : Fin 6` in `M(K_4)`. -/
def k4Mate (i : Fin 6) : Fin 6 :=
  ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by have := i.isLt; split_ifs <;> omega⟩

/-- Opposite-pair index `0, 1, 2` of `i : Fin 6`. -/
def k4PairIdx (i : Fin 6) : Fin 3 :=
  ⟨i.1 / 2, by have := i.isLt; omega⟩

/-- Transversal of `0↔1, 2↔3, 4↔5` indexed by `Bool × Bool × Bool`. -/
def k4Trans : Bool × Bool × Bool → Finset (Fin 6)
  | (b0, b1, b2) => {if b0 then 1 else 0, if b1 then 3 else 2, if b2 then 5 else 4}

/-- Complement transversal bit triple. -/
def flip3 : Bool × Bool × Bool → Bool × Bool × Bool
  | (b0, b1, b2) => (!b0, !b1, !b2)

/-- Parity (XOR) of a bit triple. -/
def par3 : Bool × Bool × Bool → Bool
  | (b0, b1, b2) => b0 ^^ b1 ^^ b2

private lemma k4Trans_card : ∀ b : Bool × Bool × Bool, (k4Trans b).card = 3 := by decide +kernel
private lemma k4Trans_disj : ∀ b : Bool × Bool × Bool, Disjoint (k4Trans b) (k4Trans (flip3 b)) := by decide +kernel
private lemma k4Trans_union : ∀ b : Bool × Bool × Bool, k4Trans b ∪ k4Trans (flip3 b) = Finset.univ := by decide +kernel
private lemma k4Trans_sep : ∀ (b : Bool × Bool × Bool) (i : Fin 6),
    i ∈ k4Trans b ↔ k4Mate i ∈ k4Trans (flip3 b) := by decide +kernel

private lemma k4Trans_adj_inter : ∀ b₁ b₂ : Bool × Bool × Bool,
    ((b₁.1 != b₂.1).toNat + (b₁.2.1 != b₂.2.1).toNat + (b₁.2.2 != b₂.2.2).toNat = 1) →
    (k4Trans b₁ ∩ k4Trans b₂).card = 2 := by
  decide +kernel

private lemma k4Trans_swap01 : ∀ b : Bool × Bool × Bool,
    (k4Trans b).image (Equiv.swap (0 : Fin 6) 1) = k4Trans (!b.1, b.2.1, b.2.2) := by
  decide +kernel

private lemma k4Trans_mem_triangles : ∀ s : Finset (Fin 6), s ∈ k4Triangles →
    ∃ b : Bool × Bool × Bool, par3 b = false ∧ k4Trans b = s := by
  decide +kernel

private lemma k4Trans_of_no_pair : ∀ t : Finset (Fin 6), t.card = 3 →
    (¬ ∃ k : Fin 3, k4Pair k ⊆ t) →
    ∃ b : Bool × Bool × Bool, k4Trans b = t ∧ (par3 b = false ↔ t ∈ k4Triangles) := by
  decide +kernel

private lemma fin6_non_transversal_shares_two :
    ∀ t : Finset (Fin 6), t.card = 3 →
      (∃ k : Fin 3, k4Pair k ⊆ t) →
      t ∉ k4Triangles ∧ ∃ s ∈ k4Triangles, (t ∩ s).card = 2 := by
  decide +kernel

private lemma k4_completion_fin6_core :
    ∀ (i : Fin 6) (u₁ u₂ : Finset (Fin 6)),
      u₁.card = 3 → u₂.card = 3 → i ∈ u₁ → i ∈ u₂ → u₁ ≠ u₂ →
      (let T := ({u₁, u₂} : Finset (Finset (Fin 6))) ∪ k4Triangles.filter (i ∉ ·)
       (∀ a : Fin 6, (T.filter (a ∈ ·)).card = 2) →
       (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1) →
       (T = k4Triangles ∨ ∀ k : Fin 3, k ≠ k4PairIdx i → insert i (k4Pair k) ∈ T)) := by
  decide +kernel

private lemma k4_two_tris_indep_witness :
    ∀ i : Fin 6, ∃ (a b c d : Fin 6),
      a ≠ b ∧ c ≠ d ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d ∧
      ({i, a, b} : Finset (Fin 6)) ∈ k4Triangles ∧
      ({i, c, d} : Finset (Fin 6)) ∈ k4Triangles ∧
      ({i, a, c} : Finset (Fin 6)) ∉ k4Triangles ∧
      ({i, a, c} : Finset (Fin 6)).card = 3 := by
  decide +kernel

private lemma k4_card4_has_indep_triple :
    ∀ S : Finset (Fin 6), 4 ≤ S.card → ∃ t : Finset (Fin 6), t ⊆ S ∧ t.card = 3 ∧ t ∉ k4Triangles := by
  decide +kernel

private lemma k4_two_pairs_has_indep_triple :
    ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ →
      ∃ t : Finset (Fin 6), t ⊆ k4Pair k₁ ∪ k4Pair k₂ ∧ t.card = 3 ∧ t ∉ k4Triangles := by
  decide +kernel

private lemma k4_erase_has_indep_triple :
    ∀ j : Fin 6, ∃ t : Finset (Fin 6), t ⊆ Finset.univ.erase j ∧ t.card = 3 ∧ t ∉ k4Triangles := by
  decide +kernel

private lemma k4_card3_meets_two_pairs :
    ∀ U : Finset (Fin 6), 3 ≤ U.card → ∃ j₁ ∈ U, ∃ j₂ ∈ U, k4PairIdx j₁ ≠ k4PairIdx j₂ := by
  decide +kernel

private lemma k4_tri_deg_two : ∀ c : Fin 6, (k4Triangles.filter (c ∈ ·)).card = 2 := by decide +kernel
private lemma k4_tri_card3 : ∀ s ∈ k4Triangles, s.card = 3 := by decide +kernel
private lemma k4_tri_ov1 : ∀ s₁ ∈ k4Triangles, ∀ s₂ ∈ k4Triangles, s₁ ≠ s₂ → (s₁ ∩ s₂).card ≤ 1 := by decide +kernel
private lemma k4_surv_card2 : ∀ i : Fin 6, (k4Triangles.filter (i ∉ ·)).card = 2 := by decide +kernel
private lemma k4_not_mem_other_pair : ∀ (i : Fin 6) (k : Fin 3), k ≠ k4PairIdx i → i ∉ k4Pair k := by decide +kernel

private lemma cube3_indep_parity_bits :
    ∀ (f : Bool × Bool × Bool → Bool),
      (∀ b, f b = true ∨ f (flip3 b) = true) →
      (∀ b₁ b₂, (b₁.1 != b₂.1).toNat + (b₁.2.1 != b₂.2.1).toNat + (b₁.2.2 != b₂.2.2).toNat = 1 →
        ¬ (f b₁ = true ∧ f b₂ = true)) →
      (∀ b, f b = !(par3 b)) ∨ (∀ b, f b = par3 b) := by
  intro f hant hnoadj
  have h1 : ∀ b₁ b₂ : Bool × Bool × Bool,
      (b₁.1 != b₂.1).toNat + (b₁.2.1 != b₂.2.1).toNat + (b₁.2.2 != b₂.2.2).toNat = 1 →
      f b₁ = true → f b₂ = false := fun b₁ b₂ hd h => by
    cases hb : f b₂; rfl; exact (hnoadj b₁ b₂ hd ⟨h, hb⟩).elim
  have ha : ∀ b : Bool × Bool × Bool, f b = false → f (flip3 b) = true := fun b hf => by
    rcases hant b with h | h; rw [hf] at h; exact absurd h (by decide); exact h
  cases h000 : f (false, false, false)
  · right
    have h111 : f (true, true, true) = true := ha (false, false, false) h000
    have h110 : f (true, true, false) = false := h1 _ _ (by decide) h111
    have h101 : f (true, false, true) = false := h1 _ _ (by decide) h111
    have h011 : f (false, true, true) = false := h1 _ _ (by decide) h111
    have h001 : f (false, false, true) = true := ha (true, true, false) h110
    have h010 : f (false, true, false) = true := ha (true, false, true) h101
    have h100 : f (true, false, false) = true := ha (false, true, true) h011
    rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [par3, h000, h001, h010, h011, h100, h101, h110, h111]
  · left
    have h100 : f (true, false, false) = false := h1 _ _ (by decide) h000
    have h010 : f (false, true, false) = false := h1 _ _ (by decide) h000
    have h001 : f (false, false, true) = false := h1 _ _ (by decide) h000
    have h011 : f (false, true, true) = true := ha (true, false, false) h100
    have h101 : f (true, false, true) = true := ha (false, true, false) h010
    have h110 : f (true, true, false) = true := ha (false, false, true) h001
    have h111 : f (true, true, true) = false := h1 _ _ (by decide) h110
    rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> simp [par3, h000, h001, h010, h011, h100, h101, h110, h111]

private lemma k4Triangles_card : k4Triangles.card = 4 := by decide

end K4Computable

section RankLeThree

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A 6-element subset `H` induces `K = M(K_4)` inside a matroid `M`. -/
def IsK4Matroid (M : FinMatroid α) (H : Finset α) : Prop :=
  ∃ e : Fin 6 ≃ {x : α // x ∈ H},
    (∀ i j : Fin 6, i ≠ j → M.Indep {(e i).1, (e j).1}) ∧
    (∀ t : Finset (Fin 6), t.card = 3 →
      (¬ M.Indep (t.image fun i => (e i).1) ↔ t ∈ k4Triangles))

/-- Every 6-element perfect pairing can be labeled by `Fin 6` as `0↔1, 2↔3, 4↔5`. -/
private lemma exists_fin6_pairing_equiv (hcard : Fintype.card α = 6) (P : PerfectPairing α) :
    ∃ e : Fin 6 ≃ α, ∀ i : Fin 6, P.mate (e i) = e (k4Mate i) := by
  obtain ⟨a₀, _⟩ := Finset.card_pos.mp (by rw [Finset.card_univ, hcard]; omega : 0 < (Finset.univ : Finset α).card)
  let a₁ := P.mate a₀
  have h01 : a₀ ≠ a₁ := (P.ne_self a₀).symm
  let S₁ : Finset α := (Finset.univ.erase a₀).erase a₁
  have hS1c : S₁.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
  obtain ⟨a₂, ha2⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
  let a₃ := P.mate a₂
  have h23 : a₂ ≠ a₃ := (P.ne_self a₂).symm
  have h02 : a₀ ≠ a₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha2)).1.symm
  have h12 : a₁ ≠ a₂ := (Finset.mem_erase.mp ha2).1.symm
  have h03 : a₀ ≠ a₃ := fun h => h12 (by rw [show a₁ = P.mate a₀ from rfl, h, P.invol])
  have h13 : a₁ ≠ a₃ := fun h => h02 (by have := congrArg P.mate h; dsimp only [a₁, a₃] at this; rwa [P.invol, P.invol] at this)
  have ha3 : a₃ ∈ S₁ := Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_erase.mpr ⟨h03.symm, Finset.mem_univ _⟩⟩
  let S₂ : Finset α := (S₁.erase a₂).erase a₃
  have hS2c : S₂.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm, ha3⟩), Finset.card_erase_of_mem ha2, hS1c]
  obtain ⟨a₄, a₅, h45, hS2eq⟩ := Finset.card_eq_two.mp hS2c
  have ha4 : a₄ ∈ S₂ := hS2eq ▸ Finset.mem_insert_self _ _
  have ha5 : a₅ ∈ S₂ := hS2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne_of_S2 : ∀ z ∈ S₂, z ≠ a₀ ∧ z ≠ a₁ ∧ z ≠ a₂ ∧ z ≠ a₃ := fun z hz =>
    ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))).1,
     (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))).1,
     (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1,
     (Finset.mem_erase.mp hz).1⟩
  obtain ⟨h40, h41, h42, h43⟩ := hne_of_S2 a₄ ha4
  obtain ⟨h50, h51, h52, h53⟩ := hne_of_S2 a₅ ha5
  have hcov : ∀ x : α, x = a₀ ∨ x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄ ∨ x = a₅ := fun x => by
    by_cases h0 : x = a₀; exact Or.inl h0
    by_cases h1 : x = a₁; exact Or.inr (Or.inl h1)
    by_cases h2 : x = a₂; exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : x = a₃; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    have hx : x ∈ S₂ := Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩⟩⟩
    rw [hS2eq, Finset.mem_insert, Finset.mem_singleton] at hx; tauto
  have h45m : P.mate a₄ = a₅ := by
    rcases hcov (P.mate a₄) with h | h | h | h | h | h
    · exact absurd (by simpa [P.invol] using congrArg P.mate h) h41
    · exact absurd (by simpa [a₁, P.invol] using congrArg P.mate h) h40
    · exact absurd (by simpa [P.invol] using congrArg P.mate h) h43
    · exact absurd (by simpa [a₃, P.invol] using congrArg P.mate h) h42
    · exact absurd h (P.ne_self a₄)
    · exact h
  let f : Fin 6 → α := fun i => match i with
    | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂
    | ⟨3, _⟩ => a₃ | ⟨4, _⟩ => a₄ | ⟨5, _⟩ => a₅
  have hfinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f] at hij <;> first | rfl | exact absurd hij (by assumption) | exact absurd hij.symm (by assumption)
  let e : Fin 6 ≃ α := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩)
  refine ⟨e, fun i => ?_⟩
  fin_cases i
  · rfl
  · exact P.invol a₀
  · rfl
  · exact P.invol a₂
  · exact h45m
  · change P.mate a₅ = a₄; rw [← h45m, P.invol]

/-- **Astra #117 §4.1 (Classification of Bad Rank-3 Residuals):**
Every bad 6-element rank-3 2-base matroid is isomorphic to `M(K_4)`. -/
theorem bad_rank3_is_k4 (M : FinMatroid α)
    (hcard : Fintype.card α = 6) (hrank : M.rank Finset.univ = 3)
    (hsplit : HasTwoBasePartition M) (hbad : ¬ IsGoodMatroid M) :
    IsK4Matroid M Finset.univ := by
  -- Every singleton is independent (covered by 2 bases).
  have hno_loop : ∀ x : α, M.Indep {x} := fun x => by
    obtain ⟨B₀, B₁, hB₀, hB₁, _, hu⟩ := hsplit
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h | h
    · exact M.indep_subset (Finset.singleton_subset_iff.mpr h) hB₀.2.1
    · exact M.indep_subset (Finset.singleton_subset_iff.mpr h) hB₁.2.1
  -- No tight subset of rank 1 (`|F| = 2, r(F) = 1`) or rank 2 (`|F| = 4, r(F) = 2`), else `M` is good!
  have hno_par : ∀ a b : α, a ≠ b → M.Indep {a, b} := by
    intro a b hab
    by_contra hdep
    have hF_rank : M.rank {a, b} = 1 := by
      have h1 := M.card_le_rank (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b})) (hno_loop a)
      have h2 := M.rank_le_card {a, b}
      have h3 : M.rank {a, b} ≠ 2 := fun h => hdep (M.rank_eq_card_iff_indep.mp (by rwa [Finset.card_pair hab]))
      rw [Finset.card_singleton] at h1; rw [Finset.card_pair hab] at h2; omega
    have hC_card : Fintype.card {x : α // x ∉ ({a, b} : Finset α)} = 4 := by
      have hEq : Fintype.card {x : α // x ∉ ({a, b} : Finset α)} = (Finset.univ \ ({a, b} : Finset α)).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, Finset.card_pair hab]
    have hC_rank : (matroidContract M {a, b}).rank Finset.univ = 2 := by
      rw [matroidContract_rank, show (Finset.univ : Finset {x : α // x ∉ ({a, b} : Finset α)}).image Subtype.val ∪ {a, b} = Finset.univ by
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases h : x ∈ ({a, b} : Finset α); exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩, hrank, hF_rank]
    have hC_split : HasTwoBasePartition (matroidContract M {a, b}) := by
      rw [two_bases_partition_iff _ (by omega)]
      intro X
      rw [matroidContract_rank, hF_rank]
      have h2b := (two_bases_partition_iff M (by omega)).mp hsplit (X.image Subtype.val ∪ {a, b})
      have hd : Disjoint (X.image Subtype.val) {a, b} := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩; exact c.2 h2
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_pair hab] at h2b
      omega
    exact hbad (rank1_universal_gluing M {a, b} (by omega) hsplit (Finset.card_pair hab) hF_rank
      (isGoodMatroid_of_rank_two _ hC_card hC_rank hC_split))
  have hno_line4 : ∀ L : Finset α, L.card = 4 → M.rank L ≠ 2 := by
    intro L hLc hLr
    have hC_card : Fintype.card {x : α // x ∉ L} = 2 := by
      have hEq : Fintype.card {x : α // x ∉ L} = (Finset.univ \ L).card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hLc]
    have hC_rank : (matroidContract M L).rank Finset.univ = 1 := by
      rw [matroidContract_rank, show (Finset.univ : Finset {x : α // x ∉ L}).image Subtype.val ∪ L = Finset.univ by
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases h : x ∈ L; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩, hrank, hLr]
    have hC_split : HasTwoBasePartition (matroidContract M L) := by
      rw [two_bases_partition_iff _ (by omega)]
      intro X
      rw [matroidContract_rank, hLr]
      have h2b := (two_bases_partition_iff M (by omega)).mp hsplit (X.image Subtype.val ∪ L)
      have hd : Disjoint (X.image Subtype.val) L := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨c, _, rfl⟩; exact c.2 h2
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective, hLc] at h2b
      omega
    exact hbad (rank2_universal_gluing M L (by omega) hsplit hLc hLr
      (isGoodMatroid_of_rank_one _ hC_card hC_rank hC_split))
  -- No two distinct dependent triples can share 2 points (else their union is a 4-point line!).
  have hno_tri_ov2 : ∀ t₁ t₂ : Finset α, t₁.card = 3 → t₂.card = 3 → ¬ M.Indep t₁ → ¬ M.Indep t₂ →
      (t₁ ∩ t₂).card ≠ 2 := by
    intro t₁ t₂ hc1 hc2 hd1 hd2 h2
    have hr_pair : ∀ s : Finset α, s.card = 2 → M.rank s = 2 := fun s hs => by
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs
      rw [M.rank_eq_card_iff_indep.mpr (hno_par u v huv), Finset.card_pair huv]
    have hr_tri : ∀ s : Finset α, s.card = 3 → ¬ M.Indep s → M.rank s = 2 := fun s hs hds => by
      obtain ⟨a, b, c, hab, _, _, rfl⟩ := Finset.card_eq_three.mp hs
      have hge : 2 ≤ M.rank {a, b, c} := by
        calc 2 = M.rank {a, b} := (hr_pair {a, b} (Finset.card_pair hab)).symm
          _ ≤ M.rank {a, b, c} := M.rank_mono (by intro x hx; simp at hx ⊢; tauto)
      have hle : M.rank {a, b, c} ≤ 3 := by simpa [hs] using M.rank_le_card {a, b, c}
      have hne3 : M.rank {a, b, c} ≠ 3 := fun h => hds (M.rank_eq_card_iff_indep.mp (by rw [h, hs]))
      omega
    have hsub := M.rank_submodular t₁ t₂
    rw [hr_tri t₁ hc1 hd1, hr_tri t₂ hc2 hd2, hr_pair (t₁ ∩ t₂) h2] at hsub
    have hcu := Finset.card_union_add_card_inter t₁ t₂
    have hge2 : 2 ≤ M.rank (t₁ ∪ t₂) := by
      calc 2 = M.rank (t₁ ∩ t₂) := (hr_pair (t₁ ∩ t₂) h2).symm
        _ ≤ M.rank (t₁ ∪ t₂) := M.rank_mono (Finset.inter_subset_left.trans Finset.subset_union_left)
    exact hno_line4 (t₁ ∪ t₂) (by omega) (by omega)
  -- Extract a failing pairing `P` and label it `0↔1, 2↔3, 4↔5`.
  have hex_P : ∃ P : PerfectPairing α, ¬ ∃ B₀ B₁ : Finset α,
      M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧ ∀ x, x ∈ B₀ ↔ P.mate x ∈ B₁ := by
    by_contra hall; push Not at hall; exact hbad ⟨by omega, hall⟩
  obtain ⟨P, hPfail⟩ := hex_P
  obtain ⟨e₀, he₀P⟩ := exists_fin6_pairing_equiv hcard P
  let badB : Bool × Bool × Bool → Bool := fun b => decide (¬ M.Indep ((k4Trans b).image e₀))
  have hantip : ∀ b : Bool × Bool × Bool, badB b = true ∨ badB (flip3 b) = true := by
    intro b; by_contra h; push Not at h
    have hi0 : M.Indep ((k4Trans b).image e₀) := by
      by_contra hdep; exact h.1 (decide_eq_true hdep)
    have hi1 : M.Indep ((k4Trans (flip3 b)).image e₀) := by
      by_contra hdep; exact h.2 (decide_eq_true hdep)
    have hc0 : ((k4Trans b).image e₀).card = 3 := by rw [Finset.card_image_of_injective _ e₀.injective, k4Trans_card]
    have hc1 : ((k4Trans (flip3 b)).image e₀).card = 3 := by rw [Finset.card_image_of_injective _ e₀.injective, k4Trans_card]
    refine hPfail ⟨(k4Trans b).image e₀, (k4Trans (flip3 b)).image e₀,
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hi0).mpr (hc0.trans hrank.symm),
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hi1).mpr (hc1.trans hrank.symm),
      disjoint_image_of_inj e₀.injective (k4Trans_disj b),
      by rw [← Finset.image_union, k4Trans_union]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e₀.symm x, e₀.apply_symm_apply x⟩,
      fun x => ?_⟩
    obtain ⟨i, rfl⟩ := e₀.surjective x
    rw [he₀P i]
    have hm1 : e₀ i ∈ (k4Trans b).image e₀ ↔ i ∈ k4Trans b := by simp [e₀.injective.eq_iff]
    have hm2 : e₀ (k4Mate i) ∈ (k4Trans (flip3 b)).image e₀ ↔ k4Mate i ∈ k4Trans (flip3 b) := by simp [e₀.injective.eq_iff]
    rw [hm1, hm2]; exact k4Trans_sep b i
  have hnoadj : ∀ b₁ b₂ : Bool × Bool × Bool,
      (b₁.1 != b₂.1).toNat + (b₁.2.1 != b₂.2.1).toNat + (b₁.2.2 != b₂.2.2).toNat = 1 →
      ¬ (badB b₁ = true ∧ badB b₂ = true) := by
    intro b₁ b₂ h1 ⟨hb1, hb2⟩
    have hd1 : ¬ M.Indep ((k4Trans b₁).image e₀) := by simpa [badB] using hb1
    have hd2 : ¬ M.Indep ((k4Trans b₂).image e₀) := by simpa [badB] using hb2
    have hov_img : ((k4Trans b₁).image e₀ ∩ (k4Trans b₂).image e₀).card = 2 := by
      rw [← Finset.image_inter _ _ e₀.injective, Finset.card_image_of_injective _ e₀.injective, k4Trans_adj_inter b₁ b₂ h1]
    exact hno_tri_ov2 _ _ (by rw [Finset.card_image_of_injective _ e₀.injective, k4Trans_card])
      (by rw [Finset.card_image_of_injective _ e₀.injective, k4Trans_card]) hd1 hd2 hov_img
  -- Possibly swap `0` and `1` so the dependent transversals are the even-parity class = `k4Triangles`!
  have hex_e : ∃ e : Fin 6 ≃ α, ∀ b : Bool × Bool × Bool,
      ¬ M.Indep ((k4Trans b).image e) ↔ par3 b = false := by
    rcases cube3_indep_parity_bits badB hantip hnoadj with heven | hodd
    · refine ⟨e₀, fun b => ?_⟩
      have := heven b; dsimp only [badB] at this
      cases hp : par3 b <;> simp [hp] at this ⊢ <;> exact this
    · refine ⟨(Equiv.swap (0 : Fin 6) 1).trans e₀, fun b => ?_⟩
      let b' : Bool × Bool × Bool := (!b.1, b.2.1, b.2.2)
      have himg : (k4Trans b).image ((Equiv.swap (0 : Fin 6) 1).trans e₀) = (k4Trans b').image e₀ := by
        rw [← k4Trans_swap01 b, Finset.image_image]; rfl
      rw [himg]
      have := hodd b'; dsimp only [badB] at this
      have hpar : par3 b' = !(par3 b) := by
        rcases b with ⟨c0, c1, c2⟩; cases c0 <;> cases c1 <;> cases c2 <;> decide
      rw [hpar] at this
      cases hp : par3 b <;> simp [hp] at this ⊢ <;> exact this
  obtain ⟨e, he_tr⟩ := hex_e
  let eSub : Fin 6 ≃ {x : α // x ∈ (Finset.univ : Finset α)} :=
    { toFun := fun i => ⟨e i, Finset.mem_univ _⟩
      invFun := fun x => e.symm x.1
      left_inv := fun i => e.symm_apply_apply i
      right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1) }
  refine ⟨eSub, fun i j hij => hno_par (e i) (e j) (fun h => hij (e.injective h)), fun t htc => ?_⟩
  have htr_mem : ∀ s : Finset (Fin 6), s ∈ k4Triangles → ¬ M.Indep (s.image e) := by
    intro s hs
    obtain ⟨b, hbp, rfl⟩ := k4Trans_mem_triangles s hs
    exact (he_tr b).mpr hbp
  by_cases hpair : ∃ k : Fin 3, k4Pair k ⊆ t
  · -- Non-transversal triple: shares 2 points with some triangle `s ∈ k4Triangles`, so MUST be independent!
    obtain ⟨hnotk4, s, hs, hov⟩ := fin6_non_transversal_shares_two t htc hpair
    have hsc : s.card = 3 := k4_tri_card3 s hs
    have hind : M.Indep (t.image e) := by
      by_contra hdep
      have hov_img : (t.image e ∩ s.image e).card = 2 := by
        rw [← Finset.image_inter _ _ e.injective, Finset.card_image_of_injective _ e.injective, hov]
      exact hno_tri_ov2 (t.image e) (s.image e)
        (by rw [Finset.card_image_of_injective _ e.injective, htc])
        (by rw [Finset.card_image_of_injective _ e.injective, hsc]) hdep (htr_mem s hs) hov_img
    exact iff_of_false (not_not.mpr hind) hnotk4
  · -- Transversal triple: matches some `k4Trans b`!
    obtain ⟨b, rfl, hiff⟩ := k4Trans_of_no_pair t htc hpair
    exact (he_tr b).trans hiff

/-- Transfer `bad_rank3_is_k4` to a 6-element subset `H` of an ambient matroid `M`. -/
lemma bad_rank3_subset_is_k4 (M : FinMatroid α) (H : Finset α)
    (hHcard : H.card = 6) (hHrank : M.rank H = 3)
    (hsplit : HasTwoBasePartition (matroidRestrict M H))
    (hbad : ¬ IsGoodMatroid (matroidRestrict M H)) :
    IsK4Matroid M H := by
  have hc : Fintype.card {x : α // x ∈ H} = 6 := by simpa [Fintype.card_coe] using hHcard
  have hr : (matroidRestrict M H).rank Finset.univ = 3 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ H}).image Subtype.val = H by ext x; simp, hHrank]
  obtain ⟨e, hpar, htri⟩ := bad_rank3_is_k4 (matroidRestrict M H) hc hr hsplit hbad
  let e' : Fin 6 ≃ {x : α // x ∈ H} :=
    { toFun := fun i => (e i).1
      invFun := fun x => e.symm ⟨x, Finset.mem_univ _⟩
      left_inv := fun i => e.symm_apply_apply i
      right_inv := fun x => congrArg Subtype.val (e.apply_symm_apply ⟨x, Finset.mem_univ _⟩) }
  refine ⟨e', fun i j hij => ?_, fun t htc => ?_⟩
  · have h := hpar i j hij
    change M.Indep (({(e i).1, (e j).1} : Finset {x : α // x ∈ H}).image Subtype.val) at h
    simpa [e'] using h
  · have h := htri t htc
    change ¬ M.Indep ((t.image fun i => (e i).1).image Subtype.val) ↔ t ∈ k4Triangles at h
    rwa [Finset.image_image] at h

/-- Pure-kernel combinatorial core of Astra #117 Lemma 4.2 (`K_4` completion on `Fin 6`):
any set `T'` of 4 triples on `Fin 6` (each point in 2, pairwise overlap `≤ 1`) extending the
2 surviving triangles of `k4Triangles` avoiding `i` either equals `k4Triangles` or pairs `i`
with the other two opposite pairs `k4Pair k₁, k4Pair k₂`. -/
private lemma k4_completion_fin6 :
    ∀ (i : Fin 6) (T' : Finset (Finset (Fin 6))),
      T'.card = 4 →
      (∀ t ∈ T', t.card = 3) →
      (∀ a : Fin 6, (T'.filter (a ∈ ·)).card = 2) →
      (∀ t₁ ∈ T', ∀ t₂ ∈ T', t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1) →
      (∀ t ∈ k4Triangles, i ∉ t → t ∈ T') →
      (T' = k4Triangles ∨ ∀ k : Fin 3, k ≠ k4PairIdx i → insert i (k4Pair k) ∈ T') := by
  intro i T' hcard h3 hdeg hov hsurv
  -- The 2 surviving triangles already contain `k4Mate i` twice, so the 2 triples of `T'` through `i`
  -- avoid `k4Mate i` and partition `univ \ {i, k4Mate i}` into two pairs!
  have h2i : (T'.filter (i ∈ ·)).card = 2 := hdeg i
  obtain ⟨u₁, u₂, hu12, hEqI⟩ := Finset.card_eq_two.mp h2i
  have hu1_f : u₁ ∈ T'.filter (i ∈ ·) := hEqI ▸ Finset.mem_insert_self u₁ {u₂}
  have hu2_f : u₂ ∈ T'.filter (i ∈ ·) := hEqI ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
  have hu1_in : u₁ ∈ T' := (Finset.mem_filter.mp hu1_f).1
  have hu2_in : u₂ ∈ T' := (Finset.mem_filter.mp hu2_f).1
  have hi_u1 : i ∈ u₁ := (Finset.mem_filter.mp hu1_f).2
  have hi_u2 : i ∈ u₂ := (Finset.mem_filter.mp hu2_f).2
  -- Show `T' = {u₁, u₂} ∪ (k4Triangles.filter (i ∉ ·))`!
  let S := k4Triangles.filter (i ∉ ·)
  have hSsub : S ⊆ T' := fun t ht => hsurv t (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht).2
  have hScard : S.card = 2 := k4_surv_card2 i
  have hdisj : Disjoint (T'.filter (i ∈ ·)) S :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hT'eq : T' = {u₁, u₂} ∪ S := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [← hEqI]; exact Finset.union_subset (Finset.filter_subset _ _) hSsub
    · rw [Finset.card_union_of_disjoint (hEqI ▸ hdisj), Finset.card_pair hu12, hScard, hcard]
  have hres := k4_completion_fin6_core i u₁ u₂ (h3 u₁ hu1_in) (h3 u₂ hu2_in) hi_u1 hi_u2 hu12
  rw [← hT'eq] at hres
  exact hres hdeg hov

/-- **Astra #117 Lemma 4.2 (`K_4`-Completion Lemma):**
If six points `H` induce `K = M(K_4)` in a matroid `M` (with opposite pairs `P_0, P_1, P_2` and
lines `L_k = M.closure P_k`), and replacing `e i ∈ P_{k₀}` by `x ∉ H` again induces `K`, then
either `x` is parallel to `e i` (`M.rank {x, (e i).1} = 1`) or `x ∈ L_k` for both `k ≠ k₀`. -/
theorem k4_completion_lemma (M : FinMatroid α) (H : Finset α)
    (e : Fin 6 ≃ {y : α // y ∈ H})
    (hpar : ∀ a b : Fin 6, a ≠ b → M.Indep {(e a).1, (e b).1})
    (htri : ∀ t : Finset (Fin 6), t.card = 3 → (¬ M.Indep (t.image fun j => (e j).1) ↔ t ∈ k4Triangles))
    (i : Fin 6) (x : α) (hxH : x ∉ H)
    (hK' : IsK4Matroid M (insert x (H.erase (e i).1))) :
    M.rank {x, (e i).1} = 1 ∨
      ∀ k : Fin 3, k ≠ k4PairIdx i → x ∈ M.closure ((k4Pair k).image fun j => (e j).1) := by
  let H' := insert x (H.erase (e i).1)
  let f : Fin 6 → α := fun j => if j = i then x else (e j).1
  have hfinj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact ha.trans hb.symm
    · simp only [ha, hb, ite_true, ite_false] at hab; exact absurd (hab ▸ (e b).2) hxH
    · simp only [ha, hb, ite_true, ite_false] at hab; exact absurd (hab.symm ▸ (e a).2) hxH
    · simp only [ha, hb, ite_false] at hab; exact e.injective (Subtype.ext hab)
  have hfmem : ∀ j : Fin 6, f j ∈ H' := fun j => by
    dsimp only [f, H']; by_cases hj : j = i
    · simp [hj]
    · simp only [hj, ite_false]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hj (e.injective (Subtype.ext h)), (e j).2⟩)
  -- `H'` induces `K_4`, so transferring via `e' : Fin 6 ≃ H'` gives a bijection `σ : Fin 6 ≃ Fin 6`!
  obtain ⟨e', hpar', htri'⟩ := hK'
  have hH'card : Fintype.card {y : α // y ∈ H'} = 6 :=
    (Fintype.card_congr e').symm.trans (Fintype.card_fin 6)
  let g : Fin 6 ≃ {y : α // y ∈ H'} := Equiv.ofBijective (fun j => ⟨f j, hfmem j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hfinj (congrArg Subtype.val h), by simp [hH'card]⟩)
  let σ : Fin 6 ≃ Fin 6 := e'.trans g.symm
  let T' : Finset (Finset (Fin 6)) := k4Triangles.image (Finset.image σ)
  have hT'_iff : ∀ t : Finset (Fin 6), t.card = 3 → (¬ M.Indep (t.image f) ↔ t ∈ T') := fun t htc => by
    have h1 := htri' (t.image σ.symm) (by rw [Finset.card_image_of_injective _ σ.symm.injective, htc])
    have himg : ((t.image σ.symm).image fun j => (e' j).1) = t.image f := by
      rw [Finset.image_image]; refine Finset.image_congr fun j _ => ?_
      change (e' (e'.symm (g j))).1 = f j; simp [g]
    rw [himg] at h1
    rw [h1]
    simp only [T', Finset.mem_image]
    constructor
    · intro hm; exact ⟨t.image σ.symm, hm, by rw [Finset.image_image]; simp [Function.comp_def]⟩
    · rintro ⟨s, hs, rfl⟩; rw [Finset.image_image]; simpa [Function.comp_def] using hs
  have hT'_card : T'.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg (Finset.image σ.symm) h
      rw [Finset.image_image, Finset.image_image] at this
      simpa [Function.comp_def] using this)]
    exact k4Triangles_card
  have hT'_3 : ∀ t ∈ T', t.card = 3 := fun t ht => by
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rw [Finset.card_image_of_injective _ σ.injective]; exact k4_tri_card3 s hs
  have hT'_deg : ∀ a : Fin 6, (T'.filter (a ∈ ·)).card = 2 := fun a => by
    have hbij : (T'.filter (a ∈ ·)).card = (k4Triangles.filter (σ.symm a ∈ ·)).card :=
      Finset.card_bij (fun t _ => t.image σ.symm)
        (fun t ht => by
          rcases Finset.mem_filter.mp ht with ⟨htT, ha⟩
          rcases Finset.mem_image.mp htT with ⟨s, hs, rfl⟩
          rw [Finset.image_image, show (σ.symm ∘ σ) = id from funext σ.symm_apply_apply, Finset.image_id]
          refine Finset.mem_filter.mpr ⟨hs, ?_⟩
          rcases Finset.mem_image.mp ha with ⟨b, hb, hba⟩
          rw [← hba, σ.symm_apply_apply]; exact hb)
        (fun t₁ _ t₂ _ heq => by
          have := congrArg (Finset.image σ) heq
          rw [Finset.image_image, Finset.image_image] at this
          simpa [Function.comp_def] using this)
        (fun s hs => by
          rcases Finset.mem_filter.mp hs with ⟨hsK, hsa⟩
          refine ⟨s.image σ, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hsK,
            Finset.mem_image.mpr ⟨σ.symm a, hsa, σ.apply_symm_apply a⟩⟩, ?_⟩
          rw [Finset.image_image]; simp [Function.comp_def])
    rw [hbij]; exact k4_tri_deg_two (σ.symm a)
  have hT'_ov : ∀ t₁ ∈ T', ∀ t₂ ∈ T', t₁ ≠ t₂ → (t₁ ∩ t₂).card ≤ 1 := fun t₁ ht₁ t₂ ht₂ hne => by
    rcases Finset.mem_image.mp ht₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp ht₂ with ⟨s₂, hs₂, rfl⟩
    have hsne : s₁ ≠ s₂ := fun h => hne (by rw [h])
    rw [← Finset.image_inter _ _ σ.injective, Finset.card_image_of_injective _ σ.injective]
    exact k4_tri_ov1 s₁ hs₁ s₂ hs₂ hsne
  have hT'_surv : ∀ t ∈ k4Triangles, i ∉ t → t ∈ T' := fun t ht hit => by
    have htc : t.card = 3 := k4_tri_card3 t ht
    rw [← hT'_iff t htc]
    have himg : t.image f = t.image (fun j => (e j).1) :=
      Finset.image_congr fun j hj => by
        dsimp only [f]; split_ifs with hji
        · exact absurd (hji ▸ Finset.mem_coe.mp hj) hit
        · rfl
    rw [himg]; exact (htri t htc).mpr ht
  rcases k4_completion_fin6 i T' hT'_card hT'_3 hT'_deg hT'_ov hT'_surv with hEq | hOpp
  · -- `T' = k4Triangles`, so `x` lies on the two old triangles through `e i` ⇒ `x ∈ cl({e i})`!
    left
    obtain ⟨a, b, c, d, hab, hcd, hia, hib, hic, hid, ht1, ht2, hnot3, hc3⟩ := k4_two_tris_indep_witness i
    have hdep1 : ¬ M.Indep {x, (e a).1, (e b).1} := by
      have h1 := (hT'_iff {i, a, b} (by rw [Finset.card_insert_of_notMem (by simp [hia, hib]), Finset.card_pair hab])).mpr (hEq ▸ ht1)
      have himg : ({i, a, b} : Finset (Fin 6)).image f = {x, (e a).1, (e b).1} := by
        simp [f, hia.symm, hib.symm]
      rwa [himg] at h1
    have hdep2 : ¬ M.Indep {x, (e c).1, (e d).1} := by
      have h2 := (hT'_iff {i, c, d} (by rw [Finset.card_insert_of_notMem (by simp [hic, hid]), Finset.card_pair hcd])).mpr (hEq ▸ ht2)
      have himg : ({i, c, d} : Finset (Fin 6)).image f = {x, (e c).1, (e d).1} := by
        simp [f, hic.symm, hid.symm]
      rwa [himg] at h2
    have hind_ab : M.Indep {(e a).1, (e b).1} := hpar a b hab
    have hind_cd : M.Indep {(e c).1, (e d).1} := hpar c d hcd
    have hx_cl1 : x ∈ M.closure {(e a).1, (e b).1} :=
      (M.mem_closure_iff_of_indep hind_ab (fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> [exact hxH (h ▸ (e a).2); exact hxH (h ▸ (e b).2)])).mpr hdep1
    have hx_cl2 : x ∈ M.closure {(e c).1, (e d).1} :=
      (M.mem_closure_iff_of_indep hind_cd (fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> [exact hxH (h ▸ (e c).2); exact hxH (h ▸ (e d).2)])).mpr hdep2
    have ht1_dep : ¬ M.Indep {(e i).1, (e a).1, (e b).1} := by
      have := (htri {i, a, b} (by rw [Finset.card_insert_of_notMem (by simp [hia, hib]), Finset.card_pair hab])).mpr ht1
      simpa using this
    have ht2_dep : ¬ M.Indep {(e i).1, (e c).1, (e d).1} := by
      have := (htri {i, c, d} (by rw [Finset.card_insert_of_notMem (by simp [hic, hid]), Finset.card_pair hcd])).mpr ht2
      simpa using this
    have hcl1_eq : M.closure {(e a).1, (e b).1} = M.closure {(e i).1, (e a).1} := by
      have hia_ind : M.Indep {(e i).1, (e a).1} := hpar i a hia
      have hb_not : (e b).1 ∉ ({(e i).1, (e a).1} : Finset α) := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hib (e.injective (Subtype.ext h)).symm
        · exact hab (e.injective (Subtype.ext h)).symm
      have hb_cl : (e b).1 ∈ M.closure {(e i).1, (e a).1} := by
        rw [M.mem_closure_iff_of_indep hia_ind hb_not]
        have hEqS : insert (e b).1 ({(e i).1, (e a).1} : Finset α) = {(e i).1, (e a).1, (e b).1} := by
          rw [Finset.insert_comm (e b).1 (e i).1, Finset.pair_comm (e b).1 (e a).1]
        rwa [hEqS]
      have hsub : ({(e a).1, (e b).1} : Finset α) ⊆ M.closure {(e i).1, (e a).1} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact M.subset_closure _ (by simp)
        · exact hb_cl
      have hcard_ab : ({(e a).1, (e b).1} : Finset α).card = M.rank {(e i).1, (e a).1} := by
        rw [M.rank_eq_card_iff_indep.mpr hia_ind, Finset.card_pair (fun h => hab (e.injective (Subtype.ext h))),
            Finset.card_pair (fun h => hia (e.injective (Subtype.ext h)))]
      exact M.closure_eq_of_indep_subset_closure hind_ab hsub hcard_ab
    have hcl2_eq : M.closure {(e c).1, (e d).1} = M.closure {(e i).1, (e c).1} := by
      have hic_ind : M.Indep {(e i).1, (e c).1} := hpar i c hic
      have hd_not : (e d).1 ∉ ({(e i).1, (e c).1} : Finset α) := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hid (e.injective (Subtype.ext h)).symm
        · exact hcd (e.injective (Subtype.ext h)).symm
      have hd_cl : (e d).1 ∈ M.closure {(e i).1, (e c).1} := by
        rw [M.mem_closure_iff_of_indep hic_ind hd_not]
        have hEqS : insert (e d).1 ({(e i).1, (e c).1} : Finset α) = {(e i).1, (e c).1, (e d).1} := by
          rw [Finset.insert_comm (e d).1 (e i).1, Finset.pair_comm (e d).1 (e c).1]
        rwa [hEqS]
      have hsub : ({(e c).1, (e d).1} : Finset α) ⊆ M.closure {(e i).1, (e c).1} := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact M.subset_closure _ (by simp)
        · exact hd_cl
      have hcard_cd : ({(e c).1, (e d).1} : Finset α).card = M.rank {(e i).1, (e c).1} := by
        rw [M.rank_eq_card_iff_indep.mpr hic_ind, Finset.card_pair (fun h => hcd (e.injective (Subtype.ext h))),
            Finset.card_pair (fun h => hic (e.injective (Subtype.ext h)))]
      exact M.closure_eq_of_indep_subset_closure hind_cd hsub hcard_cd
    have hind3 : M.Indep {(e i).1, (e a).1, (e c).1} := by
      have h3 := (htri {i, a, c} hc3)
      have h3' : M.Indep (({i, a, c} : Finset (Fin 6)).image fun j => (e j).1) := not_not.mp fun hn => hnot3 (h3.mp hn)
      simpa using h3'
    have hac : a ≠ c := fun h => by
      subst h
      have h2 : ({i, a, a} : Finset (Fin 6)) = {i, a} := by ext z; simp
      rw [h2, Finset.card_pair hia] at hc3; omega
    have hint_eq : ({(e i).1, (e a).1} : Finset α) ∩ {(e i).1, (e c).1} = {(e i).1} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1 | h1, h2 | h2⟩
        · exact h1
        · exact h1
        · exact (hia (e.injective (Subtype.ext (h1.symm.trans h2))).symm).elim
        · exact (hac (e.injective (Subtype.ext (h1.symm.trans h2)))).elim
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
    have hsub1 : ({(e i).1, (e a).1} : Finset α) ⊆ {(e i).1, (e a).1, (e c).1} := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsub2 : ({(e i).1, (e c).1} : Finset α) ⊆ {(e i).1, (e a).1, (e c).1} := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hci := closure_inter_of_indep M hind3 hsub1 hsub2
    rw [hint_eq] at hci
    have hx_in_cl : x ∈ M.closure {(e i).1} := hci ▸ Finset.mem_inter.mpr ⟨hcl1_eq ▸ hx_cl1, hcl2_eq ▸ hx_cl2⟩
    have h1 : M.rank {(e i).1} = 1 := by
      have hi_ind : M.Indep {(e i).1} := M.indep_subset (by simp) hind3
      rw [M.rank_eq_card_iff_indep.mpr hi_ind, Finset.card_singleton]
    apply le_antisymm
    · calc M.rank {x, (e i).1} ≤ M.rank (M.closure {(e i).1}) :=
            M.rank_mono (Finset.insert_subset hx_in_cl (M.subset_closure _))
        _ = M.rank {(e i).1} := M.rank_closure _
        _ = 1 := h1
    · calc 1 = M.rank {(e i).1} := h1.symm
        _ ≤ M.rank {x, (e i).1} := M.rank_mono (by simp)
  · -- `insert i (k4Pair k) ∈ T'` for both `k ≠ k4PairIdx i` ⇒ `x ∈ M.closure (P k)`!
    right
    intro k hk
    have hm := hOpp k hk
    have hi_not : i ∉ k4Pair k := k4_not_mem_other_pair i k hk
    have hpc : (k4Pair k).card = 2 := by fin_cases k <;> decide
    have h3c : (insert i (k4Pair k)).card = 3 := by rw [Finset.card_insert_of_notMem hi_not, hpc]
    have hdep := (hT'_iff (insert i (k4Pair k)) h3c).mpr hm
    have himg : (insert i (k4Pair k)).image f = insert x ((k4Pair k).image fun j => (e j).1) := by
      rw [Finset.image_insert]
      congr 1
      · simp [f]
      · exact Finset.image_congr fun j hj => by
          dsimp only [f]; split_ifs with hji
          · exact absurd (hji ▸ Finset.mem_coe.mp hj) hi_not
          · rfl
    rw [himg] at hdep
    have hp_ind : M.Indep ((k4Pair k).image fun j => (e j).1) := by
      fin_cases k
      · simpa [k4Pair] using hpar 0 1 (by decide)
      · simpa [k4Pair] using hpar 2 3 (by decide)
      · simpa [k4Pair] using hpar 4 5 (by decide)
    have hx_not_p : x ∉ (k4Pair k).image (fun j => (e j).1) := fun h => by
      rcases Finset.mem_image.mp h with ⟨j, _, hjx⟩; exact hxH (hjx ▸ (e j).2)
    exact (M.mem_closure_iff_of_indep hp_ind hx_not_p).mpr hdep

/-- Helper on `K_4`: any subset `S ⊆ Fin 6` of rank `≤ 2` has cardinality `≤ 3`. -/
lemma k4_rank_le_two_card_le_three (M : FinMatroid α) (H : Finset α)
    (e : Fin 6 ≃ {y : α // y ∈ H})
    (htri : ∀ t : Finset (Fin 6), t.card = 3 → (¬ M.Indep (t.image fun j => (e j).1) ↔ t ∈ k4Triangles))
    (S : Finset (Fin 6)) (hr : M.rank (S.image fun j => (e j).1) ≤ 2) :
    S.card ≤ 3 := by
  by_contra hgt
  have hge4 : 4 ≤ S.card := by omega
  obtain ⟨t, htS, htc, htnot⟩ := k4_card4_has_indep_triple S hge4
  have hind : M.Indep (t.image fun j => (e j).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
  have h3le : 3 ≤ M.rank (S.image fun j => (e j).1) := by
    calc 3 = (t.image fun j => (e j).1).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), htc]
      _ ≤ M.rank (S.image fun j => (e j).1) := M.card_le_rank (Finset.image_subset_image htS) hind
  omega

/-- Helper on `K_4`: the intersection of two distinct opposite-pair lines `L_{k₁} ∩ L_{k₂}` has rank `≤ 1`. -/
lemma k4_opp_lines_inter_rank_le_one (M : FinMatroid α) (H : Finset α)
    (e : Fin 6 ≃ {y : α // y ∈ H})
    (hpar : ∀ a b : Fin 6, a ≠ b → M.Indep {(e a).1, (e b).1})
    (htri : ∀ t : Finset (Fin 6), t.card = 3 → (¬ M.Indep (t.image fun j => (e j).1) ↔ t ∈ k4Triangles))
    (k₁ k₂ : Fin 3) (hne : k₁ ≠ k₂) :
    M.rank (M.closure ((k4Pair k₁).image fun j => (e j).1) ∩ M.closure ((k4Pair k₂).image fun j => (e j).1)) ≤ 1 := by
  let L₁ := M.closure ((k4Pair k₁).image fun j => (e j).1)
  let L₂ := M.closure ((k4Pair k₂).image fun j => (e j).1)
  have hr1 : M.rank L₁ = 2 := by
    rw [M.rank_closure]
    have hi : M.Indep ((k4Pair k₁).image fun j => (e j).1) := by
      fin_cases k₁
      · simpa [k4Pair] using hpar 0 1 (by decide)
      · simpa [k4Pair] using hpar 2 3 (by decide)
      · simpa [k4Pair] using hpar 4 5 (by decide)
    rw [M.rank_eq_card_iff_indep.mpr hi, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
    fin_cases k₁ <;> decide
  have hr2 : M.rank L₂ = 2 := by
    rw [M.rank_closure]
    have hi : M.Indep ((k4Pair k₂).image fun j => (e j).1) := by
      fin_cases k₂
      · simpa [k4Pair] using hpar 0 1 (by decide)
      · simpa [k4Pair] using hpar 2 3 (by decide)
      · simpa [k4Pair] using hpar 4 5 (by decide)
    rw [M.rank_eq_card_iff_indep.mpr hi, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
    fin_cases k₂ <;> decide
  have hge3 : 3 ≤ M.rank (L₁ ∪ L₂) := by
    obtain ⟨t, htU, htc, htnot⟩ := k4_two_pairs_has_indep_triple k₁ k₂ hne
    have hind : M.Indep (t.image fun j => (e j).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
    have hsub : (t.image fun j => (e j).1) ⊆ L₁ ∪ L₂ := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩
      rcases Finset.mem_union.mp (htU hj) with h1 | h2
      · exact Finset.mem_union_left _ (M.subset_closure _ (Finset.mem_image_of_mem _ h1))
      · exact Finset.mem_union_right _ (M.subset_closure _ (Finset.mem_image_of_mem _ h2))
    calc 3 = (t.image fun j => (e j).1).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), htc]
      _ ≤ M.rank (L₁ ∪ L₂) := M.card_le_rank hsub hind
  have hsub := M.rank_submodular L₁ L₂
  change M.rank (L₁ ∩ L₂) ≤ 1
  omega

/-- Helper: adding one nonloop to 5 points of `K_4` splits into two bases of a rank-3 matroid! -/
lemma k4_swap_splits_two_bases (M : FinMatroid α) (H : Finset α)
    (e : Fin 6 ≃ {y : α // y ∈ H})
    (hpar : ∀ a b : Fin 6, a ≠ b → M.Indep {(e a).1, (e b).1})
    (htri : ∀ t : Finset (Fin 6), t.card = 3 → (¬ M.Indep (t.image fun j => (e j).1) ↔ t ∈ k4Triangles))
    (hrank : M.rank Finset.univ = 3)
    (i : Fin 6) (x : α) (hxH : x ∉ H) (hx_ind : M.Indep {x}) :
    HasTwoBasePartition (matroidRestrict M (insert x (H.erase (e i).1))) := by
  let H' := insert x (H.erase (e i).1)
  have hHcard : H.card = 6 := by rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 6)
  have hH'card : H'.card = 6 := by
    rw [Finset.card_insert_of_notMem (fun h => hxH (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem (e i).2, hHcard]
  have h5_rank3 : ∀ S : Finset (Fin 6), 4 ≤ S.card → M.rank (S.image fun j => (e j).1) = 3 := by
    intro S hS4
    apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hrank))
    obtain ⟨t, htS, htc, htnot⟩ := k4_card4_has_indep_triple S hS4
    have hind : M.Indep (t.image fun j => (e j).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
    calc 3 = (t.image fun j => (e j).1).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), htc]
      _ ≤ M.rank (S.image fun j => (e j).1) := M.card_le_rank (Finset.image_subset_image htS) hind
  have hH'_rank : (matroidRestrict M H').rank Finset.univ = 3 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {y : α // y ∈ H'}).image Subtype.val = H' by ext y; simp]
    apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hrank))
    have hsub : ((Finset.univ.erase i).image fun j => (e j).1) ⊆ H' := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (e.injective (Subtype.ext h)), (e j).2⟩)
    rw [← h5_rank3 (Finset.univ.erase i) (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)]
    exact M.rank_mono hsub
  rw [two_bases_partition_iff _ (by rw [Fintype.card_coe, hH'card, hH'_rank])]
  intro X
  rw [matroidRestrict_rank]
  let Y := X.image Subtype.val
  have hYc : Y.card = X.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hYH' : Y ⊆ H' := fun y hy => by rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact a.2
  rw [← hYc]
  change Y.card ≤ 2 * M.rank Y
  -- Let `Y₀ = Y \ {x} ⊆ H \ {e i}`; `|Y₀| ≥ |Y| - 1`!
  let Y₀ := Y.erase x
  let S₀ : Finset (Fin 6) := Finset.univ.filter fun j => (e j).1 ∈ Y₀
  have hS0img : S₀.image (fun j => (e j).1) = Y₀ := by
    ext y; simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hy
      have hyH : y ∈ H := by
        have := hYH' (Finset.mem_of_mem_erase hy)
        exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp this).resolve_left (Finset.mem_erase.mp hy).1)
      exact ⟨e.symm ⟨y, hyH⟩, by simpa using hy, by simp⟩
  have hS0c : S₀.card = Y₀.card := by
    rw [← hS0img, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
  have hY0_le : Y.card ≤ Y₀.card + 1 := by
    by_cases hxY : x ∈ Y
    · dsimp only [Y₀]; rw [Finset.card_erase_of_mem hxY]; have := Finset.card_pos.mpr ⟨x, hxY⟩; omega
    · dsimp only [Y₀]; rw [Finset.erase_eq_of_notMem hxY]; omega
  have hYle6 : Y.card ≤ 6 := by calc Y.card ≤ H'.card := Finset.card_le_card hYH'
    _ = 6 := hH'card
  change Y.card ≤ 2 * M.rank Y
  by_cases hc0 : Y.card = 0
  · omega
  · by_cases hc2 : Y.card ≤ 2
    · obtain ⟨y, hyY⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
      have hy_ind : M.Indep {y} := by
        rcases Finset.mem_insert.mp (hYH' hyY) with rfl | hyE
        · exact hx_ind
        · let j := e.symm ⟨y, Finset.mem_of_mem_erase hyE⟩
          let j' : Fin 6 := k4Mate j
          have hjne : j ≠ j' := by intro h; have := congrArg Fin.val h; dsimp only [j', k4Mate] at this; split_ifs at this <;> omega
          have hpair := hpar j j' hjne
          have hyj : (e j).1 = y := by simp [j]
          exact M.indep_subset (by simp [hyj]) hpair
      have h1 : 1 ≤ M.rank Y := by
        calc 1 = ({y} : Finset α).card := (Finset.card_singleton y).symm
          _ ≤ M.rank Y := M.card_le_rank (Finset.singleton_subset_iff.mpr hyY) hy_ind
      omega
    · by_cases hc4 : Y.card ≤ 4
      · have hS0ge2 : 2 ≤ S₀.card := by omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
        have h2 : 2 ≤ M.rank Y := by
          calc 2 = ({(e a).1, (e b).1} : Finset α).card := (Finset.card_pair (fun h => hab (e.injective (Subtype.ext h)))).symm
            _ ≤ M.rank Y := M.card_le_rank (by
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
                · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).2
                · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_of_mem_erase (Finset.mem_filter.mp hb).2) (hpar a b hab)
        omega
      · have hS0ge4 : 4 ≤ S₀.card := by omega
        have h3 : 3 ≤ M.rank Y := by
          rw [← h5_rank3 S₀ hS0ge4, hS0img]
          exact M.rank_mono (Finset.erase_subset x Y)
        omega

/-- **Astra #117 Theorem 4.1 (Ranks `≤ 3`):**
Every finite matroid of rank `≤ 3` partitioning into 3 bases admits a basis with good complement. -/
theorem rank_le_three_removable_basis (M : FinMatroid α)
    (hrank : M.rank Finset.univ ≤ 3) (hsplit : HasThreeBasePartition M) :
    HasGoodBasisComplement M := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩ := hsplit
  have h2_of : ∀ (A B C : Finset α), M.IsBasis A Finset.univ → M.IsBasis B Finset.univ → M.IsBasis C Finset.univ →
      Disjoint A B → Disjoint A C → Disjoint B C → A ∪ B ∪ C = Finset.univ →
      HasTwoBasePartition (matroidRestrict M (Finset.univ \ A)) ∧
      Fintype.card {x : α // x ∈ Finset.univ \ A} = 2 * M.rank Finset.univ ∧
      (matroidRestrict M (Finset.univ \ A)).rank Finset.univ = M.rank Finset.univ := by
    intro A B C hA hB hC hab hac hbc hABC
    have h2b := hasTwoBasePartition_of_remove_basis M hB hC hab hac hbc hABC
    have hAc := (M.isBasis_iff_card_eq_rank hA.1 hA.2.1).mp hA
    have hcardR : Fintype.card {x : α // x ∈ Finset.univ \ A} = 2 * M.rank Finset.univ := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard_tot, hAc]; omega
    have hrR : (matroidRestrict M (Finset.univ \ A)).rank Finset.univ = M.rank Finset.univ := by
      rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ Finset.univ \ A}).image Subtype.val = Finset.univ \ A by ext x; simp]
      apply le_antisymm (M.rank_mono (Finset.subset_univ _))
      have hBsub : B ⊆ Finset.univ \ A := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => Finset.disjoint_left.mp hab h hx⟩
      calc M.rank Finset.univ = B.card := ((M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB).symm
        _ ≤ M.rank (Finset.univ \ A) := M.card_le_rank hBsub hB.2.1
    exact ⟨h2b, hcardR, hrR⟩
  have hr_cases : M.rank Finset.univ = 0 ∨ M.rank Finset.univ = 1 ∨ M.rank Finset.univ = 2 ∨ M.rank Finset.univ = 3 := by omega
  rcases hr_cases with hr0 | hr1 | hr2 | hr3
  · obtain ⟨_, hcardR, _⟩ := h2_of B₀ B₁ B₂ hB₀ hB₁ hB₂ hd01 hd02 hd12 hu
    rw [hr0] at hcardR
    exact ⟨B₀, hB₀, isGoodMatroid_of_rank_zero _ (by convert hcardR)⟩
  · obtain ⟨h2b, hcardR, hrR⟩ := h2_of B₀ B₁ B₂ hB₀ hB₁ hB₂ hd01 hd02 hd12 hu
    rw [hr1] at hcardR hrR
    exact ⟨B₀, hB₀, isGoodMatroid_of_rank_one _ (by convert hcardR) hrR h2b⟩
  · obtain ⟨h2b, hcardR, hrR⟩ := h2_of B₀ B₁ B₂ hB₀ hB₁ hB₂ hd01 hd02 hd12 hu
    rw [hr2] at hcardR hrR
    exact ⟨B₀, hB₀, isGoodMatroid_of_rank_two _ (by convert hcardR) hrR h2b⟩
  · -- **Rank 3:**
    by_contra hno_good
    have hbad_all : ∀ B : Finset α, M.IsBasis B Finset.univ →
        HasTwoBasePartition (matroidRestrict M (Finset.univ \ B)) →
        ¬ IsGoodMatroid (matroidRestrict M (Finset.univ \ B)) :=
      fun B hB _ hgood => hno_good ⟨B, hB, hgood⟩
    -- Every singleton is independent (covered by `B₀ ∪ B₁ ∪ B₂`).
    have hno_loop : ∀ x : α, M.Indep {x} := fun x => by
      rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · exact M.indep_subset (Finset.singleton_subset_iff.mpr h0) hB₀.2.1
        · exact M.indep_subset (Finset.singleton_subset_iff.mpr h1) hB₁.2.1
      · exact M.indep_subset (Finset.singleton_subset_iff.mpr h2) hB₂.2.1
    -- `M` is simple: if `{a, b}` is dependent, `a, b` lie in distinct bases of `{B₀, B₁, B₂}`;
    -- remove the 3rd basis so `{a, b}` lies in the residual, contradicting `IsK4Matroid`!
    have hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b} := by
      intro a b hab
      by_contra hdep
      have hnot_same : ∀ C : Finset α, M.IsBasis C Finset.univ → ¬ (a ∈ C ∧ b ∈ C) := fun C hC ⟨ha, hb⟩ =>
        hdep (M.indep_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) hC.2.1)
      have hex_rem : ∃ R : Finset α, M.IsBasis R Finset.univ ∧
          HasTwoBasePartition (matroidRestrict M (Finset.univ \ R)) ∧
          (Finset.univ \ R).card = 6 ∧ M.rank (Finset.univ \ R) = 3 ∧
          a ∈ Finset.univ \ R ∧ b ∈ Finset.univ \ R := by
        have hcase : (a ∉ B₀ ∧ b ∉ B₀) ∨ (a ∉ B₁ ∧ b ∉ B₁) ∨ (a ∉ B₂ ∧ b ∉ B₂) := by
          have ha_in := Finset.mem_union.mp (hu ▸ Finset.mem_univ a)
          have hb_in := Finset.mem_union.mp (hu ▸ Finset.mem_univ b)
          by_cases ha0 : a ∈ B₀
          · have hb0 : b ∉ B₀ := fun h => hnot_same B₀ hB₀ ⟨ha0, h⟩
            have ha1 : a ∉ B₁ := fun h => Finset.disjoint_left.mp hd01 ha0 h
            have ha2 : a ∉ B₂ := fun h => Finset.disjoint_left.mp hd02 ha0 h
            rcases hb_in with hb01 | hb2
            · exact Or.inr (Or.inr ⟨ha2, fun h => Finset.disjoint_left.mp hd12 ((Finset.mem_union.mp hb01).resolve_left hb0) h⟩)
            · exact Or.inr (Or.inl ⟨ha1, fun h => Finset.disjoint_left.mp hd12 h hb2⟩)
          · by_cases hb0 : b ∈ B₀
            · have hb1 : b ∉ B₁ := fun h => Finset.disjoint_left.mp hd01 hb0 h
              have hb2 : b ∉ B₂ := fun h => Finset.disjoint_left.mp hd02 hb0 h
              rcases ha_in with ha01 | ha2
              · exact Or.inr (Or.inr ⟨fun h => Finset.disjoint_left.mp hd12 ((Finset.mem_union.mp ha01).resolve_left ha0) h, hb2⟩)
              · exact Or.inr (Or.inl ⟨fun h => Finset.disjoint_left.mp hd12 h ha2, hb1⟩)
            · exact Or.inl ⟨ha0, hb0⟩
        rcases hcase with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain ⟨h2b, hcR, hrR⟩ := h2_of B₀ B₁ B₂ hB₀ hB₁ hB₂ hd01 hd02 hd12 hu
          rw [Fintype.card_coe] at hcR; rw [matroidRestrict_rank, show (Finset.univ : Finset {x // x ∈ Finset.univ \ B₀}).image Subtype.val = Finset.univ \ B₀ by ext x; simp] at hrR
          exact ⟨B₀, hB₀, h2b, by omega, by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
        · obtain ⟨h2b, hcR, hrR⟩ := h2_of B₁ B₀ B₂ hB₁ hB₀ hB₂ hd01.symm hd12 hd02 (by rw [Finset.union_comm B₁ B₀]; exact hu)
          rw [Fintype.card_coe] at hcR; rw [matroidRestrict_rank, show (Finset.univ : Finset {x // x ∈ Finset.univ \ B₁}).image Subtype.val = Finset.univ \ B₁ by ext x; simp] at hrR
          exact ⟨B₁, hB₁, h2b, by omega, by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
        · obtain ⟨h2b, hcR, hrR⟩ := h2_of B₂ B₀ B₁ hB₂ hB₀ hB₁ hd02.symm hd12.symm hd01 (by ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; have := Finset.mem_union.mp (hu ▸ Finset.mem_univ x); simp at this; tauto)
          rw [Fintype.card_coe] at hcR; rw [matroidRestrict_rank, show (Finset.univ : Finset {x // x ∈ Finset.univ \ B₂}).image Subtype.val = Finset.univ \ B₂ by ext x; simp] at hrR
          exact ⟨B₂, hB₂, h2b, by omega, by omega, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩⟩
      obtain ⟨R, hR, h2b, hcR, hrR, haR, hbR⟩ := hex_rem
      obtain ⟨e, hpar, _⟩ := bad_rank3_subset_is_k4 M (Finset.univ \ R) hcR hrR h2b (hbad_all R hR h2b)
      have hi_ne : e.symm ⟨a, haR⟩ ≠ e.symm ⟨b, hbR⟩ := fun h => hab (congrArg Subtype.val (e.symm.injective h))
      have hp := hpar (e.symm ⟨a, haR⟩) (e.symm ⟨b, hbR⟩) hi_ne
      simp only [Equiv.apply_symm_apply] at hp
      exact hdep hp
    -- Now `M` is simple, `H = univ \ B₀` induces `K_4`. Every `x ∈ B₀` has `|U_x| ≥ 3` ⇒ central!
    obtain ⟨h2b0, hcR0, hrR0⟩ := h2_of B₀ B₁ B₂ hB₀ hB₁ hB₂ hd01 hd02 hd12 hu
    let H := Finset.univ \ B₀
    have hHc : H.card = 6 := by dsimp only [H]; rw [Fintype.card_coe] at hcR0; omega
    have hHr : M.rank H = 3 := by
      rw [matroidRestrict_rank, show (Finset.univ : Finset {x // x ∈ H}).image Subtype.val = H by ext x; simp] at hrR0; omega
    obtain ⟨e, hpar, htri⟩ := bad_rank3_subset_is_k4 M H hHc hHr h2b0 (hbad_all B₀ hB₀ h2b0)
    have hB0_central : ∀ x ∈ B₀, ∀ k : Fin 3, x ∈ M.closure ((k4Pair k).image fun j => (e j).1) := by
      intro x hxB0
      have hxH : x ∉ H := fun h => (Finset.mem_sdiff.mp h).2 hxB0
      let U : Finset (Fin 6) := Finset.univ.filter fun j => (e j).1 ∉ M.closure (B₀.erase x)
      have hcl_le : (Finset.univ.filter fun j : Fin 6 => (e j).1 ∈ M.closure (B₀.erase x)).card ≤ 3 := by
        apply k4_rank_le_two_card_le_three M H e htri
        calc M.rank _ ≤ M.rank (M.closure (B₀.erase x)) := M.rank_mono (fun y hy => by
              rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2)
          _ = M.rank (B₀.erase x) := M.rank_closure _
          _ ≤ (B₀.erase x).card := M.rank_le_card _
          _ = 2 := by
              rw [Finset.card_erase_of_mem hxB0, (M.isBasis_iff_card_eq_rank hB₀.1 hB₀.2.1).mp hB₀, hr3]
      have hUge3 : 3 ≤ U.card := by
        have hsp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
          (p := fun j => (e j).1 ∈ M.closure (B₀.erase x))
        rw [Finset.card_univ, Fintype.card_fin] at hsp; dsimp only [U]; omega
      -- Every `j ∈ U` gives an admissible swap `B' = insert (e j) (B₀.erase x)` with `H' = insert x (H.erase (e j))`!
      have hU_opp : ∀ j ∈ U, ∀ k : Fin 3, k ≠ k4PairIdx j → x ∈ M.closure ((k4Pair k).image fun l => (e l).1) := by
        intro j hj
        have hnotcl : (e j).1 ∉ M.closure (B₀.erase x) := (Finset.mem_filter.mp hj).2
        have hej_notB0 : (e j).1 ∉ B₀ := (Finset.mem_sdiff.mp (e j).2).2
        have hB'_ind : M.Indep (insert (e j).1 (B₀.erase x)) := by
          by_contra hdep
          exact hnotcl ((M.mem_closure_iff_of_indep (M.indep_subset (Finset.erase_subset _ _) hB₀.2.1)
            (fun h => hej_notB0 (Finset.mem_of_mem_erase h))).mpr hdep)
        have hB'_card : (insert (e j).1 (B₀.erase x)).card = 3 := by
          rw [Finset.card_insert_of_notMem (fun h => hej_notB0 (Finset.mem_of_mem_erase h)),
              Finset.card_erase_of_mem hxB0, (M.isBasis_iff_card_eq_rank hB₀.1 hB₀.2.1).mp hB₀, hr3]
        let B' := insert (e j).1 (B₀.erase x)
        have hB'_bas : M.IsBasis B' Finset.univ :=
          (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hB'_ind).mpr (hB'_card.trans hr3.symm)
        have hcomp_eq : Finset.univ \ B' = insert x (H.erase (e j).1) := by
          ext y; simp only [B', H, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          constructor
          · intro ⟨hne_ej, hnot_er⟩
            by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨hne_ej, fun hyB0 => hnot_er hyx hyB0⟩
          · rintro (rfl | ⟨hne_ej, hynotB0⟩)
            · exact ⟨fun h => hej_notB0 (h ▸ hxB0), fun h _ => h rfl⟩
            · exact ⟨hne_ej, fun _ hyB0 => hynotB0 hyB0⟩
        have hsplit' := k4_swap_splits_two_bases M H e hpar htri hr3 j x hxH (hno_loop x)
        have hsplit_B' : HasTwoBasePartition (matroidRestrict M (Finset.univ \ B')) := hcomp_eq ▸ hsplit'
        have hbad' : ¬ IsGoodMatroid (matroidRestrict M (insert x (H.erase (e j).1))) :=
          hcomp_eq ▸ hbad_all B' hB'_bas hsplit_B'
        have hH'c : (insert x (H.erase (e j).1)).card = 6 := by
          rw [Finset.card_insert_of_notMem (fun h => hxH (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem (e j).2, hHc]
        have hH'r : M.rank (insert x (H.erase (e j).1)) = 3 := by
          apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr3))
          obtain ⟨t, htS, htc, htnot⟩ := k4_erase_has_indep_triple j
          have hind : M.Indep (t.image fun l => (e l).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
          calc 3 = (t.image fun l => (e l).1).card := by
                rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), htc]
            _ ≤ M.rank (insert x (H.erase (e j).1)) := M.card_le_rank (fun y hy => by
                rcases Finset.mem_image.mp hy with ⟨l, hl, rfl⟩
                exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (htS hl)).1 (e.injective (Subtype.ext h)), (e l).2⟩)) hind
        have hK' := bad_rank3_subset_is_k4 M (insert x (H.erase (e j).1)) hH'c hH'r hsplit' hbad'
        rcases k4_completion_lemma M H e hpar htri j x hxH hK' with hpar_x | hlines
        · exfalso
          have hne : x ≠ (e j).1 := fun h => hxH (h ▸ (e j).2)
          have h2 := M.rank_eq_card_iff_indep.mpr (hsimple x (e j).1 hne)
          rw [Finset.card_pair hne] at h2; omega
        · exact hlines
      -- Since `U.card ≥ 3`, `U` meets at least 2 distinct opposite pairs!
      obtain ⟨j₁, hj₁, j₂, hj₂, hne12⟩ := k4_card3_meets_two_pairs U hUge3
      intro k
      by_cases hk1 : k = k4PairIdx j₁
      · exact hU_opp j₂ hj₂ k (hk1 ▸ hne12)
      · exact hU_opp j₁ hj₁ k hk1
    -- All 3 elements of `B₀` lie in `L_0 ∩ L_1`, which has rank `≤ 1`, contradicting `M.rank B₀ = 3`!
    have hsub : B₀ ⊆ M.closure ((k4Pair 0).image fun j => (e j).1) ∩ M.closure ((k4Pair 1).image fun j => (e j).1) :=
      fun x hx => Finset.mem_inter.mpr ⟨hB0_central x hx 0, hB0_central x hx 1⟩
    have hle1 := k4_opp_lines_inter_rank_le_one M H e hpar htri 0 1 (by decide)
    have hge3 : 3 ≤ M.rank (M.closure ((k4Pair 0).image fun j => (e j).1) ∩ M.closure ((k4Pair 1).image fun j => (e j).1)) := by
      calc 3 = B₀.card := ((M.isBasis_iff_card_eq_rank hB₀.1 hB₀.2.1).mp hB₀).trans hr3 |>.symm
        _ ≤ _ := M.card_le_rank hsub hB₀.2.1
    omega

end RankLeThree

/-! ## Section 3: Astra #117 Finite Lemma 4.3 (Strict Bad Rank-4 Classification & Table 5.1) -/

section StrictRank4Computable

private def allLt (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && allLt k p

private lemma allLt_spec {n : Nat} {p : Nat → Bool} (h : allLt n p = true) :
    ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    simp only [allLt, Bool.and_eq_true] at h
    by_cases hkm : k = m
    · exact hkm ▸ h.1
    · exact ih h.2 k (by omega)

private def mask70All : Nat := 1180591620717411303423
private def quads8Packed : Nat := 3551498498038122031697698157733805622791398861258336735290341070538047583030573350144014275858581639908149622429538770434858294100991776065284339098912530039147615164175
private def triples8Packed : Nat := 638298388872266183367964047542516681541551745698365190879774899876160887979195061263411545913556710494265498075026846723912088964762375
private def qIdxPacked : Nat := 8871334999967727494313887718458418185124978607290128043874916402640257567378020344213653476407753672679149339744564759458193717435925808682310602803610173726721251533300443044145024542863014060804956374040110566664674517472109758776604448363148066236706807262076689777405875998511349807142194278876255774906825627278608978133321458687788658588414133782338396715990900329046910981749558301068379733473361715279487850408669165619546863664185291620267512387670597108219310493235009061173888679252856666224686250311269824882284117364981976995365354483696452332487722974867378709861674393432445750710283377856593321674310
private def tIdxPacked : Nat := 7097067999974181995451110174766734548175959801976733748232546446828943873633453806923835987016859447783212153796215174011296272985732643606165428210583525100502219259792878288464824635258246181378495245076959450837451400420400776717412591582455541599089897029912520902448661260651764108788371880375064100130577722110888183827289890266931487961025682841216286935783558520283499147045055408802951665665188265658478410602856442358351374732606819701344192027206965403894770044699830361897289889583791161717765138056333479422951761438772271158914020456974258410474407272237929641876870100316179192545038312854009733986360
private def starPacked : Nat := 8348486787817779558875727686305038065336666264126911876681838765386298117937063048208379765617478412483326668773359091518736450268102498874942528497030687559254629955604825557222583822891984177305150453640073016633503938756792699356691602065289301267561718950678898955530210388458384716243133983620282573705742792512479799471932703879832500450795818863631997411255964220682323648022445699016819451283971545278179265325247850501570642695602368799566222717983630516596889229855263676115011311135445581491516946844965283858248907612754578270794374467824761174919812023943706428577049837599008102066609399772370721538560839135992734076056051765451326948005142676697793666034776324540873728336075017202226741251574764653975806594876006202999962016199516320506999768701145959680612312777036978364485644669498829251065429667912054566631037337412308961372778061926269334098926876135826088966883676739762050675025246268120238902725638825348138934184239803001453982797059503057148946766464309562065976999169373344102149699769784175076268982070137944842157982479691057185873081479394836635718409687522141519912230174612766181301377573383976871160348754525032844579266273563923871102528389151
private def costarPacked : Nat := 317346395012137296787187946064626202300969688728169478274825874951014960654682419201415150616834811431659519758668996792021478887700978425528966148524075809513075656234160400367370426924117363648090635423073321800419073314878694714470602524707108840857186909258029540393471259706774372087489386704625141128893051138810872881759150218293614076874922994657994921993918075624211313247867830326444749609979910585028164952656281665641524468314243127944387697232767458562868709115051886821141083795208676716212145960318131037136724819891267271432659234627016487090881453119311617209405141403168471473138735802037587222252791721087375489825644948079378562973616285670348954435719765291750077606900954669184480393979354067206531307023398373482222756463612436420568807813609655124303523438036915128039958270348351894215234784391668224777703837828561065323464096585888425804416265238793978307620829630158483339401128456297208036167652329429941876408809790041940399871995518926655818700399642282304830212851778483991096907063201963331259238341226959374333381281436951726907523672882368820392318929551681037740173317631696272030040951546176862683606134242597791659811479644555706368
private def repMasksPacked : Nat := 1170013761793929033138928437621798755066122112935167770617510297259421631197457884865146194349268710109556682233842541885828777022992608657408
private def seedWitsPacked : Nat := 465843429178443170316868149711937865918973925418867982122130492238246164444579521007945079075562632713300543068636309626794560372894679950922094171932744371144192199981140441725822409699273011152271278648061285456501108370463936142380112523519969769294871171263856666044668669849080748981932237841208092050024624907333601091478006566946491558419295093452124685084703564728481332899399664375788688539249480112866777507338095124023216881669811654167652969041475511453208724396865258529186129788657086443280422728657821526448842083492861687434911389313882551030259981840045646819375966648564870141489633037969588789996822710639655371418276355354367866417198656139041803862615232466559839544610673614304876580332866213466759061343437071405037132025783927990946232565532361667631035059924001262356343989693959610204222404306243552637004065197468694855769983025435382149658686695675407753264442997688263417280343044298769438208
private def perms4Packed : Nat := 669236436005411928080145373044091295208890640391302853860
private def perms3Packed : Nat := 6746936868

private def splitMask70 : Nat := 1894192773432940032
private def spikeMask70 : Nat := 13983763232518705164
private def splitSw56Mask70 : Nat := 1894192769649219072
private def splitSw14Mask70 : Nat := 631371034008580609672
private def av0Mask70 : Nat := 1180591620683051565056
private def av2Mask70 : Nat := 1143734126216965292000
private def av6Mask70 : Nat := 79160521449945279351

private def quads8At (q : Nat) : Nat := (quads8Packed >>> (8 * q)) &&& 255
private def triples8At (t : Nat) : Nat := (triples8Packed >>> (8 * t)) &&& 255
private def qIdxAt (u : Nat) : Nat := (qIdxPacked >>> (8 * u)) &&& 255
private def tIdxAt (u : Nat) : Nat := (tIdxPacked >>> (8 * u)) &&& 255
private def star70At (t : Nat) : Nat := (starPacked >>> (70 * t)) &&& mask70All
private def costar70At (t : Nat) : Nat := (costarPacked >>> (70 * t)) &&& mask70All
private def repMaskAt (i : Nat) : Nat := (repMasksPacked >>> (70 * i)) &&& mask70All
private def seedWitAt (s : Nat) : Nat := (seedWitsPacked >>> (12 * s)) &&& 4095

private def perms4At (i : Nat) : Nat × Nat × Nat × Nat :=
  let v := (perms4Packed >>> (8 * i)) &&& 255
  (v &&& 3, (v >>> 2) &&& 3, (v >>> 4) &&& 3, (v >>> 6) &&& 3)

private def perms3At (i : Nat) : Nat × Nat × Nat :=
  let v := (perms3Packed >>> (6 * i)) &&& 63
  (v &&& 3, (v >>> 2) &&& 3, (v >>> 4) &&& 3)

private inductive CertTree where
  | contraT2 (t₁ t₂ : Nat)
  | contraC2 (z₁ z₂ : Nat)
  | contraTC (t z : Nat)
  | addC (t₁ t₂ : Nat) (next : CertTree)
  | addT (z₁ z₂ : Nat) (next : CertTree)
  | br (q₁ q₂ : Nat) (l r : CertTree)
  | leafS (p : Nat)
  | leafP (p : Nat)

private def repTreeFn : Nat → CertTree
  | 0 => (.br 20 40 (.br 20 26 (.contraT2 16 41) (.br 17 22 (.contraT2 9 41) (.contraC2 32 34))) (.br 3 22 (.br 3 42 (.contraT2 9 24) (.contraC2 48 50)) (.contraC2 48 50)))
  | 1 => (.br 20 40 (.br 20 26 (.contraT2 16 41) (.br 15 21 (.contraT2 7 41) (.contraC2 33 34))) (.br 1 21 (.br 15 26 (.contraT2 7 11) (.contraC2 34 50)) (.contraC2 49 50)))
  | 2 => (.br 20 40 (.br 20 26 (.contraT2 16 41) (.br 15 21 (.contraT2 7 41) (.contraC2 33 34))) (.br 1 21 (.br 1 41 (.contraT2 7 22) (.contraC2 49 50)) (.contraC2 49 50)))
  | 3 => (.br 20 40 (.br 20 26 (.contraT2 16 41) (.br 15 27 (.br 5 46 (.contraT2 11 26) (.contraC2 34 44)) (.contraC2 33 34))) (.br 1 41 (.br 35 46 (.contraT2 22 26) (.contraC2 19 50)) (.contraC2 49 50)))
  | 4 => (.br 20 40 (.br 20 26 (.contraT2 16 41) (.br 15 27 (.br 17 22 (.contraT2 9 41) (.contraC2 32 34)) (.contraC2 33 34))) (.br 1 41 (.br 3 22 (.br 17 26 (.contraT2 9 13) (.contraC2 34 50)) (.contraC2 48 50)) (.contraC2 49 50)))
  | 5 => (.br 20 40 (.br 20 26 (.contraT2 16 41) (.br 17 28 (.br 7 48 (.contraT2 13 28) (.br 40 42 (.contraT2 24 41) (.addT 14 42 (.leafP 5164936)))) (.contraC2 32 34))) (.br 3 42 (.br 37 48 (.contraT2 24 28) (.br 10 26 (.br 26 28 (.contraT2 13 16) (.addT 17 25 (.leafP 11616136))) (.contraC2 44 50))) (.contraC2 48 50)))
  | 6 => (.br 20 40 (.br 28 48 (.addC 41 49 (.br 27 47 (.contraTC 48 5) (.br 23 43 (.contraTC 44 5) (.addT 43 47 (.leafS 16433690))))) (.br 27 47 (.addC 41 48 (.br 23 43 (.contraTC 44 3) (.addT 42 47 (.leafS 11788826)))) (.addT 42 43 (.br 23 43 (.addC 41 44 (.leafS 7070252)) (.contraTC 1 47))))) (.br 28 48 (.br 27 47 (.addC 48 49 (.br 23 43 (.contraTC 44 0) (.addT 47 50 (.leafS 5206572)))) (.addT 43 50 (.br 23 43 (.addC 44 49 (.leafS 9925146)) (.contraTC 2 47)))) (.addT 42 50 (.br 27 47 (.br 23 43 (.addC 44 48 (.leafS 14570010)) (.contraTC 4 47)) (.contraTC 4 43)))))
  | _ => .contraT2 0 0

private def splitExtraTreeFn : Nat → CertTree
  | 0 => (.br 0 35 (.contraT2 21 39) (.contraC2 18 55))
  | 1 => (.br 1 35 (.contraTC 22 39) (.contraC2 18 55))
  | 2 => (.br 2 16 (.contraTC 8 39) (.contraC2 31 54))
  | 3 => (.br 3 10 (.contraT2 4 16) (.contraC2 39 50))
  | 4 => (.br 4 18 (.contraT2 10 39) (.contraC2 18 52))
  | 5 => (.br 5 35 (.contraTC 26 39) (.contraC2 18 55))
  | 6 => (.br 6 16 (.contraTC 12 39) (.contraC2 31 54))
  | 7 => (.br 7 10 (.contraT2 4 16) (.contraC2 39 44))
  | 8 => (.br 8 18 (.contraT2 14 39) (.contraC2 18 52))
  | 11 => (.br 9 11 (.contraT2 2 16) (.contraC2 38 39))
  | 13 => (.br 9 13 (.contraT2 3 33) (.contraC2 38 39))
  | 14 => (.br 10 14 (.contraT2 4 16) (.contraC2 37 39))
  | 15 => (.br 15 35 (.contraT2 36 39) (.contraC2 18 55))
  | 17 => (.br 16 17 (.contraT2 6 39) (.contraC2 31 32))
  | 19 => (.br 16 19 (.contraTC 8 39) (.contraC2 31 35))
  | 21 => (.br 20 21 (.contraT2 7 16) (.contraTC 39 27))
  | 22 => (.br 16 22 (.contraTC 8 39) (.contraC2 31 32))
  | 24 => (.br 20 24 (.contraT2 9 16) (.contraTC 39 27))
  | 25 => (.br 16 25 (.contraTC 12 39) (.contraC2 31 35))
  | 27 => (.br 26 27 (.contraT2 11 16) (.contraTC 39 23))
  | 28 => (.br 16 28 (.contraTC 12 39) (.contraC2 31 32))
  | 30 => (.br 26 30 (.contraT2 13 16) (.contraTC 39 23))
  | 32 => (.br 9 32 (.contraT2 15 16) (.contraC2 38 39))
  | 34 => (.br 12 34 (.contraT2 16 18) (.contraC2 36 39))
  | 36 => (.br 35 36 (.contraT2 21 39) (.contraC2 18 20))
  | 37 => (.br 35 37 (.contraT2 21 39) (.contraC2 18 19))
  | 39 => (.br 35 39 (.contraTC 22 39) (.contraC2 18 20))
  | 40 => (.br 35 40 (.contraTC 22 39) (.contraC2 18 19))
  | 43 => (.br 42 43 (.contraT2 23 33) (.contraTC 39 11))
  | 44 => (.br 42 44 (.contraT2 24 33) (.contraTC 39 11))
  | 45 => (.br 35 45 (.contraTC 26 39) (.contraC2 18 20))
  | 46 => (.br 35 46 (.contraTC 26 39) (.contraC2 18 19))
  | 49 => (.br 48 49 (.contraT2 27 33) (.contraTC 39 7))
  | 50 => (.br 48 50 (.contraT2 28 33) (.contraTC 39 7))
  | 52 => (.br 9 52 (.contraT2 30 33) (.contraC2 38 39))
  | 53 => (.br 10 53 (.contraT2 16 31) (.contraC2 37 39))
  | 55 => (.br 35 55 (.contraT2 36 39) (.contraC2 18 20))
  | 56 => (.br 35 56 (.contraT2 36 39) (.contraC2 18 19))
  | 58 => (.br 16 58 (.contraT2 37 39) (.contraC2 31 32))
  | 61 => (.br 20 61 (.contraT2 16 41) (.contraC2 29 39))
  | 62 => (.br 41 62 (.contraT2 39 42) (.contraC2 13 18))
  | 63 => (.br 20 63 (.contraT2 16 41) (.contraTC 39 27))
  | 64 => (.br 42 64 (.contraT2 33 43) (.contraTC 39 11))
  | 65 => (.br 26 65 (.contraT2 16 47) (.contraC2 25 39))
  | 66 => (.br 47 66 (.contraT2 39 48) (.contraC2 9 18))
  | 67 => (.br 26 67 (.contraT2 16 47) (.contraTC 39 23))
  | 68 => (.br 48 68 (.contraT2 33 49) (.contraTC 39 7))
  | 69 => (.br 31 69 (.contraT2 16 52) (.contraC2 21 39))
  | _ => .contraT2 0 0

private def spikeExtraTreeFn : Nat → CertTree
  | 0 => (.br 0 2 (.contraT2 0 9) (.contraC2 48 54))
  | 1 => (.br 1 2 (.contraT2 0 9) (.contraC2 13 51))
  | 4 => (.br 2 4 (.contraT2 0 9) (.contraC2 13 47))
  | 5 => (.br 5 46 (.contraTC 26 13) (.contraTC 9 44))
  | 6 => (.br 2 6 (.contraT2 3 23) (.contraC2 48 54))
  | 7 => (.br 3 7 (.contraT2 4 9) (.contraC2 48 53))
  | 8 => (.br 8 29 (.contraTC 14 27) (.contraTC 23 41))
  | 9 => (.br 2 9 (.contraT2 3 23) (.contraC2 13 51))
  | 10 => (.br 3 10 (.contraT2 4 9) (.contraC2 27 50))
  | 11 => (.br 11 21 (.contraT2 17 42) (.contraC2 13 49))
  | 13 => (.br 2 13 (.contraT2 3 23) (.contraC2 13 47))
  | 14 => (.br 3 14 (.contraT2 4 9) (.contraC2 27 46))
  | 15 => (.br 15 17 (.contraT2 6 9) (.contraC2 27 34))
  | 16 => (.br 2 16 (.contraT2 8 9) (.contraC2 48 54))
  | 18 => (.br 17 18 (.contraT2 6 9) (.contraC2 27 30))
  | 19 => (.br 2 19 (.contraT2 8 9) (.contraC2 13 51))
  | 23 => (.br 2 23 (.contraT2 8 9) (.contraC2 13 47))
  | 25 => (.br 25 29 (.contraTC 12 48) (.contraTC 42 24))
  | 26 => (.br 17 26 (.contraT2 9 13) (.contraC2 27 34))
  | 27 => (.br 21 27 (.contraT2 17 42) (.contraC2 27 33))
  | 28 => (.br 17 28 (.contraT2 9 13) (.contraC2 32 48))
  | 30 => (.br 17 30 (.contraT2 9 13) (.contraC2 27 30))
  | 31 => (.br 20 31 (.contraT2 9 16) (.contraC2 27 29))
  | 32 => (.br 21 32 (.contraT2 17 42) (.contraC2 13 28))
  | 34 => (.br 12 34 (.contraT2 9 18) (.contraC2 36 48))
  | 35 => (.br 35 36 (.contraT2 21 23) (.contraC2 13 20))
  | 37 => (.br 36 37 (.contraT2 21 23) (.contraC2 17 48))
  | 38 => (.br 36 38 (.contraT2 21 23) (.contraC2 13 16))
  | 40 => (.br 39 40 (.contraT2 22 23) (.contraC2 13 14))
  | 44 => (.br 3 44 (.contraT2 9 24) (.contraC2 27 46))
  | 45 => (.br 36 45 (.contraT2 23 27) (.contraC2 13 20))
  | 47 => (.br 46 47 (.contraTC 26 13) (.contraTC 42 8))
  | 48 => (.br 36 48 (.contraT2 23 27) (.contraC2 17 48))
  | 49 => (.br 36 49 (.contraT2 23 27) (.contraC2 13 16))
  | 50 => (.br 46 50 (.contraTC 28 48) (.contraTC 42 8))
  | 51 => (.br 39 51 (.contraT2 23 30) (.contraC2 13 14))
  | 53 => (.br 46 53 (.contraTC 31 13) (.contraTC 42 8))
  | 54 => (.br 12 54 (.contraT2 23 33) (.contraC2 36 48))
  | 55 => (.br 36 55 (.contraT2 23 37) (.contraC2 13 20))
  | 56 => (.br 17 56 (.contraT2 9 38) (.contraC2 27 34))
  | 58 => (.br 36 58 (.contraT2 23 37) (.contraC2 17 48))
  | 59 => (.br 36 59 (.contraT2 23 37) (.contraC2 13 16))
  | 60 => (.br 17 60 (.contraT2 9 38) (.contraC2 27 30))
  | 61 => (.br 39 61 (.contraT2 23 40) (.contraC2 13 14))
  | 64 => (.br 22 64 (.contraT2 9 43) (.contraC2 26 27))
  | 65 => (.br 46 65 (.contraTC 47 27) (.contraTC 23 10))
  | 66 => (.br 57 66 (.contraT2 42 48) (.contraC2 4 13))
  | 67 => (.br 46 67 (.contraTC 47 27) (.contraTC 42 8))
  | 68 => (.br 29 68 (.contraTC 50 13) (.contraTC 9 22))
  | 69 => (.br 52 69 (.contraT2 42 53) (.contraC2 6 13))
  | _ => .contraT2 0 0

private def quadMask (q : Fin 70) : Nat := quads8At q.val
private def tripleMask (t : Fin 56) : Nat := triples8At t.val
private def star70 (t : Fin 56) : Nat := star70At t.val
private def costar70 (t : Fin 56) : Nat := costar70At t.val

private def pop8 (u : Nat) : Nat :=
  (u % 2) + ((u / 2) % 2) + ((u / 4) % 2) + ((u / 8) % 2) +
  ((u / 16) % 2) + ((u / 32) % 2) + ((u / 64) % 2) + ((u / 128) % 2)

private def mask8ToFinset (u : Nat) : Finset (Fin 8) :=
  Finset.univ.filter fun i : Fin 8 => u.testBit i.val

private def quadFinset (q : Fin 70) : Finset (Fin 8) := mask8ToFinset (quadMask q)
private def tripleFinset (t : Fin 56) : Finset (Fin 8) := mask8ToFinset (tripleMask t)

private def maskOf8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat +
  16 * b4.toNat + 32 * b5.toNat + 64 * b6.toNat + 128 * b7.toNat

private def permApplyNat (p i : Nat) : Nat := (p >>> (3 * i)) &&& 7

private def packPerm8 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  a0 + (a1 <<< 3) + (a2 <<< 6) + (a3 <<< 9) + (a4 <<< 12) + (a5 <<< 15) + (a6 <<< 18) + (a7 <<< 21)

private def isValidPerm8 (p : Nat) : Bool :=
  allLt 8 fun j => !(allLt 8 fun i => permApplyNat p i != j)

private def permMask8 (p u : Nat) : Nat :=
  (if u.testBit 0 then 1 <<< permApplyNat p 0 else 0) |||
  (if u.testBit 1 then 1 <<< permApplyNat p 1 else 0) |||
  (if u.testBit 2 then 1 <<< permApplyNat p 2 else 0) |||
  (if u.testBit 3 then 1 <<< permApplyNat p 3 else 0) |||
  (if u.testBit 4 then 1 <<< permApplyNat p 4 else 0) |||
  (if u.testBit 5 then 1 <<< permApplyNat p 5 else 0) |||
  (if u.testBit 6 then 1 <<< permApplyNat p 6 else 0) |||
  (if u.testBit 7 then 1 <<< permApplyNat p 7 else 0)

private def permMask70Go (p m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := if m.testBit n then acc ||| (1 <<< qIdxAt (permMask8 p (quads8At n))) else acc
    permMask70Go p m n acc'

private def permMask70 (p m : Nat) : Nat := permMask70Go p m 70 0

private def hasTriMask (m t : Nat) : Bool :=
  let s := star70At t
  (m &&& s) == s

private def hasCotriMask (m z : Nat) : Bool :=
  let c := costar70At z
  (m &&& c) == c

private def verifyCert (allowLeaf : Bool) (m : Nat) : CertTree → Bool
  | .contraT2 t₁ t₂ =>
    t₁ < 56 && t₂ < 56 && t₁ != t₂ && hasTriMask m t₁ && hasTriMask m t₂ &&
    pop8 (triples8At t₁ &&& triples8At t₂) == 2
  | .contraC2 z₁ z₂ =>
    z₁ < 56 && z₂ < 56 && z₁ != z₂ && hasCotriMask m z₁ && hasCotriMask m z₂ &&
    pop8 (triples8At z₁ &&& triples8At z₂) == 2
  | .contraTC t z =>
    t < 56 && z < 56 && hasTriMask m t && hasCotriMask m z &&
    pop8 (triples8At t &&& triples8At z) == 1
  | .addC t₁ t₂ next =>
    t₁ < 56 && t₂ < 56 && hasTriMask m t₁ && hasTriMask m t₂ &&
    pop8 (triples8At t₁ &&& triples8At t₂) == 1 &&
    let z := tIdxAt (255 ^^^ (triples8At t₁ ||| triples8At t₂))
    z < 56 && verifyCert allowLeaf (m ||| costar70At z) next
  | .addT z₁ z₂ next =>
    z₁ < 56 && z₂ < 56 && hasCotriMask m z₁ && hasCotriMask m z₂ &&
    pop8 (triples8At z₁ &&& triples8At z₂) == 1 &&
    let t := tIdxAt (255 ^^^ (triples8At z₁ ||| triples8At z₂))
    t < 56 && verifyCert allowLeaf (m ||| star70At t) next
  | .br q₁ q₂ l r =>
    q₁ < 70 && q₂ < 70 && m.testBit q₁ && m.testBit q₂ &&
    pop8 (quads8At q₁ &&& quads8At q₂) == 3 &&
    let t := tIdxAt (quads8At q₁ &&& quads8At q₂)
    let z := tIdxAt (255 ^^^ (quads8At q₁ ||| quads8At q₂))
    t < 56 && z < 56 &&
    verifyCert allowLeaf (m ||| star70At t) l &&
    verifyCert allowLeaf (m ||| costar70At z) r
  | .leafS p => allowLeaf && isValidPerm8 p && m == permMask70 p splitMask70
  | .leafP p => allowLeaf && isValidPerm8 p && m == permMask70 p spikeMask70

private def trans4Mask (x : Nat) : Nat :=
  (1 <<< (0 + (x &&& 1))) |||
  (1 <<< (2 + ((x >>> 1) &&& 1))) |||
  (1 <<< (4 + ((x >>> 2) &&& 1))) |||
  (1 <<< (6 + ((x >>> 3) &&& 1)))

private def seedMask70Go (s : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let x := if s.testBit n then n else 15 ^^^ n
    let qi := qIdxAt (trans4Mask x)
    seedMask70Go s n (acc ||| (1 <<< qi))

private def seedMask70 (s : Nat) : Nat := seedMask70Go s 8 0

private def b4Perm (piIdx fl : Nat) : Nat :=
  let (p0, p1, p2, p3) := perms4At piIdx
  let f0 := fl &&& 1
  let f1 := (fl >>> 1) &&& 1
  let f2 := (fl >>> 2) &&& 1
  let f3 := (fl >>> 3) &&& 1
  packPerm8 (2 * p0 + f0) (2 * p0 + (1 ^^^ f0))
            (2 * p1 + f1) (2 * p1 + (1 ^^^ f1))
            (2 * p2 + f2) (2 * p2 + (1 ^^^ f2))
            (2 * p3 + f3) (2 * p3 + (1 ^^^ f3))

private def nbCountAvoid (m y : Nat) : Nat :=
  (List.range 70).countP fun q => m.testBit q && !(quads8At q).testBit y

private def nbDegAvoid (m y v : Nat) : Nat :=
  (List.range 70).countP fun q => m.testBit q && !(quads8At q).testBit y && (quads8At q).testBit v

private def nbDeg5Count (m y : Nat) : Nat :=
  (List.range 8).countP fun v => v != y && nbDegAvoid m y v == 5

private def mkPermSpike2 (sw : Bool) (i1 i2 : Nat) : Nat :=
  let (a0, a1, a2) := perms3At i1
  let (b0, b1, b2) := perms3At i2
  let sA : Nat → Nat := fun k => if sw then (if k == 0 then 1 else if k == 1 then 4 else 6)
                                 else (if k == 0 then 0 else if k == 1 then 5 else 7)
  let sB : Nat → Nat := fun k => if sw then (if k == 0 then 0 else if k == 1 then 5 else 7)
                                 else (if k == 0 then 1 else if k == 1 then 4 else 6)
  packPerm8 (sA a0) (sB b0) 2 3 (sB b1) (sA a1) (sB b2) (sA a2)

private def mkPermSplit0 (i1 i2 : Nat) : Nat :=
  let (a0, a1, a2) := perms3At i1
  let (b0, b1, b2) := perms3At i2
  let sA : Nat → Nat := fun k => if k == 0 then 2 else if k == 1 then 3 else 7
  let sB : Nat → Nat := fun k => if k == 0 then 4 else if k == 1 then 5 else 6
  packPerm8 0 1 (sA a0) (sA a1) (sB b0) (sB b1) (sB b2) (sA a2)

private def mkPermSplit6 (i1 i2 : Nat) : Nat :=
  let (a0, a1, a2, a3) := perms4At i1
  let (b0, b1, b2) := perms3At i2
  let sA : Nat → Nat := fun k => if k == 0 then 0 else if k == 1 then 1 else if k == 2 then 4 else 5
  let sB : Nat → Nat := fun k => if k == 0 then 2 else if k == 1 then 3 else 7
  packPerm8 (sA a0) (sA a1) (sB b0) (sB b1) (sA a2) (sA a3) 6 (sB b2)

private def mate8 (i : Fin 8) : Fin 8 :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

-- Algebraic 0ms bit-Finset identities (no Fin 256 Finset enumeration in the kernel!):

private lemma mask8ToFinset_card (u : Nat) : (mask8ToFinset u).card = pop8 u := by
  unfold mask8ToFinset pop8
  rw [Finset.card_filter, Fin.sum_univ_eight]
  have hb : ∀ k : Nat, (if u.testBit k = true then 1 else 0) = (u / 2 ^ k) % 2 := fun k => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (u / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    set x := (u / 2 ^ k) % 2
    by_cases h1 : x = 1
    · simp [h1]
    · simp [h1]; omega
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, hb]
  norm_num

private lemma mask8ToFinset_compl (u : Nat) : mask8ToFinset (255 ^^^ u) = (mask8ToFinset u)ᶜ := by
  ext i
  simp only [mask8ToFinset, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_xor]
  have h255 : (255 : Nat).testBit i.val = true := by fin_cases i <;> rfl
  rw [h255]; cases u.testBit i.val <;> simp

private lemma maskOf8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : maskOf8 b0 b1 b2 b3 b4 b5 b6 b7 < 256 := by
  unfold maskOf8
  have h0 := Bool.toNat_le b0; have h1 := Bool.toNat_le b1; have h2 := Bool.toNat_le b2; have h3 := Bool.toNat_le b3
  have h4 := Bool.toNat_le b4; have h5 := Bool.toNat_le b5; have h6 := Bool.toNat_le b6; have h7 := Bool.toNat_le b7
  omega

private def vec8 {β : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : β) : Fin 8 → β
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7

private lemma maskOf8_testBit (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8) :
    (maskOf8 b0 b1 b2 b3 b4 b5 b6 b7).testBit i.val = vec8 b0 b1 b2 b3 b4 b5 b6 b7 i := by
  unfold maskOf8
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h0 := Bool.toNat_le b0; have h1 := Bool.toNat_le b1; have h2 := Bool.toNat_le b2; have h3 := Bool.toNat_le b3
  have h4 := Bool.toNat_le b4; have h5 := Bool.toNat_le b5; have h6 := Bool.toNat_le b6; have h7 := Bool.toNat_le b7
  fin_cases i <;> dsimp only [vec8]
  · cases b0 <;> simp <;> omega
  · cases b1 <;> simp <;> omega
  · cases b2 <;> simp <;> omega
  · cases b3 <;> simp <;> omega
  · cases b4 <;> simp <;> omega
  · cases b5 <;> simp <;> omega
  · cases b6 <;> simp <;> omega
  · cases b7 <;> simp <;> omega

-- Ultra-fast pure-kernel `allLt` + `decide +kernel` certificates (GMP O(1) lookups!):

private lemma quads8_spec_b : allLt 70 (fun q => (quads8At q < 256) && (pop8 (quads8At q) == 4)) = true := by
  decide +kernel

private lemma quads8_spec (q : Fin 70) : quadMask q < 256 ∧ pop8 (quadMask q) = 4 := by
  have h := allLt_spec quads8_spec_b q.val q.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h

private lemma triples8_spec_b : allLt 56 (fun t => (triples8At t < 256) && (pop8 (triples8At t) == 3)) = true := by
  decide +kernel

private lemma triples8_spec (t : Fin 56) : tripleMask t < 256 ∧ pop8 (tripleMask t) = 3 := by
  have h := allLt_spec triples8_spec_b t.val t.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact h

private lemma qIdxAt_spec_b :
    allLt 256 (fun u => !(pop8 u == 4) || ((qIdxAt u < 70) && (quads8At (qIdxAt u) == u))) = true := by
  decide +kernel

private lemma qIdxAt_spec (u : Nat) (hu : u < 256) (hp : pop8 u = 4) :
    qIdxAt u < 70 ∧ quads8At (qIdxAt u) = u := by
  have h := allLt_spec qIdxAt_spec_b u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne] at h
  exact h.resolve_left (fun hne => hne hp)

private lemma tIdxAt_spec_b :
    allLt 256 (fun u => !(pop8 u == 3) || ((tIdxAt u < 56) && (triples8At (tIdxAt u) == u))) = true := by
  decide +kernel

private lemma tIdxAt_spec (u : Nat) (hu : u < 256) (hp : pop8 u = 3) :
    tIdxAt u < 56 ∧ triples8At (tIdxAt u) = u := by
  have h := allLt_spec tIdxAt_spec_b u hu
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, beq_eq_false_iff_ne] at h
  exact h.resolve_left (fun hne => hne hp)

private lemma qIdxAt_quadMask_b : allLt 70 (fun q => qIdxAt (quads8At q) == q) = true := by
  decide +kernel

private lemma qIdxAt_quadMask (q : Fin 70) : qIdxAt (quadMask q) = q.val :=
  beq_iff_eq.mp (allLt_spec qIdxAt_quadMask_b q.val q.isLt)

private lemma star70_spec_b :
    allLt 56 (fun t => allLt 70 fun q =>
      ((star70At t).testBit q) == ((triples8At t &&& quads8At q) == triples8At t)) = true := by
  decide +kernel

private lemma star70_spec (t : Fin 56) (q : Fin 70) :
    (star70 t).testBit q.val = true ↔ (tripleMask t &&& quadMask q) = tripleMask t := by
  have h := beq_iff_eq.mp (allLt_spec (allLt_spec star70_spec_b t.val t.isLt) q.val q.isLt)
  change (star70 t).testBit q.val = ((tripleMask t &&& quadMask q) == tripleMask t) at h
  rw [h, beq_iff_eq]

private lemma costar70_spec_b :
    allLt 56 (fun z => allLt 70 fun q =>
      ((costar70At z).testBit q) == ((triples8At z &&& quads8At q) == 0)) = true := by
  decide +kernel

private lemma costar70_spec (z : Fin 56) (q : Fin 70) :
    (costar70 z).testBit q.val = true ↔ (tripleMask z &&& quadMask q) = 0 := by
  have h := beq_iff_eq.mp (allLt_spec (allLt_spec costar70_spec_b z.val z.isLt) q.val q.isLt)
  change (costar70 z).testBit q.val = ((tripleMask z &&& quadMask q) == 0) at h
  rw [h, beq_iff_eq]

private lemma trans4Mask_spec_b :
    allLt 16 (fun x =>
      (trans4Mask x < 256) && (pop8 (trans4Mask x) == 4) &&
      ((trans4Mask x &&& trans4Mask (15 ^^^ x)) == 0) &&
      ((trans4Mask x ||| trans4Mask (15 ^^^ x)) == 255) &&
      allLt 8 fun i => (trans4Mask x).testBit i == !(trans4Mask x).testBit (if i % 2 == 0 then i + 1 else i - 1)) = true := by
  decide +kernel

private lemma trans4Mask_spec (x : Fin 16) :
    trans4Mask x.val < 256 ∧ pop8 (trans4Mask x.val) = 4 ∧
    (trans4Mask x.val &&& trans4Mask (15 ^^^ x.val)) = 0 ∧
    (trans4Mask x.val ||| trans4Mask (15 ^^^ x.val)) = 255 ∧
    ∀ i : Fin 8, (trans4Mask x.val).testBit i.val = !(trans4Mask x.val).testBit (mate8 i).val := by
  have h := allLt_spec trans4Mask_spec_b x.val x.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun i => ?_⟩
  have hi := beq_iff_eq.mp (allLt_spec h.2 i.val i.isLt)
  by_cases hm : i.val % 2 = 0
  · simp [mate8, hm] at hi ⊢; exact hi
  · simp [mate8, hm] at hi ⊢; exact hi

private lemma repTrees_valid_b : allLt 7 (fun i => verifyCert true (repMaskAt i) (repTreeFn i)) = true := by
  decide +kernel

private lemma repTrees_valid (i : Fin 7) : verifyCert true (repMaskAt i.val) (repTreeFn i.val) = true :=
  allLt_spec repTrees_valid_b i.val i.isLt

private lemma seedWits_valid_b :
    allLt 256 (fun s =>
      let w := seedWitAt s
      let ri := w % 8
      let pi := (w / 8) % 24
      let fl := w / 192
      (ri < 7) && isValidPerm8 (b4Perm pi fl) && (permMask70 (b4Perm pi fl) (repMaskAt ri) == seedMask70 s)) = true := by
  decide +kernel

private lemma seedWits_valid (s : Fin 256) :
    let w := seedWitAt s.val
    let ri := w % 8
    let pi := (w / 8) % 24
    let fl := w / 192
    ri < 7 ∧ isValidPerm8 (b4Perm pi fl) = true ∧
    permMask70 (b4Perm pi fl) (repMaskAt ri) = seedMask70 s.val := by
  have h := allLt_spec seedWits_valid_b s.val s.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private lemma splitExtraTrees_valid_b :
    allLt 70 (fun q => splitMask70.testBit q || verifyCert false (splitMask70 ||| (1 <<< q)) (splitExtraTreeFn q)) = true := by
  decide +kernel

private lemma splitExtraTrees_valid (q : Fin 70) (hf : splitMask70.testBit q.val = false) :
    verifyCert false (splitMask70 ||| (1 <<< q.val)) (splitExtraTreeFn q.val) = true := by
  have h := allLt_spec splitExtraTrees_valid_b q.val q.isLt
  rw [hf, Bool.false_or] at h; exact h

private lemma spikeExtraTrees_valid_b :
    allLt 70 (fun q => spikeMask70.testBit q || verifyCert false (spikeMask70 ||| (1 <<< q)) (spikeExtraTreeFn q)) = true := by
  decide +kernel

private lemma spikeExtraTrees_valid (q : Fin 70) (hf : spikeMask70.testBit q.val = false) :
    verifyCert false (spikeMask70 ||| (1 <<< q.val)) (spikeExtraTreeFn q.val) = true := by
  have h := allLt_spec spikeExtraTrees_valid_b q.val q.isLt
  rw [hf, Bool.false_or] at h; exact h

private lemma nbCountAvoid_split_b : allLt 8 (fun y => nbCountAvoid splitMask70 y == 11) = true := by
  decide +kernel

private lemma nbCountAvoid_split (y : Fin 8) : nbCountAvoid splitMask70 y.val = 11 :=
  beq_iff_eq.mp (allLt_spec nbCountAvoid_split_b y.val y.isLt)

private lemma nbCountAvoid_spike_b :
    allLt 8 (fun y => nbCountAvoid spikeMask70 y == (if y == 2 then 5 else if y == 3 then 15 else 10)) = true := by
  decide +kernel

private lemma nbCountAvoid_spike (y : Fin 8) :
    nbCountAvoid spikeMask70 y.val = if y.val = 2 then 5 else if y.val = 3 then 15 else 10 := by
  have h := beq_iff_eq.mp (allLt_spec nbCountAvoid_spike_b y.val y.isLt)
  simpa using h

private lemma nbDegAvoid_spike2_b :
    allLt 8 (fun v => (v == 2) || (nbDegAvoid spikeMask70 2 v == (if v == 3 then 2 else 3))) = true := by
  decide +kernel

private lemma nbDegAvoid_spike2 (v : Fin 8) (hne : v ≠ 2) :
    nbDegAvoid spikeMask70 2 v.val = if v.val = 3 then 2 else 3 := by
  have h := allLt_spec nbDegAvoid_spike2_b v.val v.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  have h2 := h.resolve_left (fun he => hne (Fin.ext he))
  simpa using h2

private lemma nbDeg5Count_split_b :
    allLt 8 (fun y => nbDeg5Count splitMask70 y ==
      (if y == 6 then 4 else if y == 0 || y == 1 || y == 4 || y == 5 then 3 else 0)) = true := by
  decide +kernel

private lemma nbDeg5Count_split (y : Fin 8) :
    nbDeg5Count splitMask70 y.val =
      if y.val = 6 then 4 else if y.val = 0 ∨ y.val = 1 ∨ y.val = 4 ∨ y.val = 5 then 3 else 0 := by
  have h := beq_iff_eq.mp (allLt_spec nbDeg5Count_split_b y.val y.isLt)
  simpa [or_assoc] using h

private lemma nbDegAvoid_split0_b :
    allLt 8 (fun v => (v == 0) || (nbDegAvoid splitMask70 0 v ==
      (if v == 1 then 8 else if v == 2 || v == 3 || v == 7 then 7 else 5))) = true := by
  decide +kernel

private lemma nbDegAvoid_split0 (v : Fin 8) (hne : v ≠ 0) :
    nbDegAvoid splitMask70 0 v.val =
      if v.val = 1 then 8 else if v.val = 2 ∨ v.val = 3 ∨ v.val = 7 then 7 else 5 := by
  have h := allLt_spec nbDegAvoid_split0_b v.val v.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  simpa [or_assoc] using h.resolve_left (fun he => hne (Fin.ext he))

private lemma nbDegAvoid_split6_b :
    allLt 8 (fun v => (v == 6) || (nbDegAvoid splitMask70 6 v ==
      (if v == 2 || v == 3 || v == 7 then 8 else 5))) = true := by
  decide +kernel

private lemma nbDegAvoid_split6 (v : Fin 8) (hne : v ≠ 6) :
    nbDegAvoid splitMask70 6 v.val =
      if v.val = 2 ∨ v.val = 3 ∨ v.val = 7 then 8 else 5 := by
  have h := allLt_spec nbDegAvoid_split6_b v.val v.isLt
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  simpa [or_assoc] using h.resolve_left (fun he => hne (Fin.ext he))

private lemma autSplit_preserves :
    permMask70 (packPerm8 1 0 2 3 5 4 6 7) splitMask70 = splitMask70 ∧
    permMask70 (packPerm8 4 5 2 3 0 1 6 7) splitMask70 = splitMask70 ∧
    permMask70 (packPerm8 5 4 2 3 1 0 6 7) splitMask70 = splitMask70 ∧
    isValidPerm8 (packPerm8 1 0 2 3 5 4 6 7) = true ∧
    isValidPerm8 (packPerm8 4 5 2 3 0 1 6 7) = true ∧
    isValidPerm8 (packPerm8 5 4 2 3 1 0 6 7) = true := by
  decide +kernel

private lemma spike_del2_deg3_quads_b :
    allLt 70 (fun q =>
      (spikeMask70.testBit q && !(quads8At q).testBit 2 && (quads8At q).testBit 3) ==
      ((quads8At q == 169) || (quads8At q == 90))) = true := by
  decide +kernel

private lemma spike_del2_deg3_quads (q : Fin 70) :
    (spikeMask70.testBit q.val = true ∧ !(quadMask q).testBit 2 ∧ (quadMask q).testBit 3) ↔
    (quadMask q = 169 ∨ quadMask q = 90) := by
  have h := beq_iff_eq.mp (allLt_spec spike_del2_deg3_quads_b q.val q.isLt)
  change (spikeMask70.testBit q.val && !(quadMask q).testBit 2 && (quadMask q).testBit 3) =
    ((quadMask q == 169) || (quadMask q == 90)) at h
  have h1 : (spikeMask70.testBit q.val && !(quadMask q).testBit 2 && (quadMask q).testBit 3) = true ↔
      ((quadMask q == 169) || (quadMask q == 90)) = true := by rw [h]
  simpa [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc] using h1

private lemma spike_del2_72_check_b :
    (allLt 6 fun i1 => allLt 6 fun i2 =>
      let p0 := mkPermSpike2 false i1 i2
      let p1 := mkPermSpike2 true i1 i2
      (!((permMask70 p0 spikeMask70 &&& av2Mask70) == (spikeMask70 &&& av2Mask70)) || (permMask70 p0 spikeMask70 == spikeMask70)) &&
      (!((permMask70 p1 spikeMask70 &&& av2Mask70) == (spikeMask70 &&& av2Mask70)) || (permMask70 p1 spikeMask70 == spikeMask70))) = true := by
  decide +kernel

private lemma spike_del2_72_check (sw : Bool) (i1 i2 : Fin 6) :
    let p := mkPermSpike2 sw i1.val i2.val
    (permMask70 p spikeMask70 &&& av2Mask70) = (spikeMask70 &&& av2Mask70) →
    permMask70 p spikeMask70 = spikeMask70 := by
  have h := allLt_spec (allLt_spec spike_del2_72_check_b i1.val i1.isLt) i2.val i2.isLt
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  dsimp only; intro heq; cases sw
  · exact h.1.resolve_left (fun hn => hn heq)
  · exact h.2.resolve_left (fun hn => hn heq)

private lemma split_del0_36_check_b :
    (allLt 6 fun i1 => allLt 6 fun i2 =>
      let p := mkPermSplit0 i1 i2
      !((permMask70 p splitMask70 &&& av0Mask70) == (splitMask70 &&& av0Mask70)) ||
      (permMask70 p splitMask70 == splitMask70) || (permMask70 p splitMask70 == splitSw56Mask70)) = true := by
  decide +kernel

private lemma split_del0_36_check (i1 i2 : Fin 6) :
    let p := mkPermSplit0 i1.val i2.val
    (permMask70 p splitMask70 &&& av0Mask70) = (splitMask70 &&& av0Mask70) →
    permMask70 p splitMask70 = splitMask70 ∨ permMask70 p splitMask70 = splitSw56Mask70 := by
  have h := allLt_spec (allLt_spec split_del0_36_check_b i1.val i1.isLt) i2.val i2.isLt
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  dsimp only; intro heq
  rcases h with (hn | h1) | h2
  · exact absurd heq hn
  · exact Or.inl h1
  · exact Or.inr h2

private lemma split_del6_144_check_b :
    (allLt 24 fun i1 => allLt 6 fun i2 =>
      let p := mkPermSplit6 i1 i2
      !((permMask70 p splitMask70 &&& av6Mask70) == (splitMask70 &&& av6Mask70)) ||
      (permMask70 p splitMask70 == splitMask70) || (permMask70 p splitMask70 == splitSw14Mask70)) = true := by
  decide +kernel

private lemma split_del6_144_check (i1 : Fin 24) (i2 : Fin 6) :
    let p := mkPermSplit6 i1.val i2.val
    (permMask70 p splitMask70 &&& av6Mask70) = (splitMask70 &&& av6Mask70) →
    permMask70 p splitMask70 = splitMask70 ∨ permMask70 p splitMask70 = splitSw14Mask70 := by
  have h := allLt_spec (allLt_spec split_del6_144_check_b i1.val i1.isLt) i2.val i2.isLt
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  dsimp only; intro heq
  rcases h with (hn | h1) | h2
  · exact absurd heq hn
  · exact Or.inl h1
  · exact Or.inr h2

private lemma avMasks_spec_b :
    allLt 70 (fun q =>
      (av0Mask70.testBit q == !(quads8At q).testBit 0) &&
      (av2Mask70.testBit q == !(quads8At q).testBit 2) &&
      (av6Mask70.testBit q == !(quads8At q).testBit 6)) = true := by
  decide +kernel

private lemma avMasks_spec :
    (∀ q : Fin 70, av0Mask70.testBit q.val = !(quadMask q).testBit 0) ∧
    (∀ q : Fin 70, av2Mask70.testBit q.val = !(quadMask q).testBit 2) ∧
    (∀ q : Fin 70, av6Mask70.testBit q.val = !(quadMask q).testBit 6) :=
  ⟨fun q => beq_iff_eq.mp (by have h := allLt_spec avMasks_spec_b q.val q.isLt; simp only [Bool.and_eq_true] at h; exact h.1.1),
   fun q => beq_iff_eq.mp (by have h := allLt_spec avMasks_spec_b q.val q.isLt; simp only [Bool.and_eq_true] at h; exact h.1.2),
   fun q => beq_iff_eq.mp (by have h := allLt_spec avMasks_spec_b q.val q.isLt; simp only [Bool.and_eq_true] at h; exact h.2)⟩

private lemma perms3At_complete :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∃ i : Fin 6, perms3At i.val = (a.val, b.val, c.val) := by
  decide +kernel

private lemma perms4At_complete :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ i : Fin 24, perms4At i.val = (a.val, b.val, c.val, d.val) := by
  decide +kernel

private lemma strict_simplicity_data :
    hasTriMask spikeMask70 (tIdxAt 69) = true ∧
    spikeMask70.testBit (qIdxAt 46) = true ∧
    spikeMask70.testBit (qIdxAt 43) = false ∧
    hasTriMask splitMask70 (tIdxAt 81) = true ∧
    splitMask70.testBit (qIdxAt 45) = true ∧
    splitMask70.testBit (qIdxAt 60) = false ∧
    splitMask70.testBit (qIdxAt 102) = true ∧
    splitMask70.testBit (qIdxAt 39) = false ∧
    hasTriMask splitSw56Mask70 (tIdxAt 49) = true ∧
    hasTriMask splitSw14Mask70 (tIdxAt 67) = true ∧
    hasTriMask splitSw14Mask70 (tIdxAt 112) = true ∧
    hasTriMask splitMask70 (tIdxAt 67) = false ∧
    hasTriMask splitMask70 (tIdxAt 112) = false ∧
    hasTriMask splitMask70 (tIdxAt 19) = false := by
  decide +kernel

private lemma split_H_rank3_b :
    allLt 70 (fun q => !((quads8At q &&& 115) == quads8At q) || splitMask70.testBit q) = true := by
  decide +kernel

private lemma spike_del2_no_tri_b :
    allLt 56 (fun t => (triples8At t).testBit 2 || !hasTriMask spikeMask70 t) = true := by
  decide +kernel

private lemma split_tris_exact_b :
    allLt 56 (fun t => hasTriMask splitMask70 t == (t == 16 || t == 33 || t == 39)) = true := by
  decide +kernel

private lemma star70_lt_pow70_b : allLt 56 (fun t => star70At t < 2 ^ 70) = true := by decide +kernel
private lemma star70_lt_pow70 (t : Fin 56) : star70 t < 2 ^ 70 :=
  of_decide_eq_true (allLt_spec star70_lt_pow70_b t.val t.isLt)
private lemma tIdxAt_tripleMask_b : allLt 56 (fun t => tIdxAt (triples8At t) == t) = true := by decide +kernel
private lemma tIdxAt_tripleMask (t : Fin 56) : tIdxAt (tripleMask t) = t.val :=
  beq_iff_eq.mp (allLt_spec tIdxAt_tripleMask_b t.val t.isLt)
private lemma fin8_mem169 : ∀ v : Fin 8, (169 : Nat).testBit v.val = true → v ≠ 3 → v = 0 ∨ v = 5 ∨ v = 7 := by decide +kernel
private lemma fin8_mem90 : ∀ v : Fin 8, (90 : Nat).testBit v.val = true → v ≠ 3 → v = 1 ∨ v = 4 ∨ v = 6 := by decide +kernel
private lemma fin8_compl_02357 (v : Fin 8) : v ≠ 0 → v ≠ 2 → v ≠ 3 → v ≠ 5 → v ≠ 7 → v = 1 ∨ v = 4 ∨ v = 6 := by fin_cases v <;> simp
private lemma fin8_compl_12346 (v : Fin 8) : v ≠ 1 → v ≠ 2 → v ≠ 3 → v ≠ 4 → v ≠ 6 → v = 0 ∨ v = 5 ∨ v = 7 := by fin_cases v <;> simp
private lemma fin8_compl_01237 (v : Fin 8) : v ≠ 0 → v ≠ 1 → v ≠ 2 → v ≠ 3 → v ≠ 7 → v = 4 ∨ v = 5 ∨ v = 6 := by fin_cases v <;> simp
private lemma fin8_compl_2367 (v : Fin 8) : v ≠ 2 → v ≠ 3 → v ≠ 6 → v ≠ 7 → v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5 := by fin_cases v <;> simp
private lemma fin8_255_bit : ∀ i : Fin 8, (255 : Nat).testBit i.val = true := by decide +kernel
private lemma avMasks_lt_pow70 : av0Mask70 < 2 ^ 70 ∧ av2Mask70 < 2 ^ 70 ∧ av6Mask70 < 2 ^ 70 ∧ splitMask70 < 2 ^ 70 := by decide +kernel
private lemma mask8_43_eq : mask8ToFinset 43 = {0, 1, 3, 5} := by decide +kernel
private lemma mask8_46_eq : mask8ToFinset 46 = {1, 2, 3, 5} := by decide +kernel
private lemma mask8_60_eq : mask8ToFinset 60 = {2, 3, 4, 5} := by decide +kernel
private lemma mask8_45_eq : mask8ToFinset 45 = {0, 2, 3, 5} := by decide +kernel
private lemma mask8_39_eq : mask8ToFinset 39 = {0, 1, 2, 5} := by decide +kernel
private lemma mask8_102_eq : mask8ToFinset 102 = {1, 2, 5, 6} := by decide +kernel

end StrictRank4Computable

section StrictRank4

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

private lemma testBit_of_land_eq {a b : Nat} (h : (a &&& b) = a) (i : Nat) (ha : a.testBit i = true) :
    b.testBit i = true := by
  have := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_and, ha, Bool.true_and] at this
  exact this

private lemma testBit_false_of_lt {n k : Nat} (h : n < 2 ^ k) : n.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private lemma testBit_false_of_lt_256 {u i : Nat} (hu : u < 256) (hi : ¬ i < 8) : u.testBit i = false :=
  testBit_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))

private lemma testBit_false_of_lt_pow70 {u i : Nat} (hu : u < 2 ^ 70) (hi : ¬ i < 70) : u.testBit i = false :=
  testBit_false_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 70 ≤ i)))

private lemma or_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : (a ||| b) < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

private lemma xor_255_lt_256 {a : Nat} (ha : a < 256) : (255 ^^^ a) < 256 :=
  Nat.xor_lt_two_pow (n := 8) (by decide) ha

private lemma testBit_one_shiftLeft (a j : Nat) : (1 <<< a).testBit j = true ↔ a = j := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ j
  · simp only [decide_eq_true h, Bool.true_and]
    rw [show (1 : Nat) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp only [decide_eq_true_eq]; omega
  · simp only [decide_eq_false h, Bool.false_and, Bool.false_eq_true, false_iff]; omega

private lemma mem_mask8ToFinset {u : Nat} {i : Fin 8} :
    i ∈ mask8ToFinset u ↔ u.testBit i.val = true := by
  simp [mask8ToFinset]

private lemma mask8ToFinset_inter (u v : Nat) :
    mask8ToFinset (u &&& v) = mask8ToFinset u ∩ mask8ToFinset v := by
  ext i; simp [mask8ToFinset, Nat.testBit_and]

private lemma mask8ToFinset_union (u v : Nat) :
    mask8ToFinset (u ||| v) = mask8ToFinset u ∪ mask8ToFinset v := by
  ext i; simp [mask8ToFinset, Nat.testBit_or]

private lemma mask8ToFinset_sub_of_land {u v : Nat} (h : (u &&& v) = u) :
    mask8ToFinset u ⊆ mask8ToFinset v := fun i hi =>
  mem_mask8ToFinset.mpr (testBit_of_land_eq h i.val (mem_mask8ToFinset.mp hi))

private lemma mask8ToFinset_disj_of_land {u v : Nat} (h : (u &&& v) = 0) :
    Disjoint (mask8ToFinset u) (mask8ToFinset v) :=
  Finset.disjoint_left.mpr fun i hu hv => by
    have := congrArg (fun n => n.testBit i.val) h
    rw [Nat.testBit_and, mem_mask8ToFinset.mp hu, mem_mask8ToFinset.mp hv] at this
    simp at this

private lemma exists_mask8_eq (S : Finset (Fin 8)) : ∃ u : Fin 256, mask8ToFinset u.val = S := by
  let f : Fin 8 → Bool := fun i => decide (i ∈ S)
  refine ⟨⟨maskOf8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7), maskOf8_lt _ _ _ _ _ _ _ _⟩, ?_⟩
  ext i
  rw [mem_mask8ToFinset, maskOf8_testBit]
  fin_cases i <;> simp [vec8, f]

private lemma exists_quadFinset_eq (S : Finset (Fin 8)) (hS : S.card = 4) :
    ∃ q : Fin 70, quadFinset q = S := by
  obtain ⟨u, hu⟩ := exists_mask8_eq S
  have hpop : pop8 u.val = 4 := by rw [← mask8ToFinset_card u.val, hu, hS]
  have hq := qIdxAt_spec u.val u.isLt hpop
  refine ⟨⟨qIdxAt u.val, hq.1⟩, ?_⟩
  change mask8ToFinset (quads8At (qIdxAt u.val)) = S
  rw [hq.2, hu]

private lemma permMask70Go_iff (p m n acc j : Nat) :
    (permMask70Go p m n acc).testBit j = true ↔
    acc.testBit j = true ∨
    ∃ k < n, m.testBit k = true ∧ qIdxAt (permMask8 p (quads8At k)) = j := by
  induction n generalizing acc with
  | zero => simp [permMask70Go]
  | succ k ih =>
    dsimp only [permMask70Go]
    rw [ih]
    constructor
    · rintro (hacc' | ⟨r, hr, hmr, hqr⟩)
      · by_cases hmk : m.testBit k = true
        · rw [ite_eq_left hmk, Nat.testBit_or, Bool.or_eq_true] at hacc'
          rcases hacc' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr ⟨k, Nat.lt_succ_self k, hmk, (testBit_one_shiftLeft _ _).mp h2⟩
        · rw [ite_eq_right hmk] at hacc'; exact Or.inl hacc'
      · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, hmr, hqr⟩
    · rintro (hacc | ⟨r, hr, hmr, hqr⟩)
      · left
        split_ifs
        · rw [Nat.testBit_or, hacc]; rfl
        · exact hacc
      · by_cases hrk : r = k
        · subst hrk; left
          rw [ite_eq_left hmr, Nat.testBit_or, (testBit_one_shiftLeft _ _).mpr hqr]; simp
        · exact Or.inr ⟨r, by omega, hmr, hqr⟩

private lemma permMask70_iff (p m j : Nat) :
    (permMask70 p m).testBit j = true ↔
    ∃ k < 70, m.testBit k = true ∧ qIdxAt (permMask8 p (quads8At k)) = j := by
  unfold permMask70; rw [permMask70Go_iff]; simp

private lemma permApplyNat_lt (p i : Nat) : permApplyNat p i < 8 := by
  unfold permApplyNat
  rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private noncomputable def equivOfPerm8 (p : Nat) (hp : isValidPerm8 p = true) : Equiv.Perm (Fin 8) :=
  let f : Fin 8 → Fin 8 := fun i => ⟨permApplyNat p i.val, permApplyNat_lt p i.val⟩
  have hsurj : Function.Surjective f := fun j => by
    unfold isValidPerm8 at hp
    have hj := allLt_spec hp j.val j.isLt
    by_contra hno
    push Not at hno
    have hall : allLt 8 (fun i => permApplyNat p i != j.val) = true := by
      have hgo : ∀ n ≤ 8, allLt n (fun i => permApplyNat p i != j.val) = true := fun n => by
        induction n with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk
          simp only [allLt, Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun heq => hno ⟨k, by omega⟩ (Fin.ext heq), ih (by omega)⟩
      exact hgo 8 le_rfl
    rw [hall] at hj; cases hj
  Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩)

private lemma equivOfPerm8_apply (p : Nat) (hp : isValidPerm8 p = true) (i : Fin 8) :
    (equivOfPerm8 p hp i).val = permApplyNat p i.val := rfl

private def encodePerm8 (σ : Equiv.Perm (Fin 8)) : Nat :=
  packPerm8 (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val (σ 5).val (σ 6).val (σ 7).val

private lemma permApplyNat_packPerm8 (a0 a1 a2 a3 a4 a5 a6 a7 : Fin 8) (i : Fin 8) :
    permApplyNat (packPerm8 a0.val a1.val a2.val a3.val a4.val a5.val a6.val a7.val) i.val =
      (vec8 a0 a1 a2 a3 a4 a5 a6 a7 i).val := by
  have h0 := a0.isLt; have h1 := a1.isLt; have h2 := a2.isLt; have h3 := a3.isLt
  have h4 := a4.isLt; have h5 := a5.isLt; have h6 := a6.isLt; have h7 := a7.isLt
  unfold permApplyNat packPerm8
  rw [show (7 : Nat) = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  simp only [Nat.shiftLeft_eq]
  fin_cases i <;> dsimp only [vec8] <;> norm_num <;> omega

private lemma permApplyNat_encodePerm8 (σ : Equiv.Perm (Fin 8)) (i : Fin 8) :
    permApplyNat (encodePerm8 σ) i.val = (σ i).val := by
  unfold encodePerm8; rw [permApplyNat_packPerm8]; fin_cases i <;> rfl

private lemma permMask8_eq_image (p : Nat) (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 8, permApplyNat p i.val = (σ i).val) (u : Nat) :
    mask8ToFinset (permMask8 p u) = (mask8ToFinset u).image σ := by
  ext j
  simp only [mask8ToFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  have hbit : ∀ (k : Fin 8) (n : Nat), k.val = n →
      (((if u.testBit n then 1 <<< permApplyNat p n else 0) : Nat).testBit j.val = true ↔
      u.testBit k.val = true ∧ σ k = j) := by
    intro k n hkn; subst hkn
    by_cases hu : u.testBit k.val = true
    · rw [ite_eq_left hu, testBit_one_shiftLeft, hσ k]
      exact ⟨fun h => ⟨hu, Fin.ext h⟩, fun h => congrArg Fin.val h.2⟩
    · rw [ite_eq_right hu]; simp [hu]
  unfold permMask8
  simp only [Nat.testBit_or, Bool.or_eq_true, hbit 0 0 rfl, hbit 1 1 rfl, hbit 2 2 rfl, hbit 3 3 rfl,
    hbit 4 4 rfl, hbit 5 5 rfl, hbit 6 6 rfl, hbit 7 7 rfl]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | h) <;> exact ⟨_, h⟩
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hi))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hi))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hi)))
    · exact Or.inl (Or.inl (Or.inr hi))
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi

private lemma permMask8_lt_256 (p u : Nat) : permMask8 p u < 256 := by
  have h1 : ∀ k : Nat, (if u.testBit k then (1 : Nat) <<< permApplyNat p k else 0) < 2 ^ 8 := fun k => by
    split_ifs
    · have hlt := permApplyNat_lt p k
      rw [Nat.shiftLeft_eq, one_mul]
      calc 2 ^ permApplyNat p k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
        _ < 2 ^ 8 := by decide
    · decide
  show permMask8 p u < 2 ^ 8
  unfold permMask8
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (h1 0) (h1 1)) (h1 2)) (h1 3))
    (h1 4)) (h1 5)) (h1 6)) (h1 7)

private lemma permMask70_image_iff (p m : Nat) (σ : Equiv.Perm (Fin 8))
    (hσ : ∀ i : Fin 8, permApplyNat p i.val = (σ i).val) (q q' : Fin 70)
    (himg : quadFinset q' = (quadFinset q).image σ) :
    (permMask70 p m).testBit q'.val = true ↔ m.testBit q.val = true := by
  have hu_eq : permMask8 p (quadMask q) = quadMask q' := by
    have hfs : mask8ToFinset (permMask8 p (quadMask q)) = mask8ToFinset (quadMask q') := by
      rw [permMask8_eq_image p σ hσ]; exact himg.symm
    apply Nat.eq_of_testBit_eq; intro i
    by_cases hi : i < 8
    · have h1 := Finset.ext_iff.mp hfs ⟨i, hi⟩
      simp only [mem_mask8ToFinset] at h1
      exact Bool.eq_iff_iff.mpr h1
    · have hlt1 := permMask8_lt_256 p (quadMask q)
      have hlt2 := (quads8_spec q').1
      rw [testBit_false_of_lt_256 hlt1 hi,
          testBit_false_of_lt_256 hlt2 hi]
  have hqidx : qIdxAt (permMask8 p (quadMask q)) = q'.val := by
    rw [hu_eq, qIdxAt_quadMask]
  rw [permMask70_iff]
  constructor
  · rintro ⟨k, hk, hmk, hqk⟩
    let kf : Fin 70 := ⟨k, hk⟩
    have hpk_lt : permMask8 p (quadMask kf) < 256 := permMask8_lt_256 p (quadMask kf)
    have hpk_pop : pop8 (permMask8 p (quadMask kf)) = 4 := by
      rw [← mask8ToFinset_card (permMask8 p (quadMask kf)), permMask8_eq_image p σ hσ,
          Finset.card_image_of_injective _ σ.injective]
      rw [mask8ToFinset_card (quadMask kf), (quads8_spec kf).2]
    have hqs := qIdxAt_spec (permMask8 p (quadMask kf)) hpk_lt hpk_pop
    have hmk_eq : permMask8 p (quadMask kf) = quadMask q' := by
      have : quads8At (qIdxAt (permMask8 p (quadMask kf))) = permMask8 p (quadMask kf) := hqs.2
      change quads8At (qIdxAt (permMask8 p (quads8At k))) = _ at this
      rw [hqk] at this; exact this.symm
    have hfs_eq : (quadFinset kf).image σ = (quadFinset q).image σ := by
      dsimp only [quadFinset]; rw [← permMask8_eq_image p σ hσ, hmk_eq]; exact himg
    have hqf_eq : quadFinset kf = quadFinset q := by
      ext i; have := Finset.ext_iff.mp hfs_eq (σ i)
      simpa [σ.injective.eq_iff] using this
    have hkeq : k = q.val := by
      have hqm : quadMask kf = quadMask q := by
        apply Nat.eq_of_testBit_eq; intro i
        by_cases hi : i < 8
        · have h1 := Finset.ext_iff.mp hqf_eq ⟨i, hi⟩
          simp only [quadFinset, mem_mask8ToFinset] at h1; exact Bool.eq_iff_iff.mpr h1
        · rw [testBit_false_of_lt_256 (quads8_spec kf).1 hi,
              testBit_false_of_lt_256 (quads8_spec q).1 hi]
      have := congrArg (fun u => qIdxAt u) hqm
      rw [qIdxAt_quadMask, qIdxAt_quadMask] at this; exact this
    rwa [← hkeq]
  · intro hmq; exact ⟨q.val, q.isLt, hmq, hqidx⟩

/-- A rank-4 matroid on `Fin 8` satisfies strict 2-base inequalities `|X| < 2 r(X)` on all
nonempty proper subsets `X`. -/
def IsStrictRank4 (M : FinMatroid (Fin 8)) : Prop :=
  M.rank Finset.univ = 4 ∧ ∀ X : Finset (Fin 8), X.Nonempty → X ≠ Finset.univ → X.card < 2 * M.rank X

/-- Every quad whose bit is set in 70-bit mask `m` is dependent in `M`. -/
def MatroidExtends (M : FinMatroid (Fin 8)) (m : Nat) : Prop :=
  ∀ q : Fin 70, m.testBit q.val = true → ¬ M.Indep (quadFinset q)

private lemma isStrictRank4_dual (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M) :
    IsStrictRank4 M.dual := by
  refine ⟨?_, fun X hXne hXnu => ?_⟩
  · rw [M.dual_rank, Finset.sdiff_self, Finset.card_univ, Fintype.card_fin, M.rank_empty, hM.1]
  · rw [M.dual_rank, ← Finset.compl_eq_univ_sdiff, hM.1]
    have hXc_ne : Xᶜ.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h; exact hXnu h
    have hXc_nu : Xᶜ ≠ Finset.univ := fun h => by
      have := congrArg (·ᶜ) h; rw [compl_compl, Finset.compl_univ] at this
      exact Finset.nonempty_iff_ne_empty.mp hXne this
    have hst := hM.2 Xᶜ hXc_ne hXc_nu
    have hcard : X.card + Xᶜ.card = 8 := by
      have := Finset.card_add_card_compl X; rwa [Fintype.card_fin] at this
    omega

private lemma isStrictRank4_transfer (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M)
    (σ : Equiv.Perm (Fin 8)) : IsStrictRank4 (matroidTransfer M σ) := by
  refine ⟨?_, fun X hXne hXnu => ?_⟩
  · rw [matroidTransfer_rank, show (Finset.univ : Finset (Fin 8)).image σ.symm = Finset.univ by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨σ x, σ.symm_apply_apply x⟩, hM.1]
  · rw [matroidTransfer_rank]
    have hne : (X.image σ.symm).Nonempty := hXne.image _
    have hnu : X.image σ.symm ≠ Finset.univ := fun h => hXnu (by
      ext x; simp only [Finset.mem_univ, iff_true]
      have : σ.symm x ∈ X.image σ.symm := h ▸ Finset.mem_univ _
      rcases Finset.mem_image.mp this with ⟨y, hy, hyx⟩
      rwa [← σ.symm.injective hyx])
    have := hM.2 (X.image σ.symm) hne hnu
    rwa [Finset.card_image_of_injective _ σ.symm.injective] at this

private lemma matroidExtends_transfer (M : FinMatroid (Fin 8)) (p m : Nat) (hp : isValidPerm8 p = true)
    (hext : MatroidExtends M (permMask70 p m)) :
    MatroidExtends (matroidTransfer M (equivOfPerm8 p hp).symm) m := by
  intro q hmq hind
  let σ := equivOfPerm8 p hp
  have hsub : M.Indep ((quadFinset q).image σ) := by
    change M.Indep ((quadFinset q).image σ.symm.symm) at hind
    simpa [Equiv.symm_symm] using hind
  obtain ⟨q', hq'⟩ := exists_quadFinset_eq ((quadFinset q).image σ)
    (by rw [Finset.card_image_of_injective _ σ.injective]; change (mask8ToFinset (quadMask q)).card = 4
        rw [mask8ToFinset_card (quadMask q), (quads8_spec q).2])
  have hbit : (permMask70 p m).testBit q'.val = true :=
    (permMask70_image_iff p m σ (equivOfPerm8_apply p hp) q q' hq').mpr hmq
  exact hext q' hbit (hq'.symm ▸ hsub)

private lemma isTri_of_hasTriMask (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M) (m : Nat)
    (hext : MatroidExtends M m) (t : Fin 56) (ht : hasTriMask m t.val = true) :
    ¬ M.Indep (tripleFinset t) := by
  intro hind
  obtain ⟨B, hBsub, hBbas⟩ := M.exists_basis_superset (Finset.subset_univ _) hind
  have hBc : B.card = 4 := ((M.isBasis_iff_card_eq_rank hBbas.1 hBbas.2.1).mp hBbas).trans hM.1
  obtain ⟨q, hq⟩ := exists_quadFinset_eq B hBc
  have hsub_t : (tripleMask t &&& quadMask q) = tripleMask t := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 8
    · by_cases htbit : (tripleMask t).testBit i = true
      · have hmem : ⟨i, hi⟩ ∈ tripleFinset t := mem_mask8ToFinset.mpr htbit
        have hmemQ : ⟨i, hi⟩ ∈ quadFinset q := hq.symm ▸ hBsub hmem
        rw [htbit, mem_mask8ToFinset.mp hmemQ]; rfl
      · simp [Bool.eq_false_iff.mpr htbit]
    · rw [testBit_false_of_lt_256 (triples8_spec t).1 hi]
      simp
  have hstar : (star70 t).testBit q.val = true := (star70_spec t q).mpr hsub_t
  have hland : (m &&& star70 t) = star70 t := beq_iff_eq.mp ht
  have hmbit : m.testBit q.val = true := by
    have := congrArg (fun n => n.testBit q.val) hland
    rw [Nat.testBit_and, hstar, Bool.and_true] at this; exact this
  exact hext q hmbit (hq.symm ▸ hBbas.2.1)

private lemma isCotri_of_hasCotriMask (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M) (m : Nat)
    (hext : MatroidExtends M m) (z : Fin 56) (hz : hasCotriMask m z.val = true) :
    M.rank (tripleFinset z)ᶜ ≤ 3 := by
  by_contra hgt
  have hr4 : M.rank (tripleFinset z)ᶜ = 4 :=
    le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hM.1)) (by omega)
  obtain ⟨Q, hQ⟩ := M.exists_basis (tripleFinset z)ᶜ
  have hQc : Q.card = 4 := ((M.isBasis_iff_card_eq_rank hQ.1 hQ.2.1).mp hQ).trans hr4
  obtain ⟨q, hq⟩ := exists_quadFinset_eq Q hQc
  have hdisj : (tripleMask z &&& quadMask q) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 8
    · by_cases hzbit : (tripleMask z).testBit i = true
      · have hnotQ : ⟨i, hi⟩ ∉ quadFinset q := fun hm =>
          Finset.mem_compl.mp (hQ.1 (hq ▸ hm)) (mem_mask8ToFinset.mpr hzbit)
        have hqf : (quadMask q).testBit i = false := Bool.eq_false_iff.mpr fun h => hnotQ (mem_mask8ToFinset.mpr h)
        rw [hzbit, hqf]; rfl
      · simp [Bool.eq_false_iff.mpr hzbit]
    · rw [testBit_false_of_lt_256 (triples8_spec z).1 hi]
      simp
  have hcostar : (costar70 z).testBit q.val = true := (costar70_spec z q).mpr hdisj
  have hland : (m &&& costar70 z) = costar70 z := beq_iff_eq.mp hz
  have hmbit : m.testBit q.val = true := by
    have := congrArg (fun n => n.testBit q.val) hland
    rw [Nat.testBit_and, hcostar, Bool.and_true] at this; exact this
  exact hext q hmbit (hq.symm ▸ hQ.2.1)

private lemma extends_star70_of_isTri (M : FinMatroid (Fin 8)) (t : Fin 56)
    (ht : ¬ M.Indep (tripleFinset t)) : MatroidExtends M (star70 t) := fun q hq hind =>
  ht (M.indep_subset (mask8ToFinset_sub_of_land ((star70_spec t q).mp hq)) hind)

private lemma extends_costar70_of_isCotri (M : FinMatroid (Fin 8)) (z : Fin 56)
    (hz : M.rank (tripleFinset z)ᶜ ≤ 3) : MatroidExtends M (costar70 z) := fun q hq hind => by
  have hdisj : Disjoint (tripleFinset z) (quadFinset q) :=
    mask8ToFinset_disj_of_land ((costar70_spec z q).mp hq)
  have hsub : quadFinset q ⊆ (tripleFinset z)ᶜ := fun i hi =>
    Finset.mem_compl.mpr fun hm => Finset.disjoint_left.mp hdisj hm hi
  have h4 : 4 ≤ M.rank (tripleFinset z)ᶜ := by
    calc 4 = (quadFinset q).card := by
          change 4 = (mask8ToFinset (quadMask q)).card
          rw [mask8ToFinset_card (quadMask q), (quads8_spec q).2]
      _ ≤ M.rank (tripleFinset z)ᶜ := M.card_le_rank hsub hind
  omega

private lemma strict_no_two_tris_ov2 (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M)
    (t₁ t₂ : Fin 56) (ht₁ : ¬ M.Indep (tripleFinset t₁)) (ht₂ : ¬ M.Indep (tripleFinset t₂))
    (hov : pop8 (tripleMask t₁ &&& tripleMask t₂) = 2) : False := by
  let T₁ := tripleFinset t₁; let T₂ := tripleFinset t₂
  have hc1 : T₁.card = 3 := by
    change (mask8ToFinset (tripleMask t₁)).card = 3
    rw [mask8ToFinset_card (tripleMask t₁), (triples8_spec t₁).2]
  have hc2 : T₂.card = 3 := by
    change (mask8ToFinset (tripleMask t₂)).card = 3
    rw [mask8ToFinset_card (tripleMask t₂), (triples8_spec t₂).2]
  have hint_lt : (tripleMask t₁ &&& tripleMask t₂) < 256 :=
    lt_of_le_of_lt Nat.and_le_left (triples8_spec t₁).1
  have hint_c : (T₁ ∩ T₂).card = 2 := by
    dsimp only [T₁, T₂, tripleFinset]; rw [← mask8ToFinset_inter, mask8ToFinset_card, hov]
  have hun_c : (T₁ ∪ T₂).card = 4 := by
    have := Finset.card_union_add_card_inter T₁ T₂; omega
  have hr1 : M.rank T₁ ≤ 2 := by
    have hlt := M.rank_le_card T₁; by_contra hge; exact ht₁ (M.rank_eq_card_iff_indep.mp (show M.rank T₁ = T₁.card by omega))
  have hr2 : M.rank T₂ ≤ 2 := by
    have hlt := M.rank_le_card T₂; by_contra hge; exact ht₂ (M.rank_eq_card_iff_indep.mp (show M.rank T₂ = T₂.card by omega))
  have hr_int : 2 ≤ M.rank (T₁ ∩ T₂) := by
    have := hM.2 (T₁ ∩ T₂) (Finset.card_pos.mp (by omega))
      (fun h => by have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
    omega
  have hr_un : 3 ≤ M.rank (T₁ ∪ T₂) := by
    have := hM.2 (T₁ ∪ T₂) (Finset.card_pos.mp (by omega))
      (fun h => by have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
    omega
  have hsub := M.rank_submodular T₁ T₂
  omega

private lemma strict_two_tris_ov1_cotri (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M)
    (t₁ t₂ z : Fin 56) (ht₁ : ¬ M.Indep (tripleFinset t₁)) (ht₂ : ¬ M.Indep (tripleFinset t₂))
    (hov : pop8 (tripleMask t₁ &&& tripleMask t₂) = 1)
    (hz : tripleMask z = 255 ^^^ (tripleMask t₁ ||| tripleMask t₂)) :
    M.rank (tripleFinset z)ᶜ ≤ 3 := by
  let T₁ := tripleFinset t₁; let T₂ := tripleFinset t₂
  have hc1 : T₁.card = 3 := by
    change (mask8ToFinset (tripleMask t₁)).card = 3
    rw [mask8ToFinset_card (tripleMask t₁), (triples8_spec t₁).2]
  have hc2 : T₂.card = 3 := by
    change (mask8ToFinset (tripleMask t₂)).card = 3
    rw [mask8ToFinset_card (tripleMask t₂), (triples8_spec t₂).2]
  have hint_lt : (tripleMask t₁ &&& tripleMask t₂) < 256 :=
    lt_of_le_of_lt Nat.and_le_left (triples8_spec t₁).1
  have hint_c : (T₁ ∩ T₂).card = 1 := by
    dsimp only [T₁, T₂, tripleFinset]; rw [← mask8ToFinset_inter, mask8ToFinset_card, hov]
  have hr1 : M.rank T₁ ≤ 2 := by
    have hlt := M.rank_le_card T₁; by_contra hge; exact ht₁ (M.rank_eq_card_iff_indep.mp (show M.rank T₁ = T₁.card by omega))
  have hr2 : M.rank T₂ ≤ 2 := by
    have hlt := M.rank_le_card T₂; by_contra hge; exact ht₂ (M.rank_eq_card_iff_indep.mp (show M.rank T₂ = T₂.card by omega))
  have hr_int : 1 ≤ M.rank (T₁ ∩ T₂) := by
    have := hM.2 (T₁ ∩ T₂) (Finset.card_pos.mp (by omega))
      (fun h => by have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
    omega
  have hun_lt : (tripleMask t₁ ||| tripleMask t₂) < 256 :=
    or_lt_256 (triples8_spec t₁).1 (triples8_spec t₂).1
  have hZc : (tripleFinset z)ᶜ = T₁ ∪ T₂ := by
    change (mask8ToFinset (tripleMask z))ᶜ = _
    rw [hz, mask8ToFinset_compl, compl_compl, mask8ToFinset_union]; rfl
  rw [hZc]
  have hsub := M.rank_submodular T₁ T₂
  omega

private lemma isCotri_iff_dual_isTri (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M) (z : Fin 56) :
    M.rank (tripleFinset z)ᶜ ≤ 3 ↔ ¬ M.dual.Indep (tripleFinset z) := by
  have hzc : (tripleFinset z).card = 3 := by
    change (mask8ToFinset (tripleMask z)).card = 3
    rw [mask8ToFinset_card (tripleMask z), (triples8_spec z).2]
  have hdr : M.dual.rank (tripleFinset z) = 3 + M.rank (tripleFinset z)ᶜ - 4 := by
    rw [M.dual_rank, ← Finset.compl_eq_univ_sdiff, hzc, hM.1]
  have hle : M.dual.rank (tripleFinset z) ≤ 3 := (M.dual.rank_le_card _).trans (le_of_eq hzc)
  have hge1 : 1 ≤ M.rank (tripleFinset z)ᶜ := by
    have hcc : (tripleFinset z)ᶜ.card = 5 := by
      have := Finset.card_add_card_compl (tripleFinset z); rw [Fintype.card_fin] at this; omega
    have := hM.2 (tripleFinset z)ᶜ (Finset.card_pos.mp (by omega))
      (fun h => by have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
    omega
  constructor
  · intro h3 hind
    have := M.dual.rank_eq_card_iff_indep.mpr hind; omega
  · intro hdep
    by_contra hgt
    exact hdep (M.dual.rank_eq_card_iff_indep.mp (by omega))

private lemma strict_no_tri_cotri_ov1 (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M)
    (t z : Fin 56) (ht : ¬ M.Indep (tripleFinset t)) (hz : M.rank (tripleFinset z)ᶜ ≤ 3)
    (hov : pop8 (tripleMask t &&& tripleMask z) = 1) : False := by
  let T := tripleFinset t; let Z := tripleFinset z
  have htc : T.card = 3 := by
    change (mask8ToFinset (tripleMask t)).card = 3
    rw [mask8ToFinset_card (tripleMask t), (triples8_spec t).2]
  have hzc : Z.card = 3 := by
    change (mask8ToFinset (tripleMask z)).card = 3
    rw [mask8ToFinset_card (tripleMask z), (triples8_spec z).2]
  have hZcc : Zᶜ.card = 5 := by
    have := Finset.card_add_card_compl Z; rw [Fintype.card_fin] at this; omega
  have hint_lt : (tripleMask t &&& tripleMask z) < 256 :=
    lt_of_le_of_lt Nat.and_le_left (triples8_spec t).1
  have hTZ : (T ∩ Z).card = 1 := by
    dsimp only [T, Z, tripleFinset]; rw [← mask8ToFinset_inter, mask8ToFinset_card, hov]
  have hTZc : (T ∩ Zᶜ).card = 2 := by
    have hd : Disjoint (T ∩ Z) (T ∩ Zᶜ) := Finset.disjoint_left.mpr fun x h1 h2 =>
      Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu : (T ∩ Z) ∪ (T ∩ Zᶜ) = T := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]; tauto
    have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega
  have hTun : (T ∪ Zᶜ).card = 6 := by
    have := Finset.card_union_add_card_inter T Zᶜ; omega
  have hrT : M.rank T ≤ 2 := by
    have hlt := M.rank_le_card T; by_contra hge; exact ht (M.rank_eq_card_iff_indep.mp (show M.rank T = T.card by omega))
  have hr_int : 2 ≤ M.rank (T ∩ Zᶜ) := by
    have := hM.2 (T ∩ Zᶜ) (Finset.card_pos.mp (by omega))
      (fun h => by have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
    omega
  have hr_un : 4 ≤ M.rank (T ∪ Zᶜ) := by
    have := hM.2 (T ∪ Zᶜ) (Finset.card_pos.mp (by omega))
      (fun h => by have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega)
    omega
  have hsub := M.rank_submodular T Zᶜ
  change M.rank Zᶜ ≤ 3 at hz
  omega

private lemma verifyCert_sound (M : FinMatroid (Fin 8)) (hM : IsStrictRank4 M) (allowLeaf : Bool) :
    ∀ (tree : CertTree) (m : Nat),
      MatroidExtends M m →
      verifyCert allowLeaf m tree = true →
      allowLeaf = true ∧ ∃ p : Nat, isValidPerm8 p = true ∧
        (MatroidExtends M (permMask70 p splitMask70) ∨ MatroidExtends M (permMask70 p spikeMask70)) := by
  intro tree
  induction tree with
  | contraT2 t₁ t₂ =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨ht1lt, ht2lt⟩, _⟩, ht1⟩, ht2⟩, hov⟩ := hc
    exact False.elim (strict_no_two_tris_ov2 M hM ⟨t₁, ht1lt⟩ ⟨t₂, ht2lt⟩
      (isTri_of_hasTriMask M hM m hext ⟨t₁, ht1lt⟩ ht1)
      (isTri_of_hasTriMask M hM m hext ⟨t₂, ht2lt⟩ ht2) hov)
  | contraC2 z₁ z₂ =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hz1lt, hz2lt⟩, _⟩, hz1⟩, hz2⟩, hov⟩ := hc
    exact False.elim (strict_no_two_tris_ov2 M.dual (isStrictRank4_dual M hM) ⟨z₁, hz1lt⟩ ⟨z₂, hz2lt⟩
      ((isCotri_iff_dual_isTri M hM ⟨z₁, hz1lt⟩).mp (isCotri_of_hasCotriMask M hM m hext ⟨z₁, hz1lt⟩ hz1))
      ((isCotri_iff_dual_isTri M hM ⟨z₂, hz2lt⟩).mp (isCotri_of_hasCotriMask M hM m hext ⟨z₂, hz2lt⟩ hz2)) hov)
  | contraTC t z =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨htlt, hzlt⟩, ht⟩, hz⟩, hov⟩ := hc
    exact False.elim (strict_no_tri_cotri_ov1 M hM ⟨t, htlt⟩ ⟨z, hzlt⟩
      (isTri_of_hasTriMask M hM m hext ⟨t, htlt⟩ ht)
      (isCotri_of_hasCotriMask M hM m hext ⟨z, hzlt⟩ hz) hov)
  | addC t₁ t₂ next ih =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨ht1lt, ht2lt⟩, ht1⟩, ht2⟩, hov⟩, hzlt, hnext⟩ := hc
    let u := 255 ^^^ (tripleMask ⟨t₁, ht1lt⟩ ||| tripleMask ⟨t₂, ht2lt⟩)
    let z : Fin 56 := ⟨tIdxAt u, hzlt⟩
    have hun_lt : (tripleMask ⟨t₁, ht1lt⟩ ||| tripleMask ⟨t₂, ht2lt⟩) < 256 :=
      or_lt_256 (triples8_spec ⟨t₁, ht1lt⟩).1 (triples8_spec ⟨t₂, ht2lt⟩).1
    have hu_lt : u < 256 := xor_255_lt_256 hun_lt
    have hu_pop : pop8 u = 3 := by
      rw [← mask8ToFinset_card u, mask8ToFinset_compl, mask8ToFinset_union]
      change (tripleFinset ⟨t₁, ht1lt⟩ ∪ tripleFinset ⟨t₂, ht2lt⟩)ᶜ.card = 3
      have hc1 : (tripleFinset ⟨t₁, ht1lt⟩).card = 3 := by
        change (mask8ToFinset (tripleMask ⟨t₁, ht1lt⟩)).card = 3
        rw [mask8ToFinset_card, (triples8_spec ⟨t₁, ht1lt⟩).2]
      have hc2 : (tripleFinset ⟨t₂, ht2lt⟩).card = 3 := by
        change (mask8ToFinset (tripleMask ⟨t₂, ht2lt⟩)).card = 3
        rw [mask8ToFinset_card, (triples8_spec ⟨t₂, ht2lt⟩).2]
      have hint_lt : (tripleMask ⟨t₁, ht1lt⟩ &&& tripleMask ⟨t₂, ht2lt⟩) < 256 :=
        lt_of_le_of_lt Nat.and_le_left (triples8_spec ⟨t₁, ht1lt⟩).1
      have hint_c : (tripleFinset ⟨t₁, ht1lt⟩ ∩ tripleFinset ⟨t₂, ht2lt⟩).card = 1 := by
        dsimp only [tripleFinset]; rw [← mask8ToFinset_inter, mask8ToFinset_card]; exact hov
      have hun_c := Finset.card_union_add_card_inter (tripleFinset ⟨t₁, ht1lt⟩) (tripleFinset ⟨t₂, ht2lt⟩)
      have hcc := Finset.card_add_card_compl (tripleFinset ⟨t₁, ht1lt⟩ ∪ tripleFinset ⟨t₂, ht2lt⟩)
      rw [Fintype.card_fin] at hcc; omega
    have hz_eq : tripleMask z = u := (tIdxAt_spec u hu_lt hu_pop).2
    have hcotri := strict_two_tris_ov1_cotri M hM ⟨t₁, ht1lt⟩ ⟨t₂, ht2lt⟩ z
      (isTri_of_hasTriMask M hM m hext ⟨t₁, ht1lt⟩ ht1)
      (isTri_of_hasTriMask M hM m hext ⟨t₂, ht2lt⟩ ht2) hov hz_eq
    have hext' : MatroidExtends M (m ||| costar70 z) := fun q hq => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hq
      exact hq.elim (hext q) (extends_costar70_of_isCotri M z hcotri q)
    exact ih _ hext' hnext
  | addT z₁ z₂ next ih =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hz1lt, hz2lt⟩, hz1⟩, hz2⟩, hov⟩, htlt, hnext⟩ := hc
    let u := 255 ^^^ (tripleMask ⟨z₁, hz1lt⟩ ||| tripleMask ⟨z₂, hz2lt⟩)
    let t : Fin 56 := ⟨tIdxAt u, htlt⟩
    have hun_lt : (tripleMask ⟨z₁, hz1lt⟩ ||| tripleMask ⟨z₂, hz2lt⟩) < 256 :=
      or_lt_256 (triples8_spec ⟨z₁, hz1lt⟩).1 (triples8_spec ⟨z₂, hz2lt⟩).1
    have hu_lt : u < 256 := xor_255_lt_256 hun_lt
    have hu_pop : pop8 u = 3 := by
      rw [← mask8ToFinset_card u, mask8ToFinset_compl, mask8ToFinset_union]
      change (tripleFinset ⟨z₁, hz1lt⟩ ∪ tripleFinset ⟨z₂, hz2lt⟩)ᶜ.card = 3
      have hc1 : (tripleFinset ⟨z₁, hz1lt⟩).card = 3 := by
        change (mask8ToFinset (tripleMask ⟨z₁, hz1lt⟩)).card = 3
        rw [mask8ToFinset_card, (triples8_spec ⟨z₁, hz1lt⟩).2]
      have hc2 : (tripleFinset ⟨z₂, hz2lt⟩).card = 3 := by
        change (mask8ToFinset (tripleMask ⟨z₂, hz2lt⟩)).card = 3
        rw [mask8ToFinset_card, (triples8_spec ⟨z₂, hz2lt⟩).2]
      have hint_lt : (tripleMask ⟨z₁, hz1lt⟩ &&& tripleMask ⟨z₂, hz2lt⟩) < 256 :=
        lt_of_le_of_lt Nat.and_le_left (triples8_spec ⟨z₁, hz1lt⟩).1
      have hint_c : (tripleFinset ⟨z₁, hz1lt⟩ ∩ tripleFinset ⟨z₂, hz2lt⟩).card = 1 := by
        dsimp only [tripleFinset]; rw [← mask8ToFinset_inter, mask8ToFinset_card]; exact hov
      have hun_c := Finset.card_union_add_card_inter (tripleFinset ⟨z₁, hz1lt⟩) (tripleFinset ⟨z₂, hz2lt⟩)
      have hcc := Finset.card_add_card_compl (tripleFinset ⟨z₁, hz1lt⟩ ∪ tripleFinset ⟨z₂, hz2lt⟩)
      rw [Fintype.card_fin] at hcc; omega
    have ht_eq : tripleMask t = u := (tIdxAt_spec u hu_lt hu_pop).2
    have hdual_cotri := strict_two_tris_ov1_cotri M.dual (isStrictRank4_dual M hM) ⟨z₁, hz1lt⟩ ⟨z₂, hz2lt⟩ t
      ((isCotri_iff_dual_isTri M hM ⟨z₁, hz1lt⟩).mp (isCotri_of_hasCotriMask M hM m hext ⟨z₁, hz1lt⟩ hz1))
      ((isCotri_iff_dual_isTri M hM ⟨z₂, hz2lt⟩).mp (isCotri_of_hasCotriMask M hM m hext ⟨z₂, hz2lt⟩ hz2))
      hov ht_eq
    have htri : ¬ M.Indep (tripleFinset t) := by
      have hdd := (isCotri_iff_dual_isTri M.dual (isStrictRank4_dual M hM) t).mp hdual_cotri
      rwa [M.dual_dual] at hdd
    have hext' : MatroidExtends M (m ||| star70 t) := fun q hq => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hq
      exact hq.elim (hext q) (extends_star70_of_isTri M t htri q)
    exact ih _ hext' hnext
  | br q₁ q₂ l r ihl ihr =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hq1lt, hq2lt⟩, hq1m⟩, hq2m⟩, hov⟩, ⟨⟨htlt, hzlt⟩, hl⟩, hr⟩ := hc
    let Q₁ := quadFinset ⟨q₁, hq1lt⟩; let Q₂ := quadFinset ⟨q₂, hq2lt⟩
    let uT := quadMask ⟨q₁, hq1lt⟩ &&& quadMask ⟨q₂, hq2lt⟩
    let uZ := 255 ^^^ (quadMask ⟨q₁, hq1lt⟩ ||| quadMask ⟨q₂, hq2lt⟩)
    let t : Fin 56 := ⟨tIdxAt uT, htlt⟩
    let z : Fin 56 := ⟨tIdxAt uZ, hzlt⟩
    have huT_lt : uT < 256 := lt_of_le_of_lt Nat.and_le_left (quads8_spec ⟨q₁, hq1lt⟩).1
    have hun_lt : (quadMask ⟨q₁, hq1lt⟩ ||| quadMask ⟨q₂, hq2lt⟩) < 256 :=
      or_lt_256 (quads8_spec ⟨q₁, hq1lt⟩).1 (quads8_spec ⟨q₂, hq2lt⟩).1
    have huZ_lt : uZ < 256 := xor_255_lt_256 hun_lt
    have hq1c : Q₁.card = 4 := by
      change (mask8ToFinset (quadMask ⟨q₁, hq1lt⟩)).card = 4
      rw [mask8ToFinset_card, (quads8_spec ⟨q₁, hq1lt⟩).2]
    have hq2c : Q₂.card = 4 := by
      change (mask8ToFinset (quadMask ⟨q₂, hq2lt⟩)).card = 4
      rw [mask8ToFinset_card, (quads8_spec ⟨q₂, hq2lt⟩).2]
    have hTc : (Q₁ ∩ Q₂).card = 3 := by
      dsimp only [Q₁, Q₂, quadFinset]; rw [← mask8ToFinset_inter, mask8ToFinset_card]; exact hov
    have huZ_pop : pop8 uZ = 3 := by
      rw [← mask8ToFinset_card, mask8ToFinset_compl, mask8ToFinset_union]
      change (Q₁ ∪ Q₂)ᶜ.card = 3
      have hun_c := Finset.card_union_add_card_inter Q₁ Q₂
      have hcc := Finset.card_add_card_compl (Q₁ ∪ Q₂)
      rw [Fintype.card_fin] at hcc; omega
    have ht_eq : tripleFinset t = Q₁ ∩ Q₂ := by
      change mask8ToFinset (triples8At (tIdxAt uT)) = _; rw [(tIdxAt_spec uT huT_lt hov).2, mask8ToFinset_inter]; rfl
    have hZc_eq : (tripleFinset z)ᶜ = Q₁ ∪ Q₂ := by
      change (mask8ToFinset (triples8At (tIdxAt uZ)))ᶜ = _
      rw [(tIdxAt_spec uZ huZ_lt huZ_pop).2, mask8ToFinset_compl, compl_compl, mask8ToFinset_union]; rfl
    have hr1 : M.rank Q₁ ≤ 3 := by
      have hlt := M.rank_le_card Q₁; by_contra hge
      exact hext ⟨q₁, hq1lt⟩ hq1m (M.rank_eq_card_iff_indep.mp (show M.rank Q₁ = Q₁.card by omega))
    have hr2 : M.rank Q₂ ≤ 3 := by
      have hlt := M.rank_le_card Q₂; by_contra hge
      exact hext ⟨q₂, hq2lt⟩ hq2m (M.rank_eq_card_iff_indep.mp (show M.rank Q₂ = Q₂.card by omega))
    have hsub := M.rank_submodular Q₁ Q₂
    by_cases htri_case : M.rank (Q₁ ∩ Q₂) ≤ 2
    · have htri : ¬ M.Indep (tripleFinset t) := fun hind => by
        rw [ht_eq] at hind; have := M.rank_eq_card_iff_indep.mpr hind; omega
      have hext' : MatroidExtends M (m ||| star70 t) := fun q hq => by
        rw [Nat.testBit_or, Bool.or_eq_true] at hq
        exact hq.elim (hext q) (extends_star70_of_isTri M t htri q)
      exact ihl _ hext' hl
    · have hcotri : M.rank (tripleFinset z)ᶜ ≤ 3 := by rw [hZc_eq]; omega
      have hext' : MatroidExtends M (m ||| costar70 z) := fun q hq => by
        rw [Nat.testBit_or, Bool.or_eq_true] at hq
        exact hq.elim (hext q) (extends_costar70_of_isCotri M z hcotri q)
      exact ihr _ hext' hr
  | leafS p =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.1, p, hc.1.2, Or.inl (hc.2 ▸ hext)⟩
  | leafP p =>
    intro m hext hc
    simp only [verifyCert, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.1, p, hc.1.2, Or.inr (hc.2 ▸ hext)⟩

/-- Helper: given a `PerfectPairing` on an 8-element type, build an equiv `Fin 8 ≃ α` pairing
`0↔1, 2↔3, 4↔5, 6↔7`. -/
private lemma exists_fin8_pairing_equiv (hcard : Fintype.card α = 8) (P : PerfectPairing α) :
    ∃ e : Fin 8 ≃ α, ∀ i : Fin 8, P.mate (e i) = e (mate8 i) := by
  have h1 : (Finset.univ : Finset α).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨a₀, _⟩ := h1; let a₁ := P.mate a₀
  have h01 : a₀ ≠ a₁ := (P.ne_self a₀).symm
  let S₁ : Finset α := {a₀, a₁}
  have hS1c : S₁.card = 2 := Finset.card_pair h01
  have h2 : (Finset.univ \ S₁).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
  obtain ⟨a₂, ha₂⟩ := h2; let a₃ := P.mate a₂
  have h23 : a₂ ≠ a₃ := (P.ne_self a₂).symm
  have ha2_n : a₂ ∉ S₁ := (Finset.mem_sdiff.mp ha₂).2
  have ha3_n : a₃ ∉ S₁ := fun hm => by
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact ha2_n (by simp [S₁, a₁, show a₂ = P.mate a₀ from by rw [← h, P.invol]])
    · exact ha2_n (by simp [S₁, show a₂ = a₀ from by rw [← P.invol a₂, ← P.invol a₀]; exact congrArg P.mate h])
  let S₂ : Finset α := {a₀, a₁, a₂, a₃}
  have hS2c : S₂.card = 4 := by
    rw [show S₂ = insert a₂ (insert a₃ S₁) by ext x; simp [S₁, S₂]; tauto]
    rw [Finset.card_insert_of_notMem (by simp [h23, ha2_n]), Finset.card_insert_of_notMem ha3_n, hS1c]
  have h3 : (Finset.univ \ S₂).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
  obtain ⟨a₄, ha₄⟩ := h3; let a₅ := P.mate a₄
  have h45 : a₄ ≠ a₅ := (P.ne_self a₄).symm
  have ha4_n : a₄ ∉ S₂ := (Finset.mem_sdiff.mp ha₄).2
  have ha5_n : a₅ ∉ S₂ := fun hm => by
    simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact ha4_n (by simp [S₂, a₁, show a₄ = P.mate a₀ from by rw [← h, P.invol]])
    · exact ha4_n (by simp [S₂, show a₄ = a₀ from by rw [← P.invol a₄, ← P.invol a₀]; exact congrArg P.mate h])
    · exact ha4_n (by simp [S₂, a₃, show a₄ = P.mate a₂ from by rw [← h, P.invol]])
    · exact ha4_n (by simp [S₂, show a₄ = a₂ from by rw [← P.invol a₄, ← P.invol a₂]; exact congrArg P.mate h])
  let S₃ : Finset α := {a₀, a₁, a₂, a₃, a₄, a₅}
  have hS3c : S₃.card = 6 := by
    rw [show S₃ = insert a₄ (insert a₅ S₂) by ext x; simp [S₂, S₃]; tauto]
    rw [Finset.card_insert_of_notMem (by simp [h45, ha4_n]), Finset.card_insert_of_notMem ha5_n, hS2c]
  have h4 : (Finset.univ \ S₃).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
  obtain ⟨a₆, ha₆⟩ := h4; let a₇ := P.mate a₆
  have h67 : a₆ ≠ a₇ := (P.ne_self a₆).symm
  have ha6_n : a₆ ∉ S₃ := (Finset.mem_sdiff.mp ha₆).2
  have ha7_n : a₇ ∉ S₃ := fun hm => by
    simp only [S₃, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact ha6_n (by simp [S₃, a₁, show a₆ = P.mate a₀ from by rw [← h, P.invol]])
    · exact ha6_n (by simp [S₃, show a₆ = a₀ from by rw [← P.invol a₆, ← P.invol a₀]; exact congrArg P.mate h])
    · exact ha6_n (by simp [S₃, a₃, show a₆ = P.mate a₂ from by rw [← h, P.invol]])
    · exact ha6_n (by simp [S₃, show a₆ = a₂ from by rw [← P.invol a₆, ← P.invol a₂]; exact congrArg P.mate h])
    · exact ha6_n (by simp [S₃, a₅, show a₆ = P.mate a₄ from by rw [← h, P.invol]])
    · exact ha6_n (by simp [S₃, show a₆ = a₄ from by rw [← P.invol a₆, ← P.invol a₄]; exact congrArg P.mate h])
  let f : Fin 8 → α := vec8 a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇
  have himg : Finset.univ.image f = insert a₆ (insert a₇ S₃) := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, S₃, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f, vec8]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have hfinj : Function.Injective f := by
    have hcard8 : (Finset.univ.image f).card = (Finset.univ : Finset (Fin 8)).card := by
      rw [himg, Finset.card_insert_of_notMem (by simp [h67, ha6_n]), Finset.card_insert_of_notMem ha7_n, hS3c]; simp
    exact fun i j h => Finset.card_image_iff.mp hcard8 (Finset.mem_univ i) (Finset.mem_univ j) h
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩), fun i => ?_⟩
  fin_cases i
  · rfl
  · exact P.invol a₀
  · rfl
  · exact P.invol a₂
  · rfl
  · exact P.invol a₄
  · rfl
  · exact P.invol a₆

/-- Exact nonbasis matching predicate for an 8-element subset `R` of an ambient matroid `M`. -/
def MatroidMatchesMask70 (M : FinMatroid α) (R : Finset α)
    (e : Fin 8 ≃ {x : α // x ∈ R}) (mask : Nat) : Prop :=
  ∀ q : Fin 70, ¬ M.Indep ((quadFinset q).image fun i => (e i).1) ↔ mask.testBit q.val = true

abbrev IsSplit8Matroid (M : FinMatroid α) (R : Finset α) : Prop :=
  ∃ e : Fin 8 ≃ {x : α // x ∈ R}, MatroidMatchesMask70 M R e splitMask70

abbrev IsSpike8Matroid (M : FinMatroid α) (R : Finset α) : Prop :=
  ∃ e : Fin 8 ≃ {x : α // x ∈ R}, MatroidMatchesMask70 M R e spikeMask70

/-- **Astra #117 Finite Lemma 4.3 (Classification of Strict Bad Rank-4 Residuals):**
Every bad 8-element rank-4 residual satisfying strict 2-base inequalities `|X| < 2 r(X)` on all
nonempty proper subsets is isomorphic to either `S_8` (`splitMask70`) or `P_8` (`spikeMask70`). -/
theorem strict_bad_rank4_classification (M : FinMatroid α) (R : Finset α)
    (hRcard : R.card = 8) (hRrank : M.rank R = 4)
    (hstrict : ∀ X : Finset α, X ⊆ R → X.Nonempty → X ≠ R → X.card < 2 * M.rank X)
    (hbad : ¬ IsGoodMatroid (matroidRestrict M R)) :
    IsSplit8Matroid M R ∨ IsSpike8Matroid M R := by
  let MR := matroidRestrict M R
  have hMR_card : Fintype.card {x : α // x ∈ R} = 8 := by simpa [Fintype.card_coe] using hRcard
  have hMR_rank : MR.rank Finset.univ = 4 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ R}).image Subtype.val = R by ext x; simp, hRrank]
  have hex_P : ∃ P : PerfectPairing {x : α // x ∈ R}, ¬ ∃ B₀ B₁ : Finset {x : α // x ∈ R},
      MR.IsBasis B₀ Finset.univ ∧ MR.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧ ∀ x, x ∈ B₀ ↔ P.mate x ∈ B₁ := by
    by_contra hall; push Not at hall; exact hbad ⟨by rw [hMR_card, hMR_rank], hall⟩
  obtain ⟨P, hPfail⟩ := hex_P
  obtain ⟨e₀, he₀P⟩ := exists_fin8_pairing_equiv hMR_card P
  let M₀ : FinMatroid (Fin 8) := matroidTransfer MR e₀.symm
  have hM0_strict : IsStrictRank4 M₀ := by
    refine ⟨?_, fun X hXne hXnu => ?_⟩
    · rw [matroidTransfer_rank, show (Finset.univ : Finset (Fin 8)).image e₀.symm.symm = Finset.univ by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact ⟨e₀.symm x, by simp⟩, hMR_rank]
    · rw [matroidTransfer_rank, matroidRestrict_rank, Finset.image_image]
      let Y : Finset α := X.image (fun i => (e₀ i).1)
      have hYsub : Y ⊆ R := fun y hy => by rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact (e₀ i).2
      have hYne : Y.Nonempty := hXne.image _
      have hYnu : Y ≠ R := fun h => hXnu (by
        ext i; simp only [Finset.mem_univ, iff_true]
        have : (e₀ i).1 ∈ Y := by rw [h]; exact (e₀ i).2
        rcases Finset.mem_image.mp this with ⟨j, hj, hje⟩
        have hji : j = i := e₀.injective (Subtype.ext hje)
        exact hji ▸ hj)
      have hYc : Y.card = X.card := Finset.card_image_of_injective _ (fun a b h => e₀.injective (Subtype.ext h))
      have h := hstrict Y hYsub hYne hYnu
      rw [hYc] at h
      exact h
  let bfn : Fin 8 → Bool := fun i => decide (¬ M₀.Indep (mask8ToFinset (trans4Mask i.val)))
  let s : Fin 256 := ⟨maskOf8 (bfn 0) (bfn 1) (bfn 2) (bfn 3) (bfn 4) (bfn 5) (bfn 6) (bfn 7), maskOf8_lt _ _ _ _ _ _ _ _⟩
  have hs_bit : ∀ i : Fin 8, s.val.testBit i.val = bfn i := fun i => by
    dsimp only [s]; rw [maskOf8_testBit]; fin_cases i <;> rfl
  have hM0_seed : MatroidExtends M₀ (seedMask70 s.val) := by
    have hgo : ∀ (n : Nat), n ≤ 8 → ∀ (acc : Nat), MatroidExtends M₀ acc → MatroidExtends M₀ (seedMask70Go s.val n acc) := by
      intro n
      induction n with
      | zero => intro _ acc hacc; exact hacc
      | succ k ih =>
        intro hk acc hacc
        dsimp only [seedMask70Go]
        apply ih (by omega)
        intro q hq
        rw [Nat.testBit_or, Bool.or_eq_true] at hq
        rcases hq with h1 | h2
        · exact hacc q h1
        · have hqi := (testBit_one_shiftLeft _ _).mp h2
          let kf : Fin 8 := ⟨k, by omega⟩
          let x : Fin 16 := if s.val.testBit k then ⟨k, by omega⟩ else ⟨15 ^^^ k,
            Nat.xor_lt_two_pow (n := 4) (by decide) (by omega)⟩
          have hx_sp := trans4Mask_spec x
          have hq_spec := qIdxAt_spec (trans4Mask x.val) hx_sp.1 hx_sp.2.1
          have hqf : quadFinset q = mask8ToFinset (trans4Mask x.val) := by
            change mask8ToFinset (quads8At q.val) = _
            have hqeq : q.val = qIdxAt (trans4Mask x.val) := by
              rw [← hqi]; dsimp only [x]; split_ifs <;> rfl
            rw [hqeq, hq_spec.2]
          rw [hqf]
          by_cases hsk : s.val.testBit k = true
          · have hxe : x.val = k := by dsimp only [x]; rw [ite_eq_left hsk]
            rw [hxe]
            have hb : bfn kf = true := (hs_bit kf).symm.trans hsk
            exact of_decide_eq_true hb
          · have hxe : x.val = 15 ^^^ k := by dsimp only [x]; rw [ite_eq_right hsk]
            rw [hxe]
            have hskf : bfn kf = false := Bool.eq_false_iff.mpr fun h => hsk ((hs_bit kf).trans h)
            have hi0 : M₀.Indep (mask8ToFinset (trans4Mask k)) := not_not.mp (of_decide_eq_false hskf)
            intro hi1
            have hsp0 := trans4Mask_spec ⟨k, by omega⟩
            let B₀ := (mask8ToFinset (trans4Mask k)).image e₀
            let B₁ := (mask8ToFinset (trans4Mask (15 ^^^ k))).image e₀
            have hB0_ind : MR.Indep B₀ := by
              change MR.Indep ((mask8ToFinset (trans4Mask k)).image e₀.symm.symm) at hi0
              simpa [B₀, Equiv.symm_symm] using hi0
            have hB1_ind : MR.Indep B₁ := by
              change MR.Indep ((mask8ToFinset (trans4Mask (15 ^^^ k))).image e₀.symm.symm) at hi1
              simpa [B₁, Equiv.symm_symm] using hi1
            have hB0c : B₀.card = 4 := by
              rw [Finset.card_image_of_injective _ e₀.injective, mask8ToFinset_card, hsp0.2.1]
            have hB1c : B₁.card = 4 := by
              have hsp1 := trans4Mask_spec ⟨15 ^^^ k, Nat.xor_lt_two_pow (n := 4) (by decide) (by omega)⟩
              rw [Finset.card_image_of_injective _ e₀.injective, mask8ToFinset_card, hsp1.2.1]
            refine hPfail ⟨B₀, B₁,
              (MR.isBasis_iff_card_eq_rank (Finset.subset_univ _) hB0_ind).mpr (hB0c.trans hMR_rank.symm),
              (MR.isBasis_iff_card_eq_rank (Finset.subset_univ _) hB1_ind).mpr (hB1c.trans hMR_rank.symm),
              disjoint_image_of_inj e₀.injective (mask8ToFinset_disj_of_land hsp0.2.2.1),
              by rw [← Finset.image_union, ← mask8ToFinset_union, hsp0.2.2.2.1]
                 ext y; simp only [Finset.mem_image, Finset.mem_univ, iff_true]
                 refine ⟨e₀.symm y, mem_mask8ToFinset.mpr ?_, e₀.apply_symm_apply y⟩
                 exact fin8_255_bit _,
              fun y => ?_⟩
            obtain ⟨i, rfl⟩ := e₀.surjective y
            rw [he₀P i]
            simp only [B₀, B₁, Finset.mem_image, e₀.injective.eq_iff, exists_eq_right, mem_mask8ToFinset]
            have hcompl : (trans4Mask (15 ^^^ k)).testBit (mate8 i).val = !(trans4Mask k).testBit (mate8 i).val := by
              have hdisj := congrArg (fun n => n.testBit (mate8 i).val) hsp0.2.2.1
              have hun := congrArg (fun n => n.testBit (mate8 i).val) hsp0.2.2.2.1
              have h255 : (255 : Nat).testBit (mate8 i).val = true := fin8_255_bit (mate8 i)
              rw [Nat.testBit_and, Nat.zero_testBit] at hdisj
              rw [Nat.testBit_or, h255] at hun
              cases h1 : (trans4Mask k).testBit (mate8 i).val <;> cases h2 : (trans4Mask (15 ^^^ k)).testBit (mate8 i).val <;>
                rw [h1, h2] at hdisj hun <;> first | rfl | exact absurd hdisj (by decide) | exact absurd hun (by decide)
            have hsp0i : (trans4Mask k).testBit i.val = !(trans4Mask k).testBit (mate8 i).val := hsp0.2.2.2.2 i
            rw [hcompl, hsp0i]
    exact hgo 8 le_rfl 0 (fun q hq => by simp at hq)
  have hsw := seedWits_valid s
  dsimp only at hsw
  obtain ⟨hri_lt, hb4_val, hb4_eq⟩ := hsw
  let w := seedWitAt s.val
  let ri := w % 8; let pi := (w / 8) % 24; let fl := w / 192
  let σ₁ := equivOfPerm8 (b4Perm pi fl) hb4_val
  let M₁ := matroidTransfer M₀ σ₁.symm
  have hM1_strict : IsStrictRank4 M₁ := isStrictRank4_transfer M₀ hM0_strict σ₁.symm
  have hM1_ext : MatroidExtends M₁ (repMaskAt ri) :=
    matroidExtends_transfer M₀ (b4Perm pi fl) (repMaskAt ri) hb4_val (hb4_eq.symm ▸ hM0_seed)
  obtain ⟨_, p, hp_val, hleaf⟩ :=
    verifyCert_sound M₁ hM1_strict true (repTreeFn ri) (repMaskAt ri)
      hM1_ext (repTrees_valid ⟨ri, hri_lt⟩)
  let σ₂ := equivOfPerm8 p hp_val
  let M₂ := matroidTransfer M₁ σ₂.symm
  have hM2_strict : IsStrictRank4 M₂ := isStrictRank4_transfer M₁ hM1_strict σ₂.symm
  let eFinal : Fin 8 ≃ {x : α // x ∈ R} := (σ₂.trans σ₁).trans e₀
  have hM2_ind_iff : ∀ S : Finset (Fin 8), M₂.Indep S ↔ M.Indep (S.image fun i => (eFinal i).1) := fun S => by
    change MR.Indep (((S.image σ₂.symm.symm).image σ₁.symm.symm).image e₀.symm.symm) ↔ _
    simp only [Equiv.symm_symm, Finset.image_image]
    change M.Indep ((S.image (e₀ ∘ σ₁ ∘ σ₂)).image Subtype.val) ↔ _
    rw [Finset.image_image]; rfl
  rcases hleaf with hS | hP
  · left
    have hM2_ext : MatroidExtends M₂ splitMask70 := matroidExtends_transfer M₁ p splitMask70 hp_val hS
    refine ⟨eFinal, fun q => ⟨fun hdep => ?_, fun hbit => (hM2_ind_iff (quadFinset q)).not.mp (hM2_ext q hbit)⟩⟩
    by_contra hnot
    have hfalse : splitMask70.testBit q.val = false := Bool.eq_false_iff.mpr hnot
    have ht := splitExtraTrees_valid q hfalse
    have hext' : MatroidExtends M₂ (splitMask70 ||| (1 <<< q.val)) := fun q' hq' => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hq'
      rcases hq' with h1 | h2
      · exact hM2_ext q' h1
      · have hqq' : q' = q := Fin.ext ((testBit_one_shiftLeft q.val q'.val).mp h2).symm
        rw [hqq']; exact (hM2_ind_iff (quadFinset q)).not.mpr hdep
    have hcontra := (verifyCert_sound M₂ hM2_strict false (splitExtraTreeFn q.val) _ hext' ht).1
    cases hcontra
  · right
    have hM2_ext : MatroidExtends M₂ spikeMask70 := matroidExtends_transfer M₁ p spikeMask70 hp_val hP
    refine ⟨eFinal, fun q => ⟨fun hdep => ?_, fun hbit => (hM2_ind_iff (quadFinset q)).not.mp (hM2_ext q hbit)⟩⟩
    by_contra hnot
    have hfalse : spikeMask70.testBit q.val = false := Bool.eq_false_iff.mpr hnot
    have ht := spikeExtraTrees_valid q hfalse
    have hext' : MatroidExtends M₂ (spikeMask70 ||| (1 <<< q.val)) := fun q' hq' => by
      rw [Nat.testBit_or, Bool.or_eq_true] at hq'
      rcases hq' with h1 | h2
      · exact hM2_ext q' h1
      · have hqq' : q' = q := Fin.ext ((testBit_one_shiftLeft q.val q'.val).mp h2).symm
        rw [hqq']; exact (hM2_ind_iff (quadFinset q)).not.mpr hdep
    have hcontra := (verifyCert_sound M₂ hM2_strict false (spikeExtraTreeFn q.val) _ hext' ht).1
    cases hcontra

/-! ### Replacement Table (Astra #117 Table 5.1) -/

/-- General simplicity killer: in a simple matroid, two distinct points `x ≠ y` cannot both lie
on the line `cl(l)` (`|l| = 2`) and on the plane `cl(h)` (`|h| = 3`) when `r(l ∪ h) = 4`. -/
private lemma not_same_line_and_plane_of_simple (M : FinMatroid α)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    {x y : α} (hxy : x ≠ y) {l h : Finset α}
    (hlc : l.card = 2) (hhc : h.card = 3)
    (hxl : x ∈ M.closure l) (hyl : y ∈ M.closure l)
    (hxh : x ∈ M.closure h) (hyh : y ∈ M.closure h)
    (hr4 : 4 ≤ M.rank (l ∪ h)) : False := by
  have hxy_ind : M.Indep {x, y} := hsimple x y hxy
  have hxy_sub_l : ({x, y} : Finset α) ⊆ M.closure l := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxl
    · rw [Finset.mem_singleton.mp hz']; exact hyl
  have hxy_sub_h : ({x, y} : Finset α) ⊆ M.closure h := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxh
    · rw [Finset.mem_singleton.mp hz']; exact hyh
  have hrl : M.rank l = 2 := by
    apply le_antisymm ((M.rank_le_card l).trans (le_of_eq hlc))
    calc 2 = ({x, y} : Finset α).card := (Finset.card_pair hxy).symm
      _ ≤ M.rank (M.closure l) := M.card_le_rank hxy_sub_l hxy_ind
      _ = M.rank l := M.rank_closure l
  have hcl_eq : M.closure {x, y} = M.closure l :=
    M.closure_eq_of_indep_subset_closure hxy_ind hxy_sub_l (by rw [Finset.card_pair hxy, hrl])
  have hl_sub_h : l ⊆ M.closure h := fun z hz => by
    have hz1 : z ∈ M.closure {x, y} := hcl_eq.symm ▸ M.subset_closure l hz
    have hsub := M.closure_mono hxy_sub_h
    rw [M.closure_idem] at hsub
    exact hsub hz1
  have hlh_sub : l ∪ h ⊆ M.closure h := Finset.union_subset hl_sub_h (M.subset_closure h)
  have hle3 : M.rank (l ∪ h) ≤ 3 := calc
    M.rank (l ∪ h) ≤ M.rank (M.closure h) := M.rank_mono hlh_sub
    _ = M.rank h := M.rank_closure h
    _ ≤ h.card := M.rank_le_card h
    _ = 3 := hhc
  omega

private lemma countP_range_eq_card (p : Nat → Bool) (n : Nat) :
    (List.range n).countP p = ((Finset.range n).filter fun k => p k = true).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Finset.range_add_one,
        Finset.filter_insert]
    by_cases hp : p k = true
    · rw [hp]; simp [ih]
    · have hpf : p k = false := Bool.eq_false_iff.mpr hp
      rw [hpf]; simp [ih]

private lemma nbCountAvoid_eq_card (mask : Nat) (y : Fin 8) :
    nbCountAvoid mask y.val =
      (Finset.univ.filter fun q : Fin 70 => mask.testBit q.val = true ∧ !(quadMask q).testBit y.val).card := by
  unfold nbCountAvoid
  rw [countP_range_eq_card]
  refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hk).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1, by simp [quadMask, this.2]⟩⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun q hq => ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q.isLt, by
      have := (Finset.mem_filter.mp hq).2
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨this.1, by simpa [quadMask] using this.2⟩⟩, rfl⟩)

private lemma nbDegAvoid_eq_card (mask : Nat) (y v : Fin 8) :
    nbDegAvoid mask y.val v.val =
      (Finset.univ.filter fun q : Fin 70 =>
        mask.testBit q.val = true ∧ !(quadMask q).testBit y.val ∧ (quadMask q).testBit v.val).card := by
  unfold nbDegAvoid
  rw [countP_range_eq_card]
  refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hk).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1.1, by simp [quadMask, this.1.2], by simpa [quadMask] using this.2⟩⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun q hq => ⟨q.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q.isLt, by
      have := (Finset.mem_filter.mp hq).2
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨this.1, by simpa [quadMask] using this.2.1⟩, by simpa [quadMask] using this.2.2⟩⟩, rfl⟩)

private lemma nbDeg5Count_eq_card (mask : Nat) (y : Fin 8) :
    nbDeg5Count mask y.val =
      (Finset.univ.filter fun v : Fin 8 => v ≠ y ∧ nbDegAvoid mask y.val v.val = 5).card := by
  unfold nbDeg5Count
  rw [countP_range_eq_card]
  refine Finset.card_bij (fun k hk => ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1⟩)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp hk).2
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at this
      exact ⟨fun h => this.1 (congrArg Fin.val h), this.2⟩⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun v hv => ⟨v.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr v.isLt, by
      have := (Finset.mem_filter.mp hv).2
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨fun h => this.1 (Fin.ext h), this.2⟩⟩, rfl⟩)

private lemma del_invariants_of_perm (oldMask newMask : Nat) (y : Fin 8) (σ : Equiv.Perm (Fin 8))
    (hagree : ∀ q q' : Fin 70, quadFinset q' = (quadFinset q).image σ → y ∉ quadFinset q' →
      (oldMask.testBit q'.val = true ↔ newMask.testBit q.val = true)) :
    nbCountAvoid newMask (σ.symm y).val = nbCountAvoid oldMask y.val ∧
    (∀ v : Fin 8, nbDegAvoid newMask (σ.symm y).val (σ.symm v).val = nbDegAvoid oldMask y.val v.val) ∧
    nbDeg5Count newMask (σ.symm y).val = nbDeg5Count oldMask y.val := by
  let mapQ : Fin 70 → Fin 70 := fun q =>
    ⟨qIdxAt (permMask8 (encodePerm8 σ) (quadMask q)),
      (qIdxAt_spec _ (permMask8_lt_256 _ _) (by
        rw [← mask8ToFinset_card, permMask8_eq_image _ σ (permApplyNat_encodePerm8 σ),
            Finset.card_image_of_injective _ σ.injective]
        rw [mask8ToFinset_card, (quads8_spec q).2])).1⟩
  have hmapQ_fs : ∀ q : Fin 70, quadFinset (mapQ q) = (quadFinset q).image σ := fun q => by
    change mask8ToFinset (quads8At (qIdxAt (permMask8 (encodePerm8 σ) (quadMask q)))) = _
    rw [(qIdxAt_spec _ (permMask8_lt_256 _ _) (by
      rw [← mask8ToFinset_card, permMask8_eq_image _ σ (permApplyNat_encodePerm8 σ),
          Finset.card_image_of_injective _ σ.injective]
      rw [mask8ToFinset_card, (quads8_spec q).2])).2,
      permMask8_eq_image _ σ (permApplyNat_encodePerm8 σ)]
    rfl
  have hmapQ_inj : Function.Injective mapQ := fun q₁ q₂ h => by
    have hfs : (quadFinset q₁).image σ = (quadFinset q₂).image σ := by rw [← hmapQ_fs q₁, ← hmapQ_fs q₂, h]
    have hqfs : quadFinset q₁ = quadFinset q₂ := by
      ext i; have := Finset.ext_iff.mp hfs (σ i); simpa [σ.injective.eq_iff] using this
    have hqm : quadMask q₁ = quadMask q₂ := by
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 8
      · have h1 := Finset.ext_iff.mp hqfs ⟨i, hi⟩
        simp only [quadFinset, mem_mask8ToFinset] at h1; exact Bool.eq_iff_iff.mpr h1
      · rw [testBit_false_of_lt_256 (quads8_spec q₁).1 hi,
            testBit_false_of_lt_256 (quads8_spec q₂).1 hi]
    exact Fin.ext (by rw [← qIdxAt_quadMask q₁, ← qIdxAt_quadMask q₂, hqm])
  have hmapQ_surj : Function.Surjective mapQ :=
    ((Fintype.bijective_iff_injective_and_card mapQ).mpr ⟨hmapQ_inj, rfl⟩).2
  have hmem_iff : ∀ (q : Fin 70) (v : Fin 8), (quadMask (mapQ q)).testBit v.val = true ↔ (quadMask q).testBit (σ.symm v).val = true := fun q v => by
    have h1 := Finset.ext_iff.mp (hmapQ_fs q) v
    simp only [quadFinset, mem_mask8ToFinset, Finset.mem_image] at h1
    rw [h1]
    exact ⟨fun ⟨a, ha, hav⟩ => by rw [← hav, σ.symm_apply_apply]; exact ha,
           fun h => ⟨σ.symm v, h, σ.apply_symm_apply v⟩⟩
  have hc1 : nbCountAvoid newMask (σ.symm y).val = nbCountAvoid oldMask y.val := by
    rw [nbCountAvoid_eq_card, nbCountAvoid_eq_card]
    refine Finset.card_bij (fun q _ => mapQ q)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨_, hm, hny⟩
        have hny' : y ∉ quadFinset (mapQ q) := fun hm' => by
          have := (hmem_iff q y).mp (mem_mask8ToFinset.mp hm'); simp_all
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hagree q (mapQ q) (hmapQ_fs q) hny').mpr hm, ?_⟩
        simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h => hny' (mem_mask8ToFinset.mpr h))
      (fun _ _ _ _ h => hmapQ_inj h)
      (fun q' hq' => by
        obtain ⟨q, rfl⟩ := hmapQ_surj q'
        rcases Finset.mem_filter.mp hq' with ⟨_, hm, hny⟩
        have hny' : y ∉ quadFinset (mapQ q) := fun hm' => by
          have := mem_mask8ToFinset.mp hm'; simp_all
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hagree q (mapQ q) (hmapQ_fs q) hny').mp hm, ?_⟩, rfl⟩
        simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h => hny' (mem_mask8ToFinset.mpr ((hmem_iff q y).mpr h)))
  have hc2 : ∀ v : Fin 8, nbDegAvoid newMask (σ.symm y).val (σ.symm v).val = nbDegAvoid oldMask y.val v.val := fun v => by
    rw [nbDegAvoid_eq_card, nbDegAvoid_eq_card]
    refine Finset.card_bij (fun q _ => mapQ q)
      (fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨_, hm, hny, hv⟩
        have hny' : y ∉ quadFinset (mapQ q) := fun hm' => by
          have := (hmem_iff q y).mp (mem_mask8ToFinset.mp hm'); simp_all
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hagree q (mapQ q) (hmapQ_fs q) hny').mpr hm,
          by simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h => hny' (mem_mask8ToFinset.mpr h),
          (hmem_iff q v).mpr hv⟩)
      (fun _ _ _ _ h => hmapQ_inj h)
      (fun q' hq' => by
        obtain ⟨q, rfl⟩ := hmapQ_surj q'
        rcases Finset.mem_filter.mp hq' with ⟨_, hm, hny, hv⟩
        have hny' : y ∉ quadFinset (mapQ q) := fun hm' => by
          have := mem_mask8ToFinset.mp hm'; simp_all
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hagree q (mapQ q) (hmapQ_fs q) hny').mp hm,
          by simp only [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr fun h => hny' (mem_mask8ToFinset.mpr ((hmem_iff q y).mpr h)),
          (hmem_iff q v).mp hv⟩, rfl⟩)
  have hc3 : nbDeg5Count newMask (σ.symm y).val = nbDeg5Count oldMask y.val := by
    rw [nbDeg5Count_eq_card, nbDeg5Count_eq_card]
    refine Finset.card_bij (fun v _ => σ v)
      (fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨_, hne, hd5⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (by rw [← h, σ.symm_apply_apply]), ?_⟩
        have := hc2 (σ v); rw [σ.symm_apply_apply] at this; exact this.symm.trans hd5)
      (fun _ _ _ _ h => σ.injective h)
      (fun v hv => by
        rcases Finset.mem_filter.mp hv with ⟨_, hne, hd5⟩
        exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (by rw [← σ.apply_symm_apply v, h, σ.apply_symm_apply]), (hc2 v).trans hd5⟩, σ.apply_symm_apply v⟩)
  exact ⟨hc1, hc2, hc3⟩

private lemma mem_closure_of_tri_mask (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {x : α // x ∈ R})
    (mask : Nat) (hmatch : MatroidMatchesMask70 M R e mask) (hM_rank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (htri : hasTriMask mask (tIdxAt (maskOf8
      (0 == a.val || 0 == b.val || 0 == c.val) (1 == a.val || 1 == b.val || 1 == c.val)
      (2 == a.val || 2 == b.val || 2 == c.val) (3 == a.val || 3 == b.val || 3 == c.val)
      (4 == a.val || 4 == b.val || 4 == c.val) (5 == a.val || 5 == b.val || 5 == c.val)
      (6 == a.val || 6 == b.val || 6 == c.val) (7 == a.val || 7 == b.val || 7 == c.val))) = true) :
    (e a).1 ∈ M.closure {(e b).1, (e c).1} := by
  let u := maskOf8
    (0 == a.val || 0 == b.val || 0 == c.val) (1 == a.val || 1 == b.val || 1 == c.val)
    (2 == a.val || 2 == b.val || 2 == c.val) (3 == a.val || 3 == b.val || 3 == c.val)
    (4 == a.val || 4 == b.val || 4 == c.val) (5 == a.val || 5 == b.val || 5 == c.val)
    (6 == a.val || 6 == b.val || 6 == c.val) (7 == a.val || 7 == b.val || 7 == c.val)
  have hu_lt : u < 256 := maskOf8_lt _ _ _ _ _ _ _ _
  have hu_fs : mask8ToFinset u = {a, b, c} := by
    ext i; rw [mem_mask8ToFinset]; dsimp only [u]; rw [maskOf8_testBit]
    fin_cases i <;> simp [vec8, Fin.ext_iff, or_assoc]
  have hu_pop : pop8 u = 3 := by
    rw [← mask8ToFinset_card u, hu_fs,
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have ht_sp := tIdxAt_spec u hu_lt hu_pop
  let t : Fin 56 := ⟨tIdxAt u, ht_sp.1⟩
  have ht_fs : tripleFinset t = {a, b, c} := by
    change mask8ToFinset (triples8At (tIdxAt u)) = _; rw [ht_sp.2, hu_fs]
  have hdep : ¬ M.Indep {(e a).1, (e b).1, (e c).1} := by
    intro hind
    have hsubR : ({(e a).1, (e b).1, (e c).1} : Finset α) ⊆ R := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> exact (e _).2
    obtain ⟨B, hBsub, hBbas⟩ := M.exists_basis_superset hsubR hind
    have hBc : B.card = 4 := ((M.isBasis_iff_card_eq_rank hBbas.1 hBbas.2.1).mp hBbas).trans hM_rank
    let S : Finset (Fin 8) := Finset.univ.filter fun i => (e i).1 ∈ B
    have hSimg : S.image (fun i => (e i).1) = B := by
      ext z; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hiz⟩ => hiz ▸ hi, fun hz => ⟨e.symm ⟨z, hBbas.1 hz⟩, by simpa using hz, by simp⟩⟩
    have hSc : S.card = 4 := by
      rw [← hSimg, Finset.card_image_of_injective _ (fun i j h => e.injective (Subtype.ext h))] at hBc; exact hBc
    obtain ⟨q, hq⟩ := exists_quadFinset_eq S hSc
    have hTsubQ : tripleFinset t ⊆ quadFinset q := by
      rw [ht_fs, hq]; intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBsub ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp
    have hland : (tripleMask t &&& quadMask q) = tripleMask t := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 8
      · by_cases htb : (tripleMask t).testBit i = true
        · have hmem : (⟨i, hi⟩ : Fin 8) ∈ tripleFinset t := mem_mask8ToFinset.mpr htb
          rw [htb, mem_mask8ToFinset.mp (hTsubQ hmem)]; rfl
        · rw [Bool.eq_false_iff.mpr htb]; rfl
      · rw [testBit_false_of_lt_256 (triples8_spec t).1 hi]; simp
    have hstar : (star70 t).testBit q.val = true := (star70_spec t q).mpr hland
    have hm_bit : mask.testBit q.val = true :=
      testBit_of_land_eq (by rw [Nat.and_comm]; exact beq_iff_eq.mp htri) q.val hstar
    exact (hmatch q).mpr hm_bit (by rw [hq, hSimg]; exact hBbas.2.1)
  have hbc_ind : M.Indep {(e b).1, (e c).1} := hsimple _ _ (fun h => hbc (e.injective (Subtype.ext h)))
  have ha_not : (e a).1 ∉ ({(e b).1, (e c).1} : Finset α) := fun h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> [exact hab (e.injective (Subtype.ext h)); exact hac (e.injective (Subtype.ext h))]
  exact (M.mem_closure_iff_of_indep hbc_ind ha_not).mpr hdep

private lemma replacement_setup (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (oldMask : Nat) (hmatch : MatroidMatchesMask70 M R e oldMask)
    (y : Fin 8) (x : α) (hxR : x ∉ R)
    (newMask : Nat) (e' : Fin 8 ≃ {z : α // z ∈ insert x (R.erase (e y).1)})
    (hmatch' : MatroidMatchesMask70 M (insert x (R.erase (e y).1)) e' newMask) :
    ∃ σ : Equiv.Perm (Fin 8),
      (∀ i : Fin 8, (e' i).1 = if σ i = y then x else (e (σ i)).1) ∧
      (∀ q : Fin 70, ¬ M.Indep ((quadFinset q).image (fun i => if i = y then x else (e i).1)) ↔
        (permMask70 (encodePerm8 σ) newMask).testBit q.val = true) ∧
      (∀ q q' : Fin 70, quadFinset q' = (quadFinset q).image σ → y ∉ quadFinset q' →
        (oldMask.testBit q'.val = true ↔ newMask.testBit q.val = true)) ∧
      (∀ q : Fin 70, (!(quadMask q).testBit y.val) = true →
        (permMask70 (encodePerm8 σ) newMask).testBit q.val = oldMask.testBit q.val) := by
  let R' := insert x (R.erase (e y).1)
  let f : Fin 8 → α := fun i => if i = y then x else (e i).1
  have hfinj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    by_cases ha : a = y <;> by_cases hb : b = y
    · exact ha.trans hb.symm
    · simp only [ha, hb, ite_true, ite_false] at hab; exact absurd (hab ▸ (e b).2) hxR
    · simp only [ha, hb, ite_true, ite_false] at hab; exact absurd (hab.symm ▸ (e a).2) hxR
    · simp only [ha, hb, ite_false] at hab; exact e.injective (Subtype.ext hab)
  have hfmem : ∀ i : Fin 8, f i ∈ R' := fun i => by
    dsimp only [f, R']; split_ifs with hi
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hi (e.injective (Subtype.ext h)), (e i).2⟩)
  have hR'card : Fintype.card {z : α // z ∈ R'} = 8 := (Fintype.card_congr e').symm.trans (Fintype.card_fin 8)
  let g : Fin 8 ≃ {z : α // z ∈ R'} := Equiv.ofBijective (fun i => ⟨f i, hfmem i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hfinj (congrArg Subtype.val h), by simp [hR'card]⟩)
  let σ : Equiv.Perm (Fin 8) := e'.trans g.symm
  have hf_eq : ∀ i : Fin 8, (e' i).1 = f (σ i) := fun i => by
    change (e' i).1 = (g (g.symm (e' i))).1; simp
  have hperm_iff : ∀ q : Fin 70, ¬ M.Indep ((quadFinset q).image f) ↔
      (permMask70 (encodePerm8 σ) newMask).testBit q.val = true := fun q => by
    obtain ⟨q₀, hq₀⟩ := exists_quadFinset_eq ((quadFinset q).image σ.symm)
      (by rw [Finset.card_image_of_injective _ σ.symm.injective]
          change (mask8ToFinset (quadMask q)).card = 4
          rw [mask8ToFinset_card, (quads8_spec q).2])
    have himg : quadFinset q = (quadFinset q₀).image σ := by
      rw [hq₀, Finset.image_image, show (σ ∘ σ.symm) = id from funext σ.apply_symm_apply, Finset.image_id]
    rw [permMask70_image_iff (encodePerm8 σ) newMask σ (permApplyNat_encodePerm8 σ) q₀ q himg]
    have hfimg : (quadFinset q).image f = (quadFinset q₀).image (fun i => (e' i).1) := by
      rw [himg, Finset.image_image]; exact Finset.image_congr fun i _ => (hf_eq i).symm
    rw [hfimg]; exact hmatch' q₀
  have hagree : ∀ q q' : Fin 70, quadFinset q' = (quadFinset q).image σ → y ∉ quadFinset q' →
      (oldMask.testBit q'.val = true ↔ newMask.testBit q.val = true) := fun q q' himg hny => by
    rw [← permMask70_image_iff (encodePerm8 σ) newMask σ (permApplyNat_encodePerm8 σ) q q' himg,
        ← hperm_iff q', ← hmatch q']
    have hfeq : (quadFinset q').image f = (quadFinset q').image (fun i => (e i).1) :=
      Finset.image_congr fun i hi => by
        dsimp only [f]; split_ifs with hiy
        · exact absurd (hiy ▸ Finset.mem_coe.mp hi) hny
        · rfl
    rw [hfeq]
  have havoid : ∀ q : Fin 70, (!(quadMask q).testBit y.val) = true →
      (permMask70 (encodePerm8 σ) newMask).testBit q.val = oldMask.testBit q.val := fun q hny => by
    apply Bool.eq_iff_iff.mpr
    rw [← hperm_iff q, ← hmatch q]
    have hny' : y ∉ quadFinset q := fun hm => by
      have := mem_mask8ToFinset.mp hm; simp_all
    have hfeq : (quadFinset q).image f = (quadFinset q).image (fun i => (e i).1) :=
      Finset.image_congr fun i hi => by
        dsimp only [f]; split_ifs with hiy
        · exact absurd (hiy ▸ Finset.mem_coe.mp hi) hny'
        · rfl
    rw [hfeq]
  exact ⟨σ, hf_eq, hperm_iff, hagree, havoid⟩

private noncomputable def replacementEquiv (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (y : Fin 8) (x : α) (hxR : x ∉ R) :
    Fin 8 ≃ {z : α // z ∈ insert x (R.erase (e y).1)} :=
  let R' := insert x (R.erase (e y).1)
  let f : Fin 8 → α := fun i => if i = y then x else (e i).1
  have hfinj : Function.Injective f := fun a b hab => by
    dsimp only [f] at hab
    by_cases ha : a = y <;> by_cases hb : b = y
    · exact ha.trans hb.symm
    · simp only [ha, hb, ite_true, ite_false] at hab; exact absurd (hab ▸ (e b).2) hxR
    · simp only [ha, hb, ite_true, ite_false] at hab; exact absurd (hab.symm ▸ (e a).2) hxR
    · simp only [ha, hb, ite_false] at hab; exact e.injective (Subtype.ext hab)
  have hfmem : ∀ i : Fin 8, f i ∈ R' := fun i => by
    dsimp only [f, R']; split_ifs with hi
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hi (e.injective (Subtype.ext h)), (e i).2⟩)
  have hRcard : R.card = 8 := by rw [← Fintype.card_coe]; exact (Fintype.card_congr e).symm.trans (Fintype.card_fin 8)
  have hR'c : Fintype.card {z : α // z ∈ R'} = 8 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem (fun h => hxR (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem (e y).2, hRcard]
  Equiv.ofBijective (fun i => ⟨f i, hfmem i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h => hfinj (congrArg Subtype.val h), by rw [Fintype.card_fin]; exact hR'c.symm⟩)

omit [Fintype α] in
private lemma replacementEquiv_apply (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (y : Fin 8) (x : α) (hxR : x ∉ R) (i : Fin 8) :
    (replacementEquiv R e y x hxR i).1 = if i = y then x else (e i).1 := rfl

/-- **Table 5.1 Row 1 (`P_8` slot 2):** Replacing slot `2` of `P_8` by an outside point `x ∉ R`
in a simple ambient matroid can NEVER yield `S_8` or `P_8`! -/
theorem spike_del2_no_replacement (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e spikeMask70)
    (hRrank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    (x : α) (hxR : x ∉ R)
    (hR'rank : M.rank (insert x (R.erase (e 2).1)) = 4) :
    ¬ (IsSplit8Matroid M (insert x (R.erase (e 2).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e 2).1))) := by
  rintro (⟨e', hm'⟩ | ⟨e', hm'⟩)
  · obtain ⟨σ, _, _, hagree, _⟩ := replacement_setup M R e spikeMask70 hmatch 2 x hxR splitMask70 e' hm'
    have hc := (del_invariants_of_perm spikeMask70 splitMask70 2 σ hagree).1
    rw [nbCountAvoid_split, nbCountAvoid_spike] at hc; norm_num at hc
  · obtain ⟨σ, _, hperm_iff, hagree, havoid⟩ := replacement_setup M R e spikeMask70 hmatch 2 x hxR spikeMask70 e' hm'
    obtain ⟨hc1, hc2, _⟩ := del_invariants_of_perm spikeMask70 spikeMask70 2 σ hagree
    rw [nbCountAvoid_spike, nbCountAvoid_spike] at hc1
    have hsym2 : σ.symm 2 = 2 := by
      have h := hc1
      have hrhs : (if (2 : Fin 8).val = 2 then 5 else if (2 : Fin 8).val = 3 then 15 else 10) = 5 := rfl
      rw [hrhs] at h
      exact Fin.ext (by split_ifs at h with h1 h2 <;> [exact h1; omega; omega])
    have hσ2 : σ 2 = 2 := calc σ 2 = σ (σ.symm 2) := congrArg σ hsym2.symm
      _ = 2 := σ.apply_symm_apply 2
    have hσ3 : σ 3 = 3 := by
      have hdeg := hc2 3
      rw [hsym2] at hdeg
      change nbDegAvoid spikeMask70 2 (σ.symm 3).val = nbDegAvoid spikeMask70 2 (3 : Fin 8).val at hdeg
      have hne3 : σ.symm 3 ≠ 2 := fun h => by
        have := congrArg σ h; rw [σ.apply_symm_apply, hσ2] at this; exact absurd this (by decide)
      rw [nbDegAvoid_spike2 _ hne3, nbDegAvoid_spike2 3 (by decide)] at hdeg
      have hrhs : (if (3 : Fin 8).val = 3 then 2 else 3) = 2 := rfl
      rw [hrhs] at hdeg
      have hsym3 : σ.symm 3 = 3 := Fin.ext (by split_ifs at hdeg with h1 <;> [exact h1; omega])
      exact calc σ 3 = σ (σ.symm 3) := congrArg σ hsym3.symm
        _ = 3 := σ.apply_symm_apply 3
    let qA : Fin 70 := ⟨qIdxAt 169, (qIdxAt_spec 169 (by decide) (by decide)).1⟩
    have hqA_m : quadMask qA = 169 := (qIdxAt_spec 169 (by decide) (by decide)).2
    have hqA_sp : spikeMask70.testBit qA.val = true ∧ !(quadMask qA).testBit 2 ∧ (quadMask qA).testBit 3 :=
      (spike_del2_deg3_quads qA).mpr (Or.inl hqA_m)
    obtain ⟨qA', hqA'⟩ := exists_quadFinset_eq ((quadFinset qA).image σ)
      (by rw [Finset.card_image_of_injective _ σ.injective]
          change (mask8ToFinset (quadMask qA)).card = 4
          rw [mask8ToFinset_card, (quads8_spec qA).2])
    have h2nA' : (2 : Fin 8) ∉ quadFinset qA' := by
      rw [hqA']; intro hm; rcases Finset.mem_image.mp hm with ⟨i, hi, hi2⟩
      have hi_eq : i = 2 := σ.injective (hi2.trans hσ2.symm)
      rw [hi_eq, quadFinset, mem_mask8ToFinset] at hi
      have h2f : (quadMask qA).testBit 2 = false := by
        cases hb : (quadMask qA).testBit 2
        · rfl
        · have h := hqA_sp.2.1; rw [hb] at h; cases h
      change (quadMask qA).testBit 2 = true at hi; rw [h2f] at hi; cases hi
    have h3inA' : (3 : Fin 8) ∈ quadFinset qA' := by
      rw [hqA']; exact Finset.mem_image.mpr ⟨3, mem_mask8ToFinset.mpr hqA_sp.2.2, hσ3⟩
    have hA'_in : spikeMask70.testBit qA'.val = true := (hagree qA qA' hqA' h2nA').mpr hqA_sp.1
    have hA'_or := (spike_del2_deg3_quads qA').mp ⟨hA'_in,
      by have h2f : (quadMask qA').testBit 2 = false := Bool.eq_false_iff.mpr fun h => h2nA' (mem_mask8ToFinset.mpr h)
         rw [h2f]; rfl,
      mem_mask8ToFinset.mp h3inA'⟩
    have hex_p : ∃ (sw : Bool) (i1 i2 : Fin 6), encodePerm8 σ = mkPermSpike2 sw i1.val i2.val := by
      have h0A : (0 : Fin 8) ∈ quadFinset qA := by rw [quadFinset, hqA_m, mem_mask8ToFinset]; decide
      have h5A : (5 : Fin 8) ∈ quadFinset qA := by rw [quadFinset, hqA_m, mem_mask8ToFinset]; decide
      have h7A : (7 : Fin 8) ∈ quadFinset qA := by rw [quadFinset, hqA_m, mem_mask8ToFinset]; decide
      have hmem169 := fin8_mem169
      have hmem90 := fin8_mem90
      have hne3 : ∀ j : Fin 8, j ≠ 3 → σ j ≠ 3 := fun j hj h => hj (σ.injective (h.trans hσ3.symm))
      have hne2 : ∀ j : Fin 8, j ≠ 2 → σ j ≠ 2 := fun j hj h => hj (σ.injective (h.trans hσ2.symm))
      rcases hA'_or with h169 | h90
      · have hA_img : ∀ j : Fin 8, j ∈ quadFinset qA → j ≠ 3 → σ j = 0 ∨ σ j = 5 ∨ σ j = 7 := fun j hj h3 =>
          hmem169 (σ j) (by rw [← h169]; have hm : σ j ∈ quadFinset qA' := hqA'.symm ▸ Finset.mem_image_of_mem σ hj; exact mem_mask8ToFinset.mp hm) (hne3 j h3)
        have h0' := hA_img 0 h0A (by decide); have h5' := hA_img 5 h5A (by decide); have h7' := hA_img 7 h7A (by decide)
        let idxA : Fin 8 → Fin 3 := fun v => if v = 0 then 0 else if v = 5 then 1 else 2
        let idxB : Fin 8 → Fin 3 := fun v => if v = 1 then 0 else if v = 4 then 1 else 2
        have hB_img : ∀ j : Fin 8, j = 1 ∨ j = 4 ∨ j = 6 → σ j = 1 ∨ σ j = 4 ∨ σ j = 6 := fun j hj => by
          have h2n := hne2 j (by rcases hj with rfl | rfl | rfl <;> decide)
          have h3n := hne3 j (by rcases hj with rfl | rfl | rfl <;> decide)
          have h0n : σ j ≠ σ 0 := fun h => by have := σ.injective h; rcases hj with rfl | rfl | rfl <;> contradiction
          have h5n : σ j ≠ σ 5 := fun h => by have := σ.injective h; rcases hj with rfl | rfl | rfl <;> contradiction
          have h7n : σ j ≠ σ 7 := fun h => by have := σ.injective h; rcases hj with rfl | rfl | rfl <;> contradiction
          have hnotA : σ j ≠ 0 ∧ σ j ≠ 5 ∧ σ j ≠ 7 := by
            have h05 : σ 0 ≠ σ 5 := fun h => by have := σ.injective h; contradiction
            have h07 : σ 0 ≠ σ 7 := fun h => by have := σ.injective h; contradiction
            have h57 : σ 5 ≠ σ 7 := fun h => by have := σ.injective h; contradiction
            rcases h0' with h0 | h0 | h0 <;> rcases h5' with h5 | h5 | h5 <;> rcases h7' with h7 | h7 | h7 <;>
              first | exact (h05 (h0.trans h5.symm)).elim | exact (h07 (h0.trans h7.symm)).elim | exact (h57 (h5.trans h7.symm)).elim
                    | exact ⟨by rwa [← h0], by rwa [← h5], by rwa [← h7]⟩
                    | exact ⟨by rwa [← h0], by rwa [← h7], by rwa [← h5]⟩
                    | exact ⟨by rwa [← h5], by rwa [← h0], by rwa [← h7]⟩
                    | exact ⟨by rwa [← h5], by rwa [← h7], by rwa [← h0]⟩
                    | exact ⟨by rwa [← h7], by rwa [← h0], by rwa [← h5]⟩
                    | exact ⟨by rwa [← h7], by rwa [← h5], by rwa [← h0]⟩
          exact fin8_compl_02357 (σ j) hnotA.1 h2n h3n hnotA.2.1 hnotA.2.2
        have h1' := hB_img 1 (Or.inl rfl); have h4' := hB_img 4 (Or.inr (Or.inl rfl)); have h6' := hB_img 6 (Or.inr (Or.inr rfl))
        have hA_inj : ∀ u v : Fin 8, (u = 0 ∨ u = 5 ∨ u = 7) → (v = 0 ∨ v = 5 ∨ v = 7) → u ≠ v → idxA u ≠ idxA v := by
          intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxA]; first | exact (huv rfl).elim | decide)
        have hB_inj : ∀ u v : Fin 8, (u = 1 ∨ u = 4 ∨ u = 6) → (v = 1 ∨ v = 4 ∨ v = 6) → u ≠ v → idxB u ≠ idxB v := by
          intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxB]; first | exact (huv rfl).elim | decide)
        obtain ⟨i1, hi1⟩ := perms3At_complete (idxA (σ 0)) (idxA (σ 5)) (idxA (σ 7))
          (hA_inj _ _ h0' h5' (fun h => by have := σ.injective h; contradiction))
          (hA_inj _ _ h0' h7' (fun h => by have := σ.injective h; contradiction))
          (hA_inj _ _ h5' h7' (fun h => by have := σ.injective h; contradiction))
        obtain ⟨i2, hi2⟩ := perms3At_complete (idxB (σ 1)) (idxB (σ 4)) (idxB (σ 6))
          (hB_inj _ _ h1' h4' (fun h => by have := σ.injective h; contradiction))
          (hB_inj _ _ h1' h6' (fun h => by have := σ.injective h; contradiction))
          (hB_inj _ _ h4' h6' (fun h => by have := σ.injective h; contradiction))
        refine ⟨false, i1, i2, ?_⟩
        unfold encodePerm8 mkPermSpike2
        rw [hi1, hi2, hσ2, hσ3]
        have hrA : ∀ v : Fin 8, (v = 0 ∨ v = 5 ∨ v = 7) → (if (idxA v).val == 0 then 0 else if (idxA v).val == 1 then 5 else 7) = v.val := by
          intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
        have hrB : ∀ v : Fin 8, (v = 1 ∨ v = 4 ∨ v = 6) → (if (idxB v).val == 0 then 1 else if (idxB v).val == 1 then 4 else 6) = v.val := by
          intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
        simp only [Bool.false_eq_true, ↓reduceIte, hrA _ h0', hrA _ h5', hrA _ h7', hrB _ h1', hrB _ h4', hrB _ h6']; rfl
      · have hA_img : ∀ j : Fin 8, j ∈ quadFinset qA → j ≠ 3 → σ j = 1 ∨ σ j = 4 ∨ σ j = 6 := fun j hj h3 =>
          hmem90 (σ j) (by rw [← h90]; have hm : σ j ∈ quadFinset qA' := hqA'.symm ▸ Finset.mem_image_of_mem σ hj; exact mem_mask8ToFinset.mp hm) (hne3 j h3)
        have h0' := hA_img 0 h0A (by decide); have h5' := hA_img 5 h5A (by decide); have h7' := hA_img 7 h7A (by decide)
        let idxA : Fin 8 → Fin 3 := fun v => if v = 1 then 0 else if v = 4 then 1 else 2
        let idxB : Fin 8 → Fin 3 := fun v => if v = 0 then 0 else if v = 5 then 1 else 2
        have hB_img : ∀ j : Fin 8, j = 1 ∨ j = 4 ∨ j = 6 → σ j = 0 ∨ σ j = 5 ∨ σ j = 7 := fun j hj => by
          have h2n := hne2 j (by rcases hj with rfl | rfl | rfl <;> decide)
          have h3n := hne3 j (by rcases hj with rfl | rfl | rfl <;> decide)
          have h0n : σ j ≠ σ 0 := fun h => by have := σ.injective h; rcases hj with rfl | rfl | rfl <;> contradiction
          have h5n : σ j ≠ σ 5 := fun h => by have := σ.injective h; rcases hj with rfl | rfl | rfl <;> contradiction
          have h7n : σ j ≠ σ 7 := fun h => by have := σ.injective h; rcases hj with rfl | rfl | rfl <;> contradiction
          have hnotA : σ j ≠ 1 ∧ σ j ≠ 4 ∧ σ j ≠ 6 := by
            have h05 : σ 0 ≠ σ 5 := fun h => by have := σ.injective h; contradiction
            have h07 : σ 0 ≠ σ 7 := fun h => by have := σ.injective h; contradiction
            have h57 : σ 5 ≠ σ 7 := fun h => by have := σ.injective h; contradiction
            rcases h0' with h0 | h0 | h0 <;> rcases h5' with h5 | h5 | h5 <;> rcases h7' with h7 | h7 | h7 <;>
              first | exact (h05 (h0.trans h5.symm)).elim | exact (h07 (h0.trans h7.symm)).elim | exact (h57 (h5.trans h7.symm)).elim
                    | exact ⟨by rwa [← h0], by rwa [← h5], by rwa [← h7]⟩
                    | exact ⟨by rwa [← h0], by rwa [← h7], by rwa [← h5]⟩
                    | exact ⟨by rwa [← h5], by rwa [← h0], by rwa [← h7]⟩
                    | exact ⟨by rwa [← h5], by rwa [← h7], by rwa [← h0]⟩
                    | exact ⟨by rwa [← h7], by rwa [← h0], by rwa [← h5]⟩
                    | exact ⟨by rwa [← h7], by rwa [← h5], by rwa [← h0]⟩
          exact fin8_compl_12346 (σ j) hnotA.1 h2n h3n hnotA.2.1 hnotA.2.2
        have h1' := hB_img 1 (Or.inl rfl); have h4' := hB_img 4 (Or.inr (Or.inl rfl)); have h6' := hB_img 6 (Or.inr (Or.inr rfl))
        have hA_inj : ∀ u v : Fin 8, (u = 1 ∨ u = 4 ∨ u = 6) → (v = 1 ∨ v = 4 ∨ v = 6) → u ≠ v → idxA u ≠ idxA v := by
          intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxA]; first | exact (huv rfl).elim | decide)
        have hB_inj : ∀ u v : Fin 8, (u = 0 ∨ u = 5 ∨ u = 7) → (v = 0 ∨ v = 5 ∨ v = 7) → u ≠ v → idxB u ≠ idxB v := by
          intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxB]; first | exact (huv rfl).elim | decide)
        obtain ⟨i1, hi1⟩ := perms3At_complete (idxA (σ 0)) (idxA (σ 5)) (idxA (σ 7))
          (hA_inj _ _ h0' h5' (fun h => by have := σ.injective h; contradiction))
          (hA_inj _ _ h0' h7' (fun h => by have := σ.injective h; contradiction))
          (hA_inj _ _ h5' h7' (fun h => by have := σ.injective h; contradiction))
        obtain ⟨i2, hi2⟩ := perms3At_complete (idxB (σ 1)) (idxB (σ 4)) (idxB (σ 6))
          (hB_inj _ _ h1' h4' (fun h => by have := σ.injective h; contradiction))
          (hB_inj _ _ h1' h6' (fun h => by have := σ.injective h; contradiction))
          (hB_inj _ _ h4' h6' (fun h => by have := σ.injective h; contradiction))
        refine ⟨true, i1, i2, ?_⟩
        unfold encodePerm8 mkPermSpike2
        rw [hi1, hi2, hσ2, hσ3]
        have hrA : ∀ v : Fin 8, (v = 1 ∨ v = 4 ∨ v = 6) → (if (idxA v).val == 0 then 1 else if (idxA v).val == 1 then 4 else 6) = v.val := by
          intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
        have hrB : ∀ v : Fin 8, (v = 0 ∨ v = 5 ∨ v = 7) → (if (idxB v).val == 0 then 0 else if (idxB v).val == 1 then 5 else 7) = v.val := by
          intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
        simp only [↓reduceIte, hrA _ h0', hrA _ h5', hrA _ h7', hrB _ h1', hrB _ h4', hrB _ h6']; rfl
    obtain ⟨sw, i1, i2, hpeq⟩ := hex_p
    have hav_eq : (permMask70 (encodePerm8 σ) spikeMask70 &&& av2Mask70) = (spikeMask70 &&& av2Mask70) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hk : k < 70
      · by_cases h2 : av2Mask70.testBit k = true
        · rw [h2, Bool.and_true, Bool.and_true]
          exact havoid ⟨k, hk⟩ (by change (!((quadMask ⟨k, hk⟩).testBit 2)) = true; rw [← avMasks_spec.2.1 ⟨k, hk⟩]; exact h2)
        · simp [Bool.eq_false_iff.mpr h2]
      · have hlt : av2Mask70 < 2 ^ 70 := avMasks_lt_pow70.2.1
        rw [testBit_false_of_lt_pow70 hlt hk]
        simp
    have hmask_eq : permMask70 (encodePerm8 σ) spikeMask70 = spikeMask70 := by
      rw [hpeq] at hav_eq ⊢; exact spike_del2_72_check sw i1 i2 hav_eq
    let R' := insert x (R.erase (e 2).1)
    let ef := replacementEquiv R e 2 x hxR
    have hm_ef : MatroidMatchesMask70 M R' ef spikeMask70 := fun q => by
      change ¬ M.Indep ((quadFinset q).image fun i => if i = 2 then x else (e i).1) ↔ _
      rw [hperm_iff q, hmask_eq]
    have h2_cl_l : (e 2).1 ∈ M.closure {(e 0).1, (e 6).1} :=
      mem_closure_of_tri_mask M R e spikeMask70 hmatch hRrank hsimple 2 0 6 (by decide) (by decide) (by decide) strict_simplicity_data.1
    have hef_eq : ∀ i : Fin 8, (ef i).1 = if i = 2 then x else (e i).1 := fun i => replacementEquiv_apply R e 2 x hxR i
    have hx_cl_l : x ∈ M.closure {(e 0).1, (e 6).1} := by
      have h := mem_closure_of_tri_mask M R' ef spikeMask70 hm_ef hR'rank hsimple 2 0 6 (by decide) (by decide) (by decide) strict_simplicity_data.1
      rw [hef_eq 2, hef_eq 0, hef_eq 6] at h; simpa using h
    have h0135_ind : M.Indep {(e 0).1, (e 1).1, (e 3).1, (e 5).1} := by
      let q : Fin 70 := ⟨qIdxAt 43, (qIdxAt_spec 43 (by decide) (by decide)).1⟩
      have hqf : quadFinset q = {0, 1, 3, 5} := by
        change mask8ToFinset (quads8At (qIdxAt 43)) = _
        rw [(qIdxAt_spec 43 (by decide) (by decide)).2]; exact mask8_43_eq
      have hind := not_not.mp (fun h => by
        have := (hmatch q).mp h; rw [show q.val = qIdxAt 43 from rfl] at this
        exact absurd this (by rw [strict_simplicity_data.2.2.1]; decide))
      rw [hqf] at hind; simp only [Finset.image_insert, Finset.image_singleton] at hind; exact hind
    have h135_ind : M.Indep {(e 1).1, (e 3).1, (e 5).1} := M.indep_subset (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) h0135_ind
    have h1235_dep : ¬ M.Indep {(e 2).1, (e 1).1, (e 3).1, (e 5).1} := by
      let q : Fin 70 := ⟨qIdxAt 46, (qIdxAt_spec 46 (by decide) (by decide)).1⟩
      have hqf : quadFinset q = {1, 2, 3, 5} := by
        change mask8ToFinset (quads8At (qIdxAt 46)) = _
        rw [(qIdxAt_spec 46 (by decide) (by decide)).2]; exact mask8_46_eq
      have hdep := (hmatch q).mpr strict_simplicity_data.2.1
      rw [hqf] at hdep
      simp only [Finset.image_insert, Finset.image_singleton] at hdep
      rwa [Finset.insert_comm (e 1).1 (e 2).1] at hdep
    have hx135_dep : ¬ M.Indep {x, (e 1).1, (e 3).1, (e 5).1} := by
      let q : Fin 70 := ⟨qIdxAt 46, (qIdxAt_spec 46 (by decide) (by decide)).1⟩
      have hqf : quadFinset q = {1, 2, 3, 5} := by
        change mask8ToFinset (quads8At (qIdxAt 46)) = _
        rw [(qIdxAt_spec 46 (by decide) (by decide)).2]; exact mask8_46_eq
      have hdep := (hm_ef q).mpr strict_simplicity_data.2.1
      rw [hqf] at hdep
      simp only [Finset.image_insert, Finset.image_singleton, hef_eq] at hdep
      simp only [show (1 : Fin 8) ≠ 2 by decide, show (3 : Fin 8) ≠ 2 by decide, show (5 : Fin 8) ≠ 2 by decide, ite_true, ite_false] at hdep
      rwa [Finset.insert_comm (e 1).1 x] at hdep
    have h2_cl_h : (e 2).1 ∈ M.closure {(e 1).1, (e 3).1, (e 5).1} :=
      (M.mem_closure_iff_of_indep h135_ind (fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> exact absurd (e.injective (Subtype.ext h)) (by decide))).mpr h1235_dep
    have hx_cl_h : x ∈ M.closure {(e 1).1, (e 3).1, (e 5).1} :=
      (M.mem_closure_iff_of_indep h135_ind (fun hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> exact hxR (h ▸ (e _).2))).mpr hx135_dep
    exact not_same_line_and_plane_of_simple M hsimple (fun (h : x = (e 2).1) => hxR (by rw [h]; exact (e 2).2))
      (Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide)))
      (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
              Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))])
      hx_cl_l h2_cl_l hx_cl_h h2_cl_h
      (by calc 4 = ({(e 0).1, (e 1).1, (e 3).1, (e 5).1} : Finset α).card := by
                rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                    Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                    Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
            _ ≤ M.rank ({(e 0).1, (e 6).1} ∪ {(e 1).1, (e 3).1, (e 5).1}) :=
                M.card_le_rank (fun z hz => by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl; exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) h0135_ind)

/-- Helper: pre-composing an `S_8` equivalence with an automorphism in `Aut(S_8)` preserves `MatroidMatchesMask70`. -/
private lemma split_precomp_aut (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e splitMask70) (τ : Equiv.Perm (Fin 8))
    (hτ : permMask70 (encodePerm8 τ) splitMask70 = splitMask70) :
    MatroidMatchesMask70 M R (τ.trans e) splitMask70 := fun q => by
  obtain ⟨q', hq'⟩ := exists_quadFinset_eq ((quadFinset q).image τ)
    (by rw [Finset.card_image_of_injective _ τ.injective]
        change (mask8ToFinset (quadMask q)).card = 4
        rw [mask8ToFinset_card, (quads8_spec q).2])
  have himg : (quadFinset q).image (fun i => ((τ.trans e) i).1) = (quadFinset q').image (fun i => (e i).1) := by
    rw [hq', Finset.image_image]; rfl
  rw [himg, hmatch q']
  conv_lhs => rw [← hτ]
  exact permMask70_image_iff (encodePerm8 τ) splitMask70 τ (permApplyNat_encodePerm8 τ) q q' hq'

/-- **Table 5.1 Row 2 (`S_8` slot 0):** Replacing slot `0` of `S_8` by `x ∉ R` in a simple ambient
matroid, if the result is strict bad (`S_8` or `P_8`), then `x ∈ M.closure {(e 4).1, (e 5).1}`! -/
theorem split_del0_in_cl45 (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e splitMask70)
    (hRrank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    (x : α) (hxR : x ∉ R)
    (hR'rank : M.rank (insert x (R.erase (e 0).1)) = 4)
    (hnew : IsSplit8Matroid M (insert x (R.erase (e 0).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e 0).1))) :
    x ∈ M.closure {(e 4).1, (e 5).1} := by
  rcases hnew with ⟨e', hm'⟩ | ⟨e', hm'⟩
  · obtain ⟨σ₀, hfeq0, _, hagree0, _⟩ := replacement_setup M R e splitMask70 hmatch 0 x hxR splitMask70 e' hm'
    have hd5 := (del_invariants_of_perm splitMask70 splitMask70 0 σ₀ hagree0).2.2
    rw [nbDeg5Count_split, nbDeg5Count_split] at hd5
    have hsym0_mem : σ₀.symm 0 = 0 ∨ σ₀.symm 0 = 1 ∨ σ₀.symm 0 = 4 ∨ σ₀.symm 0 = 5 := by
      have h := hd5
      have hrhs : (if (0 : Fin 8).val = 6 then 4 else if (0 : Fin 8).val = 0 ∨ (0 : Fin 8).val = 1 ∨ (0 : Fin 8).val = 4 ∨ (0 : Fin 8).val = 5 then 3 else 0) = 3 := rfl
      rw [hrhs] at h
      by_cases h1 : (σ₀.symm 0).val = 6
      · rw [ite_eq_left h1] at h; omega
      · rw [ite_eq_right h1] at h
        by_cases h2 : (σ₀.symm 0).val = 0 ∨ (σ₀.symm 0).val = 1 ∨ (σ₀.symm 0).val = 4 ∨ (σ₀.symm 0).val = 5
        · rcases h2 with h2 | h2 | h2 | h2 <;> [exact Or.inl (Fin.ext h2); exact Or.inr (Or.inl (Fin.ext h2));
            exact Or.inr (Or.inr (Or.inl (Fin.ext h2))); exact Or.inr (Or.inr (Or.inr (Fin.ext h2)))]
        · rw [ite_eq_right h2] at h; omega
    have htau : ∃ τ : Equiv.Perm (Fin 8), τ 0 = σ₀.symm 0 ∧
        permMask70 (encodePerm8 τ) splitMask70 = splitMask70 := by
      rcases hsym0_mem with h | h | h | h
      · refine ⟨Equiv.refl _, h.symm, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 70
        · exact Bool.eq_iff_iff.mpr (permMask70_image_iff _ _ (Equiv.refl _) (permApplyNat_encodePerm8 _) ⟨k, hk⟩ ⟨k, hk⟩ (by simp))
        · have h1 : (permMask70 (encodePerm8 (Equiv.refl (Fin 8))) splitMask70).testBit k = false := by
            by_contra ht; have h2 := (permMask70_iff _ _ k).mp (Bool.eq_true_of_not_eq_false ht)
            rcases h2 with ⟨r, hr, _, hqr⟩
            have hlt := (qIdxAt_spec _ (permMask8_lt_256 _ _) (by
              rw [← mask8ToFinset_card, permMask8_eq_image _ (Equiv.refl _) (permApplyNat_encodePerm8 _),
                  Finset.card_image_of_injective _ (Equiv.refl _).injective, mask8ToFinset_card]
              exact (quads8_spec ⟨r, hr⟩).2)).1
            dsimp only [quadMask] at hlt
            omega
          rw [h1, testBit_false_of_lt_pow70 avMasks_lt_pow70.2.2.2 hk]
      · let τ := equivOfPerm8 (packPerm8 1 0 2 3 5 4 6 7) autSplit_preserves.2.2.2.1
        have hτe : encodePerm8 τ = packPerm8 1 0 2 3 5 4 6 7 := by
          unfold encodePerm8; simp only [τ, equivOfPerm8_apply]; rfl
        exact ⟨τ, Fin.ext (by rw [h]; exact equivOfPerm8_apply _ _ 0), hτe.symm ▸ autSplit_preserves.1⟩
      · let τ := equivOfPerm8 (packPerm8 4 5 2 3 0 1 6 7) autSplit_preserves.2.2.2.2.1
        have hτe : encodePerm8 τ = packPerm8 4 5 2 3 0 1 6 7 := by
          unfold encodePerm8; simp only [τ, equivOfPerm8_apply]; rfl
        exact ⟨τ, Fin.ext (by rw [h]; exact equivOfPerm8_apply _ _ 0), hτe.symm ▸ autSplit_preserves.2.1⟩
      · let τ := equivOfPerm8 (packPerm8 5 4 2 3 1 0 6 7) autSplit_preserves.2.2.2.2.2
        have hτe : encodePerm8 τ = packPerm8 5 4 2 3 1 0 6 7 := by
          unfold encodePerm8; simp only [τ, equivOfPerm8_apply]; rfl
        exact ⟨τ, Fin.ext (by rw [h]; exact equivOfPerm8_apply _ _ 0), hτe.symm ▸ autSplit_preserves.2.2.1⟩
    obtain ⟨τ, hτ0, hτaut⟩ := htau
    let e'' := τ.trans e'
    have hm'' : MatroidMatchesMask70 M (insert x (R.erase (e 0).1)) e'' splitMask70 :=
      split_precomp_aut M _ e' hm' τ hτaut
    obtain ⟨σ, hfeq, hperm_iff, hagree, havoid⟩ := replacement_setup M R e splitMask70 hmatch 0 x hxR splitMask70 e'' hm''
    have hσ0 : σ 0 = 0 := by
      have h1 := hfeq 0
      have h2 : (e'' 0).1 = x := by
        change (e' (τ 0)).1 = x; rw [hτ0, hfeq0, σ₀.apply_symm_apply]; simp
      rw [h2] at h1
      by_contra hne
      rw [ite_eq_right hne] at h1
      exact hxR (h1 ▸ (e (σ 0)).2)
    have hsym0 : σ.symm 0 = 0 := calc σ.symm 0 = σ.symm (σ 0) := congrArg σ.symm hσ0.symm
      _ = 0 := σ.symm_apply_apply 0
    have hdeg := (del_invariants_of_perm splitMask70 splitMask70 0 σ hagree).2.1
    have hdeg_s : ∀ v : Fin 8, nbDegAvoid splitMask70 0 (σ.symm v).val = nbDegAvoid splitMask70 0 v.val := fun v => by
      have := hdeg v; rw [hsym0] at this; exact this
    have hσ1 : σ 1 = 1 := by
      have h := hdeg_s 1
      have hne0 : σ.symm 1 ≠ 0 := fun h0 => by
        have := congrArg σ h0; rw [σ.apply_symm_apply, hσ0] at this; exact absurd this (by decide)
      rw [nbDegAvoid_split0 _ hne0, nbDegAvoid_split0 1 (by decide)] at h
      have hrhs : (if (1 : Fin 8).val = 1 then 8 else if (1 : Fin 8).val = 2 ∨ (1 : Fin 8).val = 3 ∨ (1 : Fin 8).val = 7 then 7 else 5) = 8 := rfl
      rw [hrhs] at h
      have hsym1 : σ.symm 1 = 1 := Fin.ext (by split_ifs at h with h1 h2 <;> [exact h1; omega; omega])
      exact calc σ 1 = σ (σ.symm 1) := congrArg σ hsym1.symm
        _ = 1 := σ.apply_symm_apply 1
    have hA_img : ∀ j : Fin 8, (j = 2 ∨ j = 3 ∨ j = 7) → (σ j = 2 ∨ σ j = 3 ∨ σ j = 7) := fun j hj => by
      have h := hdeg_s (σ j); rw [σ.symm_apply_apply] at h
      have hjne : j ≠ 0 := by rcases hj with rfl | rfl | rfl <;> decide
      have hσjne : σ j ≠ 0 := fun h0 => hjne (σ.injective (h0.trans hσ0.symm))
      rw [nbDegAvoid_split0 j hjne, nbDegAvoid_split0 (σ j) hσjne] at h
      have hj7 : (if j.val = 1 then 8 else if j.val = 2 ∨ j.val = 3 ∨ j.val = 7 then 7 else 5) = 7 := by
        rcases hj with rfl | rfl | rfl <;> rfl
      rw [hj7] at h
      split_ifs at h with h1 h2
      · omega
      · rcases h2 with h2 | h2 | h2 <;> [exact Or.inl (Fin.ext h2); exact Or.inr (Or.inl (Fin.ext h2)); exact Or.inr (Or.inr (Fin.ext h2))]
      · omega
    have hB_img : ∀ j : Fin 8, (j = 4 ∨ j = 5 ∨ j = 6) → (σ j = 4 ∨ σ j = 5 ∨ σ j = 6) := fun j hj => by
      have h := hdeg_s (σ j); rw [σ.symm_apply_apply] at h
      have hjne : j ≠ 0 := by rcases hj with rfl | rfl | rfl <;> decide
      have hσjne : σ j ≠ 0 := fun h0 => hjne (σ.injective (h0.trans hσ0.symm))
      rw [nbDegAvoid_split0 j hjne, nbDegAvoid_split0 (σ j) hσjne] at h
      have hj5 : (if j.val = 1 then 8 else if j.val = 2 ∨ j.val = 3 ∨ j.val = 7 then 7 else 5) = 5 := by
        rcases hj with rfl | rfl | rfl <;> rfl
      rw [hj5] at h
      split_ifs at h with h1 h2
      · omega
      · omega
      · have hne1 : σ j ≠ 1 := fun hx => h1 (congrArg Fin.val hx)
        have hne2 : σ j ≠ 2 := fun hx => h2 (Or.inl (congrArg Fin.val hx))
        have hne3 : σ j ≠ 3 := fun hx => h2 (Or.inr (Or.inl (congrArg Fin.val hx)))
        have hne7 : σ j ≠ 7 := fun hx => h2 (Or.inr (Or.inr (congrArg Fin.val hx)))
        exact fin8_compl_01237 (σ j) hσjne hne1 hne2 hne3 hne7
    let idxA : Fin 8 → Fin 3 := fun v => if v = 2 then 0 else if v = 3 then 1 else 2
    let idxB : Fin 8 → Fin 3 := fun v => if v = 4 then 0 else if v = 5 then 1 else 2
    have hA_inj : ∀ u v : Fin 8, (u = 2 ∨ u = 3 ∨ u = 7) → (v = 2 ∨ v = 3 ∨ v = 7) → u ≠ v → idxA u ≠ idxA v := by
      intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxA]; first | exact (huv rfl).elim | decide)
    have hB_inj : ∀ u v : Fin 8, (u = 4 ∨ u = 5 ∨ u = 6) → (v = 4 ∨ v = 5 ∨ v = 6) → u ≠ v → idxB u ≠ idxB v := by
      intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxB]; first | exact (huv rfl).elim | decide)
    have h2' := hA_img 2 (Or.inl rfl); have h3' := hA_img 3 (Or.inr (Or.inl rfl)); have h7' := hA_img 7 (Or.inr (Or.inr rfl))
    have h4' := hB_img 4 (Or.inl rfl); have h5' := hB_img 5 (Or.inr (Or.inl rfl)); have h6' := hB_img 6 (Or.inr (Or.inr rfl))
    obtain ⟨i1, hi1⟩ := perms3At_complete (idxA (σ 2)) (idxA (σ 3)) (idxA (σ 7))
      (hA_inj _ _ h2' h3' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h2' h7' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h3' h7' (fun h => by have := σ.injective h; contradiction))
    obtain ⟨i2, hi2⟩ := perms3At_complete (idxB (σ 4)) (idxB (σ 5)) (idxB (σ 6))
      (hB_inj _ _ h4' h5' (fun h => by have := σ.injective h; contradiction))
      (hB_inj _ _ h4' h6' (fun h => by have := σ.injective h; contradiction))
      (hB_inj _ _ h5' h6' (fun h => by have := σ.injective h; contradiction))
    have hpeq : encodePerm8 σ = mkPermSplit0 i1.val i2.val := by
      unfold encodePerm8 mkPermSplit0
      rw [hi1, hi2, hσ0, hσ1]
      have hrA : ∀ v : Fin 8, (v = 2 ∨ v = 3 ∨ v = 7) → (if (idxA v).val == 0 then 2 else if (idxA v).val == 1 then 3 else 7) = v.val := by
        intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
      have hrB : ∀ v : Fin 8, (v = 4 ∨ v = 5 ∨ v = 6) → (if (idxB v).val == 0 then 4 else if (idxB v).val == 1 then 5 else 6) = v.val := by
        intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
      simp only [hrA _ h2', hrA _ h3', hrA _ h7', hrB _ h4', hrB _ h5', hrB _ h6']; rfl
    have hav_eq : (permMask70 (encodePerm8 σ) splitMask70 &&& av0Mask70) = (splitMask70 &&& av0Mask70) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hk : k < 70
      · by_cases h0 : av0Mask70.testBit k = true
        · rw [h0, Bool.and_true, Bool.and_true]
          exact havoid ⟨k, hk⟩ (by change (!((quadMask ⟨k, hk⟩).testBit 0)) = true; rw [← avMasks_spec.1 ⟨k, hk⟩]; exact h0)
        · simp [Bool.eq_false_iff.mpr h0]
      · have hlt : av0Mask70 < 2 ^ 70 := avMasks_lt_pow70.1
        rw [testBit_false_of_lt_pow70 hlt hk]
        simp
    let R' := insert x (R.erase (e 0).1)
    let ef := replacementEquiv R e 0 x hxR
    rcases (by rw [hpeq] at hav_eq ⊢; exact split_del0_36_check i1 i2 hav_eq :
        permMask70 (encodePerm8 σ) splitMask70 = splitMask70 ∨
        permMask70 (encodePerm8 σ) splitMask70 = splitSw56Mask70) with hsame | hsw
    · -- Kill `g = splitMask70` using simplicity: `l = {4, 6}`, `h = {2, 3, 5}`, basis `{2, 3, 4, 5}`!
      exfalso
      have hm_ef : MatroidMatchesMask70 M R' ef splitMask70 := fun q => by
        change ¬ M.Indep ((quadFinset q).image fun i => if i = 0 then x else (e i).1) ↔ _
        rw [hperm_iff q, hsame]
      have h0_cl_l : (e 0).1 ∈ M.closure {(e 4).1, (e 6).1} :=
        mem_closure_of_tri_mask M R e splitMask70 hmatch hRrank hsimple 0 4 6 (by decide) (by decide) (by decide) strict_simplicity_data.2.2.2.1
      have hef_eq : ∀ i : Fin 8, (ef i).1 = if i = 0 then x else (e i).1 := fun i => replacementEquiv_apply R e 0 x hxR i
      have hx_cl_l : x ∈ M.closure {(e 4).1, (e 6).1} := by
        have h := mem_closure_of_tri_mask M R' ef splitMask70 hm_ef hR'rank hsimple 0 4 6 (by decide) (by decide) (by decide) strict_simplicity_data.2.2.2.1
        rw [hef_eq 0, hef_eq 4, hef_eq 6] at h; simpa using h
      have h2345_ind : M.Indep {(e 2).1, (e 3).1, (e 4).1, (e 5).1} := by
        let q : Fin 70 := ⟨qIdxAt 60, (qIdxAt_spec 60 (by decide) (by decide)).1⟩
        have hqf : quadFinset q = {2, 3, 4, 5} := by
          change mask8ToFinset (quads8At (qIdxAt 60)) = _
          rw [(qIdxAt_spec 60 (by decide) (by decide)).2]; exact mask8_60_eq
        have hind := not_not.mp (fun h => by
          have := (hmatch q).mp h; rw [show q.val = qIdxAt 60 from rfl] at this
          exact absurd this (by rw [strict_simplicity_data.2.2.2.2.2.1]; decide))
        rw [hqf] at hind; simp only [Finset.image_insert, Finset.image_singleton] at hind; exact hind
      have h235_ind : M.Indep {(e 2).1, (e 3).1, (e 5).1} := M.indep_subset (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))) h2345_ind
      have h0235_dep : ¬ M.Indep {(e 0).1, (e 2).1, (e 3).1, (e 5).1} := by
        let q : Fin 70 := ⟨qIdxAt 45, (qIdxAt_spec 45 (by decide) (by decide)).1⟩
        have hqf : quadFinset q = {0, 2, 3, 5} := by
          change mask8ToFinset (quads8At (qIdxAt 45)) = _
          rw [(qIdxAt_spec 45 (by decide) (by decide)).2]; exact mask8_45_eq
        have hdep := (hmatch q).mpr strict_simplicity_data.2.2.2.2.1
        rw [hqf] at hdep; simp only [Finset.image_insert, Finset.image_singleton] at hdep; exact hdep
      have hx235_dep : ¬ M.Indep {x, (e 2).1, (e 3).1, (e 5).1} := by
        let q : Fin 70 := ⟨qIdxAt 45, (qIdxAt_spec 45 (by decide) (by decide)).1⟩
        have hqf : quadFinset q = {0, 2, 3, 5} := by
          change mask8ToFinset (quads8At (qIdxAt 45)) = _
          rw [(qIdxAt_spec 45 (by decide) (by decide)).2]; exact mask8_45_eq
        have hdep := (hm_ef q).mpr strict_simplicity_data.2.2.2.2.1
        rw [hqf] at hdep; simp only [Finset.image_insert, Finset.image_singleton, hef_eq] at hdep
        simp only [show (2 : Fin 8) ≠ 0 by decide, show (3 : Fin 8) ≠ 0 by decide, show (5 : Fin 8) ≠ 0 by decide, ite_true, ite_false] at hdep
        exact hdep
      have h0_cl_h : (e 0).1 ∈ M.closure {(e 2).1, (e 3).1, (e 5).1} :=
        (M.mem_closure_iff_of_indep h235_ind (fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h <;> exact absurd (e.injective (Subtype.ext h)) (by decide))).mpr h0235_dep
      have hx_cl_h : x ∈ M.closure {(e 2).1, (e 3).1, (e 5).1} :=
        (M.mem_closure_iff_of_indep h235_ind (fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h <;> exact hxR (h ▸ (e _).2))).mpr hx235_dep
      exact not_same_line_and_plane_of_simple M hsimple (fun (h : x = (e 0).1) => hxR (by rw [h]; exact (e 0).2))
        (Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide)))
        (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))])
        hx_cl_l h0_cl_l hx_cl_h h0_cl_h
        (by calc 4 = ({(e 2).1, (e 3).1, (e 4).1, (e 5).1} : Finset α).card := by
                  rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                      Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                      Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
              _ ≤ M.rank ({(e 4).1, (e 6).1} ∪ {(e 2).1, (e 3).1, (e 5).1}) :=
                  M.card_le_rank (fun z hz => by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl (Or.inl rfl); exact Or.inr (Or.inr (Or.inr rfl))) h2345_ind)
    · -- `g = splitSw56Mask70` ⇒ triangle `{0, 4, 5}` ⇒ `x ∈ M.closure {(e 4).1, (e 5).1}`!
      have hm_ef : MatroidMatchesMask70 M R' ef splitSw56Mask70 := fun q => by
        change ¬ M.Indep ((quadFinset q).image fun i => if i = 0 then x else (e i).1) ↔ _
        rw [hperm_iff q, hsw]
      have hef_eq : ∀ i : Fin 8, (ef i).1 = if i = 0 then x else (e i).1 := fun i => replacementEquiv_apply R e 0 x hxR i
      have hx := mem_closure_of_tri_mask M R' ef splitSw56Mask70 hm_ef hR'rank hsimple 0 4 5 (by decide) (by decide) (by decide)
        strict_simplicity_data.2.2.2.2.2.2.2.2.1
      rw [hef_eq 0, hef_eq 4, hef_eq 5] at hx; simpa using hx
  · obtain ⟨σ, _, _, hagree, _⟩ := replacement_setup M R e splitMask70 hmatch 0 x hxR spikeMask70 e' hm'
    have hc := (del_invariants_of_perm splitMask70 spikeMask70 0 σ hagree).1
    rw [nbCountAvoid_spike, nbCountAvoid_split] at hc
    split_ifs at hc <;> omega

/-- **Table 5.1 Row 3 (`S_8` slot 1):** Immediate corollary via `Aut(S_8)` swap `(0↔1, 4↔5)`. -/
theorem split_del1_in_cl45 (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e splitMask70) (hRrank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b}) (x : α) (hxR : x ∉ R)
    (hR'rank : M.rank (insert x (R.erase (e 1).1)) = 4)
    (hnew : IsSplit8Matroid M (insert x (R.erase (e 1).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e 1).1))) :
    x ∈ M.closure {(e 4).1, (e 5).1} := by
  let τ := equivOfPerm8 (packPerm8 1 0 2 3 5 4 6 7) autSplit_preserves.2.2.2.1
  have hτe : encodePerm8 τ = packPerm8 1 0 2 3 5 4 6 7 := by
    unfold encodePerm8; simp only [τ, equivOfPerm8_apply]; rfl
  have hm' := split_precomp_aut M R e hmatch τ (hτe.symm ▸ autSplit_preserves.1)
  have h0 : τ 0 = 1 := Fin.ext (equivOfPerm8_apply _ _ 0)
  have h4 : τ 4 = 5 := Fin.ext (equivOfPerm8_apply _ _ 4)
  have h5 : τ 5 = 4 := Fin.ext (equivOfPerm8_apply _ _ 5)
  have hx := split_del0_in_cl45 M R (τ.trans e) hm' hRrank hsimple x hxR (by simpa [h0] using hR'rank) (by simpa [h0] using hnew)
  simpa [h4, h5, Finset.pair_comm] using hx

/-- **Table 5.1 Row 4 (`S_8` slot 4):** Immediate corollary via `Aut(S_8)` swap `(0↔4, 1↔5)`. -/
theorem split_del4_in_cl01 (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e splitMask70) (hRrank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b}) (x : α) (hxR : x ∉ R)
    (hR'rank : M.rank (insert x (R.erase (e 4).1)) = 4)
    (hnew : IsSplit8Matroid M (insert x (R.erase (e 4).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e 4).1))) :
    x ∈ M.closure {(e 0).1, (e 1).1} := by
  let τ := equivOfPerm8 (packPerm8 4 5 2 3 0 1 6 7) autSplit_preserves.2.2.2.2.1
  have hτe : encodePerm8 τ = packPerm8 4 5 2 3 0 1 6 7 := by
    unfold encodePerm8; simp only [τ, equivOfPerm8_apply]; rfl
  have hm' := split_precomp_aut M R e hmatch τ (hτe.symm ▸ autSplit_preserves.2.1)
  have h0 : τ 0 = 4 := Fin.ext (equivOfPerm8_apply _ _ 0)
  have h4 : τ 4 = 0 := Fin.ext (equivOfPerm8_apply _ _ 4)
  have h5 : τ 5 = 1 := Fin.ext (equivOfPerm8_apply _ _ 5)
  have hx := split_del0_in_cl45 M R (τ.trans e) hm' hRrank hsimple x hxR (by simpa [h0] using hR'rank) (by simpa [h0] using hnew)
  simpa [h4, h5] using hx

/-- **Table 5.1 Row 5 (`S_8` slot 5):** Immediate corollary via `Aut(S_8)` swap `(0↔5, 1↔4)`. -/
theorem split_del5_in_cl01 (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e splitMask70) (hRrank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b}) (x : α) (hxR : x ∉ R)
    (hR'rank : M.rank (insert x (R.erase (e 5).1)) = 4)
    (hnew : IsSplit8Matroid M (insert x (R.erase (e 5).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e 5).1))) :
    x ∈ M.closure {(e 0).1, (e 1).1} := by
  let τ := equivOfPerm8 (packPerm8 5 4 2 3 1 0 6 7) autSplit_preserves.2.2.2.2.2
  have hτe : encodePerm8 τ = packPerm8 5 4 2 3 1 0 6 7 := by
    unfold encodePerm8; simp only [τ, equivOfPerm8_apply]; rfl
  have hm' := split_precomp_aut M R e hmatch τ (hτe.symm ▸ autSplit_preserves.2.2.1)
  have h0 : τ 0 = 5 := Fin.ext (equivOfPerm8_apply _ _ 0)
  have h4 : τ 4 = 1 := Fin.ext (equivOfPerm8_apply _ _ 4)
  have h5 : τ 5 = 0 := Fin.ext (equivOfPerm8_apply _ _ 5)
  have hx := split_del0_in_cl45 M R (τ.trans e) hm' hRrank hsimple x hxR (by simpa [h0] using hR'rank) (by simpa [h0] using hnew)
  simpa [h4, h5, Finset.pair_comm] using hx

/-- **Table 5.1 Row 6 (`S_8` slot 6):** Replacing slot `6` of `S_8` by `x ∉ R` in a simple ambient
matroid, if the result is strict bad, forces `x` onto BOTH lines `cl({0, 1})` and `cl({4, 5})`! -/
theorem split_del6_in_cl01_and_cl45 (M : FinMatroid α) (R : Finset α) (e : Fin 8 ≃ {z : α // z ∈ R})
    (hmatch : MatroidMatchesMask70 M R e splitMask70) (hRrank : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b}) (x : α) (hxR : x ∉ R)
    (hR'rank : M.rank (insert x (R.erase (e 6).1)) = 4)
    (hnew : IsSplit8Matroid M (insert x (R.erase (e 6).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e 6).1))) :
    x ∈ M.closure {(e 0).1, (e 1).1} ∧ x ∈ M.closure {(e 4).1, (e 5).1} := by
  rcases hnew with ⟨e', hm'⟩ | ⟨e', hm'⟩
  · obtain ⟨σ, _, hperm_iff, hagree, havoid⟩ := replacement_setup M R e splitMask70 hmatch 6 x hxR splitMask70 e' hm'
    obtain ⟨_, hdeg, hd5⟩ := del_invariants_of_perm splitMask70 splitMask70 6 σ hagree
    rw [nbDeg5Count_split, nbDeg5Count_split] at hd5
    have hsym6 : σ.symm 6 = 6 := Fin.ext (by
      have h := hd5
      have hrhs : (if (6 : Fin 8).val = 6 then 4 else if (6 : Fin 8).val = 0 ∨ (6 : Fin 8).val = 1 ∨ (6 : Fin 8).val = 4 ∨ (6 : Fin 8).val = 5 then 3 else 0) = 4 := rfl
      rw [hrhs] at h
      by_cases h1 : (σ.symm 6).val = 6
      · exact h1
      · rw [ite_eq_right h1] at h
        by_cases h2 : (σ.symm 6).val = 0 ∨ (σ.symm 6).val = 1 ∨ (σ.symm 6).val = 4 ∨ (σ.symm 6).val = 5
        · rw [ite_eq_left h2] at h; omega
        · rw [ite_eq_right h2] at h; omega)
    have hσ6 : σ 6 = 6 := calc σ 6 = σ (σ.symm 6) := congrArg σ hsym6.symm
      _ = 6 := σ.apply_symm_apply 6
    have hdeg_s : ∀ v : Fin 8, nbDegAvoid splitMask70 6 (σ.symm v).val = nbDegAvoid splitMask70 6 v.val := fun v => by
      have := hdeg v; rw [hsym6] at this; exact this
    have hB_img : ∀ j : Fin 8, (j = 2 ∨ j = 3 ∨ j = 7) → (σ j = 2 ∨ σ j = 3 ∨ σ j = 7) := fun j hj => by
      have h := hdeg_s (σ j); rw [σ.symm_apply_apply] at h
      have hjne : j ≠ 6 := by rcases hj with rfl | rfl | rfl <;> decide
      have hσjne : σ j ≠ 6 := fun h0 => hjne (σ.injective (h0.trans hσ6.symm))
      rw [nbDegAvoid_split6 j hjne, nbDegAvoid_split6 (σ j) hσjne] at h
      have hj8 : (if j.val = 2 ∨ j.val = 3 ∨ j.val = 7 then 8 else 5) = 8 := by rcases hj with rfl | rfl | rfl <;> rfl
      rw [hj8] at h
      split_ifs at h with h1
      · rcases h1 with h1 | h1 | h1 <;> [exact Or.inl (Fin.ext h1); exact Or.inr (Or.inl (Fin.ext h1)); exact Or.inr (Or.inr (Fin.ext h1))]
      · omega
    have hA_img : ∀ j : Fin 8, (j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5) → (σ j = 0 ∨ σ j = 1 ∨ σ j = 4 ∨ σ j = 5) := fun j hj => by
      have h := hdeg_s (σ j); rw [σ.symm_apply_apply] at h
      have hjne : j ≠ 6 := by rcases hj with rfl | rfl | rfl | rfl <;> decide
      have hσjne : σ j ≠ 6 := fun h0 => hjne (σ.injective (h0.trans hσ6.symm))
      rw [nbDegAvoid_split6 j hjne, nbDegAvoid_split6 (σ j) hσjne] at h
      have hj5 : (if j.val = 2 ∨ j.val = 3 ∨ j.val = 7 then 8 else 5) = 5 := by rcases hj with rfl | rfl | rfl | rfl <;> rfl
      rw [hj5] at h
      split_ifs at h with h1
      · omega
      · have hne2 : σ j ≠ 2 := fun hx => h1 (Or.inl (congrArg Fin.val hx))
        have hne3 : σ j ≠ 3 := fun hx => h1 (Or.inr (Or.inl (congrArg Fin.val hx)))
        have hne7 : σ j ≠ 7 := fun hx => h1 (Or.inr (Or.inr (congrArg Fin.val hx)))
        exact fin8_compl_2367 (σ j) hne2 hne3 hσjne hne7
    let idxA : Fin 8 → Fin 4 := fun v => if v = 0 then 0 else if v = 1 then 1 else if v = 4 then 2 else 3
    let idxB : Fin 8 → Fin 3 := fun v => if v = 2 then 0 else if v = 3 then 1 else 2
    have hA_inj : ∀ u v : Fin 8, (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 5) → (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5) → u ≠ v → idxA u ≠ idxA v := by
      intro u v hu hv huv; rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> (dsimp only [idxA]; first | exact (huv rfl).elim | decide)
    have hB_inj : ∀ u v : Fin 8, (u = 2 ∨ u = 3 ∨ u = 7) → (v = 2 ∨ v = 3 ∨ v = 7) → u ≠ v → idxB u ≠ idxB v := by
      intro u v hu hv huv; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> (dsimp only [idxB]; first | exact (huv rfl).elim | decide)
    have h0' := hA_img 0 (Or.inl rfl); have h1' := hA_img 1 (Or.inr (Or.inl rfl))
    have h4' := hA_img 4 (Or.inr (Or.inr (Or.inl rfl))); have h5' := hA_img 5 (Or.inr (Or.inr (Or.inr rfl)))
    have h2' := hB_img 2 (Or.inl rfl); have h3' := hB_img 3 (Or.inr (Or.inl rfl)); have h7' := hB_img 7 (Or.inr (Or.inr rfl))
    obtain ⟨i1, hi1⟩ := perms4At_complete (idxA (σ 0)) (idxA (σ 1)) (idxA (σ 4)) (idxA (σ 5))
      (hA_inj _ _ h0' h1' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h0' h4' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h0' h5' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h1' h4' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h1' h5' (fun h => by have := σ.injective h; contradiction))
      (hA_inj _ _ h4' h5' (fun h => by have := σ.injective h; contradiction))
    obtain ⟨i2, hi2⟩ := perms3At_complete (idxB (σ 2)) (idxB (σ 3)) (idxB (σ 7))
      (hB_inj _ _ h2' h3' (fun h => by have := σ.injective h; contradiction))
      (hB_inj _ _ h2' h7' (fun h => by have := σ.injective h; contradiction))
      (hB_inj _ _ h3' h7' (fun h => by have := σ.injective h; contradiction))
    have hpeq : encodePerm8 σ = mkPermSplit6 i1.val i2.val := by
      unfold encodePerm8 mkPermSplit6
      rw [hi1, hi2, hσ6]
      have hrA : ∀ v : Fin 8, (v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 5) →
          (if (idxA v).val == 0 then 0 else if (idxA v).val == 1 then 1 else if (idxA v).val == 2 then 4 else 5) = v.val := by
        intro v hv; rcases hv with rfl | rfl | rfl | rfl <;> rfl
      have hrB : ∀ v : Fin 8, (v = 2 ∨ v = 3 ∨ v = 7) →
          (if (idxB v).val == 0 then 2 else if (idxB v).val == 1 then 3 else 7) = v.val := by
        intro v hv; rcases hv with rfl | rfl | rfl <;> rfl
      simp only [hrA _ h0', hrA _ h1', hrA _ h4', hrA _ h5', hrB _ h2', hrB _ h3', hrB _ h7']; rfl
    have hav_eq : (permMask70 (encodePerm8 σ) splitMask70 &&& av6Mask70) = (splitMask70 &&& av6Mask70) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hk : k < 70
      · by_cases h6 : av6Mask70.testBit k = true
        · rw [h6, Bool.and_true, Bool.and_true]
          exact havoid ⟨k, hk⟩ (by change (!((quadMask ⟨k, hk⟩).testBit 6)) = true; rw [← avMasks_spec.2.2 ⟨k, hk⟩]; exact h6)
        · simp [Bool.eq_false_iff.mpr h6]
      · have hlt : av6Mask70 < 2 ^ 70 := avMasks_lt_pow70.2.2.1
        rw [testBit_false_of_lt_pow70 hlt hk]
        simp
    let R' := insert x (R.erase (e 6).1)
    let ef := replacementEquiv R e 6 x hxR
    rcases (by rw [hpeq] at hav_eq ⊢; exact split_del6_144_check i1 i2 hav_eq :
        permMask70 (encodePerm8 σ) splitMask70 = splitMask70 ∨
        permMask70 (encodePerm8 σ) splitMask70 = splitSw14Mask70) with hsame | hsw
    · -- Kill `g = splitMask70` using simplicity: `l = {0, 4}`, `h = {1, 2, 5}`, basis `{0, 1, 2, 5}`!
      exfalso
      have hm_ef : MatroidMatchesMask70 M R' ef splitMask70 := fun q => by
        change ¬ M.Indep ((quadFinset q).image fun i => if i = 6 then x else (e i).1) ↔ _
        rw [hperm_iff q, hsame]
      have h6_cl_l : (e 6).1 ∈ M.closure {(e 0).1, (e 4).1} :=
        mem_closure_of_tri_mask M R e splitMask70 hmatch hRrank hsimple 6 0 4 (by decide) (by decide) (by decide) strict_simplicity_data.2.2.2.1
      have hef_eq : ∀ i : Fin 8, (ef i).1 = if i = 6 then x else (e i).1 := fun i => replacementEquiv_apply R e 6 x hxR i
      have hx_cl_l : x ∈ M.closure {(e 0).1, (e 4).1} := by
        have h := mem_closure_of_tri_mask M R' ef splitMask70 hm_ef hR'rank hsimple 6 0 4 (by decide) (by decide) (by decide) strict_simplicity_data.2.2.2.1
        rw [hef_eq 6, hef_eq 0, hef_eq 4] at h; simpa using h
      have h0125_ind : M.Indep {(e 0).1, (e 1).1, (e 2).1, (e 5).1} := by
        let q : Fin 70 := ⟨qIdxAt 39, (qIdxAt_spec 39 (by decide) (by decide)).1⟩
        have hqf : quadFinset q = {0, 1, 2, 5} := by
          change mask8ToFinset (quads8At (qIdxAt 39)) = _
          rw [(qIdxAt_spec 39 (by decide) (by decide)).2]; exact mask8_39_eq
        have hind := not_not.mp (fun h => by
          have := (hmatch q).mp h; rw [show q.val = qIdxAt 39 from rfl] at this
          exact absurd this (by rw [strict_simplicity_data.2.2.2.2.2.2.2.1]; decide))
        rw [hqf] at hind; simp only [Finset.image_insert, Finset.image_singleton] at hind; exact hind
      have h125_ind : M.Indep {(e 1).1, (e 2).1, (e 5).1} := M.indep_subset (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) h0125_ind
      have h1256_dep : ¬ M.Indep {(e 6).1, (e 1).1, (e 2).1, (e 5).1} := by
        let q : Fin 70 := ⟨qIdxAt 102, (qIdxAt_spec 102 (by decide) (by decide)).1⟩
        have hqf : quadFinset q = {1, 2, 5, 6} := by
          change mask8ToFinset (quads8At (qIdxAt 102)) = _
          rw [(qIdxAt_spec 102 (by decide) (by decide)).2]; exact mask8_102_eq
        have hdep := (hmatch q).mpr strict_simplicity_data.2.2.2.2.2.2.1
        rw [hqf] at hdep
        simp only [Finset.image_insert, Finset.image_singleton] at hdep
        have hEq : ({(e 1).1, (e 2).1, (e 5).1, (e 6).1} : Finset α) = {(e 6).1, (e 1).1, (e 2).1, (e 5).1} := by
          rw [Finset.pair_comm (e 5).1 (e 6).1, Finset.insert_comm (e 2).1 (e 6).1, Finset.insert_comm (e 1).1 (e 6).1]
        rwa [hEq] at hdep
      have hx125_dep : ¬ M.Indep {x, (e 1).1, (e 2).1, (e 5).1} := by
        let q : Fin 70 := ⟨qIdxAt 102, (qIdxAt_spec 102 (by decide) (by decide)).1⟩
        have hqf : quadFinset q = {1, 2, 5, 6} := by
          change mask8ToFinset (quads8At (qIdxAt 102)) = _
          rw [(qIdxAt_spec 102 (by decide) (by decide)).2]; exact mask8_102_eq
        have hdep := (hm_ef q).mpr strict_simplicity_data.2.2.2.2.2.2.1
        rw [hqf] at hdep
        simp only [Finset.image_insert, Finset.image_singleton, hef_eq] at hdep
        simp only [show (1 : Fin 8) ≠ 6 by decide, show (2 : Fin 8) ≠ 6 by decide, show (5 : Fin 8) ≠ 6 by decide, ite_true, ite_false] at hdep
        have hEq : ({(e 1).1, (e 2).1, (e 5).1, x} : Finset α) = {x, (e 1).1, (e 2).1, (e 5).1} := by
          rw [Finset.pair_comm (e 5).1 x, Finset.insert_comm (e 2).1 x, Finset.insert_comm (e 1).1 x]
        rwa [hEq] at hdep
      have h6_cl_h : (e 6).1 ∈ M.closure {(e 1).1, (e 2).1, (e 5).1} :=
        (M.mem_closure_iff_of_indep h125_ind (fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h <;> exact absurd (e.injective (Subtype.ext h)) (by decide))).mpr h1256_dep
      have hx_cl_h : x ∈ M.closure {(e 1).1, (e 2).1, (e 5).1} :=
        (M.mem_closure_iff_of_indep h125_ind (fun hm => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h <;> exact hxR (h ▸ (e _).2))).mpr hx125_dep
      exact not_same_line_and_plane_of_simple M hsimple (fun (h : x = (e 6).1) => hxR (by rw [h]; exact (e 6).2))
        (Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide)))
        (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))])
        hx_cl_l h6_cl_l hx_cl_h h6_cl_h
        (by calc 4 = ({(e 0).1, (e 1).1, (e 2).1, (e 5).1} : Finset α).card := by
                  rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                      Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                      Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
              _ ≤ M.rank ({(e 0).1, (e 4).1} ∪ {(e 1).1, (e 2).1, (e 5).1}) :=
                  M.card_le_rank (fun z hz => by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl | rfl; exact Or.inl (Or.inl rfl); exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))) h0125_ind)
    · -- `g = splitSw14Mask70` ⇒ triangles `{0, 1, 6}` and `{4, 5, 6}`!
      have hm_ef : MatroidMatchesMask70 M R' ef splitSw14Mask70 := fun q => by
        change ¬ M.Indep ((quadFinset q).image fun i => if i = 6 then x else (e i).1) ↔ _
        rw [hperm_iff q, hsw]
      have hef_eq : ∀ i : Fin 8, (ef i).1 = if i = 6 then x else (e i).1 := fun i => replacementEquiv_apply R e 6 x hxR i
      have hx1 := mem_closure_of_tri_mask M R' ef splitSw14Mask70 hm_ef hR'rank hsimple 6 0 1 (by decide) (by decide) (by decide)
        strict_simplicity_data.2.2.2.2.2.2.2.2.2.1
      have hx2 := mem_closure_of_tri_mask M R' ef splitSw14Mask70 hm_ef hR'rank hsimple 6 4 5 (by decide) (by decide) (by decide)
        strict_simplicity_data.2.2.2.2.2.2.2.2.2.2.1
      rw [hef_eq 6, hef_eq 0, hef_eq 1] at hx1
      rw [hef_eq 6, hef_eq 4, hef_eq 5] at hx2
      exact ⟨by simpa using hx1, by simpa using hx2⟩
  · obtain ⟨σ, _, _, hagree, _⟩ := replacement_setup M R e splitMask70 hmatch 6 x hxR spikeMask70 e' hm'
    have hc := (del_invariants_of_perm splitMask70 spikeMask70 6 σ hagree).1
    rw [nbCountAvoid_spike, nbCountAvoid_split] at hc
    split_ifs at hc <;> omega

end StrictRank4

/-! ## Section 4: Astra #117 Theorem 4.1 (Rank-`≤ 4`) & Helium B3 Theorem 2 (Rank-5 Tight Split) -/

section Rank4And5Computable

private def subPair (k : Fin 3) (b0 b1 : Bool) : Finset (Fin 6) :=
  let a : Fin 6 := ⟨2 * k.val, by omega⟩
  let b : Fin 6 := ⟨2 * k.val + 1, by omega⟩
  (if b0 then {a} else ∅) ∪ (if b1 then {b} else ∅)

private lemma k4_subPair_cover :
    ∀ (k₁ k₂ : Fin 3) (a0 a1 b0 b1 : Bool),
      (∀ t : Finset (Fin 6), t.card = 3 → t ∉ k4Triangles →
        (t ∩ (subPair k₁ a0 a1 ∪ subPair k₂ b0 b1)).Nonempty) →
      k₁ ≠ k₂ ∧ a0 = true ∧ a1 = true ∧ b0 = true ∧ b1 = true := by
  decide +kernel

private def k4MaxLines : Finset (Finset (Fin 6)) :=
  k4Triangles ∪ {k4Pair 0, k4Pair 1, k4Pair 2}

private lemma k4_rk2_sub_maxLine :
    ∀ S : Finset (Fin 6),
      (∀ t : Finset (Fin 6), t ⊆ S → t.card = 3 → t ∈ k4Triangles) →
      ∃ L ∈ k4MaxLines, S ⊆ L := by
  decide +kernel

private lemma k4_two_maxLines_miss_hpath :
    ∀ L₁ ∈ k4MaxLines, ∀ L₂ ∈ k4MaxLines,
      ∃ T : Finset (Fin 6),
        T.card = 3 ∧ T ∉ k4Triangles ∧ (Finset.univ \ T) ∉ k4Triangles ∧
        (T ∩ L₁).card < 2 ∧ (T ∩ L₂).card < 2 := by
  decide +kernel

private lemma k4_five_pts_two_intersecting_tris :
    ∀ i : Fin 6,
      ∃ t₁ t₂ : Finset (Fin 6),
        t₁ ∈ k4Triangles ∧ t₂ ∈ k4Triangles ∧ t₁ ≠ t₂ ∧
        i ∉ t₁ ∧ i ∉ t₂ ∧ (t₁ ∩ t₂).Nonempty := by
  decide +kernel

private lemma k4_not_mem_other_lines :
    ∀ (j : Fin 6) (k : Fin 3), k ≠ k4PairIdx j →
      insert j (k4Pair k) ∉ k4Triangles ∧ j ∉ k4Pair k := by
  decide +kernel

private lemma k4_exists_indep_triple_in_five :
    ∀ i : Fin 6, ∃ t : Finset (Fin 6), i ∉ t ∧ t.card = 3 ∧ t ∉ k4Triangles := by
  decide +kernel

private lemma split_del_H_no_intersecting_tris :
    ∀ y : Fin 8, (y = 0 ∨ y = 1 ∨ y = 4 ∨ y = 5 ∨ y = 6) →
      ∀ t₁ t₂ : Fin 56, t₁ ≠ t₂ →
        (t₁.val = 16 ∨ t₁.val = 33 ∨ t₁.val = 39) →
        (t₂.val = 16 ∨ t₂.val = 33 ∨ t₂.val = 39) →
        !(tripleMask t₁).testBit y.val → !(tripleMask t₂).testBit y.val →
        (tripleMask t₁ &&& tripleMask t₂) = 0 := by
  decide +kernel

private lemma fin6_sub_pair_eq_subPair :
    ∀ (S : Finset (Fin 6)) (k : Fin 3), S ⊆ k4Pair k →
      ∃ b0 b1 : Bool, S = subPair k b0 b1 := by
  decide +kernel

private lemma k4Pair_eq_subPair_tt (k : Fin 3) :
    subPair k true true = k4Pair k := by
  fin_cases k <;> decide

private lemma k4_other_two_pairs (k : Fin 3) :
    ∃ k₁ k₂ : Fin 3, k₁ ≠ k ∧ k₂ ≠ k ∧ k₁ ≠ k₂ := by
  fin_cases k
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma strict_4set_has_ntri_b :
    allLt 256 (fun u => !(pop8 u == 4) ||
      !allLt 56 (fun t => !((triples8At t &&& u) == triples8At t) ||
        hasTriMask splitMask70 t || hasTriMask spikeMask70 t)) = true := by
  decide +kernel

private lemma strict_4set_has_ntri (u : Fin 256) (hu : pop8 u.val = 4) :
    ∃ t : Fin 56, (tripleMask t &&& u.val) = tripleMask t ∧
      hasTriMask splitMask70 t.val = false ∧ hasTriMask spikeMask70 t.val = false := by
  have h := allLt_spec strict_4set_has_ntri_b u.val u.isLt
  simp only [hu, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h
  by_contra hno; push Not at hno
  have hall : allLt 56 (fun t => !((triples8At t &&& u.val) == triples8At t) ||
      hasTriMask splitMask70 t || hasTriMask spikeMask70 t) = true := by
    have hgo : ∀ n ≤ 56, allLt n (fun t => !((triples8At t &&& u.val) == triples8At t) ||
        hasTriMask splitMask70 t || hasTriMask spikeMask70 t) = true := fun n => by
      induction n with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk; simp only [allLt, Bool.and_eq_true]
        refine ⟨?_, ih (by omega)⟩
        by_cases hsub : (triples8At k &&& u.val) = triples8At k
        · by_cases hs : hasTriMask splitMask70 k = true
          · simp [hs]
          · have hp : hasTriMask spikeMask70 k = true := Bool.eq_true_of_not_eq_false fun hpf =>
              hno ⟨k, by omega⟩ hsub (Bool.eq_false_iff.mpr hs) hpf
            simp [hp]
        · simp [beq_eq_false_iff_ne.mpr hsub]
    exact hgo 56 le_rfl
  rw [hall] at h; cases h

private lemma strict_6set_has_bas_b :
    allLt 256 (fun u => !(pop8 u == 6) ||
      (!allLt 70 (fun q => !((quads8At q &&& u) == quads8At q) || splitMask70.testBit q) &&
       !allLt 70 (fun q => !((quads8At q &&& u) == quads8At q) || spikeMask70.testBit q))) = true := by
  decide +kernel

private lemma strict_6set_has_bas (u : Fin 256) (hu : pop8 u.val = 6) :
    (∃ q : Fin 70, (quadMask q &&& u.val) = quadMask q ∧ splitMask70.testBit q.val = false) ∧
    (∃ q : Fin 70, (quadMask q &&& u.val) = quadMask q ∧ spikeMask70.testBit q.val = false) := by
  have h := allLt_spec strict_6set_has_bas_b u.val u.isLt
  simp only [hu, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hex : ∀ (mask : Nat), allLt 70 (fun q => !((quads8At q &&& u.val) == quads8At q) || mask.testBit q) = false →
      ∃ q : Fin 70, (quadMask q &&& u.val) = quadMask q ∧ mask.testBit q.val = false := fun mask hmf => by
    by_contra hno; push Not at hno
    have hall : allLt 70 (fun q => !((quads8At q &&& u.val) == quads8At q) || mask.testBit q) = true := by
      have hgo : ∀ n ≤ 70, allLt n (fun q => !((quads8At q &&& u.val) == quads8At q) || mask.testBit q) = true := fun n => by
        induction n with
        | zero => intro _; rfl
        | succ k ih =>
          intro hk; simp only [allLt, Bool.and_eq_true]
          refine ⟨?_, ih (by omega)⟩
          by_cases hsub : (quads8At k &&& u.val) = quads8At k
          · have hm : mask.testBit k = true := Bool.eq_true_of_not_eq_false (hno ⟨k, by omega⟩ hsub)
            simp [hm]
          · simp [beq_eq_false_iff_ne.mpr hsub]
      exact hgo 70 le_rfl
    rw [hall] at hmf; cases hmf
  exact ⟨hex splitMask70 h.1, hex spikeMask70 h.2⟩

private lemma fin8_bit_115 : ∀ i : Fin 8, i ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)) → (115 : Nat).testBit i.val = true := by decide +kernel
private lemma fin8_bit_67 : ∀ j : Fin 8, (67 : Nat).testBit j.val = true ↔ j = 0 ∨ j = 1 ∨ j = 6 := by decide +kernel
private lemma fin8_bit_112 : ∀ j : Fin 8, (112 : Nat).testBit j.val = true ↔ j = 4 ∨ j = 5 ∨ j = 6 := by decide +kernel
private lemma fin8_bit_19 : ∀ j : Fin 8, (19 : Nat).testBit j.val = true ↔ j = 0 ∨ j = 1 ∨ j = 4 := by decide +kernel
private lemma k4Pair0_mem_maxLines : k4Pair 0 ∈ k4MaxLines := by decide

end Rank4And5Computable

section Rank4And5Main

open scoped Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Helper: in a simple rank-4 matroid, any bad 2-base-partitionable 8-element residual `R`
either contains a 6-point `K_4` plane or is isomorphic to `S_8` or `P_8`. -/
private lemma bad_rank4_residual_dichotomy (M : FinMatroid α) (R : Finset α)
    (hRc : R.card = 8) (hRr : M.rank R = 4)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    (h2b : HasTwoBasePartition (matroidRestrict M R))
    (hbad : ¬ IsGoodMatroid (matroidRestrict M R)) :
    (∃ H : Finset α, H ⊆ R ∧ H.card = 6 ∧ M.rank H = 3 ∧ IsK4Matroid M H) ∨
    IsSplit8Matroid M R ∨ IsSpike8Matroid M R := by
  let MR := matroidRestrict M R
  have hMRc : Fintype.card {x : α // x ∈ R} = 8 := by simpa [Fintype.card_coe] using hRc
  have hMRr : MR.rank Finset.univ = 4 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ R}).image Subtype.val = R by ext x; simp, hRr]
  have hle2r : ∀ X : Finset α, X ⊆ R → X.card ≤ 2 * M.rank X := fun X hXR => by
    let X' : Finset {x : α // x ∈ R} := Finset.univ.filter fun a => a.1 ∈ X
    have hX'img : X'.image Subtype.val = X := by
      ext x; simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hx => ⟨⟨x, hXR hx⟩, hx, rfl⟩⟩
    have hX'c : X'.card = X.card := by rw [← Finset.card_image_of_injective X' Subtype.val_injective, hX'img]
    have h2 := (two_bases_partition_iff MR (by omega)).mp h2b X'
    rw [matroidRestrict_rank, hX'img, hX'c] at h2; exact h2
  by_cases hstrict : ∀ X : Finset α, X ⊆ R → X.Nonempty → X ≠ R → X.card < 2 * M.rank X
  · exact Or.inr (strict_bad_rank4_classification M R hRc hRr hstrict hbad)
  · push Not at hstrict
    obtain ⟨X, hXR, hXne, hXneR, hXge⟩ := hstrict
    have hXeq : X.card = 2 * M.rank X := le_antisymm (hle2r X hXR) hXge
    have hXlt8 : X.card < 8 := by
      have hss := Finset.ssubset_iff_subset_ne.mpr ⟨hXR, hXneR⟩
      have := Finset.card_lt_card hss; omega
    have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
    have hXrk_cases : M.rank X = 1 ∨ M.rank X = 2 ∨ M.rank X = 3 := by omega
    rcases hXrk_cases with hr1 | hr2 | hr3
    · -- `|X| = 2`, `M.rank X = 1` contradicts simplicity!
      exfalso
      obtain ⟨a, b, hab, hXab⟩ := Finset.card_eq_two.mp (show X.card = 2 by omega)
      have h2 := M.rank_eq_card_iff_indep.mpr (hsimple a b hab)
      rw [Finset.card_pair hab, ← hXab] at h2; omega
    · -- `|X| = 4`, `M.rank X = 2`: `rank2_universal_gluing` makes `MR` good (since `MR / X'` has rank 2)!
      exfalso
      let X' : Finset {x : α // x ∈ R} := Finset.univ.filter fun a => a.1 ∈ X
      have hX'img : X'.image Subtype.val = X := by
        ext x; simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hx => ⟨⟨x, hXR hx⟩, hx, rfl⟩⟩
      have hX'c : X'.card = 4 := by rw [← Finset.card_image_of_injective X' Subtype.val_injective, hX'img]; omega
      have hX'r : MR.rank X' = 2 := by rw [matroidRestrict_rank, hX'img, hr2]
      have hC_card : Fintype.card {a : {x : α // x ∈ R} // a ∉ X'} = 4 := by
        have h1 := Fintype.card_subtype_compl (p := fun a : {x : α // x ∈ R} => a ∈ X')
        rw [hMRc, Fintype.card_coe, hX'c] at h1; exact h1
      have hC_rank : (matroidContract MR X').rank Finset.univ = 2 := by
        rw [matroidContract_rank, show (Finset.univ : Finset {a : {x : α // x ∈ R} // a ∉ X'}).image Subtype.val ∪ X' = Finset.univ by
          ext a; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
          by_cases h : a ∈ X'; exact Or.inr h; exact Or.inl ⟨⟨a, h⟩, rfl⟩, hMRr, hX'r]
      have hC_2b : HasTwoBasePartition (matroidContract MR X') := by
        rw [two_bases_partition_iff _ (by omega)]
        intro S
        rw [matroidContract_rank]
        let Y : Finset α := (S.image Subtype.val ∪ X').image Subtype.val
        have hYR : Y ⊆ R := fun y hy => by rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact a.2
        have hdisj : Disjoint (S.image Subtype.val) X' := Finset.disjoint_left.mpr fun a h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨b, _, rfl⟩; exact b.2 h2
        have hYc : Y.card = S.card + 4 := by
          dsimp only [Y]
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_union_of_disjoint hdisj,
              Finset.card_image_of_injective _ Subtype.val_injective, hX'c]
        have hYr : MR.rank (S.image Subtype.val ∪ X') = M.rank Y := matroidRestrict_rank M R _
        have hle := hle2r Y hYR
        rw [hYr, hX'r]; omega
      exact hbad (rank2_universal_gluing MR X' (by omega) h2b hX'c hX'r (isGoodMatroid_of_rank_two _ hC_card hC_rank hC_2b))
    · -- `|X| = 6`, `M.rank X = 3`: `rank1_universal_gluing_symm` forces `M | X` to be bad, hence `IsK4Matroid M X`!
      left
      let X' : Finset {x : α // x ∈ R} := Finset.univ.filter fun a => a.1 ∈ X
      have hX'img : X'.image Subtype.val = X := by
        ext x; simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hx => ⟨⟨x, hXR hx⟩, hx, rfl⟩⟩
      have hX'c : X'.card = 6 := by rw [← Finset.card_image_of_injective X' Subtype.val_injective, hX'img]; omega
      have hX'r : MR.rank X' = 3 := by rw [matroidRestrict_rank, hX'img, hr3]
      have hX_2b : HasTwoBasePartition (matroidRestrict M X) := by
        rw [two_bases_partition_iff _ (by
          rw [Fintype.card_coe, matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ X}).image Subtype.val = X by ext x; simp, hr3]; omega)]
        intro S
        rw [matroidRestrict_rank]
        have hsub : S.image Subtype.val ⊆ R := fun y hy => by rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩; exact hXR a.2
        have := hle2r _ hsub
        rwa [Finset.card_image_of_injective _ Subtype.val_injective] at this
      have hX_bad : ¬ IsGoodMatroid (matroidRestrict M X) := fun hgood => by
        let eX : {a : {x : α // x ∈ R} // a ∈ X'} ≃ {x : α // x ∈ X} :=
          { toFun := fun a => ⟨a.1.1, (Finset.mem_filter.mp a.2).2⟩
            invFun := fun x => ⟨⟨x.1, hXR x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        have htr : matroidRestrict MR X' = matroidTransfer (matroidRestrict M X) eX.symm := by
          ext S
          change M.Indep ((S.image Subtype.val).image Subtype.val) ↔ M.Indep ((S.image eX.symm.symm).image Subtype.val)
          rw [Finset.image_image, Finset.image_image]; rfl
        have hX'_good : IsGoodMatroid (matroidRestrict MR X') := htr ▸ (isGoodMatroid_transfer _ _).mpr hgood
        have hcomp2 : (Finset.univ \ X').card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hMRc, hX'c]
        exact hbad (rank1_universal_gluing_symm MR X' (by omega) h2b hcomp2 (by omega) hX'_good)
      exact ⟨X, hXR, by omega, hr3, bad_rank3_subset_is_k4 M X (by omega) hr3 hX_2b hX_bad⟩

/-- Helper: in a simple rank-4 matroid, any single replacement `R' = insert x (R.erase y)` of a
strict 8-element residual `R` still splits into 2 bases of rank 4! -/
private lemma rank4_strict_swap_splits_two_bases (M : FinMatroid α) (R : Finset α)
    (hRc : R.card = 8) (_hRr : M.rank R = 4)
    (hstrict : ∀ X : Finset α, X ⊆ R → X.Nonempty → X ≠ R → X.card < 2 * M.rank X)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    (y : α) (hyR : y ∈ R) (x : α) (hxR : x ∉ R)
    (hR'r : M.rank (insert x (R.erase y)) = 4) :
    HasTwoBasePartition (matroidRestrict M (insert x (R.erase y))) := by
  let R' := insert x (R.erase y)
  have hR'c : R'.card = 8 := by
    rw [Finset.card_insert_of_notMem (fun h => hxR (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hyR, hRc]
  have hMR'r : (matroidRestrict M R').rank Finset.univ = 4 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {z : α // z ∈ R'}).image Subtype.val = R' by ext z; simp, hR'r]
  rw [two_bases_partition_iff _ (by rw [Fintype.card_coe, hR'c, hMR'r])]
  intro S
  rw [matroidRestrict_rank]
  let Y := S.image Subtype.val
  have hYc : Y.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hYR' : Y ⊆ R' := fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩; exact a.2
  rw [← hYc]
  change Y.card ≤ 2 * M.rank Y
  let Y₀ := Y.erase x
  have hY0R : Y₀ ⊆ R := fun z hz => by
    have h1 := hYR' (Finset.mem_of_mem_erase hz)
    exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp h1).resolve_left (Finset.mem_erase.mp hz).1)
  have hY0_neR : Y₀ ≠ R := fun h => by
    have hy0 : y ∈ Y₀ := h ▸ hyR
    have h1 := hYR' (Finset.mem_of_mem_erase hy0)
    rcases Finset.mem_insert.mp h1 with rfl | h2
    · exact hxR hyR
    · exact (Finset.mem_erase.mp h2).1 rfl
  have hY_le : Y.card ≤ Y₀.card + 1 := by
    by_cases hxY : x ∈ Y
    · dsimp only [Y₀]; rw [Finset.card_erase_of_mem hxY]; have := Finset.card_pos.mpr ⟨x, hxY⟩; omega
    · dsimp only [Y₀]; rw [Finset.erase_eq_of_notMem hxY]; omega
  by_cases hY0e : Y₀ = ∅
  · by_cases hYe : Y = ∅
    · simp [hYe]
    · obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hYe
      have h1 : 1 ≤ M.rank Y := by
        have hne : ∃ w : α, w ≠ z := by
          by_contra hall; push Not at hall
          have hle1 : R.card ≤ 1 := by
            calc R.card ≤ ({z} : Finset α).card := Finset.card_le_card fun w _ => Finset.mem_singleton.mpr (hall w)
              _ = 1 := Finset.card_singleton z
          omega
        obtain ⟨w, hw⟩ := hne
        have hz_ind : M.Indep {z} := M.indep_subset (by simp) (hsimple z w hw.symm)
        calc 1 = ({z} : Finset α).card := (Finset.card_singleton z).symm
          _ ≤ M.rank Y := M.card_le_rank (Finset.singleton_subset_iff.mpr hz) hz_ind
      have hY0c : Y₀.card = 0 := by simp [hY0e]
      omega
  · have hlt := hstrict Y₀ hY0R (Finset.nonempty_iff_ne_empty.mpr hY0e) hY0_neR
    have hrm : M.rank Y₀ ≤ M.rank Y := M.rank_mono (Finset.erase_subset x Y)
    omega

/-- Helper: if `R \ {y}` has no two distinct intersecting triangles, then `insert x (R.erase y)`
cannot contain a 6-point `K_4` plane! -/
private lemma rank4_no_k4_plane_of_no_intersecting_tris (M : FinMatroid α) (R : Finset α)
    (y : α) (x : α) (_hxR : x ∉ R)
    (hno : ∀ t₁ t₂ : Finset α, t₁ ⊆ R.erase y → t₂ ⊆ R.erase y →
      t₁.card = 3 → t₂.card = 3 → ¬ M.Indep t₁ → ¬ M.Indep t₂ → t₁ ≠ t₂ → Disjoint t₁ t₂) :
    ¬ ∃ H : Finset α, H ⊆ insert x (R.erase y) ∧ H.card = 6 ∧ M.rank H = 3 ∧ IsK4Matroid M H := by
  rintro ⟨H, hHR', hHc, _, e, _, htri⟩
  have hex_i : ∃ i : Fin 6, ∀ j : Fin 6, j ≠ i → (e j).1 ∈ R.erase y := by
    by_cases hxH : x ∈ H
    · refine ⟨e.symm ⟨x, hxH⟩, fun j hj => ?_⟩
      have hne : (e j).1 ≠ x := fun h => hj (e.injective (Subtype.ext (by simpa using h)))
      exact (Finset.mem_insert.mp (hHR' (e j).2)).resolve_left hne
    · refine ⟨0, fun j _ => (Finset.mem_insert.mp (hHR' (e j).2)).resolve_left (fun h => hxH (h ▸ (e j).2))⟩
  obtain ⟨i, hi⟩ := hex_i
  obtain ⟨t₁, t₂, ht1K, ht2K, hne12, hi1, hi2, ⟨w, hw⟩⟩ := k4_five_pts_two_intersecting_tris i
  let T₁ := t₁.image fun j => (e j).1
  let T₂ := t₂.image fun j => (e j).1
  have hinj : Function.Injective (fun j : Fin 6 => (e j).1) := fun a b h => e.injective (Subtype.ext h)
  have hT1sub : T₁ ⊆ R.erase y := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩; exact hi j (fun h => hi1 (h ▸ hj))
  have hT2sub : T₂ ⊆ R.erase y := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨j, hj, rfl⟩; exact hi j (fun h => hi2 (h ▸ hj))
  have hT1c : T₁.card = 3 := (Finset.card_image_of_injective _ hinj).trans (k4_tri_card3 t₁ ht1K)
  have hT2c : T₂.card = 3 := (Finset.card_image_of_injective _ hinj).trans (k4_tri_card3 t₂ ht2K)
  have hT1dep : ¬ M.Indep T₁ := (htri t₁ (k4_tri_card3 t₁ ht1K)).mpr ht1K
  have hT2dep : ¬ M.Indep T₂ := (htri t₂ (k4_tri_card3 t₂ ht2K)).mpr ht2K
  have hTne : T₁ ≠ T₂ := fun h => hne12 (by
    ext j; have := Finset.ext_iff.mp h (e j).1; simpa [T₁, T₂, hinj.eq_iff] using this)
  have hdisj := hno T₁ T₂ hT1sub hT2sub hT1c hT2c hT1dep hT2dep hTne
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).1)
    (Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).2)

/-- **Stage 2 (Astra #117 §4.2):** If a rank-4 matroid `M` partitioning into 3 bases has NO basis
with good complement, then `M` is **simple** (no loops, no parallel pairs) and has **no 9-point
rank-3 plane**! -/
private lemma rank4_simple_and_no_9plane_of_all_bad (M : FinMatroid α)
    (hr4 : M.rank Finset.univ = 4) (hsplit : HasThreeBasePartition M)
    (hno_good : ¬ HasGoodBasisComplement M) :
    (∀ a b : α, a ≠ b → M.Indep {a, b}) ∧ (∀ P : Finset α, M.rank P = 3 → P.card < 9) := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩ := hsplit
  have hno_loop : ∀ x : α, M.Indep {x} := fun x => by
    rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · exact M.indep_subset (Finset.singleton_subset_iff.mpr h0) hB₀.2.1
      · exact M.indep_subset (Finset.singleton_subset_iff.mpr h1) hB₁.2.1
    · exact M.indep_subset (Finset.singleton_subset_iff.mpr h2) hB₂.2.1
  have h3le_card : ∀ F : Finset α, F.card ≤ 3 * M.rank F := fun F => by
    have hle : ∀ B : Finset α, M.IsBasis B Finset.univ → (F ∩ B).card ≤ M.rank F := fun B hB =>
      M.card_le_rank Finset.inter_subset_left (M.indep_subset Finset.inter_subset_right hB.2.1)
    have hcov : F = (F ∩ B₀) ∪ (F ∩ B₁) ∪ (F ∩ B₂) := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hx; rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x) with h01 | h2
        · rcases Finset.mem_union.mp h01 with h0 | h1
          · exact Or.inl (Or.inl ⟨hx, h0⟩)
          · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, h2⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hsum : F.card ≤ (F ∩ B₀).card + (F ∩ B₁).card + (F ∩ B₂).card := by
      conv_lhs => rw [hcov]
      calc ((F ∩ B₀) ∪ (F ∩ B₁) ∪ (F ∩ B₂)).card
          ≤ ((F ∩ B₀) ∪ (F ∩ B₁)).card + (F ∩ B₂).card := Finset.card_union_le _ _
        _ ≤ (F ∩ B₀).card + (F ∩ B₁).card + (F ∩ B₂).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have := hle B₀ hB₀; have := hle B₁ hB₁; have := hle B₂ hB₂; omega
  -- 1. No 9-point rank-3 plane (`good_basis_of_tight_codim_one` + `rank_le_three_removable_basis`)!
  have hno9 : ∀ P : Finset α, M.rank P = 3 → P.card < 9 := fun P hPr => by
    by_contra hge
    have hPc : P.card = 9 := le_antisymm (by have := h3le_card P; omega) (by omega)
    have hsplit_P := (exists_three_bases_of_tight M P ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩ (by omega)).1
    have hP_rk : (matroidRestrict M P).rank Finset.univ = 3 := by
      rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ P}).image Subtype.val = P by ext x; simp, hPr]
    exact hno_good (good_basis_of_tight_codim_one M P ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩
      (by omega) (by omega) (rank_le_three_removable_basis _ (by omega) hsplit_P))
  -- 2. No parallel triple (`good_basis_of_tight_rank_one` + `rank_le_three_removable_basis`)!
  have hno_par3 : ∀ e : α, (M.closure {e}).card ≤ 2 := fun e => by
    by_contra hgt
    have hge3 : 3 ≤ (M.closure {e}).card := by omega
    have hre : M.rank {e} = 1 := by rw [M.rank_eq_card_iff_indep.mpr (hno_loop e), Finset.card_singleton]
    have hrcl : M.rank (M.closure {e}) = 1 := by rw [M.rank_closure, hre]
    have hcl3 : (M.closure {e}).card = 3 := le_antisymm (by have := h3le_card (M.closure {e}); omega) hge3
    have hsplit_C := (exists_three_bases_of_tight M (M.closure {e}) ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩ (by omega)).2
    have hC_rk : (matroidContract M (M.closure {e})).rank Finset.univ = 3 := by
      rw [matroidContract_rank, show (Finset.univ : Finset {x : α // x ∉ M.closure {e}}).image Subtype.val ∪ M.closure {e} = Finset.univ by
        ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases h : x ∈ M.closure {e}; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩, hr4, hrcl]
    exact hno_good (good_basis_of_tight_rank_one M (M.closure {e}) ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩
      hcl3 hrcl (rank_le_three_removable_basis _ (by omega) hsplit_C))
  -- 3. No parallel pair `{e, f}`!
  have hsimple : ∀ e f : α, e ≠ f → M.Indep {e, f} := by
    intro e f hef
    by_contra hdep
    have hfe_cl : f ∈ M.closure {e} :=
      (M.mem_closure_iff_of_indep (hno_loop e) (by simp [hef.symm])).mpr (by rwa [Finset.pair_comm])
    have hcl_eq : M.closure {e} = {e, f} := by
      refine (Finset.eq_of_subset_of_card_le (fun z hz => by
        rcases Finset.mem_insert.mp hz with hze | hz'
        · rw [hze]; exact M.subset_closure _ (Finset.mem_singleton_self e)
        · rw [Finset.mem_singleton.mp hz']; exact hfe_cl) (by rw [Finset.card_pair hef]; exact hno_par3 e)).symm
    -- Pick a basis `B` of `{B₀, B₁, B₂}` avoiding both `e` and `f`!
    have hnot_same : ∀ C : Finset α, M.IsBasis C Finset.univ → ¬ (e ∈ C ∧ f ∈ C) := fun C hC ⟨he, hf⟩ =>
      hdep (M.indep_subset (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption) hC.2.1)
    have hex_B : ∃ B : Finset α, M.IsBasis B Finset.univ ∧
        HasTwoBasePartition (matroidRestrict M (Finset.univ \ B)) ∧
        e ∉ B ∧ f ∉ B := by
      have ha := Finset.mem_union.mp (hu ▸ Finset.mem_univ e)
      have hb := Finset.mem_union.mp (hu ▸ Finset.mem_univ f)
      by_cases he0 : e ∈ B₀
      · have hf0 : f ∉ B₀ := fun h => hnot_same B₀ hB₀ ⟨he0, h⟩
        have he1 : e ∉ B₁ := fun h => Finset.disjoint_left.mp hd01 he0 h
        have he2 : e ∉ B₂ := fun h => Finset.disjoint_left.mp hd02 he0 h
        rcases hb with hb01 | hb2
        · have hf1 := (Finset.mem_union.mp hb01).resolve_left hf0
          exact ⟨B₂, hB₂, hasTwoBasePartition_of_remove_basis M hB₀ hB₁ hd02.symm hd12.symm hd01 (by ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; have := Finset.mem_union.mp (hu ▸ Finset.mem_univ x); simp at this; tauto), he2, fun h => Finset.disjoint_left.mp hd12 hf1 h⟩
        · exact ⟨B₁, hB₁, hasTwoBasePartition_of_remove_basis M hB₀ hB₂ hd01.symm hd12 hd02 (by rw [Finset.union_comm B₁ B₀]; exact hu), he1, fun h => Finset.disjoint_left.mp hd12 h hb2⟩
      · by_cases hf0 : f ∈ B₀
        · have hf1 : f ∉ B₁ := fun h => Finset.disjoint_left.mp hd01 hf0 h
          have hf2 : f ∉ B₂ := fun h => Finset.disjoint_left.mp hd02 hf0 h
          rcases ha with ha01 | ha2
          · have he1 := (Finset.mem_union.mp ha01).resolve_left he0
            exact ⟨B₂, hB₂, hasTwoBasePartition_of_remove_basis M hB₀ hB₁ hd02.symm hd12.symm hd01 (by ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]; have := Finset.mem_union.mp (hu ▸ Finset.mem_univ x); simp at this; tauto), fun h => Finset.disjoint_left.mp hd12 he1 h, hf2⟩
          · exact ⟨B₁, hB₁, hasTwoBasePartition_of_remove_basis M hB₀ hB₂ hd01.symm hd12 hd02 (by rw [Finset.union_comm B₁ B₀]; exact hu), fun h => Finset.disjoint_left.mp hd12 h ha2, hf1⟩
        · exact ⟨B₀, hB₀, hasTwoBasePartition_of_remove_basis M hB₁ hB₂ hd01 hd02 hd12 hu, he0, hf0⟩
    obtain ⟨B, hB, hR_2b, heB, hfB⟩ := hex_B
    have hBc : B.card = 4 := ((M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB).trans hr4
    -- Work in `M' := matroidContract M {e, f}` (which has ground type `{z // z ∉ ({e, f} : Finset α)}`, rank 3, loopless)!
    let EF : Finset α := {e, f}
    have hEF_rk : M.rank EF = 1 := by
      change M.rank {e, f} = 1
      rw [← hcl_eq, M.rank_closure, M.rank_eq_card_iff_indep.mpr (hno_loop e), Finset.card_singleton]
    have hEF_bas : M.IsBasis {e} EF :=
      (M.isBasis_iff_card_eq_rank (by simp [EF]) (hno_loop e)).mpr (by rw [Finset.card_singleton, hEF_rk])
    let M' := matroidContract M EF
    have hM'_rk : M'.rank Finset.univ = 3 := by
      rw [matroidContract_rank, show (Finset.univ : Finset {z : α // z ∉ EF}).image Subtype.val ∪ EF = Finset.univ by
        ext z; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        by_cases h : z ∈ EF; exact Or.inr h; exact Or.inl ⟨⟨z, h⟩, rfl⟩, hr4, hEF_rk]
    have hM'_noloop : ∀ z : {x : α // x ∉ EF}, M'.Indep {z} := fun z => by
      rw [matroidContract_indep_iff_of_isBasis M EF hEF_bas]
      have hnot : z.1 ∉ M.closure {e} := hcl_eq.symm ▸ z.2
      have hne : z.1 ≠ e := fun h => z.2 (h ▸ Finset.mem_insert_self e {f})
      have hdep_iff := M.mem_closure_iff_of_indep (e := z.1) (hno_loop e) (by simp [hne])
      have h1 := not_not.mp (mt hdep_iff.mpr hnot)
      rw [Finset.image_singleton, ← Finset.insert_eq]; exact h1
    -- Helper: for ANY basis `B'` of `M` avoiding `{e, f}` whose complement `R' = univ \ B'` has
    -- `H' = univ.filter (·.1 ∈ R')` of rank 3 and 2-base-split in `M'`, `H'` MUST be `IsK4Matroid M' H'`!
    have hK4_of_B' : ∀ B' : Finset α, M.IsBasis B' Finset.univ → e ∉ B' → f ∉ B' →
        let H' : Finset {z : α // z ∉ EF} := Finset.univ.filter fun z => z.1 ∉ B'
        HasTwoBasePartition (matroidRestrict M' H') → M'.rank H' = 3 → IsK4Matroid M' H' := by
      intro B' hB' heB' hfB' H' hH'2b hH'r
      let R' := Finset.univ \ B'
      have hB'c : B'.card = 4 := ((M.isBasis_iff_card_eq_rank hB'.1 hB'.2.1).mp hB').trans hr4
      have hR'c : R'.card = 8 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tot, hr4, hB'c]
      have hH'c : H'.card = 6 := by
        have himg : H'.image Subtype.val = R' \ EF := by
          ext z; simp only [H', R', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun ⟨a, ha, he⟩ => ⟨he ▸ ha, he ▸ a.2⟩,
                 fun ⟨hzB, hzEF⟩ => ⟨⟨z, hzEF⟩, hzB, rfl⟩⟩
        have hEFsub : EF ⊆ R' := fun z hz => by
          simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
        rw [← Finset.card_image_of_injective H' Subtype.val_injective, himg,
            Finset.card_sdiff_of_subset hEFsub, hR'c, Finset.card_pair hef]
      -- Show `matroidRestrict M R'` splits into 2 bases (combine `{e}`, `{f}` with the 2 bases of `M' | H'`)!
      let MR' := matroidRestrict M R'
      let EF' : Finset {z : α // z ∈ R'} := Finset.univ.filter fun z => z.1 ∈ EF
      have hEF'img : EF'.image Subtype.val = EF := by
        ext z; simp only [EF', R', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hz; refine ⟨⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩, hz, rfl⟩
          simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have hEF'c : EF'.card = 2 := by rw [← Finset.card_image_of_injective EF' Subtype.val_injective, hEF'img, Finset.card_pair hef]
      have hEF'r : MR'.rank EF' = 1 := by rw [matroidRestrict_rank, hEF'img, hEF_rk]
      let eC : {a : {z : α // z ∈ R'} // a ∉ EF'} ≃ {z : {x : α // x ∉ EF} // z ∈ H'} :=
        { toFun := fun a => ⟨⟨a.1.1, fun h => a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp a.1.2).2⟩⟩
          invFun := fun z => ⟨⟨z.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp z.2).2⟩⟩,
            fun h => z.1.2 (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have hC_eq : matroidContract MR' EF' = matroidTransfer (matroidRestrict M' H') eC.symm := by
        have hBF : MR'.IsBasis {⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heB'⟩⟩} EF' := by
          refine (MR'.isBasis_iff_card_eq_rank (by simp [EF', EF])
            (by change M.Indep (({⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heB'⟩⟩} : Finset {z : α // z ∈ R'}).image Subtype.val)
                simpa using hno_loop e)).mpr ?_
          rw [Finset.card_singleton, hEF'r]
        ext S
        rw [matroidContract_indep_iff_of_isBasis MR' EF' hBF]
        change M.Indep ((S.image Subtype.val ∪ {⟨e, _⟩}).image Subtype.val) ↔
          M'.Indep ((S.image eC.symm.symm).image Subtype.val)
        rw [matroidContract_indep_iff_of_isBasis M EF hEF_bas, Finset.image_union, Finset.image_singleton,
            Finset.image_image, Finset.image_image, Finset.image_image]
        rfl
      have hMR'_2b : HasTwoBasePartition MR' := by
        obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hH'2b
        have hC₀ : (matroidContract MR' EF').IsBasis (A₀.image eC.symm) Finset.univ := by
          rw [hC_eq, matroidTransfer_isBasis_univ, Finset.image_image,
              show (eC.symm.symm ∘ eC.symm) = id from funext (fun x => eC.apply_symm_apply x), Finset.image_id]; exact hA₀
        have hC₁ : (matroidContract MR' EF').IsBasis (A₁.image eC.symm) Finset.univ := by
          rw [hC_eq, matroidTransfer_isBasis_univ, Finset.image_image,
              show (eC.symm.symm ∘ eC.symm) = id from funext (fun x => eC.apply_symm_apply x), Finset.image_id]; exact hA₁
        let e' : {a : {z : α // z ∈ R'} // a ∈ EF'} := ⟨⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, heB'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self e {f}⟩⟩
        let f' : {a : {z : α // z ∈ R'} // a ∈ EF'} := ⟨⟨f, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hfB'⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self f)⟩⟩
        have hF₀ : (matroidRestrict MR' EF').IsBasis {e'} Finset.univ := by
          refine ((matroidRestrict MR' EF').isBasis_iff_card_eq_rank (Finset.subset_univ _)
            (by change M.Indep ((({e'} : Finset {a : {z : α // z ∈ R'} // a ∈ EF'}).image Subtype.val).image Subtype.val)
                simpa [e'] using hno_loop e)).mpr ?_
          rw [Finset.card_singleton, matroidRestrict_rank, show (Finset.univ : Finset {a // a ∈ EF'}).image Subtype.val = EF' by ext x; simp, hEF'r]
        have hF₁ : (matroidRestrict MR' EF').IsBasis {f'} Finset.univ := by
          refine ((matroidRestrict MR' EF').isBasis_iff_card_eq_rank (Finset.subset_univ _)
            (by change M.Indep ((({f'} : Finset {a : {z : α // z ∈ R'} // a ∈ EF'}).image Subtype.val).image Subtype.val)
                simpa [f'] using hno_loop f)).mpr ?_
          rw [Finset.card_singleton, matroidRestrict_rank, show (Finset.univ : Finset {a // a ∈ EF'}).image Subtype.val = EF' by ext x; simp, hEF'r]
        refine ⟨_, _, matroid_combine_bases MR' EF' hF₀ hC₀, matroid_combine_bases MR' EF' hF₁ hC₁, ?_, ?_⟩
        · rw [Finset.disjoint_left]; intro z h1 h2
          rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
          · simp only [Finset.image_singleton, Finset.mem_singleton] at h1' h2'
            exact hef (congrArg Subtype.val (h1'.symm.trans h2'))
          · rcases Finset.mem_image.mp h2' with ⟨a, _, rfl⟩
            simp only [Finset.image_singleton, Finset.mem_singleton] at h1'; exact a.2 (h1'.symm ▸ e'.2)
          · rcases Finset.mem_image.mp h1' with ⟨a, _, rfl⟩
            simp only [Finset.image_singleton, Finset.mem_singleton] at h2'; exact a.2 (h2'.symm ▸ f'.2)
          · rcases Finset.mem_image.mp h1' with ⟨a, ha, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨b, hb, hab⟩
            have : a = b := Subtype.ext hab.symm; subst this
            exact Finset.disjoint_left.mp (disjoint_image_of_inj eC.symm.injective hAd) ha hb
        · ext z; simp only [Finset.mem_union, Finset.image_singleton, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, iff_true]
          by_cases hz : z ∈ EF'
          · have hmem : z.1 ∈ EF := (Finset.mem_filter.mp hz).2
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exact Or.inl (Or.inl (Subtype.ext h1))
            · exact Or.inr (Or.inl (Subtype.ext (Finset.mem_singleton.mp h2)))
          · rcases Finset.mem_union.mp (hAu ▸ Finset.mem_univ (eC ⟨z, hz⟩)) with h | h
            · exact Or.inl (Or.inr ⟨⟨z, hz⟩, ⟨eC ⟨z, hz⟩, h, eC.symm_apply_apply _⟩, rfl⟩)
            · exact Or.inr (Or.inr ⟨⟨z, hz⟩, ⟨eC ⟨z, hz⟩, h, eC.symm_apply_apply _⟩, rfl⟩)
      have hMR'_rk : MR'.rank Finset.univ = 4 := by
        apply le_antisymm
        · rw [matroidRestrict_rank]; exact (M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr4)
        · obtain ⟨X₀, X₁, hX₀, hX₁, hXd, hXu⟩ := hMR'_2b
          have hsum : X₀.card + X₁.card = 8 := by rw [← Finset.card_union_of_disjoint hXd, hXu, Finset.card_univ, Fintype.card_coe, hR'c]
          have hc0 := (MR'.isBasis_iff_card_eq_rank hX₀.1 hX₀.2.1).mp hX₀
          have hc1 := (MR'.isBasis_iff_card_eq_rank hX₁.1 hX₁.2.1).mp hX₁
          omega
      have hH'_bad : ¬ IsGoodMatroid (matroidRestrict M' H') := fun hgood => by
        have hCg : IsGoodMatroid (matroidContract MR' EF') := hC_eq ▸ (isGoodMatroid_transfer _ _).mpr hgood
        exact hno_good ⟨B', hB', rank1_universal_gluing MR' EF' (by rw [Fintype.card_coe, hR'c, hMR'_rk]) hMR'_2b hEF'c hEF'r hCg⟩
      exact bad_rank3_subset_is_k4 M' H' hH'c hH'r hH'2b hH'_bad
    -- Apply `hK4_of_B'` to our initial basis `B`!
    let H : Finset {z : α // z ∉ EF} := Finset.univ.filter fun z => z.1 ∉ B
    have hH_2b : HasTwoBasePartition (matroidRestrict M' H) := by
      let R := Finset.univ \ B
      let MR := matroidRestrict M R
      let EF' : Finset {z : α // z ∈ R} := Finset.univ.filter fun z => z.1 ∈ EF
      have hRc : R.card = 8 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tot, hr4, hBc]
      have hMRr : MR.rank Finset.univ = 4 := by
        rw [matroidRestrict_rank, show (Finset.univ : Finset {z : α // z ∈ R}).image Subtype.val = R by ext z; simp]
        apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr4))
        obtain ⟨X₀, X₁, hX₀, hX₁, hXd, hXu⟩ := hR_2b
        have hsum : X₀.card + X₁.card = 8 := by rw [← Finset.card_union_of_disjoint hXd, hXu, Finset.card_univ, Fintype.card_coe, hRc]
        have hc0 := (MR.isBasis_iff_card_eq_rank hX₀.1 hX₀.2.1).mp hX₀
        have hc1 := (MR.isBasis_iff_card_eq_rank hX₁.1 hX₁.2.1).mp hX₁
        have hrr : MR.rank Finset.univ = M.rank R := by rw [matroidRestrict_rank, show (Finset.univ : Finset {z : α // z ∈ R}).image Subtype.val = R by ext z; simp]
        omega
      have hEF'img : EF'.image Subtype.val = EF := by
        ext z; simp only [EF', R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hz => ⟨⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
          simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩⟩, hz, rfl⟩⟩
      have hEF'c : EF'.card = 2 := by rw [← Finset.card_image_of_injective EF' Subtype.val_injective, hEF'img, Finset.card_pair hef]
      have hEF'r : MR.rank EF' = 1 := by rw [matroidRestrict_rank, hEF'img, hEF_rk]
      have hle2 : ∀ X : Finset {z : α // z ∈ R}, X.card ≤ 2 * MR.rank X :=
        (two_bases_partition_iff MR (by rw [Fintype.card_coe, hRc, hMRr])).mp hR_2b
      have hH_rk : M'.rank H = 3 := by
        apply le_antisymm ((M'.rank_mono (Finset.subset_univ _)).trans (le_of_eq hM'_rk))
        have hsub_u : H.image Subtype.val ∪ EF = R := by
          ext z; simp only [H, R, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          constructor
          · rintro (⟨a, ha, rfl⟩ | hz); exact ha
            simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
          · intro hzB; by_cases hzEF : z ∈ EF; exact Or.inr hzEF; exact Or.inl ⟨⟨z, hzEF⟩, hzB, rfl⟩
        rw [matroidContract_rank, hsub_u, hEF_rk]
        have hMRr' : M.rank R = 4 := by
          rw [← hMRr, matroidRestrict_rank, show (Finset.univ : Finset {z : α // z ∈ R}).image Subtype.val = R by ext z; simp]
        omega
      have hHc : H.card = 6 := by
        have himg : H.image Subtype.val = R \ EF := by
          ext z; simp only [H, R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun ⟨a, ha, he⟩ => ⟨he ▸ ha, he ▸ a.2⟩,
                 fun ⟨hzB, hzEF⟩ => ⟨⟨z, hzEF⟩, hzB, rfl⟩⟩
        have hEFsub : EF ⊆ R := fun z hz => by
          simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
        rw [← Finset.card_image_of_injective H Subtype.val_injective, himg,
            Finset.card_sdiff_of_subset hEFsub, hRc, Finset.card_pair hef]
      rw [two_bases_partition_iff _ (by
        rw [Fintype.card_coe, hHc, matroidRestrict_rank, show (Finset.univ : Finset {z // z ∈ H}).image Subtype.val = H by ext z; simp, hH_rk])]
      intro S
      rw [matroidRestrict_rank, matroidContract_rank]
      let Y : Finset {z : α // z ∈ R} := Finset.univ.filter fun z => z.1 ∈ (S.image Subtype.val).image Subtype.val ∪ EF
      have hYimg : Y.image Subtype.val = (S.image Subtype.val).image Subtype.val ∪ EF := by
        ext z; simp only [Y, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · rintro (⟨a, ha, rfl⟩ | hz)
          · rcases ha with ⟨b, hbS, rfl⟩
            exact ⟨⟨b.1.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp b.2).2⟩⟩, Or.inl ⟨b.1, ⟨b, hbS, rfl⟩, rfl⟩, rfl⟩
          · exact ⟨⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
              simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption⟩⟩, Or.inr hz, rfl⟩
      have hdisj : Disjoint ((S.image Subtype.val).image Subtype.val) EF :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩; exact a.2 h2
      have hYc : Y.card = S.card + 2 := by
        rw [← Finset.card_image_of_injective Y Subtype.val_injective, hYimg, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_pair hef]
      have hle := hle2 Y
      rw [matroidRestrict_rank, hYimg, hYc] at hle; rw [hEF_rk]; omega
    have hH_rk : M'.rank H = 3 := by
      have hHc : H.card = 6 := by
        have himg : H.image Subtype.val = (Finset.univ \ B) \ EF := by
          ext z; simp only [H, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨fun ⟨a, ha, he⟩ => ⟨he ▸ ha, he ▸ a.2⟩,
                 fun ⟨hzB, hzEF⟩ => ⟨⟨z, hzEF⟩, hzB, rfl⟩⟩
        have hEFsub : EF ⊆ Finset.univ \ B := fun z hz => by
          simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
        have hRc : (Finset.univ \ B).card = 8 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tot, hr4, hBc]
        rw [← Finset.card_image_of_injective H Subtype.val_injective, himg,
            Finset.card_sdiff_of_subset hEFsub, hRc, Finset.card_pair hef]
      apply le_antisymm ((M'.rank_mono (Finset.subset_univ _)).trans (le_of_eq hM'_rk))
      obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hH_2b
      have hsum : A₀.card + A₁.card = 6 := by rw [← Finset.card_union_of_disjoint hAd, hAu, Finset.card_univ, Fintype.card_coe, hHc]
      have hc0 := ((matroidRestrict M' H).isBasis_iff_card_eq_rank hA₀.1 hA₀.2.1).mp hA₀
      have hc1 := ((matroidRestrict M' H).isBasis_iff_card_eq_rank hA₁.1 hA₁.2.1).mp hA₁
      have hrr : (matroidRestrict M' H).rank Finset.univ = M'.rank H := by
        rw [matroidRestrict_rank, show (Finset.univ : Finset {z // z ∈ H}).image Subtype.val = H by ext z; simp]
      omega
    obtain ⟨eK, hpar, htri⟩ := hK4_of_B' B hB heB hfB hH_2b hH_rk
    -- Lift `B` to `B_lift : Finset {z : α // z ∉ EF}`!
    have hB_notEF : ∀ x ∈ B, x ∉ EF := fun x hx hEF => by
      simp only [EF, Finset.mem_insert, Finset.mem_singleton] at hEF
      rcases hEF with rfl | rfl <;> contradiction
    -- For every `x ∈ B` and `j : Fin 6`, if `(eK j).1.1 ∉ M.closure (B.erase x)`, swapping gives `K_4` in `M'`!
    let U : α → Finset (Fin 6) := fun x => Finset.univ.filter fun j => (eK j).1.1 ∉ M.closure (B.erase x)
    have hswap_K4 : ∀ (x : α) (hxB : x ∈ B) (j : Fin 6), j ∈ U x →
        M'.rank {⟨x, hB_notEF x hxB⟩, (eK j).1} = 1 ∨
        ∀ k : Fin 3, k ≠ k4PairIdx j → ⟨x, hB_notEF x hxB⟩ ∈ M'.closure ((k4Pair k).image fun l => (eK l).1) := by
      intro x hxB j hjU
      have hnotcl : (eK j).1.1 ∉ M.closure (B.erase x) := (Finset.mem_filter.mp hjU).2
      have hj_notB : (eK j).1.1 ∉ B := (Finset.mem_filter.mp (eK j).2).2
      let B' := insert (eK j).1.1 (B.erase x)
      have hB'_ind : M.Indep B' := by
        by_contra hdep
        exact hnotcl ((M.mem_closure_iff_of_indep (M.indep_subset (Finset.erase_subset _ _) hB.2.1)
          (fun h => hj_notB (Finset.mem_of_mem_erase h))).mpr hdep)
      have hB'_card : B'.card = 4 := by
        rw [Finset.card_insert_of_notMem (fun h => hj_notB (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hxB, hBc]
      have hB'_bas : M.IsBasis B' Finset.univ :=
        (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hB'_ind).mpr (hB'_card.trans hr4.symm)
      have heB' : e ∉ B' := by
        simp only [B', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h => (eK j).1.2 (h ▸ Finset.mem_insert_self e {f}), fun _ h => heB h⟩
      have hfB' : f ∉ B' := by
        simp only [B', Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        exact ⟨fun h => (eK j).1.2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)), fun _ h => hfB h⟩
      let x' : {z : α // z ∉ EF} := ⟨x, hB_notEF x hxB⟩
      have hx'H : x' ∉ H := fun h => (Finset.mem_filter.mp h).2 hxB
      have hH'_eq : (Finset.univ.filter fun z : {z : α // z ∉ EF} => z.1 ∉ B') = insert x' (H.erase (eK j).1) := by
        ext z; simp only [B', H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
        constructor
        · intro ⟨hne, hnot⟩
          by_cases hzx : z = x'
          · exact Or.inl hzx
          · exact Or.inr ⟨fun h => hne (congrArg Subtype.val h), fun hzB => hnot (fun h => hzx (Subtype.ext h)) hzB⟩
        · rintro (rfl | ⟨hne, hnotB⟩)
          · exact ⟨fun h => hj_notB (h ▸ hxB), fun h _ => h rfl⟩
          · exact ⟨fun h => hne (Subtype.ext h), fun _ hzB => hnotB hzB⟩
      have hH'_2b : HasTwoBasePartition (matroidRestrict M' (insert x' (H.erase (eK j).1))) :=
        k4_swap_splits_two_bases M' H eK hpar htri hM'_rk j x' hx'H (hM'_noloop x')
      have hH'_rk : M'.rank (insert x' (H.erase (eK j).1)) = 3 := by
        apply le_antisymm ((M'.rank_mono (Finset.subset_univ _)).trans (le_of_eq hM'_rk))
        obtain ⟨t, ht_notj, htc, htnot⟩ := k4_exists_indep_triple_in_five j
        have hind : M'.Indep (t.image fun l => (eK l).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
        calc 3 = (t.image fun l => (eK l).1).card := by
              rw [Finset.card_image_of_injective _ (fun a b h => eK.injective (Subtype.ext h)), htc]
          _ ≤ M'.rank (insert x' (H.erase (eK j).1)) := M'.card_le_rank (fun z hz => by
              rcases Finset.mem_image.mp hz with ⟨l, hl, rfl⟩
              exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => ht_notj (eK.injective (Subtype.ext h) ▸ hl), (eK l).2⟩)) hind
      have hK4' : IsK4Matroid M' (insert x' (H.erase (eK j).1)) := by
        have h := hK4_of_B' B' hB'_bas heB' hfB' (hH'_eq.symm ▸ hH'_2b) (hH'_eq.symm ▸ hH'_rk)
        rwa [hH'_eq] at h
      exact k4_completion_lemma M' H eK hpar htri j x' hx'H hK4'
    -- Define `IsCentral x`: `x ∈ L_0 ∩ L_1 ∩ L_2` in `M'`!
    let L : Fin 3 → Finset {z : α // z ∉ EF} := fun k => M'.closure ((k4Pair k).image fun l => (eK l).1)
    let IsCentral : ∀ x : α, x ∈ B → Prop := fun x hxB => ∀ k : Fin 3, ⟨x, hB_notEF x hxB⟩ ∈ L k
    -- Key fact A: For every noncentral `x ∈ B`, `∃ k : Fin 3, U x ⊆ k4Pair k`!
    have hnoncent_sub : ∀ (x : α) (hxB : x ∈ B), ¬ IsCentral x hxB → ∃ k : Fin 3, U x ⊆ k4Pair k := by
      intro x hxB hnc
      by_cases hpar_ex : ∃ j₀ : Fin 6, M'.rank {⟨x, hB_notEF x hxB⟩, (eK j₀).1} = 1
      · obtain ⟨j₀, hj₀⟩ := hpar_ex
        refine ⟨k4PairIdx j₀, fun j hjU => ?_⟩
        by_cases hjj : j = j₀
        · subst hjj; fin_cases j <;> decide
        · exfalso
          rcases hswap_K4 x hxB j hjU with hpar_j | hlines_j
          · -- `x'` is parallel to both `eK j₀` and `eK j`, contradicting `hpar j₀ j`!
            have h1 : M'.rank {(eK j₀).1} = 1 := by rw [M'.rank_eq_card_iff_indep.mpr (hM'_noloop _), Finset.card_singleton]
            have hx_cl0 : ⟨x, hB_notEF x hxB⟩ ∈ M'.closure {(eK j₀).1} := by
              rw [M'.mem_closure, h1]; exact hj₀
            have h1j : M'.rank {(eK j).1} = 1 := by rw [M'.rank_eq_card_iff_indep.mpr (hM'_noloop _), Finset.card_singleton]
            have hx_clj : ⟨x, hB_notEF x hxB⟩ ∈ M'.closure {(eK j).1} := by
              rw [M'.mem_closure, h1j]; exact hpar_j
            have hcl_x : M'.closure {⟨x, hB_notEF x hxB⟩} = M'.closure {(eK j₀).1} :=
              M'.closure_eq_of_indep_subset_closure (hM'_noloop _) (Finset.singleton_subset_iff.mpr hx_cl0) (by rw [Finset.card_singleton, h1])
            have hcl_xj : M'.closure {⟨x, hB_notEF x hxB⟩} = M'.closure {(eK j).1} :=
              M'.closure_eq_of_indep_subset_closure (hM'_noloop _) (Finset.singleton_subset_iff.mpr hx_clj) (by rw [Finset.card_singleton, h1j])
            have hsub : ({(eK j₀).1, (eK j).1} : Finset {z : α // z ∉ EF}) ⊆ M'.closure {(eK j₀).1} := by
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact M'.subset_closure _ (Finset.mem_singleton_self _)
              · rw [Finset.mem_singleton.mp hz', ← hcl_x, hcl_xj]; exact M'.subset_closure _ (Finset.mem_singleton_self _)
            have hle1 : M'.rank {(eK j₀).1, (eK j).1} ≤ 1 := by
              calc M'.rank _ ≤ M'.rank (M'.closure {(eK j₀).1}) := M'.rank_mono hsub
                _ = 1 := by rw [M'.rank_closure, h1]
            have h2 := M'.rank_eq_card_iff_indep.mpr (hpar j₀ j (Ne.symm hjj))
            rw [Finset.card_pair (fun h => hjj (eK.injective (Subtype.ext h)).symm)] at h2; omega
          · -- `x'` is parallel to `eK j₀` AND lies in `L k` for both `k ≠ k4PairIdx j`!
            -- Pick `k ≠ k4PairIdx j` with `k ≠ k4PairIdx j₀` (exists among 3 values, or if `k4PairIdx j = k4PairIdx j₀` pick either)!
            obtain ⟨k, hkj, hkj0⟩ : ∃ k : Fin 3, k ≠ k4PairIdx j ∧ k ≠ k4PairIdx j₀ := by
              fin_cases j <;> fin_cases j₀ <;>
                first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
            have hx_Lk : ⟨x, hB_notEF x hxB⟩ ∈ L k := hlines_j k hkj
            have h1 : M'.rank {(eK j₀).1} = 1 := by rw [M'.rank_eq_card_iff_indep.mpr (hM'_noloop _), Finset.card_singleton]
            have hx_cl0 : ⟨x, hB_notEF x hxB⟩ ∈ M'.closure {(eK j₀).1} := by rw [M'.mem_closure, h1]; exact hj₀
            have hcl_x : M'.closure {⟨x, hB_notEF x hxB⟩} = M'.closure {(eK j₀).1} :=
              M'.closure_eq_of_indep_subset_closure (hM'_noloop _) (Finset.singleton_subset_iff.mpr hx_cl0) (by rw [Finset.card_singleton, h1])
            have hj0_Lk : (eK j₀).1 ∈ L k := by
              have hsub : M'.closure {⟨x, hB_notEF x hxB⟩} ⊆ M'.closure (L k) := M'.closure_mono (Finset.singleton_subset_iff.mpr hx_Lk)
              rw [M'.closure_idem, hcl_x] at hsub
              exact hsub (M'.subset_closure _ (Finset.mem_singleton_self _))
            have ⟨hnotTri, hj0_notPk⟩ := k4_not_mem_other_lines j₀ k hkj0
            have hpk_ind : M'.Indep ((k4Pair k).image fun l => (eK l).1) := by
              fin_cases k
              · simpa [k4Pair] using hpar 0 1 (by decide)
              · simpa [k4Pair] using hpar 2 3 (by decide)
              · simpa [k4Pair] using hpar 4 5 (by decide)
            have hj0_not_img : (eK j₀).1 ∉ (k4Pair k).image (fun l => (eK l).1) := fun hm => by
              rcases Finset.mem_image.mp hm with ⟨l, hl, hle⟩
              exact hj0_notPk (eK.injective (Subtype.ext hle) ▸ hl)
            have hdep := (M'.mem_closure_iff_of_indep hpk_ind hj0_not_img).mp hj0_Lk
            rw [← Finset.image_insert (f := fun l => (eK l).1)] at hdep
            have hc3 : (insert j₀ (k4Pair k)).card = 3 := by
              rw [Finset.card_insert_of_notMem hj0_notPk]; fin_cases k <;> decide
            exact hnotTri ((htri _ hc3).mp hdep)
      · push Not at hpar_ex
        have hex_k : ∃ k : Fin 3, ⟨x, hB_notEF x hxB⟩ ∉ L k := by
          by_contra hall; push Not at hall; exact hnc hall
        obtain ⟨k₀, hk₀⟩ := hex_k
        refine ⟨k₀, fun j hjU => ?_⟩
        rcases hswap_K4 x hxB j hjU with hpar_j | hlines_j
        · exact absurd hpar_j (hpar_ex j)
        · have heq : k₀ = k4PairIdx j := by
            by_contra hne; exact hk₀ (hlines_j k₀ hne)
          rw [heq]; fin_cases j <;> decide
    -- Key fact B: For any two distinct `x, z ∈ B`, every independent triple of `K_4` meets `U x ∪ U z`!
    have hcover_pair : ∀ (x z : α), x ∈ B → z ∈ B → x ≠ z →
        ∀ t : Finset (Fin 6), t.card = 3 → t ∉ k4Triangles → (t ∩ (U x ∪ U z)).Nonempty := by
      intro x z hxB hzB hxz t htc htnot
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have ht_sub : t.image (fun j => (eK j).1.1) ⊆ M.closure ((B.erase x).erase z) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
        have hnotU : j ∉ U x ∪ U z := fun hm =>
          Finset.notMem_empty j (hdisj ▸ Finset.mem_inter.mpr ⟨hj, hm⟩)
        have hclx : (eK j).1.1 ∈ M.closure (B.erase x) := not_not.mp fun hn =>
          hnotU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
        have hclz : (eK j).1.1 ∈ M.closure (B.erase z) := not_not.mp fun hn =>
          hnotU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
        have hint : (B.erase x) ∩ (B.erase z) = (B.erase x).erase z := by
          ext u; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
        rw [← hint, ← closure_inter_of_indep M hB.2.1 (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
        exact Finset.mem_inter.mpr ⟨hclx, hclz⟩
      have hind_t : M'.Indep (t.image fun j => (eK j).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
      have hr3 : 3 ≤ M'.rank (t.image fun j => (eK j).1) := by
        rw [M'.rank_eq_card_iff_indep.mpr hind_t, Finset.card_image_of_injective _ (fun a b h => eK.injective (Subtype.ext h)), htc]
      have hle2 : M'.rank (t.image fun j => (eK j).1) ≤ 2 := by
        rw [matroidContract_rank, hEF_rk]
        have hsub : ((t.image fun j => (eK j).1).image Subtype.val ∪ EF) ⊆ M.closure ((B.erase x).erase z) ∪ EF := by
          rw [Finset.image_image]
          exact Finset.union_subset_union_left ht_sub
        have hrk_u : M.rank (M.closure ((B.erase x).erase z) ∪ EF) ≤ 3 := by
          have hsubmod := M.rank_submodular (M.closure ((B.erase x).erase z)) EF
          have hr1 : M.rank (M.closure ((B.erase x).erase z)) ≤ 2 := by
            rw [M.rank_closure]
            calc M.rank ((B.erase x).erase z) ≤ ((B.erase x).erase z).card := M.rank_le_card _
              _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxz.symm, hzB⟩), Finset.card_erase_of_mem hxB, hBc]
          omega
        have := (M.rank_mono hsub).trans hrk_u
        omega
      omega
    -- Key fact C: For any two distinct noncentral `x, z ∈ B` with `U x ⊆ P_{kx}` and `U z ⊆ P_{kz}`,
    -- `k4_subPair_cover` forces `kx ≠ kz` AND `U x = P_{kx}` AND `U z = P_{kz}`!
    have hnoncent_pair : ∀ (x z : α) (hxB : x ∈ B) (hzB : z ∈ B), x ≠ z →
        ∀ (kx kz : Fin 3), U x ⊆ k4Pair kx → U z ⊆ k4Pair kz →
        kx ≠ kz ∧ U x = k4Pair kx ∧ U z = k4Pair kz := by
      intro x z hxB hzB hxz kx kz hsubx hsubz
      obtain ⟨a0, a1, hUx⟩ := fin6_sub_pair_eq_subPair (U x) kx hsubx
      obtain ⟨b0, b1, hUz⟩ := fin6_sub_pair_eq_subPair (U z) kz hsubz
      have hcov : ∀ t : Finset (Fin 6), t.card = 3 → t ∉ k4Triangles →
          (t ∩ (subPair kx a0 a1 ∪ subPair kz b0 b1)).Nonempty := fun t htc htnot => by
        rw [← hUx, ← hUz]; exact hcover_pair x z hxB hzB hxz t htc htnot
      obtain ⟨hne, ha0, ha1, hb0, hb1⟩ := k4_subPair_cover kx kz a0 a1 b0 b1 hcov
      subst ha0; subst ha1; subst hb0; subst hb1
      exact ⟨hne, hUx.trans (k4Pair_eq_subPair_tt kx), hUz.trans (k4Pair_eq_subPair_tt kz)⟩
    -- Split on whether `B` contains a central point!
    by_cases hcent : ∃ c : α, ∃ hcB : c ∈ B, IsCentral c hcB
    · obtain ⟨c, hcB, hccent⟩ := hcent
      -- At most 2 elements of `B` can be central (all central elements lie in `L 0 ∩ L 1` of `M'`-rank `≤ 1`, so `M`-rank `≤ 2`)!
      let C : Finset α := B.filter fun x => ∃ hxB : x ∈ B, IsCentral x hxB
      have hC_le2 : C.card ≤ 2 := by
        let Clift : Finset {z : α // z ∉ EF} := Finset.univ.filter fun z => z.1 ∈ C
        have hCimg : Clift.image Subtype.val = C := by
          ext z; simp only [Clift, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hz => ⟨⟨z, hB_notEF z (Finset.mem_filter.mp hz).1⟩, hz, rfl⟩⟩
        have hClift_sub : Clift ⊆ L 0 ∩ L 1 := fun z hz => by
          obtain ⟨hzB, hzc⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2
          exact Finset.mem_inter.mpr ⟨hzc 0, hzc 1⟩
        have hM'_le1 : M'.rank Clift ≤ 1 :=
          (M'.rank_mono hClift_sub).trans (k4_opp_lines_inter_rank_le_one M' H eK hpar htri 0 1 (by decide))
        rw [matroidContract_rank, hCimg, hEF_rk] at hM'_le1
        have hC_ind : M.Indep C := M.indep_subset (Finset.filter_subset _ _) hB.2.1
        have hC_rk : M.rank C = C.card := M.rank_eq_card_iff_indep.mpr hC_ind
        have hle := M.rank_mono (Finset.subset_union_left (s₁ := C) (s₂ := EF))
        omega
      have hNC_ge2 : 2 ≤ (B \ C).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc]
        change 2 ≤ 4 - C.card; omega
      obtain ⟨x, hxNC, z, hzNC, hxz⟩ := Finset.one_lt_card.mp (by omega : 1 < (B \ C).card)
      have hxB : x ∈ B := (Finset.mem_sdiff.mp hxNC).1
      have hzB : z ∈ B := (Finset.mem_sdiff.mp hzNC).1
      have hx_nc : ¬ IsCentral x hxB := fun hc => (Finset.mem_sdiff.mp hxNC).2 (Finset.mem_filter.mpr ⟨hxB, hxB, hc⟩)
      have hz_nc : ¬ IsCentral z hzB := fun hc => (Finset.mem_sdiff.mp hzNC).2 (Finset.mem_filter.mpr ⟨hzB, hzB, hc⟩)
      obtain ⟨kx, hsubx⟩ := hnoncent_sub x hxB hx_nc
      obtain ⟨kz, hsubz⟩ := hnoncent_sub z hzB hz_nc
      obtain ⟨_, hUx_eq, _⟩ := hnoncent_pair x z hxB hzB hxz kx kz hsubx hsubz
      -- `U x = k4Pair kx` has 2 distinct elements `j₁, j₂`, so `x'` cannot be parallel to both in `M'`!
      have hkx_card : (k4Pair kx).card = 2 := by fin_cases kx <;> decide
      obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by rw [hkx_card]; decide : 1 < (k4Pair kx).card)
      have hnot_both_par : ¬ (M'.rank {⟨x, hB_notEF x hxB⟩, (eK j₁).1} = 1 ∧ M'.rank {⟨x, hB_notEF x hxB⟩, (eK j₂).1} = 1) := by
        rintro ⟨hp1, hp2⟩
        have h1 : M'.rank {(eK j₁).1} = 1 := by rw [M'.rank_eq_card_iff_indep.mpr (hM'_noloop _), Finset.card_singleton]
        have h2 : M'.rank {(eK j₂).1} = 1 := by rw [M'.rank_eq_card_iff_indep.mpr (hM'_noloop _), Finset.card_singleton]
        have hcl1 := M'.closure_eq_of_indep_subset_closure (hM'_noloop ⟨x, hB_notEF x hxB⟩)
          (Finset.singleton_subset_iff.mpr (by rw [M'.mem_closure, h1]; exact hp1)) (by rw [Finset.card_singleton, h1])
        have hcl2 := M'.closure_eq_of_indep_subset_closure (hM'_noloop ⟨x, hB_notEF x hxB⟩)
          (Finset.singleton_subset_iff.mpr (by rw [M'.mem_closure, h2]; exact hp2)) (by rw [Finset.card_singleton, h2])
        have hsub : ({(eK j₁).1, (eK j₂).1} : Finset _) ⊆ M'.closure {(eK j₁).1} := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact M'.subset_closure _ (Finset.mem_singleton_self _)
          · rw [Finset.mem_singleton.mp hw', ← hcl1, hcl2]; exact M'.subset_closure _ (Finset.mem_singleton_self _)
        have hle1 : M'.rank {(eK j₁).1, (eK j₂).1} ≤ 1 := by
          calc M'.rank _ ≤ M'.rank (M'.closure {(eK j₁).1}) := M'.rank_mono hsub
            _ = 1 := by rw [M'.rank_closure, h1]
        have hr2 := M'.rank_eq_card_iff_indep.mpr (hpar j₁ j₂ hj12)
        rw [Finset.card_pair (fun h => hj12 (eK.injective (Subtype.ext h)))] at hr2; omega
      have hx_other : ∀ k : Fin 3, k ≠ kx → ⟨x, hB_notEF x hxB⟩ ∈ L k := by
        have hpi : ∀ j ∈ k4Pair kx, k4PairIdx j = kx := by fin_cases kx <;> decide
        by_cases hp1 : M'.rank {⟨x, hB_notEF x hxB⟩, (eK j₁).1} = 1
        · have hp2 : M'.rank {⟨x, hB_notEF x hxB⟩, (eK j₂).1} ≠ 1 := fun h => hnot_both_par ⟨hp1, h⟩
          have hlines := (hswap_K4 x hxB j₂ (hUx_eq.symm ▸ hj₂)).resolve_left hp2
          intro k hk; exact hlines k (by rwa [hpi j₂ hj₂])
        · have hlines := (hswap_K4 x hxB j₁ (hUx_eq.symm ▸ hj₁)).resolve_left hp1
          intro k hk; exact hlines k (by rwa [hpi j₁ hj₁])
      -- Both `x'` and `c'` lie in `L k₁ ∩ L k₂` (rank `≤ 1`), so `x' ∈ cl_{M'}({c'}) ⊆ L kx` ⇒ `x` is central!
      obtain ⟨k₁, k₂, hk1, hk2, hk12⟩ := k4_other_two_pairs kx
      have hsub_xc : ({⟨x, hB_notEF x hxB⟩, ⟨c, hB_notEF c hcB⟩} : Finset _) ⊆ L k₁ ∩ L k₂ := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact Finset.mem_inter.mpr ⟨hx_other k₁ hk1, hx_other k₂ hk2⟩
        · rw [Finset.mem_singleton.mp hw']; exact Finset.mem_inter.mpr ⟨hccent k₁, hccent k₂⟩
      have hr_xc : M'.rank {⟨x, hB_notEF x hxB⟩, ⟨c, hB_notEF c hcB⟩} ≤ 1 :=
        (M'.rank_mono hsub_xc).trans (k4_opp_lines_inter_rank_le_one M' H eK hpar htri k₁ k₂ hk12)
      have h1c : M'.rank {⟨c, hB_notEF c hcB⟩} = 1 := by rw [M'.rank_eq_card_iff_indep.mpr (hM'_noloop _), Finset.card_singleton]
      have hx_clc : ⟨x, hB_notEF x hxB⟩ ∈ M'.closure {⟨c, hB_notEF c hcB⟩} := by
        rw [M'.mem_closure, h1c]
        exact le_antisymm hr_xc (h1c ▸ M'.rank_mono (by simp))
      have hx_Lkx : ⟨x, hB_notEF x hxB⟩ ∈ L kx := by
        have hsub := M'.closure_mono (Finset.singleton_subset_iff.mpr (hccent kx))
        rw [M'.closure_idem] at hsub; exact hsub hx_clc
      exact hx_nc (fun k => if h : k = kx then h ▸ hx_Lkx else hx_other k h)
    · -- No central point in `B`! Every `x ∈ B` has `k(x) ∈ Fin 3`, and `k` is injective on `B` (`|B| = 4 > 3`)!
      push Not at hcent
      have hk_ex : ∀ x : {z : α // z ∈ B}, ∃ k : Fin 3, U x.1 ⊆ k4Pair k := fun x =>
        hnoncent_sub x.1 x.2 (hcent x.1 x.2)
      let kFn : {z : α // z ∈ B} → Fin 3 := fun x => (hk_ex x).choose
      have hk_inj : Function.Injective kFn := fun a b hab => by
        by_contra hne
        have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
        exact (hnoncent_pair a.1 b.1 a.2 b.2 hne_val (kFn a) (kFn b) (hk_ex a).choose_spec (hk_ex b).choose_spec).1 hab
      have hle3 : Fintype.card {z : α // z ∈ B} ≤ Fintype.card (Fin 3) := Fintype.card_le_of_injective kFn hk_inj
      rw [Fintype.card_coe, hBc, Fintype.card_fin] at hle3; omega
  exact ⟨hsimple, hno9⟩

/-- **Stage 3 (Astra #117 §5):** In a simple rank-4 matroid with all 2-base-partitionable
residuals bad, NO residual can be isomorphic to `P_8` (`spikeMask70`) or `S_8` (`splitMask70`)! -/
private lemma rank4_no_strict_bad_residual (M : FinMatroid α)
    (hr4 : M.rank Finset.univ = 4) (hsplit : HasThreeBasePartition M)
    (hno_good : ¬ HasGoodBasisComplement M)
    (hsimple : ∀ a b : α, a ≠ b → M.Indep {a, b})
    (B : Finset α) (hB : M.IsBasis B Finset.univ)
    (hR_2b : HasTwoBasePartition (matroidRestrict M (Finset.univ \ B))) :
    ¬ (IsSplit8Matroid M (Finset.univ \ B) ∨ IsSpike8Matroid M (Finset.univ \ B)) := by
  have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
  have hBc : B.card = 4 := ((M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB).trans hr4
  let R := Finset.univ \ B
  have hRc : R.card = 8 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tot, hr4, hBc]
  have hRr : M.rank R = 4 := by
    apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr4))
    obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hR_2b
    have hsum : A₀.card + A₁.card = 8 := by rw [← Finset.card_union_of_disjoint hAd, hAu, Finset.card_univ, Fintype.card_coe, hRc]
    have hc0 := ((matroidRestrict M R).isBasis_iff_card_eq_rank hA₀.1 hA₀.2.1).mp hA₀
    have hc1 := ((matroidRestrict M R).isBasis_iff_card_eq_rank hA₁.1 hA₁.2.1).mp hA₁
    have hrr : (matroidRestrict M R).rank Finset.univ = M.rank R := by
      rw [matroidRestrict_rank, show (Finset.univ : Finset {z : α // z ∈ R}).image Subtype.val = R by ext z; simp]
    omega
  -- Helper: any matroid matching `splitMask70` or `spikeMask70` satisfies strict `|X| < 2 r(X)` on proper nonempty `X ⊂ R`!
  have hstrict_of_mask : ∀ (e : Fin 8 ≃ {z : α // z ∈ R}) (mask : Nat),
      MatroidMatchesMask70 M R e mask → (mask = splitMask70 ∨ mask = spikeMask70) →
      ∀ X : Finset α, X ⊆ R → X.Nonempty → X ≠ R → X.card < 2 * M.rank X := by
    intro e mask hmatch hms X hXR hXne hXneR
    let S : Finset (Fin 8) := Finset.univ.filter fun i => (e i).1 ∈ X
    have hSimg : S.image (fun i => (e i).1) = X := by
      ext z; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hz => ⟨e.symm ⟨z, hXR hz⟩, by simpa using hz, by simp⟩⟩
    have hSc : S.card = X.card := by rw [← hSimg, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
    have hXlt8 : X.card < 8 := by
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXR, hXneR⟩); omega
    have hXpos : 0 < X.card := Finset.card_pos.mpr hXne
    -- Every `1`-set has rank 1, every `2`- or `3`-set has rank `≥ 2` (by simplicity), every `4`- or `5`-set has rank `≥ 3`
    -- (by checking that no 4-set has rank `≤ 2` — i.e., every 4-set contains a non-triangle triple! Wait: check via `decide +kernel` on `splitMask70`/`spikeMask70`!),
    -- and every `6`- or `7`-set has rank `4` (contains an independent 4-set, i.e., a basis)!
    by_cases hc1 : X.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      have hne : ∃ b : α, b ≠ a := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (hXR (Finset.mem_singleton_self a))), hRc]; omega : 0 < (R \ {a}).card)
        exact ⟨b, fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_singleton.mpr h)⟩
      obtain ⟨b, hab⟩ := hne
      have hi : M.Indep {a} := M.indep_subset (by simp) (hsimple a b hab.symm)
      rw [M.rank_eq_card_iff_indep.mpr hi, Finset.card_singleton]; omega
    · by_cases hc3 : X.card ≤ 3
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
        have h2 : 2 ≤ M.rank X := by
          calc 2 = ({a, b} : Finset α).card := (Finset.card_pair hab).symm
            _ ≤ M.rank X := M.card_le_rank (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'; exact ha; exact Finset.mem_singleton.mp hz' ▸ hb) (hsimple a b hab)
        omega
      · by_cases hc5 : X.card ≤ 5
        · -- `4 ≤ S.card ≤ 5`: every 4-subset of `Fin 8` contains a triple NOT in any `hasTriMask mask`!
          obtain ⟨S4, hS4S, hS4c⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ S.card)
          obtain ⟨u, hu⟩ := exists_mask8_eq S4
          have hup : pop8 u.val = 4 := by rw [← mask8ToFinset_card u.val, hu, hS4c]
          obtain ⟨t, htu, hntS, hntP⟩ := strict_4set_has_ntri u hup
          have hnt : hasTriMask mask t.val = false := hms.elim (fun h => h ▸ hntS) (fun h => h ▸ hntP)
          -- Since `hasTriMask mask t = false`, some quad `q` containing `t` has `mask.testBit q = false` (independent)!
          have hex_q : ∃ q : Fin 70, (tripleMask t &&& quadMask q) = tripleMask t ∧ mask.testBit q.val = false := by
            change (mask &&& star70 t == star70 t) = false at hnt
            have hne : (mask &&& star70 t) ≠ star70 t := fun h => by
              have : (mask &&& star70 t == star70 t) = true := beq_iff_eq.mpr h
              rw [this] at hnt; cases hnt
            by_contra hall; push Not at hall
            apply hne; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and]
            by_cases hk : k < 70
            · by_cases hs : (star70 t).testBit k = true
              · have h1 := (star70_spec t ⟨k, hk⟩).mp hs
                have h2 : mask.testBit k = true := Bool.eq_true_of_not_eq_false (hall ⟨k, hk⟩ h1)
                rw [h2, hs]; rfl
              · simp [Bool.eq_false_iff.mpr hs]
            · rw [testBit_false_of_lt_pow70 (star70_lt_pow70 t) hk]; simp
          obtain ⟨q, htq, hqm⟩ := hex_q
          have hq_ind : M.Indep ((quadFinset q).image fun i => (e i).1) :=
            not_not.mp fun hn => by have := (hmatch q).mp hn; rw [hqm] at this; cases this
          have ht_ind : M.Indep ((tripleFinset t).image fun i => (e i).1) :=
            M.indep_subset (Finset.image_subset_image (mask8ToFinset_sub_of_land htq)) hq_ind
          have ht_subX : (tripleFinset t).image (fun i => (e i).1) ⊆ X := by
            rw [← hSimg]; exact Finset.image_subset_image ((mask8ToFinset_sub_of_land htu).trans (hu.symm ▸ hS4S))
          have h3 : 3 ≤ M.rank X := by
            calc 3 = ((tripleFinset t).image fun i => (e i).1).card := by
                  rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
                  change 3 = (mask8ToFinset (tripleMask t)).card
                  rw [mask8ToFinset_card, (triples8_spec t).2]
              _ ≤ M.rank X := M.card_le_rank ht_subX ht_ind
          omega
        · -- `6 ≤ S.card ≤ 7`: every 6-subset of `Fin 8` contains a basis (non-bit in `splitMask70` and `spikeMask70`)!
          obtain ⟨S6, hS6S, hS6c⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ S.card)
          obtain ⟨u, hu⟩ := exists_mask8_eq S6
          have hup : pop8 u.val = 6 := by rw [← mask8ToFinset_card u.val, hu, hS6c]
          obtain ⟨q, hqu, hqm⟩ := hms.elim (fun h => h ▸ (strict_6set_has_bas u hup).1) (fun h => h ▸ (strict_6set_has_bas u hup).2)
          have hq_ind : M.Indep ((quadFinset q).image fun i => (e i).1) :=
            not_not.mp fun hn => by have := (hmatch q).mp hn; rw [hqm] at this; cases this
          have hq_subX : (quadFinset q).image (fun i => (e i).1) ⊆ X := by
            rw [← hSimg]; exact Finset.image_subset_image ((mask8ToFinset_sub_of_land hqu).trans (hu.symm ▸ hS6S))
          have h4 : 4 ≤ M.rank X := by
            calc 4 = ((quadFinset q).image fun i => (e i).1).card := by
                  rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))]
                  change 4 = (mask8ToFinset (quadMask q)).card
                  rw [mask8ToFinset_card, (quads8_spec q).2]
              _ ≤ M.rank X := M.card_le_rank hq_subX hq_ind
          omega
  -- Helper: any single swap `(x ∈ B, y ∈ R)` with `y ∉ M.closure (B.erase x)` on a strict residual `R`
  -- produces a rank-4 2-base-partitionable bad residual `insert x (R.erase y)`!
  have hswap_bad : ∀ (hstrict : ∀ X : Finset α, X ⊆ R → X.Nonempty → X ≠ R → X.card < 2 * M.rank X)
      (x : α) (hxB : x ∈ B) (y : α) (hyR : y ∈ R), y ∉ M.closure (B.erase x) →
      M.rank (insert x (R.erase y)) = 4 ∧
      ((∃ H : Finset α, H ⊆ insert x (R.erase y) ∧ H.card = 6 ∧ M.rank H = 3 ∧ IsK4Matroid M H) ∨
        IsSplit8Matroid M (insert x (R.erase y)) ∨ IsSpike8Matroid M (insert x (R.erase y))) := by
    intro hstrict x hxB y hyR hnotcl
    have hy_notB : y ∉ B := (Finset.mem_sdiff.mp hyR).2
    have hx_notR : x ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hxB
    let B' := insert y (B.erase x)
    have hB'_ind : M.Indep B' := by
      by_contra hdep
      exact hnotcl ((M.mem_closure_iff_of_indep (M.indep_subset (Finset.erase_subset _ _) hB.2.1)
        (fun h => hy_notB (Finset.mem_of_mem_erase h))).mpr hdep)
    have hB'_card : B'.card = 4 := by
      rw [Finset.card_insert_of_notMem (fun h => hy_notB (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hxB, hBc]
    have hB'_bas : M.IsBasis B' Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hB'_ind).mpr (hB'_card.trans hr4.symm)
    have hcomp_eq : Finset.univ \ B' = insert x (R.erase y) := by
      ext z; simp only [B', R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      constructor
      · intro ⟨hzy, hnot⟩
        by_cases hzx : z = x; exact Or.inl hzx; exact Or.inr ⟨hzy, fun hzB => hnot hzx hzB⟩
      · rintro (rfl | ⟨hzy, hnotB⟩)
        · exact ⟨fun h => hy_notB (h ▸ hxB), fun h _ => h rfl⟩
        · exact ⟨hzy, fun _ hzB => hnotB hzB⟩
    have hR'r : M.rank (insert x (R.erase y)) = 4 := by
      apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr4))
      have h7 : (R.erase y).card = 7 := by rw [Finset.card_erase_of_mem hyR, hRc]
      have hlt := hstrict (R.erase y) (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))
        (fun h => (Finset.mem_erase.mp (h ▸ hyR)).1 rfl)
      have hle := M.rank_mono (Finset.subset_insert x (R.erase y))
      omega
    have hR'_2b := rank4_strict_swap_splits_two_bases M R hRc hRr hstrict hsimple y hyR x hx_notR hR'r
    have hR'_bad : ¬ IsGoodMatroid (matroidRestrict M (insert x (R.erase y))) := fun hgood =>
      hno_good ⟨B', hB'_bas, hcomp_eq.symm ▸ hgood⟩
    have hR'c : (insert x (R.erase y)).card = 8 := by
      rw [Finset.card_insert_of_notMem (fun h => hx_notR (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hyR, hRc]
    exact ⟨hR'r, bad_rank4_residual_dichotomy M _ hR'c hR'r hsimple hR'_2b hR'_bad⟩
  -- Helper: any dependent triple in `R` corresponds to `hasTriMask mask t = true`!
  have htri_mask_of_dep : ∀ (e : Fin 8 ≃ {z : α // z ∈ R}) (mask : Nat),
      MatroidMatchesMask70 M R e mask →
      ∀ T : Finset α, T ⊆ R → T.card = 3 → ¬ M.Indep T →
      ∃ t : Fin 56, (tripleFinset t).image (fun i => (e i).1) = T ∧ hasTriMask mask t.val = true := by
    intro e mask hmatch T hTR hTc hTdep
    let S : Finset (Fin 8) := Finset.univ.filter fun i => (e i).1 ∈ T
    have hSimg : S.image (fun i => (e i).1) = T := by
      ext z; simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hz => ⟨e.symm ⟨z, hTR hz⟩, by simpa using hz, by simp⟩⟩
    have hSc : S.card = 3 := by rw [← hSimg, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))] at hTc; exact hTc
    obtain ⟨u, hu⟩ := exists_mask8_eq S
    have hup : pop8 u.val = 3 := by rw [← mask8ToFinset_card u.val, hu, hSc]
    have ht_sp := tIdxAt_spec u.val u.isLt hup
    let t : Fin 56 := ⟨tIdxAt u.val, ht_sp.1⟩
    have ht_fs : tripleFinset t = S := by change mask8ToFinset (triples8At (tIdxAt u.val)) = S; rw [ht_sp.2, hu]
    refine ⟨t, ht_fs.symm ▸ hSimg, ?_⟩
    change (mask &&& star70 t == star70 t) = true; rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 70
    · by_cases hs : (star70 t).testBit k = true
      · have hsub : tripleFinset t ⊆ quadFinset ⟨k, hk⟩ := mask8ToFinset_sub_of_land ((star70_spec t ⟨k, hk⟩).mp hs)
        have hqdep : ¬ M.Indep ((quadFinset ⟨k, hk⟩).image fun i => (e i).1) := fun hi =>
          hTdep (M.indep_subset (by rw [← hSimg, ← ht_fs]; exact Finset.image_subset_image hsub) hi)
        rw [(hmatch ⟨k, hk⟩).mp hqdep, hs]; rfl
      · simp [Bool.eq_false_iff.mpr hs]
    · rw [testBit_false_of_lt_pow70 (star70_lt_pow70 t) hk]; simp
  rintro (⟨e, hmatch⟩ | ⟨e, hmatch⟩)
  · -- **Case 1: `R ≅ S_8` (`splitMask70`)!**
    have hstrict := hstrict_of_mask e splitMask70 hmatch (Or.inl rfl)
    let H : Finset α := ({0, 1, 4, 5, 6} : Finset (Fin 8)).image fun i => (e i).1
    have hH_rk : M.rank H = 3 := by
      have hsub_H : ∀ q : Fin 70, quadFinset q ⊆ ({0, 1, 4, 5, 6} : Finset (Fin 8)) →
          splitMask70.testBit q.val = true := fun q hq => by
        have h := allLt_spec split_H_rank3_b q.val q.isLt
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
        refine h.resolve_left (not_not.mpr ?_)
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        change ((quadMask q).testBit k && (115 : Nat).testBit k) = (quadMask q).testBit k
        by_cases hk : k < 8
        · by_cases hqb : (quadMask q).testBit k = true
          · have hm : (⟨k, hk⟩ : Fin 8) ∈ ({0, 1, 4, 5, 6} : Finset (Fin 8)) := hq (mem_mask8ToFinset.mpr hqb)
            have h115 : (115 : Nat).testBit k = true := fin8_bit_115 ⟨k, hk⟩ hm
            rw [hqb, h115]; rfl
          · simp [Bool.eq_false_iff.mpr hqb]
        · rw [testBit_false_of_lt_256 (quads8_spec q).1 hk]; simp
      apply le_antisymm
      · by_contra hgt
        obtain ⟨I, hIH, hIind, hIc⟩ := M.exists_indep_card_eq_rank H
        obtain ⟨I4, hI4I, hI4c⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ I.card)
        let S4 : Finset (Fin 8) := Finset.univ.filter fun i => (e i).1 ∈ I4
        have hS4sub : S4 ⊆ ({0, 1, 4, 5, 6} : Finset (Fin 8)) := fun i hi => by
          have hm := hIH (hI4I (Finset.mem_filter.mp hi).2)
          rcases Finset.mem_image.mp hm with ⟨j, hj, hje⟩
          exact (e.injective (Subtype.ext hje)) ▸ hj
        have hS4img : S4.image (fun i => (e i).1) = I4 := by
          ext z; simp only [S4, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hz => by
            rcases Finset.mem_image.mp (hIH (hI4I hz)) with ⟨j, _, rfl⟩
            exact ⟨j, hz, rfl⟩⟩
        have hS4c : S4.card = 4 := by
          rw [← hS4img, Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h))] at hI4c; exact hI4c
        obtain ⟨q, hq⟩ := exists_quadFinset_eq S4 hS4c
        have hdep := (hmatch q).mpr (hsub_H q (hq.symm ▸ hS4sub))
        rw [hq, hS4img] at hdep
        exact hdep (M.indep_subset hI4I hIind)
      · -- `{0, 1, 6}` is an independent triple of `H`!
        have h016_ind : M.Indep {(e 0).1, (e 1).1, (e 6).1} := by
          by_contra hdep
          obtain ⟨t, htimg, htm⟩ := htri_mask_of_dep e splitMask70 hmatch {(e 0).1, (e 1).1, (e 6).1}
            (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> exact (e _).2)
            (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                    Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]) hdep
          have htfs : tripleFinset t = {0, 1, 6} := by
            ext i; have := Finset.ext_iff.mp htimg (e i).1
            simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at this ⊢
            constructor
            · intro hi; have h1 := this.mp ⟨i, hi, rfl⟩
              rcases h1 with h | h | h <;> [exact Or.inl (e.injective (Subtype.ext h)); exact Or.inr (Or.inl (e.injective (Subtype.ext h))); exact Or.inr (Or.inr (e.injective (Subtype.ext h)))]
            · intro hi
              have h1 : (e i).1 = (e 0).1 ∨ (e i).1 = (e 1).1 ∨ (e i).1 = (e 6).1 := by
                rcases hi with rfl | rfl | rfl <;> simp
              rcases this.mpr h1 with ⟨j, hj, hje⟩; exact (e.injective (Subtype.ext hje)) ▸ hj
          have htm67 : tripleMask t = 67 := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 8
            · have h1 := Finset.ext_iff.mp htfs ⟨k, hk⟩
              simp only [tripleFinset, mem_mask8ToFinset, Finset.mem_insert, Finset.mem_singleton] at h1
              exact Bool.eq_iff_iff.mpr (h1.trans (fin8_bit_67 ⟨k, hk⟩).symm)
            · rw [testBit_false_of_lt_256 (triples8_spec t).1 hk, testBit_false_of_lt_256 (by decide : 67 < 256) hk]
          have hteq : t.val = tIdxAt 67 := by rw [← tIdxAt_tripleMask t, htm67]
          rw [hteq, strict_simplicity_data.2.2.2.2.2.2.2.2.2.2.2.1] at htm; cases htm
        calc 3 = ({(e 0).1, (e 1).1, (e 6).1} : Finset α).card := by
              rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                  Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
          _ ≤ M.rank H := M.card_le_rank (by intro z hz; simp only [H, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩) h016_ind
    -- Helper: replacing any `y ∈ {0, 1, 4, 5, 6}` by `x ∈ B` (when `(e y).1 ∉ M.closure (B.erase x)`) yields strict bad!
    have hsplit_del_strict : ∀ (x : α) (hxB : x ∈ B) (y : Fin 8),
        (y = 0 ∨ y = 1 ∨ y = 4 ∨ y = 5 ∨ y = 6) → (e y).1 ∉ M.closure (B.erase x) →
        M.rank (insert x (R.erase (e y).1)) = 4 ∧
        (IsSplit8Matroid M (insert x (R.erase (e y).1)) ∨ IsSpike8Matroid M (insert x (R.erase (e y).1))) := by
      intro x hxB y hyH hnotcl
      obtain ⟨hR'r, hdich⟩ := hswap_bad hstrict x hxB (e y).1 (e y).2 hnotcl
      refine ⟨hR'r, hdich.resolve_left ?_⟩
      exact rank4_no_k4_plane_of_no_intersecting_tris M R (e y).1 x (fun h => (Finset.mem_sdiff.mp h).2 hxB)
        fun T₁ T₂ hT1 hT2 hT1c hT2c hT1d hT2d hTne => by
          obtain ⟨t₁, ht1img, ht1m⟩ := htri_mask_of_dep e splitMask70 hmatch T₁ (hT1.trans (Finset.erase_subset _ _)) hT1c hT1d
          obtain ⟨t₂, ht2img, ht2m⟩ := htri_mask_of_dep e splitMask70 hmatch T₂ (hT2.trans (Finset.erase_subset _ _)) hT2c hT2d
          have ht1_ex := (beq_iff_eq.mp (allLt_spec split_tris_exact_b t₁.val t₁.isLt)).symm
          have ht2_ex := (beq_iff_eq.mp (allLt_spec split_tris_exact_b t₂.val t₂.isLt)).symm
          rw [ht1m] at ht1_ex; rw [ht2m] at ht2_ex
          simp only [Bool.or_eq_true, beq_iff_eq] at ht1_ex ht2_ex
          have hne12 : t₁ ≠ t₂ := fun h => hTne (by rw [← ht1img, ← ht2img, h])
          have hny1 : !(tripleMask t₁).testBit y.val = true := by
            simp only [Bool.not_eq_true']; apply Bool.eq_false_iff.mpr; intro hb
            have hm : (e y).1 ∈ T₁ := ht1img ▸ Finset.mem_image_of_mem _ (mem_mask8ToFinset.mpr hb)
            exact (Finset.mem_erase.mp (hT1 hm)).1 rfl
          have hny2 : !(tripleMask t₂).testBit y.val = true := by
            simp only [Bool.not_eq_true']; apply Bool.eq_false_iff.mpr; intro hb
            have hm : (e y).1 ∈ T₂ := ht2img ▸ Finset.mem_image_of_mem _ (mem_mask8ToFinset.mpr hb)
            exact (Finset.mem_erase.mp (hT2 hm)).1 rfl
          have hland0 := split_del_H_no_intersecting_tris y hyH t₁ t₂ hne12
            (by rcases ht1_ex with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h))
            (by rcases ht2_ex with (h | h) | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)) hny1 hny2
          rw [← ht1img, ← ht2img]
          exact disjoint_image_of_inj (fun a b h => e.injective (Subtype.ext h)) (mask8ToFinset_disj_of_land hland0)
    -- Therefore for any `x ∈ B`:
    -- (a) if `(e y).1 ∉ cl(B - x)` for `y ∈ {0, 1, 6}`, then `x ∈ cl({4, 5})`;
    -- (b) if `(e y).1 ∉ cl(B - x)` for `y ∈ {4, 5, 6}`, then `x ∈ cl({0, 1})`!
    have hforce45 : ∀ x ∈ B, ∀ y : Fin 8, (y = 0 ∨ y = 1 ∨ y = 6) → (e y).1 ∉ M.closure (B.erase x) →
        x ∈ M.closure {(e 4).1, (e 5).1} := fun x hxB y hy hnotcl => by
      have hxR : x ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hxB
      rcases hy with rfl | rfl | rfl
      · obtain ⟨hR'r, hnew⟩ := hsplit_del_strict x hxB 0 (Or.inl rfl) hnotcl
        exact split_del0_in_cl45 M R e hmatch hRr hsimple x hxR hR'r hnew
      · obtain ⟨hR'r, hnew⟩ := hsplit_del_strict x hxB 1 (Or.inr (Or.inl rfl)) hnotcl
        exact split_del1_in_cl45 M R e hmatch hRr hsimple x hxR hR'r hnew
      · obtain ⟨hR'r, hnew⟩ := hsplit_del_strict x hxB 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnotcl
        exact (split_del6_in_cl01_and_cl45 M R e hmatch hRr hsimple x hxR hR'r hnew).2
    have hforce01 : ∀ x ∈ B, ∀ y : Fin 8, (y = 4 ∨ y = 5 ∨ y = 6) → (e y).1 ∉ M.closure (B.erase x) →
        x ∈ M.closure {(e 0).1, (e 1).1} := fun x hxB y hy hnotcl => by
      have hxR : x ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hxB
      rcases hy with rfl | rfl | rfl
      · obtain ⟨hR'r, hnew⟩ := hsplit_del_strict x hxB 4 (Or.inr (Or.inr (Or.inl rfl))) hnotcl
        exact split_del4_in_cl01 M R e hmatch hRr hsimple x hxR hR'r hnew
      · obtain ⟨hR'r, hnew⟩ := hsplit_del_strict x hxB 5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hnotcl
        exact split_del5_in_cl01 M R e hmatch hRr hsimple x hxR hR'r hnew
      · obtain ⟨hR'r, hnew⟩ := hsplit_del_strict x hxB 6 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnotcl
        exact (split_del6_in_cl01_and_cl45 M R e hmatch hRr hsimple x hxR hR'r hnew).1
    -- Pick `x₀ ∈ B \ cl(H)` (exists since `r(B) = 4 > 3 = r(H)`)!
    have hex_x0 : ∃ x₀ ∈ B, x₀ ∉ M.closure H := by
      by_contra hall; push Not at hall
      have hle := M.rank_mono hall
      rw [M.rank_closure, hH_rk, M.rank_eq_card_iff_indep.mpr hB.2.1, hBc] at hle; omega
    obtain ⟨x₀, hx0B, hx0_notH⟩ := hex_x0
    have hH_sub_clx0 : H ⊆ M.closure (B.erase x₀) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      by_contra hnotcl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      have h01sub : ({(e 0).1, (e 1).1} : Finset α) ⊆ H := by
        intro w hw; simp only [H, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl <;> exact ⟨_, by simp, rfl⟩
      have h45sub : ({(e 4).1, (e 5).1} : Finset α) ⊆ H := by
        intro w hw; simp only [H, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        rcases hw with rfl | rfl <;> exact ⟨_, by simp, rfl⟩
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact hx0_notH (M.closure_mono h45sub (hforce45 x₀ hx0B 0 (Or.inl rfl) hnotcl))
      · exact hx0_notH (M.closure_mono h45sub (hforce45 x₀ hx0B 1 (Or.inr (Or.inl rfl)) hnotcl))
      · exact hx0_notH (M.closure_mono h01sub (hforce01 x₀ hx0B 4 (Or.inl rfl) hnotcl))
      · exact hx0_notH (M.closure_mono h01sub (hforce01 x₀ hx0B 5 (Or.inr (Or.inl rfl)) hnotcl))
      · exact hx0_notH (M.closure_mono h45sub (hforce45 x₀ hx0B 6 (Or.inr (Or.inr rfl)) hnotcl))
    -- Helper: `{0, 1, 6}`, `{4, 5, 6}`, `{0, 1, 4}` are ALL independent triples of `S_8`!
    have htri_ind_of_false : ∀ (a b c : Fin 8) (m : Nat), a ≠ b → a ≠ c → b ≠ c →
        (∀ j : Fin 8, m.testBit j.val = true ↔ j = a ∨ j = b ∨ j = c) → m < 256 →
        hasTriMask splitMask70 (tIdxAt m) = false → M.Indep {(e a).1, (e b).1, (e c).1} := by
      intro a b c m hab hac hbc hm_iff hm_lt hmf
      by_contra hdep
      obtain ⟨t, htimg, htm⟩ := htri_mask_of_dep e splitMask70 hmatch {(e a).1, (e b).1, (e c).1}
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> exact (e _).2)
        (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff, hab, hac]),
                Finset.card_pair (fun h => hbc (e.injective (Subtype.ext h)))]) hdep
      have htfs : tripleFinset t = {a, b, c} := by
        ext i; have := Finset.ext_iff.mp htimg (e i).1
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at this ⊢
        constructor
        · intro hi; rcases this.mp ⟨i, hi, rfl⟩ with h | h | h <;>
            [exact Or.inl (e.injective (Subtype.ext h)); exact Or.inr (Or.inl (e.injective (Subtype.ext h))); exact Or.inr (Or.inr (e.injective (Subtype.ext h)))]
        · intro hi
          have h1 : (e i).1 = (e a).1 ∨ (e i).1 = (e b).1 ∨ (e i).1 = (e c).1 := by rcases hi with rfl | rfl | rfl <;> simp
          rcases this.mpr h1 with ⟨j, hj, hje⟩; exact (e.injective (Subtype.ext hje)) ▸ hj
      have htmeq : tripleMask t = m := by
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hk : k < 8
        · have h1 := Finset.ext_iff.mp htfs ⟨k, hk⟩
          simp only [tripleFinset, mem_mask8ToFinset, Finset.mem_insert, Finset.mem_singleton] at h1
          exact Bool.eq_iff_iff.mpr (h1.trans (hm_iff ⟨k, hk⟩).symm)
        · rw [testBit_false_of_lt_256 (triples8_spec t).1 hk, testBit_false_of_lt_256 hm_lt hk]
      have hteq : t.val = tIdxAt m := by rw [← tIdxAt_tripleMask t, htmeq]
      rw [hteq, hmf] at htm; cases htm
    have h016_ind : M.Indep {(e 0).1, (e 1).1, (e 6).1} :=
      htri_ind_of_false 0 1 6 67 (by decide) (by decide) (by decide) fin8_bit_67 (by decide)
        strict_simplicity_data.2.2.2.2.2.2.2.2.2.2.2.1
    have h456_ind : M.Indep {(e 4).1, (e 5).1, (e 6).1} :=
      htri_ind_of_false 4 5 6 112 (by decide) (by decide) (by decide) fin8_bit_112 (by decide)
        strict_simplicity_data.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h014_ind : M.Indep {(e 0).1, (e 1).1, (e 4).1} :=
      htri_ind_of_false 0 1 4 19 (by decide) (by decide) (by decide) fin8_bit_19 (by decide)
        strict_simplicity_data.2.2.2.2.2.2.2.2.2.2.2.2.2
    -- Every `z ∈ B.erase x₀` lies in BOTH `cl({0, 1})` AND `cl({4, 5})`!
    have hBx0_sub : B.erase x₀ ⊆ M.closure {(e 0).1, (e 1).1} ∩ M.closure {(e 4).1, (e 5).1} := by
      intro z hz
      have hzB : z ∈ B := Finset.mem_of_mem_erase hz
      have hzx0 : z ≠ x₀ := (Finset.mem_erase.mp hz).1
      have hnot_sub_H : ∀ T : Finset α, T ⊆ H → T.card = 3 → M.Indep T → ¬ T ⊆ M.closure (B.erase z) := fun T hTH hTc hTind hsub => by
        have hclT : M.closure T = M.closure H :=
          M.closure_eq_of_indep_subset_closure hTind (hTH.trans (M.subset_closure H)) (by rw [hTc, hH_rk])
        have hclBz : M.closure T = M.closure (B.erase z) :=
          M.closure_eq_of_indep_subset_closure hTind hsub
            (by rw [hTc, M.rank_eq_card_iff_indep.mpr (M.indep_subset (Finset.erase_subset _ _) hB.2.1), Finset.card_erase_of_mem hzB, hBc])
        have hx0_in : x₀ ∈ M.closure (B.erase z) := M.subset_closure _ (Finset.mem_erase.mpr ⟨hzx0.symm, hx0B⟩)
        rw [← hclBz, hclT] at hx0_in
        exact hx0_notH hx0_in
      have hm1 : ∃ y : Fin 8, (y = 0 ∨ y = 1 ∨ y = 6) ∧ (e y).1 ∉ M.closure (B.erase z) := by
        by_contra hall; push Not at hall
        exact hnot_sub_H {(e 0).1, (e 1).1, (e 6).1}
          (by intro w hw; simp only [H, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; rcases hw with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
          (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]), Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))])
          h016_ind (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hall 0 (Or.inl rfl); exact hall 1 (Or.inr (Or.inl rfl)); exact hall 6 (Or.inr (Or.inr rfl)))
      have hm2 : ∃ y : Fin 8, (y = 4 ∨ y = 5 ∨ y = 6) ∧ (e y).1 ∉ M.closure (B.erase z) := by
        by_contra hall; push Not at hall
        exact hnot_sub_H {(e 4).1, (e 5).1, (e 6).1}
          (by intro w hw; simp only [H, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; rcases hw with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩)
          (by rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]), Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))])
          h456_ind (by intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl; exact hall 4 (Or.inl rfl); exact hall 5 (Or.inr (Or.inl rfl)); exact hall 6 (Or.inr (Or.inr rfl)))
      obtain ⟨y₁, hy1, hny1⟩ := hm1
      obtain ⟨y₂, hy2, hny2⟩ := hm2
      exact Finset.mem_inter.mpr ⟨hforce01 z hzB y₂ hy2 hny2, hforce45 z hzB y₁ hy1 hny1⟩
    -- Yet `r(cl({0, 1}) ∩ cl({4, 5})) ≤ 1` (since `{0, 1, 4}` is independent), contradicting `r(B.erase x₀) = 3`!
    have hsubmod := M.rank_submodular (M.closure {(e 0).1, (e 1).1}) (M.closure {(e 4).1, (e 5).1})
    have hr01 : M.rank (M.closure {(e 0).1, (e 1).1}) = 2 := by
      rw [M.rank_closure, M.rank_eq_card_iff_indep.mpr (hsimple _ _ (fun h => absurd (e.injective (Subtype.ext h)) (by decide))),
          Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
    have hr45 : M.rank (M.closure {(e 4).1, (e 5).1}) = 2 := by
      rw [M.rank_closure, M.rank_eq_card_iff_indep.mpr (hsimple _ _ (fun h => absurd (e.injective (Subtype.ext h)) (by decide))),
          Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
    have hge3_u : 3 ≤ M.rank (M.closure {(e 0).1, (e 1).1} ∪ M.closure {(e 4).1, (e 5).1}) := by
      calc 3 = ({(e 0).1, (e 1).1, (e 4).1} : Finset α).card := by
            rw [Finset.card_insert_of_notMem (by simp [e.injective.eq_iff]),
                Finset.card_pair (fun h => absurd (e.injective (Subtype.ext h)) (by decide))]
        _ ≤ _ := M.card_le_rank (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (M.subset_closure _ (by simp))
            · exact Finset.mem_union_left _ (M.subset_closure _ (by simp))
            · exact Finset.mem_union_right _ (M.subset_closure _ (by simp))) h014_ind
    have hge3_i : 3 ≤ M.rank (M.closure {(e 0).1, (e 1).1} ∩ M.closure {(e 4).1, (e 5).1}) := by
      calc 3 = (B.erase x₀).card := by rw [Finset.card_erase_of_mem hx0B, hBc]
        _ ≤ _ := M.card_le_rank hBx0_sub (M.indep_subset (Finset.erase_subset _ _) hB.2.1)
    omega
  · -- **Case 2: `R ≅ P_8` (`spikeMask70`)!**
    have hstrict := hstrict_of_mask e spikeMask70 hmatch (Or.inr rfl)
    -- Pick `x ∈ B` with `(e 2).1 ∉ M.closure (B.erase x)`!
    have hex_x : ∃ x ∈ B, (e 2).1 ∉ M.closure (B.erase x) := by
      by_contra hall; push Not at hall
      obtain ⟨b₁, hb₁, b₂, hb₂, h12⟩ := Finset.one_lt_card.mp (by rw [hBc]; decide : 1 < B.card)
      have hrem2 : (B \ {b₁, b₂}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'; exact hb₁; exact Finset.mem_singleton.mp hz' ▸ hb₂),
            hBc, Finset.card_pair h12]
      obtain ⟨b₃, b₄, h34, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
      have hb3 : b₃ ∈ B := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self b₃ {b₄})).1
      have hb4 : b₄ ∈ B := (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₄))).1
      have h13 : b₁ ≠ b₃ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self b₃ {b₄})).2 (h ▸ Finset.mem_insert_self _ _)
      have h14 : b₁ ≠ b₄ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₄))).2 (h ▸ Finset.mem_insert_self _ _)
      have h23 : b₂ ≠ b₃ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self b₃ {b₄})).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h24 : b₂ ≠ b₄ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₄))).2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hi1 : (e 2).1 ∈ M.closure ((B.erase b₁) ∩ (B.erase b₂)) := by
        rw [← closure_inter_of_indep M hB.2.1 (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
        exact Finset.mem_inter.mpr ⟨hall b₁ hb₁, hall b₂ hb₂⟩
      have hi2 : (e 2).1 ∈ M.closure ((B.erase b₃) ∩ (B.erase b₄)) := by
        rw [← closure_inter_of_indep M hB.2.1 (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
        exact Finset.mem_inter.mpr ⟨hall b₃ hb3, hall b₄ hb4⟩
      have hi3 : (e 2).1 ∈ M.closure (((B.erase b₁) ∩ (B.erase b₂)) ∩ ((B.erase b₃) ∩ (B.erase b₄))) := by
        rw [← closure_inter_of_indep M hB.2.1 (Finset.inter_subset_left.trans (Finset.erase_subset _ _))
              (Finset.inter_subset_left.trans (Finset.erase_subset _ _))]
        exact Finset.mem_inter.mpr ⟨hi1, hi2⟩
      have hemp : ((B.erase b₁) ∩ (B.erase b₂)) ∩ ((B.erase b₃) ∩ (B.erase b₄)) = ∅ := by
        ext z; simp only [Finset.mem_inter, Finset.mem_erase, Finset.notMem_empty, iff_false]
        rintro ⟨⟨⟨hn1, hzB⟩, ⟨hn2, _⟩⟩, ⟨⟨hn3, _⟩, ⟨hn4, _⟩⟩⟩
        have hm : z ∈ B \ {b₁, b₂} := Finset.mem_sdiff.mpr ⟨hzB, by simp [hn1, hn2]⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hn3 hn4
      rw [hemp, M.mem_closure, M.rank_empty] at hi3
      have h1 : M.rank {(e 2).1} = 1 := by
        have hne : (e 2).1 ≠ (e 0).1 := fun h => absurd (e.injective (Subtype.ext h)) (by decide)
        rw [M.rank_eq_card_iff_indep.mpr (M.indep_subset (by simp) (hsimple _ _ hne)), Finset.card_singleton]
      change M.rank {(e 2).1} = 0 at hi3; rw [h1] at hi3; omega
    obtain ⟨x, hxB, hnotcl⟩ := hex_x
    have hxR : x ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hxB
    obtain ⟨hR'r, hdich⟩ := hswap_bad hstrict x hxB (e 2).1 (e 2).2 hnotcl
    rcases hdich with hK4 | hSP
    · -- `P_8 \ {2}` has ZERO triangles, so no `K_4` plane can live inside `insert x (R.erase (e 2))`!
      exact rank4_no_k4_plane_of_no_intersecting_tris M R (e 2).1 x hxR
        (fun T₁ _ hT1 _ hT1c _ hT1d _ _ => by
          exfalso
          obtain ⟨t₁, ht1img, ht1m⟩ := htri_mask_of_dep e spikeMask70 hmatch T₁ (hT1.trans (Finset.erase_subset _ _)) hT1c hT1d
          have h2in := allLt_spec spike_del2_no_tri_b t₁.val t₁.isLt
          simp only [ht1m, Bool.not_true, Bool.or_false] at h2in
          have hm : (e 2).1 ∈ T₁ := ht1img ▸ Finset.mem_image_of_mem _ (mem_mask8ToFinset.mpr h2in)
          exact (Finset.mem_erase.mp (hT1 hm)).1 rfl) hK4
    · exact spike_del2_no_replacement M R e hmatch hRr hsimple x hxR hR'r hSP

/-- **Astra #117 Theorem 4.1 (Paper 5 Theorem 5.6 — Rank-`≤ 4` Removable-Basis Theorem):**
Every finite matroid `M` of rank `r ≤ 4` whose ground set partitions into 3 bases admits a basis
`B` whose complement `E \ B` is good (with NO representability or paving assumption). -/
theorem rank_le_four_removable_basis_thm (M : FinMatroid α)
    (hrank : M.rank Finset.univ ≤ 4) (hsplit : HasThreeBasePartition M) :
    HasGoodBasisComplement M := by
  by_cases hle3 : M.rank Finset.univ ≤ 3
  · exact rank_le_three_removable_basis M hle3 hsplit
  · have hr4 : M.rank Finset.univ = 4 := by omega
    by_contra hno_good
    obtain ⟨hsimple, hno9⟩ := rank4_simple_and_no_9plane_of_all_bad M hr4 hsplit hno_good
    have hcard_tot := card_eq_three_mul_rank_of_three_bases M hsplit
    -- Every basis `B` with 2-base-partitionable complement `R = univ \ B` has a `K_4` plane `H ⊆ R`!
    have hall_K4 : ∀ B : Finset α, M.IsBasis B Finset.univ →
        HasTwoBasePartition (matroidRestrict M (Finset.univ \ B)) →
        ∃ H : Finset α, H ⊆ Finset.univ \ B ∧ H.card = 6 ∧ M.rank H = 3 ∧ IsK4Matroid M H := by
      intro B hB hR_2b
      have hBc : B.card = 4 := ((M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB).trans hr4
      have hRc : (Finset.univ \ B).card = 8 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tot, hr4, hBc]
      have hRr : M.rank (Finset.univ \ B) = 4 := by
        apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr4))
        obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hR_2b
        have hsum : A₀.card + A₁.card = 8 := by rw [← Finset.card_union_of_disjoint hAd, hAu, Finset.card_univ, Fintype.card_coe, hRc]
        have hc0 := ((matroidRestrict M (Finset.univ \ B)).isBasis_iff_card_eq_rank hA₀.1 hA₀.2.1).mp hA₀
        have hc1 := ((matroidRestrict M (Finset.univ \ B)).isBasis_iff_card_eq_rank hA₁.1 hA₁.2.1).mp hA₁
        have hrr : (matroidRestrict M (Finset.univ \ B)).rank Finset.univ = M.rank (Finset.univ \ B) := by
          rw [matroidRestrict_rank, show (Finset.univ : Finset {z // z ∈ Finset.univ \ B}).image Subtype.val = Finset.univ \ B by ext z; simp]
        omega
      have hbad : ¬ IsGoodMatroid (matroidRestrict M (Finset.univ \ B)) := fun hg => hno_good ⟨B, hB, hg⟩
      exact (bad_rank4_residual_dichotomy M _ hRc hRr hsimple hR_2b hbad).resolve_right
        (rank4_no_strict_bad_residual M hr4 hsplit hno_good hsimple B hB hR_2b)
    -- **Stage 4 (12 Hamilton Paths):** Fix `B₀` from `hsplit`, `R = univ \ B₀`, and `K_4` plane `H ⊆ R`!
    obtain ⟨B₀, B₁, B₂, hB₀, hB₁, hB₂, hd01, hd02, hd12, hu⟩ := hsplit
    have hR0_2b := hasTwoBasePartition_of_remove_basis M hB₁ hB₂ hd01 hd02 hd12 hu
    obtain ⟨H, hHR, hHc, hHr, e, hpar, htri⟩ := hall_K4 B₀ hB₀ hR0_2b
    have hB0c : B₀.card = 4 := ((M.isBasis_iff_card_eq_rank hB₀.1 hB₀.2.1).mp hB₀).trans hr4
    let R := Finset.univ \ B₀
    have hRc : R.card = 8 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_tot, hr4, hB0c]
    have hRr : M.rank R = 4 := by
      apply le_antisymm ((M.rank_mono (Finset.subset_univ _)).trans (le_of_eq hr4))
      have hB1sub : B₁ ⊆ R := fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => Finset.disjoint_left.mp hd01 h hz⟩
      calc 4 = B₁.card := (((M.isBasis_iff_card_eq_rank hB₁.1 hB₁.2.1).mp hB₁).trans hr4).symm
        _ ≤ M.rank R := M.card_le_rank hB1sub hB₁.2.1
    have hRH_c : (R \ H).card = 2 := by rw [Finset.card_sdiff_of_subset hHR, hRc, hHc]
    obtain ⟨p, q, hpq, hRH_eq⟩ := Finset.card_eq_two.mp hRH_c
    have hpR : p ∈ R := (Finset.mem_sdiff.mp (hRH_eq ▸ Finset.mem_insert_self p {q})).1
    have hqR : q ∈ R := (Finset.mem_sdiff.mp (hRH_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
    have hpH : p ∉ H := (Finset.mem_sdiff.mp (hRH_eq ▸ Finset.mem_insert_self p {q})).2
    have hqH : q ∉ H := (Finset.mem_sdiff.mp (hRH_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
    -- Neither `p` nor `q` lies in `M.closure H` (else `insert p H ⊆ R` has 7 elements of rank 3, violating `|X| ≤ 2 r(X)`)!
    have hnot_clH : ∀ z ∈ R, z ∉ H → z ∉ M.closure H := fun z hzR hzH hzcl => by
      have hle2 := (two_bases_partition_iff (matroidRestrict M R) (by
        rw [Fintype.card_coe, hRc, matroidRestrict_rank, show (Finset.univ : Finset {w // w ∈ R}).image Subtype.val = R by ext w; simp, hRr])).mp hR0_2b
      let X' : Finset {w : α // w ∈ R} := Finset.univ.filter fun w => w.1 ∈ insert z H
      have hX'img : X'.image Subtype.val = insert z H := by
        ext w; simp only [X', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun hw => ⟨⟨w, Finset.insert_subset hzR hHR hw⟩, hw, rfl⟩⟩
      have h2 := hle2 X'
      rw [← Finset.card_image_of_injective X' Subtype.val_injective, matroidRestrict_rank, hX'img,
          Finset.card_insert_of_notMem hzH, hHc, (M.mem_closure).mp hzcl, hHr] at h2
      omega
    have hp_notcl : p ∉ M.closure H := hnot_clH p hpR hpH
    have hq_notcl : q ∉ M.closure H := hnot_clH q hqR hqH
    -- Set `P := {x ∈ B₀ | p ∈ M.closure (B₀.erase x)}`. Show `P.card ≤ 2`!
    let P : Finset α := B₀.filter fun x => p ∈ M.closure (B₀.erase x)
    have hP_le2 : P.card ≤ 2 := by
      by_contra hgt
      obtain ⟨P3, hP3P, hP3c⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ P.card)
      have hP3B : P3 ⊆ B₀ := hP3P.trans (Finset.filter_subset _ _)
      have hrem1 : (B₀ \ P3).card = 1 := by rw [Finset.card_sdiff_of_subset hP3B, hB0c, hP3c]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem1
      have hwB : w ∈ B₀ := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
      obtain ⟨x₁, hx1, x₂, hx2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < P3.card)
      have hP3_rem : (P3 \ {x₁, x₂}).card = 1 := by
        rw [Finset.card_sdiff_of_subset (by intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'; exact hx1; exact Finset.mem_singleton.mp hz' ▸ hx2),
            hP3c, Finset.card_pair h12]
      obtain ⟨x₃, hx3_eq⟩ := Finset.card_eq_one.mp hP3_rem
      have hx3 : x₃ ∈ P3 := (Finset.mem_sdiff.mp (hx3_eq ▸ Finset.mem_singleton_self x₃)).1
      have hp1 : p ∈ M.closure (B₀.erase x₁) := (Finset.mem_filter.mp (hP3P hx1)).2
      have hp2 : p ∈ M.closure (B₀.erase x₂) := (Finset.mem_filter.mp (hP3P hx2)).2
      have hp3 : p ∈ M.closure (B₀.erase x₃) := (Finset.mem_filter.mp (hP3P hx3)).2
      have hp12 : p ∈ M.closure ((B₀.erase x₁) ∩ (B₀.erase x₂)) := by
        rw [← closure_inter_of_indep M hB₀.2.1 (Finset.erase_subset _ _) (Finset.erase_subset _ _)]
        exact Finset.mem_inter.mpr ⟨hp1, hp2⟩
      have hp123 : p ∈ M.closure (((B₀.erase x₁) ∩ (B₀.erase x₂)) ∩ (B₀.erase x₃)) := by
        rw [← closure_inter_of_indep M hB₀.2.1 (Finset.inter_subset_left.trans (Finset.erase_subset _ _)) (Finset.erase_subset _ _)]
        exact Finset.mem_inter.mpr ⟨hp12, hp3⟩
      have hint_w : ((B₀.erase x₁) ∩ (B₀.erase x₂)) ∩ (B₀.erase x₃) = {w} := by
        have hP3_3 : P3 = {x₁, x₂, x₃} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz; by_cases h1 : z = x₁; exact Or.inl h1; by_cases h2 : z = x₂; exact Or.inr (Or.inl h2)
            have : z ∈ P3 \ {x₁, x₂} := Finset.mem_sdiff.mpr ⟨hz, by simp [h1, h2]⟩
            rw [hx3_eq, Finset.mem_singleton] at this; exact Or.inr (Or.inr this)
          · rintro (rfl | rfl | rfl) <;> assumption
        ext z; rw [← hw_eq, Finset.mem_sdiff, hP3_3]
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · rintro ⟨⟨⟨h1, hzB⟩, ⟨h2, _⟩⟩, ⟨h3, _⟩⟩; exact ⟨hzB, h1, h2, h3⟩
        · rintro ⟨hzB, h1, h2, h3⟩; exact ⟨⟨⟨h1, hzB⟩, ⟨h2, hzB⟩⟩, ⟨h3, hzB⟩⟩
      rw [hint_w] at hp123
      have hpw : p ≠ w := fun h => (Finset.mem_sdiff.mp hpR).2 (h ▸ hwB)
      have hw_ind : M.Indep {w} := M.indep_subset (Finset.singleton_subset_iff.mpr hwB) hB₀.2.1
      exact (M.mem_closure_iff_of_indep hw_ind (by simp [hpw])).mp hp123 (hsimple p w hpw)
    -- For every `x ∈ P`, `S x := {i : Fin 6 | (e i).1 ∈ M.closure (B₀.erase x)}` is contained in some `L ∈ k4MaxLines`!
    let S : α → Finset (Fin 6) := fun x => Finset.univ.filter fun i => (e i).1 ∈ M.closure (B₀.erase x)
    have hS_maxLine : ∀ x ∈ P, ∃ L ∈ k4MaxLines, S x ⊆ L := fun x hxP => by
      apply k4_rk2_sub_maxLine (S x)
      intro t htS htc
      by_contra htnot
      have hind : M.Indep (t.image fun i => (e i).1) := not_not.mp fun hn => htnot ((htri t htc).mp hn)
      have hcl_H : M.closure (t.image fun i => (e i).1) = M.closure H :=
        M.closure_eq_of_indep_subset_closure hind
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact M.subset_closure H (e i).2)
          (by rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), htc, hHr])
      have hcl_Bx : M.closure (t.image fun i => (e i).1) = M.closure (B₀.erase x) :=
        M.closure_eq_of_indep_subset_closure hind
          (fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp (htS hi)).2)
          (by rw [Finset.card_image_of_injective _ (fun a b h => e.injective (Subtype.ext h)), htc,
                  M.rank_eq_card_iff_indep.mpr (M.indep_subset (Finset.erase_subset _ _) hB₀.2.1),
                  Finset.card_erase_of_mem (Finset.mem_filter.mp hxP).1, hB0c])
      exact hp_notcl (hcl_H ▸ hcl_Bx ▸ (Finset.mem_filter.mp hxP).2)
    -- Pick two maximal lines `L₁, L₂ ∈ k4MaxLines` covering `{S x | x ∈ P}` (since `P.card ≤ 2`)!
    have hex_L12 : ∃ L₁ ∈ k4MaxLines, ∃ L₂ ∈ k4MaxLines, ∀ x ∈ P, S x ⊆ L₁ ∨ S x ⊆ L₂ := by
      have hmem0 : k4Pair 0 ∈ k4MaxLines := k4Pair0_mem_maxLines
      by_cases hP0 : P = ∅
      · exact ⟨k4Pair 0, hmem0, k4Pair 0, hmem0, fun x hx => (Finset.notMem_empty x (hP0 ▸ hx)).elim⟩
      · by_cases hP1 : P.card = 1
        · obtain ⟨x₁, hx1eq⟩ := Finset.card_eq_one.mp hP1
          obtain ⟨L₁, hL1, hSL1⟩ := hS_maxLine x₁ (hx1eq ▸ Finset.mem_singleton_self x₁)
          exact ⟨L₁, hL1, L₁, hL1, fun x hx => Or.inl (by rw [hx1eq, Finset.mem_singleton] at hx; subst hx; exact hSL1)⟩
        · have hP2 : P.card = 2 := by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hP0); omega
          obtain ⟨x₁, x₂, _, hPeq⟩ := Finset.card_eq_two.mp hP2
          obtain ⟨L₁, hL1, hSL1⟩ := hS_maxLine x₁ (hPeq ▸ Finset.mem_insert_self x₁ {x₂})
          obtain ⟨L₂, hL2, hSL2⟩ := hS_maxLine x₂ (hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
          refine ⟨L₁, hL1, L₂, hL2, fun x hx => ?_⟩
          rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact Or.inl hSL1; exact Or.inr hSL2
    obtain ⟨L₁, hL1, L₂, hL2, hPcov⟩ := hex_L12
    -- Choose a Hamilton path `T` missing both `L₁` and `L₂` (meets each in `< 2` points)!
    obtain ⟨T, hTc, hTnt, hTcnt, hTL1, hTL2⟩ := k4_two_maxLines_miss_hpath L₁ hL1 L₂ hL2
    have hTcc : (Finset.univ \ T).card = 3 := by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTc]
    let Timg := T.image fun i => (e i).1
    let Tcimg := (Finset.univ \ T).image fun i => (e i).1
    have hinj : Function.Injective (fun i : Fin 6 => (e i).1) := fun a b h => e.injective (Subtype.ext h)
    have hT_ind : M.Indep Timg := not_not.mp fun hn => hTnt ((htri T hTc).mp hn)
    have hTc_ind : M.Indep Tcimg := not_not.mp fun hn => hTcnt ((htri _ hTcc).mp hn)
    have hcl_T : M.closure Timg = M.closure H :=
      M.closure_eq_of_indep_subset_closure hT_ind
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact M.subset_closure H (e i).2)
        (by rw [Finset.card_image_of_injective _ hinj, hTc, hHr])
    have hcl_Tc : M.closure Tcimg = M.closure H :=
      M.closure_eq_of_indep_subset_closure hTc_ind
        (fun z hz => by rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩; exact M.subset_closure H (e i).2)
        (by rw [Finset.card_image_of_injective _ hinj, hTcc, hHr])
    have hp_notT : p ∉ Timg := fun hm => hpH (by rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact (e i).2)
    have hq_notTc : q ∉ Tcimg := fun hm => hqH (by rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact (e i).2)
    have hBp_ind : M.Indep (insert p Timg) := by
      by_contra hdep; exact hp_notcl (hcl_T ▸ (M.mem_closure_iff_of_indep hT_ind hp_notT).mpr hdep)
    have hBq_ind : M.Indep (insert q Tcimg) := by
      by_contra hdep; exact hq_notcl (hcl_Tc ▸ (M.mem_closure_iff_of_indep hTc_ind hq_notTc).mpr hdep)
    let Bp := insert p Timg
    let Bq := insert q Tcimg
    have hBp_bas : M.IsBasis Bp Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hBp_ind).mpr
        (by rw [Finset.card_insert_of_notMem hp_notT, Finset.card_image_of_injective _ hinj, hTc, hr4])
    have hBq_bas : M.IsBasis Bq Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hBq_ind).mpr
        (by rw [Finset.card_insert_of_notMem hq_notTc, Finset.card_image_of_injective _ hinj, hTcc, hr4])
    have hd_BqB0 : Disjoint Bq B₀ := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases Finset.mem_insert.mp hz1 with rfl | hz'
      · exact (Finset.mem_sdiff.mp hqR).2 hz2
      · rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩; exact (Finset.mem_sdiff.mp (hHR (e i).2)).2 hz2
    have hd_BqBp : Disjoint Bq Bp := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;> rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact hpq h2.symm
      · rcases Finset.mem_image.mp hz2' with ⟨i, _, h⟩; exact hqH (h ▸ (e i).2)
      · rcases Finset.mem_image.mp hz1' with ⟨i, _, h⟩; exact hpH ((h.trans h2) ▸ (e i).2)
      · rcases Finset.mem_image.mp hz1' with ⟨i, hi, rfl⟩; rcases Finset.mem_image.mp hz2' with ⟨j, hj, hji⟩
        exact (Finset.mem_sdiff.mp hi).2 (hinj hji ▸ hj)
    have hd_B0Bp : Disjoint B₀ Bp := Finset.disjoint_left.mpr fun z hz1 hz2 => by
      rcases Finset.mem_insert.mp hz2 with rfl | hz'
      · exact (Finset.mem_sdiff.mp hpR).2 hz1
      · rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩; exact (Finset.mem_sdiff.mp (hHR (e i).2)).2 hz1
    have hu_T : Bq ∪ B₀ ∪ Bp = Finset.univ := by
      ext z; simp only [Bq, Bp, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hzB0 : z ∈ B₀
      · exact Or.inl (Or.inr hzB0)
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzB0⟩
        by_cases hzH : z ∈ H
        · let i := e.symm ⟨z, hzH⟩
          have hzi : (e i).1 = z := by simp [i]
          by_cases hiT : i ∈ T
          · exact Or.inr (Or.inr (Finset.mem_image.mpr ⟨i, hiT, hzi⟩))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiT⟩, hzi⟩)))
        · have hzRH : z ∈ R \ H := Finset.mem_sdiff.mpr ⟨hzR, hzH⟩
          rw [hRH_eq, Finset.mem_insert, Finset.mem_singleton] at hzRH
          rcases hzRH with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inl (Or.inl rfl))
    have hRq_2b := hasTwoBasePartition_of_remove_basis M hB₀ hBp_bas hd_BqB0 hd_BqBp hd_B0Bp hu_T
    obtain ⟨LT, hLT_sub, hLTc, hLTr, _⟩ := hall_K4 Bq hBq_bas hRq_2b
    have hcomp_Bq : Finset.univ \ Bq = B₀ ∪ Bp := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hzq; rcases Finset.mem_union.mp (hu_T ▸ Finset.mem_univ z) with h1 | h2
        · exact Or.inl ((Finset.mem_union.mp h1).resolve_left hzq)
        · exact Or.inr h2
      · rintro (h | h) hzq
        · exact Finset.disjoint_left.mp hd_BqB0 hzq h
        · exact Finset.disjoint_left.mp hd_BqBp hzq h
    rw [hcomp_Bq] at hLT_sub
    -- `LT ⊆ B₀ ∪ Bp` has size 6 and rank 3, while `B₀` and `Bp` are disjoint bases of size 4!
    have hLT_le3_B0 : (LT ∩ B₀).card ≤ 3 := by
      have hi : M.Indep (LT ∩ B₀) := M.indep_subset Finset.inter_subset_right hB₀.2.1
      calc (LT ∩ B₀).card ≤ M.rank LT := M.card_le_rank Finset.inter_subset_left hi
        _ = 3 := hLTr
    have hLT_le3_Bp : (LT ∩ Bp).card ≤ 3 := by
      have hi : M.Indep (LT ∩ Bp) := M.indep_subset Finset.inter_subset_right hBp_bas.2.1
      calc (LT ∩ Bp).card ≤ M.rank LT := M.card_le_rank Finset.inter_subset_left hi
        _ = 3 := hLTr
    have hLT_split : (LT ∩ B₀).card + (LT ∩ Bp).card = 6 := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 =>
            Finset.disjoint_left.mp hd_B0Bp (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2),
          ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hLT_sub, hLTc]
    have hLT_B0_3 : (LT ∩ B₀).card = 3 := by omega
    have hLT_Bp_3 : (LT ∩ Bp).card = 3 := by omega
    -- Write `LT ∩ B₀ = B₀.erase x` for a unique `x ∈ B₀`!
    have hB0_diff1 : (B₀ \ (LT ∩ B₀)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hB0c, hLT_B0_3]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hB0_diff1
    have hxB0 : x ∈ B₀ := (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
    have hLT_B0_eq : LT ∩ B₀ = B₀.erase x := by
      ext z; simp only [Finset.mem_erase]
      constructor
      · intro hz; refine ⟨fun hzx => (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2 (hzx ▸ hz), (Finset.mem_inter.mp hz).2⟩
      · rintro ⟨hzx, hzB⟩
        by_contra hnot
        have : z ∈ B₀ \ (LT ∩ B₀) := Finset.mem_sdiff.mpr ⟨hzB, hnot⟩
        rw [hx_eq, Finset.mem_singleton] at this; exact hzx this
    have hLT_sub_clx : LT ⊆ M.closure (B₀.erase x) := by
      have hcl_eq : M.closure (B₀.erase x) = M.closure LT :=
        M.closure_eq_of_indep_subset_closure (M.indep_subset (Finset.erase_subset _ _) hB₀.2.1)
          (hLT_B0_eq ▸ Finset.inter_subset_left.trans (M.subset_closure LT))
          (by rw [Finset.card_erase_of_mem hxB0, hB0c, hLTr])
      exact hcl_eq.symm ▸ M.subset_closure LT
    -- `p ∈ LT`! Else `LT ∩ Bp ⊆ Timg` has size 3 ⇒ `Timg ⊆ LT` ⇒ `H ∪ LT ⊆ cl(H)` has `≥ 9` points, violating `hno9`!
    have hp_in_LT : p ∈ LT := by
      by_contra hpnot
      have hsub_T : LT ∩ Bp ⊆ Timg := fun z hz =>
        (Finset.mem_insert.mp (Finset.mem_inter.mp hz).2).resolve_left (fun h => hpnot (h ▸ (Finset.mem_inter.mp hz).1))
      have hTeq : LT ∩ Bp = Timg := Finset.eq_of_subset_of_card_le hsub_T
        (by rw [Finset.card_image_of_injective _ hinj, hTc, hLT_Bp_3])
      have hTsubLT : Timg ⊆ LT := hTeq ▸ Finset.inter_subset_left
      have hLT_clH : LT ⊆ M.closure H := by
        have hcl_eq : M.closure Timg = M.closure LT :=
          M.closure_eq_of_indep_subset_closure hT_ind (hTsubLT.trans (M.subset_closure LT))
            (by rw [Finset.card_image_of_injective _ hinj, hTc, hLTr])
        rw [← hcl_T, hcl_eq]; exact M.subset_closure LT
      have hU_sub : H ∪ (B₀.erase x) ⊆ M.closure H :=
        Finset.union_subset (M.subset_closure H) (hLT_B0_eq ▸ Finset.inter_subset_left.trans hLT_clH)
      have hdisj_HB : Disjoint H (B₀.erase x) := Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp (hHR h1)).2 (Finset.mem_of_mem_erase h2)
      have hcard9 : 9 ≤ (M.closure H).card := by
        calc 9 = H.card + (B₀.erase x).card := by rw [hHc, Finset.card_erase_of_mem hxB0, hB0c]
          _ = (H ∪ (B₀.erase x)).card := (Finset.card_union_of_disjoint hdisj_HB).symm
          _ ≤ (M.closure H).card := Finset.card_le_card hU_sub
      have hlt9 := hno9 (M.closure H) (by rw [M.rank_closure, hHr])
      omega
    -- Therefore `x ∈ P` and `|T ∩ S x| ≥ 2`, contradicting `hTL1` and `hTL2`!
    have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hxB0, hLT_sub_clx hp_in_LT⟩
    have h2_le_TSx : 2 ≤ (T ∩ S x).card := by
      have h2_Timg : ((LT ∩ Bp).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hp_in_LT, Finset.mem_insert_self p Timg⟩), hLT_Bp_3]
      have hsub_img : (LT ∩ Bp).erase p ⊆ (T ∩ S x).image (fun i => (e i).1) := fun z hz => by
        have hzp : z ≠ p := (Finset.mem_erase.mp hz).1
        have hzLT : z ∈ LT := (Finset.mem_inter.mp (Finset.mem_erase.mp hz).2).1
        have hzT : z ∈ Timg := (Finset.mem_insert.mp (Finset.mem_inter.mp (Finset.mem_erase.mp hz).2).2).resolve_left hzp
        rcases Finset.mem_image.mp hzT with ⟨i, hiT, rfl⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_inter.mpr ⟨hiT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLT_sub_clx hzLT⟩⟩, rfl⟩
      calc 2 = ((LT ∩ Bp).erase p).card := h2_Timg.symm
        _ ≤ ((T ∩ S x).image (fun i => (e i).1)).card := Finset.card_le_card hsub_img
        _ = (T ∩ S x).card := Finset.card_image_of_injective _ hinj
    rcases hPcov x hxP with hsub1 | hsub2
    · have := Finset.card_le_card (Finset.inter_subset_inter_left (s := T) hsub1); omega
    · have := Finset.card_le_card (Finset.inter_subset_inter_left (s := T) hsub2); omega

/-- **Helium B3 Theorem 2 (Paper 5 Corollary 5.5 — Rank-5 Tight-Split Reduction):**
Every rank-5 finite matroid `M` on `15` elements partitioning into 3 bases that contains a proper
tight 3-base flat `F` (`1 ≤ M.rank F ≤ 4`, `F.card = 3 * M.rank F`) admits a basis with good
complement (`HasGoodBasisComplement M`). -/
theorem rank5_tight_split_reduction (M : FinMatroid α)
    (hr5 : M.rank Finset.univ = 5) (hsplit : HasThreeBasePartition M)
    (F : Finset α) (hF_pos : 1 ≤ M.rank F) (hF_lt : M.rank F ≤ 4)
    (hF_tight : F.card = 3 * M.rank F) :
    HasGoodBasisComplement M := by
  obtain ⟨hsplit_R, hsplit_C⟩ := exists_three_bases_of_tight M F hsplit hF_tight
  have hR_rk : (matroidRestrict M F).rank Finset.univ = M.rank F := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F by ext x; simp]
  have hC_rk : (matroidContract M F).rank Finset.univ = 5 - M.rank F := by
    rw [matroidContract_rank, show (Finset.univ : Finset {x : α // x ∉ F}).image Subtype.val ∪ F = Finset.univ by
      ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases h : x ∈ F; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩, hr5]
  have hcases : M.rank F = 1 ∨ M.rank F = 2 ∨ M.rank F = 3 ∨ M.rank F = 4 := by omega
  rcases hcases with hr1 | hr2 | hr3 | hr4
  · exact good_basis_of_tight_rank_one M F hsplit (by omega) hr1
      (rank_le_four_removable_basis_thm _ (by omega) hsplit_C)
  · exact good_basis_of_tight_rank_two M F hsplit (by omega) hr2
      (rank_le_four_removable_basis_thm _ (by omega) hsplit_C)
  · exact good_basis_of_tight_codim_two M F hsplit hF_tight (by omega)
      (rank_le_four_removable_basis_thm _ (by omega) hsplit_R)
  · exact good_basis_of_tight_codim_one M F hsplit hF_tight (by omega)
      (rank_le_four_removable_basis_thm _ (by omega) hsplit_R)

end Rank4And5Main

/-! ## Section 5: Astra #117 Theorem A (`min(ρ(3, D), ρ(3, D.rev)) ≤ 4` Exact Woodall `k = 3`) -/

section WoodallK3RhoLeFour

open scoped Classical BigOperators

/-- A finite loopless digraph admits **three pairwise arc-disjoint strong flips** if its arc set
partitions into `F₀ ⊔ F₁ ⊔ F₂` such that reversing any single `Fᵢ` makes `D` strongly connected. -/
def HasThreeStrongFlips {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) : Prop :=
  ∃ F₀ F₁ F₂ : Finset A,
    Disjoint F₀ F₁ ∧ Disjoint F₀ F₂ ∧ Disjoint F₁ F₂ ∧
    F₀ ∪ F₁ ∪ F₂ = Finset.univ ∧
    IsStrongReorientation D (fun a => decide (a ∈ F₀)) ∧
    IsStrongReorientation D (fun a => decide (a ∈ F₁)) ∧
    IsStrongReorientation D (fun a => decide (a ∈ F₂))

/-- Any strong reorientation set `F` is a dijoin of `D`. -/
lemma isDijoin_of_isStrongReorientation {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (F : Finset A)
    (hs : IsStrongReorientation D (fun a => decide (a ∈ F))) :
    IsDijoin D F := by
  intro U hU
  have hUc_ne : Uᶜ.Nonempty := by
    obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU.2.1
    exact ⟨v, Finset.mem_compl.mpr hv⟩
  have hUc_nu : Uᶜ ≠ Finset.univ := fun h => by
    obtain ⟨v, hv⟩ := hU.1
    have : v ∈ Uᶜ := h ▸ Finset.mem_univ v
    exact Finset.mem_compl.mp this hv
  obtain ⟨a, ha⟩ := hs Uᶜ hUc_ne hUc_nu
  rw [mem_outArcs] at ha
  by_cases haF : a ∈ F
  · have ht : decide (a ∈ F) = true := decide_eq_true haF
    simp only [reorient, ht, ite_true, Finset.mem_compl, not_not] at ha
    exact ⟨a, Finset.mem_inter.mpr ⟨haF, mem_outArcs.mpr ⟨ha.2, ha.1⟩⟩⟩
  · exfalso
    have hf : decide (a ∈ F) = false := decide_eq_false haF
    simp only [reorient, hf, Finset.mem_compl, not_not] at ha
    have hin : a ∈ inArcs D U := mem_inArcs.mpr ⟨ha.1, ha.2⟩
    rw [hU.2.2] at hin
    exact Finset.notMem_empty a hin

/-- Three pairwise arc-disjoint strong flips immediately yield an unweighted 3-dijoin packing. -/
lemma hasDijoinPacking_three_of_strongFlips {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (h : HasThreeStrongFlips D) :
    HasDijoinPacking D (fun _ => 1) 3 := by
  obtain ⟨F₀, F₁, F₂, hd01, hd02, hd12, _, hs0, hs1, hs2⟩ := h
  let J : Fin 3 → Finset A := fun i => if i = 0 then F₀ else if i = 1 then F₁ else F₂
  refine ⟨J, fun i => ?_, fun a => ?_⟩
  · fin_cases i
    · exact isDijoin_of_isStrongReorientation D F₀ hs0
    · exact isDijoin_of_isStrongReorientation D F₁ hs1
    · exact isDijoin_of_isStrongReorientation D F₂ hs2
  · rw [Fin.sum_univ_three]
    change (if a ∈ F₀ then 1 else 0) + (if a ∈ F₁ then 1 else 0) + (if a ∈ F₂ then 1 else 0) ≤ 1
    by_cases h0 : a ∈ F₀
    · have h1 : a ∉ F₁ := fun hm => Finset.disjoint_left.mp hd01 h0 hm
      have h2 : a ∉ F₂ := fun hm => Finset.disjoint_left.mp hd02 h0 hm
      simp [h0, h1, h2]
    · by_cases h1 : a ∈ F₁
      · have h2 : a ∉ F₂ := fun hm => Finset.disjoint_left.mp hd12 h1 hm
        simp [h0, h1, h2]
      · by_cases h2 : a ∈ F₂ <;> simp [h0, h1, h2]

/-- Strong reorientation is invariant under reversing all arcs of `D`. -/
lemma isStrongReorientation_rev_iff {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (D : MultiDigraph V A) (ori : A → Bool) :
    IsStrongReorientation D.rev ori ↔ IsStrongReorientation D ori := by
  have h1 : ∀ (G : MultiDigraph V A), IsStrongReorientation G ori → IsStrongReorientation G.rev ori := by
    intro G hG U hUne hUnu
    have hUc_ne : Uᶜ.Nonempty := by
      obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
      exact ⟨v, Finset.mem_compl.mpr hv⟩
    have hUc_nu : Uᶜ ≠ Finset.univ := fun h => by
      obtain ⟨v, hv⟩ := hUne
      exact Finset.mem_compl.mp (h ▸ Finset.mem_univ v) hv
    obtain ⟨a, ha⟩ := hG Uᶜ hUc_ne hUc_nu
    refine ⟨a, mem_outArcs.mpr ?_⟩
    rw [mem_outArcs] at ha
    cases ho : ori a <;> simp [reorient, MultiDigraph.rev, ho, Finset.mem_compl] at ha ⊢ <;> exact ⟨ha.2, ha.1⟩
  exact ⟨fun h => by have := h1 D.rev h; simpa [MultiDigraph.rev] using this, h1 D⟩

lemma hasThreeStrongFlips_rev_iff {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) :
    HasThreeStrongFlips D.rev ↔ HasThreeStrongFlips D := by
  simp only [HasThreeStrongFlips, isStrongReorientation_rev_iff]

/-- **Astra #117 Lemma 2.1 (`j = 3` Crossing-Supermodular Base Decomposition):**
If `|E| = 3r` and every `U ∈ 𝒞` satisfies `3 * p U ≤ |E ∩ U|`, then `E` partitions into three
disjoint bases `B₀, B₁, B₂` of `{B ⊆ E | |B| = r ∧ ∀ U ∈ 𝒞, p U ≤ |B ∩ U|}`.
Delegates directly to the all-`j` Core theorem
`DATG.Core.MatroidIntersection.crossing_supermodular_three_base_decomp`. -/
theorem crossing_supermodular_three_base_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ) (hcard : E.card = 3 * r)
    (hfeas : ∀ U ∈ 𝒞, 3 * p U ≤ ((E ∩ U).card : ℤ)) :
    ∃ B₀ B₁ B₂ : Finset {v : V // v ∈ E},
      Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂ ∧
      B₀ ∪ B₁ ∪ B₂ = Finset.univ ∧
      B₀.card = r ∧ B₁.card = r ∧ B₂.card = r ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₀.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₁.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((B₂.filter fun a => a.1 ∈ U).card : ℤ)) :=
  DATG.Core.MatroidIntersection.crossing_supermodular_three_base_decomp 𝒞 h𝒞 p hp E r hcard hfeas

/-- Helper: any finite type equipped with a map `f : α → β` whose every fiber has even cardinality
admits a `PerfectPairing α` whose pairs all lie inside single fibers of `f`. -/
private lemma exists_perfectPairing_of_even_fibers {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (heven : ∀ b : β, (Finset.univ.filter fun x : α => f x = b).card % 2 = 0) :
    ∃ P : PerfectPairing α, ∀ x : α, f (P.mate x) = f x := by
  let fib : β → Finset α := fun b => Finset.univ.filter fun x => f x = b
  let e : ∀ b : β, Fin (fib b).card ≃ {x : α // x ∈ fib b} :=
    fun b => (Fintype.equivFinOfCardEq (Fintype.card_coe (fib b))).symm
  let flip : ∀ (n : ℕ), n % 2 = 0 → Fin n → Fin n := fun n hn i =>
    if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hflip_invol : ∀ (n : ℕ) (hn : n % 2 = 0) (i : Fin n), flip n hn (flip n hn i) = i := fun n hn i => by
    dsimp only [flip]; by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte, show (i.val + 1) % 2 ≠ 0 by omega]; apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceDIte, show (i.val - 1) % 2 = 0 by omega]; apply Fin.ext; dsimp only; omega
  have hflip_ne : ∀ (n : ℕ) (hn : n % 2 = 0) (i : Fin n), flip n hn i ≠ i := fun n hn i h => by
    dsimp only [flip] at h; by_cases he : i.val % 2 = 0
    · simp only [he, ↓reduceDIte] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · simp only [he, ↓reduceDIte] at h; have := congrArg Fin.val h; dsimp only at this; omega
  let mateFn : α → α := fun x =>
    let b := f x
    let hx : x ∈ fib b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    (e b (flip (fib b).card (heven b) ((e b).symm ⟨x, hx⟩))).1
  have hmate_f : ∀ x : α, f (mateFn x) = f x := fun x =>
    (Finset.mem_filter.mp (e (f x) _).2).2
  have hmate_invol : ∀ x : α, mateFn (mateFn x) = x := fun x => by
    let b := f x
    let hx : x ∈ fib b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    let y : {z : α // z ∈ fib b} := e b (flip (fib b).card (heven b) ((e b).symm ⟨x, hx⟩))
    have hfy : f y.1 = b := (Finset.mem_filter.mp y.2).2
    change (e (f y.1) (flip (fib (f y.1)).card (heven (f y.1)) ((e (f y.1)).symm ⟨y.1, _⟩))).1 = x
    have hcast : ∀ (b' : β) (hb : b' = b) (hy : y.1 ∈ fib b'),
        (e b' (flip (fib b').card (heven b') ((e b').symm ⟨y.1, hy⟩))).1 = x := by
      rintro _ rfl hy
      have hy_eq : (⟨y.1, hy⟩ : {z : α // z ∈ fib b}) = y := Subtype.ext rfl
      rw [hy_eq]
      dsimp only [y]
      rw [(e b).symm_apply_apply, hflip_invol _ (heven b), (e b).apply_symm_apply]
    exact hcast (f y.1) hfy _
  have hmate_ne : ∀ x : α, mateFn x ≠ x := fun x h => by
    let b := f x
    let hx : x ∈ fib b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hsub : e b (flip (fib b).card (heven b) ((e b).symm ⟨x, hx⟩)) = ⟨x, hx⟩ := Subtype.ext h
    have hi := congrArg (e b).symm hsub
    rw [(e b).symm_apply_apply] at hi
    exact hflip_ne _ (heven b) _ hi
  exact ⟨⟨mateFn, hmate_invol, hmate_ne⟩, hmate_f⟩

/-- **Paper 5 Lemma 5.3 + Theorem 5.6 (Bipartite Sink-3 / Source-{3,4} `|E| ≤ 12` Exact 3-Dijoin Packing):**
Every bipartite source-sink digraph `D` (`S → T`) with all sinks of in-degree `3`, all sources of
out-degree `3` or `4`, at most `12` degree-`4` sources (`r ≤ 4`), and `τ_dc(D) ≥ 3` partitions into
three pairwise arc-disjoint dijoins! -/
theorem bipartite_sink3_src34_three_dijoins {S T A : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    (sOf : A → S) (tOf : A → T)
    (ht3 : ∀ t : T, (Finset.univ.filter fun a : A => tOf a = t).card = 3)
    (hs34 : ∀ s : S, (Finset.univ.filter fun a : A => sOf a = s).card = 3 ∨
      (Finset.univ.filter fun a : A => sOf a = s).card = 4)
    (htau3 : ∀ U : Finset (S ⊕ T),
      IsDicutShore ⟨fun a => Sum.inl (sOf a), fun a => Sum.inr (tOf a), fun _ h => by cases h⟩ U →
      3 ≤ (dicut ⟨fun a => Sum.inl (sOf a), fun a => Sum.inr (tOf a), fun _ h => by cases h⟩ U).card)
    (hE_le12 : (Finset.univ.filter fun s : S => (Finset.univ.filter fun a : A => sOf a = s).card = 4).card ≤ 12) :
    let D : MultiDigraph (S ⊕ T) A :=
      ⟨fun a => Sum.inl (sOf a), fun a => Sum.inr (tOf a), fun _ h => by cases h⟩
    ∃ J₀ J₁ J₂ : Finset A,
      Disjoint J₀ J₁ ∧ Disjoint J₀ J₂ ∧ Disjoint J₁ J₂ ∧
      J₀ ∪ J₁ ∪ J₂ = Finset.univ ∧
      IsDijoin D J₀ ∧ IsDijoin D J₁ ∧ IsDijoin D J₂ := by
  intro D
  let E : Finset S := Finset.univ.filter fun s : S => (Finset.univ.filter fun a : A => sOf a = s).card = 4
  have hdegS : ∀ s : S, (Finset.univ.filter fun a : A => sOf a = s).card = 3 + if s ∈ E then 1 else 0 := fun s => by
    by_cases hs : s ∈ E
    · have h4 := (Finset.mem_filter.mp hs).2; simp [hs, h4]
    · have hne4 : (Finset.univ.filter fun a : A => sOf a = s).card ≠ 4 := fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h3 := (hs34 s).resolve_right hne4; simp [hs, h3]
  have hA_T : Fintype.card A = 3 * Fintype.card T := by
    have hsum : ∑ t : T, (Finset.univ.filter fun a : A => tOf a = t).card = Fintype.card A := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := tOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [← hsum]
    simp [ht3, mul_comm]
  have hA_S : Fintype.card A = 3 * Fintype.card S + E.card := by
    have hsum : ∑ s : S, (Finset.univ.filter fun a : A => sOf a = s).card = Fintype.card A := by
      rw [← Finset.card_univ, ← Finset.card_eq_sum_card_fiberwise (f := sOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [← hsum]
    calc ∑ s : S, (Finset.univ.filter fun a : A => sOf a = s).card
        = ∑ s : S, (3 + if s ∈ E then 1 else 0) := Finset.sum_congr rfl fun s _ => hdegS s
      _ = (∑ _s : S, 3) + ∑ s : S, (if s ∈ E then 1 else 0) := Finset.sum_add_distrib
      _ = 3 * Fintype.card S + E.card := by simp [mul_comm]
  let r : ℕ := Fintype.card T - Fintype.card S
  have hS_le_T : Fintype.card S ≤ Fintype.card T := by omega
  have hE_card : E.card = 3 * r := by omega
  have hr_le4 : r ≤ 4 := by have : E.card ≤ 12 := hE_le12; omega
  -- Define `I(X)` and the active crossing-supermodular matroid on `E`.
  let I : Finset S → Finset T := fun X => Finset.univ.filter fun t => ∀ a : A, tOf a = t → sOf a ∈ X
  let 𝒞 : Finset (Finset S) := Finset.univ.filter fun X => X.Nonempty ∧ X ≠ Finset.univ
  let p : Finset S → ℤ := fun X => 1 + ((I X).card : ℤ) - (X.card : ℤ)
  have h𝒞 : IsCrossingFamily 𝒞 := fun X hX _ _ hc => by
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, fun h => (Finset.mem_filter.mp hX).2.2
      (Finset.eq_univ_iff_forall.mpr fun s => Finset.inter_subset_left (h ▸ Finset.mem_univ s))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2.1.mono Finset.subset_union_left, hc.2.1⟩⟩
  have hp : IsCrossingSupermodular 𝒞 p := fun X _ W _ _ => by
    have hI_inter : I X ∩ I W = I (X ∩ W) := by
      ext t; simp only [I, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ a ha => ⟨h1 a ha, h2 a ha⟩, fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩⟩
    have hI_union : I X ∪ I W ⊆ I (X ∪ W) := fun t ht => by
      simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      intro a ha; exact ht.elim (fun h => Or.inl (h a ha)) (fun h => Or.inr (h a ha))
    have h1 := Finset.card_union_add_card_inter (I X) (I W)
    have h2 := Finset.card_le_card hI_union
    have h3 := Finset.card_union_add_card_inter X W
    rw [hI_inter] at h1
    dsimp only [p]; omega
  have hfeas : ∀ X ∈ 𝒞, 3 * p X ≤ ((E ∩ X).card : ℤ) := fun X hX => by
    rcases (Finset.mem_filter.mp hX).2 with ⟨hXne, hXnu⟩
    let U : Finset (S ⊕ T) := X.image Sum.inl ∪ (I X).image Sum.inr
    have hU_shore : IsDicutShore D U := by
      refine ⟨hXne.image Sum.inl |>.mono Finset.subset_union_left, ?_, ?_⟩
      · intro hu; obtain ⟨s, hs⟩ := exists_not_mem_of_ne_univ hXnu
        have hm : (Sum.inl s : S ⊕ T) ∈ U := hu ▸ Finset.mem_univ _
        simp only [U, Finset.mem_union, Finset.mem_image] at hm
        rcases hm with ⟨s', hs', hss⟩ | ⟨t, _, ht⟩
        · exact hs (Sum.inl.inj hss ▸ hs')
        · cases ht
      · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
        rw [mem_inArcs] at ha
        simp only [D, U, Finset.mem_union, Finset.mem_image] at ha
        rcases ha.2 with ⟨_, _, h⟩ | ⟨t, ht, hta⟩
        · cases h
        · have hsX : sOf a ∈ X := (Finset.mem_filter.mp ht).2 a (Sum.inr.inj hta).symm
          exact ha.1 (Or.inl ⟨sOf a, hsX, rfl⟩)
    have hcut3 : 3 ≤ (dicut D U).card := htau3 U hU_shore
    have hsrc_sum : (Finset.univ.filter fun a : A => sOf a ∈ X).card = 3 * X.card + (E ∩ X).card := by
      have hfib : (Finset.univ.filter fun a : A => sOf a ∈ X).card =
          ∑ s ∈ X, (Finset.univ.filter fun a : A => sOf a = s).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := sOf) (s := Finset.univ.filter fun a : A => sOf a ∈ X) (t := X)
          (fun a ha => (Finset.mem_filter.mp ha).2)]
        refine Finset.sum_congr rfl fun s hs => ?_
        congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hs, h⟩⟩
      rw [hfib]
      calc ∑ s ∈ X, (Finset.univ.filter fun a : A => sOf a = s).card
          = ∑ s ∈ X, (3 + if s ∈ E then 1 else 0) := Finset.sum_congr rfl fun s _ => hdegS s
        _ = (∑ _s ∈ X, 3) + ∑ s ∈ X, (if s ∈ E then 1 else 0) := Finset.sum_add_distrib
        _ = 3 * X.card + (E ∩ X).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_boole, Nat.cast_id]
            rw [show X.filter (· ∈ E) = E ∩ X by ext s; simp [and_comm]]
    have hsplit_arcs : (Finset.univ.filter fun a : A => sOf a ∈ X).card =
        3 * (I X).card + (dicut D U).card := by
      let A_in : Finset A := Finset.univ.filter fun a : A => tOf a ∈ I X
      have hAin_card : A_in.card = 3 * (I X).card := by
        have hfib : A_in.card = ∑ t ∈ I X, (Finset.univ.filter fun a : A => tOf a = t).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := tOf) (s := A_in) (t := I X)
            (fun a ha => (Finset.mem_filter.mp ha).2)]
          refine Finset.sum_congr rfl fun t ht => ?_
          congr 1; ext a; simp only [A_in, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
        rw [hfib]; simp [ht3, mul_comm]
      have hdisj : Disjoint A_in (dicut D U) := Finset.disjoint_left.mpr fun a h1 h2 => by
        have ht : tOf a ∈ I X := (Finset.mem_filter.mp h1).2
        exact (mem_outArcs.mp h2).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
      have hunion : A_in ∪ dicut D U = Finset.univ.filter fun a : A => sOf a ∈ X := by
        ext a; simp only [A_in, U, Finset.mem_union, mem_outArcs, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_image, D]
        constructor
        · rintro (ht | ⟨h1, _⟩)
          · exact (Finset.mem_filter.mp ht).2 a rfl
          · rcases h1 with ⟨s, hs, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ hs
            · cases h
        · intro hsX
          by_cases ht : tOf a ∈ I X
          · exact Or.inl ht
          · refine Or.inr ⟨Or.inl ⟨sOf a, hsX, rfl⟩, ?_⟩
            rintro (⟨_, _, h⟩ | ⟨t, hti, h⟩)
            · cases h
            · exact ht (Sum.inr.inj h ▸ hti)
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hAin_card]
    dsimp only [p]; omega
  -- Apply `crossing_supermodular_three_base_decomp` + `rank_le_four_removable_basis_thm`!
  obtain ⟨B₀, B₁, B₂, hd01, hd02, hd12, hu012, hB0c, hB1c, hB2c, hB0p, hB1p, hB2p⟩ :=
    crossing_supermodular_three_base_decomp 𝒞 h𝒞 p hp E r hE_card hfeas
  let M := crossingBaseMatroid 𝒞 h𝒞 p hp E r ⟨B₀, hB0c, hB0p⟩
  have hM_B0 : M.IsBasis B₀ Finset.univ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp E r _ B₀).mpr ⟨hB0c, hB0p⟩
  have hM_B1 : M.IsBasis B₁ Finset.univ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp E r _ B₁).mpr ⟨hB1c, hB1p⟩
  have hM_B2 : M.IsBasis B₂ Finset.univ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp E r _ B₂).mpr ⟨hB2c, hB2p⟩
  have hM_rk : M.rank Finset.univ = r := ((M.isBasis_iff_card_eq_rank hM_B0.1 hM_B0.2.1).mp hM_B0).symm.trans hB0c
  obtain ⟨B, hB_bas, hR_good⟩ := rank_le_four_removable_basis_thm M (hM_rk ▸ hr_le4)
    ⟨B₀, B₁, B₂, hM_B0, hM_B1, hM_B2, hd01, hd02, hd12, hu012⟩
  have ⟨hBc, hBp⟩ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp E r _ B).mp hB_bas
  let Bs : Finset S := B.image Subtype.val
  have hBs_subE : Bs ⊆ E := fun s hs => by rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩; exact a.2
  have hBs_card : Bs.card = r := (Finset.card_image_of_injective _ Subtype.val_injective).trans hBc
  have hBs_p : ∀ X ∈ 𝒞, p X ≤ ((Bs ∩ X).card : ℤ) := fun X hX => by
    have hbij : (B.filter fun a => a.1 ∈ X).card = (Bs ∩ X).card :=
      Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => by
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hs).1 with ⟨a, ha, rfl⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨ha, (Finset.mem_inter.mp hs).2⟩, rfl⟩)
    rw [← hbij]; exact hBp X hX
  -- **Step 1:** Realize `Bs` as `J₀ : Finset A` via Edmonds matroid intersection on two partition matroids!
  let capS : S → ℕ := fun s => if s ∈ Bs then 2 else 1
  have hcapS_sum : ∑ s : S, capS s = Fintype.card T := by
    calc ∑ s : S, capS s = ∑ s : S, (1 + if s ∈ Bs then 1 else 0) :=
          Finset.sum_congr rfl fun s _ => by by_cases h : s ∈ Bs <;> simp [capS, h]
      _ = Fintype.card S + Bs.card := by simp [Finset.sum_add_distrib]
      _ = Fintype.card T := by rw [hBs_card]; omega
  let M₁ := partitionMatroid sOf capS
  let M₂ := partitionMatroid tOf (fun _ => 1)
  obtain ⟨J₀, U_sep, hJ0_M1, hJ0_M2, hJ0_eq⟩ := edmonds_matroid_intersection M₁ M₂
  have hT_le_sep : Fintype.card T ≤ M₁.rank U_sep + M₂.rank (Finset.univ \ U_sep) := by
    let Z : Finset S := Finset.univ.filter fun s => capS s ≤ (U_sep.filter fun a => sOf a = s).card
    let Y : Finset T := (Finset.univ \ U_sep).image tOf
    have hM2_ge : Y.card ≤ M₂.rank (Finset.univ \ U_sep) := by
      rw [partitionMatroid_rank]
      calc Y.card = ∑ _t ∈ Y, 1 := by simp
        _ ≤ ∑ t ∈ Y, min 1 ((Finset.univ \ U_sep).filter fun a => tOf a = t).card := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨a, ha, hat⟩ := Finset.mem_image.mp ht
            have hpos : 1 ≤ ((Finset.univ \ U_sep).filter fun a => tOf a = t).card :=
              Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hat⟩⟩
            exact le_min le_rfl hpos
    have hM1_eq : M₁.rank U_sep = (∑ s ∈ Z, capS s) + (U_sep.filter fun a => sOf a ∉ Z).card := by
      rw [partitionMatroid_rank]
      have hpad : ∑ s ∈ U_sep.image sOf, min (capS s) (U_sep.filter fun a => sOf a = s).card =
          ∑ s : S, min (capS s) (U_sep.filter fun a => sOf a = s).card := by
        refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
        have h0 : (U_sep.filter fun a => sOf a = s).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hEq; exact hs (Finset.mem_image.mpr ⟨a, ha, hEq⟩)
        rw [h0, Nat.min_zero]
      rw [hpad, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Z)]
      have h1 : ∑ s ∈ Finset.univ.filter (· ∈ Z), min (capS s) (U_sep.filter fun a => sOf a = s).card =
          ∑ s ∈ Z, capS s := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact Finset.sum_congr rfl fun s hs => min_eq_left (Finset.mem_filter.mp hs).2
      have h2 : ∑ s ∈ Finset.univ.filter (· ∉ Z), min (capS s) (U_sep.filter fun a => sOf a = s).card =
          (U_sep.filter fun a => sOf a ∉ Z).card := by
        have hmin : ∑ s ∈ Finset.univ.filter (· ∉ Z), min (capS s) (U_sep.filter fun a => sOf a = s).card =
            ∑ s ∈ Finset.univ.filter (· ∉ Z), (U_sep.filter fun a => sOf a = s).card :=
          Finset.sum_congr rfl fun s hs => by
            have hlt : (U_sep.filter fun a => sOf a = s).card < capS s := by
              have hn := (Finset.mem_filter.mp hs).2
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hn; omega
            exact min_eq_right (le_of_lt hlt)
        rw [hmin, Finset.card_eq_sum_card_fiberwise (f := sOf) (t := Finset.univ.filter (· ∉ Z))
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
        refine Finset.sum_congr rfl fun s hs => ?_
        congr 1; ext a; simp only [Finset.mem_filter]
        exact ⟨fun ⟨ha, heq⟩ => ⟨⟨ha, heq ▸ (Finset.mem_filter.mp hs).2⟩, heq⟩, fun ⟨⟨ha, _⟩, heq⟩ => ⟨ha, heq⟩⟩
      rw [h1, h2]
    have hcross_ge : ((Finset.univ \ Y) \ I Z).card ≤ (U_sep.filter fun a => sOf a ∉ Z).card := by
      have hsub : (Finset.univ \ Y) \ I Z ⊆ (U_sep.filter fun a => sOf a ∉ Z).image tOf := by
        intro t ht
        have htY : t ∉ Y := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2
        have htIZ : t ∉ I Z := (Finset.mem_sdiff.mp ht).2
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at htIZ
        obtain ⟨a, hat, hasZ⟩ := htIZ
        have haU : a ∈ U_sep := by
          by_contra hnot
          exact htY (Finset.mem_image.mpr ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩, hat⟩)
        exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haU, hasZ⟩, hat⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    have hZ_sum : ∑ s ∈ Z, capS s = Z.card + (Bs ∩ Z).card := by
      calc ∑ s ∈ Z, capS s = ∑ s ∈ Z, (1 + if s ∈ Bs then 1 else 0) :=
            Finset.sum_congr rfl fun s _ => by by_cases h : s ∈ Bs <;> simp [capS, h]
        _ = Z.card + (Bs ∩ Z).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
            rw [show Z.filter (· ∈ Bs) = Bs ∩ Z by ext s; simp [and_comm]]
    have hT_split : Fintype.card T ≤ Y.card + ((Finset.univ \ Y) \ I Z).card + (I Z).card := by
      have h1 : Fintype.card T = Y.card + (Finset.univ \ Y).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have := Finset.card_le_univ Y; omega
      have h2 : (Finset.univ \ Y).card ≤ ((Finset.univ \ Y) \ I Z).card + (I Z).card := by
        have hsub : Finset.univ \ Y ⊆ ((Finset.univ \ Y) \ I Z) ∪ I Z := fun t ht => by
          by_cases h : t ∈ I Z; exact Finset.mem_union_right _ h; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, h⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hIZ_le : (I Z).card ≤ Z.card + (Bs ∩ Z).card := by
      by_cases hZ0 : Z = ∅
      · rw [hZ0]
        have hI0 : I ∅ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [ht3 t]; omega : 0 < (Finset.univ.filter fun a : A => tOf a = t).card)
          exact Finset.notMem_empty _ ((Finset.mem_filter.mp ht).2 a (Finset.mem_filter.mp ha).2)
        rw [hI0]; simp
      · by_cases hZu : Z = Finset.univ
        · rw [hZu]
          have h1 : (I Finset.univ).card ≤ Fintype.card T := Finset.card_le_univ _
          rw [Finset.card_univ, Finset.inter_univ, hBs_card]; omega
        · have hZC : Z ∈ 𝒞 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hZ0, hZu⟩
          have hpZ := hBs_p Z hZC
          dsimp only [p] at hpZ; omega
    rw [hM1_eq, hZ_sum]; omega
  have hJ0_le_T : J₀.card ≤ Fintype.card T := by
    calc J₀.card = ∑ t : T, (J₀.filter fun a => tOf a = t).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := tOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      _ ≤ ∑ _t : T, 1 := Finset.sum_le_sum fun t _ => hJ0_M2 t
      _ = Fintype.card T := by simp
  have hJ0_card : J₀.card = Fintype.card T := le_antisymm hJ0_le_T (hT_le_sep.trans (le_of_eq hJ0_eq.symm))
  have hJ0_t : ∀ t : T, (J₀.filter fun a => tOf a = t).card = 1 := by
    have hsum : ∑ t : T, (J₀.filter fun a => tOf a = t).card = ∑ _t : T, 1 := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := tOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), hJ0_card]; simp
    intro t; by_contra hne
    have hlt : (J₀.filter fun a => tOf a = t).card < 1 := lt_of_le_of_ne (hJ0_M2 t) hne
    have hsum_lt := Finset.sum_lt_sum (fun x _ => hJ0_M2 x) ⟨t, Finset.mem_univ t, hlt⟩
    omega
  have hJ0_s : ∀ s : S, (J₀.filter fun a => sOf a = s).card = capS s := by
    have hsum : ∑ s : S, (J₀.filter fun a => sOf a = s).card = ∑ s : S, capS s := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := sOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), hJ0_card, hcapS_sum]
    intro s; by_contra hne
    have hlt : (J₀.filter fun a => sOf a = s).card < capS s := lt_of_le_of_ne (hJ0_M1 s) hne
    have hsum_lt := Finset.sum_lt_sum (fun x _ => hJ0_M1 x) ⟨s, Finset.mem_univ s, hlt⟩
    omega
  -- Helper: any basis `B'` of `M` satisfies `1 ≤ |X| + |B' ∩ X| - |Y|` on every dicut shore `U`!
  have hshore_hit : ∀ (B' : Finset S), B'.card = r → (∀ X ∈ 𝒞, p X ≤ ((B' ∩ X).card : ℤ)) →
      ∀ (U : Finset (S ⊕ T)), IsDicutShore D U →
        let X : Finset S := Finset.univ.filter fun s => Sum.inl s ∈ U
        let Y : Finset T := Finset.univ.filter fun t => Sum.inr t ∈ U
        (1 : ℤ) ≤ (X.card : ℤ) + ((B' ∩ X).card : ℤ) - (Y.card : ℤ) := by
    intro B' hB'c hB'p U hU X Y
    have hY_sub : Y ⊆ I X := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a hat => by
      by_contra hsX
      have hin : a ∈ inArcs D U := mem_inArcs.mpr ⟨fun h => hsX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩),
        by dsimp only [D]; rw [hat]; exact (Finset.mem_filter.mp ht).2⟩
      rw [hU.2.2] at hin; exact Finset.notMem_empty a hin⟩
    have hYle : Y.card ≤ (I X).card := Finset.card_le_card hY_sub
    by_cases hX0 : X = ∅
    · exfalso
      have hI0 : I X = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [ht3 t]; omega : 0 < (Finset.univ.filter fun a : A => tOf a = t).card)
        exact Finset.notMem_empty _ (hX0 ▸ (Finset.mem_filter.mp ht).2 a (Finset.mem_filter.mp ha).2)
      have hY0 : Y = ∅ := Finset.subset_empty.mp (hI0 ▸ hY_sub)
      obtain ⟨v, hv⟩ := hU.1
      cases v with
      | inl s => exact Finset.notMem_empty s (hX0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      | inr t => exact Finset.notMem_empty t (hY0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    · by_cases hXu : X = Finset.univ
      · have hYne : Y ≠ Finset.univ := fun hYu => hU.2.1 (by
          ext v; simp only [Finset.mem_univ, iff_true]
          cases v with
          | inl s => exact (Finset.mem_filter.mp (show s ∈ X by rw [hXu]; exact Finset.mem_univ s)).2
          | inr t => exact (Finset.mem_filter.mp (show t ∈ Y by rw [hYu]; exact Finset.mem_univ t)).2)
        obtain ⟨t₀, ht₀⟩ := exists_not_mem_of_ne_univ hYne
        have hYlt : Y.card < Fintype.card T := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hYne⟩) |> fun h => by simpa [Finset.card_univ] using h
        rw [hXu, Finset.card_univ, Finset.inter_univ, hB'c]; omega
      · have hXC : X ∈ 𝒞 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hX0, hXu⟩
        have hpX := hB'p X hXC
        dsimp only [p] at hpX; omega
  -- `J₀` is a dijoin of `D`!
  have hJ0_dij : IsDijoin D J₀ := fun U hU => by
    let X : Finset S := Finset.univ.filter fun s => Sum.inl s ∈ U
    let Y : Finset T := Finset.univ.filter fun t => Sum.inr t ∈ U
    have hge1 := hshore_hit Bs hBs_card hBs_p U hU
    have hcut_card : ((J₀ ∩ dicut D U).card : ℤ) = (X.card : ℤ) + ((Bs ∩ X).card : ℤ) - (Y.card : ℤ) := by
      let J_in : Finset A := J₀.filter fun a => Sum.inr (tOf a) ∈ U
      have hJin_src : ∀ a ∈ J_in, Sum.inl (sOf a) ∈ U := fun a ha => by
        by_contra hs
        have hin : a ∈ inArcs D U := mem_inArcs.mpr ⟨hs, (Finset.mem_filter.mp ha).2⟩
        rw [hU.2.2] at hin; exact Finset.notMem_empty a hin
      have hdisj : Disjoint J_in (J₀ ∩ dicut D U) := Finset.disjoint_left.mpr fun a h1 h2 =>
        (mem_outArcs.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_filter.mp h1).2
      have hunion : J_in ∪ (J₀ ∩ dicut D U) = J₀.filter fun a => sOf a ∈ X := by
        ext a; simp only [J_in, X, Finset.mem_union, Finset.mem_inter, mem_outArcs, Finset.mem_filter,
          Finset.mem_univ, true_and, D]
        constructor
        · rintro (⟨hJ, ht⟩ | ⟨hJ, hs, _⟩)
          · exact ⟨hJ, hJin_src a (Finset.mem_filter.mpr ⟨hJ, ht⟩)⟩
          · exact ⟨hJ, hs⟩
        · rintro ⟨hJ, hs⟩
          by_cases ht : Sum.inr (tOf a) ∈ U
          · exact Or.inl ⟨hJ, ht⟩
          · exact Or.inr ⟨hJ, hs, ht⟩
      have hsrc : (J₀.filter fun a => sOf a ∈ X).card = X.card + (Bs ∩ X).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := sOf) (s := J₀.filter fun a => sOf a ∈ X) (t := X)
          (fun a ha => (Finset.mem_filter.mp ha).2)]
        calc ∑ s ∈ X, ((J₀.filter fun a => sOf a ∈ X).filter fun a => sOf a = s).card
            = ∑ s ∈ X, (J₀.filter fun a => sOf a = s).card := Finset.sum_congr rfl fun s hs => by
                congr 1; ext a; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hs⟩, h.2⟩⟩
          _ = ∑ s ∈ X, (1 + if s ∈ Bs then 1 else 0) := Finset.sum_congr rfl fun s _ => by
                rw [hJ0_s s]; by_cases h : s ∈ Bs <;> simp [capS, h]
          _ = X.card + (Bs ∩ X).card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole, Nat.cast_id]
                rw [show X.filter (· ∈ Bs) = Bs ∩ X by ext s; simp [and_comm]]
      have htgt : J_in.card = Y.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := tOf) (t := Y)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)]
        calc ∑ t ∈ Y, (J_in.filter fun a => tOf a = t).card
            = ∑ t ∈ Y, (J₀.filter fun a => tOf a = t).card := Finset.sum_congr rfl fun t ht => by
                congr 1; ext a; simp only [J_in, Finset.mem_filter]
                exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ (Finset.mem_filter.mp ht).2⟩, h.2⟩⟩
          _ = ∑ _t ∈ Y, 1 := Finset.sum_congr rfl fun t _ => hJ0_t t
          _ = Y.card := by simp
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hsrc, htgt] at hsum; omega
    change (1 : ℤ) ≤ (X.card : ℤ) + ((Bs ∩ X).card : ℤ) - (Y.card : ℤ) at hge1
    exact Finset.card_pos.mp (by omega)
  -- **Step 2:** On `G := D \ J₀`, every component has even `|K ∩ (E \ Bs)|`! Pair inside components and invoke goodness!
  let A_rem := {a : A // a ∉ J₀}
  let G : MultiDigraph (S ⊕ T) A_rem :=
    ⟨fun a => Sum.inl (sOf a.1), fun a => Sum.inr (tOf a.1), fun _ h => by cases h⟩
  let R_sub : Finset {s : S // s ∈ E} := Finset.univ \ B
  let Rs : Finset S := E \ Bs
  have hRs_eq : ∀ s : S, s ∈ Rs ↔ ∃ h : s ∈ E, (⟨s, h⟩ : {v : S // v ∈ E}) ∈ R_sub := fun s => by
    simp only [Rs, R_sub, Bs, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hsE, hsB⟩; exact ⟨hsE, fun hm => hsB ⟨⟨s, hsE⟩, hm, rfl⟩⟩
    · rintro ⟨hsE, hsR⟩; exact ⟨hsE, fun ⟨a, ha, h⟩ => hsR ((show a = ⟨s, hsE⟩ from Subtype.ext h) ▸ ha)⟩
  have hG_t : ∀ t : T, (Finset.univ.filter fun a : A_rem => tOf a.1 = t).card = 2 := fun t => by
    have hbij : (Finset.univ.filter fun a : A_rem => tOf a.1 = t).card =
        ((Finset.univ.filter fun a : A => tOf a = t) \ (J₀.filter fun a => tOf a = t)).card :=
      Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩,
          fun hm => a.2 (Finset.mem_filter.mp hm).1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, fun hJ => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨hJ, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2⟩)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2⟩, rfl⟩)
    rw [hbij, Finset.card_sdiff_of_subset (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩),
        ht3 t, hJ0_t t]
  have hG_s : ∀ s : S, (Finset.univ.filter fun a : A_rem => sOf a.1 = s).card = 2 + if s ∈ Rs then 1 else 0 := fun s => by
    have hbij : (Finset.univ.filter fun a : A_rem => sOf a.1 = s).card =
        ((Finset.univ.filter fun a : A => sOf a = s) \ (J₀.filter fun a => sOf a = s)).card :=
      Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩,
          fun hm => a.2 (Finset.mem_filter.mp hm).1⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun a ha => ⟨⟨a, fun hJ => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨hJ, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2⟩)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2⟩, rfl⟩)
    rw [hbij, Finset.card_sdiff_of_subset (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩),
        hdegS s, hJ0_s s]
    by_cases hsE : s ∈ E <;> by_cases hsB : s ∈ Bs
    · simp [Rs, capS, hsE, hsB]
    · simp [Rs, capS, hsE, hsB]
    · exact absurd (hBs_subE hsB) hsE
    · simp [Rs, capS, hsE, hsB]
  have hcomp_bal : ∀ K ∈ undirComps G Finset.univ,
      let Ks : Finset S := Finset.univ.filter fun s => Sum.inl s ∈ K
      let Kt : Finset T := Finset.univ.filter fun t => Sum.inr t ∈ K
      2 * Kt.card = 2 * Ks.card + (Rs ∩ Ks).card := fun K hK => by
    intro Ks Kt
    have hclosed : ∀ a : A_rem, sOf a.1 ∈ Ks ↔ tOf a.1 ∈ Kt := fun a => by
      rcases Finset.mem_image.mp hK with ⟨v₀, _, rfl⟩
      simp only [Ks, Kt, Finset.mem_filter, Finset.mem_univ, true_and, mem_undirComp]
      exact ⟨fun h => h.trans (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, Or.inl ⟨rfl, rfl⟩⟩),
             fun h => h.trans (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, Or.inr ⟨rfl, rfl⟩⟩)⟩
    have heqA : (Finset.univ.filter fun a : A_rem => sOf a.1 ∈ Ks) =
        (Finset.univ.filter fun a : A_rem => tOf a.1 ∈ Kt) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hclosed a
    have hL : (Finset.univ.filter fun a : A_rem => tOf a.1 ∈ Kt).card = 2 * Kt.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a : A_rem => tOf a.1) (s := Finset.univ.filter fun a : A_rem => tOf a.1 ∈ Kt) (t := Kt)
        (fun a ha => (Finset.mem_filter.mp ha).2)]
      calc ∑ t ∈ Kt, ((Finset.univ.filter fun a : A_rem => tOf a.1 ∈ Kt).filter fun a => tOf a.1 = t).card
          = ∑ t ∈ Kt, (Finset.univ.filter fun a : A_rem => tOf a.1 = t).card := Finset.sum_congr rfl fun t ht => by
              congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ ht, h⟩⟩
        _ = ∑ _t ∈ Kt, 2 := Finset.sum_congr rfl fun t _ => hG_t t
        _ = 2 * Kt.card := by simp [mul_comm]
    have hR : (Finset.univ.filter fun a : A_rem => sOf a.1 ∈ Ks).card = 2 * Ks.card + (Rs ∩ Ks).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun a : A_rem => sOf a.1) (s := Finset.univ.filter fun a : A_rem => sOf a.1 ∈ Ks) (t := Ks)
        (fun a ha => (Finset.mem_filter.mp ha).2)]
      calc ∑ s ∈ Ks, ((Finset.univ.filter fun a : A_rem => sOf a.1 ∈ Ks).filter fun a => sOf a.1 = s).card
          = ∑ s ∈ Ks, (Finset.univ.filter fun a : A_rem => sOf a.1 = s).card := Finset.sum_congr rfl fun s hs => by
              congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hs, h⟩⟩
        _ = ∑ s ∈ Ks, (2 + if s ∈ Rs then 1 else 0) := Finset.sum_congr rfl fun s _ => hG_s s
        _ = 2 * Ks.card + (Rs ∩ Ks).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_boole, Nat.cast_id]
              rw [show Ks.filter (· ∈ Rs) = Rs ∩ Ks by ext s; simp [and_comm]]
    rw [← hL, ← heqA, hR]
  -- Build a component-preserving `PerfectPairing` on `{a : {s // s ∈ E} // a ∈ R_sub}`!
  let compOfR : {a : {s : S // s ∈ E} // a ∈ R_sub} → Finset (S ⊕ T) :=
    fun x => undirComp G Finset.univ (Sum.inl x.1.1)
  have hevenR : ∀ K : Finset (S ⊕ T), (Finset.univ.filter fun x => compOfR x = K).card % 2 = 0 := fun K => by
    by_cases hK : K ∈ undirComps G Finset.univ
    · have hbij : (Finset.univ.filter fun x => compOfR x = K).card =
          (Rs ∩ (Finset.univ.filter fun s => Sum.inl s ∈ K)).card := by
        refine Finset.card_bij (fun x _ => x.1.1)
          (fun x hx => ?_) (fun _ _ _ _ h => Subtype.ext (Subtype.ext h)) (fun s hs => ?_)
        · have hEq : undirComp G Finset.univ (Sum.inl x.1.1) = K := (Finset.mem_filter.mp hx).2
          exact Finset.mem_inter.mpr ⟨(hRs_eq x.1.1).mpr ⟨x.1.2, x.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq ▸ self_mem_undirComp G _ _⟩⟩
        · obtain ⟨hsE, hsR⟩ := (hRs_eq s).mp (Finset.mem_inter.mp hs).1
          have hsK : Sum.inl s ∈ K := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
          rcases Finset.mem_image.mp hK with ⟨v₀, _, rfl⟩
          exact ⟨⟨⟨s, hsE⟩, hsR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (undirComp_eq_of_reach (mem_undirComp.mp hsK)).symm⟩, rfl⟩
      rw [hbij]; have hbal := hcomp_bal K hK; omega
    · have h0 : (Finset.univ.filter fun x => compOfR x = K) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        exact hK ((Finset.mem_filter.mp hx).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [h0]; simp
  obtain ⟨P, hP_comp⟩ := exists_perfectPairing_of_even_fibers compOfR hevenR
  obtain ⟨Q₁, Q₂, hQ1_bas, hQ2_bas, hQ12_disj, hQ12_un, hQ12_sep⟩ := hR_good.2 P
  -- Lift `Q₁, Q₂` to bases `Q₁s, Q₂s ⊆ Rs` of `M`!
  have hMR_rk : (matroidRestrict M R_sub).rank Finset.univ = r := by
    have hcardR : Fintype.card {a : {s : S // s ∈ E} // a ∈ R_sub} = 2 * r := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_coe, hE_card, hBc]; omega
    have h1 : Fintype.card {a : {s : S // s ∈ E} // a ∈ R_sub} = 2 * (matroidRestrict M R_sub).rank Finset.univ := hR_good.1
    omega
  have hQ_to_M : ∀ (Q : Finset {a : {s : S // s ∈ E} // a ∈ R_sub}),
      (matroidRestrict M R_sub).IsBasis Q Finset.univ →
      let Qs : Finset S := Q.image fun x => x.1.1
      Qs.card = r ∧ ∀ X ∈ 𝒞, p X ≤ ((Qs ∩ X).card : ℤ) := fun Q hQ => by
    have hQc : Q.card = r := (((matroidRestrict M R_sub).isBasis_iff_card_eq_rank hQ.1 hQ.2.1).mp hQ).trans hMR_rk
    have hQ_ind : M.Indep (Q.image Subtype.val) := hQ.2.1
    have hQ_bas : M.IsBasis (Q.image Subtype.val) Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hQ_ind).mpr
        (by rw [Finset.card_image_of_injective _ Subtype.val_injective, hQc, hM_rk])
    have ⟨_, hQp⟩ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp E r _ (Q.image Subtype.val)).mp hQ_bas
    have hinj : Function.Injective (fun x : {a : {s : S // s ∈ E} // a ∈ R_sub} => x.1.1) :=
      fun _ _ h => Subtype.ext (Subtype.ext h)
    refine ⟨(Finset.card_image_of_injective _ hinj).trans hQc, fun X hX => ?_⟩
    have hbij : ((Q.image Subtype.val).filter fun a => a.1 ∈ X).card = ((Q.image fun x => x.1.1) ∩ X).card :=
      Finset.card_bij (fun a _ => a.1)
        (fun a ha => by
          rcases Finset.mem_image.mp (Finset.mem_filter.mp ha).1 with ⟨x, hx, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => by
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hs).1 with ⟨x, hx, rfl⟩
          exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hx, (Finset.mem_inter.mp hs).2⟩, rfl⟩)
    rw [← hbij]; exact hQp X hX
  let Q₁s : Finset S := Q₁.image fun x => x.1.1
  let Q₂s : Finset S := Q₂.image fun x => x.1.1
  obtain ⟨hQ1s_c, hQ1s_p⟩ := hQ_to_M Q₁ hQ1_bas
  obtain ⟨hQ2s_c, hQ2s_p⟩ := hQ_to_M Q₂ hQ2_bas
  have hQ12_s_disj : Disjoint Q₁s Q₂s :=
    disjoint_image_of_inj (fun _ _ h => Subtype.ext (Subtype.ext h)) hQ12_disj
  have hQ12_s_un : Q₁s ∪ Q₂s = Rs := by
    ext s; simp only [Q₁s, Q₂s, Finset.mem_union, Finset.mem_image, hRs_eq]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact ⟨x.1.2, x.2⟩
    · rintro ⟨hsE, hsR⟩
      rcases Finset.mem_union.mp (hQ12_un ▸ Finset.mem_univ (⟨⟨s, hsE⟩, hsR⟩ : {a : {v : S // v ∈ E} // a ∈ R_sub})) with h1 | h2
      · exact Or.inl ⟨⟨⟨s, hsE⟩, hsR⟩, h1, rfl⟩
      · exact Or.inr ⟨⟨⟨s, hsE⟩, hsR⟩, h2, rfl⟩
  -- **Step 3:** Route `demand` on `G = D \ J₀` using `exists_signed_int_flow_of_comp_sum_zero`!
  let demand : S ⊕ T → ℤ := fun v => match v with
    | Sum.inl s => 1 + if s ∈ Q₁s then 1 else 0
    | Sum.inr _ => -1
  have hd_zero : ∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, demand v = 0 := fun K hK => by
    let Ks : Finset S := Finset.univ.filter fun s => Sum.inl s ∈ K
    let Kt : Finset T := Finset.univ.filter fun t => Sum.inr t ∈ K
    have hQ1_eq_Q2 : (Q₁s ∩ Ks).card = (Q₂s ∩ Ks).card := by
      -- `P.mate` bijects `{x ∈ Q₁ | compOfR x = K}` with `{x ∈ Q₂ | compOfR x = K}`!
      have hfib_gen : ∀ (Q : Finset {a : {s : S // s ∈ E} // a ∈ R_sub}),
          ((Q.image fun x => x.1.1) ∩ Ks).card = (Q.filter fun x => compOfR x = K).card := fun Q => by
        symm
        refine Finset.card_bij (fun x _ => x.1.1)
          (fun x hx => Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ self_mem_undirComp G _ _⟩⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
          (fun s hs => by
            rcases Finset.mem_image.mp (Finset.mem_inter.mp hs).1 with ⟨x, hx, rfl⟩
            have hsK : Sum.inl x.1.1 ∈ K := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
            rcases Finset.mem_image.mp hK with ⟨v₀, _, rfl⟩
            exact ⟨x, Finset.mem_filter.mpr ⟨hx, (undirComp_eq_of_reach (mem_undirComp.mp hsK)).symm⟩, rfl⟩)
      rw [hfib_gen Q₁, hfib_gen Q₂]
      refine Finset.card_bij (fun x _ => P.mate x)
        (fun x hx => Finset.mem_filter.mpr ⟨(hQ12_sep x).mp (Finset.mem_filter.mp hx).1,
          (hP_comp x).trans (Finset.mem_filter.mp hx).2⟩)
        (fun x y _ _ h => by have := congrArg P.mate h; rwa [P.invol, P.invol] at this)
        (fun y hy => ⟨P.mate y, Finset.mem_filter.mpr ⟨(hQ12_sep (P.mate y)).mpr (by rw [P.invol]; exact (Finset.mem_filter.mp hy).1),
          (hP_comp y).trans (Finset.mem_filter.mp hy).2⟩, P.invol y⟩)
    have hsplitR : (Q₁s ∩ Ks).card + (Q₂s ∩ Ks).card = (Rs ∩ Ks).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun s h1 h2 =>
        Finset.disjoint_left.mp hQ12_s_disj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1),
        ← Finset.union_inter_distrib_right, hQ12_s_un]
    have hK_eq : K = Ks.image Sum.inl ∪ Kt.image Sum.inr := by
      ext v; simp only [Ks, Kt, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      cases v with
      | inl s => exact ⟨fun h => Or.inl ⟨s, h, rfl⟩, fun h => h.elim (fun ⟨_, hs, he⟩ => Sum.inl.inj he ▸ hs) (fun ⟨_, _, he⟩ => by cases he)⟩
      | inr t => exact ⟨fun h => Or.inr ⟨t, h, rfl⟩, fun h => h.elim (fun ⟨_, _, he⟩ => by cases he) (fun ⟨_, ht, he⟩ => Sum.inr.inj he ▸ ht)⟩
    have hdisjK : Disjoint (Ks.image Sum.inl) (Kt.image Sum.inr) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
    rw [hK_eq, Finset.sum_union hdisjK, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
    have hsumS : ∑ s ∈ Ks, demand (Sum.inl s) = (Ks.card : ℤ) + ((Q₁s ∩ Ks).card : ℤ) := by
      dsimp only [demand]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
      congr 1; exact_mod_cast (by congr 1; ext s; simp [and_comm] : (Ks.filter fun s => s ∈ Q₁s).card = (Q₁s ∩ Ks).card)
    have hsumT : ∑ t ∈ Kt, demand (Sum.inr t) = -(Kt.card : ℤ) := by
      dsimp only [demand]; simp
    have hbal := hcomp_bal K hK
    change 2 * Kt.card = 2 * Ks.card + (Rs ∩ Ks).card at hbal
    rw [hsumS, hsumT]; omega
  obtain ⟨y, hy⟩ := exists_signed_int_flow_of_comp_sum_zero G demand hd_zero
  let J₁ : Finset A := (Finset.univ.filter fun a : A_rem => 1 ≤ y a).image Subtype.val
  let J₂ : Finset A := (Finset.univ.filter fun a : A_rem => y a ≤ 0).image Subtype.val
  have h12_dij : IsDijoin D J₁ ∧ IsDijoin D J₂ := by
    have hshore_y : ∀ U : Finset (S ⊕ T), IsDicutShore D U →
        let X : Finset S := Finset.univ.filter fun s => Sum.inl s ∈ U
        let Y : Finset T := Finset.univ.filter fun t => Sum.inr t ∈ U
        (∑ a ∈ outArcs G U, y a) = (X.card : ℤ) + ((Q₁s ∩ X).card : ℤ) - (Y.card : ℤ) ∧
        (outArcs G U).card = 2 * X.card + (Rs ∩ X).card - 2 * Y.card ∧
        2 * Y.card ≤ 2 * X.card + (Rs ∩ X).card := by
      intro U hU X Y
      have hG_closed : IsClosedShore G U := by
        rw [IsClosedShore, Finset.eq_empty_iff_forall_notMem]; intro a ha
        have hin : a.1 ∈ inArcs D U := mem_inArcs.mpr (mem_inArcs (D := G).mp ha)
        rw [hU.2.2] at hin; exact Finset.notMem_empty a.1 hin
      have hU_eq : U = X.image Sum.inl ∪ Y.image Sum.inr := by
        ext v; simp only [X, Y, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        cases v with
        | inl s => exact ⟨fun h => Or.inl ⟨s, h, rfl⟩, fun h => h.elim (fun ⟨_, hs, he⟩ => Sum.inl.inj he ▸ hs) (fun ⟨_, _, he⟩ => by cases he)⟩
        | inr t => exact ⟨fun h => Or.inr ⟨t, h, rfl⟩, fun h => h.elim (fun ⟨_, _, he⟩ => by cases he) (fun ⟨_, ht, he⟩ => Sum.inr.inj he ▸ ht)⟩
      have hdisjU : Disjoint (X.image Sum.inl) (Y.image Sum.inr) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hdiv_y : ∑ a ∈ outArcs G U, y a = ∑ v ∈ U, demand v := by
        rw [← sum_div_dicutShore G y hG_closed]; exact Finset.sum_congr rfl fun v _ => hy v
      have hsum_d : ∑ v ∈ U, demand v = (X.card : ℤ) + ((Q₁s ∩ X).card : ℤ) - (Y.card : ℤ) := by
        rw [hU_eq, Finset.sum_union hdisjU, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
            Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        have hS : ∑ s ∈ X, demand (Sum.inl s) = (X.card : ℤ) + ((Q₁s ∩ X).card : ℤ) := by
          dsimp only [demand]; rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_boole]
          congr 1; exact_mod_cast (by congr 1; ext s; simp [and_comm] : (X.filter fun s => s ∈ Q₁s).card = (Q₁s ∩ X).card)
        have hT : ∑ t ∈ Y, demand (Sum.inr t) = -(Y.card : ℤ) := by dsimp only [demand]; simp
        rw [hS, hT]; omega
      have hdiv_1 : ((outArcs G U).card : ℤ) = ∑ v ∈ U, div G (fun _ => (1 : ℤ)) v := by
        have := sum_div_dicutShore G (fun _ => (1 : ℤ)) hG_closed; simpa using this.symm
      have hsum_1 : ∑ v ∈ U, div G (fun _ => (1 : ℤ)) v =
          2 * (X.card : ℤ) + ((Rs ∩ X).card : ℤ) - 2 * (Y.card : ℤ) := by
        rw [hU_eq, Finset.sum_union hdisjU, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
            Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
        have hS : ∑ s ∈ X, div G (fun _ => (1 : ℤ)) (Sum.inl s) = 2 * (X.card : ℤ) + ((Rs ∩ X).card : ℤ) := by
          have hterm : ∀ s : S, div G (fun _ => (1 : ℤ)) (Sum.inl s) = 2 + if s ∈ Rs then (1 : ℤ) else 0 := fun s => by
            rw [div, outArcs_singleton, inArcs_singleton]
            have hin0 : (Finset.univ.filter fun a : A_rem => G.tgt a = Sum.inl s) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; cases (Finset.mem_filter.mp ha).2
            have hout : (Finset.univ.filter fun a : A_rem => G.src a = Sum.inl s) =
                Finset.univ.filter fun a : A_rem => sOf a.1 = s := by
              ext a; simp [G]
            rw [hin0, hout, Finset.sum_empty, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have := hG_s s; by_cases h : s ∈ Rs <;> simp [h] at this ⊢ <;> omega
          rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm,
              Finset.sum_boole]
          congr 1; exact_mod_cast (by congr 1; ext s; simp [and_comm] : (X.filter fun s => s ∈ Rs).card = (Rs ∩ X).card)
        have hT : ∑ t ∈ Y, div G (fun _ => (1 : ℤ)) (Sum.inr t) = -2 * (Y.card : ℤ) := by
          have hterm : ∀ t : T, div G (fun _ => (1 : ℤ)) (Sum.inr t) = -2 := fun t => by
            rw [div, outArcs_singleton, inArcs_singleton]
            have hout0 : (Finset.univ.filter fun a : A_rem => G.src a = Sum.inr t) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; cases (Finset.mem_filter.mp ha).2
            have hin : (Finset.univ.filter fun a : A_rem => G.tgt a = Sum.inr t) =
                Finset.univ.filter fun a : A_rem => tOf a.1 = t := by
              ext a; simp [G]
            rw [hout0, hin, Finset.sum_empty, zero_sub, Finset.sum_const, nsmul_eq_mul, mul_one, hG_t t]; rfl
          rw [Finset.sum_congr rfl fun t _ => hterm t]; simp; ring
        rw [hS, hT]; omega
      exact ⟨hdiv_y.trans hsum_d, by omega, by omega⟩
    constructor
    · intro U hU
      obtain ⟨hsy, _, _⟩ := hshore_y U hU
      have hge1 := hshore_hit Q₁s hQ1s_c hQ1s_p U hU
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hle0 : ∀ a ∈ outArcs G U, y a ≤ 0 := fun a ha => by
        by_contra hgt; push Not at hgt
        have hm : a.1 ∈ J₁ ∩ dicut D U := Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), mem_outArcs.mpr (mem_outArcs (D := G).mp ha)⟩
        rw [hemp] at hm; exact Finset.notMem_empty a.1 hm
      have hsum_le : ∑ a ∈ outArcs G U, y a ≤ 0 := by simpa using Finset.sum_le_sum hle0
      dsimp only at hsy hge1; omega
    · intro U hU
      obtain ⟨hsy, hcardG, h2le⟩ := hshore_y U hU
      have hge1 := hshore_hit Q₂s hQ2s_c hQ2s_p U hU
      let X : Finset S := Finset.univ.filter fun s => Sum.inl s ∈ U
      have hspX : (Q₁s ∩ X).card + (Q₂s ∩ X).card = (Rs ∩ X).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun s h1 h2 =>
          Finset.disjoint_left.mp hQ12_s_disj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1),
          ← Finset.union_inter_distrib_right, hQ12_s_un]
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hge1_a : ∀ a ∈ outArcs G U, (1 : ℤ) ≤ y a := fun a ha => by
        by_contra hlt; push Not at hlt
        have hm : a.1 ∈ J₂ ∩ dicut D U := Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), mem_outArcs.mpr (mem_outArcs (D := G).mp ha)⟩
        rw [hemp] at hm; exact Finset.notMem_empty a.1 hm
      have hsum_ge : ((outArcs G U).card : ℤ) ≤ ∑ a ∈ outArcs G U, y a := by
        simpa using Finset.sum_le_sum hge1_a
      dsimp only [X] at hspX; dsimp only at hsy hcardG h2le hge1; omega
  refine ⟨J₀, J₁, J₂,
    Finset.disjoint_left.mpr fun a h0 h1 => by rcases Finset.mem_image.mp h1 with ⟨x, _, rfl⟩; exact x.2 h0,
    Finset.disjoint_left.mpr fun a h0 h2 => by rcases Finset.mem_image.mp h2 with ⟨x, _, rfl⟩; exact x.2 h0,
    Finset.disjoint_left.mpr fun a h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨x₁, hx1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨x₂, hx2, hx12⟩
      have heq : x₁ = x₂ := Subtype.ext hx12.symm; subst heq
      have := (Finset.mem_filter.mp hx1).2; have := (Finset.mem_filter.mp hx2).2; omega,
    ?_, hJ0_dij, h12_dij.1, h12_dij.2⟩
  ext a; simp only [J₁, J₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  by_cases h0 : a ∈ J₀
  · exact Or.inl (Or.inl h0)
  · by_cases hy1 : 1 ≤ y ⟨a, h0⟩
    · exact Or.inl (Or.inr ⟨⟨a, h0⟩, hy1, rfl⟩)
    · exact Or.inr ⟨⟨a, h0⟩, by omega, rfl⟩

/-- Undirected reachability in `D - v₀` (avoiding vertex `v₀`). -/
private def UndirReachWithout {V A : Type*} (D : MultiDigraph V A) (v₀ : V) : V → V → Prop :=
  Relation.ReflTransGen fun u w =>
    u ≠ v₀ ∧ w ≠ v₀ ∧ ∃ a : A, (D.src a = u ∧ D.tgt a = w) ∨ (D.src a = w ∧ D.tgt a = u)

private lemma undirReachWithout_symm {V A : Type*} {D : MultiDigraph V A} {v₀ u w : V}
    (h : UndirReachWithout D v₀ u w) : UndirReachWithout D v₀ w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    exact (Relation.ReflTransGen.single ⟨hs.2.1, hs.1, by rcases hs.2.2 with ⟨a, h1 | h2⟩; exact ⟨a, Or.inr h1⟩; exact ⟨a, Or.inl h2⟩⟩).trans ih

/-- **Paper 5 Lemma 5.1 (Residue-Preserving Sink-Regular Lift and Strong-Flip Projection):**
Every 2-vertex-connected loopless digraph `D` (`|V| ≥ 2`) with `τ_dc(D) ≥ 3` and `ρ(3, D, 1) ≤ 4`
admits three pairwise arc-disjoint strong flips (`HasThreeStrongFlips D`). -/
private theorem residue_preserving_lift_strong_flips {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hV2 : 2 ≤ Fintype.card V)
    (h2conn : ∀ v₀ u w : V, u ≠ v₀ → w ≠ v₀ → UndirReachWithout D v₀ u w)
    (htau3 : ∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card)
    (hrho : rho 3 D (fun _ => 1) ≤ 4) :
    HasThreeStrongFlips D := by
  have hcut3 : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      3 ≤ (outArcs D X).card + 2 * (inArcs D X).card := fun X hXne hXnu => by
    by_cases hin : inArcs D X = ∅
    · have := htau3 X ⟨hXne, hXnu, hin⟩; change 3 ≤ (outArcs D X).card at this; omega
    · by_cases hout : outArcs D X = ∅
      · have hXc_ne : Xᶜ.Nonempty := by obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hXnu; exact ⟨v, Finset.mem_compl.mpr hv⟩
        have hXc_nu : Xᶜ ≠ Finset.univ := fun h => by obtain ⟨v, hv⟩ := hXne; exact Finset.mem_compl.mp (h ▸ Finset.mem_univ v) hv
        have hXc_in : inArcs D Xᶜ = ∅ := by rw [← outArcs_eq_inArcs_compl]; exact hout
        have := htau3 Xᶜ ⟨hXc_ne, hXc_nu, hXc_in⟩
        rw [show dicut D Xᶜ = inArcs D X from (inArcs_eq_outArcs_compl D X).symm] at this; omega
      · have h1 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hout)
        have h2 := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hin); omega
  let dv : V → ℕ := fun v => (outArcs D {v}).card + 2 * (inArcs D {v}).card
  have hdv_ge3 : ∀ v : V, 3 ≤ dv v := fun v =>
    hcut3 {v} (Finset.singleton_nonempty v) (fun h => by
      have : Fintype.card V = 1 := by rw [← Finset.card_univ, ← h, Finset.card_singleton]
      omega)
  have hdv_mod : ∀ v : V, dv v % 3 = (capDiv D (fun _ => 1) v % (3 : ℤ)).toNat := fun v => by
    have hdiv : capDiv D (fun _ => 1) v = ((outArcs D {v}).card : ℤ) - ((inArcs D {v}).card : ℤ) := by
      simp [capDiv, div]
    have hZ : (dv v : ℤ) = capDiv D (fun _ => 1) v + 3 * ((inArcs D {v}).card : ℤ) := by
      dsimp only [dv]; omega
    have hmod : (dv v : ℤ) % 3 = capDiv D (fun _ => 1) v % 3 := by rw [hZ]; omega
    omega
  let av : V → ℕ := fun v => dv v % 3
  let qv : V → ℕ := fun v => (dv v - av v) / 3
  have hdv_eq : ∀ v : V, dv v = av v + 3 * qv v := fun v => by dsimp only [av, qv]; omega
  -- Explicit incidence type at vertex `v` bijecting to `Fin (dv v)`.
  let Inc : V → Type _ := fun v => {a : A // D.src a = v} ⊕ ({a : A // D.tgt a = v} × Fin 2)
  have hInc_card : ∀ v : V, Fintype.card (Inc v) = dv v := fun v => by
    dsimp only [Inc, dv]
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, outArcs_singleton, inArcs_singleton,
        Fintype.card_subtype, Fintype.card_subtype, mul_comm]
  let portOf : ∀ v : V, Inc v ≃ Fin (dv v) := fun v => Fintype.equivFinOfCardEq (hInc_card v)
  -- Lifted bipartite graph `Dhat = (S ⊕ T, Ahat)`:
  let S := (Σ v : V, Fin (dv v)) ⊕ (Σ v : V, Fin (qv v))
  let T := A ⊕ (Σ v : V, Fin (dv v))
  let Ahat := A ⊕ (A × Fin 2) ⊕ (Σ v : V, Fin (dv v)) ⊕ (Σ v : V, Fin (dv v)) ⊕ (Σ v : V, Fin (dv v))
  let sOf : Ahat → S
    | Sum.inl e => Sum.inl ⟨D.src e, portOf (D.src e) (Sum.inl ⟨e, rfl⟩)⟩
    | Sum.inr (Sum.inl (e, b)) => Sum.inl ⟨D.tgt e, portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, b))⟩
    | Sum.inr (Sum.inr (Sum.inl ⟨v, i⟩)) => Sum.inl ⟨v, i⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, i⟩))) =>
        Sum.inl ⟨v, ⟨(i.val + 1) % dv v, Nat.mod_lt _ (by have := hdv_ge3 v; omega)⟩⟩
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩))) =>
        if i.val < av v then Sum.inl ⟨v, i⟩
        else Sum.inr ⟨v, ⟨(i.val - av v) / 3, by have := hdv_ge3 v; have := hdv_eq v; have := i.isLt; dsimp only [av, qv] at *; omega⟩⟩
  let tOf : Ahat → T
    | Sum.inl e => Sum.inl e
    | Sum.inr (Sum.inl (e, _)) => Sum.inl e
    | Sum.inr (Sum.inr (Sum.inl x)) => Sum.inr x
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl x))) => Sum.inr x
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr x))) => Sum.inr x
  let Dhat : MultiDigraph (S ⊕ T) Ahat :=
    ⟨fun a => Sum.inl (sOf a), fun a => Sum.inr (tOf a), fun _ h => by cases h⟩
  -- 1. Every sink `t : T` has in-degree exactly `3`!
  have ht3 : ∀ t : T, (Finset.univ.filter fun a : Ahat => tOf a = t).card = 3 := fun t => by
    cases t with
    | inl e =>
      have hEq : (Finset.univ.filter fun a : Ahat => tOf a = Sum.inl e) =
          {Sum.inl e, Sum.inr (Sum.inl (e, 0)), Sum.inr (Sum.inl (e, 1))} := by
        ext a; dsimp only [Ahat, T]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases a with e' | ⟨⟨e', b⟩ | ⟨x | ⟨x | x⟩⟩⟩
        · simp [tOf]
        · fin_cases b <;> simp [tOf]
        · simp [tOf]
        · simp [tOf]
        · simp [tOf]
      rw [hEq, Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (fun h => absurd (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2 (by decide))]
    | inr x =>
      have hEq : (Finset.univ.filter fun a : Ahat => tOf a = Sum.inr x) =
          {Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inr (Sum.inl x))), Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))} := by
        ext a; dsimp only [Ahat, T]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rcases a with e' | ⟨⟨e', b⟩ | ⟨x' | ⟨x' | x'⟩⟩⟩ <;> simp [tOf]
      rw [hEq, Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => (by cases Sum.inr.inj (Sum.inr.inj h)), fun h => (by cases Sum.inr.inj (Sum.inr.inj h))⟩),
          Finset.card_pair (fun h => by cases Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))]
  -- 2. Exact source out-degrees (`3` or `4`, with `4` iff port `⟨v, i⟩` has `i.val < av v`)!
  have hs_deg : ∀ s : S, (Finset.univ.filter fun a : Ahat => sOf a = s).card =
      match s with
      | Sum.inl ⟨v, i⟩ => if i.val < av v then 4 else 3
      | Sum.inr _ => 3 := fun s => by
    cases s with
    | inl p =>
      rcases p with ⟨v, i⟩
      let a_old : Ahat := match (portOf v).symm i with
        | Sum.inl ⟨e, _⟩ => Sum.inl e
        | Sum.inr (⟨e, _⟩, b) => Sum.inr (Sum.inl (e, b))
      let i_prev : Fin (dv v) := ⟨(i.val + dv v - 1) % dv v, Nat.mod_lt _ (by have := hdv_ge3 v; omega)⟩
      have hi_prev_succ : (i_prev.val + 1) % dv v = i.val := by
        have hdv := hdv_ge3 v; have hi := i.isLt; dsimp only [i_prev]
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (a := dv v - 1) (by omega),
              show dv v - 1 + 1 = dv v by omega, Nat.mod_self]
        · rw [show i.val + dv v - 1 = dv v + (i.val - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (a := i.val - 1) (by omega),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt (by omega)]
      have hsucc_eq : ∀ j : Fin (dv v), (j.val + 1) % dv v = i.val ↔ j = i_prev := fun j => by
        constructor
        · intro h; apply Fin.ext; dsimp only [i_prev]; have := hdv_ge3 v; have := i.isLt; have := j.isLt
          by_cases hlast : j.val + 1 = dv v
          · rw [hlast, Nat.mod_self] at h; rw [← h, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; rw [← h]
            rw [show j.val + 1 + dv v - 1 = dv v + j.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rintro rfl; exact hi_prev_succ
      have ha_old_inl : ∀ e : A, sOf (Sum.inl e) = Sum.inl ⟨v, i⟩ ↔ (Sum.inl e : Ahat) = a_old := fun e => by
        constructor
        · intro h
          have h1 := Sum.inl.inj h
          have hv : D.src e = v := congrArg Sigma.fst h1
          subst hv
          have hi : portOf (D.src e) (Sum.inl ⟨e, rfl⟩) = i := eq_of_heq (Sigma.mk.inj h1).2
          dsimp only [a_old]; rw [← hi, (portOf _).symm_apply_apply]
        · intro h; dsimp only [a_old] at h; cases hq : (portOf v).symm i with
          | inl x =>
            rcases x with ⟨e', he'⟩; rw [hq] at h; have heq := Sum.inl.inj h; subst heq; subst he'
            dsimp only [sOf]; congr 1; exact Sigma.ext rfl (heq_of_eq (by have := (portOf (D.src e)).apply_symm_apply i; rw [hq] at this; exact this))
          | inr x => rcases x with ⟨⟨e', he'⟩, b⟩; rw [hq] at h; cases h
      have ha_old_inr : ∀ (e : A) (b : Fin 2), sOf (Sum.inr (Sum.inl (e, b))) = Sum.inl ⟨v, i⟩ ↔ (Sum.inr (Sum.inl (e, b)) : Ahat) = a_old := fun e b => by
        constructor
        · intro h
          have h1 := Sum.inl.inj h
          have hv : D.tgt e = v := congrArg Sigma.fst h1
          subst hv
          have hi : portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, b)) = i := eq_of_heq (Sigma.mk.inj h1).2
          dsimp only [a_old]; rw [← hi, (portOf _).symm_apply_apply]
        · intro h; dsimp only [a_old] at h; cases hq : (portOf v).symm i with
          | inl x => rcases x with ⟨e', he'⟩; rw [hq] at h; cases h
          | inr x =>
            rcases x with ⟨⟨e', he'⟩, b'⟩; rw [hq] at h
            rcases Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)) with ⟨rfl, rfl⟩; subst he'
            dsimp only [sOf]; congr 1; exact Sigma.ext rfl (heq_of_eq (by have := (portOf (D.tgt e)).apply_symm_apply i; rw [hq] at this; exact this))
      have ha_old_ne : ∀ x, a_old ≠ (Sum.inr (Sum.inr x) : Ahat) := by
        dsimp only [a_old]
        cases hq : (portOf v).symm i with
        | inl y => rcases y with ⟨e, he⟩; intro x h; cases h
        | inr y => rcases y with ⟨⟨e, he⟩, b⟩; intro x h; cases Sum.inr.inj h
      dsimp only
      by_cases hlt : i.val < av v
      · rw [ite_eq_left hlt]
        have hEq : (Finset.univ.filter fun a : Ahat => sOf a = Sum.inl ⟨v, i⟩) =
            {a_old, Sum.inr (Sum.inr (Sum.inl ⟨v, i⟩)), Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, i_prev⟩))),
             Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, i⟩)))} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rcases a with e | ⟨⟨e, b⟩ | ⟨⟨v', j⟩ | ⟨⟨v', j⟩ | ⟨v', j⟩⟩⟩⟩
          · rw [ha_old_inl e]; simp
          · rw [ha_old_inr e b]; dsimp only [Ahat]; simp
          · have hne : (Sum.inr (Sum.inr (Sum.inl ⟨v', j⟩)) : Ahat) ≠ a_old := (ha_old_ne _).symm
            dsimp only [Ahat, S] at hne ⊢; simp [sOf, hne]
          · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v', j⟩))) : Ahat) ≠ a_old := (ha_old_ne _).symm
            dsimp only [Ahat, S] at hne ⊢
            simp only [sOf, Sum.inl.injEq, hne, false_or, Sum.inr.injEq, reduceCtorEq, or_false, Sigma.mk.inj_iff]
            constructor
            · rintro ⟨rfl, hj⟩; exact ⟨rfl, heq_of_eq ((hsucc_eq j).mp (congrArg Fin.val (eq_of_heq hj)))⟩
            · rintro ⟨rfl, hj⟩; exact ⟨rfl, heq_of_eq (Fin.ext ((hsucc_eq j).mpr (eq_of_heq hj)))⟩
          · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v', j⟩))) : Ahat) ≠ a_old := (ha_old_ne _).symm
            dsimp only [Ahat, S, sOf] at hne ⊢
            by_cases h' : j.val < av v'
            · simp only [h', ite_true, Sum.inl.injEq, hne, false_or, Sum.inr.injEq, reduceCtorEq]
            · simp only [h', ite_false, reduceCtorEq, false_iff, not_or]
              refine ⟨hne, by simp, by simp, fun heq => ?_⟩
              have h1 := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj heq)))
              rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hj⟩
              exact h' (eq_of_heq hj ▸ hlt)
        rw [hEq, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ha_old_ne _, ha_old_ne _, ha_old_ne _⟩),
            Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => (by cases Sum.inr.inj (Sum.inr.inj h)), fun h => (by cases Sum.inr.inj (Sum.inr.inj h))⟩),
            Finset.card_pair (fun h => by cases Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))]
      · rw [ite_eq_right hlt]
        have hEq : (Finset.univ.filter fun a : Ahat => sOf a = Sum.inl ⟨v, i⟩) =
            {a_old, Sum.inr (Sum.inr (Sum.inl ⟨v, i⟩)), Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, i_prev⟩)))} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
          rcases a with e | ⟨⟨e, b⟩ | ⟨⟨v', j⟩ | ⟨⟨v', j⟩ | ⟨v', j⟩⟩⟩⟩
          · rw [ha_old_inl e]; simp
          · rw [ha_old_inr e b]; dsimp only [Ahat]; simp
          · have hne : (Sum.inr (Sum.inr (Sum.inl ⟨v', j⟩)) : Ahat) ≠ a_old := (ha_old_ne _).symm
            dsimp only [Ahat, S] at hne ⊢; simp [sOf, hne]
          · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v', j⟩))) : Ahat) ≠ a_old := (ha_old_ne _).symm
            dsimp only [Ahat, S] at hne ⊢
            simp only [sOf, Sum.inl.injEq, hne, false_or, Sum.inr.injEq, reduceCtorEq, Sigma.mk.inj_iff]
            constructor
            · rintro ⟨rfl, hj⟩; exact ⟨rfl, heq_of_eq ((hsucc_eq j).mp (congrArg Fin.val (eq_of_heq hj)))⟩
            · rintro ⟨rfl, hj⟩; exact ⟨rfl, heq_of_eq (Fin.ext ((hsucc_eq j).mpr (eq_of_heq hj)))⟩
          · have hne : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v', j⟩))) : Ahat) ≠ a_old := (ha_old_ne _).symm
            dsimp only [Ahat, S, sOf] at hne ⊢
            by_cases h' : j.val < av v'
            · rw [ite_eq_left h']
              simp only [hne, Sum.inr.injEq, reduceCtorEq, or_self, iff_false]
              intro heq; rcases Sigma.mk.inj_iff.mp (Sum.inl.inj heq) with ⟨rfl, hj⟩; exact hlt (eq_of_heq hj ▸ h')
            · simp [h', hne]
        rw [hEq, Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨ha_old_ne _, ha_old_ne _⟩),
            Finset.card_pair (fun h => by cases Sum.inr.inj (Sum.inr.inj h))]
    | inr q =>
      rcases q with ⟨v, j⟩
      have hbd : ∀ k : Fin 3, av v + 3 * j.val + k.val < dv v := fun k => by have := hdv_eq v; have := j.isLt; have := k.isLt; omega
      let mkF : Fin 3 → Ahat := fun k => Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, ⟨av v + 3 * j.val + k.val, hbd k⟩⟩)))
      have hEq : (Finset.univ.filter fun a : Ahat => sOf a = Sum.inr ⟨v, j⟩) = {mkF 0, mkF 1, mkF 2} := by
        ext a; dsimp only [Ahat, S]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, mkF]
        rcases a with e | ⟨⟨e, b⟩ | ⟨x | ⟨x | ⟨v', i⟩⟩⟩⟩
        · simp [sOf]
        · simp [sOf]
        · simp [sOf]
        · simp [sOf]
        · dsimp only [sOf]
          by_cases hlt : i.val < av v'
          · simp only [hlt, ite_true, reduceCtorEq, false_iff, not_or]
            refine ⟨?_, ?_, ?_⟩ <;> (intro h; have h1 := Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))); rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hi⟩; have := congrArg Fin.val (eq_of_heq hi); simp at this; omega)
          · simp only [hlt, ite_false, Sum.inr.injEq, Sigma.mk.inj_iff]
            constructor
            · rintro ⟨rfl, hj⟩
              have hdiv : (i.val - av v') / 3 = j.val := congrArg Fin.val (eq_of_heq hj)
              have hrem : (i.val - av v') % 3 = 0 ∨ (i.val - av v') % 3 = 1 ∨ (i.val - av v') % 3 = 2 := by omega
              rcases hrem with hr | hr | hr
              · exact Or.inl ⟨rfl, heq_of_eq (Fin.ext (by simp; omega))⟩
              · exact Or.inr (Or.inl ⟨rfl, heq_of_eq (Fin.ext (by simp; omega))⟩)
              · exact Or.inr (Or.inr ⟨rfl, heq_of_eq (Fin.ext (by simp; omega))⟩)
            · rintro (⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, hi⟩) <;>
                exact ⟨rfl, heq_of_eq (Fin.ext (by have := congrArg Fin.val (eq_of_heq hi); simp at this ⊢; omega))⟩
      rw [hEq, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or, mkF]; constructor <;> (intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2); simp at this)),
          Finset.card_pair (by intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h))))).2); simp at this)]
  have hs34 : ∀ s : S, (Finset.univ.filter fun a : Ahat => sOf a = s).card = 3 ∨
      (Finset.univ.filter fun a : Ahat => sOf a = s).card = 4 := fun s => by
    rw [hs_deg s]; cases s with
    | inl p => rcases p with ⟨v, i⟩; dsimp only; split_ifs; exact Or.inr rfl; exact Or.inl rfl
    | inr _ => exact Or.inl rfl
  -- 3. Count degree-4 sources: `|E_hat| = ∑ v, av v = remSum 3 D 1 = 3 * rho 3 D 1 ≤ 12`!
  have hE_le12 : (Finset.univ.filter fun s : S => (Finset.univ.filter fun a : Ahat => sOf a = s).card = 4).card ≤ 12 := by
    have hcard_eq : (Finset.univ.filter fun s : S => (Finset.univ.filter fun a : Ahat => sOf a = s).card = 4).card =
        ∑ v : V, av v := by
      have hfilt : (Finset.univ.filter fun s : S => (Finset.univ.filter fun a : Ahat => sOf a = s).card = 4) =
          (Finset.univ.filter fun p : Σ v : V, Fin (dv v) => p.2.val < av p.1).image Sum.inl := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hs_deg]
        cases s with
        | inl p =>
          constructor
          · intro h; by_cases hlt : p.2.val < av p.1; exact ⟨p, hlt, rfl⟩; simp [hlt] at h
          · rintro ⟨_, hlt, heq⟩; have := Sum.inl.inj heq; subst this; simp [hlt]
        | inr _ => simp
      rw [hfilt, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hbij : ((Finset.univ.filter fun p : Σ w : V, Fin (dv w) => p.2.val < av p.1).filter fun p => p.1 = v).card =
          (Finset.univ.filter fun i : Fin (dv v) => i.val < av v).card :=
        Finset.card_bij (fun p hp => by
            have hv : p.1 = v := (Finset.mem_filter.mp hp).2
            exact hv ▸ p.2)
          (fun p hp => by
            rcases p with ⟨w, i⟩; have hv : w = v := (Finset.mem_filter.mp hp).2; subst hv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2⟩)
          (fun p₁ hp₁ p₂ hp₂ heq => by
            rcases p₁ with ⟨w₁, i₁⟩; rcases p₂ with ⟨w₂, i₂⟩
            have h1 : w₁ = v := (Finset.mem_filter.mp hp₁).2; have h2 : w₂ = v := (Finset.mem_filter.mp hp₂).2
            subst h1; subst h2; exact Sigma.ext rfl (heq_of_eq heq))
          (fun i hi => ⟨⟨v, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩, rfl⟩)
      rw [hbij]
      have hcard_lt : (Finset.univ.filter fun i : Fin (dv v) => i.val < av v).card = av v := by
        have hav_le : av v ≤ dv v := by have := hdv_eq v; omega
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hav_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩) |> fun h => h.trans (Finset.card_range _)
      exact hcard_lt
    rw [hcard_eq]
    have hrem : ∑ v : V, av v = remSum 3 D (fun _ => 1) := by
      dsimp only [remSum]; exact Finset.sum_congr rfl fun v _ => hdv_mod v
    rw [hrem, remSum_eq_k_mul_rho (by decide : 0 < 3)]; omega
  -- 4. Verify `τ_dc(Dhat) ≥ 3`!
  have htau3_hat : ∀ U : Finset (S ⊕ T), IsDicutShore Dhat U → 3 ≤ (dicut Dhat U).card := by
    intro U hU
    have hno_in : ∀ a : Ahat, Sum.inr (tOf a) ∈ U → Sum.inl (sOf a) ∈ U := fun a ht => by
      by_contra hs; have hin : a ∈ inArcs Dhat U := mem_inArcs.mpr ⟨hs, ht⟩
      rw [hU.2.2] at hin; exact Finset.notMem_empty a hin
    let Pv : ∀ v : V, Finset (Fin (dv v)) := fun v => Finset.univ.filter fun i => Sum.inl (Sum.inl ⟨v, i⟩) ∈ U
    -- Helper: any split vertex `v` yields 2 distinct cycle arcs in `dicut Dhat U`!
    have hsplit_cyc : ∀ v : V, (Pv v).Nonempty → Pv v ≠ Finset.univ →
        ∃ i₁ i₂ : Fin (dv v),
          Sum.inr (Sum.inr (Sum.inl ⟨v, i₁⟩)) ∈ dicut Dhat U ∧
          Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, i₂⟩))) ∈ dicut Dhat U := by
      intro v hne hnu
      -- Since `∅ ≠ Pv v ⊂ univ`, some `i₁ ∈ Pv v` has `(i₁ + 1) % dv v ∉ Pv v` and some `i₂ ∉ Pv v` has `(i₂ + 1) % dv v ∈ Pv v`!
      have hex1 : ∃ i₁ : Fin (dv v), i₁ ∈ Pv v ∧ (⟨(i₁.val + 1) % dv v, Nat.mod_lt _ (by have := hdv_ge3 v; omega)⟩ : Fin (dv v)) ∉ Pv v := by
        by_contra hall; push Not at hall
        obtain ⟨i₀, hi₀⟩ := hne
        have hwalk : ∀ k : ℕ, (⟨(i₀.val + k) % dv v, Nat.mod_lt _ (by have := hdv_ge3 v; omega)⟩ : Fin (dv v)) ∈ Pv v := fun k => by
          induction k with
          | zero => simpa [Nat.mod_eq_of_lt i₀.isLt] using hi₀
          | succ m ih =>
            have := hall _ ih
            simpa [Nat.mod_add_mod, add_assoc] using this
        apply hnu; ext j; simp only [Finset.mem_univ, iff_true]
        let k := (j.val + dv v - i₀.val) % dv v
        have hk : (i₀.val + k) % dv v = j.val := by
          have := hdv_ge3 v; have := i₀.isLt; have := j.isLt; dsimp only [k]
          rw [Nat.add_mod_mod, show i₀.val + (j.val + dv v - i₀.val) = dv v + j.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have := hwalk k; simpa [hk] using this
      have hex2 : ∃ i₂ : Fin (dv v), i₂ ∉ Pv v ∧ (⟨(i₂.val + 1) % dv v, Nat.mod_lt _ (by have := hdv_ge3 v; omega)⟩ : Fin (dv v)) ∈ Pv v := by
        by_contra hall; push Not at hall
        obtain ⟨i₀, hi₀⟩ := exists_not_mem_of_ne_univ hnu
        have hwalk : ∀ k : ℕ, (⟨(i₀.val + k) % dv v, Nat.mod_lt _ (by have := hdv_ge3 v; omega)⟩ : Fin (dv v)) ∉ Pv v := fun k => by
          induction k with
          | zero => simpa [Nat.mod_eq_of_lt i₀.isLt] using hi₀
          | succ m ih =>
            have := hall _ ih
            simpa [Nat.mod_add_mod, add_assoc] using this
        obtain ⟨j, hj⟩ := hne
        let k := (j.val + dv v - i₀.val) % dv v
        have hk : (i₀.val + k) % dv v = j.val := by
          have := hdv_ge3 v; have := i₀.isLt; have := j.isLt; dsimp only [k]
          rw [Nat.add_mod_mod, show i₀.val + (j.val + dv v - i₀.val) = dv v + j.val by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact hwalk k (by simpa [hk] using hj)
      obtain ⟨i₁, h1in, h1out⟩ := hex1
      obtain ⟨i₂, h2out, h2in⟩ := hex2
      refine ⟨i₁, i₂, mem_outArcs.mpr ⟨(Finset.mem_filter.mp h1in).2, fun ht => h1out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hno_in (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v, i₁⟩)))) ht⟩)⟩,
        mem_outArcs.mpr ⟨(Finset.mem_filter.mp h2in).2, fun ht => h2out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hno_in (Sum.inr (Sum.inr (Sum.inl ⟨v, i₂⟩))) ht⟩)⟩⟩
    by_cases hsp : ∃ v₀ : V, (Pv v₀).Nonempty ∧ Pv v₀ ≠ Finset.univ
    · obtain ⟨v₀, hv0ne, hv0nu⟩ := hsp
      obtain ⟨i₁, i₂, hc1, hc2⟩ := hsplit_cyc v₀ hv0ne hv0nu
      let c1 : Ahat := Sum.inr (Sum.inr (Sum.inl ⟨v₀, i₁⟩))
      let c2 : Ahat := Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨v₀, i₂⟩)))
      have h3_of : ∀ c3 : Ahat, c3 ∈ dicut Dhat U → c3 ≠ c1 → c3 ≠ c2 → 3 ≤ (dicut Dhat U).card := fun c3 hc3 h31 h32 => by
        calc 3 = ({c3, c1, c2} : Finset Ahat).card := by
              rw [Finset.card_insert_of_notMem (by simp [h31, h32]),
                  Finset.card_pair (fun h => by cases Sum.inr.inj (Sum.inr.inj h))]
          _ ≤ (dicut Dhat U).card := Finset.card_le_card (by
              intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with rfl | rfl | rfl <;> assumption)
      by_cases hsp2 : ∃ v₁ : V, v₁ ≠ v₀ ∧ (Pv v₁).Nonempty ∧ Pv v₁ ≠ Finset.univ
      · obtain ⟨v₁, hv10, hv1ne, hv1nu⟩ := hsp2
        obtain ⟨j₁, _, hc3, _⟩ := hsplit_cyc v₁ hv1ne hv1nu
        exact h3_of _ hc3 (fun h => hv10 (congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))))
          (fun h => by cases Sum.inr.inj (Sum.inr.inj h))
      · push Not at hsp2
        have hnot_sp : ∀ v : V, v ≠ v₀ → Pv v = ∅ ∨ Pv v = Finset.univ := fun v hv => by
          by_cases hne : (Pv v).Nonempty; exact Or.inr (hsp2 v hv hne); exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
        by_cases hsame : (∀ v : V, v ≠ v₀ → Pv v = ∅) ∨ (∀ v : V, v ≠ v₀ → Pv v = Finset.univ)
        · rcases hsame with hall0 | hall1
          · -- All `v ≠ v₀` are OUT; pick any `i ∈ Pv v₀` → its old incidence leaves `U`!
            obtain ⟨i, hi⟩ := hv0ne
            have hiU : Sum.inl (Sum.inl ⟨v₀, i⟩) ∈ U := (Finset.mem_filter.mp hi).2
            cases hq : (portOf v₀).symm i with
            | inl x =>
              rcases x with ⟨e, he⟩
              have hport : portOf (D.src e) (Sum.inl ⟨e, rfl⟩) = he ▸ i := by
                subst he; have := (portOf (D.src e)).apply_symm_apply i; rw [hq] at this; exact this
              have hsU : Sum.inl (sOf (Sum.inl e)) ∈ U := by
                subst he; simpa [sOf, hport] using hiU
              have ht_not : Sum.inr (tOf (Sum.inl e)) ∉ U := fun ht => by
                have h2 := hno_in (Sum.inr (Sum.inl (e, 0))) ht
                have hne0 : D.tgt e ≠ v₀ := fun h => D.loopless e (he.trans h.symm)
                exact Finset.notMem_empty _ (show portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, 0)) ∈ (∅ : Finset (Fin (dv (D.tgt e)))) by
                  rw [← hall0 (D.tgt e) hne0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
              exact h3_of (Sum.inl e) (mem_outArcs.mpr ⟨hsU, ht_not⟩) (by simp [c1]) (by simp [c2])
            | inr x =>
              rcases x with ⟨⟨e, he⟩, b⟩
              have hport : portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, b)) = he ▸ i := by
                subst he; have := (portOf (D.tgt e)).apply_symm_apply i; rw [hq] at this; exact this
              have hsU : Sum.inl (sOf (Sum.inr (Sum.inl (e, b)))) ∈ U := by
                subst he; simpa [sOf, hport] using hiU
              have ht_not : Sum.inr (tOf (Sum.inr (Sum.inl (e, b)))) ∉ U := fun ht => by
                have h2 := hno_in (Sum.inl e) ht
                have hne0 : D.src e ≠ v₀ := fun h => D.loopless e (h.trans he.symm)
                exact Finset.notMem_empty _ (show portOf (D.src e) (Sum.inl ⟨e, rfl⟩) ∈ (∅ : Finset (Fin (dv (D.src e)))) by
                  rw [← hall0 (D.src e) hne0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
              exact h3_of (Sum.inr (Sum.inl (e, b))) (mem_outArcs.mpr ⟨hsU, ht_not⟩)
                (fun h => by cases Sum.inr.inj h) (fun h => by cases Sum.inr.inj h)
          · -- All `v ≠ v₀` are IN; pick any `i ∉ Pv v₀` → the OTHER endpoint of `i`'s old arc leaves `U`!
            obtain ⟨i, hi⟩ := exists_not_mem_of_ne_univ hv0nu
            have hiNot : Sum.inl (Sum.inl ⟨v₀, i⟩) ∉ U := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            cases hq : (portOf v₀).symm i with
            | inl x =>
              rcases x with ⟨e, he⟩
              have hport : portOf (D.src e) (Sum.inl ⟨e, rfl⟩) = he ▸ i := by
                subst he; have := (portOf (D.src e)).apply_symm_apply i; rw [hq] at this; exact this
              have ht_not : Sum.inr (tOf (Sum.inr (Sum.inl (e, 0)))) ∉ U := fun ht => by
                have h2 := hno_in (Sum.inl e) ht
                subst he; exact hiNot (by simpa [sOf, hport] using h2)
              have hne0 : D.tgt e ≠ v₀ := fun h => D.loopless e (he.trans h.symm)
              have hsU : Sum.inl (sOf (Sum.inr (Sum.inl (e, 0)))) ∈ U :=
                (Finset.mem_filter.mp (show portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, 0)) ∈ Pv (D.tgt e) by
                  rw [hall1 (D.tgt e) hne0]; exact Finset.mem_univ _)).2
              exact h3_of (Sum.inr (Sum.inl (e, 0))) (mem_outArcs.mpr ⟨hsU, ht_not⟩)
                (fun h => by cases Sum.inr.inj h) (fun h => by cases Sum.inr.inj h)
            | inr x =>
              rcases x with ⟨⟨e, he⟩, b⟩
              have hport : portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, b)) = he ▸ i := by
                subst he; have := (portOf (D.tgt e)).apply_symm_apply i; rw [hq] at this; exact this
              have ht_not : Sum.inr (tOf (Sum.inl e)) ∉ U := fun ht => by
                have h2 := hno_in (Sum.inr (Sum.inl (e, b))) ht
                subst he; exact hiNot (by simpa [sOf, hport] using h2)
              have hne0 : D.src e ≠ v₀ := fun h => D.loopless e (h.trans he.symm)
              have hsU : Sum.inl (sOf (Sum.inl e)) ∈ U :=
                (Finset.mem_filter.mp (show portOf (D.src e) (Sum.inl ⟨e, rfl⟩) ∈ Pv (D.src e) by
                  rw [hall1 (D.src e) hne0]; exact Finset.mem_univ _)).2
              exact h3_of (Sum.inl e) (mem_outArcs.mpr ⟨hsU, ht_not⟩) (by simp [c1]) (by simp [c2])
        · -- Some `u₁, u₂ ≠ v₀` have `Pv u₁ = univ` and `Pv u₂ = ∅`; walk a path in `D - v₀` to find an arc crossing between them!
          push Not at hsame
          obtain ⟨⟨u₁, hu1ne, hu1⟩, ⟨u₂, hu2ne, hu2⟩⟩ := hsame
          have hu1_in : Pv u₁ = Finset.univ := (hnot_sp u₁ hu1ne).resolve_left (Finset.nonempty_iff_ne_empty.mp hu1)
          have hu2_out : Pv u₂ = ∅ := (hnot_sp u₂ hu2ne).resolve_right hu2
          have hreach := h2conn v₀ u₁ u₂ hu1ne hu2ne
          have hex_cross : ∃ x y : V, x ≠ v₀ ∧ y ≠ v₀ ∧ Pv x = Finset.univ ∧ Pv y = ∅ ∧
              ∃ e : A, (D.src e = x ∧ D.tgt e = y) ∨ (D.src e = y ∧ D.tgt e = x) := by
            have hstep : ∀ u w : V, UndirReachWithout D v₀ u w → Pv u = Finset.univ → Pv w = ∅ →
                ∃ x y : V, x ≠ v₀ ∧ y ≠ v₀ ∧ Pv x = Finset.univ ∧ Pv y = ∅ ∧
                  ∃ e : A, (D.src e = x ∧ D.tgt e = y) ∨ (D.src e = y ∧ D.tgt e = x) := by
              intro u w hr
              induction hr with
              | refl => intro h1 h2; rw [h1] at h2; have := hdv_ge3 u; exact absurd (congrArg Finset.card h2) (by simp; omega)
              | @tail a b hab hs ih =>
                intro hu1' hb0
                rcases hnot_sp a hs.1 with ha0 | ha1
                · exact ih hu1' ha0
                · exact ⟨a, b, hs.1, hs.2.1, ha1, hb0, hs.2.2⟩
            exact hstep u₁ u₂ hreach hu1_in hu2_out
          obtain ⟨x, y, _, _, hx1, hy0, e, ⟨hsx, hty⟩ | ⟨hsy, htx⟩⟩ := hex_cross
          · subst hsx; subst hty
            have hsU : Sum.inl (sOf (Sum.inl e)) ∈ U :=
              (Finset.mem_filter.mp (show portOf (D.src e) (Sum.inl ⟨e, rfl⟩) ∈ Pv (D.src e) by rw [hx1]; exact Finset.mem_univ _)).2
            have ht_not : Sum.inr (tOf (Sum.inl e)) ∉ U := fun ht =>
              Finset.notMem_empty _ (show portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, 0)) ∈ (∅ : Finset (Fin (dv (D.tgt e)))) by
                rw [← hy0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in (Sum.inr (Sum.inl (e, 0))) ht⟩)
            exact h3_of (Sum.inl e) (mem_outArcs.mpr ⟨hsU, ht_not⟩) (by simp [c1]) (by simp [c2])
          · subst hsy; subst htx
            have hsU : Sum.inl (sOf (Sum.inr (Sum.inl (e, 0)))) ∈ U :=
              (Finset.mem_filter.mp (show portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, 0)) ∈ Pv (D.tgt e) by rw [hx1]; exact Finset.mem_univ _)).2
            have ht_not : Sum.inr (tOf (Sum.inr (Sum.inl (e, 0)))) ∉ U := fun ht =>
              Finset.notMem_empty _ (show portOf (D.src e) (Sum.inl ⟨e, rfl⟩) ∈ (∅ : Finset (Fin (dv (D.src e)))) by
                rw [← hy0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in (Sum.inl e) ht⟩)
            exact h3_of (Sum.inr (Sum.inl (e, 0))) (mem_outArcs.mpr ⟨hsU, ht_not⟩)
              (fun h => by cases Sum.inr.inj h) (fun h => by cases Sum.inr.inj h)
    · -- No vertex gadget is split: let `XV := {v | Pv v = univ}`.
      push Not at hsp
      have hnot_sp : ∀ v : V, Pv v = ∅ ∨ Pv v = Finset.univ := fun v => by
        by_cases hne : (Pv v).Nonempty; exact Or.inr (hsp v hne); exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
      let XV : Finset V := Finset.univ.filter fun v => Pv v = Finset.univ
      by_cases hX0 : XV = ∅
      · -- Every port is OUT ⇒ every sink is OUT ⇒ some fresh source `Sum.inr q ∈ U`, emitting 3 arcs into `dicut Dhat U`!
        have hall_port_out : ∀ (v : V) (i : Fin (dv v)), Sum.inl (Sum.inl ⟨v, i⟩) ∉ U := fun v i h => by
          have hv1 : Pv v = Finset.univ := (hnot_sp v).resolve_left (Finset.nonempty_iff_ne_empty.mp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
          exact Finset.notMem_empty v (show v ∈ (∅ : Finset V) by rw [← hX0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1⟩)
        have hall_sink_out : ∀ t : T, Sum.inr t ∉ U := fun t ht => by
          cases t with
          | inl e => exact hall_port_out _ _ (hno_in (Sum.inl e) ht)
          | inr x => exact hall_port_out _ _ (hno_in (Sum.inr (Sum.inr (Sum.inl x))) ht)
        obtain ⟨u, hu⟩ := hU.1
        cases u with
        | inr t => exact (hall_sink_out t hu).elim
        | inl s => cases s with
          | inl p => exact (hall_port_out p.1 p.2 hu).elim
          | inr q =>
            have hsub : (Finset.univ.filter fun a : Ahat => sOf a = Sum.inr q) ⊆ dicut Dhat U := fun a ha =>
              mem_outArcs.mpr ⟨by dsimp only [Dhat]; rw [(Finset.mem_filter.mp ha).2]; exact hu, hall_sink_out (tOf a)⟩
            calc 3 = (Finset.univ.filter fun a : Ahat => sOf a = Sum.inr q).card := (hs_deg (Sum.inr q)).symm
              _ ≤ (dicut Dhat U).card := Finset.card_le_card hsub
      · by_cases hXu : XV = Finset.univ
        · -- Every port is IN! Pick any vertex `u ∉ U`!
          have hall_port_in : ∀ (v : V) (i : Fin (dv v)), Sum.inl (Sum.inl ⟨v, i⟩) ∈ U := fun v i =>
            (Finset.mem_filter.mp (show i ∈ Pv v by
              rw [(Finset.mem_filter.mp (show v ∈ XV by rw [hXu]; exact Finset.mem_univ v)).2]; exact Finset.mem_univ i)).2
          obtain ⟨u, hu⟩ := exists_not_mem_of_ne_univ hU.2.1
          cases u with
          | inr t =>
            cases t with
            | inl e =>
              have hsub : (Finset.univ.filter fun a : Ahat => tOf a = Sum.inl e) ⊆ dicut Dhat U := fun a ha => by
                have hte := (Finset.mem_filter.mp ha).2
                have hs_in : Sum.inl (sOf a) ∈ U := by
                  rcases a with e' | ⟨⟨e', b⟩ | ⟨_ | ⟨_ | _⟩⟩⟩
                  · exact hall_port_in _ _
                  · exact hall_port_in _ _
                  · simp [tOf] at hte
                  · simp [tOf] at hte
                  · simp [tOf] at hte
                exact mem_outArcs.mpr ⟨hs_in, by dsimp only [Dhat]; rw [hte]; exact hu⟩
              calc 3 = (Finset.univ.filter fun a : Ahat => tOf a = Sum.inl e).card := (ht3 (Sum.inl e)).symm
                _ ≤ (dicut Dhat U).card := Finset.card_le_card hsub
            | inr x =>
              rcases x with ⟨v, i⟩
              by_cases hlt : i.val < av v
              · have hsub : (Finset.univ.filter fun a : Ahat => tOf a = Sum.inr ⟨v, i⟩) ⊆ dicut Dhat U := fun a ha => by
                  have hte := (Finset.mem_filter.mp ha).2
                  have hs_in : Sum.inl (sOf a) ∈ U := by
                    rcases a with e' | ⟨⟨e', b⟩ | ⟨x' | ⟨x' | ⟨v', i'⟩⟩⟩⟩
                    · simp [tOf] at hte
                    · simp [tOf] at hte
                    · exact hall_port_in _ _
                    · exact hall_port_in _ _
                    · have h1 := Sum.inr.inj hte; rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hi'⟩
                      have := eq_of_heq hi'; subst this; dsimp only [sOf]; rw [ite_eq_left hlt]; exact hall_port_in _ _
                  exact mem_outArcs.mpr ⟨hs_in, by dsimp only [Dhat]; rw [hte]; exact hu⟩
                calc 3 = (Finset.univ.filter fun a : Ahat => tOf a = Sum.inr ⟨v, i⟩).card := (ht3 (Sum.inr ⟨v, i⟩)).symm
                  _ ≤ (dicut Dhat U).card := Finset.card_le_card hsub
              · let q : Fin (qv v) := ⟨(i.val - av v) / 3, by have := hdv_eq v; have := i.isLt; omega⟩
                by_cases hqU : Sum.inl (Sum.inr ⟨v, q⟩) ∈ U
                · have hsub : (Finset.univ.filter fun a : Ahat => tOf a = Sum.inr ⟨v, i⟩) ⊆ dicut Dhat U := fun a ha => by
                    have hte := (Finset.mem_filter.mp ha).2
                    have hs_in : Sum.inl (sOf a) ∈ U := by
                      rcases a with e' | ⟨⟨e', b⟩ | ⟨x' | ⟨x' | ⟨v', i'⟩⟩⟩⟩
                      · simp [tOf] at hte
                      · simp [tOf] at hte
                      · exact hall_port_in _ _
                      · exact hall_port_in _ _
                      · have h1 := Sum.inr.inj hte; rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hi'⟩
                        have := eq_of_heq hi'; subst this; dsimp only [sOf]; rw [ite_eq_right hlt]; exact hqU
                    exact mem_outArcs.mpr ⟨hs_in, by dsimp only [Dhat]; rw [hte]; exact hu⟩
                  calc 3 = (Finset.univ.filter fun a : Ahat => tOf a = Sum.inr ⟨v, i⟩).card := (ht3 (Sum.inr ⟨v, i⟩)).symm
                    _ ≤ (dicut Dhat U).card := Finset.card_le_card hsub
                · -- Fresh source `⟨v, q⟩ ∉ U` ⇒ all 3 of its private sinks are `∉ U` ⇒ 3 `cyc0` arcs lie in `dicut Dhat U`!
                  have hbd : ∀ k : Fin 3, av v + 3 * q.val + k.val < dv v := fun k => by have := hdv_eq v; have := q.isLt; have := k.isLt; omega
                  let cycF : Fin 3 → Ahat := fun k => Sum.inr (Sum.inr (Sum.inl ⟨v, ⟨av v + 3 * q.val + k.val, hbd k⟩⟩))
                  have hmem : ∀ k : Fin 3, cycF k ∈ dicut Dhat U := fun k =>
                    mem_outArcs.mpr ⟨hall_port_in _ _, fun ht => by
                      have h1 := hno_in (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, ⟨av v + 3 * q.val + k.val, hbd k⟩⟩)))) ht
                      dsimp only [sOf] at h1
                      have hge : ¬ (av v + 3 * q.val + k.val < av v) := by omega
                      rw [ite_eq_right hge] at h1
                      have hdiv : (av v + 3 * q.val + k.val - av v) / 3 = q.val := by have := k.isLt; omega
                      exact hqU (by simpa [q, hdiv] using h1)⟩
                  have hinj : Function.Injective cycF := fun k₁ k₂ h => Fin.ext (by
                    have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2)
                    simp at this; omega)
                  calc 3 = (Finset.univ.image cycF).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
                    _ ≤ (dicut Dhat U).card := Finset.card_le_card (fun a ha => by rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hmem k)
          | inl s => cases s with
            | inl p => exact absurd (hall_port_in p.1 p.2) hu
            | inr q =>
              rcases q with ⟨v, q⟩
              have hbd : ∀ k : Fin 3, av v + 3 * q.val + k.val < dv v := fun k => by have := hdv_eq v; have := q.isLt; have := k.isLt; omega
              let cycF : Fin 3 → Ahat := fun k => Sum.inr (Sum.inr (Sum.inl ⟨v, ⟨av v + 3 * q.val + k.val, hbd k⟩⟩))
              have hmem : ∀ k : Fin 3, cycF k ∈ dicut Dhat U := fun k =>
                mem_outArcs.mpr ⟨hall_port_in _ _, fun ht => by
                  have h1 := hno_in (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨v, ⟨av v + 3 * q.val + k.val, hbd k⟩⟩)))) ht
                  dsimp only [sOf] at h1
                  have hge : ¬ (av v + 3 * q.val + k.val < av v) := by omega
                  rw [ite_eq_right hge] at h1
                  have hdiv : (av v + 3 * q.val + k.val - av v) / 3 = q.val := by have := k.isLt; omega
                  exact hu (by simpa [hdiv] using h1)⟩
              have hinj : Function.Injective cycF := fun k₁ k₂ h => Fin.ext (by
                have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))).2)
                simp at this; omega)
              calc 3 = (Finset.univ.image cycF).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
                _ ≤ (dicut Dhat U).card := Finset.card_le_card (fun a ha => by rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩; exact hmem k)
        · -- `∅ ≠ XV ⊂ univ`: old incidences crossing `XV` give `≥ (outArcs D XV).card + 2 * (inArcs D XV).card ≥ 3`!
          have h3 := hcut3 XV (Finset.nonempty_iff_ne_empty.mpr hX0) hXu
          let Aout : Finset Ahat := (outArcs D XV).image Sum.inl
          let Ain0 : Finset Ahat := (inArcs D XV).image fun e => Sum.inr (Sum.inl (e, 0))
          let Ain1 : Finset Ahat := (inArcs D XV).image fun e => Sum.inr (Sum.inl (e, 1))
          have hsub_o : Aout ⊆ dicut Dhat U := fun a ha => by
            rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
            rcases mem_outArcs.mp he with ⟨hs, ht⟩
            have hs1 : Pv (D.src e) = Finset.univ := (Finset.mem_filter.mp hs).2
            have ht0 : Pv (D.tgt e) = ∅ := (hnot_sp (D.tgt e)).resolve_right (fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            exact mem_outArcs.mpr ⟨(Finset.mem_filter.mp (show portOf (D.src e) (Sum.inl ⟨e, rfl⟩) ∈ Pv (D.src e) by
                rw [hs1]; exact Finset.mem_univ _)).2, fun htU =>
              Finset.notMem_empty _ (show portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, 0)) ∈ (∅ : Finset (Fin (dv (D.tgt e)))) by
                rw [← ht0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in (Sum.inr (Sum.inl (e, 0))) htU⟩)⟩
          have hsub_i : ∀ b : Fin 2, ((inArcs D XV).image fun e => Sum.inr (Sum.inl (e, b))) ⊆ dicut Dhat U := fun b a ha => by
            rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
            rcases mem_inArcs.mp he with ⟨hs, ht⟩
            have ht1 : Pv (D.tgt e) = Finset.univ := (Finset.mem_filter.mp ht).2
            have hs0 : Pv (D.src e) = ∅ := (hnot_sp (D.src e)).resolve_right (fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            exact mem_outArcs.mpr ⟨(Finset.mem_filter.mp (show portOf (D.tgt e) (Sum.inr (⟨e, rfl⟩, b)) ∈ Pv (D.tgt e) by
                rw [ht1]; exact Finset.mem_univ _)).2, fun htU =>
              Finset.notMem_empty _ (show portOf (D.src e) (Sum.inl ⟨e, rfl⟩) ∈ (∅ : Finset (Fin (dv (D.src e)))) by
                rw [← hs0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in (Sum.inl e) htU⟩)⟩
          have hd01 : Disjoint Aout Ain0 := Finset.disjoint_left.mpr fun a h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
          have hd02 : Disjoint (Aout ∪ Ain0) Ain1 := Finset.disjoint_left.mpr fun a h1 h2 => by
            rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
            rcases Finset.mem_union.mp h1 with h1' | h1'
            · rcases Finset.mem_image.mp h1' with ⟨_, _, h⟩; cases h
            · rcases Finset.mem_image.mp h1' with ⟨_, _, h⟩; have := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h)); exact absurd this.2 (by decide)
          calc 3 ≤ (outArcs D XV).card + 2 * (inArcs D XV).card := h3
            _ = Aout.card + Ain0.card + Ain1.card := by
                rw [Finset.card_image_of_injective _ Sum.inl_injective,
                    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1),
                    Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1)]; omega
            _ = (Aout ∪ Ain0 ∪ Ain1).card := by rw [Finset.card_union_of_disjoint hd02, Finset.card_union_of_disjoint hd01]
            _ ≤ (dicut Dhat U).card := Finset.card_le_card (Finset.union_subset (Finset.union_subset hsub_o (hsub_i 0)) (hsub_i 1))
  -- 5. Apply `bipartite_sink3_src34_three_dijoins` and project `J₀, J₁, J₂` to `HasThreeStrongFlips D`!
  obtain ⟨J₀, J₁, J₂, hd01, hd02, hd12, hu012, hJ0, hJ1, hJ2⟩ :=
    bipartite_sink3_src34_three_dijoins sOf tOf ht3 hs34 htau3_hat hE_le12
  -- For each arc `e : A`, its sink star `{Sum.inl e, Sum.inr (Sum.inl (e, 0)), Sum.inr (Sum.inl (e, 1))}` is a dicut of size 3,
  -- so each `J_k` contains EXACTLY ONE of those 3 arcs!
  have hstar_disj : ∀ (e : A) (J : Finset Ahat),
      (J = J₀ ∨ J = J₁ ∨ J = J₂) →
      ∀ b : Fin 2, Sum.inr (Sum.inl (e, b)) ∈ J → Sum.inl e ∉ J := by
    intro e J hJ b hbin hinl
    -- All 3 of `J₀, J₁, J₂` must hit the 3-element dicut `dicut Dhat {Sum.inr (Sum.inl e)}ᶜ`!
    let Ue : Finset (S ⊕ T) := ({Sum.inr (Sum.inl e)} : Finset (S ⊕ T))ᶜ
    have hUe_shore : IsDicutShore Dhat Ue := by
      refine ⟨⟨Sum.inl (sOf (Sum.inl e)), by simp [Ue]⟩, fun h => by
        have := Finset.mem_compl.mp (h ▸ Finset.mem_univ (Sum.inr (Sum.inl e))); exact this (Finset.mem_singleton_self _), ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have hs := (mem_inArcs.mp ha).1
      simp only [Ue, Finset.mem_compl, Finset.mem_singleton, not_not, Dhat] at hs
      cases hs
    have hUe_cut : dicut Dhat Ue = {Sum.inl e, Sum.inr (Sum.inl (e, 0)), Sum.inr (Sum.inl (e, 1))} := by
      ext a
      simp only [Ue, mem_outArcs, Finset.mem_compl, Finset.mem_singleton, not_not, Finset.mem_insert, Dhat]
      dsimp only [Ahat, T]
      rcases a with e' | ⟨⟨e', b'⟩ | ⟨x | ⟨x | x⟩⟩⟩
      · simp [tOf]
      · fin_cases b' <;> simp [tOf]
      · simp [tOf]
      · simp [tOf]
      · simp [tOf]
    have hhit : ∀ K : Finset Ahat, IsDijoin Dhat K → 1 ≤ (K ∩ dicut Dhat Ue).card := fun K hK =>
      Finset.card_pos.mpr (hK Ue hUe_shore)
    have hge2 : 2 ≤ (J ∩ dicut Dhat Ue).card := by
      calc 2 = ({Sum.inl e, Sum.inr (Sum.inl (e, b))} : Finset Ahat).card := (Finset.card_pair (by simp)).symm
        _ ≤ (J ∩ dicut Dhat Ue).card := Finset.card_le_card (by
            intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hinl, by rw [hUe_cut]; simp⟩
            · exact Finset.mem_inter.mpr ⟨hbin, by rw [hUe_cut]; fin_cases b <;> simp⟩)
    have hsum_le3 : (J₀ ∩ dicut Dhat Ue).card + (J₁ ∩ dicut Dhat Ue).card + (J₂ ∩ dicut Dhat Ue).card ≤ 3 := by
      have hd01' : Disjoint (J₀ ∩ dicut Dhat Ue) (J₁ ∩ dicut Dhat Ue) :=
        Finset.disjoint_left.mpr fun a h1 h2 => Finset.disjoint_left.mp hd01 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
      have hd02' : Disjoint ((J₀ ∩ dicut Dhat Ue) ∪ (J₁ ∩ dicut Dhat Ue)) (J₂ ∩ dicut Dhat Ue) :=
        Finset.disjoint_left.mpr fun a h1 h2 =>
          (Finset.mem_union.mp h1).elim
            (fun h => Finset.disjoint_left.mp hd02 (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h2).1)
            (fun h => Finset.disjoint_left.mp hd12 (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h2).1)
      rw [← Finset.card_union_of_disjoint hd01', ← Finset.card_union_of_disjoint hd02']
      calc ((J₀ ∩ dicut Dhat Ue) ∪ (J₁ ∩ dicut Dhat Ue) ∪ (J₂ ∩ dicut Dhat Ue)).card
          ≤ (dicut Dhat Ue).card := Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right) Finset.inter_subset_right)
        _ = 3 := by
            rw [hUe_cut, Finset.card_insert_of_notMem (by simp),
                Finset.card_pair (fun h => absurd (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2 (by decide))]
    have h0 := hhit J₀ hJ0; have h1 := hhit J₁ hJ1; have h2 := hhit J₂ hJ2
    rcases hJ with rfl | rfl | rfl <;> omega
  let proj : Finset Ahat → Finset A := fun J => Finset.univ.filter fun e => Sum.inl e ∈ J
  have hproj_strong : ∀ J : Finset Ahat, (J = J₀ ∨ J = J₁ ∨ J = J₂) → IsDijoin Dhat J →
      IsStrongReorientation D (fun e => decide (e ∈ proj J)) := by
    intro J hJ hJdij W hWne hWnu
    let X : Finset V := Wᶜ
    have hXne : X.Nonempty := by obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hWnu; exact ⟨v, Finset.mem_compl.mpr hv⟩
    have hXnu : X ≠ Finset.univ := fun h => by
      obtain ⟨v, hv⟩ := hWne
      exact Finset.mem_compl.mp (show v ∈ X by rw [h]; exact Finset.mem_univ v) hv
    -- Build lifted dicut shore `UX` corresponding to `X`:
    let UX : Finset (S ⊕ T) := Finset.univ.filter fun u => match u with
      | Sum.inl (Sum.inl p) => p.1 ∈ X
      | Sum.inl (Sum.inr q) => q.1 ∈ X
      | Sum.inr (Sum.inl e) => D.src e ∈ X ∧ D.tgt e ∈ X
      | Sum.inr (Sum.inr x) => x.1 ∈ X
    have hUX_shore : IsDicutShore Dhat UX := by
      obtain ⟨v₀, hv0⟩ := hXne
      obtain ⟨v₁, hv1⟩ := exists_not_mem_of_ne_univ hXnu
      refine ⟨⟨Sum.inl (Sum.inl ⟨v₀, ⟨0, by have := hdv_ge3 v₀; omega⟩⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩,
        fun hu => hv1 (Finset.mem_filter.mp (show (Sum.inl (Sum.inl ⟨v₁, ⟨0, by have := hdv_ge3 v₁; omega⟩⟩) : S ⊕ T) ∈ UX by
          rw [hu]; exact Finset.mem_univ _)).2, ?_⟩
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      rcases mem_inArcs.mp ha with ⟨hs, ht⟩
      simp only [UX, Finset.mem_filter, Finset.mem_univ, true_and, Dhat] at hs ht
      rcases a with e | ⟨⟨e, b⟩ | ⟨x | ⟨x | ⟨v, i⟩⟩⟩⟩
      · exact hs ht.1
      · exact hs ht.2
      · exact hs ht
      · exact hs ht
      · dsimp only [sOf] at hs; split_ifs at hs <;> exact hs ht
    obtain ⟨a, ha⟩ := hJdij UX hUX_shore
    rcases Finset.mem_inter.mp ha with ⟨haJ, haCut⟩
    rcases mem_outArcs.mp haCut with ⟨hs, ht⟩
    simp only [UX, Finset.mem_filter, Finset.mem_univ, true_and, Dhat] at hs ht
    rcases a with e | ⟨⟨e, b⟩ | ⟨x | ⟨x | ⟨v, i⟩⟩⟩⟩
    · have hsX : D.src e ∈ X := hs
      have htX : D.tgt e ∉ X := fun h => ht ⟨hsX, h⟩
      have heF : e ∈ proj J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haJ⟩
      refine ⟨e, mem_outArcs.mpr ?_⟩
      simp only [reorient, decide_eq_true heF, ite_true]
      exact ⟨by simpa [X] using htX, Finset.mem_compl.mp hsX⟩
    · have htX : D.tgt e ∈ X := hs
      have hsX : D.src e ∉ X := fun h => ht ⟨h, htX⟩
      have heNotF : e ∉ proj J := fun hm => hstar_disj e J hJ b haJ (Finset.mem_filter.mp hm).2
      refine ⟨e, mem_outArcs.mpr ?_⟩
      simp only [reorient, decide_eq_false heNotF, Bool.false_eq_true, ite_false]
      exact ⟨by simpa [X] using hsX, Finset.mem_compl.mp htX⟩
    · exact (ht hs).elim
    · exact (ht hs).elim
    · dsimp only [sOf] at hs; split_ifs at hs <;> exact (ht hs).elim
  refine ⟨proj J₀, proj J₁, proj J₂,
    Finset.disjoint_left.mpr fun e h0 h1 => Finset.disjoint_left.mp hd01 (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2,
    Finset.disjoint_left.mpr fun e h0 h2 => Finset.disjoint_left.mp hd02 (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h2).2,
    Finset.disjoint_left.mpr fun e h1 h2 => Finset.disjoint_left.mp hd12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2,
    ?_,
    hproj_strong J₀ (Or.inl rfl) hJ0,
    hproj_strong J₁ (Or.inr (Or.inl rfl)) hJ1,
    hproj_strong J₂ (Or.inr (Or.inr rfl)) hJ2⟩
  ext e; simp only [proj, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases Finset.mem_union.mp (hu012 ▸ Finset.mem_univ (Sum.inl e : Ahat)) with h01 | h2
  · rcases Finset.mem_union.mp h01 with h0 | h1
    · exact Or.inl (Or.inl h0)
    · exact Or.inl (Or.inr h1)
  · exact Or.inr h2

/-- **Cut-Vertex Induction (Paper 5 §5.1):**
For EVERY finite loopless digraph `D` (without 2-connectivity hypothesis) with `τ_dc(D) ≥ 3` and
`ρ(3, D, 1) ≤ 4`, `D` admits three pairwise arc-disjoint strong flips (`HasThreeStrongFlips D`). -/
private theorem strong_flips_of_rho_le_four_aux : ∀ (n : ℕ) {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A),
    Fintype.card V = n →
    (∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card) →
    rho 3 D (fun _ => 1) ≤ 4 →
    HasThreeStrongFlips D := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V A _ _ _ _ D hcard htau3 hrho
    by_cases hV1 : n ≤ 1
    · -- `|V| ≤ 1`: no nonempty proper subset exists, so `F₀ = univ, F₁ = ∅, F₂ = ∅` is vacuously strong!
      have hvac : ∀ ori : A → Bool, IsStrongReorientation D ori := fun _ U hUne hUnu => by
        obtain ⟨u, hu⟩ := hUne
        obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
        have h2 : 2 ≤ Fintype.card V := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair (fun (h : u = v) => hv (h ▸ hu))).symm
            _ ≤ Fintype.card V := Finset.card_le_univ _
        omega
      exact ⟨Finset.univ, ∅, ∅, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
        Finset.disjoint_empty_left _, by simp, hvac _, hvac _, hvac _⟩
    · have hV2 : 2 ≤ Fintype.card V := by omega
      by_cases h2conn : ∀ v₀ u w : V, u ≠ v₀ → w ≠ v₀ → UndirReachWithout D v₀ u w
      · exact residue_preserving_lift_strong_flips D hV2 h2conn htau3 hrho
      · -- Cut-vertex split at `v₀` separating `u₁` from `u₂`!
        push Not at h2conn
        obtain ⟨v₀, u₁, u₂, hu1ne, hu2ne, hnotreach⟩ := h2conn
        let C₁ : Finset V := (Finset.univ.erase v₀).filter (UndirReachWithout D v₀ u₁)
        let V₁ : Finset V := insert v₀ C₁
        let V₂ : Finset V := Finset.univ \ C₁
        have hv0_notC1 : v₀ ∉ C₁ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hu1_C1 : u₁ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu1ne, Finset.mem_univ _⟩, Relation.ReflTransGen.refl⟩
        have hu2_notC1 : u₂ ∉ C₁ := fun h => hnotreach (Finset.mem_filter.mp h).2
        have hV1_lt : V₁.card < n := by
          rw [← hcard, ← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
            have : u₂ ∈ V₁ := h ▸ Finset.mem_univ u₂
            exact (Finset.mem_insert.mp this).elim hu2ne hu2_notC1⟩)
        have hV2_lt : V₂.card < n := by
          rw [← hcard, ← Finset.card_univ]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
            have : u₁ ∈ V₂ := h ▸ Finset.mem_univ u₁
            exact (Finset.mem_sdiff.mp this).2 hu1_C1⟩)
        -- No arc crosses between `C₁` and `V₂.erase v₀`!
        have hno_cross : ∀ a : A, ¬ (D.src a ∈ C₁ ∧ D.tgt a ∈ V₂.erase v₀) ∧
            ¬ (D.tgt a ∈ C₁ ∧ D.src a ∈ V₂.erase v₀) := fun a => by
          constructor
          · rintro ⟨hs, ht⟩
            have htne : D.tgt a ≠ v₀ := (Finset.mem_erase.mp ht).1
            have hsne : D.src a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
            have hr : UndirReachWithout D v₀ u₁ (D.tgt a) :=
              (Finset.mem_filter.mp hs).2.tail ⟨hsne, htne, a, Or.inl ⟨rfl, rfl⟩⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ht)).2
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htne, Finset.mem_univ _⟩, hr⟩)
          · rintro ⟨ht, hs⟩
            have hsne : D.src a ≠ v₀ := (Finset.mem_erase.mp hs).1
            have htne : D.tgt a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
            have hr : UndirReachWithout D v₀ u₁ (D.src a) :=
              (Finset.mem_filter.mp ht).2.tail ⟨htne, hsne, a, Or.inr ⟨rfl, rfl⟩⟩
            exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hs)).2
              (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hsne, Finset.mem_univ _⟩, hr⟩)
        let A₁ : Finset A := Finset.univ.filter fun a => D.src a ∈ V₁ ∧ D.tgt a ∈ V₁
        let A₂ : Finset A := Finset.univ.filter fun a => D.src a ∈ V₂ ∧ D.tgt a ∈ V₂
        have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun a h1 h2 => by
          rcases (Finset.mem_filter.mp h1).2 with ⟨hs1, ht1⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨hs2, ht2⟩
          have hs0 : D.src a = v₀ := (Finset.mem_insert.mp hs1).resolve_right (Finset.mem_sdiff.mp hs2).2
          have ht0 : D.tgt a = v₀ := (Finset.mem_insert.mp ht1).resolve_right (Finset.mem_sdiff.mp ht2).2
          exact D.loopless a (hs0.trans ht0.symm)
        have hA_un : A₁ ∪ A₂ = Finset.univ := by
          ext a; simp only [A₁, A₂, V₁, V₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_sdiff, iff_true]
          by_cases hs : D.src a ∈ C₁
          · left; refine ⟨Or.inr hs, ?_⟩
            by_cases ht0 : D.tgt a = v₀; exact Or.inl ht0
            by_cases ht1 : D.tgt a ∈ C₁; exact Or.inr ht1
            exfalso; exact (hno_cross a).1 ⟨hs, Finset.mem_erase.mpr ⟨ht0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht1⟩⟩⟩
          · by_cases ht : D.tgt a ∈ C₁
            · left; refine ⟨?_, Or.inr ht⟩
              by_cases hs0 : D.src a = v₀; exact Or.inl hs0
              exfalso; exact (hno_cross a).2 ⟨ht, Finset.mem_erase.mpr ⟨hs0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩⟩⟩
            · exact Or.inr ⟨hs, ht⟩
        -- Build block digraphs `D₁` on `V₁, A₁` and `D₂` on `V₂, A₂`!
        let D₁ : MultiDigraph {v : V // v ∈ V₁} {a : A // a ∈ A₁} :=
          ⟨fun a => ⟨D.src a.1, (Finset.mem_filter.mp a.2).2.1⟩,
           fun a => ⟨D.tgt a.1, (Finset.mem_filter.mp a.2).2.2⟩,
           fun a h => D.loopless a.1 (congrArg Subtype.val h)⟩
        let D₂ : MultiDigraph {v : V // v ∈ V₂} {a : A // a ∈ A₂} :=
          ⟨fun a => ⟨D.src a.1, (Finset.mem_filter.mp a.2).2.1⟩,
           fun a => ⟨D.tgt a.1, (Finset.mem_filter.mp a.2).2.2⟩,
           fun a h => D.loopless a.1 (congrArg Subtype.val h)⟩
        -- Generic block verification: works symmetrically for `(V₁, V₂, A₁, D₁)` and `(V₂, V₁, A₂, D₂)`!
        have hblock : ∀ (W₁ W₂ : Finset V) (B₁ : Finset A)
            (hv0W1 : v₀ ∈ W₁) (hv0W2 : v₀ ∈ W₂)
            (hWun : W₁ ∪ W₂ = Finset.univ) (hWinter : W₁ ∩ W₂ = {v₀})
            (hB1def : B₁ = Finset.univ.filter fun a => D.src a ∈ W₁ ∧ D.tgt a ∈ W₁)
            (hno : ∀ a : A, (D.src a ∈ W₁ ∧ D.tgt a ∈ W₁) ∨ (D.src a ∈ W₂ ∧ D.tgt a ∈ W₂))
            (DB : MultiDigraph {v : V // v ∈ W₁} {a : A // a ∈ B₁})
            (hsrcB : ∀ a : {a : A // a ∈ B₁}, (DB.src a).1 = D.src a.1)
            (htgtB : ∀ a : {a : A // a ∈ B₁}, (DB.tgt a).1 = D.tgt a.1),
            (∀ U : Finset {v : V // v ∈ W₁}, IsDicutShore DB U → 3 ≤ (dicut DB U).card) ∧
            rho 3 DB (fun _ => 1) ≤ rho 3 D (fun _ => 1) := by
          intro W₁ W₂ B₁ hv0W1 hv0W2 hWun hWinter hB1def hno DB hsrcB htgtB
          have hmemB1 : ∀ a : A, a ∈ B₁ ↔ D.src a ∈ W₁ ∧ D.tgt a ∈ W₁ := fun a => by rw [hB1def]; simp
          have hinc_inner : ∀ v : V, v ∈ W₁ → v ≠ v₀ → ∀ a : A, (D.src a = v ∨ D.tgt a = v) → a ∈ B₁ := fun v hv1 hvn a ha => by
            rcases hno a with h1 | h2
            · exact (hmemB1 a).mpr h1
            · exfalso
              have hv2 : v ∈ W₂ := ha.elim (fun h => h ▸ h2.1) (fun h => h ▸ h2.2)
              exact hvn (Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨hv1, hv2⟩))
          constructor
          · intro U hU
            let Uimg : Finset V := U.image Subtype.val
            let Ubig : Finset V := if v₀ ∈ Uimg then Uimg ∪ W₂ else Uimg
            have hUbig_shore : IsDicutShore D Ubig := by
              dsimp only [Ubig]
              by_cases hv : v₀ ∈ Uimg
              · rw [ite_eq_left hv]
                refine ⟨hU.1.image Subtype.val |>.mono Finset.subset_union_left, ?_, ?_⟩
                · intro hu
                  obtain ⟨x, hx⟩ := exists_not_mem_of_ne_univ hU.2.1
                  have hx_ne : x.1 ≠ v₀ := fun h => by
                    rcases Finset.mem_image.mp hv with ⟨y, hy, hy0⟩
                    exact hx (Subtype.ext (h.trans hy0.symm) ▸ hy)
                  have hx_notW2 : x.1 ∉ W₂ := fun hw2 => hx_ne (Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨x.2, hw2⟩))
                  rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x.1) with h1 | h2
                  · rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩; exact hx (Subtype.ext hyx ▸ hy)
                  · exact hx_notW2 h2
                · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
                  rcases mem_inArcs.mp ha with ⟨hs, ht⟩
                  rcases hno a with h1 | h2
                  · have haB : a ∈ B₁ := (hmemB1 a).mpr h1
                    have hsU : ⟨D.src a, h1.1⟩ ∉ U := fun hm => hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
                    have htU : (⟨D.tgt a, h1.2⟩ : {v : V // v ∈ W₁}) ∈ U := by
                      rcases Finset.mem_union.mp ht with ht1 | ht2
                      · rcases Finset.mem_image.mp ht1 with ⟨y, hy, hya⟩
                        exact (show y = ⟨D.tgt a, h1.2⟩ from Subtype.ext hya) ▸ hy
                      · have htv0 : D.tgt a = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨h1.2, ht2⟩)
                        rcases Finset.mem_image.mp hv with ⟨y, hy, hyv0⟩
                        exact (show y = ⟨D.tgt a, h1.2⟩ from Subtype.ext (hyv0.trans htv0.symm)) ▸ hy
                    have hin : (⟨a, haB⟩ : {a : A // a ∈ B₁}) ∈ inArcs DB U :=
                      mem_inArcs.mpr ⟨by rwa [show DB.src ⟨a, haB⟩ = ⟨D.src a, h1.1⟩ from Subtype.ext (hsrcB _)],
                                      by rwa [show DB.tgt ⟨a, haB⟩ = ⟨D.tgt a, h1.2⟩ from Subtype.ext (htgtB _)]⟩
                    rw [hU.2.2] at hin; exact Finset.notMem_empty _ hin
                  · exact hs (Finset.mem_union_right _ h2.1)
              · rw [ite_eq_right hv]
                refine ⟨hU.1.image Subtype.val, fun hu => hv (hu ▸ Finset.mem_univ v₀), ?_⟩
                rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
                rcases mem_inArcs.mp ha with ⟨hs, ht⟩
                rcases Finset.mem_image.mp ht with ⟨y, hy, hya⟩
                have hyne : y.1 ≠ v₀ := fun h => hv (Finset.mem_image.mpr ⟨y, hy, h⟩)
                have haB : a ∈ B₁ := hinc_inner y.1 y.2 hyne a (Or.inr hya.symm)
                have h1 := (hmemB1 a).mp haB
                have hsU : ⟨D.src a, h1.1⟩ ∉ U := fun hm => hs (Finset.mem_image_of_mem _ hm)
                have hin : (⟨a, haB⟩ : {a : A // a ∈ B₁}) ∈ inArcs DB U :=
                  mem_inArcs.mpr ⟨by rwa [show DB.src ⟨a, haB⟩ = ⟨D.src a, h1.1⟩ from Subtype.ext (hsrcB _)],
                                  by rwa [show DB.tgt ⟨a, haB⟩ = y from Subtype.ext ((htgtB _).trans hya.symm)]⟩
                rw [hU.2.2] at hin; exact Finset.notMem_empty _ hin
            have hcut_eq : (dicut D Ubig).card = (dicut DB U).card := by
              refine Finset.card_bij (fun a ha => ⟨a, ?_⟩) (fun a ha => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun b hb => ?_)
              · rcases mem_outArcs.mp ha with ⟨hs, ht⟩
                rcases hno a with h1 | h2
                · exact (hmemB1 a).mpr h1
                · exfalso; dsimp only [Ubig] at hs ht; split_ifs at hs ht with hv
                  · exact ht (Finset.mem_union_right _ h2.2)
                  · rcases Finset.mem_image.mp hs with ⟨y, hy, hya⟩
                    have : y.1 = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨y.2, hya ▸ h2.1⟩)
                    exact hv (Finset.mem_image.mpr ⟨y, hy, this⟩)
              · rcases mem_outArcs.mp ha with ⟨hs, ht⟩
                have haB : a ∈ B₁ := by
                  rcases hno a with h1 | h2
                  · exact (hmemB1 a).mpr h1
                  · exfalso; dsimp only [Ubig] at hs ht; split_ifs at hs ht with hv
                    · exact ht (Finset.mem_union_right _ h2.2)
                    · rcases Finset.mem_image.mp hs with ⟨y, hy, hya⟩
                      have : y.1 = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨y.2, hya ▸ h2.1⟩)
                      exact hv (Finset.mem_image.mpr ⟨y, hy, this⟩)
                have h1 := (hmemB1 a).mp haB
                refine mem_outArcs.mpr ⟨?_, fun hm => ht ?_⟩
                · dsimp only [Ubig] at hs; split_ifs at hs with hv
                  · rcases Finset.mem_union.mp hs with hs1 | hs2
                    · rcases Finset.mem_image.mp hs1 with ⟨y, hy, hya⟩
                      rw [show DB.src ⟨a, haB⟩ = y from Subtype.ext ((hsrcB ⟨a, haB⟩).trans hya.symm)]; exact hy
                    · have hsv0 : D.src a = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨h1.1, hs2⟩)
                      rcases Finset.mem_image.mp hv with ⟨y, hy, hyv0⟩
                      rw [show DB.src ⟨a, haB⟩ = y from Subtype.ext ((hsrcB ⟨a, haB⟩).trans (hsv0.trans hyv0.symm))]; exact hy
                  · rcases Finset.mem_image.mp hs with ⟨y, hy, hya⟩
                    rw [show DB.src ⟨a, haB⟩ = y from Subtype.ext ((hsrcB ⟨a, haB⟩).trans hya.symm)]; exact hy
                · dsimp only [Ubig]; split_ifs with hv
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨DB.tgt ⟨a, haB⟩, hm, htgtB _⟩)
                  · exact Finset.mem_image.mpr ⟨DB.tgt ⟨a, haB⟩, hm, htgtB _⟩
              · rcases mem_outArcs.mp hb with ⟨hs, ht⟩
                refine ⟨b.1, mem_outArcs.mpr ⟨?_, ?_⟩, Subtype.ext rfl⟩
                · dsimp only [Ubig]; split_ifs
                  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨DB.src b, hs, hsrcB b⟩)
                  · exact Finset.mem_image.mpr ⟨DB.src b, hs, hsrcB b⟩
                · dsimp only [Ubig]; split_ifs with hv
                  · intro hm; rcases Finset.mem_union.mp hm with hm1 | hm2
                    · rcases Finset.mem_image.mp hm1 with ⟨y, hy, hya⟩
                      exact ht (Subtype.ext (hya.trans (htgtB b).symm) ▸ hy)
                    · have htv0 : D.tgt b.1 = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨((hmemB1 b.1).mp b.2).2, hm2⟩)
                      rcases Finset.mem_image.mp hv with ⟨y, hy, hyv0⟩
                      exact ht (Subtype.ext (hyv0.trans (htv0.symm.trans (htgtB b).symm)) ▸ hy)
                  · intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, hya⟩
                    exact ht (Subtype.ext (hya.trans (htgtB b).symm) ▸ hy)
            rw [← hcut_eq]; exact htau3 Ubig hUbig_shore
          · -- `rho 3 DB 1 ≤ rho 3 D 1`: every `v ∈ W₁ \ {v₀}` has identical divergence in `DB` and `D`!
            have hdiv_eq : ∀ x : {v : V // v ∈ W₁}, x.1 ≠ v₀ →
                capDiv DB (fun _ => 1) x = capDiv D (fun _ => 1) x.1 := fun x hxne => by
              simp only [capDiv, div, outArcs_singleton, inArcs_singleton, Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one]
              congr 1
              · exact_mod_cast Finset.card_bij (fun a _ => a.1)
                  (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsrcB a).symm.trans (congrArg Subtype.val (Finset.mem_filter.mp ha).2)⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun a ha => ⟨⟨a, hinc_inner x.1 x.2 hxne a (Or.inl (Finset.mem_filter.mp ha).2)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ((hsrcB _).trans (Finset.mem_filter.mp ha).2)⟩, rfl⟩)
              · exact_mod_cast Finset.card_bij (fun a _ => a.1)
                  (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (htgtB a).symm.trans (congrArg Subtype.val (Finset.mem_filter.mp ha).2)⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun a ha => ⟨⟨a, hinc_inner x.1 x.2 hxne a (Or.inr (Finset.mem_filter.mp ha).2)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext ((htgtB _).trans (Finset.mem_filter.mp ha).2)⟩, rfl⟩)
            have hrem_le : remSum 3 DB (fun _ => 1) ≤ 2 + remSum 3 D (fun _ => 1) := by
              dsimp only [remSum]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v₀, hv0W1⟩ : {v : V // v ∈ W₁}))]
              have hv0_le2 : (capDiv DB (fun _ => 1) ⟨v₀, hv0W1⟩ % ((3 : ℕ) : ℤ)).toNat ≤ 2 := by omega
              have hrest : ∑ x ∈ Finset.univ.erase (⟨v₀, hv0W1⟩ : {v : V // v ∈ W₁}), (capDiv DB (fun _ => 1) x % ((3 : ℕ) : ℤ)).toNat ≤
                  ∑ v : V, (capDiv D (fun _ => 1) v % ((3 : ℕ) : ℤ)).toNat := by
                calc ∑ x ∈ Finset.univ.erase (⟨v₀, hv0W1⟩ : {v : V // v ∈ W₁}), (capDiv DB (fun _ => 1) x % ((3 : ℕ) : ℤ)).toNat
                    = ∑ x ∈ Finset.univ.erase (⟨v₀, hv0W1⟩ : {v : V // v ∈ W₁}), (capDiv D (fun _ => 1) x.1 % ((3 : ℕ) : ℤ)).toNat :=
                        Finset.sum_congr rfl fun x hx => by rw [hdiv_eq x (fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h))]
                  _ = ∑ v ∈ (Finset.univ.erase (⟨v₀, hv0W1⟩ : {v : V // v ∈ W₁})).image Subtype.val, (capDiv D (fun _ => 1) v % ((3 : ℕ) : ℤ)).toNat :=
                        (Finset.sum_image (f := fun v : V => (capDiv D (fun _ => 1) v % ((3 : ℕ) : ℤ)).toNat) (fun _ _ _ _ h => Subtype.ext h)).symm
                  _ ≤ ∑ v : V, (capDiv D (fun _ => 1) v % ((3 : ℕ) : ℤ)).toNat :=
                        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              omega
            have h1 := remSum_eq_k_mul_rho (by decide : 0 < 3) DB (fun _ => 1)
            have h2 := remSum_eq_k_mul_rho (by decide : 0 < 3) D (fun _ => 1)
            omega
        have hVun : V₁ ∪ V₂ = Finset.univ := by
          ext v; simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
          by_cases h : v ∈ C₁; exact Or.inl (Or.inr h); exact Or.inr h
        have hVinter : V₁ ∩ V₂ = {v₀} := by
          ext v; simp only [V₁, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hv0_notC1⟩⟩
        have hno_all : ∀ a : A, (D.src a ∈ V₁ ∧ D.tgt a ∈ V₁) ∨ (D.src a ∈ V₂ ∧ D.tgt a ∈ V₂) := fun a => by
          rcases Finset.mem_union.mp (hA_un ▸ Finset.mem_univ a) with h1 | h2
          · exact Or.inl (Finset.mem_filter.mp h1).2
          · exact Or.inr (Finset.mem_filter.mp h2).2
        obtain ⟨htau1, hrho1⟩ := hblock V₁ V₂ A₁ (Finset.mem_insert_self _ _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0_notC1⟩)
          hVun hVinter rfl hno_all D₁ (fun _ => rfl) (fun _ => rfl)
        obtain ⟨htau2, hrho2⟩ := hblock V₂ V₁ A₂ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0_notC1⟩) (Finset.mem_insert_self _ _)
          (Finset.union_comm V₁ V₂ ▸ hVun) (Finset.inter_comm V₁ V₂ ▸ hVinter) rfl (fun a => (hno_all a).symm)
          D₂ (fun _ => rfl) (fun _ => rfl)
        obtain ⟨F10, F11, F12, hd101, hd102, hd112, hu1, hs10, hs11, hs12⟩ :=
          ih V₁.card hV1_lt D₁ (Fintype.card_coe V₁) htau1 (hrho1.trans hrho)
        obtain ⟨F20, F21, F22, hd201, hd202, hd212, hu2, hs20, hs21, hs22⟩ :=
          ih V₂.card hV2_lt D₂ (Fintype.card_coe V₂) htau2 (hrho2.trans hrho)
        let glue : Finset {a : A // a ∈ A₁} → Finset {a : A // a ∈ A₂} → Finset A :=
          fun G₁ G₂ => G₁.image Subtype.val ∪ G₂.image Subtype.val
        have hglue_strong : ∀ (G₁ : Finset {a : A // a ∈ A₁}) (G₂ : Finset {a : A // a ∈ A₂}),
            IsStrongReorientation D₁ (fun a => decide (a ∈ G₁)) →
            IsStrongReorientation D₂ (fun a => decide (a ∈ G₂)) →
            IsStrongReorientation D (fun a => decide (a ∈ glue G₁ G₂)) := by
          intro G₁ G₂ hG1 hG2 U hUne hUnu
          let U₁ : Finset {v : V // v ∈ V₁} := Finset.univ.filter fun x => x.1 ∈ U
          let U₂ : Finset {v : V // v ∈ V₂} := Finset.univ.filter fun x => x.1 ∈ U
          have hlift1 : ∀ a : {a : A // a ∈ A₁}, a ∈ outArcs (reorient D₁ (fun b => decide (b ∈ G₁))) U₁ →
              a.1 ∈ outArcs (reorient D (fun b => decide (b ∈ glue G₁ G₂))) U := fun a ha => by
            have hiff : a.1 ∈ glue G₁ G₂ ↔ a ∈ G₁ := by
              simp only [glue, Finset.mem_union, Finset.mem_image]
              exact ⟨fun h => h.elim (fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb)
                (fun ⟨b, _, hba⟩ => (Finset.disjoint_left.mp hA_disj a.2 (hba ▸ b.2)).elim),
                fun h => Or.inl ⟨a, h, rfl⟩⟩
            rw [mem_outArcs] at ha ⊢
            by_cases hG : a ∈ G₁
            · have hG' : a.1 ∈ glue G₁ G₂ := hiff.mpr hG
              simp only [reorient, decide_eq_true hG, decide_eq_true hG', ite_true, U₁, Finset.mem_filter,
                Finset.mem_univ, true_and] at ha ⊢
              exact ha
            · have hG' : a.1 ∉ glue G₁ G₂ := fun hm => hG (hiff.mp hm)
              simp only [reorient, decide_eq_false hG, decide_eq_false hG', U₁, Finset.mem_filter,
                Finset.mem_univ, true_and] at ha ⊢
              exact ha
          have hlift2 : ∀ a : {a : A // a ∈ A₂}, a ∈ outArcs (reorient D₂ (fun b => decide (b ∈ G₂))) U₂ →
              a.1 ∈ outArcs (reorient D (fun b => decide (b ∈ glue G₁ G₂))) U := fun a ha => by
            have hiff : a.1 ∈ glue G₁ G₂ ↔ a ∈ G₂ := by
              simp only [glue, Finset.mem_union, Finset.mem_image]
              exact ⟨fun h => h.elim (fun ⟨b, _, hba⟩ => (Finset.disjoint_left.mp hA_disj (hba ▸ b.2) a.2).elim)
                (fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb),
                fun h => Or.inr ⟨a, h, rfl⟩⟩
            rw [mem_outArcs] at ha ⊢
            by_cases hG : a ∈ G₂
            · have hG' : a.1 ∈ glue G₁ G₂ := hiff.mpr hG
              simp only [reorient, decide_eq_true hG, decide_eq_true hG', ite_true, U₂, Finset.mem_filter,
                Finset.mem_univ, true_and] at ha ⊢
              exact ha
            · have hG' : a.1 ∉ glue G₁ G₂ := fun hm => hG (hiff.mp hm)
              simp only [reorient, decide_eq_false hG, decide_eq_false hG', U₂, Finset.mem_filter,
                Finset.mem_univ, true_and] at ha ⊢
              exact ha
          by_cases h1 : U₁.Nonempty ∧ U₁ ≠ Finset.univ
          · obtain ⟨a, ha⟩ := hG1 U₁ h1.1 h1.2; exact ⟨a.1, hlift1 a ha⟩
          · have h2 : U₂.Nonempty ∧ U₂ ≠ Finset.univ := by
              by_cases h1e : U₁.Nonempty
              · have h1u : U₁ = Finset.univ := not_not.mp fun h => h1 ⟨h1e, h⟩
                have hv0_in1 : (⟨v₀, Finset.mem_insert_self _ _⟩ : {v : V // v ∈ V₁}) ∈ U₁ := h1u ▸ Finset.mem_univ _
                have hv0U : v₀ ∈ U := (Finset.mem_filter.mp hv0_in1).2
                obtain ⟨w, hw⟩ := exists_not_mem_of_ne_univ hUnu
                have hwV2 : w ∈ V₂ := (Finset.mem_union.mp (hVun ▸ Finset.mem_univ w)).resolve_left fun hw1 =>
                  hw (Finset.mem_filter.mp (show (⟨w, hw1⟩ : {v : V // v ∈ V₁}) ∈ U₁ from h1u ▸ Finset.mem_univ _)).2
                exact ⟨⟨⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0_notC1⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0U⟩⟩,
                  fun h2u => hw (Finset.mem_filter.mp (show (⟨w, hwV2⟩ : {v : V // v ∈ V₂}) ∈ U₂ from h2u ▸ Finset.mem_univ _)).2⟩
              · have hv0NotU : v₀ ∉ U := fun h => h1e ⟨⟨v₀, Finset.mem_insert_self _ _⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
                obtain ⟨w, hw⟩ := hUne
                have hwV2 : w ∈ V₂ := (Finset.mem_union.mp (hVun ▸ Finset.mem_univ w)).resolve_left fun hw1 =>
                  h1e ⟨⟨w, hw1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
                exact ⟨⟨⟨w, hwV2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩,
                  fun h2u => hv0NotU (Finset.mem_filter.mp (show (⟨v₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv0_notC1⟩⟩ : {v : V // v ∈ V₂}) ∈ U₂ from h2u ▸ Finset.mem_univ _)).2⟩
            obtain ⟨a, ha⟩ := hG2 U₂ h2.1 h2.2; exact ⟨a.1, hlift2 a ha⟩
        have hglue_disj : ∀ (G₁ H₁ : Finset {a : A // a ∈ A₁}) (G₂ H₂ : Finset {a : A // a ∈ A₂}),
            Disjoint G₁ H₁ → Disjoint G₂ H₂ → Disjoint (glue G₁ G₂) (glue H₁ H₂) := fun G₁ H₁ G₂ H₂ hd1 hd2 =>
          Finset.disjoint_left.mpr fun a h1 h2 => by
            rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
            · rcases Finset.mem_image.mp h1' with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨y, hy, hyx⟩
              exact Finset.disjoint_left.mp hd1 hx (Subtype.ext hyx ▸ hy)
            · rcases Finset.mem_image.mp h1' with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨y, _, hyx⟩
              exact Finset.disjoint_left.mp hA_disj x.2 (hyx ▸ y.2)
            · rcases Finset.mem_image.mp h1' with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨y, _, hyx⟩
              exact Finset.disjoint_left.mp hA_disj (hyx ▸ y.2) x.2
            · rcases Finset.mem_image.mp h1' with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp h2' with ⟨y, hy, hyx⟩
              exact Finset.disjoint_left.mp hd2 hx (Subtype.ext hyx ▸ hy)
        refine ⟨glue F10 F20, glue F11 F21, glue F12 F22,
          hglue_disj _ _ _ _ hd101 hd201, hglue_disj _ _ _ _ hd102 hd202, hglue_disj _ _ _ _ hd112 hd212,
          ?_, hglue_strong _ _ hs10 hs20, hglue_strong _ _ hs11 hs21, hglue_strong _ _ hs12 hs22⟩
        ext a; simp only [glue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
        rcases Finset.mem_union.mp (hA_un ▸ Finset.mem_univ a) with hA1 | hA2
        · rcases Finset.mem_union.mp (hu1 ▸ Finset.mem_univ (⟨a, hA1⟩ : {x : A // x ∈ A₁})) with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · exact Or.inl (Or.inl (Or.inl ⟨⟨a, hA1⟩, h0, rfl⟩))
            · exact Or.inl (Or.inr (Or.inl ⟨⟨a, hA1⟩, h1, rfl⟩))
          · exact Or.inr (Or.inl ⟨⟨a, hA1⟩, h2, rfl⟩)
        · rcases Finset.mem_union.mp (hu2 ▸ Finset.mem_univ (⟨a, hA2⟩ : {x : A // x ∈ A₂})) with h01 | h2
          · rcases Finset.mem_union.mp h01 with h0 | h1
            · exact Or.inl (Or.inl (Or.inr ⟨⟨a, hA2⟩, h0, rfl⟩))
            · exact Or.inl (Or.inr (Or.inr ⟨⟨a, hA2⟩, h1, rfl⟩))
          · exact Or.inr (Or.inr ⟨⟨a, hA2⟩, h2, rfl⟩)

/-- **Astra #117 Theorem A (Strong-Flip Form, Paper 5 Theorem 5.7):**
Every finite loopless digraph `D` with minimum dicut `≥ 3` and `min(ρ(3, D, 1), ρ(3, D.rev, 1)) ≤ 4`
partitions into three pairwise arc-disjoint strong flips (`HasThreeStrongFlips D`). -/
theorem three_strong_flips_of_min_rho_le_four {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (htau3 : ∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card)
    (hrho : min (rho 3 D (fun _ => 1)) (rho 3 D.rev (fun _ => 1)) ≤ 4) :
    HasThreeStrongFlips D := by
  rcases min_le_iff.mp hrho with h1 | h2
  · exact strong_flips_of_rho_le_four_aux (Fintype.card V) D rfl htau3 h1
  · have htau3_rev : ∀ U : Finset V, IsDicutShore D.rev U → 3 ≤ (dicut D.rev U).card := fun U hU => by
      have hUc_ne : Uᶜ.Nonempty := by obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU.2.1; exact ⟨v, Finset.mem_compl.mpr hv⟩
      have hUc_nu : Uᶜ ≠ Finset.univ := fun h => by obtain ⟨v, hv⟩ := hU.1; exact Finset.mem_compl.mp (h ▸ Finset.mem_univ v) hv
      have hUc_in : inArcs D Uᶜ = ∅ := by
        rw [← outArcs_eq_inArcs_compl]; convert hU.2.2 using 1; ext a; simp [MultiDigraph.rev, and_comm]
      have hcut_eq : dicut D.rev U = dicut D Uᶜ := by ext a; simp [MultiDigraph.rev, and_comm]
      rw [hcut_eq]; exact htau3 Uᶜ ⟨hUc_ne, hUc_nu, hUc_in⟩
    exact (hasThreeStrongFlips_rev_iff D).mp
      (strong_flips_of_rho_le_four_aux (Fintype.card V) D.rev rfl htau3_rev h2)

/-- **Astra #117 Theorem A (Paper 5 Theorem 5.7 — Exact Unweighted Woodall `k = 3` for `min(ρ, ρ^rev) ≤ 4`):**
Every finite loopless digraph `D` with a dicut (`HasDicut D`), `τ_dc(D, 1) ≥ 3`, and
`min(ρ(3, D, 1), ρ(3, D.rev, 1)) ≤ 4` packs three pairwise arc-disjoint dijoins (`3 ≤ ν_dj(D, 1)`). -/
theorem woodall_k3_of_rho_le_four {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hD : HasDicut D)
    (htau : 3 ≤ tauDC D (fun _ => 1))
    (hrho : min (rho 3 D (fun _ => 1)) (rho 3 D.rev (fun _ => 1)) ≤ 4) :
    3 ≤ nuDJ D (fun _ => 1) := by
  have htau3 : ∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card := fun U hU => by
    have h := htau.trans (tauDC_le (w := fun _ => 1) hU)
    simpa [cutCap] using h
  exact (le_nuDJ_iff hD).mpr
    (hasDijoinPacking_three_of_strongFlips D (three_strong_flips_of_min_rho_le_four D htau3 hrho))

/-- **Exact Equality at `τ_dc(D, 1) = 3`:** `ν_dj(D, 1) = 3` whenever `min(ρ(3, D, 1), ρ(3, D.rev, 1)) ≤ 4`. -/
theorem woodall_k3_eq_of_rho_le_four {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hD : HasDicut D)
    (htau : tauDC D (fun _ => 1) = 3)
    (hrho : min (rho 3 D (fun _ => 1)) (rho 3 D.rev (fun _ => 1)) ≤ 4) :
    nuDJ D (fun _ => 1) = 3 :=
  le_antisymm ((weak_duality (fun _ => 1) hD).trans (le_of_eq htau))
    (woodall_k3_of_rho_le_four D hD (le_of_eq htau.symm) hrho)

/-- **Paper 5 Theorem 5.7 Corollary (`N_{≠0}(3, D, 1) ≤ 9`):**
Every finite loopless digraph with `τ_dc(D, 1) ≥ 3` and at most `9` vertices of divergence
`≢ 0 (mod 3)` admits three pairwise arc-disjoint strong flips and `3 ≤ ν_dj(D, 1)`. -/
theorem woodall_k3_of_nonDivCount_le_nine {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hD : HasDicut D)
    (htau : 3 ≤ tauDC D (fun _ => 1))
    (hN : nonDivCount 3 D (fun _ => 1) ≤ 9) :
    HasThreeStrongFlips D ∧ 3 ≤ nuDJ D (fun _ => 1) := by
  have hrho : min (rho 3 D (fun _ => 1)) (rho 3 D.rev (fun _ => 1)) ≤ 4 := by
    have := min_rho_le_half_nonDivCount (by decide : 0 < 3) D (fun _ => 1); omega
  have htau3 : ∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card := fun U hU => by
    have h := htau.trans (tauDC_le (w := fun _ => 1) hU)
    simpa [cutCap] using h
  exact ⟨three_strong_flips_of_min_rho_le_four D htau3 hrho, woodall_k3_of_rho_le_four D hD htau hrho⟩

/-- **Positive-Capacity Weighted Corollary (`∀ a, 1 ≤ w a`):**
Expanding each arc `a` into `w a ≥ 1` parallel unit arcs preserves dicut shores, capacities,
divergences, and `ρ(3, ·)`, yielding exact `3 ≤ ν_dj(D, w)` whenever `min(ρ(3, D, w), ρ(3, D.rev, w)) ≤ 4`. -/
theorem woodall_k3_pos_weighted_of_rho_le_four {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (w : A → ℕ)
    (hw : ∀ a : A, 1 ≤ w a) (hD : HasDicut D)
    (htau : 3 ≤ tauDC D w)
    (hrho : min (rho 3 D w) (rho 3 D.rev w) ≤ 4) :
    3 ≤ nuDJ D w := by
  let Aw := Σ a : A, Fin (w a)
  let Dw : MultiDigraph V Aw := ⟨fun x => D.src x.1, fun x => D.tgt x.1, fun x => D.loopless x.1⟩
  have hshore_iff : ∀ U : Finset V, IsDicutShore Dw U ↔ IsDicutShore D U := fun U => by
    refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩⟩
    · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have hm : (⟨a, ⟨0, hw a⟩⟩ : Aw) ∈ inArcs Dw U := mem_inArcs.mpr (mem_inArcs (D := D).mp ha)
      rw [h3] at hm; exact Finset.notMem_empty _ hm
    · rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hm : x.1 ∈ inArcs D U := mem_inArcs.mpr (mem_inArcs (D := Dw).mp hx)
      rw [h3] at hm; exact Finset.notMem_empty _ hm
  have hcut_eq : ∀ U : Finset V, (dicut Dw U).card = cutCap D w U := fun U => by
    dsimp only [cutCap]
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (s := dicut Dw U) (t := dicut D U)
      (fun x hx => mem_outArcs.mpr (mem_outArcs (D := Dw).mp hx))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Fintype.card_fin (w a), ← Finset.card_univ]
    refine Finset.card_bij (fun (x : Aw) hx => (Finset.mem_filter.mp hx).2 ▸ x.2)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
        have h1 : a₁ = a := (Finset.mem_filter.mp hx₁).2; have h2 : a₂ = a := (Finset.mem_filter.mp hx₂).2
        subst h1; subst h2; exact Sigma.ext rfl (heq_of_eq heq))
      (fun b _ => ⟨⟨a, b⟩, Finset.mem_filter.mpr ⟨mem_outArcs.mpr (mem_outArcs (D := D).mp ha), rfl⟩, rfl⟩)
  have hdiv_eq : ∀ v : V, capDiv Dw (fun _ => 1) v = capDiv D w v := fun v => by
    have hout : ((outArcs Dw {v}).card : ℤ) = ∑ a ∈ outArcs D {v}, (w a : ℤ) := by
      have := hcut_eq {v}; dsimp only [cutCap] at this; exact_mod_cast this
    have hin : ((inArcs Dw {v}).card : ℤ) = ∑ a ∈ inArcs D {v}, (w a : ℤ) := by
      rw [inArcs_eq_outArcs_compl, inArcs_eq_outArcs_compl]
      have := hcut_eq {v}ᶜ; dsimp only [cutCap] at this; exact_mod_cast this
    simp only [capDiv, div, Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one, hout, hin]
  have hrho_eq : rho 3 Dw (fun _ => 1) = rho 3 D w := by
    dsimp only [rho, remSum]; congr 1; exact Finset.sum_congr rfl fun v _ => by rw [hdiv_eq v]
  have hrho_rev_eq : rho 3 Dw.rev (fun _ => 1) = rho 3 D.rev w := by
    have hdiv_rev : ∀ v : V, capDiv Dw.rev (fun _ => 1) v = capDiv D.rev w v := fun v => by
      have h1 : capDiv Dw.rev (fun _ => 1) v = -capDiv Dw (fun _ => 1) v := by
        simp [capDiv, div, MultiDigraph.rev, outArcs_singleton, inArcs_singleton]
      have h2 : capDiv D.rev w v = -capDiv D w v := by
        simp [capDiv, div, MultiDigraph.rev, outArcs_singleton, inArcs_singleton]
      rw [h1, h2, hdiv_eq v]
    dsimp only [rho, remSum]; congr 1; exact Finset.sum_congr rfl fun v _ => by rw [hdiv_rev v]
  have htau3_w : ∀ U : Finset V, IsDicutShore Dw U → 3 ≤ (dicut Dw U).card := fun U hU => by
    rw [hcut_eq U]; exact htau.trans (tauDC_le ((hshore_iff U).mp hU))
  obtain ⟨Jw, hJw_dij, hJw_cap⟩ := hasDijoinPacking_three_of_strongFlips Dw
    (three_strong_flips_of_min_rho_le_four Dw htau3_w (by rw [hrho_eq, hrho_rev_eq]; exact hrho))
  refine (le_nuDJ_iff hD).mpr ⟨fun i => (Jw i).image Sigma.fst, fun i U hU => ?_, fun a => ?_⟩
  · obtain ⟨x, hx⟩ := hJw_dij i U ((hshore_iff U).mpr hU)
    rcases Finset.mem_inter.mp hx with ⟨hxJ, hxCut⟩
    exact ⟨x.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hxJ, mem_outArcs.mpr (mem_outArcs (D := Dw).mp hxCut)⟩⟩
  · calc (∑ i : Fin 3, if a ∈ (Jw i).image Sigma.fst then 1 else 0)
        ≤ ∑ i : Fin 3, ((Jw i).filter fun x : Aw => x.1 = a).card := Finset.sum_le_sum fun i _ => by
            split_ifs with h
            · rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
              exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
            · exact Nat.zero_le _
      _ = ∑ i : Fin 3, ∑ b : Fin (w a), (if (⟨a, b⟩ : Aw) ∈ Jw i then 1 else 0) :=
            Finset.sum_congr rfl fun i _ => by
              rw [← Finset.card_filter]
              refine Finset.card_bij (fun x hx => (Finset.mem_filter.mp hx).2 ▸ x.2)
                (fun x hx => by
                  rcases x with ⟨a', b'⟩; have ha' : a' = a := (Finset.mem_filter.mp hx).2; subst ha'
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
                (fun x₁ hx₁ x₂ hx₂ heq => by
                  rcases x₁ with ⟨a₁, b₁⟩; rcases x₂ with ⟨a₂, b₂⟩
                  have h1 : a₁ = a := (Finset.mem_filter.mp hx₁).2; have h2 : a₂ = a := (Finset.mem_filter.mp hx₂).2
                  subst h1; subst h2; exact Sigma.ext rfl (heq_of_eq heq))
                (fun b hb => ⟨⟨a, b⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩, rfl⟩)
      _ = ∑ b : Fin (w a), ∑ i : Fin 3, (if (⟨a, b⟩ : Aw) ∈ Jw i then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ _b : Fin (w a), 1 := Finset.sum_le_sum fun b _ => hJw_cap ⟨a, b⟩
      _ = w a := by simp

/-! ### Block-Local Reversal & Cut-Vertex Gluing (General `k`-Dijoin Packing & Per-Block `min(ρ, ρ^rev) ≤ 4`) -/

/-- Reversing all arcs of a digraph preserves `k`-dijoin packings for every capacity `w` and `k`. -/
theorem hasDijoinPacking_rev_iff {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ) :
    HasDijoinPacking D.rev w k ↔ HasDijoinPacking D w k := by
  have hshore : ∀ (G : MultiDigraph V A) (U : Finset V),
      IsDicutShore G.rev U ↔ IsDicutShore G Uᶜ := fun G U => by
    constructor <;> rintro ⟨h1, h2, h3⟩
    · refine ⟨?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ h2
        exact ⟨v, Finset.mem_compl.mpr hv⟩
      · intro hu
        obtain ⟨v, hv⟩ := h1
        exact Finset.mem_compl.mp (hu ▸ Finset.mem_univ v) hv
      · rw [← outArcs_eq_inArcs_compl]; convert h3 using 1; ext a; simp [MultiDigraph.rev, and_comm]
    · refine ⟨?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ h2
        exact ⟨v, by simpa using hv⟩
      · intro hu
        obtain ⟨v, hv⟩ := h1
        exact Finset.mem_compl.mp hv (hu ▸ Finset.mem_univ v)
      · have h3' : outArcs G U = ∅ := by rwa [outArcs_eq_inArcs_compl]
        convert h3' using 1; ext a; simp [MultiDigraph.rev, and_comm]
  have hdij : ∀ (G : MultiDigraph V A) (J : Finset A), IsDijoin G.rev J ↔ IsDijoin G J := fun G J => by
    constructor
    · intro h U hU
      have hcut : dicut G.rev Uᶜ = dicut G U := by
        ext a; simp [MultiDigraph.rev, Finset.mem_compl, and_comm]
      rw [← hcut]
      exact h Uᶜ ((hshore G Uᶜ).mpr (by simpa using hU))
    · intro h U hU
      have hcut : dicut G.rev U = dicut G Uᶜ := by
        ext a; simp [MultiDigraph.rev, Finset.mem_compl, and_comm]
      rw [hcut]
      exact h Uᶜ ((hshore G U).mp hU)
  constructor <;> rintro ⟨J, hJ, hcap⟩
  · exact ⟨J, fun i => (hdij D (J i)).mp (hJ i), hcap⟩
  · exact ⟨J, fun i => (hdij D (J i)).mpr (hJ i), hcap⟩

/-- Induced subdigraph of `D` on a vertex subset `W ⊆ V` (retaining all arcs with both endpoints in `W`). -/
def induceSub {V A : Type*} (D : MultiDigraph V A) (W : Finset V) :
    MultiDigraph {v : V // v ∈ W} {a : A // D.src a ∈ W ∧ D.tgt a ∈ W} where
  src a := ⟨D.src a.1, a.2.1⟩
  tgt a := ⟨D.tgt a.1, a.2.2⟩
  loopless a h := D.loopless a.1 (congrArg Subtype.val h)

/-- Undirected reachability in the underlying graph of `D`. -/
def WeakReach {V A : Type*} (D : MultiDigraph V A) : V → V → Prop :=
  Relation.ReflTransGen fun x y => ∃ a : A, (D.src a = x ∧ D.tgt a = y) ∨ (D.src a = y ∧ D.tgt a = x)

/-- `D` is `2`-connected in its underlying undirected graph (`|V| ≥ 2`, weakly connected, and no
cut-vertex). -/
def IsTwoConn {V A : Type*} [Fintype V] (D : MultiDigraph V A) : Prop :=
  2 ≤ Fintype.card V ∧ (∀ u w : V, WeakReach D u w) ∧
    ∀ v₀ u w : V, u ≠ v₀ → w ≠ v₀ → UndirReachWithout D v₀ u w

/-- `B ⊆ V` is a `2`-connected block (inclusion-maximal `2`-connected induced subdigraph) of `D`. -/
def IsTwoConnBlock {V A : Type*} [Fintype V] [DecidableEq V] (D : MultiDigraph V A) (B : Finset V) : Prop :=
  IsTwoConn (induceSub D B) ∧ ∀ B' : Finset V, B ⊆ B' → IsTwoConn (induceSub D B') → B' = B

/-- **Cut-Vertex Gluing for Arbitrary `k`-Dijoin Packings (`w`-Capacitated):**
If `D` splits across a cut-vertex `v₀` into two subdigraphs on `V₁, V₂` (`V₁ ∪ V₂ = univ`,
`V₁ ∩ V₂ = {v₀}`, no arc crossing between `V₁ \ {v₀}` and `V₂ \ {v₀}`), and both pieces possess
`k`-dijoin packings for the restricted capacity `w`, then `D` admits a `k`-dijoin packing. -/
theorem hasDijoinPacking_of_cutVertex_split {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ)
    (v₀ : V) (V₁ V₂ : Finset V)
    (hVun : V₁ ∪ V₂ = Finset.univ) (hVinter : V₁ ∩ V₂ = {v₀})
    (hno_cross : ∀ a : A, (D.src a ∈ V₁ ∧ D.tgt a ∈ V₁) ∨ (D.src a ∈ V₂ ∧ D.tgt a ∈ V₂))
    (hpack₁ : HasDijoinPacking (induceSub D V₁) (fun a => w a.1) k)
    (hpack₂ : HasDijoinPacking (induceSub D V₂) (fun a => w a.1) k) :
    HasDijoinPacking D w k := by
  have hv0V1 : v₀ ∈ V₁ := (Finset.mem_inter.mp (hVinter ▸ Finset.mem_singleton_self v₀)).1
  have hv0V2 : v₀ ∈ V₂ := (Finset.mem_inter.mp (hVinter ▸ Finset.mem_singleton_self v₀)).2
  have hdisjA : ∀ a : A, ¬ ((D.src a ∈ V₁ ∧ D.tgt a ∈ V₁) ∧ (D.src a ∈ V₂ ∧ D.tgt a ∈ V₂)) := by
    rintro a ⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩
    have hs0 : D.src a = v₀ := Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨hs1, hs2⟩)
    have ht0 : D.tgt a = v₀ := Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨ht1, ht2⟩)
    exact D.loopless a (hs0.trans ht0.symm)
  obtain ⟨J₁, hJ₁_dij, hJ₁_cap⟩ := hpack₁
  obtain ⟨J₂, hJ₂_dij, hJ₂_cap⟩ := hpack₂
  let glue : Fin k → Finset A := fun i => (J₁ i).image Subtype.val ∪ (J₂ i).image Subtype.val
  refine ⟨glue, fun i U hU => ?_, fun a => ?_⟩
  · let U₁ : Finset {v : V // v ∈ V₁} := Finset.univ.filter fun x => x.1 ∈ U
    let U₂ : Finset {v : V // v ∈ V₂} := Finset.univ.filter fun x => x.1 ∈ U
    have hin1 : inArcs (induceSub D V₁) U₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      rcases mem_inArcs.mp ha with ⟨hs, ht⟩
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and, induceSub] at hs ht
      have hmem : a.1 ∈ inArcs D U := mem_inArcs.mpr ⟨hs, ht⟩
      rw [hU.2.2] at hmem; exact Finset.notMem_empty _ hmem
    have hin2 : inArcs (induceSub D V₂) U₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      rcases mem_inArcs.mp ha with ⟨hs, ht⟩
      simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and, induceSub] at hs ht
      have hmem : a.1 ∈ inArcs D U := mem_inArcs.mpr ⟨hs, ht⟩
      rw [hU.2.2] at hmem; exact Finset.notMem_empty _ hmem
    by_cases h1 : U₁.Nonempty ∧ U₁ ≠ Finset.univ
    · obtain ⟨a, ha⟩ := hJ₁_dij i U₁ ⟨h1.1, h1.2, hin1⟩
      rcases Finset.mem_inter.mp ha with ⟨haJ, haCut⟩
      rcases mem_outArcs.mp haCut with ⟨hs, ht⟩
      simp only [U₁, Finset.mem_filter, Finset.mem_univ, true_and, induceSub] at hs ht
      exact ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ haJ),
        mem_outArcs.mpr ⟨hs, ht⟩⟩⟩
    · have h2 : U₂.Nonempty ∧ U₂ ≠ Finset.univ := by
        by_cases h1e : U₁.Nonempty
        · have h1u : U₁ = Finset.univ := not_not.mp fun h => h1 ⟨h1e, h⟩
          have hv0U : v₀ ∈ U := (Finset.mem_filter.mp (show (⟨v₀, hv0V1⟩ : {v : V // v ∈ V₁}) ∈ U₁ from h1u ▸ Finset.mem_univ _)).2
          obtain ⟨y, hy⟩ := exists_not_mem_of_ne_univ hU.2.1
          have hyV2 : y ∈ V₂ := (Finset.mem_union.mp (hVun ▸ Finset.mem_univ y)).resolve_left fun hy1 =>
            hy (Finset.mem_filter.mp (show (⟨y, hy1⟩ : {v : V // v ∈ V₁}) ∈ U₁ from h1u ▸ Finset.mem_univ _)).2
          exact ⟨⟨⟨v₀, hv0V2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0U⟩⟩,
            fun h2u => hy (Finset.mem_filter.mp (show (⟨y, hyV2⟩ : {v : V // v ∈ V₂}) ∈ U₂ from h2u ▸ Finset.mem_univ _)).2⟩
        · have hv0NotU : v₀ ∉ U := fun h => h1e ⟨⟨v₀, hv0V1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          obtain ⟨y, hy⟩ := hU.1
          have hyV2 : y ∈ V₂ := (Finset.mem_union.mp (hVun ▸ Finset.mem_univ y)).resolve_left fun hy1 =>
            h1e ⟨⟨y, hy1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
          exact ⟨⟨⟨y, hyV2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩,
            fun h2u => hv0NotU (Finset.mem_filter.mp (show (⟨v₀, hv0V2⟩ : {v : V // v ∈ V₂}) ∈ U₂ from h2u ▸ Finset.mem_univ _)).2⟩
      obtain ⟨a, ha⟩ := hJ₂_dij i U₂ ⟨h2.1, h2.2, hin2⟩
      rcases Finset.mem_inter.mp ha with ⟨haJ, haCut⟩
      rcases mem_outArcs.mp haCut with ⟨hs, ht⟩
      simp only [U₂, Finset.mem_filter, Finset.mem_univ, true_and, induceSub] at hs ht
      exact ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ haJ),
        mem_outArcs.mpr ⟨hs, ht⟩⟩⟩
  · rcases hno_cross a with ha1 | ha2
    · have hmem : ∀ i : Fin k, a ∈ glue i ↔ (⟨a, ha1⟩ : {x : A // D.src x ∈ V₁ ∧ D.tgt x ∈ V₁}) ∈ J₁ i := fun i => by
        simp only [glue, Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨b, hb, hba⟩ => (Subtype.ext hba : b = ⟨a, ha1⟩) ▸ hb)
          (fun ⟨b, _, hba⟩ => (hdisjA a ⟨ha1, hba ▸ b.2⟩).elim),
          fun h => Or.inl ⟨⟨a, ha1⟩, h, rfl⟩⟩
      simpa [hmem] using hJ₁_cap ⟨a, ha1⟩
    · have hmem : ∀ i : Fin k, a ∈ glue i ↔ (⟨a, ha2⟩ : {x : A // D.src x ∈ V₂ ∧ D.tgt x ∈ V₂}) ∈ J₂ i := fun i => by
        simp only [glue, Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨b, _, hba⟩ => (hdisjA a ⟨hba ▸ b.2, ha2⟩).elim)
          (fun ⟨b, hb, hba⟩ => (Subtype.ext hba : b = ⟨a, ha2⟩) ▸ hb),
          fun h => Or.inr ⟨⟨a, ha2⟩, h, rfl⟩⟩
      simpa [hmem] using hJ₂_cap ⟨a, ha2⟩

/-- **Cut-Vertex Gluing for Three Pairwise Arc-Disjoint Strong Flips (No Global `ρ` Quantifier):**
If `D` splits across a cut-vertex `v₀` into `V₁, V₂`, and both `induceSub D V₁` and `induceSub D V₂`
possess three strong flips, then `D` possesses three strong flips. -/
theorem hasThreeStrongFlips_of_cutVertex_split {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (v₀ : V) (V₁ V₂ : Finset V)
    (hVun : V₁ ∪ V₂ = Finset.univ) (hVinter : V₁ ∩ V₂ = {v₀})
    (hno_cross : ∀ a : A, (D.src a ∈ V₁ ∧ D.tgt a ∈ V₁) ∨ (D.src a ∈ V₂ ∧ D.tgt a ∈ V₂))
    (h1 : HasThreeStrongFlips (induceSub D V₁))
    (h2 : HasThreeStrongFlips (induceSub D V₂)) :
    HasThreeStrongFlips D := by
  have hv0V1 : v₀ ∈ V₁ := (Finset.mem_inter.mp (hVinter ▸ Finset.mem_singleton_self v₀)).1
  have hv0V2 : v₀ ∈ V₂ := (Finset.mem_inter.mp (hVinter ▸ Finset.mem_singleton_self v₀)).2
  have hdisjA : ∀ a : A, ¬ ((D.src a ∈ V₁ ∧ D.tgt a ∈ V₁) ∧ (D.src a ∈ V₂ ∧ D.tgt a ∈ V₂)) := by
    rintro a ⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩
    have hs0 : D.src a = v₀ := Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨hs1, hs2⟩)
    have ht0 : D.tgt a = v₀ := Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨ht1, ht2⟩)
    exact D.loopless a (hs0.trans ht0.symm)
  obtain ⟨F10, F11, F12, hd101, hd102, hd112, hu1, hs10, hs11, hs12⟩ := h1
  obtain ⟨F20, F21, F22, hd201, hd202, hd212, hu2, hs20, hs21, hs22⟩ := h2
  let glue : Finset {a : A // D.src a ∈ V₁ ∧ D.tgt a ∈ V₁} →
      Finset {a : A // D.src a ∈ V₂ ∧ D.tgt a ∈ V₂} → Finset A :=
    fun G₁ G₂ => G₁.image Subtype.val ∪ G₂.image Subtype.val
  have hglue_strong : ∀ (G₁ : Finset {a : A // D.src a ∈ V₁ ∧ D.tgt a ∈ V₁})
      (G₂ : Finset {a : A // D.src a ∈ V₂ ∧ D.tgt a ∈ V₂}),
      IsStrongReorientation (induceSub D V₁) (fun a => decide (a ∈ G₁)) →
      IsStrongReorientation (induceSub D V₂) (fun a => decide (a ∈ G₂)) →
      IsStrongReorientation D (fun a => decide (a ∈ glue G₁ G₂)) := by
    intro G₁ G₂ hG1 hG2 U hUne hUnu
    let U₁ : Finset {v : V // v ∈ V₁} := Finset.univ.filter fun x => x.1 ∈ U
    let U₂ : Finset {v : V // v ∈ V₂} := Finset.univ.filter fun x => x.1 ∈ U
    have hlift1 : ∀ a : {a : A // D.src a ∈ V₁ ∧ D.tgt a ∈ V₁},
        a ∈ outArcs (reorient (induceSub D V₁) (fun b => decide (b ∈ G₁))) U₁ →
        a.1 ∈ outArcs (reorient D (fun b => decide (b ∈ glue G₁ G₂))) U := fun a ha => by
      have hiff : a.1 ∈ glue G₁ G₂ ↔ a ∈ G₁ := by
        simp only [glue, Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb)
          (fun ⟨b, _, hba⟩ => (hdisjA a.1 ⟨a.2, hba ▸ b.2⟩).elim),
          fun h => Or.inl ⟨a, h, rfl⟩⟩
      rw [mem_outArcs] at ha ⊢
      by_cases hG : a ∈ G₁
      · have hG' : a.1 ∈ glue G₁ G₂ := hiff.mpr hG
        simp only [reorient, induceSub, decide_eq_true hG, decide_eq_true hG', ite_true, U₁,
          Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      · have hG' : a.1 ∉ glue G₁ G₂ := fun hm => hG (hiff.mp hm)
        simp only [reorient, induceSub, decide_eq_false hG, decide_eq_false hG', U₁,
          Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
    have hlift2 : ∀ a : {a : A // D.src a ∈ V₂ ∧ D.tgt a ∈ V₂},
        a ∈ outArcs (reorient (induceSub D V₂) (fun b => decide (b ∈ G₂))) U₂ →
        a.1 ∈ outArcs (reorient D (fun b => decide (b ∈ glue G₁ G₂))) U := fun a ha => by
      have hiff : a.1 ∈ glue G₁ G₂ ↔ a ∈ G₂ := by
        simp only [glue, Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨b, _, hba⟩ => (hdisjA a.1 ⟨hba ▸ b.2, a.2⟩).elim)
          (fun ⟨b, hb, hba⟩ => Subtype.ext hba ▸ hb),
          fun h => Or.inr ⟨a, h, rfl⟩⟩
      rw [mem_outArcs] at ha ⊢
      by_cases hG : a ∈ G₂
      · have hG' : a.1 ∈ glue G₁ G₂ := hiff.mpr hG
        simp only [reorient, induceSub, decide_eq_true hG, decide_eq_true hG', ite_true, U₂,
          Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
      · have hG' : a.1 ∉ glue G₁ G₂ := fun hm => hG (hiff.mp hm)
        simp only [reorient, induceSub, decide_eq_false hG, decide_eq_false hG', U₂,
          Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ha
    by_cases hc1 : U₁.Nonempty ∧ U₁ ≠ Finset.univ
    · obtain ⟨a, ha⟩ := hG1 U₁ hc1.1 hc1.2; exact ⟨a.1, hlift1 a ha⟩
    · have hc2 : U₂.Nonempty ∧ U₂ ≠ Finset.univ := by
        by_cases h1e : U₁.Nonempty
        · have h1u : U₁ = Finset.univ := not_not.mp fun h => hc1 ⟨h1e, h⟩
          have hv0U : v₀ ∈ U := (Finset.mem_filter.mp (show (⟨v₀, hv0V1⟩ : {v : V // v ∈ V₁}) ∈ U₁ from h1u ▸ Finset.mem_univ _)).2
          obtain ⟨y, hy⟩ := exists_not_mem_of_ne_univ hUnu
          have hyV2 : y ∈ V₂ := (Finset.mem_union.mp (hVun ▸ Finset.mem_univ y)).resolve_left fun hy1 =>
            hy (Finset.mem_filter.mp (show (⟨y, hy1⟩ : {v : V // v ∈ V₁}) ∈ U₁ from h1u ▸ Finset.mem_univ _)).2
          exact ⟨⟨⟨v₀, hv0V2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0U⟩⟩,
            fun h2u => hy (Finset.mem_filter.mp (show (⟨y, hyV2⟩ : {v : V // v ∈ V₂}) ∈ U₂ from h2u ▸ Finset.mem_univ _)).2⟩
        · have hv0NotU : v₀ ∉ U := fun h => h1e ⟨⟨v₀, hv0V1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
          obtain ⟨y, hy⟩ := hUne
          have hyV2 : y ∈ V₂ := (Finset.mem_union.mp (hVun ▸ Finset.mem_univ y)).resolve_left fun hy1 =>
            h1e ⟨⟨y, hy1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
          exact ⟨⟨⟨y, hyV2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩,
            fun h2u => hv0NotU (Finset.mem_filter.mp (show (⟨v₀, hv0V2⟩ : {v : V // v ∈ V₂}) ∈ U₂ from h2u ▸ Finset.mem_univ _)).2⟩
      obtain ⟨a, ha⟩ := hG2 U₂ hc2.1 hc2.2; exact ⟨a.1, hlift2 a ha⟩
  have hglue_disj : ∀ (G₁ H₁ : Finset {a : A // D.src a ∈ V₁ ∧ D.tgt a ∈ V₁})
      (G₂ H₂ : Finset {a : A // D.src a ∈ V₂ ∧ D.tgt a ∈ V₂}),
      Disjoint G₁ H₁ → Disjoint G₂ H₂ → Disjoint (glue G₁ G₂) (glue H₁ H₂) := fun G₁ H₁ G₂ H₂ hd1 hd2 =>
    Finset.disjoint_left.mpr fun a h1' h2' => by
      rcases Finset.mem_union.mp h1' with h1'' | h1'' <;> rcases Finset.mem_union.mp h2' with h2'' | h2''
      · rcases Finset.mem_image.mp h1'' with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp h2'' with ⟨y, hy, hyx⟩
        exact Finset.disjoint_left.mp hd1 hx (Subtype.ext hyx ▸ hy)
      · rcases Finset.mem_image.mp h1'' with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2'' with ⟨y, _, hyx⟩
        exact hdisjA x.1 ⟨x.2, hyx ▸ y.2⟩
      · rcases Finset.mem_image.mp h1'' with ⟨x, _, rfl⟩; rcases Finset.mem_image.mp h2'' with ⟨y, _, hyx⟩
        exact hdisjA x.1 ⟨hyx ▸ y.2, x.2⟩
      · rcases Finset.mem_image.mp h1'' with ⟨x, hx, rfl⟩; rcases Finset.mem_image.mp h2'' with ⟨y, hy, hyx⟩
        exact Finset.disjoint_left.mp hd2 hx (Subtype.ext hyx ▸ hy)
  refine ⟨glue F10 F20, glue F11 F21, glue F12 F22,
    hglue_disj _ _ _ _ hd101 hd201, hglue_disj _ _ _ _ hd102 hd202, hglue_disj _ _ _ _ hd112 hd212,
    ?_, hglue_strong _ _ hs10 hs20, hglue_strong _ _ hs11 hs21, hglue_strong _ _ hs12 hs22⟩
  ext a; simp only [glue, Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
  rcases hno_cross a with hA1 | hA2
  · rcases Finset.mem_union.mp (hu1 ▸ Finset.mem_univ (⟨a, hA1⟩ : {x : A // D.src x ∈ V₁ ∧ D.tgt x ∈ V₁})) with h01 | h2'
    · rcases Finset.mem_union.mp h01 with h0 | h1'
      · exact Or.inl (Or.inl (Or.inl ⟨⟨a, hA1⟩, h0, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨⟨a, hA1⟩, h1', rfl⟩))
    · exact Or.inr (Or.inl ⟨⟨a, hA1⟩, h2', rfl⟩)
  · rcases Finset.mem_union.mp (hu2 ▸ Finset.mem_univ (⟨a, hA2⟩ : {x : A // D.src x ∈ V₂ ∧ D.tgt x ∈ V₂})) with h01 | h2'
    · rcases Finset.mem_union.mp h01 with h0 | h1'
      · exact Or.inl (Or.inl (Or.inr ⟨⟨a, hA2⟩, h0, rfl⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨⟨a, hA2⟩, h1', rfl⟩))
    · exact Or.inr (Or.inr ⟨⟨a, hA2⟩, h2', rfl⟩)

private lemma weakReach_map {W₁ B₁ W₂ B₂ : Type*} (G₁ : MultiDigraph W₁ B₁) (G₂ : MultiDigraph W₂ B₂)
    (fV : W₁ ≃ W₂) (fA : B₁ ≃ B₂)
    (hs : ∀ a, fV (G₁.src a) = G₂.src (fA a)) (ht : ∀ a, fV (G₁.tgt a) = G₂.tgt (fA a))
    {u w : W₁} (hr : WeakReach G₁ u w) : WeakReach G₂ (fV u) (fV w) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih.tail ⟨fA a, Or.inl ⟨(hs a).symm, (ht a).symm⟩⟩
    · exact ih.tail ⟨fA a, Or.inr ⟨(hs a).symm, (ht a).symm⟩⟩

private lemma undirReachWithout_map {W₁ B₁ W₂ B₂ : Type*} (G₁ : MultiDigraph W₁ B₁) (G₂ : MultiDigraph W₂ B₂)
    (fV : W₁ ≃ W₂) (fA : B₁ ≃ B₂)
    (hs : ∀ a, fV (G₁.src a) = G₂.src (fA a)) (ht : ∀ a, fV (G₁.tgt a) = G₂.tgt (fA a))
    {v₀ u w : W₁} (hr : UndirReachWithout G₁ v₀ u w) : UndirReachWithout G₂ (fV v₀) (fV u) (fV w) := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨hb, hc, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ih.tail ⟨fun h => hb (fV.injective h), fun h => hc (fV.injective h), fA a,
        Or.inl ⟨(hs a).symm, (ht a).symm⟩⟩
    · exact ih.tail ⟨fun h => hb (fV.injective h), fun h => hc (fV.injective h), fA a,
        Or.inr ⟨(hs a).symm, (ht a).symm⟩⟩

private lemma hasDijoinPacking_map {W₁ B₁ W₂ B₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype B₁] [DecidableEq B₁] [Fintype W₂] [DecidableEq W₂] [Fintype B₂] [DecidableEq B₂]
    (G₁ : MultiDigraph W₁ B₁) (G₂ : MultiDigraph W₂ B₂) (fV : W₁ ≃ W₂) (fA : B₁ ≃ B₂)
    (w₂ : B₂ → ℕ) (k : ℕ)
    (hs : ∀ a, fV (G₁.src a) = G₂.src (fA a)) (ht : ∀ a, fV (G₁.tgt a) = G₂.tgt (fA a))
    (hpack : HasDijoinPacking G₁ (fun a => w₂ (fA a)) k) : HasDijoinPacking G₂ w₂ k := by
  obtain ⟨J, hJdij, hJcap⟩ := hpack
  refine ⟨fun i => (J i).image fA, fun i U hU => ?_, fun b => ?_⟩
  · let U₁ : Finset W₁ := U.preimage fV fV.injective.injOn
    have hU₁ : IsDicutShore G₁ U₁ := by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨v, hv⟩ := hU.1; exact ⟨fV.symm v, by simp [U₁, hv]⟩
      · intro hu
        obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU.2.1
        exact hv (by simpa [U₁] using (hu ▸ Finset.mem_univ (fV.symm v) : fV.symm v ∈ U₁))
      · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
        rcases mem_inArcs.mp ha with ⟨hs', ht'⟩
        simp only [U₁, Finset.mem_preimage] at hs' ht'
        have hm : fA a ∈ inArcs G₂ U := mem_inArcs.mpr ⟨by rwa [← hs], by rwa [← ht]⟩
        rw [hU.2.2] at hm; exact Finset.notMem_empty _ hm
    obtain ⟨a, ha⟩ := hJdij i U₁ hU₁
    rcases Finset.mem_inter.mp ha with ⟨haJ, haCut⟩
    rcases mem_outArcs.mp haCut with ⟨hs', ht'⟩
    simp only [U₁, Finset.mem_preimage] at hs' ht'
    exact ⟨fA a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ haJ,
      mem_outArcs.mpr ⟨by rwa [← hs], by rwa [← ht]⟩⟩⟩
  · have hiff : ∀ i : Fin k, b ∈ (J i).image fA ↔ fA.symm b ∈ J i := fun i => by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, hab⟩ => (fA.symm_apply_eq.mpr hab.symm) ▸ ha, fun h => ⟨fA.symm b, h, fA.apply_symm_apply b⟩⟩
    simpa [hiff] using hJcap (fA.symm b)

private lemma hasThreeStrongFlips_map {W₁ B₁ W₂ B₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype B₁] [DecidableEq B₁] [Fintype W₂] [DecidableEq W₂] [Fintype B₂] [DecidableEq B₂]
    (G₁ : MultiDigraph W₁ B₁) (G₂ : MultiDigraph W₂ B₂) (fV : W₁ ≃ W₂) (fA : B₁ ≃ B₂)
    (hs : ∀ a, fV (G₁.src a) = G₂.src (fA a)) (ht : ∀ a, fV (G₁.tgt a) = G₂.tgt (fA a))
    (hfl : HasThreeStrongFlips G₁) : HasThreeStrongFlips G₂ := by
  obtain ⟨F₀, F₁, F₂, hd01, hd02, hd12, hu, hs0, hs1, hs2⟩ := hfl
  have hstr : ∀ F : Finset B₁, IsStrongReorientation G₁ (fun a => decide (a ∈ F)) →
      IsStrongReorientation G₂ (fun b => decide (b ∈ F.image fA)) := by
    intro F hF U hUne hUnu
    let U₁ : Finset W₁ := U.preimage fV fV.injective.injOn
    have hU₁ne : U₁.Nonempty := by obtain ⟨v, hv⟩ := hUne; exact ⟨fV.symm v, by simp [U₁, hv]⟩
    have hU₁nu : U₁ ≠ Finset.univ := fun hu' => by
      obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
      exact hv (by simpa [U₁] using (hu' ▸ Finset.mem_univ (fV.symm v) : fV.symm v ∈ U₁))
    obtain ⟨a, ha⟩ := hF U₁ hU₁ne hU₁nu
    refine ⟨fA a, mem_outArcs.mpr ?_⟩
    rw [mem_outArcs] at ha
    have hiff : fA a ∈ F.image fA ↔ a ∈ F := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, hxa⟩ => fA.injective hxa ▸ hx, fun h => ⟨a, h, rfl⟩⟩
    by_cases hmem : a ∈ F
    · have hmem' : fA a ∈ F.image fA := hiff.mpr hmem
      simp only [reorient, decide_eq_true hmem, decide_eq_true hmem', ite_true, U₁,
        Finset.mem_preimage] at ha ⊢
      rwa [← hs, ← ht]
    · have hmem' : fA a ∉ F.image fA := fun hm => hmem (hiff.mp hm)
      simp only [reorient, decide_eq_false hmem, decide_eq_false hmem', U₁,
        Finset.mem_preimage] at ha ⊢
      rwa [← hs, ← ht]
  refine ⟨F₀.image fA, F₁.image fA, F₂.image fA,
    disjoint_image_of_inj fA.injective hd01, disjoint_image_of_inj fA.injective hd02,
    disjoint_image_of_inj fA.injective hd12, ?_, hstr F₀ hs0, hstr F₁ hs1, hstr F₂ hs2⟩
  ext b; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
  rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ (fA.symm b)) with h01 | h2'
  · rcases Finset.mem_union.mp h01 with h0 | h1'
    · exact Or.inl (Or.inl ⟨fA.symm b, h0, fA.apply_symm_apply b⟩)
    · exact Or.inl (Or.inr ⟨fA.symm b, h1', fA.apply_symm_apply b⟩)
  · exact Or.inr ⟨fA.symm b, h2', fA.apply_symm_apply b⟩

/-- Helper: transport `IsTwoConn`, `HasDijoinPacking`, `HasThreeStrongFlips`, and `rho` across a
digraph isomorphism. -/
private lemma digraph_iso_transport {V₁ A₁ V₂ A₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype A₁] [DecidableEq A₁] [Fintype V₂] [DecidableEq V₂] [Fintype A₂] [DecidableEq A₂]
    (D₁ : MultiDigraph V₁ A₁) (D₂ : MultiDigraph V₂ A₂)
    (eV : V₁ ≃ V₂) (eA : A₁ ≃ A₂)
    (hsrc : ∀ a : A₁, eV (D₁.src a) = D₂.src (eA a))
    (htgt : ∀ a : A₁, eV (D₁.tgt a) = D₂.tgt (eA a)) :
    (IsTwoConn D₁ ↔ IsTwoConn D₂) ∧
    (∀ (w₂ : A₂ → ℕ) (k : ℕ), HasDijoinPacking D₁ (fun a => w₂ (eA a)) k ↔ HasDijoinPacking D₂ w₂ k) ∧
    (HasThreeStrongFlips D₁ ↔ HasThreeStrongFlips D₂) ∧
    (rho 3 D₁ (fun _ => 1) = rho 3 D₂ (fun _ => 1)) ∧
    (rho 3 D₁.rev (fun _ => 1) = rho 3 D₂.rev (fun _ => 1)) := by
  have hsrc_symm : ∀ a : A₂, eV.symm (D₂.src a) = D₁.src (eA.symm a) := fun a => by
    apply eV.injective; rw [eV.apply_symm_apply, hsrc, eA.apply_symm_apply]
  have htgt_symm : ∀ a : A₂, eV.symm (D₂.tgt a) = D₁.tgt (eA.symm a) := fun a => by
    apply eV.injective; rw [eV.apply_symm_apply, htgt, eA.apply_symm_apply]
  have h2c : IsTwoConn D₁ ↔ IsTwoConn D₂ := by
    constructor <;> rintro ⟨hc, hr, hrw⟩
    · refine ⟨by rwa [← Fintype.card_congr eV], fun u w => ?_, fun v₀ u w hu hw => ?_⟩
      · simpa using weakReach_map D₁ D₂ eV eA hsrc htgt (hr (eV.symm u) (eV.symm w))
      · simpa using undirReachWithout_map D₁ D₂ eV eA hsrc htgt
          (hrw (eV.symm v₀) (eV.symm u) (eV.symm w)
            (fun h => hu (by simpa using congrArg eV h))
            (fun h => hw (by simpa using congrArg eV h)))
    · refine ⟨by rwa [Fintype.card_congr eV], fun u w => ?_, fun v₀ u w hu hw => ?_⟩
      · simpa using weakReach_map D₂ D₁ eV.symm eA.symm hsrc_symm htgt_symm (hr (eV u) (eV w))
      · simpa using undirReachWithout_map D₂ D₁ eV.symm eA.symm hsrc_symm htgt_symm
          (hrw (eV v₀) (eV u) (eV w) (fun h => hu (eV.injective h)) (fun h => hw (eV.injective h)))
  have hrho_eq : ∀ (G₁ : MultiDigraph V₁ A₁) (G₂ : MultiDigraph V₂ A₂),
      (∀ a, eV (G₁.src a) = G₂.src (eA a)) → (∀ a, eV (G₁.tgt a) = G₂.tgt (eA a)) →
      rho 3 G₁ (fun _ => 1) = rho 3 G₂ (fun _ => 1) := by
    intro G₁ G₂ hs ht
    have hdiv : ∀ v : V₁, capDiv G₁ (fun _ => 1) v = capDiv G₂ (fun _ => 1) (eV v) := fun v => by
      simp only [capDiv, div, outArcs_singleton, inArcs_singleton, Finset.sum_const, nsmul_eq_mul,
        Nat.cast_one, mul_one]
      congr 1
      · exact_mod_cast Finset.card_bij (fun a _ => eA a)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hs, (Finset.mem_filter.mp ha).2]⟩)
          (fun _ _ _ _ h => eA.injective h)
          (fun b hb => ⟨eA.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            eV.injective (by rw [hs, eA.apply_symm_apply, (Finset.mem_filter.mp hb).2])⟩, eA.apply_symm_apply b⟩)
      · exact_mod_cast Finset.card_bij (fun a _ => eA a)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← ht, (Finset.mem_filter.mp ha).2]⟩)
          (fun _ _ _ _ h => eA.injective h)
          (fun b hb => ⟨eA.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            eV.injective (by rw [ht, eA.apply_symm_apply, (Finset.mem_filter.mp hb).2])⟩, eA.apply_symm_apply b⟩)
    dsimp only [rho, remSum]
    congr 1
    rw [← Equiv.sum_comp eV fun v => (capDiv G₂ (fun _ => 1) v % ((3 : ℕ) : ℤ)).toNat]
    exact Finset.sum_congr rfl fun v _ => by rw [hdiv v]
  refine ⟨h2c, fun w₂ k => ⟨hasDijoinPacking_map D₁ D₂ eV eA w₂ k hsrc htgt, ?_⟩,
    ⟨hasThreeStrongFlips_map D₁ D₂ eV eA hsrc htgt,
     hasThreeStrongFlips_map D₂ D₁ eV.symm eA.symm hsrc_symm htgt_symm⟩,
    hrho_eq D₁ D₂ hsrc htgt, hrho_eq D₁.rev D₂.rev htgt hsrc⟩
  intro h
  have h' : HasDijoinPacking D₂ (fun a => w₂ (eA (eA.symm a))) k := by simpa using h
  exact hasDijoinPacking_map D₂ D₁ eV.symm eA.symm (fun a => w₂ (eA a)) k hsrc_symm htgt_symm h'

private lemma weakReach_symm {W B : Type*} {G : MultiDigraph W B} {x y : W} (hr : WeakReach G x y) :
    WeakReach G y x := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, h | h⟩
    · exact Relation.ReflTransGen.head ⟨e, Or.inr h⟩ ih
    · exact Relation.ReflTransGen.head ⟨e, Or.inl h⟩ ih

/-- Cut-vertex block-heredity lemma: if `D` is weakly connected and splits at a cut-vertex `v₀`
into `V₁, V₂`, then:
(a) `induceSub D V₁` is weakly connected;
(b) every `2`-connected block `B₁` of `induceSub D V₁` lifts to a `2`-connected block
    `B = B₁.image Subtype.val` of `D` with `induceSub (induceSub D V₁) B₁ ≅ induceSub D B`. -/
private lemma cutVertex_piece_weak_and_blocks {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hconn : ∀ u w : V, WeakReach D u w)
    (v₀ : V) (V₁ V₂ : Finset V)
    (_hVun : V₁ ∪ V₂ = Finset.univ) (hVinter : V₁ ∩ V₂ = {v₀})
    (hno_cross : ∀ a : A, (D.src a ∈ V₁ ∧ D.tgt a ∈ V₁) ∨ (D.src a ∈ V₂ ∧ D.tgt a ∈ V₂)) :
    (∀ u w : {v : V // v ∈ V₁}, WeakReach (induceSub D V₁) u w) ∧
    (∀ B₁ : Finset {v : V // v ∈ V₁}, IsTwoConnBlock (induceSub D V₁) B₁ →
      IsTwoConnBlock D (B₁.image Subtype.val) ∧
      ∃ (eV : {v : {x : V // x ∈ V₁} // v ∈ B₁} ≃ {v : V // v ∈ B₁.image Subtype.val})
        (eA : {a : {x : A // D.src x ∈ V₁ ∧ D.tgt x ∈ V₁} //
            (induceSub D V₁).src a ∈ B₁ ∧ (induceSub D V₁).tgt a ∈ B₁} ≃
            {a : A // D.src a ∈ B₁.image Subtype.val ∧ D.tgt a ∈ B₁.image Subtype.val}),
        (∀ a, eV ((induceSub (induceSub D V₁) B₁).src a) = (induceSub D (B₁.image Subtype.val)).src (eA a)) ∧
        (∀ a, eV ((induceSub (induceSub D V₁) B₁).tgt a) = (induceSub D (B₁.image Subtype.val)).tgt (eA a)) ∧
        (∀ a, (eA a).1 = a.1.1)) := by
  have hv0V1 : v₀ ∈ V₁ := (Finset.mem_inter.mp (hVinter ▸ Finset.mem_singleton_self v₀)).1
  have hv0V2 : v₀ ∈ V₂ := (Finset.mem_inter.mp (hVinter ▸ Finset.mem_singleton_self v₀)).2
  have hreach_v0 : ∀ u : {v : V // v ∈ V₁}, WeakReach (induceSub D V₁) u ⟨v₀, hv0V1⟩ := by
    intro u
    have hstep : ∀ x y : V, WeakReach D x y → (hx : x ∈ V₁) →
        (y = v₀ ∨ y ∉ V₁) → WeakReach (induceSub D V₁) ⟨x, hx⟩ ⟨v₀, hv0V1⟩ := by
      intro x y hr
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro hx hy
        rcases hy with rfl | hny
        · exact Relation.ReflTransGen.refl
        · exact (hny hx).elim
      | @head a b hab _ ih =>
        intro ha hy
        by_cases ha0 : a = v₀
        · subst ha0; exact Relation.ReflTransGen.refl
        · have hbV1 : b ∈ V₁ := by
            rcases hab with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · rcases hno_cross e with h1 | h2
              · exact h1.2
              · exact (ha0 (Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨ha, h2.1⟩))).elim
            · rcases hno_cross e with h1 | h2
              · exact h1.1
              · exact (ha0 (Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨ha, h2.2⟩))).elim
          have hab1 : ∃ e : {e : A // D.src e ∈ V₁ ∧ D.tgt e ∈ V₁},
              ((induceSub D V₁).src e = ⟨a, ha⟩ ∧ (induceSub D V₁).tgt e = ⟨b, hbV1⟩) ∨
              ((induceSub D V₁).src e = ⟨b, hbV1⟩ ∧ (induceSub D V₁).tgt e = ⟨a, ha⟩) := by
            rcases hab with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨⟨e, ha, hbV1⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨e, hbV1, ha⟩, Or.inr ⟨rfl, rfl⟩⟩
          exact Relation.ReflTransGen.head hab1 (ih hbV1 hy)
    exact hstep u.1 v₀ (hconn u.1 v₀) u.2 (Or.inl rfl)
  have hconn1 : ∀ u w : {v : V // v ∈ V₁}, WeakReach (induceSub D V₁) u w := fun u w =>
    (hreach_v0 u).trans (weakReach_symm (hreach_v0 w))
  refine ⟨hconn1, fun B₁ hB₁ => ?_⟩
  let B : Finset V := B₁.image Subtype.val
  let eV : {v : {x : V // x ∈ V₁} // v ∈ B₁} ≃ {v : V // v ∈ B} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
      invFun := fun y =>
        ⟨⟨y.1, by rcases Finset.mem_image.mp y.2 with ⟨z, _, hzeq⟩; exact hzeq ▸ z.2⟩,
         by rcases Finset.mem_image.mp y.2 with ⟨z, hz, hzeq⟩
            exact (Subtype.ext hzeq : z = ⟨y.1, hzeq ▸ z.2⟩) ▸ hz⟩
      left_inv := fun ⟨⟨v, hv1⟩, hvB⟩ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨v, hvB⟩ => Subtype.ext rfl }
  have hB_sub_V1 : B ⊆ V₁ := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨z, _, rfl⟩; exact z.2
  let eA : {a : {x : A // D.src x ∈ V₁ ∧ D.tgt x ∈ V₁} //
        (induceSub D V₁).src a ∈ B₁ ∧ (induceSub D V₁).tgt a ∈ B₁} ≃
        {a : A // D.src a ∈ B ∧ D.tgt a ∈ B} :=
    { toFun := fun a => ⟨a.1.1, Finset.mem_image_of_mem Subtype.val a.2.1,
        Finset.mem_image_of_mem Subtype.val a.2.2⟩
      invFun := fun a =>
        ⟨⟨a.1, hB_sub_V1 a.2.1, hB_sub_V1 a.2.2⟩,
         by dsimp only [induceSub]
            rcases Finset.mem_image.mp a.2.1 with ⟨z, hz, hzeq⟩
            exact (Subtype.ext hzeq : z = ⟨D.src a.1, hB_sub_V1 a.2.1⟩) ▸ hz,
         by dsimp only [induceSub]
            rcases Finset.mem_image.mp a.2.2 with ⟨z, hz, hzeq⟩
            exact (Subtype.ext hzeq : z = ⟨D.tgt a.1, hB_sub_V1 a.2.2⟩) ▸ hz⟩
      left_inv := fun ⟨⟨a, ha1⟩, haB⟩ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun ⟨a, haB⟩ => Subtype.ext rfl }
  have hsrc : ∀ a, eV ((induceSub (induceSub D V₁) B₁).src a) = (induceSub D B).src (eA a) := fun _ => rfl
  have htgt : ∀ a, eV ((induceSub (induceSub D V₁) B₁).tgt a) = (induceSub D B).tgt (eA a) := fun _ => rfl
  have hB_2c : IsTwoConn (induceSub D B) :=
    (digraph_iso_transport _ _ eV eA hsrc htgt).1.mp hB₁.1
  refine ⟨⟨hB_2c, fun B' hBB' hB'_2c => ?_⟩, eV, eA, hsrc, htgt, fun _ => rfl⟩
  have hB'_sub_V1 : B' ⊆ V₁ := by
    by_contra hnot
    obtain ⟨y, hyB', hyNotV1⟩ := Finset.not_subset.mp hnot
    have hBcard : 2 ≤ B.card := by simpa using hB_2c.1
    have hex_x : ∃ x ∈ B, x ≠ v₀ := by
      by_contra hall; push Not at hall
      have hsub : B ⊆ {v₀} := fun x hx => Finset.mem_singleton.mpr (hall x hx)
      have := Finset.card_le_card hsub
      simp at this; omega
    obtain ⟨x, hxB, hxv0⟩ := hex_x
    have hxV1 : x ∈ V₁ := hB_sub_V1 hxB
    have hv0B' : v₀ ∈ B' := by
      by_cases h : v₀ ∈ B'
      · exact h
      · exfalso
        have hstay : ∀ a b : {v : V // v ∈ B'}, WeakReach (induceSub D B') a b → a.1 ∈ V₁ → b.1 ∈ V₁ := by
          intro a b hr
          induction hr with
          | refl => exact id
          | @tail c d _ hstep ih =>
            intro ha
            have hcV1 : c.1 ∈ V₁ := ih ha
            have hc0 : c.1 ≠ v₀ := fun heq => h (heq ▸ c.2)
            rcases hstep with ⟨e, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩
            · rcases hno_cross e.1 with h1 | h2
              · have ht : D.tgt e.1 = d.1 := congrArg Subtype.val he2
                exact ht ▸ h1.2
              · exfalso; have hs : D.src e.1 = c.1 := congrArg Subtype.val he1
                exact hc0 (Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨hcV1, hs ▸ h2.1⟩))
            · rcases hno_cross e.1 with h1 | h2
              · have hs : D.src e.1 = d.1 := congrArg Subtype.val he1
                exact hs ▸ h1.1
              · exfalso; have ht : D.tgt e.1 = c.1 := congrArg Subtype.val he2
                exact hc0 (Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨hcV1, ht ▸ h2.2⟩))
        exact hyNotV1 (hstay ⟨x, hBB' hxB⟩ ⟨y, hyB'⟩ (hB'_2c.2.1 _ _) hxV1)
    have hpath_avoid : UndirReachWithout (induceSub D B') ⟨v₀, hv0B'⟩ ⟨x, hBB' hxB⟩ ⟨y, hyB'⟩ := by
      refine hB'_2c.2.2 _ _ _ (fun h => hxv0 (congrArg Subtype.val h))
        (fun h => hyNotV1 (by have h' : v₀ = y := (congrArg Subtype.val h).symm; exact h' ▸ hv0V1))
    have hstayW : ∀ a b : {v : V // v ∈ B'},
        UndirReachWithout (induceSub D B') ⟨v₀, hv0B'⟩ a b → a.1 ∈ V₁ → b.1 ∈ V₁ := by
      intro a b hr
      induction hr with
      | refl => exact id
      | @tail c d _ hstep ih =>
        intro ha
        have hcV1 : c.1 ∈ V₁ := ih ha
        have hc0 : c.1 ≠ v₀ := fun heq => hstep.1 (Subtype.ext heq)
        rcases hstep.2.2 with ⟨e, ⟨he1, he2⟩ | ⟨he1, he2⟩⟩
        · rcases hno_cross e.1 with h1 | h2
          · have ht : D.tgt e.1 = d.1 := congrArg Subtype.val he2
            exact ht ▸ h1.2
          · exfalso; have hs : D.src e.1 = c.1 := congrArg Subtype.val he1
            exact hc0 (Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨hcV1, hs ▸ h2.1⟩))
        · rcases hno_cross e.1 with h1 | h2
          · have hs : D.src e.1 = d.1 := congrArg Subtype.val he1
            exact hs ▸ h1.1
          · exfalso; have ht : D.tgt e.1 = c.1 := congrArg Subtype.val he2
            exact hc0 (Finset.mem_singleton.mp (hVinter ▸ Finset.mem_inter.mpr ⟨hcV1, ht ▸ h2.2⟩))
    exact hyNotV1 (hstayW _ _ hpath_avoid hxV1)
  let B₁' : Finset {v : V // v ∈ V₁} := Finset.univ.filter fun z => z.1 ∈ B'
  have hB₁'_img : B₁'.image Subtype.val = B' := by
    ext v; simp only [B₁', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z, hz, hzv⟩ => hzv ▸ hz, fun hv => ⟨⟨v, hB'_sub_V1 hv⟩, hv, rfl⟩⟩
  have hB₁_sub : B₁ ⊆ B₁' := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBB' (Finset.mem_image_of_mem Subtype.val hz)⟩
  let eV' : {v : {x : V // x ∈ V₁} // v ∈ B₁'} ≃ {v : V // v ∈ B'} :=
    { toFun := fun z => ⟨z.1.1, (Finset.mem_filter.mp z.2).2⟩
      invFun := fun v => ⟨⟨v.1, hB'_sub_V1 v.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  let eA' : {a : {x : A // D.src x ∈ V₁ ∧ D.tgt x ∈ V₁} //
        (induceSub D V₁).src a ∈ B₁' ∧ (induceSub D V₁).tgt a ∈ B₁'} ≃
        {a : A // D.src a ∈ B' ∧ D.tgt a ∈ B'} :=
    { toFun := fun a => ⟨a.1.1, (Finset.mem_filter.mp a.2.1).2, (Finset.mem_filter.mp a.2.2).2⟩
      invFun := fun a => ⟨⟨a.1, hB'_sub_V1 a.2.1, hB'_sub_V1 a.2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2⟩⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hB₁'_2c : IsTwoConn (induceSub (induceSub D V₁) B₁') :=
    (digraph_iso_transport _ _ eV' eA' (fun _ => rfl) (fun _ => rfl)).1.mpr hB'_2c
  have heq1 : B₁' = B₁ := hB₁.2 B₁' hB₁_sub hB₁'_2c
  rw [← hB₁'_img, heq1]

/-- **Block-Local Reversal `k`-Dijoin Packing Gluing Theorem (Arbitrary `k` & `w`):**
For EVERY weakly connected finite loopless digraph `D`, capacity `w : A → ℕ`, and `k : ℕ`, if every
`2`-connected block `B` of `D` satisfies `HasDijoinPacking` either in its original orientation or
in its block-reversed orientation `(induceSub D B).rev`, then `HasDijoinPacking D w k`. -/
theorem hasDijoinPacking_of_blocks.{u, v} {V : Type u} {A : Type v} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (w : A → ℕ) (k : ℕ)
    (hconn : ∀ u w : V, WeakReach D u w)
    (hblocks : ∀ B : Finset V, IsTwoConnBlock D B →
      HasDijoinPacking (induceSub D B) (fun a => w a.1) k ∨
      HasDijoinPacking (induceSub D B).rev (fun a => w a.1) k) :
    HasDijoinPacking D w k := by
  have hind : ∀ (n : ℕ) {W : Type u} {B : Type v} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
      (G : MultiDigraph W B) (wG : B → ℕ),
      Fintype.card W = n → (∀ u v : W, WeakReach G u v) →
      (∀ K : Finset W, IsTwoConnBlock G K →
        HasDijoinPacking (induceSub G K) (fun a => wG a.1) k ∨
        HasDijoinPacking (induceSub G K).rev (fun a => wG a.1) k) →
      HasDijoinPacking G wG k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W B _ _ _ _ G wG hcard hGconn hGblocks
      by_cases hW1 : n ≤ 1
      · refine ⟨fun _ => ∅, fun _ U hU => ?_, fun _ => by simp⟩
        obtain ⟨u, hu⟩ := hU.1
        obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU.2.1
        have h2 : 2 ≤ Fintype.card W := by
          calc 2 = ({u, v} : Finset W).card := (Finset.card_pair (fun (h : u = v) => hv (h ▸ hu))).symm
            _ ≤ Fintype.card W := Finset.card_le_univ _
        omega
      · have hW2 : 2 ≤ Fintype.card W := by omega
        by_cases h2c : ∀ v₀ u w : W, u ≠ v₀ → w ≠ v₀ → UndirReachWithout G v₀ u w
        · let eV : {v : W // v ∈ (Finset.univ : Finset W)} ≃ W := Equiv.subtypeUnivEquiv Finset.mem_univ
          let eA : {a : B // G.src a ∈ (Finset.univ : Finset W) ∧ G.tgt a ∈ (Finset.univ : Finset W)} ≃ B :=
            Equiv.subtypeUnivEquiv fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          have htr := digraph_iso_transport (induceSub G Finset.univ) G eV eA (fun _ => rfl) (fun _ => rfl)
          have hblk : IsTwoConnBlock G Finset.univ :=
            ⟨htr.1.mpr ⟨hW2, hGconn, h2c⟩, fun K hsub _ => Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x)⟩
          have hpack_univ : HasDijoinPacking (induceSub G Finset.univ) (fun a => wG a.1) k :=
            (hGblocks Finset.univ hblk).elim id (hasDijoinPacking_rev_iff _ _ _).mp
          exact (htr.2.1 wG k).mp hpack_univ
        · push Not at h2c
          obtain ⟨v₀, u₁, u₂, hu1ne, hu2ne, hnotreach⟩ := h2c
          let C₁ : Finset W := (Finset.univ.erase v₀).filter (UndirReachWithout G v₀ u₁)
          let V₁ : Finset W := insert v₀ C₁
          let V₂ : Finset W := Finset.univ \ C₁
          have hv0_notC1 : v₀ ∉ C₁ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hu1_C1 : u₁ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu1ne, Finset.mem_univ _⟩, Relation.ReflTransGen.refl⟩
          have hu2_notC1 : u₂ ∉ C₁ := fun h => hnotreach (Finset.mem_filter.mp h).2
          have hV1_lt : V₁.card < n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hu2V1 : u₂ ∈ V₁ := h ▸ Finset.mem_univ u₂
              exact (Finset.mem_insert.mp hu2V1).elim hu2ne hu2_notC1⟩)
          have hV2_lt : V₂.card < n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hu1V2 : u₁ ∈ V₂ := h ▸ Finset.mem_univ u₁
              exact (Finset.mem_sdiff.mp hu1V2).2 hu1_C1⟩)
          have hVun : V₁ ∪ V₂ = Finset.univ := by
            ext v; simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
            by_cases h : v ∈ C₁; exact Or.inl (Or.inr h); exact Or.inr h
          have hVinter : V₁ ∩ V₂ = {v₀} := by
            ext v; simp only [V₁, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hv0_notC1⟩⟩
          have hno_cross : ∀ a : B, (G.src a ∈ V₁ ∧ G.tgt a ∈ V₁) ∨ (G.src a ∈ V₂ ∧ G.tgt a ∈ V₂) := fun a => by
            by_cases hs : G.src a ∈ C₁
            · left; refine ⟨Finset.mem_insert.mpr (Or.inr hs), ?_⟩
              by_cases ht0 : G.tgt a = v₀; exact Finset.mem_insert.mpr (Or.inl ht0)
              have hsne : G.src a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩,
                (Finset.mem_filter.mp hs).2.tail ⟨hsne, ht0, a, Or.inl ⟨rfl, rfl⟩⟩⟩))
            · by_cases ht : G.tgt a ∈ C₁
              · left; refine ⟨?_, Finset.mem_insert.mpr (Or.inr ht)⟩
                by_cases hs0 : G.src a = v₀; exact Finset.mem_insert.mpr (Or.inl hs0)
                have htne : G.tgt a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩,
                  (Finset.mem_filter.mp ht).2.tail ⟨htne, hs0, a, Or.inr ⟨rfl, rfl⟩⟩⟩))
              · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩
          have ⟨hconn1, hblk1⟩ := cutVertex_piece_weak_and_blocks G hGconn v₀ V₁ V₂ hVun hVinter hno_cross
          have ⟨hconn2, hblk2⟩ := cutVertex_piece_weak_and_blocks G hGconn v₀ V₂ V₁
            (Finset.union_comm V₁ V₂ ▸ hVun) (Finset.inter_comm V₁ V₂ ▸ hVinter) fun a => (hno_cross a).symm
          have hpack1 : HasDijoinPacking (induceSub G V₁) (fun a => wG a.1) k :=
            ih V₁.card hV1_lt (induceSub G V₁) (fun a => wG a.1) (Fintype.card_coe V₁) hconn1 fun K hK => by
              obtain ⟨hKG, eV, eA, hsrc, htgt, hval⟩ := hblk1 K hK
              have htr := digraph_iso_transport _ _ eV eA hsrc htgt
              have hG_p : HasDijoinPacking (induceSub G (K.image Subtype.val)) (fun a => wG a.1) k :=
                (hGblocks _ hKG).elim id (hasDijoinPacking_rev_iff _ _ _).mp
              left
              have h := (htr.2.1 (fun a => wG a.1) k).mpr hG_p
              simpa [hval] using h
          have hpack2 : HasDijoinPacking (induceSub G V₂) (fun a => wG a.1) k :=
            ih V₂.card hV2_lt (induceSub G V₂) (fun a => wG a.1) (Fintype.card_coe V₂) hconn2 fun K hK => by
              obtain ⟨hKG, eV, eA, hsrc, htgt, hval⟩ := hblk2 K hK
              have htr := digraph_iso_transport _ _ eV eA hsrc htgt
              have hG_p : HasDijoinPacking (induceSub G (K.image Subtype.val)) (fun a => wG a.1) k :=
                (hGblocks _ hKG).elim id (hasDijoinPacking_rev_iff _ _ _).mp
              left
              have h := (htr.2.1 (fun a => wG a.1) k).mpr hG_p
              simpa [hval] using h
          exact hasDijoinPacking_of_cutVertex_split G wG k v₀ V₁ V₂ hVun hVinter hno_cross hpack1 hpack2
  exact hind (Fintype.card V) D w rfl hconn hblocks

/-- **Block-Local Reversal Strong-Flip Gluing Theorem:**
For EVERY weakly connected finite loopless digraph `D`, if every `2`-connected block `B` of `D`
admits three strong flips either in its original orientation or reversed, then `HasThreeStrongFlips D`. -/
theorem three_strong_flips_of_blocks.{u, v} {V : Type u} {A : Type v} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hconn : ∀ u w : V, WeakReach D u w)
    (hblocks : ∀ B : Finset V, IsTwoConnBlock D B →
      HasThreeStrongFlips (induceSub D B) ∨ HasThreeStrongFlips (induceSub D B).rev) :
    HasThreeStrongFlips D := by
  have hind : ∀ (n : ℕ) {W : Type u} {B : Type v} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
      (G : MultiDigraph W B),
      Fintype.card W = n → (∀ u v : W, WeakReach G u v) →
      (∀ K : Finset W, IsTwoConnBlock G K →
        HasThreeStrongFlips (induceSub G K) ∨ HasThreeStrongFlips (induceSub G K).rev) →
      HasThreeStrongFlips G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W B _ _ _ _ G hcard hGconn hGblocks
      by_cases hW1 : n ≤ 1
      · have hvac : ∀ ori : B → Bool, IsStrongReorientation G ori := fun _ U hUne hUnu => by
          obtain ⟨u, hu⟩ := hUne
          obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
          have h2 : 2 ≤ Fintype.card W := by
            calc 2 = ({u, v} : Finset W).card := (Finset.card_pair (fun (h : u = v) => hv (h ▸ hu))).symm
              _ ≤ Fintype.card W := Finset.card_le_univ _
          omega
        exact ⟨Finset.univ, ∅, ∅, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
          Finset.disjoint_empty_left _, by simp, hvac _, hvac _, hvac _⟩
      · have hW2 : 2 ≤ Fintype.card W := by omega
        by_cases h2c : ∀ v₀ u w : W, u ≠ v₀ → w ≠ v₀ → UndirReachWithout G v₀ u w
        · let eV : {v : W // v ∈ (Finset.univ : Finset W)} ≃ W := Equiv.subtypeUnivEquiv Finset.mem_univ
          let eA : {a : B // G.src a ∈ (Finset.univ : Finset W) ∧ G.tgt a ∈ (Finset.univ : Finset W)} ≃ B :=
            Equiv.subtypeUnivEquiv fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          have htr := digraph_iso_transport (induceSub G Finset.univ) G eV eA (fun _ => rfl) (fun _ => rfl)
          have hblk : IsTwoConnBlock G Finset.univ :=
            ⟨htr.1.mpr ⟨hW2, hGconn, h2c⟩, fun K hsub _ => Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x)⟩
          have hfl : HasThreeStrongFlips (induceSub G Finset.univ) :=
            (hGblocks Finset.univ hblk).elim id (hasThreeStrongFlips_rev_iff _).mp
          exact htr.2.2.1.mp hfl
        · push Not at h2c
          obtain ⟨v₀, u₁, u₂, hu1ne, hu2ne, hnotreach⟩ := h2c
          let C₁ : Finset W := (Finset.univ.erase v₀).filter (UndirReachWithout G v₀ u₁)
          let V₁ : Finset W := insert v₀ C₁
          let V₂ : Finset W := Finset.univ \ C₁
          have hv0_notC1 : v₀ ∉ C₁ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hu1_C1 : u₁ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu1ne, Finset.mem_univ _⟩, Relation.ReflTransGen.refl⟩
          have hu2_notC1 : u₂ ∉ C₁ := fun h => hnotreach (Finset.mem_filter.mp h).2
          have hV1_lt : V₁.card < n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hu2V1 : u₂ ∈ V₁ := h ▸ Finset.mem_univ u₂
              exact (Finset.mem_insert.mp hu2V1).elim hu2ne hu2_notC1⟩)
          have hV2_lt : V₂.card < n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hu1V2 : u₁ ∈ V₂ := h ▸ Finset.mem_univ u₁
              exact (Finset.mem_sdiff.mp hu1V2).2 hu1_C1⟩)
          have hVun : V₁ ∪ V₂ = Finset.univ := by
            ext v; simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
            by_cases h : v ∈ C₁; exact Or.inl (Or.inr h); exact Or.inr h
          have hVinter : V₁ ∩ V₂ = {v₀} := by
            ext v; simp only [V₁, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hv0_notC1⟩⟩
          have hno_cross : ∀ a : B, (G.src a ∈ V₁ ∧ G.tgt a ∈ V₁) ∨ (G.src a ∈ V₂ ∧ G.tgt a ∈ V₂) := fun a => by
            by_cases hs : G.src a ∈ C₁
            · left; refine ⟨Finset.mem_insert.mpr (Or.inr hs), ?_⟩
              by_cases ht0 : G.tgt a = v₀; exact Finset.mem_insert.mpr (Or.inl ht0)
              have hsne : G.src a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩,
                (Finset.mem_filter.mp hs).2.tail ⟨hsne, ht0, a, Or.inl ⟨rfl, rfl⟩⟩⟩))
            · by_cases ht : G.tgt a ∈ C₁
              · left; refine ⟨?_, Finset.mem_insert.mpr (Or.inr ht)⟩
                by_cases hs0 : G.src a = v₀; exact Finset.mem_insert.mpr (Or.inl hs0)
                have htne : G.tgt a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩,
                  (Finset.mem_filter.mp ht).2.tail ⟨htne, hs0, a, Or.inr ⟨rfl, rfl⟩⟩⟩))
              · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩
          have ⟨hconn1, hblk1⟩ := cutVertex_piece_weak_and_blocks G hGconn v₀ V₁ V₂ hVun hVinter hno_cross
          have ⟨hconn2, hblk2⟩ := cutVertex_piece_weak_and_blocks G hGconn v₀ V₂ V₁
            (Finset.union_comm V₁ V₂ ▸ hVun) (Finset.inter_comm V₁ V₂ ▸ hVinter) fun a => (hno_cross a).symm
          have hfl1 : HasThreeStrongFlips (induceSub G V₁) :=
            ih V₁.card hV1_lt (induceSub G V₁) (Fintype.card_coe V₁) hconn1 fun K hK => by
              obtain ⟨hKG, eV, eA, hsrc, htgt, _⟩ := hblk1 K hK
              have htr := digraph_iso_transport _ _ eV eA hsrc htgt
              exact Or.inl (htr.2.2.1.mpr ((hGblocks _ hKG).elim id (hasThreeStrongFlips_rev_iff _).mp))
          have hfl2 : HasThreeStrongFlips (induceSub G V₂) :=
            ih V₂.card hV2_lt (induceSub G V₂) (Fintype.card_coe V₂) hconn2 fun K hK => by
              obtain ⟨hKG, eV, eA, hsrc, htgt, _⟩ := hblk2 K hK
              have htr := digraph_iso_transport _ _ eV eA hsrc htgt
              exact Or.inl (htr.2.2.1.mpr ((hGblocks _ hKG).elim id (hasThreeStrongFlips_rev_iff _).mp))
          exact hasThreeStrongFlips_of_cutVertex_split G v₀ V₁ V₂ hVun hVinter hno_cross hfl1 hfl2
  exact hind (Fintype.card V) D rfl hconn hblocks

/-- **Block-Local Reversal Strong-Flip Theorem (Per-Block `min(ρ(B), ρ(B^rev)) ≤ 4`):**
Strictly strengthening `three_strong_flips_of_min_rho_le_four`: each `2`-connected block `B` of `D`
may independently choose either orientation `B` or `B.rev` to satisfy `ρ(3, ·, 1) ≤ 4`! -/
theorem three_strong_flips_of_block_local_min_rho_le_four.{u, v} {V : Type u} {A : Type v}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (htau3 : ∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card)
    (hblock_rho : ∀ B : Finset V, IsTwoConnBlock D B →
      min (rho 3 (induceSub D B) (fun _ => 1)) (rho 3 (induceSub D B).rev (fun _ => 1)) ≤ 4) :
    HasThreeStrongFlips D := by
  have hind : ∀ (n : ℕ) {W : Type u} {B : Type v} [Fintype W] [DecidableEq W] [Fintype B] [DecidableEq B]
      (G : MultiDigraph W B),
      Fintype.card W = n →
      (∀ U : Finset W, IsDicutShore G U → 3 ≤ (dicut G U).card) →
      (∀ K : Finset W, IsTwoConnBlock G K →
        min (rho 3 (induceSub G K) (fun _ => 1)) (rho 3 (induceSub G K).rev (fun _ => 1)) ≤ 4) →
      HasThreeStrongFlips G := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W B _ _ _ _ G hcard hGtau3 hGblocks
      by_cases hW1 : n ≤ 1
      · have hvac : ∀ ori : B → Bool, IsStrongReorientation G ori := fun _ U hUne hUnu => by
          obtain ⟨u, hu⟩ := hUne
          obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
          have h2 : 2 ≤ Fintype.card W := by
            calc 2 = ({u, v} : Finset W).card := (Finset.card_pair (fun (h : u = v) => hv (h ▸ hu))).symm
              _ ≤ Fintype.card W := Finset.card_le_univ _
          omega
        exact ⟨Finset.univ, ∅, ∅, Finset.disjoint_empty_right _, Finset.disjoint_empty_right _,
          Finset.disjoint_empty_left _, by simp, hvac _, hvac _, hvac _⟩
      · have hW2 : 2 ≤ Fintype.card W := by omega
        have hGconn : ∀ u v : W, WeakReach G u v := by
          intro u v
          by_contra hnr
          let C : Finset W := Finset.univ.filter (WeakReach G u)
          have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
          have hvNotC : v ∉ C := fun h => hnr (Finset.mem_filter.mp h).2
          have hCshore : IsDicutShore G C := by
            refine ⟨⟨u, huC⟩, fun h => hvNotC (h ▸ Finset.mem_univ v), ?_⟩
            rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
            rcases mem_inArcs.mp ha with ⟨hs, ht⟩
            exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp ht).2.tail ⟨a, Or.inr ⟨rfl, rfl⟩⟩⟩)
          have hcut0 : (dicut G C).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro a ha
            rcases mem_outArcs.mp ha with ⟨hs, ht⟩
            exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hs).2.tail ⟨a, Or.inl ⟨rfl, rfl⟩⟩⟩)
          have hge3 := hGtau3 C hCshore
          omega
        by_cases h2c : ∀ v₀ u w : W, u ≠ v₀ → w ≠ v₀ → UndirReachWithout G v₀ u w
        · let eV : {v : W // v ∈ (Finset.univ : Finset W)} ≃ W := Equiv.subtypeUnivEquiv Finset.mem_univ
          let eA : {a : B // G.src a ∈ (Finset.univ : Finset W) ∧ G.tgt a ∈ (Finset.univ : Finset W)} ≃ B :=
            Equiv.subtypeUnivEquiv fun _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
          have htr := digraph_iso_transport (induceSub G Finset.univ) G eV eA (fun _ => rfl) (fun _ => rfl)
          have hblk : IsTwoConnBlock G Finset.univ :=
            ⟨htr.1.mpr ⟨hW2, hGconn, h2c⟩, fun K hsub _ => Finset.eq_univ_iff_forall.mpr fun x => hsub (Finset.mem_univ x)⟩
          have hmin4 : min (rho 3 G (fun _ => 1)) (rho 3 G.rev (fun _ => 1)) ≤ 4 := by
            rw [← htr.2.2.2.1, ← htr.2.2.2.2]; exact hGblocks Finset.univ hblk
          exact three_strong_flips_of_min_rho_le_four G hGtau3 hmin4
        · push Not at h2c
          obtain ⟨v₀, u₁, u₂, hu1ne, hu2ne, hnotreach⟩ := h2c
          let C₁ : Finset W := (Finset.univ.erase v₀).filter (UndirReachWithout G v₀ u₁)
          let V₁ : Finset W := insert v₀ C₁
          let V₂ : Finset W := Finset.univ \ C₁
          have hv0_notC1 : v₀ ∉ C₁ := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hu1_C1 : u₁ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu1ne, Finset.mem_univ _⟩, Relation.ReflTransGen.refl⟩
          have hu2_notC1 : u₂ ∉ C₁ := fun h => hnotreach (Finset.mem_filter.mp h).2
          have hV1_lt : V₁.card < n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hu2V1 : u₂ ∈ V₁ := h ▸ Finset.mem_univ u₂
              exact (Finset.mem_insert.mp hu2V1).elim hu2ne hu2_notC1⟩)
          have hV2_lt : V₂.card < n := by
            rw [← hcard, ← Finset.card_univ]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => by
              have hu1V2 : u₁ ∈ V₂ := h ▸ Finset.mem_univ u₁
              exact (Finset.mem_sdiff.mp hu1V2).2 hu1_C1⟩)
          have hVun : V₁ ∪ V₂ = Finset.univ := by
            ext v; simp only [V₁, V₂, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
            by_cases h : v ∈ C₁; exact Or.inl (Or.inr h); exact Or.inr h
          have hVinter : V₁ ∩ V₂ = {v₀} := by
            ext v; simp only [V₁, V₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hv0_notC1⟩⟩
          have hno_cross : ∀ a : B, (G.src a ∈ V₁ ∧ G.tgt a ∈ V₁) ∨ (G.src a ∈ V₂ ∧ G.tgt a ∈ V₂) := fun a => by
            by_cases hs : G.src a ∈ C₁
            · left; refine ⟨Finset.mem_insert.mpr (Or.inr hs), ?_⟩
              by_cases ht0 : G.tgt a = v₀; exact Finset.mem_insert.mpr (Or.inl ht0)
              have hsne : G.src a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩,
                (Finset.mem_filter.mp hs).2.tail ⟨hsne, ht0, a, Or.inl ⟨rfl, rfl⟩⟩⟩))
            · by_cases ht : G.tgt a ∈ C₁
              · left; refine ⟨?_, Finset.mem_insert.mpr (Or.inr ht)⟩
                by_cases hs0 : G.src a = v₀; exact Finset.mem_insert.mpr (Or.inl hs0)
                have htne : G.tgt a ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).1
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs0, Finset.mem_univ _⟩,
                  (Finset.mem_filter.mp ht).2.tail ⟨htne, hs0, a, Or.inr ⟨rfl, rfl⟩⟩⟩))
              · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩⟩
          have hpiece_tau3 : ∀ (W₁ W₂ : Finset W), W₁ ∪ W₂ = Finset.univ → W₁ ∩ W₂ = {v₀} →
              (∀ a : B, (G.src a ∈ W₁ ∧ G.tgt a ∈ W₁) ∨ (G.src a ∈ W₂ ∧ G.tgt a ∈ W₂)) →
              ∀ U : Finset {v : W // v ∈ W₁}, IsDicutShore (induceSub G W₁) U →
                3 ≤ (dicut (induceSub G W₁) U).card := by
            intro W₁ W₂ hWun hWinter hno U hU
            let Uimg : Finset W := U.image Subtype.val
            let Ubig : Finset W := if v₀ ∈ Uimg then Uimg ∪ W₂ else Uimg
            have hUbig_shore : IsDicutShore G Ubig := by
              dsimp only [Ubig]
              by_cases hv : v₀ ∈ Uimg
              · rw [ite_eq_left hv]
                refine ⟨hU.1.image Subtype.val |>.mono Finset.subset_union_left, ?_, ?_⟩
                · intro hu
                  obtain ⟨x, hx⟩ := exists_not_mem_of_ne_univ hU.2.1
                  have hx_ne : x.1 ≠ v₀ := fun h => by
                    rcases Finset.mem_image.mp hv with ⟨y, hy, hy0⟩
                    exact hx (Subtype.ext (h.trans hy0.symm) ▸ hy)
                  have hx_notW2 : x.1 ∉ W₂ := fun hw2 => hx_ne (Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨x.2, hw2⟩))
                  rcases Finset.mem_union.mp (hu ▸ Finset.mem_univ x.1) with h1 | h2
                  · rcases Finset.mem_image.mp h1 with ⟨y, hy, hyx⟩; exact hx (Subtype.ext hyx ▸ hy)
                  · exact hx_notW2 h2
                · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
                  rcases mem_inArcs.mp ha with ⟨hs, ht⟩
                  rcases hno a with h1 | h2
                  · have hsU : (⟨G.src a, h1.1⟩ : {v : W // v ∈ W₁}) ∉ U := fun hm =>
                      hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm))
                    have htU : (⟨G.tgt a, h1.2⟩ : {v : W // v ∈ W₁}) ∈ U := by
                      rcases Finset.mem_union.mp ht with ht1 | ht2
                      · rcases Finset.mem_image.mp ht1 with ⟨y, hy, hya⟩
                        exact (Subtype.ext hya : y = ⟨G.tgt a, h1.2⟩) ▸ hy
                      · have htv0 : G.tgt a = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨h1.2, ht2⟩)
                        rcases Finset.mem_image.mp hv with ⟨y, hy, hyv0⟩
                        exact (Subtype.ext (hyv0.trans htv0.symm) : y = ⟨G.tgt a, h1.2⟩) ▸ hy
                    have hin : (⟨a, h1⟩ : {a : B // G.src a ∈ W₁ ∧ G.tgt a ∈ W₁}) ∈ inArcs (induceSub G W₁) U :=
                      mem_inArcs.mpr ⟨hsU, htU⟩
                    rw [hU.2.2] at hin; exact Finset.notMem_empty _ hin
                  · exact hs (Finset.mem_union_right _ h2.1)
              · rw [ite_eq_right hv]
                refine ⟨hU.1.image Subtype.val, fun hu => hv (hu ▸ Finset.mem_univ v₀), ?_⟩
                rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
                rcases mem_inArcs.mp ha with ⟨hs, ht⟩
                rcases Finset.mem_image.mp ht with ⟨y, hy, hya⟩
                have hyne : y.1 ≠ v₀ := fun h => hv (Finset.mem_image.mpr ⟨y, hy, h⟩)
                have h1 : G.src a ∈ W₁ ∧ G.tgt a ∈ W₁ := (hno a).resolve_right fun h2 =>
                  hyne (Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨y.2, hya ▸ h2.2⟩))
                have hsU : (⟨G.src a, h1.1⟩ : {v : W // v ∈ W₁}) ∉ U := fun hm => hs (Finset.mem_image_of_mem _ hm)
                have htU : (⟨G.tgt a, h1.2⟩ : {v : W // v ∈ W₁}) ∈ U := (Subtype.ext hya : y = ⟨G.tgt a, h1.2⟩) ▸ hy
                have hin : (⟨a, h1⟩ : {a : B // G.src a ∈ W₁ ∧ G.tgt a ∈ W₁}) ∈ inArcs (induceSub G W₁) U :=
                  mem_inArcs.mpr ⟨hsU, htU⟩
                rw [hU.2.2] at hin; exact Finset.notMem_empty _ hin
            have hcut_eq : (dicut G Ubig).card = (dicut (induceSub G W₁) U).card := by
              refine Finset.card_bij (fun a ha => ⟨a, ?_⟩) (fun a ha => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun b hb => ?_)
              · rcases mem_outArcs.mp ha with ⟨hs, ht⟩
                refine (hno a).resolve_right fun h2 => ?_
                dsimp only [Ubig] at hs ht; split_ifs at hs ht with hv
                · exact ht (Finset.mem_union_right _ h2.2)
                · rcases Finset.mem_image.mp hs with ⟨y, hy, hya⟩
                  exact hv (Finset.mem_image.mpr ⟨y, hy, Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨y.2, hya ▸ h2.1⟩)⟩)
              · rcases mem_outArcs.mp ha with ⟨hs, ht⟩
                have h1 : G.src a ∈ W₁ ∧ G.tgt a ∈ W₁ := (hno a).resolve_right fun h2 => by
                  dsimp only [Ubig] at hs ht; split_ifs at hs ht with hv
                  · exact ht (Finset.mem_union_right _ h2.2)
                  · rcases Finset.mem_image.mp hs with ⟨y, hy, hya⟩
                    exact hv (Finset.mem_image.mpr ⟨y, hy, Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨y.2, hya ▸ h2.1⟩)⟩)
                refine mem_outArcs.mpr ⟨?_, fun hm => ht ?_⟩
                · dsimp only [induceSub]
                  dsimp only [Ubig] at hs; split_ifs at hs with hv
                  · rcases Finset.mem_union.mp hs with hs1 | hs2
                    · rcases Finset.mem_image.mp hs1 with ⟨y, hy, hya⟩
                      exact (Subtype.ext hya : y = ⟨G.src a, h1.1⟩) ▸ hy
                    · have hsv0 : G.src a = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨h1.1, hs2⟩)
                      rcases Finset.mem_image.mp hv with ⟨y, hy, hyv0⟩
                      exact (Subtype.ext (hyv0.trans hsv0.symm) : y = ⟨G.src a, h1.1⟩) ▸ hy
                  · rcases Finset.mem_image.mp hs with ⟨y, hy, hya⟩
                    exact (Subtype.ext hya : y = ⟨G.src a, h1.1⟩) ▸ hy
                · dsimp only [Ubig]; split_ifs with hv
                  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hm)
                  · exact Finset.mem_image_of_mem Subtype.val hm
              · rcases mem_outArcs.mp hb with ⟨hs, ht⟩
                refine ⟨b.1, mem_outArcs.mpr ⟨?_, ?_⟩, Subtype.ext rfl⟩
                · dsimp only [Ubig]; split_ifs
                  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hs)
                  · exact Finset.mem_image_of_mem Subtype.val hs
                · dsimp only [induceSub] at ht
                  dsimp only [Ubig]; split_ifs with hv
                  · intro hm; rcases Finset.mem_union.mp hm with hm1 | hm2
                    · rcases Finset.mem_image.mp hm1 with ⟨y, hy, hya⟩
                      exact ht ((Subtype.ext hya : y = ⟨G.tgt b.1, b.2.2⟩) ▸ hy)
                    · have htv0 : G.tgt b.1 = v₀ := Finset.mem_singleton.mp (hWinter ▸ Finset.mem_inter.mpr ⟨b.2.2, hm2⟩)
                      rcases Finset.mem_image.mp hv with ⟨y, hy, hyv0⟩
                      exact ht ((Subtype.ext (hyv0.trans htv0.symm) : y = ⟨G.tgt b.1, b.2.2⟩) ▸ hy)
                  · intro hm; rcases Finset.mem_image.mp hm with ⟨y, hy, hya⟩
                    exact ht ((Subtype.ext hya : y = ⟨G.tgt b.1, b.2.2⟩) ▸ hy)
            rw [← hcut_eq]; exact hGtau3 Ubig hUbig_shore
          have ⟨_, hblk1⟩ := cutVertex_piece_weak_and_blocks G hGconn v₀ V₁ V₂ hVun hVinter hno_cross
          have ⟨_, hblk2⟩ := cutVertex_piece_weak_and_blocks G hGconn v₀ V₂ V₁
            (Finset.union_comm V₁ V₂ ▸ hVun) (Finset.inter_comm V₁ V₂ ▸ hVinter) fun a => (hno_cross a).symm
          have hfl1 : HasThreeStrongFlips (induceSub G V₁) :=
            ih V₁.card hV1_lt (induceSub G V₁) (Fintype.card_coe V₁)
              (hpiece_tau3 V₁ V₂ hVun hVinter hno_cross) fun K hK => by
                obtain ⟨hKG, eV, eA, hsrc, htgt, _⟩ := hblk1 K hK
                have htr := digraph_iso_transport _ _ eV eA hsrc htgt
                rw [htr.2.2.2.1, htr.2.2.2.2]; exact hGblocks _ hKG
          have hfl2 : HasThreeStrongFlips (induceSub G V₂) :=
            ih V₂.card hV2_lt (induceSub G V₂) (Fintype.card_coe V₂)
              (hpiece_tau3 V₂ V₁ (Finset.union_comm V₁ V₂ ▸ hVun) (Finset.inter_comm V₁ V₂ ▸ hVinter)
                fun a => (hno_cross a).symm) fun K hK => by
                obtain ⟨hKG, eV, eA, hsrc, htgt, _⟩ := hblk2 K hK
                have htr := digraph_iso_transport _ _ eV eA hsrc htgt
                rw [htr.2.2.2.1, htr.2.2.2.2]; exact hGblocks _ hKG
          exact hasThreeStrongFlips_of_cutVertex_split G v₀ V₁ V₂ hVun hVinter hno_cross hfl1 hfl2
  exact hind (Fintype.card V) D rfl htau3 hblock_rho

/-- **Block-Local Reversal Woodall `k = 3` Theorem:**
If `D` has a dicut, `τ_dc(D, 1) ≥ 3`, and EVERY `2`-connected block `B` of `D` satisfies
`min(ρ(3, B, 1), ρ(3, B.rev, 1)) ≤ 4` (with orientation chosen independently per block!), then
`3 ≤ ν_dj(D, 1)`. -/
theorem woodall_k3_of_block_local_min_rho_le_four {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A)
    (hD : HasDicut D) (htau : 3 ≤ tauDC D (fun _ => 1))
    (hblock_rho : ∀ B : Finset V, IsTwoConnBlock D B →
      min (rho 3 (induceSub D B) (fun _ => 1)) (rho 3 (induceSub D B).rev (fun _ => 1)) ≤ 4) :
    3 ≤ nuDJ D (fun _ => 1) := by
  have htau3 : ∀ U : Finset V, IsDicutShore D U → 3 ≤ (dicut D U).card := fun U hU => by
    have h := htau.trans (tauDC_le (w := fun _ => 1) hU)
    simpa [cutCap] using h
  exact (le_nuDJ_iff hD).mpr
    (hasDijoinPacking_three_of_strongFlips D
      (three_strong_flips_of_block_local_min_rho_le_four D htau3 hblock_rho))

end WoodallK3RhoLeFour

/-! ## Section 6: Helium B3 Proposition 6 (`G_012` Refutes Universal `P⃗_2`-Free Forest Peels) -/

section G012Computable

private def g012ColPacked : Nat := 1567984508195069056320
private def g012ArcsPacked : Nat := 119853344042985397837185789920886220331974797529402461278083971437717638278497690623677718761894921702971484481273172224675225572994113269856647203388904673889989591472286942282511063510401232538131369981767821306795946313430560021003237487605728334337882624959417002236396271776022376178664890476714786932241667261075687560673845557757104912458222883739131949454983360
private def g012FacesPacked : Nat := 4513671885699947178856046000436029618008478608133807638343039778515257000011382064874415903780047825123223213224898108948954104397406157650855867217806057220486508716564728646420527683062831973078941923782750188583132529789812926196067440167085805398558275185599216454355078844768451720057592204851640799358601082419863772284241793339278389220463327324731249965701442497960699860450904014266718013704026040315623740323587655452421
private def g012SigmaPacked : Nat := 119887892771571240602462931375109265269864560888698638914254459487873107475993470681786273079554461653485063686122428454753858871738209999219690897700726760534730823419718369241406281077875429591423193386591722385179776601969496328205852097210834984436713781621611204532727684905735048866321476398775322234430848709529352075132786062229507882506477760105897009590458904833929708103575022552157290053267457173431831844732323021307107886735263813770505335831710170325848535668378762891349794421
private def g012SigmaInvPacked : Nat := 121368125937389340082961894974327860221602558827583699387400488544616795881752646966751267184263265746857823986724329120477701147040428150347865377237916200737636911518801212686645094434257995158893458586719449643305315225403918194698445383469716125949071791966833631162619502968883375307093349524423373579313415930496708971397667786367223365464015252719576949545027801106087157162359992751486818454834283286819255698375075996949638445917391174209361670753533543426935570651435222779894243921
private def g012VOfPacked : Nat := 119853344042985397837185789920886220331974797529402461278083971437717638278497690623677718761894921702971484481273172224675225572994113269856647203388904673889989591472286942282511063510401232538131369981767821306795946313430560021003237487605728334337882624959417002236396271776022376178664890476714786932241667261075687560673845557757104912458222883739131949454983360
private def g012FOfPacked : Nat := 3453701921201011276208949373620642616934744395489365932499939456887886544813066257115088335990658310575517756891298255713296682181270438576553099387790352384875407415229118285597068995473078809773867894106784327850401030547454965261982202345318706447551806445780870562317624648467306336430488899963303031527378228133479361385075524753347451269062125983002504672329709025639224855059276610119556936133594423682857628702944411304215
private def g012VRepPacked : Nat := 340116267401225371116014799467683291761153128397365568907992335382777064068655575468544
private def g012FRepPacked : Nat := 35009447352224841205942121569121262588605958318237306774751866021857138523097982320391120712284008567796538352209172101965735858446563577125365971990607700206617867
private def g012VStepsPacked : Nat := 141931215727971978127880689197561751225508944939182090947783689396616029551563160573477635660017035698223932854621827789345703094446329404950719564953381093266895187281729701138554762430604737987538258688406462939239604825722241786377401715132416
private def g012FStepsPacked : Nat := 264424869842610057705686441342020902246888337182160466826742559007904995767356452967228596789248244993216216894511723315200
private def g012DistPacked : Nat := 5424194684553793896839233530736597202388846965804489809633837061645928915272844079661055485434363011267609012615309330643348603544979299539654493136580847856985535048823176493010532313905888316296436363040549674452497970101897368710013521446054877628245763197255908170503932146568410227836398221050041835552
private def g012ParentPacked : Nat := 151206349342439470228580385343072844089223013574907097305918424369512517936185435676577740838573128863448288926664660835786171964102413612691436418669191886836089360491474571840488148381988118716301342762849376101861124803287580304943913619781523962052473286239683575221885788820592266244022083785357460706077174402213080268602387991968441725223607849333580759558323502579937290129502217207166519564130437287863024263523124166378168176805455025743361129927411494816304871391008416520458797056

private def g012ColAt (v : Nat) : Nat := (g012ColPacked >>> (2 * v)) &&& 3
private def g012SrcAt (a : Nat) : Nat := (g012ArcsPacked >>> (12 * a)) &&& 63
private def g012TgtAt (a : Nat) : Nat := (g012ArcsPacked >>> (12 * a + 6)) &&& 63
private def g012FaceA0 (f : Nat) : Nat := (g012FacesPacked >>> (21 * f)) &&& 127
private def g012FaceA1 (f : Nat) : Nat := (g012FacesPacked >>> (21 * f + 7)) &&& 127
private def g012FaceA2 (f : Nat) : Nat := (g012FacesPacked >>> (21 * f + 14)) &&& 127
private def g012SigmaAt (d : Nat) : Nat := (g012SigmaPacked >>> (8 * d)) &&& 255
private def g012SigmaInvAt (d : Nat) : Nat := (g012SigmaInvPacked >>> (8 * d)) &&& 255
private def g012PhiAt (d : Nat) : Nat := g012SigmaInvAt (d ^^^ 1)
private def g012VOfAt (d : Nat) : Nat := (g012VOfPacked >>> (6 * d)) &&& 63
private def g012FOfAt (d : Nat) : Nat := (g012FOfPacked >>> (7 * d)) &&& 127
private def g012VRepAt (v : Nat) : Nat := (g012VRepPacked >>> (8 * v)) &&& 255
private def g012FRepAt (f : Nat) : Nat := (g012FRepPacked >>> (8 * f)) &&& 255
private def g012VStepAt (d : Nat) : Nat := (g012VStepsPacked >>> (4 * d)) &&& 15
private def g012FStepAt (d : Nat) : Nat := (g012FStepsPacked >>> (2 * d)) &&& 3
private def g012DistAt (d : Nat) : Nat := (g012DistPacked >>> (5 * d)) &&& 31
private def g012ParentAt (d : Nat) : Nat := (g012ParentPacked >>> (8 * d)) &&& 255

private def g012SpecAt : Nat → Nat → Nat
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 14
  | 1, 1 => 3
  | 1, 2 => 15
  | 2, 0 => 25
  | 2, 1 => 9
  | 2, 2 => 26
  | _, _ => 0

private def g012OutCycAt : Nat → Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0, 0 => (0, 5, 7, 2, 2, 0, 5, 1)
  | 0, 1 => (6, 10, 12, 8, 6, 7, 8, 9)
  | 0, 2 => (11, 1, 3, 13, 14, 15, 16, 17)
  | 1, 0 => (46, 14, 17, 48, 22, 0, 23, 24)
  | 1, 1 => (16, 50, 52, 18, 29, 30, 31, 32)
  | 1, 2 => (51, 47, 49, 53, 37, 38, 39, 40)
  | 2, 0 => (74, 31, 34, 76, 45, 0, 46, 47)
  | 2, 1 => (33, 78, 80, 35, 52, 53, 54, 55)
  | 2, 2 => (79, 75, 77, 81, 60, 61, 62, 63)
  | _, _ => (0, 0, 0, 0, 0, 0, 0, 0)

private def g012InCycAt : Nat → Nat → Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
  | 0, 0 => (40, 41, 44, 43, 2, 3, 5, 4)
  | 0, 1 => (41, 42, 45, 44, 3, 11, 13, 5)
  | 0, 2 => (42, 40, 43, 45, 11, 2, 4, 13)
  | 1, 0 => (69, 68, 71, 72, 25, 26, 28, 27)
  | 1, 1 => (68, 70, 73, 71, 26, 34, 36, 28)
  | 1, 2 => (70, 69, 72, 73, 34, 25, 27, 36)
  | 2, 0 => (97, 96, 99, 100, 48, 49, 51, 50)
  | 2, 1 => (96, 98, 101, 99, 49, 57, 59, 51)
  | 2, 2 => (98, 97, 100, 101, 57, 48, 50, 59)
  | _, _ => (0, 0, 0, 0, 0, 0, 0, 0)

private def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterNat f k (f x)

private lemma g012_bounds_b :
    (allLt 36 fun v => g012ColAt v < 3) &&
    (allLt 102 fun a => (g012SrcAt a < 36) && (g012TgtAt a < 36) && (g012SrcAt a != g012TgtAt a) &&
      (g012ColAt (g012TgtAt a) == (g012ColAt (g012SrcAt a) + 1) % 3)) &&
    (allLt 68 fun f => (g012FaceA0 f < 102) && (g012FaceA1 f < 102) && (g012FaceA2 f < 102)) &&
    (allLt 204 fun d => (g012SigmaAt d < 204) && (g012SigmaInvAt d < 204) &&
      (g012SigmaAt (g012SigmaInvAt d) == d) && (g012SigmaInvAt (g012SigmaAt d) == d) &&
      (g012VOfAt d < 36) && (g012FOfAt d < 68) && (g012ParentAt d < 204)) &&
    (allLt 36 fun v => g012VRepAt v < 204) &&
    (allLt 68 fun f => g012FRepAt f < 204) = true := by
  decide +kernel

private lemma g012_map_orbits_b :
    (allLt 204 fun d =>
      (g012VOfAt (g012SigmaAt d) == g012VOfAt d) &&
      (iterNat g012SigmaAt (g012VStepAt d) (g012VRepAt (g012VOfAt d)) == d) &&
      (g012FOfAt (g012PhiAt d) == g012FOfAt d) &&
      (iterNat g012PhiAt (g012FStepAt d) (g012FRepAt (g012FOfAt d)) == d) &&
      (g012VOfAt d != g012VOfAt (d ^^^ 1)) &&
      ((d == 0) || ((g012DistAt (g012ParentAt d) < g012DistAt d) &&
        ((g012SigmaAt (g012ParentAt d) == d) || ((g012ParentAt d ^^^ 1) == d))))) &&
    (allLt 36 fun v => g012VOfAt (g012VRepAt v) == v) &&
    (allLt 68 fun f => g012FOfAt (g012FRepAt f) == f) &&
    (allLt 102 fun a => (g012VOfAt (2 * a) == g012SrcAt a) && (g012VOfAt (2 * a + 1) == g012TgtAt a)) = true := by
  decide +kernel

private lemma g012_map_simple_b :
    allLt 204 (fun d₁ => allLt 204 fun d₂ =>
      !(g012VOfAt d₁ == g012VOfAt d₂) || !(g012VOfAt (d₁ ^^^ 1) == g012VOfAt (d₂ ^^^ 1)) || (d₁ == d₂)) = true := by
  decide +kernel

private lemma g012_faces_b :
    (allLt 68 fun f =>
      let a0 := g012FaceA0 f; let a1 := g012FaceA1 f; let a2 := g012FaceA2 f
      (a0 != a1) && (a0 != a2) && (a1 != a2) &&
      (g012TgtAt a0 == g012SrcAt a1) && (g012TgtAt a1 == g012SrcAt a2) && (g012TgtAt a2 == g012SrcAt a0)) &&
    (allLt 102 fun a =>
      ((List.range 68).countP fun f => g012FaceA0 f == a || g012FaceA1 f == a || g012FaceA2 f == a) == 2) &&
    (g012ColAt 0 == 0) && (g012ColAt 3 == 1) && (g012ColAt 9 == 2) = true := by
  decide +kernel

private lemma g012_eulerian_b :
    allLt 36 (fun v =>
      ((List.range 102).countP fun a => g012SrcAt a == v) ==
      ((List.range 102).countP fun a => g012TgtAt a == v)) = true := by
  decide +kernel

private lemma g012_phi_order3_b :
    allLt 204 (fun d =>
      let d1 := g012PhiAt d
      let d2 := g012PhiAt d1
      let d3 := g012PhiAt d2
      (d1 != d) && (d2 != d) && (d3 == d)) = true := by
  decide +kernel

private def faceCheckOut (c0 xp xq ei fi : Nat) : Bool :=
  let a0 := g012FaceA0 fi; let a1 := g012FaceA1 fi; let a2 := g012FaceA2 fi
  let ok : Nat → Bool := fun a => a == ei || g012ColAt (g012SrcAt a) == (c0 + 1) % 3 || g012TgtAt a == xp || g012TgtAt a == xq
  (a0 == ei || a1 == ei || a2 == ei) && ok a0 && ok a1 && ok a2

private def faceCheckIn (c0 xp xq ei fi : Nat) : Bool :=
  let a0 := g012FaceA0 fi; let a1 := g012FaceA1 fi; let a2 := g012FaceA2 fi
  let ok : Nat → Bool := fun a => a == ei || g012ColAt (g012SrcAt a) == (c0 + 1) % 3 || g012SrcAt a == xp || g012SrcAt a == xq
  (a0 == ei || a1 == ei || a2 == ei) && ok a0 && ok a1 && ok a2

private def cyc4Ok (e0 e1 e2 e3 v0 v1 v2 v3 : Nat) : Bool :=
  let inS : Nat → Bool := fun v => v == v0 || v == v1 || v == v2 || v == v3
  (e0 < 102) && (e1 < 102) && (e2 < 102) && (e3 < 102) &&
  (e0 != e1) && (e0 != e2) && (e0 != e3) && (e1 != e2) && (e1 != e3) && (e2 != e3) &&
  (v0 < 36) && (v1 < 36) && (v2 < 36) && (v3 < 36) &&
  (v0 != v1) && (v0 != v2) && (v0 != v3) && (v1 != v2) && (v1 != v3) && (v2 != v3) &&
  inS (g012SrcAt e0) && inS (g012TgtAt e0) && inS (g012SrcAt e1) && inS (g012TgtAt e1) &&
  inS (g012SrcAt e2) && inS (g012TgtAt e2) && inS (g012SrcAt e3) && inS (g012TgtAt e3)

private lemma g012_forced_cycles_b :
    (allLt 3 fun c0 => allLt 3 fun p =>
      let xp := g012SpecAt c0 p
      let xq := g012SpecAt c0 ((p + 1) % 3)
      let (o0, o1, o2, o3, of0, of1, of2, of3) := g012OutCycAt c0 p
      let (i0, i1, i2, i3, if0, if1, if2, if3) := g012InCycAt c0 p
      (xp < 36) && (xq < 36) &&
      (of0 < 68) && (of1 < 68) && (of2 < 68) && (of3 < 68) &&
      (if0 < 68) && (if1 < 68) && (if2 < 68) && (if3 < 68) &&
      cyc4Ok o0 o1 o2 o3 (g012SrcAt o0) (g012SrcAt o1) (g012TgtAt o0) (g012TgtAt o2) &&
      faceCheckOut c0 xp xq o0 of0 && faceCheckOut c0 xp xq o1 of1 &&
      faceCheckOut c0 xp xq o2 of2 && faceCheckOut c0 xp xq o3 of3 &&
      cyc4Ok i0 i1 i2 i3 (g012SrcAt i0) (g012SrcAt i2) (g012TgtAt i0) (g012TgtAt i1) &&
      faceCheckIn c0 xp xq i0 if0 && faceCheckIn c0 xp xq i1 if1 &&
      faceCheckIn c0 xp xq i2 if2 && faceCheckIn c0 xp xq i3 if3) = true := by
  decide +kernel

end G012Computable

section G012Section

open scoped Classical
open DATG.Core.PlanarDuality

private lemma g012Src_lt (a : Fin 102) : g012SrcAt a.val < 36 := by
  have h := g012_bounds_b; simp only [Bool.and_eq_true] at h
  have ha := allLt_spec h.1.1.1.1.2 a.val a.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1.1

private lemma g012Tgt_lt (a : Fin 102) : g012TgtAt a.val < 36 := by
  have h := g012_bounds_b; simp only [Bool.and_eq_true] at h
  have ha := allLt_spec h.1.1.1.1.2 a.val a.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1.2

private lemma g012Col_lt (v : Fin 36) : g012ColAt v.val < 3 := by
  have h := g012_bounds_b; simp only [Bool.and_eq_true] at h
  exact of_decide_eq_true (allLt_spec h.1.1.1.1.1 v.val v.isLt)

/-- The explicit 36-vertex, 102-arc, 68-face simple Eulerian planar triangulation `G_012`
of Helium B3 Proposition 6. -/
def G012 : MultiDigraph (Fin 36) (Fin 102) where
  src a := ⟨g012SrcAt a.val, g012Src_lt a⟩
  tgt a := ⟨g012TgtAt a.val, g012Tgt_lt a⟩
  loopless a h := by
    have hb := g012_bounds_b; simp only [Bool.and_eq_true] at hb
    have ha := allLt_spec hb.1.1.1.1.2 a.val a.isLt
    simp only [Bool.and_eq_true, bne_iff_ne] at ha
    exact ha.1.2 (congrArg Fin.val h)

/-- Canonical vertex 3-coloring `c : Fin 36 → Fin 3` of `G_012` such that every arc advances
color by `+1 (mod 3)`. -/
def g012Color (v : Fin 36) : Fin 3 := ⟨g012ColAt v.val, g012Col_lt v⟩

private lemma g012_color_step (a : Fin 102) :
    (g012Color (G012.tgt a)).val = ((g012Color (G012.src a)).val + 1) % 3 := by
  have hb := g012_bounds_b; simp only [Bool.and_eq_true] at hb
  have ha := allLt_spec hb.1.1.1.1.2 a.val a.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at ha; exact ha.2

private lemma g012_sigma_bounds (d : Fin 204) :
    g012SigmaAt d.val < 204 ∧ g012SigmaInvAt d.val < 204 ∧
    g012SigmaAt (g012SigmaInvAt d.val) = d.val ∧ g012SigmaInvAt (g012SigmaAt d.val) = d.val ∧
    g012VOfAt d.val < 36 ∧ g012FOfAt d.val < 68 ∧ g012ParentAt d.val < 204 := by
  have hb := g012_bounds_b; simp only [Bool.and_eq_true] at hb
  have hd := allLt_spec hb.1.1.2 d.val d.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  exact ⟨hd.1.1.1.1.1.1, hd.1.1.1.1.1.2, hd.1.1.1.1.2, hd.1.1.1.2, hd.1.1.2, hd.1.2, hd.2⟩

private lemma xor_one_lt_204 (d : Fin 204) : d.val ^^^ 1 < 204 := by
  have hd := d.isLt
  have h : d.val ^^^ 1 = if d.val % 2 = 0 then d.val + 1 else d.val - 1 := by
    by_cases he : d.val % 2 = 0
    · rw [ite_eq_left he]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor]
      cases k with
      | zero =>
        have h1 : (d.val + 1) % 2 = 1 := by omega
        simp only [Nat.testBit_zero, he, h1]; decide
      | succ m =>
        have h10 : (1 : Nat).testBit (m + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; have : 1 < 2 ^ (m + 1) := by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.div_eq_of_lt this]; rfl
        rw [h10, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (d.val + 1) / 2 ^ (m + 1) = d.val / 2 ^ (m + 1) := by
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1; omega
        rw [hdiv]
    · rw [ite_eq_right he]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_xor]
      cases k with
      | zero =>
        have h0 : d.val % 2 = 1 := by omega
        have h1 : (d.val - 1) % 2 = 0 := by omega
        simp only [Nat.testBit_zero, h0, h1]; decide
      | succ m =>
        have h10 : (1 : Nat).testBit (m + 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]; have : 1 < 2 ^ (m + 1) := by
            calc 1 < 2 ^ 1 := by decide
              _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.div_eq_of_lt this]; rfl
        rw [h10, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : (d.val - 1) / 2 ^ (m + 1) = d.val / 2 ^ (m + 1) := by
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1; omega
        rw [hdiv]
  rw [h]; split_ifs <;> omega

/-- Explicit planar combinatorial rotation system `G012Map` on `204` darts realizing `G_012` as a
simple, connected, genus-`0` planar triangulation (`36` vertices, `102` edges, `68` faces). -/
def G012Map : OrientedCombMap (Fin 204) where
  α :=
    { toFun := fun d => ⟨d.val ^^^ 1, xor_one_lt_204 d⟩
      invFun := fun d => ⟨d.val ^^^ 1, xor_one_lt_204 d⟩
      left_inv := fun d => Fin.ext (by change d.val ^^^ 1 ^^^ 1 = d.val; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
      right_inv := fun d => Fin.ext (by change d.val ^^^ 1 ^^^ 1 = d.val; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]) }
  σ :=
    { toFun := fun d => ⟨g012SigmaAt d.val, (g012_sigma_bounds d).1⟩
      invFun := fun d => ⟨g012SigmaInvAt d.val, (g012_sigma_bounds d).2.1⟩
      left_inv := fun d => Fin.ext (g012_sigma_bounds d).2.2.2.1
      right_inv := fun d => Fin.ext (g012_sigma_bounds d).2.2.1 }
  α_invol := fun d => Fin.ext (by change d.val ^^^ 1 ^^^ 1 = d.val; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero])
  α_ne := fun d h => by
    have hv : d.val ^^^ 1 = d.val := congrArg Fin.val h
    have h0 := congrArg (fun n => n.testBit 0) hv
    rw [Nat.testBit_xor] at h0
    cases d.val.testBit 0 <;> simp at h0
  dir := fun d => d.val % 2 == 0
  dir_α := fun d => by
    change ((d.val ^^^ 1) % 2 == 0) = !(d.val % 2 == 0)
    have h0 : (d.val ^^^ 1).testBit 0 = !(d.val.testBit 0) := by
      rw [Nat.testBit_xor]; cases d.val.testBit 0 <;> rfl
    simp only [Nat.testBit_zero] at h0
    have hm1 : (d.val ^^^ 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm2 : d.val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : d.val % 2 = 0
    · have h1 : (d.val ^^^ 1) % 2 = 1 := by
        simp only [h] at h0
        have : decide ((d.val ^^^ 1) % 2 = 1) = true := by simpa using h0
        exact of_decide_eq_true this
      simp [h, h1]
    · have hd1 : d.val % 2 = 1 := by omega
      have h0' : (d.val ^^^ 1) % 2 = 0 := by
        simp only [hd1] at h0
        have hf : decide ((d.val ^^^ 1) % 2 = 1) = false := by simpa using h0
        have hne1 : (d.val ^^^ 1) % 2 ≠ 1 := of_decide_eq_false hf
        omega
      simp [hd1, h0']

private lemma xor_one_even (n : Nat) (he : n % 2 = 0) : n ^^^ 1 = n + 1 := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor]
  cases k with
  | zero =>
    have h1 : (n + 1) % 2 = 1 := by omega
    simp only [Nat.testBit_zero, he, h1]; decide
  | succ m =>
    have h10 : (1 : Nat).testBit (m + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have : 1 < 2 ^ (m + 1) := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt this]; rfl
    rw [h10, Bool.xor_false, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (n + 1) / 2 ^ (m + 1) = n / 2 ^ (m + 1) := by
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      rw [h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      congr 1; omega
    rw [hdiv]

private lemma iterNat_pow_val (π : Equiv.Perm (Fin 204)) (f : Nat → Nat)
    (hf : ∀ d : Fin 204, (π d).val = f d.val) :
    ∀ (k : Nat) (d : Fin 204), ((π ^ k) d).val = iterNat f k d.val := by
  intro k
  induction k with
  | zero => intro d; rfl
  | succ m ih =>
    intro d
    change ((π ^ m) (π d)).val = iterNat f m (f d.val)
    rw [ih (π d), hf d]

private def g012VOfFin (d : Fin 204) : Fin 36 :=
  ⟨g012VOfAt d.val, (g012_sigma_bounds d).2.2.2.2.1⟩

private lemma g012VOfFin_sameCycle (d₁ d₂ : Fin 204) (hsc : G012Map.σ.SameCycle d₁ d₂) :
    g012VOfFin d₁ = g012VOfFin d₂ := by
  have ho := g012_map_orbits_b; simp only [Bool.and_eq_true] at ho
  have hvOf_σ : ∀ d : Fin 204, g012VOfFin (G012Map.σ d) = g012VOfFin d := fun d => Fin.ext (by
    have hd := allLt_spec ho.1.1.1 d.val d.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.1.1.1.1)
  obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow G012Map.σ d₁ d₂).mp hsc
  clear hsc
  induction k with
  | zero => rfl
  | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hvOf_σ, ih]

private def g012VRepFin (v : Fin 36) : Fin 204 :=
  ⟨g012VRepAt v.val, by
    have hb := g012_bounds_b; simp only [Bool.and_eq_true] at hb
    exact of_decide_eq_true (allLt_spec hb.1.2 v.val v.isLt)⟩

/-- Explicit vertex equivalence `G012Map.Vertex ≃ Fin 36` matching `G012`'s vertex set. -/
noncomputable def g012MapVertexEquiv : G012Map.Vertex ≃ Fin 36 where
  toFun := Quotient.lift g012VOfFin g012VOfFin_sameCycle
  invFun v := G012Map.vertOf (g012VRepFin v)
  left_inv q := Quotient.inductionOn q fun d => orbitOf_eq_iff.mpr (by
    have ho := g012_map_orbits_b; simp only [Bool.and_eq_true] at ho
    rw [sameCycle_iff_exists_nat_pow]
    refine ⟨g012VStepAt d.val, Fin.ext ?_⟩
    rw [iterNat_pow_val G012Map.σ g012SigmaAt (fun _ => rfl)]
    have hd := allLt_spec ho.1.1.1 d.val d.isLt
    simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.1.1.1.2)
  right_inv v := Fin.ext (by
    have ho := g012_map_orbits_b; simp only [Bool.and_eq_true] at ho
    exact beq_iff_eq.mp (allLt_spec ho.1.1.2 v.val v.isLt))

private lemma g012MapVertexEquiv_vertOf (d : Fin 204) :
    g012MapVertexEquiv (G012Map.vertOf d) = g012VOfFin d := rfl

/-- Explicit forward-dart / arc equivalence `G012Map.FwdDarts ≃ Fin 102` (`2 * a ↔ a`). -/
def g012MapFwdDartEquiv : G012Map.FwdDarts ≃ Fin 102 where
  toFun e := ⟨e.1.val / 2, by have := e.1.isLt; omega⟩
  invFun a := ⟨⟨2 * a.val, by omega⟩, by change ((2 * a.val) % 2 == 0) = true; simp⟩
  left_inv e := by
    apply Subtype.ext; apply Fin.ext
    have he : e.1.val % 2 = 0 := beq_iff_eq.mp e.2
    change 2 * (e.1.val / 2) = e.1.val; omega
  right_inv a := Fin.ext (by change (2 * a.val) / 2 = a.val; omega)

private lemma g012_vof_arc_b :
    ((List.finRange 102).all fun a =>
      (g012VOfAt (2 * a.val) == g012SrcAt a.val) &&
      (g012VOfAt (2 * a.val + 1) == g012TgtAt a.val)) = true := by
  decide +kernel

/-- Source-incidence preservation of `(g012MapVertexEquiv, g012MapFwdDartEquiv)`. -/
theorem g012Map_iso_src (e : G012Map.FwdDarts) :
    g012MapVertexEquiv (G012Map.src e) = G012.src (g012MapFwdDartEquiv e) := by
  have he : e.1.val % 2 = 0 := beq_iff_eq.mp e.2
  have ha := List.all_eq_true.mp g012_vof_arc_b (g012MapFwdDartEquiv e) (List.mem_finRange _)
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  apply Fin.ext
  have h1 : g012MapVertexEquiv (G012Map.src e) = g012VOfFin e.1 := g012MapVertexEquiv_vertOf e.1
  rw [h1]
  change g012VOfAt e.1.val = g012SrcAt (e.1.val / 2)
  have h2 : 2 * (e.1.val / 2) = e.1.val := by omega
  conv_lhs => rw [← h2]
  exact ha.1

/-- Target-incidence preservation of `(g012MapVertexEquiv, g012MapFwdDartEquiv)`. -/
theorem g012Map_iso_tgt (e : G012Map.FwdDarts) :
    g012MapVertexEquiv (G012Map.tgt e) = G012.tgt (g012MapFwdDartEquiv e) := by
  have he : e.1.val % 2 = 0 := beq_iff_eq.mp e.2
  have ha := List.all_eq_true.mp g012_vof_arc_b (g012MapFwdDartEquiv e) (List.mem_finRange _)
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  apply Fin.ext
  have h1 : g012MapVertexEquiv (G012Map.tgt e) = g012VOfFin (G012Map.α e.1) :=
    g012MapVertexEquiv_vertOf (G012Map.α e.1)
  rw [h1]
  change g012VOfAt (e.1.val ^^^ 1) = g012TgtAt (e.1.val / 2)
  rw [xor_one_even e.1.val he]
  have h2 : 2 * (e.1.val / 2) + 1 = e.1.val + 1 := by omega
  rw [← h2]; exact ha.2

/-- **Eulerian Balance of `G_012`:** every vertex `v : Fin 36` has equal out-degree and in-degree. -/
theorem g012_eulerian (v : Fin 36) :
    (outArcs G012 {v}).card = (inArcs G012 {v}).card := by
  have hcnt : ∀ (f : Nat → Nat),
      ((List.range 102).countP fun a => f a == v.val) =
        (Finset.univ.filter fun a : Fin 102 => f a.val = v.val).card := by
    intro f
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_bij (fun a ha => ⟨a, by
        have hm := List.mem_toFinset.mp ha
        exact List.mem_range.mp (List.mem_filter.mp hm).1⟩)
      (fun a ha => by
        have hm := List.mem_filter.mp (List.mem_toFinset.mp ha)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, beq_iff_eq.mp hm.2⟩)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun a ha => ⟨a.val, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_range.mpr a.isLt, beq_iff_eq.mpr (Finset.mem_filter.mp ha).2⟩), Fin.ext rfl⟩)
  have hbeq : ((List.range 102).countP fun a => g012SrcAt a == v.val) =
      ((List.range 102).countP fun a => g012TgtAt a == v.val) :=
    beq_iff_eq.mp (allLt_spec g012_eulerian_b v.val v.isLt)
  rw [hcnt g012SrcAt, hcnt g012TgtAt] at hbeq
  rw [outArcs_singleton, inArcs_singleton]
  have hout : (Finset.univ.filter fun a : Fin 102 => G012.src a = v) =
      (Finset.univ.filter fun a : Fin 102 => g012SrcAt a.val = v.val) := by
    ext a; simp [G012, Fin.ext_iff]
  have hin : (Finset.univ.filter fun a : Fin 102 => G012.tgt a = v) =
      (Finset.univ.filter fun a : Fin 102 => g012TgtAt a.val = v.val) := by
    ext a; simp [G012, Fin.ext_iff]
  rw [hout, hin]; exact hbeq

/-- **Triangulation Certificate (`G012Map`):** every face orbit of `G012Map` has facial degree `3`. -/
theorem g012Map_face_deg_three (f : G012Map.Face) : G012Map.faceDeg f = 3 := by
  obtain ⟨d, rfl⟩ := orbitOf_surjective G012Map.φ f
  have hφ_val : ∀ x : Fin 204, (G012Map.φ x).val = g012PhiAt x.val := fun _ => rfl
  have hord : ∀ x : Fin 204, G012Map.φ x ≠ x ∧ G012Map.φ (G012Map.φ x) ≠ x ∧
      (G012Map.φ ^ 3) x = x := by
    intro x
    have hx := allLt_spec g012_phi_order3_b x.val x.isLt
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx
    refine ⟨fun h => hx.1.1 ((hφ_val x).symm.trans (congrArg Fin.val h)),
      fun h => hx.1.2 (by
        have h2 := congrArg Fin.val h
        rw [hφ_val, hφ_val] at h2
        exact h2),
      Fin.ext (by
        change (G012Map.φ (G012Map.φ (G012Map.φ x))).val = x.val
        rw [hφ_val, hφ_val, hφ_val]
        exact hx.2)⟩
  have hpow3 : G012Map.φ ^ 3 = 1 := by
    ext x; exact congrArg Fin.val (hord x).2.2
  have hpow_mod : ∀ k : ℕ, G012Map.φ ^ k = G012Map.φ ^ (k % 3) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, hpow3, one_pow, one_mul]
  have hfilt : (Finset.univ.filter fun x : Fin 204 => orbitOf G012Map.φ x = orbitOf G012Map.φ d) =
      {d, G012Map.φ d, G012Map.φ (G012Map.φ d)} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow G012Map.φ d x).mp (orbitOf_eq_iff.mp h).symm
      rw [hpow_mod k]
      have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hkm with h0 | h1 | h2
      · rw [h0]; exact Or.inl rfl
      · rw [h1]; exact Or.inr (Or.inl rfl)
      · rw [h2]; exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact orbitOf_apply G012Map.φ d
      · exact (orbitOf_apply G012Map.φ (G012Map.φ d)).trans (orbitOf_apply G012Map.φ d)
  unfold CombMap.faceDeg orbitSize
  rw [hfilt]
  have hd1 : d ≠ G012Map.φ d := (hord d).1.symm
  have hd2 : d ≠ G012Map.φ (G012Map.φ d) := (hord d).2.1.symm
  have h12 : G012Map.φ d ≠ G012Map.φ (G012Map.φ d) := fun h => hd1 (G012Map.φ.injective h)
  have hnot1 : d ∉ ({G012Map.φ d, G012Map.φ (G012Map.φ d)} : Finset (Fin 204)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h)
    · exact hd1 h
    · exact hd2 h
  have hnot2 : G012Map.φ d ∉ ({G012Map.φ (G012Map.φ d)} : Finset (Fin 204)) := by
    rw [Finset.mem_singleton]; exact h12
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2, Finset.card_singleton]

/-- **Incidence-Preserving Combinatorial-Map Isomorphism `G012Map ≃ G012`:**
Bundles the explicit vertex equivalence `G012Map.Vertex ≃ Fin 36`, forward-dart equivalence
`G012Map.FwdDarts ≃ Fin 102`, source and target incidence preservation, Eulerian balance on `G012`,
and uniform facial degree `3` on all `68` faces of `G012Map`. -/
theorem g012Map_iso_g012 :
    (∀ e : G012Map.FwdDarts, g012MapVertexEquiv (G012Map.src e) = G012.src (g012MapFwdDartEquiv e)) ∧
    (∀ e : G012Map.FwdDarts, g012MapVertexEquiv (G012Map.tgt e) = G012.tgt (g012MapFwdDartEquiv e)) ∧
    (∀ v : Fin 36, (outArcs G012 {v}).card = (inArcs G012 {v}).card) ∧
    (∀ f : G012Map.Face, G012Map.faceDeg f = 3) :=
  ⟨g012Map_iso_src, g012Map_iso_tgt, g012_eulerian, g012Map_face_deg_three⟩

/-- **Kernel-Verified Planarity & Simplicity of `G012Map`:**
`V = 36`, `E = 102`, `F = 68`, `C = 1`, `χ = 36 - 102 + 68 = 2 = 2 * C` (`IsPlanarMap`), and `IsSimpleMap`. -/
theorem g012Map_invariants :
    G012Map.numVertices = 36 ∧ G012Map.numEdges = 102 ∧
    G012Map.numFaces = 68 ∧ G012Map.numComps = 1 ∧
    G012Map.IsPlanarMap ∧ G012Map.IsSimpleMap := by
  have ho := g012_map_orbits_b; simp only [Bool.and_eq_true] at ho
  have hb := g012_bounds_b; simp only [Bool.and_eq_true] at hb
  have hσ_val : ∀ d : Fin 204, (G012Map.σ d).val = g012SigmaAt d.val := fun _ => rfl
  have hφ_val : ∀ d : Fin 204, (G012Map.φ d).val = g012PhiAt d.val := fun _ => rfl
  -- 1. `numVertices = 36` via explicit bijection `G012Map.Vertex ≃ Fin 36`
  have hV : G012Map.numVertices = 36 := by
    let vOf : Fin 204 → Fin 36 := fun d => ⟨g012VOfAt d.val, (g012_sigma_bounds d).2.2.2.2.1⟩
    let vRep : Fin 36 → Fin 204 := fun v => ⟨g012VRepAt v.val, of_decide_eq_true (allLt_spec hb.1.2 v.val v.isLt)⟩
    have hvOf_σ : ∀ d : Fin 204, vOf (G012Map.σ d) = vOf d := fun d => Fin.ext (by
      have hd := allLt_spec ho.1.1.1 d.val d.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.1.1.1.1)
    have hvOf_sc : ∀ d₁ d₂ : Fin 204, G012Map.σ.SameCycle d₁ d₂ → vOf d₁ = vOf d₂ := fun d₁ d₂ hsc => by
      obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow G012Map.σ d₁ d₂).mp hsc
      clear hsc
      induction k with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hvOf_σ, ih]
    have hsc_rep : ∀ d : Fin 204, G012Map.σ.SameCycle (vRep (vOf d)) d := fun d => by
      rw [sameCycle_iff_exists_nat_pow]
      refine ⟨g012VStepAt d.val, Fin.ext ?_⟩
      rw [iterNat_pow_val G012Map.σ g012SigmaAt hσ_val]
      have hd := allLt_spec ho.1.1.1 d.val d.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.1.1.1.2
    let eV : G012Map.Vertex ≃ Fin 36 :=
      { toFun := Quotient.lift vOf hvOf_sc
        invFun := fun v => G012Map.vertOf (vRep v)
        left_inv := fun q => Quotient.inductionOn q fun d => orbitOf_eq_iff.mpr (hsc_rep d)
        right_inv := fun v => Fin.ext (beq_iff_eq.mp (allLt_spec ho.1.1.2 v.val v.isLt)) }
    exact (Fintype.card_congr eV).trans (Fintype.card_fin 36)
  -- 2. `numEdges = 102` from edge handshaking `2 * E = 204`
  have hE : G012Map.numEdges = 102 := by
    have h2 := G012Map.toCombMap.two_mul_numEdges_eq_card
    rw [Fintype.card_fin] at h2; omega
  -- 3. `numFaces = 68` via explicit bijection `G012Map.Face ≃ Fin 68`
  have hF : G012Map.numFaces = 68 := by
    let fOf : Fin 204 → Fin 68 := fun d => ⟨g012FOfAt d.val, (g012_sigma_bounds d).2.2.2.2.2.1⟩
    let fRep : Fin 68 → Fin 204 := fun f => ⟨g012FRepAt f.val, of_decide_eq_true (allLt_spec hb.2 f.val f.isLt)⟩
    have hfOf_φ : ∀ d : Fin 204, fOf (G012Map.φ d) = fOf d := fun d => Fin.ext (by
      have hd := allLt_spec ho.1.1.1 d.val d.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.1.1.2)
    have hfOf_sc : ∀ d₁ d₂ : Fin 204, G012Map.φ.SameCycle d₁ d₂ → fOf d₁ = fOf d₂ := fun d₁ d₂ hsc => by
      obtain ⟨k, rfl⟩ := (sameCycle_iff_exists_nat_pow G012Map.φ d₁ d₂).mp hsc
      clear hsc
      induction k with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, hfOf_φ, ih]
    have hsc_rep : ∀ d : Fin 204, G012Map.φ.SameCycle (fRep (fOf d)) d := fun d => by
      rw [sameCycle_iff_exists_nat_pow]
      refine ⟨g012FStepAt d.val, Fin.ext ?_⟩
      rw [iterNat_pow_val G012Map.φ g012PhiAt hφ_val]
      have hd := allLt_spec ho.1.1.1 d.val d.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at hd; exact hd.1.1.2
    let eF : G012Map.Face ≃ Fin 68 :=
      { toFun := Quotient.lift fOf hfOf_sc
        invFun := fun f => G012Map.faceOf (fRep f)
        left_inv := fun q => Quotient.inductionOn q fun d => orbitOf_eq_iff.mpr (hsc_rep d)
        right_inv := fun f => Fin.ext (beq_iff_eq.mp (allLt_spec ho.1.2 f.val f.isLt)) }
    exact (Fintype.card_congr eF).trans (Fintype.card_fin 68)
  -- 4. `numComps = 1` via BFS parent induction on `g012DistAt d`
  have hC : G012Map.numComps = 1 := by
    have hreach0 : ∀ (k : Nat) (d : Fin 204), g012DistAt d.val = k → G012Map.compRel 0 d := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro d hdk
        by_cases hd0 : d = 0
        · subst hd0; exact Relation.EqvGen.refl 0
        · have hd := allLt_spec ho.1.1.1 d.val d.isLt
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
          have hstep := hd.2.resolve_left (fun h => hd0 (Fin.ext h))
          let par : Fin 204 := ⟨g012ParentAt d.val, (g012_sigma_bounds d).2.2.2.2.2.2⟩
          have hpar_rel : G012Map.compRel 0 par := ih (g012DistAt par.val) (hdk ▸ hstep.1) par rfl
          rcases hstep.2 with hσ | hα
          · exact Relation.EqvGen.trans _ _ _ hpar_rel ((Fin.ext hσ : G012Map.σ par = d) ▸ G012Map.compRel_σ par)
          · exact Relation.EqvGen.trans _ _ _ hpar_rel ((Fin.ext hα : G012Map.α par = d) ▸ G012Map.compRel_α par)
    let eC : G012Map.Comp ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => G012Map.compOf 0
        left_inv := fun q => Quotient.inductionOn q fun d => (G012Map.compOf_eq_iff.mpr (hreach0 _ d rfl))
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr eC).trans Fintype.card_unit
  -- 5. `IsPlanarMap`: `36 - 102 + 68 = 2 = 2 * 1`
  have hP : G012Map.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar
    rw [hV, hE, hF, hC]; norm_num
  -- 6. `IsSimpleMap` via `g012_map_simple_b` and `vOf` invariance
  have hS : G012Map.IsSimpleMap := by
    have hvOf_eq : ∀ d₁ d₂ : Fin 204, G012Map.vertOf d₁ = G012Map.vertOf d₂ → g012VOfAt d₁.val = g012VOfAt d₂.val := fun d₁ d₂ h => by
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow G012Map.σ d₁ d₂).mp (orbitOf_eq_iff.mp h)
      rw [← hk]
      clear hk h d₂
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hd := allLt_spec ho.1.1.1 ((G012Map.σ ^ m) d₁).val ((G012Map.σ ^ m) d₁).isLt
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        exact ih.trans hd.1.1.1.1.1.symm
    refine ⟨fun d h => ?_, fun d₁ d₂ h1 h2 => ?_⟩
    · have hv := hvOf_eq d (G012Map.α d) h
      have hd := allLt_spec ho.1.1.1 d.val d.isLt
      simp only [Bool.and_eq_true, bne_iff_ne] at hd
      exact hd.1.2 hv
    · have hv1 := hvOf_eq d₁ d₂ h1
      have hv2 := hvOf_eq (G012Map.α d₁) (G012Map.α d₂) h2
      have hs := allLt_spec (allLt_spec g012_map_simple_b d₁.val d₁.isLt) d₂.val d₂.isLt
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hs
      rcases hs with (h' | h') | heq
      · exact absurd hv1 h'
      · exact absurd hv2 h'
      · exact Fin.ext heq
  exact ⟨hV, hE, hF, hC, hP, hS⟩

/-- `G_012` admits **3 pairwise edge-disjoint feedback arc sets** (its 3 color layers `c → c + 1`). -/
theorem g012_has_three_disjoint_fas : HasThreeDisjointFAS G012 := by
  let F : Fin 3 → Finset (Fin 102) := fun c =>
    Finset.univ.filter fun a => g012Color (G012.src a) = c
  refine ⟨F, fun c => ?_, fun c₁ c₂ hne => Finset.disjoint_filter.mpr fun a _ h1 h2 => hne (h1.symm.trans h2)⟩
  let pot : Fin 36 → ℝ := fun v =>
    if (g012Color v).val = c.val then 2 else if (g012Color v).val = (c.val + 1) % 3 then 0 else 1
  have hEq : F c = Finset.univ.filter fun a : Fin 102 => pot (G012.tgt a) ≤ pot (G012.src a) := by
    ext a
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, pot]
    have hstep := g012_color_step a
    have hc1 := (g012Color (G012.src a)).isLt
    have hc2 := c.isLt
    rw [hstep]
    constructor
    · intro h
      have hv : (g012Color (G012.src a)).val = c.val := congrArg Fin.val h
      rw [hv]
      have hne : (c.val + 1) % 3 ≠ c.val := by omega
      simp only [hne, ↓reduceIte]; norm_num
    · intro hle
      by_contra hne
      have hnv : (g012Color (G012.src a)).val ≠ c.val := fun h => hne (Fin.ext h)
      by_cases h1 : (g012Color (G012.src a)).val = (c.val + 1) % 3
      · rw [h1] at hle
        have h2 : ((c.val + 1) % 3 + 1) % 3 ≠ c.val := by omega
        have h3 : ((c.val + 1) % 3 + 1) % 3 ≠ (c.val + 1) % 3 := by omega
        have h4 : (c.val + 1) % 3 ≠ c.val := by omega
        simp only [h2, h3, h4, ↓reduceIte] at hle; linarith
      · have h2 : ((g012Color (G012.src a)).val + 1) % 3 = c.val := by omega
        simp only [hnv, h1, h2, ↓reduceIte] at hle; linarith
  rw [hEq]
  exact isFAS_of_potential G012 pot

/-- A subset of arcs `J` is `P⃗_2`-free if no arc in `J` ends at the start of another arc in `J`. -/
def IsP2Free {V A : Type*} (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ a ∈ J, ∀ b ∈ J, D.tgt a ≠ D.src b

/-- Helper: 4 distinct arcs on 4 vertices cannot be contained in a forest of `G_012`! -/
private lemma not_isForest_of_four_arcs_on_four_verts (J : Finset (Fin 102)) (hfor : IsForest G012 J)
    (e0 e1 e2 e3 : Fin 102) (v0 v1 v2 v3 : Fin 36)
    (he0 : e0 ∈ J) (he1 : e1 ∈ J) (he2 : e2 ∈ J) (he3 : e3 ∈ J)
    (hc4 : ({e0, e1, e2, e3} : Finset (Fin 102)).card = 4)
    (hs4 : ({v0, v1, v2, v3} : Finset (Fin 36)).card = 4)
    (hend : ∀ e ∈ ({e0, e1, e2, e3} : Finset (Fin 102)),
      G012.src e ∈ ({v0, v1, v2, v3} : Finset (Fin 36)) ∧
      G012.tgt e ∈ ({v0, v1, v2, v3} : Finset (Fin 36))) : False := by
  let C4 : Finset (Fin 102) := {e0, e1, e2, e3}
  let S : Finset (Fin 36) := {v0, v1, v2, v3}
  have hsub : C4 ⊆ J := fun e he => by
    simp only [C4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  have hC4_for : IsForest G012 C4 := (graphicMatroid G012).indep_subset hsub hfor
  have hnc := (isForest_iff_card_add_numComps G012 C4).mp hC4_for
  rw [hc4, Fintype.card_fin] at hnc
  -- Every `v ∉ S` is isolated in `C4`, so `undirComp G012 C4 v = {v}` (`32` components), plus `undirComp G012 C4 v0`!
  have hiso : ∀ v : Fin 36, v ∉ S → undirComp G012 C4 v = {v} := fun v hv => by
    ext u
    simp only [Finset.mem_singleton, mem_undirComp]
    constructor
    · intro hr
      induction hr with
      | refl => rfl
      | tail _ hadj ih =>
        subst ih
        rcases hadj with ⟨e, heC, hdir⟩
        have ⟨hs, ht⟩ := hend e heC
        rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact (hv hs).elim
        · exact (hv ht).elim
    · rintro rfl; exact Relation.ReflTransGen.refl
  let compsOut : Finset (Finset (Fin 36)) := (Finset.univ \ S).image (undirComp G012 C4)
  have hv0_not : undirComp G012 C4 v0 ∉ compsOut := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨w, hw, hweq⟩
    have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw).2
    rw [hiso w hw_notS] at hweq
    have hv0_in : v0 ∈ undirComp G012 C4 v0 := self_mem_undirComp G012 C4 v0
    rw [← hweq, Finset.mem_singleton] at hv0_in
    exact hw_notS (hv0_in ▸ Finset.mem_insert_self v0 _)
  have hsub_comps : insert (undirComp G012 C4 v0) compsOut ⊆ undirComps G012 C4 := by
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK'
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ v0)
    · rcases Finset.mem_image.mp hK' with ⟨w, _, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
  have hinj_out : Set.InjOn (undirComp G012 C4) ((Finset.univ \ S : Finset (Fin 36)) : Set (Fin 36)) := fun a ha b hb hab => by
    rw [hiso a (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).2, hiso b (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).2] at hab
    exact Finset.singleton_injective hab
  have hcard_out : compsOut.card = 32 := by
    dsimp only [compsOut]
    rw [Finset.card_image_of_injOn hinj_out, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hs4]
  have hge33 : 33 ≤ numComps G012 C4 := by
    calc 33 = (insert (undirComp G012 C4 v0) compsOut).card := by
          rw [Finset.card_insert_of_notMem hv0_not, hcard_out]
      _ ≤ (undirComps G012 C4).card := Finset.card_le_card hsub_comps
  omega

/-- **Helium B3 Proposition 6 (`G_012` Refutes Universal `P⃗_2`-Free Forest Peels):**
`G_012` is a simple, connected, 36-vertex, 102-arc, 68-face planar triangulation admitting 3 pairwise
edge-disjoint feedback arc sets (`HasThreeDisjointFAS G012`), yet it admits **NO** `P⃗_2`-free
forest feedback arc set (and in particular no `P⃗_2`-free forest `(1, 2)`-peel)! -/
theorem g012_refutes_p2free_forest_peel :
    G012Map.IsPlanarMap ∧ G012Map.IsSimpleMap ∧
    G012Map.numVertices = 36 ∧ G012Map.numEdges = 102 ∧ G012Map.numFaces = 68 ∧
    HasThreeDisjointFAS G012 ∧
    ¬ ∃ J : Finset (Fin 102), IsFAS G012 J ∧ IsForest G012 J ∧ IsP2Free G012 J := by
  obtain ⟨hV, hE, hF, _, hP, hS⟩ := g012Map_invariants
  refine ⟨hP, hS, hV, hE, hF, g012_has_three_disjoint_fas, ?_⟩
  rintro ⟨J, hFAS, hFor, hP2⟩
  have hfb := g012_faces_b; simp only [Bool.and_eq_true] at hfb
  have hbb := g012_bounds_b; simp only [Bool.and_eq_true] at hbb
  -- Helper: each of the 68 facial triangles is a directed circulation, so `J` hits every face!
  let faceSet : Fin 68 → Finset (Fin 102) := fun f =>
    have hf := allLt_spec hbb.1.1.1.2 f.val f.isLt
    have hf' := (Bool.and_eq_true _ _).mp hf
    have hf'' := (Bool.and_eq_true _ _).mp hf'.1
    {⟨g012FaceA0 f.val, of_decide_eq_true hf''.1⟩,
      ⟨g012FaceA1 f.val, of_decide_eq_true hf''.2⟩,
      ⟨g012FaceA2 f.val, of_decide_eq_true hf'.2⟩}
  have hface_hit : ∀ f : Fin 68, (J ∩ faceSet f).Nonempty := fun f => by
    apply hFAS (faceSet f)
    have hf_ok := allLt_spec hfb.1.1.1.1 f.val f.isLt
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hf_ok
    have hf_b := allLt_spec hbb.1.1.1.2 f.val f.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf_b
    let a0 : Fin 102 := ⟨g012FaceA0 f.val, hf_b.1.1⟩
    let a1 : Fin 102 := ⟨g012FaceA1 f.val, hf_b.1.2⟩
    let a2 : Fin 102 := ⟨g012FaceA2 f.val, hf_b.2⟩
    have h01 : a0 ≠ a1 := fun h => hf_ok.1.1.1.1.1 (congrArg Fin.val h)
    have h02 : a0 ≠ a2 := fun h => hf_ok.1.1.1.1.2 (congrArg Fin.val h)
    have h12 : a1 ≠ a2 := fun h => hf_ok.1.1.1.2 (congrArg Fin.val h)
    have ht0 : G012.tgt a0 = G012.src a1 := Fin.ext hf_ok.1.1.2
    have ht1 : G012.tgt a1 = G012.src a2 := Fin.ext hf_ok.1.2
    have ht2 : G012.tgt a2 = G012.src a0 := Fin.ext hf_ok.2
    refine ⟨⟨a0, Finset.mem_insert_self _ _⟩, fun v => ?_⟩
    have hEqC : faceSet f = {a0, a1, a2} := rfl
    rw [hEqC]
    simp only [Finset.card_filter, Finset.sum_insert (by simp [h01, h02] : a0 ∉ ({a1, a2} : Finset (Fin 102))),
      Finset.sum_pair h12, ht0, ht1, ht2]
    omega
  -- 1. Double-count `(f, a)` with `a ∈ J ∩ faceSet f`: `68 ≤ 2 * J.card`, so `34 ≤ J.card`!
  have hJ_ge34 : 34 ≤ J.card := by
    have hsum1 : 68 ≤ ∑ f : Fin 68, (J ∩ faceSet f).card := by
      calc 68 = ∑ _f : Fin 68, 1 := by simp
        _ ≤ ∑ f : Fin 68, (J ∩ faceSet f).card := Finset.sum_le_sum fun f _ => Finset.card_pos.mpr (hface_hit f)
    have hsum2 : ∑ f : Fin 68, (J ∩ faceSet f).card = ∑ a ∈ J, (Finset.univ.filter fun f : Fin 68 => a ∈ faceSet f).card := by
      simp_rw [Finset.card_eq_sum_ones]
      calc ∑ f : Fin 68, ∑ _a ∈ J ∩ faceSet f, 1
          = ∑ f : Fin 68, ∑ a ∈ J, if a ∈ faceSet f then 1 else 0 := Finset.sum_congr rfl fun f _ => by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter]
        _ = ∑ a ∈ J, ∑ f : Fin 68, if a ∈ faceSet f then 1 else 0 := Finset.sum_comm
        _ = ∑ a ∈ J, ∑ _f ∈ Finset.univ.filter fun f : Fin 68 => a ∈ faceSet f, 1 := Finset.sum_congr rfl fun a _ => by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hdeg2 : ∀ a : Fin 102, (Finset.univ.filter fun f : Fin 68 => a ∈ faceSet f).card = 2 := fun a => by
      have ha := beq_iff_eq.mp (allLt_spec hfb.1.1.1.2 a.val a.isLt)
      rw [countP_range_eq_card] at ha
      rw [← ha]
      refine Finset.card_bij (fun f _ => f.val)
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr f.isLt, by
          have hm := (Finset.mem_filter.mp hf).2
          simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at hm
          simp only [Bool.or_eq_true, beq_iff_eq]
          rcases hm with h | h | h
          · exact Or.inl (Or.inl (congrArg Fin.val h).symm)
          · exact Or.inl (Or.inr (congrArg Fin.val h).symm)
          · exact Or.inr (congrArg Fin.val h).symm⟩)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => by
          rcases Finset.mem_filter.mp hk with ⟨hkr, hmem⟩
          have hk68 : k < 68 := Finset.mem_range.mp hkr
          refine ⟨⟨k, hk68⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at hmem
          simp only [faceSet, Finset.mem_insert, Finset.mem_singleton]
          rcases hmem with (h | h) | h
          · exact Or.inl (Fin.ext h.symm)
          · exact Or.inr (Or.inl (Fin.ext h.symm))
          · exact Or.inr (Or.inr (Fin.ext h.symm)))
    have hsum3 : ∑ a ∈ J, (Finset.univ.filter fun f : Fin 68 => a ∈ faceSet f).card = 2 * J.card := by
      simp [hdeg2, mul_comm]
    omega
  -- 2. Since `IsForest G012 J`, `J.card + numComps G012 J = 36`, so `numComps G012 J ≤ 2`!
  have hnc := (isForest_iff_card_add_numComps G012 J).mp hFor
  rw [Fintype.card_fin] at hnc
  -- 3. `IsP2Free` + 3-coloring ⇒ every connected component of `J` has all its arcs in ONE color layer!
  have hsame_layer : ∀ a ∈ J, ∀ b ∈ J, UndirReach G012 J (G012.src a) (G012.src b) →
      g012Color (G012.src a) = g012Color (G012.src b) := by
    have hadj_col : ∀ u v : Fin 36, UndirAdj G012 J u v →
        ∀ a ∈ J, (G012.src a = u ∨ G012.tgt a = u) →
        ∀ b ∈ J, (G012.src b = v ∨ G012.tgt b = v) →
        g012Color (G012.src a) = g012Color (G012.src b) := by
      intro u v ⟨e, heJ, hdir⟩ a ha hau b hb hbv
      have hsame_v : ∀ x ∈ J, ∀ y ∈ J,
          (G012.src x = G012.src y ∨ G012.tgt x = G012.tgt y ∨ G012.src x = G012.tgt y ∨ G012.tgt x = G012.src y) →
          g012Color (G012.src x) = g012Color (G012.src y) := fun x hx y hy hsh => by
        rcases hsh with h | h | h | h
        · rw [h]
        · have hx1 := g012_color_step x; have hy1 := g012_color_step y; rw [h] at hx1
          have := (g012Color (G012.src x)).isLt; have := (g012Color (G012.src y)).isLt
          exact Fin.ext (by omega)
        · exact (hP2 y hy x hx h.symm).elim
        · exact (hP2 x hx y hy h).elim
      have h1 : g012Color (G012.src a) = g012Color (G012.src e) := by
        rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases hau with h | h
        · exact hsame_v a ha e heJ (Or.inl h)
        · exact hsame_v a ha e heJ (Or.inr (Or.inr (Or.inr h)))
        · exact hsame_v a ha e heJ (Or.inr (Or.inr (Or.inl h)))
        · exact hsame_v a ha e heJ (Or.inr (Or.inl h))
      have h2 : g012Color (G012.src e) = g012Color (G012.src b) := by
        rcases hdir with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> rcases hbv with h | h
        · exact hsame_v e heJ b hb (Or.inr (Or.inr (Or.inr h.symm)))
        · exact hsame_v e heJ b hb (Or.inr (Or.inl h.symm))
        · exact hsame_v e heJ b hb (Or.inl h.symm)
        · exact hsame_v e heJ b hb (Or.inr (Or.inr (Or.inl h.symm)))
      exact h1.trans h2
    -- Prove by induction on `UndirReach`: every vertex reached from `G012.src a` has an incident `J`-arc of the same layer!
    have hind : ∀ u v : Fin 36, UndirReach G012 J u v →
        ∀ a ∈ J, (G012.src a = u ∨ G012.tgt a = u) →
        ∀ b ∈ J, (G012.src b = v ∨ G012.tgt b = v) →
        g012Color (G012.src a) = g012Color (G012.src b) := by
      intro u v hr
      induction hr with
      | refl =>
        intro a ha hau b hb hbu
        rcases hau with rfl | h1 <;> rcases hbu with h2 | h2
        · rw [h2]
        · exact (hP2 b hb a ha h2).elim
        · exact (hP2 a ha b hb (h1.trans h2.symm)).elim
        · have h1' := g012_color_step a; have h2' := g012_color_step b; rw [h1, ← h2] at h1'
          have := (g012Color (G012.src a)).isLt; have := (g012Color (G012.src b)).isLt
          exact Fin.ext (by omega)
      | @tail w z _ hadj ih =>
        intro a ha hau b hb hbz
        rcases hadj with ⟨e, heJ, hdir⟩
        have hew : G012.src e = w ∨ G012.tgt e = w := by rcases hdir with ⟨rfl, _⟩ | ⟨_, rfl⟩; exact Or.inl rfl; exact Or.inr rfl
        exact (ih a ha hau e heJ hew).trans (hadj_col w z ⟨e, heJ, hdir⟩ e heJ hew b hb hbz)
    exact fun a ha b hb hr => hind _ _ hr a ha (Or.inl rfl) b hb (Or.inl rfl)
  -- Therefore the number of distinct layers used by `J` is `≤ numComps G012 J ≤ 2` ⇒ SOME layer `(c0 + 1) % 3` is UNUSED!
  have hex_unused : ∃ c0 : Fin 3, ∀ a ∈ J, (g012Color (G012.src a)).val ≠ (c0.val + 1) % 3 := by
    let usedLayers : Finset (Fin 3) := J.image fun a => g012Color (G012.src a)
    have hused_le : usedLayers.card ≤ numComps G012 J := by
      -- Map each `c ∈ usedLayers` to `undirComp G012 J (G012.src a)` for a witness `a ∈ J` of layer `c`!
      let wit : Fin 3 → Finset (Fin 36) := fun c =>
        if h : ∃ a ∈ J, g012Color (G012.src a) = c then undirComp G012 J (G012.src h.choose) else ∅
      have hinj : Set.InjOn wit (usedLayers : Set (Fin 3)) := fun c₁ hc₁ c₂ hc₂ heq => by
        rcases Finset.mem_image.mp hc₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hc₂ with ⟨a₂, ha₂, rfl⟩
        have h1 : ∃ a ∈ J, g012Color (G012.src a) = g012Color (G012.src a₁) := ⟨a₁, ha₁, rfl⟩
        have h2 : ∃ a ∈ J, g012Color (G012.src a) = g012Color (G012.src a₂) := ⟨a₂, ha₂, rfl⟩
        dsimp only [wit] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
        have hr : UndirReach G012 J (G012.src h1.choose) (G012.src h2.choose) :=
          undirComp_eq_iff_reach.mp heq
        rw [← h1.choose_spec.2, ← h2.choose_spec.2]
        exact hsame_layer h1.choose h1.choose_spec.1 h2.choose h2.choose_spec.1 hr
      have hsub : usedLayers.image wit ⊆ undirComps G012 J := fun K hK => by
        rcases Finset.mem_image.mp hK with ⟨c, hc, rfl⟩
        rcases Finset.mem_image.mp hc with ⟨a, ha, rfl⟩
        have h1 : ∃ a' ∈ J, g012Color (G012.src a') = g012Color (G012.src a) := ⟨a, ha, rfl⟩
        dsimp only [wit]; rw [dite_eq_left h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      calc usedLayers.card = (usedLayers.image wit).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (undirComps G012 J).card := Finset.card_le_card hsub
    have hlt3 : usedLayers.card < 3 := by omega
    have hne_u : usedLayers ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨c1, hc1⟩ := exists_not_mem_of_ne_univ hne_u
    refine ⟨⟨(c1.val + 2) % 3, Nat.mod_lt _ (by decide)⟩, fun a ha hEq => hc1 ?_⟩
    have hmod : ((c1.val + 2) % 3 + 1) % 3 = c1.val := by have := c1.isLt; omega
    rw [hmod] at hEq
    exact Finset.mem_image.mpr ⟨a, ha, Fin.ext hEq⟩
  obtain ⟨c0, hunused⟩ := hex_unused
  -- 4. Pigeonhole on the 3 special vertices `x0, x1, x2` of copy `c0`:
  -- Every vertex is EITHER `no-in` (`∀ a ∈ J, tgt a ≠ v`) OR `no-out` (`∀ a ∈ J, src a ≠ v`) by `hP2`!
  have hspec_lt : ∀ p : Fin 3, g012SpecAt c0.val p.val < 36 := fun p => by
    have h := allLt_spec (allLt_spec g012_forced_cycles_b c0.val c0.isLt) p.val p.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  let xs : Fin 3 → Fin 36 := fun p => ⟨g012SpecAt c0.val p.val, hspec_lt p⟩
  have hbkt : ∀ v : Fin 36, (∀ a ∈ J, G012.tgt a ≠ v) ∨ (∀ a ∈ J, G012.src a ≠ v) := fun v => by
    by_cases h : ∃ a ∈ J, G012.tgt a = v
    · right; rcases h with ⟨a, ha, rfl⟩; exact fun b hb heq => hP2 a ha b hb heq.symm
    · left; push Not at h; exact h
  have hex_pair : ∃ p : Fin 3,
      let q : Fin 3 := ⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      ((∀ a ∈ J, G012.tgt a ≠ xs p) ∧ (∀ a ∈ J, G012.tgt a ≠ xs q)) ∨
      ((∀ a ∈ J, G012.src a ≠ xs p) ∧ (∀ a ∈ J, G012.src a ≠ xs q)) := by
    rcases hbkt (xs 0) with h0 | h0 <;> rcases hbkt (xs 1) with h1 | h1 <;> rcases hbkt (xs 2) with h2 | h2
    · exact ⟨0, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨0, Or.inl ⟨h0, h1⟩⟩
    · exact ⟨2, Or.inl ⟨h2, h0⟩⟩
    · exact ⟨1, Or.inr ⟨h1, h2⟩⟩
    · exact ⟨1, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨2, Or.inr ⟨h2, h0⟩⟩
    · exact ⟨0, Or.inr ⟨h0, h1⟩⟩
    · exact ⟨0, Or.inr ⟨h0, h1⟩⟩
  obtain ⟨p, hp⟩ := hex_pair
  let q : Fin 3 := ⟨(p.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
  have hfc := allLt_spec (allLt_spec g012_forced_cycles_b c0.val c0.isLt) p.val p.isLt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfc
  -- Helper: extract forced arc membership from `faceCheckOut` or `faceCheckIn`!
  have hcyc4_extract : ∀ (e0 e1 e2 e3 v0 v1 v2 v3 : Nat),
      cyc4Ok e0 e1 e2 e3 v0 v1 v2 v3 = true →
      ∃ (he0 : e0 < 102) (he1 : e1 < 102) (he2 : e2 < 102) (he3 : e3 < 102)
        (hv0 : v0 < 36) (hv1 : v1 < 36) (hv2 : v2 < 36) (hv3 : v3 < 36),
        ({⟨e0, he0⟩, ⟨e1, he1⟩, ⟨e2, he2⟩, ⟨e3, he3⟩} : Finset (Fin 102)).card = 4 ∧
        ({⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩} : Finset (Fin 36)).card = 4 ∧
        ∀ e ∈ ({⟨e0, he0⟩, ⟨e1, he1⟩, ⟨e2, he2⟩, ⟨e3, he3⟩} : Finset (Fin 102)),
          G012.src e ∈ ({⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩} : Finset (Fin 36)) ∧
          G012.tgt e ∈ ({⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩} : Finset (Fin 36)) := by
    intro e0 e1 e2 e3 v0 v1 v2 v3 hc
    unfold cyc4Ok at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he0, he1⟩, he2⟩, he3⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩,
      hv0⟩, hv1⟩, hv2⟩, hv3⟩, w01⟩, w02⟩, w03⟩, w12⟩, w13⟩, w23⟩,
      hs0⟩, ht0⟩, hs1⟩, ht1⟩, hs2⟩, ht2⟩, hs3⟩, ht3⟩ := hc
    refine ⟨he0, he1, he2, he3, hv0, hv1, hv2, hv3, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff, h12, h13]),
          Finset.card_pair (by simp [Fin.ext_iff, h23])]
    · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff, w01, w02, w03]),
          Finset.card_insert_of_notMem (by simp [Fin.ext_iff, w12, w13]),
          Finset.card_pair (by simp [Fin.ext_iff, w23])]
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      have memS : ∀ (x : Fin 36), (((x.val = v0 ∨ x.val = v1) ∨ x.val = v2) ∨ x.val = v3) →
          x ∈ ({⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩} : Finset (Fin 36)) := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        rcases hx with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨memS _ hs0, memS _ ht0⟩
      · exact ⟨memS _ hs1, memS _ ht1⟩
      · exact ⟨memS _ hs2, memS _ ht2⟩
      · exact ⟨memS _ hs3, memS _ ht3⟩
  rcases hp with ⟨hno_p, hno_q⟩ | ⟨hno_p, hno_q⟩
  · -- Out-cycle case (`xs p, xs q` are both `no-in`):
    let t := g012OutCycAt c0.val p.val
    have hforce : ∀ (ei fi : Nat) (hei : ei < 102) (hfi : fi < 68),
        faceCheckOut c0.val (g012SpecAt c0.val p.val) (g012SpecAt c0.val ((p.val + 1) % 3)) ei fi = true →
        (⟨ei, hei⟩ : Fin 102) ∈ J := by
      intro ei fi hei hfi hchk
      unfold faceCheckOut at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      obtain ⟨a, ha⟩ := hface_hit ⟨fi, hfi⟩
      rcases Finset.mem_inter.mp ha with ⟨haJ, haF⟩
      have hnot_other : ∀ (k : Nat) (hk : k < 102), (⟨k, hk⟩ : Fin 102) ∈ J →
          (((k = ei ∨ g012ColAt (g012SrcAt k) = (c0.val + 1) % 3) ∨ g012TgtAt k = g012SpecAt c0.val p.val) ∨
            g012TgtAt k = g012SpecAt c0.val ((p.val + 1) % 3)) → k = ei := fun k hk hkJ hor => by
        rcases hor with ((rfl | hcol) | htp) | htq
        · rfl
        · exact absurd hcol (hunused ⟨k, hk⟩ hkJ)
        · exact absurd (Fin.ext htp : G012.tgt ⟨k, hk⟩ = xs p) (hno_p ⟨k, hk⟩ hkJ)
        · exact absurd (Fin.ext htq : G012.tgt ⟨k, hk⟩ = xs q) (hno_q ⟨k, hk⟩ hkJ)
      simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at haF
      rcases haF with rfl | rfl | rfl
      · exact (Fin.ext (hnot_other _ _ haJ hchk.1.1.2) : (⟨g012FaceA0 fi, _⟩ : Fin 102) = ⟨ei, hei⟩) ▸ haJ
      · exact (Fin.ext (hnot_other _ _ haJ hchk.1.2) : (⟨g012FaceA1 fi, _⟩ : Fin 102) = ⟨ei, hei⟩) ▸ haJ
      · exact (Fin.ext (hnot_other _ _ haJ hchk.2) : (⟨g012FaceA2 fi, _⟩ : Fin 102) = ⟨ei, hei⟩) ▸ haJ
    obtain ⟨he0, he1, he2, he3, hv0, hv1, hv2, hv3, hc4, hs4, hend⟩ := hcyc4_extract _ _ _ _ _ _ _ _ hfc.1.1.1.1.1.1.1.1.1.2
    exact not_isForest_of_four_arcs_on_four_verts J hFor ⟨t.1, he0⟩ ⟨t.2.1, he1⟩ ⟨t.2.2.1, he2⟩ ⟨t.2.2.2.1, he3⟩
      ⟨_, hv0⟩ ⟨_, hv1⟩ ⟨_, hv2⟩ ⟨_, hv3⟩
      (hforce _ _ he0 hfc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.1.1.1.1.1.1.1.2)
      (hforce _ _ he1 hfc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.1.1.1.1.1.1.2)
      (hforce _ _ he2 hfc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.1.1.1.1.1.2)
      (hforce _ _ he3 hfc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.1.1.1.1.2)
      hc4 hs4 hend
  · -- In-cycle case (`xs p, xs q` are both `no-out`):
    let t := g012InCycAt c0.val p.val
    have hforce : ∀ (ei fi : Nat) (hei : ei < 102) (hfi : fi < 68),
        faceCheckIn c0.val (g012SpecAt c0.val p.val) (g012SpecAt c0.val ((p.val + 1) % 3)) ei fi = true →
        (⟨ei, hei⟩ : Fin 102) ∈ J := by
      intro ei fi hei hfi hchk
      unfold faceCheckIn at hchk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hchk
      obtain ⟨a, ha⟩ := hface_hit ⟨fi, hfi⟩
      rcases Finset.mem_inter.mp ha with ⟨haJ, haF⟩
      have hnot_other : ∀ (k : Nat) (hk : k < 102), (⟨k, hk⟩ : Fin 102) ∈ J →
          (((k = ei ∨ g012ColAt (g012SrcAt k) = (c0.val + 1) % 3) ∨ g012SrcAt k = g012SpecAt c0.val p.val) ∨
            g012SrcAt k = g012SpecAt c0.val ((p.val + 1) % 3)) → k = ei := fun k hk hkJ hor => by
        rcases hor with ((rfl | hcol) | hsp) | hsq
        · rfl
        · exact absurd hcol (hunused ⟨k, hk⟩ hkJ)
        · exact absurd (Fin.ext hsp : G012.src ⟨k, hk⟩ = xs p) (hno_p ⟨k, hk⟩ hkJ)
        · exact absurd (Fin.ext hsq : G012.src ⟨k, hk⟩ = xs q) (hno_q ⟨k, hk⟩ hkJ)
      simp only [faceSet, Finset.mem_insert, Finset.mem_singleton] at haF
      rcases haF with rfl | rfl | rfl
      · exact (Fin.ext (hnot_other _ _ haJ hchk.1.1.2) : (⟨g012FaceA0 fi, _⟩ : Fin 102) = ⟨ei, hei⟩) ▸ haJ
      · exact (Fin.ext (hnot_other _ _ haJ hchk.1.2) : (⟨g012FaceA1 fi, _⟩ : Fin 102) = ⟨ei, hei⟩) ▸ haJ
      · exact (Fin.ext (hnot_other _ _ haJ hchk.2) : (⟨g012FaceA2 fi, _⟩ : Fin 102) = ⟨ei, hei⟩) ▸ haJ
    obtain ⟨he0, he1, he2, he3, hv0, hv1, hv2, hv3, hc4, hs4, hend⟩ := hcyc4_extract _ _ _ _ _ _ _ _ hfc.1.1.1.1.2
    exact not_isForest_of_four_arcs_on_four_verts J hFor ⟨t.1, he0⟩ ⟨t.2.1, he1⟩ ⟨t.2.2.1, he2⟩ ⟨t.2.2.2.1, he3⟩
      ⟨_, hv0⟩ ⟨_, hv1⟩ ⟨_, hv2⟩ ⟨_, hv3⟩
      (hforce _ _ he0 hfc.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.1.1.2)
      (hforce _ _ he1 hfc.1.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.1.2)
      (hforce _ _ he2 hfc.1.1.1.1.1.1.1.1.1.1.1.2 hfc.1.2)
      (hforce _ _ he3 hfc.1.1.1.1.1.1.1.1.1.1.2 hfc.2)
      hc4 hs4 hend

end G012Section

end DATG.Targets.Woodall.Rank4And5

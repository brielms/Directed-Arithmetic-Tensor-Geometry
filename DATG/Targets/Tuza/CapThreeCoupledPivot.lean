/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CoupledMatching
import DATG.Core.IndependentSets
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import DATG.Targets.Tuza.MultLeThree
import DATG.Targets.Tuza.WidthThreeFourThirds
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.CapThreeCoupledPivot — Coupled Link Matchings, All-`d` Exponential Gap & Oriented `MultLeThree` `73τ ≤ 144ν`

Lean 4.35 certification of Astra #127 §§3–4:

1. **Coupled Two-Matching Vertex Pivot (§3.1, Eq. (6)):**
   - Using `DATG.Core.CoupledMatching.pairedMatching_duality` on the bipartite link at any vertex
     `v`, constructs optimal paired matchings `(M₁, M₂)` sharing only free (multiplicity-1 opposite
     label) edges and proves `ν ≥ pᵢ + ν(Fᵢ)`, `τ + gᵢ ≤ p_{3-i} + pᵢ + τ(Fᵢ)`, and the
     defect-averaging inequality `tuzaDefect F₁ + tuzaDefect F₂ + g₁ + g₂ ≤ 2 * tuzaDefect F`.
2. **Book Reduction & Outside-Label Uniqueness (§3.2):**
   - `book_reduction_defect_drop`: deleting the book on the third arc of a row with two
     multiplicity-1 arcs drops `tuzaDefect` by at least `1`.
   - `outside_label_unique`: in an oriented digraph, at most one arc of `T` can appear as an
     opposite label at any pivot vertex `v ∉ V(T)`.
3. **All-Multiplicity Local Defect Law & Exponentially Sharpened All-`d` Gap (§3.3, Eqs. (8)–(9)):**
   - Rational weights `defectWeightQ 0 = 1`, `defectWeightQ h = 4 / (2^h * C(h + 3, 3))` (`h ≥ 1`)
     satisfying `h * q(h - 1) = (2h + 6) * q(h)` for `h ≥ 2`.
   - `local_defect_sum_bound`: `(tuzaDefect D F : ℚ) ≥ ∑ T ∈ F, defectWeightQ (triLoad D F T)`.
   - `fixed_mult_cap_tuza_exp_gap` & `fixed_mult_cap_tuza_exp_gap_univ`: for every `d ≥ 2` and
     every oriented family with `MultCap D F d`, setting `P_d = 2^(3d - 3) * C(3d, 3)`, proves
     `(P_d + 8) * tuzaDefect ≥ 12 * ν` and `(P_d + 8) * τ ≤ (2 * P_d + 4) * ν`.
   - `sparse_inactive_centers_gap`: unbounded-multiplicity gap `(3 + 2z) * σ ≥ z * ν` whenever at
     least `ρ * D` inactive centers of some maximum packing have load `≤ r`.
4. **Headline Cap-3 Theorem `73τ ≤ 144ν` & Glued Cap-3 / Width-3 Hierarchy (§4, Eq. (10)):**
   - `orientation_forced_safe_side`: when `T` dies via label `ab` at pivot `v`, at least one of
     its other two arcs has every other row surviving the pivot and cannot be a label at `v`.
   - Exact 10-entry integer weight table (`c = 3024`) with subcubic free-edge credit
     (`CoupledMatching.subcubic_free_edge_credit`), non-duplicate safe-side accounting, and
     reciprocal lower bound proving `oriented_multLeThree_defect_ge_usedArcs`:
     `168 * tuzaDefect D F ≥ (usedArcs D F).card`.
   - Uniform-order marked-arc cover via `MultLeThree.dirC3_incidence_no_six_cycle` and Staton's
     `5 / 14` theorem (`IndependentSets.staton_subcubic_triangleFree_indep`) proving
     `oriented_multLeThree_tau_le_three_sevenths_usedArcs`: `7 * tauSel D F ≤ 3 * (usedArcs D F).card`.
   - Combined headline theorems `oriented_multLeThree_sel_tuza_144_73` (`73 * tauSel ≤ 144 * nuSel`),
     `oriented_multLeThree_tuza_144_73` (`73 * tauC3 ≤ 144 * nuC3`), and
     `glued_capThree_and_widthThree_tuza_144_73` (hereditary arbitrary-multiplicity 1-arc-glued
     union of oriented cap-3 and partial-3-tree leaves).
-/

namespace DATG.Targets.Tuza.CapThreeCoupledPivot

open DATG.Core.CoupledMatching
open DATG.Core.IndependentSets
open DATG.Core.HoleRotation
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open DATG.Targets.Tuza.MultLeThree
open DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
open scoped BigOperators Classical

/-! ## Section 1: Multiplicities & Coupled Two-Matching Vertex Pivot (§3.1, Eq. (6)) -/

section CoupledVertexPivot

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Current multiplicity of arc `e` in selected triangle family `F`. -/
noncomputable def arcMult (D : Digraph V) (F : Finset (DirTri D)) (e : Arc D) : ℕ :=
  (F.filter fun T => triHasArc D T e).card

/-- Supported vertices of selected family `F`. -/
noncomputable def supportedVerts (D : Digraph V) (F : Finset (DirTri D)) : Finset V :=
  F.biUnion (triVerts D)

/-- First canonical arc `(a, b)` of directed triangle `t`. -/
def triArc1 {D : Digraph V} (t : DirTri D) : Arc D := ⟨(t.1.1, t.1.2.1), t.2.1⟩

/-- Second canonical arc `(b, c)` of directed triangle `t`. -/
def triArc2 {D : Digraph V} (t : DirTri D) : Arc D := ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩

/-- Third canonical arc `(c, a)` of directed triangle `t`. -/
def triArc3 {D : Digraph V} (t : DirTri D) : Arc D := ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩

omit [DecidableEq V] in
lemma triArc1_mem {D : Digraph V} (t : DirTri D) : triHasArc D t (triArc1 t) := Or.inl rfl
omit [DecidableEq V] in
lemma triArc2_mem {D : Digraph V} (t : DirTri D) : triHasArc D t (triArc2 t) := Or.inr (Or.inl rfl)
omit [DecidableEq V] in
lemma triArc3_mem {D : Digraph V} (t : DirTri D) : triHasArc D t (triArc3 t) := Or.inr (Or.inr rfl)

lemma triArcs_eq_triple {D : Digraph V} (t : DirTri D) :
    triArcs D t = {triArc1 t, triArc2 t, triArc3 t} := by
  ext e
  simp only [mem_triArcs, triHasArc, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
    triArc1, triArc2, triArc3]

omit [DecidableEq V] in
lemma triArcs_pairwise_ne {D : Digraph V} (t : DirTri D) :
    triArc1 t ≠ triArc2 t ∧ triArc1 t ≠ triArc3 t ∧ triArc2 t ≠ triArc3 t := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  exact ⟨fun h => h12 (congrArg (fun a : Arc D => a.1.1) h),
    fun h => h31.symm (congrArg (fun a : Arc D => a.1.1) h),
    fun h => h23 (congrArg (fun a : Arc D => a.1.1) h)⟩

omit [DecidableEq V] in
lemma arcMult_mono {D : Digraph V} {F₁ F₂ : Finset (DirTri D)} (hsub : F₁ ⊆ F₂) (e : Arc D) :
    arcMult D F₁ e ≤ arcMult D F₂ e :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

omit [DecidableEq V] in
lemma arcMult_pos_of_mem {D : Digraph V} {F : Finset (DirTri D)} {T : DirTri D} {e : Arc D}
    (hTF : T ∈ F) (he : triHasArc D T e) : 1 ≤ arcMult D F e :=
  Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, he⟩⟩

omit [DecidableEq V] in
lemma multCap_subset {D : Digraph V} {F₁ F₂ : Finset (DirTri D)} {d : ℕ}
    (hsub : F₁ ⊆ F₂) (hcap : MultCap D F₂ d) : MultCap D F₁ d :=
  fun e => (arcMult_mono hsub e).trans (hcap e)

lemma mem_supportedVerts_iff {D : Digraph V} {F : Finset (DirTri D)} {v : V} :
    v ∈ supportedVerts D F ↔ (trisAt D F v).Nonempty := by
  simp [supportedVerts, trisAt, Finset.Nonempty]

lemma supportedVerts_nonempty {D : Digraph V} {F : Finset (DirTri D)} (hne : F.Nonempty) :
    (supportedVerts D F).Nonempty := by
  obtain ⟨T, hT⟩ := hne
  exact ⟨T.1.1, Finset.mem_biUnion.mpr ⟨T, hT, by simp [triVerts]⟩⟩

/-- Every link matching `M ⊆ trisAt D F v` (injective on outgoing and incoming arcs at `v`) is an
arc-disjoint packing in `F`. -/
lemma isTriPacking_of_linkMatching {D : Digraph V} {F M : Finset (DirTri D)} {v : V}
    (hMsub : M ⊆ trisAt D F v)
    (hout : ∀ t₁ ∈ M, ∀ t₂ ∈ M, outArcAt D v t₁ = outArcAt D v t₂ → t₁ = t₂)
    (hin : ∀ t₁ ∈ M, ∀ t₂ ∈ M, inArcAt D v t₁ = inArcAt D v t₂ → t₁ = t₂) :
    IsTriPacking D F M := by
  refine ⟨hMsub.trans (Finset.filter_subset _ _), fun t₁ ht1 t₂ ht2 hne => ?_⟩
  have hv1 : v ∈ triVerts D t₁ := (Finset.mem_filter.mp (hMsub ht1)).2
  have hv2 : v ∈ triVerts D t₂ := (Finset.mem_filter.mp (hMsub ht2)).2
  rw [Finset.disjoint_left]
  intro e he1 he2
  have he1' := (triHasArc_iff_pivot v t₁ e).mp (mem_triArcs.mp he1)
  have he2' := (triHasArc_iff_pivot v t₂ e).mp (mem_triArcs.mp he2)
  have ho1 := outArcAt_fst hv1; have ho2 := outArcAt_fst hv2
  have hi1 := inArcAt_snd hv1; have hi2 := inArcAt_snd hv2
  have hp1 := oppArcAt_endpoints hv1; have hp2 := oppArcAt_endpoints hv2
  rcases he1' with rfl | rfl | rfl <;> rcases he2' with h | h | h
  · exact hne (hout t₁ ht1 t₂ ht2 h)
  · exact D.loopless v (by have hadj := (outArcAt D v t₁).2; rw [ho1, h, hi2] at hadj; exact hadj)
  · exact hp2.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).symm.trans ho1)
  · exact D.loopless v (by have hadj := (inArcAt D v t₁).2; rw [hi1, h, ho2] at hadj; exact hadj)
  · exact hne (hin t₁ ht1 t₂ ht2 h)
  · exact hp2.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).symm.trans hi1)
  · exact hp1.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).trans ho2)
  · exact hp1.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).trans hi2)
  · exact hne (oppArcAt_inj hv1 hv2 h)

/-- Residual family after pivoting at `v` with link matching `M`: delete all rows through `v` and
all rows sharing an opposite label of `M`. -/
noncomputable def coupledResidual (D : Digraph V) (F M : Finset (DirTri D)) (v : V) :
    Finset (DirTri D) :=
  F.filter fun t => v ∉ triVerts D t ∧ Disjoint (triArcs D t) (M.image (oppArcAt D v))

lemma coupledResidual_subset (D : Digraph V) (F M : Finset (DirTri D)) (v : V) :
    coupledResidual D F M v ⊆ F :=
  Finset.filter_subset _ _

lemma coupledResidual_card_lt (D : Digraph V) (F M : Finset (DirTri D)) {v : V}
    (hv : v ∈ supportedVerts D F) :
    (coupledResidual D F M v).card < F.card := by
  obtain ⟨T, hT⟩ := mem_supportedVerts_iff.mp hv
  obtain ⟨hTF, hvT⟩ := Finset.mem_filter.mp hT
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨coupledResidual_subset D F M v, fun heq => ?_⟩)
  have hmem : T ∈ coupledResidual D F M v := heq.symm ▸ hTF
  exact (Finset.mem_filter.mp hmem).2.1 hvT

/-- Exact link left-degree identity: for any arc `e` with `e.1.1 = v`, its left degree in the
bipartite link at `v` equals `arcMult D F e` (and `0` if `e.1.1 ≠ v`). -/
lemma link_left_deg_eq_arcMult (D : Digraph V) (F : Finset (DirTri D)) (v : V) (e : Arc D) :
    (Finset.univ.filter fun t : {t : DirTri D // t ∈ trisAt D F v} => outArcAt D v t.1 = e).card =
      if e.1.1 = v then arcMult D F e else 0 := by
  by_cases hv : e.1.1 = v
  · rw [ite_eq_left hv]
    dsimp only [arcMult]
    refine Finset.card_bij (fun t _ => t.1)
      (fun t ht => by
        have hEq : outArcAt D v t.1 = e := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp t.2).1, hEq ▸ outArcAt_mem v t.1⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun T hT => by
        obtain ⟨hTF, hTe⟩ := Finset.mem_filter.mp hT
        have hvT : v ∈ triVerts D T := hv ▸ (arc_endpoints_mem_triVerts hTe).1
        have hT_at : T ∈ trisAt D F v := Finset.mem_filter.mpr ⟨hTF, hvT⟩
        have hout : outArcAt D v T = e := by
          rcases (triHasArc_iff_pivot v T e).mp hTe with rfl | rfl | rfl
          · rfl
          · exfalso; exact D.loopless v (by
              have hadj := (inArcAt D v T).2
              rw [hv, inArcAt_snd hvT] at hadj; exact hadj)
          · exfalso; exact (oppArcAt_endpoints hvT).2.2.1 hv
        exact ⟨⟨T, hT_at⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩, rfl⟩)
  · rw [ite_eq_right hv]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hEq : outArcAt D v t.1 = e := (Finset.mem_filter.mp ht).2
    exact hv (hEq ▸ outArcAt_fst (Finset.mem_filter.mp t.2).2)

/-- Exact link right-degree identity: for any arc `e` with `e.1.2 = v`, its right degree in the
bipartite link at `v` equals `arcMult D F e` (and `0` if `e.1.2 ≠ v`). -/
lemma link_right_deg_eq_arcMult (D : Digraph V) (F : Finset (DirTri D)) (v : V) (e : Arc D) :
    (Finset.univ.filter fun t : {t : DirTri D // t ∈ trisAt D F v} => inArcAt D v t.1 = e).card =
      if e.1.2 = v then arcMult D F e else 0 := by
  by_cases hv : e.1.2 = v
  · rw [ite_eq_left hv]
    dsimp only [arcMult]
    refine Finset.card_bij (fun t _ => t.1)
      (fun t ht => by
        have hEq : inArcAt D v t.1 = e := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp t.2).1, hEq ▸ inArcAt_mem v t.1⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun T hT => by
        obtain ⟨hTF, hTe⟩ := Finset.mem_filter.mp hT
        have hvT : v ∈ triVerts D T := hv ▸ (arc_endpoints_mem_triVerts hTe).2
        have hT_at : T ∈ trisAt D F v := Finset.mem_filter.mpr ⟨hTF, hvT⟩
        have hin : inArcAt D v T = e := by
          rcases (triHasArc_iff_pivot v T e).mp hTe with rfl | rfl | rfl
          · exfalso; exact D.loopless v (by
              have hadj := (outArcAt D v T).2
              rw [outArcAt_fst hvT, hv] at hadj; exact hadj)
          · rfl
          · exfalso; exact (oppArcAt_endpoints hvT).2.2.2 hv
        exact ⟨⟨T, hT_at⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩, rfl⟩)
  · rw [ite_eq_right hv]
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro t ht
    have hEq : inArcAt D v t.1 = e := (Finset.mem_filter.mp ht).2
    exact hv (hEq ▸ inArcAt_snd (Finset.mem_filter.mp t.2).2)

/-- **Coupled Two-Matching Vertex Pivot Duality (Astra #127 §3.1, Eq. (6), digons allowed):**
At any vertex `v`, applying `CoupledMatching.pairedMatching_duality` to the bipartite link of
`trisAt D F v` with duplicable set `free = {t | arcMult D F (oppArcAt D v t) = 1}` yields optimal
paired matchings `M₁, M₂ ⊆ trisAt D F v` whose residuals `F₁, F₂` satisfy:
- `pᵢ + nuSel D Fᵢ ≤ nuSel D F` (`i = 1, 2`),
- `tauSel D F + gᵢ ≤ p_{3-i} + pᵢ + tauSel D Fᵢ` (`i = 1, 2`),
- `tuzaDefect D F₁ + tuzaDefect D F₂ + g₁ + g₂ ≤ 2 * tuzaDefect D F`. -/
theorem coupled_vertex_pivot_duality (D : Digraph V) (F : Finset (DirTri D)) (v : V) :
    let B := {t : DirTri D // t ∈ trisAt D F v}
    let freeSub : Finset B := Finset.univ.filter fun t => arcMult D F (oppArcAt D v t.1) = 1
    ∃ (M₁sub M₂sub : Finset B),
      IsOptPairedMatching (fun t : B => outArcAt D v t.1) (fun t : B => inArcAt D v t.1)
        freeSub M₁sub M₂sub ∧
      let M₁ := M₁sub.image Subtype.val
      let M₂ := M₂sub.image Subtype.val
      let F₁ := coupledResidual D F M₁ v
      let F₂ := coupledResidual D F M₂ v
      let g₁ := (M₁.filter fun t => arcMult D F (oppArcAt D v t) = 1).card
      let g₂ := (M₂.filter fun t => arcMult D F (oppArcAt D v t) = 1).card
      M₁ ⊆ trisAt D F v ∧ M₂ ⊆ trisAt D F v ∧
      M₁.card = M₁sub.card ∧ M₂.card = M₂sub.card ∧
      g₁ = (M₁sub ∩ freeSub).card ∧ g₂ = (M₂sub ∩ freeSub).card ∧
      (∀ t ∈ M₁ ∩ M₂, arcMult D F (oppArcAt D v t) = 1) ∧
      (∀ t₁ ∈ M₁, ∀ t₂ ∈ M₁, t₁ ≠ t₂ →
        outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂) ∧
      (∀ t₁ ∈ M₂, ∀ t₂ ∈ M₂, t₁ ≠ t₂ →
        outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂) ∧
      M₁.card + nuSel D F₁ ≤ nuSel D F ∧
      M₂.card + nuSel D F₂ ≤ nuSel D F ∧
      tauSel D F + g₁ ≤ M₂.card + M₁.card + tauSel D F₁ ∧
      tauSel D F + g₂ ≤ M₁.card + M₂.card + tauSel D F₂ ∧
      tuzaDefect D F₁ + tuzaDefect D F₂ + (g₁ : ℤ) + (g₂ : ℤ) ≤ 2 * tuzaDefect D F := by
  intro B freeSub
  obtain ⟨M₁sub, M₂sub, CL₁, CL₂, CR₁, CR₂, hopt, hc1, hcov1, hc2, hcov2⟩ :=
    pairedMatching_duality (fun t : B => outArcAt D v t.1) (fun t : B => inArcAt D v t.1) freeSub
  let M₁ : Finset (DirTri D) := M₁sub.image Subtype.val
  let M₂ : Finset (DirTri D) := M₂sub.image Subtype.val
  let F₁ := coupledResidual D F M₁ v
  let F₂ := coupledResidual D F M₂ v
  let g₁ := (M₁.filter fun t => arcMult D F (oppArcAt D v t) = 1).card
  let g₂ := (M₂.filter fun t => arcMult D F (oppArcAt D v t) = 1).card
  have hM1_sub : M₁ ⊆ trisAt D F v := fun t ht => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht; exact s.2
  have hM2_sub : M₂ ⊆ trisAt D F v := fun t ht => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht; exact s.2
  have hM1_card : M₁.card = M₁sub.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hM2_card : M₂.card = M₂sub.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hg1_eq : g₁ = (M₁sub ∩ freeSub).card := by
    refine Finset.card_bij (fun t ht => ⟨t, hM1_sub (Finset.mem_filter.mp ht).1⟩)
      (fun t ht => by
        obtain ⟨htM, hmult⟩ := Finset.mem_filter.mp ht
        obtain ⟨s, hs, hval⟩ := Finset.mem_image.mp htM
        have hs_eq : (⟨t, hM1_sub htM⟩ : B) = s := Subtype.ext hval.symm
        exact Finset.mem_inter.mpr ⟨hs_eq ▸ hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult⟩⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun s hs => by
        obtain ⟨hsM, hsf⟩ := Finset.mem_inter.mp hs
        exact ⟨s.1, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hsM, (Finset.mem_filter.mp hsf).2⟩, Subtype.ext rfl⟩)
  have hg2_eq : g₂ = (M₂sub ∩ freeSub).card := by
    refine Finset.card_bij (fun t ht => ⟨t, hM2_sub (Finset.mem_filter.mp ht).1⟩)
      (fun t ht => by
        obtain ⟨htM, hmult⟩ := Finset.mem_filter.mp ht
        obtain ⟨s, hs, hval⟩ := Finset.mem_image.mp htM
        have hs_eq : (⟨t, hM2_sub htM⟩ : B) = s := Subtype.ext hval.symm
        exact Finset.mem_inter.mpr ⟨hs_eq ▸ hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmult⟩⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun s hs => by
        obtain ⟨hsM, hsf⟩ := Finset.mem_inter.mp hs
        exact ⟨s.1, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hsM, (Finset.mem_filter.mp hsf).2⟩, Subtype.ext rfl⟩)
  have hinter_free : ∀ t ∈ M₁ ∩ M₂, arcMult D F (oppArcAt D v t) = 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ht
    obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨s₂, hs2, heq⟩ := Finset.mem_image.mp h2
    have hseq : s₁ = s₂ := Subtype.ext heq.symm
    have hsf := hopt.1.2.2 (Finset.mem_inter.mpr ⟨hs1, hseq ▸ hs2⟩)
    exact (Finset.mem_filter.mp hsf).2
  have hdist1 : ∀ t₁ ∈ M₁, ∀ t₂ ∈ M₁, t₁ ≠ t₂ →
      outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂ := by
    intro t₁ h1 t₂ h2 hne
    obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
    exact ⟨fun h => hne (congrArg Subtype.val (hopt.1.1.1 s₁ hs1 s₂ hs2 h)),
      fun h => hne (congrArg Subtype.val (hopt.1.1.2 s₁ hs1 s₂ hs2 h))⟩
  have hdist2 : ∀ t₁ ∈ M₂, ∀ t₂ ∈ M₂, t₁ ≠ t₂ →
      outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂ := by
    intro t₁ h1 t₂ h2 hne
    obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
    exact ⟨fun h => hne (congrArg Subtype.val (hopt.1.2.1.1 s₁ hs1 s₂ hs2 h)),
      fun h => hne (congrArg Subtype.val (hopt.1.2.1.2 s₁ hs1 s₂ hs2 h))⟩
  have hbranch : ∀ (Msub : Finset B) (CL CR : Finset (Arc D)),
      IsBipMatching (fun t : B => outArcAt D v t.1) (fun t : B => inArcAt D v t.1) Msub →
      (∀ e : B, e ∉ Msub \ freeSub → outArcAt D v e.1 ∈ CL ∨ inArcAt D v e.1 ∈ CR) →
      let M := Msub.image Subtype.val
      let F' := coupledResidual D F M v
      let g := (M.filter fun t => arcMult D F (oppArcAt D v t) = 1).card
      M.card + nuSel D F' ≤ nuSel D F ∧
      tauSel D F + g ≤ (CL.card + CR.card) + M.card + tauSel D F' := by
    intro Msub CL CR hMmatch hcov M F' g
    have hMsub' : M ⊆ trisAt D F v := fun t ht => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht; exact s.2
    have hMpack : IsTriPacking D F M :=
      isTriPacking_of_linkMatching hMsub'
        (fun t₁ h1 t₂ h2 hl => by
          obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
          exact congrArg Subtype.val (hMmatch.1 s₁ hs1 s₂ hs2 hl))
        (fun t₁ h1 t₂ h2 hr => by
          obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp h2
          exact congrArg Subtype.val (hMmatch.2 s₁ hs1 s₂ hs2 hr))
    have hdisj_MF' : ∀ t₁ ∈ M, ∀ t₂ ∈ F', Disjoint (triArcs D t₁) (triArcs D t₂) := by
      intro t₁ ht1 t₂ ht2
      have hv1 : v ∈ triVerts D t₁ := (Finset.mem_filter.mp (hMsub' ht1)).2
      obtain ⟨_, hv2_not, hdisjB⟩ := Finset.mem_filter.mp ht2
      rw [Finset.disjoint_left]
      intro e he1 he2
      have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp he2)
      rcases (triHasArc_iff_pivot v t₁ e).mp (mem_triArcs.mp he1) with rfl | rfl | rfl
      · exact hv2_not (outArcAt_fst hv1 ▸ hep.1)
      · exact hv2_not (inArcAt_snd hv1 ▸ hep.2)
      · exact Finset.disjoint_left.mp hdisjB he2 (Finset.mem_image_of_mem _ ht1)
    have hnu : M.card + nuSel D F' ≤ nuSel D F := by
      obtain ⟨P', hP', hP'card⟩ := exists_max_triPacking D F'
      have hdisjP : Disjoint M P' := Finset.disjoint_left.mpr fun t ht1 ht2 => by
        obtain ⟨e, he⟩ := triArcs_nonempty t
        exact Finset.disjoint_left.mp (hdisj_MF' t ht1 t (hP'.1 ht2)) he he
      have hP_union : IsTriPacking D F (M ∪ P') := by
        refine ⟨Finset.union_subset hMpack.1 (hP'.1.trans (coupledResidual_subset D F M v)),
          fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
        · exact hMpack.2 t₁ h1' t₂ h2' hne
        · exact hdisj_MF' t₁ h1' t₂ (hP'.1 h2')
        · exact (hdisj_MF' t₂ h2' t₁ (hP'.1 h1')).symm
        · exact hP'.2 t₁ h1' t₂ h2' hne
      rw [← hP'card, ← Finset.card_union_of_disjoint hdisjP]
      exact card_le_nuSel hP_union
    have htau : tauSel D F + g ≤ (CL.card + CR.card) + M.card + tauSel D F' := by
      obtain ⟨C', hC', hC'card⟩ := exists_min_triCover D F'
      let M_nf : Finset (DirTri D) := M.filter fun t => arcMult D F (oppArcAt D v t) ≠ 1
      let NF : Finset (Arc D) := M_nf.image (oppArcAt D v)
      have hM_split : g + M_nf.card = M.card :=
        Finset.card_filter_add_card_filter_not (s := M) (p := fun t => arcMult D F (oppArcAt D v t) = 1)
      have hcov_all : IsTriCover D F (CL ∪ CR ∪ NF ∪ C') := by
        intro t htF
        by_cases hv : v ∈ triVerts D t
        · have htat : t ∈ trisAt D F v := Finset.mem_filter.mpr ⟨htF, hv⟩
          by_cases hnf : (⟨t, htat⟩ : B) ∈ Msub \ freeSub
          · obtain ⟨htMsub, hnotf⟩ := Finset.mem_sdiff.mp hnf
            have hne1 : arcMult D F (oppArcAt D v t) ≠ 1 := fun h1 =>
              hnotf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            have htMnf : t ∈ M_nf := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ htMsub, hne1⟩
            exact ⟨oppArcAt D v t,
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ htMnf)),
              oppArcAt_mem v t⟩
          · rcases hcov ⟨t, htat⟩ hnf with hL | hR
            · exact ⟨outArcAt D v t,
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hL)),
                outArcAt_mem v t⟩
            · exact ⟨inArcAt D v t,
                Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hR)),
                inArcAt_mem v t⟩
        · by_cases hd : Disjoint (triArcs D t) (M.image (oppArcAt D v))
          · obtain ⟨e, heC, het⟩ := hC' t (Finset.mem_filter.mpr ⟨htF, hv, hd⟩)
            exact ⟨e, Finset.mem_union_right _ heC, het⟩
          · obtain ⟨e, het, heB⟩ := Finset.not_disjoint_iff.mp hd
            obtain ⟨t₀, ht₀M, rfl⟩ := Finset.mem_image.mp heB
            have ht₀_at := hMsub' ht₀M
            have ht₀F : t₀ ∈ F := (Finset.mem_filter.mp ht₀_at).1
            have hvt₀ : v ∈ triVerts D t₀ := (Finset.mem_filter.mp ht₀_at).2
            have hne : t ≠ t₀ := fun heq => hv (heq ▸ hvt₀)
            have hmult_ge2 : 2 ≤ arcMult D F (oppArcAt D v t₀) := by
              have hsub2 : ({t, t₀} : Finset (DirTri D)) ⊆
                  F.filter fun R => triHasArc D R (oppArcAt D v t₀) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact Finset.mem_filter.mpr ⟨htF, mem_triArcs.mp het⟩
                · rw [Finset.mem_singleton.mp hx2]
                  exact Finset.mem_filter.mpr ⟨ht₀F, oppArcAt_mem v t₀⟩
              calc 2 = ({t, t₀} : Finset (DirTri D)).card := (Finset.card_pair hne).symm
                _ ≤ arcMult D F (oppArcAt D v t₀) := Finset.card_le_card hsub2
            have ht₀_nf : t₀ ∈ M_nf := Finset.mem_filter.mpr ⟨ht₀M, by omega⟩
            exact ⟨oppArcAt D v t₀,
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht₀_nf)),
              mem_triArcs.mp het⟩
      have hcard_cov : (CL ∪ CR ∪ NF ∪ C').card ≤ CL.card + CR.card + M_nf.card + C'.card := by
        calc (CL ∪ CR ∪ NF ∪ C').card
            ≤ (CL ∪ CR ∪ NF).card + C'.card := Finset.card_union_le _ _
          _ ≤ ((CL ∪ CR).card + NF.card) + C'.card := add_le_add (Finset.card_union_le _ _) le_rfl
          _ ≤ (CL.card + CR.card + M_nf.card) + C'.card :=
              add_le_add (add_le_add (Finset.card_union_le _ _) Finset.card_image_le) le_rfl
      have hle := tauSel_le_card hcov_all
      omega
    exact ⟨hnu, htau⟩
  have ⟨hnu1, htau1⟩ := hbranch M₁sub CL₁ CR₁ hopt.1.1 hcov1
  have ⟨hnu2, htau2⟩ := hbranch M₂sub CL₂ CR₂ hopt.1.2.1 hcov2
  rw [hc1, ← hM2_card] at htau1
  rw [hc2, ← hM1_card] at htau2
  have hdef : tuzaDefect D F₁ + tuzaDefect D F₂ + (g₁ : ℤ) + (g₂ : ℤ) ≤ 2 * tuzaDefect D F := by
    dsimp only [tuzaDefect, M₁, M₂, F₁, F₂, g₁, g₂] at hnu1 hnu2 htau1 htau2 ⊢
    omega
  exact ⟨M₁sub, M₂sub, hopt, hM1_sub, hM2_sub, hM1_card, hM2_card, hg1_eq, hg2_eq,
    hinter_free, hdist1, hdist2, hnu1, hnu2, htau1, htau2, hdef⟩

end CoupledVertexPivot

/-! ## Section 2: Book Reduction, Outside-Label Uniqueness & Direct Pivots (§3.2) -/

section BookReductionAndOutsideLabels

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Book Reduction Defect Drop (Astra #127 §3.2):**
If a row `T₀ ∈ F` has two distinct multiplicity-1 arcs `e₁ ≠ e₂` and third arc `e₃`, then
deleting the book `Book = {T ∈ F | triHasArc D T e₃}` strictly decreases `F.card`, drops `ν`
by at least `1`, raises `τ` by at most `1`, and drops `tuzaDefect` by at least `1`. -/
theorem book_reduction_defect_drop {D : Digraph V} {F : Finset (DirTri D)} {T₀ : DirTri D}
    {e₁ e₂ e₃ : Arc D}
    (hT₀ : T₀ ∈ F)
    (harcs : triArcs D T₀ = {e₁, e₂, e₃})
    (hm1 : arcMult D F e₁ = 1) (hm2 : arcMult D F e₂ = 1) :
    let Book := F.filter fun T => triHasArc D T e₃
    let F' := F \ Book
    F'.card < F.card ∧
    1 + nuSel D F' ≤ nuSel D F ∧
    tauSel D F ≤ 1 + tauSel D F' ∧
    tuzaDefect D F' + 1 ≤ tuzaDefect D F := by
  intro Book F'
  have he3_T0 : triHasArc D T₀ e₃ := mem_triArcs.mp (harcs ▸ by simp)
  have hT₀_book : T₀ ∈ Book := Finset.mem_filter.mpr ⟨hT₀, he3_T0⟩
  have hF'_lt : F'.card < F.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.sdiff_subset, fun heq => ?_⟩)
    have hmem : T₀ ∈ F' := heq ▸ hT₀
    exact (Finset.mem_sdiff.mp hmem).2 hT₀_book
  have hdisj : ∀ T ∈ F', Disjoint (triArcs D T₀) (triArcs D T) := by
    intro T hT
    obtain ⟨hTF, hTnB⟩ := Finset.mem_sdiff.mp hT
    rw [Finset.disjoint_left]
    intro e he0 heT
    rw [harcs, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he0
    rcases he0 with h1 | h2 | h3
    · rw [h1] at heT
      have hsing : (F.filter fun R => triHasArc D R e₁) = {T₀} := by
        obtain ⟨R, hR⟩ := Finset.card_eq_one.mp hm1
        have hT0_in : T₀ ∈ F.filter fun R => triHasArc D R e₁ :=
          Finset.mem_filter.mpr ⟨hT₀, mem_triArcs.mp (harcs ▸ by simp)⟩
        have hEq : T₀ = R := Finset.mem_singleton.mp (hR ▸ hT0_in)
        exact hEq ▸ hR
      have hT_in : T ∈ F.filter fun R => triHasArc D R e₁ :=
        Finset.mem_filter.mpr ⟨hTF, mem_triArcs.mp heT⟩
      have hTT0 : T = T₀ := Finset.mem_singleton.mp (hsing ▸ hT_in)
      exact hTnB (hTT0 ▸ hT₀_book)
    · rw [h2] at heT
      have hsing : (F.filter fun R => triHasArc D R e₂) = {T₀} := by
        obtain ⟨R, hR⟩ := Finset.card_eq_one.mp hm2
        have hT0_in : T₀ ∈ F.filter fun R => triHasArc D R e₂ :=
          Finset.mem_filter.mpr ⟨hT₀, mem_triArcs.mp (harcs ▸ by simp)⟩
        have hEq : T₀ = R := Finset.mem_singleton.mp (hR ▸ hT0_in)
        exact hEq ▸ hR
      have hT_in : T ∈ F.filter fun R => triHasArc D R e₂ :=
        Finset.mem_filter.mpr ⟨hTF, mem_triArcs.mp heT⟩
      have hTT0 : T = T₀ := Finset.mem_singleton.mp (hsing ▸ hT_in)
      exact hTnB (hTT0 ▸ hT₀_book)
    · rw [h3] at heT
      exact hTnB (Finset.mem_filter.mpr ⟨hTF, mem_triArcs.mp heT⟩)
  have hnu : 1 + nuSel D F' ≤ nuSel D F := by
    obtain ⟨P', hP', hP'card⟩ := exists_max_triPacking D F'
    have hT0_not : T₀ ∉ P' := fun h => (Finset.mem_sdiff.mp (hP'.1 h)).2 hT₀_book
    have hP_ins : IsTriPacking D F (insert T₀ P') := by
      refine ⟨Finset.insert_subset hT₀ (hP'.1.trans Finset.sdiff_subset),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hdisj t₂ (hP'.1 h2')
      · exact (hdisj t₁ (hP'.1 h1')).symm
      · exact hP'.2 t₁ h1' t₂ h2' hne
    have hle := card_le_nuSel hP_ins
    rw [Finset.card_insert_of_notMem hT0_not, hP'card] at hle
    omega
  have htau : tauSel D F ≤ 1 + tauSel D F' := by
    obtain ⟨C', hC', hC'card⟩ := exists_min_triCover D F'
    have hcov : IsTriCover D F (insert e₃ C') := by
      intro T hTF
      by_cases hTB : T ∈ Book
      · exact ⟨e₃, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hTB).2⟩
      · obtain ⟨e, heC, heT⟩ := hC' T (Finset.mem_sdiff.mpr ⟨hTF, hTB⟩)
        exact ⟨e, Finset.mem_insert_of_mem heC, heT⟩
    calc tauSel D F ≤ (insert e₃ C').card := tauSel_le_card hcov
      _ ≤ C'.card + 1 := Finset.card_insert_le _ _
      _ = 1 + tauSel D F' := by rw [hC'card]; omega
  refine ⟨hF'_lt, hnu, htau, ?_⟩
  dsimp only [tuzaDefect]
  omega

/-- **Outside-Label Uniqueness (Astra #127 §3.2):**
In an oriented digraph `D`, for any triangle `T` and vertex `v`, at most one triangle `U` through
`v` can have its opposite arc `oppArcAt D v U` belonging to `T`. -/
theorem outside_label_unique {D : Digraph V} (hOr : D.IsOriented)
    {T U₁ U₂ : DirTri D} {v : V}
    (hv₁ : v ∈ triVerts D U₁) (hv₂ : v ∈ triVerts D U₂)
    (h1 : triHasArc D T (oppArcAt D v U₁)) (h2 : triHasArc D T (oppArcAt D v U₂)) :
    U₁ = U₂ := by
  by_cases heq : oppArcAt D v U₁ = oppArcAt D v U₂
  · exact oppArcAt_inj hv₁ hv₂ heq
  · exfalso
    have hp1 := oppArcAt_endpoints hv₁
    have hp2 := oppArcAt_endpoints hv₂
    rcases dirTri_arcs_consecutive heq h1 h2 with hseq | hseq
    · have hin1 : D.adj (oppArcAt D v U₁).1.2 v := by
        have hadj := (inArcAt D v U₁).2
        rw [← hp1.2.1, inArcAt_snd hv₁] at hadj; exact hadj
      have hout2 : D.adj v (oppArcAt D v U₁).1.2 := by
        have hadj := (outArcAt D v U₂).2
        rw [outArcAt_fst hv₂, ← hp2.1, ← hseq] at hadj; exact hadj
      exact hOr _ _ hin1 hout2
    · have hin2 : D.adj (oppArcAt D v U₂).1.2 v := by
        have hadj := (inArcAt D v U₂).2
        rw [← hp2.2.1, inArcAt_snd hv₂] at hadj; exact hadj
      have hout1 : D.adj v (oppArcAt D v U₂).1.2 := by
        have hadj := (outArcAt D v U₁).2
        rw [outArcAt_fst hv₁, ← hp1.1, ← hseq] at hadj; exact hadj
      exact hOr _ _ hin2 hout1

/-- Explicit third vertex of directed triangle `U` opposite arc `e`. -/
def thirdVertOfArc {D : Digraph V} (U : DirTri D) (e : Arc D) : V :=
  if e.1 = (U.1.1, U.1.2.1) then U.1.2.2
  else if e.1 = (U.1.2.1, U.1.2.2) then U.1.1
  else U.1.2.1

lemma thirdVertOfArc_spec {D : Digraph V} {U : DirTri D} {e : Arc D} (he : triHasArc D U e) :
    thirdVertOfArc U e ∈ triVerts D U ∧
    oppArcAt D (thirdVertOfArc U e) U = e := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne U
  dsimp only [thirdVertOfArc, triVerts, oppArcAt]
  rcases he with h1 | h2 | h3
  · rw [ite_eq_left h1, ite_eq_right h31, ite_eq_right h23.symm]
    exact ⟨by simp, Subtype.ext h1.symm⟩
  · have hne1 : e.1 ≠ (U.1.1, U.1.2.1) := fun h => h12 (congrArg Prod.fst (h.symm.trans h2))
    rw [ite_eq_right hne1, ite_eq_left h2, ite_eq_left rfl]
    exact ⟨by simp, Subtype.ext h2.symm⟩
  · have hne1 : e.1 ≠ (U.1.1, U.1.2.1) := fun h => h31 (congrArg Prod.fst (h3.symm.trans h))
    have hne2 : e.1 ≠ (U.1.2.1, U.1.2.2) := fun h => h23 (congrArg Prod.fst (h.symm.trans h3))
    rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right h12.symm, ite_eq_left rfl]
    exact ⟨by simp, Subtype.ext h3.symm⟩

lemma thirdVertOfArc_notMem_other {D : Digraph V} {T U : DirTri D} {e : Arc D}
    (hne : U ≠ T) (hTe : triHasArc D T e) (hUe : triHasArc D U e) :
    thirdVertOfArc U e ∉ triVerts D T := by
  intro hvT
  set v := thirdVertOfArc U e
  have ⟨hvU, hoppU⟩ := thirdVertOfArc_spec hUe
  have hpU := oppArcAt_endpoints hvU
  rw [hoppU] at hpU
  have hoppT : oppArcAt D v T = e := by
    rcases (triHasArc_iff_pivot v T e).mp hTe with h | h | h
    · exact (hpU.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).trans (outArcAt_fst hvT))).elim
    · exact (hpU.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).trans (inArcAt_snd hvT))).elim
    · exact h.symm
  exact hne (oppArcAt_inj hvU hvT (hoppU.trans hoppT.symm))

/-- Direct-decrease event pairs `(e, U)` for triangle `T ∈ F`: `e ∈ triArcs D T` and `U ∈ F \ {T}`
containing `e`. -/
noncomputable def dirPivotPairs (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) :
    Finset (Arc D × DirTri D) :=
  (triArcs D T ×ˢ F).filter fun p => p.2 ≠ T ∧ triHasArc D p.2 p.1

/-- Pivot vertex associated to direct-decrease event `(e, U)`. -/
def dirPivotVert {D : Digraph V} (p : Arc D × DirTri D) : V :=
  thirdVertOfArc p.2 p.1

/-- Set of outside pivot vertices causing a direct multiplicity drop on `T`. -/
noncomputable def dirPivotVerts (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) :
    Finset V :=
  (dirPivotPairs D F T).image dirPivotVert

lemma dirPivotVert_injOn {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) (T : DirTri D) :
    Set.InjOn (dirPivotVert (D := D)) (dirPivotPairs D F T) := by
  intro p₁ h1 p₂ h2 heq
  dsimp only [dirPivotVert] at heq
  obtain ⟨hp1, _, hU1e1⟩ := Finset.mem_filter.mp h1
  obtain ⟨hp2, _, hU2e2⟩ := Finset.mem_filter.mp h2
  have he1T : triHasArc D T p₁.1 := mem_triArcs.mp (Finset.mem_product.mp hp1).1
  have he2T : triHasArc D T p₂.1 := mem_triArcs.mp (Finset.mem_product.mp hp2).1
  have ⟨hv1, hopp1⟩ := thirdVertOfArc_spec hU1e1
  have ⟨hv2, hopp2⟩ := thirdVertOfArc_spec hU2e2
  have hUeq : p₁.2 = p₂.2 :=
    outside_label_unique hOr hv1 (heq ▸ hv2) (hopp1.symm ▸ he1T)
      (by have : oppArcAt D (thirdVertOfArc p₁.2 p₁.1) p₂.2 = p₂.1 := by rw [heq]; exact hopp2
          rw [this]; exact he2T)
  have heeq : p₁.1 = p₂.1 := by
    rw [← hopp1, ← hopp2, ← heq, hUeq]
  exact Prod.ext heeq hUeq

lemma dirPivotVerts_subset_supported {D : Digraph V} {F : Finset (DirTri D)} (T : DirTri D) :
    dirPivotVerts D F T ⊆ supportedVerts D F := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hprod, _, hUe⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_biUnion.mpr ⟨p.2, (Finset.mem_product.mp hprod).2, (thirdVertOfArc_spec hUe).1⟩

lemma dirPivotVerts_disjoint_triVerts {D : Digraph V} {F : Finset (DirTri D)} (T : DirTri D) :
    Disjoint (dirPivotVerts D F T) (triVerts D T) := by
  rw [Finset.disjoint_left]
  intro v hv hvT
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hprod, hne, hUe⟩ := Finset.mem_filter.mp hp
  exact thirdVertOfArc_notMem_other hne (mem_triArcs.mp (Finset.mem_product.mp hprod).1) hUe hvT

lemma mem_dirPivotVerts_iff {D : Digraph V} {F : Finset (DirTri D)} {T : DirTri D} {v : V}
    (hvnot : v ∉ triVerts D T) :
    v ∈ dirPivotVerts D F T ↔ ∃ U ∈ trisAt D F v, triHasArc D T (oppArcAt D v U) := by
  constructor
  · intro hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hprod, _, hUe⟩ := Finset.mem_filter.mp hp
    have ⟨hvU, hopp⟩ := thirdVertOfArc_spec hUe
    exact ⟨p.2, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, hvU⟩,
      hopp.symm ▸ mem_triArcs.mp (Finset.mem_product.mp hprod).1⟩
  · rintro ⟨U, hU, hTopp⟩
    obtain ⟨hUF, hvU⟩ := Finset.mem_filter.mp hU
    have hUT : U ≠ T := fun h => hvnot (h ▸ hvU)
    have hthird : thirdVertOfArc U (oppArcAt D v U) = v := by
      have ⟨hv', hopp'⟩ := thirdVertOfArc_spec (oppArcAt_mem v U)
      have hp := oppArcAt_endpoints hvU
      have hp' := oppArcAt_endpoints hv'
      rw [hopp'] at hp'
      have hsub : triVerts D U = {v, (oppArcAt D v U).1.1, (oppArcAt D v U).1.2} := by
        have h1 : (oppArcAt D v U).1.1 ∈ triVerts D U := (arc_endpoints_mem_triVerts (oppArcAt_mem v U)).1
        have h2 : (oppArcAt D v U).1.2 ∈ triVerts D U := (arc_endpoints_mem_triVerts (oppArcAt_mem v U)).2
        have hne12 : (oppArcAt D v U).1.1 ≠ (oppArcAt D v U).1.2 := fun h =>
          D.loopless _ (h ▸ (oppArcAt D v U).2)
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [triVerts_card U, Finset.card_insert_of_notMem (by simp [hp.2.2.1.symm, hp.2.2.2.symm]),
            Finset.card_pair hne12]
      rw [hsub] at hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with h | h | h
      · exact h
      · exact (hp'.2.2.1 h.symm).elim
      · exact (hp'.2.2.2 h.symm).elim
    exact Finset.mem_image.mpr ⟨(oppArcAt D v U, U),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_triArcs.mpr hTopp, hUF⟩, hUT, oppArcAt_mem v U⟩,
      hthird⟩

lemma dirPivotPairs_card_eq_sum {D : Digraph V} {F : Finset (DirTri D)} {T : DirTri D} (hTF : T ∈ F) :
    (dirPivotPairs D F T).card = ∑ e ∈ triArcs D T, (arcMult D F e - 1) := by
  have hbi : dirPivotPairs D F T =
      (triArcs D T).biUnion fun e => ((F.filter fun U => triHasArc D U e).erase T).image fun U => (e, U) := by
    ext ⟨e, U⟩
    simp only [dirPivotPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨heT, hUF⟩, hUT, hUe⟩
      exact ⟨e, heT, U, ⟨hUT, hUF, hUe⟩, rfl, rfl⟩
    · rintro ⟨e', he'T, U', ⟨hUT, hUF, hUe⟩, rfl, rfl⟩
      exact ⟨⟨he'T, hUF⟩, hUT, hUe⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, mem_triArcs.mp he⟩)]
    rfl
  · intro e₁ _ e₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
    exact hne (Prod.mk.inj heq).1.symm

/-- Predicate that some row `T ∈ F` has two distinct multiplicity-1 arcs (so a book reduction is
available). -/
def HasBookRow (D : Digraph V) (F : Finset (DirTri D)) : Prop :=
  ∃ T ∈ F, ∃ e₁ e₂ e₃ : Arc D,
    triArcs D T = {e₁, e₂, e₃} ∧ arcMult D F e₁ = 1 ∧ arcMult D F e₂ = 1

lemma no_bookRow_mult_ge_two {D : Digraph V} {F : Finset (DirTri D)} (hnob : ¬ HasBookRow D F)
    {T : DirTri D} (hTF : T ∈ F) :
    (arcMult D F (triArc1 T) = 1 → 2 ≤ arcMult D F (triArc2 T) ∧ 2 ≤ arcMult D F (triArc3 T)) ∧
    (arcMult D F (triArc2 T) = 1 → 2 ≤ arcMult D F (triArc1 T) ∧ 2 ≤ arcMult D F (triArc3 T)) ∧
    (arcMult D F (triArc3 T) = 1 → 2 ≤ arcMult D F (triArc1 T) ∧ 2 ≤ arcMult D F (triArc2 T)) := by
  have hm1 : 1 ≤ arcMult D F (triArc1 T) := arcMult_pos_of_mem hTF (triArc1_mem T)
  have hm2 : 1 ≤ arcMult D F (triArc2 T) := arcMult_pos_of_mem hTF (triArc2_mem T)
  have hm3 : 1 ≤ arcMult D F (triArc3 T) := arcMult_pos_of_mem hTF (triArc3_mem T)
  have h12 : ¬ (arcMult D F (triArc1 T) = 1 ∧ arcMult D F (triArc2 T) = 1) := fun ⟨a, b⟩ =>
    hnob ⟨T, hTF, triArc1 T, triArc2 T, triArc3 T, triArcs_eq_triple T, a, b⟩
  have h13 : ¬ (arcMult D F (triArc1 T) = 1 ∧ arcMult D F (triArc3 T) = 1) := fun ⟨a, b⟩ =>
    hnob ⟨T, hTF, triArc1 T, triArc3 T, triArc2 T, by rw [triArcs_eq_triple T]; ext; simp; tauto, a, b⟩
  have h23 : ¬ (arcMult D F (triArc2 T) = 1 ∧ arcMult D F (triArc3 T) = 1) := fun ⟨a, b⟩ =>
    hnob ⟨T, hTF, triArc2 T, triArc3 T, triArc1 T, by rw [triArcs_eq_triple T]; ext; simp; tauto, a, b⟩
  refine ⟨fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩, fun h => ⟨by omega, by omega⟩⟩

end BookReductionAndOutsideLabels

/-! ## Section 3: All-Multiplicity Local Defect Law & Exponentially Sharpened All-`d` Gap (§3.3) -/

section AllMultiplicityLocalDefect

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row conflict load `h(T) = ∑_{e ∈ T} (k_e - 1)`, counting other rows of `F` meeting `T`. -/
noncomputable def triLoad (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) : ℕ :=
  ∑ e ∈ triArcs D T, (arcMult D F e - 1)

/-- Exact Astra #127 §3.3 rational defect weights:
`q(0) = 1`, `q(h) = 4 / (2^h * C(h + 3, 3))` for `h ≥ 1`. -/
def defectWeightQ : ℕ → ℚ
  | 0 => 1
  | h + 1 => (4 : ℚ) / ((2 ^ (h + 1) * Nat.choose (h + 4) 3 : ℕ) : ℚ)

lemma six_mul_choose_three (n : ℕ) :
    6 * Nat.choose (n + 3) 3 = (n + 3) * (n + 2) * (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hpas : Nat.choose (k + 4) 3 = Nat.choose (k + 3) 3 + Nat.choose (k + 3) 2 := by
      rw [Nat.choose_succ_succ, add_comm]
    have h2 : 2 * Nat.choose (k + 3) 2 = (k + 3) * (k + 2) := by
      have := Nat.choose_two_right (k + 3)
      have hev : Even ((k + 3) * (k + 2)) := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + 1) * (2 * m + 3), by ring⟩
        · exact ⟨(m + 2) * (2 * m + 3), by ring⟩
      obtain ⟨r, hr⟩ := hev
      rw [show k + 3 - 1 = k + 2 by omega] at this
      rw [this, hr]; omega
    rw [show k + 1 + 3 = k + 4 by omega, hpas]
    linarith

lemma choose_three_succ_id (h : ℕ) :
    h * Nat.choose (h + 3) 3 = (h + 3) * Nat.choose (h + 2) 3 := by
  cases h with
  | zero => simp
  | succ m =>
    have h1 := six_mul_choose_three (m + 1)
    have h2 := six_mul_choose_three m
    have hmul : 6 * ((m + 1) * Nat.choose (m + 4) 3) = 6 * ((m + 4) * Nat.choose (m + 3) 3) := by
      calc 6 * ((m + 1) * Nat.choose (m + 4) 3)
          = (m + 1) * (6 * Nat.choose (m + 1 + 3) 3) := by ring
        _ = (m + 1) * ((m + 1 + 3) * (m + 1 + 2) * (m + 1 + 1)) := by rw [h1]
        _ = (m + 4) * ((m + 3) * (m + 2) * (m + 1)) := by ring
        _ = (m + 4) * (6 * Nat.choose (m + 3) 3) := by rw [h2]
        _ = 6 * ((m + 4) * Nat.choose (m + 3) 3) := by ring
    have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6) hmul
    simpa only [show m + 1 + 3 = m + 4 by omega, show m + 1 + 2 = m + 3 by omega] using heq

lemma defectWeightQ_nonneg (h : ℕ) : 0 ≤ defectWeightQ h := by
  cases h with
  | zero => norm_num [defectWeightQ]
  | succ m =>
    dsimp only [defectWeightQ]
    positivity

lemma defectWeightQ_anti {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    defectWeightQ h₂ ≤ defectWeightQ h₁ := by
  have hstep : ∀ k : ℕ, defectWeightQ (k + 1) ≤ defectWeightQ k := by
    intro k
    cases k with
    | zero => norm_num [defectWeightQ]
    | succ m =>
      dsimp only [defectWeightQ]
      have hpos1 : (0 : ℚ) < ((2 ^ (m + 1) * Nat.choose (m + 4) 3 : ℕ) : ℚ) := by
        exact_mod_cast Nat.mul_pos (pow_pos (by omega) _) (Nat.choose_pos (by omega))
      have hle_den : 2 ^ (m + 1) * Nat.choose (m + 4) 3 ≤ 2 ^ (m + 2) * Nat.choose (m + 5) 3 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.choose_le_choose 3 (by omega))
      exact div_le_div_of_nonneg_left (by norm_num) hpos1 (by exact_mod_cast hle_den)
  induction hle with
  | refl => exact le_rfl
  | @step m _ ih => exact (hstep m).trans ih

lemma defectWeightQ_book_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℚ) * defectWeightQ (k - 1) ≤ 1 := by
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · norm_num [defectWeightQ]
  · norm_num [defectWeightQ]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hm : m + 3 - 1 = m + 2 := by omega
    rw [hm]
    dsimp only [defectWeightQ]
    have hden_pos : (0 : ℚ) < ((2 ^ (m + 2) * Nat.choose (m + 5) 3 : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by omega) _) (Nat.choose_pos (by omega))
    rw [mul_div_assoc', div_le_one hden_pos]
    have hnat : (m + 3) * 4 ≤ 2 ^ (m + 2) * Nat.choose (m + 5) 3 := by
      have hpow : 4 ≤ 2 ^ (m + 2) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have hch : m + 3 ≤ Nat.choose (m + 5) 3 := by
        have h6 := six_mul_choose_three (m + 2)
        rw [show m + 2 + 3 = m + 5 by omega] at h6
        have hge : 6 * (m + 3) ≤ (m + 5) * (m + 2 + 2) * (m + 2 + 1) := by
          calc 6 * (m + 3) ≤ 20 * (m + 3) := by omega
            _ ≤ ((m + 5) * (m + 2 + 2)) * (m + 2 + 1) :=
                Nat.mul_le_mul (by nlinarith) (by omega)
        omega
      nlinarith
    exact_mod_cast hnat

lemma defectWeightQ_rec {h : ℕ} (hh : 2 ≤ h) :
    (h : ℚ) * defectWeightQ (h - 1) = (2 * (h : ℚ) + 6) * defectWeightQ h := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  dsimp only [defectWeightQ]
  have hp1 : (2 ^ (m + 1) * Nat.choose (m + 4) 3 : ℕ) ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hp2 : (2 ^ (m + 2) * Nat.choose (m + 5) 3 : ℕ) ≠ 0 :=
    Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hq1 : ((2 ^ (m + 1) * Nat.choose (m + 4) 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp1
  have hq2 : ((2 ^ (m + 2) * Nat.choose (m + 5) 3 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp2
  have hch := choose_three_succ_id (m + 2)
  have hchQ : ((m + 2 : ℕ) : ℚ) * (Nat.choose (m + 5) 3 : ℚ) =
      ((m + 5 : ℕ) : ℚ) * (Nat.choose (m + 4) 3 : ℚ) := by
    exact_mod_cast hch
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff hq1 hq2]
  push_cast
  have hpow : (2 : ℚ) ^ (m + 2) = 2 * (2 : ℚ) ^ (m + 1) := by rw [pow_succ]; ring
  rw [hpow]
  push_cast at hchQ
  calc ((m : ℚ) + 2) * 4 * (2 * (2 : ℚ) ^ (m + 1) * (Nat.choose (m + 5) 3 : ℚ))
      = 8 * (2 : ℚ) ^ (m + 1) * (((m : ℚ) + 2) * (Nat.choose (m + 5) 3 : ℚ)) := by ring
    _ = 8 * (2 : ℚ) ^ (m + 1) * (((m : ℚ) + 5) * (Nat.choose (m + 4) 3 : ℚ)) := by rw [hchQ]
    _ = (2 * ((m : ℚ) + 2) + 6) * 4 * ((2 : ℚ) ^ (m + 1) * (Nat.choose (m + 4) 3 : ℚ)) := by ring

omit [DecidableEq V] in
lemma triLoad_mono {D : Digraph V} {F₁ F₂ : Finset (DirTri D)} (hsub : F₁ ⊆ F₂) (T : DirTri D) :
    triLoad D F₁ T ≤ triLoad D F₂ T :=
  Finset.sum_le_sum fun e _ => Nat.sub_le_sub_right (arcMult_mono hsub e) 1

omit [DecidableEq V] in
/-- **Theorem (Astra #127 §3.3, Eq. (8) — All-Multiplicity Local Defect Sum Bound):**
For every finite oriented graph `D` and every selected family `F` of directed triangles
(arbitrary multiplicity!),
`∑ T ∈ F, defectWeightQ (triLoad D F T) ≤ (tuzaDefect D F : ℚ)`. -/
theorem local_defect_sum_bound {D : Digraph V} (hOr : D.IsOriented) (F : Finset (DirTri D)) :
    ∑ T ∈ F, defectWeightQ (triLoad D F T) ≤ (tuzaDefect D F : ℚ) := by
  let Dval : Finset (DirTri D) → ℚ := fun H => (tuzaDefect D H : ℚ)
  let Phi : Finset (DirTri D) → ℚ := fun H => ∑ T ∈ H, defectWeightQ (triLoad D H T)
  refine averaged_pair_descent (ι := V) Dval Phi (by simp [Dval, Phi]) ?_ F
  intro H hHne
  by_cases hbook : HasBookRow D H
  · left
    obtain ⟨T₀, hT₀, e₁, e₂, e₃, harcs, hm1, hm2⟩ := hbook
    let Book := H.filter fun T => triHasArc D T e₃
    let H' := H \ Book
    have ⟨hH'_lt, _, _, hdef⟩ := book_reduction_defect_drop hT₀ harcs hm1 hm2
    refine ⟨H', hH'_lt, ?_⟩
    set k := arcMult D H e₃
    have hk_pos : 1 ≤ k := arcMult_pos_of_mem hT₀ (mem_triArcs.mp (harcs ▸ by simp))
    have hBook_card : Book.card = k := rfl
    have hBook_sub : Book ⊆ H := Finset.filter_subset _ _
    have hsplit : Phi H = (∑ T ∈ Book, defectWeightQ (triLoad D H T)) +
        ∑ T ∈ H', defectWeightQ (triLoad D H T) := by
      dsimp only [Phi, H']
      rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hBook_sub]
    have hsurv : ∑ T ∈ H', defectWeightQ (triLoad D H T) ≤ Phi H' :=
      Finset.sum_le_sum fun T _ => defectWeightQ_anti (triLoad_mono Finset.sdiff_subset T)
    have hdel : ∑ T ∈ Book, defectWeightQ (triLoad D H T) ≤ 1 := by
      calc ∑ T ∈ Book, defectWeightQ (triLoad D H T)
          ≤ ∑ _T ∈ Book, defectWeightQ (k - 1) := Finset.sum_le_sum fun T hT => by
              refine defectWeightQ_anti ?_
              have he3T : e₃ ∈ triArcs D T := mem_triArcs.mpr (Finset.mem_filter.mp hT).2
              exact Finset.single_le_sum (f := fun e => arcMult D H e - 1)
                (fun _ _ => Nat.zero_le _) he3T
        _ = (k : ℚ) * defectWeightQ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul, hBook_card]
        _ ≤ 1 := defectWeightQ_book_le k hk_pos
    have hDdrop : (1 : ℚ) ≤ Dval H - Dval H' := by
      have hdef' : tuzaDefect D H' + 1 ≤ tuzaDefect D H := hdef
      have hZ : (1 : ℤ) ≤ tuzaDefect D H - tuzaDefect D H' := by omega
      dsimp only [Dval]; exact_mod_cast hZ
    linarith
  · right
    let I := supportedVerts D H
    have hIne : I.Nonempty := supportedVerts_nonempty hHne
    -- Pick optimal coupled pivot matchings at every `v : V`.
    let M₁of (v : V) : Finset (DirTri D) :=
      (Classical.choose (coupled_vertex_pivot_duality D H v)).image Subtype.val
    let M₂of (v : V) : Finset (DirTri D) :=
      (Classical.choose (Classical.choose_spec (coupled_vertex_pivot_duality D H v))).image Subtype.val
    let F₁ (v : V) : Finset (DirTri D) := coupledResidual D H (M₁of v) v
    let F₂ (v : V) : Finset (DirTri D) := coupledResidual D H (M₂of v) v
    refine ⟨I, F₁, F₂, fun _ => 0, hIne,
      fun v hv => ⟨coupledResidual_card_lt D H _ hv, coupledResidual_card_lt D H _ hv⟩, ?_, ?_⟩
    · intro v _
      have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
      have hdef := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hZ : tuzaDefect D (F₁ v) + tuzaDefect D (F₂ v) ≤ tuzaDefect D H + tuzaDefect D H := by
        dsimp only [F₁, F₂, M₁of, M₂of]
        omega
      dsimp only [Dval]; rw [add_zero]; exact_mod_cast hZ
    · -- Swap sum over `v ∈ I` and `T ∈ H`: each row `T` has nonnegative total change!
      have hswap : ∑ v ∈ I, ((0 : ℚ) + Phi (F₁ v) + Phi (F₂ v) - (Phi H + Phi H)) =
          ∑ T ∈ H, ∑ v ∈ I,
            ((if T ∈ F₁ v then defectWeightQ (triLoad D (F₁ v) T) else 0) +
             (if T ∈ F₂ v then defectWeightQ (triLoad D (F₂ v) T) else 0) -
             (defectWeightQ (triLoad D H T) + defectWeightQ (triLoad D H T))) := by
        calc ∑ v ∈ I, ((0 : ℚ) + Phi (F₁ v) + Phi (F₂ v) - (Phi H + Phi H))
            = ∑ v ∈ I, ∑ T ∈ H,
                ((if T ∈ F₁ v then defectWeightQ (triLoad D (F₁ v) T) else 0) +
                 (if T ∈ F₂ v then defectWeightQ (triLoad D (F₂ v) T) else 0) -
                 (defectWeightQ (triLoad D H T) + defectWeightQ (triLoad D H T))) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              have h1 : Phi (F₁ v) = ∑ T ∈ H, if T ∈ F₁ v then defectWeightQ (triLoad D (F₁ v) T) else 0 := by
                dsimp only [Phi]
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (coupledResidual_subset D H _ v)]
              have h2 : Phi (F₂ v) = ∑ T ∈ H, if T ∈ F₂ v then defectWeightQ (triLoad D (F₂ v) T) else 0 := by
                dsimp only [Phi]
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (coupledResidual_subset D H _ v)]
              rw [zero_add, h1, h2]
              dsimp only [Phi]
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          _ = _ := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_nonneg fun T hTH => ?_
      set h := triLoad D H T
      have hh2 : 2 ≤ h := by
        have hnb := no_bookRow_mult_ge_two hbook hTH
        have hm1 := arcMult_pos_of_mem hTH (triArc1_mem T)
        have hm2 := arcMult_pos_of_mem hTH (triArc2_mem T)
        have hm3 := arcMult_pos_of_mem hTH (triArc3_mem T)
        have hsum3 : h = (arcMult D H (triArc1 T) - 1) + (arcMult D H (triArc2 T) - 1) +
            (arcMult D H (triArc3 T) - 1) := by
          have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
          dsimp only [h, triLoad]
          rw [triArcs_eq_triple T, Finset.sum_insert (by simp [h12, h13]),
            Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
          omega
        omega
      let VT := triVerts D T
      let DP := dirPivotVerts D H T
      have hVT_sub : VT ⊆ I := fun v hv => Finset.mem_biUnion.mpr ⟨T, hTH, hv⟩
      have hDP_sub : DP ⊆ I := dirPivotVerts_subset_supported T
      have hdisj_VD : Disjoint VT DP := (dirPivotVerts_disjoint_triVerts T).symm
      have hDP_card : DP.card = h := by
        dsimp only [DP, dirPivotVerts, h, triLoad]
        rw [Finset.card_image_of_injOn (dirPivotVert_injOn hOr H T), dirPivotPairs_card_eq_sum hTH]
      -- Pointwise lower bound at each vertex `v ∈ I`:
      have hterm_v : ∀ v ∈ I,
          (if v ∈ VT then -(2 * defectWeightQ h)
           else if v ∈ DP then defectWeightQ (h - 1) - 2 * defectWeightQ h
           else 0) ≤
          ((if T ∈ F₁ v then defectWeightQ (triLoad D (F₁ v) T) else 0) +
           (if T ∈ F₂ v then defectWeightQ (triLoad D (F₂ v) T) else 0) -
           (defectWeightQ h + defectWeightQ h)) := by
        intro v _
        by_cases hvT : v ∈ VT
        · rw [ite_eq_left hvT]
          have hn1 : T ∉ F₁ v := fun hm => (Finset.mem_filter.mp hm).2.1 hvT
          have hn2 : T ∉ F₂ v := fun hm => (Finset.mem_filter.mp hm).2.1 hvT
          rw [ite_eq_right hn1, ite_eq_right hn2]; linarith
        · rw [ite_eq_right hvT]
          by_cases hvD : v ∈ DP
          · rw [ite_eq_left hvD]
            obtain ⟨U, hU_at, hTopp⟩ := (mem_dirPivotVerts_iff hvT).mp hvD
            obtain ⟨hUH, hvU⟩ := Finset.mem_filter.mp hU_at
            have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
            have hM1_sub : M₁of v ⊆ trisAt D H v := hspec.2.1
            have hM2_sub : M₂of v ⊆ trisAt D H v := hspec.2.2.1
            have hinter : ∀ t ∈ M₁of v ∩ M₂of v, arcMult D H (oppArcAt D v t) = 1 :=
              hspec.2.2.2.2.2.2.2.1
            have hUT : U ≠ T := fun heq => hvT (by dsimp only [VT]; rw [← heq]; exact hvU)
            have hmult_ge2 : 2 ≤ arcMult D H (oppArcAt D v U) := by
              have hsub2 : ({T, U} : Finset (DirTri D)) ⊆
                  H.filter fun R => triHasArc D R (oppArcAt D v U) := by
                intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hx2
                · exact Finset.mem_filter.mpr ⟨hTH, hTopp⟩
                · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨hUH, oppArcAt_mem v U⟩
              calc 2 = ({T, U} : Finset (DirTri D)).card := (Finset.card_pair hUT.symm).symm
                _ ≤ arcMult D H (oppArcAt D v U) := Finset.card_le_card hsub2
            have hnot_both : U ∉ M₁of v ∨ U ∉ M₂of v := by
              by_contra hboth; push Not at hboth
              have h1 := hinter U (Finset.mem_inter.mpr hboth)
              omega
            -- Helper: if `U ∉ M`, then `T ∈ coupledResidual D H M v` with load `≤ h - 1`!
            have hsurv_drop : ∀ (M : Finset (DirTri D)), M ⊆ trisAt D H v → U ∉ M →
                T ∈ coupledResidual D H M v ∧ triLoad D (coupledResidual D H M v) T ≤ h - 1 := by
              intro M hMsub hUnM
              have hT_in : T ∈ coupledResidual D H M v := by
                refine Finset.mem_filter.mpr ⟨hTH, hvT, Finset.disjoint_left.mpr fun e heT heB => ?_⟩
                obtain ⟨W, hWM, rfl⟩ := Finset.mem_image.mp heB
                have hWU : W = U := outside_label_unique hOr
                  (Finset.mem_filter.mp (hMsub hWM)).2 hvU (mem_triArcs.mp heT) hTopp
                exact hUnM (hWU ▸ hWM)
              have hU_not : U ∉ coupledResidual D H M v := fun hm =>
                (Finset.mem_filter.mp hm).2.1 hvU
              have hdrop_e : arcMult D (coupledResidual D H M v) (oppArcAt D v U) ≤
                  arcMult D H (oppArcAt D v U) - 1 := by
                have hssub : (coupledResidual D H M v).filter (fun R => triHasArc D R (oppArcAt D v U)) ⊂
                    H.filter (fun R => triHasArc D R (oppArcAt D v U)) :=
                  Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset_filter _ (coupledResidual_subset D H M v), fun heq => by
                      have hmem : U ∈ (coupledResidual D H M v).filter (fun R => triHasArc D R (oppArcAt D v U)) :=
                        heq ▸ Finset.mem_filter.mpr ⟨hUH, oppArcAt_mem v U⟩
                      exact hU_not (Finset.mem_filter.mp hmem).1⟩
                have := Finset.card_lt_card hssub
                dsimp only [arcMult]; omega
              have hload_le : triLoad D (coupledResidual D H M v) T + 1 ≤ h := by
                have he_mem : oppArcAt D v U ∈ triArcs D T := mem_triArcs.mpr hTopp
                dsimp only [h, triLoad]
                rw [← Finset.add_sum_erase _ _ he_mem, ← Finset.add_sum_erase _ _ he_mem]
                have hrest := Finset.sum_le_sum (s := (triArcs D T).erase (oppArcAt D v U)) fun a _ =>
                  Nat.sub_le_sub_right (arcMult_mono (coupledResidual_subset D H M v) a) 1
                omega
              exact ⟨hT_in, by omega⟩
            rcases hnot_both with hUn1 | hUn2
            · obtain ⟨hT1, hL1⟩ := hsurv_drop (M₁of v) hM1_sub hUn1
              rw [ite_eq_left hT1]
              have hq1 : defectWeightQ (h - 1) ≤ defectWeightQ (triLoad D (F₁ v) T) :=
                defectWeightQ_anti hL1
              have hq2 : 0 ≤ if T ∈ F₂ v then defectWeightQ (triLoad D (F₂ v) T) else 0 := by
                split_ifs; exact defectWeightQ_nonneg _; exact le_rfl
              linarith
            · obtain ⟨hT2, hL2⟩ := hsurv_drop (M₂of v) hM2_sub hUn2
              rw [ite_eq_left hT2]
              have hq2 : defectWeightQ (h - 1) ≤ defectWeightQ (triLoad D (F₂ v) T) :=
                defectWeightQ_anti hL2
              have hq1 : 0 ≤ if T ∈ F₁ v then defectWeightQ (triLoad D (F₁ v) T) else 0 := by
                split_ifs; exact defectWeightQ_nonneg _; exact le_rfl
              linarith
          · rw [ite_eq_right hvD]
            have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
            have hT_in_of : ∀ (M : Finset (DirTri D)), M ⊆ trisAt D H v → T ∈ coupledResidual D H M v := by
              intro M hMsub
              refine Finset.mem_filter.mpr ⟨hTH, hvT, Finset.disjoint_left.mpr fun e heT heB => ?_⟩
              obtain ⟨W, hWM, rfl⟩ := Finset.mem_image.mp heB
              exact hvD ((mem_dirPivotVerts_iff hvT).mpr ⟨W, hMsub hWM, mem_triArcs.mp heT⟩)
            have hT1 : T ∈ F₁ v := hT_in_of (M₁of v) hspec.2.1
            have hT2 : T ∈ F₂ v := hT_in_of (M₂of v) hspec.2.2.1
            rw [ite_eq_left hT1, ite_eq_left hT2]
            have hq1 := defectWeightQ_anti (triLoad_mono (coupledResidual_subset D H (M₁of v) v) T)
            have hq2 := defectWeightQ_anti (triLoad_mono (coupledResidual_subset D H (M₂of v) v) T)
            linarith
      have hsum_low : (0 : ℚ) ≤ ∑ v ∈ I,
          (if v ∈ VT then -(2 * defectWeightQ h)
           else if v ∈ DP then defectWeightQ (h - 1) - 2 * defectWeightQ h
           else 0) := by
        have hpart : ∑ v ∈ I,
            (if v ∈ VT then -(2 * defectWeightQ h)
             else if v ∈ DP then defectWeightQ (h - 1) - 2 * defectWeightQ h
             else 0) =
            (∑ _v ∈ VT, -(2 * defectWeightQ h)) +
            (∑ _v ∈ DP, (defectWeightQ (h - 1) - 2 * defectWeightQ h)) := by
          have hsub_u : VT ∪ DP ⊆ I := Finset.union_subset hVT_sub hDP_sub
          rw [← Finset.sum_subset hsub_u (fun v _ hnot => by
            have h1 : v ∉ VT := fun h' => hnot (Finset.mem_union_left _ h')
            have h2 : v ∉ DP := fun h' => hnot (Finset.mem_union_right _ h')
            simp [h1, h2])]
          rw [Finset.sum_union hdisj_VD]
          congr 1
          · exact Finset.sum_congr rfl fun v hv => by simp [hv]
          · exact Finset.sum_congr rfl fun v hv => by
              have hnot : v ∉ VT := Finset.disjoint_right.mp hdisj_VD hv
              simp [hnot, hv]
        rw [hpart, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          triVerts_card T, hDP_card]
        have hrec := defectWeightQ_rec hh2
        push_cast
        linarith
      exact hsum_low.trans (Finset.sum_le_sum hterm_v)

/-- Maximal conflict-matching bound: `2 * tauSel D F ≤ F.card + nuSel D F` for every selected
family `F` (digons allowed). -/
theorem two_mul_tauSel_le_card_add_nuSel (D : Digraph V) (F : Finset (DirTri D)) :
    2 * tauSel D F ≤ F.card + nuSel D F := by
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    by_cases hconf : ∃ T₁ ∈ F, ∃ T₂ ∈ F, T₁ ≠ T₂ ∧ ¬ Disjoint (triArcs D T₁) (triArcs D T₂)
    · obtain ⟨T₁, hT1, T₂, hT2, hne, hnd⟩ := hconf
      obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
      let F' := (F.erase T₁).erase T₂
      have hT2_er : T₂ ∈ F.erase T₁ := Finset.mem_erase.mpr ⟨hne.symm, hT2⟩
      have hF'_card : F'.card + 2 = F.card := by
        have h1 := Finset.card_erase_add_one hT2_er
        have h2 := Finset.card_erase_add_one hT1
        dsimp only [F']
        omega
      have hIH := ih F'.card (by omega) F' rfl
      have hnu_le : nuSel D F' ≤ nuSel D F :=
        nuSel_mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have htau_le : tauSel D F ≤ 1 + tauSel D F' := by
        obtain ⟨C', hC', hC'card⟩ := exists_min_triCover D F'
        have hcov : IsTriCover D F (insert e C') := fun T hTF => by
          by_cases h1 : T = T₁
          · exact ⟨e, Finset.mem_insert_self _ _, h1 ▸ mem_triArcs.mp he1⟩
          · by_cases h2 : T = T₂
            · exact ⟨e, Finset.mem_insert_self _ _, h2 ▸ mem_triArcs.mp he2⟩
            · obtain ⟨a, haC, haT⟩ := hC' T (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hTF⟩⟩)
              exact ⟨a, Finset.mem_insert_of_mem haC, haT⟩
        calc tauSel D F ≤ (insert e C').card := tauSel_le_card hcov
          _ ≤ C'.card + 1 := Finset.card_insert_le _ _
          _ = 1 + tauSel D F' := by rw [hC'card]; omega
      omega
    · push Not at hconf
      have hpack : IsTriPacking D F F := ⟨Finset.Subset.rfl, hconf⟩
      have hnu_ge : F.card ≤ nuSel D F := card_le_nuSel hpack
      have htau_le : tauSel D F ≤ F.card := by
        have hcov : IsTriCover D F (F.image triArc1) := fun T hTF =>
          ⟨triArc1 T, Finset.mem_image_of_mem _ hTF, triArc1_mem T⟩
        exact (tauSel_le_card hcov).trans Finset.card_image_le
      omega

/-- **Theorem (Astra #127 §3.3, Eq. (9) — Exponentially Sharpened All-`d` Multiplicity-Cap Gap):**
For EVERY `d ≥ 2` and EVERY selected family `F` with `MultCap D F d` in a finite oriented graph `D`,
with `P_d = 2^(3d - 3) * C(3d, 3)`:
`(12 * nuSel D F : ℤ) ≤ (P_d + 8 : ℤ) * tuzaDefect D F`
and `(P_d + 8) * tauSel D F ≤ (2 * P_d + 4) * nuSel D F`. -/
theorem fixed_mult_cap_tuza_exp_gap {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} {d : ℕ} (hd : 2 ≤ d) (hmult : MultCap D F d) :
    let P_d := 2 ^ (3 * d - 3) * Nat.choose (3 * d) 3
    (12 * nuSel D F : ℤ) ≤ ((P_d + 8 : ℕ) : ℤ) * tuzaDefect D F ∧
    (P_d + 8) * tauSel D F ≤ (2 * P_d + 4) * nuSel D F := by
  intro P_d
  have hbound := local_defect_sum_bound hOr F
  have h3d : 3 * d - 3 = (3 * d - 4) + 1 := by omega
  have hq_val : defectWeightQ (3 * d - 3) = (4 : ℚ) / (P_d : ℚ) := by
    rw [h3d]; dsimp only [defectWeightQ, P_d]
    rw [show 3 * d - 4 + 1 = 3 * d - 3 by omega, show 3 * d - 4 + 4 = 3 * d by omega]
  have hPd_pos : (0 : ℚ) < (P_d : ℚ) := by
    exact_mod_cast Nat.mul_pos (pow_pos (by omega) _) (Nat.choose_pos (by omega))
  have hload_le : ∀ T ∈ F, triLoad D F T ≤ 3 * d - 3 := fun T _ => by
    calc triLoad D F T = ∑ e ∈ triArcs D T, (arcMult D F e - 1) := rfl
      _ ≤ ∑ _e ∈ triArcs D T, (d - 1) := Finset.sum_le_sum fun e _ => Nat.sub_le_sub_right (hmult e) 1
      _ = 3 * (d - 1) := by rw [Finset.sum_const, triArcs_card T, smul_eq_mul]
      _ = 3 * d - 3 := by omega
  have hcard_le : (F.card : ℚ) * ((4 : ℚ) / (P_d : ℚ)) ≤ (tuzaDefect D F : ℚ) := by
    calc (F.card : ℚ) * ((4 : ℚ) / (P_d : ℚ))
        = ∑ _T ∈ F, defectWeightQ (3 * d - 3) := by rw [Finset.sum_const, nsmul_eq_mul, hq_val]
      _ ≤ ∑ T ∈ F, defectWeightQ (triLoad D F T) := Finset.sum_le_sum fun T hT =>
            defectWeightQ_anti (hload_le T hT)
      _ ≤ (tuzaDefect D F : ℚ) := hbound
  have h4F : (4 * (F.card : ℤ) : ℚ) ≤ ((P_d : ℤ) * tuzaDefect D F : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hcard_le (le_of_lt hPd_pos)
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hPd_pos)] at h1
    push_cast; linarith
  have h4FZ : 4 * (F.card : ℤ) ≤ (P_d : ℤ) * tuzaDefect D F := by exact_mod_cast h4F
  have hmatch := two_mul_tauSel_le_card_add_nuSel D F
  have hdef_gap : (12 * nuSel D F : ℤ) ≤ ((P_d + 8 : ℕ) : ℤ) * tuzaDefect D F := by
    have hF_ge : (3 * nuSel D F : ℤ) - 2 * tuzaDefect D F ≤ (F.card : ℤ) := by
      dsimp only [tuzaDefect]; omega
    push_cast; linarith
  refine ⟨hdef_gap, ?_⟩
  have hZ : ((P_d + 8 : ℕ) : ℤ) * (tauSel D F : ℤ) ≤ ((2 * P_d + 4 : ℕ) : ℤ) * (nuSel D F : ℤ) := by
    dsimp only [tuzaDefect] at hdef_gap
    push_cast at hdef_gap ⊢
    linarith
  exact_mod_cast hZ

/-- Full-family (`F = Finset.univ`) specialization of `fixed_mult_cap_tuza_exp_gap`. -/
theorem fixed_mult_cap_tuza_exp_gap_univ {D : Digraph V} (hOr : D.IsOriented)
    {d : ℕ} (hd : 2 ≤ d) (hmult : ∀ e : Arc D, (trisContaining D e).card ≤ d) :
    let P_d := 2 ^ (3 * d - 3) * Nat.choose (3 * d) 3
    (P_d + 8) * tauC3 D ≤ (2 * P_d + 4) * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact (fixed_mult_cap_tuza_exp_gap hOr hd
    (fun e => by simpa [trisContaining] using hmult e)).2

/-- **Unbounded-Multiplicity Sparse Inactive-Centers Gap (Astra #127 §3.3):**
Suppose in some maximum packing `M` of `F` in an oriented graph `D`, at least a `ρ`-fraction of
inactive centers have conflict load `h(T) ≤ r` (`0 ≤ ρ`). With `z = ρ * defectWeightQ r`:
`z * (nuSel D F : ℚ) ≤ (3 + 2 * z) * (tuzaDefect D F : ℚ)` (with NO global multiplicity cap!). -/
theorem sparse_inactive_centers_gap {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F)
    {r : ℕ} {ρ : ℚ} (hρ : 0 ≤ ρ)
    (hsparse : ρ * ((inactiveCenters D F M).card : ℚ) ≤
      (((inactiveCenters D F M).filter fun T => triLoad D F T ≤ r).card : ℚ)) :
    let z := ρ * defectWeightQ r
    z * (nuSel D F : ℚ) ≤ (3 + 2 * z) * (tuzaDefect D F : ℚ) := by
  intro z
  let S := (inactiveCenters D F M).filter fun T => triLoad D F T ≤ r
  have hS_sub : S ⊆ F :=
    ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hM.1
  have hz_nn : 0 ≤ z := mul_nonneg hρ (defectWeightQ_nonneg r)
  have h1 : z * ((inactiveCenters D F M).card : ℚ) ≤ (tuzaDefect D F : ℚ) := by
    calc z * ((inactiveCenters D F M).card : ℚ)
        = (ρ * ((inactiveCenters D F M).card : ℚ)) * defectWeightQ r := by dsimp only [z]; ring
      _ ≤ (S.card : ℚ) * defectWeightQ r :=
          mul_le_mul_of_nonneg_right hsparse (defectWeightQ_nonneg r)
      _ = ∑ _T ∈ S, defectWeightQ r := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ S, defectWeightQ (triLoad D F T) := Finset.sum_le_sum fun T hT =>
            defectWeightQ_anti (Finset.mem_filter.mp hT).2
      _ ≤ ∑ T ∈ F, defectWeightQ (triLoad D F T) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun T _ _ => defectWeightQ_nonneg _
      _ ≤ (tuzaDefect D F : ℚ) := local_defect_sum_bound hOr F
  have h2 : (nuSel D F : ℚ) - 3 * ((inactiveCenters D F M).card : ℚ) ≤ 2 * (tuzaDefect D F : ℚ) := by
    have hact := active_packing_exchange_bound hOr hM hmax
    have hsum := activeCenters_add_inactiveCenters D F M
    have hs_le : (singleCompCenters D F M).card ≤ (activeCenters D F M).card :=
      Finset.card_le_card (singleCompCenters_subset_activeCenters D F M)
    have hZ : (nuSel D F : ℤ) - 3 * ((inactiveCenters D F M).card : ℤ) ≤ 2 * tuzaDefect D F := by
      dsimp only [tuzaDefect]; omega
    exact_mod_cast hZ
  have hmul1 : 3 * (z * ((inactiveCenters D F M).card : ℚ)) ≤ 3 * (tuzaDefect D F : ℚ) :=
    mul_le_mul_of_nonneg_left h1 (by norm_num)
  have hmul2 : z * ((nuSel D F : ℚ) - 3 * ((inactiveCenters D F M).card : ℚ)) ≤
      z * (2 * (tuzaDefect D F : ℚ)) := mul_le_mul_of_nonneg_left h2 hz_nn
  linarith

end AllMultiplicityLocalDefect

/-! ## Section 4: The Headline Cap-3 Theorem `73 * τ ≤ 144 * ν` (§4, Eq. (10)) -/

section CapThreeTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### 4.1 Orientation-Forced Safe-Side Lemma (§4.2) -/

/-- **Orientation-Forced Safe-Side Lemma (Astra #127 §4.2):**
When `T ∈ F` (`v ∉ triVerts D T`) dies in `coupledResidual D F M v` via opposite label
`e = oppArcAt D v U` (`U ∈ M`, `M` a link matching at `v`), at least one of the other two arcs
`side ∈ (triArcs D T).erase e` satisfies:
1. Every other row `R ∈ F \ {T}` containing `side` survives in `coupledResidual D F M v`;
2. No row `W ∈ trisAt D F v` has `oppArcAt D v W = side` (`side` is never a label at `v`);
3. No row `R ∈ F` containing `side` contains `v`. -/
theorem orientation_forced_safe_side {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} {v : V}
    (hMsub : M ⊆ trisAt D F v)
    (hMdist : ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ →
      outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂)
    {T U : DirTri D} (_hTF : T ∈ F) (hvT : v ∉ triVerts D T)
    (hUM : U ∈ M) (hTe : triHasArc D T (oppArcAt D v U)) :
    ∃ side ∈ (triArcs D T).erase (oppArcAt D v U),
      (∀ R ∈ F, R ≠ T → triHasArc D R side → R ∈ coupledResidual D F M v) ∧
      (∀ W ∈ trisAt D F v, oppArcAt D v W ≠ side) ∧
      (∀ R ∈ F, triHasArc D R side → v ∉ triVerts D R) := by
  have hvU : v ∈ triVerts D U := (Finset.mem_filter.mp (hMsub hUM)).2
  have hpU := oppArcAt_endpoints hvU
  have houtU_fst := outArcAt_fst hvU
  have hinU_snd := inArcAt_snd hvU
  set a := (oppArcAt D v U).1.1
  set b := (oppArcAt D v U).1.2
  have hva : D.adj v a := by
    have hadj := (outArcAt D v U).2
    rwa [houtU_fst, ← hpU.1] at hadj
  have hbv : D.adj b v := by
    have hadj := (inArcAt D v U).2
    rwa [hinU_snd, ← hpU.2.1] at hadj
  have hab : D.adj a b := (oppArcAt D v U).2
  have hTe' : triHasArc D T ⟨(a, b), hab⟩ := by
    have : oppArcAt D v U = ⟨(a, b), hab⟩ := Subtype.ext rfl
    rwa [← this]
  obtain ⟨c, hab_ne, hbc_ne, hca_ne, hbc, hca, hTarcs⟩ := dirTri_third_vertex hTe'
  let e_bc : Arc D := ⟨(b, c), hbc⟩
  let e_ca : Arc D := ⟨(c, a), hca⟩
  have hbc_in : e_bc ∈ (triArcs D T).erase (oppArcAt D v U) := by
    refine Finset.mem_erase.mpr ⟨fun h => hab_ne (congrArg (fun x : Arc D => x.1.1) h).symm,
      mem_triArcs.mpr ((hTarcs e_bc).mpr (Or.inr (Or.inl rfl)))⟩
  have hca_in : e_ca ∈ (triArcs D T).erase (oppArcAt D v U) := by
    refine Finset.mem_erase.mpr ⟨fun h => hca_ne (congrArg (fun x : Arc D => x.1.1) h),
      mem_triArcs.mpr ((hTarcs e_ca).mpr (Or.inr (Or.inr rfl)))⟩
  -- Neither `e_bc` nor `e_ca` can be a label at `v` (by orientation against `bv` and `va`).
  have hbc_nolabel : ∀ W ∈ trisAt D F v, oppArcAt D v W ≠ e_bc := by
    intro W hW heq
    have hvW : v ∈ triVerts D W := (Finset.mem_filter.mp hW).2
    have hvb : D.adj v b := by
      have hadj := (outArcAt D v W).2
      rw [outArcAt_fst hvW, ← (oppArcAt_endpoints hvW).1, heq] at hadj; exact hadj
    exact hOr b v hbv hvb
  have hca_nolabel : ∀ W ∈ trisAt D F v, oppArcAt D v W ≠ e_ca := by
    intro W hW heq
    have hvW : v ∈ triVerts D W := (Finset.mem_filter.mp hW).2
    have hav : D.adj a v := by
      have hadj := (inArcAt D v W).2
      rw [inArcAt_snd hvW, ← (oppArcAt_endpoints hvW).2.1, heq] at hadj; exact hadj
    exact hOr v a hva hav
  -- Neither `e_bc` nor `e_ca` can lie in a triangle through `v` (since `a, b, c ≠ v`).
  have ha_ne_v : a ≠ v := hpU.2.2.1
  have hb_ne_v : b ≠ v := hpU.2.2.2
  have hc_ne_v : c ≠ v := fun h => hvT (h ▸ (arc_endpoints_mem_triVerts ((hTarcs e_bc).mpr (Or.inr (Or.inl rfl)))).2)
  have hbc_nov : ∀ R ∈ F, triHasArc D R e_bc → v ∉ triVerts D R := by
    intro R hRF hRbc hvR
    have hopp : oppArcAt D v R = e_bc := by
      rcases (triHasArc_iff_pivot v R e_bc).mp hRbc with h | h | h
      · exact (hb_ne_v ((congrArg (fun x : Arc D => x.1.1) h).trans (outArcAt_fst hvR))).elim
      · exact (hc_ne_v ((congrArg (fun x : Arc D => x.1.2) h).trans (inArcAt_snd hvR))).elim
      · exact h.symm
    exact hbc_nolabel R (Finset.mem_filter.mpr ⟨hRF, hvR⟩) hopp
  have hca_nov : ∀ R ∈ F, triHasArc D R e_ca → v ∉ triVerts D R := by
    intro R hRF hRca hvR
    have hopp : oppArcAt D v R = e_ca := by
      rcases (triHasArc_iff_pivot v R e_ca).mp hRca with h | h | h
      · exact (hc_ne_v ((congrArg (fun x : Arc D => x.1.1) h).trans (outArcAt_fst hvR))).elim
      · exact (ha_ne_v ((congrArg (fun x : Arc D => x.1.2) h).trans (inArcAt_snd hvR))).elim
      · exact h.symm
    exact hca_nolabel R (Finset.mem_filter.mpr ⟨hRF, hvR⟩) hopp
  by_cases hbc_safe : ∀ R ∈ F, R ≠ T → triHasArc D R e_bc → R ∈ coupledResidual D F M v
  · exact ⟨e_bc, hbc_in, hbc_safe, hbc_nolabel, hbc_nov⟩
  · by_cases hca_safe : ∀ R ∈ F, R ≠ T → triHasArc D R e_ca → R ∈ coupledResidual D F M v
    · exact ⟨e_ca, hca_in, hca_safe, hca_nolabel, hca_nov⟩
    · exfalso
      push Not at hbc_safe hca_safe
      obtain ⟨R₁, hR1F, hR1T, hR1bc, hR1not⟩ := hbc_safe
      obtain ⟨R₂, hR2F, hR2T, hR2ca, hR2not⟩ := hca_safe
      -- Failure on `e_bc` forces `D.adj v c`.
      have hvc : D.adj v c := by
        have hnv1 := hbc_nov R₁ hR1F hR1bc
        have hnd1 : ¬ Disjoint (triArcs D R₁) (M.image (oppArcAt D v)) := fun hd =>
          hR1not (Finset.mem_filter.mpr ⟨hR1F, hnv1, hd⟩)
        obtain ⟨f₁, hf1R, hf1B⟩ := Finset.not_disjoint_iff.mp hnd1
        obtain ⟨W₁, hW1M, rfl⟩ := Finset.mem_image.mp hf1B
        have hvW1 : v ∈ triVerts D W₁ := (Finset.mem_filter.mp (hMsub hW1M)).2
        obtain ⟨d₁, _, _, _, hcd1, hd1b, hR1arcs⟩ := dirTri_third_vertex hR1bc
        rcases (hR1arcs (oppArcAt D v W₁)).mp (mem_triArcs.mp hf1R) with h1 | h1 | h1
        · exact (hbc_nolabel W₁ (hMsub hW1M) (Subtype.ext h1)).elim
        · have hadj := (outArcAt D v W₁).2
          rw [outArcAt_fst hvW1, ← (oppArcAt_endpoints hvW1).1, h1] at hadj; exact hadj
        · -- `oppArcAt v W₁ = (d₁, b)` shares `inArcAt = (b, v)` with `U`, forcing `W₁ = U`, `d₁ = a`, `R₁ = T`!
          have hin_eq : inArcAt D v W₁ = inArcAt D v U := Subtype.ext (Prod.ext
            (by rw [← (oppArcAt_endpoints hvW1).2.1, h1]; exact hpU.2.1)
            ((inArcAt_snd hvW1).trans hinU_snd.symm))
          have hWU : W₁ = U := by
            by_contra hne
            exact (hMdist W₁ hW1M U hUM hne).2 hin_eq
          have hd1a : d₁ = a := by
            have heq : (d₁, b) = (a, b) := h1.symm.trans (by rw [hWU])
            exact (Prod.mk.inj heq).1
          exact (hR1T (dirTri_eq_of_triHasArc_iff fun x => by
            rw [hR1arcs x, hTarcs x, hd1a]
            constructor <;> rintro (h | h | h) <;> simp [h])).elim
      -- Failure on `e_ca` forces `D.adj c v`.
      have hcv : D.adj c v := by
        have hnv2 := hca_nov R₂ hR2F hR2ca
        have hnd2 : ¬ Disjoint (triArcs D R₂) (M.image (oppArcAt D v)) := fun hd =>
          hR2not (Finset.mem_filter.mpr ⟨hR2F, hnv2, hd⟩)
        obtain ⟨f₂, hf2R, hf2B⟩ := Finset.not_disjoint_iff.mp hnd2
        obtain ⟨W₂, hW2M, rfl⟩ := Finset.mem_image.mp hf2B
        have hvW2 : v ∈ triVerts D W₂ := (Finset.mem_filter.mp (hMsub hW2M)).2
        obtain ⟨d₂, _, _, _, had2, hd2c, hR2arcs⟩ := dirTri_third_vertex hR2ca
        rcases (hR2arcs (oppArcAt D v W₂)).mp (mem_triArcs.mp hf2R) with h2 | h2 | h2
        · exact (hca_nolabel W₂ (hMsub hW2M) (Subtype.ext h2)).elim
        · -- `oppArcAt v W₂ = (a, d₂)` shares `outArcAt = (v, a)` with `U`, forcing `W₂ = U`, `d₂ = b`, `R₂ = T`!
          have hout_eq : outArcAt D v W₂ = outArcAt D v U := Subtype.ext (Prod.ext
            ((outArcAt_fst hvW2).trans houtU_fst.symm)
            (by rw [← (oppArcAt_endpoints hvW2).1, h2]; exact hpU.1))
          have hWU : W₂ = U := by
            by_contra hne
            exact (hMdist W₂ hW2M U hUM hne).1 hout_eq
          have hd2b : d₂ = b := by
            have heq : (a, d₂) = (a, b) := h2.symm.trans (by rw [hWU])
            exact (Prod.mk.inj heq).2
          exact (hR2T (dirTri_eq_of_triHasArc_iff fun x => by
            rw [hR2arcs x, hTarcs x, hd2b]
            constructor <;> rintro (h | h | h) <;> simp [h])).elim
        · have hadj := (inArcAt D v W₂).2
          rw [inArcAt_snd hvW2, ← (oppArcAt_endpoints hvW2).2.1, h2] at hadj; exact hadj
      exact hOr v c hvc hcv

/-! ### 4.2 Exact 10-Entry Table (`c = 3024`) & Defect-vs-UsedArcs Bound (§4.2) -/

/-- Sort three natural numbers in nondecreasing order. -/
def sort3 (x y z : ℕ) : ℕ × ℕ × ℕ :=
  let a := min x (min y z)
  let c := max x (max y z)
  (a, x + y + z - a - c, c)

/-- Exact 10-entry Astra #127 §4.2 integer weight table (`c = 3024`) on sorted triples in `{1,2,3}³`. -/
def cap3TableSorted (a b c : ℕ) : ℕ :=
  match a, b, c with
  | 1, 1, 1 => 3024
  | 1, 1, 2 => 1512
  | 1, 1, 3 => 1008
  | 1, 2, 2 => 504
  | 1, 2, 3 => 280
  | 1, 3, 3 => 80
  | 2, 2, 2 => 138
  | 2, 2, 3 => 70
  | 2, 3, 3 => 30
  | 3, 3, 3 => 18
  | _, _, _ => 0

/-- Symmetric cap-3 integer weight `w(x, y, z)`. -/
def cap3W (x y z : ℕ) : ℕ :=
  let p := sort3 x y z
  cap3TableSorted p.1 p.2.1 p.2.2

/-- Minimum single-coordinate weight gain when lowering an arc multiplicity from `k` to `k - 1`. -/
def stepMin (k : ℕ) : ℕ :=
  if k = 2 then 50 else if k = 3 then 12 else 0

/-- Safe-side total credit `l(1) = 0`, `l(2) = 50`, `l(3) = 24`. -/
def safeCredit (k : ℕ) : ℕ := (k - 1) * stepMin k

/-- Free-label credit per pair of incident-arc multiplicities at the opposite vertex (`c = 3024`). -/
def freePairBonus (a b : ℕ) : ℕ :=
  if a = 2 ∧ b = 2 then 2016
  else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1344
  else 0

/-- Total free-label credit `G(x, y, z)` summed over the three vertices of a triangle. -/
def freeTripleBonus (x y z : ℕ) : ℕ :=
  (if x = 1 then freePairBonus y z else 0) +
  (if y = 1 then freePairBonus x z else 0) +
  (if z = 1 then freePairBonus x y else 0)

private lemma sort3_comm12 (x y z : ℕ) : sort3 x y z = sort3 y x z := by
  dsimp only [sort3]; congr 1
  · omega
  · congr 1 <;> omega

private lemma sort3_comm23 (x y z : ℕ) : sort3 x y z = sort3 x z y := by
  dsimp only [sort3]; congr 1
  · omega
  · congr 1 <;> omega

lemma cap3W_comm12 (x y z : ℕ) : cap3W x y z = cap3W y x z := by
  dsimp only [cap3W]; rw [sort3_comm12]

lemma cap3W_comm23 (x y z : ℕ) : cap3W x y z = cap3W x z y := by
  dsimp only [cap3W]; rw [sort3_comm23]

private lemma cap3W_mono_fin :
    ∀ a b c a' b' c' : Fin 3,
      a'.1 ≤ a.1 → b'.1 ≤ b.1 → c'.1 ≤ c.1 →
      cap3W (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤ cap3W (a'.1 + 1) (b'.1 + 1) (c'.1 + 1) := by
  decide

lemma cap3W_mono {x y z x' y' z' : ℕ}
    (hx1 : 1 ≤ x') (hxx : x' ≤ x) (hx3 : x ≤ 3)
    (hy1 : 1 ≤ y') (hyy : y' ≤ y) (hy3 : y ≤ 3)
    (hz1 : 1 ≤ z') (hzz : z' ≤ z) (hz3 : z ≤ 3) :
    cap3W x y z ≤ cap3W x' y' z' := by
  have h := cap3W_mono_fin ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩
    ⟨x' - 1, by omega⟩ ⟨y' - 1, by omega⟩ ⟨z' - 1, by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  simpa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, show z - 1 + 1 = z by omega,
    show x' - 1 + 1 = x' by omega, show y' - 1 + 1 = y' by omega, show z' - 1 + 1 = z' by omega] using h

private lemma cap3W_step1_fin :
    ∀ a b c : Fin 3, 1 ≤ a.1 →
      cap3W (a.1 + 1) (b.1 + 1) (c.1 + 1) + stepMin (a.1 + 1) ≤
        cap3W a.1 (b.1 + 1) (c.1 + 1) := by
  decide

lemma cap3W_step1 {x y z : ℕ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3)
    (hy1 : 1 ≤ y) (hy3 : y ≤ 3) (hz1 : 1 ≤ z) (hz3 : z ≤ 3) :
    cap3W x y z + stepMin x ≤ cap3W (x - 1) y z := by
  have h := cap3W_step1_fin ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩ (by dsimp; omega)
  simpa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, show z - 1 + 1 = z by omega] using h

lemma cap3W_step2 {x y z : ℕ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3)
    (hy2 : 2 ≤ y) (hy3 : y ≤ 3) (hz1 : 1 ≤ z) (hz3 : z ≤ 3) :
    cap3W x y z + stepMin y ≤ cap3W x (y - 1) z := by
  rw [cap3W_comm12 x y z, cap3W_comm12 x (y - 1) z]
  exact cap3W_step1 hy2 hy3 hx1 hx3 hz1 hz3

lemma cap3W_step3 {x y z : ℕ} (hx1 : 1 ≤ x) (hx3 : x ≤ 3)
    (hy1 : 1 ≤ y) (hy3 : y ≤ 3) (hz2 : 2 ≤ z) (hz3 : z ≤ 3) :
    cap3W x y z + stepMin z ≤ cap3W x y (z - 1) := by
  rw [cap3W_comm23 x y z, cap3W_comm23 x y (z - 1)]
  exact cap3W_step2 hx1 hx3 hz2 hz3 hy1 hy3

lemma cap3W_book_le {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    k * cap3W 1 1 k ≤ 3024 := by
  interval_cases k <;> decide

private lemma cap3W_wminus_ge_B_fin :
    ∀ a b c : Fin 3,
      (a.1 = 0 → 1 ≤ b.1 ∧ 1 ≤ c.1) →
      (b.1 = 0 → 1 ≤ a.1 ∧ 1 ≤ c.1) →
      (c.1 = 0 → 1 ≤ a.1 ∧ 1 ≤ b.1) →
      1 ≤ a.1 →
      min (safeCredit (b.1 + 1)) (safeCredit (c.1 + 1)) ≤ cap3W a.1 (b.1 + 1) (c.1 + 1) := by
  decide

lemma cap3W_wminus_ge_B {x y z : ℕ}
    (hx2 : 2 ≤ x) (hx3 : x ≤ 3) (hy1 : 1 ≤ y) (hy3 : y ≤ 3) (hz1 : 1 ≤ z) (hz3 : z ≤ 3)
    (hnb2 : y = 1 → 2 ≤ x ∧ 2 ≤ z) (hnb3 : z = 1 → 2 ≤ x ∧ 2 ≤ y) :
    min (safeCredit y) (safeCredit z) ≤ cap3W (x - 1) y z := by
  have h := cap3W_wminus_ge_B_fin ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩
    (fun ha => by dsimp at ha ⊢; omega)
    (fun hb => by dsimp at hb ⊢; have := hnb2 (by omega); omega)
    (fun hc => by dsimp at hc ⊢; have := hnb3 (by omega); omega)
    (by dsimp; omega)
  simpa [show y - 1 + 1 = y by omega, show z - 1 + 1 = z by omega] using h

private lemma cap3W_slack_nonneg_fin :
    ∀ a b c : Fin 3,
      (a.1 = 0 → 1 ≤ b.1 ∧ 1 ≤ c.1) →
      (b.1 = 0 → 1 ≤ a.1 ∧ 1 ≤ c.1) →
      (c.1 = 0 → 1 ≤ a.1 ∧ 1 ≤ b.1) →
      2 * ((a.1 + 1) + (b.1 + 1) + (c.1 + 1)) * cap3W (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤
        freeTripleBonus (a.1 + 1) (b.1 + 1) (c.1 + 1) +
        a.1 * (cap3W a.1 (b.1 + 1) (c.1 + 1) + min (safeCredit (b.1 + 1)) (safeCredit (c.1 + 1))) +
        b.1 * (cap3W (a.1 + 1) b.1 (c.1 + 1) + min (safeCredit (a.1 + 1)) (safeCredit (c.1 + 1))) +
        c.1 * (cap3W (a.1 + 1) (b.1 + 1) c.1 + min (safeCredit (a.1 + 1)) (safeCredit (b.1 + 1))) := by
  decide

lemma cap3W_slack_nonneg {x y z : ℕ}
    (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hy1 : 1 ≤ y) (hy3 : y ≤ 3) (hz1 : 1 ≤ z) (hz3 : z ≤ 3)
    (hnb1 : x = 1 → 2 ≤ y ∧ 2 ≤ z) (hnb2 : y = 1 → 2 ≤ x ∧ 2 ≤ z) (hnb3 : z = 1 → 2 ≤ x ∧ 2 ≤ y) :
    2 * (x + y + z) * cap3W x y z ≤
      freeTripleBonus x y z +
      (x - 1) * (cap3W (x - 1) y z + min (safeCredit y) (safeCredit z)) +
      (y - 1) * (cap3W x (y - 1) z + min (safeCredit x) (safeCredit z)) +
      (z - 1) * (cap3W x y (z - 1) + min (safeCredit x) (safeCredit y)) := by
  have h := cap3W_slack_nonneg_fin ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩
    (fun ha => by dsimp at ha ⊢; have := hnb1 (by omega); omega)
    (fun hb => by dsimp at hb ⊢; have := hnb2 (by omega); omega)
    (fun hc => by dsimp at hc ⊢; have := hnb3 (by omega); omega)
  simpa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, show z - 1 + 1 = z by omega] using h

private lemma cap3W_recip_fin :
    ∀ a b c : Fin 3,
      3 * (6 / (a.1 + 1) + 6 / (b.1 + 1) + 6 / (c.1 + 1)) ≤
        cap3W (a.1 + 1) (b.1 + 1) (c.1 + 1) := by
  decide

lemma cap3W_recip_ge {x y z : ℕ}
    (hx1 : 1 ≤ x) (hx3 : x ≤ 3) (hy1 : 1 ≤ y) (hy3 : y ≤ 3) (hz1 : 1 ≤ z) (hz3 : z ≤ 3) :
    3 * (6 / x + 6 / y + 6 / z) ≤ cap3W x y z := by
  have h := cap3W_recip_fin ⟨x - 1, by omega⟩ ⟨y - 1, by omega⟩ ⟨z - 1, by omega⟩
  simpa [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega, show z - 1 + 1 = z by omega] using h

/-- Telescoping coordinate-drop bound: lowering any subset of coordinates `{1, 2, 3}` strictly
gains at least the sum of `stepMin` on those coordinates. -/
lemma cap3W_safe_telescoping {x y z x' y' z' : ℕ}
    (hx1 : 1 ≤ x') (hxx : x' ≤ x) (hx3 : x ≤ 3)
    (hy1 : 1 ≤ y') (hyy : y' ≤ y) (hy3 : y ≤ 3)
    (hz1 : 1 ≤ z') (hzz : z' ≤ z) (hz3 : z ≤ 3)
    (s₁ s₂ s₃ : Bool)
    (hs1 : s₁ = true → x' < x) (hs2 : s₂ = true → y' < y) (hs3 : s₃ = true → z' < z) :
    cap3W x y z +
      (if s₁ then stepMin x else 0) +
      (if s₂ then stepMin y else 0) +
      (if s₃ then stepMin z else 0) ≤ cap3W x' y' z' := by
  let x1 := if s₁ then x - 1 else x
  let y1 := if s₂ then y - 1 else y
  let z1 := if s₃ then z - 1 else z
  have hx1_ge : 1 ≤ x1 := by dsimp only [x1]; split_ifs with h; have := hs1 h; omega; omega
  have hx1_le : x1 ≤ 3 := by dsimp only [x1]; split_ifs <;> omega
  have hx'_le : x' ≤ x1 := by dsimp only [x1]; split_ifs with h; have := hs1 h; omega; exact hxx
  have hy1_ge : 1 ≤ y1 := by dsimp only [y1]; split_ifs with h; have := hs2 h; omega; omega
  have hy1_le : y1 ≤ 3 := by dsimp only [y1]; split_ifs <;> omega
  have hy'_le : y' ≤ y1 := by dsimp only [y1]; split_ifs with h; have := hs2 h; omega; exact hyy
  have hz1_ge : 1 ≤ z1 := by dsimp only [z1]; split_ifs with h; have := hs3 h; omega; omega
  have hz1_le : z1 ≤ 3 := by dsimp only [z1]; split_ifs <;> omega
  have hz'_le : z' ≤ z1 := by dsimp only [z1]; split_ifs with h; have := hs3 h; omega; exact hzz
  have hst1 : cap3W x y z + (if s₁ then stepMin x else 0) ≤ cap3W x1 y z := by
    dsimp only [x1]; split_ifs with h
    · have := hs1 h; exact cap3W_step1 (by omega) hx3 (by omega) hy3 (by omega) hz3
    · simp
  have hst2 : cap3W x1 y z + (if s₂ then stepMin y else 0) ≤ cap3W x1 y1 z := by
    dsimp only [y1]; split_ifs with h
    · have := hs2 h; exact cap3W_step2 hx1_ge hx1_le (by omega) hy3 (by omega) hz3
    · simp
  have hst3 : cap3W x1 y1 z + (if s₃ then stepMin z else 0) ≤ cap3W x1 y1 z1 := by
    dsimp only [z1]; split_ifs with h
    · have := hs3 h; exact cap3W_step3 hx1_ge hx1_le hy1_ge hy1_le (by omega) hz3
    · simp
  have hfin : cap3W x1 y1 z1 ≤ cap3W x' y' z' :=
    cap3W_mono hx1 hx'_le hx1_le hy1 hy'_le hy1_le hz1 hz'_le hz1_le
  omega

/-- Cap-3 triangle weight `w(k(T))`. -/
noncomputable def triWeight (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) : ℕ :=
  cap3W (arcMult D F (triArc1 T)) (arcMult D F (triArc2 T)) (arcMult D F (triArc3 T))

/-- Weight of `T` after decrementing the multiplicity of arc `e` by `1`. -/
noncomputable def triWeightMinus (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) (e : Arc D) : ℕ :=
  if e = triArc1 T then cap3W (arcMult D F (triArc1 T) - 1) (arcMult D F (triArc2 T)) (arcMult D F (triArc3 T))
  else if e = triArc2 T then cap3W (arcMult D F (triArc1 T)) (arcMult D F (triArc2 T) - 1) (arcMult D F (triArc3 T))
  else cap3W (arcMult D F (triArc1 T)) (arcMult D F (triArc2 T)) (arcMult D F (triArc3 T) - 1)

/-- Minimum safe-side credit `B_e(T) = min_{a ∈ T \ {e}} l(k_a)`. -/
noncomputable def triMinSafeCredit (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) (e : Arc D) : ℕ :=
  if e = triArc1 T then min (safeCredit (arcMult D F (triArc2 T))) (safeCredit (arcMult D F (triArc3 T)))
  else if e = triArc2 T then min (safeCredit (arcMult D F (triArc1 T))) (safeCredit (arcMult D F (triArc3 T)))
  else min (safeCredit (arcMult D F (triArc1 T))) (safeCredit (arcMult D F (triArc2 T)))

/-- Rows outside `trisAt D F v` killed by an opposite label of matching `M` at vertex `v`. -/
noncomputable def deadViaLabel (D : Digraph V) (F M : Finset (DirTri D)) (v : V) : Finset (DirTri D) :=
  F.filter fun T => v ∉ triVerts D T ∧ ¬ Disjoint (triArcs D T) (M.image (oppArcAt D v))

/-- Unique direct-decrease arc of `T` at vertex `v` when `v ∈ dirPivotVerts D F T`. -/
noncomputable def directArcAt (D : Digraph V) (F : Finset (DirTri D)) (v : V) (T : DirTri D) : Arc D :=
  if h : ∃ U ∈ trisAt D F v, triHasArc D T (oppArcAt D v U)
  then oppArcAt D v (Classical.choose h)
  else triArc1 T

lemma directArcAt_eq {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} {v : V} {T U : DirTri D}
    (hU : U ∈ trisAt D F v) (hTopp : triHasArc D T (oppArcAt D v U)) :
    directArcAt D F v T = oppArcAt D v U := by
  have hex : ∃ W ∈ trisAt D F v, triHasArc D T (oppArcAt D v W) := ⟨U, hU, hTopp⟩
  have hspec := Classical.choose_spec hex
  have hEq : Classical.choose hex = U :=
    outside_label_unique hOr (Finset.mem_filter.mp hspec.1).2 (Finset.mem_filter.mp hU).2 hspec.2 hTopp
  simp only [directArcAt, hex, ↓reduceDIte, hEq]

/-- **Per-Residual Safe-Side + Direct-Decrease Sum Bound (Astra #127 §4.2):**
For a single pivot vertex `v` and link matching `M ⊆ trisAt D F v` with residual `F'`,
non-duplicate safe-side charging yields:
`∑ R ∈ F', (if v ∈ dirPivotVerts D F R then triWeightMinus D F R (directArcAt D F v R) else triWeight D F R) + ∑ T ∈ deadViaLabel D F M v, triMinSafeCredit D F T (directArcAt D F v T) ≤ ∑ R ∈ F', triWeight D F' R`. -/
private lemma capThree_single_residual_bound {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} {v : V}
    (hcap : MultCap D F 3)
    (hMsub : M ⊆ trisAt D F v)
    (hMdist : ∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁ ≠ t₂ →
      outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂) :
    let F' := coupledResidual D F M v
    (∑ R ∈ F', (if v ∈ dirPivotVerts D F R
        then triWeightMinus D F R (directArcAt D F v R)
        else triWeight D F R)) +
      (∑ T ∈ deadViaLabel D F M v, triMinSafeCredit D F T (directArcAt D F v T)) ≤
      ∑ R ∈ F', triWeight D F' R := by
  intro F'
  let Dead := deadViaLabel D F M v
  -- For every `T ∈ Dead`, choose a safe side using `orientation_forced_safe_side`.
  have hsafe_ex : ∀ T ∈ Dead,
      ∃ side ∈ (triArcs D T).erase (directArcAt D F v T),
        (∀ R ∈ F, R ≠ T → triHasArc D R side → R ∈ F') ∧
        (∀ W ∈ trisAt D F v, oppArcAt D v W ≠ side) ∧
        (∀ R ∈ F, triHasArc D R side → v ∉ triVerts D R) := by
    intro T hT
    obtain ⟨hTF, hvT, hnd⟩ := Finset.mem_filter.mp hT
    obtain ⟨e, heT, heB⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨U, hUM, rfl⟩ := Finset.mem_image.mp heB
    have hdir := directArcAt_eq hOr (hMsub hUM) (mem_triArcs.mp heT)
    rw [hdir]
    exact orientation_forced_safe_side hOr hMsub hMdist hTF hvT hUM (mem_triArcs.mp heT)
  let chosenSafe : DirTri D → Arc D := fun T =>
    if h : T ∈ Dead then Classical.choose (hsafe_ex T h) else triArc1 T
  have hchosen_spec : ∀ T ∈ Dead,
      chosenSafe T ∈ (triArcs D T).erase (directArcAt D F v T) ∧
      (∀ R ∈ F, R ≠ T → triHasArc D R (chosenSafe T) → R ∈ F') ∧
      (∀ W ∈ trisAt D F v, oppArcAt D v W ≠ chosenSafe T) ∧
      (∀ R ∈ F, triHasArc D R (chosenSafe T) → v ∉ triVerts D R) := fun T hT => by
    simp only [chosenSafe, hT, ↓reduceDIte]
    exact Classical.choose_spec (hsafe_ex T hT)
  -- No duplicate credit: `chosenSafe` is injective on `Dead`!
  have hchosen_inj : Set.InjOn chosenSafe Dead := by
    intro T₁ h1 T₂ h2 heq
    by_contra hne
    have hT2F : T₂ ∈ F := (Finset.mem_filter.mp h2).1
    have hT2a : triHasArc D T₂ (chosenSafe T₁) :=
      mem_triArcs.mp (Finset.mem_of_mem_erase (heq ▸ (hchosen_spec T₂ h2).1))
    have hT2_in : T₂ ∈ F' := (hchosen_spec T₁ h1).2.1 T₂ hT2F (Ne.symm hne) hT2a
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hT2_in).2.2
  let SafeSet : Finset (Arc D) := Dead.image chosenSafe
  -- Pointwise bound on every surviving `R ∈ F'`:
  have hper_R : ∀ R ∈ F',
      (if v ∈ dirPivotVerts D F R
        then triWeightMinus D F R (directArcAt D F v R)
        else triWeight D F R) +
      (∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a)) ≤
      triWeight D F' R := by
    intro R hR
    have hRF : R ∈ F := coupledResidual_subset D F M v hR
    have hvR : v ∉ triVerts D R := (Finset.mem_filter.mp hR).2.1
    have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne R
    have hk1_le : arcMult D F (triArc1 R) ≤ 3 := hcap _
    have hk2_le : arcMult D F (triArc2 R) ≤ 3 := hcap _
    have hk3_le : arcMult D F (triArc3 R) ≤ 3 := hcap _
    have hk1'_ge : 1 ≤ arcMult D F' (triArc1 R) := arcMult_pos_of_mem hR (triArc1_mem R)
    have hk2'_ge : 1 ≤ arcMult D F' (triArc2 R) := arcMult_pos_of_mem hR (triArc2_mem R)
    have hk3'_ge : 1 ≤ arcMult D F' (triArc3 R) := arcMult_pos_of_mem hR (triArc3_mem R)
    have hk1'_le : arcMult D F' (triArc1 R) ≤ arcMult D F (triArc1 R) := arcMult_mono (coupledResidual_subset D F M v) _
    have hk2'_le : arcMult D F' (triArc2 R) ≤ arcMult D F (triArc2 R) := arcMult_mono (coupledResidual_subset D F M v) _
    have hk3'_le : arcMult D F' (triArc3 R) ≤ arcMult D F (triArc3 R) := arcMult_mono (coupledResidual_subset D F M v) _
    -- Every `a ∈ SafeSet` strictly drops multiplicity in `F'` (since its dying witness `T ∈ Dead` left `F'`).
    have hsafe_lt : ∀ a ∈ SafeSet, arcMult D F' a < arcMult D F a := by
      intro a ha
      obtain ⟨T, hTD, rfl⟩ := Finset.mem_image.mp ha
      have hTF : T ∈ F := (Finset.mem_filter.mp hTD).1
      have hTa : triHasArc D T (chosenSafe T) := mem_triArcs.mp (Finset.mem_of_mem_erase (hchosen_spec T hTD).1)
      have hTnF' : T ∉ F' := fun h => (Finset.mem_filter.mp hTD).2.2 (Finset.mem_filter.mp h).2.2
      have hssub : F'.filter (fun X => triHasArc D X (chosenSafe T)) ⊂
          F.filter (fun X => triHasArc D X (chosenSafe T)) :=
        Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ (coupledResidual_subset D F M v), fun heq => by
            have hmem : T ∈ F'.filter (fun X => triHasArc D X (chosenSafe T)) :=
              heq ▸ Finset.mem_filter.mpr ⟨hTF, hTa⟩
            exact hTnF' (Finset.mem_filter.mp hmem).1⟩
      exact Finset.card_lt_card hssub
    -- Expand `∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a)` across the 3 canonical arcs of `R`.
    have hsum_safe : ∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a) =
        (if triArc1 R ∈ SafeSet then stepMin (arcMult D F (triArc1 R)) else 0) +
        (if triArc2 R ∈ SafeSet then stepMin (arcMult D F (triArc2 R)) else 0) +
        (if triArc3 R ∈ SafeSet then stepMin (arcMult D F (triArc3 R)) else 0) := by
      have hf : triArcs D R ∩ SafeSet = (triArcs D R).filter (fun a => a ∈ SafeSet) := by
        rw [Finset.filter_mem_eq_inter]
      rw [hf, Finset.sum_filter, triArcs_eq_triple R,
        Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
      omega
    rw [hsum_safe]
    by_cases hvD : v ∈ dirPivotVerts D F R
    · rw [ite_eq_left hvD]
      obtain ⟨U, hU_at, hRopp⟩ := (mem_dirPivotVerts_iff hvR).mp hvD
      have hdir_eq : directArcAt D F v R = oppArcAt D v U := directArcAt_eq hOr hU_at hRopp
      -- `oppArcAt D v U ∉ SafeSet` (a safe side can never be a label at `v`!)
      have hdir_not_safe : oppArcAt D v U ∉ SafeSet := by
        intro hm
        obtain ⟨T, hTD, heq⟩ := Finset.mem_image.mp hm
        exact (hchosen_spec T hTD).2.2.1 U hU_at heq.symm
      -- And `oppArcAt D v U` strictly drops multiplicity in `F'` (since `U ∈ trisAt D F v` left `F'`)!
      have hdir_lt : arcMult D F' (oppArcAt D v U) < arcMult D F (oppArcAt D v U) := by
        have hUF : U ∈ F := (Finset.mem_filter.mp hU_at).1
        have hvU : v ∈ triVerts D U := (Finset.mem_filter.mp hU_at).2
        have hUnF' : U ∉ F' := fun h => (Finset.mem_filter.mp h).2.1 hvU
        have hssub : F'.filter (fun X => triHasArc D X (oppArcAt D v U)) ⊂
            F.filter (fun X => triHasArc D X (oppArcAt D v U)) :=
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset_filter _ (coupledResidual_subset D F M v), fun heq => by
              have hmem : U ∈ F'.filter (fun X => triHasArc D X (oppArcAt D v U)) :=
                heq ▸ Finset.mem_filter.mpr ⟨hUF, oppArcAt_mem v U⟩
              exact hUnF' (Finset.mem_filter.mp hmem).1⟩
        exact Finset.card_lt_card hssub
      have hmem3 : oppArcAt D v U = triArc1 R ∨ oppArcAt D v U = triArc2 R ∨ oppArcAt D v U = triArc3 R := by
        have hm := mem_triArcs.mpr hRopp
        rw [triArcs_eq_triple R, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm
      rcases hmem3 with h1 | h2 | h3
      · have hnot1 : triArc1 R ∉ SafeSet := h1 ▸ hdir_not_safe
        have hlt1 : arcMult D F' (triArc1 R) < arcMult D F (triArc1 R) := h1 ▸ hdir_lt
        rw [hdir_eq, h1, ite_eq_right hnot1, zero_add]
        dsimp only [triWeightMinus, triWeight]
        rw [ite_eq_left rfl]
        have htel := cap3W_safe_telescoping
          hk1'_ge (by omega : arcMult D F' (triArc1 R) ≤ arcMult D F (triArc1 R) - 1) (by omega)
          hk2'_ge hk2'_le hk2_le hk3'_ge hk3'_le hk3_le
          false (decide (triArc2 R ∈ SafeSet)) (decide (triArc3 R ∈ SafeSet))
          (by simp)
          (fun hs => hsafe_lt _ (of_decide_eq_true hs))
          (fun hs => hsafe_lt _ (of_decide_eq_true hs))
        simpa [decide_eq_true_iff, add_assoc] using htel
      · have hnot2 : triArc2 R ∉ SafeSet := h2 ▸ hdir_not_safe
        have hlt2 : arcMult D F' (triArc2 R) < arcMult D F (triArc2 R) := h2 ▸ hdir_lt
        rw [hdir_eq, h2, ite_eq_right hnot2, add_zero]
        dsimp only [triWeightMinus, triWeight]
        rw [ite_eq_right h12.symm, ite_eq_left rfl]
        have htel := cap3W_safe_telescoping
          hk1'_ge hk1'_le hk1_le
          hk2'_ge (by omega : arcMult D F' (triArc2 R) ≤ arcMult D F (triArc2 R) - 1) (by omega)
          hk3'_ge hk3'_le hk3_le
          (decide (triArc1 R ∈ SafeSet)) false (decide (triArc3 R ∈ SafeSet))
          (fun hs => hsafe_lt _ (of_decide_eq_true hs))
          (by simp)
          (fun hs => hsafe_lt _ (of_decide_eq_true hs))
        simpa [decide_eq_true_iff, add_assoc] using htel
      · have hnot3 : triArc3 R ∉ SafeSet := h3 ▸ hdir_not_safe
        have hlt3 : arcMult D F' (triArc3 R) < arcMult D F (triArc3 R) := h3 ▸ hdir_lt
        rw [hdir_eq, h3, ite_eq_right hnot3, add_zero]
        dsimp only [triWeightMinus, triWeight]
        rw [ite_eq_right h13.symm, ite_eq_right h23.symm]
        have htel := cap3W_safe_telescoping
          hk1'_ge hk1'_le hk1_le hk2'_ge hk2'_le hk2_le
          hk3'_ge (by omega : arcMult D F' (triArc3 R) ≤ arcMult D F (triArc3 R) - 1) (by omega)
          (decide (triArc1 R ∈ SafeSet)) (decide (triArc2 R ∈ SafeSet)) false
          (fun hs => hsafe_lt _ (of_decide_eq_true hs))
          (fun hs => hsafe_lt _ (of_decide_eq_true hs))
          (by simp)
        simpa [decide_eq_true_iff, add_assoc] using htel
    · rw [ite_eq_right hvD]
      dsimp only [triWeight]
      have htel := cap3W_safe_telescoping
        hk1'_ge hk1'_le hk1_le hk2'_ge hk2'_le hk2_le hk3'_ge hk3'_le hk3_le
        (decide (triArc1 R ∈ SafeSet)) (decide (triArc2 R ∈ SafeSet)) (decide (triArc3 R ∈ SafeSet))
        (fun hs => hsafe_lt _ (of_decide_eq_true hs))
        (fun hs => hsafe_lt _ (of_decide_eq_true hs))
        (fun hs => hsafe_lt _ (of_decide_eq_true hs))
      simpa [decide_eq_true_iff, add_assoc] using htel
  -- Sum the safe-side credits over `R ∈ F'` and match to `T ∈ Dead`!
  have hsafe_sum : ∑ T ∈ Dead, triMinSafeCredit D F T (directArcAt D F v T) ≤
      ∑ R ∈ F', ∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a) := by
    have hswap_safe : ∑ R ∈ F', ∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a) =
        ∑ a ∈ SafeSet, (F'.filter fun R => triHasArc D R a).card * stepMin (arcMult D F a) := by
      calc ∑ R ∈ F', ∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a)
          = ∑ R ∈ F', ∑ a ∈ SafeSet, if triHasArc D R a then stepMin (arcMult D F a) else 0 := by
              refine Finset.sum_congr rfl fun R _ => ?_
              rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun a _ => by simp [mem_triArcs]
        _ = ∑ a ∈ SafeSet, ∑ R ∈ F', if triHasArc D R a then stepMin (arcMult D F a) else 0 :=
              Finset.sum_comm
        _ = ∑ a ∈ SafeSet, (F'.filter fun R => triHasArc D R a).card * stepMin (arcMult D F a) := by
              refine Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap_safe]
    dsimp only [SafeSet]
    rw [Finset.sum_image (fun T₁ h1 T₂ h2 heq => hchosen_inj h1 h2 heq)]
    refine Finset.sum_le_sum fun T hTD => ?_
    have hspecT := hchosen_spec T hTD
    have hTF : T ∈ F := (Finset.mem_filter.mp hTD).1
    have hTa : triHasArc D T (chosenSafe T) := mem_triArcs.mp (Finset.mem_of_mem_erase hspecT.1)
    have hsurv_sub : (F.filter fun R => triHasArc D R (chosenSafe T)).erase T ⊆
        F'.filter fun R => triHasArc D R (chosenSafe T) := by
      intro R hR
      obtain ⟨hRT, hRfilt⟩ := Finset.mem_erase.mp hR
      obtain ⟨hRF, hRa⟩ := Finset.mem_filter.mp hRfilt
      exact Finset.mem_filter.mpr ⟨hspecT.2.1 R hRF hRT hRa, hRa⟩
    have hcnt_ge : arcMult D F (chosenSafe T) - 1 ≤
        (F'.filter fun R => triHasArc D R (chosenSafe T)).card := by
      have h1 := Finset.card_le_card hsurv_sub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, hTa⟩)] at h1
      exact h1
    have hmin_le : triMinSafeCredit D F T (directArcAt D F v T) ≤ safeCredit (arcMult D F (chosenSafe T)) := by
      have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
      have ⟨hdir_ne, hmemT⟩ := Finset.mem_erase.mp hspecT.1
      rw [triArcs_eq_triple T, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmemT
      dsimp only [triMinSafeCredit]
      split_ifs with hd1 hd2
      · rcases hmemT with h | h | h
        · exact (hdir_ne (h.trans hd1.symm)).elim
        · rw [h]; exact min_le_left _ _
        · rw [h]; exact min_le_right _ _
      · rcases hmemT with h | h | h
        · rw [h]; exact min_le_left _ _
        · exact (hdir_ne (h.trans hd2.symm)).elim
        · rw [h]; exact min_le_right _ _
      · rcases hmemT with h | h | h
        · rw [h]; exact min_le_left _ _
        · rw [h]; exact min_le_right _ _
        · exfalso
          obtain ⟨_, hvT, hnd⟩ := Finset.mem_filter.mp hTD
          obtain ⟨e, heT, heB⟩ := Finset.not_disjoint_iff.mp hnd
          obtain ⟨U, hUM, rfl⟩ := Finset.mem_image.mp heB
          have hdeq := directArcAt_eq hOr (hMsub hUM) (mem_triArcs.mp heT)
          have hdm : directArcAt D F v T ∈ triArcs D T := hdeq ▸ heT
          rw [triArcs_eq_triple T, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hdm
          rcases hdm with he1 | he2 | he3
          · exact hd1 he1
          · exact hd2 he2
          · exact hdir_ne (h.trans he3.symm)
    calc triMinSafeCredit D F T (directArcAt D F v T)
        ≤ safeCredit (arcMult D F (chosenSafe T)) := hmin_le
      _ = (arcMult D F (chosenSafe T) - 1) * stepMin (arcMult D F (chosenSafe T)) := rfl
      _ ≤ (F'.filter fun R => triHasArc D R (chosenSafe T)).card * stepMin (arcMult D F (chosenSafe T)) :=
          Nat.mul_le_mul_right _ hcnt_ge
  calc (∑ R ∈ F', (if v ∈ dirPivotVerts D F R
          then triWeightMinus D F R (directArcAt D F v R)
          else triWeight D F R)) +
        (∑ T ∈ Dead, triMinSafeCredit D F T (directArcAt D F v T))
      ≤ (∑ R ∈ F', (if v ∈ dirPivotVerts D F R
          then triWeightMinus D F R (directArcAt D F v R)
          else triWeight D F R)) +
        (∑ R ∈ F', ∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a)) :=
          add_le_add le_rfl hsafe_sum
    _ = ∑ R ∈ F', ((if v ∈ dirPivotVerts D F R
          then triWeightMinus D F R (directArcAt D F v R)
          else triWeight D F R) +
          ∑ a ∈ triArcs D R ∩ SafeSet, stepMin (arcMult D F a)) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ R ∈ F', triWeight D F' R := Finset.sum_le_sum hper_R

/-- Cap-3 weight-sum bound (`3024 * σ(F) ≥ ∑ T ∈ F, w(k(T))`, Astra #127 §4.2). -/
theorem capThree_weight_sum_le_defect {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    (∑ T ∈ F, (triWeight D F T : ℤ)) ≤ 3024 * tuzaDefect D F := by
  let Dval : Finset (DirTri D) → ℤ := fun H => 3024 * tuzaDefect D H
  let Phi : Finset (DirTri D) → ℤ := fun H =>
    if MultCap D H 3 then ∑ T ∈ H, (triWeight D H T : ℤ) else 0
  suffices h : Phi F ≤ Dval F by
    simpa only [Phi, hcap, ↓reduceIte, Dval] using h
  refine averaged_pair_descent (ι := V) Dval Phi (by simp [Dval, Phi, MultCap]) ?_ F
  intro H hHne
  by_cases hHcap : MultCap D H 3
  · by_cases hbook : HasBookRow D H
    · left
      obtain ⟨T₀, hT₀, e₁, e₂, e₃, harcs, hm1, hm2⟩ := hbook
      let Book := H.filter fun T => triHasArc D T e₃
      let H' := H \ Book
      have ⟨hH'_lt, _, _, hdef⟩ := book_reduction_defect_drop hT₀ harcs hm1 hm2
      have hH'cap : MultCap D H' 3 := multCap_subset Finset.sdiff_subset hHcap
      refine ⟨H', hH'_lt, ?_⟩
      simp only [Phi, hHcap, hH'cap, ↓reduceIte, Dval]
      set k := arcMult D H e₃
      have hk1 : 1 ≤ k := arcMult_pos_of_mem hT₀ (mem_triArcs.mp (harcs ▸ by simp))
      have hk3 : k ≤ 3 := hHcap e₃
      have hBook_sub : Book ⊆ H := Finset.filter_subset _ _
      have hsplit : (∑ T ∈ H, (triWeight D H T : ℤ)) =
          (∑ T ∈ Book, (triWeight D H T : ℤ)) + ∑ T ∈ H', (triWeight D H T : ℤ) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBook_sub]
      have hsurv : ∑ T ∈ H', (triWeight D H T : ℤ) ≤ ∑ T ∈ H', (triWeight D H' T : ℤ) := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTH : T ∈ H := Finset.sdiff_subset hT
        have hle : triWeight D H T ≤ triWeight D H' T :=
          cap3W_mono (arcMult_pos_of_mem hT (triArc1_mem T)) (arcMult_mono Finset.sdiff_subset _) (hHcap _)
            (arcMult_pos_of_mem hT (triArc2_mem T)) (arcMult_mono Finset.sdiff_subset _) (hHcap _)
            (arcMult_pos_of_mem hT (triArc3_mem T)) (arcMult_mono Finset.sdiff_subset _) (hHcap _)
        exact_mod_cast hle
      have hdel : ∑ T ∈ Book, (triWeight D H T : ℤ) ≤ 3024 := by
        have hper : ∀ T ∈ Book, triWeight D H T ≤ cap3W 1 1 k := fun T hT => by
          obtain ⟨hTH, hTe3⟩ := Finset.mem_filter.mp hT
          have hmem3 : e₃ = triArc1 T ∨ e₃ = triArc2 T ∨ e₃ = triArc3 T := by
            have hm := mem_triArcs.mpr hTe3
            rw [triArcs_eq_triple T, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
            exact hm
          dsimp only [triWeight]
          rcases hmem3 with h1 | h2 | h3
          · rw [← h1, cap3W_comm12, cap3W_comm23]
            exact cap3W_mono le_rfl (arcMult_pos_of_mem hTH (triArc2_mem T)) (hHcap _)
              le_rfl (arcMult_pos_of_mem hTH (triArc3_mem T)) (hHcap _) hk1 le_rfl hk3
          · rw [← h2, cap3W_comm23]
            exact cap3W_mono le_rfl (arcMult_pos_of_mem hTH (triArc1_mem T)) (hHcap _)
              le_rfl (arcMult_pos_of_mem hTH (triArc3_mem T)) (hHcap _) hk1 le_rfl hk3
          · rw [← h3]
            exact cap3W_mono le_rfl (arcMult_pos_of_mem hTH (triArc1_mem T)) (hHcap _)
              le_rfl (arcMult_pos_of_mem hTH (triArc2_mem T)) (hHcap _) hk1 le_rfl hk3
        have hnat : ∑ T ∈ Book, triWeight D H T ≤ 3024 := by
          calc ∑ T ∈ Book, triWeight D H T
              ≤ ∑ _T ∈ Book, cap3W 1 1 k := Finset.sum_le_sum hper
            _ = k * cap3W 1 1 k := by rw [Finset.sum_const, smul_eq_mul]; rfl
            _ ≤ 3024 := cap3W_book_le hk1 hk3
        exact_mod_cast hnat
      have hdef' : tuzaDefect D H' + 1 ≤ tuzaDefect D H := hdef
      omega
    · right
      let I := supportedVerts D H
      have hIne : I.Nonempty := supportedVerts_nonempty hHne
      let M₁sub (v : V) := Classical.choose (coupled_vertex_pivot_duality D H v)
      let M₂sub (v : V) := Classical.choose (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
      let M₁of (v : V) : Finset (DirTri D) := (M₁sub v).image Subtype.val
      let M₂of (v : V) : Finset (DirTri D) := (M₂sub v).image Subtype.val
      let F₁ (v : V) : Finset (DirTri D) := coupledResidual D H (M₁of v) v
      let F₂ (v : V) : Finset (DirTri D) := coupledResidual D H (M₂of v) v
      let g₁ (v : V) : ℕ := ((M₁of v).filter fun t => arcMult D H (oppArcAt D v t) = 1).card
      let g₂ (v : V) : ℕ := ((M₂of v).filter fun t => arcMult D H (oppArcAt D v t) = 1).card
      let gain (v : V) : ℤ := 3024 * ((g₁ v : ℤ) + (g₂ v : ℤ))
      refine ⟨I, F₁, F₂, gain, hIne,
        fun v hv => ⟨coupledResidual_card_lt D H _ hv, coupledResidual_card_lt D H _ hv⟩, ?_, ?_⟩
      · intro v _
        have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
        have hdef := hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        dsimp only [Dval, gain, F₁, F₂, g₁, g₂, M₁of, M₂of, M₁sub, M₂sub]; omega
      · -- Unfold `Phi` using `MultCap D (Fᵢ v) 3`.
        have hF1cap : ∀ v, MultCap D (F₁ v) 3 := fun v => multCap_subset (coupledResidual_subset D H _ v) hHcap
        have hF2cap : ∀ v, MultCap D (F₂ v) 3 := fun v => multCap_subset (coupledResidual_subset D H _ v) hHcap
        simp only [Phi, hHcap, hF1cap, hF2cap, ↓reduceIte]
        -- Step 1: Bound `∑ v ∈ I, gain v` from below by `∑ T ∈ H, freeTripleBonus ...` using `subcubic_free_edge_credit`!
        have hgain_v : ∀ v ∈ I,
            ∑ T ∈ trisAt D H v,
              (if arcMult D H (oppArcAt D v T) = 1
               then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
               else 0) ≤ 3024 * (g₁ v + g₂ v) := by
          intro v _
          have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
          have hopt := hspec.1
          have hg1_eq := hspec.2.2.2.2.2.1
          have hg2_eq := hspec.2.2.2.2.2.2.1
          let B := {t : DirTri D // t ∈ trisAt D H v}
          let freeSub : Finset B := Finset.univ.filter fun t => arcMult D H (oppArcAt D v t.1) = 1
          have hsubL : ∀ u : Arc D, (Finset.univ.filter fun e : B => outArcAt D v e.1 = u).card ≤ 3 := by
            intro u; rw [link_left_deg_eq_arcMult]; split_ifs; exact hHcap u; exact Nat.zero_le _
          have hsubR : ∀ u : Arc D, (Finset.univ.filter fun e : B => inArcAt D v e.1 = u).card ≤ 3 := by
            intro u; rw [link_right_deg_eq_arcMult]; split_ifs; exact hHcap u; exact Nat.zero_le _
          have hfree_deg : ∀ t ∈ freeSub,
              2 ≤ (Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v t.1).card ∧
              2 ≤ (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v t.1).card := by
            intro t ht
            have hT_at := t.2
            have hTH : t.1 ∈ H := (Finset.mem_filter.mp hT_at).1
            have hvT : v ∈ triVerts D t.1 := (Finset.mem_filter.mp hT_at).2
            have hm_opp : arcMult D H (oppArcAt D v t.1) = 1 := (Finset.mem_filter.mp ht).2
            rw [link_left_deg_eq_arcMult, ite_eq_left (outArcAt_fst hvT),
              link_right_deg_eq_arcMult, ite_eq_left (inArcAt_snd hvT)]
            have hnb := no_bookRow_mult_ge_two hbook hTH
            dsimp only [outArcAt, inArcAt, oppArcAt] at hm_opp ⊢
            split_ifs at hm_opp ⊢
            · exact ⟨(hnb.2.1 hm_opp).1, (hnb.2.1 hm_opp).2⟩
            · exact ⟨(hnb.2.2 hm_opp).2, (hnb.2.2 hm_opp).1⟩
            · exact ⟨(hnb.1 hm_opp).2, (hnb.1 hm_opp).1⟩
          have hcred := subcubic_free_edge_credit (fun t : B => outArcAt D v t.1)
            (fun t : B => inArcAt D v t.1) freeSub (M₁sub v) (M₂sub v) hopt hsubL hsubR hfree_deg
          have hscale : 2016 * (freeSub.filter fun e =>
                (Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 2 ∧
                (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 2).card +
              1344 * (freeSub.filter fun e =>
                ((Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 2 ∧
                 (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 3) ∨
                ((Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 3 ∧
                 (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 2)).card ≤
              3024 * (g₁ v + g₂ v) := by
            have h1 : g₁ v = (M₁sub v ∩ freeSub).card := hg1_eq
            have h2 : g₂ v = (M₂sub v ∩ freeSub).card := hg2_eq
            dsimp only at hcred
            omega
          -- Identify the LHS sum over `trisAt D H v` with `2016 * n22 + 1344 * n23`!
          have hlhs_eq : ∑ T ∈ trisAt D H v,
              (if arcMult D H (oppArcAt D v T) = 1
               then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
               else 0) =
              2016 * (freeSub.filter fun e =>
                (Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 2 ∧
                (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 2).card +
              1344 * (freeSub.filter fun e =>
                ((Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 2 ∧
                 (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 3) ∨
                ((Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 3 ∧
                 (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 2)).card := by
            let F22 := freeSub.filter fun e =>
              (Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 2 ∧
              (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 2
            let F23 := freeSub.filter fun e =>
              ((Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 2 ∧
               (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 3) ∨
              ((Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v e.1).card = 3 ∧
               (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v e.1).card = 2)
            calc ∑ T ∈ trisAt D H v,
                  (if arcMult D H (oppArcAt D v T) = 1
                   then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
                   else 0)
                = ∑ t : B,
                    (if arcMult D H (oppArcAt D v t.1) = 1
                     then freePairBonus (arcMult D H (outArcAt D v t.1)) (arcMult D H (inArcAt D v t.1))
                     else 0) := (Finset.sum_coe_sort (trisAt D H v) _).symm
              _ = ∑ t ∈ freeSub,
                    freePairBonus (arcMult D H (outArcAt D v t.1)) (arcMult D H (inArcAt D v t.1)) := by
                    rw [← Finset.sum_filter]
              _ = ∑ t ∈ freeSub, ((if t ∈ F22 then 2016 else 0) + (if t ∈ F23 then 1344 else 0)) := by
                    refine Finset.sum_congr rfl fun t ht => ?_
                    have hvT : v ∈ triVerts D t.1 := (Finset.mem_filter.mp t.2).2
                    have hL_eq : (Finset.univ.filter fun f : B => outArcAt D v f.1 = outArcAt D v t.1).card =
                        arcMult D H (outArcAt D v t.1) := by
                      rw [link_left_deg_eq_arcMult, ite_eq_left (outArcAt_fst hvT)]
                    have hR_eq : (Finset.univ.filter fun f : B => inArcAt D v f.1 = inArcAt D v t.1).card =
                        arcMult D H (inArcAt D v t.1) := by
                      rw [link_right_deg_eq_arcMult, ite_eq_left (inArcAt_snd hvT)]
                    dsimp only [freePairBonus, F22, F23]
                    simp only [Finset.mem_filter, ht, true_and, hL_eq, hR_eq]
                    split_ifs <;> omega
              _ = (∑ t ∈ freeSub, if t ∈ F22 then 2016 else 0) +
                  (∑ t ∈ freeSub, if t ∈ F23 then 1344 else 0) := Finset.sum_add_distrib
              _ = 2016 * F22.card + 1344 * F23.card := by
                    rw [← Finset.sum_filter, ← Finset.sum_filter,
                      Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
                      Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                      Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
                      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
                    ring
          omega
        have hgain_sum : ∑ T ∈ H, (freeTripleBonus (arcMult D H (triArc1 T))
              (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) ≤ ∑ v ∈ I, gain v := by
          have hnat : ∑ T ∈ H, freeTripleBonus (arcMult D H (triArc1 T))
                (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) ≤
              ∑ v ∈ I, 3024 * (g₁ v + g₂ v) := by
            have hswap_g : ∑ T ∈ H, freeTripleBonus (arcMult D H (triArc1 T))
                  (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) =
                ∑ v ∈ I, ∑ T ∈ trisAt D H v,
                  (if arcMult D H (oppArcAt D v T) = 1
                   then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
                   else 0) := by
              calc ∑ T ∈ H, freeTripleBonus (arcMult D H (triArc1 T))
                      (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T))
                  = ∑ T ∈ H, ∑ v ∈ triVerts D T,
                      (if arcMult D H (oppArcAt D v T) = 1
                       then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
                       else 0) := by
                        refine Finset.sum_congr rfl fun T _ => ?_
                        have ⟨h12, h23, h31⟩ := dirTri_verts_ne T
                        dsimp only [triVerts]
                        rw [Finset.sum_insert (by simp [h12, h31.symm]),
                          Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
                        have hfp_comm : ∀ a b, freePairBonus a b = freePairBonus b a := fun a b => by
                          dsimp only [freePairBonus]; split_ifs <;> omega
                        have hc1 : freePairBonus (arcMult D H ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩)
                            (arcMult D H ⟨(T.1.1, T.1.2.1), T.2.1⟩) =
                            freePairBonus (arcMult D H ⟨(T.1.1, T.1.2.1), T.2.1⟩)
                              (arcMult D H ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩) := hfp_comm _ _
                        have hc2 : freePairBonus (arcMult D H ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩)
                            (arcMult D H ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩) =
                            freePairBonus (arcMult D H ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩)
                              (arcMult D H ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩) := hfp_comm _ _
                        have hfp1 : ∀ a, freePairBonus 1 a = 0 := fun a => by
                          dsimp only [freePairBonus]; split_ifs <;> omega
                        have hfp2 : ∀ a, freePairBonus a 1 = 0 := fun a => by
                          dsimp only [freePairBonus]; split_ifs <;> omega
                        by_cases hm1 : arcMult D H ⟨(T.1.1, T.1.2.1), T.2.1⟩ = 1 <;>
                        by_cases hm2 : arcMult D H ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩ = 1 <;>
                        by_cases hm3 : arcMult D H ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩ = 1 <;>
                        simp only [outArcAt, inArcAt, oppArcAt, freeTripleBonus, triArc1, triArc2, triArc3,
                          h12.symm, h31, h23.symm, hm1, hm2, hm3, ↓reduceIte, hc1, hc2, hfp1, hfp2] <;> omega
                _ = ∑ T ∈ H, ∑ v ∈ I, if v ∈ triVerts D T then
                      (if arcMult D H (oppArcAt D v T) = 1
                       then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
                       else 0) else 0 := by
                        refine Finset.sum_congr rfl fun T hTH => ?_
                        symm
                        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                          Finset.inter_eq_right.mpr (show triVerts D T ⊆ I from
                            fun v hv => Finset.mem_biUnion.mpr ⟨T, hTH, hv⟩)]
                _ = ∑ v ∈ I, ∑ T ∈ H, if v ∈ triVerts D T then
                      (if arcMult D H (oppArcAt D v T) = 1
                       then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
                       else 0) else 0 := Finset.sum_comm
                _ = ∑ v ∈ I, ∑ T ∈ trisAt D H v,
                      (if arcMult D H (oppArcAt D v T) = 1
                       then freePairBonus (arcMult D H (outArcAt D v T)) (arcMult D H (inArcAt D v T))
                       else 0) := by
                        refine Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter]; rfl
            rw [hswap_g]
            exact Finset.sum_le_sum hgain_v
          have hcast : (∑ T ∈ H, (freeTripleBonus (arcMult D H (triArc1 T))
                (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)) ≤
              ∑ v ∈ I, ((3024 * (g₁ v + g₂ v) : ℕ) : ℤ) := by exact_mod_cast hnat
          refine hcast.trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_))
          dsimp only [gain]; push_cast; ring
        -- Step 2: Apply `capThree_single_residual_bound` to both `F₁ v` and `F₂ v` for every `v ∈ I`,
        -- then swap the sum over `v ∈ I` and `T ∈ H`!
        have hres_v : ∀ v ∈ I,
            (∑ T ∈ H,
              ((if T ∈ F₁ v then
                  ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                else 0) +
               (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
               (if T ∈ F₂ v then
                  ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                else 0) +
               (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0))) ≤
            (∑ T ∈ F₁ v, (triWeight D (F₁ v) T : ℤ)) + (∑ T ∈ F₂ v, (triWeight D (F₂ v) T : ℤ)) := by
          intro v _
          have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
          have hb1 := capThree_single_residual_bound hOr hHcap hspec.2.1 hspec.2.2.2.2.2.2.2.2.1
          have hb2 := capThree_single_residual_bound hOr hHcap hspec.2.2.1 hspec.2.2.2.2.2.2.2.2.2.1
          have hfilt_eq : ∀ (S : Finset (DirTri D)) (f : DirTri D → ℤ), S ⊆ H →
              ∑ T ∈ H, (if T ∈ S then f T else 0) = ∑ T ∈ S, f T := fun S f hsub => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
          simp only [Finset.sum_add_distrib]
          rw [hfilt_eq (F₁ v) _ (coupledResidual_subset D H _ v),
            hfilt_eq (deadViaLabel D H (M₁of v) v) _ (Finset.filter_subset _ _),
            hfilt_eq (F₂ v) _ (coupledResidual_subset D H _ v),
            hfilt_eq (deadViaLabel D H (M₂of v) v) _ (Finset.filter_subset _ _)]
          have h1Z : (∑ R ∈ F₁ v, ((if v ∈ dirPivotVerts D H R then triWeightMinus D H R (directArcAt D H v R) else triWeight D H R) : ℤ)) +
              (∑ T ∈ deadViaLabel D H (M₁of v) v, (triMinSafeCredit D H T (directArcAt D H v T) : ℤ)) ≤
              ∑ R ∈ F₁ v, (triWeight D (F₁ v) R : ℤ) := by exact_mod_cast hb1
          have h2Z : (∑ R ∈ F₂ v, ((if v ∈ dirPivotVerts D H R then triWeightMinus D H R (directArcAt D H v R) else triWeight D H R) : ℤ)) +
              (∑ T ∈ deadViaLabel D H (M₂of v) v, (triMinSafeCredit D H T (directArcAt D H v T) : ℤ)) ≤
              ∑ R ∈ F₂ v, (triWeight D (F₂ v) R : ℤ) := by exact_mod_cast hb2
          linarith
        -- Step 3: For each `T ∈ H`, lower-bound its total sum across all `v ∈ I` using the 7 table slacks!
        have hper_T : ∀ T ∈ H,
            -(freeTripleBonus (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) ≤
            ∑ v ∈ I,
              (((if T ∈ F₁ v then
                  ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                else 0) +
               (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
               (if T ∈ F₂ v then
                  ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                else 0) +
               (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0)) -
               ((triWeight D H T : ℤ) + (triWeight D H T : ℤ))) := by
          intro T hTH
          let VT := triVerts D T
          let DP := dirPivotVerts D H T
          have hVT_sub : VT ⊆ I := fun v hv => Finset.mem_biUnion.mpr ⟨T, hTH, hv⟩
          have hDP_sub : DP ⊆ I := dirPivotVerts_subset_supported T
          have hdisj_VD : Disjoint VT DP := (dirPivotVerts_disjoint_triVerts T).symm
          have hnb := no_bookRow_mult_ge_two hbook hTH
          have hk1_ge := arcMult_pos_of_mem hTH (triArc1_mem T)
          have hk2_ge := arcMult_pos_of_mem hTH (triArc2_mem T)
          have hk3_ge := arcMult_pos_of_mem hTH (triArc3_mem T)
          have hk1_le := hHcap (triArc1 T)
          have hk2_le := hHcap (triArc2 T)
          have hk3_le := hHcap (triArc3 T)
          have hterm_v : ∀ v ∈ I,
              (if v ∈ VT then -2 * (triWeight D H T : ℤ)
               else if v ∈ DP then
                 (triWeightMinus D H T (directArcAt D H v T) : ℤ) +
                 (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) - 2 * (triWeight D H T : ℤ)
               else 0) ≤
              (((if T ∈ F₁ v then
                  ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                else 0) +
               (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
               (if T ∈ F₂ v then
                  ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                else 0) +
               (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0)) -
               ((triWeight D H T : ℤ) + (triWeight D H T : ℤ))) := by
            intro v _
            have hspec := Classical.choose_spec (Classical.choose_spec (coupled_vertex_pivot_duality D H v))
            have hM1_sub : M₁of v ⊆ trisAt D H v := hspec.2.1
            have hM2_sub : M₂of v ⊆ trisAt D H v := hspec.2.2.1
            have hinter : ∀ t ∈ M₁of v ∩ M₂of v, arcMult D H (oppArcAt D v t) = 1 :=
              hspec.2.2.2.2.2.2.2.1
            by_cases hvT : v ∈ VT
            · rw [ite_eq_left hvT]
              have hnF1 : T ∉ F₁ v := fun h => (Finset.mem_filter.mp h).2.1 hvT
              have hnF2 : T ∉ F₂ v := fun h => (Finset.mem_filter.mp h).2.1 hvT
              have hnD1 : T ∉ deadViaLabel D H (M₁of v) v := fun h => (Finset.mem_filter.mp h).2.1 hvT
              have hnD2 : T ∉ deadViaLabel D H (M₂of v) v := fun h => (Finset.mem_filter.mp h).2.1 hvT
              simp only [hnF1, hnF2, hnD1, hnD2, ↓reduceIte]; omega
            · rw [ite_eq_right hvT]
              by_cases hvD : v ∈ DP
              · rw [ite_eq_left hvD]
                obtain ⟨U, hU_at, hTopp⟩ := (mem_dirPivotVerts_iff hvT).mp hvD
                obtain ⟨hUH, hvU⟩ := Finset.mem_filter.mp hU_at
                have hUT : U ≠ T := fun h => hvT (by dsimp only [VT]; rw [← h]; exact hvU)
                have hdir_eq : directArcAt D H v T = oppArcAt D v U := directArcAt_eq hOr hU_at hTopp
                have hmult_ge2 : 2 ≤ arcMult D H (oppArcAt D v U) := by
                  have hsub2 : ({T, U} : Finset (DirTri D)) ⊆
                      H.filter fun R => triHasArc D R (oppArcAt D v U) := by
                    intro x hx
                    rcases Finset.mem_insert.mp hx with rfl | hx2
                    · exact Finset.mem_filter.mpr ⟨hTH, hTopp⟩
                    · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_filter.mpr ⟨hUH, oppArcAt_mem v U⟩
                  calc 2 = ({T, U} : Finset (DirTri D)).card := (Finset.card_pair hUT.symm).symm
                    _ ≤ arcMult D H (oppArcAt D v U) := Finset.card_le_card hsub2
                -- Check `triMinSafeCredit ≤ triWeightMinus` (needed when `U` is in neither `M₁` nor `M₂`).
                have hB_le_wm : triMinSafeCredit D H T (directArcAt D H v T) ≤
                    triWeightMinus D H T (directArcAt D H v T) := by
                  have hmem3 : directArcAt D H v T = triArc1 T ∨ directArcAt D H v T = triArc2 T ∨
                      directArcAt D H v T = triArc3 T := by
                    have hm : directArcAt D H v T ∈ triArcs D T := hdir_eq ▸ mem_triArcs.mpr hTopp
                    rw [triArcs_eq_triple T, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
                    exact hm
                  have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
                  dsimp only [triMinSafeCredit, triWeightMinus]
                  rcases hmem3 with h1 | h2 | h3
                  · rw [ite_eq_left h1, ite_eq_left h1]
                    have hm1 : 2 ≤ arcMult D H (triArc1 T) := by rw [← h1, hdir_eq]; exact hmult_ge2
                    exact cap3W_wminus_ge_B hm1 hk1_le hk2_ge hk2_le hk3_ge hk3_le hnb.2.1 hnb.2.2
                  · rw [ite_eq_right (h2 ▸ h12.symm), ite_eq_left h2, ite_eq_right (h2 ▸ h12.symm), ite_eq_left h2]
                    have hm2 : 2 ≤ arcMult D H (triArc2 T) := by rw [← h2, hdir_eq]; exact hmult_ge2
                    rw [cap3W_comm12]
                    exact cap3W_wminus_ge_B hm2 hk2_le hk1_ge hk1_le hk3_ge hk3_le hnb.1 (fun h => (hnb.2.2 h).symm)
                  · rw [ite_eq_right (h3 ▸ h13.symm), ite_eq_right (h3 ▸ h23.symm),
                      ite_eq_right (h3 ▸ h13.symm), ite_eq_right (h3 ▸ h23.symm)]
                    have hm3 : 2 ≤ arcMult D H (triArc3 T) := by rw [← h3, hdir_eq]; exact hmult_ge2
                    rw [cap3W_comm23, cap3W_comm12]
                    exact cap3W_wminus_ge_B hm3 hk3_le hk1_ge hk1_le hk2_ge hk2_le
                      (fun h => (hnb.1 h).symm) (fun h => (hnb.2.1 h).symm)
                -- Exact membership equivalence: `T ∈ deadViaLabel M ↔ U ∈ M`, and `T ∈ F_i ↔ U ∉ M_i`!
                have hvT' : v ∉ triVerts D T := hvT
                have hvD' : v ∈ dirPivotVerts D H T := hvD
                have hmem_equiv : ∀ (M : Finset (DirTri D)), M ⊆ trisAt D H v →
                    (T ∈ coupledResidual D H M v ↔ U ∉ M) ∧ (T ∈ deadViaLabel D H M v ↔ U ∈ M) := by
                  intro M hMsub
                  have hnd_iff : ¬ Disjoint (triArcs D T) (M.image (oppArcAt D v)) ↔ U ∈ M := by
                    constructor
                    · intro hnd
                      obtain ⟨e, heT, heB⟩ := Finset.not_disjoint_iff.mp hnd
                      obtain ⟨W, hWM, rfl⟩ := Finset.mem_image.mp heB
                      have hWU := outside_label_unique hOr (Finset.mem_filter.mp (hMsub hWM)).2 hvU
                        (mem_triArcs.mp heT) hTopp
                      exact hWU ▸ hWM
                    · intro hUM
                      exact Finset.not_disjoint_iff.mpr
                        ⟨oppArcAt D v U, mem_triArcs.mpr hTopp, Finset.mem_image_of_mem _ hUM⟩
                  exact ⟨by simp [coupledResidual, hTH, hvT', ← hnd_iff],
                    by simp [deadViaLabel, hTH, hvT', hnd_iff]⟩
                have ⟨hF1_iff, hD1_iff⟩ := hmem_equiv (M₁of v) hM1_sub
                have ⟨hF2_iff, hD2_iff⟩ := hmem_equiv (M₂of v) hM2_sub
                have hnot_both : U ∉ M₁of v ∨ U ∉ M₂of v := by
                  by_contra hboth; push Not at hboth
                  have := hinter U (Finset.mem_inter.mpr hboth)
                  omega
                by_cases hU1 : U ∈ M₁of v
                · have hU2 : U ∉ M₂of v := hnot_both.resolve_left (not_not.mpr hU1)
                  have h1n : T ∉ F₁ v := fun h => hF1_iff.mp h hU1
                  have h1d : T ∈ deadViaLabel D H (M₁of v) v := hD1_iff.mpr hU1
                  have h2y : T ∈ F₂ v := hF2_iff.mpr hU2
                  have h2n : T ∉ deadViaLabel D H (M₂of v) v := fun h => hU2 (hD2_iff.mp h)
                  simp only [h1n, h1d, h2y, h2n, hvD', ↓reduceIte]; omega
                · by_cases hU2 : U ∈ M₂of v
                  · have h1y : T ∈ F₁ v := hF1_iff.mpr hU1
                    have h1n : T ∉ deadViaLabel D H (M₁of v) v := fun h => hU1 (hD1_iff.mp h)
                    have h2n : T ∉ F₂ v := fun h => hF2_iff.mp h hU2
                    have h2d : T ∈ deadViaLabel D H (M₂of v) v := hD2_iff.mpr hU2
                    simp only [h1y, h1n, h2n, h2d, hvD', ↓reduceIte]; omega
                  · have h1y : T ∈ F₁ v := hF1_iff.mpr hU1
                    have h1n : T ∉ deadViaLabel D H (M₁of v) v := fun h => hU1 (hD1_iff.mp h)
                    have h2y : T ∈ F₂ v := hF2_iff.mpr hU2
                    have h2n : T ∉ deadViaLabel D H (M₂of v) v := fun h => hU2 (hD2_iff.mp h)
                    simp only [h1y, h1n, h2y, h2n, hvD', ↓reduceIte]; omega
              · rw [ite_eq_right hvD]
                have hvD' : v ∉ dirPivotVerts D H T := hvD
                have hT_in_of : ∀ (M : Finset (DirTri D)), M ⊆ trisAt D H v →
                    T ∈ coupledResidual D H M v ∧ T ∉ deadViaLabel D H M v := by
                  intro M hMsub
                  have hdisj : Disjoint (triArcs D T) (M.image (oppArcAt D v)) :=
                    Finset.disjoint_left.mpr fun e heT heB => by
                      obtain ⟨W, hWM, rfl⟩ := Finset.mem_image.mp heB
                      exact hvD ((mem_dirPivotVerts_iff hvT).mpr ⟨W, hMsub hWM, mem_triArcs.mp heT⟩)
                  exact ⟨Finset.mem_filter.mpr ⟨hTH, hvT, hdisj⟩,
                    fun h => (Finset.mem_filter.mp h).2.2 hdisj⟩
                have h1y : T ∈ F₁ v := (hT_in_of (M₁of v) hM1_sub).1
                have h1n : T ∉ deadViaLabel D H (M₁of v) v := (hT_in_of (M₁of v) hM1_sub).2
                have h2y : T ∈ F₂ v := (hT_in_of (M₂of v) hM2_sub).1
                have h2n : T ∉ deadViaLabel D H (M₂of v) v := (hT_in_of (M₂of v) hM2_sub).2
                simp only [h1y, h1n, h2y, h2n, hvD', ↓reduceIte]; omega
          -- Evaluate the lower-bound sum over `v ∈ I` using `dirPivotPairs` bijection + `cap3W_slack_nonneg`!
          have hsum_dp : ∑ v ∈ DP,
              ((triWeightMinus D H T (directArcAt D H v T) : ℤ) +
               (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) - 2 * (triWeight D H T : ℤ)) =
              ∑ e ∈ triArcs D T, ((arcMult D H e - 1 : ℕ) : ℤ) *
                ((triWeightMinus D H T e : ℤ) + (triMinSafeCredit D H T e : ℤ) - 2 * (triWeight D H T : ℤ)) := by
            dsimp only [DP, dirPivotVerts]
            rw [Finset.sum_image (fun p₁ h1 p₂ h2 heq => dirPivotVert_injOn hOr H T h1 h2 heq)]
            have hbi : dirPivotPairs D H T =
                (triArcs D T).biUnion fun e => ((H.filter fun U => triHasArc D U e).erase T).image fun U => (e, U) := by
              ext ⟨e, U⟩
              simp only [dirPivotPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
                Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
              constructor
              · rintro ⟨⟨heT, hUF⟩, hUT, hUe⟩
                exact ⟨e, heT, U, ⟨hUT, hUF, hUe⟩, rfl, rfl⟩
              · rintro ⟨e', he'T, U', ⟨hUT, hUF, hUe⟩, rfl, rfl⟩
                exact ⟨⟨he'T, hUF⟩, hUT, hUe⟩
            rw [hbi, Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun e he => ?_
              rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
              have hconst : ∀ U ∈ (H.filter fun U => triHasArc D U e).erase T,
                  directArcAt D H (dirPivotVert (e, U)) T = e := fun U hU => by
                obtain ⟨_, hUfilt⟩ := Finset.mem_erase.mp hU
                obtain ⟨hUH, hUe⟩ := Finset.mem_filter.mp hUfilt
                have ⟨hvU, hopp⟩ := thirdVertOfArc_spec hUe
                dsimp only [dirPivotVert]
                rw [directArcAt_eq hOr (Finset.mem_filter.mpr ⟨hUH, hvU⟩) (hopp.symm ▸ mem_triArcs.mp he), hopp]
              rw [Finset.sum_congr rfl fun U hU => by rw [hconst U hU],
                Finset.sum_const, nsmul_eq_mul,
                Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTH, mem_triArcs.mp he⟩)]
              rfl
            · intro e₁ _ e₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p h1 h2
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
              exact hne (Prod.mk.inj heq).1.symm
          have hpart : ∑ v ∈ I,
              (if v ∈ VT then -2 * (triWeight D H T : ℤ)
               else if v ∈ DP then
                 (triWeightMinus D H T (directArcAt D H v T) : ℤ) +
                 (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) - 2 * (triWeight D H T : ℤ)
               else 0) =
              (∑ _v ∈ VT, -2 * (triWeight D H T : ℤ)) +
              (∑ v ∈ DP,
                ((triWeightMinus D H T (directArcAt D H v T) : ℤ) +
                 (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) - 2 * (triWeight D H T : ℤ))) := by
            have hsub_u : VT ∪ DP ⊆ I := Finset.union_subset hVT_sub hDP_sub
            rw [← Finset.sum_subset hsub_u (fun v _ hnot => by
              have h1 : v ∉ VT := fun h' => hnot (Finset.mem_union_left _ h')
              have h2 : v ∉ DP := fun h' => hnot (Finset.mem_union_right _ h')
              simp [h1, h2])]
            rw [Finset.sum_union hdisj_VD]
            congr 1
            · exact Finset.sum_congr rfl fun v hv => by simp [hv]
            · exact Finset.sum_congr rfl fun v hv => by
                have hnot : v ∉ VT := Finset.disjoint_right.mp hdisj_VD hv
                simp [hnot, hv]
          have hslack := cap3W_slack_nonneg hk1_ge hk1_le hk2_ge hk2_le hk3_ge hk3_le
            hnb.1 hnb.2.1 hnb.2.2
          have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
          have hexpand : (∑ _v ∈ VT, -2 * (triWeight D H T : ℤ)) +
              (∑ e ∈ triArcs D T, ((arcMult D H e - 1 : ℕ) : ℤ) *
                ((triWeightMinus D H T e : ℤ) + (triMinSafeCredit D H T e : ℤ) - 2 * (triWeight D H T : ℤ))) ≥
              -(freeTripleBonus (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, triVerts_card T, triArcs_eq_triple T,
              Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
            dsimp only [triWeight, triWeightMinus, triMinSafeCredit]
            simp only [h12.symm, h13.symm, h23.symm, ↓reduceIte, Nat.cast_ofNat]
            have hslackZ : (2 * (arcMult D H (triArc1 T) + arcMult D H (triArc2 T) + arcMult D H (triArc3 T)) *
                cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) ≤
                (freeTripleBonus (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) +
                ((arcMult D H (triArc1 T) - 1 : ℕ) : ℤ) *
                  ((cap3W (arcMult D H (triArc1 T) - 1) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) +
                   (min (safeCredit (arcMult D H (triArc2 T))) (safeCredit (arcMult D H (triArc3 T))) : ℤ)) +
                ((arcMult D H (triArc2 T) - 1 : ℕ) : ℤ) *
                  ((cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T) - 1) (arcMult D H (triArc3 T)) : ℤ) +
                   (min (safeCredit (arcMult D H (triArc1 T))) (safeCredit (arcMult D H (triArc3 T))) : ℤ)) +
                ((arcMult D H (triArc3 T) - 1 : ℕ) : ℤ) *
                  ((cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T) - 1) : ℤ) +
                   (min (safeCredit (arcMult D H (triArc1 T))) (safeCredit (arcMult D H (triArc2 T))) : ℤ)) := by
              exact_mod_cast hslack
            have hs1 : ((arcMult D H (triArc1 T) - 1 : ℕ) : ℤ) = (arcMult D H (triArc1 T) : ℤ) - 1 := by omega
            have hs2 : ((arcMult D H (triArc2 T) - 1 : ℕ) : ℤ) = (arcMult D H (triArc2 T) : ℤ) - 1 := by omega
            have hs3 : ((arcMult D H (triArc3 T) - 1 : ℕ) : ℤ) = (arcMult D H (triArc3 T) : ℤ) - 1 := by omega
            simp only [Nat.cast_min, hs1, hs2, hs3] at hslackZ ⊢
            linarith [show 3 * (-2 * (cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)) +
                (((arcMult D H (triArc1 T) : ℤ) - 1) *
                    ((cap3W (arcMult D H (triArc1 T) - 1) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) +
                      min (safeCredit (arcMult D H (triArc2 T)) : ℤ) (safeCredit (arcMult D H (triArc3 T)) : ℤ) -
                      2 * (cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)) +
                  (((arcMult D H (triArc2 T) : ℤ) - 1) *
                      ((cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T) - 1) (arcMult D H (triArc3 T)) : ℤ) +
                        min (safeCredit (arcMult D H (triArc1 T)) : ℤ) (safeCredit (arcMult D H (triArc3 T)) : ℤ) -
                        2 * (cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)) +
                    ((arcMult D H (triArc3 T) : ℤ) - 1) *
                      ((cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T) - 1) : ℤ) +
                        min (safeCredit (arcMult D H (triArc1 T)) : ℤ) (safeCredit (arcMult D H (triArc2 T)) : ℤ) -
                        2 * (cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)))) =
                (((arcMult D H (triArc1 T) : ℤ) - 1) *
                    ((cap3W (arcMult D H (triArc1 T) - 1) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) +
                      min (safeCredit (arcMult D H (triArc2 T)) : ℤ) (safeCredit (arcMult D H (triArc3 T)) : ℤ)) +
                  ((arcMult D H (triArc2 T) : ℤ) - 1) *
                    ((cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T) - 1) (arcMult D H (triArc3 T)) : ℤ) +
                      min (safeCredit (arcMult D H (triArc1 T)) : ℤ) (safeCredit (arcMult D H (triArc3 T)) : ℤ)) +
                  ((arcMult D H (triArc3 T) : ℤ) - 1) *
                    ((cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T) - 1) : ℤ) +
                      min (safeCredit (arcMult D H (triArc1 T)) : ℤ) (safeCredit (arcMult D H (triArc2 T)) : ℤ))) -
                2 * ((arcMult D H (triArc1 T) : ℤ) + (arcMult D H (triArc2 T) : ℤ) + (arcMult D H (triArc3 T) : ℤ)) *
                  (cap3W (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ) by ring]
          calc -(freeTripleBonus (arcMult D H (triArc1 T)) (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)
              ≤ (∑ _v ∈ VT, -2 * (triWeight D H T : ℤ)) +
                (∑ e ∈ triArcs D T, ((arcMult D H e - 1 : ℕ) : ℤ) *
                  ((triWeightMinus D H T e : ℤ) + (triMinSafeCredit D H T e : ℤ) - 2 * (triWeight D H T : ℤ))) :=
                hexpand
            _ = ∑ v ∈ I,
                  (if v ∈ VT then -2 * (triWeight D H T : ℤ)
                   else if v ∈ DP then
                     (triWeightMinus D H T (directArcAt D H v T) : ℤ) +
                     (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) - 2 * (triWeight D H T : ℤ)
                   else 0) := by rw [hpart, hsum_dp]
            _ ≤ _ := Finset.sum_le_sum hterm_v
        -- Combine Steps 1, 2, 3!
        have hsum_all : (0 : ℤ) ≤ ∑ v ∈ I, (gain v +
            (∑ T ∈ F₁ v, (triWeight D (F₁ v) T : ℤ)) +
            (∑ T ∈ F₂ v, (triWeight D (F₂ v) T : ℤ)) -
            ((∑ T ∈ H, (triWeight D H T : ℤ)) + (∑ T ∈ H, (triWeight D H T : ℤ)))) := by
          have h1 : (0 : ℤ) ≤ (∑ T ∈ H, (freeTripleBonus (arcMult D H (triArc1 T))
                (arcMult D H (triArc2 T)) (arcMult D H (triArc3 T)) : ℤ)) +
              ∑ T ∈ H, ∑ v ∈ I,
                (((if T ∈ F₁ v then
                    ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                  else 0) +
                 (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
                 (if T ∈ F₂ v then
                    ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                  else 0) +
                 (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0)) -
                 ((triWeight D H T : ℤ) + (triWeight D H T : ℤ))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_nonneg fun T hTH => ?_
            linarith [hper_T T hTH]
          have h2 : ∑ v ∈ I,
              ((∑ T ∈ H,
                ((if T ∈ F₁ v then
                    ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                  else 0) +
                 (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
                 (if T ∈ F₂ v then
                    ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                  else 0) +
                 (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0))) -
                ((∑ T ∈ H, (triWeight D H T : ℤ)) + (∑ T ∈ H, (triWeight D H T : ℤ)))) ≤
              ∑ v ∈ I,
                ((∑ T ∈ F₁ v, (triWeight D (F₁ v) T : ℤ)) + (∑ T ∈ F₂ v, (triWeight D (F₂ v) T : ℤ)) -
                 ((∑ T ∈ H, (triWeight D H T : ℤ)) + (∑ T ∈ H, (triWeight D H T : ℤ)))) :=
            Finset.sum_le_sum fun v hv => sub_le_sub_right (hres_v v hv) _
          have hswap2 : ∑ T ∈ H, ∑ v ∈ I,
                (((if T ∈ F₁ v then
                    ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                  else 0) +
                 (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
                 (if T ∈ F₂ v then
                    ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                  else 0) +
                 (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0)) -
                 ((triWeight D H T : ℤ) + (triWeight D H T : ℤ))) =
              ∑ v ∈ I,
                ((∑ T ∈ H,
                  ((if T ∈ F₁ v then
                      ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                    else 0) +
                   (if T ∈ deadViaLabel D H (M₁of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0) +
                   (if T ∈ F₂ v then
                      ((if v ∈ dirPivotVerts D H T then triWeightMinus D H T (directArcAt D H v T) else triWeight D H T) : ℤ)
                    else 0) +
                   (if T ∈ deadViaLabel D H (M₂of v) v then (triMinSafeCredit D H T (directArcAt D H v T) : ℤ) else 0))) -
                  ((∑ T ∈ H, (triWeight D H T : ℤ)) + (∑ T ∈ H, (triWeight D H T : ℤ)))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => by
              rw [Finset.sum_sub_distrib]; congr 1; exact Finset.sum_add_distrib
          have hadd_dist : ∑ v ∈ I, (gain v +
              (∑ T ∈ F₁ v, (triWeight D (F₁ v) T : ℤ)) +
              (∑ T ∈ F₂ v, (triWeight D (F₂ v) T : ℤ)) -
              ((∑ T ∈ H, (triWeight D H T : ℤ)) + (∑ T ∈ H, (triWeight D H T : ℤ)))) =
              (∑ v ∈ I, gain v) +
              ∑ v ∈ I, ((∑ T ∈ F₁ v, (triWeight D (F₁ v) T : ℤ)) + (∑ T ∈ F₂ v, (triWeight D (F₂ v) T : ℤ)) -
                ((∑ T ∈ H, (triWeight D H T : ℤ)) + (∑ T ∈ H, (triWeight D H T : ℤ)))) := by
            rw [← Finset.sum_add_distrib (s := I)]
            refine Finset.sum_congr rfl fun v _ => by ring
          rw [hadd_dist]
          linarith [hgain_sum, h1, h2, hswap2]
        exact hsum_all
  · -- Impossible branch `¬ MultCap D H 3`: `Phi H = 0 ≤ 3024 * tuzaDefect D H`, handled via empty child!
    left
    refine ⟨∅, Finset.card_pos.mpr hHne, ?_⟩
    simp only [Phi, hHcap, ↓reduceIte, Dval, tuzaDefect_empty, mul_zero, sub_zero]
    have hnn := tuzaDefect_nonneg D H
    have h0 : MultCap D (∅ : Finset (DirTri D)) 3 := by intro e; simp
    simp only [h0, ↓reduceIte, Finset.sum_empty, sub_self]
    omega

/-- **Theorem (Astra #127 §4.2, Eq. (10a) — Defect vs. Used Arcs at Cap 3):**
For every finite oriented graph `D` and selected family `F` with `MultCap D F 3`,
`((usedArcs D F).card : ℤ) ≤ 168 * tuzaDefect D F`. -/
theorem oriented_multLeThree_defect_ge_usedArcs {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    ((usedArcs D F).card : ℤ) ≤ 168 * tuzaDefect D F := by
  have hwt := capThree_weight_sum_le_defect hOr hcap
  have hrecip_nat : 18 * (usedArcs D F).card ≤ ∑ T ∈ F, triWeight D F T := by
    have hdouble : 6 * (usedArcs D F).card =
        ∑ T ∈ F, ∑ e ∈ triArcs D T, (6 / arcMult D F e) := by
      calc 6 * (usedArcs D F).card
          = ∑ e ∈ usedArcs D F, 6 := by simp [mul_comm]
        _ = ∑ e ∈ usedArcs D F, arcMult D F e * (6 / arcMult D F e) := by
              refine Finset.sum_congr rfl fun e he => ?_
              obtain ⟨T, hTF, heT⟩ := Finset.mem_biUnion.mp he
              have hm1 := arcMult_pos_of_mem hTF (mem_triArcs.mp heT)
              have hm3 : arcMult D F e ≤ 3 := hcap e
              interval_cases (arcMult D F e) <;> decide
        _ = ∑ e ∈ usedArcs D F, ∑ T ∈ F, if triHasArc D T e then 6 / arcMult D F e else 0 := by
              refine Finset.sum_congr rfl fun e _ => by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        _ = ∑ T ∈ F, ∑ e ∈ usedArcs D F, if triHasArc D T e then 6 / arcMult D F e else 0 :=
              Finset.sum_comm
        _ = ∑ T ∈ F, ∑ e ∈ triArcs D T, (6 / arcMult D F e) := by
              refine Finset.sum_congr rfl fun T hTF => ?_
              rw [← Finset.sum_filter]
              congr 1; ext e
              simp only [Finset.mem_filter, mem_triArcs]
              exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr h⟩, h⟩⟩
    calc 18 * (usedArcs D F).card
        = 3 * (6 * (usedArcs D F).card) := by ring
      _ = ∑ T ∈ F, 3 * ∑ e ∈ triArcs D T, (6 / arcMult D F e) := by rw [hdouble, Finset.mul_sum]
      _ ≤ ∑ T ∈ F, triWeight D F T := by
            refine Finset.sum_le_sum fun T hTF => ?_
            have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
            rw [triArcs_eq_triple T, Finset.sum_insert (by simp [h12, h13]),
              Finset.sum_insert (by simp [h23]), Finset.sum_singleton]
            have h1 := cap3W_recip_ge (arcMult_pos_of_mem hTF (triArc1_mem T)) (hcap _)
              (arcMult_pos_of_mem hTF (triArc2_mem T)) (hcap _)
              (arcMult_pos_of_mem hTF (triArc3_mem T)) (hcap _)
            dsimp only [triWeight]
            omega
  have hrecipZ : 18 * ((usedArcs D F).card : ℤ) ≤ ∑ T ∈ F, (triWeight D F T : ℤ) := by
    exact_mod_cast hrecip_nat
  omega

/-! ### 4.3 Support Cover via Staton's Theorem (§4.3, `7τ ≤ 3m`) -/

/-- Exactly half of all linear orders `σ : V ≃ Fin |V|` satisfy `σ y < σ x` (for `y ≠ x`). -/
private lemma card_equiv_lt {y x : V} (hne : y ≠ x) :
    2 * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) => σ y < σ x).card =
      Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let n := Fintype.card V
  let A := Finset.univ.filter fun σ : V ≃ Fin n => σ y < σ x
  let B := Finset.univ.filter fun σ : V ≃ Fin n => σ x < σ y
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun σ h1 h2 =>
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : A ∪ B = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, A, B, Finset.mem_filter, true_and]
    rcases lt_trichotomy (σ y) (σ x) with h | h | h
    · exact Or.inl h
    · exact (hne (σ.injective h)).elim
    · exact Or.inr h
  have heq_card : A.card = B.card := by
    refine Finset.card_bij (fun σ _ => (Equiv.swap y x).trans σ)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using (Finset.mem_filter.mp hσ).2⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.ext fun v => by
        have := Equiv.congr_fun h (Equiv.swap y x v)
        simpa using this)
      (fun τ hτ => ⟨(Equiv.swap y x).trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using (Finset.mem_filter.mp hτ).2⟩,
        by ext v; simp⟩)
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at htot
  dsimp only [A, n] at htot heq_card
  omega

/-- Exact consecutive-pair probability in a uniform linear order: for any finite subset `S ⊆ V`
and distinct `y, x ∈ S`, exactly `|V|! / |S|` linear orders `σ : V ≃ Fin |V|` place `y`
immediately before `x` among all elements of `S`. -/
private lemma card_equiv_consec_pair {S : Finset V} {y x : V}
    (hy : y ∈ S) (hx : x ∈ S) (hne : y ≠ x) :
    S.card * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      σ y < σ x ∧ ∀ w ∈ S, ¬ (σ y < σ w ∧ σ w < σ x)).card =
      Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let n := Fintype.card V
  have hS_ge2 : 2 ≤ S.card := by
    have hsub : ({y, x} : Finset V) ⊆ S := Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hx)
    calc 2 = ({y, x} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let MaxOf (z : V) : Finset (V ≃ Fin n) :=
    Finset.univ.filter fun σ => ∀ w ∈ S, σ w ≤ σ z
  let SuccOf (a : V) : Finset (V ≃ Fin n) :=
    Finset.univ.filter fun σ => σ y < σ a ∧ ∀ w ∈ S, ¬ (σ y < σ w ∧ σ w < σ a)
  -- Step 1: `MaxOf z` (`z ∈ S`) partition `univ` and all have equal cardinality, so `|S| * |MaxOf y| = n!`.
  have hmax_disj : Set.PairwiseDisjoint (S : Set V) MaxOf := by
    intro z₁ _ z₂ _ hz
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have hle1 := (Finset.mem_filter.mp h1).2 z₂ (by assumption)
    have hle2 := (Finset.mem_filter.mp h2).2 z₁ (by assumption)
    exact hz (σ.injective (le_antisymm hle2 hle1))
  have hmax_cover : S.biUnion MaxOf = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, MaxOf, Finset.mem_filter, true_and]
    obtain ⟨z, hzS, hzmax⟩ := Finset.exists_max_image S σ ⟨y, hy⟩
    exact ⟨z, hzS, hzmax⟩
  have hmax_eq : ∀ z ∈ S, (MaxOf z).card = (MaxOf y).card := fun z hz => by
    refine Finset.card_bij (fun σ _ => (Equiv.swap y z).trans σ)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
        have hswap_mem : Equiv.swap y z w ∈ S := by
          by_cases h1 : w = y
          · subst h1; simpa using hz
          · by_cases h2 : w = z
            · subst h2; simpa using hy
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hw
        simpa [Equiv.swap_apply_left] using (Finset.mem_filter.mp hσ).2 (Equiv.swap y z w) hswap_mem⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.ext fun v => by
        have := Equiv.congr_fun h (Equiv.swap y z v); simpa using this)
      (fun τ hτ => ⟨(Equiv.swap y z).trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
        have hswap_mem : Equiv.swap y z w ∈ S := by
          by_cases h1 : w = y
          · subst h1; simpa using hz
          · by_cases h2 : w = z
            · subst h2; simpa using hy
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hw
        simpa [Equiv.swap_apply_right] using (Finset.mem_filter.mp hτ).2 (Equiv.swap y z w) hswap_mem⟩,
        by ext v; simp⟩)
  have hmax_tot : S.card * (MaxOf y).card = Fintype.card (V ≃ Fin n) := by
    calc S.card * (MaxOf y).card
        = ∑ _z ∈ S, (MaxOf y).card := by simp
      _ = ∑ z ∈ S, (MaxOf z).card := Finset.sum_congr rfl fun z hz => (hmax_eq z hz).symm
      _ = (S.biUnion MaxOf).card := (Finset.card_biUnion hmax_disj).symm
      _ = Fintype.card (V ≃ Fin n) := by rw [hmax_cover, Finset.card_univ]
  -- Step 2: `MaxOf y` and `SuccOf a` (`a ∈ S.erase y`) partition `univ`!
  have hsucc_disj : Set.PairwiseDisjoint (S.erase y : Set V) SuccOf := by
    intro a₁ h1 a₂ h2 hne_a
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ hs1 hs2
    obtain ⟨hlt1, hno1⟩ := (Finset.mem_filter.mp hs1).2
    obtain ⟨hlt2, hno2⟩ := (Finset.mem_filter.mp hs2).2
    rcases lt_trichotomy (σ a₁) (σ a₂) with hlt | heq | hlt
    · exact hno2 a₁ (Finset.mem_of_mem_erase h1) ⟨hlt1, hlt⟩
    · exact hne_a (σ.injective heq)
    · exact hno1 a₂ (Finset.mem_of_mem_erase h2) ⟨hlt2, hlt⟩
  have hdisj_ms : Disjoint (MaxOf y) ((S.erase y).biUnion SuccOf) := by
    rw [Finset.disjoint_left]
    intro σ hM hS'
    obtain ⟨a, ha, hSa⟩ := Finset.mem_biUnion.mp hS'
    have hle := (Finset.mem_filter.mp hM).2 a (Finset.mem_of_mem_erase ha)
    have hlt := (Finset.mem_filter.mp hSa).2.1
    exact not_lt_of_ge hle hlt
  have hms_cover : MaxOf y ∪ (S.erase y).biUnion SuccOf = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true, MaxOf, SuccOf,
      Finset.mem_filter, true_and]
    by_cases hM : ∀ w ∈ S, σ w ≤ σ y
    · exact Or.inl hM
    · right
      push Not at hM
      let Above := S.filter fun w => σ y < σ w
      obtain ⟨w₀, hw₀S, hw₀lt⟩ := hM
      obtain ⟨a, haA, hamin⟩ := Finset.exists_min_image Above σ ⟨w₀, Finset.mem_filter.mpr ⟨hw₀S, hw₀lt⟩⟩
      obtain ⟨haS, halt⟩ := Finset.mem_filter.mp haA
      have hay : a ≠ y := fun h => lt_irrefl _ (h ▸ halt)
      refine ⟨a, Finset.mem_erase.mpr ⟨hay, haS⟩, halt, fun w hwS ⟨hyw, hwa⟩ => ?_⟩
      exact not_lt_of_ge (hamin w (Finset.mem_filter.mpr ⟨hwS, hyw⟩)) hwa
  -- Step 3: For every `a ∈ S.erase y`, `(SuccOf a).card = (SuccOf x).card` via `Equiv.swap a x`!
  have hsucc_eq : ∀ a ∈ S.erase y, (SuccOf a).card = (SuccOf x).card := fun a ha => by
    obtain ⟨hay, haS⟩ := Finset.mem_erase.mp ha
    have hxy : x ≠ y := hne.symm
    have hfix_y : Equiv.swap a x y = y := Equiv.swap_apply_of_ne_of_ne hay.symm hxy.symm
    have hswap_S : ∀ w ∈ S, Equiv.swap a x w ∈ S := fun w hw => by
      by_cases h1 : w = a
      · subst h1; simpa using hx
      · by_cases h2 : w = x
        · subst h2; simpa using haS
        · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hw
    refine Finset.card_bij (fun σ _ => (Equiv.swap a x).trans σ)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hlt, hno⟩ := (Finset.mem_filter.mp hσ).2
        refine ⟨by simpa [hfix_y, Equiv.swap_apply_right] using hlt, fun w hw => ?_⟩
        simpa [hfix_y, Equiv.swap_apply_right] using hno (Equiv.swap a x w) (hswap_S w hw)⟩)
      (fun σ₁ _ σ₂ _ h => Equiv.ext fun v => by
        have := Equiv.congr_fun h (Equiv.swap a x v); simpa using this)
      (fun τ hτ => ⟨(Equiv.swap a x).trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨hlt, hno⟩ := (Finset.mem_filter.mp hτ).2
        refine ⟨by simpa [hfix_y, Equiv.swap_apply_left] using hlt, fun w hw => ?_⟩
        simpa [hfix_y, Equiv.swap_apply_left] using hno (Equiv.swap a x w) (hswap_S w hw)⟩,
        by ext v; simp⟩)
  have hms_tot : (MaxOf y).card + (S.card - 1) * (SuccOf x).card = Fintype.card (V ≃ Fin n) := by
    have h1 := Finset.card_union_of_disjoint hdisj_ms
    rw [hms_cover, Finset.card_univ, Finset.card_biUnion hsucc_disj] at h1
    have h2 : ∑ a ∈ S.erase y, (SuccOf a).card = (S.card - 1) * (SuccOf x).card := by
      rw [Finset.sum_congr rfl hsucc_eq, Finset.sum_const, Finset.card_erase_of_mem hy, smul_eq_mul]
    rw [← h2]; exact h1.symm
  -- Cancel `(S.card - 1) ≥ 1`!
  have hEq : (SuccOf x).card = (MaxOf y).card := by
    have h1 : (S.card - 1) * (SuccOf x).card = (S.card - 1) * (MaxOf y).card := by
      have : S.card * (MaxOf y).card = (MaxOf y).card + (S.card - 1) * (MaxOf y).card := by
        cases hS : S.card with
        | zero => omega
        | succ k => simp [Nat.succ_mul, add_comm]
      omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < S.card - 1) h1
  rw [hEq]; exact hmax_tot

/-- Backward used arcs under linear vertex order `σ : V ≃ Fin |V|`. -/
noncomputable def bwdUsedArcs (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) : Finset (Arc D) :=
  (usedArcs D F).filter fun e => σ e.1.2 < σ e.1.1

/-- Marked backward arcs: backward used arcs `e` such that NO row `T ∈ F` on `e` has both other
arcs forward under `σ`. -/
noncomputable def markedBwdArcs (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) : Finset (Arc D) :=
  (bwdUsedArcs D F σ).filter fun e =>
    ∀ T ∈ F, triHasArc D T e → ∃ a ∈ (triArcs D T).erase e, σ a.1.2 < σ a.1.1

/-- Marked-arc conflict graph on `{e : Arc D // e ∈ markedBwdArcs D F σ}`: two distinct marked
arcs are adjacent if they co-occur in some row `T ∈ F`. -/
def markGraph (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) :
    SimpleGraph {e : Arc D // e ∈ markedBwdArcs D F σ} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ T ∈ F, triHasArc D T e₁.1 ∧ triHasArc D T e₂.1
  symm := ⟨fun _ _ ⟨hne, T, hTF, h1, h2⟩ => ⟨hne.symm, T, hTF, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

omit [DecidableEq V] in
/-- No directed triangle can have all three arcs backward under a linear order `σ`. -/
private lemma dirTri_not_all_bwd {D : Digraph V} (σ : V ≃ Fin (Fintype.card V)) (T : DirTri D) :
    ¬ (σ (triArc1 T).1.2 < σ (triArc1 T).1.1 ∧
       σ (triArc2 T).1.2 < σ (triArc2 T).1.1 ∧
       σ (triArc3 T).1.2 < σ (triArc3 T).1.1) := by
  rintro ⟨h1, h2, h3⟩
  dsimp only [triArc1, triArc2, triArc3] at h1 h2 h3
  exact lt_irrefl _ (h3.trans (h2.trans h1))

omit [DecidableEq V] in
/-- No directed triangle can have all three arcs forward under a linear order `σ`. -/
private lemma dirTri_not_all_fwd {D : Digraph V} (σ : V ≃ Fin (Fintype.card V)) (T : DirTri D) :
    ¬ (σ (triArc1 T).1.1 < σ (triArc1 T).1.2 ∧
       σ (triArc2 T).1.1 < σ (triArc2 T).1.2 ∧
       σ (triArc3 T).1.1 < σ (triArc3 T).1.2) := by
  rintro ⟨h1, h2, h3⟩
  dsimp only [triArc1, triArc2, triArc3] at h1 h2 h3
  exact lt_irrefl _ (h1.trans (h2.trans h3))

/-- **Theorem (Astra #127 §4.3, Eq. (10b) — Support Cover via Staton's Theorem):**
For EVERY finite loopless digraph `D` and selected family `F` with `MultCap D F 3` (digons
allowed!), `7 * tauSel D F ≤ 3 * (usedArcs D F).card`. -/
theorem oriented_multLeThree_tau_le_three_sevenths_usedArcs {D : Digraph V}
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    7 * tauSel D F ≤ 3 * (usedArcs D F).card := by
  let n := Fintype.card V
  let E := usedArcs D F
  -- Step 1: For every linear order `σ`, `markGraph D F σ` is triangle-free and subcubic,
  -- so Staton's theorem gives `14 * tauSel D F + 5 * (markedBwdArcs D F σ).card ≤ 14 * (bwdUsedArcs D F σ).card`!
  have hper_ord : ∀ σ : V ≃ Fin n,
      14 * tauSel D F + 5 * (markedBwdArcs D F σ).card ≤ 14 * (bwdUsedArcs D F σ).card := by
    intro σ
    let G := markGraph D F σ
    have htf : G.CliqueFree 3 := by
      intro s hs
      obtain ⟨e₁, e₂, e₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
      obtain ⟨hne12, T₁₂, _, hT12_1, hT12_2⟩ := h12
      obtain ⟨hne13, T₁₃, _, hT13_1, hT13_3⟩ := h13
      obtain ⟨hne23, T₂₃, _, hT23_2, hT23_3⟩ := h23
      have hb1 : σ e₁.1.1.2 < σ e₁.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e₁.2).1).2
      have hb2 : σ e₂.1.1.2 < σ e₂.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e₂.2).1).2
      have hb3 : σ e₃.1.1.2 < σ e₃.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e₃.2).1).2
      have he12 : e₁.1 ≠ e₂.1 := fun h => hne12 (Subtype.ext h)
      have he13 : e₁.1 ≠ e₃.1 := fun h => hne13 (Subtype.ext h)
      have he23 : e₂.1 ≠ e₃.1 := fun h => hne23 (Subtype.ext h)
      -- No single triangle can contain all three backward arcs `e₁, e₂, e₃`.
      have hnot3 : ∀ T : DirTri D, triHasArc D T e₁.1 → triHasArc D T e₂.1 → triHasArc D T e₃.1 → False := by
        intro T h1 h2 h3
        have hsub : ({e₁.1, e₂.1, e₃.1} : Finset (Arc D)) ⊆ triArcs D T := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_triArcs]; rcases hx with rfl | rfl | rfl <;> assumption
        have heq : ({e₁.1, e₂.1, e₃.1} : Finset (Arc D)) = triArcs D T :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [triArcs_card T, Finset.card_insert_of_notMem (by simp [he12, he13]),
              Finset.card_pair he23])
        have hmem_bwd : ∀ a ∈ triArcs D T, σ a.1.2 < σ a.1.1 := fun a ha => by
          rw [← heq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        exact dirTri_not_all_bwd σ T
          ⟨hmem_bwd _ (mem_triArcs.mpr (triArc1_mem T)),
           hmem_bwd _ (mem_triArcs.mpr (triArc2_mem T)),
           hmem_bwd _ (mem_triArcs.mpr (triArc3_mem T))⟩
      have hT12_13 : T₁₂ ≠ T₁₃ := fun h => hnot3 T₁₂ hT12_1 hT12_2 (h ▸ hT13_3)
      have hT12_23 : T₁₂ ≠ T₂₃ := fun h => hnot3 T₁₂ hT12_1 hT12_2 (h ▸ hT23_3)
      have hT13_23 : T₁₃ ≠ T₂₃ := fun h => hnot3 T₁₃ hT13_1 (h ▸ hT23_2) hT13_3
      exact dirC3_incidence_no_six_cycle D hT12_23 hT12_13 hT13_23.symm
        he12.symm he23 he13 hT12_2 hT12_1 hT23_2 hT23_3 hT13_1 hT13_3
    have hdeg : ∀ e : {e : Arc D // e ∈ markedBwdArcs D F σ}, G.degree e ≤ 3 := by
      intro e
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hex : ∀ f : {f // f ∈ G.neighborFinset e},
          ∃ T ∈ F.filter (fun T => triHasArc D T e.1), triHasArc D T f.1.1 := fun f => by
        obtain ⟨_, T, hTF, heT, hfT⟩ := (SimpleGraph.mem_neighborFinset G e f.1).mp f.2
        exact ⟨T, Finset.mem_filter.mpr ⟨hTF, heT⟩, hfT⟩
      choose toTri htoTri using hex
      have hinj : Function.Injective toTri := by
        intro f₁ f₂ heq
        apply Subtype.ext
        by_contra hne
        have hT := (htoTri f₁).1
        have heT : triHasArc D (toTri f₁) e.1 := (Finset.mem_filter.mp hT).2
        have hf1T : triHasArc D (toTri f₁) f₁.1.1 := (htoTri f₁).2
        have hf2T : triHasArc D (toTri f₁) f₂.1.1 := heq ▸ (htoTri f₂).2
        have hne1 : e.1 ≠ f₁.1.1 := fun h =>
          ((SimpleGraph.mem_neighborFinset G e f₁.1).mp f₁.2).1 (Subtype.ext h)
        have hne2 : e.1 ≠ f₂.1.1 := fun h =>
          ((SimpleGraph.mem_neighborFinset G e f₂.1).mp f₂.2).1 (Subtype.ext h)
        have hne12 : f₁.1.1 ≠ f₂.1.1 := fun h => hne (Subtype.ext h)
        have hsub : ({e.1, f₁.1.1, f₂.1.1} : Finset (Arc D)) ⊆ triArcs D (toTri f₁) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [mem_triArcs]; rcases hx with rfl | rfl | rfl <;> assumption
        have hset : ({e.1, f₁.1.1, f₂.1.1} : Finset (Arc D)) = triArcs D (toTri f₁) :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [triArcs_card, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne12])
        have hb0 : σ e.1.1.2 < σ e.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e.2).1).2
        have hb1 : σ f₁.1.1.1.2 < σ f₁.1.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp f₁.1.2).1).2
        have hb2 : σ f₂.1.1.1.2 < σ f₂.1.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp f₂.1.2).1).2
        have hmem_bwd : ∀ a ∈ triArcs D (toTri f₁), σ a.1.2 < σ a.1.1 := fun a ha => by
          rw [← hset] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl | rfl <;> assumption
        exact dirTri_not_all_bwd σ (toTri f₁)
          ⟨hmem_bwd _ (mem_triArcs.mpr (triArc1_mem _)),
           hmem_bwd _ (mem_triArcs.mpr (triArc2_mem _)),
           hmem_bwd _ (mem_triArcs.mpr (triArc3_mem _))⟩
      calc (G.neighborFinset e).card
          = Fintype.card {f // f ∈ G.neighborFinset e} := (Fintype.card_coe _).symm
        _ = ((Finset.univ : Finset {f // f ∈ G.neighborFinset e}).image toTri).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (F.filter fun T => triHasArc D T e.1).card := Finset.card_le_card fun T hT => by
            obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hT; exact (htoTri f).1
        _ ≤ 3 := hcap e.1
    have hstat := DATG.Core.IndependentSets.staton_subcubic_triangleFree_indep G htf hdeg
    obtain ⟨Isub, hIind, hIcard⟩ := DATG.Core.IndependentSets.exists_maxIndep G
    let I : Finset (Arc D) := Isub.image Subtype.val
    have hI_sub : I ⊆ markedBwdArcs D F σ := fun a ha => by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha; exact s.2
    have hI_sub_bwd : I ⊆ bwdUsedArcs D F σ := hI_sub.trans (Finset.filter_subset _ _)
    have hI_card : I.card = DATG.Core.IndependentSets.indepNum G :=
      (Finset.card_image_of_injective _ Subtype.val_injective).trans hIcard
    have hcov : IsTriCover D F (bwdUsedArcs D F σ \ I) := by
      intro T hTF
      -- Every `T ∈ F` has at least one backward arc (since it cannot have all 3 arcs forward).
      have hhas_bwd : ∃ e ∈ triArcs D T, σ e.1.2 < σ e.1.1 := by
        by_contra hno
        push Not at hno
        have hfwd : ∀ a ∈ triArcs D T, σ a.1.1 < σ a.1.2 := fun a ha => by
          have hle := hno a ha
          have hne : a.1.1 ≠ a.1.2 := fun h => D.loopless _ (h ▸ a.2)
          exact lt_of_le_of_ne hle (fun h => hne (σ.injective h))
        exact dirTri_not_all_fwd σ T
          ⟨hfwd _ (mem_triArcs.mpr (triArc1_mem T)),
           hfwd _ (mem_triArcs.mpr (triArc2_mem T)),
           hfwd _ (mem_triArcs.mpr (triArc3_mem T))⟩
      obtain ⟨e₁, he1T, hb1⟩ := hhas_bwd
      have he1_bwd : e₁ ∈ bwdUsedArcs D F σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨T, hTF, he1T⟩, hb1⟩
      by_cases he1I : e₁ ∈ I
      · have he1M : e₁ ∈ markedBwdArcs D F σ := hI_sub he1I
        obtain ⟨e₂, he2_er, hb2⟩ := (Finset.mem_filter.mp he1M).2 T hTF (mem_triArcs.mp he1T)
        obtain ⟨he2_ne, he2T⟩ := Finset.mem_erase.mp he2_er
        have he2_bwd : e₂ ∈ bwdUsedArcs D F σ :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨T, hTF, he2T⟩, hb2⟩
        have he2_notI : e₂ ∉ I := by
          intro he2I
          obtain ⟨s₁, hs1, hval1⟩ := Finset.mem_image.mp he1I
          obtain ⟨s₂, hs2, hval2⟩ := Finset.mem_image.mp he2I
          exact hIind s₁ hs1 s₂ hs2
            ⟨fun h => he2_ne (hval2.symm.trans (congrArg Subtype.val h.symm |>.trans hval1)),
             T, hTF, hval1.symm ▸ mem_triArcs.mp he1T, hval2.symm ▸ mem_triArcs.mp he2T⟩
        exact ⟨e₂, Finset.mem_sdiff.mpr ⟨he2_bwd, he2_notI⟩, mem_triArcs.mp he2T⟩
      · exact ⟨e₁, Finset.mem_sdiff.mpr ⟨he1_bwd, he1I⟩, mem_triArcs.mp he1T⟩
    have htau_le := tauSel_le_card hcov
    rw [Finset.card_sdiff_of_subset hI_sub_bwd] at htau_le
    have hIle : I.card ≤ (bwdUsedArcs D F σ).card := Finset.card_le_card hI_sub_bwd
    have hWcard : Fintype.card {e : Arc D // e ∈ markedBwdArcs D F σ} = (markedBwdArcs D F σ).card :=
      Fintype.card_coe _
    rw [hWcard, ← hI_card] at hstat
    omega
  -- Step 2: Sum over all `σ : V ≃ Fin n`!
  set N := Fintype.card (V ≃ Fin n)
  have hN_pos : 0 < N := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact Fintype.card_pos
  have hsum_bwd : 2 * ∑ σ : V ≃ Fin n, (bwdUsedArcs D F σ).card = N * E.card := by
    calc 2 * ∑ σ : V ≃ Fin n, (bwdUsedArcs D F σ).card
        = ∑ σ : V ≃ Fin n, ∑ e ∈ E, if σ e.1.2 < σ e.1.1 then 2 else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [bwdUsedArcs, Finset.card_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      _ = ∑ e ∈ E, ∑ σ : V ≃ Fin n, if σ e.1.2 < σ e.1.1 then 2 else 0 := Finset.sum_comm
      _ = ∑ e ∈ E, 2 * (Finset.univ.filter fun σ : V ≃ Fin n => σ e.1.2 < σ e.1.1).card := by
            refine Finset.sum_congr rfl fun e _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ _e ∈ E, N := Finset.sum_congr rfl fun e _ =>
            card_equiv_lt (fun h => D.loopless _ (h ▸ e.2))
      _ = N * E.card := by simp [mul_comm]
  have hsum_mark : N * E.card ≤ 5 * ∑ σ : V ≃ Fin n, (markedBwdArcs D F σ).card := by
    have hper_e : ∀ e ∈ E,
        N ≤ 5 * (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdArcs D F σ).card := by
      intro e heE
      let S_e : Finset V := {e.1.1, e.1.2} ∪ (F.filter fun T => triHasArc D T e).biUnion (triVerts D)
      have hne_ep : e.1.2 ≠ e.1.1 := fun h => D.loopless _ (h ▸ e.2)
      have hy_mem : e.1.2 ∈ S_e := Finset.mem_union_left _ (by simp)
      have hx_mem : e.1.1 ∈ S_e := Finset.mem_union_left _ (by simp)
      have hSe_le5 : S_e.card ≤ 5 := by
        have hdiff_sub : S_e \ {e.1.1, e.1.2} ⊆
            (F.filter fun T => triHasArc D T e).biUnion fun T => triVerts D T \ {e.1.1, e.1.2} := by
          intro w hw
          obtain ⟨hwS, hwn⟩ := Finset.mem_sdiff.mp hw
          have hwbi := (Finset.mem_union.mp hwS).resolve_left hwn
          obtain ⟨T, hT, hwT⟩ := Finset.mem_biUnion.mp hwbi
          exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_sdiff.mpr ⟨hwT, hwn⟩⟩
        have hcard1 : ∀ T ∈ F.filter (fun T => triHasArc D T e),
            (triVerts D T \ {e.1.1, e.1.2}).card = 1 := fun T hT => by
          have hep := arc_endpoints_mem_triVerts (Finset.mem_filter.mp hT).2
          have hsub : ({e.1.1, e.1.2} : Finset V) ⊆ triVerts D T :=
            Finset.insert_subset hep.1 (Finset.singleton_subset_iff.mpr hep.2)
          rw [Finset.card_sdiff_of_subset hsub, triVerts_card T, Finset.card_pair hne_ep.symm]
        have hdiff_le3 : (S_e \ {e.1.1, e.1.2}).card ≤ 3 := by
          calc (S_e \ {e.1.1, e.1.2}).card
              ≤ ((F.filter fun T => triHasArc D T e).biUnion fun T => triVerts D T \ {e.1.1, e.1.2}).card :=
                Finset.card_le_card hdiff_sub
            _ ≤ ∑ T ∈ F.filter (fun T => triHasArc D T e), (triVerts D T \ {e.1.1, e.1.2}).card :=
                Finset.card_biUnion_le
            _ = (F.filter fun T => triHasArc D T e).card := by
                rw [Finset.sum_congr rfl hcard1]; simp
            _ ≤ 3 := hcap e
        have hsub_ep : ({e.1.1, e.1.2} : Finset V) ⊆ S_e := Finset.subset_union_left
        have hsp := Finset.card_sdiff_add_card_eq_card hsub_ep
        rw [Finset.card_pair hne_ep.symm] at hsp
        omega
      -- Every `σ` with `e.1.2, e.1.1` consecutive in `S_e` has `e ∈ markedBwdArcs D F σ`!
      have hconsec_sub :
          (Finset.univ.filter fun σ : V ≃ Fin n =>
            σ e.1.2 < σ e.1.1 ∧ ∀ w ∈ S_e, ¬ (σ e.1.2 < σ w ∧ σ w < σ e.1.1)) ⊆
          (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdArcs D F σ) := by
        intro σ hσ
        obtain ⟨hb, hno_mid⟩ := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨heE, hb⟩, fun T hTF hTe => ?_⟩⟩
        rcases e with ⟨⟨x, y⟩, hxy⟩
        obtain ⟨z, _, hyz_ne, hzx_ne, hyz, hzx, hTarcs⟩ := dirTri_third_vertex hTe
        have hz_in : z ∈ S_e := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, hTe⟩,
            (arc_endpoints_mem_triVerts ((hTarcs ⟨(y, z), hyz⟩).mpr (Or.inr (Or.inl rfl)))).2⟩)
        have hnot_betw := hno_mid z hz_in
        let eyz : Arc D := ⟨(y, z), hyz⟩
        let ezx : Arc D := ⟨(z, x), hzx⟩
        have hyz_er : eyz ∈ (triArcs D T).erase ⟨(x, y), hxy⟩ :=
          Finset.mem_erase.mpr ⟨fun h => hne_ep (congrArg (fun a : Arc D => a.1.1) h),
            mem_triArcs.mpr ((hTarcs eyz).mpr (Or.inr (Or.inl rfl)))⟩
        have hzx_er : ezx ∈ (triArcs D T).erase ⟨(x, y), hxy⟩ :=
          Finset.mem_erase.mpr ⟨fun h => hzx_ne (congrArg (fun a : Arc D => a.1.1) h),
            mem_triArcs.mpr ((hTarcs ezx).mpr (Or.inr (Or.inr rfl)))⟩
        by_cases h1 : σ z < σ y
        · exact ⟨eyz, hyz_er, h1⟩
        · have hy_lt_z : σ y < σ z := lt_of_le_of_ne (not_lt.mp h1) (fun h => hyz_ne (σ.injective h))
          have h2 : ¬ (σ z < σ x) := fun h => hnot_betw ⟨hy_lt_z, h⟩
          have hx_lt_z : σ x < σ z := lt_of_le_of_ne (not_lt.mp h2) (fun h => hzx_ne.symm (σ.injective h))
          exact ⟨ezx, hzx_er, hx_lt_z⟩
      have hcnt := card_equiv_consec_pair hy_mem hx_mem hne_ep
      have hle_c := Finset.card_le_card hconsec_sub
      calc N = S_e.card * (Finset.univ.filter fun σ : V ≃ Fin n =>
                σ e.1.2 < σ e.1.1 ∧ ∀ w ∈ S_e, ¬ (σ e.1.2 < σ w ∧ σ w < σ e.1.1)).card := hcnt.symm
        _ ≤ 5 * (Finset.univ.filter fun σ : V ≃ Fin n =>
                σ e.1.2 < σ e.1.1 ∧ ∀ w ∈ S_e, ¬ (σ e.1.2 < σ w ∧ σ w < σ e.1.1)).card :=
              Nat.mul_le_mul_right _ hSe_le5
        _ ≤ 5 * (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdArcs D F σ).card :=
              Nat.mul_le_mul_left 5 hle_c
    calc N * E.card = ∑ _e ∈ E, N := by simp [mul_comm]
      _ ≤ ∑ e ∈ E, 5 * (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdArcs D F σ).card :=
            Finset.sum_le_sum hper_e
      _ = ∑ e ∈ E, ∑ σ : V ≃ Fin n, if e ∈ markedBwdArcs D F σ then 5 else 0 := by
            refine Finset.sum_congr rfl fun e _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ σ : V ≃ Fin n, ∑ e ∈ E, if e ∈ markedBwdArcs D F σ then 5 else 0 := Finset.sum_comm
      _ = 5 * ∑ σ : V ≃ Fin n, (markedBwdArcs D F σ).card := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hsubM : markedBwdArcs D F σ ⊆ E :=
              (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsubM,
              Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_ineq : 14 * N * tauSel D F + 5 * ∑ σ : V ≃ Fin n, (markedBwdArcs D F σ).card ≤
      14 * ∑ σ : V ≃ Fin n, (bwdUsedArcs D F σ).card := by
    calc 14 * N * tauSel D F + 5 * ∑ σ : V ≃ Fin n, (markedBwdArcs D F σ).card
        = ∑ σ : V ≃ Fin n, (14 * tauSel D F + 5 * (markedBwdArcs D F σ).card) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
              Finset.mul_sum]; ring
      _ ≤ ∑ σ : V ≃ Fin n, 14 * (bwdUsedArcs D F σ).card := Finset.sum_le_sum fun σ _ => hper_ord σ
      _ = 14 * ∑ σ : V ≃ Fin n, (bwdUsedArcs D F σ).card := (Finset.mul_sum ..).symm
  have hcancel : N * (7 * tauSel D F) ≤ N * (3 * E.card) := by
    have h1 : 14 * (∑ σ : V ≃ Fin n, (bwdUsedArcs D F σ).card) = 7 * (N * E.card) := by omega
    have h2 : 14 * N * tauSel D F + N * E.card ≤ 7 * (N * E.card) := by omega
    have h3 : 2 * (N * (7 * tauSel D F)) ≤ 2 * (N * (3 * E.card)) := by linarith
    omega
  exact Nat.le_of_mul_le_mul_left hcancel hN_pos

/-! ### 4.4 Combined Headline Cap-3 Theorems (`73τ ≤ 144ν`) & Glued Cap-3 / Width-3 Hierarchy -/

/-- **HEADLINE THEOREM (Astra #127 §4, Eq. (10) — Selected Oriented Cap-3 `73τ ≤ 144ν`):**
For EVERY finite oriented graph `D` and EVERY selected family `F` of directed triangles with
arc multiplicity `≤ 3` (`MultCap D F 3`):
`73 * tauSel D F ≤ 144 * nuSel D F`. -/
theorem oriented_multLeThree_sel_tuza_144_73 {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    73 * tauSel D F ≤ 144 * nuSel D F := by
  have hdef := oriented_multLeThree_defect_ge_usedArcs hOr hcap
  have hcov := oriented_multLeThree_tau_le_three_sevenths_usedArcs hcap
  have hcovZ : 7 * (tauSel D F : ℤ) ≤ 3 * ((usedArcs D F).card : ℤ) := by exact_mod_cast hcov
  have hZ : 73 * (tauSel D F : ℤ) ≤ 144 * (nuSel D F : ℤ) := by
    dsimp only [tuzaDefect] at hdef
    omega
  exact_mod_cast hZ

/-- **HEADLINE THEOREM (Astra #127 §4, Eq. (10) — Full Oriented `MultLeThree` `73τ ≤ 144ν`):**
For EVERY finite oriented graph `D` with `MultLeThree D`:
`73 * tauC3 D ≤ 144 * nuC3 D`. -/
theorem oriented_multLeThree_tuza_144_73 {D : Digraph V} (hOr : D.IsOriented)
    (hmult : MultLeThree D) :
    73 * tauC3 D ≤ 144 * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact oriented_multLeThree_sel_tuza_144_73 hOr
    (fun e => by simpa [trisContaining] using hmult e)

/-- Exact equality between `ActiveExchangeAndMultiplicityGap.tauSel` and
`WidthThreeFourThirds.tauSel`. -/
theorem tauSel_eq_widthThree_tauSel (D : Digraph V) (F : Finset (DirTri D)) :
    tauSel D F = DATG.Targets.Tuza.WidthThreeFourThirds.tauSel D F := by
  rw [tauSel_eq_tauInt]
  rfl

/-- Exact equality between `ActiveExchangeAndMultiplicityGap.nuSel` and
`WidthThreeFourThirds.nuSel`. -/
theorem nuSel_eq_widthThree_nuSel (D : Digraph V) (F : Finset (DirTri D)) :
    nuSel D F = DATG.Targets.Tuza.WidthThreeFourThirds.nuSel D F := by
  rw [nuSel_eq_nuInt]
  rfl

/-- Support subdigraph of `D` spanned by the arcs used by selected family `F`. -/
def supportDigraph (D : Digraph V) (F : Finset (DirTri D)) : Digraph V where
  adj u v := ∃ h : D.adj u v, (⟨(u, v), h⟩ : Arc D) ∈ usedArcs D F
  loopless v := fun ⟨h, _⟩ => D.loopless v h

lemma supportDigraph_isOriented {D : Digraph V} (hOr : D.IsOriented) (F : Finset (DirTri D)) :
    (supportDigraph D F).IsOriented :=
  fun u v ⟨h1, _⟩ ⟨h2, _⟩ => hOr u v h1 h2

/-- Lift a triangle `t ∈ F` into `DirTri (supportDigraph D F)`. -/
def liftTriToSupport {D : Digraph V} {F : Finset (DirTri D)} (t : DirTri D) (ht : t ∈ F) :
    DirTri (supportDigraph D F) :=
  ⟨t.1,
    ⟨t.2.1, Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr (triArc1_mem t)⟩⟩,
    ⟨t.2.2.1, Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr (triArc2_mem t)⟩⟩,
    ⟨t.2.2.2.1, Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr (triArc3_mem t)⟩⟩,
    t.2.2.2.2.1, t.2.2.2.2.2⟩

/-- Hereditary `3τ ≤ 4ν` on any subfamily of a family `F` whose support digraph is a partial
`3`-tree (bridging directly to `WidthThreeFourThirds.oriented_partialThreeTree_hereditary_tuza_four_thirds`). -/
theorem widthThree_support_hereditary_four_thirds {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)}
    (h3 : DATG.Core.DirectedTreewidth.IsPartialKTree
      (DATG.Core.DirectedTreewidth.digraphUnderlying (supportDigraph D F)) 3) :
    ∀ F' ⊆ F, 3 * tauSel D F' ≤ 4 * nuSel D F' := by
  intro F' hF'
  let D₀ := supportDigraph D F
  let liftF' : Finset (DirTri D₀) := F'.attach.image fun t => liftTriToSupport t.1 (hF' t.2)
  have hbound0 : 3 * tauSel D₀ liftF' ≤ 4 * nuSel D₀ liftF' := by
    rw [tauSel_eq_widthThree_tauSel, nuSel_eq_widthThree_nuSel]
    exact DATG.Targets.Tuza.WidthThreeFourThirds.oriented_partialThreeTree_hereditary_tuza_four_thirds
      (supportDigraph_isOriented hOr F) h3 liftF'
  -- Exact correspondence `tauSel D F' = tauSel D₀ liftF'` and `nuSel D F' = nuSel D₀ liftF'`.
  let projArc : Arc D₀ → Arc D := fun e => ⟨e.1, e.2.1⟩
  have htau_le : tauSel D F' ≤ tauSel D₀ liftF' := by
    obtain ⟨C₀, hC₀, hcard⟩ := exists_min_triCover D₀ liftF'
    have hcov : IsTriCover D F' (C₀.image projArc) := fun t ht => by
      obtain ⟨e₀, he₀C, he₀t⟩ := hC₀ (liftTriToSupport t (hF' ht))
        (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩)
      exact ⟨projArc e₀, Finset.mem_image_of_mem _ he₀C, he₀t⟩
    calc tauSel D F' ≤ (C₀.image projArc).card := tauSel_le_card hcov
      _ ≤ C₀.card := Finset.card_image_le
      _ = tauSel D₀ liftF' := hcard
  have hnu_ge : nuSel D₀ liftF' ≤ nuSel D F' := by
    obtain ⟨P₀, hP₀, hcard⟩ := exists_max_triPacking D₀ liftF'
    let toOrig : {s : DirTri D₀ // s ∈ P₀} → DirTri D := fun s =>
      (Classical.choose (Finset.mem_image.mp (hP₀.1 s.2))).1
    have htoOrig_spec : ∀ s : {s : DirTri D₀ // s ∈ P₀},
        toOrig s ∈ F' ∧ liftTriToSupport (toOrig s) (hF' (Classical.choose (Finset.mem_image.mp (hP₀.1 s.2))).2) = s.1 := by
      intro s
      have hspec := Classical.choose_spec (Finset.mem_image.mp (hP₀.1 s.2))
      exact ⟨(Classical.choose (Finset.mem_image.mp (hP₀.1 s.2))).2, hspec.2⟩
    have htoOrig_inj : Function.Injective toOrig := by
      intro s₁ s₂ heq
      apply Subtype.ext
      rw [← (htoOrig_spec s₁).2, ← (htoOrig_spec s₂).2]
      exact Subtype.ext (show (toOrig s₁).1 = (toOrig s₂).1 from congrArg Subtype.val heq)
    let P : Finset (DirTri D) := Finset.univ.image toOrig
    have hP_pack : IsTriPacking D F' P := by
      refine ⟨fun t ht => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht; exact (htoOrig_spec s).1,
        fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨s₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨s₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hsne : s₁.1 ≠ s₂.1 := fun h => hne (congrArg toOrig (Subtype.ext h))
      rw [Finset.disjoint_left]
      intro e he1 he2
      have he_used : e ∈ usedArcs D F := Finset.mem_biUnion.mpr ⟨toOrig s₁, hF' (htoOrig_spec s₁).1, he1⟩
      let e₀ : Arc D₀ := ⟨e.1, ⟨e.2, he_used⟩⟩
      have h1D : triHasArc D (toOrig s₁) e := mem_triArcs.mp he1
      have h2D : triHasArc D (toOrig s₂) e := mem_triArcs.mp he2
      have h1' : triHasArc D₀ s₁.1 e₀ := by
        rw [← (htoOrig_spec s₁).2]; exact h1D
      have h2' : triHasArc D₀ s₂.1 e₀ := by
        rw [← (htoOrig_spec s₂).2]; exact h2D
      exact Finset.disjoint_left.mp (hP₀.2 s₁.1 s₁.2 s₂.1 s₂.2 hsne)
        (mem_triArcs.mpr h1') (mem_triArcs.mpr h2')
    have hPcard : P.card = P₀.card := by
      rw [Finset.card_image_of_injective _ htoOrig_inj, Finset.card_univ, Fintype.card_coe]
    rw [← hcard, ← hPcard]
    exact card_le_nuSel hP_pack
  omega

/-- Inductive hierarchy of selected directed-triangle families built by iterated 1-arc gluings of
oriented cap-3 leaves (`MultCap D F 3`) and oriented partial-3-tree leaves (allowing unbounded
multiplicity on shared gluing arcs!). -/
inductive GluedCapThreeWidthThree (D : Digraph V) : Finset (DirTri D) → Prop
  | capThree {F : Finset (DirTri D)} (hmult : MultCap D F 3) :
      GluedCapThreeWidthThree D F
  | widthThree {F : Finset (DirTri D)}
      (h3 : DATG.Core.DirectedTreewidth.IsPartialKTree
        (DATG.Core.DirectedTreewidth.digraphUnderlying (supportDigraph D F)) 3) :
      GluedCapThreeWidthThree D F
  | glue {F₁ F₂ : Finset (DirTri D)}
      (h₁ : GluedCapThreeWidthThree D F₁)
      (h₂ : GluedCapThreeWidthThree D F₂)
      (hshare : (usedArcs D F₁ ∩ usedArcs D F₂).card ≤ 1) :
      GluedCapThreeWidthThree D (F₁ ∪ F₂)

/-- **HEADLINE HIERARCHY THEOREM (Astra #127 §4.3 — Unbounded-Multiplicity 1-Arc-Glued Cap-3 & Width-3 `73τ ≤ 144ν`):**
For EVERY finite oriented graph `D` and EVERY family `F` in `GluedCapThreeWidthThree D`:
1. Every subfamily `F' ⊆ F` satisfies `73 * tauSel D F' ≤ 144 * nuSel D F'`;
2. Every subfamily `F' ⊆ F` and binary column cost/capacity vector `c : Arc D → {0, 1}` satisfies
   `73 * setTauBin (F'.image (triArcs D)) c ≤ 144 * setNuBin (F'.image (triArcs D)) c`. -/
theorem glued_capThree_and_widthThree_tuza_144_73 {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hG : GluedCapThreeWidthThree D F) :
    (∀ F' ⊆ F, 73 * tauSel D F' ≤ 144 * nuSel D F') ∧
    (∀ F' ⊆ F, ∀ c : Arc D → ℕ, (∀ e, c e ≤ 1) →
      73 * setTauBin (F'.image (triArcs D)) c ≤ 144 * setNuBin (F'.image (triArcs D)) c) := by
  -- Prove the hereditary set-system bound `∀ H ⊆ F.image (triArcs D), 73 * setTau H ≤ 144 * setNu H`.
  have hset : ∀ H ⊆ F.image (triArcs D), 73 * setTau H ≤ 144 * setNu H := by
    induction hG with
    | @capThree F₀ hmult =>
      intro H hH
      let F' := F₀.filter fun t => triArcs D t ∈ H
      have hH_eq : F'.image (triArcs D) = H := by
        ext r; simp only [F', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hH hr); exact ⟨t, ⟨ht, hr⟩, rfl⟩
      rw [← hH_eq, ← tauSel_eq_setTau, ← nuSel_eq_setNu]
      exact oriented_multLeThree_sel_tuza_144_73 hOr (multCap_subset (Finset.filter_subset _ _) hmult)
    | @widthThree F₀ h3 =>
      intro H hH
      let F' := F₀.filter fun t => triArcs D t ∈ H
      have hH_eq : F'.image (triArcs D) = H := by
        ext r; simp only [F', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hH hr); exact ⟨t, ⟨ht, hr⟩, rfl⟩
      rw [← hH_eq, ← tauSel_eq_setTau, ← nuSel_eq_setNu]
      have h43 := widthThree_support_hereditary_four_thirds hOr h3 F' (Finset.filter_subset _ _)
      omega
    | @glue F₁ F₂ _ _ hshare ih1 ih2 =>
      have hne1 : ∀ r ∈ F₁.image (triArcs D), r.Nonempty := fun r hr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
      have hne2 : ∀ r ∈ F₂.image (triArcs D), r.Nonempty := fun r hr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
      have hbi1 : (F₁.image (triArcs D)).biUnion id = usedArcs D F₁ := by
        ext e; simp [usedArcs]
      have hbi2 : (F₂.image (triArcs D)).biUnion id = usedArcs D F₂ := by
        ext e; simp [usedArcs]
      have hgl := (hereditary_oneSharedCol_gluing (a := 73) (b := 144) (by omega) (by omega)
        hne1 hne2 (by rw [hbi1, hbi2]; exact hshare) ih1 ih2).1
      intro H hH
      rw [Finset.image_union] at hH
      exact hgl H hH
  refine ⟨fun F' hF' => ?_, fun F' hF' c hc => ?_⟩
  · rw [tauSel_eq_setTau, nuSel_eq_setNu]
    exact hset (F'.image (triArcs D)) (Finset.image_subset_image hF')
  · have hne' : ∀ r ∈ F'.image (triArcs D), r.Nonempty := fun r hr => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
    rw [setTauBin_eq_setTau_filter hne' hc]
    exact hset _ ((@Finset.filter_subset _ (fun r => ∀ e ∈ r, 1 ≤ c e)
      (fun _ => Finset.decidableDforallFinset) _).trans (Finset.image_subset_image hF'))

end CapThreeTheorem

end DATG.Targets.Tuza.CapThreeCoupledPivot

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Core.TotalUnimodularity
import DATG.Core.BlossomMatching
import DATG.Core.MatroidIntersection
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap — Active-Packing Exchange, Multiplicity-Gap & 1-Column Gluing

Lean 4.35 certification of Astra #126 §§2.4, 3, 4:

1. **Selected-Row Packing/Covering API & General `(a, b)` 1-Column Hereditary Gluing (Prop. 2.2):**
   - Digraph-independent finite set-system packing/covering (`IsSetCover`, `IsSetPacking`,
     `setTau`, `setNu`, binary cost/capacity variants `setTauBin`, `setNuBin`), exact bridge to
     `TotalUnimodularity.tauInt` / `nuInt` for `{0, 1}` matrices with binary column capacities,
     and selected-row `tauSel` / `nuSel` matching `tauC3` / `nuC3` at `Finset.univ`.
   - `hereditary_oneSharedCol_gluing` & `matrix_oneSharedCol_gluing`: for any `0 < a ≤ b`, a
     hereditary bound `a * τ ≤ b * ν` survives unioning two disjoint row systems sharing at most
     one column, including common binary column costs for covers and capacities for packings.
2. **Width-Free, Multiplicity-Free Active-Packing Exchange (Theorem 3.1):**
   - General three-row pairwise-distinct-arc exclusion (digons allowed!).
   - Unique common private-competitor anchor arc `anchorArc` for every active center.
   - `private_pair_forced_coordinates`: every conflicting pair of active centers touching an
     uncovered row forces unique coordinates `(puq, wqp)` sharing `qp` and an induced
     regular 5-tournament `I(5, 2)` embedding.
   - `residual_pair_matching`: uncovered rows map injectively to pairwise-disjoint pairs of
     single-competitor active centers.
   - `active_packing_exchange_bound_local`, `active_packing_exchange_bound`,
     `entirely_active_packing_tuza_three_halves`, and `entirely_active_I52Free_tuza_eq`.
3. **Vertex-Pivot Duality & Strict Unit Saving (Eq. (6) & Lemma 4.1, Digons Allowed):**
   - Vertex-pivot bipartite König duality via `MatroidIntersection.konig_bipartite_matching_of_matroid_intersection`.
   - `vertex_pivot_duality` (`ν ≥ p + ν'`, `τ ≤ 2p + τ'`, `tuzaDefect F ≥ tuzaDefect F'`).
   - `defect_ge_one_of_nonempty`: every nonempty selected family satisfies `2 * nuSel ≥ tauSel + 1`.
4. **Local Pivot Defect Law & Uniform Multiplicity-Cap Gap Below 2 (Thm. 4.2 & Cor. 4.3):**
   - `local_pivot_defect_bound`: permutation-averaged local peeling inequality over all `|V|!`
     vertex orders (digons allowed, even with unbounded multiplicity elsewhere).
   - `uniform_mult_cap_tuza_below_two` & `oriented_uniform_mult_cap_tuza_below_two`: for every
     fixed arc multiplicity cap `d ≥ 2`, `Q_d * tauSel ≤ (2 * Q_d - 1) * nuSel` in pure `ℕ`,
     together with the sharp `d = 3` oriented bound `Q_3 = 284012277780`.
-/

namespace DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap

open DATG.Core.TotalUnimodularity
open DATG.Core.HoleRotation
open DATG.Core.MatroidIntersection
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open scoped BigOperators Classical

/-! ## Section 1: Abstract Set Systems, Matrix–Boolean Bridge, Selected Rows & Prop. 2.2 Gluing -/

section AbstractSetSystems

variable {Col : Type*} [DecidableEq Col]

/-- A finset of columns `C` covers a finite set system `H` if it hits every row `r ∈ H`. -/
def IsSetCover (H : Finset (Finset Col)) (C : Finset Col) : Prop :=
  ∀ r ∈ H, ∃ e ∈ C, e ∈ r

/-- A finset of rows `P` is a packing in `H` if `P ⊆ H` and rows in `P` are pairwise disjoint. -/
def IsSetPacking (H : Finset (Finset Col)) (P : Finset (Finset Col)) : Prop :=
  P ⊆ H ∧ ∀ r₁ ∈ P, ∀ r₂ ∈ P, r₁ ≠ r₂ → Disjoint r₁ r₂

/-- Minimum unweighted hitting-set cardinality `τ(H)`. -/
noncomputable def setTau (H : Finset (Finset Col)) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset Col, IsSetCover H C ∧ C.card = k}

/-- Maximum unweighted packing cardinality `ν(H)`. -/
noncomputable def setNu (H : Finset (Finset Col)) : ℕ :=
  (H.powerset.filter (IsSetPacking H)).sup Finset.card

/-- Minimum binary-cost hitting-set value `τ(H; c)` for `c : Col → ℕ`. -/
noncomputable def setTauBin (H : Finset (Finset Col)) (c : Col → ℕ) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset Col, IsSetCover H C ∧ ∑ e ∈ C, c e = k}

/-- Maximum binary-capacity packing size `ν(H; c)` (rows using a zero-capacity column are forbidden). -/
noncomputable def setNuBin (H : Finset (Finset Col)) (c : Col → ℕ) : ℕ :=
  setNu (H.filter fun r => ∀ e ∈ r, 1 ≤ c e)

omit [DecidableEq Col] in
lemma isSetPacking_empty (H : Finset (Finset Col)) : IsSetPacking H ∅ :=
  ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩

omit [DecidableEq Col] in
lemma isSetPacking_subset {H P₁ P₂ : Finset (Finset Col)}
    (hP : IsSetPacking H P₂) (hsub : P₁ ⊆ P₂) : IsSetPacking H P₁ :=
  ⟨hsub.trans hP.1, fun r₁ h1 r₂ h2 hne => hP.2 r₁ (hsub h1) r₂ (hsub h2) hne⟩

omit [DecidableEq Col] in
lemma card_le_setNu {H P : Finset (Finset Col)} (hP : IsSetPacking H P) :
    P.card ≤ setNu H :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hP⟩)

omit [DecidableEq Col] in
lemma exists_max_setPacking (H : Finset (Finset Col)) :
    ∃ P : Finset (Finset Col), IsSetPacking H P ∧ P.card = setNu H := by
  have hne : (H.powerset.filter (IsSetPacking H)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isSetPacking_empty H⟩⟩
  obtain ⟨P, hP, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨P, (Finset.mem_filter.mp hP).2, hcard.symm⟩

omit [DecidableEq Col] in
lemma setNu_mono {H₁ H₂ : Finset (Finset Col)} (hsub : H₁ ⊆ H₂) : setNu H₁ ≤ setNu H₂ := by
  obtain ⟨P, hP, hcard⟩ := exists_max_setPacking H₁
  rw [← hcard]
  exact card_le_setNu ⟨hP.1.trans hsub, hP.2⟩

omit [DecidableEq Col] in
lemma setTau_le_card {H : Finset (Finset Col)} {C : Finset Col} (hC : IsSetCover H C) :
    setTau H ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

lemma exists_min_setCover {H : Finset (Finset Col)} (hne : ∀ r ∈ H, r.Nonempty) :
    ∃ C : Finset Col, IsSetCover H C ∧ C.card = setTau H := by
  have hex : {k : ℕ | ∃ C : Finset Col, IsSetCover H C ∧ C.card = k}.Nonempty := by
    refine ⟨(H.biUnion id).card, H.biUnion id, fun r hr => ?_, rfl⟩
    obtain ⟨e, he⟩ := hne r hr
    exact ⟨e, Finset.mem_biUnion.mpr ⟨r, hr, he⟩, he⟩
  exact Nat.sInf_mem hex

lemma setTau_union_le {H₁ H₂ : Finset (Finset Col)}
    (hne₁ : ∀ r ∈ H₁, r.Nonempty) (hne₂ : ∀ r ∈ H₂, r.Nonempty) :
    setTau (H₁ ∪ H₂) ≤ setTau H₁ + setTau H₂ := by
  obtain ⟨C₁, hC₁, hc1⟩ := exists_min_setCover hne₁
  obtain ⟨C₂, hC₂, hc2⟩ := exists_min_setCover hne₂
  have hcov : IsSetCover (H₁ ∪ H₂) (C₁ ∪ C₂) := by
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h2
    · obtain ⟨e, heC, her⟩ := hC₁ r h1
      exact ⟨e, Finset.mem_union_left _ heC, her⟩
    · obtain ⟨e, heC, her⟩ := hC₂ r h2
      exact ⟨e, Finset.mem_union_right _ heC, her⟩
  calc setTau (H₁ ∪ H₂) ≤ (C₁ ∪ C₂).card := setTau_le_card hcov
    _ ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
    _ = setTau H₁ + setTau H₂ := by rw [hc1, hc2]

lemma setNu_add_le_of_disjoint_cols {H₁ H₂ H : Finset (Finset Col)}
    (h1 : H₁ ⊆ H) (h2 : H₂ ⊆ H)
    (hne₁ : ∀ r ∈ H₁, r.Nonempty)
    (hdisj : ∀ r₁ ∈ H₁, ∀ r₂ ∈ H₂, Disjoint r₁ r₂) :
    setNu H₁ + setNu H₂ ≤ setNu H := by
  obtain ⟨P₁, hP₁, hc1⟩ := exists_max_setPacking H₁
  obtain ⟨P₂, hP₂, hc2⟩ := exists_max_setPacking H₂
  have hdisjP : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨e, he⟩ := hne₁ r (hP₁.1 hr1)
    exact Finset.disjoint_left.mp (hdisj r (hP₁.1 hr1) r (hP₂.1 hr2)) he he
  have hP : IsSetPacking H (P₁ ∪ P₂) := by
    refine ⟨Finset.union_subset (hP₁.1.trans h1) (hP₂.1.trans h2), fun r₁ hr1 r₂ hr2 hne => ?_⟩
    rcases Finset.mem_union.mp hr1 with h1' | h1' <;> rcases Finset.mem_union.mp hr2 with h2' | h2'
    · exact hP₁.2 r₁ h1' r₂ h2' hne
    · exact hdisj r₁ (hP₁.1 h1') r₂ (hP₂.1 h2')
    · exact (hdisj r₂ (hP₁.1 h2') r₁ (hP₂.1 h1')).symm
    · exact hP₂.2 r₁ h1' r₂ h2' hne
  rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint hdisjP]
  exact card_le_setNu hP

/-- Binary column costs `c : Col → {0, 1}` reduce `setTauBin H c` to unweighted `setTau` on
the row restriction avoiding all zero-cost columns. -/
lemma setTauBin_eq_setTau_filter {H : Finset (Finset Col)} (hne : ∀ r ∈ H, r.Nonempty)
    {c : Col → ℕ} (hc : ∀ e, c e ≤ 1) :
    setTauBin H c = setTau (H.filter fun r => ∀ e ∈ r, 1 ≤ c e) := by
  let Hpos := H.filter fun r => ∀ e ∈ r, 1 ≤ c e
  have hne_pos : ∀ r ∈ Hpos, r.Nonempty := fun r hr => hne r (Finset.mem_filter.mp hr).1
  apply le_antisymm
  · obtain ⟨C, hC, hcard⟩ := exists_min_setCover hne_pos
    let Z : Finset Col := (H.biUnion id).filter fun e => c e = 0
    have hcov : IsSetCover H (C ∪ Z) := by
      intro r hr
      by_cases hpos : ∀ e ∈ r, 1 ≤ c e
      · obtain ⟨e, heC, her⟩ := hC r (Finset.mem_filter.mpr ⟨hr, hpos⟩)
        exact ⟨e, Finset.mem_union_left _ heC, her⟩
      · push Not at hpos
        obtain ⟨e, her, hce⟩ := hpos
        have hc0 : c e = 0 := by omega
        exact ⟨e, Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨r, hr, her⟩, hc0⟩), her⟩
    have hcost : ∑ e ∈ C ∪ Z, c e ≤ C.card := by
      calc ∑ e ∈ C ∪ Z, c e
          = ∑ e ∈ C, c e + ∑ e ∈ Z \ C, c e := by
              rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
        _ = ∑ e ∈ C, c e := by
              have hz : ∑ e ∈ Z \ C, c e = 0 := Finset.sum_eq_zero fun e he =>
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
              omega
        _ ≤ ∑ _e ∈ C, 1 := Finset.sum_le_sum fun e _ => hc e
        _ = C.card := by simp
    have hle : setTauBin H c ≤ ∑ e ∈ C ∪ Z, c e :=
      Nat.sInf_le ⟨C ∪ Z, hcov, rfl⟩
    exact hle.trans (hcost.trans (le_of_eq hcard))
  · have hcov_ne : {k : ℕ | ∃ C : Finset Col, IsSetCover H C ∧ ∑ e ∈ C, c e = k}.Nonempty := by
      refine ⟨∑ e ∈ H.biUnion id, c e, H.biUnion id, fun r hr => ?_, rfl⟩
      obtain ⟨e, he⟩ := hne r hr
      exact ⟨e, Finset.mem_biUnion.mpr ⟨r, hr, he⟩, he⟩
    obtain ⟨C, hC, hopt⟩ := Nat.sInf_mem hcov_ne
    let C1 : Finset Col := C.filter fun e => 1 ≤ c e
    have hC1_cov : IsSetCover Hpos C1 := by
      intro r hr
      obtain ⟨hrH, hrpos⟩ := Finset.mem_filter.mp hr
      obtain ⟨e, heC, her⟩ := hC r hrH
      exact ⟨e, Finset.mem_filter.mpr ⟨heC, hrpos e her⟩, her⟩
    have hcard_le : C1.card ≤ ∑ e ∈ C, c e := by
      calc C1.card = ∑ _e ∈ C1, 1 := by simp
        _ ≤ ∑ e ∈ C1, c e := Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
        _ ≤ ∑ e ∈ C, c e := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact (setTau_le_card hC1_cov).trans (hcard_le.trans (le_of_eq hopt))

/-- **Proposition 2.2 (Astra #126 §2.4) — General `(a, b)` 1-Column Hereditary Gluing:**
For any `0 < a ≤ b`, if two finite nonempty-row set systems `H₁, H₂` share at most one column
(`|(⋃ H₁) ∩ (⋃ H₂)| ≤ 1`) and each hereditarily satisfies `a * τ(H') ≤ b * ν(H')`, then their
union `H₁ ∪ H₂` hereditarily satisfies `a * τ(H) ≤ b * ν(H)` for every `H ⊆ H₁ ∪ H₂`, AND
likewise for every binary column cost/capacity vector `c : Col → {0, 1}`! -/
theorem hereditary_oneSharedCol_gluing {a b : ℕ} (_ha : 0 < a) (hab : a ≤ b)
    {H₁ H₂ : Finset (Finset Col)}
    (hne₁ : ∀ r ∈ H₁, r.Nonempty) (hne₂ : ∀ r ∈ H₂, r.Nonempty)
    (hshare : (H₁.biUnion id ∩ H₂.biUnion id).card ≤ 1)
    (h₁ : ∀ H' ⊆ H₁, a * setTau H' ≤ b * setNu H')
    (h₂ : ∀ H' ⊆ H₂, a * setTau H' ≤ b * setNu H') :
    (∀ H ⊆ H₁ ∪ H₂, a * setTau H ≤ b * setNu H) ∧
    (∀ H ⊆ H₁ ∪ H₂, ∀ c : Col → ℕ, (∀ e, c e ≤ 1) →
      a * setTauBin H c ≤ b * setNuBin H c) := by
  have hunw : ∀ H ⊆ H₁ ∪ H₂, a * setTau H ≤ b * setNu H := by
    intro H hH
    let A₁ := H ∩ H₁
    let A₂ := H ∩ H₂
    have hA1_sub : A₁ ⊆ H₁ := Finset.inter_subset_right
    have hA2_sub : A₂ ⊆ H₂ := Finset.inter_subset_right
    have hH_eq : H = A₁ ∪ A₂ := by
      ext r
      simp only [A₁, A₂, Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hr => by rcases Finset.mem_union.mp (hH hr) with h1 | h2 <;> [exact Or.inl ⟨hr, h1⟩; exact Or.inr ⟨hr, h2⟩],
        fun h => by rcases h with ⟨hr, _⟩ | ⟨hr, _⟩ <;> exact hr⟩
    have hneA1 : ∀ r ∈ A₁, r.Nonempty := fun r hr => hne₁ r (hA1_sub hr)
    have hneA2 : ∀ r ∈ A₂, r.Nonempty := fun r hr => hne₂ r (hA2_sub hr)
    let Sh := A₁.biUnion id ∩ A₂.biUnion id
    have hSh_le : Sh.card ≤ 1 := by
      refine (Finset.card_le_card ?_).trans hshare
      exact Finset.inter_subset_inter
        (Finset.biUnion_subset_biUnion_of_subset_left id hA1_sub)
        (Finset.biUnion_subset_biUnion_of_subset_left id hA2_sub)
    by_cases hSh_emp : Sh = ∅
    · have hdisj : ∀ r₁ ∈ A₁, ∀ r₂ ∈ A₂, Disjoint r₁ r₂ := by
        intro r₁ hr1 r₂ hr2
        rw [Finset.disjoint_left]
        intro e he1 he2
        have hmem : e ∈ Sh := Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r₁, hr1, he1⟩, Finset.mem_biUnion.mpr ⟨r₂, hr2, he2⟩⟩
        rw [hSh_emp] at hmem
        exact Finset.notMem_empty e hmem
      have htau : setTau H ≤ setTau A₁ + setTau A₂ := by
        rw [hH_eq]; exact setTau_union_le hneA1 hneA2
      have hnu : setNu A₁ + setNu A₂ ≤ setNu H :=
        setNu_add_le_of_disjoint_cols Finset.inter_subset_left Finset.inter_subset_left hneA1 hdisj
      have hb1 := h₁ A₁ hA1_sub
      have hb2 := h₂ A₂ hA2_sub
      have hmul : a * setTau H ≤ a * setTau A₁ + a * setTau A₂ := by
        calc a * setTau H ≤ a * (setTau A₁ + setTau A₂) := Nat.mul_le_mul_left a htau
          _ = a * setTau A₁ + a * setTau A₂ := Nat.mul_add a _ _
      have hmul2 : b * setNu A₁ + b * setNu A₂ ≤ b * setNu H := by
        calc b * setNu A₁ + b * setNu A₂ = b * (setNu A₁ + setNu A₂) := (Nat.mul_add b _ _).symm
          _ ≤ b * setNu H := Nat.mul_le_mul_left b hnu
      omega
    · have hSh_card : Sh.card = 1 := by
        have hpos : 0 < Sh.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSh_emp)
        omega
      obtain ⟨e₀, hSh_eq⟩ := Finset.card_eq_one.mp hSh_card
      let A₁m := A₁.filter fun r => e₀ ∉ r
      let A₂m := A₂.filter fun r => e₀ ∉ r
      have hA1m_sub : A₁m ⊆ H₁ := (Finset.filter_subset _ _).trans hA1_sub
      have hA2m_sub : A₂m ⊆ H₂ := (Finset.filter_subset _ _).trans hA2_sub
      have hdisj_1m_2 : ∀ r₁ ∈ A₁m, ∀ r₂ ∈ A₂, Disjoint r₁ r₂ := by
        intro r₁ hr1 r₂ hr2
        obtain ⟨hr1A, hnot⟩ := Finset.mem_filter.mp hr1
        rw [Finset.disjoint_left]
        intro e he1 he2
        have hmem : e ∈ Sh := Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r₁, hr1A, he1⟩, Finset.mem_biUnion.mpr ⟨r₂, hr2, he2⟩⟩
        rw [hSh_eq, Finset.mem_singleton] at hmem
        exact hnot (hmem ▸ he1)
      have hdisj_1_2m : ∀ r₁ ∈ A₁, ∀ r₂ ∈ A₂m, Disjoint r₁ r₂ := by
        intro r₁ hr1 r₂ hr2
        obtain ⟨hr2A, hnot⟩ := Finset.mem_filter.mp hr2
        rw [Finset.disjoint_left]
        intro e he1 he2
        have hmem : e ∈ Sh := Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨r₁, hr1, he1⟩, Finset.mem_biUnion.mpr ⟨r₂, hr2A, he2⟩⟩
        rw [hSh_eq, Finset.mem_singleton] at hmem
        exact hnot (hmem ▸ he2)
      have hnu_mm : setNu A₁m + setNu A₂m ≤ setNu H :=
        setNu_add_le_of_disjoint_cols ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
          ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
          (fun r hr => hneA1 r (Finset.mem_filter.mp hr).1)
          (fun r₁ h1 r₂ h2 => hdisj_1m_2 r₁ h1 r₂ (Finset.mem_filter.mp h2).1)
      have hnu_1_2m : setNu A₁ + setNu A₂m ≤ setNu H :=
        setNu_add_le_of_disjoint_cols Finset.inter_subset_left
          ((Finset.filter_subset _ _).trans Finset.inter_subset_left) hneA1 hdisj_1_2m
      have hnu_1m_2 : setNu A₁m + setNu A₂ ≤ setNu H :=
        setNu_add_le_of_disjoint_cols ((Finset.filter_subset _ _).trans Finset.inter_subset_left)
          Finset.inter_subset_left (fun r hr => hneA1 r (Finset.mem_filter.mp hr).1) hdisj_1m_2
      have hle1 : setNu A₁m ≤ setNu A₁ := setNu_mono (Finset.filter_subset _ _)
      have hle2 : setNu A₂m ≤ setNu A₂ := setNu_mono (Finset.filter_subset _ _)
      by_cases hdrop : setNu A₁m < setNu A₁ ∨ setNu A₂m < setNu A₂
      · have hnu_drop : setNu A₁m + setNu A₂m + 1 ≤ setNu H := by
          rcases hdrop with h | h <;> omega
        obtain ⟨C₁, hC₁, hc1⟩ := exists_min_setCover (H := A₁m) (fun r hr => hneA1 r (Finset.mem_filter.mp hr).1)
        obtain ⟨C₂, hC₂, hc2⟩ := exists_min_setCover (H := A₂m) (fun r hr => hneA2 r (Finset.mem_filter.mp hr).1)
        have hcov : IsSetCover H (insert e₀ (C₁ ∪ C₂)) := by
          intro r hr
          rw [hH_eq] at hr
          by_cases he0 : e₀ ∈ r
          · exact ⟨e₀, Finset.mem_insert_self _ _, he0⟩
          · rcases Finset.mem_union.mp hr with h1 | h2
            · obtain ⟨e, heC, her⟩ := hC₁ r (Finset.mem_filter.mpr ⟨h1, he0⟩)
              exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_union_left _ heC), her⟩
            · obtain ⟨e, heC, her⟩ := hC₂ r (Finset.mem_filter.mpr ⟨h2, he0⟩)
              exact ⟨e, Finset.mem_insert_of_mem (Finset.mem_union_right _ heC), her⟩
        have htau_drop : setTau H ≤ 1 + setTau A₁m + setTau A₂m := by
          calc setTau H ≤ (insert e₀ (C₁ ∪ C₂)).card := setTau_le_card hcov
            _ ≤ (C₁ ∪ C₂).card + 1 := Finset.card_insert_le _ _
            _ ≤ C₁.card + C₂.card + 1 := by have := Finset.card_union_le C₁ C₂; omega
            _ = 1 + setTau A₁m + setTau A₂m := by rw [hc1, hc2]; omega
        have hb1 := h₁ A₁m hA1m_sub
        have hb2 := h₂ A₂m hA2m_sub
        have hmul1 : a * setTau H ≤ a + a * setTau A₁m + a * setTau A₂m := by
          calc a * setTau H ≤ a * (1 + setTau A₁m + setTau A₂m) := Nat.mul_le_mul_left a htau_drop
            _ = a + a * setTau A₁m + a * setTau A₂m := by ring
        have hmul2 : b + b * setNu A₁m + b * setNu A₂m ≤ b * setNu H := by
          calc b + b * setNu A₁m + b * setNu A₂m
              = b * (setNu A₁m + setNu A₂m + 1) := by ring
            _ ≤ b * setNu H := Nat.mul_le_mul_left b hnu_drop
        omega
      · push Not at hdrop
        have heq1 : setNu A₁m = setNu A₁ := le_antisymm hle1 hdrop.1
        have heq2 : setNu A₂m = setNu A₂ := le_antisymm hle2 hdrop.2
        have htau : setTau H ≤ setTau A₁ + setTau A₂ := by
          rw [hH_eq]; exact setTau_union_le hneA1 hneA2
        have hb1 := h₁ A₁ hA1_sub
        have hb2 := h₂ A₂ hA2_sub
        have hmul1 : a * setTau H ≤ a * setTau A₁ + a * setTau A₂ := by
          calc a * setTau H ≤ a * (setTau A₁ + setTau A₂) := Nat.mul_le_mul_left a htau
            _ = a * setTau A₁ + a * setTau A₂ := Nat.mul_add a _ _
        have hmul2 : b * setNu A₁ + b * setNu A₂ ≤ b * setNu H := by
          rw [← heq1, ← heq2]
          calc b * setNu A₁m + b * setNu A₂m = b * (setNu A₁m + setNu A₂m) := (Nat.mul_add b _ _).symm
            _ ≤ b * setNu H := Nat.mul_le_mul_left b hnu_mm
        omega
  refine ⟨hunw, fun H hH c hc => ?_⟩
  have hneH : ∀ r ∈ H, r.Nonempty := fun r hr => by
    rcases Finset.mem_union.mp (hH hr) with h1 | h2
    · exact hne₁ r h1
    · exact hne₂ r h2
  rw [setTauBin_eq_setTau_filter hneH hc]
  exact hunw (H.filter fun r => ∀ e ∈ r, 1 ≤ c e) ((Finset.filter_subset _ _).trans hH)

end AbstractSetSystems

/-! ### Matrix–Boolean Support Correspondence & General `(a, b)` Matrix 1-Column Gluing -/

section MatrixBooleanBridge

/-- For any `{0, 1}` matrix `M : Matrix R C ℤ` with nonempty rows and any binary column
cost/capacity vector `c : C → {0, 1}`, `tauInt M c 1` equals the minimum cardinality of a
column subset `S : Finset C` covering every row that avoids all zero-cost columns. -/
theorem tauInt_eq_min_finsetCover_bin {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (M : Matrix R C ℤ) (h01 : ∀ r j, M r j = 0 ∨ M r j = 1)
    (hne : ∀ r : R, ∃ j : C, M r j = 1)
    (c : C → ℕ) (hc : ∀ j, c j ≤ 1) :
    tauInt M c (fun _ => 1) =
      sInf {k : ℕ | ∃ S : Finset C,
        (∀ r : R, (∀ j : C, M r j = 1 → 1 ≤ c j) → ∃ j ∈ S, M r j = 1) ∧ S.card = k} := by
  let S_rhs := {k : ℕ | ∃ S : Finset C,
    (∀ r : R, (∀ j : C, M r j = 1 → 1 ≤ c j) → ∃ j ∈ S, M r j = 1) ∧ S.card = k}
  have hrhs_ne : S_rhs.Nonempty :=
    ⟨(Finset.univ : Finset C).card, Finset.univ, fun r _ => by
      obtain ⟨j, hj⟩ := hne r; exact ⟨j, Finset.mem_univ j, hj⟩, rfl⟩
  have hlhs_ne : {v : ℕ | ∃ x : C → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ j : C, c j * x j = v}.Nonempty :=
    ⟨∑ j : C, c j, fun _ => 1, fun r => by
      obtain ⟨j₀, hj₀⟩ := hne r
      calc (1 : ℤ) = M r j₀ * 1 := by rw [hj₀, mul_one]
        _ ≤ ∑ j : C, M r j * (1 : ℤ) :=
            Finset.single_le_sum (f := fun j : C => M r j * (1 : ℤ))
              (fun j _ => mul_nonneg (by rcases h01 r j with h | h <;> omega) (by norm_num))
              (Finset.mem_univ j₀),
      by simp⟩
  apply le_antisymm
  · obtain ⟨S, hS, hScard⟩ := Nat.sInf_mem hrhs_ne
    let x : C → ℕ := fun j => if j ∈ S ∨ c j = 0 then 1 else 0
    have hx_cov : IsIntCover M (fun _ => 1) x := fun r => by
      by_cases hpos : ∀ j : C, M r j = 1 → 1 ≤ c j
      · obtain ⟨j₀, hj₀S, hj₀M⟩ := hS r hpos
        have hx1 : x j₀ = 1 := by simp [x, hj₀S]
        calc (1 : ℤ) = M r j₀ * (x j₀ : ℤ) := by rw [hj₀M, hx1]; norm_num
          _ ≤ ∑ j : C, M r j * (x j : ℤ) :=
              Finset.single_le_sum (f := fun j : C => M r j * (x j : ℤ))
                (fun j _ => mul_nonneg (by rcases h01 r j with h | h <;> omega)
                  (Int.natCast_nonneg _)) (Finset.mem_univ j₀)
      · push Not at hpos
        obtain ⟨j₀, hj₀M, hj₀c⟩ := hpos
        have hc0 : c j₀ = 0 := by omega
        have hx1 : x j₀ = 1 := by simp [x, hc0]
        calc (1 : ℤ) = M r j₀ * (x j₀ : ℤ) := by rw [hj₀M, hx1]; norm_num
          _ ≤ ∑ j : C, M r j * (x j : ℤ) :=
              Finset.single_le_sum (f := fun j : C => M r j * (x j : ℤ))
                (fun j _ => mul_nonneg (by rcases h01 r j with h | h <;> omega)
                  (Int.natCast_nonneg _)) (Finset.mem_univ j₀)
    have hcost : ∑ j : C, c j * x j ≤ S.card := by
      calc ∑ j : C, c j * x j
          ≤ ∑ j : C, if j ∈ S then 1 else 0 := Finset.sum_le_sum fun j _ => by
              dsimp only [x]
              by_cases hjS : j ∈ S
              · simp only [hjS, true_or, ↓reduceIte, mul_one]; exact hc j
              · by_cases hc0 : c j = 0
                · simp [hjS, hc0]
                · simp [hjS, hc0]
        _ = S.card := by simp
    have hle : tauInt M c (fun _ => 1) ≤ ∑ j : C, c j * x j :=
      Nat.sInf_le ⟨x, hx_cov, rfl⟩
    exact hle.trans (hcost.trans (le_of_eq hScard))
  · obtain ⟨x, hx, hopt⟩ := Nat.sInf_mem hlhs_ne
    let S : Finset C := Finset.univ.filter fun j => 1 ≤ c j ∧ 1 ≤ x j
    have hS_cov : ∀ r : R, (∀ j : C, M r j = 1 → 1 ≤ c j) → ∃ j ∈ S, M r j = 1 := by
      intro r hrpos
      by_contra hno
      push Not at hno
      have hzero : ∑ j : C, M r j * (x j : ℤ) = 0 := Finset.sum_eq_zero fun j _ => by
        rcases h01 r j with h0 | h1
        · simp [h0]
        · have hnot : j ∉ S := fun hjS => hno j hjS h1
          have hcpos : 1 ≤ c j := hrpos j h1
          have hx0 : x j = 0 := by
            by_contra hxne
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcpos, by omega⟩)
          simp [hx0]
      have hr : (1 : ℤ) ≤ ∑ j : C, M r j * (x j : ℤ) := hx r
      rw [hzero] at hr
      omega
    have hcard : S.card ≤ ∑ j : C, c j * x j := by
      calc S.card = ∑ j : C, if 1 ≤ c j ∧ 1 ≤ x j then 1 else 0 := by simp [S]
        _ ≤ ∑ j : C, c j * x j := Finset.sum_le_sum fun j _ => by
            split_ifs with h
            · exact Nat.mul_pos h.1 h.2
            · exact Nat.zero_le _
    exact (Nat.sInf_le (s := S_rhs) ⟨S, hS_cov, rfl⟩).trans (hcard.trans (le_of_eq hopt))

/-- Predicate for a valid pairwise-column-disjoint row subset of a `{0, 1}` matrix avoiding
zero-capacity columns. -/
def ValidMatrixRowPacking {R C : Type*} (M : Matrix R C ℤ) (c : C → ℕ) (P : Finset R) : Prop :=
  (∀ r ∈ P, ∀ j : C, M r j = 1 → 1 ≤ c j) ∧
  (∀ r₁ ∈ P, ∀ r₂ ∈ P, r₁ ≠ r₂ → ∀ j : C, ¬(M r₁ j = 1 ∧ M r₂ j = 1))

/-- For any `{0, 1}` matrix `M : Matrix R C ℤ` with nonempty rows and any binary column
capacity vector `c : C → {0, 1}`, `nuInt M c 1` equals the maximum cardinality of a
pairwise-column-disjoint row subset avoiding all zero-capacity columns. -/
theorem nuInt_eq_max_finsetPacking_bin {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (M : Matrix R C ℤ) (h01 : ∀ r j, M r j = 0 ∨ M r j = 1)
    (hne : ∀ r : R, ∃ j : C, M r j = 1)
    (c : C → ℕ) (hc : ∀ j, c j ≤ 1) :
    nuInt M c (fun _ => 1) =
      ((Finset.univ : Finset R).powerset.filter (ValidMatrixRowPacking M c)).sup Finset.card := by
  have hbdd : BddAbove {v : ℕ | ∃ y : R → ℕ, IsIntPacking M c y ∧ ∑ r : R, 1 * y r = v} := by
    refine ⟨∑ j : C, c j, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    have hcast : ((∑ r : R, 1 * y r : ℕ) : ℤ) ≤ ((∑ j : C, c j : ℕ) : ℤ) := by
      simp only [one_mul, Nat.cast_sum]
      calc ∑ r : R, (y r : ℤ)
          ≤ ∑ r : R, ∑ j : C, M r j * (y r : ℤ) := Finset.sum_le_sum fun r _ => by
            obtain ⟨j₀, hj₀⟩ := hne r
            calc (y r : ℤ) = M r j₀ * (y r : ℤ) := by rw [hj₀, one_mul]
              _ ≤ ∑ j : C, M r j * (y r : ℤ) :=
                  Finset.single_le_sum (f := fun j : C => M r j * (y r : ℤ))
                    (fun j _ => mul_nonneg (by rcases h01 r j with h | h <;> omega)
                      (Int.natCast_nonneg _)) (Finset.mem_univ j₀)
        _ = ∑ j : C, ∑ r : R, M r j * (y r : ℤ) := Finset.sum_comm
        _ ≤ ∑ j : C, (c j : ℤ) := Finset.sum_le_sum fun j _ => hy j
    exact_mod_cast hcast
  apply le_antisymm
  · refine csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ ?_
    rintro v ⟨y, hy, rfl⟩
    have hy_le1 : ∀ r : R, y r ≤ 1 := fun r => by
      obtain ⟨j₀, hj₀⟩ := hne r
      have h1 : (y r : ℤ) ≤ ∑ r' : R, M r' j₀ * (y r' : ℤ) := by
        calc (y r : ℤ) = M r j₀ * (y r : ℤ) := by rw [hj₀, one_mul]
          _ ≤ ∑ r' : R, M r' j₀ * (y r' : ℤ) :=
              Finset.single_le_sum (f := fun r' : R => M r' j₀ * (y r' : ℤ))
                (fun r' _ => mul_nonneg (by rcases h01 r' j₀ with h | h <;> omega)
                  (Int.natCast_nonneg _)) (Finset.mem_univ r)
      have h2 := hy j₀
      have h3 := hc j₀
      omega
    let P : Finset R := Finset.univ.filter fun r => 1 ≤ y r
    have hP_val : ValidMatrixRowPacking M c P := by
      refine ⟨fun r hr j hMj => ?_, fun r₁ hr1 r₂ hr2 hne_r j ⟨h1, h2⟩ => ?_⟩
      · have hy1 : 1 ≤ y r := (Finset.mem_filter.mp hr).2
        have hle : (y r : ℤ) ≤ (c j : ℤ) := by
          calc (y r : ℤ) = M r j * (y r : ℤ) := by rw [hMj, one_mul]
            _ ≤ ∑ r' : R, M r' j * (y r' : ℤ) :=
                Finset.single_le_sum (f := fun r' : R => M r' j * (y r' : ℤ))
                  (fun r' _ => mul_nonneg (by rcases h01 r' j with h | h <;> omega)
                    (Int.natCast_nonneg _)) (Finset.mem_univ r)
            _ ≤ (c j : ℤ) := hy j
        omega
      · have hy1 : 1 ≤ y r₁ := (Finset.mem_filter.mp hr1).2
        have hy2 : 1 ≤ y r₂ := (Finset.mem_filter.mp hr2).2
        have hsum2 : (y r₁ : ℤ) + (y r₂ : ℤ) ≤ ∑ r' : R, M r' j * (y r' : ℤ) := by
          have hsub : ({r₁, r₂} : Finset R) ⊆ Finset.univ := Finset.subset_univ _
          calc (y r₁ : ℤ) + (y r₂ : ℤ)
              = ∑ r' ∈ ({r₁, r₂} : Finset R), M r' j * (y r' : ℤ) := by
                rw [Finset.sum_pair hne_r, h1, h2, one_mul, one_mul]
            _ ≤ ∑ r' : R, M r' j * (y r' : ℤ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun r' _ _ =>
                  mul_nonneg (by rcases h01 r' j with h | h <;> omega) (Int.natCast_nonneg _)
        have hcj := hy j
        have hcle := hc j
        omega
    have hsum_eq : ∑ r : R, 1 * y r = P.card := by
      calc ∑ r : R, 1 * y r = ∑ r : R, if 1 ≤ y r then 1 else 0 :=
            Finset.sum_congr rfl fun r _ => by have := hy_le1 r; split_ifs <;> omega
        _ = P.card := by simp [P]
    rw [hsum_eq]
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ P), hP_val⟩)
  · refine Finset.sup_le fun P hP => ?_
    have hP_val : ValidMatrixRowPacking M c P := (Finset.mem_filter.mp hP).2
    let y : R → ℕ := fun r => if r ∈ P then 1 else 0
    have hy_pack : IsIntPacking M c y := fun j => by
      by_cases hex : ∃ r ∈ P, M r j = 1
      · obtain ⟨r₀, hr₀P, hr₀M⟩ := hex
        have huniq : ∀ r : R, r ≠ r₀ → M r j * (y r : ℤ) = 0 := fun r hr => by
          by_cases hrP : r ∈ P
          · rcases h01 r j with h0 | h1
            · simp [h0]
            · exact (hP_val.2 r hrP r₀ hr₀P hr j ⟨h1, hr₀M⟩).elim
          · simp [y, hrP]
        rw [Finset.sum_eq_single r₀ (fun r _ hr => huniq r hr) (fun h => (h (Finset.mem_univ r₀)).elim)]
        have hcpos : 1 ≤ c j := hP_val.1 r₀ hr₀P j hr₀M
        simp only [y, hr₀P, ↓reduceIte, hr₀M, Nat.cast_one, mul_one]
        omega
      · push Not at hex
        have hzero : ∑ r : R, M r j * (y r : ℤ) = 0 := Finset.sum_eq_zero fun r _ => by
          by_cases hrP : r ∈ P
          · rcases h01 r j with h0 | h1
            · simp [h0]
            · exact (hex r hrP h1).elim
          · simp [y, hrP]
        rw [hzero]
        exact Int.natCast_nonneg _
    have hval : ∑ r : R, 1 * y r = P.card := by simp [y]
    exact le_csSup hbdd ⟨y, hy_pack, hval⟩

private lemma bddAbove_intPacking_unit_aux {T A : Type*} [Fintype T] [Fintype A]
    (N : Matrix T A ℤ) (h01N : ∀ t e, N t e = 0 ∨ N t e = 1) (hneN : ∀ t, ∃ e, N t e = 1)
    (c' : A → ℕ) :
    BddAbove {v : ℕ | ∃ y : T → ℕ, IsIntPacking N c' y ∧ ∑ t, 1 * y t = v} := by
  refine ⟨∑ e : A, c' e, ?_⟩
  rintro v ⟨y, hy, rfl⟩
  have hcast : ((∑ t : T, 1 * y t : ℕ) : ℤ) ≤ ((∑ e : A, c' e : ℕ) : ℤ) := by
    simp only [one_mul, Nat.cast_sum]
    calc ∑ t : T, (y t : ℤ)
        ≤ ∑ t : T, ∑ e : A, N t e * (y t : ℤ) := Finset.sum_le_sum fun t _ => by
          obtain ⟨e', he'⟩ := hneN t
          calc (y t : ℤ) = N t e' * (y t : ℤ) := by rw [he', one_mul]
            _ ≤ ∑ e : A, N t e * (y t : ℤ) :=
                Finset.single_le_sum (f := fun e : A => N t e * (y t : ℤ))
                  (fun e _ => mul_nonneg (by rcases h01N t e with h | h <;> omega)
                    (Int.natCast_nonneg _)) (Finset.mem_univ e')
      _ = ∑ e : A, ∑ t : T, N t e * (y t : ℤ) := Finset.sum_comm
      _ ≤ ∑ e : A, (c' e : ℤ) := Finset.sum_le_sum fun e _ => hy e
  exact_mod_cast hcast

private lemma nuInt_congr_cols_aux {T A : Type*} [Fintype T] [Fintype A]
    (N : Matrix T A ℤ) (w₁ w₂ : A → ℕ)
    (hw : ∀ e : A, (∀ t : T, N t e = 0) ∨ w₁ e = w₂ e) :
    nuInt N w₁ (fun _ => 1) = nuInt N w₂ (fun _ => 1) := by
  dsimp only [nuInt]
  refine congrArg sSup (Set.ext fun v => ?_)
  constructor <;> rintro ⟨y, hy, rfl⟩
  · refine ⟨y, fun e => ?_, rfl⟩
    rcases hw e with hz | heq
    · have : ∑ t : T, N t e * (y t : ℤ) = 0 := Finset.sum_eq_zero fun t _ => by simp [hz t]
      rw [this]; exact Int.natCast_nonneg _
    · rw [← heq]; exact hy e
  · refine ⟨y, fun e => ?_, rfl⟩
    rcases hw e with hz | heq
    · have : ∑ t : T, N t e * (y t : ℤ) = 0 := Finset.sum_eq_zero fun t _ => by simp [hz t]
      rw [this]; exact Int.natCast_nonneg _
    · rw [heq]; exact hy e

private lemma exists_opt_unit_cover_aux {T A : Type*} [Fintype T] [Fintype A]
    (N : Matrix T A ℤ) (h01N : ∀ t e, N t e = 0 ∨ N t e = 1) (hneN : ∀ t, ∃ e, N t e = 1)
    (w : A → ℕ) :
    ∃ x : A → ℕ, (∀ e, x e ≤ 1) ∧ IsIntCover N (fun _ => 1) x ∧
      ∑ e : A, w e * x e = tauInt N w (fun _ => 1) := by
  have hcov_ne : {v : ℕ | ∃ x : A → ℕ, IsIntCover N (fun _ => 1) x ∧ ∑ e, w e * x e = v}.Nonempty :=
    ⟨∑ e : A, w e, fun _ => 1, fun t => by
      obtain ⟨e', he'⟩ := hneN t
      calc (1 : ℤ) = N t e' * 1 := by rw [he', mul_one]
        _ ≤ ∑ e : A, N t e * (1 : ℤ) :=
            Finset.single_le_sum (f := fun e : A => N t e * (1 : ℤ))
              (fun e _ => mul_nonneg (by rcases h01N t e with h | h <;> omega) (by norm_num))
              (Finset.mem_univ e'),
      by simp⟩
  obtain ⟨x, hx, hopt⟩ := Nat.sInf_mem hcov_ne
  let xc : A → ℕ := fun e => min (x e) 1
  have hxc : IsIntCover N (fun _ => 1) xc := fun t => by
    by_cases hex : ∃ e : A, N t e = 1 ∧ 1 ≤ x e
    · obtain ⟨e', he', hx'⟩ := hex
      have hxc1 : xc e' = 1 := by dsimp only [xc]; omega
      calc (1 : ℤ) = N t e' * (xc e' : ℤ) := by rw [he', hxc1]; norm_num
        _ ≤ ∑ e : A, N t e * (xc e : ℤ) :=
            Finset.single_le_sum (f := fun e : A => N t e * (xc e : ℤ))
              (fun e _ => mul_nonneg (by rcases h01N t e with h | h <;> omega)
                (Int.natCast_nonneg _)) (Finset.mem_univ e')
    · push Not at hex
      have hz : ∑ e : A, N t e * (x e : ℤ) = 0 := Finset.sum_eq_zero fun e _ => by
        rcases h01N t e with h0 | h1
        · simp [h0]
        · have : x e = 0 := by have := hex e h1; omega
          simp [this]
      have h1 : (1 : ℤ) ≤ ∑ e : A, N t e * (x e : ℤ) := hx t
      rw [hz] at h1; omega
  have hle : ∑ e : A, w e * xc e ≤ ∑ e : A, w e * x e :=
    Finset.sum_le_sum fun e _ => Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
  exact ⟨xc, fun e => Nat.min_le_right _ _, hxc,
    le_antisymm (hle.trans (le_of_eq hopt)) (Nat.sInf_le ⟨xc, hxc, rfl⟩)⟩

/-- **General `(a, b)` Binary-Capacity Matrix 1-Column Gluing (`0 < a ≤ b`):**
Direct generalization of `OrientedTuzaThreeHalves.unitCap_sharedArc_tuza_gluing` from `(2, 3)`
to arbitrary `0 < a ≤ b` for any two `{0, 1}` incidence matrices sharing at most one column `e₀`. -/
theorem matrix_oneSharedCol_gluing {T₁ T₂ A : Type*}
    [Fintype T₁] [Fintype T₂] [Fintype A] [DecidableEq T₁] [DecidableEq T₂] [DecidableEq A]
    {a b : ℕ} (_ha : 0 < a) (hab : a ≤ b)
    (M₁ : Matrix T₁ A ℤ) (M₂ : Matrix T₂ A ℤ) (e₀ : A)
    (h01₁ : ∀ t e, M₁ t e = 0 ∨ M₁ t e = 1)
    (h01₂ : ∀ t e, M₂ t e = 0 ∨ M₂ t e = 1)
    (hne₁ : ∀ t : T₁, ∃ e : A, M₁ t e = 1)
    (hne₂ : ∀ t : T₂, ∃ e : A, M₂ t e = 1)
    (hshare : ∀ e : A, e ≠ e₀ → (∀ t : T₁, M₁ t e = 0) ∨ (∀ t : T₂, M₂ t e = 0))
    (h₁ : ∀ c' : A → ℕ, (∀ e, c' e ≤ 1) → a * tauInt M₁ c' (fun _ => 1) ≤ b * nuInt M₁ c' (fun _ => 1))
    (h₂ : ∀ c' : A → ℕ, (∀ e, c' e ≤ 1) → a * tauInt M₂ c' (fun _ => 1) ≤ b * nuInt M₂ c' (fun _ => 1))
    (c : A → ℕ) (hc : ∀ e, c e ≤ 1) :
    a * tauInt (Sum.elim M₁ M₂) c (fun _ => 1) ≤ b * nuInt (Sum.elim M₁ M₂) c (fun _ => 1) := by
  let M : Matrix (T₁ ⊕ T₂) A ℤ := Sum.elim M₁ M₂
  have h01M : ∀ t e, M t e = 0 ∨ M t e = 1 := fun t e => by cases t <;> [exact h01₁ _ _; exact h01₂ _ _]
  have hneM : ∀ t, ∃ e, M t e = 1 := fun t => by cases t <;> [exact hne₁ _; exact hne₂ _]
  have hpack_add : ∀ c₁ c₂ : A → ℕ, (∀ e, c₁ e + c₂ e ≤ c e) →
      nuInt M₁ c₁ (fun _ => 1) + nuInt M₂ c₂ (fun _ => 1) ≤ nuInt M c (fun _ => 1) := by
    intro c₁ c₂ hsum
    have hne1 : {v : ℕ | ∃ y : T₁ → ℕ, IsIntPacking M₁ c₁ y ∧ ∑ t, 1 * y t = v}.Nonempty :=
      ⟨0, fun _ => 0, fun _ => by simp, by simp⟩
    have hne2 : {v : ℕ | ∃ y : T₂ → ℕ, IsIntPacking M₂ c₂ y ∧ ∑ t, 1 * y t = v}.Nonempty :=
      ⟨0, fun _ => 0, fun _ => by simp, by simp⟩
    obtain ⟨y₁, hy1, hv1⟩ := Nat.sSup_mem hne1 (bddAbove_intPacking_unit_aux M₁ h01₁ hne₁ c₁)
    obtain ⟨y₂, hy2, hv2⟩ := Nat.sSup_mem hne2 (bddAbove_intPacking_unit_aux M₂ h01₂ hne₂ c₂)
    have hpack : IsIntPacking M c (Sum.elim y₁ y₂) := fun e => by
      rw [Fintype.sum_sum_type]; simp only [M, Sum.elim_inl, Sum.elim_inr]
      have h1 : ∑ r : T₁, M₁ r e * (y₁ r : ℤ) ≤ (c₁ e : ℤ) := hy1 e
      have h2 : ∑ r : T₂, M₂ r e * (y₂ r : ℤ) ≤ (c₂ e : ℤ) := hy2 e
      have hs : (c₁ e : ℤ) + (c₂ e : ℤ) ≤ (c e : ℤ) := by exact_mod_cast hsum e
      change ∑ a₁ : T₁, M₁ a₁ e * (y₁ a₁ : ℤ) + ∑ a₂ : T₂, M₂ a₂ e * (y₂ a₂ : ℤ) ≤ (c e : ℤ)
      linarith
    have hval : ∑ t : T₁ ⊕ T₂, 1 * Sum.elim y₁ y₂ t =
        nuInt M₁ c₁ (fun _ => 1) + nuInt M₂ c₂ (fun _ => 1) := by
      rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
      change ∑ t : T₁, 1 * y₁ t + ∑ t : T₂, 1 * y₂ t = _ + _
      rw [hv1, hv2]; rfl
    exact le_csSup (bddAbove_intPacking_unit_aux M h01M hneM c) ⟨Sum.elim y₁ y₂, hpack, hval⟩
  let c' : A → ℕ := Function.update c e₀ 0
  have hc' : ∀ e, c' e ≤ 1 := fun e => by
    by_cases h : e = e₀ <;> simp [c', h, hc e]
  let c₁ : A → ℕ := fun e => if e = e₀ then c e₀ else if ∀ t : T₂, M₂ t e = 0 then c e else 0
  let c₂ : A → ℕ := fun e => if e = e₀ then 0 else if ∀ t : T₂, M₂ t e = 0 then 0 else c e
  let c₁' : A → ℕ := fun e => if e = e₀ then 0 else if ∀ t : T₂, M₂ t e = 0 then c e else 0
  let c₂' : A → ℕ := fun e => if e = e₀ then c e₀ else if ∀ t : T₂, M₂ t e = 0 then 0 else c e
  have hnu1_eq : nuInt M₁ c₁ (fun _ => 1) = nuInt M₁ c (fun _ => 1) :=
    nuInt_congr_cols_aux M₁ c₁ c fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₁, he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inr (by simp [c₁, he, h2z])
        · exact Or.inl ((hshare e he).resolve_right h2z)
  have hnu2_eq : nuInt M₂ c₂' (fun _ => 1) = nuInt M₂ c (fun _ => 1) :=
    nuInt_congr_cols_aux M₂ c₂' c fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₂', he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inl h2z
        · exact Or.inr (by simp [c₂', he, h2z])
  have hnu1'_eq : nuInt M₁ c₁' (fun _ => 1) = nuInt M₁ c' (fun _ => 1) :=
    nuInt_congr_cols_aux M₁ c₁' c' fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₁', c', he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inr (by simp [c₁', c', he, h2z])
        · exact Or.inl ((hshare e he).resolve_right h2z)
  have hnu2'_eq : nuInt M₂ c₂ (fun _ => 1) = nuInt M₂ c' (fun _ => 1) :=
    nuInt_congr_cols_aux M₂ c₂ c' fun e => by
      by_cases he : e = e₀
      · exact Or.inr (by simp [c₂, c', he])
      · by_cases h2z : ∀ t : T₂, M₂ t e = 0
        · exact Or.inl h2z
        · exact Or.inr (by simp [c₂, c', he, h2z])
  have hpack_avoid : nuInt M₁ c' (fun _ => 1) + nuInt M₂ c' (fun _ => 1) ≤ nuInt M c (fun _ => 1) := by
    rw [← hnu1'_eq, ← hnu2'_eq]
    exact hpack_add c₁' c₂ fun e => by dsimp only [c₁', c₂]; split_ifs <;> omega
  have hpack1 : nuInt M₁ c (fun _ => 1) + nuInt M₂ c' (fun _ => 1) ≤ nuInt M c (fun _ => 1) := by
    rw [← hnu1_eq, ← hnu2'_eq]
    exact hpack_add c₁ c₂ fun e => by dsimp only [c₁, c₂]; split_ifs with h1 <;> (try rw [h1]) <;> omega
  have hpack2 : nuInt M₁ c' (fun _ => 1) + nuInt M₂ c (fun _ => 1) ≤ nuInt M c (fun _ => 1) := by
    rw [← hnu1'_eq, ← hnu2_eq]
    exact hpack_add c₁' c₂' fun e => by dsimp only [c₁', c₂']; split_ifs with h1 <;> (try rw [h1]) <;> omega
  obtain ⟨x₁, _, hx1, ho1⟩ := exists_opt_unit_cover_aux M₁ h01₁ hne₁ c
  obtain ⟨x₂, _, hx2, ho2⟩ := exists_opt_unit_cover_aux M₂ h01₂ hne₂ c
  obtain ⟨x₁', hx1'_le, hx1', ho1'⟩ := exists_opt_unit_cover_aux M₁ h01₁ hne₁ c'
  obtain ⟨x₂', hx2'_le, hx2', ho2'⟩ := exists_opt_unit_cover_aux M₂ h01₂ hne₂ c'
  have hcombine_cov : ∀ (y₁ y₂ : A → ℕ) (z : ℕ),
      IsIntCover M₁ (fun _ => 1) y₁ → IsIntCover M₂ (fun _ => 1) y₂ →
      y₁ e₀ ≤ z → y₂ e₀ ≤ z →
      IsIntCover M (fun _ => 1)
        (fun e => if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e) := by
    intro y₁ y₂ z hy1 hy2 hz1 hz2 t
    let x : A → ℕ := fun e => if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e
    cases t with
    | inl t₁ =>
      calc (1 : ℤ) ≤ ∑ e : A, M₁ t₁ e * (y₁ e : ℤ) := hy1 t₁
        _ ≤ ∑ e : A, M₁ t₁ e * (x e : ℤ) := Finset.sum_le_sum fun e _ => by
            by_cases he : e = e₀
            · subst he; dsimp only [x]; rw [ite_eq_left rfl]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz1)
                (by rcases h01₁ t₁ e with h | h <;> omega)
            · by_cases h2z : ∀ t : T₂, M₂ t e = 0
              · dsimp only [x]; rw [ite_eq_right he, ite_eq_left h2z]
              · rw [(hshare e he).resolve_right h2z t₁]; simp
    | inr t₂ =>
      calc (1 : ℤ) ≤ ∑ e : A, M₂ t₂ e * (y₂ e : ℤ) := hy2 t₂
        _ ≤ ∑ e : A, M₂ t₂ e * (x e : ℤ) := Finset.sum_le_sum fun e _ => by
            by_cases he : e = e₀
            · subst he; dsimp only [x]; rw [ite_eq_left rfl]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hz2)
                (by rcases h01₂ t₂ e with h | h <;> omega)
            · by_cases h2z : ∀ t : T₂, M₂ t e = 0
              · rw [h2z t₂]; simp
              · dsimp only [x]; rw [ite_eq_right he, ite_eq_right h2z]
  have hcombine_cost : ∀ (y₁ y₂ w₁ w₂ : A → ℕ) (z extra : ℕ),
      (∀ e : A, e ≠ e₀ → w₁ e = c e ∧ w₂ e = c e) →
      c e₀ * z ≤ extra + w₁ e₀ * y₁ e₀ + w₂ e₀ * y₂ e₀ →
      ∑ e : A, c e * (if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e) ≤
        extra + ∑ e : A, w₁ e * y₁ e + ∑ e : A, w₂ e * y₂ e := by
    intro y₁ y₂ w₁ w₂ z extra hw hz
    rw [← Finset.add_sum_erase Finset.univ (fun e => c e * (if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e)) (Finset.mem_univ e₀),
      ← Finset.add_sum_erase Finset.univ (fun e => w₁ e * y₁ e) (Finset.mem_univ e₀),
      ← Finset.add_sum_erase Finset.univ (fun e => w₂ e * y₂ e) (Finset.mem_univ e₀),
      ite_eq_left rfl]
    have hrest : ∑ e ∈ Finset.univ.erase e₀,
        c e * (if e = e₀ then z else if ∀ t : T₂, M₂ t e = 0 then y₁ e else y₂ e) ≤
        ∑ e ∈ Finset.univ.erase e₀, (w₁ e * y₁ e + w₂ e * y₂ e) :=
      Finset.sum_le_sum fun e he => by
        have hne := (Finset.mem_erase.mp he).1
        obtain ⟨hw1, hw2⟩ := hw e hne
        rw [ite_eq_right hne, hw1, hw2]
        split_ifs <;> omega
    rw [Finset.sum_add_distrib] at hrest
    omega
  have htau_drop : tauInt M c (fun _ => 1) ≤ c e₀ + tauInt M₁ c' (fun _ => 1) + tauInt M₂ c' (fun _ => 1) := by
    have hxcov := hcombine_cov x₁' x₂' 1 hx1' hx2' (hx1'_le e₀) (hx2'_le e₀)
    have hcost := hcombine_cost x₁' x₂' c' c' 1 (c e₀) (fun e he => by simp [c', he]) (by simp [c'])
    rw [ho1', ho2'] at hcost
    exact (Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v})
      ⟨_, hxcov, rfl⟩).trans hcost
  have htau_sum : tauInt M c (fun _ => 1) ≤ tauInt M₁ c (fun _ => 1) + tauInt M₂ c (fun _ => 1) := by
    have hxcov := hcombine_cov x₁ x₂ (max (x₁ e₀) (x₂ e₀)) hx1 hx2 (le_max_left _ _) (le_max_right _ _)
    have hcost := hcombine_cost x₁ x₂ c c (max (x₁ e₀) (x₂ e₀)) 0 (fun _ _ => ⟨rfl, rfl⟩)
      (by
        have hmax : max (x₁ e₀) (x₂ e₀) ≤ x₁ e₀ + x₂ e₀ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
        calc c e₀ * max (x₁ e₀) (x₂ e₀) ≤ c e₀ * (x₁ e₀ + x₂ e₀) := Nat.mul_le_mul_left _ hmax
          _ = 0 + c e₀ * x₁ e₀ + c e₀ * x₂ e₀ := by ring)
    rw [ho1, ho2, zero_add] at hcost
    exact (Nat.sInf_le (s := {v : ℕ | ∃ x : A → ℕ, IsIntCover M (fun _ => 1) x ∧ ∑ e, c e * x e = v})
      ⟨_, hxcov, rfl⟩).trans hcost
  have hle1 : nuInt M₁ c' (fun _ => 1) ≤ nuInt M₁ c (fun _ => 1) :=
    csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ fun v ⟨y, hy, hvy⟩ =>
      le_csSup (bddAbove_intPacking_unit_aux M₁ h01₁ hne₁ c)
        ⟨y, fun e => (hy e).trans (by dsimp only [c']; by_cases h : e = e₀ <;> simp [h]), hvy⟩
  have hle2 : nuInt M₂ c' (fun _ => 1) ≤ nuInt M₂ c (fun _ => 1) :=
    csSup_le ⟨0, fun _ => 0, fun _ => by simp, by simp⟩ fun v ⟨y, hy, hvy⟩ =>
      le_csSup (bddAbove_intPacking_unit_aux M₂ h01₂ hne₂ c)
        ⟨y, fun e => (hy e).trans (by dsimp only [c']; by_cases h : e = e₀ <;> simp [h]), hvy⟩
  have hb1 := h₁ c hc; have hb2 := h₂ c hc
  have hb1' := h₁ c' hc'; have hb2' := h₂ c' hc'
  change a * tauInt M c (fun _ => 1) ≤ b * nuInt M c (fun _ => 1)
  by_cases hc0 : c e₀ = 0
  · have heq_c : c' = c := funext fun e => by by_cases h : e = e₀ <;> simp [c', h, hc0]
    rw [heq_c] at htau_drop hpack1
    have hmul1 : a * tauInt M c (fun _ => 1) ≤ a * tauInt M₁ c (fun _ => 1) + a * tauInt M₂ c (fun _ => 1) := by
      calc a * tauInt M c (fun _ => 1)
          ≤ a * (tauInt M₁ c (fun _ => 1) + tauInt M₂ c (fun _ => 1)) := Nat.mul_le_mul_left a htau_sum
        _ = a * tauInt M₁ c (fun _ => 1) + a * tauInt M₂ c (fun _ => 1) := Nat.mul_add a _ _
    have hmul2 : b * nuInt M₁ c (fun _ => 1) + b * nuInt M₂ c (fun _ => 1) ≤ b * nuInt M c (fun _ => 1) := by
      calc b * nuInt M₁ c (fun _ => 1) + b * nuInt M₂ c (fun _ => 1)
          = b * (nuInt M₁ c (fun _ => 1) + nuInt M₂ c (fun _ => 1)) := (Nat.mul_add b _ _).symm
        _ ≤ b * nuInt M c (fun _ => 1) := Nat.mul_le_mul_left b hpack1
    omega
  · have hc1 : c e₀ = 1 := by have := hc e₀; omega
    by_cases hdrop : nuInt M₁ c' (fun _ => 1) < nuInt M₁ c (fun _ => 1) ∨
        nuInt M₂ c' (fun _ => 1) < nuInt M₂ c (fun _ => 1)
    · have hnu_drop : nuInt M₁ c' (fun _ => 1) + nuInt M₂ c' (fun _ => 1) + 1 ≤ nuInt M c (fun _ => 1) := by
        rcases hdrop with h | h <;> omega
      rw [hc1] at htau_drop
      have hmul1 : a * tauInt M c (fun _ => 1) ≤
          a + a * tauInt M₁ c' (fun _ => 1) + a * tauInt M₂ c' (fun _ => 1) := by
        calc a * tauInt M c (fun _ => 1)
            ≤ a * (1 + tauInt M₁ c' (fun _ => 1) + tauInt M₂ c' (fun _ => 1)) := Nat.mul_le_mul_left a htau_drop
          _ = a + a * tauInt M₁ c' (fun _ => 1) + a * tauInt M₂ c' (fun _ => 1) := by ring
      have hmul2 : b + b * nuInt M₁ c' (fun _ => 1) + b * nuInt M₂ c' (fun _ => 1) ≤ b * nuInt M c (fun _ => 1) := by
        calc b + b * nuInt M₁ c' (fun _ => 1) + b * nuInt M₂ c' (fun _ => 1)
            = b * (nuInt M₁ c' (fun _ => 1) + nuInt M₂ c' (fun _ => 1) + 1) := by ring
          _ ≤ b * nuInt M c (fun _ => 1) := Nat.mul_le_mul_left b hnu_drop
      omega
    · push Not at hdrop
      have heq1 : nuInt M₁ c' (fun _ => 1) = nuInt M₁ c (fun _ => 1) := le_antisymm hle1 hdrop.1
      have heq2 : nuInt M₂ c' (fun _ => 1) = nuInt M₂ c (fun _ => 1) := le_antisymm hle2 hdrop.2
      have hmul1 : a * tauInt M c (fun _ => 1) ≤ a * tauInt M₁ c (fun _ => 1) + a * tauInt M₂ c (fun _ => 1) := by
        calc a * tauInt M c (fun _ => 1)
            ≤ a * (tauInt M₁ c (fun _ => 1) + tauInt M₂ c (fun _ => 1)) := Nat.mul_le_mul_left a htau_sum
          _ = a * tauInt M₁ c (fun _ => 1) + a * tauInt M₂ c (fun _ => 1) := Nat.mul_add a _ _
      have hmul2 : b * nuInt M₁ c (fun _ => 1) + b * nuInt M₂ c (fun _ => 1) ≤ b * nuInt M c (fun _ => 1) := by
        rw [← heq1, ← heq2]
        calc b * nuInt M₁ c' (fun _ => 1) + b * nuInt M₂ c' (fun _ => 1)
            = b * (nuInt M₁ c' (fun _ => 1) + nuInt M₂ c' (fun _ => 1)) := (Nat.mul_add b _ _).symm
          _ ≤ b * nuInt M c (fun _ => 1) := Nat.mul_le_mul_left b hpack_avoid
      omega

end MatrixBooleanBridge

/-! ### Selected-Row Directed-Triangle Packing/Covering API (`tauSel`, `nuSel`) -/

section SelectedRows

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Selected-row triangle–arc incidence matrix for `F : Finset (DirTri D)`. -/
noncomputable def selectedMatrix (D : Digraph V) (F : Finset (DirTri D)) :
    Matrix {t : DirTri D // t ∈ F} (Arc D) ℤ :=
  fun t e => c3Matrix D t.1 e

/-- An arc set `C` covers the selected directed-triangle family `F`. -/
def IsTriCover (D : Digraph V) (F : Finset (DirTri D)) (C : Finset (Arc D)) : Prop :=
  ∀ t ∈ F, ∃ e ∈ C, triHasArc D t e

/-- A subset `P ⊆ F` of pairwise arc-disjoint directed triangles. -/
def IsTriPacking (D : Digraph V) (F : Finset (DirTri D)) (P : Finset (DirTri D)) : Prop :=
  P ⊆ F ∧ ∀ t₁ ∈ P, ∀ t₂ ∈ P, t₁ ≠ t₂ → Disjoint (triArcs D t₁) (triArcs D t₂)

/-- Selected-row directed-triangle packing number `ν(F)`. -/
noncomputable def nuSel (D : Digraph V) (F : Finset (DirTri D)) : ℕ :=
  (F.powerset.filter (IsTriPacking D F)).sup Finset.card

/-- Selected-row directed-triangle transversal number `τ(F)`. -/
noncomputable def tauSel (D : Digraph V) (F : Finset (DirTri D)) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Arc D), IsTriCover D F C ∧ C.card = k}

omit [DecidableEq V] in
lemma triArcs_nonempty {D : Digraph V} (t : DirTri D) : (triArcs D t).Nonempty :=
  ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, mem_triArcs.mpr (Or.inl rfl)⟩

lemma triArcs_injective {D : Digraph V} : Function.Injective (triArcs D) := by
  intro t₁ t₂ h
  have ⟨h12, _, _⟩ := dirTri_verts_ne t₁
  let e1 : Arc D := ⟨(t₁.1.1, t₁.1.2.1), t₁.2.1⟩
  let e2 : Arc D := ⟨(t₁.1.2.1, t₁.1.2.2), t₁.2.2.1⟩
  have hne : e1 ≠ e2 := fun heq => h12 (congrArg (fun a : Arc D => a.1.1) heq)
  have h11 : triHasArc D t₁ e1 := Or.inl rfl
  have h12' : triHasArc D t₁ e2 := Or.inr (Or.inl rfl)
  have h21 : triHasArc D t₂ e1 := mem_triArcs.mp (h ▸ mem_triArcs.mpr h11)
  have h22 : triHasArc D t₂ e2 := mem_triArcs.mp (h ▸ mem_triArcs.mpr h12')
  exact dirTri_unique_of_two_arcs_general hne h11 h12' h21 h22

omit [DecidableEq V] in
lemma isTriPacking_empty (D : Digraph V) (F : Finset (DirTri D)) : IsTriPacking D F ∅ :=
  ⟨Finset.empty_subset _, fun _ h => (Finset.notMem_empty _ h).elim⟩

omit [DecidableEq V] in
lemma isTriPacking_subset {D : Digraph V} {F P₁ P₂ : Finset (DirTri D)}
    (hP : IsTriPacking D F P₂) (hsub : P₁ ⊆ P₂) : IsTriPacking D F P₁ :=
  ⟨hsub.trans hP.1, fun t₁ h1 t₂ h2 hne => hP.2 t₁ (hsub h1) t₂ (hsub h2) hne⟩

omit [DecidableEq V] in
lemma card_le_nuSel {D : Digraph V} {F P : Finset (DirTri D)} (hP : IsTriPacking D F P) :
    P.card ≤ nuSel D F :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP.1, hP⟩)

omit [DecidableEq V] in
lemma exists_max_triPacking (D : Digraph V) (F : Finset (DirTri D)) :
    ∃ P : Finset (DirTri D), IsTriPacking D F P ∧ P.card = nuSel D F := by
  have hne : (F.powerset.filter (IsTriPacking D F)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isTriPacking_empty D F⟩⟩
  obtain ⟨P, hP, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨P, (Finset.mem_filter.mp hP).2, hcard.symm⟩

omit [DecidableEq V] in
lemma tauSel_le_card {D : Digraph V} {F : Finset (DirTri D)} {C : Finset (Arc D)}
    (hC : IsTriCover D F C) : tauSel D F ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

omit [DecidableEq V] in
lemma exists_min_triCover (D : Digraph V) (F : Finset (DirTri D)) :
    ∃ C : Finset (Arc D), IsTriCover D F C ∧ C.card = tauSel D F := by
  have hne : {k : ℕ | ∃ C : Finset (Arc D), IsTriCover D F C ∧ C.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset (Arc D)).card, Finset.univ, fun t _ =>
      ⟨⟨(t.1.1, t.1.2.1), t.2.1⟩, Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
  exact Nat.sInf_mem hne

omit [DecidableEq V] in
@[simp]
lemma tauSel_empty (D : Digraph V) : tauSel D ∅ = 0 :=
  Nat.eq_zero_of_le_zero (tauSel_le_card (C := ∅) fun _ h => (Finset.notMem_empty _ h).elim)

omit [DecidableEq V] in
@[simp]
lemma nuSel_empty (D : Digraph V) : nuSel D ∅ = 0 := by
  apply Nat.eq_zero_of_le_zero
  obtain ⟨P, hP, hcard⟩ := exists_max_triPacking D ∅
  rw [← hcard, Finset.subset_empty.mp hP.1, Finset.card_empty]

omit [DecidableEq V] in
lemma nuSel_mono {D : Digraph V} {F₁ F₂ : Finset (DirTri D)} (hsub : F₁ ⊆ F₂) :
    nuSel D F₁ ≤ nuSel D F₂ := by
  obtain ⟨P, hP, hcard⟩ := exists_max_triPacking D F₁
  rw [← hcard]
  exact card_le_nuSel ⟨hP.1.trans hsub, hP.2⟩

omit [DecidableEq V] in
lemma tauSel_mono {D : Digraph V} {F₁ F₂ : Finset (DirTri D)} (hsub : F₁ ⊆ F₂) :
    tauSel D F₁ ≤ tauSel D F₂ := by
  obtain ⟨C, hC, hcard⟩ := exists_min_triCover D F₂
  rw [← hcard]
  exact tauSel_le_card fun t ht => hC t (hsub ht)

/-- Weak duality `ν(F) ≤ τ(F)` for every selected family `F`. -/
lemma nuSel_le_tauSel (D : Digraph V) (F : Finset (DirTri D)) :
    nuSel D F ≤ tauSel D F := by
  obtain ⟨P, hP, hPcard⟩ := exists_max_triPacking D F
  obtain ⟨C, hC, hCcard⟩ := exists_min_triCover D F
  rw [← hPcard, ← hCcard]
  have hex : ∀ t ∈ P, ∃ e ∈ C, triHasArc D t e := fun t ht => hC t (hP.1 ht)
  choose f hf using fun t : {t // t ∈ P} => hex t.1 t.2
  have hinj : Function.Injective f := by
    intro t₁ t₂ heq
    apply Subtype.ext
    by_contra hne
    have hdisj := hP.2 t₁.1 t₁.2 t₂.1 t₂.2 hne
    exact Finset.disjoint_left.mp hdisj
      (mem_triArcs.mpr (hf t₁).2) (mem_triArcs.mpr (heq ▸ (hf t₂).2))
  calc P.card = Fintype.card {t // t ∈ P} := (Fintype.card_coe P).symm
    _ = ((Finset.univ : Finset {t // t ∈ P}).image f).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ C.card := Finset.card_le_card fun e he => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
        exact (hf t).1

/-- Exact correspondence `tauSel D F = setTau (F.image (triArcs D))`. -/
theorem tauSel_eq_setTau (D : Digraph V) (F : Finset (DirTri D)) :
    tauSel D F = setTau (F.image (triArcs D)) := by
  dsimp only [tauSel, setTau]
  refine congrArg sInf (Set.ext fun k => ?_)
  constructor <;> rintro ⟨C, hC, rfl⟩
  · refine ⟨C, fun r hr => ?_, rfl⟩
    obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨e, heC, het⟩ := hC t htF
    exact ⟨e, heC, mem_triArcs.mpr het⟩
  · refine ⟨C, fun t htF => ?_, rfl⟩
    obtain ⟨e, heC, her⟩ := hC (triArcs D t) (Finset.mem_image_of_mem _ htF)
    exact ⟨e, heC, mem_triArcs.mp her⟩

/-- Exact correspondence `nuSel D F = setNu (F.image (triArcs D))`. -/
theorem nuSel_eq_setNu (D : Digraph V) (F : Finset (DirTri D)) :
    nuSel D F = setNu (F.image (triArcs D)) := by
  apply le_antisymm
  · obtain ⟨P, hP, hcard⟩ := exists_max_triPacking D F
    rw [← hcard, ← Finset.card_image_of_injective P triArcs_injective]
    refine card_le_setNu ⟨Finset.image_subset_image hP.1, fun r₁ hr1 r₂ hr2 hne => ?_⟩
    obtain ⟨t₁, ht1, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨t₂, ht2, rfl⟩ := Finset.mem_image.mp hr2
    exact hP.2 t₁ ht1 t₂ ht2 fun heq => hne (congrArg (triArcs D) heq)
  · obtain ⟨Q, hQ, hcard⟩ := exists_max_setPacking (F.image (triArcs D))
    let P : Finset (DirTri D) := F.filter fun t => triArcs D t ∈ Q
    have himg : P.image (triArcs D) = Q := by
      ext r
      simp only [P, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨t, ⟨_, htr⟩, rfl⟩; exact htr
      · intro hrQ
        obtain ⟨t, htF, rfl⟩ := Finset.mem_image.mp (hQ.1 hrQ)
        exact ⟨t, ⟨htF, hrQ⟩, rfl⟩
    have hPcard : P.card = Q.card := by
      rw [← himg, Finset.card_image_of_injective P triArcs_injective]
    rw [← hcard, ← hPcard]
    refine card_le_nuSel ⟨Finset.filter_subset _ _, fun t₁ ht1 t₂ ht2 hne => ?_⟩
    exact hQ.2 (triArcs D t₁) (Finset.mem_filter.mp ht1).2
      (triArcs D t₂) (Finset.mem_filter.mp ht2).2 (fun h => hne (triArcs_injective h))

/-- Exact bridge `tauSel D F = tauInt (selectedMatrix D F) 1 1`. -/
theorem tauSel_eq_tauInt (D : Digraph V) (F : Finset (DirTri D)) :
    tauSel D F = tauInt (selectedMatrix D F) (fun _ => 1) (fun _ => 1) := by
  rw [tauInt_eq_min_finsetCover_bin (selectedMatrix D F)
    (fun t e => c3Matrix_zero_one D t.1 e) (fun t => c3Matrix_row_nonempty D t.1)
    (fun _ => 1) (fun _ => le_rfl)]
  dsimp only [tauSel]
  refine congrArg sInf (Set.ext fun k => ?_)
  constructor <;> rintro ⟨C, hC, rfl⟩
  · refine ⟨C, fun t _ => ?_, rfl⟩
    obtain ⟨e, heC, het⟩ := hC t.1 t.2
    exact ⟨e, heC, by simp [selectedMatrix, c3Matrix, het]⟩
  · refine ⟨C, fun t ht => ?_, rfl⟩
    obtain ⟨e, heC, hm⟩ := hC ⟨t, ht⟩ (fun _ _ => le_rfl)
    refine ⟨e, heC, ?_⟩
    simp only [selectedMatrix, c3Matrix] at hm
    split_ifs at hm with h
    · exact h
    · omega

/-- Exact bridge `nuSel D F = nuInt (selectedMatrix D F) 1 1`. -/
theorem nuSel_eq_nuInt (D : Digraph V) (F : Finset (DirTri D)) :
    nuSel D F = nuInt (selectedMatrix D F) (fun _ => 1) (fun _ => 1) := by
  rw [nuInt_eq_max_finsetPacking_bin (selectedMatrix D F)
    (fun t e => c3Matrix_zero_one D t.1 e) (fun t => c3Matrix_row_nonempty D t.1)
    (fun _ => 1) (fun _ => le_rfl)]
  apply le_antisymm
  · obtain ⟨P, hP, hcard⟩ := exists_max_triPacking D F
    let Psub : Finset {t : DirTri D // t ∈ F} := Finset.univ.filter fun t => t.1 ∈ P
    have hPsub_card : Psub.card = P.card :=
      Finset.card_bij (fun t _ => t.1) (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, hP.1 ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)
    rw [← hcard, ← hPsub_card]
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun _ _ _ _ => le_rfl,
        fun t₁ ht1 t₂ ht2 hne e ⟨h1, h2⟩ => ?_⟩)
    have h1' : triHasArc D t₁.1 e := by
      simp only [selectedMatrix, c3Matrix] at h1; split_ifs at h1 with h; exact h; omega
    have h2' : triHasArc D t₂.1 e := by
      simp only [selectedMatrix, c3Matrix] at h2; split_ifs at h2 with h; exact h; omega
    exact Finset.disjoint_left.mp
      (hP.2 t₁.1 (Finset.mem_filter.mp ht1).2 t₂.1 (Finset.mem_filter.mp ht2).2
        (fun h => hne (Subtype.ext h)))
      (mem_triArcs.mpr h1') (mem_triArcs.mpr h2')
  · refine Finset.sup_le fun Psub hPsub => ?_
    have hvalid := (Finset.mem_filter.mp hPsub).2.2
    let P : Finset (DirTri D) := Psub.image Subtype.val
    have hPcard : P.card = Psub.card := Finset.card_image_of_injective _ Subtype.val_injective
    rw [← hPcard]
    refine card_le_nuSel ⟨fun t ht => ?_, fun t₁ ht1 t₂ ht2 hne => ?_⟩
    · obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp ht; exact t'.2
    · obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp ht1
      obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp ht2
      rw [Finset.disjoint_left]
      intro e he1 he2
      exact hvalid s₁ hs1 s₂ hs2 (fun h => hne (congrArg Subtype.val h)) e
        ⟨by simp [selectedMatrix, c3Matrix, mem_triArcs.mp he1],
         by simp [selectedMatrix, c3Matrix, mem_triArcs.mp he2]⟩

/-- Specialization at `F = Finset.univ`: `tauSel D Finset.univ = tauC3 D`. -/
theorem tauSel_univ_eq_tauC3 (D : Digraph V) : tauSel D Finset.univ = tauC3 D := by
  dsimp only [tauC3, tauC3W]
  rw [tauInt_eq_min_finsetCover_bin (c3Matrix D) (c3Matrix_zero_one D) (c3Matrix_row_nonempty D)
    (fun _ => 1) (fun _ => le_rfl)]
  dsimp only [tauSel]
  refine congrArg sInf (Set.ext fun k => ?_)
  constructor <;> rintro ⟨C, hC, rfl⟩
  · refine ⟨C, fun t _ => ?_, rfl⟩
    obtain ⟨e, heC, het⟩ := hC t (Finset.mem_univ t)
    exact ⟨e, heC, by simp [c3Matrix, het]⟩
  · refine ⟨C, fun t _ => ?_, rfl⟩
    obtain ⟨e, heC, hm⟩ := hC t (fun _ _ => le_rfl)
    refine ⟨e, heC, ?_⟩
    simp only [c3Matrix] at hm; split_ifs at hm with h; exact h; omega

/-- Specialization at `F = Finset.univ`: `nuSel D Finset.univ = nuC3 D`. -/
theorem nuSel_univ_eq_nuC3 (D : Digraph V) : nuSel D Finset.univ = nuC3 D := by
  dsimp only [nuC3, nuC3W]
  rw [nuInt_eq_max_finsetPacking_bin (c3Matrix D) (c3Matrix_zero_one D) (c3Matrix_row_nonempty D)
    (fun _ => 1) (fun _ => le_rfl)]
  dsimp only [nuSel]
  congr 1
  ext P
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, IsTriPacking,
    ValidMatrixRowPacking]
  constructor
  · intro hP
    refine ⟨fun _ _ _ _ => le_rfl, fun t₁ h1 t₂ h2 hne e ⟨he1, he2⟩ => ?_⟩
    have h1' : triHasArc D t₁ e := by simp only [c3Matrix] at he1; split_ifs at he1 with h; exact h; omega
    have h2' : triHasArc D t₂ e := by simp only [c3Matrix] at he2; split_ifs at he2 with h; exact h; omega
    exact Finset.disjoint_left.mp (hP t₁ h1 t₂ h2 hne) (mem_triArcs.mpr h1') (mem_triArcs.mpr h2')
  · rintro ⟨_, hP⟩ t₁ h1 t₂ h2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact hP t₁ h1 t₂ h2 hne e
      ⟨by simp [c3Matrix, mem_triArcs.mp he1], by simp [c3Matrix, mem_triArcs.mp he2]⟩

/-- Exact additivity of `tauSel` over arc-disjoint subfamilies. -/
theorem tauSel_union_eq_of_arcDisjoint {D : Digraph V} {F₁ F₂ : Finset (DirTri D)}
    (hdisj : ∀ t₁ ∈ F₁, ∀ t₂ ∈ F₂, Disjoint (triArcs D t₁) (triArcs D t₂)) :
    tauSel D (F₁ ∪ F₂) = tauSel D F₁ + tauSel D F₂ := by
  apply le_antisymm
  · obtain ⟨C₁, hC₁, hc1⟩ := exists_min_triCover D F₁
    obtain ⟨C₂, hC₂, hc2⟩ := exists_min_triCover D F₂
    have hcov : IsTriCover D (F₁ ∪ F₂) (C₁ ∪ C₂) := by
      intro t ht
      rcases Finset.mem_union.mp ht with h1 | h2
      · obtain ⟨e, heC, het⟩ := hC₁ t h1; exact ⟨e, Finset.mem_union_left _ heC, het⟩
      · obtain ⟨e, heC, het⟩ := hC₂ t h2; exact ⟨e, Finset.mem_union_right _ heC, het⟩
    calc tauSel D (F₁ ∪ F₂) ≤ (C₁ ∪ C₂).card := tauSel_le_card hcov
      _ ≤ C₁.card + C₂.card := Finset.card_union_le C₁ C₂
      _ = tauSel D F₁ + tauSel D F₂ := by rw [hc1, hc2]
  · obtain ⟨C, hC, hcard⟩ := exists_min_triCover D (F₁ ∪ F₂)
    let E₁ := F₁.biUnion (triArcs D)
    let E₂ := F₂.biUnion (triArcs D)
    have hdisjE : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨t₁, ht1, het1⟩ := Finset.mem_biUnion.mp he1
      obtain ⟨t₂, ht2, het2⟩ := Finset.mem_biUnion.mp he2
      exact Finset.disjoint_left.mp (hdisj t₁ ht1 t₂ ht2) het1 het2
    have hcov1 : IsTriCover D F₁ (C ∩ E₁) := fun t ht => by
      obtain ⟨e, heC, het⟩ := hC t (Finset.mem_union_left _ ht)
      exact ⟨e, Finset.mem_inter.mpr ⟨heC, Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr het⟩⟩, het⟩
    have hcov2 : IsTriCover D F₂ (C ∩ E₂) := fun t ht => by
      obtain ⟨e, heC, het⟩ := hC t (Finset.mem_union_right _ ht)
      exact ⟨e, Finset.mem_inter.mpr ⟨heC, Finset.mem_biUnion.mpr ⟨t, ht, mem_triArcs.mpr het⟩⟩, het⟩
    have hdisjC : Disjoint (C ∩ E₁) (C ∩ E₂) :=
      hdisjE.mono Finset.inter_subset_right Finset.inter_subset_right
    calc tauSel D F₁ + tauSel D F₂
        ≤ (C ∩ E₁).card + (C ∩ E₂).card := add_le_add (tauSel_le_card hcov1) (tauSel_le_card hcov2)
      _ = ((C ∩ E₁) ∪ (C ∩ E₂)).card := (Finset.card_union_of_disjoint hdisjC).symm
      _ ≤ C.card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      _ = tauSel D (F₁ ∪ F₂) := hcard

/-- Exact additivity of `nuSel` over arc-disjoint subfamilies. -/
theorem nuSel_union_eq_of_arcDisjoint {D : Digraph V} {F₁ F₂ : Finset (DirTri D)}
    (hdisj : ∀ t₁ ∈ F₁, ∀ t₂ ∈ F₂, Disjoint (triArcs D t₁) (triArcs D t₂)) :
    nuSel D (F₁ ∪ F₂) = nuSel D F₁ + nuSel D F₂ := by
  have hdisjF : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    obtain ⟨e, he⟩ := triArcs_nonempty t
    exact Finset.disjoint_left.mp (hdisj t ht1 t ht2) he he
  apply le_antisymm
  · obtain ⟨P, hP, hcard⟩ := exists_max_triPacking D (F₁ ∪ F₂)
    have hsplit : P = (P ∩ F₁) ∪ (P ∩ F₂) := by
      ext t
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun ht => by rcases Finset.mem_union.mp (hP.1 ht) with h1 | h2 <;> [exact Or.inl ⟨ht, h1⟩; exact Or.inr ⟨ht, h2⟩],
        fun h => by rcases h with ⟨ht, _⟩ | ⟨ht, _⟩ <;> exact ht⟩
    have hP1 : IsTriPacking D F₁ (P ∩ F₁) :=
      ⟨Finset.inter_subset_right, fun t₁ h1 t₂ h2 hne =>
        hP.2 t₁ (Finset.mem_inter.mp h1).1 t₂ (Finset.mem_inter.mp h2).1 hne⟩
    have hP2 : IsTriPacking D F₂ (P ∩ F₂) :=
      ⟨Finset.inter_subset_right, fun t₁ h1 t₂ h2 hne =>
        hP.2 t₁ (Finset.mem_inter.mp h1).1 t₂ (Finset.mem_inter.mp h2).1 hne⟩
    rw [← hcard, hsplit, Finset.card_union_of_disjoint
      (hdisjF.mono Finset.inter_subset_right Finset.inter_subset_right)]
    exact add_le_add (card_le_nuSel hP1) (card_le_nuSel hP2)
  · obtain ⟨P₁, hP₁, hc1⟩ := exists_max_triPacking D F₁
    obtain ⟨P₂, hP₂, hc2⟩ := exists_max_triPacking D F₂
    have hP : IsTriPacking D (F₁ ∪ F₂) (P₁ ∪ P₂) := by
      refine ⟨Finset.union_subset (hP₁.1.trans Finset.subset_union_left)
        (hP₂.1.trans Finset.subset_union_right), fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hP₁.2 t₁ h1' t₂ h2' hne
      · exact hdisj t₁ (hP₁.1 h1') t₂ (hP₂.1 h2')
      · exact (hdisj t₂ (hP₁.1 h2') t₁ (hP₂.1 h1')).symm
      · exact hP₂.2 t₁ h1' t₂ h2' hne
    rw [← hc1, ← hc2, ← Finset.card_union_of_disjoint (hdisjF.mono hP₁.1 hP₂.1)]
    exact card_le_nuSel hP

end SelectedRows

/-! ## Section 2: Directed-Triangle Coordinates, Three-Row Exclusion & Theorem 3.1 -/

section ActivePackingExchange

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Given a directed triangle `t` containing arc `(a, b)`, extract its unique third vertex `c`
in cyclic order `a → b → c → a`. -/
lemma dirTri_third_vertex {D : Digraph V} {t : DirTri D} {a b : V} {hab : D.adj a b}
    (h : triHasArc D t ⟨(a, b), hab⟩) :
    ∃ c : V, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.adj b c ∧ D.adj c a ∧
      ∀ e : Arc D, triHasArc D t e ↔ e.1 = (a, b) ∨ e.1 = (b, c) ∨ e.1 = (c, a) := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  rcases h with h1 | h2 | h3
  · rcases Prod.mk.inj h1 with ⟨ha, hb⟩
    refine ⟨t.1.2.2, ha ▸ hb ▸ h12, hb ▸ h23, ha ▸ h31, hb ▸ t.2.2.1, ha ▸ t.2.2.2.1, fun e => ?_⟩
    simp only [triHasArc, ha, hb]
  · rcases Prod.mk.inj h2 with ⟨ha, hb⟩
    refine ⟨t.1.1, ha ▸ hb ▸ h23, hb ▸ h31, ha ▸ h12, hb ▸ t.2.2.2.1, ha ▸ t.2.1, fun e => ?_⟩
    simp only [triHasArc, ha, hb]; tauto
  · rcases Prod.mk.inj h3 with ⟨ha, hb⟩
    refine ⟨t.1.2.1, ha ▸ hb ▸ h31, hb ▸ h12, ha ▸ h23, hb ▸ t.2.1, ha ▸ t.2.2.1, fun e => ?_⟩
    simp only [triHasArc, ha, hb]; tauto

/-- Two directed triangles with the same arc predicate are identical. -/
lemma dirTri_eq_of_triHasArc_iff {D : Digraph V} {t₁ t₂ : DirTri D}
    (h : ∀ e : Arc D, triHasArc D t₁ e ↔ triHasArc D t₂ e) : t₁ = t₂ :=
  triArcs_injective (by ext e; simp [mem_triArcs, h e])

omit [DecidableEq V] in
/-- Two distinct arcs in a directed triangle are consecutive head-to-tail. -/
lemma dirTri_arcs_consecutive {D : Digraph V} {t : DirTri D} {e₁ e₂ : Arc D}
    (hne : e₁ ≠ e₂) (h1 : triHasArc D t e₁) (h2 : triHasArc D t e₂) :
    e₁.1.2 = e₂.1.1 ∨ e₂.1.2 = e₁.1.1 := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
  · left; exact (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm
  · right; exact (congrArg Prod.snd h2).trans (congrArg Prod.fst h1).symm
  · right; exact (congrArg Prod.snd h2).trans (congrArg Prod.fst h1).symm
  · exact (hne (Subtype.ext (h1.trans h2.symm))).elim
  · left; exact (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm
  · left; exact (congrArg Prod.snd h1).trans (congrArg Prod.fst h2).symm
  · right; exact (congrArg Prod.snd h2).trans (congrArg Prod.fst h1).symm
  · exact (hne (Subtype.ext (h1.trans h2.symm))).elim

/-- **Three-Row Pairwise-Distinct-Arc Exclusion (digons allowed):**
If three directed triangles `t₁, t₂, t₃` intersect pairwise on three pairwise distinct arcs
`e₁₂, e₁₃, e₂₃`, then all three triangles must coincide (`t₁ = t₂ ∧ t₁ = t₃`). -/
theorem three_dirTri_eq_of_pairwise_distinct_arcs {D : Digraph V}
    {t₁ t₂ t₃ : DirTri D} {e₁₂ e₁₃ e₂₃ : Arc D}
    (h12_1 : triHasArc D t₁ e₁₂) (h12_2 : triHasArc D t₂ e₁₂)
    (h13_1 : triHasArc D t₁ e₁₃) (h13_3 : triHasArc D t₃ e₁₃)
    (h23_2 : triHasArc D t₂ e₂₃) (h23_3 : triHasArc D t₃ e₂₃)
    (hne1 : e₁₂ ≠ e₁₃) (hne2 : e₁₂ ≠ e₂₃) (hne3 : e₁₃ ≠ e₂₃) :
    t₁ = t₂ ∧ t₁ = t₃ := by
  rcases e₁₂ with ⟨⟨a, b⟩, hab⟩
  obtain ⟨c, hab_ne, hbc_ne, hca_ne, hbc, hca, ht1⟩ := dirTri_third_vertex h12_1
  obtain ⟨d, _, hbd_ne, hda_ne, _, _, ht2⟩ := dirTri_third_vertex h12_2
  have he13_val : e₁₃.1 = (b, c) ∨ e₁₃.1 = (c, a) := by
    rcases (ht1 e₁₃).mp h13_1 with h | h | h
    · exact (hne1 (Subtype.ext h.symm)).elim
    · exact Or.inl h
    · exact Or.inr h
  have he23_t2 : e₂₃.1 = (b, d) ∨ e₂₃.1 = (d, a) := by
    rcases (ht2 e₂₃).mp h23_2 with h | h | h
    · exact (hne2 (Subtype.ext h.symm)).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases he13_val with hbc_eq | hca_eq
  · have h13_3' : triHasArc D t₃ ⟨(b, c), hbc⟩ := by
      have : e₁₃ = ⟨(b, c), hbc⟩ := Subtype.ext hbc_eq
      rwa [← this]
    obtain ⟨f, _, hcf_ne, hfb_ne, _, _, ht3⟩ := dirTri_third_vertex h13_3'
    have he23_t3 : e₂₃.1 = (c, f) ∨ e₂₃.1 = (f, b) := by
      rcases (ht3 e₂₃).mp h23_3 with h | h | h
      · exact (hne3 (Subtype.ext (hbc_eq.trans h.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases he23_t2 with h2 | h2 <;> rcases he23_t3 with h3 | h3
    · exfalso; have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨hbc', _⟩; exact hbc_ne hbc'
    · exfalso; have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨_, hdb⟩; exact hbd_ne hdb.symm
    · have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨hdc, haf⟩
      refine ⟨dirTri_eq_of_triHasArc_iff fun e => ?_, dirTri_eq_of_triHasArc_iff fun e => ?_⟩
      · rw [ht1, ht2, hdc]
      · rw [ht1, ht3, ← haf]; tauto
    · exfalso; have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨_, hab'⟩; exact hab_ne hab'
  · have h13_3' : triHasArc D t₃ ⟨(c, a), hca⟩ := by
      have : e₁₃ = ⟨(c, a), hca⟩ := Subtype.ext hca_eq
      rwa [← this]
    obtain ⟨f, _, haf_ne, hfc_ne, _, _, ht3⟩ := dirTri_third_vertex h13_3'
    have he23_t3 : e₂₃.1 = (a, f) ∨ e₂₃.1 = (f, c) := by
      rcases (ht3 e₂₃).mp h23_3 with h | h | h
      · exact (hne3 (Subtype.ext (hca_eq.trans h.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases he23_t2 with h2 | h2 <;> rcases he23_t3 with h3 | h3
    · exfalso; have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨hba, _⟩; exact hab_ne hba.symm
    · have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨hbf, hdc⟩
      refine ⟨dirTri_eq_of_triHasArc_iff fun e => ?_, dirTri_eq_of_triHasArc_iff fun e => ?_⟩
      · rw [ht1, ht2, hdc]
      · rw [ht1, ht3, ← hbf]; tauto
    · exfalso; have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨_, haf'⟩; exact haf_ne haf'
    · exfalso; have := h2.symm.trans h3; rcases Prod.mk.inj this with ⟨_, hac'⟩; exact hca_ne hac'.symm

/-- **Three-Row Disjointness Corollary (digons allowed):**
If `t₂ ≠ t₁` and `t₃ ≠ t₁` meet `t₁` at two distinct arcs `e₁₂ ≠ e₁₃`, then `t₂` and `t₃`
are arc-disjoint. -/
theorem disjoint_of_distinct_shared_arcs {D : Digraph V}
    {t₁ t₂ t₃ : DirTri D} {e₁₂ e₁₃ : Arc D}
    (h21 : t₂ ≠ t₁) (h31 : t₃ ≠ t₁) (hne : e₁₂ ≠ e₁₃)
    (h12_1 : triHasArc D t₁ e₁₂) (h12_2 : triHasArc D t₂ e₁₂)
    (h13_1 : triHasArc D t₁ e₁₃) (h13_3 : triHasArc D t₃ e₁₃) :
    Disjoint (triArcs D t₂) (triArcs D t₃) := by
  rw [Finset.disjoint_left]
  intro e₂₃ h2 h3
  have h2' := mem_triArcs.mp h2
  have h3' := mem_triArcs.mp h3
  by_cases he1 : e₂₃ = e₁₂
  · subst he1
    exact h31 (dirTri_unique_of_two_arcs_general hne h3' h13_3 h12_1 h13_1)
  · by_cases he2 : e₂₃ = e₁₃
    · subst he2
      exact h21 (dirTri_unique_of_two_arcs_general hne h12_2 h2' h12_1 h13_1)
    · exact h21 (three_dirTri_eq_of_pairwise_distinct_arcs
        h12_1 h12_2 h13_1 h13_3 h2' h3' hne (Ne.symm he1) (Ne.symm he2)).1.symm

/-- A packing `M` in `F` is locally `k`-exchange-maximal if replacing at most `k` members of `M`
cannot yield a strictly larger packing in `F`. -/
def IsLocallyExchangeMax (D : Digraph V) (F M : Finset (DirTri D)) (k : ℕ) : Prop :=
  IsTriPacking D F M ∧
  ∀ P : Finset (DirTri D), IsTriPacking D F P → (M \ P).card ≤ k → P.card ≤ M.card

lemma isLocallyExchangeMax_of_max {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F) (k : ℕ) :
    IsLocallyExchangeMax D F M k :=
  ⟨hM, fun _ hP _ => hmax ▸ card_le_nuSel hP⟩

lemma isLocallyExchangeMax_mono {D : Digraph V} {F M : Finset (DirTri D)} {k₁ k₂ : ℕ}
    (h : IsLocallyExchangeMax D F M k₂) (hle : k₁ ≤ k₂) :
    IsLocallyExchangeMax D F M k₁ :=
  ⟨h.1, fun P hP hk => h.2 P hP (hk.trans hle)⟩

/-- Private competitors of center `I ∈ M` in `F`: triangles outside `M` intersecting `I` and
arc-disjoint from every other center `J ∈ M \ {I}`. -/
noncomputable def privComps (D : Digraph V) (F M : Finset (DirTri D)) (I : DirTri D) :
    Finset (DirTri D) :=
  (F \ M).filter fun P =>
    ¬ Disjoint (triArcs D P) (triArcs D I) ∧
    ∀ J ∈ M, J ≠ I → Disjoint (triArcs D P) (triArcs D J)

/-- Active centers of `M` in `F` (having at least one private competitor). -/
noncomputable def activeCenters (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  M.filter fun I => (privComps D F M I).Nonempty

/-- Inactive centers of `M` in `F` (having no private competitor). -/
noncomputable def inactiveCenters (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  M.filter fun I => ¬ (privComps D F M I).Nonempty

/-- Single-competitor active centers of `M` in `F`. -/
noncomputable def singleCompCenters (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  M.filter fun I => (privComps D F M I).card = 1

lemma activeCenters_add_inactiveCenters (D : Digraph V) (F M : Finset (DirTri D)) :
    (activeCenters D F M).card + (inactiveCenters D F M).card = M.card :=
  Finset.card_filter_add_card_filter_not _

lemma singleCompCenters_subset_activeCenters (D : Digraph V) (F M : Finset (DirTri D)) :
    singleCompCenters D F M ⊆ activeCenters D F M := by
  intro I hI
  obtain ⟨hIM, hcard⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨hIM, Finset.card_pos.mp (by omega)⟩

/-- **Unique Common Anchor Arc Lemma (digons allowed):**
Under local 1-exchange maximality, every active center `I ∈ activeCenters D F M` has a unique
arc `e_I` lying in `I` and in every private competitor of `I`. -/
theorem exists_unique_anchor_of_active {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) {I : DirTri D} (hI : I ∈ activeCenters D F M) :
    ∃! e : Arc D, triHasArc D I e ∧ ∀ P ∈ privComps D F M I, triHasArc D P e := by
  obtain ⟨hIM, hne⟩ := Finset.mem_filter.mp hI
  obtain ⟨P₀, hP₀⟩ := hne
  obtain ⟨hP₀FM, hP₀I, hP₀other⟩ := Finset.mem_filter.mp hP₀
  obtain ⟨hP₀F, hP₀nM⟩ := Finset.mem_sdiff.mp hP₀FM
  obtain ⟨e₀, he₀P₀, he₀I⟩ := Finset.not_disjoint_iff.mp hP₀I
  have he₀P₀' := mem_triArcs.mp he₀P₀
  have he₀I' := mem_triArcs.mp he₀I
  refine ⟨e₀, ⟨he₀I', fun P hP => ?_⟩, fun e ⟨heI, heall⟩ => ?_⟩
  · obtain ⟨hPFM, hPI, hPother⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPF, hPnM⟩ := Finset.mem_sdiff.mp hPFM
    obtain ⟨e, heP, heI⟩ := Finset.not_disjoint_iff.mp hPI
    have heP' := mem_triArcs.mp heP
    have heI' := mem_triArcs.mp heI
    by_cases heq : e = e₀
    · exact heq ▸ heP'
    · exfalso
      have hP₀_ne_I : P₀ ≠ I := fun h => hP₀nM (h ▸ hIM)
      have hP_ne_I : P ≠ I := fun h => hPnM (h ▸ hIM)
      have hdisjPP₀ : Disjoint (triArcs D P₀) (triArcs D P) :=
        disjoint_of_distinct_shared_arcs hP₀_ne_I hP_ne_I (Ne.symm heq) he₀I' he₀P₀' heI' heP'
      have hP₀_ne_P : P₀ ≠ P := fun h => by
        obtain ⟨a, ha⟩ := triArcs_nonempty P₀
        exact Finset.disjoint_left.mp hdisjPP₀ ha (h ▸ ha)
      let Pnew : Finset (DirTri D) := insert P₀ (insert P (M.erase I))
      have hPnew_pack : IsTriPacking D F Pnew := by
        refine ⟨Finset.insert_subset hP₀F (Finset.insert_subset hPF
          ((Finset.erase_subset I M).trans hM.1.1)), fun t₁ h1 t₂ h2 hne_t => ?_⟩
        simp only [Pnew, Finset.mem_insert, Finset.mem_erase] at h1 h2
        rcases h1 with rfl | rfl | ⟨h1ne, h1M⟩ <;> rcases h2 with rfl | rfl | ⟨h2ne, h2M⟩
        · exact (hne_t rfl).elim
        · exact hdisjPP₀
        · exact hP₀other t₂ h2M h2ne
        · exact hdisjPP₀.symm
        · exact (hne_t rfl).elim
        · exact hPother t₂ h2M h2ne
        · exact (hP₀other t₁ h1M h1ne).symm
        · exact (hPother t₁ h1M h1ne).symm
        · exact hM.1.2 t₁ h1M t₂ h2M hne_t
      have hdiff : M \ Pnew ⊆ {I} := by
        intro t ht
        obtain ⟨htM, htnot⟩ := Finset.mem_sdiff.mp ht
        rw [Finset.mem_singleton]
        by_contra hneI
        exact htnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hneI, htM⟩)))
      have hcard_diff : (M \ Pnew).card ≤ 1 := (Finset.card_le_card hdiff).trans (by simp)
      have hP₀_not_er : P₀ ∉ insert P (M.erase I) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hP₀_ne_P, fun h => hP₀nM h.2⟩
      have hP_not_er : P ∉ M.erase I := fun h => hPnM (Finset.mem_erase.mp h).2
      have hcard_new : Pnew.card = M.card + 1 := by
        dsimp only [Pnew]
        rw [Finset.card_insert_of_notMem hP₀_not_er, Finset.card_insert_of_notMem hP_not_er]
        have := Finset.card_erase_add_one hIM
        omega
      have hle := hM.2 Pnew hPnew_pack hcard_diff
      omega
  · by_contra hne_e
    have hP₀_ne_I : P₀ ≠ I := fun h => hP₀nM (h ▸ hIM)
    exact hP₀_ne_I (dirTri_unique_of_two_arcs_general hne_e (heall P₀ hP₀) he₀P₀' heI he₀I')

/-- Anchor arc `e_I` of an active center `I ∈ activeCenters D F M` (total function defaulting
to the first arc of `I` outside active centers). -/
noncomputable def anchorArc (D : Digraph V) (F M : Finset (DirTri D)) (I : DirTri D) : Arc D :=
  if h : ∃ e : Arc D, triHasArc D I e ∧ ∀ P ∈ privComps D F M I, triHasArc D P e
  then Classical.choose h
  else ⟨(I.1.1, I.1.2.1), I.2.1⟩

lemma anchorArc_spec {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) {I : DirTri D} (hI : I ∈ activeCenters D F M) :
    triHasArc D I (anchorArc D F M I) ∧
    ∀ P ∈ privComps D F M I, triHasArc D P (anchorArc D F M I) := by
  have hex : ∃ e : Arc D, triHasArc D I e ∧ ∀ P ∈ privComps D F M I, triHasArc D P e :=
    (exists_unique_anchor_of_active hM hI).exists
  simpa only [anchorArc, hex, ↓reduceDIte] using Classical.choose_spec hex

lemma anchorArc_unique {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) {I : DirTri D} (hI : I ∈ activeCenters D F M)
    {e : Arc D} (heI : triHasArc D I e) (heall : ∀ P ∈ privComps D F M I, triHasArc D P e) :
    e = anchorArc D F M I := by
  have hu := exists_unique_anchor_of_active hM hI
  exact hu.unique ⟨heI, heall⟩ (anchorArc_spec hM hI)

/-- Initial arc purchase in Theorem 3.1: anchor arc at each active center, all three arcs at
each inactive center. -/
noncomputable def activeAnchorCover (D : Digraph V) (F M : Finset (DirTri D)) : Finset (Arc D) :=
  (activeCenters D F M).image (anchorArc D F M) ∪
  (inactiveCenters D F M).biUnion (triArcs D)

lemma activeAnchorCover_card_le (D : Digraph V) (F M : Finset (DirTri D)) :
    (activeAnchorCover D F M).card ≤
      (activeCenters D F M).card + 3 * (inactiveCenters D F M).card := by
  calc (activeAnchorCover D F M).card
      ≤ ((activeCenters D F M).image (anchorArc D F M)).card +
        ((inactiveCenters D F M).biUnion (triArcs D)).card := Finset.card_union_le _ _
    _ ≤ (activeCenters D F M).card + ∑ I ∈ inactiveCenters D F M, (triArcs D I).card :=
        add_le_add Finset.card_image_le Finset.card_biUnion_le
    _ = (activeCenters D F M).card + 3 * (inactiveCenters D F M).card := by
        congr 1
        rw [Finset.sum_congr rfl fun I _ => triArcs_card I, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Rows of `F` left uncovered by `activeAnchorCover D F M`. -/
noncomputable def residualRows (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  F.filter fun R => Disjoint (triArcs D R) (activeAnchorCover D F M)

/-- `D` omits the regular 5-tournament `I(5, 2)` as an induced subtournament. -/
def I52Free (D : Digraph V) : Prop :=
  ¬ ∃ φ : Fin 5 ↪ V, ∀ i j : Fin 5, D.adj (φ i) (φ j) ↔ tourI52 i j

/-- **Role-Specific Pentagon Coordinates Lemma (`private_pair_forced_coordinates`, Astra #126 §3):**
Suppose `D` is oriented, `R` has cyclic order `(u, v, w)`, `I` meets `R` on `(u, v)` with third
vertex `p`, `J` meets `R` on `(v, w)` with third vertex `q`, `I` and `J` are arc-disjoint, and
competitors `P_I ≠ I` (sharing `a_I ≠ (u, v)` with `I`, arc-disjoint from `J`) and `P_J ≠ J`
(sharing `a_J ≠ (v, w)` with `J`, arc-disjoint from `I`) share an arc.
Then:
1. `u, v, w, p, q` are pairwise distinct;
2. `a_I = (p, u)` and `a_J = (w, q)` (both anchors avoid the shared corner `v`);
3. `P_I` is uniquely forced to be `puq` and `P_J` is uniquely forced to be `wqp` (sharing `qp`);
4. `{q, v, p, w, u}` induces an exact embedded copy of `I(5, 2)` in `D`! -/
theorem private_pair_forced_coordinates {D : Digraph V} (hOr : D.IsOriented)
    {R I J P_I P_J : DirTri D}
    {u v w p q : V}
    (huv : D.adj u v) (hvw : D.adj v w) (hwu : D.adj w u)
    (hvp : D.adj v p) (hpu : D.adj p u)
    (hwq : D.adj w q) (hqv : D.adj q v)
    (hR : ∀ e : Arc D, triHasArc D R e ↔ e.1 = (u, v) ∨ e.1 = (v, w) ∨ e.1 = (w, u))
    (hI : ∀ e : Arc D, triHasArc D I e ↔ e.1 = (u, v) ∨ e.1 = (v, p) ∨ e.1 = (p, u))
    (hJ : ∀ e : Arc D, triHasArc D J e ↔ e.1 = (v, w) ∨ e.1 = (w, q) ∨ e.1 = (q, v))
    (hdisjIJ : Disjoint (triArcs D I) (triArcs D J))
    {a_I a_J : Arc D}
    (haI_I : triHasArc D I a_I) (haI_ne : a_I.1 ≠ (u, v)) (haI_P : triHasArc D P_I a_I)
    (haJ_J : triHasArc D J a_J) (haJ_ne : a_J.1 ≠ (v, w)) (haJ_P : triHasArc D P_J a_J)
    (hPI_disjJ : Disjoint (triArcs D P_I) (triArcs D J))
    (hPJ_disjI : Disjoint (triArcs D P_J) (triArcs D I))
    (hconf : ¬ Disjoint (triArcs D P_I) (triArcs D P_J)) :
    (u ≠ v ∧ u ≠ w ∧ u ≠ p ∧ u ≠ q ∧ v ≠ w ∧ v ≠ p ∧ v ≠ q ∧ w ≠ p ∧ w ≠ q ∧ p ≠ q) ∧
    a_I.1 = (p, u) ∧ a_J.1 = (w, q) ∧
    (∀ e : Arc D, triHasArc D P_I e ↔ e.1 = (p, u) ∨ e.1 = (u, q) ∨ e.1 = (q, p)) ∧
    (∀ e : Arc D, triHasArc D P_J e ↔ e.1 = (w, q) ∨ e.1 = (q, p) ∨ e.1 = (p, w)) ∧
    (∃ φ : Fin 5 ↪ V, ∀ i j : Fin 5, D.adj (φ i) (φ j) ↔ tourI52 i j) := by
  have huv_ne : u ≠ v := fun h => D.loopless _ (h ▸ huv)
  have hvw_ne : v ≠ w := fun h => D.loopless _ (h ▸ hvw)
  have hwu_ne : w ≠ u := fun h => D.loopless _ (h ▸ hwu)
  have hvp_ne : v ≠ p := fun h => D.loopless _ (h ▸ hvp)
  have hpu_ne : p ≠ u := fun h => D.loopless _ (h ▸ hpu)
  have hwq_ne : w ≠ q := fun h => D.loopless _ (h ▸ hwq)
  have hqv_ne : q ≠ v := fun h => D.loopless _ (h ▸ hqv)
  have hwp_ne : w ≠ p := by
    intro hwp
    have hIR : I = R := dirTri_eq_of_triHasArc_iff fun e => by rw [hI, hR, ← hwp]
    have hvw_I : (⟨(v, w), hvw⟩ : Arc D) ∈ triArcs D I := mem_triArcs.mpr (hIR ▸ (hR _).mpr (Or.inr (Or.inl rfl)))
    have hvw_J : (⟨(v, w), hvw⟩ : Arc D) ∈ triArcs D J := mem_triArcs.mpr ((hJ _).mpr (Or.inl rfl))
    exact Finset.disjoint_left.mp hdisjIJ hvw_I hvw_J
  have huq_ne : u ≠ q := by
    intro huq
    have hJR : J = R := dirTri_eq_of_triHasArc_iff fun e => by rw [hJ, hR, ← huq]; tauto
    have huv_I : (⟨(u, v), huv⟩ : Arc D) ∈ triArcs D I := mem_triArcs.mpr ((hI _).mpr (Or.inl rfl))
    have huv_J : (⟨(u, v), huv⟩ : Arc D) ∈ triArcs D J := mem_triArcs.mpr (hJR ▸ (hR _).mpr (Or.inl rfl))
    exact Finset.disjoint_left.mp hdisjIJ huv_I huv_J
  have hpq_ne : p ≠ q := fun hpq => hOr v p hvp (hpq ▸ hqv)
  have hdist : u ≠ v ∧ u ≠ w ∧ u ≠ p ∧ u ≠ q ∧ v ≠ w ∧ v ≠ p ∧ v ≠ q ∧ w ≠ p ∧ w ≠ q ∧ p ≠ q :=
    ⟨huv_ne, hwu_ne.symm, hpu_ne.symm, huq_ne, hvw_ne, hvp_ne, hqv_ne.symm, hwp_ne, hwq_ne, hpq_ne⟩
  obtain ⟨e_c, hec_PI, hec_PJ⟩ := Finset.not_disjoint_iff.mp hconf
  have hec_PI' := mem_triArcs.mp hec_PI
  have hec_PJ' := mem_triArcs.mp hec_PJ
  have hec_ne_aI : e_c ≠ a_I := fun heq =>
    Finset.disjoint_left.mp hPJ_disjI (heq ▸ hec_PJ) (mem_triArcs.mpr haI_I)
  have hec_ne_aJ : e_c ≠ a_J := fun heq =>
    Finset.disjoint_left.mp hPI_disjJ (heq ▸ hec_PI) (mem_triArcs.mpr haJ_J)
  have haI_cases : a_I.1 = (v, p) ∨ a_I.1 = (p, u) := by
    rcases (hI a_I).mp haI_I with h | h | h
    · exact (haI_ne h).elim
    · exact Or.inl h
    · exact Or.inr h
  have haJ_cases : a_J.1 = (q, v) ∨ a_J.1 = (w, q) := by
    rcases (hJ a_J).mp haJ_J with h | h | h
    · exact (haJ_ne h).elim
    · exact Or.inr h
    · exact Or.inl h
  rcases haI_cases with haI_in | haI_out <;> rcases haJ_cases with haJ_in | haJ_out
  · -- Case 1: Inner-Inner `a_I = (v, p)`, `a_J = (q, v)`
    exfalso
    have hPI_vp : triHasArc D P_I ⟨(v, p), hvp⟩ := by
      have : a_I = ⟨(v, p), hvp⟩ := Subtype.ext haI_in; rwa [← this]
    have hPJ_qv : triHasArc D P_J ⟨(q, v), hqv⟩ := by
      have : a_J = ⟨(q, v), hqv⟩ := Subtype.ext haJ_in; rwa [← this]
    obtain ⟨r, _, hpr_ne, hrv_ne, _, hrv, hPI_arcs⟩ := dirTri_third_vertex hPI_vp
    obtain ⟨s', _, hvs_ne, hsq_ne, _, _, hPJ_arcs⟩ := dirTri_third_vertex hPJ_qv
    have hec1 : e_c.1 = (p, r) ∨ e_c.1 = (r, v) := by
      rcases (hPI_arcs e_c).mp hec_PI' with h | h | h
      · exact (hec_ne_aI (Subtype.ext (h.trans haI_in.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    have hec2 : e_c.1 = (v, s') ∨ e_c.1 = (s', q) := by
      rcases (hPJ_arcs e_c).mp hec_PJ' with h | h | h
      · exact (hec_ne_aJ (Subtype.ext (h.trans haJ_in.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hec1 with h1 | h1 <;> rcases hec2 with h2 | h2
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hpv, _⟩; exact hvp_ne hpv.symm
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hrq⟩
      have hqv_PI : (⟨(q, v), hqv⟩ : Arc D) ∈ triArcs D P_I :=
        mem_triArcs.mpr ((hPI_arcs _).mpr (Or.inr (Or.inr (by simp [hrq]))))
      exact Finset.disjoint_left.mp hPI_disjJ hqv_PI (mem_triArcs.mpr ((hJ _).mpr (Or.inr (Or.inr rfl))))
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hrv', _⟩; exact hrv_ne hrv'
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hvq⟩; exact hqv_ne hvq.symm
  · -- Case 2: Inner-Outer `a_I = (v, p)`, `a_J = (w, q)`
    exfalso
    have hPI_vp : triHasArc D P_I ⟨(v, p), hvp⟩ := by
      have : a_I = ⟨(v, p), hvp⟩ := Subtype.ext haI_in; rwa [← this]
    have hPJ_wq : triHasArc D P_J ⟨(w, q), hwq⟩ := by
      have : a_J = ⟨(w, q), hwq⟩ := Subtype.ext haJ_out; rwa [← this]
    obtain ⟨r, _, _, _, _, hrv, hPI_arcs⟩ := dirTri_third_vertex hPI_vp
    obtain ⟨s', _, _, _, _, _, hPJ_arcs⟩ := dirTri_third_vertex hPJ_wq
    have hec1 : e_c.1 = (p, r) ∨ e_c.1 = (r, v) := by
      rcases (hPI_arcs e_c).mp hec_PI' with h | h | h
      · exact (hec_ne_aI (Subtype.ext (h.trans haI_in.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    have hec2 : e_c.1 = (q, s') ∨ e_c.1 = (s', w) := by
      rcases (hPJ_arcs e_c).mp hec_PJ' with h | h | h
      · exact (hec_ne_aJ (Subtype.ext (h.trans haJ_out.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hec1 with h1 | h1 <;> rcases hec2 with h2 | h2
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hpq, _⟩; exact hpq_ne hpq
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hrw⟩; exact hOr v w hvw (hrw ▸ hrv)
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hrq, _⟩
      have hqv_PI : (⟨(q, v), hqv⟩ : Arc D) ∈ triArcs D P_I :=
        mem_triArcs.mpr ((hPI_arcs _).mpr (Or.inr (Or.inr (by simp [hrq]))))
      exact Finset.disjoint_left.mp hPI_disjJ hqv_PI (mem_triArcs.mpr ((hJ _).mpr (Or.inr (Or.inr rfl))))
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hvw'⟩; exact hvw_ne hvw'
  · -- Case 3: Outer-Inner `a_I = (p, u)`, `a_J = (q, v)`
    exfalso
    have hPI_pu : triHasArc D P_I ⟨(p, u), hpu⟩ := by
      have : a_I = ⟨(p, u), hpu⟩ := Subtype.ext haI_out; rwa [← this]
    have hPJ_qv : triHasArc D P_J ⟨(q, v), hqv⟩ := by
      have : a_J = ⟨(q, v), hqv⟩ := Subtype.ext haJ_in; rwa [← this]
    obtain ⟨r, _, _, _, _, _, hPI_arcs⟩ := dirTri_third_vertex hPI_pu
    obtain ⟨s', _, _, _, hvs, _, hPJ_arcs⟩ := dirTri_third_vertex hPJ_qv
    have hec1 : e_c.1 = (u, r) ∨ e_c.1 = (r, p) := by
      rcases (hPI_arcs e_c).mp hec_PI' with h | h | h
      · exact (hec_ne_aI (Subtype.ext (h.trans haI_out.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    have hec2 : e_c.1 = (v, s') ∨ e_c.1 = (s', q) := by
      rcases (hPJ_arcs e_c).mp hec_PJ' with h | h | h
      · exact (hec_ne_aJ (Subtype.ext (h.trans haJ_in.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases hec1 with h1 | h1 <;> rcases hec2 with h2 | h2
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨huv', _⟩; exact huv_ne huv'
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hus, _⟩; exact hOr u v huv (hus ▸ hvs)
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hps⟩
      have hvp_PJ : (⟨(v, p), hvp⟩ : Arc D) ∈ triArcs D P_J :=
        mem_triArcs.mpr ((hPJ_arcs _).mpr (Or.inr (Or.inl (by simp [hps]))))
      exact Finset.disjoint_left.mp hPJ_disjI hvp_PJ (mem_triArcs.mpr ((hI _).mpr (Or.inr (Or.inl rfl))))
    · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hpq⟩; exact hpq_ne hpq
  · -- Case 4: Outer-Outer `a_I = (p, u)`, `a_J = (w, q)` — the unique surviving case!
    have hPI_pu : triHasArc D P_I ⟨(p, u), hpu⟩ := by
      have : a_I = ⟨(p, u), hpu⟩ := Subtype.ext haI_out; rwa [← this]
    have hPJ_wq : triHasArc D P_J ⟨(w, q), hwq⟩ := by
      have : a_J = ⟨(w, q), hwq⟩ := Subtype.ext haJ_out; rwa [← this]
    obtain ⟨r, _, _, _, hur, hrp, hPI_arcs⟩ := dirTri_third_vertex hPI_pu
    obtain ⟨s', _, _, _, hqs, hsw, hPJ_arcs⟩ := dirTri_third_vertex hPJ_wq
    have hec1 : e_c.1 = (u, r) ∨ e_c.1 = (r, p) := by
      rcases (hPI_arcs e_c).mp hec_PI' with h | h | h
      · exact (hec_ne_aI (Subtype.ext (h.trans haI_out.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    have hec2 : e_c.1 = (q, s') ∨ e_c.1 = (s', w) := by
      rcases (hPJ_arcs e_c).mp hec_PJ' with h | h | h
      · exact (hec_ne_aJ (Subtype.ext (h.trans haJ_out.symm))).elim
      · exact Or.inl h
      · exact Or.inr h
    have hrs : r = q ∧ s' = p := by
      rcases hec1 with h1 | h1 <;> rcases hec2 with h2 | h2
      · exfalso; rcases Prod.mk.inj (h1.symm.trans h2) with ⟨huq, _⟩; exact huq_ne huq
      · exfalso; rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hrw⟩; exact hOr w u hwu (hrw ▸ hur)
      · rcases Prod.mk.inj (h1.symm.trans h2) with ⟨hrq, hps⟩; exact ⟨hrq, hps.symm⟩
      · exfalso; rcases Prod.mk.inj (h1.symm.trans h2) with ⟨_, hpw⟩; exact hwp_ne hpw.symm
    obtain ⟨hrq, hsp⟩ := hrs
    subst r; subst s'
    refine ⟨hdist, haI_out, haJ_out, hPI_arcs, hPJ_arcs, ?_⟩
    -- Build the exact `I(5, 2)` embedding `![q, v, p, w, u] : Fin 5 ↪ V`.
    let f : Fin 5 → V := ![q, v, p, w, u]
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
      all_goals
        first
        | exact (hqv_ne hij).elim | exact (hqv_ne hij.symm).elim
        | exact (hpq_ne hij.symm).elim | exact (hpq_ne hij).elim
        | exact (hwq_ne hij.symm).elim | exact (hwq_ne hij).elim
        | exact (huq_ne hij.symm).elim | exact (huq_ne hij).elim
        | exact (hvp_ne hij).elim | exact (hvp_ne hij.symm).elim
        | exact (hvw_ne hij).elim | exact (hvw_ne hij.symm).elim
        | exact (huv_ne hij.symm).elim | exact (huv_ne hij).elim
        | exact (hwp_ne hij.symm).elim | exact (hwp_ne hij).elim
        | exact (hpu_ne hij).elim | exact (hpu_ne hij.symm).elim
        | exact (hwu_ne hij).elim | exact (hwu_ne hij.symm).elim
    have hf_fwd : ∀ i j : Fin 5, tourI52 i j → D.adj (f i) (f j) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp only [tourI52, f] at h ⊢
      all_goals
        first
        | exact hqv | exact hrp | exact hvp | exact hvw | exact hsw | exact hpu
        | exact hwu | exact hwq | exact hur | exact huv | (exfalso; revert h; decide)
    refine ⟨⟨f, hf_inj⟩, fun i j => ⟨fun hadj => ?_, hf_fwd i j⟩⟩
    by_cases hij : i = j
    · subst hij; exact (D.loopless _ hadj).elim
    · rcases tourI52_total i j hij with h | h
      · exact h
      · exact (hOr _ _ (hf_fwd j i h) hadj).elim

private lemma or3_rot1 {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (Q ∨ R ∨ P) :=
  ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
   fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩

private lemma or3_rot2 {P Q R : Prop} : (P ∨ Q ∨ R) ↔ (R ∨ P ∨ Q) :=
  ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
   fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩

omit [DecidableEq V] in
private lemma dirTri_third_uniq {D : Digraph V} {t : DirTri D} {a b c₁ c₂ : V}
    (hab : D.adj a b) (hbc₁ : D.adj b c₁) (hca₁ : D.adj c₁ a)
    (h1 : ∀ e : Arc D, triHasArc D t e ↔ e.1 = (a, b) ∨ e.1 = (b, c₁) ∨ e.1 = (c₁, a))
    (h2 : ∀ e : Arc D, triHasArc D t e ↔ e.1 = (a, b) ∨ e.1 = (b, c₂) ∨ e.1 = (c₂, a)) :
    c₁ = c₂ := by
  have hmem : triHasArc D t ⟨(b, c₁), hbc₁⟩ := (h1 _).mpr (Or.inr (Or.inl rfl))
  rcases (h2 _).mp hmem with h | h | h
  · exfalso; exact D.loopless _ ((Prod.mk.inj h).1.symm ▸ hab)
  · exact (Prod.mk.inj h).2
  · exfalso; exact D.loopless _ ((Prod.mk.inj h).2 ▸ hca₁)

private noncomputable def residualTouched (D : Digraph V) (M : Finset (DirTri D)) (R : DirTri D) :
    Finset (DirTri D) :=
  M.filter fun I => ¬ Disjoint (triArcs D R) (triArcs D I)

private def ResidualOrderedConflict (D : Digraph V) (F M : Finset (DirTri D)) (R I J : DirTri D) : Prop :=
  I ∈ residualTouched D M R ∧ J ∈ residualTouched D M R ∧ I ≠ J ∧
  ∃ (u v w p q : V) (_ : D.adj u v) (_ : D.adj v w) (_ : D.adj w u)
    (_ : D.adj v p) (_ : D.adj p u) (_ : D.adj w q) (_ : D.adj q v),
    (∀ e : Arc D, triHasArc D R e ↔ e.1 = (u, v) ∨ e.1 = (v, w) ∨ e.1 = (w, u)) ∧
    (∀ e : Arc D, triHasArc D I e ↔ e.1 = (u, v) ∨ e.1 = (v, p) ∨ e.1 = (p, u)) ∧
    (∀ e : Arc D, triHasArc D J e ↔ e.1 = (v, w) ∨ e.1 = (w, q) ∨ e.1 = (q, v)) ∧
    (anchorArc D F M I).1 = (p, u) ∧ (anchorArc D F M J).1 = (w, q) ∧
    (∀ P ∈ privComps D F M I, ∀ e : Arc D, triHasArc D P e ↔ e.1 = (p, u) ∨ e.1 = (u, q) ∨ e.1 = (q, p)) ∧
    (∀ P ∈ privComps D F M J, ∀ e : Arc D, triHasArc D P e ↔ e.1 = (w, q) ∨ e.1 = (q, p) ∨ e.1 = (p, w)) ∧
    (∃ φ : Fin 5 ↪ V, ∀ i j : Fin 5, D.adj (φ i) (φ j) ↔ tourI52 i j)

private lemma residual_orderedConflict_disjoint {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hpack : IsTriPacking D F M)
    {R₁ R₂ I₁ J₁ I₂ J₂ : DirTri D} (hne : R₁ ≠ R₂)
    (hO1 : ResidualOrderedConflict D F M R₁ I₁ J₁)
    (hO2 : ResidualOrderedConflict D F M R₂ I₂ J₂)
    (hI1_ne : (privComps D F M I₁).Nonempty)
    (hJ1_ne : (privComps D F M J₁).Nonempty) :
    Disjoint ({I₁, J₁} : Finset (DirTri D)) {I₂, J₂} := by
  rw [Finset.disjoint_left]
  intro C hC1 hC2
  obtain ⟨hI1, hJ1, _, u1, v1, w1, p1, q1, huv1, hvw1, _, hvp1, hpu1, hwq1, hqv1,
    hR1_arcs, hI1_arcs, hJ1_arcs, haI1, haJ1, hPI1, hPJ1, _⟩ := hO1
  obtain ⟨hI2, hJ2, _, u2, v2, w2, p2, q2, _, _, _, hvp2, _, _, hqv2,
    hR2_arcs, hI2_arcs, hJ2_arcs, haI2, haJ2, hPI2, hPJ2, _⟩ := hO2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC1 hC2
  rcases hC1 with rfl | rfl <;> rcases hC2 with hEq | hEq
  · -- `I₁ = I₂`
    have ha_eq : (p1, u1) = (p2, u2) := by rw [← haI1, ← haI2, hEq]
    rcases Prod.mk.inj ha_eq with ⟨rfl, rfl⟩
    have hv_eq : v1 = v2 := dirTri_third_uniq hpu1 huv1 hvp1
      (fun e => (hI1_arcs e).trans or3_rot2)
      (fun e => by rw [hEq]; exact (hI2_arcs e).trans or3_rot2)
    subst hv_eq
    obtain ⟨P, hP⟩ := hI1_ne
    have hP2 : P ∈ privComps D F M I₂ := hEq ▸ hP
    obtain ⟨r, _, _, _, hur, hrp, hP_arcs⟩ :=
      dirTri_third_vertex ((hPI1 P hP ⟨(p1, u1), hpu1⟩).mpr (Or.inl rfl))
    have hq_eq : q1 = q2 :=
      (dirTri_third_uniq hpu1 hur hrp hP_arcs (hPI1 P hP)).symm.trans
        (dirTri_third_uniq hpu1 hur hrp hP_arcs (hPI2 P hP2))
    subst hq_eq
    have hJ_eq : J₁ = J₂ := by
      by_contra hJne
      have hdisjJ := hpack.2 J₁ (Finset.mem_filter.mp hJ1).1 J₂ (Finset.mem_filter.mp hJ2).1 hJne
      exact Finset.disjoint_left.mp hdisjJ
        (mem_triArcs.mpr ((hJ1_arcs ⟨(q1, v1), hqv1⟩).mpr (Or.inr (Or.inr rfl))))
        (mem_triArcs.mpr ((hJ2_arcs ⟨(q1, v1), hqv1⟩).mpr (Or.inr (Or.inr rfl))))
    have hw_eq : w1 = w2 := dirTri_third_uniq hqv1 hvw1 hwq1
      (fun e => (hJ1_arcs e).trans or3_rot2)
      (fun e => by rw [hJ_eq]; exact (hJ2_arcs e).trans or3_rot2)
    subst hw_eq
    exact hne (dirTri_eq_of_triHasArc_iff fun e => by rw [hR1_arcs, hR2_arcs])
  · -- `I₁ = J₂`
    have ha_eq : (p1, u1) = (w2, q2) := by rw [← haI1, ← haJ2, hEq]
    rcases Prod.mk.inj ha_eq with ⟨rfl, rfl⟩
    have hv_eq : v1 = v2 := dirTri_third_uniq hpu1 huv1 hvp1
      (fun e => (hI1_arcs e).trans or3_rot2)
      (fun e => by rw [hEq]; exact (hJ2_arcs e).trans or3_rot1)
    subst hv_eq
    obtain ⟨P, hP⟩ := hI1_ne
    have hP2 : P ∈ privComps D F M J₂ := hEq ▸ hP
    obtain ⟨r, _, _, _, hur, hrp, hP_arcs⟩ :=
      dirTri_third_vertex ((hPI1 P hP ⟨(p1, u1), hpu1⟩).mpr (Or.inl rfl))
    have hqp : q1 = p2 :=
      (dirTri_third_uniq hpu1 hur hrp hP_arcs (hPI1 P hP)).symm.trans
        (dirTri_third_uniq hpu1 hur hrp hP_arcs (hPJ2 P hP2))
    exact hOr q1 v1 hqv1 (hqp ▸ hvp2)
  · -- `J₁ = I₂`
    have ha_eq : (w1, q1) = (p2, u2) := by rw [← haJ1, ← haI2, hEq]
    rcases Prod.mk.inj ha_eq with ⟨rfl, rfl⟩
    have hv_eq : v1 = v2 := dirTri_third_uniq hwq1 hqv1 hvw1
      (fun e => (hJ1_arcs e).trans or3_rot1)
      (fun e => by rw [hEq]; exact (hI2_arcs e).trans or3_rot2)
    subst hv_eq
    obtain ⟨P, hP⟩ := hJ1_ne
    have hP2 : P ∈ privComps D F M I₂ := hEq ▸ hP
    obtain ⟨r, _, _, _, hqr, hrw, hP_arcs⟩ :=
      dirTri_third_vertex ((hPJ1 P hP ⟨(w1, q1), hwq1⟩).mpr (Or.inl rfl))
    have hpq : p1 = q2 :=
      (dirTri_third_uniq hwq1 hqr hrw hP_arcs (hPJ1 P hP)).symm.trans
        (dirTri_third_uniq hwq1 hqr hrw hP_arcs (hPI2 P hP2))
    exact hOr v1 p1 hvp1 (hpq ▸ hqv2)
  · -- `J₁ = J₂`
    have ha_eq : (w1, q1) = (w2, q2) := by rw [← haJ1, ← haJ2, hEq]
    rcases Prod.mk.inj ha_eq with ⟨rfl, rfl⟩
    have hv_eq : v1 = v2 := dirTri_third_uniq hwq1 hqv1 hvw1
      (fun e => (hJ1_arcs e).trans or3_rot1)
      (fun e => by rw [hEq]; exact (hJ2_arcs e).trans or3_rot1)
    subst hv_eq
    obtain ⟨P, hP⟩ := hJ1_ne
    have hP2 : P ∈ privComps D F M J₂ := hEq ▸ hP
    obtain ⟨r, _, _, _, hqr, hrw, hP_arcs⟩ :=
      dirTri_third_vertex ((hPJ1 P hP ⟨(w1, q1), hwq1⟩).mpr (Or.inl rfl))
    have hp_eq : p1 = p2 :=
      (dirTri_third_uniq hwq1 hqr hrw hP_arcs (hPJ1 P hP)).symm.trans
        (dirTri_third_uniq hwq1 hqr hrw hP_arcs (hPJ2 P hP2))
    subst hp_eq
    have hI_eq : I₁ = I₂ := by
      by_contra hIne
      have hdisjI := hpack.2 I₁ (Finset.mem_filter.mp hI1).1 I₂ (Finset.mem_filter.mp hI2).1 hIne
      exact Finset.disjoint_left.mp hdisjI
        (mem_triArcs.mpr ((hI1_arcs ⟨(v1, p1), hvp1⟩).mpr (Or.inr (Or.inl rfl))))
        (mem_triArcs.mpr ((hI2_arcs ⟨(v1, p1), hvp1⟩).mpr (Or.inr (Or.inl rfl))))
    have hu_eq : u1 = u2 := dirTri_third_uniq hvp1 hpu1 huv1
      (fun e => (hI1_arcs e).trans or3_rot1)
      (fun e => by rw [hI_eq]; exact (hI2_arcs e).trans or3_rot1)
    subst hu_eq
    exact hne (dirTri_eq_of_triHasArc_iff fun e => by rw [hR1_arcs, hR2_arcs])

/-- **Theorem 3.1 Structural Matching (`residual_pair_matching`, Astra #126 §3):**
In any finite oriented graph `D`, for any selected family `F` and locally 3-exchange-maximal
packing `M ⊆ F`, each uncovered row `R ∈ residualRows D F M` determines a pair `(I_R, J_R)` of
distinct single-competitor active centers such that:
1. `{I_R, J_R}` are pairwise disjoint across distinct `R ∈ residualRows D F M` (global matching);
2. Every `R ∈ residualRows D F M` witnesses an induced `I(5, 2)` subtournament of `D`! -/
theorem residual_pair_matching {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3) :
    ∃ pairOf : DirTri D → DirTri D × DirTri D,
      (∀ R ∈ residualRows D F M,
        (pairOf R).1 ∈ singleCompCenters D F M ∧
        (pairOf R).2 ∈ singleCompCenters D F M ∧
        (pairOf R).1 ≠ (pairOf R).2 ∧
        (∃ φ : Fin 5 ↪ V, ∀ i j : Fin 5, D.adj (φ i) (φ j) ↔ tourI52 i j)) ∧
      (∀ R₁ ∈ residualRows D F M, ∀ R₂ ∈ residualRows D F M, R₁ ≠ R₂ →
        Disjoint ({(pairOf R₁).1, (pairOf R₁).2} : Finset (DirTri D))
                 {(pairOf R₂).1, (pairOf R₂).2}) := by
  have hM1 : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_mono hM (by omega)
  -- For any `R ∈ residualRows D F M`, define the centers of `M` sharing an arc with `R`.
  let touched : DirTri D → Finset (DirTri D) := residualTouched D M
  have hR_props : ∀ R ∈ residualRows D F M,
      R ∉ M ∧
      touched R ⊆ activeCenters D F M ∧
      2 ≤ (touched R).card ∧ (touched R).card ≤ 3 ∧
      (∀ I ∈ touched R, ∀ P ∈ privComps D F M I, Disjoint (triArcs D R) (triArcs D P)) ∧
      (∀ f : DirTri D → DirTri D, (∀ I ∈ touched R, f I ∈ privComps D F M I) →
        ∃ I ∈ touched R, ∃ J ∈ touched R, I ≠ J ∧ ¬ Disjoint (triArcs D (f I)) (triArcs D (f J))) := by
    intro R hR
    obtain ⟨hRF, hRdisj⟩ := Finset.mem_filter.mp hR
    have hRnM : R ∉ M := by
      intro hRM
      by_cases hact : (privComps D F M R).Nonempty
      · have hRa : R ∈ activeCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        have haR : anchorArc D F M R ∈ activeAnchorCover D F M :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hRa)
        exact Finset.disjoint_left.mp hRdisj
          (mem_triArcs.mpr (anchorArc_spec hM1 hRa).1) haR
      · have hRi : R ∈ inactiveCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        obtain ⟨e, he⟩ := triArcs_nonempty R
        have heC : e ∈ activeAnchorCover D F M :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨R, hRi, he⟩)
        exact Finset.disjoint_left.mp hRdisj he heC
    have hsub_act : touched R ⊆ activeCenters D F M := by
      intro I hI
      obtain ⟨hIM, hRI⟩ := Finset.mem_filter.mp hI
      refine Finset.mem_filter.mpr ⟨hIM, ?_⟩
      by_contra hno
      have hIi : I ∈ inactiveCenters D F M := Finset.mem_filter.mpr ⟨hIM, hno⟩
      obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp hRI
      have heC : e ∈ activeAnchorCover D F M :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨I, hIi, heI⟩)
      exact Finset.disjoint_left.mp hRdisj heR heC
    have hle3 : (touched R).card ≤ 3 := by
      have hex : ∀ I : {I // I ∈ touched R}, ∃ e ∈ triArcs D R, e ∈ triArcs D I.1 := fun I =>
        Finset.not_disjoint_iff.mp (Finset.mem_filter.mp I.2).2
      choose g hg using hex
      have hginj : Function.Injective g := by
        intro I₁ I₂ heq
        apply Subtype.ext
        by_contra hne
        have hdisj := hM.1.2 I₁.1 (Finset.mem_filter.mp I₁.2).1 I₂.1 (Finset.mem_filter.mp I₂.2).1 hne
        exact Finset.disjoint_left.mp hdisj (hg I₁).2 (heq ▸ (hg I₂).2)
      calc (touched R).card = Fintype.card {I // I ∈ touched R} := (Fintype.card_coe _).symm
        _ = ((Finset.univ : Finset {I // I ∈ touched R}).image g).card :=
            (Finset.card_image_of_injective _ hginj).symm
        _ ≤ (triArcs D R).card := Finset.card_le_card fun e he => by
            obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp he; exact (hg I).1
        _ = 3 := triArcs_card R
    have hge2 : 2 ≤ (touched R).card := by
      by_contra hlt2
      have hcases : (touched R).card = 0 ∨ (touched R).card = 1 := by omega
      rcases hcases with h0 | h1
      · have hemp : touched R = ∅ := Finset.card_eq_zero.mp h0
        have hP : IsTriPacking D F (insert R M) := by
          refine ⟨Finset.insert_subset hRF hM.1.1, fun t₁ h1 t₂ h2 hne => ?_⟩
          rcases Finset.mem_insert.mp h1 with h1R | h1M <;> rcases Finset.mem_insert.mp h2 with h2R | h2M
          · exact (hne (h1R.trans h2R.symm)).elim
          · rw [h1R]
            by_contra hnd
            have : t₂ ∈ touched R := Finset.mem_filter.mpr ⟨h2M, hnd⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          · rw [h2R]
            by_contra hnd
            have : t₁ ∈ touched R := Finset.mem_filter.mpr ⟨h1M, fun hd => hnd hd.symm⟩
            rw [hemp] at this; exact Finset.notMem_empty _ this
          · exact hM.1.2 t₁ h1M t₂ h2M hne
        have hdiff : (M \ insert R M).card = 0 := by
          rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
          exact Finset.subset_insert R M
        have hle := hM.2 (insert R M) hP (by omega)
        rw [Finset.card_insert_of_notMem hRnM] at hle
        omega
      · obtain ⟨I, hIeq⟩ := Finset.card_eq_one.mp h1
        have hIt : I ∈ touched R := hIeq ▸ Finset.mem_singleton_self I
        have hIa : I ∈ activeCenters D F M := hsub_act hIt
        have hRpriv : R ∈ privComps D F M I := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRF, hRnM⟩,
            (Finset.mem_filter.mp hIt).2, fun J hJM hJI => ?_⟩
          by_contra hnd
          have hJt : J ∈ touched R := Finset.mem_filter.mpr ⟨hJM, hnd⟩
          rw [hIeq, Finset.mem_singleton] at hJt
          exact hJI hJt
        have haR : triHasArc D R (anchorArc D F M I) := (anchorArc_spec hM1 hIa).2 R hRpriv
        have haC : anchorArc D F M I ∈ activeAnchorCover D F M :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hIa)
        exact Finset.disjoint_left.mp hRdisj (mem_triArcs.mpr haR) haC
    have hRdisjP : ∀ I ∈ touched R, ∀ P ∈ privComps D F M I, Disjoint (triArcs D R) (triArcs D P) := by
      intro I hI P hP
      have hIa := hsub_act hI
      have hIM := (Finset.mem_filter.mp hI).1
      obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hI).2
      have haI_spec := anchorArc_spec hM1 hIa
      have he_ne_a : e ≠ anchorArc D F M I := fun heq =>
        Finset.disjoint_left.mp hRdisj (heq ▸ heR)
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hIa))
      have hRneI : R ≠ I := fun heq => hRnM (heq ▸ hIM)
      have hPneI : P ≠ I := fun heq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 (heq ▸ hIM)
      exact disjoint_of_distinct_shared_arcs hRneI hPneI he_ne_a
        (mem_triArcs.mp heI) (mem_triArcs.mp heR) haI_spec.1 (haI_spec.2 P hP)
    have hno_disj : ∀ f : DirTri D → DirTri D, (∀ I ∈ touched R, f I ∈ privComps D F M I) →
        ∃ I ∈ touched R, ∃ J ∈ touched R, I ≠ J ∧ ¬ Disjoint (triArcs D (f I)) (triArcs D (f J)) := by
      intro f hf
      by_contra hall
      push Not at hall
      let Pnew : Finset (DirTri D) := (M \ touched R) ∪ insert R ((touched R).image f)
      have hf_inj : Set.InjOn f (touched R) := by
        intro I hI J hJ heq
        by_contra hne
        obtain ⟨a, ha⟩ := triArcs_nonempty (f I)
        exact Finset.disjoint_left.mp (hall I hI J hJ hne) ha (heq ▸ ha)
      have hPnew_pack : IsTriPacking D F Pnew := by
        refine ⟨?_, ?_⟩
        · refine Finset.union_subset ((Finset.sdiff_subset).trans hM.1.1)
            (Finset.insert_subset hRF fun t ht => ?_)
          obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf I hI)).1).1
        · intro t₁ h1 t₂ h2 hne
          rcases Finset.mem_union.mp h1 with h1M | h1N <;> rcases Finset.mem_union.mp h2 with h2M | h2N
          · exact hM.1.2 t₁ (Finset.mem_sdiff.mp h1M).1 t₂ (Finset.mem_sdiff.mp h2M).1 hne
          · obtain ⟨ht1M, ht1nt⟩ := Finset.mem_sdiff.mp h1M
            rcases Finset.mem_insert.mp h2N with rfl | h2img
            · by_contra hnd
              exact ht1nt (Finset.mem_filter.mpr ⟨ht1M, fun hd => hnd hd.symm⟩)
            · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h2img
              have ht1neI : t₁ ≠ I := fun heq => ht1nt (heq ▸ hI)
              exact ((Finset.mem_filter.mp (hf I hI)).2.2 t₁ ht1M ht1neI).symm
          · obtain ⟨ht2M, ht2nt⟩ := Finset.mem_sdiff.mp h2M
            rcases Finset.mem_insert.mp h1N with rfl | h1img
            · by_contra hnd
              exact ht2nt (Finset.mem_filter.mpr ⟨ht2M, hnd⟩)
            · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1img
              have ht2neI : t₂ ≠ I := fun heq => ht2nt (heq ▸ hI)
              exact (Finset.mem_filter.mp (hf I hI)).2.2 t₂ ht2M ht2neI
          · rcases Finset.mem_insert.mp h1N with rfl | h1img <;> rcases Finset.mem_insert.mp h2N with rfl | h2img
            · exact (hne rfl).elim
            · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h2img
              exact hRdisjP I hI (f I) (hf I hI)
            · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1img
              exact (hRdisjP I hI (f I) (hf I hI)).symm
            · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp h1img
              obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp h2img
              have hIJ : I ≠ J := fun heq => hne (congrArg f heq)
              exact hall I hI J hJ hIJ
      have hdisj_sides : Disjoint (M \ touched R) (insert R ((touched R).image f)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        have htM := (Finset.mem_sdiff.mp ht1).1
        rcases Finset.mem_insert.mp ht2 with rfl | himg
        · exact hRnM htM
        · obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp himg
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hf I hI)).1).2 htM
      have hR_not_img : R ∉ (touched R).image f := by
        intro hmem
        obtain ⟨I, hI, heq⟩ := Finset.mem_image.mp hmem
        obtain ⟨a, ha⟩ := triArcs_nonempty R
        exact Finset.disjoint_left.mp (hRdisjP I hI (f I) (hf I hI)) ha (heq.symm ▸ ha)
      have hcard_new : Pnew.card = M.card + 1 := by
        have hsub : touched R ⊆ M := Finset.filter_subset _ _
        dsimp only [Pnew]
        rw [Finset.card_union_of_disjoint hdisj_sides, Finset.card_insert_of_notMem hR_not_img,
          Finset.card_image_of_injOn hf_inj, Finset.card_sdiff_of_subset hsub]
        have hle_M : (touched R).card ≤ M.card := Finset.card_le_card hsub
        omega
      have hdiff_sub : M \ Pnew ⊆ touched R := by
        intro t ht
        obtain ⟨htM, htnot⟩ := Finset.mem_sdiff.mp ht
        by_contra hnt
        exact htnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨htM, hnt⟩))
      have hdiff_le : (M \ Pnew).card ≤ 3 := (Finset.card_le_card hdiff_sub).trans hle3
      have hle := hM.2 Pnew hPnew_pack hdiff_le
      omega
    exact ⟨hRnM, hsub_act, hge2, hle3, hRdisjP, hno_disj⟩
  -- Role-specific conflict characterization for two distinct centers `I, J ∈ touched R`:
  -- ordered so `I` shares `(u, v)` with `R` and `J` shares `(v, w)` with `R`.
  let OrderedConflict : DirTri D → DirTri D → DirTri D → Prop := ResidualOrderedConflict D F M
  -- Helper: any conflicting pair `{I, J}` in `touched R` satisfies `OrderedConflict R I J` or `OrderedConflict R J I`,
  -- AND fixes the anchors of `I` and `J` to avoid the shared corner of `I ∩ R` and `J ∩ R`!
  have hconf_pair_ordered : ∀ {R : DirTri D} (hR : R ∈ residualRows D F M)
      {I J : DirTri D} (hI : I ∈ touched R) (hJ : J ∈ touched R) (hIJ : I ≠ J)
      {PI PJ : DirTri D} (hPI : PI ∈ privComps D F M I) (hPJ : PJ ∈ privComps D F M J)
      (hnd : ¬ Disjoint (triArcs D PI) (triArcs D PJ)),
      (∃ eI eJ : Arc D, triHasArc D R eI ∧ triHasArc D I eI ∧ triHasArc D R eJ ∧ triHasArc D J eJ ∧
        ((eI.1.2 = eJ.1.1 ∧ (anchorArc D F M I).1.2 = eI.1.1 ∧ (anchorArc D F M J).1.1 = eJ.1.2) ∨
         (eJ.1.2 = eI.1.1 ∧ (anchorArc D F M J).1.2 = eJ.1.1 ∧ (anchorArc D F M I).1.1 = eI.1.2))) := by
    intro R hR I J hI hJ hIJ PI PJ hPI hPJ hnd
    have hRpr := hR_props R hR
    have hIa := hRpr.2.1 hI; have hJa := hRpr.2.1 hJ
    obtain ⟨eI, heIR, heII⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hI).2
    obtain ⟨eJ, heJR, heJJ⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hJ).2
    have hdisjIJ : Disjoint (triArcs D I) (triArcs D J) :=
      hM.1.2 I (Finset.mem_filter.mp hI).1 J (Finset.mem_filter.mp hJ).1 hIJ
    have heIJ_ne : eI ≠ eJ := fun heq => Finset.disjoint_left.mp hdisjIJ heII (heq ▸ heJJ)
    have hRdisj := (Finset.mem_filter.mp hR).2
    have haI_spec := anchorArc_spec hM1 hIa
    have haJ_spec := anchorArc_spec hM1 hJa
    have haI_ne_eI : anchorArc D F M I ≠ eI := fun heq =>
      Finset.disjoint_left.mp hRdisj heIR (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hIa))
    have haJ_ne_eJ : anchorArc D F M J ≠ eJ := fun heq =>
      Finset.disjoint_left.mp hRdisj heJR (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hJa))
    refine ⟨eI, eJ, mem_triArcs.mp heIR, mem_triArcs.mp heII, mem_triArcs.mp heJR, mem_triArcs.mp heJJ, ?_⟩
    rcases dirTri_arcs_consecutive heIJ_ne (mem_triArcs.mp heIR) (mem_triArcs.mp heJR) with hseq | hseq
    · left
      rcases eI with ⟨⟨u, v⟩, huv⟩
      obtain ⟨w, _, _, _, hvw, hwu, hR_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heIR)
      have heJ_val : eJ.1 = (v, w) := by
        rcases (hR_arcs eJ).mp (mem_triArcs.mp heJR) with h | h | h
        · exact (heIJ_ne (Subtype.ext h.symm)).elim
        · exact h
        · exfalso; dsimp only at hseq; rw [h] at hseq; exact D.loopless _ (hseq ▸ hvw)
      obtain ⟨p, _, _, _, hvp, hpu, hI_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heII)
      have heJJ' : triHasArc D J ⟨(v, w), hvw⟩ := by
        have : eJ = ⟨(v, w), hvw⟩ := Subtype.ext heJ_val; rw [← this]; exact mem_triArcs.mp heJJ
      obtain ⟨q, _, _, _, hwq, hqv, hJ_arcs⟩ := dirTri_third_vertex heJJ'
      have hcoord := private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
        hR_arcs hI_arcs hJ_arcs hdisjIJ
        haI_spec.1 (fun h => haI_ne_eI (Subtype.ext h)) (haI_spec.2 PI hPI)
        haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext (h.trans heJ_val.symm))) (haJ_spec.2 PJ hPJ)
        ((Finset.mem_filter.mp hPI).2.2 J (Finset.mem_filter.mp hJ).1 hIJ.symm)
        ((Finset.mem_filter.mp hPJ).2.2 I (Finset.mem_filter.mp hI).1 hIJ)
        hnd
      refine ⟨hseq, ?_, ?_⟩
      · rw [hcoord.2.1]
      · rw [hcoord.2.2.1, heJ_val]
    · right
      rcases eJ with ⟨⟨u, v⟩, huv⟩
      obtain ⟨w, _, _, _, hvw, hwu, hR_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heJR)
      have heI_val : eI.1 = (v, w) := by
        rcases (hR_arcs eI).mp (mem_triArcs.mp heIR) with h | h | h
        · exact (heIJ_ne (Subtype.ext h)).elim
        · exact h
        · exfalso; dsimp only at hseq; rw [h] at hseq; exact D.loopless _ (hseq ▸ hvw)
      obtain ⟨p, _, _, _, hvp, hpu, hJ_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heJJ)
      have heII' : triHasArc D I ⟨(v, w), hvw⟩ := by
        have : eI = ⟨(v, w), hvw⟩ := Subtype.ext heI_val; rw [← this]; exact mem_triArcs.mp heII
      obtain ⟨q, _, _, _, hwq, hqv, hI_arcs⟩ := dirTri_third_vertex heII'
      have hcoord := private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
        hR_arcs hJ_arcs hI_arcs hdisjIJ.symm
        haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext h)) (haJ_spec.2 PJ hPJ)
        haI_spec.1 (fun h => haI_ne_eI (Subtype.ext (h.trans heI_val.symm))) (haI_spec.2 PI hPI)
        ((Finset.mem_filter.mp hPJ).2.2 I (Finset.mem_filter.mp hI).1 hIJ)
        ((Finset.mem_filter.mp hPI).2.2 J (Finset.mem_filter.mp hJ).1 hIJ.symm)
        (fun hd => hnd hd.symm)
      refine ⟨hseq, ?_, ?_⟩
      · rw [hcoord.2.1]
      · rw [hcoord.2.2.1, heI_val]
  -- Step A: For each `R ∈ residualRows D F M`, there exists `(I, J)` satisfying `OrderedConflict R I J`.
  have hex_ord : ∀ R ∈ residualRows D F M, ∃ I J : DirTri D, OrderedConflict R I J := by
    intro R hR
    have hRpr := hR_props R hR
    have hne_all : ∀ I ∈ touched R, (privComps D F M I).Nonempty := fun I hI =>
      (Finset.mem_filter.mp (hRpr.2.1 hI)).2
    -- Any single center `I ∈ touched R` can conflict with AT MOST ONE other center `J ∈ touched R`!
    have hdeg_le_one : ∀ I ∈ touched R, ∀ J₁ ∈ touched R, ∀ J₂ ∈ touched R,
        I ≠ J₁ → I ≠ J₂ →
        (∃ P1 ∈ privComps D F M I, ∃ Q1 ∈ privComps D F M J₁, ¬ Disjoint (triArcs D P1) (triArcs D Q1)) →
        (∃ P2 ∈ privComps D F M I, ∃ Q2 ∈ privComps D F M J₂, ¬ Disjoint (triArcs D P2) (triArcs D Q2)) →
        J₁ = J₂ := by
      intro I hI J₁ hJ1 J₂ hJ2 hIJ1 hIJ2 ⟨P1, hP1, Q1, hQ1, hnd1⟩ ⟨P2, hP2, Q2, hQ2, hnd2⟩
      by_contra hJ12
      obtain ⟨eI1, eJ1, heIR1, heII1, heJ1R, heJ1J, hor1⟩ :=
        hconf_pair_ordered hR hI hJ1 hIJ1 hP1 hQ1 hnd1
      obtain ⟨eI2, eJ2, heIR2, heII2, heJ2R, heJ2J, hor2⟩ :=
        hconf_pair_ordered hR hI hJ2 hIJ2 hP2 hQ2 hnd2
      have heI_eq : eI1 = eI2 := by
        by_contra hne
        exact hRpr.1 (dirTri_unique_of_two_arcs_general hne heIR1 heIR2 heII1 heII2 ▸ (Finset.mem_filter.mp hI).1)
      subst heI_eq
      have hdisj12 : Disjoint (triArcs D J₁) (triArcs D J₂) :=
        hM.1.2 J₁ (Finset.mem_filter.mp hJ1).1 J₂ (Finset.mem_filter.mp hJ2).1 hJ12
      have heJ_ne : eJ1 ≠ eJ2 := fun heq =>
        Finset.disjoint_left.mp hdisj12 (mem_triArcs.mpr heJ1J) (heq ▸ mem_triArcs.mpr heJ2J)
      have hdisjI1 : Disjoint (triArcs D I) (triArcs D J₁) :=
        hM.1.2 I (Finset.mem_filter.mp hI).1 J₁ (Finset.mem_filter.mp hJ1).1 hIJ1
      have hdisjI2 : Disjoint (triArcs D I) (triArcs D J₂) :=
        hM.1.2 I (Finset.mem_filter.mp hI).1 J₂ (Finset.mem_filter.mp hJ2).1 hIJ2
      have heI_ne_J1 : eI1 ≠ eJ1 := fun heq =>
        Finset.disjoint_left.mp hdisjI1 (mem_triArcs.mpr heII1) (heq ▸ mem_triArcs.mpr heJ1J)
      have heI_ne_J2 : eI1 ≠ eJ2 := fun heq =>
        Finset.disjoint_left.mp hdisjI2 (mem_triArcs.mpr heII1) (heq ▸ mem_triArcs.mpr heJ2J)
      -- Write `R = (a, b, c)` starting from `eI1 = (a, b)`.
      rcases eI1 with ⟨⟨a, b⟩, hab⟩
      obtain ⟨c, hab_ne, hbc_ne, hca_ne, _, _, hR_arcs⟩ := dirTri_third_vertex heIR1
      have heJ1_v : eJ1.1 = (b, c) ∨ eJ1.1 = (c, a) := by
        rcases (hR_arcs eJ1).mp heJ1R with h | h | h
        · exact (heI_ne_J1 (Subtype.ext h.symm)).elim
        · exact Or.inl h
        · exact Or.inr h
      have heJ2_v : eJ2.1 = (b, c) ∨ eJ2.1 = (c, a) := by
        rcases (hR_arcs eJ2).mp heJ2R with h | h | h
        · exact (heI_ne_J2 (Subtype.ext h.symm)).elim
        · exact Or.inl h
        · exact Or.inr h
      have haI_loop : (anchorArc D F M I).1.1 = (anchorArc D F M I).1.2 → False := fun h =>
        D.loopless _ (h ▸ (anchorArc D F M I).2)
      -- Since `eJ1 ≠ eJ2`, one is `(b, c)` and the other is `(c, a)`, forcing `aI.2 = a` AND `aI.1 = b`,
      -- wait: `aI` would have to be `(b, a)`, contradicting `hOr` against `hab`!
      rcases heJ1_v with h1 | h1 <;> rcases heJ2_v with h2 | h2
      · exact heJ_ne (Subtype.ext (h1.trans h2.symm))
      · rcases hor1 with ⟨_, hA1, _⟩ | ⟨hbad, _, _⟩
        · rcases hor2 with ⟨hbad, _, _⟩ | ⟨_, _, hA2⟩
          · rw [h2] at hbad; exact hbc_ne hbad
          · exact hOr a b hab (by
              have haI_eq : (anchorArc D F M I).1 = (b, a) := Prod.ext hA2 hA1
              have hadj := (anchorArc D F M I).2; rwa [haI_eq] at hadj)
        · rw [h1] at hbad; exact hca_ne hbad
      · rcases hor1 with ⟨hbad, _, _⟩ | ⟨_, _, hA1⟩
        · rw [h1] at hbad; exact hbc_ne hbad
        · rcases hor2 with ⟨_, hA2, _⟩ | ⟨hbad, _, _⟩
          · exact hOr a b hab (by
              have haI_eq : (anchorArc D F M I).1 = (b, a) := Prod.ext hA1 hA2
              have hadj := (anchorArc D F M I).2; rwa [haI_eq] at hadj)
          · rw [h2] at hbad; exact hca_ne hbad
      · exact heJ_ne (Subtype.ext (h1.trans h2.symm))
    -- Pick an arbitrary competitor `f₀ I ∈ privComps I` for each `I ∈ touched R` to find a conflicting pair `(I₀, J₀)`.
    let f₀ : DirTri D → DirTri D := fun I =>
      if h : (privComps D F M I).Nonempty then Classical.choose h else I
    have hf₀ : ∀ I ∈ touched R, f₀ I ∈ privComps D F M I := fun I hI => by
      have hne := hne_all I hI
      simpa only [f₀, hne, ↓reduceDIte] using Classical.choose_spec hne
    obtain ⟨I₀, hI₀, J₀, hJ₀, hIJ₀, hnd₀⟩ := hRpr.2.2.2.2.2 f₀ hf₀
    -- Show EVERY `P ∈ privComps I₀` conflicts with EVERY `Q ∈ privComps J₀`!
    have hall_conf : ∀ P ∈ privComps D F M I₀, ∀ Q ∈ privComps D F M J₀,
        ¬ Disjoint (triArcs D P) (triArcs D Q) := by
      intro P hP Q hQ hdisjPQ
      let f₁ : DirTri D → DirTri D := fun K => if K = I₀ then P else if K = J₀ then Q else f₀ K
      have hf₁ : ∀ K ∈ touched R, f₁ K ∈ privComps D F M K := fun K hK => by
        dsimp only [f₁]
        split_ifs with h1 h2
        · subst h1; exact hP
        · subst h2; exact hQ
        · exact hf₀ K hK
      obtain ⟨A, hA, B, hB, hAB, hndAB⟩ := hRpr.2.2.2.2.2 f₁ hf₁
      -- By `hdeg_le_one` and `(touched R).card ≤ 3`, `{A, B}` must equal `{I₀, J₀}`!
      have hAB_eq : (A = I₀ ∧ B = J₀) ∨ (A = J₀ ∧ B = I₀) := by
        by_cases hAI : A = I₀
        · left
          refine ⟨hAI, hdeg_le_one I₀ hI₀ B hB J₀ hJ₀ (hAI ▸ hAB) hIJ₀
            ⟨f₁ A, hAI ▸ hf₁ A hA, f₁ B, hf₁ B hB, hndAB⟩
            ⟨f₀ I₀, hf₀ I₀ hI₀, f₀ J₀, hf₀ J₀ hJ₀, hnd₀⟩⟩
        · by_cases hAJ : A = J₀
          · right
            refine ⟨hAJ, hdeg_le_one J₀ hJ₀ B hB I₀ hI₀ (hAJ ▸ hAB) hIJ₀.symm
              ⟨f₁ A, hAJ ▸ hf₁ A hA, f₁ B, hf₁ B hB, hndAB⟩
              ⟨f₀ J₀, hf₀ J₀ hJ₀, f₀ I₀, hf₀ I₀ hI₀, fun hd => hnd₀ hd.symm⟩⟩
          · -- Since `A ∉ {I₀, J₀}` and `(touched R).card ≤ 3`, `B` must be in `{I₀, J₀}`!
            have hBIJ : B = I₀ ∨ B = J₀ := by
              by_contra hnot
              push Not at hnot
              have hsub : ({I₀, J₀, A, B} : Finset (DirTri D)) ⊆ touched R := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl <;> assumption
              have h4 : 4 ≤ (touched R).card := by
                calc 4 = ({I₀, J₀, A, B} : Finset (DirTri D)).card := by
                      rw [Finset.card_insert_of_notMem (by simp [hIJ₀, Ne.symm hAI, Ne.symm hnot.1]),
                        Finset.card_insert_of_notMem (by simp [Ne.symm hAJ, Ne.symm hnot.2]),
                        Finset.card_pair hAB]
                  _ ≤ (touched R).card := Finset.card_le_card hsub
              have := hRpr.2.2.2.1; omega
            rcases hBIJ with hBI | hBJ
            · exact (hAJ (hdeg_le_one I₀ hI₀ A hA J₀ hJ₀ (hBI ▸ hAB.symm) hIJ₀
                ⟨f₁ I₀, hf₁ I₀ hI₀, f₁ A, hf₁ A hA, fun hd => hndAB (hBI ▸ hd.symm)⟩
                ⟨f₀ I₀, hf₀ I₀ hI₀, f₀ J₀, hf₀ J₀ hJ₀, hnd₀⟩)).elim
            · exact (hAI (hdeg_le_one J₀ hJ₀ A hA I₀ hI₀ (hBJ ▸ hAB.symm) hIJ₀.symm
                ⟨f₁ J₀, hf₁ J₀ hJ₀, f₁ A, hf₁ A hA, fun hd => hndAB (hBJ ▸ hd.symm)⟩
                ⟨f₀ J₀, hf₀ J₀ hJ₀, f₀ I₀, hf₀ I₀ hI₀, fun hd => hnd₀ hd.symm⟩)).elim
      rcases hAB_eq with ⟨hAI, hBJ⟩ | ⟨hAJ, hBI⟩
      · rw [hAI, hBJ] at hndAB
        simp only [f₁, ↓reduceIte, Ne.symm hIJ₀] at hndAB; exact hndAB hdisjPQ
      · rw [hAJ, hBI] at hndAB
        simp only [f₁, ↓reduceIte, Ne.symm hIJ₀] at hndAB; exact hndAB hdisjPQ.symm
    -- Now extract ordered coordinates for `(I₀, J₀)` or `(J₀, I₀)` via `private_pair_forced_coordinates`.
    have hIa := hRpr.2.1 hI₀; have hJa := hRpr.2.1 hJ₀
    obtain ⟨eI, heIR, heII⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hI₀).2
    obtain ⟨eJ, heJR, heJJ⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hJ₀).2
    have hdisjIJ : Disjoint (triArcs D I₀) (triArcs D J₀) :=
      hM.1.2 I₀ (Finset.mem_filter.mp hI₀).1 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀
    have heIJ_ne : eI ≠ eJ := fun heq => Finset.disjoint_left.mp hdisjIJ heII (heq ▸ heJJ)
    have hRdisj := (Finset.mem_filter.mp hR).2
    have haI_spec := anchorArc_spec hM1 hIa
    have haJ_spec := anchorArc_spec hM1 hJa
    have haI_ne_eI : anchorArc D F M I₀ ≠ eI := fun heq =>
      Finset.disjoint_left.mp hRdisj heIR (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hIa))
    have haJ_ne_eJ : anchorArc D F M J₀ ≠ eJ := fun heq =>
      Finset.disjoint_left.mp hRdisj heJR (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hJa))
    rcases dirTri_arcs_consecutive heIJ_ne (mem_triArcs.mp heIR) (mem_triArcs.mp heJR) with hseq | hseq
    · refine ⟨I₀, J₀, hI₀, hJ₀, hIJ₀, ?_⟩
      rcases eI with ⟨⟨u, v⟩, huv⟩
      obtain ⟨w, _, _, _, hvw, hwu, hR_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heIR)
      have heJ_val : eJ.1 = (v, w) := by
        rcases (hR_arcs eJ).mp (mem_triArcs.mp heJR) with h | h | h
        · exact (heIJ_ne (Subtype.ext h.symm)).elim
        · exact h
        · exfalso; dsimp only at hseq; rw [h] at hseq; exact D.loopless _ (hseq ▸ hvw)
      obtain ⟨p, _, _, _, hvp, hpu, hI_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heII)
      have heJJ' : triHasArc D J₀ ⟨(v, w), hvw⟩ := by
        have : eJ = ⟨(v, w), hvw⟩ := Subtype.ext heJ_val; rw [← this]; exact mem_triArcs.mp heJJ
      obtain ⟨q, _, _, _, hwq, hqv, hJ_arcs⟩ := dirTri_third_vertex heJJ'
      have hbase := private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
        hR_arcs hI_arcs hJ_arcs hdisjIJ
        haI_spec.1 (fun h => haI_ne_eI (Subtype.ext h)) (haI_spec.2 (f₀ I₀) (hf₀ I₀ hI₀))
        haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext (h.trans heJ_val.symm))) (haJ_spec.2 (f₀ J₀) (hf₀ J₀ hJ₀))
        ((Finset.mem_filter.mp (hf₀ I₀ hI₀)).2.2 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀.symm)
        ((Finset.mem_filter.mp (hf₀ J₀ hJ₀)).2.2 I₀ (Finset.mem_filter.mp hI₀).1 hIJ₀)
        hnd₀
      refine ⟨u, v, w, p, q, huv, hvw, hwu, hvp, hpu, hwq, hqv, hR_arcs, hI_arcs, hJ_arcs,
        hbase.2.1, hbase.2.2.1, ?_, ?_, hbase.2.2.2.2.2⟩
      · intro P hP
        exact (private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
          hR_arcs hI_arcs hJ_arcs hdisjIJ
          haI_spec.1 (fun h => haI_ne_eI (Subtype.ext h)) (haI_spec.2 P hP)
          haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext (h.trans heJ_val.symm))) (haJ_spec.2 (f₀ J₀) (hf₀ J₀ hJ₀))
          ((Finset.mem_filter.mp hP).2.2 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀.symm)
          ((Finset.mem_filter.mp (hf₀ J₀ hJ₀)).2.2 I₀ (Finset.mem_filter.mp hI₀).1 hIJ₀)
          (hall_conf P hP (f₀ J₀) (hf₀ J₀ hJ₀))).2.2.2.1
      · intro Q hQ
        exact (private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
          hR_arcs hI_arcs hJ_arcs hdisjIJ
          haI_spec.1 (fun h => haI_ne_eI (Subtype.ext h)) (haI_spec.2 (f₀ I₀) (hf₀ I₀ hI₀))
          haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext (h.trans heJ_val.symm))) (haJ_spec.2 Q hQ)
          ((Finset.mem_filter.mp (hf₀ I₀ hI₀)).2.2 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀.symm)
          ((Finset.mem_filter.mp hQ).2.2 I₀ (Finset.mem_filter.mp hI₀).1 hIJ₀)
          (hall_conf (f₀ I₀) (hf₀ I₀ hI₀) Q hQ)).2.2.2.2.1
    · refine ⟨J₀, I₀, hJ₀, hI₀, hIJ₀.symm, ?_⟩
      rcases eJ with ⟨⟨u, v⟩, huv⟩
      obtain ⟨w, _, _, _, hvw, hwu, hR_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heJR)
      have heI_val : eI.1 = (v, w) := by
        rcases (hR_arcs eI).mp (mem_triArcs.mp heIR) with h | h | h
        · exact (heIJ_ne (Subtype.ext h)).elim
        · exact h
        · exfalso; dsimp only at hseq; rw [h] at hseq; exact D.loopless _ (hseq ▸ hvw)
      obtain ⟨p, _, _, _, hvp, hpu, hJ_arcs⟩ := dirTri_third_vertex (mem_triArcs.mp heJJ)
      have heII' : triHasArc D I₀ ⟨(v, w), hvw⟩ := by
        have : eI = ⟨(v, w), hvw⟩ := Subtype.ext heI_val; rw [← this]; exact mem_triArcs.mp heII
      obtain ⟨q, _, _, _, hwq, hqv, hI_arcs⟩ := dirTri_third_vertex heII'
      have hbase := private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
        hR_arcs hJ_arcs hI_arcs hdisjIJ.symm
        haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext h)) (haJ_spec.2 (f₀ J₀) (hf₀ J₀ hJ₀))
        haI_spec.1 (fun h => haI_ne_eI (Subtype.ext (h.trans heI_val.symm))) (haI_spec.2 (f₀ I₀) (hf₀ I₀ hI₀))
        ((Finset.mem_filter.mp (hf₀ J₀ hJ₀)).2.2 I₀ (Finset.mem_filter.mp hI₀).1 hIJ₀)
        ((Finset.mem_filter.mp (hf₀ I₀ hI₀)).2.2 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀.symm)
        (fun hd => hnd₀ hd.symm)
      refine ⟨u, v, w, p, q, huv, hvw, hwu, hvp, hpu, hwq, hqv, hR_arcs, hJ_arcs, hI_arcs,
        hbase.2.1, hbase.2.2.1, ?_, ?_, hbase.2.2.2.2.2⟩
      · intro Q hQ
        exact (private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
          hR_arcs hJ_arcs hI_arcs hdisjIJ.symm
          haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext h)) (haJ_spec.2 Q hQ)
          haI_spec.1 (fun h => haI_ne_eI (Subtype.ext (h.trans heI_val.symm))) (haI_spec.2 (f₀ I₀) (hf₀ I₀ hI₀))
          ((Finset.mem_filter.mp hQ).2.2 I₀ (Finset.mem_filter.mp hI₀).1 hIJ₀)
          ((Finset.mem_filter.mp (hf₀ I₀ hI₀)).2.2 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀.symm)
          (fun hd => hall_conf (f₀ I₀) (hf₀ I₀ hI₀) Q hQ hd.symm)).2.2.2.1
      · intro P hP
        exact (private_pair_forced_coordinates hOr huv hvw hwu hvp hpu hwq hqv
          hR_arcs hJ_arcs hI_arcs hdisjIJ.symm
          haJ_spec.1 (fun h => haJ_ne_eJ (Subtype.ext h)) (haJ_spec.2 (f₀ J₀) (hf₀ J₀ hJ₀))
          haI_spec.1 (fun h => haI_ne_eI (Subtype.ext (h.trans heI_val.symm))) (haI_spec.2 P hP)
          ((Finset.mem_filter.mp (hf₀ J₀ hJ₀)).2.2 I₀ (Finset.mem_filter.mp hI₀).1 hIJ₀)
          ((Finset.mem_filter.mp hP).2.2 J₀ (Finset.mem_filter.mp hJ₀).1 hIJ₀.symm)
          (fun hd => hall_conf P hP (f₀ J₀) (hf₀ J₀ hJ₀) hd.symm)).2.2.2.2.1
  -- Define `pairOf` by choosing an `OrderedConflict` pair for every `R ∈ residualRows D F M`.
  let pairOf : DirTri D → DirTri D × DirTri D := fun R =>
    if h : ∃ p : DirTri D × DirTri D, OrderedConflict R p.1 p.2
    then Classical.choose h else (R, R)
  have hpair_spec : ∀ R ∈ residualRows D F M, OrderedConflict R (pairOf R).1 (pairOf R).2 := fun R hR => by
    obtain ⟨I, J, hIJ⟩ := hex_ord R hR
    have hex : ∃ p : DirTri D × DirTri D, OrderedConflict R p.1 p.2 := ⟨(I, J), hIJ⟩
    simpa only [pairOf, hex, ↓reduceDIte] using Classical.choose_spec hex
  -- Step B: Verify singletons and global matching across all `R₁ ≠ R₂`!
  refine ⟨pairOf, fun R hR => ?_, fun R₁ hR1 R₂ hR2 hne => ?_⟩
  · obtain ⟨hI, hJ, hIJ, u, v, w, p, q, _, _, _, _, _, _, _, _, _, _, _, _, hPI_all, hPJ_all, hI52⟩ :=
      hpair_spec R hR
    have hRpr := hR_props R hR
    have hIcard : (privComps D F M (pairOf R).1).card = 1 := by
      have hneI : (privComps D F M (pairOf R).1).Nonempty := (Finset.mem_filter.mp (hRpr.2.1 hI)).2
      exact le_antisymm (Finset.card_le_one.mpr fun P₁ h1 P₂ h2 =>
        dirTri_eq_of_triHasArc_iff fun e => by rw [hPI_all P₁ h1, hPI_all P₂ h2])
        (Finset.card_pos.mpr hneI)
    have hJcard : (privComps D F M (pairOf R).2).card = 1 := by
      have hneJ : (privComps D F M (pairOf R).2).Nonempty := (Finset.mem_filter.mp (hRpr.2.1 hJ)).2
      exact le_antisymm (Finset.card_le_one.mpr fun P₁ h1 P₂ h2 =>
        dirTri_eq_of_triHasArc_iff fun e => by rw [hPJ_all P₁ h1, hPJ_all P₂ h2])
        (Finset.card_pos.mpr hneJ)
    exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1, hIcard⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hJ).1, hJcard⟩, hIJ, hI52⟩
  · have hO1 := hpair_spec R₁ hR1
    have hO2 := hpair_spec R₂ hR2
    exact residual_orderedConflict_disjoint hOr hM.1 hne hO1 hO2
      (Finset.mem_filter.mp ((hR_props R₁ hR1).2.1 hO1.1)).2
      (Finset.mem_filter.mp ((hR_props R₁ hR1).2.1 hO1.2.1)).2

/-- **Theorem 3.1 (Local 3-Exchange Form, Astra #126 §3 Eq. (5)):**
For any selected family `F` in any finite oriented graph `D` (zero width cap, zero multiplicity
cap!) and any locally 3-exchange-maximal packing `M ⊆ F`:
`tauSel D F ≤ A + 3 * D_inact + s / 2`. -/
theorem active_packing_exchange_bound_local {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3) :
    tauSel D F ≤
      (activeCenters D F M).card + 3 * (inactiveCenters D F M).card +
      (singleCompCenters D F M).card / 2 := by
  obtain ⟨pairOf, hpair_mem, hpair_disj⟩ := residual_pair_matching hOr hM
  have hres_le : 2 * (residualRows D F M).card ≤ (singleCompCenters D F M).card := by
    let pairSet : DirTri D → Finset (DirTri D) := fun R => {(pairOf R).1, (pairOf R).2}
    have hcard_union : ((residualRows D F M).biUnion pairSet).card =
        ∑ R ∈ residualRows D F M, (pairSet R).card :=
      Finset.card_biUnion fun R₁ hR1 R₂ hR2 hne => hpair_disj R₁ hR1 R₂ hR2 hne
    have hsum2 : ∑ R ∈ residualRows D F M, (pairSet R).card = 2 * (residualRows D F M).card := by
      rw [Finset.sum_congr rfl fun R hR => Finset.card_pair (hpair_mem R hR).2.2.1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hsub : (residualRows D F M).biUnion pairSet ⊆ singleCompCenters D F M := by
      intro I hI
      obtain ⟨R, hR, hIR⟩ := Finset.mem_biUnion.mp hI
      rcases Finset.mem_insert.mp hIR with rfl | h2
      · exact (hpair_mem R hR).1
      · rw [Finset.mem_singleton.mp h2]; exact (hpair_mem R hR).2.1
    calc 2 * (residualRows D F M).card
        = ((residualRows D F M).biUnion pairSet).card := by rw [hcard_union, hsum2]
      _ ≤ (singleCompCenters D F M).card := Finset.card_le_card hsub
  let pickArc : DirTri D → Arc D := fun R => ⟨(R.1.1, R.1.2.1), R.2.1⟩
  let C : Finset (Arc D) := activeAnchorCover D F M ∪ (residualRows D F M).image pickArc
  have hC_cov : IsTriCover D F C := by
    intro R hRF
    by_cases hres : Disjoint (triArcs D R) (activeAnchorCover D F M)
    · have hRmem : R ∈ residualRows D F M := Finset.mem_filter.mpr ⟨hRF, hres⟩
      exact ⟨pickArc R, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRmem), Or.inl rfl⟩
    · obtain ⟨e, heR, heC⟩ := Finset.not_disjoint_iff.mp hres
      exact ⟨e, Finset.mem_union_left _ heC, mem_triArcs.mp heR⟩
  calc tauSel D F ≤ C.card := tauSel_le_card hC_cov
    _ ≤ (activeAnchorCover D F M).card + ((residualRows D F M).image pickArc).card :=
        Finset.card_union_le _ _
    _ ≤ ((activeCenters D F M).card + 3 * (inactiveCenters D F M).card) +
        (residualRows D F M).card :=
        add_le_add (activeAnchorCover_card_le D F M) Finset.card_image_le
    _ ≤ (activeCenters D F M).card + 3 * (inactiveCenters D F M).card +
        (singleCompCenters D F M).card / 2 := by omega

/-- **Theorem 3.1 (Maximum-Packing Form, Astra #126 §3 Eq. (5)):**
For any selected family `F` in any finite oriented graph `D` and any maximum packing `M` of `F`:
`tauSel D F ≤ A + 3 * D_inact + s / 2`. -/
theorem active_packing_exchange_bound {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F) :
    tauSel D F ≤
      (activeCenters D F M).card + 3 * (inactiveCenters D F M).card +
      (singleCompCenters D F M).card / 2 :=
  active_packing_exchange_bound_local hOr (isLocallyExchangeMax_of_max hM hmax 3)

/-- **Theorem 3.1 Corollary (`2τ ≤ 3ν` for Entirely Active Packings, Width-Free & Multiplicity-Free):**
If some locally 3-exchange-maximal (in particular, maximum) packing `M` of `F` in an oriented
graph `D` is entirely active (`inactiveCenters D F M = ∅`), then `2 * tauSel D F ≤ 3 * nuSel D F`. -/
theorem entirely_active_packing_tuza_three_halves {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3)
    (hact : inactiveCenters D F M = ∅) :
    2 * tauSel D F ≤ 3 * nuSel D F := by
  have hbound := active_packing_exchange_bound_local hOr hM
  have hsum := activeCenters_add_inactiveCenters D F M
  have hs_le : (singleCompCenters D F M).card ≤ (activeCenters D F M).card :=
    Finset.card_le_card (singleCompCenters_subset_activeCenters D F M)
  have hMle : M.card ≤ nuSel D F := card_le_nuSel hM.1
  rw [hact, Finset.card_empty] at hbound hsum
  omega

/-- Specialization at `F = Finset.univ`: if some maximum packing of `D` is entirely active,
then `2 * tauC3 D ≤ 3 * nuC3 D`. -/
theorem entirely_active_packing_tuza_three_halves_univ {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D Finset.univ M 3)
    (hact : inactiveCenters D Finset.univ M = ∅) :
    2 * tauC3 D ≤ 3 * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact entirely_active_packing_tuza_three_halves hOr hM hact

/-- **Theorem 3.1 Equality Corollary (`τ = ν` when `I(5, 2)`-Free or `s ≤ 1`):**
If some locally 3-exchange-maximal packing `M` of `F` in an oriented graph `D` is entirely
active AND either `D` omits `I(5, 2)` as a subtournament or `(singleCompCenters D F M).card ≤ 1`,
then `tauSel D F = nuSel D F`. -/
theorem entirely_active_I52Free_tuza_eq {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3)
    (hact : inactiveCenters D F M = ∅)
    (hno : I52Free D ∨ (singleCompCenters D F M).card ≤ 1) :
    tauSel D F = nuSel D F := by
  have hnu_le_tau := nuSel_le_tauSel D F
  have hMle : M.card ≤ nuSel D F := card_le_nuSel hM.1
  have hsum := activeCenters_add_inactiveCenters D F M
  rw [hact, Finset.card_empty] at hsum
  rcases hno with hfree | hs1
  · obtain ⟨pairOf, hpair_mem, _⟩ := residual_pair_matching hOr hM
    have hres_emp : residualRows D F M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro R hR
      exact hfree (hpair_mem R hR).2.2.2
    have hcov : IsTriCover D F (activeAnchorCover D F M) := by
      intro R hRF
      by_contra hno_e
      push Not at hno_e
      have hdisj : Disjoint (triArcs D R) (activeAnchorCover D F M) := by
        rw [Finset.disjoint_left]
        intro e heR heC
        exact hno_e e heC (mem_triArcs.mp heR)
      have hmem : R ∈ residualRows D F M := Finset.mem_filter.mpr ⟨hRF, hdisj⟩
      rw [hres_emp] at hmem
      exact Finset.notMem_empty R hmem
    have htau_le : tauSel D F ≤ (activeAnchorCover D F M).card := tauSel_le_card hcov
    have hac_le := activeAnchorCover_card_le D F M
    rw [hact, Finset.card_empty] at hac_le
    omega
  · have hbound := active_packing_exchange_bound_local hOr hM
    rw [hact, Finset.card_empty] at hbound
    omega

/-- Specialization of `entirely_active_I52Free_tuza_eq` to `F = Finset.univ`. -/
theorem entirely_active_I52Free_tuza_eq_univ {D : Digraph V} (hOr : D.IsOriented)
    {M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D Finset.univ M 3)
    (hact : inactiveCenters D Finset.univ M = ∅)
    (hno : I52Free D ∨ (singleCompCenters D Finset.univ M).card ≤ 1) :
    tauC3 D = nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact entirely_active_I52Free_tuza_eq hOr hM hact hno

end ActivePackingExchange

/-! ## Section 3: Vertex-Pivot Bipartite Duality (Eq. (6)) & Strict Unit Saving (Lemma 4.1) -/

section VertexPivotAndDefect

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer Tuza defect `s(F) = 2 ν(F) - τ(F)` in `ℤ`. -/
noncomputable def tuzaDefect (D : Digraph V) (F : Finset (DirTri D)) : ℤ :=
  2 * (nuSel D F : ℤ) - (tauSel D F : ℤ)

omit [DecidableEq V] in
@[simp]
lemma tuzaDefect_empty (D : Digraph V) : tuzaDefect D ∅ = 0 := by
  simp [tuzaDefect]

/-- Exact additivity of `tuzaDefect` across arc-disjoint subfamilies. -/
theorem tuzaDefect_union_of_arcDisjoint {D : Digraph V} {F₁ F₂ : Finset (DirTri D)}
    (hdisj : ∀ t₁ ∈ F₁, ∀ t₂ ∈ F₂, Disjoint (triArcs D t₁) (triArcs D t₂)) :
    tuzaDefect D (F₁ ∪ F₂) = tuzaDefect D F₁ + tuzaDefect D F₂ := by
  dsimp only [tuzaDefect]
  rw [nuSel_union_eq_of_arcDisjoint hdisj, tauSel_union_eq_of_arcDisjoint hdisj]
  push_cast; ring

/-- The three vertices of a directed triangle `t`. -/
def triVerts (D : Digraph V) (t : DirTri D) : Finset V :=
  {t.1.1, t.1.2.1, t.1.2.2}

lemma triVerts_card {D : Digraph V} (t : DirTri D) : (triVerts D t).card = 3 := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  dsimp only [triVerts]
  rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h23]

lemma arc_endpoints_mem_triVerts {D : Digraph V} {t : DirTri D} {e : Arc D}
    (h : triHasArc D t e) : e.1.1 ∈ triVerts D t ∧ e.1.2 ∈ triVerts D t := by
  simp only [triVerts, Finset.mem_insert, Finset.mem_singleton]
  rcases h with h | h | h <;> rw [h] <;> simp

/-- Triangles in `F` containing vertex `v`. -/
def trisAt (D : Digraph V) (F : Finset (DirTri D)) (v : V) : Finset (DirTri D) :=
  F.filter fun t => v ∈ triVerts D t

/-- Outgoing arc of triangle `t` at `v` (when `v ∈ triVerts D t`). -/
def outArcAt (D : Digraph V) (v : V) (t : DirTri D) : Arc D :=
  if v = t.1.1 then ⟨(t.1.1, t.1.2.1), t.2.1⟩
  else if v = t.1.2.1 then ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩
  else ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩

/-- Incoming arc of triangle `t` at `v` (when `v ∈ triVerts D t`). -/
def inArcAt (D : Digraph V) (v : V) (t : DirTri D) : Arc D :=
  if v = t.1.1 then ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩
  else if v = t.1.2.1 then ⟨(t.1.1, t.1.2.1), t.2.1⟩
  else ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩

/-- Opposite arc of triangle `t` avoiding `v` (when `v ∈ triVerts D t`). -/
def oppArcAt (D : Digraph V) (v : V) (t : DirTri D) : Arc D :=
  if v = t.1.1 then ⟨(t.1.2.1, t.1.2.2), t.2.2.1⟩
  else if v = t.1.2.1 then ⟨(t.1.2.2, t.1.1), t.2.2.2.1⟩
  else ⟨(t.1.1, t.1.2.1), t.2.1⟩

lemma outArcAt_mem {D : Digraph V} (v : V) (t : DirTri D) : triHasArc D t (outArcAt D v t) := by
  dsimp only [outArcAt]; split_ifs <;> simp [triHasArc]

lemma inArcAt_mem {D : Digraph V} (v : V) (t : DirTri D) : triHasArc D t (inArcAt D v t) := by
  dsimp only [inArcAt]; split_ifs <;> simp [triHasArc]

lemma oppArcAt_mem {D : Digraph V} (v : V) (t : DirTri D) : triHasArc D t (oppArcAt D v t) := by
  dsimp only [oppArcAt]; split_ifs <;> simp [triHasArc]

lemma triHasArc_iff_pivot {D : Digraph V} (v : V) (t : DirTri D) (e : Arc D) :
    triHasArc D t e ↔ e = outArcAt D v t ∨ e = inArcAt D v t ∨ e = oppArcAt D v t := by
  dsimp only [outArcAt, inArcAt, oppArcAt]
  split_ifs <;> simp only [triHasArc, Subtype.ext_iff] <;> tauto

lemma outArcAt_fst {D : Digraph V} {v : V} {t : DirTri D} (hv : v ∈ triVerts D t) :
    (outArcAt D v t).1.1 = v := by
  simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv
  dsimp only [outArcAt]
  split_ifs with h1 h2
  · exact h1.symm
  · exact h2.symm
  · rcases hv with h | h | h; exact (h1 h).elim; exact (h2 h).elim; exact h.symm

lemma inArcAt_snd {D : Digraph V} {v : V} {t : DirTri D} (hv : v ∈ triVerts D t) :
    (inArcAt D v t).1.2 = v := by
  simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv
  dsimp only [inArcAt]
  split_ifs with h1 h2
  · exact h1.symm
  · exact h2.symm
  · rcases hv with h | h | h; exact (h1 h).elim; exact (h2 h).elim; exact h.symm

lemma oppArcAt_endpoints {D : Digraph V} {v : V} {t : DirTri D} (hv : v ∈ triVerts D t) :
    (oppArcAt D v t).1.1 = (outArcAt D v t).1.2 ∧
    (oppArcAt D v t).1.2 = (inArcAt D v t).1.1 ∧
    (oppArcAt D v t).1.1 ≠ v ∧ (oppArcAt D v t).1.2 ≠ v := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv
  dsimp only [outArcAt, inArcAt, oppArcAt]
  split_ifs with h1 h2
  · subst h1; exact ⟨rfl, rfl, h12.symm, h31⟩
  · subst h2; exact ⟨rfl, rfl, h23.symm, h12⟩
  · rcases hv with h | h | h
    · exact (h1 h).elim
    · exact (h2 h).elim
    · subst h; exact ⟨rfl, rfl, h31.symm, h23⟩

lemma oppArcAt_inj {D : Digraph V} {v : V} {t₁ t₂ : DirTri D}
    (h1 : v ∈ triVerts D t₁) (h2 : v ∈ triVerts D t₂)
    (heq : oppArcAt D v t₁ = oppArcAt D v t₂) : t₁ = t₂ := by
  have he1 := oppArcAt_endpoints h1
  have he2 := oppArcAt_endpoints h2
  have hout_eq : outArcAt D v t₁ = outArcAt D v t₂ := Subtype.ext (Prod.ext
    ((outArcAt_fst h1).trans (outArcAt_fst h2).symm)
    (he1.1.symm.trans ((congrArg (fun a : Arc D => a.1.1) heq).trans he2.1)))
  have hne : outArcAt D v t₁ ≠ oppArcAt D v t₁ := fun h =>
    he1.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).symm.trans (outArcAt_fst h1))
  exact dirTri_unique_of_two_arcs_general hne (outArcAt_mem v t₁) (oppArcAt_mem v t₁)
    (hout_eq ▸ outArcAt_mem v t₂) (heq ▸ oppArcAt_mem v t₂)

omit [DecidableEq V] in
lemma dirTri_arc_fst_inj {D : Digraph V} {t : DirTri D} {e₁ e₂ : Arc D}
    (h1 : triHasArc D t e₁) (h2 : triHasArc D t e₂) (hfst : e₁.1.1 = e₂.1.1) : e₁ = e₂ := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  apply Subtype.ext
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp only [h1, h2] at hfst ⊢
  all_goals first
    | exact (h12 hfst).elim | exact (h12 hfst.symm).elim
    | exact (h23 hfst).elim | exact (h23 hfst.symm).elim
    | exact (h31 hfst).elim | exact (h31 hfst.symm).elim

omit [DecidableEq V] in
lemma dirTri_arc_snd_inj {D : Digraph V} {t : DirTri D} {e₁ e₂ : Arc D}
    (h1 : triHasArc D t e₁) (h2 : triHasArc D t e₂) (hsnd : e₁.1.2 = e₂.1.2) : e₁ = e₂ := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne t
  apply Subtype.ext
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp only [h1, h2] at hsnd ⊢
  all_goals first
    | exact (h12 hsnd).elim | exact (h12 hsnd.symm).elim
    | exact (h23 hsnd).elim | exact (h23 hsnd.symm).elim
    | exact (h31 hsnd).elim | exact (h31 hsnd.symm).elim

/-- **Vertex-Pivot Bipartite König Decomposition (digons allowed):**
At any vertex `v`, König's bipartite matching theorem (via `konig_bipartite_matching_of_matroid_intersection`)
produces a matching `M_v ⊆ trisAt D F v` and incident-arc cover `X_v` of `trisAt D F v` with
`|X_v| ≤ |M_v|` and pairwise distinct outgoing, incoming, and opposite arcs on `M_v`. -/
theorem exists_vertex_pivot (D : Digraph V) (F : Finset (DirTri D)) (v : V) :
    ∃ (M_v : Finset (DirTri D)) (X_v : Finset (Arc D)),
      M_v ⊆ trisAt D F v ∧
      IsTriPacking D F M_v ∧
      X_v.card ≤ M_v.card ∧
      (∀ t ∈ trisAt D F v, ∃ e ∈ X_v, triHasArc D t e) ∧
      (∀ t₁ ∈ M_v, ∀ t₂ ∈ M_v, t₁ ≠ t₂ →
        outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂) := by
  let B := {t : DirTri D // t ∈ trisAt D F v}
  obtain ⟨Msub, CL, CR, hlinj, hrinj, hcov, hcard⟩ :=
    konig_bipartite_matching_of_matroid_intersection
      (left := fun t : B => outArcAt D v t.1)
      (right := fun t : B => inArcAt D v t.1)
  let M_v : Finset (DirTri D) := Msub.image Subtype.val
  let X_v : Finset (Arc D) := CL ∪ CR
  have hMv_sub : M_v ⊆ trisAt D F v := fun t ht => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht; exact s.2
  have hMv_card : M_v.card = Msub.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hdistinct : ∀ t₁ ∈ M_v, ∀ t₂ ∈ M_v, t₁ ≠ t₂ →
      outArcAt D v t₁ ≠ outArcAt D v t₂ ∧ inArcAt D v t₁ ≠ inArcAt D v t₂ := by
    intro t₁ ht1 t₂ ht2 hne
    obtain ⟨s₁, hs1, rfl⟩ := Finset.mem_image.mp ht1
    obtain ⟨s₂, hs2, rfl⟩ := Finset.mem_image.mp ht2
    exact ⟨fun h => hne (congrArg Subtype.val (hlinj s₁ hs1 s₂ hs2 h)),
           fun h => hne (congrArg Subtype.val (hrinj s₁ hs1 s₂ hs2 h))⟩
  have hpack : IsTriPacking D F M_v := by
    refine ⟨hMv_sub.trans (Finset.filter_subset _ _), fun t₁ ht1 t₂ ht2 hne => ?_⟩
    have hv1 : v ∈ triVerts D t₁ := (Finset.mem_filter.mp (hMv_sub ht1)).2
    have hv2 : v ∈ triVerts D t₂ := (Finset.mem_filter.mp (hMv_sub ht2)).2
    have hdis := hdistinct t₁ ht1 t₂ ht2 hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    have he1' := (triHasArc_iff_pivot v t₁ e).mp (mem_triArcs.mp he1)
    have he2' := (triHasArc_iff_pivot v t₂ e).mp (mem_triArcs.mp he2)
    have ho1 := outArcAt_fst hv1; have ho2 := outArcAt_fst hv2
    have hi1 := inArcAt_snd hv1; have hi2 := inArcAt_snd hv2
    have hp1 := oppArcAt_endpoints hv1; have hp2 := oppArcAt_endpoints hv2
    rcases he1' with rfl | rfl | rfl <;> rcases he2' with h | h | h
    · exact hdis.1 h
    · exact D.loopless v (by have hadj := (outArcAt D v t₁).2; rw [ho1, h, hi2] at hadj; exact hadj)
    · exact hp2.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).symm.trans ho1)
    · exact D.loopless v (by have hadj := (inArcAt D v t₁).2; rw [hi1, h, ho2] at hadj; exact hadj)
    · exact hdis.2 h
    · exact hp2.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).symm.trans hi1)
    · exact hp1.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).trans ho2)
    · exact hp1.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).trans hi2)
    · exact hne (oppArcAt_inj hv1 hv2 h)
  refine ⟨M_v, X_v, hMv_sub, hpack, ?_, fun t ht => ?_, hdistinct⟩
  · calc X_v.card ≤ CL.card + CR.card := Finset.card_union_le CL CR
      _ = Msub.card := hcard.symm
      _ = M_v.card := hMv_card.symm
  · rcases hcov ⟨t, ht⟩ with hL | hR
    · exact ⟨outArcAt D v t, Finset.mem_union_left _ hL, outArcAt_mem v t⟩
    · exact ⟨inArcAt D v t, Finset.mem_union_right _ hR, inArcAt_mem v t⟩

/-- **Vertex-Pivot Duality (Eq. (6), Astra #126 §4.1, digons allowed):**
Given a König pivot `(M_v, X_v)` at vertex `v` with opposite-arc set `B_v = oppArcAt v '' M_v`
and residual family `F' = {t ∈ F | v ∉ V(t) ∧ Disjoint (triArcs t) B_v}`:
1. `ν(F) ≥ |M_v| + ν(F')`;
2. `τ(F) ≤ 2 |M_v| + τ(F')`;
3. `tuzaDefect D F ≥ tuzaDefect D F'`. -/
theorem vertex_pivot_duality {D : Digraph V} {F M_v : Finset (DirTri D)} {X_v : Finset (Arc D)}
    {v : V}
    (hMv_sub : M_v ⊆ trisAt D F v) (hpack : IsTriPacking D F M_v)
    (hX_card : X_v.card ≤ M_v.card)
    (hX_cov : ∀ t ∈ trisAt D F v, ∃ e ∈ X_v, triHasArc D t e) :
    let B_v := M_v.image (oppArcAt D v)
    let F' := F.filter fun t => v ∉ triVerts D t ∧ Disjoint (triArcs D t) B_v
    M_v.card + nuSel D F' ≤ nuSel D F ∧
    tauSel D F ≤ 2 * M_v.card + tauSel D F' ∧
    tuzaDefect D F' ≤ tuzaDefect D F := by
  intro B_v F'
  have hdisj_Mv_F' : ∀ t₁ ∈ M_v, ∀ t₂ ∈ F', Disjoint (triArcs D t₁) (triArcs D t₂) := by
    intro t₁ ht1 t₂ ht2
    have hv1 : v ∈ triVerts D t₁ := (Finset.mem_filter.mp (hMv_sub ht1)).2
    obtain ⟨_, hv2_not, hdisjB⟩ := Finset.mem_filter.mp ht2
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp he2)
    rcases (triHasArc_iff_pivot v t₁ e).mp (mem_triArcs.mp he1) with rfl | rfl | rfl
    · exact hv2_not (outArcAt_fst hv1 ▸ hep.1)
    · exact hv2_not (inArcAt_snd hv1 ▸ hep.2)
    · exact Finset.disjoint_left.mp hdisjB he2 (Finset.mem_image_of_mem _ ht1)
  have hnu : M_v.card + nuSel D F' ≤ nuSel D F := by
    obtain ⟨P', hP', hP'card⟩ := exists_max_triPacking D F'
    have hdisj_fin : Disjoint M_v P' := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨e, he⟩ := triArcs_nonempty t
      exact Finset.disjoint_left.mp (hdisj_Mv_F' t ht1 t (hP'.1 ht2)) he he
    have hP_union : IsTriPacking D F (M_v ∪ P') := by
      refine ⟨Finset.union_subset hpack.1 (hP'.1.trans (Finset.filter_subset _ _)),
        fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
      · exact hpack.2 t₁ h1' t₂ h2' hne
      · exact hdisj_Mv_F' t₁ h1' t₂ (hP'.1 h2')
      · exact (hdisj_Mv_F' t₂ h2' t₁ (hP'.1 h1')).symm
      · exact hP'.2 t₁ h1' t₂ h2' hne
    rw [← hP'card, ← Finset.card_union_of_disjoint hdisj_fin]
    exact card_le_nuSel hP_union
  have htau : tauSel D F ≤ 2 * M_v.card + tauSel D F' := by
    obtain ⟨C', hC', hC'card⟩ := exists_min_triCover D F'
    have hcov : IsTriCover D F (X_v ∪ B_v ∪ C') := by
      intro t htF
      by_cases hv : v ∈ triVerts D t
      · obtain ⟨e, heX, het⟩ := hX_cov t (Finset.mem_filter.mpr ⟨htF, hv⟩)
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ heX), het⟩
      · by_cases hdisjB : Disjoint (triArcs D t) B_v
        · obtain ⟨e, heC, het⟩ := hC' t (Finset.mem_filter.mpr ⟨htF, hv, hdisjB⟩)
          exact ⟨e, Finset.mem_union_right _ heC, het⟩
        · obtain ⟨e, het, heB⟩ := Finset.not_disjoint_iff.mp hdisjB
          exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ heB), mem_triArcs.mp het⟩
    calc tauSel D F ≤ (X_v ∪ B_v ∪ C').card := tauSel_le_card hcov
      _ ≤ (X_v ∪ B_v).card + C'.card := Finset.card_union_le _ _
      _ ≤ X_v.card + B_v.card + C'.card := add_le_add (Finset.card_union_le _ _) le_rfl
      _ ≤ M_v.card + M_v.card + tauSel D F' := by
          have hB : B_v.card ≤ M_v.card := Finset.card_image_le
          omega
      _ = 2 * M_v.card + tauSel D F' := by omega
  refine ⟨hnu, htau, ?_⟩
  dsimp only [tuzaDefect]
  omega

omit [DecidableEq V] in
/-- **Lemma 4.1 (Strict Unit Saving, Astra #126 §4.1, digons allowed):**
Every nonempty selected family `F` of directed triangles in any finite loopless digraph
satisfies `1 ≤ tuzaDefect D F` (equivalently `tauSel D F + 1 ≤ 2 * nuSel D F`). -/
theorem defect_ge_one_of_nonempty {D : Digraph V} {F : Finset (DirTri D)} (hne : F.Nonempty) :
    1 ≤ tuzaDefect D F := by
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    obtain ⟨T₀, hT₀⟩ := hne
    let v : V := T₀.1.1
    have hvT₀ : v ∈ triVerts D T₀ := by simp [triVerts, v]
    obtain ⟨M_v, X_v, hMv_sub, hpack, hX_card, hX_cov, hdistinct⟩ := exists_vertex_pivot D F v
    let B_v := M_v.image (oppArcAt D v)
    let F' := F.filter fun t => v ∉ triVerts D t ∧ Disjoint (triArcs D t) B_v
    have ⟨hnu_piv, htau_piv, hdef_piv⟩ := vertex_pivot_duality hMv_sub hpack hX_card hX_cov
    have hF'_lt : F'.card < F.card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq => ?_⟩)
      have hT₀' : T₀ ∈ F' := heq ▸ hT₀
      exact (Finset.mem_filter.mp hT₀').2.1 hvT₀
    by_cases hF'_ne : F'.Nonempty
    · exact (ih F'.card (hcard ▸ hF'_lt) hF'_ne rfl).trans hdef_piv
    · rw [Finset.not_nonempty_iff_eq_empty] at hF'_ne
      set p := M_v.card
      have hp_pos : 1 ≤ p := by
        obtain ⟨e, heX, _⟩ := hX_cov T₀ (Finset.mem_filter.mpr ⟨hT₀, hvT₀⟩)
        have hXpos : 1 ≤ X_v.card := Finset.card_pos.mpr ⟨e, heX⟩
        omega
      change p + nuSel D F' ≤ nuSel D F at hnu_piv
      change tauSel D F ≤ 2 * p + tauSel D F' at htau_piv
      rw [hF'_ne, nuSel_empty, add_zero] at hnu_piv
      rw [hF'_ne, tauSel_empty, add_zero] at htau_piv
      by_contra hlt
      have hnu_eq : nuSel D F = p := by dsimp only [tuzaDefect] at hlt; omega
      have htau_eq : tauSel D F = 2 * p := by dsimp only [tuzaDefect] at hlt; omega
      have hB_card : B_v.card = p :=
        Finset.card_image_of_injOn fun t₁ h1 t₂ h2 heq =>
          oppArcAt_inj (Finset.mem_filter.mp (hMv_sub h1)).2 (Finset.mem_filter.mp (hMv_sub h2)).2 heq
      -- Since `|B_v| = p < 2p = τ(F)`, some row `R ∈ F` avoids `B_v`; emptiness of `F'` forces `v ∈ V(R)`.
      have hR_ex : ∃ R ∈ F, Disjoint (triArcs D R) B_v := by
        by_contra hall
        push Not at hall
        have hcovB : IsTriCover D F B_v := fun t ht => by
          obtain ⟨e, het, heB⟩ := Finset.not_disjoint_iff.mp (hall t ht)
          exact ⟨e, heB, mem_triArcs.mp het⟩
        have hle := tauSel_le_card hcovB
        omega
      obtain ⟨R, hRF, hRdisjB⟩ := hR_ex
      have hvR : v ∈ triVerts D R := by
        by_contra hnv
        have hmem : R ∈ F' := Finset.mem_filter.mpr ⟨hRF, hnv, hRdisjB⟩
        rw [hF'_ne] at hmem; exact Finset.notMem_empty R hmem
      let M₀ : Finset (DirTri D) :=
        M_v.filter fun t => outArcAt D v t = outArcAt D v R ∨ inArcAt D v t = inArcAt D v R
      set j := M₀.card
      have hj_le2 : j ≤ 2 := by
        let M_out := M_v.filter fun t => outArcAt D v t = outArcAt D v R
        let M_in := M_v.filter fun t => inArcAt D v t = inArcAt D v R
        have hsub : M₀ ⊆ M_out ∪ M_in := fun t ht => by
          obtain ⟨htM, hcond⟩ := Finset.mem_filter.mp ht
          rcases hcond with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htM, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htM, h⟩)
        have h1 : M_out.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          by_contra hne
          exact (hdistinct a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne).1
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        have h2 : M_in.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          by_contra hne
          exact (hdistinct a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne).2
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      -- Helper: any `t ∈ M_v \ M₀` is arc-disjoint from `R`.
      have hdisj_R_rest : ∀ t ∈ M_v \ M₀, Disjoint (triArcs D R) (triArcs D t) := by
        intro t ht
        obtain ⟨htM, htn0⟩ := Finset.mem_sdiff.mp ht
        have hv_t : v ∈ triVerts D t := (Finset.mem_filter.mp (hMv_sub htM)).2
        have hno_inc : outArcAt D v t ≠ outArcAt D v R ∧ inArcAt D v t ≠ inArcAt D v R := by
          constructor <;> intro heq <;> exact htn0 (Finset.mem_filter.mpr ⟨htM, by tauto⟩)
        rw [Finset.disjoint_left]
        intro e heR het
        have heR' := (triHasArc_iff_pivot v R e).mp (mem_triArcs.mp heR)
        have het' := (triHasArc_iff_pivot v t e).mp (mem_triArcs.mp het)
        have hoR := outArcAt_fst hvR; have hot := outArcAt_fst hv_t
        have hiR := inArcAt_snd hvR; have hit := inArcAt_snd hv_t
        have hpR := oppArcAt_endpoints hvR; have hpt := oppArcAt_endpoints hv_t
        rcases heR' with rfl | rfl | rfl <;> rcases het' with h | h | h
        · exact hno_inc.1 h.symm
        · exact D.loopless v (by have hadj := (outArcAt D v R).2; rw [hoR, h, hit] at hadj; exact hadj)
        · exact hpt.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).symm.trans hoR)
        · exact D.loopless v (by have hadj := (inArcAt D v R).2; rw [hiR, h, hot] at hadj; exact hadj)
        · exact hno_inc.2 h.symm
        · exact hpt.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).symm.trans hiR)
        · exact hpR.2.2.1 ((congrArg (fun a : Arc D => a.1.1) h).trans hot)
        · exact hpR.2.2.2 ((congrArg (fun a : Arc D => a.1.2) h).trans hit)
        · exact Finset.disjoint_left.mp hRdisjB heR (h ▸ Finset.mem_image_of_mem _ htM)
      have hj_pos : 1 ≤ j := by
        by_contra hj0
        have hM0_emp : M₀ = ∅ := Finset.card_eq_zero.mp (by omega)
        have hRnM : R ∉ M_v := fun hRM =>
          Finset.disjoint_left.mp hRdisjB (mem_triArcs.mpr (oppArcAt_mem v R)) (Finset.mem_image_of_mem _ hRM)
        have hPnew : IsTriPacking D F (insert R M_v) := by
          refine ⟨Finset.insert_subset hRF hpack.1, fun t₁ h1 t₂ h2 hne => ?_⟩
          rcases Finset.mem_insert.mp h1 with h1R | h1M <;> rcases Finset.mem_insert.mp h2 with h2R | h2M
          · exact (hne (h1R.trans h2R.symm)).elim
          · rw [h1R]; exact hdisj_R_rest t₂ (Finset.mem_sdiff.mpr ⟨h2M, by simp [hM0_emp]⟩)
          · rw [h2R]; exact (hdisj_R_rest t₁ (Finset.mem_sdiff.mpr ⟨h1M, by simp [hM0_emp]⟩)).symm
          · exact hpack.2 t₁ h1M t₂ h2M hne
        have hle := card_le_nuSel hPnew
        rw [Finset.card_insert_of_notMem hRnM] at hle
        omega
      let B₀ : Finset (Arc D) := M₀.image (oppArcAt D v)
      have hB₀_sub : B₀ ⊆ B_v := Finset.image_subset_image (Finset.filter_subset _ _)
      have hB₀_card : B₀.card = j :=
        Finset.card_image_of_injOn fun t₁ h1 t₂ h2 heq =>
          oppArcAt_inj (Finset.mem_filter.mp (hMv_sub (Finset.mem_filter.mp h1).1)).2
            (Finset.mem_filter.mp (hMv_sub (Finset.mem_filter.mp h2).1)).2 heq
      let G : Finset (DirTri D) := F.filter fun t => v ∉ triVerts D t ∧ Disjoint (triArcs D t) (B_v \ B₀)
      have hG_hits_B₀ : ∀ q ∈ G, ¬ Disjoint (triArcs D q) B₀ := by
        intro q hq hdisj0
        obtain ⟨hqF, hnv, hdisj_rest⟩ := Finset.mem_filter.mp hq
        have hdisj_all : Disjoint (triArcs D q) B_v := by
          rw [Finset.disjoint_left]
          intro e heq heB
          by_cases he0 : e ∈ B₀
          · exact Finset.disjoint_left.mp hdisj0 heq he0
          · exact Finset.disjoint_left.mp hdisj_rest heq (Finset.mem_sdiff.mpr ⟨heB, he0⟩)
        have hmem : q ∈ F' := Finset.mem_filter.mpr ⟨hqF, hnv, hdisj_all⟩
        rw [hF'_ne] at hmem; exact Finset.notMem_empty q hmem
      have htauG_ge : j ≤ tauSel D G := by
        obtain ⟨CG, hCG, hCGcard⟩ := exists_min_triCover D G
        have hcovF : IsTriCover D F (X_v ∪ (B_v \ B₀) ∪ CG) := by
          intro t htF
          by_cases hv : v ∈ triVerts D t
          · obtain ⟨e, heX, het⟩ := hX_cov t (Finset.mem_filter.mpr ⟨htF, hv⟩)
            exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ heX), het⟩
          · by_cases hd : Disjoint (triArcs D t) (B_v \ B₀)
            · obtain ⟨e, heC, het⟩ := hCG t (Finset.mem_filter.mpr ⟨htF, hv, hd⟩)
              exact ⟨e, Finset.mem_union_right _ heC, het⟩
            · obtain ⟨e, het, heB⟩ := Finset.not_disjoint_iff.mp hd
              exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ heB), mem_triArcs.mp het⟩
        have hle := tauSel_le_card hcovF
        have hcard_c : (X_v ∪ (B_v \ B₀) ∪ CG).card ≤ X_v.card + (B_v \ B₀).card + CG.card :=
          (Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl)
        have hsdiff : (B_v \ B₀).card = p - j := by
          rw [Finset.card_sdiff_of_subset hB₀_sub, hB_card, hB₀_card]
        have hj_le_p : j ≤ p := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      -- Extract a packing `Q ⊆ G` of size `j ∈ {1, 2}`!
      have hQ_ex : ∃ Q : Finset (DirTri D), IsTriPacking D G Q ∧ Q.card = j := by
        have hj_cases : j = 1 ∨ j = 2 := by omega
        rcases hj_cases with hj1 | hj2
        · have hGne : G.Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, tauSel_empty] at htauG_ge; omega
          obtain ⟨q₁, hq₁⟩ := hGne
          exact ⟨{q₁}, ⟨Finset.singleton_subset_iff.mpr hq₁,
            fun a ha b hb hne => (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim⟩,
            by rw [Finset.card_singleton, hj1]⟩
        · have hpair_disj : ∃ q₁ ∈ G, ∃ q₂ ∈ G, Disjoint (triArcs D q₁) (triArcs D q₂) := by
            by_contra hall
            push Not at hall
            have htau1 : tauSel D G ≤ 1 := by
              by_cases hG1 : G.card ≤ 1
              · by_cases hG0 : G = ∅
                · rw [hG0, tauSel_empty]; omega
                · have hGcard1 : G.card = 1 := by
                    have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hG0); omega
                  obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hGcard1
                  obtain ⟨e, he⟩ := triArcs_nonempty q₀
                  exact (tauSel_le_card (C := {e}) fun t ht => by
                    rw [hq₀, Finset.mem_singleton] at ht; subst ht
                    exact ⟨e, Finset.mem_singleton_self e, mem_triArcs.mp he⟩).trans (by simp)
              · obtain ⟨q₁, hq1, q₂, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
                obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp (hall q₁ hq1 q₂ hq2)
                have hcov_e : IsTriCover D G {e} := by
                  intro q hq
                  refine ⟨e, Finset.mem_singleton_self e, ?_⟩
                  by_cases hqq1 : q = q₁
                  · exact hqq1 ▸ mem_triArcs.mp he1
                  · by_cases hqq2 : q = q₂
                    · exact hqq2 ▸ mem_triArcs.mp he2
                    · obtain ⟨e', he'1, he'q⟩ := Finset.not_disjoint_iff.mp (hall q₁ hq1 q hq)
                      by_cases hee' : e = e'
                      · exact hee' ▸ mem_triArcs.mp he'q
                      · exfalso
                        have hdisj := disjoint_of_distinct_shared_arcs hq12.symm hqq1 hee'
                          (mem_triArcs.mp he1) (mem_triArcs.mp he2) (mem_triArcs.mp he'1) (mem_triArcs.mp he'q)
                        exact hall q₂ hq2 q hq hdisj
                exact (tauSel_le_card hcov_e).trans (by simp)
            omega
          obtain ⟨q₁, hq1, q₂, hq2, hdisj12⟩ := hpair_disj
          have hne12 : q₁ ≠ q₂ := fun h => by
            obtain ⟨e, he⟩ := triArcs_nonempty q₁
            exact Finset.disjoint_left.mp hdisj12 he (h ▸ he)
          refine ⟨{q₁, q₂}, ⟨Finset.insert_subset hq1 (Finset.singleton_subset_iff.mpr hq2),
            fun a ha b hb hne => ?_⟩, by rw [Finset.card_pair hne12, hj2]⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact hdisj12
          · exact hdisj12.symm
          · exact (hne rfl).elim
      obtain ⟨Q, hQ, hQcard⟩ := hQ_ex
      -- Every `q ∈ Q` is arc-disjoint from `M_v \ M₀` AND from `R`!
      have hdisj_Q_rest : ∀ q ∈ Q, ∀ t ∈ M_v \ M₀, Disjoint (triArcs D q) (triArcs D t) := by
        intro q hq t ht
        obtain ⟨_, hnv_q, hdisj_q⟩ := Finset.mem_filter.mp (hQ.1 hq)
        obtain ⟨htM, htn0⟩ := Finset.mem_sdiff.mp ht
        have hv_t : v ∈ triVerts D t := (Finset.mem_filter.mp (hMv_sub htM)).2
        rw [Finset.disjoint_left]
        intro e heq het
        have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp heq)
        rcases (triHasArc_iff_pivot v t e).mp (mem_triArcs.mp het) with rfl | rfl | rfl
        · exact hnv_q (outArcAt_fst hv_t ▸ hep.1)
        · exact hnv_q (inArcAt_snd hv_t ▸ hep.2)
        · have he_not_B0 : oppArcAt D v t ∉ B₀ := by
            intro hmem
            obtain ⟨t', ht'0, heq'⟩ := Finset.mem_image.mp hmem
            have hteq : t' = t := oppArcAt_inj
              (Finset.mem_filter.mp (hMv_sub (Finset.mem_filter.mp ht'0).1)).2 hv_t heq'
            exact htn0 (hteq ▸ ht'0)
          exact Finset.disjoint_left.mp hdisj_q heq
            (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ htM, he_not_B0⟩)
      have hdisj_Q_R : ∀ q ∈ Q, Disjoint (triArcs D q) (triArcs D R) := by
        intro q hq
        have hqG := hQ.1 hq
        obtain ⟨_, hnv_q, _⟩ := Finset.mem_filter.mp hqG
        obtain ⟨b, hbq, hbB0⟩ := Finset.not_disjoint_iff.mp (hG_hits_B₀ q hqG)
        obtain ⟨t, ht0, rfl⟩ := Finset.mem_image.mp hbB0
        obtain ⟨htM, hinc⟩ := Finset.mem_filter.mp ht0
        have hv_t : v ∈ triVerts D t := (Finset.mem_filter.mp (hMv_sub htM)).2
        have hb_ne_oppR : oppArcAt D v t ≠ oppArcAt D v R := fun heq =>
          Finset.disjoint_left.mp hRdisjB (heq ▸ mem_triArcs.mpr (oppArcAt_mem v R))
            (Finset.mem_image_of_mem _ htM)
        rw [Finset.disjoint_left]
        intro e heq heR
        have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp heq)
        rcases (triHasArc_iff_pivot v R e).mp (mem_triArcs.mp heR) with rfl | rfl | rfl
        · exact hnv_q (outArcAt_fst hvR ▸ hep.1)
        · exact hnv_q (inArcAt_snd hvR ▸ hep.2)
        · rcases hinc with hout | hin
          · have hfst : (oppArcAt D v t).1.1 = (oppArcAt D v R).1.1 := by
              rw [(oppArcAt_endpoints hv_t).1, (oppArcAt_endpoints hvR).1, hout]
            exact hb_ne_oppR (dirTri_arc_fst_inj (mem_triArcs.mp hbq) (mem_triArcs.mp heq) hfst)
          · have hsnd : (oppArcAt D v t).1.2 = (oppArcAt D v R).1.2 := by
              rw [(oppArcAt_endpoints hv_t).2.1, (oppArcAt_endpoints hvR).2.1, hin]
            exact hb_ne_oppR (dirTri_arc_snd_inj (mem_triArcs.mp hbq) (mem_triArcs.mp heq) hsnd)
      -- Assemble the `(p + 1)`-element packing `(M_v \ M₀) ∪ insert R Q` in `F`!
      let Pbig : Finset (DirTri D) := (M_v \ M₀) ∪ insert R Q
      have hPbig_pack : IsTriPacking D F Pbig := by
        refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hpack.1)
          (Finset.insert_subset hRF (hQ.1.trans (Finset.filter_subset _ _))),
          fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_union.mp h1 with h1M | h1N <;> rcases Finset.mem_union.mp h2 with h2M | h2N
        · exact hpack.2 t₁ (Finset.mem_sdiff.mp h1M).1 t₂ (Finset.mem_sdiff.mp h2M).1 hne
        · rcases Finset.mem_insert.mp h2N with h2R | h2Q
          · rw [h2R]; exact (hdisj_R_rest t₁ h1M).symm
          · exact (hdisj_Q_rest t₂ h2Q t₁ h1M).symm
        · rcases Finset.mem_insert.mp h1N with h1R | h1Q
          · rw [h1R]; exact hdisj_R_rest t₂ h2M
          · exact hdisj_Q_rest t₁ h1Q t₂ h2M
        · rcases Finset.mem_insert.mp h1N with h1R | h1Q <;> rcases Finset.mem_insert.mp h2N with h2R | h2Q
          · exact (hne (h1R.trans h2R.symm)).elim
          · rw [h1R]; exact (hdisj_Q_R t₂ h2Q).symm
          · rw [h2R]; exact hdisj_Q_R t₁ h1Q
          · exact hQ.2 t₁ h1Q t₂ h2Q hne
      have hR_not_Q : R ∉ Q := fun hRQ => by
        obtain ⟨e, he⟩ := triArcs_nonempty R
        exact Finset.disjoint_left.mp (hdisj_Q_R R hRQ) he he
      have hdisj_sides : Disjoint (M_v \ M₀) (insert R Q) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        obtain ⟨e, he⟩ := triArcs_nonempty t
        rcases Finset.mem_insert.mp ht2 with hR' | hQ'
        · rw [hR'] at ht1 he; exact Finset.disjoint_left.mp (hdisj_R_rest R ht1) he he
        · exact Finset.disjoint_left.mp (hdisj_Q_rest t hQ' t ht1) he he
      have hbig_card : Pbig.card = p + 1 := by
        dsimp only [Pbig]
        rw [Finset.card_union_of_disjoint hdisj_sides, Finset.card_insert_of_notMem hR_not_Q,
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQcard]
        have hj_le_p : j ≤ p := Finset.card_le_card (Finset.filter_subset _ _)
        dsimp only [p, j, M₀] at hj_le_p ⊢
        omega
      have hle := card_le_nuSel hPbig_pack
      omega

omit [DecidableEq V] in
/-- Pure-`ℕ` corollary of Lemma 4.1: every nonempty selected family satisfies `τ(F) + 1 ≤ 2 ν(F)`. -/
theorem tauSel_add_one_le_two_mul_nuSel {D : Digraph V} {F : Finset (DirTri D)} (hne : F.Nonempty) :
    tauSel D F + 1 ≤ 2 * nuSel D F := by
  have h := defect_ge_one_of_nonempty hne
  dsimp only [tuzaDefect] at h
  omega

omit [DecidableEq V] in
/-- The integer Tuza defect is always nonnegative (`0 ≤ 2 ν(F) - τ(F)`). -/
lemma tuzaDefect_nonneg (D : Digraph V) (F : Finset (DirTri D)) : 0 ≤ tuzaDefect D F := by
  by_cases hne : F.Nonempty
  · have := defect_ge_one_of_nonempty hne; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, tuzaDefect_empty]

end VertexPivotAndDefect

/-! ## Section 4: Local Pivot Defect Law (Thm. 4.2) & Uniform Multiplicity Gap (Cor. 4.3) -/

section LocalPivotAndMultiplicityGap

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Arc-conflict adjacency on a selected family `H`. -/
def TriConflict (D : Digraph V) (H : Finset (DirTri D)) (t₁ t₂ : DirTri D) : Prop :=
  t₁ ∈ H ∧ t₂ ∈ H ∧ ¬ Disjoint (triArcs D t₁) (triArcs D t₂)

/-- Conflict component of `T` inside `H`. -/
noncomputable def conflictComp (D : Digraph V) (H : Finset (DirTri D)) (T : DirTri D) :
    Finset (DirTri D) :=
  H.filter fun t => Relation.ReflTransGen (TriConflict D H) T t

/-- Distinct arcs used by triangles in `H`. -/
noncomputable def usedArcs (D : Digraph V) (H : Finset (DirTri D)) : Finset (Arc D) :=
  H.biUnion (triArcs D)

omit [DecidableEq V] in
lemma triConflict_symm {D : Digraph V} {H : Finset (DirTri D)} {a b : DirTri D}
    (h : TriConflict D H a b) : TriConflict D H b a :=
  ⟨h.2.1, h.1, fun hd => h.2.2 hd.symm⟩

omit [DecidableEq V] in
lemma reflTransGen_triConflict_symm {D : Digraph V} {H : Finset (DirTri D)} {a b : DirTri D}
    (h : Relation.ReflTransGen (TriConflict D H) a b) :
    Relation.ReflTransGen (TriConflict D H) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (triConflict_symm hstep) ih

omit [DecidableEq V] in
lemma mem_conflictComp_self {D : Digraph V} {H : Finset (DirTri D)} {T : DirTri D} (hT : T ∈ H) :
    T ∈ conflictComp D H T :=
  Finset.mem_filter.mpr ⟨hT, Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
lemma conflictComp_eq_of_mem {D : Digraph V} {H : Finset (DirTri D)} {T₁ T₂ : DirTri D}
    (h : T₂ ∈ conflictComp D H T₁) : conflictComp D H T₁ = conflictComp D H T₂ := by
  have h12 := (Finset.mem_filter.mp h).2
  ext t
  simp only [conflictComp, Finset.mem_filter]
  exact ⟨fun ⟨ht, h1t⟩ => ⟨ht, (reflTransGen_triConflict_symm h12).trans h1t⟩,
    fun ⟨ht, h2t⟩ => ⟨ht, h12.trans h2t⟩⟩

omit [DecidableEq V] in
lemma conflictComp_arcDisjoint_of_ne {D : Digraph V} {H : Finset (DirTri D)} {T₁ T₂ : DirTri D}
    (hne : conflictComp D H T₁ ≠ conflictComp D H T₂) :
    ∀ a ∈ conflictComp D H T₁, ∀ b ∈ conflictComp D H T₂, Disjoint (triArcs D a) (triArcs D b) := by
  intro a ha b hb
  by_contra hnd
  obtain ⟨haH, h1a⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbH, h2b⟩ := Finset.mem_filter.mp hb
  have h12 : Relation.ReflTransGen (TriConflict D H) T₁ T₂ :=
    (h1a.tail ⟨haH, hbH, hnd⟩).trans (reflTransGen_triConflict_symm h2b)
  have hT₂_in : T₂ ∈ H := by
    clear h12 h1a hne ha haH hb hnd
    induction h2b with
    | refl => exact hbH
    | tail _ hstep ih => exact ih hstep.1
  exact hne (conflictComp_eq_of_mem (Finset.mem_filter.mpr ⟨hT₂_in, h12⟩))

lemma conflictComp_arcDisjoint_compl {D : Digraph V} {H : Finset (DirTri D)} (T : DirTri D) :
    ∀ a ∈ conflictComp D H T, ∀ b ∈ H \ conflictComp D H T, Disjoint (triArcs D a) (triArcs D b) := by
  intro a ha b hb
  by_contra hnd
  obtain ⟨haH, hTa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbH, hbnot⟩ := Finset.mem_sdiff.mp hb
  exact hbnot (Finset.mem_filter.mpr ⟨hbH, hTa.tail ⟨haH, hbH, hnd⟩⟩)

/-- Small conflict components of `H` having at most `K` distinct arcs. -/
noncomputable def smallComps (D : Digraph V) (K : ℕ) (H : Finset (DirTri D)) :
    Finset (Finset (DirTri D)) :=
  (H.image (conflictComp D H)).filter fun C => (usedArcs D C).card ≤ K

/-- Triangles removed by peeling all `≤ K`-arc conflict components of `H`. -/
noncomputable def peelRemoved (D : Digraph V) (K : ℕ) (H : Finset (DirTri D)) :
    Finset (DirTri D) :=
  (smallComps D K H).biUnion id

/-- Remaining triangles of `H` after peeling all `≤ K`-arc conflict components. -/
noncomputable def peelRem (D : Digraph V) (K : ℕ) (H : Finset (DirTri D)) :
    Finset (DirTri D) :=
  H \ peelRemoved D K H

lemma peelRemoved_subset (D : Digraph V) (K : ℕ) (H : Finset (DirTri D)) :
    peelRemoved D K H ⊆ H := by
  intro t ht
  obtain ⟨C, hC, htC⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
  exact (Finset.mem_filter.mp htC).1

/-- Peeling `smallComps D K H` drops `tuzaDefect` by at least `(smallComps D K H).card`. -/
lemma peel_defect_bound (D : Digraph V) (K : ℕ) (H : Finset (DirTri D)) :
    ((smallComps D K H).card : ℤ) + tuzaDefect D (peelRem D K H) ≤ tuzaDefect D H := by
  -- Prove for any subset `𝒮 ⊆ smallComps D K H` that `tuzaDefect D H = (∑ C ∈ 𝒮, tuzaDefect D C) + tuzaDefect D (H \ 𝒮.biUnion id)`.
  have hsum_eq : ∀ 𝒮 : Finset (Finset (DirTri D)), 𝒮 ⊆ smallComps D K H →
      tuzaDefect D H = (∑ C ∈ 𝒮, tuzaDefect D C) + tuzaDefect D (H \ 𝒮.biUnion id) := by
    intro 𝒮
    induction 𝒮 using Finset.induction_on with
    | empty => intro _; simp
    | @insert C 𝒮 hCnS ih =>
      intro hsub
      have hCmem : C ∈ smallComps D K H := hsub (Finset.mem_insert_self C 𝒮)
      obtain ⟨T, hTH, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hCmem).1
      have h𝒮sub : 𝒮 ⊆ smallComps D K H := (Finset.subset_insert (conflictComp D H T) 𝒮).trans hsub
      have hCsub : conflictComp D H T ⊆ H \ 𝒮.biUnion id := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp ha).1, fun hmem => ?_⟩
        obtain ⟨C', hC'S, haC'⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (h𝒮sub hC'S)).1
        have hne : conflictComp D H T ≠ conflictComp D H T' := fun heq => hCnS (heq ▸ hC'S)
        obtain ⟨e, he⟩ := triArcs_nonempty a
        exact Finset.disjoint_left.mp (conflictComp_arcDisjoint_of_ne hne a ha a haC') he he
      have hsplit : H \ 𝒮.biUnion id =
          conflictComp D H T ∪ (H \ (insert (conflictComp D H T) 𝒮).biUnion id) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
          id_eq, not_exists, not_and]
        constructor
        · rintro ⟨hxH, hxnot⟩
          by_cases hxC : x ∈ conflictComp D H T
          · exact Or.inl hxC
          · refine Or.inr ⟨hxH, fun C' hC' => ?_⟩
            rcases hC' with rfl | hC'S
            · exact hxC
            · exact hxnot C' hC'S
        · rintro (hxC | ⟨hxH, hxnot⟩)
          · simpa only [Finset.mem_biUnion, id_eq, not_exists, not_and] using Finset.mem_sdiff.mp (hCsub hxC)
          · exact ⟨hxH, fun C' hC'S => hxnot C' (Or.inr hC'S)⟩
      have hdisj : ∀ a ∈ conflictComp D H T,
          ∀ b ∈ H \ (insert (conflictComp D H T) 𝒮).biUnion id,
          Disjoint (triArcs D a) (triArcs D b) := by
        intro a ha b hb
        obtain ⟨hbH, hbnot⟩ := Finset.mem_sdiff.mp hb
        have hbnotC : b ∉ conflictComp D H T := fun h =>
          hbnot (Finset.mem_biUnion.mpr ⟨conflictComp D H T, Finset.mem_insert_self _ _, h⟩)
        exact conflictComp_arcDisjoint_compl T a ha b (Finset.mem_sdiff.mpr ⟨hbH, hbnotC⟩)
      have hstep : tuzaDefect D (H \ 𝒮.biUnion id) =
          tuzaDefect D (conflictComp D H T) +
          tuzaDefect D (H \ (insert (conflictComp D H T) 𝒮).biUnion id) := by
        conv_lhs => rw [hsplit]
        exact tuzaDefect_union_of_arcDisjoint hdisj
      rw [ih h𝒮sub, hstep, Finset.sum_insert hCnS]
      ring
  have heq := hsum_eq (smallComps D K H) Finset.Subset.rfl
  have hge : ((smallComps D K H).card : ℤ) ≤ ∑ C ∈ smallComps D K H, tuzaDefect D C := by
    calc ((smallComps D K H).card : ℤ) = ∑ _C ∈ smallComps D K H, (1 : ℤ) := by simp
      _ ≤ ∑ C ∈ smallComps D K H, tuzaDefect D C := Finset.sum_le_sum fun C hC => by
          obtain ⟨T, hTH, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
          exact defect_ge_one_of_nonempty ⟨T, mem_conflictComp_self hTH⟩
  dsimp only [peelRem, peelRemoved]
  omega

/-- Each peeled `≤ K`-arc component holds at most `K / 3` triangles of any packing `P`. -/
lemma peel_pack_bound {D : Digraph V} {F P : Finset (DirTri D)} (hP : IsTriPacking D F P)
    (K : ℕ) (H : Finset (DirTri D)) :
    (P ∩ peelRemoved D K H).card ≤ (K / 3) * (smallComps D K H).card := by
  have hsub : P ∩ peelRemoved D K H ⊆ (smallComps D K H).biUnion fun C => P ∩ C := by
    intro t ht
    obtain ⟨htP, htR⟩ := Finset.mem_inter.mp ht
    obtain ⟨C, hC, htC⟩ := Finset.mem_biUnion.mp htR
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_inter.mpr ⟨htP, htC⟩⟩
  have hper : ∀ C ∈ smallComps D K H, (P ∩ C).card ≤ K / 3 := by
    intro C hC
    have hK : (usedArcs D C).card ≤ K := (Finset.mem_filter.mp hC).2
    have h3 : 3 * (P ∩ C).card ≤ (usedArcs D C).card := by
      have hcard_u : ((P ∩ C).biUnion (triArcs D)).card = ∑ t ∈ P ∩ C, (triArcs D t).card :=
        Finset.card_biUnion fun t₁ h1 t₂ h2 hne =>
          hP.2 t₁ (Finset.mem_inter.mp h1).1 t₂ (Finset.mem_inter.mp h2).1 hne
      have hsum3 : ∑ t ∈ P ∩ C, (triArcs D t).card = 3 * (P ∩ C).card := by
        rw [Finset.sum_congr rfl fun t _ => triArcs_card t, Finset.sum_const, smul_eq_mul, mul_comm]
      have hsub_u : (P ∩ C).biUnion (triArcs D) ⊆ usedArcs D C :=
        Finset.biUnion_subset_biUnion_of_subset_left (triArcs D) Finset.inter_subset_right
      calc 3 * (P ∩ C).card = ((P ∩ C).biUnion (triArcs D)).card := by rw [hcard_u, hsum3]
        _ ≤ (usedArcs D C).card := Finset.card_le_card hsub_u
    omega
  calc (P ∩ peelRemoved D K H).card
      ≤ ((smallComps D K H).biUnion fun C => P ∩ C).card := Finset.card_le_card hsub
    _ ≤ ∑ C ∈ smallComps D K H, (P ∩ C).card := Finset.card_biUnion_le
    _ ≤ ∑ _C ∈ smallComps D K H, (K / 3) := Finset.sum_le_sum hper
    _ = (K / 3) * (smallComps D K H).card := by simp [mul_comm]

/-- Local vertex set `S_T`: vertices of `T` and of every row in `F` sharing an arc with `T`. -/
noncomputable def localVerts (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) : Finset V :=
  triVerts D T ∪ (F.filter fun R => ¬ Disjoint (triArcs D R) (triArcs D T)).biUnion (triVerts D)

/-- Subfamily of `F` induced on vertex set `U`. -/
def subOnVerts (D : Digraph V) (F : Finset (DirTri D)) (U : Finset V) : Finset (DirTri D) :=
  F.filter fun t => triVerts D t ⊆ U

/-- Local conflict component `H_T` containing `T` inside `F[S_T]`. -/
noncomputable def localComp (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) :
    Finset (DirTri D) :=
  conflictComp D (subOnVerts D F (localVerts D F T)) T

/-- Number of distinct arcs `m_T = |E(H_T)|` in the local conflict component `H_T`. -/
noncomputable def localArcCount (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) : ℕ :=
  (usedArcs D (localComp D F T)).card

/-- Exterior vertices `B_T`: vertices outside `S_T` belonging to rows of `F` sharing an arc with `H_T`. -/
noncomputable def exteriorVerts (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) : Finset V :=
  ((F.filter fun R => ¬ Disjoint (triArcs D R) (usedArcs D (localComp D F T))).biUnion (triVerts D)) \
    localVerts D F T

/-- Deterministic vertex-pivot remainder using `exists_vertex_pivot`. -/
noncomputable def pivotRem (D : Digraph V) (v : V) (H : Finset (DirTri D)) : Finset (DirTri D) :=
  let M_v := Classical.choose (exists_vertex_pivot D H v)
  H.filter fun t => v ∉ triVerts D t ∧ Disjoint (triArcs D t) (M_v.image (oppArcAt D v))

lemma pivotRem_spec (D : Digraph V) (v : V) (H : Finset (DirTri D)) :
    pivotRem D v H ⊆ H ∧
    (∀ t ∈ pivotRem D v H, v ∉ triVerts D t) ∧
    tuzaDefect D (pivotRem D v H) ≤ tuzaDefect D H ∧
    (∀ t ∈ H, t ∉ pivotRem D v H → v ∈ localVerts D H t) := by
  let hspec := Classical.choose_spec (exists_vertex_pivot D H v)
  let M_v := Classical.choose (exists_vertex_pivot D H v)
  obtain ⟨X_v, hMv_sub, hpack, hX_card, hX_cov, _⟩ := hspec
  refine ⟨Finset.filter_subset _ _, fun t ht => (Finset.mem_filter.mp ht).2.1,
    (vertex_pivot_duality hMv_sub hpack hX_card hX_cov).2.2, fun t htH htnot => ?_⟩
  by_cases hv : v ∈ triVerts D t
  · exact Finset.mem_union_left _ hv
  · have hnd : ¬ Disjoint (triArcs D t) (M_v.image (oppArcAt D v)) := fun hd =>
      htnot (Finset.mem_filter.mpr ⟨htH, hv, hd⟩)
    obtain ⟨e, het, heB⟩ := Finset.not_disjoint_iff.mp hnd
    obtain ⟨R, hRM, rfl⟩ := Finset.mem_image.mp heB
    have hRF : R ∈ H := (Finset.mem_filter.mp (hMv_sub hRM)).1
    have hvR : v ∈ triVerts D R := (Finset.mem_filter.mp (hMv_sub hRM)).2
    have hndRt : ¬ Disjoint (triArcs D R) (triArcs D t) :=
      Finset.not_disjoint_iff.mpr ⟨oppArcAt D v R, mem_triArcs.mpr (oppArcAt_mem v R), het⟩
    exact Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨R, Finset.mem_filter.mpr ⟨hRF, hndRt⟩, hvR⟩)

/-- Number of `≤ K`-arc component peels along vertex order `vs`. -/
noncomputable def runPeelCount (D : Digraph V) (K : ℕ) : List V → Finset (DirTri D) → ℕ
  | [], _ => 0
  | v :: rest, H =>
      (smallComps D K H).card + runPeelCount D K rest (pivotRem D v (peelRem D K H))

/-- Union of all triangles peeled along vertex order `vs`. -/
noncomputable def runPeeledSet (D : Digraph V) (K : ℕ) :
    List V → Finset (DirTri D) → Finset (DirTri D)
  | [], _ => ∅
  | v :: rest, H =>
      peelRemoved D K H ∪ runPeeledSet D K rest (pivotRem D v (peelRem D K H))

/-- Remaining triangle family after executing peels and pivots along `vs`. -/
noncomputable def runFinalH (D : Digraph V) (K : ℕ) :
    List V → Finset (DirTri D) → Finset (DirTri D)
  | [], H => H
  | v :: rest, H => runFinalH D K rest (pivotRem D v (peelRem D K H))

lemma runFinalH_subset (D : Digraph V) (K : ℕ) (vs : List V) (H : Finset (DirTri D)) :
    runFinalH D K vs H ⊆ H := by
  induction vs generalizing H with
  | nil => exact Finset.Subset.rfl
  | cons v rest ih =>
      exact (ih _).trans ((pivotRem_spec D v _).1.trans Finset.sdiff_subset)

lemma runPeelCount_defect_bound (D : Digraph V) (K : ℕ) (vs : List V) (H : Finset (DirTri D)) :
    (runPeelCount D K vs H : ℤ) + tuzaDefect D (runFinalH D K vs H) ≤ tuzaDefect D H := by
  induction vs generalizing H with
  | nil => simp [runPeelCount, runFinalH]
  | cons v rest ih =>
      simp only [runPeelCount, runFinalH, Nat.cast_add]
      have h1 := ih (pivotRem D v (peelRem D K H))
      have h2 := (pivotRem_spec D v (peelRem D K H)).2.2.1
      have h3 := peel_defect_bound D K H
      omega

lemma runPeeledSet_pack_bound {D : Digraph V} {F P : Finset (DirTri D)} (hP : IsTriPacking D F P)
    (K : ℕ) (vs : List V) (H : Finset (DirTri D)) :
    (P ∩ runPeeledSet D K vs H).card ≤ (K / 3) * runPeelCount D K vs H := by
  induction vs generalizing H with
  | nil => simp [runPeeledSet, runPeelCount]
  | cons v rest ih =>
      simp only [runPeeledSet, runPeelCount, Finset.inter_union_distrib_left, Nat.mul_add]
      have h1 := peel_pack_bound hP K H
      have h2 := ih (pivotRem D v (peelRem D K H))
      exact (Finset.card_union_le _ _).trans (add_le_add h1 h2)

lemma runFinalH_avoids (D : Digraph V) (K : ℕ) (vs : List V) (H : Finset (DirTri D)) :
    ∀ t ∈ runFinalH D K vs H, ∀ v ∈ vs, v ∉ triVerts D t := by
  induction vs generalizing H with
  | nil => intro _ _ _ hv; simp at hv
  | cons v rest ih =>
      intro t ht w hw
      simp only [runFinalH] at ht
      rcases List.mem_cons.mp hw with rfl | hrest
      · exact (pivotRem_spec D w (peelRem D K H)).2.1 t (runFinalH_subset D K rest _ ht)
      · exact ih _ t ht w hrest

lemma runFinalH_append (D : Digraph V) (K : ℕ) (vs₁ vs₂ : List V) (H : Finset (DirTri D)) :
    runFinalH D K (vs₁ ++ vs₂) H = runFinalH D K vs₂ (runFinalH D K vs₁ H) := by
  induction vs₁ generalizing H with
  | nil => rfl
  | cons v rest ih => simp [runFinalH, ih]

lemma runPeeledSet_append (D : Digraph V) (K : ℕ) (vs₁ vs₂ : List V) (H : Finset (DirTri D)) :
    runPeeledSet D K (vs₁ ++ vs₂) H =
      runPeeledSet D K vs₁ H ∪ runPeeledSet D K vs₂ (runFinalH D K vs₁ H) := by
  induction vs₁ generalizing H with
  | nil => simp [runPeeledSet, runFinalH]
  | cons v rest ih => simp [runPeeledSet, runFinalH, ih, Finset.union_assoc]

lemma run_preserve_of_avoid_localVerts {D : Digraph V} {F H : Finset (DirTri D)} {T : DirTri D}
    (K : ℕ) (pref : List V) (hHF : H ⊆ F) (hTH : T ∈ H)
    (havoid : ∀ v ∈ pref, v ∉ localVerts D F T) :
    T ∈ runPeeledSet D K pref H ∨ T ∈ runFinalH D K pref H := by
  induction pref generalizing H with
  | nil => exact Or.inr hTH
  | cons v rest ih =>
      by_cases hpeel : T ∈ peelRemoved D K H
      · exact Or.inl (Finset.mem_union_left _ hpeel)
      · have hT1 : T ∈ peelRem D K H := Finset.mem_sdiff.mpr ⟨hTH, hpeel⟩
        have hT2 : T ∈ pivotRem D v (peelRem D K H) := by
          by_contra hnot
          have hv_loc : v ∈ localVerts D (peelRem D K H) T :=
            (pivotRem_spec D v (peelRem D K H)).2.2.2 T hT1 hnot
          have hsub_loc : localVerts D (peelRem D K H) T ⊆ localVerts D F T :=
            Finset.union_subset_union_right
              (Finset.biUnion_subset_biUnion_of_subset_left (triVerts D)
                (Finset.filter_subset_filter _ (Finset.sdiff_subset.trans hHF)))
          exact havoid v (List.mem_cons_self ..) (hsub_loc hv_loc)
        have hsub2 : pivotRem D v (peelRem D K H) ⊆ F :=
          (pivotRem_spec D v _).1.trans (Finset.sdiff_subset.trans hHF)
        rcases ih hsub2 hT2 (fun w hw => havoid w (List.mem_cons_of_mem v hw)) with hp | hf
        · exact Or.inl (Finset.mem_union_right _ hp)
        · exact Or.inr hf

/-- If bijection `σ : V ≃ Fin |V|` places all of `B_T` strictly before all of `S_T`,
and `m_T ≤ K`, then `T` is deterministically peeled along `vs = (List.finRange |V|).map σ.symm`. -/
lemma mem_runPeeledSet_of_B_before_S {D : Digraph V} {F : Finset (DirTri D)} {T : DirTri D}
    {K : ℕ} (hTF : T ∈ F) (hm : localArcCount D F T ≤ K)
    (σ : V ≃ Fin (Fintype.card V))
    (hord : ∀ b ∈ exteriorVerts D F T, ∀ s ∈ localVerts D F T, σ b < σ s) :
    T ∈ runPeeledSet D K ((List.finRange (Fintype.card V)).map σ.symm) F := by
  let n := Fintype.card V
  have hSne : ((localVerts D F T).image σ).Nonempty :=
    ⟨σ T.1.1, Finset.mem_image_of_mem _ (Finset.mem_union_left _ (by simp [triVerts]))⟩
  let i₀ : Fin n := ((localVerts D F T).image σ).min' hSne
  have hi₀_mem : i₀ ∈ (localVerts D F T).image σ := Finset.min'_mem _ hSne
  have hi₀_le : ∀ s ∈ localVerts D F T, i₀ ≤ σ s := fun s hs =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
  have hs₀_mem : σ.symm i₀ ∈ localVerts D F T := by
    obtain ⟨s, hs, hsi⟩ := Finset.mem_image.mp hi₀_mem
    rwa [← hsi, Equiv.symm_apply_apply]
  have hsplit_fin : List.finRange n =
      (List.finRange n).take i₀.1 ++ i₀ :: (List.finRange n).drop (i₀.1 + 1) := by
    have hlt : i₀.1 < (List.finRange n).length := by simp [n]
    have hget : (List.finRange n)[i₀.1]'hlt = i₀ := by simp
    conv_lhs => rw [← List.take_append_drop i₀.1 (List.finRange n)]
    rw [List.drop_eq_getElem_cons hlt, hget]
  let pref : List V := ((List.finRange n).take i₀.1).map σ.symm
  let suff : List V := ((List.finRange n).drop (i₀.1 + 1)).map σ.symm
  have hvs_eq : (List.finRange n).map σ.symm = pref ++ σ.symm i₀ :: suff := by
    conv_lhs => rw [hsplit_fin]
    simp [pref, suff]
  have hmem_pref_iff : ∀ v : V, v ∈ pref ↔ σ v < i₀ := by
    intro v
    simp only [pref, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Equiv.apply_symm_apply]
      obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.mp hj
      have hk_lt : k < i₀.1 := by
        rw [List.length_take] at hk; omega
      have hget : ((List.finRange n).take i₀.1)[k]'hk = ⟨k, lt_trans hk_lt i₀.2⟩ := by
        simp [List.getElem_take]
      rw [← hkj, hget]; exact hk_lt
    · intro hlt
      refine ⟨σ v, ?_, Equiv.symm_apply_apply σ v⟩
      rw [List.mem_iff_getElem]
      have hk_len : (σ v).1 < ((List.finRange n).take i₀.1).length := by
        rw [List.length_take, List.length_finRange]
        exact lt_min hlt (σ v).2
      refine ⟨(σ v).1, hk_len, ?_⟩
      simp [List.getElem_take]
  have hpref_avoid_S : ∀ v ∈ pref, v ∉ localVerts D F T := fun v hv hvS =>
    not_lt_of_ge (hi₀_le v hvS) ((hmem_pref_iff v).mp hv)
  have hB_in_pref : ∀ b ∈ exteriorVerts D F T, b ∈ pref := fun b hb =>
    (hmem_pref_iff b).mpr (by simpa [Equiv.apply_symm_apply] using hord b hb (σ.symm i₀) hs₀_mem)
  rw [hvs_eq, runPeeledSet_append]
  rcases run_preserve_of_avoid_localVerts K pref Finset.Subset.rfl hTF hpref_avoid_S with hpeeled | hrem
  · exact Finset.mem_union_left _ hpeeled
  · refine Finset.mem_union_right _ ?_
    simp only [runPeeledSet]
    refine Finset.mem_union_left _ ?_
    let Hstar := runFinalH D K pref F
    have hHstar_sub : Hstar ⊆ F := runFinalH_subset D K pref F
    have hHstar_noB : ∀ t ∈ Hstar, ∀ b ∈ exteriorVerts D F T, b ∉ triVerts D t :=
      fun t ht b hb => runFinalH_avoids D K pref F t ht b (hB_in_pref b hb)
    -- Every triangle reachable from `T` in `Hstar` lies inside `localComp D F T`!
    have hcomp_sub : conflictComp D Hstar T ⊆ localComp D F T := by
      intro t ht
      obtain ⟨htH, hpath⟩ := Finset.mem_filter.mp ht
      have hT_sub : T ∈ subOnVerts D F (localVerts D F T) :=
        Finset.mem_filter.mpr ⟨hTF, Finset.subset_union_left⟩
      clear ht htH
      induction hpath with
      | refl => exact mem_conflictComp_self hT_sub
      | @tail x y _ hxy ih =>
          have hx_in : x ∈ localComp D F T := ih
          have hyH : y ∈ Hstar := hxy.2.1
          have hyF : y ∈ F := hHstar_sub hyH
          have hy_hits : ¬ Disjoint (triArcs D y) (usedArcs D (localComp D F T)) := by
            obtain ⟨e, hex, hey⟩ := Finset.not_disjoint_iff.mp hxy.2.2
            exact Finset.not_disjoint_iff.mpr ⟨e, hey, Finset.mem_biUnion.mpr ⟨x, hx_in, hex⟩⟩
          have hy_verts : triVerts D y ⊆ localVerts D F T := by
            intro w hw
            by_contra hwS
            have hwB : w ∈ exteriorVerts D F T :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr
                ⟨y, Finset.mem_filter.mpr ⟨hyF, hy_hits⟩, hw⟩, hwS⟩
            exact hHstar_noB y hyH w hwB hw
          have hy_sub : y ∈ subOnVerts D F (localVerts D F T) := Finset.mem_filter.mpr ⟨hyF, hy_verts⟩
          obtain ⟨hx_sub, hTx⟩ := Finset.mem_filter.mp hx_in
          exact Finset.mem_filter.mpr ⟨hy_sub, hTx.tail ⟨hx_sub, hy_sub, hxy.2.2⟩⟩
    have harcs_le : (usedArcs D (conflictComp D Hstar T)).card ≤ K :=
      (Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hcomp_sub)).trans hm
    have hC_small : conflictComp D Hstar T ∈ smallComps D K Hstar :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hrem, harcs_le⟩
    exact Finset.mem_biUnion.mpr ⟨conflictComp D Hstar T, hC_small, mem_conflictComp_self hrem⟩

/-- **Exact Permutation Fiber Count:**
For any two disjoint subsets `S, B : Finset V`, the number of bijections `σ : V ≃ Fin |V|`
placing all of `B` strictly before all of `S` satisfies
`card {σ | ∀ b ∈ B, ∀ s ∈ S, σ b < σ s} * C(|S| + |B|, |S|) = |V|!`. -/
lemma card_equiv_before {S B : Finset V} (hdisj : Disjoint S B) :
    (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      ∀ b ∈ B, ∀ s ∈ S, σ b < σ s).card * Nat.choose (S.card + B.card) S.card =
    Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let n := Fintype.card V
  let U : Finset V := S ∪ B
  have hUcard : U.card = S.card + B.card := Finset.card_union_of_disjoint hdisj
  let fiber (A : Finset V) : Finset (V ≃ Fin n) :=
    Finset.univ.filter fun σ => ∀ b ∈ U \ A, ∀ a ∈ A, σ b < σ a
  -- Step 1: `fiber S` equals the target filter set.
  have hUS : U \ S = B := by
    ext x; simp only [U, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hns⟩ => h.resolve_left hns,
      fun hb => ⟨Or.inr hb, fun hs => Finset.disjoint_left.mp hdisj hs hb⟩⟩
  have hfibS : fiber S = Finset.univ.filter fun σ : V ≃ Fin n => ∀ b ∈ B, ∀ s ∈ S, σ b < σ s := by
    ext σ; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hUS]
  -- Step 2: Every `σ : V ≃ Fin n` lies in a unique `fiber A` for `A ∈ U.powersetCard S.card`.
  have hdisj_fib : ∀ A₁ ∈ U.powersetCard S.card, ∀ A₂ ∈ U.powersetCard S.card,
      A₁ ≠ A₂ → Disjoint (fiber A₁) (fiber A₂) := by
    intro A₁ hA1 A₂ hA2 hne
    obtain ⟨hA1U, hA1c⟩ := Finset.mem_powersetCard.mp hA1
    obtain ⟨hA2U, hA2c⟩ := Finset.mem_powersetCard.mp hA2
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    have hex1 : (A₁ \ A₂).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne (Finset.eq_of_subset_of_card_le hemp (by omega))
    have hex2 : (A₂ \ A₁).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne (Finset.eq_of_subset_of_card_le hemp (by omega)).symm
    obtain ⟨a₁, ha1⟩ := hex1; obtain ⟨ha1_1, ha1_n2⟩ := Finset.mem_sdiff.mp ha1
    obtain ⟨a₂, ha2⟩ := hex2; obtain ⟨ha2_2, ha2_n1⟩ := Finset.mem_sdiff.mp ha2
    have hlt1 : σ a₂ < σ a₁ := h1' a₂ (Finset.mem_sdiff.mpr ⟨hA2U ha2_2, ha2_n1⟩) a₁ ha1_1
    have hlt2 : σ a₁ < σ a₂ := h2' a₁ (Finset.mem_sdiff.mpr ⟨hA1U ha1_1, ha1_n2⟩) a₂ ha2_2
    exact lt_asymm hlt1 hlt2
  have hcover_univ : (U.powersetCard S.card).biUnion fiber = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    let I : Finset (Fin n) := U.image σ
    have hIcard : I.card = S.card + B.card := by
      rw [Finset.card_image_of_injective _ σ.injective, hUcard]
    let emb : Fin (S.card + B.card) ↪o Fin n := I.orderEmbOfFin hIcard
    let topIdx : Finset (Fin (S.card + B.card)) := Finset.univ.filter fun i => B.card ≤ i.1
    let A : Finset V := topIdx.image fun i => σ.symm (emb i)
    have htop_card : topIdx.card = S.card := by
      have hbij : topIdx.card = (Finset.univ : Finset (Fin S.card)).card :=
        Finset.card_bij (fun i hi => ⟨i.1 - B.card, by have := (Finset.mem_filter.mp hi).2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 heq => by
            have hval := congrArg Fin.val heq
            dsimp only at hval
            have h1' := (Finset.mem_filter.mp h1).2
            have h2' := (Finset.mem_filter.mp h2).2
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨B.card + j.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩)
      simpa using hbij
    have hA_sub : A ⊆ U := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hmemI : emb i ∈ I := Finset.orderEmbOfFin_mem I hIcard i
      obtain ⟨u, huU, hsu⟩ := Finset.mem_image.mp hmemI
      rwa [← hsu, Equiv.symm_apply_apply]
    have hA_card : A.card = S.card := by
      have hinj : Function.Injective (fun i => σ.symm (emb i)) := σ.symm.injective.comp emb.injective
      dsimp only [A]
      rw [Finset.card_image_of_injective _ hinj, htop_card]
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro b hb a ha
    obtain ⟨hbU, hbnA⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨ja, hja, rfl⟩ := Finset.mem_image.mp ha
    have hsbI : σ b ∈ I := Finset.mem_image_of_mem _ hbU
    have hrange := Finset.range_orderEmbOfFin I hIcard
    have hmem_range : σ b ∈ Set.range emb := by rwa [hrange]
    obtain ⟨jb, hjb_eq⟩ := hmem_range
    have hjb_lt : jb.1 < B.card := by
      by_contra hge
      have hjb_top : jb ∈ topIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
      have hbA : b ∈ A := Finset.mem_image.mpr ⟨jb, hjb_top, by rw [hjb_eq, Equiv.symm_apply_apply]⟩
      exact hbnA hbA
    have hja_ge : B.card ≤ ja.1 := (Finset.mem_filter.mp hja).2
    rw [Equiv.apply_symm_apply, ← hjb_eq]
    exact emb.strictMono (show jb < ja from by omega)
  -- Step 3: Every `A ∈ U.powersetCard S.card` has `(fiber A).card = (fiber S).card`.
  have heq_card : ∀ A ∈ U.powersetCard S.card, (fiber A).card = (fiber S).card := by
    intro A hA
    obtain ⟨hAU, hAc⟩ := Finset.mem_powersetCard.mp hA
    have hUAc : (U \ A).card = B.card := by
      rw [Finset.card_sdiff_of_subset hAU, hUcard]; omega
    let e₁ : {v // v ∈ S} ≃ {v // v ∈ A} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hAc])
    let e₂ : {v // v ∈ B} ≃ {v // v ∈ U \ A} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hUAc])
    let π : Equiv.Perm V :=
      { toFun := fun v =>
          if hS : v ∈ S then (e₁ ⟨v, hS⟩).1
          else if hB : v ∈ B then (e₂ ⟨v, hB⟩).1
          else v
        invFun := fun v =>
          if hA' : v ∈ A then (e₁.symm ⟨v, hA'⟩).1
          else if hUA : v ∈ U \ A then (e₂.symm ⟨v, hUA⟩).1
          else v
        left_inv := fun v => by
          by_cases hS : v ∈ S
          · have hmemA : (e₁ ⟨v, hS⟩).1 ∈ A := (e₁ ⟨v, hS⟩).2
            simp [hS, hmemA]
          · by_cases hB : v ∈ B
            · have hmemUA : (e₂ ⟨v, hB⟩).1 ∈ U \ A := (e₂ ⟨v, hB⟩).2
              have hnotA : (e₂ ⟨v, hB⟩).1 ∉ A := (Finset.mem_sdiff.mp hmemUA).2
              simp [hS, hB, hnotA, hmemUA]
            · have hnotU : v ∉ U := fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction
              have hnotA : v ∉ A := fun h => hnotU (hAU h)
              have hnotUA : v ∉ U \ A := fun h => hnotU (Finset.mem_sdiff.mp h).1
              simp [hS, hB, hnotA, hnotUA]
        right_inv := fun v => by
          by_cases hA' : v ∈ A
          · have hmemS : (e₁.symm ⟨v, hA'⟩).1 ∈ S := (e₁.symm ⟨v, hA'⟩).2
            simp [hA', hmemS]
          · by_cases hUA : v ∈ U \ A
            · have hmemB : (e₂.symm ⟨v, hUA⟩).1 ∈ B := (e₂.symm ⟨v, hUA⟩).2
              have hnotS : (e₂.symm ⟨v, hUA⟩).1 ∉ S := fun h => Finset.disjoint_left.mp hdisj h hmemB
              simp [hA', hUA, hnotS, hmemB]
            · have hnotU : v ∉ U := fun h => hUA (Finset.mem_sdiff.mpr ⟨h, hA'⟩)
              have hnotS : v ∉ S := fun h => hnotU (Finset.mem_union_left _ h)
              have hnotB : v ∉ B := fun h => hnotU (Finset.mem_union_right _ h)
              simp [hA', hUA, hnotS, hnotB] }
    have hπ_A : ∀ a ∈ A, π.symm a ∈ S := fun a ha => by
      change (if hA' : a ∈ A then (e₁.symm ⟨a, hA'⟩).1 else _) ∈ S
      simp [ha]
    have hπ_UA : ∀ b ∈ U \ A, π.symm b ∈ B := fun b hb => by
      have hnotA : b ∉ A := (Finset.mem_sdiff.mp hb).2
      change (if hA' : b ∈ A then (e₁.symm ⟨b, hA'⟩).1 else if hUA : b ∈ U \ A then (e₂.symm ⟨b, hUA⟩).1 else b) ∈ B
      simp [hnotA, hb]
    have hπ_S : ∀ s ∈ S, π s ∈ A := fun s hs => by
      change (if hS : s ∈ S then (e₁ ⟨s, hS⟩).1 else _) ∈ A
      simp [hs]
    have hπ_B : ∀ b ∈ B, π b ∈ U \ A := fun b hb => by
      have hnotS : b ∉ S := fun h => Finset.disjoint_left.mp hdisj h hb
      change (if hS : b ∈ S then (e₁ ⟨b, hS⟩).1 else if hB : b ∈ B then (e₂ ⟨b, hB⟩).1 else b) ∈ U \ A
      simp [hnotS, hb]
    refine Finset.card_bij (fun σ _ => π.trans σ) (fun σ hσ => ?_) (fun σ₁ _ σ₂ _ heq => ?_) (fun τ hτ => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb s hs => ?_⟩
      rw [hUS] at hb
      exact (Finset.mem_filter.mp hσ).2 (π b) (hπ_B b hb) (π s) (hπ_S s hs)
    · exact Equiv.ext fun v => by
        have h := Equiv.congr_fun heq (π.symm v)
        simpa using h
    · refine ⟨π.symm.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb a ha => ?_⟩, by ext v; simp⟩
      have hτ' := (Finset.mem_filter.mp hτ).2
      rw [hUS] at hτ'
      exact hτ' (π.symm b) (hπ_UA b hb) (π.symm a) (hπ_A a ha)
  have htotal : Fintype.card (V ≃ Fin n) = ∑ A ∈ U.powersetCard S.card, (fiber A).card := by
    rw [← Finset.card_univ, ← hcover_univ, Finset.card_biUnion hdisj_fib]
  rw [htotal, Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, hUcard, ← hfibS, mul_comm]

/-- **Theorem 4.2 (Local Pivot Defect Law, Astra #126 §4.2 Eq. (7), digons allowed!):**
For any finite loopless digraph `D`, any selected family `F`, any integer `K ≥ 3`, and any
packing `P ⊆ F` (even with unbounded multiplicity elsewhere!):
`⌊K/3⌋ * s(F) ≥ ∑_{T ∈ P, m_T ≤ K} C(|S_T| + |B_T|, |S_T|)⁻¹`. -/
theorem local_pivot_defect_bound {D : Digraph V} {F P : Finset (DirTri D)}
    (hP : IsTriPacking D F P) {K : ℕ} (_hK : 3 ≤ K) :
    ∑ T ∈ P.filter (fun T => localArcCount D F T ≤ K),
      ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
        (localVerts D F T).card : ℕ) : ℚ)⁻¹ ≤
      ((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ) := by
  let n := Fintype.card V
  let PK := P.filter fun T => localArcCount D F T ≤ K
  let good (σ : V ≃ Fin n) (T : DirTri D) : Prop :=
    ∀ b ∈ exteriorVerts D F T, ∀ s ∈ localVerts D F T, σ b < σ s
  have hdet : ∀ σ : V ≃ Fin n,
      ((PK.filter (good σ)).card : ℚ) ≤ ((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ) := by
    intro σ
    let vs := (List.finRange n).map σ.symm
    have hall_v : ∀ v : V, v ∈ vs := fun v =>
      List.mem_map.mpr ⟨σ v, List.mem_finRange _, Equiv.symm_apply_apply σ v⟩
    have hfinal_emp : runFinalH D K vs F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      exact runFinalH_avoids D K vs F t ht t.1.1 (hall_v t.1.1) (by simp [triVerts])
    have hdef := runPeelCount_defect_bound D K vs F
    rw [hfinal_emp, tuzaDefect_empty, add_zero] at hdef
    have hpack := runPeeledSet_pack_bound hP K vs F
    have hsub : PK.filter (good σ) ⊆ P ∩ runPeeledSet D K vs F := by
      intro T hT
      obtain ⟨hTPK, hgood⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTP, hmT⟩ := Finset.mem_filter.mp hTPK
      exact Finset.mem_inter.mpr ⟨hTP, mem_runPeeledSet_of_B_before_S (hP.1 hTP) hmT σ hgood⟩
    have hcard_le : (PK.filter (good σ)).card ≤ (K / 3) * runPeelCount D K vs F :=
      (Finset.card_le_card hsub).trans hpack
    have hcast1 : ((PK.filter (good σ)).card : ℤ) ≤ ((K / 3 : ℕ) : ℤ) * (runPeelCount D K vs F : ℤ) := by
      exact_mod_cast hcard_le
    have hcast2 : ((K / 3 : ℕ) : ℤ) * (runPeelCount D K vs F : ℤ) ≤
        ((K / 3 : ℕ) : ℤ) * tuzaDefect D F :=
      mul_le_mul_of_nonneg_left hdef (Int.natCast_nonneg _)
    have hZ : ((PK.filter (good σ)).card : ℤ) ≤ ((K / 3 : ℕ) : ℤ) * tuzaDefect D F :=
      hcast1.trans hcast2
    have hQ : (((PK.filter (good σ)).card : ℤ) : ℚ) ≤ (((K / 3 : ℕ) : ℤ) : ℚ) * (tuzaDefect D F : ℚ) := by
      exact_mod_cast hZ
    rwa [Int.cast_natCast, Int.cast_natCast] at hQ
  have hsum_le : ∑ σ : V ≃ Fin n, ((PK.filter (good σ)).card : ℚ) ≤
      (Fintype.card (V ≃ Fin n) : ℚ) * (((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ)) := by
    calc ∑ σ : V ≃ Fin n, ((PK.filter (good σ)).card : ℚ)
        ≤ ∑ _σ : V ≃ Fin n, (((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ)) :=
          Finset.sum_le_sum fun σ _ => hdet σ
      _ = (Fintype.card (V ≃ Fin n) : ℚ) * (((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ)) := by
          simp
  have hswap : ∑ σ : V ≃ Fin n, ((PK.filter (good σ)).card : ℚ) =
      (Fintype.card (V ≃ Fin n) : ℚ) *
        ∑ T ∈ PK, ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
          (localVerts D F T).card : ℕ) : ℚ)⁻¹ := by
    calc ∑ σ : V ≃ Fin n, ((PK.filter (good σ)).card : ℚ)
        = ∑ σ : V ≃ Fin n, ∑ T ∈ PK, (if good σ T then (1 : ℚ) else 0) :=
          Finset.sum_congr rfl fun σ _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ T ∈ PK, ∑ σ : V ≃ Fin n, (if good σ T then (1 : ℚ) else 0) := Finset.sum_comm
      _ = ∑ T ∈ PK, ((Finset.univ.filter fun σ : V ≃ Fin n => good σ T).card : ℚ) :=
          Finset.sum_congr rfl fun T _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ T ∈ PK, (Fintype.card (V ≃ Fin n) : ℚ) *
            ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
              (localVerts D F T).card : ℕ) : ℚ)⁻¹ := by
          refine Finset.sum_congr rfl fun T _ => ?_
          have hfib := card_equiv_before (S := localVerts D F T) (B := exteriorVerts D F T)
            Finset.disjoint_sdiff
          have hch_pos : (0 : ℚ) < ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
              (localVerts D F T).card : ℕ) : ℚ) := by
            exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
          have hfibQ : ((Finset.univ.filter fun σ : V ≃ Fin n => good σ T).card : ℚ) *
              ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
                (localVerts D F T).card : ℕ) : ℚ) = (Fintype.card (V ≃ Fin n) : ℚ) := by
            exact_mod_cast hfib
          rw [eq_mul_inv_iff_mul_eq₀ (ne_of_gt hch_pos)]
          exact hfibQ
      _ = (Fintype.card (V ≃ Fin n) : ℚ) *
            ∑ T ∈ PK, ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
              (localVerts D F T).card : ℕ) : ℚ)⁻¹ := (Finset.mul_sum ..).symm
  have hcard_pos : (0 : ℚ) < (Fintype.card (V ≃ Fin n) : ℚ) := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact_mod_cast Fintype.card_pos (α := V ≃ Fin n)
  rw [hswap] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hcard_pos

/-! ### Corollary 4.3 — Uniform Gap Strictly Below 2 at Every Fixed Arc Multiplicity -/

/-- Arc multiplicity cap `d` on a selected family `F`: every arc belongs to at most `d` rows of `F`. -/
def MultCap (D : Digraph V) (F : Finset (DirTri D)) (d : ℕ) : Prop :=
  ∀ e : Arc D, (F.filter fun T => triHasArc D T e).card ≤ d

/-- At multiplicity cap `d = 1`, all selected triangles are pairwise arc-disjoint, so `τ = ν`. -/
theorem multCap_le_one_tuza_eq {D : Digraph V} {F : Finset (DirTri D)} (h1 : MultCap D F 1) :
    tauSel D F = nuSel D F := by
  have hpack : IsTriPacking D F F := by
    refine ⟨Finset.Subset.rfl, fun t₁ h1' t₂ h2' hne => ?_⟩
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hle := h1 e
    have hsub : ({t₁, t₂} : Finset (DirTri D)) ⊆ F.filter fun T => triHasArc D T e := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht2
      · exact Finset.mem_filter.mpr ⟨h1', mem_triArcs.mp he1⟩
      · rw [Finset.mem_singleton.mp ht2]; exact Finset.mem_filter.mpr ⟨h2', mem_triArcs.mp he2⟩
    have h2 : 2 ≤ (F.filter fun T => triHasArc D T e).card := by
      calc 2 = ({t₁, t₂} : Finset (DirTri D)).card := (Finset.card_pair hne).symm
        _ ≤ (F.filter fun T => triHasArc D T e).card := Finset.card_le_card hsub
    omega
  have hnu_ge : F.card ≤ nuSel D F := card_le_nuSel hpack
  let pickArc : DirTri D → Arc D := fun t => ⟨(t.1.1, t.1.2.1), t.2.1⟩
  have hcov : IsTriCover D F (F.image pickArc) := fun t ht =>
    ⟨pickArc t, Finset.mem_image_of_mem _ ht, Or.inl rfl⟩
  have htau_le : tauSel D F ≤ F.card := (tauSel_le_card hcov).trans Finset.card_image_le
  have hweak := nuSel_le_tauSel D F
  omega

lemma localVerts_card_le_three_mul {D : Digraph V} {F : Finset (DirTri D)} {d : ℕ}
    (hmult : MultCap D F d) {T : DirTri D} (hTF : T ∈ F) :
    (localVerts D F T).card ≤ 3 * d := by
  have hd1 : 1 ≤ d := by
    obtain ⟨e, he⟩ := triArcs_nonempty T
    have hmem : T ∈ F.filter fun R => triHasArc D R e := Finset.mem_filter.mpr ⟨hTF, mem_triArcs.mp he⟩
    have := hmult e
    have hpos : 1 ≤ (F.filter fun R => triHasArc D R e).card := Finset.card_pos.mpr ⟨T, hmem⟩
    omega
  -- Every vertex `w ∈ localVerts D F T \ triVerts D T` is the unique third vertex of some `R ∈ F \ {T}`
  -- sharing an arc `e ∈ triArcs D T`.
  have hdiff_sub : localVerts D F T \ triVerts D T ⊆
      (triArcs D T).biUnion fun e =>
        ((F.filter fun R => triHasArc D R e).erase T).biUnion fun R => triVerts D R \ {e.1.1, e.1.2} := by
    intro w hw
    obtain ⟨hwS, hwnT⟩ := Finset.mem_sdiff.mp hw
    have hw_bi : w ∈ (F.filter fun R => ¬ Disjoint (triArcs D R) (triArcs D T)).biUnion (triVerts D) :=
      (Finset.mem_union.mp hwS).resolve_left hwnT
    obtain ⟨R, hR, hwR⟩ := Finset.mem_biUnion.mp hw_bi
    obtain ⟨hRF, hnd⟩ := Finset.mem_filter.mp hR
    have hRT : R ≠ T := fun heq => hwnT (heq ▸ hwR)
    obtain ⟨e, heR, heT⟩ := Finset.not_disjoint_iff.mp hnd
    have hepT := arc_endpoints_mem_triVerts (mem_triArcs.mp heT)
    have hwn_ep : w ∉ ({e.1.1, e.1.2} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hwnT (h ▸ hepT.1), fun h => hwnT (h ▸ hepT.2)⟩
    exact Finset.mem_biUnion.mpr ⟨e, heT, Finset.mem_biUnion.mpr
      ⟨R, Finset.mem_erase.mpr ⟨hRT, Finset.mem_filter.mpr ⟨hRF, mem_triArcs.mp heR⟩⟩,
       Finset.mem_sdiff.mpr ⟨hwR, hwn_ep⟩⟩⟩
  have hthird_card : ∀ (e : Arc D) (R : DirTri D), triHasArc D R e →
      (triVerts D R \ {e.1.1, e.1.2}).card = 1 := by
    intro e R hRe
    have hep := arc_endpoints_mem_triVerts hRe
    have hsub : ({e.1.1, e.1.2} : Finset V) ⊆ triVerts D R :=
      Finset.insert_subset hep.1 (Finset.singleton_subset_iff.mpr hep.2)
    have hne : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
    rw [Finset.card_sdiff_of_subset hsub, triVerts_card R, Finset.card_pair hne]
  have hdiff_le : (localVerts D F T \ triVerts D T).card ≤ 3 * (d - 1) := by
    calc (localVerts D F T \ triVerts D T).card
        ≤ ∑ e ∈ triArcs D T, (((F.filter fun R => triHasArc D R e).erase T).biUnion
            fun R => triVerts D R \ {e.1.1, e.1.2}).card :=
          (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ e ∈ triArcs D T, ∑ R ∈ (F.filter fun R => triHasArc D R e).erase T,
            (triVerts D R \ {e.1.1, e.1.2}).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ = ∑ e ∈ triArcs D T, ((F.filter fun R => triHasArc D R e).erase T).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_congr rfl fun R hR =>
            hthird_card e R (Finset.mem_filter.mp (Finset.mem_erase.mp hR).2).2]
          simp
      _ ≤ ∑ _e ∈ triArcs D T, (d - 1) := by
          refine Finset.sum_le_sum fun e he => ?_
          have hTin : T ∈ F.filter fun R => triHasArc D R e :=
            Finset.mem_filter.mpr ⟨hTF, mem_triArcs.mp he⟩
          have h1 := Finset.card_erase_of_mem hTin
          have h2 := hmult e
          omega
      _ = 3 * (d - 1) := by rw [Finset.sum_const, triArcs_card T, smul_eq_mul]
  have hsubT : triVerts D T ⊆ localVerts D F T := Finset.subset_union_left
  have hsplit := Finset.card_sdiff_add_card_eq_card hsubT
  rw [triVerts_card T] at hsplit
  omega

lemma localArcCount_le_digon {D : Digraph V} {F : Finset (DirTri D)} {d : ℕ}
    (hmult : MultCap D F d) {T : DirTri D} (hTF : T ∈ F) :
    localArcCount D F T ≤ 3 * d * (3 * d - 1) := by
  let S := localVerts D F T
  have hScard : S.card ≤ 3 * d := localVerts_card_le_three_mul hmult hTF
  have hinj : Function.Injective (fun e : Arc D => e.1) := fun _ _ h => Subtype.ext h
  have hsub : (usedArcs D (localComp D F T)).image (fun e : Arc D => e.1) ⊆ S.offDiag := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    have htS : triVerts D t ⊆ S := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp het)
    exact Finset.mem_offDiag.mpr ⟨htS hep.1, htS hep.2, fun h => D.loopless _ (h ▸ e.2)⟩
  calc localArcCount D F T
      = ((usedArcs D (localComp D F T)).image (fun e : Arc D => e.1)).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S
    _ = S.card * (S.card - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
    _ ≤ 3 * d * (3 * d - 1) := Nat.mul_le_mul hScard (Nat.sub_le_sub_right hScard 1)

lemma localArcCount_le_oriented {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} {d : ℕ} (hmult : MultCap D F d) {T : DirTri D} (hTF : T ∈ F) :
    localArcCount D F T ≤ Nat.choose (3 * d) 2 := by
  let S := localVerts D F T
  have hScard : S.card ≤ 3 * d := localVerts_card_le_three_mul hmult hTF
  let toPair : Arc D → Finset V := fun e => {e.1.1, e.1.2}
  have hinj : Function.Injective toPair := by
    intro e₁ e₂ heq
    have hmem : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Finset V) := by
      change e₁.1.1 ∈ toPair e₂; rw [← heq]; exact Finset.mem_insert_self _ _
    have hmem2 : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Finset V) := by
      change e₁.1.2 ∈ toPair e₂; rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
    rcases hmem with h1 | h1 <;> rcases hmem2 with h2 | h2
    · exfalso; exact D.loopless _ ((h1.trans h2.symm) ▸ e₁.2)
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso; exact hOr _ _ e₁.2 (by rw [h1, h2]; exact e₂.2)
    · exfalso; exact D.loopless _ ((h1.trans h2.symm) ▸ e₁.2)
  have hsub : (usedArcs D (localComp D F T)).image toPair ⊆ S.powersetCard 2 := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    have htS : triVerts D t ⊆ S := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp het)
    refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (htS hep.1)
      (Finset.singleton_subset_iff.mpr (htS hep.2)),
      Finset.card_pair fun h => D.loopless _ (h ▸ e.2)⟩
  calc localArcCount D F T
      = ((usedArcs D (localComp D F T)).image toPair).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (S.powersetCard 2).card := Finset.card_le_card hsub
    _ = Nat.choose S.card 2 := Finset.card_powersetCard 2 S
    _ ≤ Nat.choose (3 * d) 2 := Nat.choose_le_choose 2 hScard

/-- Any nonempty conflict-connected family `H` of `t` directed triangles uses at most `2t + 1` arcs. -/
lemma connected_usedArcs_le {D : Digraph V} {H : Finset (DirTri D)} {T₀ : DirTri D}
    (hT₀ : T₀ ∈ H) (hconn : ∀ t ∈ H, Relation.ReflTransGen (TriConflict D H) T₀ t) :
    (usedArcs D H).card ≤ 2 * H.card + 1 := by
  have hgrow : ∀ (k : ℕ) (A : Finset (DirTri D)),
      T₀ ∈ A → A ⊆ H → (H \ A).card = k → (usedArcs D A).card ≤ 2 * A.card + 1 →
      (usedArcs D H).card ≤ 2 * H.card + 1 := by
    intro k
    induction k with
    | zero =>
      intro A _ hAH hk hbound
      have heq : A = H := Finset.eq_of_subset_of_card_le hAH (by
        have := Finset.card_sdiff_add_card_eq_card hAH; omega)
      rwa [← heq]
    | succ k ih =>
      intro A hT0A hAH hk hbound
      have hne_diff : (H \ A).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne_diff
      obtain ⟨hxH, hxnA⟩ := Finset.mem_sdiff.mp hx
      -- Find a `TriConflict D H` step crossing from `A` to `H \ A` along the path `T₀ ↝ x`.
      have hcross : ∃ a ∈ A, ∃ b ∈ H \ A, ¬ Disjoint (triArcs D a) (triArcs D b) := by
        have hstep : ∀ y, Relation.ReflTransGen (TriConflict D H) T₀ y → y ∉ A →
            ∃ a ∈ A, ∃ b ∈ H \ A, ¬ Disjoint (triArcs D a) (triArcs D b) := by
          intro y hy
          induction hy with
          | refl => intro hnot; exact (hnot hT0A).elim
          | @tail u w _ huw ihy =>
              intro hwnA
              by_cases huA : u ∈ A
              · exact ⟨u, huA, w, Finset.mem_sdiff.mpr ⟨huw.2.1, hwnA⟩, huw.2.2⟩
              · exact ihy huA
        exact hstep x (hconn x hxH) hxnA
      obtain ⟨a, haA, b, hbdiff, hnd⟩ := hcross
      obtain ⟨hbH, hbnA⟩ := Finset.mem_sdiff.mp hbdiff
      obtain ⟨e, hea, heb⟩ := Finset.not_disjoint_iff.mp hnd
      have he_in : e ∈ usedArcs D A := Finset.mem_biUnion.mpr ⟨a, haA, hea⟩
      have hcard_ins : (usedArcs D (insert b A)).card ≤ (usedArcs D A).card + 2 := by
        have hu : usedArcs D (insert b A) = usedArcs D A ∪ (triArcs D b).erase e := by
          ext z
          simp only [usedArcs, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_union,
            Finset.mem_erase]
          constructor
          · rintro ⟨t, rfl | htA, hzt⟩
            · by_cases hze : z = e
              · exact Or.inl (Finset.mem_biUnion.mp (hze ▸ he_in))
              · exact Or.inr ⟨hze, hzt⟩
            · exact Or.inl ⟨t, htA, hzt⟩
          · rintro (⟨t, htA, hzt⟩ | ⟨_, hzb⟩)
            · exact ⟨t, Or.inr htA, hzt⟩
            · exact ⟨b, Or.inl rfl, hzb⟩
        rw [hu]
        have her : ((triArcs D b).erase e).card = 2 := by
          rw [Finset.card_erase_of_mem heb, triArcs_card b]
        exact (Finset.card_union_le _ _).trans (by omega)
      have hdiff_eq : (H \ insert b A).card = k := by
        have : H \ insert b A = (H \ A).erase b := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
        rw [this, Finset.card_erase_of_mem hbdiff, hk]; rfl
      exact ih (insert b A) (Finset.mem_insert_of_mem hT0A) (Finset.insert_subset hbH hAH)
        hdiff_eq (by rw [Finset.card_insert_of_notMem hbnA]; omega)
  exact hgrow (H \ {T₀}).card {T₀} (Finset.mem_singleton_self T₀)
    (Finset.singleton_subset_iff.mpr hT₀) rfl
    (by simp [usedArcs, triArcs_card T₀])

/-- Internal + exterior incidence count for `localComp D F T`:
`3 * |H_T| + |B_T| ≤ d * m_T`. -/
lemma exteriorVerts_card_incidence_bound {D : Digraph V} {F : Finset (DirTri D)} {d : ℕ}
    (hmult : MultCap D F d) {T : DirTri D} (_hTF : T ∈ F) :
    3 * (localComp D F T).card + (exteriorVerts D F T).card ≤ d * localArcCount D F T := by
  let S := localVerts D F T
  let H := localComp D F T
  let E := usedArcs D H
  have hH_sub : H ⊆ F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  let AllInc : Finset (DirTri D × Arc D) := (F ×ˢ E).filter fun p => triHasArc D p.1 p.2
  let IntInc : Finset (DirTri D × Arc D) := (H ×ˢ E).filter fun p => triHasArc D p.1 p.2
  let ExtInc : Finset (DirTri D × Arc D) := ((F \ H) ×ˢ E).filter fun p => triHasArc D p.1 p.2
  have hAll_upper : AllInc.card ≤ d * E.card := by
    have hcard_eq : AllInc.card = ∑ e ∈ E, (F.filter fun R => triHasArc D R e).card := by
      calc AllInc.card = ∑ e ∈ E, (AllInc.filter fun p => p.2 = e).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, AllInc, Finset.mem_product]
              exact ⟨fun h => ⟨p.2, h.1.2, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
            · intro e₁ _ e₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
        _ = ∑ e ∈ E, (F.filter fun R => triHasArc D R e).card := by
            refine Finset.sum_congr rfl fun e he => ?_
            exact Finset.card_bij (fun p _ => p.1)
              (fun p hp => by
                obtain ⟨hAll, hp2⟩ := Finset.mem_filter.mp hp
                obtain ⟨hprod, hhas⟩ := Finset.mem_filter.mp hAll
                exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, hp2 ▸ hhas⟩)
              (fun p₁ h1 p₂ h2 heq => Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
              (fun R hR => ⟨(R, e), Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hR).1, he⟩,
                  (Finset.mem_filter.mp hR).2⟩, rfl⟩, rfl⟩)
    rw [hcard_eq]
    calc ∑ e ∈ E, (F.filter fun R => triHasArc D R e).card
        ≤ ∑ _e ∈ E, d := Finset.sum_le_sum fun e _ => hmult e
      _ = d * E.card := by simp [mul_comm]
  have hInt_eq : IntInc.card = 3 * H.card := by
    calc IntInc.card = ∑ R ∈ H, (IntInc.filter fun p => p.1 = R).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, IntInc, Finset.mem_product]
            exact ⟨fun h => ⟨p.1, h.1.1, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
          · intro R₁ _ R₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
      _ = ∑ R ∈ H, (triArcs D R).card := by
          refine Finset.sum_congr rfl fun R hR => ?_
          exact Finset.card_bij (fun p _ => p.2)
            (fun p hp => by
              obtain ⟨hInt, hp1⟩ := Finset.mem_filter.mp hp
              exact mem_triArcs.mpr (hp1 ▸ (Finset.mem_filter.mp hInt).2))
            (fun p₁ h1 p₂ h2 heq => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
            (fun e he => ⟨(R, e), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, Finset.mem_biUnion.mpr ⟨R, hR, he⟩⟩,
                mem_triArcs.mp he⟩, rfl⟩, rfl⟩)
      _ = 3 * H.card := by
          rw [Finset.sum_congr rfl fun R _ => triArcs_card R, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj_IE : Disjoint IntInc ExtInc := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
  have hsub_IE : IntInc ∪ ExtInc ⊆ AllInc := by
    intro p hp
    rcases Finset.mem_union.mp hp with h1 | h2
    · obtain ⟨hprod, hhas⟩ := Finset.mem_filter.mp h1
      obtain ⟨hR, he⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hH_sub hR, he⟩, hhas⟩
    · obtain ⟨hprod, hhas⟩ := Finset.mem_filter.mp h2
      obtain ⟨hR, he⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hR).1, he⟩, hhas⟩
  -- Inject `exteriorVerts D F T` into `ExtInc`: each outside vertex `w` picks a witness `(R, e) ∈ ExtInc`
  -- with `w ∈ triVerts D R`; since `e.1.1, e.1.2 ∈ S` and `w ∉ S`, `w` is uniquely determined by `(R, e)`.
  have hB_le_Ext : (exteriorVerts D F T).card ≤ ExtInc.card := by
    have hex : ∀ w : {w // w ∈ exteriorVerts D F T},
        ∃ p ∈ ExtInc, w.1 ∈ triVerts D p.1 := by
      intro ⟨w, hw⟩
      obtain ⟨hw_bi, hwnS⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨R, hR, hwR⟩ := Finset.mem_biUnion.mp hw_bi
      obtain ⟨hRF, hnd⟩ := Finset.mem_filter.mp hR
      have hRnH : R ∉ H := fun hRH =>
        hwnS ((Finset.mem_filter.mp (Finset.mem_filter.mp hRH).1).2 hwR)
      obtain ⟨e, heR, heE⟩ := Finset.not_disjoint_iff.mp hnd
      exact ⟨(R, e), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hRF, hRnH⟩, heE⟩, mem_triArcs.mp heR⟩, hwR⟩
    choose g hg using hex
    have hginj : Function.Injective g := by
      intro w₁ w₂ heq
      apply Subtype.ext
      have hp := (hg w₁).1
      obtain ⟨hprod, hhas⟩ := Finset.mem_filter.mp hp
      have heE : (g w₁).2 ∈ E := (Finset.mem_product.mp hprod).2
      obtain ⟨t, htH, het⟩ := Finset.mem_biUnion.mp heE
      have htS : triVerts D t ⊆ S := (Finset.mem_filter.mp (Finset.mem_filter.mp htH).1).2
      have hep := arc_endpoints_mem_triVerts (mem_triArcs.mp het)
      have h1_not : w₁.1 ∉ ({(g w₁).2.1.1, (g w₁).2.1.2} : Finset V) := by
        have hwn := (Finset.mem_sdiff.mp w₁.2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hwn (h ▸ htS hep.1), fun h => hwn (h ▸ htS hep.2)⟩
      have h2_not : w₂.1 ∉ ({(g w₁).2.1.1, (g w₁).2.1.2} : Finset V) := by
        have hwn := (Finset.mem_sdiff.mp w₂.2).2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hwn (h ▸ htS hep.1), fun h => hwn (h ▸ htS hep.2)⟩
      have hcard1 : (triVerts D (g w₁).1 \ {(g w₁).2.1.1, (g w₁).2.1.2}).card = 1 := by
        have hepR := arc_endpoints_mem_triVerts hhas
        have hsub : ({(g w₁).2.1.1, (g w₁).2.1.2} : Finset V) ⊆ triVerts D (g w₁).1 :=
          Finset.insert_subset hepR.1 (Finset.singleton_subset_iff.mpr hepR.2)
        have hne : (g w₁).2.1.1 ≠ (g w₁).2.1.2 := fun h => D.loopless _ (h ▸ (g w₁).2.2)
        rw [Finset.card_sdiff_of_subset hsub, triVerts_card, Finset.card_pair hne]
      exact Finset.card_le_one.mp (le_of_eq hcard1)
        w₁.1 (Finset.mem_sdiff.mpr ⟨(hg w₁).2, h1_not⟩)
        w₂.1 (Finset.mem_sdiff.mpr ⟨heq ▸ (hg w₂).2, h2_not⟩)
    calc (exteriorVerts D F T).card = Fintype.card {w // w ∈ exteriorVerts D F T} := (Fintype.card_coe _).symm
      _ = ((Finset.univ : Finset {w // w ∈ exteriorVerts D F T}).image g).card :=
          (Finset.card_image_of_injective _ hginj).symm
      _ ≤ ExtInc.card := Finset.card_le_card fun p hp => by
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hp; exact (hg w).1
  have hsum_le : IntInc.card + ExtInc.card ≤ AllInc.card := by
    rw [← Finset.card_union_of_disjoint hdisj_IE]
    exact Finset.card_le_card hsub_IE
  dsimp only [localArcCount, H, E] at hAll_upper hInt_eq ⊢
  omega

lemma exteriorVerts_card_le_sharp {D : Digraph V} {F : Finset (DirTri D)} {d K : ℕ}
    (hd : 2 ≤ d) (hmult : MultCap D F d) {T : DirTri D} (hTF : T ∈ F)
    (hmK : localArcCount D F T ≤ K) :
    (exteriorVerts D F T).card ≤
      max (d * K - 3 * (K / 2)) (d * (K - 1) - 3 * ((K - 1) / 2)) ∧
    (exteriorVerts D F T).card ≤ ((2 * d - 3) * K + 3) / 2 := by
  have hT_sub : T ∈ subOnVerts D F (localVerts D F T) :=
    Finset.mem_filter.mpr ⟨hTF, Finset.subset_union_left⟩
  have hT_H : T ∈ localComp D F T := mem_conflictComp_self hT_sub
  have hconn : ∀ t ∈ localComp D F T, Relation.ReflTransGen (TriConflict D (localComp D F T)) T t := by
    intro t ht
    obtain ⟨ht_s, hpath⟩ := Finset.mem_filter.mp ht
    clear ht ht_s
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hTx hxy ih =>
        have hxH : x ∈ localComp D F T := Finset.mem_filter.mpr ⟨hxy.1, hTx⟩
        have hyH : y ∈ localComp D F T := Finset.mem_filter.mpr ⟨hxy.2.1, hTx.tail hxy⟩
        exact ih.tail ⟨hxH, hyH, hxy.2.2⟩
  have hm_le : localArcCount D F T ≤ 2 * (localComp D F T).card + 1 :=
    connected_usedArcs_le hT_H hconn
  have hinc := exteriorVerts_card_incidence_bound hmult hTF
  set m := localArcCount D F T
  set t := (localComp D F T).card
  set B := (exteriorVerts D F T).card
  have hgen : B ≤ ((2 * d - 3) * K + 3) / 2 := by
    have h2 : 2 * B ≤ (2 * d - 3) * m + 3 := by
      have hincZ : (3 : ℤ) * t + B ≤ d * m := by exact_mod_cast hinc
      have hmZ : (m : ℤ) ≤ 2 * t + 1 := by exact_mod_cast hm_le
      have hexp : (2 * (d : ℤ) - 3) * m = 2 * ((d : ℤ) * m) - 3 * m := by ring
      have hsub : ((2 * d - 3 : ℕ) : ℤ) = 2 * (d : ℤ) - 3 := by omega
      have hZ' : ((2 * B : ℕ) : ℤ) ≤ (((2 * d - 3) * m + 3 : ℕ) : ℤ) := by
        push_cast; rw [hsub, hexp]; linarith
      exact_mod_cast hZ'
    have hmono : (2 * d - 3) * m ≤ (2 * d - 3) * K := Nat.mul_le_mul_left _ hmK
    omega
  have hsharp : B ≤ max (d * K - 3 * (K / 2)) (d * (K - 1) - 3 * ((K - 1) / 2)) := by
    have ht_ge : m / 2 ≤ t := by omega
    have hB_le : B ≤ d * m - 3 * (m / 2) := by omega
    have hstep : ∀ x y : ℕ, x ≤ y → x % 2 = y % 2 → d * x - 3 * (x / 2) ≤ d * y - 3 * (y / 2) := by
      intro x y hxy hpar
      have hk : y / 2 - x / 2 = (y - x) / 2 := by omega
      have hdx : 3 * (y / 2 - x / 2) ≤ d * (y - x) := by
        have h2 : 2 * (y / 2 - x / 2) = y - x := by omega
        calc 3 * (y / 2 - x / 2) ≤ 4 * (y / 2 - x / 2) := by omega
          _ = 2 * (y - x) := by omega
          _ ≤ d * (y - x) := Nat.mul_le_mul_right _ hd
      have hmul : d * y - d * x = d * (y - x) := (Nat.mul_sub_left_distrib d y x).symm
      have h3m : 3 * (y / 2) - 3 * (x / 2) = 3 * (y / 2 - x / 2) := (Nat.mul_sub_left_distrib 3 _ _).symm
      have hxle : 3 * (x / 2) ≤ d * x := by
        calc 3 * (x / 2) ≤ 2 * x := by omega
          _ ≤ d * x := Nat.mul_le_mul_right _ hd
      have hyle : 3 * (y / 2) ≤ d * y := by
        calc 3 * (y / 2) ≤ 2 * y := by omega
          _ ≤ d * y := Nat.mul_le_mul_right _ hd
      have hle_xy : d * x ≤ d * y := Nat.mul_le_mul_left d hxy
      omega
    by_cases hpar : m % 2 = K % 2
    · exact (hB_le.trans (hstep m K hmK hpar)).trans (le_max_left _ _)
    · have hm_lt : m ≤ K - 1 := by omega
      have hpar' : m % 2 = (K - 1) % 2 := by omega
      exact (hB_le.trans (hstep m (K - 1) hm_lt hpar')).trans (le_max_right _ _)
  exact ⟨hsharp, hgen⟩

lemma choose_add_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Nat.choose (a₁ + b₁) a₁ ≤ Nat.choose (a₂ + b₂) a₂ := by
  calc Nat.choose (a₁ + b₁) a₁
      ≤ Nat.choose (a₁ + b₂) a₁ := Nat.choose_le_choose a₁ (Nat.add_le_add_left hb a₁)
    _ = Nat.choose (a₁ + b₂) b₂ := by
        rw [← Nat.choose_symm (Nat.le_add_left b₂ a₁), Nat.add_sub_cancel]
    _ ≤ Nat.choose (a₂ + b₂) b₂ := Nat.choose_le_choose b₂ (Nat.add_le_add_right ha b₂)
    _ = Nat.choose (a₂ + b₂) a₂ := by
        rw [← Nat.choose_symm (Nat.le_add_right a₂ b₂), Nat.add_sub_cancel_left]

/-- Master integer gap extraction from Theorem 4.2 for any uniform local bounds `(d, K, L)`. -/
theorem uniform_gap_of_local_bounds {D : Digraph V} {F : Finset (DirTri D)} {d K L : ℕ}
    (hmult : MultCap D F d) (hK : 3 ≤ K)
    (hm_bound : ∀ T ∈ F, localArcCount D F T ≤ K)
    (hB_bound : ∀ T ∈ F, (exteriorVerts D F T).card ≤ L) :
    let Q := (K / 3) * Nat.choose (3 * d + L) (3 * d)
    Q * tauSel D F ≤ (2 * Q - 1) * nuSel D F := by
  intro Q
  obtain ⟨P, hP, hPcard⟩ := exists_max_triPacking D F
  have hThm := local_pivot_defect_bound hP hK
  have hfilt : P.filter (fun T => localArcCount D F T ≤ K) = P :=
    Finset.filter_true_of_mem fun T hT => hm_bound T (hP.1 hT)
  rw [hfilt] at hThm
  have hch_pos : (0 : ℚ) < (Nat.choose (3 * d + L) (3 * d) : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right (3 * d) L)
  have hterm : ∀ T ∈ P,
      ((Nat.choose (3 * d + L) (3 * d) : ℕ) : ℚ)⁻¹ ≤
      ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
        (localVerts D F T).card : ℕ) : ℚ)⁻¹ := by
    intro T hT
    have hch_le : Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
        (localVerts D F T).card ≤ Nat.choose (3 * d + L) (3 * d) :=
      choose_add_mono (localVerts_card_le_three_mul hmult (hP.1 hT)) (hB_bound T (hP.1 hT))
    have hpos_T : (0 : ℚ) < ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
        (localVerts D F T).card : ℕ) : ℚ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    exact inv_anti₀ hpos_T (by exact_mod_cast hch_le)
  have hlow : (nuSel D F : ℚ) * ((Nat.choose (3 * d + L) (3 * d) : ℕ) : ℚ)⁻¹ ≤
      ((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ) := by
    calc (nuSel D F : ℚ) * ((Nat.choose (3 * d + L) (3 * d) : ℕ) : ℚ)⁻¹
        = ∑ _T ∈ P, ((Nat.choose (3 * d + L) (3 * d) : ℕ) : ℚ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, hPcard]
      _ ≤ ∑ T ∈ P, ((Nat.choose ((localVerts D F T).card + (exteriorVerts D F T).card)
            (localVerts D F T).card : ℕ) : ℚ)⁻¹ := Finset.sum_le_sum hterm
      _ ≤ ((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ) := hThm
  have hcleared : (nuSel D F : ℚ) ≤ (Q : ℚ) * (tuzaDefect D F : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right hlow (le_of_lt hch_pos)
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hch_pos), mul_one] at h1
    have hQeq : (Q : ℚ) * (tuzaDefect D F : ℚ) =
        ((K / 3 : ℕ) : ℚ) * (tuzaDefect D F : ℚ) * (Nat.choose (3 * d + L) (3 * d) : ℚ) := by
      dsimp only [Q]; push_cast; ring
    linarith
  have hQ_pos : 1 ≤ Q := Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_add_right _ _))
  have hQ_cast : ((Q * tauSel D F : ℕ) : ℚ) ≤ (((2 * Q - 1) * nuSel D F : ℕ) : ℚ) := by
    dsimp only [tuzaDefect] at hcleared
    push_cast at hcleared
    have hsub : ((2 * Q - 1 : ℕ) : ℚ) = 2 * (Q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * Q)]; push_cast; ring
    push_cast
    rw [hsub]
    have hring : (Q : ℚ) * (2 * (nuSel D F : ℚ) - (tauSel D F : ℚ)) =
        2 * (Q : ℚ) * (nuSel D F : ℚ) - (Q : ℚ) * (tauSel D F : ℚ) := by ring
    have hring2 : (2 * (Q : ℚ) - 1) * (nuSel D F : ℚ) =
        2 * (Q : ℚ) * (nuSel D F : ℚ) - (nuSel D F : ℚ) := by ring
    linarith
  exact_mod_cast hQ_cast

/-- **Corollary 4.3 (Digons Allowed, Astra #126 §4.3):**
For EVERY fixed arc multiplicity cap `d ≥ 2`, with `K = 3d(3d - 1)`,
`L = ⌊((2d - 3)K + 3) / 2⌋`, and `Q_d = ⌊K / 3⌋ * C(3d + L, 3d)`:
`Q_d * tauSel D F ≤ (2 * Q_d - 1) * nuSel D F` (strictly below `2`, uniform over all orders!). -/
theorem uniform_mult_cap_tuza_below_two {D : Digraph V} {F : Finset (DirTri D)} {d : ℕ}
    (hd : 2 ≤ d) (hmult : MultCap D F d) :
    let K := 3 * d * (3 * d - 1)
    let L := ((2 * d - 3) * K + 3) / 2
    let Q := (K / 3) * Nat.choose (3 * d + L) (3 * d)
    Q * tauSel D F ≤ (2 * Q - 1) * nuSel D F := by
  intro K L Q
  have hK : 3 ≤ K := by
    have : 6 ≤ 3 * d := by omega
    have : 5 ≤ 3 * d - 1 := by omega
    have : 30 ≤ K := Nat.mul_le_mul ‹6 ≤ 3 * d› ‹5 ≤ 3 * d - 1›
    omega
  exact uniform_gap_of_local_bounds hmult hK
    (fun T hT => localArcCount_le_digon hmult hT)
    (fun T hT => (exteriorVerts_card_le_sharp hd hmult hT (localArcCount_le_digon hmult hT)).2)

/-- Specialization of `uniform_mult_cap_tuza_below_two` (digons allowed) to `F = Finset.univ`. -/
theorem uniform_mult_cap_tuza_below_two_univ {D : Digraph V} {d : ℕ}
    (hd : 2 ≤ d) (hmult : ∀ e : Arc D, (trisContaining D e).card ≤ d) :
    let K := 3 * d * (3 * d - 1)
    let L := ((2 * d - 3) * K + 3) / 2
    let Q := (K / 3) * Nat.choose (3 * d + L) (3 * d)
    Q * tauC3 D ≤ (2 * Q - 1) * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact uniform_mult_cap_tuza_below_two hd (fun e => by simpa [trisContaining] using hmult e)

/-- **Corollary 4.3 (Oriented Graphs, Astra #126 §4.3):**
For EVERY oriented graph `D` and fixed arc multiplicity cap `d ≥ 2`, with `K = C(3d, 2)`,
`L = ⌊((2d - 3)K + 3) / 2⌋`, and `Q_d = ⌊K / 3⌋ * C(3d + L, 3d)`:
`Q_d * tauSel D F ≤ (2 * Q_d - 1) * nuSel D F`. -/
theorem oriented_uniform_mult_cap_tuza_below_two {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} {d : ℕ} (hd : 2 ≤ d) (hmult : MultCap D F d) :
    let K := Nat.choose (3 * d) 2
    let L := ((2 * d - 3) * K + 3) / 2
    let Q := (K / 3) * Nat.choose (3 * d + L) (3 * d)
    Q * tauSel D F ≤ (2 * Q - 1) * nuSel D F := by
  intro K L Q
  have hK : 3 ≤ K := by
    calc 3 ≤ Nat.choose 6 2 := by decide
      _ ≤ Nat.choose (3 * d) 2 := Nat.choose_le_choose 2 (by omega)
  exact uniform_gap_of_local_bounds hmult hK
    (fun T hT => localArcCount_le_oriented hOr hmult hT)
    (fun T hT => (exteriorVerts_card_le_sharp hd hmult hT (localArcCount_le_oriented hOr hmult hT)).2)

/-- Specialization of `oriented_uniform_mult_cap_tuza_below_two` to `F = Finset.univ`. -/
theorem oriented_uniform_mult_cap_tuza_below_two_univ {D : Digraph V} (hOr : D.IsOriented)
    {d : ℕ} (hd : 2 ≤ d) (hmult : ∀ e : Arc D, (trisContaining D e).card ≤ d) :
    let K := Nat.choose (3 * d) 2
    let L := ((2 * d - 3) * K + 3) / 2
    let Q := (K / 3) * Nat.choose (3 * d + L) (3 * d)
    Q * tauC3 D ≤ (2 * Q - 1) * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact oriented_uniform_mult_cap_tuza_below_two hOr hd
    (fun e => by simpa [trisContaining] using hmult e)

/-- Exact arithmetic check for oriented `d = 3`: `K = C(9, 2) = 36`, `L_sharp = 54`,
`Q_3 = 12 * C(63, 9) = 284012277780`. -/
theorem orientedMultLeThreeQ_eq : 12 * Nat.choose 63 9 = 284012277780 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- **Sharp Oriented `d = 3` Uniform Gap (`Q_3 = 284012277780`, Astra #126 §4.3):**
For EVERY finite oriented graph `D` and selected family `F` with arc multiplicity `≤ 3`:
`284012277780 * tauSel D F ≤ 568024555559 * nuSel D F`. -/
theorem oriented_multLeThree_uniform_gap {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hmult : MultCap D F 3) :
    284012277780 * tauSel D F ≤ 568024555559 * nuSel D F := by
  have hK36 : Nat.choose (3 * 3) 2 = 36 := by decide
  have hsharp : ∀ T ∈ F, (exteriorVerts D F T).card ≤ 54 := fun T hT => by
    have hm : localArcCount D F T ≤ 36 := hK36 ▸ localArcCount_le_oriented hOr hmult hT
    have h1 := (exteriorVerts_card_le_sharp (d := 3) (K := 36) (by omega) hmult hT hm).1
    have h54 : max (3 * 36 - 3 * (36 / 2)) (3 * (36 - 1) - 3 * ((36 - 1) / 2)) = 54 := by decide
    exact h54 ▸ h1
  have hgap := uniform_gap_of_local_bounds (d := 3) (K := 36) (L := 54) hmult (by omega)
    (fun T hT => hK36 ▸ localArcCount_le_oriented hOr hmult hT) hsharp
  have hQ : (36 / 3) * Nat.choose (3 * 3 + 54) (3 * 3) = 284012277780 := orientedMultLeThreeQ_eq
  simpa only [hQ] using hgap

/-- Specialization of the sharp oriented `d = 3` uniform gap to `F = Finset.univ` (`tauC3`, `nuC3`). -/
theorem oriented_multLeThree_uniform_gap_univ {D : Digraph V} (hOr : D.IsOriented)
    (hmult : ∀ e : Arc D, (trisContaining D e).card ≤ 3) :
    284012277780 * tauC3 D ≤ 568024555559 * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact oriented_multLeThree_uniform_gap hOr (fun e => by simpa [trisContaining] using hmult e)

end LocalPivotAndMultiplicityGap

end DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.K3OneExceptionCenterCert

/-!
# DATG.Targets.BT.K3OneExceptionCenter — Intersecting-Triangles & Common-Center Elimination

Formalizes Section 2 of Astra #136 (`bermond_thomassen_k3_one_exception`, McCuaig-free):
Given a finite nonempty oriented, arc-dominated digraph `D` on `Fin n` with one vertex `w` of
out-degree `4`, all other vertices of out-degree `5`, minimum in-degree `≥ 1`, no three
vertex-disjoint directed cycles, containing a triangle, and whose triangles pairwise intersect,
derive `False`.

1. **Section 1 — One-Exception Structural Lemmas:**
   - Equation (1) (`dom_card_ge_of_not_dom_w`), witness triangle lemma
     (`exists_witness_triangle_of_dom_tri`), and degree bounds.
2. **Section 2 — Pure List Helper Lemmas for Certificate Soundness.**
3. **Section 3 — Part 1: Common Triangle Vertex (`exists_common_triangle_vertex`):**
   - Soundness of bitmask `K3OneExceptionCenterCert.InterDead` and `iF_dead` / `iT_dead`.
4. **Section 4 — Subpart 2A: Label-Dominator Graph & `no_disjoint_pair_in_Z`:**
   - Label-dominator graph `G` on `A ∪ Z`, girth `≥ 4`, equation (2), and pure analytic proof
     `no_disjoint_pair_in_Z`.
5. **Section 5 — Subpart 2B: Common-Center Elimination (`no_common_triangle_vertex`):**
   - Soundness of bitmask `K3OneExceptionCenterCert.CenterDead` and
     `c3_dead` / `c4_dead` / `c5_dead` / `cm_dead`.
6. **Section 6 — Main Theorem (`no_intersecting_triangles_one_exception`).**
-/

namespace DATG.Targets.BT.K3OneExceptionCenter

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Targets.BT
open DATG.Targets.BT.ExactK3
open DATG.Targets.BT.K3OneExceptionCenterCert

/-! ## Section 1: One-Exception Structural Lemmas -/

structure OneExcData (n : ℕ) (D : Digraph (Fin n)) (w : Fin n) : Prop where
  hn : 0 < n
  hout_w : outDeg D w = 4
  hout_hi : ∀ v : Fin n, v ≠ w → outDeg D v = 5
  hin1 : ∀ v : Fin n, 1 ≤ inDeg D v
  hno3 : ¬ HasKDisjointDirCycles D 3
  hori : IsOriented D
  hdom : IsArcDominated D

namespace OneExcData

lemma outDeg_ge_four {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) (v : Fin n) : 4 ≤ outDeg D v := by
  by_cases hv : v = w
  · subst hv; exact h.hout_w.ge
  · exact (h.hout_hi v hv).symm ▸ by decide

lemma outDeg_le_five {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) (v : Fin n) : outDeg D v ≤ 5 := by
  by_cases hv : v = w
  · subst hv; exact h.hout_w.le.trans (by decide)
  · exact (h.hout_hi v hv).le

lemma card_ge_nine {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) : 9 ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, h.hn⟩⟩
  have hle := oriented_card_ge_of_minOutDeg h.hori (d := 4) h.outDeg_ge_four
  rw [Fintype.card_fin] at hle
  omega

/-- Universal predecessors of a triple `{a, b, c}`. -/
noncomputable def triDoms {n : ℕ} (D : Digraph (Fin n)) (a b c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun p => D.adj p a ∧ D.adj p b ∧ D.adj p c

lemma mem_triDoms {n : ℕ} {D : Digraph (Fin n)} {a b c p : Fin n} :
    p ∈ triDoms D a b c ↔ D.adj p a ∧ D.adj p b ∧ D.adj p c := by
  simp [triDoms]

/-- **Equation (1):** If `w` does not dominate the triangle `(a, b, c)`, then the triangle has at
least `3` universal predecessors unless `w` lies outside `{a, b, c}` and sends to exactly `2`
vertices of `{a, b, c}`, in which case it has at least `2`. -/
lemma dom_card_ge_of_not_dom_w {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) {a b c : Fin n} (htri : IsTriangle D a b c)
    (hw_not : ¬ (D.adj w a ∧ D.adj w b ∧ D.adj w c)) :
    (if (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ ((({a, b, c} : Finset (Fin n)).filter fun x => D.adj w x).card = 2))
     then 2 else 3) ≤ (triDoms D a b c).card := by
  let Tset : Finset (Fin n) := {a, b, c}
  let S : Finset (Fin n) := Finset.univ \ Tset
  have hTcard : Tset.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hScard : S.card = n - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
  have hn9 := h.card_ge_nine
  have hSne : Nonempty {v : Fin n // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨v, hv⟩⟩
  have hsplit : ∀ u : {v : Fin n // v ∈ S},
      outDeg D u.1 = outDeg (D.induce S) u + (Tset.filter fun x => D.adj u.1 x).card := by
    intro u
    have h1 : outDeg (D.induce S) u = (S.filter fun x => D.adj u.1 x).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ heq => Subtype.ext heq) fun x hx => ?_
      rcases Finset.mem_filter.mp hx with ⟨hxS, hux⟩
      exact ⟨⟨x, hxS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩, rfl⟩
    rw [h1]
    have hdisj : Disjoint (S.filter fun x => D.adj u.1 x) (Tset.filter fun x => D.adj u.1 x) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    rw [← Finset.card_union_of_disjoint hdisj]
    unfold outDeg
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S, Finset.mem_sdiff]
    tauto
  have hT_dom_iff : ∀ u : Fin n,
      (Tset.filter fun x => D.adj u x).card = 3 ↔ D.adj u a ∧ D.adj u b ∧ D.adj u c := by
    intro u
    constructor
    · intro hc
      have heq : Tset.filter (fun x => D.adj u x) = Tset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard, hc])
      have hall : ∀ x ∈ Tset, D.adj u x := fun x hx => (Finset.mem_filter.mp (heq ▸ hx)).2
      exact ⟨hall a (by simp [Tset]), hall b (by simp [Tset]), hall c (by simp [Tset])⟩
    · intro ⟨ha, hb, hc⟩
      have heq : Tset.filter (fun x => D.adj u x) = Tset := by
        ext x; simp only [Finset.mem_filter, Tset, Finset.mem_insert, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro (rfl | rfl | rfl) <;> assumption
      rw [heq, hTcard]
  have hdeg2 : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    have hs := hsplit u
    have hle3 : (Tset.filter fun x => D.adj u.1 x).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans hTcard.le
    by_cases huw : u.1 = w
    · have hw4 : outDeg D u.1 = 4 := huw ▸ h.hout_w
      have hne3 : (Tset.filter fun x => D.adj u.1 x).card ≠ 3 := fun hc =>
        hw_not (huw ▸ (hT_dom_iff u.1).mp hc)
      omega
    · have h5 := h.hout_hi u.1 huw
      omega
  have hnot_exc : ¬ (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
    intro hexc
    obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k2_two_exceptions (D.induce S) hdeg2 hexc
    obtain ⟨hc1, hc1S⟩ := lift_dirCycle_from_induce (hC 0)
    obtain ⟨hc2, hc2S⟩ := lift_dirCycle_from_induce (hC 1)
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple htri.isDirCycle hc1 hc2 ?_ ?_ ?_)
    · intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (hc1S v hv2)).2 (by simp [Tset] at hv1 ⊢; exact hv1)
    · intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (hc2S v hv2)).2 (by simp [Tset] at hv1 ⊢; exact hv1)
    · intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
      exact hCdisj 0 1 (by decide) x₁ hx₁ (Subtype.ext heq ▸ hx₂)
  have hge3 : 3 ≤ (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card := by
    omega
  let exc : Finset (Fin n) :=
    (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).image Subtype.val
  have hexc_card : 3 ≤ exc.card := by
    rwa [Finset.card_image_of_injective _ Subtype.val_injective]
  split_ifs with hcond
  · have hsub : exc ⊆ insert w (triDoms D a b c) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have h2 := (Finset.mem_filter.mp hu).2
      have hs := hsplit u
      by_cases huw : u.1 = w
      · subst huw; exact Finset.mem_insert_self _ _
      · have h5 := h.hout_hi u.1 huw
        exact Finset.mem_insert_of_mem (mem_triDoms.mpr ((hT_dom_iff u.1).mp (by omega)))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  · have hsub : exc ⊆ triDoms D a b c := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      have h2 := (Finset.mem_filter.mp hu).2
      have hs := hsplit u
      by_cases huw : u.1 = w
      · exfalso
        have hw4 := h.hout_w
        have hwS : w ∈ S := huw ▸ u.2
        have hw_notT : w ∉ Tset := (Finset.mem_sdiff.mp hwS).2
        have hwa : w ≠ a := fun heq => hw_notT (by simp [Tset, heq])
        have hwb : w ≠ b := fun heq => hw_notT (by simp [Tset, heq])
        have hwc : w ≠ c := fun heq => hw_notT (by simp [Tset, heq])
        have hc2 : (Tset.filter fun y => D.adj w y).card = 2 := by
          rw [huw] at hs; omega
        exact hcond ⟨hwa, hwb, hwc, hc2⟩
      · have h5 := h.hout_hi u.1 huw
        exact mem_triDoms.mpr ((hT_dom_iff u.1).mp (by omega))
    exact hexc_card.trans (Finset.card_le_card hsub)

lemma two_doms_of_not_dom_w {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) {a b c : Fin n} (htri : IsTriangle D a b c)
    (hw_not : ¬ (D.adj w a ∧ D.adj w b ∧ D.adj w c)) :
    2 ≤ (triDoms D a b c).card := by
  have h1 := h.dom_card_ge_of_not_dom_w htri hw_not
  split_ifs at h1 <;> omega

lemma triDoms_nonempty {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) {a b c : Fin n} (htri : IsTriangle D a b c) :
    (triDoms D a b c).Nonempty := by
  by_cases hw : D.adj w a ∧ D.adj w b ∧ D.adj w c
  · exact ⟨w, mem_triDoms.mpr hw⟩
  · exact Finset.card_pos.mp (by have := h.two_doms_of_not_dom_w htri hw; omega)

/-- Every vertex `z` dominating a triangle `(a, b, c)` lies on a witness triangle
`z → u → p → z` with `u ∈ {a, b, c}` and `p ∉ {a, b, c}`. -/
lemma exists_witness_triangle_of_dom_tri {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : OneExcData n D w) {z a b c : Fin n} (htri : IsTriangle D a b c)
    (hz : D.adj z a ∧ D.adj z b ∧ D.adj z c) :
    ∃ u p : Fin n, (u = a ∨ u = b ∨ u = c) ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ IsTriangle D z u p := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (h.hin1 z)
  obtain ⟨cz, hcz_ind, hcz_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
    ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
  have hdomT : ∀ x ∈ ([a, b, c] : List (Fin n)), D.adj z x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl; exact hz.1; exact hz.2.1; exact hz.2.2
  have hdisj : ∀ x, x ∈ ([a, b, c] : List (Fin n)) → x ∉ cz := fun x hx1 hx2 =>
    h.hori z x (hdomT x hx1) (hcz_in x hx2)
  have hex : ∃ u ∈ ([a, b, c] : List (Fin n)), ∃ p ∈ cz, D.adj u p := by
    by_contra hno; push Not at hno
    exact h.hno3 ((hasDisjointDirCycles_iff_hasKDisjointDirCycles D 3).mp
      (arcDominated_three_disjoint_of_no_arc_to_induced h.hori h.hdom htri.isDirCycle hcz_ind hdisj hno))
  obtain ⟨u, hu, p, hp, hup⟩ := hex
  have hp_notT : ∀ x ∈ ([a, b, c] : List (Fin n)), p ≠ x := fun x hx heq =>
    hdisj x hx (heq ▸ hp)
  refine ⟨u, p, by simpa using hu,
    hp_notT a (by simp), hp_notT b (by simp), hp_notT c (by simp),
    isTriangle_of_adj (hdomT u hu) hup (hcz_in p hp)⟩

end OneExcData


/-! ## Section 2: Helper Lemmas for Bitmask Certificates -/

private lemma testBit_arcBit_eq {u v t : ℕ} (ht : (arcBit u v).testBit t = true) :
    t = u * 32 + v := by
  simp only [arcBit, Nat.testBit_shiftLeft, testBit_one_eq_true_iff',
    Bool.and_eq_true, decide_eq_true_eq] at ht
  omega

private lemma testBit_arcBit_pair {u v x y : ℕ} (hv : v < 32) (hy : y < 32)
    (h : (arcBit u v).testBit (x * 32 + y) = true) : x = u ∧ y = v := by
  have heq := testBit_arcBit_eq h
  exact ⟨by omega, by omega⟩

private lemma testBit_eq_false_of_lt' {x i : ℕ} (h : x < 2 ^ i) : x.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private lemma testBit_actRowMask {n mc x : ℕ}
    (h : (actRowMask n mc).testBit x = true) : isActC n mc x := by
  simp only [actRowMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · have hrb : rowBits (mc + 1) = 2 ^ (mc + 1) - 1 := by simp [rowBits, Nat.shiftLeft_eq]
    rw [hrb, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h1
    exact Or.inl (by omega)
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    have hrb : rowBits (n - 5) = 2 ^ (n - 5) - 1 := by simp [rowBits, Nat.shiftLeft_eq]
    rw [hrb, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h2
    exact Or.inr ⟨h2.1, by omega⟩

private lemma testBit_boundActMaskGo {n mc k t : ℕ} (hn : n ≤ 32) (hmc : mc < 5) (hk_le : k ≤ n)
    (h : (boundActMaskGo n mc k).testBit t = true) :
    isActC n mc (t / 32) ∧ isActC n mc (t % 32) ∧ t / 32 < k := by
  induction k with
  | zero => simp [boundActMaskGo] at h
  | succ k ih =>
    simp only [boundActMaskGo, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨ha, hb, hc⟩ := ih (by omega) h1
      exact ⟨ha, hb, by omega⟩
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h2
      split_ifs at h2 with hk
      · have hk' : k ≤ mc ∨ 5 ≤ k := hk.elim (fun h1 => Or.inl (Nat.le_of_ble_eq_true h1))
          (fun h2 => Or.inr (Nat.le_of_ble_eq_true h2))
        have hact := testBit_actRowMask h2.2
        have hlt32 : t - k * 32 < 32 := by rcases hact with hA | ⟨_, hN⟩ <;> omega
        have hdiv : t / 32 = k := by omega
        have hmod : t % 32 = t - k * 32 := by omega
        exact ⟨hdiv ▸ (hk'.elim Or.inl fun h5 => Or.inr ⟨h5, by omega⟩), hmod ▸ hact, by omega⟩
      · simp at h2

private lemma testBit_boundActMask_of_eq {g n mc u v : ℕ}
    (hbm : (g &&& boundActMask n mc) = g)
    (hn : n ≤ 32) (hmc : mc < 5) (hv : v < 32) (h : hasArc g u v = true) :
    isActC n mc u ∧ isActC n mc v := by
  have h1 : (boundActMask n mc).testBit (u * 32 + v) = true := by
    have ht : (g &&& boundActMask n mc).testBit (u * 32 + v) = true := by
      rw [hbm]; exact h
    simp only [Nat.testBit_and, Bool.and_eq_true] at ht; exact ht.2
  obtain ⟨ha, hb, _⟩ := testBit_boundActMaskGo hn hmc le_rfl h1
  exact ⟨by simpa [show (u * 32 + v) / 32 = u by omega] using ha,
         by simpa [show (u * 32 + v) % 32 = v by omega] using hb⟩

private lemma colOf_setCol_eq {cols n k : ℕ} (hk : k < 16)
    (hhi : (cols >>> (4 * n)) = 0) : colOf (setCol cols n k) n = k := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [colOf, setCol, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  by_cases hj : j < 4
  · have h15 : (15 : ℕ).testBit j = true := by
      change (2 ^ 4 - 1).testBit j = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    have hcols : cols.testBit (4 * n + j) = false := by
      have := congrArg (fun x => x.testBit j) hhi
      simpa [Nat.testBit_shiftRight] using this
    simp [h15, hcols]
  · have h15 : (15 : ℕ).testBit j = false := by
      change (2 ^ 4 - 1).testBit j = false
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj
    have hkj : k.testBit j = false :=
      testBit_eq_false_of_lt' (lt_of_lt_of_le (show k < 2 ^ 4 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h15, hkj]

private lemma colOf_setCol_ne {cols n k v : ℕ} (hk : k < 16) (hne : v ≠ n) :
    colOf (setCol cols n k) v = colOf cols v := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [colOf, setCol, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
    Nat.testBit_shiftLeft]
  by_cases hj : j < 4
  · have hno : ¬ (4 * n ≤ 4 * v + j ∧ k.testBit (4 * v + j - 4 * n) = true) := by
      intro ⟨hle, htk⟩
      by_cases hlt : v < n
      · omega
      · have hsub : 4 ≤ 4 * v + j - 4 * n := by omega
        have hlt_pow : k < 2 ^ (4 * v + j - 4 * n) :=
          lt_of_lt_of_le (show k < 2 ^ 4 by omega) (Nat.pow_le_pow_right (by decide) hsub)
        rw [testBit_eq_false_of_lt' hlt_pow] at htk; cases htk
    have h15 : (15 : ℕ).testBit j = true := by
      change (2 ^ 4 - 1).testBit j = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hj
    simp [h15, hno]
  · have h15 : (15 : ℕ).testBit j = false := by
      change (2 ^ 4 - 1).testBit j = false
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_false hj
    have hkj : k.testBit j = false :=
      testBit_eq_false_of_lt' (lt_of_lt_of_le (show k < 2 ^ 4 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h15]

private lemma shiftRight_setCol_eq_zero {cols n k : ℕ} (hk : k < 16)
    (hhi : (cols >>> (4 * n)) = 0) :
    (setCol cols n k >>> (4 * (n + 1))) = 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  simp only [setCol, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.zero_testBit, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
  constructor
  · have := congrArg (fun x => x.testBit (4 + j)) hhi
    simp only [Nat.testBit_shiftRight, Nat.zero_testBit] at this
    rwa [show 4 * n + (4 + j) = 4 * (n + 1) + j by omega] at this
  · right
    have hsub : 4 ≤ 4 * (n + 1) + j - 4 * n := by omega
    exact testBit_eq_false_of_lt' (lt_of_lt_of_le (show k < 2 ^ 4 by omega) (Nat.pow_le_pow_right (by decide) hsub))

private lemma list_card_le_outDeg {n : ℕ} {D : Digraph (Fin n)} {l : List ℕ} {f : ℕ → Fin n}
    {u : Fin n} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    (hadj : ∀ x ∈ l, D.adj u (f x)) :
    l.length ≤ outDeg D u := by
  have hsub : l.toFinset.image f ⊆ Finset.univ.filter (fun v => D.adj u v) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj x (List.mem_toFinset.mp hx)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun x hx y hy h =>
      hinj x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) h),
    List.toFinset_card_of_nodup hnd] at hcard
  exact hcard

private lemma extend_inj_one {n : ℕ} {f : ℕ → Fin n} {m : ℕ}
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j) (v : Fin n) :
    ∃ (k : ℕ) (m' : ℕ) (f' : ℕ → Fin n),
      k < m' ∧ m ≤ m' ∧ m' ≤ m + 1 ∧ (m' = m + 1 → k = m) ∧ f' k = v ∧
      (∀ i, i < m → f' i = f i) ∧
      (∀ i j, i < m' → j < m' → f' i = f' j → i = j) := by
  by_cases hex : ∃ k, k < m ∧ f k = v
  · obtain ⟨k, hk, hfk⟩ := hex
    exact ⟨k, m, f, hk, le_rfl, Nat.le_succ m, fun h => by omega, hfk, fun _ _ => rfl, hinj⟩
  · push Not at hex
    refine ⟨m, m + 1, fun i => if i = m then v else f i, Nat.lt_succ_self m,
      Nat.le_succ m, le_rfl, fun _ => rfl, by simp, fun i hi => by simp [Nat.ne_of_lt hi], ?_⟩
    intro i j hi hj heq
    by_cases hi' : i = m <;> by_cases hj' : j = m
    · exact hi'.trans hj'.symm
    · subst hi'; simp [hj'] at heq; exact (hex j (by omega) heq.symm).elim
    · subst hj'; simp [hi'] at heq; exact (hex i (by omega) heq).elim
    · simp [hi', hj'] at heq; exact hinj i j (by omega) (by omega) heq

private lemma sort_three_distinct {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ i j k : ℕ, i < j ∧ j < k ∧
      (∀ x, (x = i ∨ x = j ∨ x = k) ↔ (x = a ∨ x = b ∨ x = c)) ∧
      ((∀ {α : Type} (r : α → α → Prop) (g : ℕ → α),
          r (g a) (g b) → r (g b) (g c) → r (g c) (g a) →
          r (g i) (g j) ∧ r (g j) (g k) ∧ r (g k) (g i)) ∨
       (∀ {α : Type} (r : α → α → Prop) (g : ℕ → α),
          r (g a) (g b) → r (g b) (g c) → r (g c) (g a) →
          r (g j) (g i) ∧ r (g i) (g k) ∧ r (g k) (g j))) := by
  by_cases h1 : a < b <;> by_cases h2 : b < c <;> by_cases h3 : a < c
  · exact ⟨a, b, c, h1, h2, by intro x; tauto, Or.inl fun _ _ hab' hbc' hca' => ⟨hab', hbc', hca'⟩⟩
  · omega
  · exact ⟨a, c, b, h3, by omega, by intro x; tauto, Or.inr fun _ _ hab' hbc' hca' => ⟨hca', hab', hbc'⟩⟩
  · exact ⟨c, a, b, by omega, h1, by intro x; tauto, Or.inl fun _ _ hab' hbc' hca' => ⟨hca', hab', hbc'⟩⟩
  · exact ⟨b, a, c, by omega, h3, by intro x; tauto, Or.inr fun _ _ hab' hbc' hca' => ⟨hab', hbc', hca'⟩⟩
  · exact ⟨b, c, a, h2, by omega, by intro x; tauto, Or.inl fun _ _ hab' hbc' hca' => ⟨hbc', hca', hab'⟩⟩
  · omega
  · exact ⟨c, b, a, by omega, by omega, by intro x; tauto, Or.inr fun _ _ hab' hbc' hca' => ⟨hbc', hca', hab'⟩⟩

private lemma countOutOutsideG_eq_card (g n u a b c : ℕ) :
    countOutOutsideG g n u a b c =
      ((Finset.range n).filter fun k =>
        Nat.testBit g (u * 32 + k) = true ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c).card := by
  have go : ∀ m : ℕ, countOutOutsideG.go g u a b c m =
      ((Finset.range m).filter fun k =>
        Nat.testBit g (u * 32 + k) = true ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c).card := by
    intro m; induction m with
    | zero => simp [countOutOutsideG.go]
    | succ m ih =>
      simp only [countOutOutsideG.go, Finset.range_add_one, Finset.filter_insert]
      have hbf : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false :=
        fun x y h => Bool.eq_false_iff.mpr fun ht => h (Nat.eq_of_beq_eq_true ht)
      by_cases hc : Nat.testBit g (u * 32 + m) = true ∧ m ≠ a ∧ m ≠ b ∧ m ≠ c
      · have hcb : (Nat.testBit g (u * 32 + m) && !Nat.beq m a && !Nat.beq m b && !Nat.beq m c) = true := by
          simp [hc.1, hbf m a hc.2.1, hbf m b hc.2.2.1, hbf m c hc.2.2.2]
        rw [ite_eq_left hcb, ite_eq_left hc, Finset.card_insert_of_notMem (by simp), ih]; omega
      · have hcf : (Nat.testBit g (u * 32 + m) && !Nat.beq m a && !Nat.beq m b && !Nat.beq m c) = false := by
          by_contra hne
          have ht : (Nat.testBit g (u * 32 + m) && !Nat.beq m a && !Nat.beq m b && !Nat.beq m c) = true :=
            Bool.eq_true_of_not_eq_false hne
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at ht
          have hne_f : ∀ x y, Nat.beq x y = false → x ≠ y := fun x y h heq => by rw [heq, Nat.beq_refl] at h; cases h
          exact hc ⟨ht.1.1.1, hne_f m a ht.1.1.2, hne_f m b ht.1.2, hne_f m c ht.2⟩
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, hc, ih, Nat.zero_add]
  exact go n

private lemma inDegZG_eq_card (g v n : ℕ) :
    inDegZG g v n =
      ((Finset.range (n - 5)).filter fun i => Nat.testBit g ((5 + i) * 32 + v) = true).card := by
  have go : ∀ m : ℕ, inDegZG.go g v m =
      ((Finset.range m).filter fun i => Nat.testBit g ((5 + i) * 32 + v) = true).card := by
    intro m; induction m with
    | zero => simp [inDegZG.go]
    | succ m ih =>
      simp only [inDegZG.go, Finset.range_add_one, Finset.filter_insert]
      by_cases hc : Nat.testBit g ((5 + m) * 32 + v) = true
      · simp [hc, ih]; omega
      · simp [hc, ih]
  exact go (n - 5)

private lemma outDegG_eq_card (g u n : ℕ) :
    outDegG g u n =
      ((Finset.range n).filter fun y => Nat.testBit g (u * 32 + y) = true).card := by
  have go : ∀ m : ℕ, outDegG.go g u m =
      ((Finset.range m).filter fun y => Nat.testBit g (u * 32 + y) = true).card := by
    intro m; induction m with
    | zero => simp [outDegG.go]
    | succ m ih =>
      simp only [outDegG.go, Finset.range_add_one, Finset.filter_insert]
      by_cases hc : Nat.testBit g (u * 32 + m) = true
      · simp [hc, ih]; omega
      · simp [hc, ih]
  exact go n

/-! ## Section 3: Part 1 — Soundness of `InterDead` & Common Triangle Vertex -/

section Part1

private structure ValidInterG {n : ℕ} (D : Digraph (Fin n)) (w : Fin n) (marked : Bool)
    (N g : ℕ) (f : ℕ → Fin n) : Prop where
  inj : ∀ u v, u < N → v < N → f u = f v → u = v
  arc : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → D.adj (f u) (f v)
  bound : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → u < N ∧ v < N
  mark_eq : marked = true → 3 < N ∧ f 3 = w

private lemma validInterG_lor_tri {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} {marked : Bool}
    {N g k : ℕ} {f : ℕ → Fin n}
    (hN : N ≤ max N (k + 1))
    (hinj : ∀ u v, u < max N (k + 1) → v < max N (k + 1) → f u = f v → u = v)
    (harc_old : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → D.adj (f u) (f v))
    (hbd_old : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → u < N ∧ v < N)
    (hmark : marked = true → 3 < N ∧ f 3 = w)
    (a b c : ℕ) (ha : a < max N (k + 1)) (hb : b < max N (k + 1)) (hc : c < max N (k + 1))
    (ha32 : a < 32) (hb32 : b < 32) (hc32 : c < 32)
    (e1 : D.adj (f a) (f b)) (e2 : D.adj (f b) (f c)) (e3 : D.adj (f c) (f a)) :
    ValidInterG D w marked (max N (k + 1)) (g ||| triMask a b c) f := by
  refine ⟨hinj, ?_, ?_, fun hm => ⟨(hmark hm).1.trans_le hN, (hmark hm).2⟩⟩
  · intro u v hu hv huv
    simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at huv
    rcases huv with h0 | hnew
    · exact harc_old u v hu hv h0
    · simp only [triMask, Nat.testBit_or, Bool.or_eq_true] at hnew
      rcases hnew with h1 | h2 | h3
      · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hb32 hv h1; exact e1
      · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hc32 hv h2; exact e2
      · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair ha32 hv h3; exact e3
  · intro u v hu hv huv
    simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at huv
    rcases huv with h0 | hnew
    · have ⟨h1, h2⟩ := hbd_old u v hu hv h0; exact ⟨h1.trans_le hN, h2.trans_le hN⟩
    · simp only [triMask, Nat.testBit_or, Bool.or_eq_true] at hnew
      rcases hnew with h1 | h2 | h3
      · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hb32 hv h1; exact ⟨ha, hb⟩
      · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hc32 hv h2; exact ⟨hb, hc⟩
      · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair ha32 hv h3; exact ⟨hc, ha⟩

private theorem InterDead.sound {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (hD : OneExcData n D w)
    (hinter : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂})
    {marked : Bool}
    (hmode : marked = false → ∀ a b c : Fin n, IsTriangle D a b c → 2 ≤ (OneExcData.triDoms D a b c).card)
    (hno_common : ∀ x : Fin n, ∃ a b c : Fin n, IsTriangle D a b c ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c)
    {N g : ℕ} (h : InterDead marked N g) :
    ∀ f : ℕ → Fin n, ValidInterG D w marked N g f → False := by
  induction h with
  | rev u v m h32 hsub hm =>
    intro f hf
    have ⟨h1, h2⟩ := harc_of_land_pair hsub hm
    exact hD.hori (f u) (f v) (hf.arc u v h32.1 h32.2 h1) (hf.arc v u h32.2 h32.1 h2)
  | degCap u m ys h32 hnd hsub hm hgt =>
    intro f hf
    have hadj := hadj_of_land_out hsub hm
    have hle : ys.length ≤ outDeg D (f u) :=
      list_card_le_outDeg hnd
        (fun x hx y hy heq => hf.inj x y (hf.bound u x h32.1 (h32.2 x hx) (hadj x hx)).2
          (hf.bound u y h32.1 (h32.2 y hy) (hadj y hy)).2 heq)
        (fun x hx => hf.arc u x h32.1 (h32.2 x hx) (hadj x hx))
    by_cases hmk : marked = true ∧ u = 3
    · rcases hmk with ⟨rfl, rfl⟩
      have hfw := (hf.mark_eq rfl).2
      simp at hgt; rw [hfw, hD.hout_w] at hle; omega
    · have hc : (marked && Nat.beq u 3) = false := by
        cases marked <;> simp at hmk ⊢
        exact Bool.eq_false_iff.mpr fun ht => hmk (Nat.eq_of_beq_eq_true ht)
      rw [hc] at hgt; simp at hgt
      have h5 := hD.outDeg_le_five (f u); omega
  | disj a1 b1 c1 a2 b2 c2 m h32 _ _ hd hsub hm =>
    intro f hf
    have ⟨e1, e2⟩ := harc_of_land_disj hsub hm
    have ht1 := isTriangle_of_adj (hf.arc a1 b1 h32.1 h32.2.1 e1.1)
      (hf.arc b1 c1 h32.2.1 h32.2.2.1 e1.2.1) (hf.arc c1 a1 h32.2.2.1 h32.1 e1.2.2)
    have ht2 := isTriangle_of_adj (hf.arc a2 b2 h32.2.2.2.1 h32.2.2.2.2.1 e2.1)
      (hf.arc b2 c2 h32.2.2.2.2.1 h32.2.2.2.2.2 e2.2.1) (hf.arc c2 a2 h32.2.2.2.2.2 h32.2.2.2.1 e2.2.2)
    have hb1a := (hf.bound a1 b1 h32.1 h32.2.1 e1.1).1
    have hb1b := (hf.bound b1 c1 h32.2.1 h32.2.2.1 e1.2.1).1
    have hb1c := (hf.bound c1 a1 h32.2.2.1 h32.1 e1.2.2).1
    have hb2a := (hf.bound a2 b2 h32.2.2.2.1 h32.2.2.2.2.1 e2.1).1
    have hb2b := (hf.bound b2 c2 h32.2.2.2.2.1 h32.2.2.2.2.2 e2.2.1).1
    have hb2c := (hf.bound c2 a2 h32.2.2.2.2.2 h32.2.2.2.1 e2.2.2).1
    have hdisj : Disjoint ({f a1, f b1, f c1} : Finset (Fin n)) {f a2, f b2, f c2} := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
      rcases hy1 with rfl | rfl | rfl <;> rcases hy2 with heq | heq | heq
      · exact hd.1 (hf.inj a1 a2 hb1a hb2a heq)
      · exact hd.2.1 (hf.inj a1 b2 hb1a hb2b heq)
      · exact hd.2.2.1 (hf.inj a1 c2 hb1a hb2c heq)
      · exact hd.2.2.2.1 (hf.inj b1 a2 hb1b hb2a heq)
      · exact hd.2.2.2.2.1 (hf.inj b1 b2 hb1b hb2b heq)
      · exact hd.2.2.2.2.2.1 (hf.inj b1 c2 hb1b hb2c heq)
      · exact hd.2.2.2.2.2.2.1 (hf.inj c1 a2 hb1c hb2a heq)
      · exact hd.2.2.2.2.2.2.2.1 (hf.inj c1 b2 hb1c hb2b heq)
      · exact hd.2.2.2.2.2.2.2.2 (hf.inj c1 c2 hb1c hb2c heq)
    exact hinter _ _ _ _ _ _ ht1 ht2 hdisj
  | @ref n0 g0 _ _ _ hWF hn hsub ih =>
    intro f hf
    have hwf' := hWF
    simp only [InterWF, Bool.and_eq_true] at hwf'
    have hn0_32 : n0 ≤ 32 := Nat.le_of_ble_eq_true hwf'.1.1
    exact ih f ⟨fun u v hu hv => hf.inj u v (hu.trans_le hn) (hv.trans_le hn),
      fun u v hu hv huv => hf.arc u v hu hv (testBit_of_land_eq hsub huv),
      fun u v hu hv huv => by
        by_cases hn0 : n0 = 0
        · subst hn0
          have hbm := Nat.eq_of_beq_eq_true hwf'.2
          simp [boundActMask, boundActMaskGo] at hbm
          rw [← hbm] at huv; simp [hasArc] at huv
        · have ⟨h1, h2⟩ := testBit_boundActMask_of_eq (mc := min 4 (n0 - 1))
            (Nat.eq_of_beq_eq_true hwf'.2) hn0_32 (by omega) hv huv
          exact ⟨by rcases h1 with ha | ⟨_, hn'⟩ <;> omega, by rcases h2 with ha | ⟨_, hn'⟩ <;> omega⟩,
      fun hm => ⟨by
          have h1 := hwf'.1.2; rw [hm] at h1
          exact Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h1),
        (hf.mark_eq hm).2⟩⟩
  | @avoid N0 g0 a m ts ha hn_cap h32 h012 hsub hm _ _ _ ih1 ih2 =>
    intro f hf
    have htris := htris_of_land hsub hm
    obtain ⟨p, q, r, hT, hpa, hqa, hra⟩ := hno_common (f a)
    have hT_hit : ∀ t ∈ ts, ¬ Disjoint ({p, q, r} : Finset (Fin n)) {f t.1, f t.2.1, f t.2.2} := by
      intro t ht
      have htk := htris t ht
      have ht32 := h32 t ht
      exact hinter _ _ _ _ _ _ hT (isTriangle_of_adj
        (hf.arc _ _ ht32.1 ht32.2.1 htk.1)
        (hf.arc _ _ ht32.2.1 ht32.2.2 htk.2.1)
        (hf.arc _ _ ht32.2.2 ht32.1 htk.2.2))
    obtain ⟨i0, m1, f1, hi0, hm1_ge, hm1_le, hi0_f, hf1_p, hf1_eq, hf1_inj⟩ := extend_inj_one hf.inj p
    obtain ⟨j0, m2, f2, hj0, hm2_ge, hm2_le, hj0_f, hf2_q, hf2_eq, hf2_inj⟩ := extend_inj_one hf1_inj q
    obtain ⟨k0, m3, f3, hk0, hm3_ge, hm3_le, hk0_f, hf3_r, hf3_eq, hf3_inj⟩ := extend_inj_one hf2_inj r
    have hf3_p : f3 i0 = p := (hf3_eq i0 (hi0.trans_le hm2_ge)).trans ((hf2_eq i0 hi0).trans hf1_p)
    have hf3_q : f3 j0 = q := (hf3_eq j0 hj0).trans hf2_q
    have hf3_old : ∀ u, u < N0 → f3 u = f u := fun u hu =>
      (hf3_eq u (hu.trans_le (hm1_ge.trans hm2_ge))).trans ((hf2_eq u (hu.trans_le hm1_ge)).trans (hf1_eq u hu))
    have h012_k := htris (0, 1, 2) h012
    have h012_32 := h32 (0, 1, 2) h012
    have h0b := (hf.bound 0 1 h012_32.1 h012_32.2.1 h012_k.1).1
    have h1b := (hf.bound 1 2 h012_32.2.1 h012_32.2.2 h012_k.2.1).1
    have h2b := (hf.bound 2 0 h012_32.2.2 h012_32.1 h012_k.2.2).1
    have hm3_le2 : m3 ≤ N0 + 2 := by
      by_contra hgt
      have hm3_eq : m3 = N0 + 3 := by omega
      have hm2_eq : m2 = N0 + 2 := by omega
      have hm1_eq : m1 = N0 + 1 := by omega
      have hnd := hT_hit (0, 1, 2) h012
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨y, hy1, hy2⟩ := hnd
      obtain ⟨u, hu, hfu⟩ : ∃ u, u < N0 ∧ f u = y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with rfl | rfl | rfl
        · exact ⟨0, h0b, rfl⟩
        · exact ⟨1, h1b, rfl⟩
        · exact ⟨2, h2b, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with rfl | rfl | rfl
      · have := hf3_inj i0 u (hi0.trans_le (hm2_ge.trans hm3_ge)) (hu.trans_le (by omega)) (hf3_p.trans ((hf3_old u hu).trans hfu).symm)
        have := hi0_f hm1_eq; omega
      · have := hf3_inj j0 u (hj0.trans_le hm3_ge) (hu.trans_le (by omega)) (hf3_q.trans ((hf3_old u hu).trans hfu).symm)
        have := hj0_f (by omega); omega
      · have := hf3_inj k0 u hk0 (hu.trans_le (by omega)) (hf3_r.trans ((hf3_old u hu).trans hfu).symm)
        have := hk0_f (by omega); omega
    have hi0_lt : i0 < N0 + 2 := by omega
    have hj0_lt : j0 < N0 + 2 := by omega
    have hk0_lt : k0 < N0 + 2 := by omega
    have hd_ij : i0 ≠ j0 := fun h => hT.1 (hf3_p.symm.trans (h ▸ hf3_q))
    have hd_jk : j0 ≠ k0 := fun h => hT.2.1 (hf3_q.symm.trans (h ▸ hf3_r))
    have hd_ki : k0 ≠ i0 := fun h => hT.2.2.1 (hf3_r.symm.trans (h ▸ hf3_p))
    obtain ⟨i, j, k, hij, hjk, hset_eq, hori_cases⟩ := sort_three_distinct hd_ij hd_jk hd_ki
    have hnot_a : i ≠ a ∧ j ≠ a ∧ k ≠ a := by
      have h0 : i0 ≠ a ∧ j0 ≠ a ∧ k0 ≠ a :=
        ⟨fun h => hpa ((hf3_old a ha.2).symm.trans (h ▸ hf3_p)),
         fun h => hqa ((hf3_old a ha.2).symm.trans (h ▸ hf3_q)),
         fun h => hra ((hf3_old a ha.2).symm.trans (h ▸ hf3_r))⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases (hset_eq i).mp (Or.inl rfl) with rfl | rfl | rfl; exact h0.1; exact h0.2.1; exact h0.2.2
      · rcases (hset_eq j).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl; exact h0.1; exact h0.2.1; exact h0.2.2
      · rcases (hset_eq k).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl; exact h0.1; exact h0.2.1; exact h0.2.2
    have hi_lt : i < N0 + 2 := by rcases (hset_eq i).mp (Or.inl rfl) with rfl | rfl | rfl <;> assumption
    have hj_lt : j < N0 + 2 := by rcases (hset_eq j).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> assumption
    have hk_lt : k < N0 + 2 := by rcases (hset_eq k).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> assumption
    have him : i < m3 := by rcases (hset_eq i).mp (Or.inl rfl) with rfl | rfl | rfl <;> omega
    have hjm : j < m3 := by rcases (hset_eq j).mp (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;> omega
    have hkm : k < m3 := by rcases (hset_eq k).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> omega
    have hcanon : k = N0 + 1 → j = N0 := by
      intro hk1
      have hhas_n : (i0 = N0 + 1 ∨ j0 = N0 + 1 ∨ k0 = N0 + 1) → (i0 = N0 ∨ j0 = N0 ∨ k0 = N0) := by
        intro h1; rcases h1 with hi1 | hj1 | hk1'
        · omega
        · exact Or.inl (hi0_f (by omega))
        · by_cases hm2_1 : m2 = N0 + 1
          · by_cases hm1_1 : m1 = N0 + 1
            · exact Or.inl (hi0_f hm1_1)
            · exact Or.inr (Or.inl ((hj0_f (by omega)).trans (by omega)))
          · have := hk0_f (by omega); omega
      have hkn : i0 = N0 + 1 ∨ j0 = N0 + 1 ∨ k0 = N0 + 1 := by
        rcases (hset_eq k).mp (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;> simp [hk1]
      have hsym : N0 = i0 ∨ N0 = j0 ∨ N0 = k0 := by
        rcases hhas_n hkn with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inl h.symm)
        · exact Or.inr (Or.inr h.symm)
      rcases (hset_eq N0).mpr hsym with hni | hnj | hnk <;> omega
    have hhits : hitsAll i j k ts := by
      intro t ht
      have hnd := hT_hit t ht; rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨y, hy1, hy2⟩ := hnd
      have htk := htris t ht
      have ht32 := h32 t ht
      have hb1 := (hf.bound t.1 t.2.1 ht32.1 ht32.2.1 htk.1).1
      have hb2 := (hf.bound t.2.1 t.2.2 ht32.2.1 ht32.2.2 htk.2.1).1
      have hb3 := (hf.bound t.2.2 t.1 ht32.2.2 ht32.1 htk.2.2).1
      obtain ⟨u, hu_ijk, hfu⟩ : ∃ u, (u = i ∨ u = j ∨ u = k) ∧ f3 u = y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with rfl | rfl | rfl
        · exact ⟨i0, (hset_eq i0).mpr (Or.inl rfl), hf3_p⟩
        · exact ⟨j0, (hset_eq j0).mpr (Or.inr (Or.inl rfl)), hf3_q⟩
        · exact ⟨k0, (hset_eq k0).mpr (Or.inr (Or.inr rfl)), hf3_r⟩
      have hu_m3 : u < m3 := by rcases hu_ijk with rfl | rfl | rfl <;> assumption
      have hu_t : u = t.1 ∨ u = t.2.1 ∨ u = t.2.2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
        rcases hy2 with rfl | rfl | rfl
        · exact Or.inl (hf3_inj u t.1 hu_m3 (hb1.trans_le (by omega)) (hfu.trans (hf3_old t.1 hb1).symm))
        · exact Or.inr (Or.inl (hf3_inj u t.2.1 hu_m3 (hb2.trans_le (by omega)) (hfu.trans (hf3_old t.2.1 hb2).symm)))
        · exact Or.inr (Or.inr (hf3_inj u t.2.2 hu_m3 (hb3.trans_le (by omega)) (hfu.trans (hf3_old t.2.2 hb3).symm)))
      rcases hu_ijk with rfl | rfl | rfl <;> rcases hu_t with rfl | rfl | rfl <;> simp
    have hmax_le : max N0 (k + 1) ≤ m3 := by omega
    have harc_old : ∀ u v, u < 32 → v < 32 → hasArc g0 u v = true → D.adj (f3 u) (f3 v) := by
      intro u v hu hv huv; have ⟨hx, hy⟩ := hf.bound u v hu hv huv
      rw [hf3_old u hx, hf3_old v hy]; exact hf.arc u v hu hv huv
    rcases hori_cases with hfwd | hrev
    · have ⟨e1, e2, e3⟩ := hfwd D.adj f3 (hf3_p.symm ▸ hf3_q.symm ▸ hT.2.2.2.1)
        (hf3_q.symm ▸ hf3_r.symm ▸ hT.2.2.2.2.1) (hf3_r.symm ▸ hf3_p.symm ▸ hT.2.2.2.2.2)
      exact ih1 i hi_lt hnot_a.1 j hj_lt hij hnot_a.2.1 k hk_lt hjk hnot_a.2.2 hcanon hhits f3
        (validInterG_lor_tri (le_max_left _ _)
          (fun x y hx hy => hf3_inj x y (hx.trans_le hmax_le) (hy.trans_le hmax_le))
          harc_old hf.bound
          (fun hm => ⟨(hf.mark_eq hm).1, (hf3_old 3 (hf.mark_eq hm).1).trans (hf.mark_eq hm).2⟩)
          i j k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e1 e2 e3)
    · have ⟨e1, e2, e3⟩ := hrev D.adj f3 (hf3_p.symm ▸ hf3_q.symm ▸ hT.2.2.2.1)
        (hf3_q.symm ▸ hf3_r.symm ▸ hT.2.2.2.2.1) (hf3_r.symm ▸ hf3_p.symm ▸ hT.2.2.2.2.2)
      exact ih2 i hi_lt hnot_a.1 j hj_lt hij hnot_a.2.1 k hk_lt hjk hnot_a.2.2 hcanon hhits f3
        (validInterG_lor_tri (le_max_left _ _)
          (fun x y hx hy => hf3_inj x y (hx.trans_le hmax_le) (hy.trans_le hmax_le))
          harc_old hf.bound
          (fun hm => ⟨(hf.mark_eq hm).1, (hf3_old 3 (hf.mark_eq hm).1).trans (hf.mark_eq hm).2⟩)
          j i k (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) e1 e2 e3)
  | @dom N0 g0 a b c m ds hn_cap h32 _ hsub hm hnd_ds hds_ok hmark_ds hlt _ _ _ ihA ihB ihC =>
    intro f hf
    have ⟨htri_e, hds_e⟩ := hdom_of_land hsub hm
    have hT := isTriangle_of_adj
      (hf.arc a b h32.1 h32.2.1 htri_e.1)
      (hf.arc b c h32.2.1 h32.2.2 htri_e.2.1)
      (hf.arc c a h32.2.2 h32.1 htri_e.2.2)
    have ha_b := (hf.bound a b h32.1 h32.2.1 htri_e.1).1
    have hb_b := (hf.bound b c h32.2.1 h32.2.2 htri_e.2.1).1
    have hc_b := (hf.bound c a h32.2.2 h32.1 htri_e.2.2).1
    have hds_sub : ds.toFinset.image f ⊆ OneExcData.triDoms D (f a) (f b) (f c) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩
      have ok := hds_ok d (List.mem_toFinset.mp hd)
      have de := hds_e d (List.mem_toFinset.mp hd)
      have hd32 : d < 32 := by omega
      exact OneExcData.mem_triDoms.mpr
        ⟨hf.arc d a hd32 h32.1 de.1, hf.arc d b hd32 h32.2.1 de.2.1, hf.arc d c hd32 h32.2.2 de.2.2⟩
    have hds_card : (ds.toFinset.image f).card = ds.length := by
      rw [Finset.card_image_of_injOn (fun x hx y hy heq =>
        hf.inj x y (hds_ok x (List.mem_toFinset.mp hx)).1 (hds_ok y (List.mem_toFinset.mp hy)).1 heq),
        List.toFinset_card_of_nodup hnd_ds]
    have hex_z : ∃ z_D ∈ OneExcData.triDoms D (f a) (f b) (f c), z_D ∉ ds.toFinset.image f := by
      cases hm_b : marked with
      | false =>
        have hge2 := hmode hm_b (f a) (f b) (f c) hT
        rw [hm_b] at hlt; simp at hlt
        exact Finset.exists_mem_notMem_of_card_lt_card (by omega)
      | true =>
        have h3not := hmark_ds hm_b
        have ⟨h3lt, hf3w⟩ := hf.mark_eq hm_b
        have hw_not_img : w ∉ ds.toFinset.image f := by
          intro hwm; rcases Finset.mem_image.mp hwm with ⟨d, hd, hfd⟩
          have heq := hf.inj d 3 (hds_ok d (List.mem_toFinset.mp hd)).1 h3lt (hfd.trans hf3w.symm)
          exact h3not (heq ▸ List.mem_toFinset.mp hd)
        by_cases hw_dom : D.adj w (f a) ∧ D.adj w (f b) ∧ D.adj w (f c)
        · exact ⟨w, OneExcData.mem_triDoms.mpr hw_dom, hw_not_img⟩
        · have h1 := hD.dom_card_ge_of_not_dom_w hT hw_dom
          rw [hm_b] at hlt; simp only [Bool.true_and] at hlt
          have hneed : (if (Nat.beq a 3 || Nat.beq b 3 || Nat.beq c 3 ||
              Nat.blt 2 (countOutOutsideG g0 N0 3 a b c)) then 3 else 2) ≤
              (OneExcData.triDoms D (f a) (f b) (f c)).card := by
            split_ifs with hc1
            · split_ifs at h1 with hc2
              · exfalso
                simp only [Bool.or_eq_true] at hc1
                rcases hc1 with ((ha3 | hb3) | hc3) | hgt3
                · have := Nat.eq_of_beq_eq_true ha3; subst this; exact hc2.1 hf3w.symm
                · have := Nat.eq_of_beq_eq_true hb3; subst this; exact hc2.2.1 hf3w.symm
                · have := Nat.eq_of_beq_eq_true hc3; subst this; exact hc2.2.2.1 hf3w.symm
                · have hgt3' : 2 < countOutOutsideG g0 N0 3 a b c := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hgt3)
                  rw [countOutOutsideG_eq_card] at hgt3'
                  let S_out := (Finset.range N0).filter fun k =>
                    Nat.testBit g0 (3 * 32 + k) = true ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c
                  have hS_sub : S_out.image f ⊆ (Finset.univ.filter fun y => D.adj w y) \ {f a, f b, f c} := by
                    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
                    have ⟨hk_r, hbit, hka, hkb, hkc⟩ := Finset.mem_filter.mp hk
                    have hkN : k < N0 := Finset.mem_range.mp hk_r
                    have hk32 : k < 32 := by omega
                    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      hf3w ▸ hf.arc 3 k (by decide) hk32 hbit⟩, ?_⟩
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    rintro (heq | heq | heq)
                    · exact hka (hf.inj k a hkN ha_b heq)
                    · exact hkb (hf.inj k b hkN hb_b heq)
                    · exact hkc (hf.inj k c hkN hc_b heq)
                  have hS_card : (S_out.image f).card = S_out.card :=
                    Finset.card_image_of_injOn fun x hx y hy heq =>
                      hf.inj x y (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
                        (Finset.mem_range.mp (Finset.mem_filter.mp hy).1) heq
                  have hcnt := hS_card ▸ Finset.card_le_card hS_sub
                  have hsub_tot : ((Finset.univ.filter fun y => D.adj w y) \ {f a, f b, f c}).card +
                      (({f a, f b, f c} : Finset (Fin n)).filter fun y => D.adj w y).card = outDeg D w := by
                    have hdisj : Disjoint ((Finset.univ.filter fun y => D.adj w y) \ {f a, f b, f c})
                        (({f a, f b, f c} : Finset (Fin n)).filter fun y => D.adj w y) := by
                      rw [Finset.disjoint_left]; intro y h1 h2
                      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1
                    rw [← Finset.card_union_of_disjoint hdisj]; unfold outDeg; congr 1; ext y
                    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
                    tauto
                  rw [hD.hout_w, hc2.2.2.2] at hsub_tot
                  change 2 < S_out.card at hgt3'; omega
              · exact h1
            · split_ifs at h1 <;> omega
          exact Finset.exists_mem_notMem_of_card_lt_card (by omega)
    obtain ⟨z_D, hz_dom, hz_not_img⟩ := hex_z
    have hz_adj := OneExcData.mem_triDoms.mp hz_dom
    obtain ⟨z, m1, f1, hz_lt, hm1_ge, hm1_le, hz_f, hf1_z, hf1_eq, hf1_inj⟩ := extend_inj_one hf.inj z_D
    have hz_not_ds : z ∉ ds := fun hzm =>
      hz_not_img (Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr hzm,
        (hf1_eq z (hds_ok z hzm).1).symm.trans hf1_z⟩)
    have hza : z ≠ a := fun h => by
      have heq : z_D = f a := hf1_z.symm.trans ((congrArg f1 h).trans (hf1_eq a ha_b))
      exact D.loopless (f a) (heq ▸ hz_adj.1)
    have hzb : z ≠ b := fun h => by
      have heq : z_D = f b := hf1_z.symm.trans ((congrArg f1 h).trans (hf1_eq b hb_b))
      exact D.loopless (f b) (heq ▸ hz_adj.2.1)
    have hzc : z ≠ c := fun h => by
      have heq : z_D = f c := hf1_z.symm.trans ((congrArg f1 h).trans (hf1_eq c hc_b))
      exact D.loopless (f c) (heq ▸ hz_adj.2.2)
    have hmax1_le : max N0 (z + 1) ≤ m1 := by
      by_cases hm1_0 : m1 = N0
      · omega
      · have := hz_f (by omega); omega
    obtain ⟨u_D, p_D, hu_D, hp_a, hp_b, hp_c, hTwit⟩ := hD.exists_witness_triangle_of_dom_tri hT hz_adj
    obtain ⟨u, hu_abc, hf1_u⟩ : ∃ u, (u = a ∨ u = b ∨ u = c) ∧ f1 u = u_D := by
      rcases hu_D with rfl | rfl | rfl
      · exact ⟨a, Or.inl rfl, hf1_eq a ha_b⟩
      · exact ⟨b, Or.inr (Or.inl rfl), hf1_eq b hb_b⟩
      · exact ⟨c, Or.inr (Or.inr rfl), hf1_eq c hc_b⟩
    obtain ⟨p, m2, f2, hp_lt, hm2_ge, hm2_le, hp_f, hf2_p, hf2_eq, hf2_inj⟩ := extend_inj_one hf1_inj p_D
    have hf2_z : f2 z = z_D := (hf2_eq z hz_lt).trans hf1_z
    have hf2_u : f2 u = u_D := (hf2_eq u (by rcases hu_abc with rfl | rfl | rfl <;> omega)).trans hf1_u
    have hpz : p ≠ z := fun h => by
      have heq : p_D = z_D := hf2_p.symm.trans ((congrArg f2 h).trans hf2_z)
      exact D.loopless z_D (heq ▸ hTwit.2.2.2.2.2)
    have hpa : p ≠ a := fun h => hp_a (hf2_p.symm.trans (h ▸ (hf2_eq a (by omega)).trans (hf1_eq a ha_b)))
    have hpb : p ≠ b := fun h => hp_b (hf2_p.symm.trans (h ▸ (hf2_eq b (by omega)).trans (hf1_eq b hb_b)))
    have hpc : p ≠ c := fun h => hp_c (hf2_p.symm.trans (h ▸ (hf2_eq c (by omega)).trans (hf1_eq c hc_b)))
    have hmax2_le : max (max N0 (z + 1)) (p + 1) ≤ m2 := by
      by_cases hm2_0 : m2 = m1
      · omega
      · have := hp_f (by omega); omega
    have hz32 : z < 32 := by omega
    have hp32 : p < 32 := by omega
    have hN0_le2 : N0 ≤ max (max N0 (z + 1)) (p + 1) := le_trans (le_max_left _ _) (le_max_left _ _)
    have hz_lt2 : z < max (max N0 (z + 1)) (p + 1) := lt_of_lt_of_le (Nat.lt_succ_self z) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hp_lt2 : p < max (max N0 (z + 1)) (p + 1) := lt_of_lt_of_le (Nat.lt_succ_self p) (le_max_right _ _)
    have ha_m1 : a < m1 := ha_b.trans_le hm1_ge
    have hb_m1 : b < m1 := hb_b.trans_le hm1_ge
    have hc_m1 : c < m1 := hc_b.trans_le hm1_ge
    have hvalid2 : ValidInterG D w marked (max (max N0 (z + 1)) (p + 1))
        ((g0 ||| domArcsMask z a b c) ||| (arcBit u p ||| arcBit p z)) f2 := by
      refine ⟨fun x y hx hy => hf2_inj x y (hx.trans_le hmax2_le) (hy.trans_le hmax2_le),
        ?_, ?_,
        fun hm_b => ?_⟩
      · intro x y hx hy hxy
        simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at hxy
        rcases hxy with (h0 | hdom_b) | (huw_b | hwz_b)
        · have ⟨hxb, hyb⟩ := hf.bound x y hx hy h0
          rw [(hf2_eq x (hxb.trans_le hm1_ge)).trans (hf1_eq x hxb),
              (hf2_eq y (hyb.trans_le hm1_ge)).trans (hf1_eq y hyb)]
          exact hf.arc x y hx hy h0
        · simp only [domArcsMask, Nat.testBit_or, Bool.or_eq_true] at hdom_b
          rcases hdom_b with hda | hdb | hdc
          · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair h32.1 hy hda; rw [hx_eq, hy_eq]
            rw [hf2_z, (hf2_eq a ha_m1).trans (hf1_eq a ha_b)]; exact hz_adj.1
          · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair h32.2.1 hy hdb; rw [hx_eq, hy_eq]
            rw [hf2_z, (hf2_eq b hb_m1).trans (hf1_eq b hb_b)]; exact hz_adj.2.1
          · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair h32.2.2 hy hdc; rw [hx_eq, hy_eq]
            rw [hf2_z, (hf2_eq c hc_m1).trans (hf1_eq c hc_b)]; exact hz_adj.2.2
        · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair hp32 hy huw_b; rw [hx_eq, hy_eq]
          rw [hf2_u, hf2_p]; exact hTwit.2.2.2.2.1
        · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair hz32 hy hwz_b; rw [hx_eq, hy_eq]
          rw [hf2_p, hf2_z]; exact hTwit.2.2.2.2.2
      · intro x y hx hy hxy
        simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at hxy
        rcases hxy with (h0 | hdom_b) | (huw_b | hwz_b)
        · have ⟨hxb, hyb⟩ := hf.bound x y hx hy h0
          exact ⟨hxb.trans_le hN0_le2, hyb.trans_le hN0_le2⟩
        · simp only [domArcsMask, Nat.testBit_or, Bool.or_eq_true] at hdom_b
          rcases hdom_b with hda | hdb | hdc
          · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair h32.1 hy hda; rw [hx_eq, hy_eq]; exact ⟨hz_lt2, ha_b.trans_le hN0_le2⟩
          · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair h32.2.1 hy hdb; rw [hx_eq, hy_eq]; exact ⟨hz_lt2, hb_b.trans_le hN0_le2⟩
          · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair h32.2.2 hy hdc; rw [hx_eq, hy_eq]; exact ⟨hz_lt2, hc_b.trans_le hN0_le2⟩
        · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair hp32 hy huw_b; rw [hx_eq, hy_eq]
          refine ⟨?_, hp_lt2⟩
          rcases hu_abc with rfl | rfl | rfl
          · exact ha_b.trans_le hN0_le2
          · exact hb_b.trans_le hN0_le2
          · exact hc_b.trans_le hN0_le2
        · obtain ⟨hx_eq, hy_eq⟩ := testBit_arcBit_pair hz32 hy hwz_b; rw [hx_eq, hy_eq]; exact ⟨hp_lt2, hz_lt2⟩
      · obtain ⟨h3lt, hf3w⟩ := hf.mark_eq hm_b
        exact ⟨h3lt.trans_le hN0_le2,
          ((hf2_eq 3 (h3lt.trans_le hm1_ge)).trans (hf1_eq 3 h3lt)).trans hf3w⟩
    have hm1_le_max : m1 ≤ max N0 (z + 1) := by
      by_cases h : m1 = N0
      · exact h ▸ le_max_left _ _
      · have h1 : m1 = N0 + 1 := Nat.le_antisymm hm1_le (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hm1_ge (Ne.symm h)))
        rw [h1, hz_f h1]; exact le_max_right _ _
    have hz_ltN0 : z < N0 + 1 := hz_lt.trans_le hm1_le
    have hp_ltM1 : p < max N0 (z + 1) + 1 := hp_lt.trans_le (hm2_le.trans (Nat.succ_le_succ hm1_le_max))
    rcases hu_abc with rfl | rfl | rfl
    · exact ihA z hz_ltN0 hz_not_ds hza hzb hzc p hp_ltM1 hpz hpa hpb hpc f2 hvalid2
    · exact ihB z hz_ltN0 hz_not_ds hza hzb hzc p hp_ltM1 hpz hpa hpb hpc f2 hvalid2
    · exact ihC z hz_ltN0 hz_not_ds hza hzb hzc p hp_ltM1 hpz hpa hpb hpc f2 hvalid2

/-- **Part 1 Theorem:** In a one-exception counterexample whose triangles pairwise intersect
and contain at least one triangle, all triangles share a common vertex. -/
theorem exists_common_triangle_vertex {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (hD : OneExcData n D w)
    (htri : ∃ a b c : Fin n, IsTriangle D a b c)
    (hinter : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂}) :
    ∃ x : Fin n, ∀ a b c : Fin n, IsTriangle D a b c → x = a ∨ x = b ∨ x = c := by
  by_contra hno; push Not at hno
  by_cases hall2 : ∀ a b c : Fin n, IsTriangle D a b c → 2 ≤ (OneExcData.triDoms D a b c).card
  · obtain ⟨a0, b0, c0, hT0⟩ := htri
    let f : ℕ → Fin n := fun i => match i with | 0 => a0 | 1 => b0 | _ => c0
    have hg_eq : ∀ g_val : ℕ, g_val = triMask 0 1 2 → InterDead false 3 g_val → False := by
      intro g_val hg_e hdead
      refine InterDead.sound hD hinter (fun _ => hall2) hno hdead f ⟨?_, ?_, ?_, fun h => by cases h⟩
      · intro u v hu hv heq; interval_cases u <;> interval_cases v <;> simp [f] at heq ⊢
        · exact hT0.1 heq
        · exact hT0.2.2.1 heq.symm
        · exact hT0.1 heq.symm
        · exact hT0.2.1 heq
        · exact hT0.2.2.1 heq
        · exact hT0.2.1 heq.symm
      · intro u v hu hv huv
        unfold hasArc at huv; rw [hg_e] at huv
        simp only [triMask, Nat.testBit_or, Bool.or_eq_true] at huv
        rcases huv with h1 | h2 | h3
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair (by decide) hv h1; exact hT0.2.2.2.1
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair (by decide) hv h2; exact hT0.2.2.2.2.1
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair (by decide) hv h3; exact hT0.2.2.2.2.2
      · intro u v hu hv huv
        unfold hasArc at huv; rw [hg_e] at huv
        simp only [triMask, Nat.testBit_or, Bool.or_eq_true] at huv
        rcases huv with h1 | h2 | h3
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair (by decide) hv h1; decide
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair (by decide) hv h2; decide
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair (by decide) hv h3; decide
    exact hg_eq _ rfl iF_dead
  · push Not at hall2
    obtain ⟨a0, b0, c0, hT0, hlt2⟩ := hall2
    have hw_dom : D.adj w a0 ∧ D.adj w b0 ∧ D.adj w c0 := by
      by_contra hnot; have := hD.two_doms_of_not_dom_w hT0 hnot; omega
    obtain ⟨u_D, p_D, hu_D, hp_a, hp_b, hp_c, hTwit⟩ :=
      hD.exists_witness_triangle_of_dom_tri hT0 hw_dom
    obtain ⟨x0, x1, x2, hTx, hwx, hpx⟩ :
        ∃ x0 x1 x2 : Fin n, IsTriangle D x0 x1 x2 ∧
          (D.adj w x0 ∧ D.adj w x1 ∧ D.adj w x2) ∧
          (D.adj x0 p_D ∧ D.adj p_D w ∧ p_D ≠ x0 ∧ p_D ≠ x1 ∧ p_D ≠ x2) := by
      rcases hu_D with hu0 | hu1 | hu2
      · rw [hu0] at hTwit; exact ⟨a0, b0, c0, hT0, hw_dom, hTwit.2.2.2.2.1, hTwit.2.2.2.2.2, hp_a, hp_b, hp_c⟩
      · rw [hu1] at hTwit; exact ⟨b0, c0, a0, hT0.rot1, ⟨hw_dom.2.1, hw_dom.2.2, hw_dom.1⟩,
          hTwit.2.2.2.2.1, hTwit.2.2.2.2.2, hp_b, hp_c, hp_a⟩
      · rw [hu2] at hTwit; exact ⟨c0, a0, b0, hT0.rot2, ⟨hw_dom.2.2, hw_dom.1, hw_dom.2.1⟩,
          hTwit.2.2.2.2.1, hTwit.2.2.2.2.2, hp_c, hp_a, hp_b⟩
    let f : ℕ → Fin n := fun i => match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => w | _ => p_D
    have hw_ne0 : w ≠ x0 := fun h => D.loopless x0 (h ▸ hwx.1)
    have hw_ne1 : w ≠ x1 := fun h => D.loopless x1 (h ▸ hwx.2.1)
    have hw_ne2 : w ≠ x2 := fun h => D.loopless x2 (h ▸ hwx.2.2)
    have hp_new : p_D ≠ w := fun h => D.loopless w (h ▸ hpx.2.1)
    have hbit_cases : ∀ u v, u < 32 → v < 32 →
        Nat.testBit (triMask 0 1 2 ||| domArcsMask 3 0 1 2 ||| arcBit 0 4 ||| arcBit 4 3) (u * 32 + v) = true →
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 3 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2) ∨
        (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
      intro u v hu hv h
      simp only [triMask, domArcsMask, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with (((h1 | h2 | h3) | (h4 | h5 | h6)) | h7) | h8
      · exact Or.inl (testBit_arcBit_pair (by decide) hv h1)
      · exact Or.inr (Or.inl (testBit_arcBit_pair (by decide) hv h2))
      · exact Or.inr (Or.inr (Or.inl (testBit_arcBit_pair (by decide) hv h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (testBit_arcBit_pair (by decide) hv h4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (testBit_arcBit_pair (by decide) hv h5)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (testBit_arcBit_pair (by decide) hv h6))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (testBit_arcBit_pair (by decide) hv h7)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (testBit_arcBit_pair (by decide) hv h8)))))))
    have hg_eq : ∀ g_val : ℕ,
        g_val = (triMask 0 1 2 ||| domArcsMask 3 0 1 2 ||| arcBit 0 4 ||| arcBit 4 3) →
        InterDead true 5 g_val → False := by
      intro g_val hg_e hdead
      refine InterDead.sound hD hinter (fun h => by cases h) hno hdead f ⟨?_, ?_, ?_, fun _ => ⟨by decide, rfl⟩⟩
      · intro u v hu hv heq; interval_cases u <;> interval_cases v <;> simp [f] at heq ⊢
        all_goals first
          | exact absurd heq hTx.1 | exact absurd heq.symm hTx.1
          | exact absurd heq hTx.2.1 | exact absurd heq.symm hTx.2.1
          | exact absurd heq hTx.2.2.1 | exact absurd heq.symm hTx.2.2.1
          | exact absurd heq hw_ne0 | exact absurd heq.symm hw_ne0
          | exact absurd heq hw_ne1 | exact absurd heq.symm hw_ne1
          | exact absurd heq hw_ne2 | exact absurd heq.symm hw_ne2
          | exact absurd heq hpx.2.2.1 | exact absurd heq.symm hpx.2.2.1
          | exact absurd heq hpx.2.2.2.1 | exact absurd heq.symm hpx.2.2.2.1
          | exact absurd heq hpx.2.2.2.2 | exact absurd heq.symm hpx.2.2.2.2
          | exact absurd heq hp_new | exact absurd heq.symm hp_new
      · intro u v hu hv huv
        unfold hasArc at huv; rw [hg_e] at huv
        rcases hbit_cases u v hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hTx.2.2.2.1
        · exact hTx.2.2.2.2.1
        · exact hTx.2.2.2.2.2
        · exact hwx.1
        · exact hwx.2.1
        · exact hwx.2.2
        · exact hpx.1
        · exact hpx.2.1
      · intro u v hu hv huv
        unfold hasArc at huv; rw [hg_e] at huv
        rcases hbit_cases u v hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact hg_eq _ rfl iT_dead

end Part1

/-! ## Section 4: Subpart 2A — Label-Dominator Graph `G` & `no_disjoint_pair_in_Z` -/

section LabelGraph

structure CenterCtx (n : ℕ) (D : Digraph (Fin n)) (w x : Fin n) where
  hD : OneExcData n D w
  htri : ∃ a b c : Fin n, IsTriangle D a b c
  hcommon : ∀ a b c : Fin n, IsTriangle D a b c → x = a ∨ x = b ∨ x = c
  lbl : Fin n → Fin n
  A : Finset (Fin n)
  Z : Finset (Fin n)
  hA_eq : A = outNeighbors D x
  hZ_def : ∀ b : Fin n, b ∈ Z ↔ ∃ p q r : Fin n, IsTriangle D p q r ∧ D.adj b p ∧ D.adj b q ∧ D.adj b r
  hlbl_mem : ∀ b ∈ Z, lbl b ∈ A
  hlbl_adj : ∀ b ∈ Z, D.adj (lbl b) b

namespace CenterCtx

/-- Construct `CenterCtx` from a common vertex `x` of all triangles. -/
noncomputable def mkOfCommon {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n}
    (hD : OneExcData n D w)
    (htri : ∃ a b c : Fin n, IsTriangle D a b c)
    (hcommon : ∀ a b c : Fin n, IsTriangle D a b c → x = a ∨ x = b ∨ x = c) :
    CenterCtx n D w x :=
  let A := outNeighbors D x
  let Z := Finset.univ.filter fun b =>
    ∃ p q r : Fin n, IsTriangle D p q r ∧ D.adj b p ∧ D.adj b q ∧ D.adj b r
  have hex_lbl : ∀ b : Fin n, b ∈ Z → ∃ a ∈ A, D.adj a b := by
    intro b hb
    obtain ⟨p, q, r, hT, hbp, hbq, hbr⟩ := (Finset.mem_filter.mp hb).2
    obtain ⟨u, s, _, _, _, _, hTb⟩ := hD.exists_witness_triangle_of_dom_tri hT ⟨hbp, hbq, hbr⟩
    have hx_in : x = b ∨ x = u ∨ x = s := hcommon b u s hTb
    have hx_ne_b : x ≠ b := by
      rcases hcommon p q r hT with rfl | rfl | rfl
      · exact fun heq => D.loopless b (heq ▸ hbp)
      · exact fun heq => D.loopless b (heq ▸ hbq)
      · exact fun heq => D.loopless b (heq ▸ hbr)
    rcases hx_in with hxb | rfl | rfl
    · exact (hx_ne_b hxb).elim
    · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTb.2.2.2.2.1⟩, hTb.2.2.2.2.2⟩
    · exfalso
      have hbx : D.adj b x := by rcases hcommon p q r hT with rfl | rfl | rfl <;> assumption
      exact hD.hori b x hbx hTb.2.2.2.2.2
  { hD := hD
    htri := htri
    hcommon := hcommon
    A := A
    Z := Z
    hA_eq := rfl
    hZ_def := fun b => by simp [Z]
    lbl := fun b => if hb : b ∈ Z then Classical.choose (hex_lbl b hb) else x
    hlbl_mem := fun b hb => by simp [hb]; exact (Classical.choose_spec (hex_lbl b hb)).1
    hlbl_adj := fun b hb => by simp [hb]; exact (Classical.choose_spec (hex_lbl b hb)).2 }

lemma mem_A_iff {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) {a : Fin n} :
    a ∈ C.A ↔ D.adj x a := by
  rw [C.hA_eq]; simp [outNeighbors]

lemma card_A_le_five {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) :
    C.A.card ≤ 5 := by
  rw [C.hA_eq]; exact C.hD.outDeg_le_five x

lemma Z_nonempty {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) :
    C.Z.Nonempty := by
  obtain ⟨a, b, c, hT⟩ := C.htri
  obtain ⟨p, hp⟩ := C.hD.triDoms_nonempty hT
  have hp' := OneExcData.mem_triDoms.mp hp
  exact ⟨p, (C.hZ_def p).mpr ⟨a, b, c, hT, hp'.1, hp'.2.1, hp'.2.2⟩⟩

lemma adj_x_of_mem_Z {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {b : Fin n} (hb : b ∈ C.Z) : D.adj b x := by
  obtain ⟨p, q, r, hT, hbp, hbq, hbr⟩ := (C.hZ_def b).mp hb
  rcases C.hcommon p q r hT with rfl | rfl | rfl <;> assumption

lemma x_not_mem_A {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) :
    x ∉ C.A := fun hx => D.loopless x (C.mem_A_iff.mp hx)

lemma x_not_mem_Z {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) :
    x ∉ C.Z := fun hx => D.loopless x (C.adj_x_of_mem_Z hx)

lemma disj_A_Z {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) :
    Disjoint C.A C.Z := by
  rw [Finset.disjoint_left]; intro v hvA hvZ
  exact C.hD.hori x v (C.mem_A_iff.mp hvA) (C.adj_x_of_mem_Z hvZ)

lemma tri_of_mem_Z {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {b : Fin n} (hb : b ∈ C.Z) : IsTriangle D x (C.lbl b) b :=
  isTriangle_of_adj (C.mem_A_iff.mp (C.hlbl_mem b hb)) (C.hlbl_adj b hb) (C.adj_x_of_mem_Z hb)

lemma dom_mem_Z {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {b u : Fin n} (hb : b ∈ C.Z) (huc : D.adj u (C.lbl b)) (hub : D.adj u b) (hux : D.adj u x) :
    u ∈ C.Z :=
  (C.hZ_def u).mpr ⟨x, C.lbl b, b, C.tri_of_mem_Z hb, hux, huc, hub⟩

/-- The label-dominator graph `G` on `A ∪ Z` (a subdigraph of `D - x`). -/
def G {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x) : Digraph (Fin n) where
  adj u v :=
    (v ∈ C.Z ∧ u = C.lbl v) ∨
    (u ∈ C.Z ∧ ∃ b ∈ C.Z, D.adj u (C.lbl b) ∧ D.adj u b ∧ (v = b ∨ v = C.lbl b))
  loopless u hu := by
    rcases hu with ⟨hv, heq⟩ | ⟨_, b, _, huc, hub, hv_eq | hv_eq⟩
    · have h := C.hlbl_adj u hv; rw [← heq] at h; exact D.loopless u h
    · exact D.loopless u (hv_eq ▸ hub)
    · exact D.loopless u (hv_eq ▸ huc)

lemma G_adj_D {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {u v : Fin n} (h : C.G.adj u v) : D.adj u v := by
  rcases h with ⟨hv, rfl⟩ | ⟨_, b, _, huc, hub, rfl | rfl⟩
  · exact C.hlbl_adj v hv
  · exact hub
  · exact huc

lemma G_adj_mem {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {u v : Fin n} (h : C.G.adj u v) : u ∈ C.A ∪ C.Z ∧ v ∈ C.A ∪ C.Z := by
  rcases h with ⟨hv, rfl⟩ | ⟨hu, b, hb, _, _, rfl | rfl⟩
  · exact ⟨Finset.mem_union_left _ (C.hlbl_mem v hv), Finset.mem_union_right _ hv⟩
  · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_right _ hb⟩
  · exact ⟨Finset.mem_union_right _ hu, Finset.mem_union_left _ (C.hlbl_mem b hb)⟩

lemma G_adj_ZZ_iff {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {u b : Fin n} (hu : u ∈ C.Z) (hb : b ∈ C.Z) :
    C.G.adj u b ↔ D.adj u (C.lbl b) ∧ D.adj u b := by
  constructor
  · intro h
    rcases h with ⟨_, heq⟩ | ⟨_, b', hb', huc, hub, rfl | rfl⟩
    · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ C.hlbl_mem b hb) hu).elim
    · exact ⟨huc, hub⟩
    · exact (Finset.disjoint_left.mp C.disj_A_Z (C.hlbl_mem b' hb') hb).elim
  · intro ⟨huc, hub⟩
    exact Or.inr ⟨hu, b, hb, huc, hub, Or.inl rfl⟩

lemma G_adj_ZZ_lbl {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {u b : Fin n} (hu : u ∈ C.Z) (hb : b ∈ C.Z) (hub : C.G.adj u b) :
    C.G.adj u (C.lbl b) := by
  have ⟨h1, h2⟩ := (C.G_adj_ZZ_iff hu hb).mp hub
  exact Or.inr ⟨hu, b, hb, h1, h2, Or.inr rfl⟩

lemma G_adj_AZ_eq {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {a b : Fin n} (ha : a ∈ C.A) (_hb : b ∈ C.Z) (h : C.G.adj a b) : a = C.lbl b := by
  rcases h with ⟨_, rfl⟩ | ⟨haZ, _⟩
  · rfl
  · exact (Finset.disjoint_left.mp C.disj_A_Z ha haZ).elim

lemma G_adj_Z_dom {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {u v : Fin n} (hu : u ∈ C.Z) (h : C.G.adj u v) :
    ∃ b ∈ C.Z, D.adj u (C.lbl b) ∧ D.adj u b ∧ (v = b ∨ v = C.lbl b) := by
  rcases h with ⟨hv, heq⟩ | ⟨_, b, hb, huc, hub, hv⟩
  · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ C.hlbl_mem v hv) hu).elim
  · exact ⟨b, hb, huc, hub, hv⟩

lemma G_inZ_eq_triDoms {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {b : Fin n} (hb : b ∈ C.Z) :
    (C.Z.filter fun u => C.G.adj u b) = OneExcData.triDoms D x (C.lbl b) b := by
  ext u
  simp only [Finset.mem_filter, OneExcData.mem_triDoms]
  constructor
  · intro ⟨huZ, hub⟩
    have ⟨huc, hub'⟩ := (C.G_adj_ZZ_iff huZ hb).mp hub
    exact ⟨C.adj_x_of_mem_Z huZ, huc, hub'⟩
  · intro ⟨hux, huc, hub'⟩
    have huZ := C.dom_mem_Z hb huc hub' hux
    exact ⟨huZ, (C.G_adj_ZZ_iff huZ hb).mpr ⟨huc, hub'⟩⟩

lemma G_outDeg_A_le_five {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    (a : Fin n) : outDeg C.G a ≤ 5 := by
  have hsub : (Finset.univ.filter fun v => C.G.adj a v) ⊆ Finset.univ.filter fun v => D.adj a v :=
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.G_adj_D (Finset.mem_filter.mp hv).2⟩
  exact (Finset.card_le_card hsub).trans (C.hD.outDeg_le_five a)

lemma G_outDeg_Z_le_four {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {u : Fin n} (hu : u ∈ C.Z) : outDeg C.G u ≤ 4 := by
  have hsub : (Finset.univ.filter fun v => C.G.adj u v) ⊆
      (Finset.univ.filter fun v => D.adj u v).erase x := by
    intro v hv
    have huv := (Finset.mem_filter.mp hv).2
    refine Finset.mem_erase.mpr ⟨fun hvx => ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.G_adj_D huv⟩⟩
    have hvAZ := (C.G_adj_mem huv).2
    rw [hvx] at hvAZ
    rcases Finset.mem_union.mp hvAZ with hA | hZ
    · exact C.x_not_mem_A hA
    · exact C.x_not_mem_Z hZ
  have hx_mem : x ∈ Finset.univ.filter fun v => D.adj u v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.adj_x_of_mem_Z hu⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx_mem] at hc
  have h5 := C.hD.outDeg_le_five u
  change outDeg C.G u ≤ outDeg D u - 1 at hc
  omega

lemma G_outDeg_w_le_three {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    (hw : w ∈ C.Z) : outDeg C.G w ≤ 3 := by
  have hsub : (Finset.univ.filter fun v => C.G.adj w v) ⊆
      (Finset.univ.filter fun v => D.adj w v).erase x := by
    intro v hv
    have huv := (Finset.mem_filter.mp hv).2
    refine Finset.mem_erase.mpr ⟨fun hvx => ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.G_adj_D huv⟩⟩
    have hvAZ := (C.G_adj_mem huv).2
    rw [hvx] at hvAZ
    rcases Finset.mem_union.mp hvAZ with hA | hZ
    · exact C.x_not_mem_A hA
    · exact C.x_not_mem_Z hZ
  have hx_mem : x ∈ Finset.univ.filter fun v => D.adj w v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.adj_x_of_mem_Z hw⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx_mem] at hc
  change outDeg C.G w ≤ outDeg D w - 1 at hc
  rw [C.hD.hout_w] at hc; omega

lemma G_cycle_lift {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {c : List (Fin n)} (hc : BT.IsDirCycle C.G c) :
    BT.IsDirCycle D c ∧ ∀ v ∈ c, v ∈ C.A ∪ C.Z := by
  have hwalk : ∀ l : List (Fin n), IsDirWalk C.G l → IsDirWalk D l := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons a t ih => cases t with
      | nil => intro _; trivial
      | cons b rest => intro hw; exact ⟨C.G_adj_D hw.1, ih hw.2⟩
  refine ⟨⟨hc.1, hc.2.1, hwalk c hc.2.2.1, C.G_adj_D hc.2.2.2⟩, fun v hv => ?_⟩
  rcases hc with ⟨hne, _, hw, hcl⟩
  match c with
  | [a] => exact (by simp at hv; subst hv; exact (C.G_adj_mem hcl).1)
  | a :: b :: rest =>
    cases List.mem_cons.mp hv with
    | inl h => subst h; exact (C.G_adj_mem hw.1).1
    | inr hv' =>
      have hmem_walk : ∀ (p : Fin n) (q : List (Fin n)), IsDirWalk C.G (p :: q) →
          ∀ y ∈ q, y ∈ C.A ∪ C.Z := by
        intro p q; induction q generalizing p with
        | nil => intro _ _ hy; cases hy
        | cons r rs ih =>
          intro hww y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact (C.G_adj_mem hww.1).2
          · exact ih r hww.2 y hy'
      exact hmem_walk a (b :: rest) hw v hv'

lemma G_cycle_x_not_mem {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {c : List (Fin n)} (hc : BT.IsDirCycle C.G c) : x ∉ c := by
  intro hx
  rcases Finset.mem_union.mp ((C.G_cycle_lift hc).2 x hx) with hA | hZ
  · exact C.x_not_mem_A hA
  · exact C.x_not_mem_Z hZ

/-- `G` has girth at least `4` (no digons by orientation, no triangles by common vertex `x`). -/
lemma G_girth_ge_four {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {c : List (Fin n)} (hc : BT.IsDirCycle C.G c) : 4 ≤ c.length := by
  have ⟨hcD, _⟩ := C.G_cycle_lift hc
  have h3 := oriented_dicycle_length_ge_three C.hD.hori hcD
  by_contra hlt
  have hlen3 : c.length = 3 := by omega
  match c, hlen3 with
  | [a, b, d], _ =>
    rcases hcD with ⟨_, hnd, hw, hcl⟩
    simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.head_cons] at hw hcl
    have hT := isTriangle_of_adj hw.1 hw.2.1 hcl
    have hx_not := C.G_cycle_x_not_mem hc
    rcases C.hcommon a b d hT with rfl | rfl | rfl <;> simp at hx_not

/-- **Equation (2):** For any two vertex-disjoint directed cycles `c₁, c₂` in `G` and any
`b ∈ Z`, at least one of `b, lbl b` lies in `c₁ ∪ c₂`. -/
lemma pair_covers_Z_or_label {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {c₁ c₂ : List (Fin n)} (hc₁ : BT.IsDirCycle C.G c₁) (hc₂ : BT.IsDirCycle C.G c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂) {b : Fin n} (hb : b ∈ C.Z) :
    b ∈ c₁ ∨ b ∈ c₂ ∨ C.lbl b ∈ c₁ ∨ C.lbl b ∈ c₂ := by
  by_contra hno; push Not at hno
  obtain ⟨hb1, hb2, hc1, hc2⟩ := hno
  have hT := C.tri_of_mem_Z hb
  have hx1 := C.G_cycle_x_not_mem hc₁
  have hx2 := C.G_cycle_x_not_mem hc₂
  exact C.hD.hno3 (hasKDisjointDirCycles_three_of_triple
    hT.isDirCycle (C.G_cycle_lift hc₁).1 (C.G_cycle_lift hc₂).1
    (fun v hv1 hv2 => by simp at hv1; rcases hv1 with rfl | rfl | rfl <;> contradiction)
    (fun v hv1 hv2 => by simp at hv1; rcases hv1 with rfl | rfl | rfl <;> contradiction)
    hdisj)

/-- Helper: cyclic indexing on a directed cycle `c` of length `k ≥ 2`. -/
private lemma dirCycle_step_adj {V : Type*} {G : Digraph V} {c : List V}
    (hc : BT.IsDirCycle G c) (i : ℕ) (hi : i < c.length) :
    G.adj (c.get ⟨i, hi⟩) (c.get ⟨(i + 1) % c.length, Nat.mod_lt _ (by omega)⟩) := by
  rcases hc with ⟨hne, _, hw, hcl⟩
  have hwalk_get : ∀ (l : List V), IsDirWalk G l →
      ∀ j (hj : j + 1 < l.length), G.adj (l.get ⟨j, by omega⟩) (l.get ⟨j + 1, hj⟩) := by
    intro l; induction l with
    | nil => intro _ _ hj; simp at hj
    | cons a t ih =>
      cases t with
      | nil => intro _ _ hj; simp at hj
      | cons b rest =>
        intro hww j hj
        cases j with
        | zero => exact hww.1
        | succ j' => exact ih hww.2 j' (by simpa using hj)
  by_cases hlast : i + 1 < c.length
  · have hmod : (i + 1) % c.length = i + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    exact hwalk_get c hw i hlast
  · have heq : i + 1 = c.length := by omega
    have hmod : (i + 1) % c.length = 0 := by rw [heq, Nat.mod_self]
    simp only [hmod]
    have hgetLast : c.get ⟨i, hi⟩ = c.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1; ext; dsimp; omega
    have hhead : c.get ⟨0, by omega⟩ = c.head hne := by
      rw [List.head_eq_getElem]; rfl
    change G.adj (c.get ⟨i, hi⟩) (c.get ⟨0, by omega⟩)
    rw [hgetLast, hhead]; exact hcl

/-- Helper: build a directed cycle from `Q₁[i .. j-1]` followed by `lbl (Q₁[i])` when
`lbl (Q₁[i]) = lbl (Q₁[j])` and `3 ≤ dist < k - 2`. -/
private lemma subcycle_of_repeated_lbl {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n}
    (C : CenterCtx n D w x) {c : List (Fin n)}
    (hc : BT.IsDirCycle C.G c) (hcZ : ∀ v ∈ c, v ∈ C.Z)
    {i d : ℕ} (hi : i < c.length) (hd3 : 3 ≤ d) (hdk : d + 1 < c.length)
    (hlbl : C.lbl (c.get ⟨i, hi⟩) = C.lbl (c.get ⟨(i + d) % c.length, Nat.mod_lt _ (by omega)⟩)) :
    let seg := (List.range d).map fun t => c.get ⟨(i + t) % c.length, Nat.mod_lt _ (by omega)⟩
    let a := C.lbl (c.get ⟨i, hi⟩)
    BT.IsDirCycle C.G (seg ++ [a]) := by
  intro seg a
  have hpos : 0 < c.length := by omega
  let idx : ℕ → Fin c.length := fun t => ⟨(i + t) % c.length, Nat.mod_lt _ hpos⟩
  have hseg_eq : seg = (List.range d).map (fun t => c.get (idx t)) := rfl
  have hidx_inj : ∀ t1 t2, t1 < d → t2 < d → (i + t1) % c.length = (i + t2) % c.length → t1 = t2 := by
    intro t1 t2 h1 h2 heq
    have hlt1 : (i + t1) < c.length ∨ (i + t1) ≥ c.length := lt_or_ge _ _
    have hlt2 : (i + t2) < c.length ∨ (i + t2) ≥ c.length := lt_or_ge _ _
    rcases hlt1 with h1' | h1' <;> rcases hlt2 with h2' | h2'
    · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at heq; omega
    · have := Nat.mod_eq_sub_mod h2'
      rw [Nat.mod_eq_of_lt h1', this, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · have := Nat.mod_eq_sub_mod h1'
      rw [this, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2'] at heq; omega
    · have m1 := Nat.mod_eq_sub_mod h1'
      have m2 := Nat.mod_eq_sub_mod h2'
      rw [m1, m2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hseg_nd : seg.Nodup := by
    rw [hseg_eq, List.nodup_map_iff_inj_on List.nodup_range]
    intro t1 ht1 t2 ht2 heq
    have h1 := List.mem_range.mp ht1
    have h2 := List.mem_range.mp ht2
    have hfin := (List.nodup_iff_injective_get.mp hc.2.1) heq
    exact hidx_inj t1 t2 h1 h2 (congrArg Fin.val hfin)
  have ha_A : a ∈ C.A := C.hlbl_mem _ (hcZ _ (List.get_mem c ⟨i, hi⟩))
  have ha_not_seg : a ∉ seg := by
    intro hm
    rcases List.mem_map.mp hm with ⟨t, _, heq⟩
    exact Finset.disjoint_left.mp C.disj_A_Z ha_A (heq ▸ hcZ _ (List.get_mem c (idx t)))
  have hnd : (seg ++ [a]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hseg_nd, List.nodup_singleton a, fun v hv1 w hw => by
      rw [List.mem_singleton] at hw; subst hw; exact fun h => ha_not_seg (h ▸ hv1)⟩
  have hne : seg ++ [a] ≠ [] := by simp
  refine ⟨hne, hnd, ?_, ?_⟩
  · -- Build walk directly using `start + hlen = d`!
    have hw_tail : ∀ (start : ℕ) (hlen : ℕ), start + hlen = d → hlen ≥ 1 →
        IsDirWalk C.G (((List.range hlen).map fun t => c.get (idx (start + t))) ++ [a]) := by
      intro start hlen
      induction hlen generalizing start with
      | zero => intro _ h1; omega
      | succ hlen ih =>
        intro hsum _
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
        cases hlen with
        | zero =>
          simp only [List.range_zero, List.map_nil, List.nil_append, IsDirWalk, and_true]
          have hstep : C.G.adj (c.get (idx start)) (c.get (idx (start + 1))) := by
            have hh := dirCycle_step_adj hc (idx start).1 (idx start).2
            have heq_idx : ((idx start).1 + 1) % c.length = (idx (start + 1)).1 := by
              change ((i + start) % c.length + 1) % c.length = (i + (start + 1)) % c.length
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            convert hh using 2; exact Fin.ext heq_idx.symm
          have hlast_eq : idx (start + 1) = ⟨(i + d) % c.length, Nat.mod_lt _ hpos⟩ :=
            Fin.ext (by change (i + (start + 1)) % c.length = (i + d) % c.length; congr 1; omega)
          have hadj_l := C.G_adj_ZZ_lbl (hcZ _ (List.get_mem c (idx start)))
            (hcZ _ (List.get_mem c (idx (start + 1)))) hstep
          rw [hlast_eq, ← hlbl] at hadj_l
          exact hadj_l
        | succ m =>
          have hrest := ih (start + 1) (by omega) (by omega)
          simp only [Nat.add_zero]
          have hrew : ((List.range (m + 1)).map ((fun t => c.get (idx (start + t))) ∘ Nat.succ)) =
              ((List.range (m + 1)).map fun t => c.get (idx (start + 1 + t))) := by
            congr 1; funext t; dsimp [Function.comp]
            exact congrArg c.get (Fin.ext (by change (i + (start + (t + 1))) % c.length = (i + (start + 1 + t)) % c.length; congr 1; omega))
          rw [hrew]
          have hhd_eq : ((List.range (m + 1)).map fun t => c.get (idx (start + 1 + t))) ++ [a] =
              c.get (idx (start + 1)) ::
                (((List.range m).map fun t => c.get (idx (start + 1 + 1 + t))) ++ [a]) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
            simp only [Nat.add_zero]; congr 2; apply List.map_congr_left; intro t _; dsimp [Function.comp]
            exact congrArg c.get (Fin.ext (by change (i + (start + 1 + (t + 1))) % c.length = (i + (start + 1 + 1 + t)) % c.length; congr 1; omega))
          rw [hhd_eq] at hrest ⊢
          refine ⟨?_, hrest⟩
          have hh := dirCycle_step_adj hc (idx start).1 (idx start).2
          have heq_idx : ((idx start).1 + 1) % c.length = (idx (start + 1)).1 := by
            change ((i + start) % c.length + 1) % c.length = (i + (start + 1)) % c.length
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          convert hh using 2; exact Fin.ext heq_idx.symm
    have := hw_tail 0 d (by omega) (by omega)
    simpa [hseg_eq] using this
  · have hlast : (seg ++ [a]).getLast hne = a := by simp
    have hhead : (seg ++ [a]).head hne = c.get ⟨i, hi⟩ := by
      have hdpos : 0 < d := by omega
      have hseg_ne : seg ≠ [] := by simp [seg]; omega
      rw [List.head_append_of_ne_nil hseg_ne]
      simp [seg, List.head_eq_getElem, Nat.mod_eq_of_lt hi]
    rw [hlast, hhead]
    exact Or.inl ⟨hcZ _ (List.get_mem c ⟨i, hi⟩), rfl⟩

/-- **Subpart 2A Theorem (`no_disjoint_pair_in_Z`):**
The label-dominator graph `G` contains NO two vertex-disjoint directed cycles wholly inside `Z`. -/
theorem no_disjoint_pair_in_Z {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n} (C : CenterCtx n D w x)
    {c₁ c₂ : List (Fin n)} (hc₁ : BT.IsDirCycle C.G c₁) (hc₂ : BT.IsDirCycle C.G c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂)
    (hZ₁ : ∀ v ∈ c₁, v ∈ C.Z) (hZ₂ : ∀ v ∈ c₂, v ∈ C.Z) : False := by
  -- Step 1: Shorten both cycles to induced directed cycles `Q₁, Q₂` in `G` (still inside `Z`).
  obtain ⟨Q₁, hQ₁_ind, hQ₁_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₁
  obtain ⟨Q₂, hQ₂_ind, hQ₂_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc₂
  have hQ₁Z : ∀ v ∈ Q₁, v ∈ C.Z := fun v hv => hZ₁ v (hQ₁_sub v hv)
  have hQ₂Z : ∀ v ∈ Q₂, v ∈ C.Z := fun v hv => hZ₂ v (hQ₂_sub v hv)
  have hQ_disj : ∀ v, v ∈ Q₁ → v ∉ Q₂ := fun v hv1 hv2 => hdisj v (hQ₁_sub v hv1) (hQ₂_sub v hv2)
  have hQ₁_ge4 := C.G_girth_ge_four hQ₁_ind.1
  have hQ₂_ge4 := C.G_girth_ge_four hQ₂_ind.1
  -- Step 2: `Z = Q₁.toFinset ∪ Q₂.toFinset` by equation (2).
  have hZ_cover : ∀ b ∈ C.Z, b ∈ Q₁ ∨ b ∈ Q₂ := by
    intro b hb
    rcases C.pair_covers_Z_or_label hQ₁_ind.1 hQ₂_ind.1 hQ_disj hb with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (Finset.disjoint_left.mp C.disj_A_Z (C.hlbl_mem b hb) (hQ₁Z _ h)).elim
    · exact (Finset.disjoint_left.mp C.disj_A_Z (C.hlbl_mem b hb) (hQ₂Z _ h)).elim
  have hZ_eq : C.Z = Q₁.toFinset ∪ Q₂.toFinset := by
    ext b; simp only [Finset.mem_union, List.mem_toFinset]
    exact ⟨hZ_cover b, fun h => h.elim (hQ₁Z b) (hQ₂Z b)⟩
  have hZ_card : C.Z.card = Q₁.length + Q₂.length := by
    rw [hZ_eq, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h1 h2 =>
      hQ_disj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)),
      List.toFinset_card_of_nodup hQ₁_ind.1.2.1, List.toFinset_card_of_nodup hQ₂_ind.1.2.1]
  -- Step 3: `C.lbl` is injective on any cycle `Q` of a disjoint pair `(Q, R)` wholly in `Z`.
  have hlbl_inj : ∀ {Q R : List (Fin n)},
      BT.IsDirCycle C.G Q → BT.IsDirCycle C.G R →
      (∀ v, v ∈ Q → v ∉ R) → (∀ v ∈ Q, v ∈ C.Z) → (∀ v ∈ R, v ∈ C.Z) →
      Set.InjOn C.lbl {v | v ∈ Q} := by
    intro Q R hQ hR hQR hQZ hRZ u hu v hv huv
    have hQk4 := C.G_girth_ge_four hQ
    obtain ⟨iu, hiu⟩ := List.mem_iff_get.mp hu
    obtain ⟨iv, hiv⟩ := List.mem_iff_get.mp hv
    subst hiu; subst hiv
    by_contra hne_uv
    have hne_idx : iu.1 ≠ iv.1 := fun h => hne_uv (congrArg Q.get (Fin.ext h))
    -- Pick the shorter cyclic gap between `iu` and `iv`!
    obtain ⟨i, d, hi, hd_pos, h2d_le, hlbl_eq⟩ :
        ∃ i d : ℕ, ∃ hi : i < Q.length, 0 < d ∧ 2 * d ≤ Q.length ∧
          C.lbl (Q.get ⟨i, hi⟩) = C.lbl (Q.get ⟨(i + d) % Q.length, Nat.mod_lt _ (by omega)⟩) := by
      by_cases hlt : iu.1 < iv.1
      · by_cases hhalf : 2 * (iv.1 - iu.1) ≤ Q.length
        · refine ⟨iu.1, iv.1 - iu.1, iu.2, by omega, hhalf, ?_⟩
          have heq : (iu.1 + (iv.1 - iu.1)) % Q.length = iv.1 := by
            rw [Nat.add_sub_cancel' hlt.le, Nat.mod_eq_of_lt iv.2]
          simpa [heq] using huv
        · refine ⟨iv.1, Q.length - (iv.1 - iu.1), iv.2, by omega, by omega, ?_⟩
          have heq : (iv.1 + (Q.length - (iv.1 - iu.1))) % Q.length = iu.1 := by
            have : iv.1 + (Q.length - (iv.1 - iu.1)) = iu.1 + Q.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt iu.2]
          simpa [heq] using huv.symm
      · have hgt : iv.1 < iu.1 := by omega
        by_cases hhalf : 2 * (iu.1 - iv.1) ≤ Q.length
        · refine ⟨iv.1, iu.1 - iv.1, iv.2, by omega, hhalf, ?_⟩
          have heq : (iv.1 + (iu.1 - iv.1)) % Q.length = iu.1 := by
            rw [Nat.add_sub_cancel' hgt.le, Nat.mod_eq_of_lt iu.2]
          simpa [heq] using huv.symm
        · refine ⟨iu.1, Q.length - (iu.1 - iv.1), iu.2, by omega, by omega, ?_⟩
          have heq : (iu.1 + (Q.length - (iu.1 - iv.1))) % Q.length = iv.1 := by
            have : iu.1 + (Q.length - (iu.1 - iv.1)) = iv.1 + Q.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt iv.2]
          simpa [heq] using huv
    -- Exclude `d = 1` (digon) and `d = 2` (triangle)
    have hstep_adj : ∀ t, C.G.adj (Q.get ⟨(i + t) % Q.length, Nat.mod_lt _ (by omega)⟩)
        (Q.get ⟨(i + t + 1) % Q.length, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      have hh := dirCycle_step_adj hQ ((i + t) % Q.length) (Nat.mod_lt _ (by omega))
      have heq_idx : ((i + t) % Q.length + 1) % Q.length = (i + t + 1) % Q.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      convert hh using 2; exact Fin.ext heq_idx.symm
    have hd_ne1 : d ≠ 1 := by
      intro hd1; subst hd1
      have h0 : C.G.adj (Q.get ⟨i, hi⟩) (Q.get ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩) := by
        convert hstep_adj 0 using 2; exact Fin.ext (by change i = (i + 0) % Q.length; rw [Nat.add_zero, Nat.mod_eq_of_lt hi])
      have hlbl_a := C.G_adj_ZZ_lbl (hQZ _ (List.get_mem Q ⟨i, hi⟩))
        (hQZ _ (List.get_mem Q ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩)) h0
      rw [← hlbl_eq] at hlbl_a
      exact C.hD.hori _ _ (C.hlbl_adj _ (hQZ _ (List.get_mem Q ⟨i, hi⟩))) (C.G_adj_D hlbl_a)
    have hd_ne2 : d ≠ 2 := by
      intro hd2; subst hd2
      have h0 : C.G.adj (Q.get ⟨i, hi⟩) (Q.get ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩) := by
        convert hstep_adj 0 using 2; exact Fin.ext (by change i = (i + 0) % Q.length; rw [Nat.add_zero, Nat.mod_eq_of_lt hi])
      have h1 := hstep_adj 1
      have h1_lbl := C.G_adj_ZZ_lbl (hQZ _ (List.get_mem Q ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩))
        (hQZ _ (List.get_mem Q ⟨(i + 2) % Q.length, Nat.mod_lt _ (by omega)⟩)) h1
      rw [← hlbl_eq] at h1_lbl
      have htri : BT.IsDirCycle C.G [Q.get ⟨i, hi⟩,
          Q.get ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩,
          C.lbl (Q.get ⟨i, hi⟩)] := by
        have hnd : ([Q.get ⟨i, hi⟩,
            Q.get ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩,
            C.lbl (Q.get ⟨i, hi⟩)] : List (Fin n)).Nodup := by
          have ha_A := C.hlbl_mem _ (hQZ _ (List.get_mem Q ⟨i, hi⟩))
          have hne01 : Q.get ⟨i, hi⟩ ≠ Q.get ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩ :=
            fun h => C.G.loopless _ (h ▸ h0)
          have hne0a : Q.get ⟨i, hi⟩ ≠ C.lbl (Q.get ⟨i, hi⟩) :=
            fun h => Finset.disjoint_left.mp C.disj_A_Z ha_A (h ▸ hQZ _ (List.get_mem Q ⟨i, hi⟩))
          have hne1a : Q.get ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩ ≠ C.lbl (Q.get ⟨i, hi⟩) :=
            fun h => Finset.disjoint_left.mp C.disj_A_Z ha_A (h ▸ hQZ _ (List.get_mem Q ⟨(i + 1) % Q.length, Nat.mod_lt _ (by omega)⟩))
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true]
          exact ⟨⟨hne01, hne0a⟩, hne1a, not_false⟩
        refine ⟨by simp, hnd, ⟨h0, h1_lbl, trivial⟩, ?_⟩
        exact Or.inl ⟨hQZ _ (List.get_mem Q ⟨i, hi⟩), rfl⟩
      have h4 := C.G_girth_ge_four htri
      simp at h4
    have hd3 : 3 ≤ d := by omega
    have hdk : d + 1 < Q.length := by omega
    -- Form shorter cycle `Q' = seg ++ [lbl (Q[i])]` and apply (2) to `b := Q[(i + d + 1) % k]`!
    let Q' := ((List.range d).map fun t => Q.get ⟨(i + t) % Q.length, Nat.mod_lt _ (by omega)⟩) ++
      [C.lbl (Q.get ⟨i, hi⟩)]
    have hQ'_cyc : BT.IsDirCycle C.G Q' := C.subcycle_of_repeated_lbl hQ hQZ hi hd3 hdk hlbl_eq
    have hQ'_disj : ∀ z, z ∈ Q' → z ∉ R := by
      intro z hz1 hz2
      rcases List.mem_append.mp hz1 with hseg | ha
      · rcases List.mem_map.mp hseg with ⟨t, _, rfl⟩
        exact hQR _ (List.get_mem Q _) hz2
      · rw [List.mem_singleton] at ha
        exact Finset.disjoint_left.mp C.disj_A_Z (ha ▸ C.hlbl_mem _ (hQZ _ (List.get_mem Q ⟨i, hi⟩))) (hRZ z hz2)
    let b := Q.get ⟨(i + d + 1) % Q.length, Nat.mod_lt _ (by omega)⟩
    have hbZ : b ∈ C.Z := hQZ b (List.get_mem Q _)
    have hcov := C.pair_covers_Z_or_label hQ'_cyc hR hQ'_disj hbZ
    have hb_not_Q' : b ∉ Q' := by
      intro hm
      rcases List.mem_append.mp hm with hseg | ha
      · rcases List.mem_map.mp hseg with ⟨t, ht, heq⟩
        have ht_lt := List.mem_range.mp ht
        have hfin := congrArg Fin.val ((List.nodup_iff_injective_get.mp hQ.2.1) heq)
        change (i + t) % Q.length = (i + d + 1) % Q.length at hfin
        have h1 : (i + t) % Q.length = (i + d + 1) % Q.length → t = d + 1 := fun heq_m => by
          have hk_pos : 0 < Q.length := by omega
          have hi_lt : i < Q.length := hi
          have ht_lt' : t < Q.length := by omega
          have hd1_lt : d + 1 < Q.length := hdk
          have hmod_it : (i + t) % Q.length = if i + t < Q.length then i + t else i + t - Q.length := by
            split_ifs with c
            · exact Nat.mod_eq_of_lt c
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hmod_id : (i + (d + 1)) % Q.length = if i + (d + 1) < Q.length then i + (d + 1) else i + (d + 1) - Q.length := by
            split_ifs with c
            · exact Nat.mod_eq_of_lt c
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [Nat.add_assoc, hmod_it, hmod_id] at heq_m
          split_ifs at heq_m <;> omega
        have := h1 hfin; omega
      · simp at ha
        exact Finset.disjoint_left.mp C.disj_A_Z (ha ▸ C.hlbl_mem _ (hQZ _ (List.get_mem Q ⟨i, hi⟩))) hbZ
    have hb_not_R : b ∉ R := hQR b (List.get_mem Q _)
    have hlblb_ne : C.lbl b ≠ C.lbl (Q.get ⟨i, hi⟩) := by
      intro heq
      have hdd := hstep_adj d
      have hdd_lbl := C.G_adj_ZZ_lbl (hQZ _ (List.get_mem Q ⟨(i + d) % Q.length, Nat.mod_lt _ (by omega)⟩))
        hbZ hdd
      rw [heq, hlbl_eq] at hdd_lbl
      exact C.hD.hori _ _ (C.hlbl_adj _ (hQZ _ (List.get_mem Q ⟨(i + d) % Q.length, Nat.mod_lt _ (by omega)⟩)))
        (C.G_adj_D hdd_lbl)
    have hlblb_not_Q' : C.lbl b ∉ Q' := by
      intro hm
      rcases List.mem_append.mp hm with hseg | ha
      · rcases List.mem_map.mp hseg with ⟨t, _, heq⟩
        exact Finset.disjoint_left.mp C.disj_A_Z (C.hlbl_mem b hbZ) (heq ▸ hQZ _ (List.get_mem Q _))
      · simp at ha; exact hlblb_ne ha
    have hlblb_not_R : C.lbl b ∉ R := fun hm =>
      Finset.disjoint_left.mp C.disj_A_Z (C.hlbl_mem b hbZ) (hRZ _ hm)
    rcases hcov with h | h | h | h
    · exact hb_not_Q' h
    · exact hb_not_R h
    · exact hlblb_not_Q' h
    · exact hlblb_not_R h
  have hinj1 : Set.InjOn C.lbl {v | v ∈ Q₁} := hlbl_inj hQ₁_ind.1 hQ₂_ind.1 hQ_disj hQ₁Z hQ₂Z
  have hinj2 : Set.InjOn C.lbl {v | v ∈ Q₂} :=
    hlbl_inj hQ₂_ind.1 hQ₁_ind.1 (fun v h2 h1 => hQ_disj v h1 h2) hQ₂Z hQ₁Z
  have hs_ge8 : 8 ≤ C.Z.card := by omega
  -- Step 4: Upper bound `∑_{b ∈ Z} |inZ(b)| ≤ 2 * |Z|`!
  have houtZ_le2 : ∀ u ∈ C.Z, (C.Z.filter fun v => C.G.adj u v).card ≤ 2 := by
    intro u hu
    -- For an induced cycle `Q`, `u` has at most 1 out-neighbor in `Q` (and if `u ∈ Q`, exactly 1).
    have hQ_out_le1 : ∀ {Q : List (Fin n)}, IsInducedDirCycle C.G Q → u ∈ Q →
        (Q.toFinset.filter fun v => C.G.adj u v).card ≤ 1 := by
      intro Q hQ huQ
      obtain ⟨iu, hiu⟩ := List.mem_iff_get.mp huQ
      subst hiu
      let succ := Q.get ⟨(iu.1 + 1) % Q.length, Nat.mod_lt _ (by have := C.G_girth_ge_four hQ.1; omega)⟩
      have hsub : Q.toFinset.filter (fun v => C.G.adj (Q.get iu) v) ⊆ {succ} := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvQ, huv⟩
        obtain ⟨iv, hiv⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hvQ)
        subst hiv
        have hch := hQ.2 iu.1 iv.1 iu.2 iv.2 huv
        simp only [Finset.mem_singleton, succ]; congr 1; exact Fin.ext hch
      exact (Finset.card_le_card hsub).trans (by simp)
    -- `u` cannot send to `≥ 2` distinct vertices of the OPPOSITE cycle `R` (where `lbl` is injective)!
    have hR_out_le1 : ∀ {Q R : List (Fin n)}, IsInducedDirCycle C.G Q → BT.IsDirCycle C.G R →
        u ∈ Q → (∀ v, v ∈ Q → v ∉ R) → (∀ v ∈ Q, v ∈ C.Z) → (∀ v ∈ R, v ∈ C.Z) →
        Set.InjOn C.lbl {v | v ∈ R} →
        (R.toFinset.filter fun v => C.G.adj u v).card ≤ 1 := by
      intro Q R hQ hR huQ hQR hQZ hRZ hinjR
      by_contra hgt
      have hge2 : 2 ≤ (R.toFinset.filter fun v => C.G.adj u v).card := by omega
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (R.toFinset.filter fun v => C.G.adj u v).card)
      obtain ⟨hy1R, huy1⟩ := Finset.mem_filter.mp hy1
      obtain ⟨hy2R, huy2⟩ := Finset.mem_filter.mp hy2
      have hlbl_ne : C.lbl y1 ≠ C.lbl y2 := fun heq =>
        hy12 (hinjR (List.mem_toFinset.mp hy1R) (List.mem_toFinset.mp hy2R) heq)
      obtain ⟨iu, hiu⟩ := List.mem_iff_get.mp huQ
      have hQ4 := C.G_girth_ge_four hQ.1
      let uplus := Q.get ⟨(iu.1 + 1) % Q.length, Nat.mod_lt _ (by omega)⟩
      have hu_up : C.G.adj u uplus := hiu ▸ dirCycle_step_adj hQ.1 iu.1 iu.2
      have hu_ly1 : C.G.adj u (C.lbl y1) := C.G_adj_ZZ_lbl hu (hRZ y1 (List.mem_toFinset.mp hy1R)) huy1
      have hu_ly2 : C.G.adj u (C.lbl y2) := C.G_adj_ZZ_lbl hu (hRZ y2 (List.mem_toFinset.mp hy2R)) huy2
      let S5 : Finset (Fin n) := {uplus, y1, y2, C.lbl y1, C.lbl y2}
      have hS5_sub : S5 ⊆ Finset.univ.filter fun v => C.G.adj u v := by
        intro v hv; simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
      have hS5_card : S5.card = 5 := by
        have hu_Q : uplus ∈ Q := List.get_mem Q _
        have hup_y1 : uplus ≠ y1 := fun h => hQR uplus hu_Q (h ▸ List.mem_toFinset.mp hy1R)
        have hup_y2 : uplus ≠ y2 := fun h => hQR uplus hu_Q (h ▸ List.mem_toFinset.mp hy2R)
        have hly1_A : C.lbl y1 ∈ C.A := C.hlbl_mem y1 (hRZ y1 (List.mem_toFinset.mp hy1R))
        have hly2_A : C.lbl y2 ∈ C.A := C.hlbl_mem y2 (hRZ y2 (List.mem_toFinset.mp hy2R))
        have hdisj_fn : ∀ z ∈ C.Z, ∀ a ∈ C.A, z ≠ a := fun z hz a ha h =>
          Finset.disjoint_left.mp C.disj_A_Z ha (h ▸ hz)
        have hup_Z : uplus ∈ C.Z := hQZ uplus hu_Q
        have h1 : uplus ∉ ({y1, y2, C.lbl y1, C.lbl y2} : Finset (Fin n)) := by
          simp [hup_y1, hup_y2, hdisj_fn uplus hup_Z _ hly1_A, hdisj_fn uplus hup_Z _ hly2_A]
        have h2 : y1 ∉ ({y2, C.lbl y1, C.lbl y2} : Finset (Fin n)) := by
          simp [hy12, hdisj_fn y1 (hRZ y1 (List.mem_toFinset.mp hy1R)) _ hly1_A,
            hdisj_fn y1 (hRZ y1 (List.mem_toFinset.mp hy1R)) _ hly2_A]
        have h3 : y2 ∉ ({C.lbl y1, C.lbl y2} : Finset (Fin n)) := by
          simp [hdisj_fn y2 (hRZ y2 (List.mem_toFinset.mp hy2R)) _ hly1_A,
            hdisj_fn y2 (hRZ y2 (List.mem_toFinset.mp hy2R)) _ hly2_A]
        change ({uplus, y1, y2, C.lbl y1, C.lbl y2} : Finset (Fin n)).card = 5
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
          Finset.card_insert_of_notMem h3, Finset.card_pair hlbl_ne]
      have hle4 := C.G_outDeg_Z_le_four hu
      have h5_le := Finset.card_le_card hS5_sub
      rw [hS5_card] at h5_le; change 5 ≤ outDeg C.G u at h5_le; omega
    have hsplit_u : (C.Z.filter fun v => C.G.adj u v).card ≤
        (Q₁.toFinset.filter fun v => C.G.adj u v).card + (Q₂.toFinset.filter fun v => C.G.adj u v).card := by
      rw [hZ_eq, Finset.filter_union]; exact Finset.card_union_le _ _
    rcases hZ_cover u hu with hu1 | hu2
    · have h1 := hQ_out_le1 hQ₁_ind hu1
      have h2 := hR_out_le1 hQ₁_ind hQ₂_ind.1 hu1 hQ_disj hQ₁Z hQ₂Z hinj2
      omega
    · have h1 := hR_out_le1 hQ₂_ind hQ₁_ind.1 hu2 (fun v hv2 hv1 => hQ_disj v hv1 hv2) hQ₂Z hQ₁Z hinj1
      have h2 := hQ_out_le1 hQ₂_ind hu2
      omega
  have hsum_eq : ∑ b ∈ C.Z, (C.Z.filter fun u => C.G.adj u b).card =
      ∑ u ∈ C.Z, (C.Z.filter fun b => C.G.adj u b).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_le : ∑ b ∈ C.Z, (C.Z.filter fun u => C.G.adj u b).card ≤ 2 * C.Z.card := by
    rw [hsum_eq]
    calc ∑ u ∈ C.Z, (C.Z.filter fun b => C.G.adj u b).card
        ≤ ∑ _u ∈ C.Z, 2 := Finset.sum_le_sum fun u hu => houtZ_le2 u hu
      _ = 2 * C.Z.card := by simp [mul_comm]
  -- Step 5: Lower bound `∑_{b ∈ Z} |inZ(b)| > 2 * |Z|`!
  by_cases hwx : D.adj w x
  · let PA : Finset (Fin n) := C.A.filter fun a => D.adj w a
    let Q : Finset (Fin n) := C.Z.filter fun b => D.adj w b
    have hPA_Q_le3 : PA.card + Q.card ≤ 3 := by
      have hdisj_PQ : Disjoint PA Q := Finset.disjoint_left.mpr fun v h1 h2 =>
        Finset.disjoint_left.mp C.disj_A_Z (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      have hx_not_PQ : x ∉ PA ∪ Q := by
        simp only [Finset.mem_union, PA, Q, Finset.mem_filter]
        rintro (⟨hA, _⟩ | ⟨hZ, _⟩)
        · exact C.x_not_mem_A hA
        · exact C.x_not_mem_Z hZ
      have hsub : insert x (PA ∪ Q) ⊆ Finset.univ.filter fun v => D.adj w v := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_union, PA, Q, Finset.mem_filter] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hv with rfl | ⟨_, h⟩ | ⟨_, h⟩ <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hx_not_PQ, Finset.card_union_of_disjoint hdisj_PQ] at hc
      have hcw := C.hD.hout_w; unfold outDeg at hcw; omega
    have hpt_ge : ∀ b ∈ C.Z,
        3 ≤ (C.Z.filter fun u => C.G.adj u b).card +
            (if C.lbl b ∈ PA then 1 else 0) + (if b ∈ Q then 1 else 0) := by
      intro b hb
      rw [C.G_inZ_eq_triDoms hb]
      by_cases hwb : D.adj w b <;> by_cases hwc : D.adj w (C.lbl b)
      · have hw_in : w ∈ OneExcData.triDoms D x (C.lbl b) b :=
          OneExcData.mem_triDoms.mpr ⟨hwx, hwc, hwb⟩
        have hpos : 1 ≤ (OneExcData.triDoms D x (C.lbl b) b).card := Finset.card_pos.mpr ⟨w, hw_in⟩
        have h1 : C.lbl b ∈ PA := Finset.mem_filter.mpr ⟨C.hlbl_mem b hb, hwc⟩
        have h2 : b ∈ Q := Finset.mem_filter.mpr ⟨hb, hwb⟩
        rw [ite_eq_left h1, ite_eq_left h2]; omega
      · have hnot : ¬ (D.adj w x ∧ D.adj w (C.lbl b) ∧ D.adj w b) := fun h => hwc h.2.1
        have h2 := C.hD.two_doms_of_not_dom_w (C.tri_of_mem_Z hb) hnot
        have hbQ : b ∈ Q := Finset.mem_filter.mpr ⟨hb, hwb⟩
        simp [hbQ]; omega
      · have hnot : ¬ (D.adj w x ∧ D.adj w (C.lbl b) ∧ D.adj w b) := fun h => hwb h.2.2
        have h2 := C.hD.two_doms_of_not_dom_w (C.tri_of_mem_Z hb) hnot
        have hcP : C.lbl b ∈ PA := Finset.mem_filter.mpr ⟨C.hlbl_mem b hb, hwc⟩
        simp [hcP]; omega
      · have hnot : ¬ (D.adj w x ∧ D.adj w (C.lbl b) ∧ D.adj w b) := fun h => hwb h.2.2
        have h3 := C.hD.dom_card_ge_of_not_dom_w (C.tri_of_mem_Z hb) hnot
        have hnot2 : (({x, C.lbl b, b} : Finset (Fin n)).filter fun y => D.adj w y).card ≠ 2 := by
          have hsub : (({x, C.lbl b, b} : Finset (Fin n)).filter fun y => D.adj w y) ⊆ {x} := by
            intro y hy; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
            rcases hy.1 with rfl | rfl | rfl
            · rfl
            · exact (hwc hy.2).elim
            · exact (hwb hy.2).elim
          have hle1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton x); omega
        simp [hnot2] at h3; omega
    have hsum_ge := Finset.sum_le_sum hpt_ge
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm C.Z.card 3] at hsum_ge
    have hPA_sum : ∑ b ∈ C.Z, (if C.lbl b ∈ PA then (1 : ℕ) else 0) ≤ 2 * PA.card := by
      rw [hZ_eq, Finset.sum_union (Finset.disjoint_left.mpr fun v h1 h2 =>
        hQ_disj v (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2))]
      have h1 : ∑ b ∈ Q₁.toFinset, (if C.lbl b ∈ PA then (1 : ℕ) else 0) ≤ PA.card := by
        rw [← Finset.card_filter]
        exact Finset.card_le_card_of_injOn C.lbl
          (fun b hb => (Finset.mem_filter.mp hb).2)
          (fun a ha b hb heq => hinj1 (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
            (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) heq)
      have h2 : ∑ b ∈ Q₂.toFinset, (if C.lbl b ∈ PA then (1 : ℕ) else 0) ≤ PA.card := by
        rw [← Finset.card_filter]
        exact Finset.card_le_card_of_injOn C.lbl
          (fun b hb => (Finset.mem_filter.mp hb).2)
          (fun a ha b hb heq => hinj2 (List.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
            (List.mem_toFinset.mp (Finset.mem_filter.mp hb).1) heq)
      omega
    have hQ_sum : ∑ b ∈ C.Z, (if b ∈ Q then (1 : ℕ) else 0) = Q.card := by
      rw [← Finset.card_filter]
      congr 1; ext b; simp only [Finset.mem_filter, Q, and_iff_right_iff_imp]; intro h; exact h.1
    rw [hQ_sum] at hsum_ge
    omega
  · -- Subcase `¬ D.adj w x`: at most `|O(w) ∩ Z| ≤ 4` vertices have demand `2`, rest `3`!
    let Q : Finset (Fin n) := C.Z.filter fun b => D.adj w b
    have hQ_le4 : Q.card ≤ 4 := by
      have hsub : Q ⊆ Finset.univ.filter fun v => D.adj w v :=
        fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
      exact (Finset.card_le_card hsub).trans C.hD.hout_w.le
    have hpt_ge : ∀ b ∈ C.Z,
        3 ≤ (C.Z.filter fun u => C.G.adj u b).card + (if b ∈ Q then 1 else 0) := by
      intro b hb
      rw [C.G_inZ_eq_triDoms hb]
      have hnot : ¬ (D.adj w x ∧ D.adj w (C.lbl b) ∧ D.adj w b) := fun h => hwx h.1
      have h1 := C.hD.dom_card_ge_of_not_dom_w (C.tri_of_mem_Z hb) hnot
      by_cases hwb : D.adj w b
      · have hbQ : b ∈ Q := Finset.mem_filter.mpr ⟨hb, hwb⟩
        split_ifs at h1 <;> simp [hbQ] <;> omega
      · have hnot2 : (({x, C.lbl b, b} : Finset (Fin n)).filter fun y => D.adj w y).card ≠ 2 := by
          have hsub : (({x, C.lbl b, b} : Finset (Fin n)).filter fun y => D.adj w y) ⊆ {C.lbl b} := by
            intro y hy; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
            rcases hy.1 with rfl | rfl | rfl
            · exact (hwx hy.2).elim
            · rfl
            · exact (hwb hy.2).elim
          have hle1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton (C.lbl b)); omega
        simp [hnot2] at h1; omega
    have hsum_ge := Finset.sum_le_sum hpt_ge
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm C.Z.card 3] at hsum_ge
    have hQ_sum : ∑ b ∈ C.Z, (if b ∈ Q then (1 : ℕ) else 0) = Q.card := by
      rw [← Finset.card_filter]
      congr 1; ext b; simp only [Finset.mem_filter, Q, and_iff_right_iff_imp]; intro h; exact h.1
    rw [hQ_sum] at hsum_ge
    omega

end CenterCtx

end LabelGraph


/-! ## Section 5: Subpart 2B — Soundness of `CenterDead` & `no_common_triangle_vertex` -/

section Part2B

private lemma isWalkG_sound {n : ℕ} {G : Digraph (Fin n)} {g : ℕ} {f : ℕ → Fin n}
    (harc : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → G.adj (f u) (f v))
    {c : List ℕ} (hlt32 : ∀ u, u ∈ c → u < 32) (h : isWalkG g c) : IsDirWalk G (c.map f) := by
  induction c with
  | nil => trivial
  | cons a r ih =>
    cases r with
    | nil => trivial
    | cons b r' =>
      exact ⟨harc a b (hlt32 a (by simp)) (hlt32 b (by simp)) h.1,
        ih (fun u hu => hlt32 u (by simp [hu])) h.2⟩

private lemma lastNat_eq_getLast {c : List ℕ} (hne : c ≠ []) : lastNat c = c.getLast hne := by
  induction c with
  | nil => exact (hne rfl).elim
  | cons a r ih =>
    cases r with
    | nil => simp [lastNat]
    | cons b r' => simp [lastNat, ih (List.cons_ne_nil b r')]

private lemma lastNat_mem {c : List ℕ} (hne : c ≠ []) : lastNat c ∈ c := by
  rw [lastNat_eq_getLast hne]; exact List.getLast_mem hne

private lemma isCycleG_sound {n : ℕ} {G : Digraph (Fin n)} {g : ℕ} {f : ℕ → Fin n}
    {P : ℕ → Prop}
    (harc : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → G.adj (f u) (f v))
    (hbd : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → P u ∧ P v)
    (hinj : ∀ u v, P u → P v → f u = f v → u = v)
    {c : List ℕ} (h : isCycleG g c) :
    BT.IsDirCycle G (c.map f) ∧ (∀ u ∈ c, P u) := by
  cases c with
  | nil => exact h.elim
  | cons hd tl =>
    obtain ⟨_, hnd, hlt32, hwk, hcl⟩ := h
    have hmemP : ∀ u ∈ hd :: tl, P u := by
      have hall : ∀ (l : List ℕ), (∀ u, u ∈ l → u < 32) → isWalkG g l →
          ∀ a b, a < 32 → b < 32 → hasArc g a b = true →
          l.head? = some b → ∀ u ∈ l, P u := by
        intro l; induction l with
        | nil => intro _ _ _ _ _ _ _ _ _ hu; cases hu
        | cons x xs ih =>
          cases xs with
          | nil =>
            intro _ _ a b ha hb hab hhd u hu
            simp only [List.head?_cons, Option.some.injEq] at hhd
            simp only [List.mem_singleton] at hu
            exact hu ▸ hhd ▸ (hbd a b ha hb hab).2
          | cons y ys =>
            intro h32 hw a b _ _ _ _ u hu
            have hx32 := h32 x (by simp)
            have hy32 := h32 y (by simp)
            rcases List.mem_cons.mp hu with heq | hu'
            · exact heq ▸ (hbd x y hx32 hy32 hw.1).1
            · exact ih (fun v hv => h32 v (by simp [hv])) hw.2 x y hx32 hy32 hw.1 rfl u hu'
      exact hall (hd :: tl) hlt32 hwk (lastNat (hd :: tl)) hd
        (hlt32 _ (lastNat_mem (List.cons_ne_nil hd tl))) (hlt32 hd (by simp)) hcl rfl
    have hnd_map : ((hd :: tl).map f).Nodup :=
      hnd.map_on (fun u hu v hv heq => hinj u v (hmemP u hu) (hmemP v hv) heq)
    have hne : (hd :: tl).map f ≠ [] := by simp
    have hcl_D : G.adj (((hd :: tl).map f).getLast hne) (((hd :: tl).map f).head hne) := by
      rw [List.getLast_map, List.head_map, ← lastNat_eq_getLast (List.cons_ne_nil hd tl)]
      exact harc _ _ (hlt32 _ (lastNat_mem (List.cons_ne_nil hd tl))) (hlt32 hd (by simp)) hcl
    exact ⟨⟨hne, hnd_map, isWalkG_sound harc hlt32 hwk, hcl_D⟩, hmemP⟩

private lemma countLbl_eq_filter (c : List ℕ) :
    countLbl c = (c.filter fun u => decide (u < 5)).length := by
  induction c with
  | nil => rfl
  | cons x r ih => by_cases hx : x < 5 <;> simp [countLbl, hx, ih]; omega

private lemma countZ_eq_filter (c : List ℕ) :
    countZ c = (c.filter fun u => decide (5 ≤ u)).length := by
  induction c with
  | nil => rfl
  | cons x r ih => by_cases hx : 5 ≤ x <;> simp [countZ, hx, ih]; omega

private structure ValidCenterG {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n}
    (C : CenterCtx n D w x) (marked : Bool) (N mc cols g : ℕ)
    (f : ℕ → Fin n) : Prop where
  n_gt : 5 < N
  n_le : N ≤ 32
  mc_lt : mc < 5
  cols_hi : (cols >>> (4 * N)) = 0
  inj : ∀ u v, isActC N mc u → isActC N mc v → f u = f v → u = v
  label_mem : ∀ a, a ≤ mc → f a ∈ C.A
  z_mem : ∀ v, 5 ≤ v → v < N → f v ∈ C.Z
  col_le : ∀ v, 5 ≤ v → v < N → colOf cols v ≤ mc
  col_eq : ∀ v, 5 ≤ v → v < N → f (colOf cols v) = C.lbl (f v)
  arc : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → C.G.adj (f u) (f v)
  bound : ∀ u v, u < 32 → v < 32 → hasArc g u v = true → isActC N mc u ∧ isActC N mc v
  mark_eq : marked = true → 7 ≤ N ∧ 1 ≤ mc ∧ f 5 = w ∧
    hasArc g 5 1 = true ∧ hasArc g 5 6 = true ∧ colOf cols 5 = 0 ∧ colOf cols 6 = 1

private theorem CenterDead.sound {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n}
    (C : CenterCtx n D w x) {marked : Bool} {minM : ℕ}
    (hmin : ∀ c : List (Fin n), BT.IsDirCycle C.G c →
      (c.filter fun v => decide (v ∈ C.A)).length ≤ 1 →
      minM ≤ (c.filter fun v => decide (v ∈ C.Z)).length)
    (hminZ : marked = false → ∀ b ∈ C.Z, 2 ≤ (C.Z.filter fun u => C.G.adj u b).card)
    {N mc cols g : ℕ} (h : CenterDead marked minM N mc cols g) :
    ∀ f : ℕ → Fin n, ValidCenterG C marked N mc cols g f → False := by
  induction h with
  | girth m c hsub hm hlen hnd hlt32 hlt4 =>
    intro f hf
    have hcyc := isCycleG_of_land hsub hm hlen hnd hlt32
    have ⟨hc, _⟩ := isCycleG_sound hf.arc hf.bound hf.inj hcyc
    have h4 := C.G_girth_ge_four hc; simp at h4; omega
  | minZ m c hsub hm hlen hnd hlt32 hA hZ =>
    intro f hf
    have hcyc := isCycleG_of_land hsub hm hlen hnd hlt32
    have ⟨hc, hact⟩ := isCycleG_sound hf.arc hf.bound hf.inj hcyc
    have hA_le : ((c.map f).filter fun v => decide (v ∈ C.A)).length ≤ 1 := by
      rw [List.filter_map, List.length_map]
      have heq : c.filter ((fun v => decide (v ∈ C.A)) ∘ f) = c.filter (fun u => decide (u < 5)) := by
        apply List.filter_congr; intro u hu
        rcases hact u hu with ha | ⟨h5, hn⟩
        · have := hf.mc_lt; simp [Function.comp, show u < 5 by omega, hf.label_mem u ha]
        · simp [Function.comp, show ¬ u < 5 by omega, Finset.disjoint_right.mp C.disj_A_Z (hf.z_mem u h5 hn)]
      rw [heq, ← countLbl_eq_filter]; exact hA
    have hZ_lt : ((c.map f).filter fun v => decide (v ∈ C.Z)).length < minM := by
      rw [List.filter_map, List.length_map]
      have heq : c.filter ((fun v => decide (v ∈ C.Z)) ∘ f) = c.filter (fun u => decide (5 ≤ u)) := by
        apply List.filter_congr; intro u hu
        rcases hact u hu with ha | ⟨h5, hn⟩
        · have := hf.mc_lt; simp [Function.comp, show ¬ 5 ≤ u by omega, Finset.disjoint_left.mp C.disj_A_Z (hf.label_mem u ha)]
        · simp [Function.comp, h5, hf.z_mem u h5 hn]
      rw [heq, ← countZ_eq_filter]; exact hZ
    have := hmin (c.map f) hc hA_le; omega
  | purePair m1 m2 vm1 vm2 c1 c2 hs1 hm1 hl1 hn1 h32_1 hs2 hm2 hl2 hn2 h32_2 hvm1 hvm2 hdisj_m hL1 hL2 =>
    intro f hf
    have ⟨hc1, ha1⟩ := isCycleG_sound hf.arc hf.bound hf.inj (isCycleG_of_land hs1 hm1 hl1 hn1 h32_1)
    have ⟨hc2, ha2⟩ := isCycleG_sound hf.arc hf.bound hf.inj (isCycleG_of_land hs2 hm2 hl2 hn2 h32_2)
    have hd := disj_of_land_vertMask (c1 := c1) (c2 := c2) (by rw [hvm1, hvm2]; exact hdisj_m)
    have hdisj : ∀ v, v ∈ c1.map f → v ∉ c2.map f := by
      intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
      exact hd u1 hu1 (hf.inj u2 u1 (ha2 u2 hu2) (ha1 u1 hu1) heq ▸ hu2)
    have hZ_of : ∀ (n0 mc0 : ℕ) (c : List ℕ), mc0 < 5 → (∀ v, 5 ≤ v → v < n0 → f v ∈ C.Z) →
        (∀ u ∈ c, isActC n0 mc0 u) → countLbl c = 0 → ∀ v ∈ c.map f, v ∈ C.Z := by
      intro n0 mc0 c hmc0 hzm ha hL v hv; rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      rw [countLbl_eq_filter] at hL
      have hflt := List.length_eq_zero_iff.mp hL
      have h5 : 5 ≤ u := by
        by_contra hlt; have : u ∈ c.filter (fun x => decide (x < 5)) := List.mem_filter.mpr ⟨hu, by simp [show u < 5 by omega]⟩
        rw [hflt] at this; cases this
      rcases ha u hu with hA | ⟨_, hn⟩
      · omega
      · exact hzm u h5 hn
    exact C.no_disjoint_pair_in_Z hc1 hc2 hdisj
      (hZ_of _ _ c1 hf.mc_lt hf.z_mem ha1 hL1)
      (hZ_of _ _ c2 hf.mc_lt hf.z_mem ha2 hL2)
  | uncov m1 m2 vm1 vm2 c1 c2 b hs1 hm1 hl1 hn1 h32_1 hs2 hm2 hl2 hn2 h32_2 hvm1 hvm2 hdisj_m hb hnb hnc =>
    intro f hf
    have ⟨hc1', ha1⟩ := isCycleG_sound hf.arc hf.bound hf.inj (isCycleG_of_land hs1 hm1 hl1 hn1 h32_1)
    have ⟨hc2', ha2⟩ := isCycleG_sound hf.arc hf.bound hf.inj (isCycleG_of_land hs2 hm2 hl2 hn2 h32_2)
    have hd := disj_of_land_vertMask (c1 := c1) (c2 := c2) (by rw [hvm1, hvm2]; exact hdisj_m)
    have hdisj : ∀ v, v ∈ c1.map f → v ∉ c2.map f := by
      intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨u1, hu1, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨u2, hu2, heq⟩
      exact hd u1 hu1 (hf.inj u2 u1 (ha2 u2 hu2) (ha1 u1 hu1) heq ▸ hu2)
    rw [← hvm1, ← hvm2, Nat.testBit_or, Bool.or_eq_false_iff] at hnb hnc
    have hb1 := not_mem_of_testBit_vertMask hnb.1
    have hb2 := not_mem_of_testBit_vertMask hnb.2
    have hc1 := not_mem_of_testBit_vertMask hnc.1
    have hc2 := not_mem_of_testBit_vertMask hnc.2
    have hcov := C.pair_covers_Z_or_label hc1' hc2' hdisj (hf.z_mem b hb.1 hb.2)
    rw [← hf.col_eq b hb.1 hb.2] at hcov
    have hact_pair : ∀ {n0 mc0 cols0 g0}, ValidCenterG C marked n0 mc0 cols0 g0 f → 5 ≤ b ∧ b < n0 →
        isActC n0 mc0 b ∧ isActC n0 mc0 (colOf cols0 b) := fun hv hb' =>
      ⟨Or.inr hb', Or.inl (hv.col_le b hb'.1 hb'.2)⟩
    obtain ⟨hab, hac⟩ := hact_pair hf hb
    rcases hcov with hm | hm | hm | hm
    · rcases List.mem_map.mp hm with ⟨u, hu, heq⟩; exact hb1 (hf.inj u b (ha1 u hu) hab heq ▸ hu)
    · rcases List.mem_map.mp hm with ⟨u, hu, heq⟩; exact hb2 (hf.inj u b (ha2 u hu) hab heq ▸ hu)
    · rcases List.mem_map.mp hm with ⟨u, hu, heq⟩; exact hc1 (hf.inj u _ (ha1 u hu) hac heq ▸ hu)
    · rcases List.mem_map.mp hm with ⟨u, hu, heq⟩; exact hc2 (hf.inj u _ (ha2 u hu) hac heq ▸ hu)
  | rev u v m h32 hsub hm =>
    intro f hf
    have ⟨h1, h2⟩ := harc_of_land_pair hsub hm
    exact C.hD.hori (f u) (f v) (C.G_adj_D (hf.arc u v h32.1 h32.2 h1)) (C.G_adj_D (hf.arc v u h32.2 h32.1 h2))
  | degCapZ u m ys h32 hu hnd hsub hm hgt =>
    intro f hf
    have hadj := hadj_of_land_out hsub hm
    have hle : ys.length ≤ outDeg C.G (f u) :=
      list_card_le_outDeg hnd
        (fun a ha b hb heq => hf.inj a b (hf.bound u a h32.1 (h32.2 a ha) (hadj a ha)).2
          (hf.bound u b h32.1 (h32.2 b hb) (hadj b hb)).2 heq)
        (fun a ha => hf.arc u a h32.1 (h32.2 a ha) (hadj a ha))
    by_cases hmk : marked = true ∧ u = 5
    · rcases hmk with ⟨rfl, rfl⟩
      have hfw := (hf.mark_eq rfl).2.2.1
      simp at hgt; have h3 := C.G_outDeg_w_le_three (hfw ▸ hf.z_mem 5 hu.1 hu.2)
      rw [hfw] at hle; omega
    · have hc : (marked && Nat.beq u 5) = false := by
        cases marked <;> simp at hmk ⊢
        exact Bool.eq_false_iff.mpr fun ht => hmk (Nat.eq_of_beq_eq_true ht)
      rw [hc] at hgt; simp at hgt
      have h4 := C.G_outDeg_Z_le_four (hf.z_mem u hu.1 hu.2); omega
  | degCapA a m ys h32 _ hnd hsub hm hgt =>
    intro f hf
    have hadj := hadj_of_land_out hsub hm
    have hle : ys.length ≤ outDeg C.G (f a) :=
      list_card_le_outDeg hnd
        (fun x hx y hy heq => hf.inj x y (hf.bound a x h32.1 (h32.2 x hx) (hadj x hx)).2
          (hf.bound a y h32.1 (h32.2 y hy) (hadj y hy)).2 heq)
        (fun x hx => hf.arc a x h32.1 (h32.2 x hx) (hadj x hx))
    have h5 := C.G_outDeg_A_le_five (f a); omega
  | @refId n0 mc0 cols0 g0 _ _ _ _ _ hWF hn hmc hcol hsub ih =>
    intro f hf
    have hwf := hWF
    simp only [CenterWF, Bool.and_eq_true] at hwf
    have hn_gt : 5 < n0 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hwf.1.1.1.1.1.1)
    have hn_le : n0 ≤ 32 := Nat.le_of_ble_eq_true hwf.1.1.1.1.1.2
    have hmc_lt : mc0 < 5 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hwf.1.1.1.1.2)
    have hcol_all := List.all_eq_true.mp hwf.1.2
    have hcol_eq_fn := hcol_of_slice hcol
    have hact_up : ∀ u, isActC n0 mc0 u → isActC _ _ u := fun u hu => by
      rcases hu with ha | ⟨h5, hn'⟩; exact Or.inl (ha.trans hmc); exact Or.inr ⟨h5, hn'.trans_le hn⟩
    refine ih f ⟨hn_gt, hn_le, hmc_lt, Nat.eq_of_beq_eq_true hwf.1.1.2,
      fun u v hu hv heq => hf.inj u v (hact_up u hu) (hact_up v hv) heq,
      fun a ha => hf.label_mem a (ha.trans hmc),
      fun v h5 hvn => hf.z_mem v h5 (hvn.trans_le hn),
      fun v h5 hvn => by
        have hi := hcol_all (v - 5) (List.mem_range.mpr (by omega))
        rw [show 5 + (v - 5) = v by omega] at hi
        exact Nat.le_of_ble_eq_true hi,
      fun v h5 hvn => by rw [hcol_eq_fn v h5 hvn]; exact hf.col_eq v h5 (hvn.trans_le hn),
      fun u v hu hv huv => hf.arc u v hu hv (testBit_of_land_eq hsub huv),
      fun u v hu hv huv => testBit_boundActMask_of_eq (Nat.eq_of_beq_eq_true hwf.1.1.1.2) hn_le hmc_lt hv huv,
      fun hm => by
        have hm_wf := hwf.2; rw [hm] at hm_wf
        simp only [↓reduceIte, Bool.and_eq_true] at hm_wf
        have hf_m := hf.mark_eq hm
        exact ⟨Nat.le_of_ble_eq_true hm_wf.1.1.1.1.1,
          Nat.le_of_ble_eq_true hm_wf.1.1.1.1.2,
          hf_m.2.2.1, hm_wf.1.1.1.2, hm_wf.1.1.2,
          Nat.eq_of_beq_eq_true hm_wf.1.2, Nat.eq_of_beq_eq_true hm_wf.2⟩⟩
  | @refPerm n0 mc0 cols0 g0 _ _ _ _ p _ _ hWF hn hmc hmapL hmapZ hinj hcol harc hpin ih =>
    intro f hf
    have hwf := hWF
    simp only [CenterWF, Bool.and_eq_true] at hwf
    have hn_gt : 5 < n0 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hwf.1.1.1.1.1.1)
    have hn_le : n0 ≤ 32 := Nat.le_of_ble_eq_true hwf.1.1.1.1.1.2
    have hmc_lt : mc0 < 5 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hwf.1.1.1.1.2)
    have hcol_all := List.all_eq_true.mp hwf.1.2
    have hact_map : ∀ u, isActC n0 mc0 u → isActC _ _ (p u) := fun u hu => by
      rcases hu with ha | ⟨h5, hn'⟩; exact Or.inl (hmapL u ha); exact Or.inr (hmapZ u h5 hn')
    refine ih (f ∘ p) ⟨hn_gt, hn_le, hmc_lt, Nat.eq_of_beq_eq_true hwf.1.1.2,
      fun u v hu hv heq => hinj u v hu hv (hf.inj (p u) (p v) (hact_map u hu) (hact_map v hv) heq),
      fun a ha => hf.label_mem (p a) (hmapL a ha),
      fun v h5 hvn => hf.z_mem (p v) (hmapZ v h5 hvn).1 (hmapZ v h5 hvn).2,
      fun v h5 hvn => by
        have hi := hcol_all (v - 5) (List.mem_range.mpr (by omega))
        rw [show 5 + (v - 5) = v by omega] at hi
        exact Nat.le_of_ble_eq_true hi,
      fun v h5 hvn => by
        change f (p (colOf cols0 v)) = C.lbl (f (p v))
        rw [hcol v h5 hvn]; exact hf.col_eq (p v) (hmapZ v h5 hvn).1 (hmapZ v h5 hvn).2,
      fun u v hu hv huv => by
        have ⟨hu_act, hv_act⟩ := testBit_boundActMask_of_eq (Nat.eq_of_beq_eq_true hwf.1.1.1.2) hn_le hmc_lt hv huv
        have hp_u32 : p u < 32 := by
          rcases hact_map u hu_act with ha | ⟨_, hn'⟩
          · have := hf.mc_lt; omega
          · have := hf.n_le; omega
        have hp_v32 : p v < 32 := by
          rcases hact_map v hv_act with ha | ⟨_, hn'⟩
          · have := hf.mc_lt; omega
          · have := hf.n_le; omega
        exact hf.arc (p u) (p v) hp_u32 hp_v32 (harc u v hu hv huv),
      fun u v hu hv huv => testBit_boundActMask_of_eq (Nat.eq_of_beq_eq_true hwf.1.1.1.2) hn_le hmc_lt hv huv,
      fun hm => by
        have hm_wf := hwf.2; rw [hm] at hm_wf
        simp only [↓reduceIte, Bool.and_eq_true] at hm_wf
        have hp := hpin hm; have hf_m := hf.mark_eq hm
        exact ⟨Nat.le_of_ble_eq_true hm_wf.1.1.1.1.1,
          Nat.le_of_ble_eq_true hm_wf.1.1.1.1.2,
          by change f (p 5) = w; rw [hp.1]; exact hf_m.2.2.1,
          hm_wf.1.1.1.2, hm_wf.1.1.2,
          Nat.eq_of_beq_eq_true hm_wf.1.2, Nat.eq_of_beq_eq_true hm_wf.2⟩⟩
  | @branch N mc cols g0 v cv hn_cap hv hcv hnot5 hdef _ _ ihE ihF =>
    intro f hf
    have hfvZ := hf.z_mem v hv.1 hv.2
    have hcv_le : cv ≤ mc := hcv ▸ hf.col_le v hv.1 hv.2
    have hcv_eq : f cv = C.lbl (f v) := hcv ▸ hf.col_eq v hv.1 hv.2
    have hv32 : v < 32 := by omega
    have hcv32 : cv < 32 := by have := hf.mc_lt; omega
    have hex_u : ∃ u_D ∈ C.Z, C.G.adj u_D (f v) ∧
        (∀ u, 5 ≤ u → u < N → hasArc g0 u v = true → f u ≠ u_D) := by
      let kIdx := (Finset.range (N - 5)).filter fun i => Nat.testBit g0 ((5 + i) * 32 + v) = true
      let kZ := kIdx.image fun i => f (5 + i)
      have hkZ_sub : kZ ⊆ C.Z.filter fun u => C.G.adj u (f v) := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        have ⟨hi_r, hbit⟩ := Finset.mem_filter.mp hi
        have hiN : 5 + i < N := by have := Finset.mem_range.mp hi_r; omega
        exact Finset.mem_filter.mpr ⟨hf.z_mem (5 + i) (by omega) hiN, hf.arc (5 + i) v (by omega) hv32 hbit⟩
      have hkZ_card : kZ.card = inDegZG g0 v N := by
        rw [inDegZG_eq_card]
        exact Finset.card_image_of_injOn fun i hi j hj heq => by
          have hiN : 5 + i < N := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega
          have hjN : 5 + j < N := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
          have := hf.inj (5 + i) (5 + j) (Or.inr ⟨by omega, hiN⟩) (Or.inr ⟨by omega, hjN⟩) heq
          omega
      have hex_of_lt : inDegZG g0 v N < (C.Z.filter fun u => C.G.adj u (f v)).card →
          ∃ u_D ∈ C.Z, C.G.adj u_D (f v) ∧ (∀ u, 5 ≤ u → u < N → hasArc g0 u v = true → f u ≠ u_D) := by
        intro hlt
        obtain ⟨u_D, hu_m, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (hkZ_card.symm ▸ hlt)
        have ⟨huZ, huv⟩ := Finset.mem_filter.mp hu_m
        refine ⟨u_D, huZ, huv, fun u hu5 huN huv_b heq => hu_not ?_⟩
        refine Finset.mem_image.mpr ⟨u - 5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
        · unfold hasArc at huv_b; simpa [show 5 + (u - 5) = u by omega] using huv_b
        · simpa [show 5 + (u - 5) = u by omega] using heq
      cases hm : marked with
      | false =>
        have hge2 := hminZ hm (f v) hfvZ
        rw [hm] at hdef; simp at hdef
        exact hex_of_lt (by omega)
      | true =>
        have hm0 := hf.mark_eq hm
        have hwZ : w ∈ C.Z := hm0.2.2.1 ▸ hf.z_mem 5 (by decide) (by omega)
        have hw_not : ∀ u, 5 ≤ u → u < N → hasArc g0 u v = true → f u ≠ w := fun u hu5 huN huv_b heq => by
          have hu5_eq := hf.inj u 5 (Or.inr ⟨hu5, huN⟩) (Or.inr ⟨by decide, by omega⟩) (heq.trans hm0.2.2.1.symm)
          rw [hu5_eq, hnot5 hm] at huv_b; cases huv_b
        by_cases hw_dom : D.adj w x ∧ D.adj w (C.lbl (f v)) ∧ D.adj w (f v)
        · exact ⟨w, hwZ, (C.G_adj_ZZ_iff hwZ hfvZ).mpr ⟨hw_dom.2.1, hw_dom.2.2⟩, hw_not⟩
        · apply hex_of_lt
          rw [C.G_inZ_eq_triDoms hfvZ]
          rw [hm] at hdef; simp only [Bool.true_and] at hdef
          split_ifs at hdef with h3c
          · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h3c
            have h3 : 3 ≤ (OneExcData.triDoms D x (C.lbl (f v)) (f v)).card := by
              rcases h3c with hv5_b | ⟨hout3, hcv_ne1_b⟩
              · have hv5 : v = 5 := Nat.eq_of_beq_eq_true hv5_b
                subst hv5
                have h3' := C.hD.dom_card_ge_of_not_dom_w (C.tri_of_mem_Z hfvZ) hw_dom
                have hnot2 : ¬ (w ≠ x ∧ w ≠ C.lbl (f 5) ∧ w ≠ f 5 ∧
                    ((({x, C.lbl (f 5), f 5} : Finset (Fin n)).filter fun y => D.adj w y).card = 2)) :=
                  fun hc => hc.2.2.1 hm0.2.2.1.symm
                simp [hnot2] at h3'; exact h3'
              · have hcv_ne1 : cv ≠ 1 := fun heq => by rw [heq, Nat.beq_refl] at hcv_ne1_b; cases hcv_ne1_b
                rw [outDegG_eq_card] at hout3
                let out5 := (Finset.range N).filter fun y => Nat.testBit g0 (5 * 32 + y) = true
                have hout3_eq : out5.card = 3 := Nat.eq_of_beq_eq_true hout3
                have h1_5 : 1 ∈ out5 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0.2.2.2.1⟩
                have h6_5 : 6 ∈ out5 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm0.2.2.2.2.1⟩
                obtain ⟨t, ht_m, ht1, ht6⟩ : ∃ t ∈ out5, t ≠ 1 ∧ t ≠ 6 := by
                  by_contra hno; push Not at hno
                  have hsub : out5 ⊆ {1, 6} := fun y hy => by
                    by_cases h1 : y = 1; simp [h1]; simp [hno y hy h1]
                  have hc := Finset.card_le_card hsub
                  rw [hout3_eq] at hc; have := Finset.card_pair (by decide : (1 : ℕ) ≠ 6); omega
                have ht_b : hasArc g0 5 t = true := (Finset.mem_filter.mp ht_m).2
                have htN : t < N := Finset.mem_range.mp (Finset.mem_filter.mp ht_m).1
                have ht32 : t < 32 := by omega
                have ht_act := (hf.bound 5 t (by decide) ht32 ht_b).2
                have h1_act : isActC N mc 1 := Or.inl hm0.2.1
                have h6_act : isActC N mc 6 := Or.inr ⟨by decide, by omega⟩
                have hw_1 := hm0.2.2.1 ▸ C.G_adj_D (hf.arc 5 1 (by decide) (by decide) hm0.2.2.2.1)
                have hw_6 := hm0.2.2.1 ▸ C.G_adj_D (hf.arc 5 6 (by decide) (by decide) hm0.2.2.2.2.1)
                have hw_t := hm0.2.2.1 ▸ C.G_adj_D (hf.arc 5 t (by decide) ht32 ht_b)
                have hw_x := C.adj_x_of_mem_Z hwZ
                have hw_out : (Finset.univ.filter fun y => D.adj w y) = {x, f 1, f 6, f t} := by
                  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                  · intro y hy; simp at hy; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rcases hy with rfl | rfl | rfl | rfl <;> assumption
                  · have hne16 : f 1 ≠ f 6 := fun h => by have := hf.inj 1 6 h1_act h6_act h; omega
                    have hne1t : f 1 ≠ f t := fun h => ht1 (hf.inj t 1 ht_act h1_act h.symm)
                    have hne6t : f 6 ≠ f t := fun h => ht6 (hf.inj t 6 ht_act h6_act h.symm)
                    have hne_x : ∀ u, isActC N mc u → x ≠ f u := fun u hu heq => by
                      rcases hu with ha | ⟨h5, hn⟩
                      · exact C.x_not_mem_A (heq ▸ hf.label_mem u ha)
                      · exact C.x_not_mem_Z (heq ▸ hf.z_mem u h5 hn)
                    rw [Finset.card_insert_of_notMem (by simp [hne_x 1 h1_act, hne_x 6 h6_act, hne_x t ht_act]),
                      Finset.card_insert_of_notMem (by simp [hne16, hne1t]), Finset.card_pair hne6t]
                    exact C.hD.hout_w.le
                have hnot_wc : ¬ D.adj w (C.lbl (f v)) := by
                  intro hwc
                  have hm' : C.lbl (f v) ∈ ({x, f 1, f 6, f t} : Finset (Fin n)) := by
                    rw [← hw_out]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩
                  simp at hm'; have hcA := C.hlbl_mem (f v) hfvZ
                  rcases hm' with hx' | h1' | h6' | ht'
                  · rw [hx'] at hcA; exact C.x_not_mem_A hcA
                  · rw [← hcv_eq] at h1'; exact hcv_ne1 (hf.inj cv 1 (Or.inl hcv_le) h1_act h1')
                  · exact Finset.disjoint_left.mp C.disj_A_Z hcA (h6' ▸ hf.z_mem 6 (by decide) (by omega))
                  · have htA : f t ∈ C.A := ht' ▸ hcA
                    obtain ⟨q, hqZ, _, hqw, hq_c⟩ := C.G_adj_Z_dom hwZ (hm0.2.2.1 ▸ hf.arc 5 t (by decide) ht32 ht_b)
                    have hq6 : q = f 6 := by
                      have hqm : q ∈ ({x, f 1, f 6, f t} : Finset (Fin n)) := by
                        rw [← hw_out]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqw⟩
                      simp at hqm; rcases hqm with rfl | rfl | rfl | rfl
                      · exact (C.x_not_mem_Z hqZ).elim
                      · exact (Finset.disjoint_left.mp C.disj_A_Z (hf.label_mem 1 hm0.2.1) hqZ).elim
                      · rfl
                      · exact (Finset.disjoint_left.mp C.disj_A_Z htA hqZ).elim
                    rcases hq_c with htf | htc
                    · exact Finset.disjoint_left.mp C.disj_A_Z htA (htf ▸ hqZ)
                    · have hcf6 : C.lbl (f 6) = f 1 := by
                        have := hf.col_eq 6 (by decide) (by omega)
                        rw [hm0.2.2.2.2.2.2] at this; exact this.symm
                      rw [hq6, hcf6] at htc; exact ht1 (hf.inj t 1 ht_act h1_act htc)
                have hnot_wv : ¬ D.adj w (f v) := by
                  intro hwv
                  have hm' : f v ∈ ({x, f 1, f 6, f t} : Finset (Fin n)) := by
                    rw [← hw_out]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩
                  simp at hm'; rcases hm' with hx' | h1' | h6' | ht'
                  · exact C.x_not_mem_Z (hx' ▸ hfvZ)
                  · exact Finset.disjoint_left.mp C.disj_A_Z (hf.label_mem 1 hm0.2.1) (h1' ▸ hfvZ)
                  · have hv6 := hf.inj v 6 (Or.inr hv) h6_act h6'
                    have hn5 := hnot5 hm; rw [hv6, hm0.2.2.2.2.1] at hn5; cases hn5
                  · have hvt := hf.inj v t (Or.inr hv) ht_act ht'
                    have hn5 := hnot5 hm; rw [hvt, ht_b] at hn5; cases hn5
                have h3' := C.hD.dom_card_ge_of_not_dom_w (C.tri_of_mem_Z hfvZ) (fun h => hnot_wv h.2.2)
                have hnot2 : (({x, C.lbl (f v), f v} : Finset (Fin n)).filter fun y => D.adj w y).card ≠ 2 := by
                  have hsub : (({x, C.lbl (f v), f v} : Finset (Fin n)).filter fun y => D.adj w y) ⊆ {x} := by
                    intro y hy; simp at hy ⊢; rcases hy.1 with rfl | rfl | rfl
                    · rfl
                    · exact (hnot_wc hy.2).elim
                    · exact (hnot_wv hy.2).elim
                  have := (Finset.card_le_card hsub).trans (Finset.card_singleton x).le; omega
                simp [hnot2] at h3'; exact h3'
            omega
          · have h2 := C.hD.two_doms_of_not_dom_w (C.tri_of_mem_Z hfvZ) hw_dom; omega
    obtain ⟨u_D, huZ, hu_adj_v, hu_not_g⟩ := hex_u
    have hu_adj_cv := C.G_adj_ZZ_lbl huZ hfvZ hu_adj_v
    by_cases hex_old : ∃ u, 5 ≤ u ∧ u < N ∧ f u = u_D
    · obtain ⟨u, hu5, huN, hfu⟩ := hex_old
      have huv_ne : u ≠ v := fun heq => C.G.loopless (f v) (by rw [← hfu, heq] at hu_adj_v; exact hu_adj_v)
      have huv_not : hasArc g0 u v = false :=
        Bool.eq_false_iff.mpr fun ht => hu_not_g u hu5 huN ht hfu
      refine ihE u hu5 huN huv_ne huv_not f
        ⟨hf.n_gt, hf.n_le, hf.mc_lt, hf.cols_hi, hf.inj, hf.label_mem, hf.z_mem, hf.col_le, hf.col_eq,
         ?_, ?_,
         fun hm => by
           have hm0 := hf.mark_eq hm
           refine ⟨hm0.1, hm0.2.1, hm0.2.2.1, ?_, ?_, hm0.2.2.2.2.2.1, hm0.2.2.2.2.2.2⟩
           · simp only [hasArc, Nat.testBit_or, Bool.or_eq_true]; exact Or.inl hm0.2.2.2.1
           · simp only [hasArc, Nat.testBit_or, Bool.or_eq_true]; exact Or.inl hm0.2.2.2.2.1⟩
      · intro a b ha hb hab
        simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at hab
        rcases hab with h0 | h1 | h2
        · exact hf.arc a b ha hb h0
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hcv32 hb h1; rw [hfu, hcv_eq]; exact hu_adj_cv
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hv32 hb h2; rw [hfu]; exact hu_adj_v
      · intro a b ha hb hab
        simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at hab
        rcases hab with h0 | h1 | h2
        · exact hf.bound a b ha hb h0
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hcv32 hb h1; exact ⟨Or.inr ⟨hu5, huN⟩, Or.inl hcv_le⟩
        · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hv32 hb h2; exact ⟨Or.inr ⟨hu5, huN⟩, Or.inr hv⟩
    · push Not at hex_old
      let a_D := C.lbl u_D
      have ha_D_A := C.hlbl_mem u_D huZ
      have hfinish : ∀ k (f' : ℕ → Fin n), k < min 5 (mc + 2) → k ≠ cv →
          f' k = a_D → f' N = u_D → (∀ y, isActC N mc y → f' y = f y) →
          (∀ y z, isActC (N + 1) (max mc k) y → isActC (N + 1) (max mc k) z → f' y = f' z → y = z) →
          False := by
        intro k f' hk_lt hkne hfk hfn hfeq hinj'
        have hk16 : k < 16 := by omega
        have hN32 : N < 32 := by omega
        have hact_up : ∀ y, isActC N mc y → isActC (N + 1) (max mc k) y := fun y hy => by
          rcases hy with ha | ⟨h5, hn⟩; exact Or.inl (by omega); exact Or.inr ⟨h5, by omega⟩
        refine ihF k hk_lt hkne f'
          ⟨by have := hf.n_gt; omega, hn_cap, by have := hf.mc_lt; omega,
           shiftRight_setCol_eq_zero hk16 hf.cols_hi, hinj',
           fun a ha => by
             by_cases hal : a ≤ mc
             · rw [hfeq a (Or.inl hal)]; exact hf.label_mem a hal
             · have hka : a = k := by omega
               rw [hka, hfk]; exact ha_D_A,
           fun y hy5 hyn => by
             by_cases hyeq : y = N
             · subst hyeq; rw [hfn]; exact huZ
             · rw [hfeq y (Or.inr ⟨hy5, by omega⟩)]; exact hf.z_mem y hy5 (by omega),
           fun y hy5 hyn => by
             by_cases hyeq : y = N
             · subst hyeq; rw [colOf_setCol_eq hk16 hf.cols_hi]; omega
             · rw [colOf_setCol_ne hk16 hyeq]; have := hf.col_le y hy5 (by omega); omega,
           fun y hy5 hyn => by
             by_cases hyeq : y = N
             · subst hyeq; rw [colOf_setCol_eq hk16 hf.cols_hi, hfk, hfn]
             · rw [colOf_setCol_ne hk16 hyeq, hfeq y (Or.inr ⟨hy5, by omega⟩),
                 hfeq _ (Or.inl (hf.col_le y hy5 (by omega))), hf.col_eq y hy5 (by omega)],
           ?_, ?_,
           fun hm => by
             have hm0 := hf.mark_eq hm
             refine ⟨by omega, by omega, by rw [hfeq 5 (Or.inr ⟨by decide, by omega⟩)]; exact hm0.2.2.1,
               ?_, ?_, ?_, ?_⟩
             · simp only [hasArc, Nat.testBit_or, Bool.or_eq_true]; exact Or.inl hm0.2.2.2.1
             · simp only [hasArc, Nat.testBit_or, Bool.or_eq_true]; exact Or.inl hm0.2.2.2.2.1
             · rw [colOf_setCol_ne hk16 (by omega)]; exact hm0.2.2.2.2.2.1
             · rw [colOf_setCol_ne hk16 (by omega)]; exact hm0.2.2.2.2.2.2⟩
        · intro a b ha hb hab
          simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at hab
          rcases hab with h0 | h1 | h2 | h3
          · rw [hfeq a (hf.bound a b ha hb h0).1, hfeq b (hf.bound a b ha hb h0).2]
            exact hf.arc a b ha hb h0
          · obtain ⟨ha_eq, hb_eq⟩ := testBit_arcBit_pair hcv32 hb h1; rw [ha_eq, hb_eq]
            rw [hfn, hfeq cv (Or.inl hcv_le), hcv_eq]; exact hu_adj_cv
          · obtain ⟨ha_eq, hb_eq⟩ := testBit_arcBit_pair hv32 hb h2; rw [ha_eq, hb_eq]
            rw [hfn, hfeq v (Or.inr hv)]; exact hu_adj_v
          · obtain ⟨ha_eq, hb_eq⟩ := testBit_arcBit_pair hN32 hb h3; rw [ha_eq, hb_eq]
            rw [hfk, hfn]; exact Or.inl ⟨huZ, rfl⟩
        · intro a b ha hb hab
          simp only [hasArc, Nat.testBit_or, Bool.or_eq_true] at hab
          rcases hab with h0 | h1 | h2 | h3
          · exact ⟨hact_up a (hf.bound a b ha hb h0).1, hact_up b (hf.bound a b ha hb h0).2⟩
          · obtain ⟨ha_eq, hb_eq⟩ := testBit_arcBit_pair hcv32 hb h1; rw [ha_eq, hb_eq]
            exact ⟨Or.inr ⟨by have := hf.n_gt; omega, by omega⟩, hact_up cv (Or.inl hcv_le)⟩
          · obtain ⟨ha_eq, hb_eq⟩ := testBit_arcBit_pair hv32 hb h2; rw [ha_eq, hb_eq]
            exact ⟨Or.inr ⟨by have := hf.n_gt; omega, by omega⟩, hact_up v (Or.inr hv)⟩
          · obtain ⟨ha_eq, hb_eq⟩ := testBit_arcBit_pair hN32 hb h3; rw [ha_eq, hb_eq]
            exact ⟨Or.inl (by omega), Or.inr ⟨by have := hf.n_gt; omega, by omega⟩⟩
      by_cases hex_k : ∃ k, k ≤ mc ∧ f k = a_D
      · obtain ⟨k, hk_le, hfk⟩ := hex_k
        have hk_ne_cv : k ≠ cv := fun heq => by
          have hrev : D.adj u_D (C.lbl u_D) := by
            change D.adj u_D a_D
            rw [hfk.symm.trans (heq ▸ hcv_eq)]
            exact C.G_adj_D hu_adj_cv
          exact C.hD.hori _ _ (C.hlbl_adj u_D huZ) hrev
        let f' : ℕ → Fin n := fun y => if y = N then u_D else f y
        exact hfinish k f' (by have := hf.mc_lt; omega) hk_ne_cv
          (by simp [f', show k ≠ N by have := hf.n_gt; have := hf.mc_lt; omega, hfk])
          (by simp [f'])
          (fun y hy => by
            have hne : y ≠ N := by rcases hy with ha | ⟨_, hn⟩; have := hf.n_gt; have := hf.mc_lt; omega; omega
            simp [f', hne])
          (fun y z hy hz heq => by
            rw [max_eq_left hk_le] at hy hz
            by_cases hyn : y = N <;> by_cases hzn : z = N
            · exact hyn.trans hzn.symm
            · subst hyn; simp [f', hzn] at heq
              rcases hz with ha | ⟨h5, hn⟩
              · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ hf.label_mem z ha) huZ).elim
              · exact (hex_old z h5 (by omega) heq.symm).elim
            · subst hzn; simp [f', hyn] at heq
              rcases hy with ha | ⟨h5, hn⟩
              · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ hf.label_mem y ha) huZ).elim
              · exact (hex_old y h5 (by omega) heq).elim
            · simp [f', hyn, hzn] at heq
              exact hf.inj y z (by rcases hy with ha | ⟨h5, hn⟩; exact Or.inl ha; exact Or.inr ⟨h5, by omega⟩)
                (by rcases hz with ha | ⟨h5, hn⟩; exact Or.inl ha; exact Or.inr ⟨h5, by omega⟩) heq)
      · push Not at hex_k
        have hmc_lt4 : mc < 4 := by
          by_contra hge; have heq4 : mc = 4 := by have := hf.mc_lt; omega
          have hsub : (Finset.range 5).image f ⊆ C.A := by
            intro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
            exact hf.label_mem j (by have := Finset.mem_range.mp hj; omega)
          have hcard5 : ((Finset.range 5).image f).card = 5 := by
            rw [Finset.card_image_of_injOn (fun a ha b hb heq =>
              hf.inj a b (Or.inl (by have := Finset.mem_range.mp ha; omega))
                (Or.inl (by have := Finset.mem_range.mp hb; omega)) heq), Finset.card_range]
          have hA_eq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard5]; exact C.card_A_le_five)
          rcases Finset.mem_image.mp (hA_eq ▸ ha_D_A) with ⟨j, hj, hfj⟩
          exact hex_k j (by have := Finset.mem_range.mp hj; omega) hfj
        let k := mc + 1
        let f' : ℕ → Fin n := fun y => if y = N then u_D else if y = k then a_D else f y
        exact hfinish k f' (by omega) (by omega)
          (by simp [f', show k ≠ N by have := hf.n_gt; omega])
          (by simp [f'])
          (fun y hy => by
            have hne1 : y ≠ N := by rcases hy with ha | ⟨_, hn⟩; have := hf.n_gt; omega; omega
            have hne2 : y ≠ k := by rcases hy with ha | ⟨h5, _⟩ <;> omega
            simp [f', hne1, hne2])
          (fun y z hy hz heq => by
            have hmax : max mc k = k := by omega
            rw [hmax] at hy hz
            have hne_kn : k ≠ N := by have := hf.n_gt; omega
            by_cases hyn : y = N <;> by_cases hzn : z = N
            · exact hyn.trans hzn.symm
            · subst hyn; simp [f', hzn] at heq
              by_cases hzk : z = k
              · subst hzk; simp at heq; exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ ha_D_A) huZ).elim
              · simp [hzk] at heq; rcases hz with ha | ⟨h5, hn⟩
                · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ hf.label_mem z (by omega)) huZ).elim
                · exact (hex_old z h5 (by omega) heq.symm).elim
            · subst hzn; simp [f', hyn] at heq
              by_cases hyk : y = k
              · subst hyk; simp at heq; exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ ha_D_A) huZ).elim
              · simp [hyk] at heq; rcases hy with ha | ⟨h5, hn⟩
                · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ hf.label_mem y (by omega)) huZ).elim
                · exact (hex_old y h5 (by omega) heq).elim
            · simp [f', hyn, hzn] at heq
              by_cases hyk : y = k <;> by_cases hzk : z = k
              · exact hyk.trans hzk.symm
              · subst hyk; simp [hzk] at heq; rcases hz with ha | ⟨h5, hn⟩
                · exact (hex_k z (by omega) heq.symm).elim
                · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ ha_D_A) (hf.z_mem z h5 (by omega))).elim
              · subst hzk; simp [hyk] at heq; rcases hy with ha | ⟨h5, hn⟩
                · exact (hex_k y (by omega) heq).elim
                · exact (Finset.disjoint_left.mp C.disj_A_Z (heq ▸ ha_D_A) (hf.z_mem y h5 (by omega))).elim
              · simp [hyk, hzk] at heq
                exact hf.inj y z (by rcases hy with ha | ⟨h5, hn⟩; exact Or.inl (by omega); exact Or.inr ⟨h5, by omega⟩)
                  (by rcases hz with ha | ⟨h5, hn⟩; exact Or.inl (by omega); exact Or.inr ⟨h5, by omega⟩) heq)

private lemma hasArc_edgeBits_mem {es : EdgeList} {u v : ℕ} (hv : v < 32)
    (hbd : es.all (fun q => Nat.ble (q.2 + 1) 32) = true)
    (h : Nat.testBit (edgeBits es) (u * 32 + v) = true) : (u, v) ∈ es := by
  induction es with
  | nil => simp [edgeBits] at h
  | cons a r ih =>
    rcases a with ⟨x, y⟩
    simp only [List.all_cons, Bool.and_eq_true] at hbd
    have hy32 : y < 32 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hbd.1)
    simp only [edgeBits, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨rfl, rfl⟩ := testBit_arcBit_pair hy32 hv h1; exact List.Mem.head _
    · exact List.Mem.tail _ (ih hbd.2 h2)

/-- **Part 2 Theorem (`no_common_triangle_vertex`):**
In a one-exception counterexample with a triangle, NO vertex `x` lies on every triangle. -/
theorem no_common_triangle_vertex {n : ℕ} {D : Digraph (Fin n)} {w x : Fin n}
    (hD : OneExcData n D w)
    (htri : ∃ a b c : Fin n, IsTriangle D a b c)
    (hcommon : ∀ a b c : Fin n, IsTriangle D a b c → x = a ∨ x = b ∨ x = c) : False := by
  let C := CenterCtx.mkOfCommon hD htri hcommon
  by_cases hall2 : ∀ b ∈ C.Z, 2 ≤ (C.Z.filter fun u => C.G.adj u b).card
  · have hex_le1 : ∃ c : List (Fin n), BT.IsDirCycle C.G c ∧
        (c.filter fun v => decide (v ∈ C.A)).length ≤ 1 := by
      have hin_pos : ∀ v : {u : Fin n // u ∈ C.Z}, 1 ≤ inDeg (C.G.induce C.Z) v := by
        intro v
        have h1 : (C.Z.filter fun u => C.G.adj u v.1).card = inDeg (C.G.induce C.Z) v :=
          Finset.card_bij (fun u hu => ⟨u, (Finset.mem_filter.mp hu).1⟩)
            (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun u hu => ⟨u.1, Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
        have h2 := hall2 v.1 v.2; omega
      have hnot_acyc : ¬ AcyclicOn C.G C.Z := by
        intro hacyc
        obtain ⟨s, hsZ, hssrc⟩ := exists_source_on hacyc C.Z_nonempty
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by have := hin_pos ⟨s, hsZ⟩; omega : 0 < inDeg (C.G.induce C.Z) ⟨s, hsZ⟩)
        exact hssrc u.1 u.2 (Finset.mem_filter.mp hu).2
      unfold AcyclicOn at hnot_acyc; push Not at hnot_acyc
      obtain ⟨c0, hc0⟩ := hnot_acyc
      have ⟨hcG, hcZ⟩ := lift_dirCycle_from_induce hc0
      refine ⟨c0.map Subtype.val, hcG, ?_⟩
      have h0 : (c0.map Subtype.val).filter (fun v => decide (v ∈ C.A)) = [] := by
        rw [List.filter_eq_nil_iff]; intro v hv; simp [Finset.disjoint_right.mp C.disj_A_Z (hcZ v hv)]
      rw [h0]; simp
    have hSne : ∃ m : ℕ, ∃ c : List (Fin n), BT.IsDirCycle C.G c ∧
        (c.filter fun v => decide (v ∈ C.A)).length ≤ 1 ∧
        (c.filter fun v => decide (v ∈ C.Z)).length = m :=
      let ⟨c, hc, hA⟩ := hex_le1; ⟨_, c, hc, hA, rfl⟩
    let m := Nat.find hSne
    obtain ⟨c₀, hc₀, hA₀, hm₀⟩ := Nat.find_spec hSne
    have hmin_all : ∀ c : List (Fin n), BT.IsDirCycle C.G c →
        (c.filter fun v => decide (v ∈ C.A)).length ≤ 1 →
        m ≤ (c.filter fun v => decide (v ∈ C.Z)).length :=
      fun c hc hA => Nat.find_min' hSne ⟨c, hc, hA, rfl⟩
    have hc₀_len4 := C.G_girth_ge_four hc₀
    have hc₀_AZ : ∀ v ∈ c₀, v ∈ C.A ∨ v ∈ C.Z := fun v hv => Finset.mem_union.mp ((C.G_cycle_lift hc₀).2 v hv)
    have hlen_split : (c₀.filter fun v => decide (v ∈ C.A)).length +
        (c₀.filter fun v => decide (v ∈ C.Z)).length = c₀.length := by
      have hind : ∀ l : List (Fin n), (∀ v ∈ l, v ∈ C.A ∨ v ∈ C.Z) →
          (l.filter fun v => decide (v ∈ C.A)).length + (l.filter fun v => decide (v ∈ C.Z)).length = l.length := by
        intro l; induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro h; have hih := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
          rcases h a (by simp) with hA | hZ
          · simp [hA, Finset.disjoint_left.mp C.disj_A_Z hA]; omega
          · simp [hZ, Finset.disjoint_right.mp C.disj_A_Z hZ]; omega
      exact hind c₀ hc₀_AZ
    have hex_one_lbl : ∃ (vs : List (Fin n)), vs.length = m ∧ (∀ v ∈ vs, v ∈ C.Z) ∧ vs.Nodup ∧
        (∀ i (hi : i + 1 < vs.length), C.G.adj (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, hi⟩)) ∧
        (∀ hne : vs ≠ [], C.G.adj (vs.getLast hne) (C.lbl (vs.head hne))) := by
      have hA_cases : (c₀.filter fun v => decide (v ∈ C.A)).length = 0 ∨
          (c₀.filter fun v => decide (v ∈ C.A)).length = 1 := by omega
      rcases hA_cases with hA0 | hA1
      · have hallZ : ∀ v ∈ c₀, v ∈ C.Z := fun v hv => by
          rcases hc₀_AZ v hv with hA | hZ
          · exfalso; have hf := List.length_eq_zero_iff.mp hA0
            have : v ∈ c₀.filter (fun x => decide (x ∈ C.A)) := List.mem_filter.mpr ⟨hv, by simp [hA]⟩
            rw [hf] at this; cases this
          · exact hZ
        refine ⟨c₀, by omega, hallZ, hc₀.2.1,
          fun i hi => by
            have hh := CenterCtx.dirCycle_step_adj hc₀ i (by omega)
            convert hh using 2; exact Fin.ext (Nat.mod_eq_of_lt hi).symm,
          fun hne => C.G_adj_ZZ_lbl (hallZ _ (List.getLast_mem hne)) (hallZ _ (List.head_mem hne)) hc₀.2.2.2⟩
      · obtain ⟨a, ha_mem⟩ := List.length_pos_iff_exists_mem.mp (by omega : 0 < (c₀.filter fun v => decide (v ∈ C.A)).length)
        have ⟨ha_c, ha_A_dec⟩ := List.mem_filter.mp ha_mem
        have ha_A : a ∈ C.A := of_decide_eq_true ha_A_dec
        obtain ⟨ia, hia⟩ := List.mem_iff_get.mp ha_c
        let k := c₀.length
        have hrot_pos : 0 < k := by omega
        let rot : ℕ → Fin n := fun t => c₀.get ⟨(ia.1 + 1 + t) % k, Nat.mod_lt _ hrot_pos⟩
        let vs := (List.range (k - 1)).map rot
        have hrot_inj : ∀ t1 t2, t1 < k → t2 < k → rot t1 = rot t2 → t1 = t2 := by
          intro t1 t2 h1 h2 heq
          have hf := congrArg Fin.val ((List.nodup_iff_injective_get.mp hc₀.2.1) heq)
          change (ia.1 + 1 + t1) % k = (ia.1 + 1 + t2) % k at hf
          have hia_lt : ia.1 < k := ia.2
          have hmod_t : ∀ t, t < k → (ia.1 + 1 + t) % k =
              if ia.1 + 1 + t < k then ia.1 + 1 + t else ia.1 + 1 + t - k := fun t ht => by
            split_ifs with c
            · exact Nat.mod_eq_of_lt c
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod_t t1 h1, hmod_t t2 h2] at hf
          split_ifs at hf <;> omega
        have hrot_last : rot (k - 1) = a := by
          rw [← hia]
          exact congrArg c₀.get (Fin.ext (by
            change (ia.1 + 1 + (k - 1)) % k = ia.1
            rw [show ia.1 + 1 + (k - 1) = ia.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ia.2]))
        have hvs_Z : ∀ v ∈ vs, v ∈ C.Z := by
          intro v hv; rcases List.mem_map.mp hv with ⟨t, ht, rfl⟩
          have ht_lt := List.mem_range.mp ht
          rcases hc₀_AZ (rot t) (List.get_mem c₀ _) with hA' | hZ'
          · exfalso
            have hne_a : rot t ≠ a := fun heq => by
              have := hrot_inj t (k - 1) (by omega) (by omega) (heq.trans hrot_last.symm); omega
            have hpair_sub : ({rot t, a} : Finset (Fin n)) ⊆ (c₀.filter fun x => decide (x ∈ C.A)).toFinset := by
              intro y hy; simp at hy; rcases hy with rfl | rfl
              · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.get_mem c₀ _, by simp [hA']⟩)
              · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ha_c, by simp [ha_A]⟩)
            have hc2 := Finset.card_le_card hpair_sub
            rw [Finset.card_pair hne_a] at hc2
            have := List.toFinset_card_le (c₀.filter fun x => decide (x ∈ C.A)); omega
          · exact hZ'
        have hrot_step : ∀ t, C.G.adj (rot t) (rot (t + 1)) := fun t => by
          have hh := CenterCtx.dirCycle_step_adj hc₀ ((ia.1 + 1 + t) % k) (Nat.mod_lt _ hrot_pos)
          have heq : ((ia.1 + 1 + t) % k + 1) % k = (ia.1 + 1 + (t + 1)) % k := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          convert hh using 2; exact Fin.ext heq.symm
        have ha_eq : a = C.lbl (rot 0) := by
          have hstep := hrot_step (k - 1); rw [hrot_last] at hstep
          have heq0 : rot (k - 1 + 1) = rot 0 :=
            congrArg c₀.get (Fin.ext (by
              change (ia.1 + 1 + (k - 1 + 1)) % k = (ia.1 + 1 + 0) % k
              rw [show ia.1 + 1 + (k - 1 + 1) = (ia.1 + 1 + 0) + k by omega, Nat.add_mod_right]))
          rw [heq0] at hstep
          exact C.G_adj_AZ_eq ha_A (hvs_Z (rot 0) (List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩)) hstep
        refine ⟨vs, by simp [vs]; omega, hvs_Z,
          (List.nodup_map_iff_inj_on List.nodup_range).mpr fun t1 ht1 t2 ht2 heq =>
            hrot_inj t1 t2 (by have := List.mem_range.mp ht1; omega) (by have := List.mem_range.mp ht2; omega) heq,
          fun i hi => by
            have hi' : i + 1 < k - 1 := by simp [vs] at hi; exact hi
            have hgi : vs.get ⟨i, by simp [vs]; omega⟩ = rot i := by simp [vs]
            have hgip : vs.get ⟨i + 1, hi⟩ = rot (i + 1) := by simp [vs]
            rw [hgi, hgip]; exact hrot_step i,
          fun hne => by
            have hlast : vs.getLast hne = rot (k - 2) := by
              rw [List.getLast_eq_getElem]; simp [vs, show k - 1 - 1 = k - 2 by omega]
            have hhead : vs.head hne = rot 0 := by rw [List.head_eq_getElem]; simp [vs]
            rw [hlast, hhead, ← ha_eq, ← hrot_last]
            convert hrot_step (k - 2) using 2; omega⟩
    obtain ⟨vs, hvs_len, hvs_Z, hvs_nd, hvs_step, hvs_cl⟩ := hex_one_lbl
    have hm_ge3 : 3 ≤ m := by omega
    have hlbl_inj_vs : ∀ i j (hi : i < vs.length) (hj : j < vs.length),
        C.lbl (vs.get ⟨i, hi⟩) = C.lbl (vs.get ⟨j, hj⟩) → i = j := by
      intro i j hi hj hlbl_eq
      by_contra hne_ij
      wlog hlt : i < j generalizing i j hi hj
      · exact this j i hj hi hlbl_eq.symm (Ne.symm hne_ij) (by omega)
      let d := j - i
      have hd_pos : 0 < d := by omega
      have hdm : d < m := by omega
      have hvs_pos : 0 < vs.length := by omega
      let seg := (List.range d).map fun t => vs.get ⟨(i + t) % vs.length, Nat.mod_lt _ hvs_pos⟩
      let a := C.lbl (vs.get ⟨i, hi⟩)
      have ha_A := C.hlbl_mem _ (hvs_Z _ (List.get_mem vs ⟨i, hi⟩))
      have hseg_nd : seg.Nodup :=
        (List.nodup_map_iff_inj_on List.nodup_range).mpr fun t1 ht1 t2 ht2 heq => by
          have h1 := List.mem_range.mp ht1
          have h2 := List.mem_range.mp ht2
          have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hvs_nd) heq)
          change (i + t1) % vs.length = (i + t2) % vs.length at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      have ha_not_seg : a ∉ seg := fun hm => by
        rcases List.mem_map.mp hm with ⟨t, _, heq⟩
        have hz := hvs_Z _ (List.get_mem vs ⟨(i + t) % vs.length, Nat.mod_lt _ hvs_pos⟩); rw [heq] at hz
        exact Finset.disjoint_left.mp C.disj_A_Z ha_A hz
      have hnd_cyc : (seg ++ [a]).Nodup := List.nodup_append.mpr
        ⟨hseg_nd, List.nodup_singleton a, fun v h1 w h2 => by
          rw [List.mem_singleton] at h2; subst h2; exact fun h => ha_not_seg (h ▸ h1)⟩
      have hwk : IsDirWalk C.G (seg ++ [a]) := by
        have hw_tail : ∀ (start len : ℕ), start + len = d → len ≥ 1 →
            IsDirWalk C.G (((List.range len).map fun t =>
              vs.get ⟨(i + start + t) % vs.length, Nat.mod_lt _ hvs_pos⟩) ++ [a]) := by
          intro start len; induction len generalizing start with
          | zero => intro _ h1; omega
          | succ len ih =>
            intro hsum _
            rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
            cases len with
            | zero =>
              simp only [List.range_zero, List.map_nil, List.nil_append, IsDirWalk, and_true, Nat.add_zero]
              have hst := hvs_step (i + start) (by omega)
              have h1_eq' : (i + start) % vs.length = i + start := Nat.mod_eq_of_lt (by omega)
              have hlast_eq : (⟨i + start + 1, by omega⟩ : Fin vs.length) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
              have hl := C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs _)) (hvs_Z _ (List.get_mem vs _)) hst
              rw [hlast_eq, ← hlbl_eq] at hl
              simpa [a, h1_eq'] using hl
            | succ r =>
              have hrest := ih (start + 1) (by omega) (by omega)
              simp only [Nat.add_zero]
              have hrew : ((List.range (r + 1)).map ((fun t =>
                    vs.get ⟨(i + start + t) % vs.length, Nat.mod_lt _ hvs_pos⟩) ∘ Nat.succ)) =
                  ((List.range (r + 1)).map fun t =>
                    vs.get ⟨(i + (start + 1) + t) % vs.length, Nat.mod_lt _ hvs_pos⟩) := by
                apply List.map_congr_left; intro t _; dsimp [Function.comp]
                exact congrArg vs.get (Fin.ext (by change (i + start + (t + 1)) % vs.length = (i + (start + 1) + t) % vs.length; congr 1; omega))
              rw [hrew]
              have hhd : ((List.range (r + 1)).map fun t =>
                    vs.get ⟨(i + (start + 1) + t) % vs.length, Nat.mod_lt _ hvs_pos⟩) ++ [a] =
                  vs.get ⟨(i + (start + 1)) % vs.length, Nat.mod_lt _ hvs_pos⟩ ::
                    (((List.range r).map fun t =>
                      vs.get ⟨(i + (start + 1 + 1) + t) % vs.length, Nat.mod_lt _ hvs_pos⟩) ++ [a]) := by
                rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
                simp only [Nat.add_zero]; congr 2; apply List.map_congr_left; intro t _; dsimp [Function.comp]
                exact congrArg vs.get (Fin.ext (by change (i + (start + 1) + (t + 1)) % vs.length = (i + (start + 1 + 1) + t) % vs.length; congr 1; omega))
              rw [hhd] at hrest ⊢
              refine ⟨?_, hrest⟩
              have hst := hvs_step (i + start) (by omega)
              have h1_eq : (⟨(i + start) % vs.length, Nat.mod_lt _ hvs_pos⟩ : Fin vs.length) = ⟨i + start, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              have h2_eq : (⟨(i + (start + 1)) % vs.length, Nat.mod_lt _ hvs_pos⟩ : Fin vs.length) = ⟨i + start + 1, by omega⟩ :=
                Fin.ext (by change (i + (start + 1)) % vs.length = i + start + 1; rw [Nat.mod_eq_of_lt (by omega)]; omega)
              rw [h1_eq, h2_eq]; exact hst
        simpa [seg] using hw_tail 0 d (by omega) (by omega)
      have hne_cyc : seg ++ [a] ≠ [] := by simp
      have hcyc : BT.IsDirCycle C.G (seg ++ [a]) := by
        refine ⟨hne_cyc, hnd_cyc, hwk, ?_⟩
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil a []), List.getLast_singleton,
          List.head_append_of_ne_nil (by simp [seg]; omega)]
        simp only [seg, List.head_eq_getElem, List.getElem_map, List.getElem_range, Nat.add_zero]
        rw [show (⟨i % vs.length, Nat.mod_lt _ hvs_pos⟩ : Fin vs.length) = ⟨i, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]
        exact Or.inl ⟨hvs_Z _ (List.get_mem vs ⟨i, hi⟩), rfl⟩
      have hA_cnt : ((seg ++ [a]).filter fun v => decide (v ∈ C.A)).length ≤ 1 := by
        rw [List.filter_append]
        have hf0 : seg.filter (fun v => decide (v ∈ C.A)) = [] := by
          rw [List.filter_eq_nil_iff]; intro v hv
          rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
          simp [Finset.disjoint_right.mp C.disj_A_Z (hvs_Z _ (List.getElem_mem (Nat.mod_lt _ hvs_pos)))]
        rw [hf0, List.nil_append]
        exact List.length_filter_le _ _
      have hZ_cnt : ((seg ++ [a]).filter fun v => decide (v ∈ C.Z)).length = d := by
        rw [List.filter_append]
        have hfZ : seg.filter (fun v => decide (v ∈ C.Z)) = seg := by
          rw [List.filter_eq_self]; intro v hv
          rcases List.mem_map.mp hv with ⟨t, _, rfl⟩
          simp [hvs_Z _ (List.getElem_mem (Nat.mod_lt _ hvs_pos))]
        rw [hfZ]
        have hnotZ : a ∉ C.Z := Finset.disjoint_left.mp C.disj_A_Z ha_A
        have hfZa : ([a].filter fun v => decide (v ∈ C.Z)) = [] := by simp [hnotZ]
        rw [hfZa, List.append_nil]
        simp [seg]
      have := hmin_all (seg ++ [a]) hcyc hA_cnt; omega
    have hm_le5 : m ≤ 5 := by
      have hsub : (List.range m).toFinset.image (fun i =>
          if hi : i < vs.length then C.lbl (vs.get ⟨i, hi⟩) else x) ⊆ C.A := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
        have him : i < vs.length := by have := List.mem_range.mp (List.mem_toFinset.mp hi); omega
        simp [him]; exact C.hlbl_mem _ (hvs_Z _ (List.get_mem vs ⟨i, him⟩))
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (fun i hi j hj heq => by
          have hi' : i < vs.length := by have := List.mem_range.mp (List.mem_toFinset.mp hi); omega
          have hj' : j < vs.length := by have := List.mem_range.mp (List.mem_toFinset.mp hj); omega
          simp [hi', hj'] at heq; exact hlbl_inj_vs i j hi' hj' heq),
        List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hcard
      exact hcard.trans C.card_A_le_five
    let f : ℕ → Fin n := fun i =>
      if h : i < m then C.lbl (vs.get ⟨i, by omega⟩)
      else if h2 : 5 ≤ i ∧ i < 5 + m then vs.get ⟨i - 5, by omega⟩
      else x
    have hf_inj : ∀ u v, isActC (5 + m) (m - 1) u → isActC (5 + m) (m - 1) v → f u = f v → u = v := by
      intro u v hu hv heq
      have hu' : u < m ∨ (5 ≤ u ∧ u < 5 + m) := by rcases hu with h | h; exact Or.inl (by omega); exact Or.inr h
      have hv' : v < m ∨ (5 ≤ v ∧ v < 5 + m) := by rcases hv with h | h; exact Or.inl (by omega); exact Or.inr h
      rcases hu' with huA | ⟨hu5, huN⟩ <;> rcases hv' with hvA | ⟨hv5, hvN⟩
      · simp [f, huA, hvA] at heq; exact hlbl_inj_vs u v (by omega) (by omega) heq
      · exfalso; simp [f, huA, hv5, hvN, show ¬ v < m by omega] at heq
        have hu_A' : C.lbl vs[u] ∈ C.A := C.hlbl_mem _ (hvs_Z _ (List.getElem_mem (by omega)))
        have hv_Z' : vs[v - 5] ∈ C.Z := hvs_Z _ (List.getElem_mem (by omega))
        exact Finset.disjoint_left.mp C.disj_A_Z (heq ▸ hu_A') hv_Z'
      · exfalso; simp [f, hvA, hu5, huN, show ¬ u < m by omega] at heq
        have hv_A' : C.lbl vs[v] ∈ C.A := C.hlbl_mem _ (hvs_Z _ (List.getElem_mem (by omega)))
        have hu_Z' : vs[u - 5] ∈ C.Z := hvs_Z _ (List.getElem_mem (by omega))
        exact Finset.disjoint_left.mp C.disj_A_Z (heq.symm ▸ hv_A') hu_Z'
      · simp [f, hu5, huN, hv5, hvN, show ¬ u < m by omega, show ¬ v < m by omega] at heq
        have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hvs_nd) heq); dsimp at this; omega
    have hlbl_f : ∀ a, a ≤ m - 1 → f a ∈ C.A := fun a ha => by
      simp [f, show a < m by omega]; exact C.hlbl_mem _ (hvs_Z _ (List.get_mem vs _))
    have hz_f : ∀ v, 5 ≤ v → v < 5 + m → f v ∈ C.Z := fun v hv5 hvN => by
      simp [f, hv5, hvN, show ¬ v < m by omega]; exact hvs_Z _ (List.get_mem vs _)
    have hne_vs : vs ≠ [] := by intro h; simp [h] at hvs_len; omega
    have hcl_raw := hvs_cl hne_vs
    rw [List.getLast_eq_getElem, List.head_eq_getElem] at hcl_raw
    have mk_init (es0 : EdgeList) (cols0 g0 : ℕ)
        (hcol_eq_0 : ∀ v, 5 ≤ v → v < 5 + m → f (colOf cols0 v) = C.lbl (f v))
        (hcol_le_0 : ∀ v, 5 ≤ v → v < 5 + m → colOf cols0 v ≤ m - 1)
        (hcols_hi0 : (cols0 >>> (4 * (5 + m))) = 0)
        (hg0 : g0 = edgeBits es0)
        (hbd32 : es0.all (fun q => Nat.ble (q.2 + 1) 32) = true)
        (harc0 : ∀ u v, (u, v) ∈ es0 → C.G.adj (f u) (f v))
        (hbd0 : ∀ u v, (u, v) ∈ es0 → isActC (5 + m) (m - 1) u ∧ isActC (5 + m) (m - 1) v)
        (hdead : CenterDead false m (5 + m) (m - 1) cols0 g0) : False :=
      CenterDead.sound C hmin_all (fun _ => hall2) hdead f
        ⟨by omega, by omega, by omega, hcols_hi0, hf_inj, hlbl_f, hz_f, hcol_le_0, hcol_eq_0,
         fun u v _ hv huv => harc0 u v (hasArc_edgeBits_mem hv hbd32 (hg0 ▸ huv)),
         fun u v _ hv huv => hbd0 u v (hasArc_edgeBits_mem hv hbd32 (hg0 ▸ huv)),
         fun h => by cases h⟩
    have hlbl_g : ∀ u (hu : u < vs.length), C.G.adj (C.lbl (vs.get ⟨u, hu⟩)) (vs.get ⟨u, hu⟩) :=
      fun u hu => Or.inl ⟨hvs_Z _ (List.get_mem vs ⟨u, hu⟩), rfl⟩
    have hm_cases : m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hm_cases with hm3 | hm4 | hm5
    · exact mk_init [(0, 5), (5, 1), (5, 6), (1, 6), (6, 2), (6, 7), (2, 7), (7, 0)]
        (2 <<< 28 ||| 1 <<< 24) _
        (fun v h5 hn => by rw [hm3] at hn; interval_cases v <;> simp [f, colOf, hm3])
        (fun v h5 hn => by rw [hm3] at hn ⊢; interval_cases v <;> decide)
        (by rw [hm3]; decide) rfl rfl
        (fun u v huv => by
          simp at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [f, hm3] using hlbl_g 0 (by omega)
          · simpa [f, hm3] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨0, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨1, by omega⟩)) (hvs_step 0 (by omega))
          · simpa [f, hm3] using hvs_step 0 (by omega)
          · simpa [f, hm3] using hlbl_g 1 (by omega)
          · simpa [f, hm3] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨1, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨2, by omega⟩)) (hvs_step 1 (by omega))
          · simpa [f, hm3] using hvs_step 1 (by omega)
          · simpa [f, hm3] using hlbl_g 2 (by omega)
          · simpa [f, hm3, show vs.length - 1 = 2 by omega] using hcl_raw)
        (fun u v huv => by
          simp at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by unfold isActC; omega, by unfold isActC; omega⟩)
        (by rw [hm3]; exact c3_dead)
    · exact mk_init [(0, 5), (5, 1), (5, 6), (1, 6), (6, 2), (6, 7), (2, 7), (7, 3), (7, 8), (3, 8), (8, 0)]
        (3 <<< 32 ||| 2 <<< 28 ||| 1 <<< 24) _
        (fun v h5 hn => by rw [hm4] at hn; interval_cases v <;> simp [f, colOf, hm4])
        (fun v h5 hn => by rw [hm4] at hn ⊢; interval_cases v <;> decide)
        (by rw [hm4]; decide) rfl rfl
        (fun u v huv => by
          simp at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [f, hm4] using hlbl_g 0 (by omega)
          · simpa [f, hm4] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨0, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨1, by omega⟩)) (hvs_step 0 (by omega))
          · simpa [f, hm4] using hvs_step 0 (by omega)
          · simpa [f, hm4] using hlbl_g 1 (by omega)
          · simpa [f, hm4] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨1, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨2, by omega⟩)) (hvs_step 1 (by omega))
          · simpa [f, hm4] using hvs_step 1 (by omega)
          · simpa [f, hm4] using hlbl_g 2 (by omega)
          · simpa [f, hm4] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨2, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨3, by omega⟩)) (hvs_step 2 (by omega))
          · simpa [f, hm4] using hvs_step 2 (by omega)
          · simpa [f, hm4] using hlbl_g 3 (by omega)
          · simpa [f, hm4, show vs.length - 1 = 3 by omega] using hcl_raw)
        (fun u v huv => by
          simp at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by unfold isActC; omega, by unfold isActC; omega⟩)
        (by rw [hm4]; exact c4_dead)
    · exact mk_init [(0, 5), (5, 1), (5, 6), (1, 6), (6, 2), (6, 7), (2, 7), (7, 3), (7, 8), (3, 8), (8, 4), (8, 9), (4, 9), (9, 0)]
        (4 <<< 36 ||| 3 <<< 32 ||| 2 <<< 28 ||| 1 <<< 24) _
        (fun v h5 hn => by rw [hm5] at hn; interval_cases v <;> simp [f, colOf, hm5])
        (fun v h5 hn => by rw [hm5] at hn ⊢; interval_cases v <;> decide)
        (by rw [hm5]; decide) rfl rfl
        (fun u v huv => by
          simp at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simpa [f, hm5] using hlbl_g 0 (by omega)
          · simpa [f, hm5] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨0, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨1, by omega⟩)) (hvs_step 0 (by omega))
          · simpa [f, hm5] using hvs_step 0 (by omega)
          · simpa [f, hm5] using hlbl_g 1 (by omega)
          · simpa [f, hm5] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨1, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨2, by omega⟩)) (hvs_step 1 (by omega))
          · simpa [f, hm5] using hvs_step 1 (by omega)
          · simpa [f, hm5] using hlbl_g 2 (by omega)
          · simpa [f, hm5] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨2, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨3, by omega⟩)) (hvs_step 2 (by omega))
          · simpa [f, hm5] using hvs_step 2 (by omega)
          · simpa [f, hm5] using hlbl_g 3 (by omega)
          · simpa [f, hm5] using C.G_adj_ZZ_lbl (hvs_Z _ (List.get_mem vs ⟨3, by omega⟩)) (hvs_Z _ (List.get_mem vs ⟨4, by omega⟩)) (hvs_step 3 (by omega))
          · simpa [f, hm5] using hvs_step 3 (by omega)
          · simpa [f, hm5] using hlbl_g 4 (by omega)
          · simpa [f, hm5, show vs.length - 1 = 4 by omega] using hcl_raw)
        (fun u v huv => by
          simp at huv; rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by unfold isActC; omega, by unfold isActC; omega⟩)
        (by rw [hm5]; exact c5_dead)
  · push Not at hall2
    obtain ⟨b, hbZ, hlt2⟩ := hall2
    rw [C.G_inZ_eq_triDoms hbZ] at hlt2
    have hw_dom : D.adj w x ∧ D.adj w (C.lbl b) ∧ D.adj w b := by
      by_contra hnot; have := C.hD.two_doms_of_not_dom_w (C.tri_of_mem_Z hbZ) hnot; omega
    have hwZ := C.dom_mem_Z hbZ hw_dom.2.1 hw_dom.2.2 hw_dom.1
    have hlbl_ne : C.lbl w ≠ C.lbl b := fun heq => C.hD.hori _ _ (heq ▸ C.hlbl_adj w hwZ) hw_dom.2.1
    have hwb_ne : w ≠ b := fun heq => D.loopless b (heq ▸ hw_dom.2.2)
    have hdisj : ∀ z ∈ C.Z, ∀ a ∈ C.A, z ≠ a := fun z hz a ha h =>
      Finset.disjoint_left.mp C.disj_A_Z ha (h ▸ hz)
    let f : ℕ → Fin n := fun i => match i with | 0 => C.lbl w | 1 => C.lbl b | 5 => w | 6 => b | _ => x
    have hmin3 : ∀ c : List (Fin n), BT.IsDirCycle C.G c →
        (c.filter fun v => decide (v ∈ C.A)).length ≤ 1 →
        3 ≤ (c.filter fun v => decide (v ∈ C.Z)).length := by
      intro c hc hA1
      have h4 := C.G_girth_ge_four hc
      have hspl : (c.filter fun v => decide (v ∈ C.A)).length +
          (c.filter fun v => decide (v ∈ C.Z)).length = c.length := by
        have hind : ∀ l : List (Fin n), (∀ v ∈ l, v ∈ C.A ∨ v ∈ C.Z) →
            (l.filter fun v => decide (v ∈ C.A)).length + (l.filter fun v => decide (v ∈ C.Z)).length = l.length := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a rest ih =>
            intro hh; have hih := ih (fun v hv => hh v (List.mem_cons_of_mem _ hv))
            rcases hh a (by simp) with hA | hZ
            · simp [hA, Finset.disjoint_left.mp C.disj_A_Z hA]; omega
            · simp [hZ, Finset.disjoint_right.mp C.disj_A_Z hZ]; omega
        exact hind c fun v hv => Finset.mem_union.mp ((C.G_cycle_lift hc).2 v hv)
      omega
    have hg_m : ∀ cols_val g_val : ℕ, cols_val = (1 <<< 24) →
        g_val = edgeBits [(0, 5), (1, 6), (5, 1), (5, 6)] →
        CenterDead true 3 7 1 cols_val g_val → False := by
      intro cols_val g_val hcols_e hg_e hdead
      refine CenterDead.sound C hmin3 (fun h => by cases h) hdead f
        ⟨by decide, by decide, by decide, by rw [hcols_e]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
         fun _ => ⟨by decide, by decide, rfl, by rw [hg_e]; decide, by rw [hg_e]; decide, by rw [hcols_e]; decide, by rw [hcols_e]; decide⟩⟩
      · intro u v hu hv heq
        have hact : ∀ t, isActC 7 1 t → t = 0 ∨ t = 1 ∨ t = 5 ∨ t = 6 := by
          intro t ht; rcases ht with ha | ⟨h5, hn⟩ <;> omega
        rcases hact u hu with rfl | rfl | rfl | rfl <;> rcases hact v hv with rfl | rfl | rfl | rfl <;> simp [f] at heq ⊢
        all_goals first
          | exact absurd heq hlbl_ne | exact absurd heq.symm hlbl_ne
          | exact absurd heq hwb_ne | exact absurd heq.symm hwb_ne
          | exact absurd heq.symm (hdisj w hwZ _ (C.hlbl_mem w hwZ))
          | exact absurd heq (hdisj w hwZ _ (C.hlbl_mem w hwZ))
          | exact absurd heq.symm (hdisj b hbZ _ (C.hlbl_mem w hwZ))
          | exact absurd heq (hdisj b hbZ _ (C.hlbl_mem w hwZ))
          | exact absurd heq.symm (hdisj w hwZ _ (C.hlbl_mem b hbZ))
          | exact absurd heq (hdisj w hwZ _ (C.hlbl_mem b hbZ))
          | exact absurd heq.symm (hdisj b hbZ _ (C.hlbl_mem b hbZ))
          | exact absurd heq (hdisj b hbZ _ (C.hlbl_mem b hbZ))
      · intro a ha; interval_cases a <;> simp [f, C.hlbl_mem w hwZ, C.hlbl_mem b hbZ]
      · intro v h5 hn; interval_cases v <;> simp [f, hwZ, hbZ]
      · intro v h5 hn; rw [hcols_e]; interval_cases v <;> decide
      · intro v h5 hn; rw [hcols_e]; interval_cases v <;> simp [f, colOf]
      · intro u v _ hv huv
        unfold hasArc at huv; rw [hg_e] at huv
        have hm_e : (u, v) ∈ ([(0, 5), (1, 6), (5, 1), (5, 6)] : EdgeList) :=
          hasArc_edgeBits_mem hv (by decide) huv
        simp at hm_e; rcases hm_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hwZ, rfl⟩
        · exact Or.inl ⟨hbZ, rfl⟩
        · exact Or.inr ⟨hwZ, b, hbZ, hw_dom.2.1, hw_dom.2.2, Or.inr rfl⟩
        · exact Or.inr ⟨hwZ, b, hbZ, hw_dom.2.1, hw_dom.2.2, Or.inl rfl⟩
      · intro u v _ hv huv
        unfold hasArc at huv; rw [hg_e] at huv
        have hm_e : (u, v) ∈ ([(0, 5), (1, 6), (5, 1), (5, 6)] : EdgeList) :=
          hasArc_edgeBits_mem hv (by decide) huv
        simp at hm_e; rcases hm_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by unfold isActC; omega, by unfold isActC; omega⟩
    exact hg_m _ _ (by decide) (by decide) cm_dead

end Part2B

/-! ## Section 6: Main Theorem — Intersecting-Triangles Elimination -/

/-- **Astra #136 §2 Main Theorem (`no_intersecting_triangles_one_exception`):**
No finite nonempty oriented, arc-dominated digraph `D` on `Fin n` with one vertex `w` of
out-degree `4`, all other vertices of out-degree `5`, minimum in-degree `≥ 1`, and no three
vertex-disjoint directed cycles can have a nonempty pairwise-intersecting family of triangles. -/
theorem no_intersecting_triangles_one_exception
    (n : ℕ) (D : Digraph (Fin n)) (w : Fin n)
    (hn : 0 < n)
    (hout_w : outDeg D w = 4)
    (hout_hi : ∀ v : Fin n, v ≠ w → outDeg D v = 5)
    (hin1 : ∀ v : Fin n, 1 ≤ inDeg D v)
    (hno3 : ¬ HasKDisjointDirCycles D 3)
    (hori : IsOriented D)
    (hdom : IsArcDominated D)
    (htri : ∃ a b c : Fin n, IsTriangle D a b c)
    (hinter : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ¬ Disjoint ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂}) :
    False := by
  have hD : OneExcData n D w := ⟨hn, hout_w, hout_hi, hin1, hno3, hori, hdom⟩
  obtain ⟨x, hx⟩ := exists_common_triangle_vertex hD htri hinter
  exact no_common_triangle_vertex hD htri hx

end DATG.Targets.BT.K3OneExceptionCenter

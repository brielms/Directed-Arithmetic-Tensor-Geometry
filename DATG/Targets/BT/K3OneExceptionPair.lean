/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.BT.K3OneExceptionBase

/-!
# DATG.Targets.BT.K3OneExceptionPair — Disjoint-Triangles Branch (`e = 1`, Pure Analytic)

McCuaig-free, search-free, 100% pure-analytic elimination of the disjoint-triangles branch
of `bermond_thomassen_k3_one_exception` (§3 of Astra 136 Round 3):

1. `cross_restriction_at_most_one_full`: for any disjoint triangles `A, B`, at most one vertex
   of `B` sends arcs to all three vertices of `A`.
2. `exists_terminal_disjoint_pair`: high-sink exchange terminates (5-case fixed-position proof)
   at a pair whose complementary DAG has `w` as its unique sink.
3. `prefix_weak_triangle_structure` (Equation (3)): for any disjoint pair `(A, B)` with
   `O(w) ⊆ A ∪ B`, every `p ∈ R` strictly before the first strong-triangle vertex has at most
   one exit in `A ∪ B`, and every triangle through `p` has the exact cross form
   `p → a → b → p` with `a⁻, b⁻ ∈ U({p, a, b})` and `w → a, b`.
4. `exists_strong_triangle_meeting_R` & `first_strong_triangle_form`.
5. `second_pair_forces_unique_hit` (Equation (4)): `O(w) = {a} ∪ B`.
6. `c_not_adj_w`: `¬ D.adj c w`.
7. `MinCEK3One.no_disjoint_triangles`: contradiction via `C_w` through `u`.
-/

namespace DATG.Targets.BT.K3OneException

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Targets.BT
open DATG.Targets.BT.ExactK3
open DATG.Targets.BT.K3OneException.MinCEK3One

/-! ## Section 1: Triangle & Labeled-Pair Helpers -/

lemma tri_card_triple {V : Type*} [DecidableEq V] {D : Digraph V} {a b c : V}
    (ht : IsTriangle D a b c) : ({a, b, c} : Finset V).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [ht.1, ht.2.2.1.symm]), Finset.card_pair ht.2.1]

lemma tri_pair_in_tri {V : Type*} [DecidableEq V] {D : Digraph V}
    (hori : IsOriented D) {a b c x y : V} (ht : IsTriangle D a b c)
    (hx : x ∈ ({a, b, c} : Finset V)) (hy : y ∈ ({a, b, c} : Finset V))
    (hxy : D.adj x y) :
    ∃ z : V, IsTriangle D x y z ∧ ({x, y, z} : Finset V) = {a, b, c} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> subst hx <;> subst hy
  · exact absurd hxy (D.loopless _)
  · exact ⟨c, ht, rfl⟩
  · exact absurd hxy (hori _ _ ht.2.2.2.2.2)
  · exact absurd hxy (hori _ _ ht.2.2.2.1)
  · exact absurd hxy (D.loopless _)
  · exact ⟨a, ht.rot1, by ext v; simp; tauto⟩
  · exact ⟨b, ht.rot2, by ext v; simp; tauto⟩
  · exact absurd hxy (hori _ _ ht.2.2.2.2.1)
  · exact absurd hxy (D.loopless _)

lemma tri_elem_pred_succ {V : Type*} [DecidableEq V] {D : Digraph V}
    {a b c x : V} (ht : IsTriangle D a b c) (hx : x ∈ ({a, b, c} : Finset V)) :
    ∃ xm xp : V, IsTriangle D xm x xp ∧ ({xm, x, xp} : Finset V) = {a, b, c} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> subst hx
  · exact ⟨c, b, ht.rot2, by ext v; simp; tauto⟩
  · exact ⟨a, c, ht, rfl⟩
  · exact ⟨b, a, ht.rot1, by ext v; simp; tauto⟩

lemma tri_two_distinct_rot {V : Type*} [DecidableEq V] {D : Digraph V}
    {a b c x y : V} (ht : IsTriangle D a b c)
    (hx : x ∈ ({a, b, c} : Finset V)) (hy : y ∈ ({a, b, c} : Finset V)) (hne : x ≠ y) :
    ∃ r0 r1 r2 : V, IsTriangle D r0 r1 r2 ∧ ({r0, r1, r2} : Finset V) = {a, b, c} ∧
      ({r0, r1} : Finset V) = {x, y} := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  · exact absurd (hx.trans hy.symm) hne
  · exact ⟨a, b, c, ht, rfl, by rw [hx, hy]⟩
  · exact ⟨c, a, b, ht.rot2, by ext v; simp; tauto, by rw [hx, hy, Finset.pair_comm]⟩
  · exact ⟨a, b, c, ht, rfl, by rw [hx, hy, Finset.pair_comm]⟩
  · exact absurd (hx.trans hy.symm) hne
  · exact ⟨b, c, a, ht.rot1, by ext v; simp; tauto, by rw [hx, hy]⟩
  · exact ⟨c, a, b, ht.rot2, by ext v; simp; tauto, by rw [hx, hy]⟩
  · exact ⟨b, c, a, ht.rot1, by ext v; simp; tauto, by rw [hx, hy, Finset.pair_comm]⟩
  · exact absurd (hx.trans hy.symm) hne

lemma IsTriangle.mem_toFinset_iff {V : Type*} [DecidableEq V] {a b c v : V} :
    v ∈ [a, b, c].toFinset ↔ v ∈ ({a, b, c} : Finset V) := by
  simp

lemma mem_univPreds_of_forall {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {a b c z : V} (h : ∀ x ∈ ({a, b, c} : Finset V), D.adj z x) :
    z ∈ univPreds D a b c :=
  mem_univPreds.mpr ⟨h a (by simp), h b (by simp), h c (by simp)⟩

/-- Helper: cyclic adjacency in a triangle indexed by `Fin 3`. -/
lemma tri_adj_fin3 {V : Type*} {D : Digraph V} {g : Fin 3 → V}
    (ht : IsTriangle D (g 0) (g 1) (g 2)) (j : Fin 3) :
    D.adj (g j) (g (j + 1)) := by
  fin_cases j
  · exact ht.2.2.2.1
  · exact ht.2.2.2.2.1
  · exact ht.2.2.2.2.2

/-- Disjointness of two triangles implies the complement is acyclic in `MinCEK3One`. -/
lemma MinCEK3One.acyclicOn_compl_pair {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {a0 a1 a2 b0 b1 b2 : Fin n}
    (hA : IsTriangle D a0 a1 a2) (hB : IsTriangle D b0 b1 b2)
    (hdisj : Disjoint ({a0, a1, a2} : Finset (Fin n)) {b0, b1, b2}) :
    AcyclicOn D (Finset.univ \ ({a0, a1, a2} ∪ {b0, b1, b2})) := by
  have heq : [a0, a1, a2].toFinset ∪ [b0, b1, b2].toFinset = {a0, a1, a2} ∪ {b0, b1, b2} := by
    ext v; simp
  rw [← heq]
  refine h.acyclicOn_compl_of_two_disjoint hA.isDirCycle hB.isDirCycle fun v hv1 hv2 => ?_
  exact Finset.disjoint_left.mp hdisj (by simpa using hv1) (by simpa using hv2)

/-- Labeled pair of vertex-disjoint directed triangles. -/
def IsLabDisjPair {n : ℕ} (D : Digraph (Fin n)) (s : Fin 2 → Fin 3 → Fin n) : Prop :=
  (∀ i : Fin 2, IsTriangle D (s i 0) (s i 1) (s i 2)) ∧
  Disjoint ({s 0 0, s 0 1, s 0 2} : Finset (Fin n)) {s 1 0, s 1 1, s 1 2}

/-- The 6-vertex set occupied by a labeled pair. -/
def pairSet {n : ℕ} (s : Fin 2 → Fin 3 → Fin n) : Finset (Fin n) :=
  ({s 0 0, s 0 1, s 0 2} : Finset (Fin n)) ∪ {s 1 0, s 1 1, s 1 2}

lemma mem_pairSet_iff {n : ℕ} {s : Fin 2 → Fin 3 → Fin n} {v : Fin n} :
    v ∈ pairSet s ↔ ∃ p : Fin 2 × Fin 3, s p.1 p.2 = v := by
  constructor
  · intro hv
    simp only [pairSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact ⟨(0, 0), rfl⟩
    · exact ⟨(0, 1), rfl⟩
    · exact ⟨(0, 2), rfl⟩
    · exact ⟨(1, 0), rfl⟩
    · exact ⟨(1, 1), rfl⟩
    · exact ⟨(1, 2), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [pairSet]

lemma IsLabDisjPair.injective {n : ℕ} {D : Digraph (Fin n)} {s : Fin 2 → Fin 3 → Fin n}
    (hs : IsLabDisjPair D s) : Function.Injective (fun p : Fin 2 × Fin 3 => s p.1 p.2) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have h0 := hs.1 0
  have h1 := hs.1 1
  have hd : ∀ x ∈ ({s 0 0, s 0 1, s 0 2} : Finset (Fin n)),
      x ∉ ({s 1 0, s 1 1, s 1 2} : Finset (Fin n)) := Finset.disjoint_left.mp hs.2
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
  all_goals dsimp at heq
  all_goals first
    | rfl
    | exact absurd heq h0.1
    | exact absurd heq.symm h0.1
    | exact absurd heq h0.2.1
    | exact absurd heq.symm h0.2.1
    | exact absurd heq h0.2.2.1
    | exact absurd heq.symm h0.2.2.1
    | exact absurd heq h1.1
    | exact absurd heq.symm h1.1
    | exact absurd heq h1.2.1
    | exact absurd heq.symm h1.2.1
    | exact absurd heq h1.2.2.1
    | exact absurd heq.symm h1.2.2.1
    | exact absurd (heq ▸ (by simp : s 1 _ ∈ _)) (hd (s 0 _) (by simp))

lemma IsLabDisjPair.pairSet_card {n : ℕ} {D : Digraph (Fin n)} {s : Fin 2 → Fin 3 → Fin n}
    (hs : IsLabDisjPair D s) : (pairSet s).card = 6 := by
  unfold pairSet
  rw [Finset.card_union_of_disjoint hs.2, tri_card_triple (hs.1 0), tri_card_triple (hs.1 1)]

lemma IsLabDisjPair.acyclicOn_compl {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {s : Fin 2 → Fin 3 → Fin n} (hs : IsLabDisjPair D s) :
    AcyclicOn D (Finset.univ \ pairSet s) :=
  h.acyclicOn_compl_pair (hs.1 0) (hs.1 1) hs.2

/-- Replace position `(p.1, p.2 + 1)` with `t` (keeping the other 5 positions fixed). -/
def replaceSucc {n : ℕ} (s : Fin 2 → Fin 3 → Fin n) (p : Fin 2 × Fin 3) (t : Fin n) :
    Fin 2 → Fin 3 → Fin n :=
  fun i j => if i = p.1 ∧ j = p.2 + 1 then t else s i j

/-- Cyclic predecessor position in `Fin 2 × Fin 3`. -/
def prevPos (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 := (p.1, p.2 - 1)

lemma prevPos_injective : Function.Injective prevPos := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [prevPos, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by fin_cases j₁ <;> fin_cases j₂ <;> first | rfl | exact absurd h.2 (by decide))

lemma IsLabDisjPair.replaceSucc_valid {n : ℕ} {D : Digraph (Fin n)} {s : Fin 2 → Fin 3 → Fin n}
    (hs : IsLabDisjPair D s) {p : Fin 2 × Fin 3} {t : Fin n}
    (ht_out : t ∉ pairSet s)
    (hprev : D.adj (s p.1 p.2) t)
    (hhit : ∀ q : Fin 2 × Fin 3, q ≠ p → D.adj t (s q.1 q.2)) :
    IsLabDisjPair D (replaceSucc s p t) := by
  have htri_upd : ∀ i : Fin 2, IsTriangle D (replaceSucc s p t i 0)
      (replaceSucc s p t i 1) (replaceSucc s p t i 2) := by
    intro i
    by_cases hi : i = p.1
    · subst hi
      have hti := hs.1 p.1
      rcases p with ⟨pi, pj⟩
      dsimp at hprev hhit hti ⊢
      fin_cases pj
      · have hne2 : (pi, (2 : Fin 3)) ≠ (pi, 0) := fun heq => by
          have hsnd : (2 : Fin 3) = 0 := congrArg Prod.snd heq; exact absurd hsnd (by decide)
        simpa [replaceSucc] using isTriangle_of_adj hprev (hhit (pi, 2) hne2) hti.2.2.2.2.2
      · have hne0 : (pi, (0 : Fin 3)) ≠ (pi, 1) := fun heq => by
          have hsnd : (0 : Fin 3) = 1 := congrArg Prod.snd heq; exact absurd hsnd (by decide)
        simpa [replaceSucc] using isTriangle_of_adj hti.2.2.2.1 hprev (hhit (pi, 0) hne0)
      · have hne1 : (pi, (1 : Fin 3)) ≠ (pi, 2) := fun heq => by
          have hsnd : (1 : Fin 3) = 2 := congrArg Prod.snd heq; exact absurd hsnd (by decide)
        simpa [replaceSucc] using isTriangle_of_adj (hhit (pi, 1) hne1) hti.2.2.2.2.1 hprev
    · simpa [replaceSucc, hi] using hs.1 i
  refine ⟨htri_upd, ?_⟩
  rw [Finset.disjoint_left]
  intro v hv0 hv1
  have hmem_sub : ∀ i : Fin 2, v ∈ ({replaceSucc s p t i 0, replaceSucc s p t i 1,
      replaceSucc s p t i 2} : Finset (Fin n)) →
      v = t ∨ v ∈ ({s i 0, s i 1, s i 2} : Finset (Fin n)) := by
    intro i hv
    simp only [Finset.mem_insert, Finset.mem_singleton, replaceSucc] at hv ⊢
    rcases hv with rfl | rfl | rfl <;> split_ifs <;> simp
  have ht_not0 : t ∉ ({s 0 0, s 0 1, s 0 2} : Finset (Fin n)) := fun ht =>
    ht_out (Finset.mem_union_left _ ht)
  have ht_not1 : t ∉ ({s 1 0, s 1 1, s 1 2} : Finset (Fin n)) := fun ht =>
    ht_out (Finset.mem_union_right _ ht)
  rcases hmem_sub 0 hv0 with rfl | h0 <;> rcases hmem_sub 1 hv1 with heq | h1
  · rcases p with ⟨pi, pj⟩
    fin_cases pi
    · simp [replaceSucc] at hv1
      rcases hv1 with h' | h' | h'
      · exact ht_not1 (by simp [h'])
      · exact ht_not1 (by simp [h'])
      · exact ht_not1 (by simp [h'])
    · simp [replaceSucc] at hv0
      rcases hv0 with h' | h' | h'
      · exact ht_not0 (by simp [h'])
      · exact ht_not0 (by simp [h'])
      · exact ht_not0 (by simp [h'])
  · exact ht_not1 h1
  · subst heq; exact ht_not0 h0
  · exact Finset.disjoint_left.mp hs.2 h0 h1

/-! ## Section 2: Cross Restriction (Valid at Every Disjoint Pair) -/

/-- **Cross Restriction (§3):**
For any two vertex-disjoint directed triangles `A, B` in `MinCEK3One`, at most one vertex of `B`
sends arcs to all three vertices of `A`. -/
theorem cross_restriction_at_most_one_full {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {a0 a1 a2 b0 b1 b2 : Fin n}
    (hA : IsTriangle D a0 a1 a2) (hB : IsTriangle D b0 b1 b2)
    (hdisj : Disjoint ({a0, a1, a2} : Finset (Fin n)) {b0, b1, b2}) :
    (({b0, b1, b2} : Finset (Fin n)).filter fun b =>
      D.adj b a0 ∧ D.adj b a1 ∧ D.adj b a2).card ≤ 1 := by
  by_contra hgt
  -- Extract two distinct vertices of `B` both dominating `A`.
  have hgt1 : 1 < (({b0, b1, b2} : Finset (Fin n)).filter fun b =>
      D.adj b a0 ∧ D.adj b a1 ∧ D.adj b a2).card := by omega
  obtain ⟨x, hx, y, hy, hxy_ne⟩ := Finset.one_lt_card.mp hgt1
  obtain ⟨r0, r1, r2, hR_tri, hR_set, hpair⟩ := tri_two_distinct_rot hB
    (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy_ne
  have hfull : ∀ r ∈ ({r0, r1} : Finset (Fin n)), D.adj r a0 ∧ D.adj r a1 ∧ D.adj r a2 := by
    intro r hr; rw [hpair] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (Finset.mem_filter.mp hx).2
    · exact (Finset.mem_filter.mp hy).2
  have hr0A := hfull r0 (by simp)
  have hr1A := hfull r1 (by simp)
  have hdisj' : Disjoint ({a0, a1, a2} : Finset (Fin n)) {r0, r1, r2} := by
    rw [hR_set]; exact hdisj
  have hR_notA : ∀ v ∈ ({r0, r1, r2} : Finset (Fin n)),
      v ∉ ({a0, a1, a2} : Finset (Fin n)) := fun v hv hvA =>
    Finset.disjoint_left.mp hdisj' hvA hv
  let X : Finset (Fin n) := {a0, a1, a2} ∪ {r0, r1, r2}
  let R : Finset (Fin n) := Finset.univ \ X
  have hR_acyc : AcyclicOn D R := h.acyclicOn_compl_pair hA hR_tri hdisj'
  obtain ⟨ord, hord⟩ := exists_topological_order_on hR_acyc
  -- `univPreds D r0 r1 r2 ⊆ R`, and it is nonempty by `universal_pred_bound`.
  have hU_sub_R : univPreds D r0 r1 r2 ⊆ R := by
    intro z hz
    rcases mem_univPreds.mp hz with ⟨hz0, hz1, hz2⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzX => ?_⟩
    simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzX
    rcases hzX with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact h.hori r0 z hr0A.1 hz0
    · exact h.hori r0 z hr0A.2.1 hz0
    · exact h.hori r0 z hr0A.2.2 hz0
    · exact D.loopless _ hz0
    · exact D.loopless _ hz1
    · exact D.loopless _ hz2
  have hU_ne : (univPreds D r0 r1 r2).Nonempty := by
    rcases h.universal_pred_bound hR_tri with hwm | hbd
    · exact ⟨w, hwm⟩
    · have hge2 : 2 ≤ (univPreds D r0 r1 r2).card := by split_ifs at hbd <;> omega
      exact Finset.card_pos.mp (by omega)
  -- Choose `p ∈ R` with `p → r1` minimizing `ord.symm ⟨p, hp⟩`.
  let Pset : Finset (Fin R.card) := Finset.univ.filter fun i => D.adj (ord i).1 r1
  have hPset_ne : Pset.Nonempty := by
    obtain ⟨z, hzU⟩ := hU_ne
    have hzR := hU_sub_R hzU
    exact ⟨ord.symm ⟨z, hzR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have heq : (ord (ord.symm ⟨z, hzR⟩)).1 = z := congrArg Subtype.val (ord.apply_symm_apply _)
      rw [heq]; exact (mem_univPreds.mp hzU).2.1⟩⟩
  let ip : Fin R.card := Pset.min' hPset_ne
  let p : Fin n := (ord ip).1
  have hpR : p ∈ R := (ord ip).2
  have hp_r1 : D.adj p r1 := (Finset.mem_filter.mp (Finset.min'_mem Pset hPset_ne)).2
  have hp_notX : p ∉ X := (Finset.mem_sdiff.mp hpR).2
  have hp_min : ∀ z ∈ R, D.adj z r1 → ¬ D.adj z p := fun z hzR hzr1 hzp => by
    let iz := ord.symm ⟨z, hzR⟩
    have hiz_eq : (ord iz).1 = z := congrArg Subtype.val (ord.apply_symm_apply _)
    have hiz_mem : iz ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz_eq.symm ▸ hzr1⟩
    have hle : ip ≤ iz := Finset.min'_le Pset iz hiz_mem
    have hlt : iz < ip := hord iz ip (hiz_eq.symm ▸ hzp)
    exact not_lt_of_ge hle hlt
  -- Only `r0` can simultaneously send to `p` and `r1`.
  have hcommon_r0 : ∀ z : Fin n, D.adj z p → D.adj z r1 → z = r0 := by
    intro z hzp hzr1
    by_cases hzX : z ∈ X
    · simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzX
      rcases hzX with (rfl | rfl | rfl) | (rfl | rfl | rfl)
      · exact absurd hzr1 (h.hori r1 z hr1A.1)
      · exact absurd hzr1 (h.hori r1 z hr1A.2.1)
      · exact absurd hzr1 (h.hori r1 z hr1A.2.2)
      · rfl
      · exact absurd hzr1 (D.loopless _)
      · exact absurd hzr1 (h.hori r1 z hR_tri.2.2.2.2.1)
    · exact absurd hzp (hp_min z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩) hzr1)
  -- Dominate `p → r1` to obtain `r0 → p`!
  obtain ⟨zdom, hzdom_p, hzdom_r1⟩ := h.hdom p r1 hp_r1
  have hr0_p : D.adj r0 p := (hcommon_r0 zdom hzdom_p hzdom_r1) ▸ hzdom_p
  -- No vertex of `{a0, a1, a2, r2}` points to `p` (otherwise `p → r1 → s → p` is a triangle with
  -- `U ⊆ {r0}`, forcing `r0 = w` and 5 exits `{a0, a1, a2, r1, p}`).
  have hno_in_p : ∀ s ∈ ({a0, a1, a2, r2} : Finset (Fin n)), ¬ D.adj s p := by
    intro s hs hsp
    have hr1_s : D.adj r1 s := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact hr1A.1
      · exact hr1A.2.1
      · exact hr1A.2.2
      · exact hR_tri.2.2.2.2.1
    have htri : IsTriangle D p r1 s := isTriangle_of_adj hp_r1 hr1_s hsp
    have hU_sub : univPreds D p r1 s ⊆ {r0} := by
      intro z hz
      rcases mem_univPreds.mp hz with ⟨hzp, hzr1, _⟩
      exact Finset.mem_singleton.mpr (hcommon_r0 z hzp hzr1)
    have hU_le1 : (univPreds D p r1 s).card ≤ 1 := (Finset.card_le_card hU_sub).trans (by simp)
    have hr0_w : r0 = w := by
      rcases h.universal_pred_bound htri with hwm | hbd
      · exact (Finset.mem_singleton.mp (hU_sub hwm)).symm
      · have hge2 : 2 ≤ (univPreds D p r1 s).card := by split_ifs at hbd <;> omega
        omega
    -- `r0 = w` has 5 distinct exits `{a0, a1, a2, r1, p}`, contradicting `outDeg w = 4`!
    have hsub5 : ({a0, a1, a2, r1, p} : Finset (Fin n)) ⊆ outNeighbors D r0 := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hr0A.1
      · exact hr0A.2.1
      · exact hr0A.2.2
      · exact hR_tri.2.2.2.1
      · exact hr0_p
    have hcard5 : ({a0, a1, a2, r1, p} : Finset (Fin n)).card = 5 := by
      have hp_ne : p ≠ a0 ∧ p ≠ a1 ∧ p ≠ a2 ∧ p ≠ r1 :=
        ⟨fun heq => hp_notX (by rw [heq]; simp [X]),
         fun heq => hp_notX (by rw [heq]; simp [X]),
         fun heq => hp_notX (by rw [heq]; simp [X]),
         fun heq => hp_notX (by rw [heq]; simp [X])⟩
      have hr1_ne : r1 ≠ a0 ∧ r1 ≠ a1 ∧ r1 ≠ a2 :=
        ⟨fun heq => hR_notA r1 (by simp) (by simp [heq]),
         fun heq => hR_notA r1 (by simp) (by simp [heq]),
         fun heq => hR_notA r1 (by simp) (by simp [heq])⟩
      rw [Finset.card_insert_of_notMem (by simp [hA.1, hA.2.2.1.symm, hr1_ne.1.symm, hp_ne.1.symm]),
          Finset.card_insert_of_notMem (by simp [hA.2.1, hr1_ne.2.1.symm, hp_ne.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hr1_ne.2.2.symm, hp_ne.2.2.1.symm]),
          Finset.card_pair hp_ne.2.2.2.symm]
    have hc := Finset.card_le_card hsub5
    rw [hcard5, hr0_w] at hc
    have h4 : (outNeighbors D w).card = 4 := h.hout_w
    omega
  -- Therefore `I(p) ∩ X ⊆ {r0}`.
  have hin_X_r0 : ∀ z ∈ X, D.adj z p → z = r0 := by
    intro z hzX hzp
    simp only [X, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzX
    rcases hzX with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact absurd hzp (hno_in_p z (by simp))
    · exact absurd hzp (hno_in_p z (by simp))
    · exact absurd hzp (hno_in_p z (by simp))
    · rfl
    · exact absurd hzp (h.hori p z hp_r1)
    · exact absurd hzp (hno_in_p z (by simp))
  -- In-cycle `C_p` must meet `X` (since `R` is acyclic), hence contains `r0`.
  obtain ⟨cp, hcp_ind, hcp_in⟩ := h.exists_inCycle p
  have hr0_cp : r0 ∈ cp := by
    by_contra hnot
    exact acyclicOn_no_dirCycle_in hR_acyc hcp_ind.1 fun z hz =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzX =>
        hnot ((hin_X_r0 z hzX (hcp_in z hz)) ▸ hz)⟩
  -- Its successor `q` on `C_p` gives a 6th distinct out-neighbor of `r0`!
  obtain ⟨rot, hrot, _, hmem⟩ := dicycle_rotate hcp_ind.1 hr0_cp
  have hlen2 := dicycle_length_ge_two hrot
  cases rot with
  | nil => simp at hlen2
  | cons q rest =>
    have hr0_q : D.adj r0 q := hrot.2.2.1.1
    have hq_cp : q ∈ cp := (hmem q).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hq_p : D.adj q p := hcp_in q hq_cp
    have hq_ne_r0 : q ≠ r0 := fun heq => D.loopless r0 (heq ▸ hr0_q)
    have hq_ne_p : q ≠ p := fun heq => D.loopless p (heq ▸ hq_p)
    have hq_notX : q ∉ X := fun hqX => hq_ne_r0 (hin_X_r0 q hqX hq_p)
    have hsub6 : ({a0, a1, a2, r1, p, q} : Finset (Fin n)) ⊆ outNeighbors D r0 := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr0A.1
      · exact hr0A.2.1
      · exact hr0A.2.2
      · exact hR_tri.2.2.2.1
      · exact hr0_p
      · exact hr0_q
    have hcard6 : ({a0, a1, a2, r1, p, q} : Finset (Fin n)).card = 6 := by
      have hr1_ne : r1 ≠ a0 ∧ r1 ≠ a1 ∧ r1 ≠ a2 :=
        ⟨fun heq => hR_notA r1 (by simp) (by simp [heq]),
         fun heq => hR_notA r1 (by simp) (by simp [heq]),
         fun heq => hR_notA r1 (by simp) (by simp [heq])⟩
      have hp_ne : p ≠ a0 ∧ p ≠ a1 ∧ p ≠ a2 ∧ p ≠ r1 :=
        ⟨fun heq => hp_notX (by rw [heq]; simp [X]),
         fun heq => hp_notX (by rw [heq]; simp [X]),
         fun heq => hp_notX (by rw [heq]; simp [X]),
         fun heq => hp_notX (by rw [heq]; simp [X])⟩
      have hq_ne : q ≠ a0 ∧ q ≠ a1 ∧ q ≠ a2 ∧ q ≠ r1 :=
        ⟨fun heq => hq_notX (by rw [heq]; simp [X]),
         fun heq => hq_notX (by rw [heq]; simp [X]),
         fun heq => hq_notX (by rw [heq]; simp [X]),
         fun heq => hq_notX (by rw [heq]; simp [X])⟩
      rw [Finset.card_insert_of_notMem (by simp [hA.1, hA.2.2.1.symm, hr1_ne.1.symm, hp_ne.1.symm, hq_ne.1.symm]),
          Finset.card_insert_of_notMem (by simp [hA.2.1, hr1_ne.2.1.symm, hp_ne.2.1.symm, hq_ne.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hr1_ne.2.2.symm, hp_ne.2.2.1.symm, hq_ne.2.2.1.symm]),
          Finset.card_insert_of_notMem (by simp [hp_ne.2.2.2.symm, hq_ne.2.2.2.symm]),
          Finset.card_pair hq_ne_p.symm]
    have hc := Finset.card_le_card hsub6
    rw [hcard6] at hc
    have hle5 : (outNeighbors D r0).card ≤ 5 := h.outDeg_le_five r0
    omega

/-! ## Section 3: High-Sink Exchange Termination -/

/-- A high sink `t ≠ w` in `R = univ \ pairSet s` misses exactly one position `p` of `pairSet s`,
receives an arc from `s p`, and sends to all other 5 positions of `pairSet s`. -/
lemma high_sink_unique_miss {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {s : Fin 2 → Fin 3 → Fin n} (hs : IsLabDisjPair D s)
    {t : Fin n} (_ : t ∈ Finset.univ \ pairSet s) (htw : t ≠ w)
    (htsink : ∀ u ∈ Finset.univ \ pairSet s, ¬ D.adj t u) :
    ∃ p : Fin 2 × Fin 3,
      ¬ D.adj t (s p.1 p.2) ∧ D.adj (s p.1 p.2) t ∧
      (∀ q : Fin 2 × Fin 3, q ≠ p → D.adj t (s q.1 q.2)) ∧
      (∀ u : Fin n, D.adj t u → u ∈ pairSet s) := by
  have ht_out_sub : outNeighbors D t ⊆ pairSet s := fun u hu => by
    by_contra hnot
    exact htsink u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩) (Finset.mem_filter.mp hu).2
  have hcard5 : (outNeighbors D t).card = 5 := h.hout_hi t htw
  have hcard6 : (pairSet s).card = 6 := hs.pairSet_card
  have hdiff_card : (pairSet s \ outNeighbors D t).card = 1 := by
    rw [Finset.card_sdiff_of_subset ht_out_sub, hcard6, hcard5]
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hm_mem : m ∈ pairSet s := (Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)).1
  obtain ⟨p, hp_eq⟩ := mem_pairSet_iff.mp hm_mem
  have hmiss : ∀ q : Fin 2 × Fin 3, q ≠ p → D.adj t (s q.1 q.2) := fun q hqp => by
    by_contra hnot
    have hmem_d : s q.1 q.2 ∈ pairSet s \ outNeighbors D t :=
      Finset.mem_sdiff.mpr ⟨mem_pairSet_iff.mpr ⟨q, rfl⟩,
        fun ho => hnot (Finset.mem_filter.mp ho).2⟩
    rw [hm_eq, Finset.mem_singleton, ← hp_eq] at hmem_d
    exact hqp (hs.injective hmem_d)
  have ht_not_p : ¬ D.adj t (s p.1 p.2) := by
    rw [hp_eq]
    exact fun htp => (Finset.mem_sdiff.mp (hm_eq ▸ Finset.mem_singleton_self m)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htp⟩)
  have hp_t : D.adj (s p.1 p.2) t := by
    obtain ⟨x, hxX, hxt⟩ := h.feedback_outNbr_univ (hs.acyclicOn_compl h) t
    obtain ⟨q, rfl⟩ := mem_pairSet_iff.mp hxX
    by_cases hqp : q = p
    · exact hqp ▸ hxt
    · exact absurd hxt (h.hori t (s q.1 q.2) (hmiss q hqp))
  exact ⟨p, ht_not_p, hp_t, hmiss, fun u hu => ht_out_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)⟩

/-- Helper: a high sink `t ≠ w` of `univ \ pairSet s` lies on a directed triangle. -/
lemma high_sink_lies_on_triangle {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {s : Fin 2 → Fin 3 → Fin n} (hs : IsLabDisjPair D s)
    {t : Fin n} (htR : t ∈ Finset.univ \ pairSet s) (htw : t ≠ w)
    (htsink : ∀ u ∈ Finset.univ \ pairSet s, ¬ D.adj t u) :
    ∃ x y : Fin n, IsTriangle D t x y := by
  obtain ⟨p, _, hp_t, hmiss, _⟩ := high_sink_unique_miss h hs htR htw htsink
  have hne2 : (p.1, p.2 + 2) ≠ p := fun heq => by
    have := congrArg Prod.snd heq; rcases p with ⟨_, j⟩; fin_cases j <;> simp at this
  have h20 : D.adj (s p.1 (p.2 + 2)) (s p.1 p.2) := by
    have := tri_adj_fin3 (hs.1 p.1) (p.2 + 2)
    have heq : p.2 + 2 + 1 = p.2 := by rcases p with ⟨_, j⟩; fin_cases j <;> simp
    rwa [heq] at this
  exact ⟨s p.1 (p.2 + 2), s p.1 p.2, isTriangle_of_adj (hmiss (p.1, p.2 + 2) hne2) h20 hp_t⟩

/-- Reverse-time vertex sequence along a single position `q`, dropping consecutive duplicates. -/
private def revPosWalk {n : ℕ} (f : ℕ → Fin 2 → Fin 3 → Fin n) (q : Fin 2 × Fin 3) : ℕ → List (Fin n)
  | 0 => [f 0 q.1 q.2]
  | k + 1 => if f (k + 1) q.1 q.2 = f k q.1 q.2 then revPosWalk f q k
             else f (k + 1) q.1 q.2 :: revPosWalk f q k

/-- Helper: reverse-time walk along a single changing position `q` contains a directed cycle. -/
private lemma exists_cycle_in_changing_pos {n : ℕ} {D : Digraph (Fin n)}
    {f : ℕ → Fin 2 → Fin 3 → Fin n} {T : ℕ} (hT_pos : 0 < T)
    (hper : ∀ k, f (k + T) = f k)
    (hstep_arc : ∀ k (q : Fin 2 × Fin 3), f (k + 1) q.1 q.2 ≠ f k q.1 q.2 →
      D.adj (f (k + 1) q.1 q.2) (f k q.1 q.2))
    {q : Fin 2 × Fin 3} (hchg : ∃ k < T, f (k + 1) q.1 q.2 ≠ f k q.1 q.2) :
    ∃ c : List (Fin n), BT.IsDirCycle D c ∧ ∀ v ∈ c, ∃ k < T, f k q.1 q.2 = v := by
  have hbw_ne : ∀ k, revPosWalk f q k ≠ [] := by
    intro k; induction k with
    | zero => simp [revPosWalk]
    | succ k ih => simp only [revPosWalk]; split_ifs; exact ih; exact List.cons_ne_nil _ _
  have hbw_head : ∀ k, (revPosWalk f q k).head (hbw_ne k) = f k q.1 q.2 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [revPosWalk]
      split_ifs with heq
      · rw [ih, heq]
      · rfl
  have hbw_last : ∀ k, (revPosWalk f q k).getLast (hbw_ne k) = f 0 q.1 q.2 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      simp only [revPosWalk]
      split_ifs with heq
      · exact ih
      · rw [List.getLast_cons (hbw_ne k), ih]
  have hbw_walk : ∀ k, IsDirWalk D (revPosWalk f q k) := by
    intro k; induction k with
    | zero => trivial
    | succ k ih =>
      simp only [revPosWalk]
      split_ifs with heq
      · exact ih
      · have haux : ∀ (l : List (Fin n)) (hl : l ≠ []),
            l.head hl = f k q.1 q.2 → IsDirWalk D l → IsDirWalk D (f (k + 1) q.1 q.2 :: l) := by
          intro l hl hhd' hwl
          cases l with
          | nil => exact absurd rfl hl
          | cons b rest =>
            have hbeq : b = f k q.1 q.2 := by simpa using hhd'
            exact ⟨hbeq ▸ hstep_arc k q heq, hwl⟩
        exact haux (revPosWalk f q k) (hbw_ne k) (hbw_head k) ih
  have hbw_mem : ∀ k v, v ∈ revPosWalk f q k → ∃ j ≤ k, f j q.1 q.2 = v := by
    intro k; induction k with
    | zero => intro v hv; simp [revPosWalk] at hv; exact ⟨0, le_rfl, hv.symm⟩
    | succ k ih =>
      intro v hv; simp only [revPosWalk] at hv
      split_ifs at hv with heq
      · obtain ⟨j, hj, rfl⟩ := ih v hv; exact ⟨j, by omega, rfl⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨k + 1, le_rfl, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := ih v hv'; exact ⟨j, by omega, rfl⟩
  have hbw_len2 : ∀ k, (∃ j < k, f (j + 1) q.1 q.2 ≠ f j q.1 q.2) → 2 ≤ (revPosWalk f q k).length := by
    intro k; induction k with
    | zero => rintro ⟨j, hj, _⟩; omega
    | succ k ih =>
      rintro ⟨j, hj, hne⟩
      simp only [revPosWalk]
      split_ifs with heq
      · have hjk : j < k := by
          by_contra hge
          have hje : j = k := by omega
          exact hne (hje ▸ heq)
        exact ih ⟨j, hjk, hne⟩
      · have hpos : 0 < (revPosWalk f q k).length := List.length_pos_iff.mpr (hbw_ne k)
        simp only [List.length_cons]; omega
  have hlen2 : 2 ≤ (revPosWalk f q T).length := hbw_len2 T hchg
  have hhd_T : (revPosWalk f q T).head (hbw_ne T) = f 0 q.1 q.2 := by
    rw [hbw_head T]
    have := hper 0; simp only [zero_add] at this; rw [this]
  have hlast_T : (revPosWalk f q T).getLast (hbw_ne T) = f 0 q.1 q.2 := hbw_last T
  have hwalk_T : IsDirWalk D (revPosWalk f q T) := hbw_walk T
  have hmem_T : ∀ v ∈ revPosWalk f q T, ∃ j ≤ T, f j q.1 q.2 = v := hbw_mem T
  have hcons_aux : ∀ (l : List (Fin n)) (hl : l ≠ []),
      2 ≤ l.length → l.head hl = f 0 q.1 q.2 → l.getLast hl = f 0 q.1 q.2 →
      IsDirWalk D l → (∀ v ∈ l, ∃ j ≤ T, f j q.1 q.2 = v) →
      ∃ c : List (Fin n), BT.IsDirCycle D c ∧ ∀ v ∈ c, ∃ k < T, f k q.1 q.2 = v := by
    intro l hl h2 hhd hlast hwk hm
    cases l with
    | nil => exact absurd rfl hl
    | cons a rest =>
      have hrest_ne : rest ≠ [] := fun hr => by subst hr; simp at h2
      have ha_eq : a = f 0 q.1 q.2 := hhd
      have hrest_last : rest.getLast hrest_ne = f 0 q.1 q.2 := by
        simpa [List.getLast_cons hrest_ne] using hlast
      have hrest_walk : IsDirWalk D rest := by
        cases rest with
        | nil => trivial
        | cons b r' => exact hwk.2
      have hrest_cl : D.adj (rest.getLast hrest_ne) (rest.head hrest_ne) := by
        cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons b r' => rw [hrest_last, ← ha_eq]; exact hwk.1
      obtain ⟨c, hc, hc_sub⟩ := exists_dirCycle_of_closed_walk rest.length rest rfl hrest_ne hrest_walk hrest_cl
      refine ⟨c, hc, fun v hv => ?_⟩
      obtain ⟨j, hj, rfl⟩ := hm v (List.mem_cons_of_mem a (hc_sub v hv))
      by_cases hjT : j = T
      · refine ⟨0, hT_pos, ?_⟩
        have := hper 0; simp only [zero_add] at this; rw [hjT, this]
      · exact ⟨j, by omega, rfl⟩
  exact hcons_aux (revPosWalk f q T) (hbw_ne T) hlen2 hhd_T hlast_T hwalk_T hmem_T

/-- **Sink-Exchange Termination Theorem (§3):**
Starting from any disjoint pair of triangles in `MinCEK3One`, repeated high-sink exchanges
terminate at a labeled disjoint pair `s` whose complementary DAG `R = univ \ pairSet s` has
`w` as its unique sink (so `w ∈ R`, `O(w) ⊆ pairSet s`, and some root in `pairSet s` points to `w`). -/
theorem exists_terminal_disjoint_pair {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w)
    (hpair : ∃ a0 a1 a2 b0 b1 b2 : Fin n, IsTriangle D a0 a1 a2 ∧ IsTriangle D b0 b1 b2 ∧
      Disjoint ({a0, a1, a2} : Finset (Fin n)) {b0, b1, b2}) :
    ∃ s : Fin 2 → Fin 3 → Fin n, IsLabDisjPair D s ∧
      w ∈ Finset.univ \ pairSet s ∧
      (∀ u ∈ Finset.univ \ pairSet s, ¬ D.adj w u) ∧
      (∀ t ∈ Finset.univ \ pairSet s, (∀ u ∈ Finset.univ \ pairSet s, ¬ D.adj t u) → t = w) ∧
      (∃ x ∈ pairSet s, D.adj x w) := by
  by_contra hno_term
  -- Every valid state has a high sink `t ≠ w`, hence a valid exchange step.
  let State := {s : Fin 2 → Fin 3 → Fin n // IsLabDisjPair D s}
  have hex_step : ∀ st : State, ∃ (st' : State) (p : Fin 2 × Fin 3) (t : Fin n),
      t ∈ Finset.univ \ pairSet st.1 ∧ t ≠ w ∧
      (∀ u : Fin n, D.adj t u → u ∈ pairSet st.1) ∧
      D.adj (st.1 p.1 p.2) t ∧
      (∀ q : Fin 2 × Fin 3, q ≠ p → D.adj t (st.1 q.1 q.2)) ∧
      st'.1 = replaceSucc st.1 p t := by
    intro st
    have hR_acyc := st.2.acyclicOn_compl h
    have hn11 := h.card_ge_eleven
    have hR_card : (Finset.univ \ pairSet st.1).card = n - 6 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        st.2.pairSet_card]
    have hR_ne : (Finset.univ \ pairSet st.1).Nonempty := Finset.card_pos.mp (by omega)
    have hex_hi : ∃ t ∈ Finset.univ \ pairSet st.1, t ≠ w ∧
        ∀ u ∈ Finset.univ \ pairSet st.1, ¬ D.adj t u := by
      by_contra hno_hi
      push Not at hno_hi
      obtain ⟨t₀, ht₀R, ht₀sink⟩ := exists_sink_on hR_acyc hR_ne
      have ht₀w : t₀ = w := by
        by_contra hne
        obtain ⟨u, huR, htu⟩ := hno_hi t₀ ht₀R hne
        exact ht₀sink u huR htu
      rw [ht₀w] at ht₀R ht₀sink
      have huniq : ∀ t ∈ Finset.univ \ pairSet st.1,
          (∀ u ∈ Finset.univ \ pairSet st.1, ¬ D.adj t u) → t = w := fun t htR hts => by
        by_contra hne
        obtain ⟨u, huR, htu⟩ := hno_hi t htR hne
        exact hts u huR htu
      exact hno_term ⟨st.1, st.2, ht₀R, ht₀sink, huniq, h.feedback_outNbr_univ hR_acyc w⟩
    obtain ⟨t, htR, htw, htsink⟩ := hex_hi
    obtain ⟨p, _, hp_t, hmiss, ht_in⟩ := high_sink_unique_miss h st.2 htR htw htsink
    have ht_not : t ∉ pairSet st.1 := (Finset.mem_sdiff.mp htR).2
    have hvalid' := st.2.replaceSucc_valid ht_not hp_t hmiss
    exact ⟨⟨replaceSucc st.1 p t, hvalid'⟩, p, t, htR, htw, ht_in, hp_t, hmiss, rfl⟩
  choose stepFn pFn tFn htR_spec htw_spec htin_spec hpt_spec hmiss_spec hupd_spec using hex_step
  -- Build initial state and iterate `stepFn` until a repeat occurs (by finiteness of `State`).
  obtain ⟨a0, a1, a2, b0, b1, b2, hA, hB, hdisj⟩ := hpair
  let s0 : Fin 2 → Fin 3 → Fin n := ![![a0, a1, a2], ![b0, b1, b2]]
  have hs0 : IsLabDisjPair D s0 := ⟨fun i => by fin_cases i <;> assumption, hdisj⟩
  let seq : ℕ → State := fun k => stepFn^[k] ⟨s0, hs0⟩
  have hex_rep : ∃ a b : ℕ, a < b ∧ seq a = seq b := by
    have : Fintype State := Subtype.fintype _
    obtain ⟨x, y, hxy_ne, hxy_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card State + 1) => seq i.val) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy_ne) with hlt | hgt
    · exact ⟨x.val, y.val, hlt, hxy_eq⟩
    · exact ⟨y.val, x.val, hgt, hxy_eq.symm⟩
  obtain ⟨a, b, hab, hseq_ab⟩ := hex_rep
  let T : ℕ := b - a
  have hT_pos : 0 < T := by omega
  let F : ℕ → State := fun k => seq (a + k)
  let f : ℕ → Fin 2 → Fin 3 → Fin n := fun k => (F k).1
  have hF_succ : ∀ k, F (k + 1) = stepFn (F k) := fun k => by
    show stepFn^[a + (k + 1)] ⟨s0, hs0⟩ = stepFn (stepFn^[a + k] ⟨s0, hs0⟩)
    rw [show a + (k + 1) = (a + k) + 1 by omega, Function.iterate_succ_apply']
  have hF_per : ∀ k, F (k + T) = F k := fun k => by
    induction k with
    | zero =>
      simp only [zero_add, F, T]
      rw [show a + (b - a) = b by omega]
      exact hseq_ab.symm
    | succ k ih =>
      rw [show k + 1 + T = (k + T) + 1 by omega, hF_succ (k + T), ih, ← hF_succ k]
  have hf_per : ∀ k, f (k + T) = f k := fun k => congrArg Subtype.val (hF_per k)
  -- Fixed vs changing positions during the period.
  let isFixed : Fin 2 × Fin 3 → Prop := fun q => ∀ k : ℕ, f k q.1 q.2 = f 0 q.1 q.2
  let P : Finset (Fin n) := Finset.univ.filter fun v => ∃ q : Fin 2 × Fin 3, isFixed q ∧ f 0 q.1 q.2 = v
  let occ : Fin 2 × Fin 3 → Finset (Fin n) := fun q =>
    Finset.univ.filter fun v => ∃ k < T, f k q.1 q.2 = v
  let W : Finset (Fin n) := Finset.univ.filter fun v => ∃ q : Fin 2 × Fin 3, ¬ isFixed q ∧ v ∈ occ q
  -- Periodicity gives `∃ k, f k q = v ↔ v ∈ occ q`.
  have hf_mod : ∀ k, f k = f (k % T) := fun k => by
    have hq := Nat.div_add_mod k T
    conv_lhs => rw [← hq]
    generalize k / T = d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show T * (d + 1) + k % T = (T * d + k % T) + T by ring, hf_per, ih]
  have hmem_occ : ∀ q k, f k q.1 q.2 ∈ occ q := fun q k =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, k % T, Nat.mod_lt k hT_pos, by rw [← hf_mod k]⟩
  have hpair_sub_PW : ∀ k, pairSet (f k) ⊆ P ∪ W := fun k v hv => by
    obtain ⟨q, rfl⟩ := mem_pairSet_iff.mp hv
    by_cases hfix : isFixed q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hfix, (hfix k).symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hfix, hmem_occ q k⟩)
  -- `P` and `W` are disjoint!
  have hPW_disj : Disjoint P W := by
    rw [Finset.disjoint_left]; intro v hvP hvW
    obtain ⟨q1, hfix1, rfl⟩ := (Finset.mem_filter.mp hvP).2
    obtain ⟨q2, hchg2, hv2⟩ := (Finset.mem_filter.mp hvW).2
    obtain ⟨k, _, hk2⟩ := (Finset.mem_filter.mp hv2).2
    have heq : f k q1.1 q1.2 = f k q2.1 q2.2 := (hfix1 k).trans hk2.symm
    exact hchg2 (((F k).2.injective heq) ▸ hfix1)
  -- Change characterization: if `f (k+1) q ≠ f k q`, then `q = ((pFn (F k)).1, (pFn (F k)).2 + 1)`
  -- and `f (k+1) q = tFn (F k)`.
  have hchg_eq : ∀ k (q : Fin 2 × Fin 3), f (k + 1) q.1 q.2 ≠ f k q.1 q.2 →
      q = ((pFn (F k)).1, (pFn (F k)).2 + 1) ∧ f (k + 1) q.1 q.2 = tFn (F k) := by
    intro k q hne
    have hupd := hupd_spec (F k)
    rw [← hF_succ k] at hupd
    have hval := congrFun (congrFun hupd q.1) q.2
    change f (k + 1) q.1 q.2 = if q.1 = (pFn (F k)).1 ∧ q.2 = (pFn (F k)).2 + 1 then tFn (F k) else f k q.1 q.2 at hval
    split_ifs at hval with hcond
    · exact ⟨Prod.ext hcond.1 hcond.2, hval⟩
    · exact absurd hval hne
  have hstep_arc : ∀ k (q : Fin 2 × Fin 3), f (k + 1) q.1 q.2 ≠ f k q.1 q.2 →
      D.adj (f (k + 1) q.1 q.2) (f k q.1 q.2) := by
    intro k q hne
    obtain ⟨hq_eq, hval⟩ := hchg_eq k q hne
    rw [hval]
    have hne_prev : q ≠ pFn (F k) := by
      rw [hq_eq]; intro heq
      have := congrArg Prod.snd heq; rcases pFn (F k) with ⟨_, j⟩; fin_cases j <;> simp at this
    exact hmiss_spec (F k) q hne_prev
  -- `¬ isFixed q ↔ ∃ k < T, f (k+1) q ≠ f k q`.
  have hchg_iff : ∀ q : Fin 2 × Fin 3, ¬ isFixed q ↔ ∃ k < T, f (k + 1) q.1 q.2 ≠ f k q.1 q.2 := by
    intro q; constructor
    · intro hnot
      by_contra hno
      push Not at hno
      have hall : ∀ k, f k q.1 q.2 = f 0 q.1 q.2 := by
        intro k
        rw [hf_mod k]
        have hlt : k % T < T := Nat.mod_lt k hT_pos
        generalize k % T = m at hlt
        induction m with
        | zero => rfl
        | succ m ih => exact (hno m (by omega)).trans (ih (by omega))
      exact hnot hall
    · rintro ⟨k, _, hne⟩ hfix
      exact hne ((hfix (k + 1)).trans (hfix k).symm)
  -- Entry-step property: every `v ∈ occ q` (for changing `q`) equals `tFn (F r)` for some `r`
  -- where `pFn (F r) = prevPos q`!
  have hentry : ∀ (q : Fin 2 × Fin 3), ¬ isFixed q → ∀ v ∈ occ q,
      ∃ r : ℕ, v = tFn (F r) ∧ pFn (F r) = prevPos q := by
    intro q hchg v hv
    obtain ⟨k, hkT, rfl⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨m, hmT, hm_ne⟩ := (hchg_iff q).mp hchg
    -- Walk backwards from `k + T` to find the largest `r < k + T` with `f (r+1) q ≠ f r q`.
    let chgSet : Finset ℕ := (Finset.range (k + T)).filter fun r => f (r + 1) q.1 q.2 ≠ f r q.1 q.2
    have hchg_ne : chgSet.Nonempty := by
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm_ne⟩⟩
    let r := chgSet.max' hchg_ne
    have hr_mem := Finset.mem_filter.mp (Finset.max'_mem chgSet hchg_ne)
    have hr_lt : r < k + T := Finset.mem_range.mp hr_mem.1
    have hr_ne : f (r + 1) q.1 q.2 ≠ f r q.1 q.2 := hr_mem.2
    have hstay : ∀ j, r + 1 ≤ j → j ≤ k + T → f j q.1 q.2 = f (r + 1) q.1 q.2 := by
      intro j h1 h2
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases heq : j + 1 = r + 1
        · rw [heq]
        · have hj_eq : f (j + 1) q.1 q.2 = f j q.1 q.2 := by
            by_contra hne
            have hmem : j ∈ chgSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
            have hle : j ≤ r := Finset.le_max' chgSet j hmem
            omega
          rw [hj_eq, ih (by omega) (by omega)]
    have hfk_eq : f k q.1 q.2 = f (r + 1) q.1 q.2 := by
      rw [← hf_per k, hstay (k + T) (by omega) le_rfl]
    obtain ⟨hq_eq, hval⟩ := hchg_eq r q hr_ne
    have hprev_eq : pFn (F r) = prevPos q := by
      rw [hq_eq]; rcases pFn (F r) with ⟨i, j⟩; fin_cases j <;> (simp [prevPos]; try rfl)
    exact ⟨r, hfk_eq.trans hval, hprev_eq⟩
  -- Consequences of `hentry`:
  have hW_ne_w : ∀ v ∈ W, v ≠ w := by
    intro v hv
    obtain ⟨q, hchg, hvo⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨r, rfl, _⟩ := hentry q hchg v hvo
    exact htw_spec (F r)
  have hW_out_sub : ∀ v ∈ W, ∀ u : Fin n, D.adj v u → u ∈ P ∪ W := by
    intro v hv u hvu
    obtain ⟨q, hchg, hvo⟩ := (Finset.mem_filter.mp hv).2
    obtain ⟨r, rfl, _⟩ := hentry q hchg v hvo
    exact hpair_sub_PW r (htin_spec (F r) u hvu)
  have hfixed_arc_in : ∀ (p q : Fin 2 × Fin 3), isFixed p → ¬ isFixed q → q ≠ (p.1, p.2 + 1) →
      ∀ v ∈ occ q, D.adj v (f 0 p.1 p.2) := by
    intro p q hfix hchg hne v hv
    obtain ⟨r, rfl, hpr⟩ := hentry q hchg v hv
    have hp_ne : p ≠ pFn (F r) := by
      rw [hpr]; intro heq; apply hne
      rcases q with ⟨qi, qj⟩; rcases p with ⟨pi, pj⟩
      simp only [prevPos, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; simp
    have h := hmiss_spec (F r) p hp_ne
    change D.adj (tFn (F r)) (f r p.1 p.2) at h
    rwa [hfix r] at h
  have hfixed_arc_out : ∀ (p q : Fin 2 × Fin 3), isFixed p → ¬ isFixed q → q = (p.1, p.2 + 1) →
      ∀ v ∈ occ q, D.adj (f 0 p.1 p.2) v := by
    intro p q hfix hchg hq v hv
    obtain ⟨r, rfl, hpr⟩ := hentry q hchg v hv
    have hp_eq : pFn (F r) = p := by
      rw [hpr, hq]; simp [prevPos]
    have h := hpt_spec (F r)
    rw [hp_eq] at h
    change D.adj (f r p.1 p.2) (tFn (F r)) at h
    rwa [hfix r] at h
  -- An occupant set immediately after a fixed position is disjoint from ALL other `occ q'`.
  have hocc_disj_after_fixed : ∀ (p q q' : Fin 2 × Fin 3),
      isFixed p → ¬ isFixed q → ¬ isFixed q' → q = (p.1, p.2 + 1) → q' ≠ q →
      Disjoint (occ q) (occ q') := by
    intro p q q' hfix hchg hchg' hq hqq'
    rw [Finset.disjoint_left]; intro v hv hv'
    exact h.hori (f 0 p.1 p.2) v (hfixed_arc_out p q hfix hchg hq v hv)
      (hfixed_arc_in p q' hfix hchg' (hq ▸ hqq') v hv')
  -- Every changing position gives a directed cycle inside its `occ q`.
  have hex_cyc : ∀ q : Fin 2 × Fin 3, ¬ isFixed q →
      ∃ c : List (Fin n), BT.IsDirCycle D c ∧ ∀ v ∈ c, v ∈ occ q := by
    intro q hchg
    obtain ⟨c, hc, hsub⟩ := exists_cycle_in_changing_pos hT_pos hf_per hstep_arc ((hchg_iff q).mp hchg)
    exact ⟨c, hc, fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub v hv⟩⟩
  -- At least one position changes (since `tFn (F 0) ∉ pairSet (f 0)` enters `f 1`).
  have hex_chg : ∃ q : Fin 2 × Fin 3, ¬ isFixed q := by
    let p0 := pFn (F 0)
    let q0 : Fin 2 × Fin 3 := (p0.1, p0.2 + 1)
    refine ⟨q0, fun hfix => ?_⟩
    have h1 := hfix 1
    have hupd := hupd_spec (F 0)
    rw [← hF_succ 0] at hupd
    have hval : f 1 q0.1 q0.2 = tFn (F 0) := by
      have := congrFun (congrFun hupd q0.1) q0.2
      change f 1 q0.1 q0.2 = replaceSucc (f 0) p0 (tFn (F 0)) q0.1 q0.2 at this
      simpa [q0, p0, replaceSucc] using this
    rw [hval] at h1
    exact (Finset.mem_sdiff.mp (htR_spec (F 0))).2 (mem_pairSet_iff.mpr ⟨q0, h1.symm⟩)
  -- Helper: count fixed positions on each side.
  let fixSide : Fin 2 → Finset (Fin 3) := fun i => Finset.univ.filter fun j => isFixed (i, j)
  -- Neither side can be completely fixed (otherwise a changing cycle on the opposite side sends
  -- to all 3 vertices of the fixed triangle, contradicting `two_way_arcs_of_disjoint_induced`).
  have hside_has_chg : ∀ i : Fin 2, (fixSide i).card ≤ 2 := by
    intro i
    by_contra hgt
    have hall : ∀ j : Fin 3, isFixed (i, j) := fun j => by
      have heq : fixSide i = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp; omega)
      have hm : j ∈ fixSide i := by rw [heq]; exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨q, hchg⟩ := hex_chg
    have hqi : q.1 ≠ i := fun heq => hchg (by rcases q with ⟨qi, qj⟩; dsimp at heq; subst heq; exact hall qj)
    obtain ⟨cq, hcq, hcq_sub⟩ := hex_cyc q hchg
    let Tfix : List (Fin n) := [f 0 i 0, f 0 i 1, f 0 i 2]
    have hTfix_ind : IsInducedDirCycle D Tfix := ((F 0).2.1 i).isInducedDirCycle h.hori
    obtain ⟨cq', hcq'_ind, hcq'_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hcq
    have hdisj_c : ∀ v, v ∈ Tfix → v ∉ cq' := fun v hvT hv => by
      have hvW : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hchg, hcq_sub v (hcq'_sub v hv)⟩
      have hvP : v ∈ P := by
        simp only [Tfix, List.mem_cons, List.not_mem_nil, or_false] at hvT
        rcases hvT with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (i, 0), hall 0, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (i, 1), hall 1, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (i, 2), hall 2, rfl⟩
      exact Finset.disjoint_left.mp hPW_disj hvP hvW
    obtain ⟨v, hv, u, hu, hvu⟩ := h.two_way_arcs_of_disjoint_induced hTfix_ind.1 hcq'_ind hdisj_c
    simp only [Tfix, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hall_hit : ∀ j : Fin 3, D.adj u (f 0 i j) := fun j =>
      hfixed_arc_in (i, j) q (hall j) hchg (fun heq => hqi (congrArg Prod.fst heq)) u (hcq_sub u (hcq'_sub u hu))
    rcases hv with rfl | rfl | rfl
    · exact h.hori u _ (hall_hit 0) hvu
    · exact h.hori u _ (hall_hit 1) hvu
    · exact h.hori u _ (hall_hit 2) hvu
  -- Also `P ∪ W = univ` whenever there is at least one fixed position (gives 2 disjoint cycles in `W`).
  have hPW_univ_of_fixed : (∃ p : Fin 2 × Fin 3, isFixed p) → P ∪ W = Finset.univ := by
    rintro ⟨p, hfix_p⟩
    -- Find the first changing position after `p` on side `p.1`.
    have hside_chg_p : ∃ j : Fin 3, isFixed (p.1, j) ∧ ¬ isFixed (p.1, j + 1) := by
      rcases p with ⟨i, j⟩
      have hle2 := hside_has_chg i
      by_cases h1 : isFixed (i, j + 1)
      · by_cases h2 : isFixed (i, j + 2)
        · exfalso
          have hsub : ({j, j + 1, j + 2} : Finset (Fin 3)) ⊆ fixSide i := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix_p⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          have hc := Finset.card_le_card hsub
          have hcard3 : ({j, j + 1, j + 2} : Finset (Fin 3)).card = 3 := by fin_cases j <;> decide
          omega
        · exact ⟨j + 1, h1, by rwa [show j + 1 + 1 = j + 2 by fin_cases j <;> decide]⟩
      · exact ⟨j, hfix_p, h1⟩
    obtain ⟨jp, hfix_jp, hchg_after⟩ := hside_chg_p
    -- And a changing position on the opposite side `1 - p.1`.
    let opp : Fin 2 := p.1 + 1
    have hopp_ne : opp ≠ p.1 := by rcases p with ⟨i, _⟩; fin_cases i <;> simp [opp]
    have hchg_opp : ∃ jo : Fin 3, ¬ isFixed (opp, jo) := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin 3)) ⊆ fixSide opp := fun x _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall x⟩
      have hc := Finset.card_le_card hsub
      have := hside_has_chg opp
      simp at hc; omega
    obtain ⟨jo, hchg_jo⟩ := hchg_opp
    let q1 : Fin 2 × Fin 3 := (p.1, jp + 1)
    let q2 : Fin 2 × Fin 3 := (opp, jo)
    have hdisj12 : Disjoint (occ q1) (occ q2) :=
      hocc_disj_after_fixed (p.1, jp) q1 q2 hfix_jp hchg_after hchg_jo rfl
        (fun heq => hopp_ne (congrArg Prod.fst heq))
    obtain ⟨c1, hc1, hc1_sub⟩ := hex_cyc q1 hchg_after
    obtain ⟨c2, hc2, hc2_sub⟩ := hex_cyc q2 hchg_jo
    have hfb : AcyclicOn D (Finset.univ \ (c1.toFinset ∪ c2.toFinset)) :=
      h.acyclicOn_compl_of_two_disjoint hc1 hc2 fun v hv1 hv2 =>
        Finset.disjoint_left.mp hdisj12 (hc1_sub v hv1) (hc2_sub v hv2)
    ext v; simp only [Finset.mem_univ, iff_true]
    obtain ⟨x, hx, hxv⟩ := h.feedback_outNbr_univ hfb v
    have hxW : x ∈ W := by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q1, hchg_after, hc1_sub x (List.mem_toFinset.mp h1)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q2, hchg_jo, hc2_sub x (List.mem_toFinset.mp h2)⟩
    exact hW_out_sub x hxW v hxv
  -- Now exhaust the 4 remaining cases on `((fixSide 0).card, (fixSide 1).card) ∈ {0,1,2} × {0,1,2}`!
  have h0_le2 := hside_has_chg 0
  have h1_le2 := hside_has_chg 1
  -- Case A: `P = ∅` (both sides 0 fixed) → `D.induce W` has `δ⁺ ≥ 5`, contradicting `bermond_thomassen_k3`!
  by_cases hfix_any : ∃ p : Fin 2 × Fin 3, isFixed p
  · have hPW_univ : P ∪ W = Finset.univ := hPW_univ_of_fixed hfix_any
    -- Case B: Some side has 2 fixed positions → the first fixed vertex receives from ALL of `W`,
    -- leaving `outDeg ≤ |P| - 1 ≤ 3`, impossible!
    by_cases htwo : ∃ i : Fin 2, (fixSide i).card = 2
    · obtain ⟨i, hi2⟩ := htwo
      -- Find `j` such that `(i, j)` and `(i, j+1)` are fixed and `(i, j+2)` is changing.
      have hpair_fix : ∃ j : Fin 3, isFixed (i, j) ∧ isFixed (i, j + 1) ∧ ¬ isFixed (i, j + 2) := by
        have h0 := isFixed (i, 0)
        by_cases f0 : isFixed (i, 0) <;> by_cases f1 : isFixed (i, 1) <;> by_cases f2 : isFixed (i, 2)
        · exfalso
          have : fixSide i = Finset.univ := by
            ext x; simp only [fixSide, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            fin_cases x <;> assumption
          rw [this] at hi2; simp at hi2
        · exact ⟨0, f0, f1, f2⟩
        · exact ⟨2, f2, f0, f1⟩
        · exfalso
          have : fixSide i = {0} := by
            ext x; simp only [fixSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            fin_cases x <;> simp [f0, f1, f2]
          rw [this] at hi2; simp at hi2
        · exact ⟨1, f1, f2, f0⟩
        · exfalso
          have : fixSide i = {1} := by
            ext x; simp only [fixSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            fin_cases x <;> simp [f0, f1, f2]
          rw [this] at hi2; simp at hi2
        · exfalso
          have : fixSide i = {2} := by
            ext x; simp only [fixSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            fin_cases x <;> simp [f0, f1, f2]
          rw [this] at hi2; simp at hi2
        · exfalso
          have : fixSide i = ∅ := by
            ext x; simp only [fixSide, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            fin_cases x <;> assumption
          rw [this] at hi2; simp at hi2
      obtain ⟨j, hfj, hfj1, hcfj2⟩ := hpair_fix
      -- Every `v ∈ W` points to `f 0 i j`!
      have hall_in_W : ∀ v ∈ W, D.adj v (f 0 i j) := by
        intro v hv
        obtain ⟨q, hchg, hvo⟩ := (Finset.mem_filter.mp hv).2
        have hne : q ≠ (i, j + 1) := fun heq => hchg (heq ▸ hfj1)
        exact hfixed_arc_in (i, j) q hfj hchg hne v hvo
      -- So `outNeighbors D (f 0 i j) ⊆ P.erase (f 0 i j)`.
      have hsubP : outNeighbors D (f 0 i j) ⊆ P.erase (f 0 i j) := by
        intro u hu
        have hadj := (Finset.mem_filter.mp hu).2
        have hne : u ≠ f 0 i j := fun heq => D.loopless _ (heq ▸ hadj)
        have huPW : u ∈ P ∪ W := by rw [hPW_univ]; exact Finset.mem_univ u
        rcases Finset.mem_union.mp huPW with huP | huW
        · exact Finset.mem_erase.mpr ⟨hne, huP⟩
        · exact absurd hadj (h.hori u (f 0 i j) (hall_in_W u huW))
      have hP_le4 : P.card ≤ 4 := by
        have hsub_img : P ⊆ (Finset.univ.filter fun q : Fin 2 × Fin 3 => isFixed q).image
            (fun q => f 0 q.1 q.2) := by
          intro v hv
          obtain ⟨q, hfq, rfl⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfq⟩, rfl⟩
        have hc := (Finset.card_le_card hsub_img).trans Finset.card_image_le
        have htot : (Finset.univ.filter fun q : Fin 2 × Fin 3 => isFixed q).card =
            (fixSide 0).card + (fixSide 1).card := by
          have hbij : (Finset.univ.filter fun q : Fin 2 × Fin 3 => isFixed q) =
              ((fixSide 0).image (Prod.mk 0)) ∪ ((fixSide 1).image (Prod.mk 1)) := by
            ext ⟨qi, qj⟩; fin_cases qi <;> simp [fixSide]
          rw [hbij, Finset.card_union_of_disjoint (by
                rw [Finset.disjoint_left]; intro ⟨a', b'⟩ h1 h2
                simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
                obtain ⟨_, _, h1a, _⟩ := h1; obtain ⟨_, _, h2a, _⟩ := h2
                rw [← h1a] at h2a; exact absurd h2a (by decide)),
              Finset.card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2),
              Finset.card_image_of_injective _ (fun _ _ heq => (Prod.mk.inj heq).2)]
        have hother := hside_has_chg (i + 1)
        fin_cases i
        · simp at hother ⊢; omega
        · simp at hother ⊢; omega
      have hmemP : f 0 i j ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (i, j), hfj, rfl⟩
      have hc := Finset.card_le_card hsubP
      rw [Finset.card_erase_of_mem hmemP] at hc
      have h4 : 4 ≤ (outNeighbors D (f 0 i j)).card := h.outDeg_ge_four _
      omega
    -- Now each side has at most 1 fixed position.
    push Not at htwo
    have h0_le1 : (fixSide 0).card ≤ 1 := Nat.le_of_lt_succ (lt_of_le_of_ne h0_le2 (htwo 0))
    have h1_le1 : (fixSide 1).card ≤ 1 := Nat.le_of_lt_succ (lt_of_le_of_ne h1_le2 (htwo 1))
    by_cases hboth1 : (fixSide 0).card = 1 ∧ (fixSide 1).card = 1
    · -- Case C: Each side has exactly 1 fixed position → 3 pairwise disjoint cycles in `W`!
      obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hboth1.1
      obtain ⟨j1, hj1⟩ := Finset.card_eq_one.mp hboth1.2
      have hfj0 : isFixed (0, j0) := (Finset.mem_filter.mp (show j0 ∈ fixSide 0 by rw [hj0]; simp)).2
      have hfj1 : isFixed (1, j1) := (Finset.mem_filter.mp (show j1 ∈ fixSide 1 by rw [hj1]; simp)).2
      have hc_after0 : ¬ isFixed (0, j0 + 1) := fun hf => by
        have hmem : j0 + 1 ∈ fixSide 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        rw [hj0, Finset.mem_singleton] at hmem
        fin_cases j0 <;> simp at hmem
      have hc_after1 : ¬ isFixed (1, j1 + 1) := fun hf => by
        have hmem : j1 + 1 ∈ fixSide 1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        rw [hj1, Finset.mem_singleton] at hmem
        fin_cases j1 <;> simp at hmem
      have hc_third : ¬ isFixed (0, j0 + 2) := fun hf => by
        have hmem : j0 + 2 ∈ fixSide 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
        rw [hj0, Finset.mem_singleton] at hmem
        fin_cases j0 <;> simp at hmem
      let q0 : Fin 2 × Fin 3 := (0, j0 + 1)
      let q1 : Fin 2 × Fin 3 := (1, j1 + 1)
      let q2 : Fin 2 × Fin 3 := (0, j0 + 2)
      have hd01 : Disjoint (occ q0) (occ q1) :=
        hocc_disj_after_fixed (0, j0) q0 q1 hfj0 hc_after0 hc_after1 rfl (by simp [q0, q1])
      have hd02 : Disjoint (occ q0) (occ q2) :=
        hocc_disj_after_fixed (0, j0) q0 q2 hfj0 hc_after0 hc_third rfl
          (by intro heq; have := congrArg Prod.snd heq; fin_cases j0 <;> simp [q0, q2] at this)
      have hd12 : Disjoint (occ q1) (occ q2) :=
        hocc_disj_after_fixed (1, j1) q1 q2 hfj1 hc_after1 hc_third rfl (by simp [q1, q2])
      obtain ⟨c0, hc0, hc0_sub⟩ := hex_cyc q0 hc_after0
      obtain ⟨c1, hc1, hc1_sub⟩ := hex_cyc q1 hc_after1
      obtain ⟨c2, hc2, hc2_sub⟩ := hex_cyc q2 hc_third
      exact h.hno3 (hasKDisjointDirCycles_three_of_triple hc0 hc1 hc2
        (fun v hv0 hv1 => Finset.disjoint_left.mp hd01 (hc0_sub v hv0) (hc1_sub v hv1))
        (fun v hv0 hv2 => Finset.disjoint_left.mp hd02 (hc0_sub v hv0) (hc2_sub v hv2))
        (fun v hv1 hv2 => Finset.disjoint_left.mp hd12 (hc1_sub v hv1) (hc2_sub v hv2)))
    · -- Case D: Exactly 1 fixed position overall (`P = {f 0 p0}`) → `D[W \ occ q0]` has `δ⁺ ≥ 3`!
      obtain ⟨p0, hfp0⟩ := hfix_any
      have honly : ∀ q : Fin 2 × Fin 3, isFixed q → q = p0 := by
        intro q hfq
        rcases p0 with ⟨pi, pj⟩; rcases q with ⟨qi, qj⟩
        have hsum_le1 : (fixSide 0).card + (fixSide 1).card ≤ 1 := by omega
        fin_cases pi <;> fin_cases qi
        · have hsub : ({pj, qj} : Finset (Fin 3)) ⊆ fixSide 0 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hc := Finset.card_le_card hsub
          by_contra hne
          have hne_j : pj ≠ qj := fun h => hne (by rw [h])
          rw [Finset.card_pair hne_j] at hc; omega
        · have h1 : 1 ≤ (fixSide 0).card := Finset.card_pos.mpr ⟨pj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp0⟩⟩
          have h2 : 1 ≤ (fixSide 1).card := Finset.card_pos.mpr ⟨qj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfq⟩⟩
          omega
        · have h1 : 1 ≤ (fixSide 1).card := Finset.card_pos.mpr ⟨pj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp0⟩⟩
          have h2 : 1 ≤ (fixSide 0).card := Finset.card_pos.mpr ⟨qj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfq⟩⟩
          omega
        · have hsub : ({pj, qj} : Finset (Fin 3)) ⊆ fixSide 1 := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
          have hc := Finset.card_le_card hsub
          by_contra hne
          have hne_j : pj ≠ qj := fun h => hne (by rw [h])
          rw [Finset.card_pair hne_j] at hc; omega
      let q0 : Fin 2 × Fin 3 := (p0.1, p0.2 + 1)
      have hcq0 : ¬ isFixed q0 := fun hf => by
        have := honly q0 hf
        rcases p0 with ⟨pi, pj⟩; have := congrArg Prod.snd this; fin_cases pj <;> simp [q0] at this
      have hP_eq : P = {f 0 p0.1 p0.2} := by
        ext v; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨q, hfq, rfl⟩; rw [honly q hfq]
        · rintro rfl; exact ⟨p0, hfp0, rfl⟩
      let S : Finset (Fin n) := Finset.univ \ (P ∪ occ q0)
      have hq1_chg : ¬ isFixed (p0.1 + 1, 0) := fun hf => by
        have := honly (p0.1 + 1, 0) hf
        rcases p0 with ⟨pi, _⟩; have := congrArg Prod.fst this; fin_cases pi <;> simp at this
      obtain ⟨c0, hc0, hc0_sub⟩ := hex_cyc q0 hcq0
      obtain ⟨c1, hc1, hc1_sub⟩ := hex_cyc (p0.1 + 1, 0) hq1_chg
      have hd01 : Disjoint (occ q0) (occ (p0.1 + 1, 0)) :=
        hocc_disj_after_fixed p0 q0 (p0.1 + 1, 0) hfp0 hcq0 hq1_chg rfl
          (by rcases p0 with ⟨pi, _⟩; fin_cases pi <;> simp [q0])
      have hS_ne : Nonempty {v : Fin n // v ∈ S} := by
        have hc1_ne := hc1.1
        cases c1 with
        | nil => exact absurd rfl hc1_ne
        | cons x rest =>
          have hx_occ := hc1_sub x List.mem_cons_self
          have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (p0.1 + 1, 0), hq1_chg, hx_occ⟩
          exact ⟨⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hm => by
            rcases Finset.mem_union.mp hm with hP | hO
            · exact Finset.disjoint_left.mp hPW_disj hP hxW
            · exact Finset.disjoint_left.mp hd01 hO hx_occ⟩⟩⟩
      -- Every `v ∈ S` lies in `W` and enters at some step `r`, hitting at most `{f r p0, f r q0}` in `P ∪ occ q0`!
      have hdegS : ∀ u : {v : Fin n // v ∈ S}, 3 ≤ outDeg (D.induce S) u := by
        intro u
        have huW : u.1 ∈ W := by
          have huPW : u.1 ∈ P ∪ W := by rw [hPW_univ]; exact Finset.mem_univ u.1
          rcases Finset.mem_union.mp huPW with hP | hW
          · exact absurd (Finset.mem_union_left _ hP) (Finset.mem_sdiff.mp u.2).2
          · exact hW
        obtain ⟨qu, hchgu, hu_occ⟩ := (Finset.mem_filter.mp huW).2
        have hqu_ne : qu ≠ q0 := fun heq =>
          (Finset.mem_sdiff.mp u.2).2 (Finset.mem_union_right _ (heq ▸ hu_occ))
        obtain ⟨r, hr_eq, _⟩ := hentry qu hchgu u.1 hu_occ
        have hsub2 : ((P ∪ occ q0).filter fun y => D.adj u.1 y) ⊆
            {f 0 p0.1 p0.2, f r q0.1 q0.2} := by
          intro y hy
          rcases Finset.mem_filter.mp hy with ⟨hyPO, huy⟩
          rw [hr_eq] at huy
          obtain ⟨q, rfl⟩ := mem_pairSet_iff.mp (htin_spec (F r) y huy)
          by_cases hqp : q = p0
          · rw [hqp]; change f r p0.1 p0.2 ∈ _; rw [hfp0 r]; simp
          · by_cases hqq : q = q0
            · rw [hqq]; change f r q0.1 q0.2 ∈ _; simp
            · exfalso
              have hchg_q : ¬ isFixed q := fun hf => hqp (honly q hf)
              rcases Finset.mem_union.mp hyPO with hP | hO
              · rw [hP_eq, Finset.mem_singleton] at hP
                exact hqp ((F r).2.injective (hP.trans (hfp0 r).symm))
              · exact Finset.disjoint_left.mp
                  (hocc_disj_after_fixed p0 q0 q hfp0 hcq0 hchg_q rfl hqq) hO (hmem_occ q r)
        have hcard_le2 : ((P ∪ occ q0).filter fun y => D.adj u.1 y).card ≤ 2 :=
          (Finset.card_le_card hsub2).trans (Finset.card_le_two)
        have hs := outDeg_split_sdiff D (P ∪ occ q0) u
        change outDeg D u.1 = outDeg (D.induce S) u + ((P ∪ occ q0).filter fun y => D.adj u.1 y).card at hs
        have h5 : outDeg D u.1 = 5 := h.hout_hi u.1 (hW_ne_w u.1 huW)
        omega
      obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k2 (D.induce S) hdegS
      obtain ⟨hk1, hk1S⟩ := lift_dirCycle_from_induce (hC 0)
      obtain ⟨hk2, hk2S⟩ := lift_dirCycle_from_induce (hC 1)
      refine h.hno3 (hasKDisjointDirCycles_three_of_triple hc0 hk1 hk2 ?_ ?_ ?_)
      · intro v hv0 hv1
        exact (Finset.mem_sdiff.mp (hk1S v hv1)).2 (Finset.mem_union_right _ (hc0_sub v hv0))
      · intro v hv0 hv2
        exact (Finset.mem_sdiff.mp (hk2S v hv2)).2 (Finset.mem_union_right _ (hc0_sub v hv0))
      · intro v hv1 hv2
        rcases List.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
        rcases List.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
        exact hCdisj 0 1 (by decide) x₁ hx₁ (Subtype.ext heq ▸ hx₂)
  · -- Case A: No fixed position (`P = ∅`) → `D.induce W` has `δ⁺ ≥ 5`!
    push Not at hfix_any
    have hP_empty : P = ∅ := by
      ext v; simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨q, hfq, _⟩; exact hfix_any q hfq
    have hW_ne : Nonempty {v : Fin n // v ∈ W} := by
      obtain ⟨q, hchg⟩ := hex_chg
      exact ⟨⟨f 0 q.1 q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hchg, hmem_occ q 0⟩⟩⟩
    have hdegW : ∀ u : {v : Fin n // v ∈ W}, 5 ≤ outDeg (D.induce W) u := by
      intro u
      rw [outDeg_induce_eq_filter_card]
      have heq : W.filter (fun y => D.adj u.1 y) = outNeighbors D u.1 := by
        ext y; simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h1 => h1.2, fun huy => ⟨by
          have := hW_out_sub u.1 u.2 y huy
          rwa [hP_empty, Finset.empty_union] at this, huy⟩⟩
      rw [heq]
      change 5 ≤ outDeg D u.1
      rw [h.hout_hi u.1 (hW_ne_w u.1 u.2)]
    obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k3 (D.induce W) hdegW
    obtain ⟨hk0, _⟩ := lift_dirCycle_from_induce (hC 0)
    obtain ⟨hk1, _⟩ := lift_dirCycle_from_induce (hC 1)
    obtain ⟨hk2, _⟩ := lift_dirCycle_from_induce (hC 2)
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple hk0 hk1 hk2 ?_ ?_ ?_)
    · intro v hv0 hv1
      rcases List.mem_map.mp hv0 with ⟨x₀, hx₀, rfl⟩
      rcases List.mem_map.mp hv1 with ⟨x₁, hx₁, heq⟩
      exact hCdisj 0 1 (by decide) x₀ hx₀ (Subtype.ext heq ▸ hx₁)
    · intro v hv0 hv2
      rcases List.mem_map.mp hv0 with ⟨x₀, hx₀, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
      exact hCdisj 0 2 (by decide) x₀ hx₀ (Subtype.ext heq ▸ hx₂)
    · intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
      exact hCdisj 1 2 (by decide) x₁ hx₁ (Subtype.ext heq ▸ hx₂)

/-! ## Section 4: Prefix Weak-Triangle Structure (Equation (3)) -/

/-- A vertex `p` lies on a strong triangle in `D`. -/
def LiesOnStrongTri {n : ℕ} (D : Digraph (Fin n)) (w p : Fin n) : Prop :=
  ∃ x y : Fin n, IsTriangle D p x y ∧ IsStrongTri D w p x y

/-- **Prefix Weak-Triangle Structure (Equation (3), §3):**
For ANY disjoint pair of triangles `A, B` with `O(w) ⊆ A ∪ B` (whether `w ∈ R` or `w ∈ A ∪ B`),
fix a topological order `ord` of `R = V \ (A ∪ B)`. If no vertex `≤ i` in `ord` lies on a strong
triangle, then for `p = (ord i).1` lying on any triangle `(p, x, y)`:
1. `x` is the UNIQUE out-neighbor of `p` in `A ∪ B`.
2. `x` and `y` lie in opposite triangles of `{A, B}`, with `D.adj w x ∧ D.adj w y` and
   `x⁻, y⁻ ∈ univPreds D p x y`. -/
theorem prefix_weak_triangle_structure {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {a0 a1 a2 b0 b1 b2 : Fin n}
    (hA : IsTriangle D a0 a1 a2) (hB : IsTriangle D b0 b1 b2)
    (hdisj : Disjoint ({a0, a1, a2} : Finset (Fin n)) {b0, b1, b2})
    (hw_out : ∀ u : Fin n, D.adj w u → u ∈ ({a0, a1, a2} ∪ {b0, b1, b2} : Finset (Fin n)))
    (ord : Fin (Finset.univ \ ({a0, a1, a2} ∪ {b0, b1, b2} : Finset (Fin n))).card ≃
      {v : Fin n // v ∈ Finset.univ \ ({a0, a1, a2} ∪ {b0, b1, b2} : Finset (Fin n))})
    (hord : ∀ i j, D.adj (ord i).1 (ord j).1 → i < j) :
    ∀ (i : Fin (Finset.univ \ ({a0, a1, a2} ∪ {b0, b1, b2} : Finset (Fin n))).card),
      (∀ j ≤ i, ¬ LiesOnStrongTri D w (ord j).1) →
      ∀ x y : Fin n, IsTriangle D (ord i).1 x y →
        (({a0, a1, a2} ∪ {b0, b1, b2} : Finset (Fin n)).filter fun u => D.adj (ord i).1 u) = {x} ∧
        ∃ xm ym : Fin n,
          (((x ∈ ({a0, a1, a2} : Finset (Fin n)) ∧ y ∈ ({b0, b1, b2} : Finset (Fin n)) ∧
              (∃ xp, IsTriangle D xm x xp ∧ ({xm, x, xp} : Finset (Fin n)) = {a0, a1, a2}) ∧
              (∃ yp, IsTriangle D ym y yp ∧ ({ym, y, yp} : Finset (Fin n)) = {b0, b1, b2})) ∨
            (x ∈ ({b0, b1, b2} : Finset (Fin n)) ∧ y ∈ ({a0, a1, a2} : Finset (Fin n)) ∧
              (∃ xp, IsTriangle D xm x xp ∧ ({xm, x, xp} : Finset (Fin n)) = {b0, b1, b2}) ∧
              (∃ yp, IsTriangle D ym y yp ∧ ({ym, y, yp} : Finset (Fin n)) = {a0, a1, a2}))) ∧
           xm ∈ univPreds D (ord i).1 x y ∧ ym ∈ univPreds D (ord i).1 x y ∧
           D.adj w x ∧ D.adj w y) := by
  let Aset : Finset (Fin n) := {a0, a1, a2}
  let Bset : Finset (Fin n) := {b0, b1, b2}
  let X : Finset (Fin n) := Aset ∪ Bset
  let R : Finset (Fin n) := Finset.univ \ X
  have hno_same_side : ∀ (i : Fin R.card) (hno : ∀ j ≤ i, ¬ LiesOnStrongTri D w (ord j).1)
      (ih : ∀ j < i, ∀ x' y' : Fin n, IsTriangle D (ord j).1 x' y' →
        (X.filter fun u => D.adj (ord j).1 u) = {x'})
      (x y : Fin n), IsTriangle D (ord i).1 x y →
      (D.adj w x ∧ D.adj w y ∧ x ∈ X ∧ y ∈ X ∧ univPreds D (ord i).1 x y ⊆ X) ∧
      ¬ (x ∈ Aset ∧ y ∈ Aset) ∧ ¬ (x ∈ Bset ∧ y ∈ Bset) := by
    intro i hno ih x y htri
    let p := (ord i).1
    have hpR : p ∈ R := (ord i).2
    have hp_notX : p ∉ X := (Finset.mem_sdiff.mp hpR).2
    have hnot_dom : w ∉ univPreds D p x y := fun hwm =>
      hp_notX (hw_out p (mem_univPreds.mp hwm).1)
    have hnot_strong : ¬ IsStrongTri D w p x y := fun hs => hno i le_rfl ⟨x, y, htri, hs⟩
    obtain ⟨_, hcard2⟩ := h.weak_tri_hits_two htri hnot_dom hnot_strong
    have hnot_wp : ¬ D.adj w p := fun hwp => hp_notX (hw_out p hwp)
    have hwx_wy : D.adj w x ∧ D.adj w y := by
      have hsub : (({p, x, y} : Finset (Fin n)).filter fun u => D.adj w u) ⊆ {x, y} := by
        intro u hu; rcases Finset.mem_filter.mp hu with ⟨huT, hwu⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huT ⊢
        rcases huT with rfl | rfl | rfl
        · exact absurd hwu hnot_wp
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq : (({p, x, y} : Finset (Fin n)).filter fun u => D.adj w u) = {x, y} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair htri.2.1, hcard2])
      exact ⟨(Finset.mem_filter.mp (heq.symm ▸ (by simp : x ∈ ({x, y} : Finset (Fin n))))).2,
             (Finset.mem_filter.mp (heq.symm ▸ (by simp : y ∈ ({x, y} : Finset (Fin n))))).2⟩
    have hxX : x ∈ X := hw_out x hwx_wy.1
    have hyX : y ∈ X := hw_out y hwx_wy.2
    have hU_sub_X : univPreds D p x y ⊆ X := by
      intro r hr
      by_contra hr_notX
      have hrR : r ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr_notX⟩
      let j := ord.symm ⟨r, hrR⟩
      have hjeq : (ord j).1 = r := congrArg Subtype.val (ord.apply_symm_apply _)
      have hji : j < i := hord j i (hjeq.symm ▸ (mem_univPreds.mp hr).1)
      have hall_r : ∀ u ∈ [p, x, y], D.adj r u := fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases mem_univPreds.mp hr with ⟨hrp, hrx, hry⟩
        rcases hu with rfl | rfl | rfl
        · exact hrp
        · exact hrx
        · exact hry
      obtain ⟨u1, u2, _, _, hr_tri⟩ := h.exists_witness_triangle_of_dom_cycle htri.isDirCycle hall_r
      have hsing := ih j hji u1 u2 (hjeq.symm ▸ hr_tri)
      have hx_mem : x ∈ X.filter fun u => D.adj (ord j).1 u :=
        Finset.mem_filter.mpr ⟨hxX, hjeq.symm ▸ (mem_univPreds.mp hr).2.1⟩
      have hy_mem : y ∈ X.filter fun u => D.adj (ord j).1 u :=
        Finset.mem_filter.mpr ⟨hyX, hjeq.symm ▸ (mem_univPreds.mp hr).2.2⟩
      rw [hsing, Finset.mem_singleton] at hx_mem hy_mem
      exact htri.2.1 (hx_mem.trans hy_mem.symm)
    have hU_ge2 : 2 ≤ (univPreds D p x y).card := h.two_univPreds_of_not_dom htri hnot_dom
    have hnot_AA : ¬ (x ∈ Aset ∧ y ∈ Aset) := by
      rintro ⟨hxA, hyA⟩
      obtain ⟨z, hxyz, hsetA⟩ := tri_pair_in_tri h.hori hA hxA hyA htri.2.2.2.2.1
      have hU_sub_B : univPreds D p x y ⊆ Bset := by
        intro r hr
        rcases Finset.mem_union.mp (hU_sub_X hr) with hrA | hrB
        · have hr' : r ∈ ({x, y, z} : Finset (Fin n)) := hsetA.symm ▸ hrA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases mem_univPreds.mp hr with ⟨_, hrx, hry⟩
          rcases hr' with rfl | rfl | rfl
          · exact absurd hrx (D.loopless _)
          · exact absurd hry (D.loopless _)
          · exact absurd hry (h.hori y r hxyz.2.2.2.2.1)
        · exact hrB
      have hdisj_TB : Disjoint ({p, x, y} : Finset (Fin n)) Bset := by
        rw [Finset.disjoint_left]; intro v hv hvB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp_notX (Finset.mem_union_right _ hvB)
        · exact Finset.disjoint_left.mp hdisj hxA hvB
        · exact Finset.disjoint_left.mp hdisj hyA hvB
      have hle1 := cross_restriction_at_most_one_full h htri hB hdisj_TB
      have hsub_f : univPreds D p x y ⊆ Bset.filter fun b => D.adj b p ∧ D.adj b x ∧ D.adj b y :=
        fun r hr => Finset.mem_filter.mpr ⟨hU_sub_B hr, mem_univPreds.mp hr⟩
      have hc := (Finset.card_le_card hsub_f).trans hle1
      omega
    have hnot_BB : ¬ (x ∈ Bset ∧ y ∈ Bset) := by
      rintro ⟨hxB, hyB⟩
      obtain ⟨z, hxyz, hsetB⟩ := tri_pair_in_tri h.hori hB hxB hyB htri.2.2.2.2.1
      have hU_sub_A : univPreds D p x y ⊆ Aset := by
        intro r hr
        rcases Finset.mem_union.mp (hU_sub_X hr) with hrA | hrB
        · exact hrA
        · have hr' : r ∈ ({x, y, z} : Finset (Fin n)) := hsetB.symm ▸ hrB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
          rcases mem_univPreds.mp hr with ⟨_, hrx, hry⟩
          rcases hr' with rfl | rfl | rfl
          · exact absurd hrx (D.loopless _)
          · exact absurd hry (D.loopless _)
          · exact absurd hry (h.hori y r hxyz.2.2.2.2.1)
      have hdisj_TA : Disjoint ({p, x, y} : Finset (Fin n)) Aset := by
        rw [Finset.disjoint_left]; intro v hv hvA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact hp_notX (Finset.mem_union_left _ hvA)
        · exact Finset.disjoint_left.mp hdisj hvA hxB
        · exact Finset.disjoint_left.mp hdisj hvA hyB
      have hle1 := cross_restriction_at_most_one_full h htri hA hdisj_TA
      have hsub_f : univPreds D p x y ⊆ Aset.filter fun a => D.adj a p ∧ D.adj a x ∧ D.adj a y :=
        fun r hr => Finset.mem_filter.mpr ⟨hU_sub_A hr, mem_univPreds.mp hr⟩
      have hc := (Finset.card_le_card hsub_f).trans hle1
      omega
    exact ⟨⟨hwx_wy.1, hwx_wy.2, hxX, hyX, hU_sub_X⟩, hnot_AA, hnot_BB⟩
  suffices hmain : ∀ m : ℕ, ∀ (i : Fin R.card), i.val = m →
      (∀ j ≤ i, ¬ LiesOnStrongTri D w (ord j).1) →
      ∀ x y : Fin n, IsTriangle D (ord i).1 x y →
        (X.filter fun u => D.adj (ord i).1 u) = {x} ∧
        ∃ xm ym : Fin n,
          (((x ∈ Aset ∧ y ∈ Bset ∧
              (∃ xp, IsTriangle D xm x xp ∧ ({xm, x, xp} : Finset (Fin n)) = Aset) ∧
              (∃ yp, IsTriangle D ym y yp ∧ ({ym, y, yp} : Finset (Fin n)) = Bset)) ∨
            (x ∈ Bset ∧ y ∈ Aset ∧
              (∃ xp, IsTriangle D xm x xp ∧ ({xm, x, xp} : Finset (Fin n)) = Bset) ∧
              (∃ yp, IsTriangle D ym y yp ∧ ({ym, y, yp} : Finset (Fin n)) = Aset))) ∧
           xm ∈ univPreds D (ord i).1 x y ∧ ym ∈ univPreds D (ord i).1 x y ∧
           D.adj w x ∧ D.adj w y) by
    intro i hno x y htri
    exact hmain i.val i rfl hno x y htri
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i him hno x y htri
    have hih : ∀ j < i, ∀ x' y' : Fin n, IsTriangle D (ord j).1 x' y' →
        (X.filter fun u => D.adj (ord j).1 u) = {x'} := fun j hji x' y' ht' =>
      (ih j.val (by omega) j rfl (fun k hkj => hno k (hkj.trans hji.le)) x' y' ht').1
    obtain ⟨⟨hwx, hwy, hxX, hyX, hU_sub_X⟩, hnot_AA, hnot_BB⟩ :=
      hno_same_side i hno hih x y htri
    have hnot_dom : w ∉ univPreds D (ord i).1 x y := fun hwm =>
      (Finset.mem_sdiff.mp (ord i).2).2 (hw_out _ (mem_univPreds.mp hwm).1)
    have hU_ge2 : 2 ≤ (univPreds D (ord i).1 x y).card := h.two_univPreds_of_not_dom htri hnot_dom
    rcases Finset.mem_union.mp hxX with hxA | hxB <;> rcases Finset.mem_union.mp hyX with hyA | hyB
    · exact absurd ⟨hxA, hyA⟩ hnot_AA
    · obtain ⟨xm, xp, hxtri, hAeq⟩ := tri_elem_pred_succ hA hxA
      obtain ⟨ym, yp, hytri, hBeq⟩ := tri_elem_pred_succ hB hyB
      have hU_sub2 : univPreds D (ord i).1 x y ⊆ {xm, ym} := by
        intro r hr
        rcases mem_univPreds.mp hr with ⟨_, hrx, hry⟩
        rcases Finset.mem_union.mp (hU_sub_X hr) with hrA | hrB
        · have hr' : r ∈ ({xm, x, xp} : Finset (Fin n)) := hAeq.symm ▸ hrA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr' ⊢
          rcases hr' with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hrx (D.loopless _)
          · exact absurd hrx (h.hori x r hxtri.2.2.2.2.1)
        · have hr' : r ∈ ({ym, y, yp} : Finset (Fin n)) := hBeq.symm ▸ hrB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr' ⊢
          rcases hr' with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hry (D.loopless _)
          · exact absurd hry (h.hori y r hytri.2.2.2.2.1)
      have hUeq : univPreds D (ord i).1 x y = {xm, ym} :=
        Finset.eq_of_subset_of_card_le hU_sub2 ((Finset.card_le_two).trans hU_ge2)
      have hxmU : xm ∈ univPreds D (ord i).1 x y := hUeq.symm ▸ (by simp)
      have hymU : ym ∈ univPreds D (ord i).1 x y := hUeq.symm ▸ (by simp)
      have hsing : (X.filter fun u => D.adj (ord i).1 u) = {x} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huX, hpu⟩
          rcases Finset.mem_union.mp huX with huA | huB
          · have hu' : u ∈ ({xm, x, xp} : Finset (Fin n)) := hAeq.symm ▸ huA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact absurd hpu (h.hori u _ (mem_univPreds.mp hxmU).1)
            · rfl
            · have ht' : IsTriangle D (ord i).1 u xm :=
                isTriangle_of_adj hpu hxtri.2.2.2.2.2 (mem_univPreds.mp hxmU).1
              have hnoAA' := (hno_same_side i hno hih u xm ht').2.1
              exact absurd ⟨by rw [show Aset = {xm, x, u} from hAeq.symm]; simp,
                            by rw [show Aset = {xm, x, u} from hAeq.symm]; simp⟩ hnoAA'
          · have hu' : u ∈ ({ym, y, yp} : Finset (Fin n)) := hBeq.symm ▸ huB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact absurd hpu (h.hori u _ (mem_univPreds.mp hymU).1)
            · exact absurd hpu (h.hori u _ htri.2.2.2.2.2)
            · have ht' : IsTriangle D (ord i).1 u ym :=
                isTriangle_of_adj hpu hytri.2.2.2.2.2 (mem_univPreds.mp hymU).1
              exact absurd ⟨by rw [show Bset = {ym, y, u} from hBeq.symm]; simp,
                            by rw [show Bset = {ym, y, u} from hBeq.symm]; simp⟩
                (hno_same_side i hno hih u ym ht').2.2
        · rintro rfl; exact ⟨hxX, htri.2.2.2.1⟩
      exact ⟨hsing, xm, ym, Or.inl ⟨hxA, hyB, ⟨xp, hxtri, hAeq⟩, ⟨yp, hytri, hBeq⟩⟩,
        hxmU, hymU, hwx, hwy⟩
    · obtain ⟨xm, xp, hxtri, hBeq⟩ := tri_elem_pred_succ hB hxB
      obtain ⟨ym, yp, hytri, hAeq⟩ := tri_elem_pred_succ hA hyA
      have hU_sub2 : univPreds D (ord i).1 x y ⊆ {xm, ym} := by
        intro r hr
        rcases mem_univPreds.mp hr with ⟨_, hrx, hry⟩
        rcases Finset.mem_union.mp (hU_sub_X hr) with hrA | hrB
        · have hr' : r ∈ ({ym, y, yp} : Finset (Fin n)) := hAeq.symm ▸ hrA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr' ⊢
          rcases hr' with rfl | rfl | rfl
          · exact Or.inr rfl
          · exact absurd hry (D.loopless _)
          · exact absurd hry (h.hori y r hytri.2.2.2.2.1)
        · have hr' : r ∈ ({xm, x, xp} : Finset (Fin n)) := hBeq.symm ▸ hrB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr' ⊢
          rcases hr' with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hrx (D.loopless _)
          · exact absurd hrx (h.hori x r hxtri.2.2.2.2.1)
      have hUeq : univPreds D (ord i).1 x y = {xm, ym} :=
        Finset.eq_of_subset_of_card_le hU_sub2 ((Finset.card_le_two).trans hU_ge2)
      have hxmU : xm ∈ univPreds D (ord i).1 x y := hUeq.symm ▸ (by simp)
      have hymU : ym ∈ univPreds D (ord i).1 x y := hUeq.symm ▸ (by simp)
      have hsing : (X.filter fun u => D.adj (ord i).1 u) = {x} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨huX, hpu⟩
          rcases Finset.mem_union.mp huX with huA | huB
          · have hu' : u ∈ ({ym, y, yp} : Finset (Fin n)) := hAeq.symm ▸ huA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact absurd hpu (h.hori u _ (mem_univPreds.mp hymU).1)
            · exact absurd hpu (h.hori u _ htri.2.2.2.2.2)
            · have ht' : IsTriangle D (ord i).1 u ym :=
                isTriangle_of_adj hpu hytri.2.2.2.2.2 (mem_univPreds.mp hymU).1
              exact absurd ⟨by rw [show Aset = {ym, y, u} from hAeq.symm]; simp,
                            by rw [show Aset = {ym, y, u} from hAeq.symm]; simp⟩
                (hno_same_side i hno hih u ym ht').2.1
          · have hu' : u ∈ ({xm, x, xp} : Finset (Fin n)) := hBeq.symm ▸ huB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact absurd hpu (h.hori u _ (mem_univPreds.mp hxmU).1)
            · rfl
            · have ht' : IsTriangle D (ord i).1 u xm :=
                isTriangle_of_adj hpu hxtri.2.2.2.2.2 (mem_univPreds.mp hxmU).1
              exact absurd ⟨by rw [show Bset = {xm, x, u} from hBeq.symm]; simp,
                            by rw [show Bset = {xm, x, u} from hBeq.symm]; simp⟩
                (hno_same_side i hno hih u xm ht').2.2
        · rintro rfl; exact ⟨hxX, htri.2.2.2.1⟩
      exact ⟨hsing, xm, ym, Or.inr ⟨hxB, hyA, ⟨xp, hxtri, hBeq⟩, ⟨yp, hytri, hAeq⟩⟩,
        hxmU, hymU, hwx, hwy⟩
    · exact absurd ⟨hxB, hyB⟩ hnot_BB

/-! ## Section 5: First Strong Triangle, Second Pair (Equation (4)), and Contradiction -/

/-- At a terminal disjoint pair, some vertex of `R` lies on a strong triangle. -/
theorem exists_strong_triangle_meeting_R {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {s : Fin 2 → Fin 3 → Fin n} (hs : IsLabDisjPair D s)
    (hwR : w ∈ Finset.univ \ pairSet s)
    (hwsink : ∀ u ∈ Finset.univ \ pairSet s, ¬ D.adj w u)
    (hwin : ∃ x ∈ pairSet s, D.adj x w) :
    ∃ r ∈ Finset.univ \ pairSet s, LiesOnStrongTri D w r := by
  have hw_out : ∀ u, D.adj w u → u ∈ pairSet s := fun u hu => by
    by_contra hnot
    exact hwsink u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩) hu
  have hsub_pair : outNeighbors D w ⊆ pairSet s := fun u hu =>
    hw_out u (Finset.mem_filter.mp hu).2
  have h4 : (outNeighbors D w).card = 4 := h.hout_w
  let Aset : Finset (Fin n) := {s 0 0, s 0 1, s 0 2}
  let Bset : Finset (Fin n) := {s 1 0, s 1 1, s 1 2}
  have hsum : (Aset.filter fun u => D.adj w u).card + (Bset.filter fun u => D.adj w u).card = 4 := by
    have hpart : outNeighbors D w = (Aset.filter fun u => D.adj w u) ∪ (Bset.filter fun u => D.adj w u) := by
      ext u; simp only [outNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hwu
        rcases Finset.mem_union.mp (hw_out u hwu) with hA | hB
        · exact Or.inl ⟨hA, hwu⟩
        · exact Or.inr ⟨hB, hwu⟩
      · rintro (⟨_, hwu⟩ | ⟨_, hwu⟩) <;> exact hwu
    have hdisj_f : Disjoint (Aset.filter fun u => D.adj w u) (Bset.filter fun u => D.adj w u) :=
      hs.2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.card_union_of_disjoint hdisj_f, ← hpart, h4]
  have hA_le3 : (Aset.filter fun u => D.adj w u).card ≤ 3 :=
    (Finset.card_filter_le _ _).trans (tri_card_triple (hs.1 0)).le
  have hB_le3 : (Bset.filter fun u => D.adj w u).card ≤ 3 :=
    (Finset.card_filter_le _ _).trans (tri_card_triple (hs.1 1)).le
  refine ⟨w, hwR, ?_⟩
  by_cases hA3 : (Aset.filter fun u => D.adj w u).card = 3
  · have heq : Aset.filter (fun u => D.adj w u) = Aset :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [tri_card_triple (hs.1 0)]; omega)
    obtain ⟨u, p, _, _, htri⟩ := h.exists_witness_triangle_of_dom_cycle (hs.1 0).isDirCycle
      (fun v hv => (Finset.mem_filter.mp (show v ∈ Aset.filter (fun u => D.adj w u) by
        rw [heq]; simpa [Aset] using hv)).2)
    exact ⟨u, p, htri, isStrongTri_of_mem (by simp)⟩
  · by_cases hB3 : (Bset.filter fun u => D.adj w u).card = 3
    · have heq : Bset.filter (fun u => D.adj w u) = Bset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [tri_card_triple (hs.1 1)]; omega)
      obtain ⟨u, p, _, _, htri⟩ := h.exists_witness_triangle_of_dom_cycle (hs.1 1).isDirCycle
        (fun v hv => (Finset.mem_filter.mp (show v ∈ Bset.filter (fun u => D.adj w u) by
          rw [heq]; simpa [Bset] using hv)).2)
      exact ⟨u, p, htri, isStrongTri_of_mem (by simp)⟩
    · -- Shape `2 + 2`: pick `x ∈ pairSet s` with `x → w`, then `w → x⁻ → x → w` is a strong triangle!
      have hA2 : (Aset.filter fun u => D.adj w u).card = 2 := by omega
      have hB2 : (Bset.filter fun u => D.adj w u).card = 2 := by omega
      obtain ⟨x, hxX, hxw⟩ := hwin
      have hside : ∀ (T : Finset (Fin n)) (t0 t1 t2 : Fin n),
          T = {t0, t1, t2} → IsTriangle D t0 t1 t2 →
          (T.filter fun u => D.adj w u).card = 2 → x ∈ T →
          LiesOnStrongTri D w w := by
        intro T t0 t1 t2 hTeq ht hT2 hxT
        subst hTeq
        obtain ⟨xm, xp, hx_tri, hx_eq⟩ := tri_elem_pred_succ ht hxT
        have hnot_wx : ¬ D.adj w x := h.hori x w hxw
        have hsub : (({t0, t1, t2} : Finset (Fin n)).filter fun u => D.adj w u) ⊆ {xm, xp} := by
          intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, hwv⟩
          rw [← hx_eq] at hvT; simp only [Finset.mem_insert, Finset.mem_singleton] at hvT ⊢
          rcases hvT with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hwv hnot_wx
          · exact Or.inr rfl
        have heq : (({t0, t1, t2} : Finset (Fin n)).filter fun u => D.adj w u) = {xm, xp} :=
          Finset.eq_of_subset_of_card_le hsub (by exact Finset.card_le_two.trans (by omega))
        have hwxm : D.adj w xm := (Finset.mem_filter.mp (show xm ∈ (({t0, t1, t2} : Finset (Fin n)).filter fun u => D.adj w u) by rw [heq]; simp)).2
        exact ⟨xm, x, isTriangle_of_adj hwxm hx_tri.2.2.2.1 hxw, isStrongTri_of_mem (by simp)⟩
      rcases Finset.mem_union.mp hxX with hxA | hxB
      · exact hside Aset _ _ _ rfl (hs.1 0) hA2 hxA
      · exact hside Bset _ _ _ rfl (hs.1 1) hB2 hxB

/-- **First Strong Triangle Form (§3 L117–121):**
At a terminal disjoint pair, taking the earliest strong-triangle vertex `q ∈ R` and then
minimizing `r ∈ R` over strong triangles `(a, q, r)` with `a ∈ A ∪ B`, after possibly swapping
the sides we get `A = (a, c, u)`, `C = (a, q, r)` with `q < r`, `q ≠ w`, `r ≠ w`, at least one
dominator `p ∈ U(C) ∩ R`, and every such `p` satisfies `p < q` and admits `b ∈ B` with
`u → p, b` and `w → a, b`. -/
theorem first_strong_triangle_form {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {s : Fin 2 → Fin 3 → Fin n} (hs : IsLabDisjPair D s)
    (hwR : w ∈ Finset.univ \ pairSet s)
    (hwsink : ∀ u ∈ Finset.univ \ pairSet s, ¬ D.adj w u)
    (hwin : ∃ x ∈ pairSet s, D.adj x w)
    (ord : Fin (Finset.univ \ pairSet s).card ≃ {v : Fin n // v ∈ Finset.univ \ pairSet s})
    (hord : ∀ i j, D.adj (ord i).1 (ord j).1 → i < j) :
    ∃ (iq ir : Fin (Finset.univ \ pairSet s).card) (a c u b0 b1 b2 : Fin n),
      let Aset : Finset (Fin n) := {a, c, u}
      let Bset : Finset (Fin n) := {b0, b1, b2}
      let q := (ord iq).1
      let r := (ord ir).1
      IsTriangle D a c u ∧ IsTriangle D b0 b1 b2 ∧ Disjoint Aset Bset ∧
      Aset ∪ Bset = pairSet s ∧
      iq < ir ∧ IsTriangle D a q r ∧ IsStrongTri D w a q r ∧
      q ≠ w ∧ r ≠ w ∧
      (∀ j < iq, ¬ LiesOnStrongTri D w (ord j).1) ∧
      (∀ (j : Fin (Finset.univ \ pairSet s).card) (x : Fin n),
        x ∈ pairSet s → IsTriangle D x q (ord j).1 → IsStrongTri D w x q (ord j).1 → ir ≤ j) ∧
      (univPreds D a q r ∩ (Finset.univ \ pairSet s)).Nonempty ∧
      (∀ p ∈ univPreds D a q r ∩ (Finset.univ \ pairSet s),
        (∃ ip : Fin (Finset.univ \ pairSet s).card, (ord ip).1 = p ∧ ip < iq) ∧
        (∃ b ∈ Bset, IsTriangle D p a b ∧ D.adj u p ∧ D.adj u b ∧ D.adj w a ∧ D.adj w b)) := by
  let R : Finset (Fin n) := Finset.univ \ pairSet s
  have hR_acyc : AcyclicOn D R := hs.acyclicOn_compl h
  have hw_out : ∀ v, D.adj w v → v ∈ pairSet s := fun v hv => by
    by_contra hnot
    exact hwsink v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩) hv
  -- Step 1: Pick the earliest `iq : Fin R.card` whose vertex `q` lies on a strong triangle.
  let Sidx : Finset (Fin R.card) := Finset.univ.filter fun i => LiesOnStrongTri D w (ord i).1
  have hSidx_ne : Sidx.Nonempty := by
    obtain ⟨v, hvR, hvs⟩ := exists_strong_triangle_meeting_R h hs hwR hwsink hwin
    refine ⟨ord.symm ⟨v, hvR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have heq : (ord (ord.symm ⟨v, hvR⟩)).1 = v := congrArg Subtype.val (ord.apply_symm_apply _)
    exact heq.symm ▸ hvs
  let iq : Fin R.card := Sidx.min' hSidx_ne
  let q : Fin n := (ord iq).1
  have hqR : q ∈ R := (ord iq).2
  have hq_notX : q ∉ pairSet s := (Finset.mem_sdiff.mp hqR).2
  have hq_strong : LiesOnStrongTri D w q := (Finset.mem_filter.mp (Finset.min'_mem Sidx hSidx_ne)).2
  have hbefore_q : ∀ j < iq, ¬ LiesOnStrongTri D w (ord j).1 := fun j hj hjs =>
    not_lt_of_ge (Finset.min'_le Sidx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩)) hj
  -- Step 2: Every strong triangle through `q` has the form `(a, q, r)` with `a ∈ pairSet s`, `r ∈ R`, `q < r`.
  have hstrong_q_form : ∀ x y : Fin n, IsTriangle D q x y → IsStrongTri D w q x y →
      ∃ (ir : Fin R.card) (a : Fin n), a ∈ pairSet s ∧ iq < ir ∧
        IsTriangle D a q (ord ir).1 ∧ IsStrongTri D w a q (ord ir).1 := by
    intro x y htri hst
    have hU_ge3 : 3 ≤ (univPreds D q x y).card := hst.three_univPreds h htri
    let A0 : Finset (Fin n) := {s 0 0, s 0 1, s 0 2}
    let B0 : Finset (Fin n) := {s 1 0, s 1 1, s 1 2}
    have hnot_both_X : ¬ (x ∈ pairSet s ∧ y ∈ pairSet s) := by
      rintro ⟨hxX, hyX⟩
      -- No `p ∈ R` can dominate `(q, x, y)` by `prefix_weak_triangle_structure`.
      have hU_sub_X : univPreds D q x y ⊆ pairSet s := by
        intro p hp
        by_contra hp_notX
        have hpR : p ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp_notX⟩
        let ip := ord.symm ⟨p, hpR⟩
        have hipeq : (ord ip).1 = p := congrArg Subtype.val (ord.apply_symm_apply _)
        have hip_lt : ip < iq := hord ip iq (hipeq.symm ▸ (mem_univPreds.mp hp).1)
        have hall_p : ∀ v ∈ [q, x, y], D.adj p v := fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases mem_univPreds.mp hp with ⟨h1, h2, h3⟩
          rcases hv with rfl | rfl | rfl; exact h1; exact h2; exact h3
        obtain ⟨u1, u2, _, _, hp_tri⟩ := h.exists_witness_triangle_of_dom_cycle htri.isDirCycle hall_p
        have hsing := (prefix_weak_triangle_structure h (hs.1 0) (hs.1 1) hs.2 hw_out ord hord ip
          (fun j hj => hbefore_q j (lt_of_le_of_lt hj hip_lt)) u1 u2 (hipeq.symm ▸ hp_tri)).1
        have hx_m : x ∈ ({s 0 0, s 0 1, s 0 2} ∪ {s 1 0, s 1 1, s 1 2} : Finset (Fin n)) := hxX
        have hy_m : y ∈ ({s 0 0, s 0 1, s 0 2} ∪ {s 1 0, s 1 1, s 1 2} : Finset (Fin n)) := hyX
        have hx_eq : x = u1 := by
          have := (Finset.ext_iff.mp hsing x).mp (Finset.mem_filter.mpr ⟨hx_m, hipeq.symm ▸ (mem_univPreds.mp hp).2.1⟩)
          exact Finset.mem_singleton.mp this
        have hy_eq : y = u1 := by
          have := (Finset.ext_iff.mp hsing y).mp (Finset.mem_filter.mpr ⟨hy_m, hipeq.symm ▸ (mem_univPreds.mp hp).2.2⟩)
          exact Finset.mem_singleton.mp this
        exact htri.2.1 (hx_eq.trans hy_eq.symm)
      rcases Finset.mem_union.mp hxX with hxA | hxB <;> rcases Finset.mem_union.mp hyX with hyA | hyB
      · obtain ⟨z, hxyz, hAeq⟩ := tri_pair_in_tri h.hori (hs.1 0) hxA hyA htri.2.2.2.2.1
        have hU_sub_B : univPreds D q x y ⊆ B0 := fun p hp => by
          rcases Finset.mem_union.mp (hU_sub_X hp) with hpA | hpB
          · have hp' : p ∈ ({x, y, z} : Finset (Fin n)) := hAeq.symm ▸ hpA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
            rcases hp' with rfl | rfl | rfl
            · exact absurd hpx (D.loopless _)
            · exact absurd hpy (D.loopless _)
            · exact absurd hpy (h.hori y p hxyz.2.2.2.2.1)
          · exact hpB
        have hdisj_TB : Disjoint ({q, x, y} : Finset (Fin n)) B0 := by
          rw [Finset.disjoint_left]; intro v hv hvB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hq_notX (Finset.mem_union_right _ hvB)
          · exact Finset.disjoint_left.mp hs.2 hxA hvB
          · exact Finset.disjoint_left.mp hs.2 hyA hvB
        have hle1 := cross_restriction_at_most_one_full h htri (hs.1 1) hdisj_TB
        have hsf : univPreds D q x y ⊆ B0.filter fun b => D.adj b q ∧ D.adj b x ∧ D.adj b y :=
          fun p hp => Finset.mem_filter.mpr ⟨hU_sub_B hp, mem_univPreds.mp hp⟩
        have hc := (Finset.card_le_card hsf).trans hle1
        omega
      · obtain ⟨xm, xp, hxtri, hAeq⟩ := tri_elem_pred_succ (hs.1 0) hxA
        obtain ⟨ym, yp, hytri, hBeq⟩ := tri_elem_pred_succ (hs.1 1) hyB
        have hU_sub2 : univPreds D q x y ⊆ {xm, ym} := fun p hp => by
          rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
          rcases Finset.mem_union.mp (hU_sub_X hp) with hpA | hpB
          · have hp' : p ∈ ({xm, x, xp} : Finset (Fin n)) := hAeq.symm ▸ hpA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
            rcases hp' with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hpx (D.loopless _)
            · exact absurd hpx (h.hori x p hxtri.2.2.2.2.1)
          · have hp' : p ∈ ({ym, y, yp} : Finset (Fin n)) := hBeq.symm ▸ hpB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
            rcases hp' with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact absurd hpy (D.loopless _)
            · exact absurd hpy (h.hori y p hytri.2.2.2.2.1)
        have hc := (Finset.card_le_card hU_sub2).trans Finset.card_le_two
        omega
      · obtain ⟨xm, xp, hxtri, hBeq⟩ := tri_elem_pred_succ (hs.1 1) hxB
        obtain ⟨ym, yp, hytri, hAeq⟩ := tri_elem_pred_succ (hs.1 0) hyA
        have hU_sub2 : univPreds D q x y ⊆ {xm, ym} := fun p hp => by
          rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
          rcases Finset.mem_union.mp (hU_sub_X hp) with hpA | hpB
          · have hp' : p ∈ ({ym, y, yp} : Finset (Fin n)) := hAeq.symm ▸ hpA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
            rcases hp' with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact absurd hpy (D.loopless _)
            · exact absurd hpy (h.hori y p hytri.2.2.2.2.1)
          · have hp' : p ∈ ({xm, x, xp} : Finset (Fin n)) := hBeq.symm ▸ hpB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
            rcases hp' with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd hpx (D.loopless _)
            · exact absurd hpx (h.hori x p hxtri.2.2.2.2.1)
        have hc := (Finset.card_le_card hU_sub2).trans Finset.card_le_two
        omega
      · obtain ⟨z, hxyz, hBeq⟩ := tri_pair_in_tri h.hori (hs.1 1) hxB hyB htri.2.2.2.2.1
        have hU_sub_A : univPreds D q x y ⊆ A0 := fun p hp => by
          rcases Finset.mem_union.mp (hU_sub_X hp) with hpA | hpB
          · exact hpA
          · have hp' : p ∈ ({x, y, z} : Finset (Fin n)) := hBeq.symm ▸ hpB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
            rcases hp' with rfl | rfl | rfl
            · exact absurd hpx (D.loopless _)
            · exact absurd hpy (D.loopless _)
            · exact absurd hpy (h.hori y p hxyz.2.2.2.2.1)
        have hdisj_TA : Disjoint ({q, x, y} : Finset (Fin n)) A0 := by
          rw [Finset.disjoint_left]; intro v hv hvA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact hq_notX (Finset.mem_union_left _ hvA)
          · exact Finset.disjoint_left.mp hs.2 hvA hxB
          · exact Finset.disjoint_left.mp hs.2 hvA hyB
        have hle1 := cross_restriction_at_most_one_full h htri (hs.1 0) hdisj_TA
        have hsf : univPreds D q x y ⊆ A0.filter fun a => D.adj a q ∧ D.adj a x ∧ D.adj a y :=
          fun p hp => Finset.mem_filter.mpr ⟨hU_sub_A hp, mem_univPreds.mp hp⟩
        have hc := (Finset.card_le_card hsf).trans hle1
        omega
    -- Also not both `x, y ∈ R` (since `R` is acyclic).
    by_cases hxX : x ∈ pairSet s
    · have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyX => hnot_both_X ⟨hxX, hyX⟩⟩
      let iy := ord.symm ⟨y, hyR⟩
      have hiyeq : (ord iy).1 = y := congrArg Subtype.val (ord.apply_symm_apply _)
      have hst_y : LiesOnStrongTri D w y := ⟨q, x, htri.rot2, hst.rot2⟩
      have hle : iq ≤ iy := Finset.min'_le Sidx iy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiyeq.symm ▸ hst_y⟩)
      have hlt : iy < iq := hord iy iq (hiyeq.symm ▸ htri.2.2.2.2.2)
      exact absurd hlt (not_lt_of_ge hle)
    · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxX⟩
      by_cases hyX : y ∈ pairSet s
      · let ix := ord.symm ⟨x, hxR⟩
        have hixeq : (ord ix).1 = x := congrArg Subtype.val (ord.apply_symm_apply _)
        have hlt : iq < ix := hord iq ix (hixeq.symm ▸ htri.2.2.2.1)
        exact ⟨ix, y, hyX, hlt, hixeq.symm ▸ htri.rot2, hixeq.symm ▸ hst.rot2⟩
      · exfalso
        have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyX⟩
        exact acyclicOn_no_dirCycle_in hR_acyc htri.isDirCycle fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact hqR
          · exact hxR
          · exact hyR
  -- Step 3: Minimize `ir` over all `(a, ir)` with `a ∈ pairSet s`, `IsTriangle D a q (ord ir)`, `IsStrongTri`.
  let Ridx : Finset (Fin R.card) := Finset.univ.filter fun j =>
    ∃ a ∈ pairSet s, IsTriangle D a q (ord j).1 ∧ IsStrongTri D w a q (ord j).1
  have hRidx_ne : Ridx.Nonempty := by
    obtain ⟨x, y, ht, hst⟩ := hq_strong
    obtain ⟨ir, a, haX, _, hta, hsa⟩ := hstrong_q_form x y ht hst
    exact ⟨ir, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, haX, hta, hsa⟩⟩
  let ir : Fin R.card := Ridx.min' hRidx_ne
  obtain ⟨a, haX, hC_tri, hC_strong⟩ := (Finset.mem_filter.mp (Finset.min'_mem Ridx hRidx_ne)).2
  let r : Fin n := (ord ir).1
  have hrR : r ∈ R := (ord ir).2
  have hir_min : ∀ (j : Fin R.card) (x : Fin n),
      x ∈ pairSet s → IsTriangle D x q (ord j).1 → IsStrongTri D w x q (ord j).1 → ir ≤ j :=
    fun j x hx ht hst => Finset.min'_le Ridx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ht, hst⟩)
  have hiq_lt_ir : iq < ir := hord iq ir hC_tri.2.2.2.2.1
  -- WLOG (swapping sides of `s`), `a` lies on side 0!
  have hswap : ∃ (c u b0 b1 b2 : Fin n),
      IsTriangle D a c u ∧ IsTriangle D b0 b1 b2 ∧
      Disjoint ({a, c, u} : Finset (Fin n)) {b0, b1, b2} ∧
      ({a, c, u} : Finset (Fin n)) ∪ {b0, b1, b2} = pairSet s := by
    rcases Finset.mem_union.mp haX with ha0 | ha1
    · obtain ⟨u, c, ht0, heq0⟩ := tri_elem_pred_succ (hs.1 0) ha0
      have htA : IsTriangle D a c u := ht0.rot1
      have hrot0 : ({a, c, u} : Finset (Fin n)) = {u, a, c} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      have hAeq : ({a, c, u} : Finset (Fin n)) = {s 0 0, s 0 1, s 0 2} := hrot0.trans heq0
      exact ⟨c, u, s 1 0, s 1 1, s 1 2, htA, hs.1 1, by rw [hAeq]; exact hs.2, by rw [hAeq]; rfl⟩
    · obtain ⟨u, c, ht1, heq1⟩ := tri_elem_pred_succ (hs.1 1) ha1
      have htA : IsTriangle D a c u := ht1.rot1
      have hrot1 : ({a, c, u} : Finset (Fin n)) = {u, a, c} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      have hAeq : ({a, c, u} : Finset (Fin n)) = {s 1 0, s 1 1, s 1 2} := hrot1.trans heq1
      exact ⟨c, u, s 0 0, s 0 1, s 0 2, htA, hs.1 0,
        by rw [hAeq]; exact hs.2.symm, by rw [hAeq, Finset.union_comm]; rfl⟩
  obtain ⟨c, u, b0, b1, b2, hA_tri, hB_tri, hdisj, hunion⟩ := hswap
  let Aset : Finset (Fin n) := {a, c, u}
  let Bset : Finset (Fin n) := {b0, b1, b2}
  -- `univPreds D a q r ∩ R` is nonempty (at most `u` from `A` and at most 1 from `B`).
  have hU_R_ne : (univPreds D a q r ∩ R).Nonempty := by
    have hge3 : 3 ≤ (univPreds D a q r).card := hC_strong.three_univPreds h hC_tri
    have hdisj_CB : Disjoint ({a, q, r} : Finset (Fin n)) Bset := by
      rw [Finset.disjoint_left]; intro v hv hvB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hdisj (by simp) hvB
      · exact (Finset.mem_sdiff.mp hqR).2 (hunion ▸ Finset.mem_union_right _ hvB)
      · exact (Finset.mem_sdiff.mp hrR).2 (hunion ▸ Finset.mem_union_right _ hvB)
    have hB_le1 := cross_restriction_at_most_one_full h hC_tri hB_tri hdisj_CB
    have hA_sub_u : (univPreds D a q r ∩ Aset) ⊆ {u} := fun v hv => by
      rcases Finset.mem_inter.mp hv with ⟨hvU, hvA⟩
      have hva : D.adj v a := (mem_univPreds.mp hvU).1
      have hvA' : v ∈ ({a, c, u} : Finset (Fin n)) := hvA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvA' ⊢
      rcases hvA' with rfl | rfl | rfl
      · exact absurd hva (D.loopless _)
      · exact absurd hva (h.hori a v hA_tri.2.2.2.1)
      · rfl
    have hpart : (univPreds D a q r).card ≤
        (univPreds D a q r ∩ Aset).card + (univPreds D a q r ∩ Bset).card +
        (univPreds D a q r ∩ R).card := by
      have hsub : univPreds D a q r ⊆
          (univPreds D a q r ∩ Aset) ∪ (univPreds D a q r ∩ Bset) ∪ (univPreds D a q r ∩ R) := by
        intro v hv
        by_cases hvX : v ∈ pairSet s
        · rcases Finset.mem_union.mp (hunion.symm ▸ hvX) with hvA | hvB
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvA⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvB⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hA_le1 : (univPreds D a q r ∩ Aset).card ≤ 1 := (Finset.card_le_card hA_sub_u).trans (by simp)
    have hB_le1' : (univPreds D a q r ∩ Bset).card ≤ 1 := by
      refine (Finset.card_le_card fun v hv => ?_).trans hB_le1
      rcases Finset.mem_inter.mp hv with ⟨hvU, hvB⟩
      exact Finset.mem_filter.mpr ⟨hvB, mem_univPreds.mp hvU⟩
    exact Finset.card_pos.mp (by omega)
  -- For every `p ∈ U(C) ∩ R`: `p < q`, and `prefix_weak_triangle_structure` gives `b ∈ B` with
  -- `p → a → b → p`, `u → p, b`, `w → a, b`!
  have hp_prop : ∀ p ∈ univPreds D a q r ∩ R,
      (∃ ip : Fin R.card, (ord ip).1 = p ∧ ip < iq) ∧
      (∃ b ∈ Bset, IsTriangle D p a b ∧ D.adj u p ∧ D.adj u b ∧ D.adj w a ∧ D.adj w b) := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpU, hpR⟩
    let ip := ord.symm ⟨p, hpR⟩
    have hipeq : (ord ip).1 = p := congrArg Subtype.val (ord.apply_symm_apply _)
    have hip_lt : ip < iq := hord ip iq (hipeq.symm ▸ (mem_univPreds.mp hpU).2.1)
    have hall_p : ∀ v ∈ [a, q, r], D.adj p v := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases mem_univPreds.mp hpU with ⟨h1, h2, h3⟩
      rcases hv with rfl | rfl | rfl; exact h1; exact h2; exact h3
    obtain ⟨u1, u2, _, _, hp_tri⟩ := h.exists_witness_triangle_of_dom_cycle hC_tri.isDirCycle hall_p
    have hord_eq : Finset.univ \ (Aset ∪ Bset) = R := by rw [hunion]
    let eR : {v : Fin n // v ∈ Finset.univ \ (Aset ∪ Bset)} ≃ {v : Fin n // v ∈ R} :=
      Equiv.subtypeEquivRight fun v => by rw [hord_eq]
    have hcard_eq : (Finset.univ \ (Aset ∪ Bset)).card = R.card := by rw [hord_eq]
    let ord' : Fin (Finset.univ \ (Aset ∪ Bset)).card ≃ {v : Fin n // v ∈ Finset.univ \ (Aset ∪ Bset)} :=
      (finCongr hcard_eq).trans (ord.trans eR.symm)
    have hord'_val : ∀ i : Fin (Finset.univ \ (Aset ∪ Bset)).card,
        (ord' i).1 = (ord (finCongr hcard_eq i)).1 := fun i => rfl
    have hord' : ∀ i j, D.adj (ord' i).1 (ord' j).1 → i < j := fun i j hij => by
      have := hord (finCongr hcard_eq i) (finCongr hcard_eq j) hij
      exact this
    let ip' : Fin (Finset.univ \ (Aset ∪ Bset)).card := (finCongr hcard_eq).symm ip
    have hip'_val : (ord' ip').1 = p := by
      rw [hord'_val, Equiv.apply_symm_apply, hipeq]
    have hno' : ∀ j ≤ ip', ¬ LiesOnStrongTri D w (ord' j).1 := fun j hj => by
      rw [hord'_val]
      refine hbefore_q _ (lt_of_le_of_lt ?_ hip_lt)
      change (finCongr hcard_eq j).val ≤ ip.val
      have : j.val ≤ ip'.val := hj
      simpa [ip'] using this
    have hw_out' : ∀ v, D.adj w v → v ∈ Aset ∪ Bset := fun v hv => hunion.symm ▸ hw_out v hv
    obtain ⟨hsing, xm, ym, hcase, hxmU, _, hwx, hwy⟩ :=
      prefix_weak_triangle_structure h hA_tri hB_tri hdisj hw_out' ord' hord' ip' hno' u1 u2
        (hip'_val.symm ▸ hp_tri)
    have ha_in_f : a ∈ (Aset ∪ Bset).filter fun v => D.adj (ord' ip').1 v :=
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (by simp [Aset]), hip'_val.symm ▸ (mem_univPreds.mp hpU).1⟩
    rw [hsing, Finset.mem_singleton] at ha_in_f
    have hu1_eq : u1 = a := ha_in_f.symm
    rcases hcase with ⟨_, hu2B, ⟨xp, hxtri, hAeq⟩, _⟩ | ⟨haB, _⟩
    · have hxm_eq : xm = u := by
        have hm : xm ∈ ({a, c, u} : Finset (Fin n)) := hAeq ▸ (by simp : xm ∈ ({xm, u1, xp} : Finset (Fin n)))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd (hu1_eq ▸ hxtri.2.2.2.1) (D.loopless _)
        · exact absurd (hu1_eq ▸ hxtri.2.2.2.1) (h.hori a xm hA_tri.2.2.2.1)
        · rfl
      subst hxm_eq
      rcases mem_univPreds.mp hxmU with ⟨hup, _, hub⟩
      exact ⟨⟨ip, hipeq, hip_lt⟩, u2, hu2B, by rw [← hu1_eq]; exact hp_tri,
        by rwa [hip'_val] at hup, hub, hu1_eq ▸ hwx, hwy⟩
    · exact absurd (hu1_eq ▸ haB) (Finset.disjoint_left.mp hdisj (by simp))
  -- `q ≠ w` (since `q → r ∈ R`) and `r ≠ w` (since `p → w → b → p` is an earlier strong triangle).
  have hqw : q ≠ w := fun heq => (Finset.mem_sdiff.mp hrR).2 (hw_out r (heq ▸ hC_tri.2.2.2.2.1))
  have hrw : r ≠ w := fun heq => by
    obtain ⟨p, hp⟩ := hU_R_ne
    obtain ⟨⟨ip, hipeq, hip_lt⟩, b, _, hptri, _, _, _, hwb⟩ := hp_prop p hp
    have hpr : D.adj p w := heq ▸ (mem_univPreds.mp (Finset.mem_inter.mp hp).1).2.2
    have hst_p : IsTriangle D p w b := isTriangle_of_adj hpr hwb hptri.2.2.2.2.2
    exact hbefore_q ip hip_lt (hipeq.symm ▸ ⟨w, b, hst_p, isStrongTri_of_mem (by simp)⟩)
  exact ⟨iq, ir, a, c, u, b0, b1, b2, hA_tri, hB_tri, hdisj, hunion, hiq_lt_ir, hC_tri, hC_strong,
    hqw, hrw, hbefore_q, hir_min, hU_R_ne, hp_prop⟩

/-- **Second Pair Forces Unique Hit (Equation (4), §3 L125–129):**
At the new pair `C = (a, q, r)` and `B`, `w` is the sole sink of `R' = univ \ (C ∪ B)`, forcing
`O(w) = {a} ∪ B` (so `w ↛ c` and `w ↛ u`). -/
theorem second_pair_forces_unique_hit {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w)
    {a c u b0 b1 b2 : Fin n}
    (hA : IsTriangle D a c u) (hB : IsTriangle D b0 b1 b2)
    (hdisj : Disjoint ({a, c, u} : Finset (Fin n)) {b0, b1, b2})
    (hw_out : ∀ v, D.adj w v → v ∈ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n)))
    (ord : Fin (Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n))).card ≃
      {v : Fin n // v ∈ Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n))})
    (hord : ∀ i j, D.adj (ord i).1 (ord j).1 → i < j)
    {iq ir : Fin (Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n))).card}
    (hiq_lt_ir : iq < ir)
    (hC : IsTriangle D a (ord iq).1 (ord ir).1)
    (hbefore_q : ∀ j < iq, ¬ LiesOnStrongTri D w (ord j).1)
    (hir_min : ∀ (j : Fin (Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n))).card) (x : Fin n),
      x ∈ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n)) →
      IsTriangle D x (ord iq).1 (ord j).1 → IsStrongTri D w x (ord iq).1 (ord j).1 → ir ≤ j)
    (hp0 : Fin n) (hp0R : hp0 ∈ Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n)))
    (hp0q : D.adj hp0 (ord iq).1) (hu_p0 : D.adj u hp0)
    (hwR : w ∈ Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n))) :
    outNeighbors D w = insert a {b0, b1, b2} := by
  let Aset : Finset (Fin n) := {a, c, u}
  let Bset : Finset (Fin n) := {b0, b1, b2}
  let X : Finset (Fin n) := Aset ∪ Bset
  let R : Finset (Fin n) := Finset.univ \ X
  let q : Fin n := (ord iq).1
  let r : Fin n := (ord ir).1
  let Cset : Finset (Fin n) := {a, q, r}
  let X' : Finset (Fin n) := Cset ∪ Bset
  let R' : Finset (Fin n) := Finset.univ \ X'
  have hdisj_CB : Disjoint Cset Bset := by
    rw [Finset.disjoint_left]; intro v hv hvB
    simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h1 | h1 | h1
    · rw [h1] at hvB; exact Finset.disjoint_left.mp hdisj (by simp) hvB
    · have h1' : v = (ord iq).1 := h1
      exact (Finset.mem_sdiff.mp (ord iq).2).2 (Finset.mem_union_right _ (h1' ▸ hvB))
    · have h1' : v = (ord ir).1 := h1
      exact (Finset.mem_sdiff.mp (ord ir).2).2 (Finset.mem_union_right _ (h1' ▸ hvB))
  have hR'_acyc : AcyclicOn D R' := h.acyclicOn_compl_pair hC hB hdisj_CB
  let s' : Fin 2 → Fin 3 → Fin n := ![![a, q, r], ![b0, b1, b2]]
  have hs' : IsLabDisjPair D s' := ⟨fun i => by fin_cases i <;> assumption, hdisj_CB⟩
  have hpair'_eq : pairSet s' = X' := rfl
  have hn11 := h.card_ge_eleven
  have hR'_card : R'.card = n - 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := hs'.pairSet_card; rw [hpair'_eq] at this; omega
  obtain ⟨t, htR', htsink⟩ := exists_sink_on hR'_acyc (Finset.card_pos.mp (by omega : 0 < R'.card))
  -- Neither `c` nor `u` can be a sink of `R'` (since `c → u → hp0` with `u, hp0 ∈ R'`).
  have hu_in_R' : u ∈ R' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huX' => by
    rcases Finset.mem_union.mp huX' with huC | huB
    · simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at huC
      rcases huC with h1 | h1 | h1
      · exact hA.2.2.1 h1
      · have h1' : (ord iq).1 = u := h1.symm
        exact (Finset.mem_sdiff.mp (ord iq).2).2 (Finset.mem_union_left _ (by rw [h1']; simp))
      · have h1' : (ord ir).1 = u := h1.symm
        exact (Finset.mem_sdiff.mp (ord ir).2).2 (Finset.mem_union_left _ (by rw [h1']; simp))
    · exact Finset.disjoint_left.mp hdisj (by simp) huB⟩
  have hp0_in_R' : hp0 ∈ R' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ hp0, fun hX' => by
    rcases Finset.mem_union.mp hX' with hC' | hB'
    · simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hC'
      rcases hC' with h1 | h1 | h1
      · exact (Finset.mem_sdiff.mp hp0R).2 (Finset.mem_union_left _ (by rw [h1]; simp))
      · exact D.loopless _ (h1 ▸ hp0q)
      · have h1lt := hord (ord.symm ⟨hp0, hp0R⟩) iq (by
          have heq : (ord (ord.symm ⟨hp0, hp0R⟩)).1 = hp0 := congrArg Subtype.val (ord.apply_symm_apply _)
          rwa [heq])
        have heq_r : (ord.symm ⟨hp0, hp0R⟩) = ir := by
          apply ord.injective; apply Subtype.ext
          rw [ord.apply_symm_apply]; exact h1
        rw [heq_r] at h1lt; exact not_lt_of_ge hiq_lt_ir.le h1lt
    · exact (Finset.mem_sdiff.mp hp0R).2 (Finset.mem_union_right _ hB')⟩
  have ht_ne_c : t ≠ c := fun heq => htsink u hu_in_R' (heq ▸ hA.2.2.2.2.1)
  have ht_ne_u : t ≠ u := fun heq => htsink hp0 hp0_in_R' (heq ▸ hu_p0)
  have htR : t ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun htX => by
    rcases Finset.mem_union.mp htX with htA | htB
    · simp only [Aset, Finset.mem_insert, Finset.mem_singleton] at htA
      rcases htA with rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp htR').2 (Finset.mem_union_left _ (by simp [Cset]))
      · exact ht_ne_c rfl
      · exact ht_ne_u rfl
    · exact (Finset.mem_sdiff.mp htR').2 (Finset.mem_union_right _ htB)⟩
  -- `t` MUST equal `w`!
  have htw : t = w := by
    by_contra ht_ne_w
    obtain ⟨p, ht_not_p, hp_t, hmiss, ht_in⟩ := high_sink_unique_miss h hs' (hpair'_eq.symm ▸ htR') ht_ne_w (hpair'_eq.symm ▸ htsink)
    obtain ⟨tx, ty, ht_tri⟩ := high_sink_lies_on_triangle h hs' (hpair'_eq.symm ▸ htR') ht_ne_w (hpair'_eq.symm ▸ htsink)
    let it := ord.symm ⟨t, htR⟩
    have hiteq : (ord it).1 = t := congrArg Subtype.val (ord.apply_symm_apply _)
    have ht_ne_q : it ≠ iq := fun heq =>
      (Finset.mem_sdiff.mp htR').2 (Finset.mem_union_left _ (by
        have : t = q := by rw [← hiteq, heq]
        simp [Cset, this]))
    have ht_ne_r : it ≠ ir := fun heq =>
      (Finset.mem_sdiff.mp htR').2 (Finset.mem_union_left _ (by
        have : t = r := by rw [← hiteq, heq]
        simp [Cset, this]))
    -- Case 1: `it < iq` contradicts `prefix_weak_triangle_structure` (since `t` has `≥ 3` exits in `X`).
    by_cases hlt_q : it < iq
    · have hsing := (prefix_weak_triangle_structure h hA hB hdisj hw_out ord hord it
        (fun j hj => hbefore_q j (lt_of_le_of_lt hj hlt_q)) tx ty (hiteq.symm ▸ ht_tri)).1
      have hcard_in_X : 3 ≤ (X.filter fun v => D.adj t v).card := by
        have hsub : (outNeighbors D t \ {q, r}) ⊆ X.filter fun v => D.adj t v := by
          intro v hv; rcases Finset.mem_sdiff.mp hv with ⟨hvo, hvqr⟩
          have htv : D.adj t v := (Finset.mem_filter.mp hvo).2
          have hvX' := ht_in v htv
          refine Finset.mem_filter.mpr ⟨?_, htv⟩
          rcases Finset.mem_union.mp hvX' with hvC | hvB
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hvC
            rcases hvC with rfl | rfl | rfl
            · exact Finset.mem_union_left _ (by simp [Aset])
            · exact absurd (by simp : q ∈ ({q, r} : Finset (Fin n))) hvqr
            · exact absurd (by simp : r ∈ ({q, r} : Finset (Fin n))) hvqr
          · exact Finset.mem_union_right _ hvB
        have h5 : (outNeighbors D t).card = 5 := h.hout_hi t ht_ne_w
        have hc := Finset.card_le_card hsub
        have hd : (outNeighbors D t).card - ({q, r} : Finset (Fin n)).card ≤ (outNeighbors D t \ {q, r}).card :=
          Finset.le_card_sdiff _ _
        have hqr2 : ({q, r} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      rw [hiteq] at hsing
      rw [hsing, Finset.card_singleton] at hcard_in_X
      omega
    -- Case 2: `ir < it` contradicts `t` missing only 1 vertex of `X'` (it misses both `q` and `r`).
    by_cases hgt_r : ir < it
    · have ht_not_q : ¬ D.adj t q := fun htq =>
        not_lt_of_ge (lt_trans hiq_lt_ir hgt_r).le (hord it iq (hiteq.symm ▸ htq))
      have ht_not_r : ¬ D.adj t r := fun htr =>
        not_lt_of_ge hgt_r.le (hord it ir (hiteq.symm ▸ htr))
      have hq_eq : (0, (1 : Fin 3)) = p := by
        by_contra hne; exact ht_not_q (hmiss (0, 1) hne)
      have hr_eq : (0, (2 : Fin 3)) = p := by
        by_contra hne; exact ht_not_r (hmiss (0, 2) hne)
      exact absurd (hq_eq.trans hr_eq.symm) (by decide)
    -- Case 3: `iq < it < ir` → `p = (0, 1)` (`q`), giving strong triangle `(a, q, t)` with `it < ir`!
    have hq_lt_t : iq < it := lt_of_le_of_ne (not_lt.mp hlt_q) ht_ne_q.symm
    have ht_lt_r : it < ir := lt_of_le_of_ne (not_lt.mp hgt_r) ht_ne_r
    have ht_not_q : ¬ D.adj t q := fun htq =>
      not_lt_of_ge hq_lt_t.le (hord it iq (hiteq.symm ▸ htq))
    have hp_eq : p = (0, 1) := by
      by_contra hne; exact ht_not_q (hmiss (0, 1) (Ne.symm hne))
    have hq_t : D.adj q t := by rw [hp_eq] at hp_t; exact hp_t
    have ht_a : D.adj t a := hmiss (0, 0) (by rw [hp_eq]; decide)
    have htri_aqt : IsTriangle D a q t := isTriangle_of_adj hC.2.2.2.1 hq_t ht_a
    have hst_aqt : IsStrongTri D w a q t := by
      have hw_not_mem : w ∉ ({a, q, t} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun heq => (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_left _ (by simp [heq])),
                fun heq => ?_, fun heq => ht_ne_w heq.symm⟩
        exact (Finset.mem_sdiff.mp (ord ir).2).2 (hw_out r (heq ▸ hC.2.2.2.2.1))
      have hnot_wq : ¬ D.adj w q := fun hwq => (Finset.mem_sdiff.mp (ord iq).2).2 (hw_out q hwq)
      have hnot_wt : ¬ D.adj w t := fun hwt => (Finset.mem_sdiff.mp htR).2 (hw_out t hwt)
      have hsub1 : (({a, q, t} : Finset (Fin n)).filter fun v => D.adj w v) ⊆ {a} := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvT, hwv⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvT ⊢
        rcases hvT with rfl | rfl | rfl
        · rfl
        · exact absurd hwv hnot_wq
        · exact absurd hwv hnot_wt
      have hle1 : (({a, q, t} : Finset (Fin n)).filter fun v => D.adj w v).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      refine ⟨fun ⟨_, hwq, _⟩ => hnot_wq hwq, fun ⟨_, hc2⟩ => by omega⟩
    have hle := hir_min it a (Finset.mem_union_left _ (by simp))
      (hiteq.symm ▸ htri_aqt) (hiteq.symm ▸ hst_aqt)
    exact not_lt_of_ge hle ht_lt_r
  -- Now `O(w) ⊆ X ∩ X' = {a} ∪ Bset`, and `|O(w)| = 4 = |{a} ∪ Bset|`, so equality!
  have hsub : outNeighbors D w ⊆ insert a Bset := by
    intro v hv
    have hwv : D.adj w v := (Finset.mem_filter.mp hv).2
    have hvX : v ∈ X := hw_out v hwv
    have hvX' : v ∈ X' := by
      by_contra hnot
      exact htsink v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩) (htw ▸ hwv)
    rcases Finset.mem_union.mp hvX' with hvC | hvB
    · simp only [Cset, Finset.mem_insert, Finset.mem_singleton] at hvC
      rcases hvC with hv | hv | hv
      · rw [hv]; exact Finset.mem_insert_self a Bset
      · have hv' : (ord iq).1 = v := hv.symm
        exact absurd (hv' ▸ hvX) (Finset.mem_sdiff.mp (ord iq).2).2
      · have hv' : (ord ir).1 = v := hv.symm
        exact absurd (hv' ▸ hvX) (Finset.mem_sdiff.mp (ord ir).2).2
    · exact Finset.mem_insert_of_mem hvB
  have hcard4 : (insert a Bset).card = 4 := by
    rw [Finset.card_insert_of_notMem (fun hm => Finset.disjoint_left.mp hdisj (by simp) hm),
        tri_card_triple hB]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard4]; exact (h.hout_w).ge)

/-- **`c ↛ w` (§3 L131):**
Replacing `u` by `w` yields `(a, c, w), B` with `O(w) ⊆ {a, c, w} ∪ B`, contradicting the prefix
structure at the first outside triangle vertex. -/
theorem c_not_adj_w {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w)
    {a c u b0 b1 b2 : Fin n}
    (hA : IsTriangle D a c u) (hB : IsTriangle D b0 b1 b2)
    (hdisj : Disjoint ({a, c, u} : Finset (Fin n)) {b0, b1, b2})
    (hwR : w ∈ Finset.univ \ ({a, c, u} ∪ {b0, b1, b2} : Finset (Fin n)))
    (hw_eq : outNeighbors D w = insert a {b0, b1, b2}) :
    ¬ D.adj c w := by
  intro hcw
  let Bset : Finset (Fin n) := {b0, b1, b2}
  let A'set : Finset (Fin n) := {a, c, w}
  let X'' : Finset (Fin n) := A'set ∪ Bset
  let R'' : Finset (Fin n) := Finset.univ \ X''
  have hwa : D.adj w a := (Finset.mem_filter.mp (hw_eq.symm ▸ Finset.mem_insert_self a Bset)).2
  have hA' : IsTriangle D a c w := isTriangle_of_adj hA.2.2.2.1 hcw hwa
  have hdisj' : Disjoint A'set Bset := by
    rw [Finset.disjoint_left]; intro v hv hvB
    simp only [A'set, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hdisj (by simp) hvB
    · exact Finset.disjoint_left.mp hdisj (by simp) hvB
    · exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_right _ hvB)
  have hw_out'' : ∀ v, D.adj w v → v ∈ X'' := fun v hv => by
    have hm : v ∈ insert a Bset := hw_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rcases Finset.mem_insert.mp hm with rfl | hvB
    · exact Finset.mem_union_left _ (by simp [A'set])
    · exact Finset.mem_union_right _ hvB
  have hR''_acyc : AcyclicOn D R'' := h.acyclicOn_compl_pair hA' hB hdisj'
  obtain ⟨ord'', hord''⟩ := exists_topological_order_on hR''_acyc
  -- `u ∈ R''` lies on the original triangle `(u, a, c)`.
  have hu_R'' : u ∈ R'' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huX => by
    rcases Finset.mem_union.mp huX with huA' | huB
    · simp only [A'set, Finset.mem_insert, Finset.mem_singleton] at huA'
      rcases huA' with rfl | rfl | rfl
      · exact hA.2.2.1 rfl
      · exact hA.2.1 rfl
      · exact (Finset.mem_sdiff.mp hwR).2 (Finset.mem_union_left _ (by simp))
    · exact Finset.disjoint_left.mp hdisj (by simp) huB⟩
  let Tidx : Finset (Fin R''.card) := Finset.univ.filter fun i =>
    ∃ x y : Fin n, IsTriangle D (ord'' i).1 x y
  have hTidx_ne : Tidx.Nonempty := by
    refine ⟨ord''.symm ⟨u, hu_R''⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, c, ?_⟩⟩
    have heq : (ord'' (ord''.symm ⟨u, hu_R''⟩)).1 = u := congrArg Subtype.val (ord''.apply_symm_apply _)
    exact heq.symm ▸ hA.rot2
  let iv : Fin R''.card := Tidx.min' hTidx_ne
  let v : Fin n := (ord'' iv).1
  have hvR'' : v ∈ R'' := (ord'' iv).2
  have hv_notX'' : v ∉ X'' := (Finset.mem_sdiff.mp hvR'').2
  have hmin_tri : ∀ j < iv, ∀ x y : Fin n, ¬ IsTriangle D (ord'' j).1 x y := fun j hj x y ht =>
    not_lt_of_ge (Finset.min'_le Tidx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, y, ht⟩)) hj
  have hno_dom_v : ∀ x y : Fin n, IsTriangle D v x y → univPreds D v x y ⊆ X'' := by
    intro x y ht p hp
    by_contra hp_notX''
    have hpR'' : p ∈ R'' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp_notX''⟩
    let ip := ord''.symm ⟨p, hpR''⟩
    have hipeq : (ord'' ip).1 = p := congrArg Subtype.val (ord''.apply_symm_apply _)
    have hlt : ip < iv := hord'' ip iv (hipeq.symm ▸ (mem_univPreds.mp hp).1)
    have hall : ∀ z ∈ [v, x, y], D.adj p z := fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases mem_univPreds.mp hp with ⟨h1, h2, h3⟩
      rcases hz with rfl | rfl | rfl; exact h1; exact h2; exact h3
    obtain ⟨u1, u2, _, _, hptri⟩ := h.exists_witness_triangle_of_dom_cycle ht.isDirCycle hall
    exact hmin_tri ip hlt u1 u2 (hipeq.symm ▸ hptri)
  by_cases hv_strong : LiesOnStrongTri D w v
  · -- A strong triangle through `v` has `U ⊆ X''` and `|U| ≥ 3`, impossible!
    obtain ⟨x, y, htri, hst⟩ := hv_strong
    have hU_sub := hno_dom_v x y htri
    have hU_ge3 := hst.three_univPreds h htri
    have hnot_both_R : ¬ (x ∉ X'' ∧ y ∉ X'') := by
      rintro ⟨hx, hy⟩
      exact acyclicOn_no_dirCycle_in hR''_acyc htri.isDirCycle fun z hz => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact hvR''
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
    by_cases hxX : x ∈ X''
    · by_cases hyX : y ∈ X''
      · rcases Finset.mem_union.mp hxX with hxA | hxB <;> rcases Finset.mem_union.mp hyX with hyA | hyB
        · obtain ⟨z, hxyz, hAeq⟩ := tri_pair_in_tri h.hori hA' hxA hyA htri.2.2.2.2.1
          have hU_B : univPreds D v x y ⊆ Bset := fun p hp => by
            rcases Finset.mem_union.mp (hU_sub hp) with hpA | hpB
            · have hp' : p ∈ ({x, y, z} : Finset (Fin n)) := hAeq.symm ▸ hpA
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
              rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
              rcases hp' with rfl | rfl | rfl
              · exact absurd hpx (D.loopless _)
              · exact absurd hpy (D.loopless _)
              · exact absurd hpy (h.hori y p hxyz.2.2.2.2.1)
            · exact hpB
          have hd : Disjoint ({v, x, y} : Finset (Fin n)) Bset := by
            rw [Finset.disjoint_left]; intro z hz hzB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hv_notX'' (Finset.mem_union_right _ hzB)
            · exact Finset.disjoint_left.mp hdisj' hxA hzB
            · exact Finset.disjoint_left.mp hdisj' hyA hzB
          have hsf : univPreds D v x y ⊆ Bset.filter fun b => D.adj b v ∧ D.adj b x ∧ D.adj b y :=
            fun p hp => Finset.mem_filter.mpr ⟨hU_B hp, mem_univPreds.mp hp⟩
          have hc := (Finset.card_le_card hsf).trans (cross_restriction_at_most_one_full h htri hB hd)
          omega
        · obtain ⟨xm, xp, hxtri, hAeq⟩ := tri_elem_pred_succ hA' hxA
          obtain ⟨ym, yp, hytri, hBeq⟩ := tri_elem_pred_succ hB hyB
          have hU2 : univPreds D v x y ⊆ {xm, ym} := fun p hp => by
            rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
            rcases Finset.mem_union.mp (hU_sub hp) with hpA | hpB
            · have hp' : p ∈ ({xm, x, xp} : Finset (Fin n)) := hAeq.symm ▸ hpA
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
              rcases hp' with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hpx (D.loopless _)
              · exact absurd hpx (h.hori x p hxtri.2.2.2.2.1)
            · have hp' : p ∈ ({ym, y, yp} : Finset (Fin n)) := hBeq.symm ▸ hpB
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
              rcases hp' with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd hpy (D.loopless _)
              · exact absurd hpy (h.hori y p hytri.2.2.2.2.1)
          have hc := (Finset.card_le_card hU2).trans Finset.card_le_two
          omega
        · obtain ⟨xm, xp, hxtri, hBeq⟩ := tri_elem_pred_succ hB hxB
          obtain ⟨ym, yp, hytri, hAeq⟩ := tri_elem_pred_succ hA' hyA
          have hU2 : univPreds D v x y ⊆ {xm, ym} := fun p hp => by
            rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
            rcases Finset.mem_union.mp (hU_sub hp) with hpA | hpB
            · have hp' : p ∈ ({ym, y, yp} : Finset (Fin n)) := hAeq.symm ▸ hpA
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
              rcases hp' with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact absurd hpy (D.loopless _)
              · exact absurd hpy (h.hori y p hytri.2.2.2.2.1)
            · have hp' : p ∈ ({xm, x, xp} : Finset (Fin n)) := hBeq.symm ▸ hpB
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
              rcases hp' with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hpx (D.loopless _)
              · exact absurd hpx (h.hori x p hxtri.2.2.2.2.1)
          have hc := (Finset.card_le_card hU2).trans Finset.card_le_two
          omega
        · obtain ⟨z, hxyz, hBeq⟩ := tri_pair_in_tri h.hori hB hxB hyB htri.2.2.2.2.1
          have hU_A : univPreds D v x y ⊆ A'set := fun p hp => by
            rcases Finset.mem_union.mp (hU_sub hp) with hpA | hpB
            · exact hpA
            · have hp' : p ∈ ({x, y, z} : Finset (Fin n)) := hBeq.symm ▸ hpB
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
              rcases mem_univPreds.mp hp with ⟨_, hpx, hpy⟩
              rcases hp' with rfl | rfl | rfl
              · exact absurd hpx (D.loopless _)
              · exact absurd hpy (D.loopless _)
              · exact absurd hpy (h.hori y p hxyz.2.2.2.2.1)
          have hd : Disjoint ({v, x, y} : Finset (Fin n)) A'set := by
            rw [Finset.disjoint_left]; intro z hz hzA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hv_notX'' (Finset.mem_union_left _ hzA)
            · exact Finset.disjoint_left.mp hdisj' hzA hxB
            · exact Finset.disjoint_left.mp hdisj' hzA hyB
          have hsf : univPreds D v x y ⊆ A'set.filter fun a => D.adj a v ∧ D.adj a x ∧ D.adj a y :=
            fun p hp => Finset.mem_filter.mpr ⟨hU_A hp, mem_univPreds.mp hp⟩
          have hc := (Finset.card_le_card hsf).trans (cross_restriction_at_most_one_full h htri hA' hd)
          omega
      · -- `x ∈ X''`, `y ∈ R''`: `|U ∩ X''| ≤ 2` (at most `x⁻` in `x`'s side and 1 in opposite side)!
        rcases Finset.mem_union.mp hxX with hxA | hxB
        · have hdisj_TB : Disjoint ({v, x, y} : Finset (Fin n)) Bset := by
            rw [Finset.disjoint_left]; intro z hz hzB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hv_notX'' (Finset.mem_union_right _ hzB)
            · exact Finset.disjoint_left.mp hdisj' hxA hzB
            · exact hyX (Finset.mem_union_right _ hzB)
          obtain ⟨xm, xp, hxtri, hAeq⟩ := tri_elem_pred_succ hA' hxA
          have hA_le1 : (univPreds D v x y ∩ A'set).card ≤ 1 := by
            refine (Finset.card_le_card fun p hp => ?_).trans (by simp : ({xm} : Finset (Fin n)).card ≤ 1)
            rcases Finset.mem_inter.mp hp with ⟨hpU, hpA⟩
            have hp' : p ∈ ({xm, x, xp} : Finset (Fin n)) := hAeq.symm ▸ hpA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
            rcases mem_univPreds.mp hpU with ⟨_, hpx, _⟩
            rcases hp' with rfl | rfl | rfl
            · rfl
            · exact absurd hpx (D.loopless _)
            · exact absurd hpx (h.hori x p hxtri.2.2.2.2.1)
          have hB_le1 : (univPreds D v x y ∩ Bset).card ≤ 1 := by
            refine (Finset.card_le_card fun p hp => Finset.mem_filter.mpr
              ⟨(Finset.mem_inter.mp hp).2, mem_univPreds.mp (Finset.mem_inter.mp hp).1⟩).trans
              (cross_restriction_at_most_one_full h htri hB hdisj_TB)
          have hsub_u : univPreds D v x y ⊆ (univPreds D v x y ∩ A'set) ∪ (univPreds D v x y ∩ Bset) := by
            intro p hp
            rcases Finset.mem_union.mp (hU_sub hp) with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, h2⟩)
          have hc := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          omega
        · have hdisj_TA : Disjoint ({v, x, y} : Finset (Fin n)) A'set := by
            rw [Finset.disjoint_left]; intro z hz hzA
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hv_notX'' (Finset.mem_union_left _ hzA)
            · exact Finset.disjoint_left.mp hdisj' hzA hxB
            · exact hyX (Finset.mem_union_left _ hzA)
          obtain ⟨xm, xp, hxtri, hBeq⟩ := tri_elem_pred_succ hB hxB
          have hB_le1 : (univPreds D v x y ∩ Bset).card ≤ 1 := by
            refine (Finset.card_le_card fun p hp => ?_).trans (by simp : ({xm} : Finset (Fin n)).card ≤ 1)
            rcases Finset.mem_inter.mp hp with ⟨hpU, hpB⟩
            have hp' : p ∈ ({xm, x, xp} : Finset (Fin n)) := hBeq.symm ▸ hpB
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
            rcases mem_univPreds.mp hpU with ⟨_, hpx, _⟩
            rcases hp' with rfl | rfl | rfl
            · rfl
            · exact absurd hpx (D.loopless _)
            · exact absurd hpx (h.hori x p hxtri.2.2.2.2.1)
          have hA_le1 : (univPreds D v x y ∩ A'set).card ≤ 1 := by
            refine (Finset.card_le_card fun p hp => Finset.mem_filter.mpr
              ⟨(Finset.mem_inter.mp hp).2, mem_univPreds.mp (Finset.mem_inter.mp hp).1⟩).trans
              (cross_restriction_at_most_one_full h htri hA' hdisj_TA)
          have hsub_u : univPreds D v x y ⊆ (univPreds D v x y ∩ A'set) ∪ (univPreds D v x y ∩ Bset) := by
            intro p hp
            rcases Finset.mem_union.mp (hU_sub hp) with h1 | h2
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, h2⟩)
          have hc := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          omega
    · have hyX : y ∈ X'' := by by_contra hny; exact hnot_both_R ⟨hxX, hny⟩
      rcases Finset.mem_union.mp hyX with hyA | hyB
      · have hdisj_TB : Disjoint ({v, x, y} : Finset (Fin n)) Bset := by
          rw [Finset.disjoint_left]; intro z hz hzB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hv_notX'' (Finset.mem_union_right _ hzB)
          · exact hxX (Finset.mem_union_right _ hzB)
          · exact Finset.disjoint_left.mp hdisj' hyA hzB
        obtain ⟨ym, yp, hytri, hAeq⟩ := tri_elem_pred_succ hA' hyA
        have hA_le1 : (univPreds D v x y ∩ A'set).card ≤ 1 := by
          refine (Finset.card_le_card fun p hp => ?_).trans (by simp : ({ym} : Finset (Fin n)).card ≤ 1)
          rcases Finset.mem_inter.mp hp with ⟨hpU, hpA⟩
          have hp' : p ∈ ({ym, y, yp} : Finset (Fin n)) := hAeq.symm ▸ hpA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
          rcases mem_univPreds.mp hpU with ⟨_, _, hpy⟩
          rcases hp' with rfl | rfl | rfl
          · rfl
          · exact absurd hpy (D.loopless _)
          · exact absurd hpy (h.hori y p hytri.2.2.2.2.1)
        have hB_le1 : (univPreds D v x y ∩ Bset).card ≤ 1 := by
          refine (Finset.card_le_card fun p hp => Finset.mem_filter.mpr
            ⟨(Finset.mem_inter.mp hp).2, mem_univPreds.mp (Finset.mem_inter.mp hp).1⟩).trans
            (cross_restriction_at_most_one_full h htri hB hdisj_TB)
        have hsub_u : univPreds D v x y ⊆ (univPreds D v x y ∩ A'set) ∪ (univPreds D v x y ∩ Bset) := by
          intro p hp
          rcases Finset.mem_union.mp (hU_sub hp) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, h2⟩)
        have hc := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        omega
      · have hdisj_TA : Disjoint ({v, x, y} : Finset (Fin n)) A'set := by
          rw [Finset.disjoint_left]; intro z hz hzA
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hv_notX'' (Finset.mem_union_left _ hzA)
          · exact hxX (Finset.mem_union_left _ hzA)
          · exact Finset.disjoint_left.mp hdisj' hzA hyB
        obtain ⟨ym, yp, hytri, hBeq⟩ := tri_elem_pred_succ hB hyB
        have hB_le1 : (univPreds D v x y ∩ Bset).card ≤ 1 := by
          refine (Finset.card_le_card fun p hp => ?_).trans (by simp : ({ym} : Finset (Fin n)).card ≤ 1)
          rcases Finset.mem_inter.mp hp with ⟨hpU, hpB⟩
          have hp' : p ∈ ({ym, y, yp} : Finset (Fin n)) := hBeq.symm ▸ hpB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp' ⊢
          rcases mem_univPreds.mp hpU with ⟨_, _, hpy⟩
          rcases hp' with rfl | rfl | rfl
          · rfl
          · exact absurd hpy (D.loopless _)
          · exact absurd hpy (h.hori y p hytri.2.2.2.2.1)
        have hA_le1 : (univPreds D v x y ∩ A'set).card ≤ 1 := by
          refine (Finset.card_le_card fun p hp => Finset.mem_filter.mpr
            ⟨(Finset.mem_inter.mp hp).2, mem_univPreds.mp (Finset.mem_inter.mp hp).1⟩).trans
            (cross_restriction_at_most_one_full h htri hA' hdisj_TA)
        have hsub_u : univPreds D v x y ⊆ (univPreds D v x y ∩ A'set) ∪ (univPreds D v x y ∩ Bset) := by
          intro p hp
          rcases Finset.mem_union.mp (hU_sub hp) with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, h2⟩)
        have hc := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        omega
  · -- Apply `prefix_weak_triangle_structure` to `(A', B)` and `v`: the `A'`-vertex must be `a`,
    -- whose predecessor in `A' = (a, c, w)` is `w`, forcing `w → v ∈ R''`, contradiction!
    obtain ⟨x, y, htri⟩ := (Finset.mem_filter.mp (Finset.min'_mem Tidx hTidx_ne)).2
    have hno'' : ∀ j ≤ iv, ¬ LiesOnStrongTri D w (ord'' j).1 := fun j hj => by
      by_cases heq : j = iv
      · rw [heq]; exact hv_strong
      · rintro ⟨x', y', ht', _⟩; exact hmin_tri j (lt_of_le_of_ne hj heq) x' y' ht'
    obtain ⟨_, xm, ym, hcase, hxmU, hymU, hwx, hwy⟩ :=
      prefix_weak_triangle_structure h hA' hB hdisj' hw_out'' ord'' hord'' iv hno'' x y htri
    have hw_only_a : ∀ z ∈ A'set, D.adj w z → z = a := fun z hzA hwz => by
      have hm : z ∈ insert a Bset := hw_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hwz⟩
      rcases Finset.mem_insert.mp hm with rfl | hzB
      · rfl
      · exact absurd hzB (Finset.disjoint_left.mp hdisj' hzA)
    rcases hcase with ⟨hxA, _, ⟨xp, hxtri, hAeq⟩, _⟩ | ⟨_, hyA, _, ⟨yp, hytri, hAeq⟩⟩
    · have hx_a : x = a := hw_only_a x hxA hwx
      have hxm_w : xm = w := by
        have hm : xm ∈ ({a, c, w} : Finset (Fin n)) := by
          have : xm ∈ ({xm, x, xp} : Finset (Fin n)) := by simp
          rw [hAeq] at this; exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd (hx_a ▸ hxtri.2.2.2.1) (D.loopless _)
        · exact absurd (hx_a ▸ hxtri.2.2.2.1) (h.hori a xm hA'.2.2.2.1)
        · rfl
      exact hv_notX'' (hw_out'' v (hxm_w ▸ (mem_univPreds.mp hxmU).1))
    · have hy_a : y = a := hw_only_a y hyA hwy
      have hym_w : ym = w := by
        have hm : ym ∈ ({a, c, w} : Finset (Fin n)) := by
          have : ym ∈ ({ym, y, yp} : Finset (Fin n)) := by simp
          rw [hAeq] at this; exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd (hy_a ▸ hytri.2.2.2.1) (D.loopless _)
        · exact absurd (hy_a ▸ hytri.2.2.2.1) (h.hori a ym hA'.2.2.2.1)
        · rfl
      exact hv_notX'' (hw_out'' v (hym_w ▸ (mem_univPreds.mp hymU).1))

/-- **Main Disjoint-Triangles Elimination (§3):**
No `MinCEK3One n D w` contains two vertex-disjoint directed triangles! -/
theorem MinCEK3One.no_disjoint_triangles {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w)
    (hpair : ∃ a0 a1 a2 b0 b1 b2 : Fin n, IsTriangle D a0 a1 a2 ∧ IsTriangle D b0 b1 b2 ∧
      Disjoint ({a0, a1, a2} : Finset (Fin n)) {b0, b1, b2}) : False := by
  -- 1. Move to a terminal disjoint pair `s` with unique sink `w` in `R = univ \ pairSet s`.
  obtain ⟨s, hs, hwR, hwsink, _, hwin⟩ := exists_terminal_disjoint_pair h hpair
  let R : Finset (Fin n) := Finset.univ \ pairSet s
  have hR_acyc : AcyclicOn D R := hs.acyclicOn_compl h
  obtain ⟨ord, hord⟩ := exists_topological_order_on hR_acyc
  have hw_out : ∀ v, D.adj w v → v ∈ pairSet s := fun v hv => by
    by_contra hnot
    exact hwsink v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩) hv
  -- 2. Extract the first strong triangle `C = (a, q, r)` with `A = (a, c, u)` and `B = (b0, b1, b2)`.
  obtain ⟨iq, ir, a, c, u, b0, b1, b2, hA, hB, hdisj, hunion, hiq_lt_ir, hC, hC_strong,
    hqw, hrw, hbefore_q, hir_min, hU_R_ne, hp_prop⟩ :=
    first_strong_triangle_form h hs hwR hwsink hwin ord hord
  let Aset : Finset (Fin n) := {a, c, u}
  let Bset : Finset (Fin n) := {b0, b1, b2}
  let q : Fin n := (ord iq).1
  let r : Fin n := (ord ir).1
  have hord_eq : Finset.univ \ (Aset ∪ Bset) = R := by rw [hunion]
  -- 3. Apply `second_pair_forces_unique_hit` to obtain `O(w) = {a} ∪ Bset`.
  obtain ⟨p1, hp1⟩ := hU_R_ne
  obtain ⟨⟨ip1, hip1_eq, hip1_lt⟩, b, hbB, hp1_tri, hu_p1, hu_b, hw_a, hw_b⟩ := hp_prop p1 hp1
  have hw_eq : outNeighbors D w = insert a Bset := by
    let eR : {v : Fin n // v ∈ Finset.univ \ (Aset ∪ Bset)} ≃ {v : Fin n // v ∈ R} :=
      Equiv.subtypeEquivRight fun v => by rw [hord_eq]
    have hcard_eq : (Finset.univ \ (Aset ∪ Bset)).card = R.card := by rw [hord_eq]
    let ord' : Fin (Finset.univ \ (Aset ∪ Bset)).card ≃ {v : Fin n // v ∈ Finset.univ \ (Aset ∪ Bset)} :=
      (finCongr hcard_eq).trans (ord.trans eR.symm)
    let iq' := (finCongr hcard_eq).symm iq
    let ir' := (finCongr hcard_eq).symm ir
    exact second_pair_forces_unique_hit h hA hB hdisj (fun v hv => hunion.symm ▸ hw_out v hv)
      ord' (fun i j hij => hord (finCongr hcard_eq i) (finCongr hcard_eq j) hij)
      (iq := iq') (ir := ir')
      (show iq'.val < ir'.val from hiq_lt_ir)
      (by
        have hq' : (ord' iq').1 = q := by
          change (ord (finCongr hcard_eq ((finCongr hcard_eq).symm iq))).1 = (ord iq).1
          rw [Equiv.apply_symm_apply]
        have hr' : (ord' ir').1 = r := by
          change (ord (finCongr hcard_eq ((finCongr hcard_eq).symm ir))).1 = (ord ir).1
          rw [Equiv.apply_symm_apply]
        rw [hq', hr']; exact hC)
      (fun j hj => by
        change ¬ LiesOnStrongTri D w (ord (finCongr hcard_eq j)).1
        exact hbefore_q _ (show (finCongr hcard_eq j).val < iq.val from hj))
      (fun j x hx ht hst => by
        have hq' : (ord' iq').1 = q := by
          change (ord (finCongr hcard_eq ((finCongr hcard_eq).symm iq))).1 = (ord iq).1
          rw [Equiv.apply_symm_apply]
        have := hir_min (finCongr hcard_eq j) x (hunion ▸ hx) (by rwa [hq'] at ht) (by rwa [hq'] at hst)
        exact this)
      p1 (hord_eq.symm ▸ (Finset.mem_inter.mp hp1).2)
      (by
        have hq' : (ord' iq').1 = q := by
          change (ord (finCongr hcard_eq ((finCongr hcard_eq).symm iq))).1 = (ord iq).1
          rw [Equiv.apply_symm_apply]
        rw [hq']; exact (mem_univPreds.mp (Finset.mem_inter.mp hp1).1).2.1)
      hu_p1 (hord_eq.symm ▸ hwR)
  -- 4. Rule out `c → w`.
  have hnot_cw : ¬ D.adj c w := c_not_adj_w h hA hB hdisj (hord_eq.symm ▸ hwR) hw_eq
  -- 5. Thus `I(w) ∩ (A ∪ B) ⊆ {u}`!
  have hin_w_u : ∀ x ∈ pairSet s, D.adj x w → x = u := by
    intro x hx hxw
    rcases Finset.mem_union.mp (hunion.symm ▸ hx) with hxA | hxB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl
      · exact absurd hxw (h.hori w x hw_a)
      · exact absurd hxw hnot_cw
      · rfl
    · have hwx : D.adj w x := (Finset.mem_filter.mp (show x ∈ outNeighbors D w by rw [hw_eq]; exact Finset.mem_insert_of_mem hxB)).2
      exact absurd hxw (h.hori w x hwx)
  -- 6. In-cycle `C_w` must contain `u`, and its successor `z` on `C_w` lies in `R` with `u → z → w`.
  obtain ⟨cw, hcw_ind, hcw_in⟩ := h.exists_inCycle w
  have hu_cw : u ∈ cw := by
    by_contra hnot
    exact acyclicOn_no_dirCycle_in hR_acyc hcw_ind.1 fun x hx =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxX =>
        hnot ((hin_w_u x hxX (hcw_in x hx)) ▸ hx)⟩
  obtain ⟨rot, hrot, _, hmem⟩ := dicycle_rotate hcw_ind.1 hu_cw
  have hlen2 := dicycle_length_ge_two hrot
  cases rot with
  | nil => simp at hlen2
  | cons z rest =>
    have hu_z : D.adj u z := hrot.2.2.1.1
    have hz_cw : z ∈ cw := (hmem z).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz_w : D.adj z w := hcw_in z hz_cw
    have hu_w : D.adj u w := hcw_in u hu_cw
    have hz_ne_u : z ≠ u := fun heq => D.loopless u (heq ▸ hu_z)
    have hz_ne_w : z ≠ w := fun heq => D.loopless w (heq ▸ hz_w)
    have hz_R : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzX =>
      hz_ne_u (hin_w_u z hzX hz_w)⟩
    have hu_ne_w : u ≠ w := fun heq => (Finset.mem_sdiff.mp hwR).2 (hunion ▸ Finset.mem_union_left _ (by simp [heq]))
    -- 7. `u ∉ U(C)` (else `{a, w, b, p1, q, r}` are 6 distinct exits of `u`).
    have hp1_notX : p1 ∉ pairSet s := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp1).2).2
    have hp1_ne_w : p1 ≠ w := fun heq =>
      (Finset.mem_sdiff.mp (ord iq).2).2 (hw_out q (heq ▸ (mem_univPreds.mp (Finset.mem_inter.mp hp1).1).2.1))
    have hnot_uU : u ∉ univPreds D a q r := fun huU => by
      rcases mem_univPreds.mp huU with ⟨_, hu_q, hu_r⟩
      have hsub6 : ({a, w, b, p1, q, r} : Finset (Fin n)) ⊆ outNeighbors D u := by
        intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hA.2.2.2.2.2
        · exact hu_w
        · exact hu_b
        · exact hu_p1
        · exact hu_q
        · exact hu_r
      have hne_a_b : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj (by simp) (heq ▸ hbB)
      have hne_a_w : a ≠ w := fun heq => (Finset.mem_sdiff.mp hwR).2 (hunion ▸ Finset.mem_union_left _ (by simp [heq]))
      have hne_b_w : b ≠ w := fun heq => (Finset.mem_sdiff.mp hwR).2 (hunion ▸ Finset.mem_union_right _ (heq ▸ hbB))
      have hne_a_p1 : a ≠ p1 := fun heq => hp1_notX (hunion ▸ Finset.mem_union_left _ (by simp [heq]))
      have hne_b_p1 : b ≠ p1 := fun heq => hp1_notX (hunion ▸ Finset.mem_union_right _ (heq ▸ hbB))
      have hne_a_q : a ≠ q := fun heq => (Finset.mem_sdiff.mp (ord iq).2).2 (hunion ▸ Finset.mem_union_left _ (show (ord iq).1 ∈ Aset by change q ∈ Aset; rw [← heq]; exact Finset.mem_insert_self a _))
      have hne_a_r : a ≠ r := fun heq => (Finset.mem_sdiff.mp (ord ir).2).2 (hunion ▸ Finset.mem_union_left _ (show (ord ir).1 ∈ Aset by change r ∈ Aset; rw [← heq]; exact Finset.mem_insert_self a _))
      have hne_b_q : b ≠ q := fun heq => (Finset.mem_sdiff.mp (ord iq).2).2 (hunion ▸ Finset.mem_union_right _ (show (ord iq).1 ∈ Bset by change q ∈ Bset; rw [← heq]; exact hbB))
      have hne_b_r : b ≠ r := fun heq => (Finset.mem_sdiff.mp (ord ir).2).2 (hunion ▸ Finset.mem_union_right _ (show (ord ir).1 ∈ Bset by change r ∈ Bset; rw [← heq]; exact hbB))
      have hne_p1_q : p1 ≠ q := fun heq => D.loopless q (by
        have hadj : D.adj p1 q := (mem_univPreds.mp (Finset.mem_inter.mp hp1).1).2.1
        rwa [heq] at hadj)
      have hne_p1_r : p1 ≠ r := fun heq => D.loopless r (by
        have hadj : D.adj p1 r := (mem_univPreds.mp (Finset.mem_inter.mp hp1).1).2.2
        rwa [heq] at hadj)
      have hne_q_r : q ≠ r := hC.2.1
      have hcard6 : ({a, w, b, p1, q, r} : Finset (Fin n)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_a_w, hne_a_b, hne_a_p1, hne_a_q, hne_a_r]),
            Finset.card_insert_of_notMem (by simp [hne_b_w.symm, hp1_ne_w.symm, show w ≠ q from hqw.symm, show w ≠ r from hrw.symm]),
            Finset.card_insert_of_notMem (by simp [hne_b_p1, hne_b_q, hne_b_r]),
            Finset.card_insert_of_notMem (by simp [hne_p1_q, hne_p1_r]),
            Finset.card_pair hne_q_r]
      have hc := Finset.card_le_card hsub6
      rw [hcard6] at hc
      have h5 : (outNeighbors D u).card = 5 := h.hout_hi u hu_ne_w
      omega
    -- 8. So `|U(C) ∩ R| ≥ 2`, giving a second dominator `p2 ≠ p1`, forcing `O(u) = {a, w, b, p1, p2}`.
    have hU_R_ge2 : 2 ≤ (univPreds D a q r ∩ R).card := by
      have hge3 : 3 ≤ (univPreds D a q r).card := hC_strong.three_univPreds h hC
      have hdisj_CB : Disjoint ({a, q, r} : Finset (Fin n)) Bset := by
        rw [Finset.disjoint_left]; intro v hv hvB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj (by simp) hvB
        · exact (Finset.mem_sdiff.mp (ord iq).2).2 (hunion ▸ Finset.mem_union_right _ hvB)
        · exact (Finset.mem_sdiff.mp (ord ir).2).2 (hunion ▸ Finset.mem_union_right _ hvB)
      have hB_le1 : (univPreds D a q r ∩ Bset).card ≤ 1 := by
        refine (Finset.card_le_card fun v hv => Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp hv).2, mem_univPreds.mp (Finset.mem_inter.mp hv).1⟩).trans
          (cross_restriction_at_most_one_full h hC hB hdisj_CB)
      have hsub_u : univPreds D a q r ⊆ (univPreds D a q r ∩ Bset) ∪ (univPreds D a q r ∩ R) := by
        intro v hv
        by_cases hvX : v ∈ pairSet s
        · rcases Finset.mem_union.mp (hunion.symm ▸ hvX) with hvA | hvB
          · exfalso
            have hva : D.adj v a := (mem_univPreds.mp hv).1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvA
            rcases hvA with rfl | rfl | rfl
            · exact D.loopless _ hva
            · exact h.hori a v hA.2.2.2.1 hva
            · exact hnot_uU hv
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvB⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩⟩)
      have hc := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      omega
    obtain ⟨p2, hp2, hp2_ne_p1⟩ := Finset.exists_mem_ne (by omega : 1 < (univPreds D a q r ∩ R).card) p1
    obtain ⟨_, _, _, _, hu_p2, _, _, _⟩ := hp_prop p2 hp2
    have hp2_notX : p2 ∉ pairSet s := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp2).2).2
    have hp2_ne_w : p2 ≠ w := fun heq =>
      (Finset.mem_sdiff.mp (ord iq).2).2 (hw_out q (heq ▸ (mem_univPreds.mp (Finset.mem_inter.mp hp2).1).2.1))
    have hsub5 : ({a, w, b, p1, p2} : Finset (Fin n)) ⊆ outNeighbors D u := by
      intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      · exact hA.2.2.2.2.2
      · exact hu_w
      · exact hu_b
      · exact hu_p1
      · exact hu_p2
    have hne_a_b : a ≠ b := fun heq => Finset.disjoint_left.mp hdisj (by simp) (heq ▸ hbB)
    have hne_a_w : a ≠ w := fun heq => (Finset.mem_sdiff.mp hwR).2 (hunion ▸ Finset.mem_union_left _ (by simp [heq]))
    have hne_b_w : b ≠ w := fun heq => (Finset.mem_sdiff.mp hwR).2 (hunion ▸ Finset.mem_union_right _ (heq ▸ hbB))
    have hne_a_p1 : a ≠ p1 := fun heq => hp1_notX (hunion ▸ Finset.mem_union_left _ (by simp [heq]))
    have hne_a_p2 : a ≠ p2 := fun heq => hp2_notX (hunion ▸ Finset.mem_union_left _ (by simp [heq]))
    have hne_b_p1 : b ≠ p1 := fun heq => hp1_notX (hunion ▸ Finset.mem_union_right _ (heq ▸ hbB))
    have hne_b_p2 : b ≠ p2 := fun heq => hp2_notX (hunion ▸ Finset.mem_union_right _ (heq ▸ hbB))
    have hcard5 : ({a, w, b, p1, p2} : Finset (Fin n)).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_a_w, hne_a_b, hne_a_p1, hne_a_p2]),
          Finset.card_insert_of_notMem (by simp [hne_b_w.symm, hp1_ne_w.symm, hp2_ne_w.symm]),
          Finset.card_insert_of_notMem (by simp [hne_b_p1, hne_b_p2]),
          Finset.card_pair hp2_ne_p1.symm]
    have hu_eq : outNeighbors D u = {a, w, b, p1, p2} :=
      (Finset.eq_of_subset_of_card_le hsub5 (by rw [hcard5]; exact (h.hout_hi u hu_ne_w).le)).symm
    -- 9. Since `u → z ∈ R` and `z ≠ w`, `z ∈ {p1, p2}`, giving the earlier strong triangle `(z, w, b')`!
    have hz_mem : z ∈ ({a, w, b, p1, p2} : Finset (Fin n)) :=
      hu_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ z, hu_z⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    have hz_in_UR : z ∈ univPreds D a q r ∩ R := by
      rcases hz_mem with hz | hz | hz | hz | hz
      · exact absurd (hunion ▸ Finset.mem_union_left _ (by rw [hz]; simp)) (Finset.mem_sdiff.mp hz_R).2
      · exact absurd hz hz_ne_w
      · exact absurd (hunion ▸ Finset.mem_union_right _ (hz ▸ hbB)) (Finset.mem_sdiff.mp hz_R).2
      · exact hz ▸ hp1
      · exact hz ▸ hp2
    obtain ⟨⟨iz, hiz_eq, hiz_lt⟩, b', _, hz_tri, _, _, _, hw_b'⟩ := hp_prop z hz_in_UR
    have hst_z : IsTriangle D z w b' := isTriangle_of_adj hz_w hw_b' hz_tri.2.2.2.2.2
    exact hbefore_q iz hiz_lt (hiz_eq.symm ▸ ⟨w, b', hst_z, isStrongTri_of_mem (by simp)⟩)

end DATG.Targets.BT.K3OneException


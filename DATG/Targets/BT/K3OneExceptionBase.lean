/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.BT.ExactK3

/-!
# DATG.Targets.BT.K3OneExceptionBase — Minimal Counterexample & Core Structure (`e = 1`)

Purely analytic foundation for the strengthened Bermond–Thomassen theorem for `k = 3` with one
out-degree-4 exception (`e_gen = e_ori ≥ 1`, strengthening Lichiardopol–Pór–Sereni 2009):

1. `MinCEK3One n D w`: minimal counterexample structure (`outDeg w = 4`, `∀ v ≠ w, outDeg v = 5`,
   `∀ v, 1 ≤ inDeg v`, `¬ HasKDisjointDirCycles D 3`, `IsOriented D`, `IsArcDominated D`).
2. `exists_minCEK3One_of_counterexample`: general reduction from any finite nonempty loopless
   digraph with `δ⁺ ≥ 4`, at most one out-degree-4 vertex, and no 3 disjoint directed cycles.
3. Core structural lemmas on `MinCEK3One`:
   - `card_ge_eleven`, `inDeg_ge_three`, `exists_inCycle`
   - `feedback_outNbr_univ`
   - `external_predecessor_cycle`
   - `two_way_arcs_of_disjoint_induced`
   - `exists_witness_triangle_of_dom_cycle`
   - `exists_triangle`
   - `universal_pred_bound` (Formula (1))
   - `IsStrongTri` predicate and helper lemmas for `K3OneExceptionPair`.
-/

namespace DATG.Targets.BT.K3OneException

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Targets.BT
open DATG.Targets.BT.ExactK3

/-! ## Section 1: Basic Helper Lemmas -/

/-- Universal predecessors of a triple `(a, b, c)`: vertices sending arcs to all three. -/
noncomputable def univPreds {V : Type*} [Fintype V] (D : Digraph V) (a b c : V) : Finset V :=
  Finset.univ.filter fun z => D.adj z a ∧ D.adj z b ∧ D.adj z c

lemma mem_univPreds {V : Type*} [Fintype V] {D : Digraph V} {a b c z : V} :
    z ∈ univPreds D a b c ↔ D.adj z a ∧ D.adj z b ∧ D.adj z c := by
  simp [univPreds]

lemma univPreds_not_mem_self {V : Type*} [Fintype V] {D : Digraph V} {a b c z : V}
    (hz : z ∈ univPreds D a b c) : z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  rcases mem_univPreds.mp hz with ⟨ha, hb, hc⟩
  exact ⟨fun h => D.loopless a (h ▸ ha),
         fun h => D.loopless b (h ▸ hb),
         fun h => D.loopless c (h ▸ hc)⟩

lemma outDeg_induce_eq_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (S : Finset V) (u : {v : V // v ∈ S}) :
    outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
  refine Finset.card_bij (fun w _ => w.1)
    (fun w hw => Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ heq => Subtype.ext heq) fun w hw => ?_
  rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
  exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩

lemma outDeg_split_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (T : Finset V) (u : {v : V // v ∈ Finset.univ \ T}) :
    outDeg D u.1 = outDeg (D.induce (Finset.univ \ T)) u + (T.filter fun w => D.adj u.1 w).card := by
  rw [outDeg_induce_eq_filter_card]
  have hdisj : Disjoint ((Finset.univ \ T).filter fun w => D.adj u.1 w)
      (T.filter fun w => D.adj u.1 w) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
  rw [← Finset.card_union_of_disjoint hdisj]
  unfold outDeg
  congr 1; ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
  tauto

/-- A closed directed walk of length at least 2 (list of vertices with consecutive arcs and last → first)
contains a simple directed cycle whose vertices are a subset of the walk. -/
lemma exists_dirCycle_of_closed_walk {V : Type*} [DecidableEq V] {D : Digraph V} :
    ∀ (m : ℕ) (l : List V), l.length = m → (hne : l ≠ []) →
      IsDirWalk D l → D.adj (l.getLast hne) (l.head hne) →
      ∃ c : List V, BT.IsDirCycle D c ∧ ∀ v ∈ c, v ∈ l := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l hlen hne hw hcl
    by_cases hnd : l.Nodup
    · exact ⟨l, ⟨hne, hnd, hw, hcl⟩, fun _ hv => hv⟩
    · -- Since `l` is not `Nodup`, split at the first repeated vertex `x`.
      have hsplit : ∃ (p : List V) (x : V) (q r : List V), l = p ++ x :: q ++ x :: r := by
        clear ih hlen hne hw hcl m
        induction l with
        | nil => exact absurd List.nodup_nil hnd
        | cons a t ih_l =>
          rw [List.nodup_cons] at hnd
          by_cases hat : a ∈ t
          · obtain ⟨q, r, hqr⟩ := List.append_of_mem hat
            exact ⟨[], a, q, r, by simp [hqr]⟩
          · have ht : ¬ t.Nodup := fun ht' => hnd ⟨hat, ht'⟩
            obtain ⟨p, x, q, r, hpx⟩ := ih_l ht
            exact ⟨a :: p, x, q, r, by simp [hpx]⟩
      obtain ⟨p, x, q, r, hl⟩ := hsplit
      let mid : List V := x :: q
      have hmid_ne : mid ≠ [] := List.cons_ne_nil x q
      have hwalk_split : ∀ (u v : List V), IsDirWalk D (u ++ v) → IsDirWalk D u ∧ IsDirWalk D v := by
        intro u v
        induction u with
        | nil => intro h; exact ⟨trivial, h⟩
        | cons a t ih_u =>
          cases t with
          | nil =>
            cases v with
            | nil => intro _; exact ⟨trivial, trivial⟩
            | cons b rest => intro h; exact ⟨trivial, h.2⟩
          | cons b rest =>
            intro h
            have := ih_u h.2
            exact ⟨⟨h.1, this.1⟩, this.2⟩
      have hwalk_last_head : ∀ (u : List V) (hu : u ≠ []) (v : List V) (hv : v ≠ []),
          IsDirWalk D (u ++ v) → D.adj (u.getLast hu) (v.head hv) := by
        intro u
        induction u with
        | nil => intro hu; exact absurd rfl hu
        | cons a t ih_u =>
          intro _ v hv hw'
          cases t with
          | nil =>
            cases v with
            | nil => exact absurd rfl hv
            | cons b rest => exact hw'.1
          | cons b rest =>
            exact ih_u (List.cons_ne_nil b rest) v hv hw'.2
      have hrew : l = p ++ (mid ++ x :: r) := by simpa [mid, List.append_assoc] using hl
      have hw1 : IsDirWalk D (mid ++ x :: r) := (hwalk_split p (mid ++ x :: r) (hrew ▸ hw)).2
      have hw_mid : IsDirWalk D mid := (hwalk_split mid (x :: r) hw1).1
      have hcl_mid : D.adj (mid.getLast hmid_ne) (mid.head hmid_ne) := by
        have := hwalk_last_head mid hmid_ne (x :: r) (List.cons_ne_nil x r) hw1
        simpa [mid] using this
      have hlen_lt : mid.length < m := by
        rw [← hlen, hl]
        simp only [mid, List.length_append, List.length_cons]
        omega
      obtain ⟨c, hc, hc_sub⟩ := ih mid.length hlen_lt mid rfl hmid_ne hw_mid hcl_mid
      refine ⟨c, hc, fun v hv => ?_⟩
      have hv_mid := hc_sub v hv
      rw [hl]
      simp only [mid, List.mem_append, List.mem_cons] at hv_mid ⊢
      rcases hv_mid with rfl | hvq
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inr hvq))

/-! ## Section 2: `MinCEK3One` and General Reduction -/

/-- Minimal counterexample to Bermond–Thomassen `k = 3` with at most one out-degree-4 exception. -/
structure MinCEK3One (n : ℕ) (D : Digraph (Fin n)) (w : Fin n) : Prop where
  hn : 0 < n
  hout_w : outDeg D w = 4
  hout_hi : ∀ v : Fin n, v ≠ w → outDeg D v = 5
  hin1 : ∀ v : Fin n, 1 ≤ inDeg D v
  hno3 : ¬ HasKDisjointDirCycles D 3
  hori : IsOriented D
  hdom : IsArcDominated D

private lemma exists_minCEK3One_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m →
      (∀ v : Fin n, 4 ≤ outDeg D v) →
      (Finset.univ.filter fun v : Fin n => outDeg D v = 4).card ≤ 1 →
      ¬ HasKDisjointDirCycles D 3 →
      ∃ (n' : ℕ) (D' : Digraph (Fin n')) (w : Fin n'), MinCEK3One n' D' w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg4 hexc hno3
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      -- Step 1: Prune any vertex with out-degree ≥ 6.
      by_cases hgt5 : ∃ v : Fin n, 6 ≤ outDeg D v
      · obtain ⟨v, hv6⟩ := hgt5
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvu : D.adj v u := (Finset.mem_filter.mp hu).2
        let D' := deleteArc D v u
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, u) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, u) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, u), hmem⟩
          omega
        have hout' : ∀ x : Fin n, outDeg D' x = if x = v then outDeg D v - 1 else outDeg D x := by
          intro x
          by_cases hxv : x = v
          · subst hxv
            have heq : (Finset.univ.filter fun y => D'.adj x y) =
                (Finset.univ.filter fun y => D.adj x y).erase u := by
              ext y; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]
            unfold outDeg; rw [heq, Finset.card_erase_of_mem hu]
          · have heq : (Finset.univ.filter fun y => D'.adj x y) =
                Finset.univ.filter fun y => D.adj x y := by
              ext y; simp [D', deleteArc, hxv]
            simp only [hxv, ↓reduceIte]
            unfold outDeg; rw [heq]
        have hdeg4' : ∀ x : Fin n, 4 ≤ outDeg D' x := fun x => by
          rw [hout' x]; split_ifs with hxv
          · omega
          · exact hdeg4 x
        have hexc' : (Finset.univ.filter fun x : Fin n => outDeg D' x = 4).card ≤ 1 := by
          have hsub : (Finset.univ.filter fun x : Fin n => outDeg D' x = 4) ⊆
              (Finset.univ.filter fun x : Fin n => outDeg D x = 4) := by
            intro x hx
            have h4 := (Finset.mem_filter.mp hx).2
            rw [hout' x] at h4
            split_ifs at h4 with hxv
            · omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h4⟩
          exact (Finset.card_le_card hsub).trans hexc
        have hno3' : ¬ HasKDisjointDirCycles D' 3 := fun h =>
          hno3 (hasKDisjointDirCycles_of_subdigraph hD'_sub h)
        exact ih_m (arcFinset D').card hm' D' rfl hdeg4' hexc' hno3'
      push Not at hgt5
      -- Step 2: By `bermond_thomassen_k3`, there is a unique vertex `w` of out-degree 4.
      have hex_w : ∃ w : Fin n, outDeg D w = 4 := by
        by_contra hno_w
        push Not at hno_w
        exact hno3 (bermond_thomassen_k3 D fun v => by have := hdeg4 v; have := hno_w v; omega)
      obtain ⟨w, hw4⟩ := hex_w
      have hout_hi : ∀ v : Fin n, v ≠ w → outDeg D v = 5 := by
        intro v hvw
        have h4 := hdeg4 v
        have h5 := hgt5 v
        by_contra hne5
        have hv4 : outDeg D v = 4 := by omega
        have hpair : ({v, w} : Finset (Fin n)) ⊆
            Finset.univ.filter fun x : Fin n => outDeg D x = 4 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv4⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw4⟩
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hvw] at hc
        omega
      -- Step 3: `6 ≤ n`.
      have hn6 : 6 ≤ n := by
        have hout_le : ∀ v : Fin n, outDeg D v ≤ n - 1 := fun v => by
          have hsub : Finset.univ.filter (fun u => D.adj v u) ⊆ Finset.univ.erase v := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => D.loopless v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        have hn2 : 2 ≤ n := by have := hout_le w; omega
        have hex_v : ∃ v : Fin n, v ≠ w := by
          by_cases h0 : (⟨0, hn⟩ : Fin n) = w
          · exact ⟨⟨1, by omega⟩, fun h => by
              have := congrArg Fin.val (h.trans h0.symm)
              simp at this⟩
          · exact ⟨⟨0, hn⟩, h0⟩
        obtain ⟨v, hvw⟩ := hex_v
        have := hout_hi v hvw
        have := hout_le v
        omega
      -- Helper to apply `ih_n` to any digraph on `{v : Fin n // v ≠ x}`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 4 ≤ outDeg D' u) →
          (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 4).card ≤ 1 →
          ¬ HasKDisjointDirCycles D' 3 →
          ∃ (n' : ℕ) (D'' : Digraph (Fin n')) (w' : Fin n'), MinCEK3One n' D'' w' := by
        intro x D' hdeg' hexc' hno3'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using
              (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hout_eq : ∀ i : Fin (n - 1), outDeg D'' i = outDeg D' (e i) := fun i => by
          refine Finset.card_bij (fun j _ => e j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => e.injective h) fun u hu => ?_
          refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply u⟩
          simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hu).2
        have hdeg'' : ∀ i, 4 ≤ outDeg D'' i := fun i => by rw [hout_eq i]; exact hdeg' (e i)
        have hexc'' : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 4).card ≤ 1 := by
          have hbij : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 4).card =
              (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 4).card := by
            refine Finset.card_bij (fun i _ => e i)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun u hu => ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hu).2⟩, e.apply_symm_apply u⟩)
          rw [hbij]; exact hexc'
        have hno3'' : ¬ HasKDisjointDirCycles D'' 3 := fun h =>
          hno3' (hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ hadj => hadj) h)
        exact ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg'' hexc'' hno3''
      -- Step 4: No source (`∀ v, 1 ≤ inDeg D v`).
      by_cases hsrc : ∃ z : Fin n, inDeg D z = 0
      · obtain ⟨z, hz0⟩ := hsrc
        have hno_in : ∀ u : Fin n, ¬ D.adj u z := fun u huz => by
          have hpos : 0 < inDeg D z := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩⟩
          omega
        let D' : Digraph {v : Fin n // v ≠ z} :=
          { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
        have hout' : ∀ u : {v : Fin n // v ≠ z}, outDeg D' u = outDeg D u.1 := fun u => by
          refine Finset.card_bij (fun b _ => b.1)
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) fun y hy => ?_
          have huy : D.adj u.1 y := (Finset.mem_filter.mp hy).2
          have hyz : y ≠ z := fun h => hno_in u.1 (h ▸ huy)
          exact ⟨⟨y, hyz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, rfl⟩
        have hdeg' : ∀ u, 4 ≤ outDeg D' u := fun u => by rw [hout' u]; exact hdeg4 u.1
        have hexc' : (Finset.univ.filter fun u : {v : Fin n // v ≠ z} => outDeg D' u = 4).card ≤ 1 := by
          have hle : (Finset.univ.filter fun u : {v : Fin n // v ≠ z} => outDeg D' u = 4).card ≤
              (Finset.univ.filter fun x : Fin n => outDeg D x = 4).card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout' u]; exact (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          exact hle.trans hexc
        have hno3' : ¬ HasKDisjointDirCycles D' 3 := fun h =>
          hno3 (hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective (fun _ _ hadj => hadj) h)
        exact hrec_sub z D' hdeg' hexc' hno3'
      have hin1 : ∀ v : Fin n, 1 ≤ inDeg D v := fun v => by
        have hne : inDeg D v ≠ 0 := fun h => hsrc ⟨v, h⟩
        omega
      -- Step 5: Oriented (delete any digon and apply `bermond_thomassen_k2_two_exceptions`).
      have hori : IsOriented D := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let S : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hScard : S.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        have hSne : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := fun u => by
          have hs := outDeg_split_sdiff D {a, b} u
          change outDeg D u.1 = outDeg (D.induce S) u + (({a, b} : Finset (Fin n)).filter fun y => D.adj u.1 y).card at hs
          have hle2 : (({a, b} : Finset (Fin n)).filter fun y => D.adj u.1 y).card ≤ 2 :=
            (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hab_ne])
          have h4 := hdeg4 u.1
          omega
        have hexcS : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
          have hle1 : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 1 := by
            refine (Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
              (fun _ _ _ _ heq => Subtype.ext heq)).trans hexc
            have h2 := (Finset.mem_filter.mp hu).2
            have hs := outDeg_split_sdiff D {a, b} u
            change outDeg D u.1 = outDeg (D.induce S) u + (({a, b} : Finset (Fin n)).filter fun y => D.adj u.1 y).card at hs
            have hle2 : (({a, b} : Finset (Fin n)).filter fun y => D.adj u.1 y).card ≤ 2 :=
              (Finset.card_filter_le _ _).trans (by rw [Finset.card_pair hab_ne])
            have h4 := hdeg4 u.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
          omega
        obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k2_two_exceptions (D.induce S) hdegS hexcS
        obtain ⟨hc1, hc1S⟩ := lift_dirCycle_from_induce (hC 0)
        obtain ⟨hc2, hc2S⟩ := lift_dirCycle_from_induce (hC 1)
        refine hno3 (hasKDisjointDirCycles_three_of_triple (isDirCycle_digon hab hba) hc1 hc2 ?_ ?_ ?_)
        · intro v hv1 hv2
          exact (Finset.mem_sdiff.mp (hc1S v hv2)).2 (by simp at hv1 ⊢; exact hv1)
        · intro v hv1 hv2
          exact (Finset.mem_sdiff.mp (hc2S v hv2)).2 (by simp at hv1 ⊢; exact hv1)
        · intro v hv1 hv2
          rcases List.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
          rcases List.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
          exact hCdisj 0 1 (by decide) x₁ hx₁ (Subtype.ext heq ▸ hx₂)
      -- Step 6: Arc-dominated (contract any non-dominated arc `x → y`).
      by_cases hdom : IsArcDominated D
      · exact ⟨n, D, w, hn, hw4, hout_hi, hin1, hno3, hori, hdom⟩
      · unfold IsArcDominated at hdom
        push Not at hdom
        obtain ⟨x, y, hxy, hno_u⟩ := hdom
        have hout_ge : ∀ a : {v : Fin n // v ≠ x}, outDeg D a.1 ≤ outDeg (contractArc D x y) a := by
          intro a
          by_cases hay : a.1 = y
          · refine Finset.card_le_card_of_injOn (fun z => if h : z = x then a else ⟨z, h⟩) ?_ ?_
            · intro z hz
              have hyz : D.adj y z := hay ▸ (Finset.mem_filter.mp hz).2
              have hzx : z ≠ x := fun h => hori x y hxy (h ▸ hyz)
              have hzy : z ≠ y := fun h => D.loopless y (h ▸ hyz)
              simp only [hzx, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => hzy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
              simp only [hay, ↓reduceIte]; exact hyz
            · intro z₁ hz₁ z₂ hz₂ heq
              have h1x : z₁ ≠ x := fun h => hori x y hxy (h ▸ hay ▸ (Finset.mem_filter.mp hz₁).2)
              have h2x : z₂ ≠ x := fun h => hori x y hxy (h ▸ hay ▸ (Finset.mem_filter.mp hz₂).2)
              simp only [h1x, h2x, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
          · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
            let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
            refine Finset.card_le_card_of_injOn (fun z => if h : z = x then y' else ⟨z, h⟩) ?_ ?_
            · intro z hz
              have haz : D.adj a.1 z := (Finset.mem_filter.mp hz).2
              by_cases hzx : z = x
              · subst hzx; simp only [↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hay (congrArg Subtype.val h), ?_⟩
                simp only [hay, y', ↓reduceIte]; exact Or.inr haz
              · simp only [hzx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => D.loopless a.1 (congrArg Subtype.val h ▸ haz), ?_⟩
                by_cases hzy : z = y
                · simp only [hay, hzy, ↓reduceIte]; exact Or.inl (hzy ▸ haz)
                · simp only [hay, hzy, ↓reduceIte]; exact haz
            · intro z₁ hz₁ z₂ hz₂ heq
              have ha1 : D.adj a.1 z₁ := (Finset.mem_filter.mp hz₁).2
              have ha2 : D.adj a.1 z₂ := (Finset.mem_filter.mp hz₂).2
              by_cases h1 : z₁ = x <;> by_cases h2 : z₂ = x
              · exact h1.trans h2.symm
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hz2 : z₂ = y := (congrArg Subtype.val heq).symm
                exact False.elim (hno_u a.1 (h1 ▸ ha1) (hz2 ▸ ha2))
              · simp only [h1, h2, ↓reduceDIte] at heq
                have hz1 : z₁ = y := congrArg Subtype.val heq
                exact False.elim (hno_u a.1 (h2 ▸ ha2) (hz1 ▸ ha1))
              · simp only [h1, h2, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
        have hdeg_c : ∀ a : {v : Fin n // v ≠ x}, 4 ≤ outDeg (contractArc D x y) a := fun a =>
          (hdeg4 a.1).trans (hout_ge a)
        have hexc_c : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
            outDeg (contractArc D x y) a = 4).card ≤ 1 := by
          refine (Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
            (fun _ _ _ _ heq => Subtype.ext heq)).trans hexc
          have h4c := (Finset.mem_filter.mp ha).2
          have hge := hout_ge a
          have h4a := hdeg4 a.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hno3_c : ¬ HasKDisjointDirCycles (contractArc D x y) 3 := fun h =>
          hno3 (hasKDisjointDirCycles_of_contractArc hxy h)
        exact hrec_sub x (contractArc D x y) hdeg_c hexc_c hno3_c

/-- General reduction: any counterexample to Bermond–Thomassen `k = 3` with at most one
out-degree-4 exception yields a `MinCEK3One n D' w`. -/
theorem exists_minCEK3One_of_counterexample {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hexc : (Finset.univ.filter fun v : V => outDeg D v = 4).card ≤ 1)
    (hno : ¬ HasKDisjointDirCycles D 3) :
    ∃ (n : ℕ) (D' : Digraph (Fin n)) (w : Fin n), MinCEK3One n D' w := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hout_eq : ∀ i : Fin (Fintype.card V), outDeg D' i = outDeg D (e i) := fun i => by
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h) fun u hu => ?_
    refine ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply u⟩
    simpa [D', Digraph.comap] using (Finset.mem_filter.mp hu).2
  have hdeg' : ∀ i, 4 ≤ outDeg D' i := fun i => by rw [hout_eq i]; exact hdeg (e i)
  have hexc' : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 4).card ≤ 1 := by
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 4).card =
        (Finset.univ.filter fun v : V => outDeg D v = 4).card := by
      refine Finset.card_bij (fun i _ => e i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun v hv => ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩, e.apply_symm_apply v⟩)
    rw [hbij]; exact hexc
  have hno' : ¬ HasKDisjointDirCycles D' 3 := fun h =>
    hno (hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ hadj => hadj) h)
  exact exists_minCEK3One_fin (Fintype.card V) Fintype.card_pos (arcFinset D').card D' rfl hdeg' hexc' hno'

/-! ## Section 3: Core Structural Lemmas on `MinCEK3One` -/

namespace MinCEK3One

lemma outDeg_ge_four {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    (v : Fin n) : 4 ≤ outDeg D v := by
  by_cases hvw : v = w
  · rw [hvw, h.hout_w]
  · rw [h.hout_hi v hvw]; omega

lemma outDeg_le_five {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    (v : Fin n) : outDeg D v ≤ 5 := by
  by_cases hvw : v = w
  · rw [hvw, h.hout_w]; omega
  · rw [h.hout_hi v hvw]

/-- `n ≥ 11` follows from `5n - 1 ≤ n(n-1)/2` in an oriented digraph. -/
lemma card_ge_eleven {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w) :
    11 ≤ n := by
  have hsum : 5 * n - 1 ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card]
    have h1 : ∀ v : Fin n, outDeg D v + (if v = w then 1 else 0) = 5 := fun v => by
      by_cases hvw : v = w
      · simp [hvw, h.hout_w]
      · simp [hvw, h.hout_hi v hvw]
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun v _ => h1 v
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hs
    omega
  have h2arc : 2 * (arcFinset D).card ≤ n * (n - 1) := by
    let rev : Fin n × Fin n → Fin n × Fin n := fun e => (e.2, e.1)
    let A := arcFinset D
    let Arev := A.image rev
    have hdisj : Disjoint A Arev := by
      rw [Finset.disjoint_left]; intro e he hrev
      rcases Finset.mem_image.mp hrev with ⟨e', he', heq⟩
      have h1 : D.adj e.1 e.2 := (Finset.mem_filter.mp he).2
      have h2 : D.adj e'.1 e'.2 := (Finset.mem_filter.mp he').2
      have h12 : e'.2 = e.1 ∧ e'.1 = e.2 := Prod.mk.inj heq
      exact h.hori e.1 e.2 h1 (h12.1 ▸ h12.2 ▸ h2)
    have hcard_rev : Arev.card = A.card :=
      Finset.card_image_of_injective A (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    have hsub : A ∪ Arev ⊆ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 ≠ e.2) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      rcases Finset.mem_union.mp he with hA | hR
      · exact fun heq => D.loopless e.1 (heq ▸ (Finset.mem_filter.mp hA).2)
      · rcases Finset.mem_image.mp hR with ⟨⟨u', v'⟩, he', rfl⟩
        exact fun heq : v' = u' => D.loopless u' (heq ▸ (Finset.mem_filter.mp he').2)
    have hcard_off : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 ≠ e.2)).card =
        n * (n - 1) := by
      have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 = e.2)).card = n := by
        have := Finset.card_bij (s := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 = e.2))
          (t := (Finset.univ : Finset (Fin n))) (fun e _ => e.1)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb heq => Prod.ext heq ((Finset.mem_filter.mp ha).2.symm.trans
            (heq.trans (Finset.mem_filter.mp hb).2)))
          (fun v _ => ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        simpa using this
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun e : Fin n × Fin n => e.1 = e.2)
      rw [hdiag, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hpart
      have hmul : n * (n - 1) + n = n * n := by
        have := Nat.mul_sub_one n n
        have hle : n ≤ n * n := Nat.le_mul_of_pos_right n h.hn
        omega
      change ((Finset.univ : Finset (Fin n × Fin n)).filter fun e => ¬ e.1 = e.2).card = n * (n - 1)
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_rev, hcard_off] at hle
    change 2 * A.card ≤ n * (n - 1); omega
  have hn5 : 5 ≤ n := by
    have hsub : Finset.univ.filter (fun u => D.adj w u) ⊆ Finset.univ.erase w := fun u hu =>
      Finset.mem_erase.mpr ⟨fun heq => D.loopless w (heq ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin] at hc
    change outDeg D w ≤ n - 1 at hc
    have := h.hout_w; omega
  have h10 : 10 * n - 2 ≤ n * (n - 1) := by omega
  by_contra hlt
  have hmul_le : n * (n - 1) ≤ 9 * n := by
    have := Nat.mul_le_mul_left n (show n - 1 ≤ 9 by omega)
    omega
  omega

lemma inDeg_ge_three {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    (v : Fin n) : 3 ≤ inDeg D v :=
  oriented_inDeg_ge_three_of_arcDominated h.hori h.hdom (h.hin1 v)

/-- Every vertex `v` has an induced directed cycle `C_v` inside its open in-neighborhood `I(v)`. -/
lemma exists_inCycle {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    (v : Fin n) : ∃ c : List (Fin n), IsInducedDirCycle D c ∧ ∀ u ∈ c, D.adj u v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (h.hin1 v)
  exact arcDominated_inNeighbors_has_induced_dirCycle h.hdom ⟨u, (Finset.mem_filter.mp hu).2⟩

/-- Every feedback vertex set `X` dominates every vertex of `D` (`O(X) = V`). -/
lemma feedback_outNbr_univ {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    {X : Finset (Fin n)} (hfb : AcyclicOn D (Finset.univ \ X)) (v : Fin n) :
    ∃ x ∈ X, D.adj x v := by
  obtain ⟨c, hc_ind, hc_in⟩ := h.exists_inCycle v
  by_contra hno
  push Not at hno
  exact acyclicOn_no_dirCycle_in hfb hc_ind.1 fun u hu =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hx => hno u hx (hc_in u hu)⟩

/-- Any two disjoint directed cycles have an acyclic complement. -/
lemma acyclicOn_compl_of_two_disjoint {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {c₁ c₂ : List (Fin n)}
    (hc₁ : BT.IsDirCycle D c₁) (hc₂ : BT.IsDirCycle D c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂) :
    AcyclicOn D (Finset.univ \ (c₁.toFinset ∪ c₂.toFinset)) := by
  refine acyclicOn_of_no_cycle_in fun c₃ hc₃ hc₃_in => ?_
  refine h.hno3 (hasKDisjointDirCycles_three_of_triple hc₁ hc₂ hc₃ hdisj ?_ ?_)
  · intro v hv1 hv3
    exact (Finset.mem_sdiff.mp (hc₃_in v hv3)).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr hv1))
  · intro v hv2 hv3
    exact (Finset.mem_sdiff.mp (hc₃_in v hv3)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hv2))

/-- For any induced directed cycle `K`, its external predecessors `I(K) \ K` contain a directed cycle. -/
lemma external_predecessor_cycle {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    {K : List (Fin n)} (hK : IsInducedDirCycle D K) :
    ∃ c : List (Fin n), BT.IsDirCycle D c ∧ ∀ p ∈ c, p ∉ K ∧ ∃ k ∈ K, D.adj p k := by
  let m := K.length
  have hm3 : 3 ≤ m := oriented_dicycle_length_ge_three h.hori hK.1
  let P : Finset (Fin n) := Finset.univ.filter fun p => p ∉ K ∧ ∃ k ∈ K, D.adj p k
  -- Unique predecessor along the induced cycle `K`.
  have huniq_pred : ∀ (j : ℕ) (hj : j < m) (q : Fin n), q ∈ K → D.adj q (K[j]'hj) →
      q = K[(j + m - 1) % m]'(Nat.mod_lt _ (by omega)) := by
    intro j hj q hqK hqadj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqK
    have hstep := hK.2 i j hi hj hqadj
    have hi_eq : i = (j + m - 1) % m := by
      have hj_eq : j = (i + 1) % m := hstep
      rw [hj_eq]
      by_cases hil : i + 1 = m
      · rw [hil, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < m), show i + 1 + m - 1 = i + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    simp [hi_eq]
  -- `P` is nonempty (dominate `K[0] → K[1]`).
  have hP_ne : P.Nonempty := by
    have h01 : D.adj (K[0]'(by omega)) (K[1]'(by omega)) := by
      have hw := hK.1.2.2.1
      have hlen : K.length = m := rfl
      cases K with
      | nil => simp [m] at hm3
      | cons a rest =>
        cases rest with
        | nil => simp [m] at hm3
        | cons b rest' => exact hw.1
    obtain ⟨p, hp0, hp1⟩ := h.hdom (K[0]'(by omega)) (K[1]'(by omega)) h01
    have hp_notK : p ∉ K := fun hpK => by
      have heq := huniq_pred 1 (by omega) p hpK hp1
      have hidx : (1 + m - 1) % m = 0 := by rw [Nat.add_sub_cancel_left, Nat.mod_self]
      have heq0 : p = K[0]'(by omega) := by simpa [hidx] using heq
      exact D.loopless _ (heq0 ▸ hp0)
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_notK, K[0]'(by omega),
      List.getElem_mem (by omega), hp0⟩⟩
  -- Every `p ∈ P` has a predecessor in `P` (otherwise backward induction forces `k → p`).
  have hP_pred : ∀ p ∈ P, ∃ q ∈ P, D.adj q p := by
    intro p hp
    by_contra hno
    push Not at hno
    obtain ⟨hp_notK, k, hkK, hpk⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hkK
    have hstep : ∀ q : Fin n, D.adj q p → (∃ k' ∈ K, D.adj q k') →
        q ∈ K := fun q hqp hk' => by
      by_contra hq_notK
      exact hno q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_notK, hk'⟩) hqp
    have hback : ∀ t : ℕ, 1 ≤ t → D.adj (K[(i + m - t % m) % m]'(Nat.mod_lt _ (by omega))) p := by
      intro t ht
      induction t with
      | zero => omega
      | succ s ih_s =>
        by_cases hs0 : s = 0
        · subst hs0
          obtain ⟨q, hqp, hqi⟩ := h.hdom p (K[i]'hi) hpk
          have hqK : q ∈ K := hstep q hqp ⟨K[i]'hi, List.getElem_mem hi, hqi⟩
          have heq := huniq_pred i hi q hqK hqi
          have hidx : (i + m - (0 + 1) % m) % m = (i + m - 1) % m := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < m)]
          have heq' : q = K[(i + m - (0 + 1) % m) % m]'(Nat.mod_lt _ (by omega)) := by
            simpa [hidx] using heq
          exact heq' ▸ hqp
        · have hprev := ih_s (by omega)
          let j := (i + m - s % m) % m
          have hj : j < m := Nat.mod_lt _ (by omega)
          obtain ⟨q, hqj, hqp⟩ := h.hdom (K[j]'hj) p hprev
          have hqK : q ∈ K := hstep q hqp ⟨K[j]'hj, List.getElem_mem hj, hqj⟩
          have heq := huniq_pred j hj q hqK hqj
          have hidx : (j + m - 1) % m = (i + m - (s + 1) % m) % m := by
            have hs_lt : s % m < m := Nat.mod_lt s (by omega)
            have h1 : (s + 1) % m = (s % m + 1) % m := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
            change ((i + m - s % m) % m + m - 1) % m = (i + m - (s + 1) % m) % m
            rw [h1]
            by_cases hlast : s % m + 1 = m
            · rw [hlast, Nat.mod_self, Nat.sub_zero]
              have : i + m - s % m = i + 1 := by omega
              rw [this]
              by_cases hi_last : i + 1 = m
              · rw [hi_last, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
                have hi_eq : i = m - 1 := by omega
                rw [hi_eq, show m - 1 + m = (m - 1) + m from rfl, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : m - 1 < m)]
              · rw [Nat.mod_eq_of_lt (by omega : i + 1 < m),
                    show i + 1 + m - 1 = i + m by omega, Nat.add_mod_right]
            · rw [Nat.mod_eq_of_lt (by omega : s % m + 1 < m)]
              have hi_m : i + m - s % m < 2 * m := by omega
              by_cases hge : m ≤ i + m - s % m
              · have hsub : (i + m - s % m) % m = i - s % m := by
                  have : i + m - s % m = (i - s % m) + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                rw [hsub]
                by_cases hpos : s % m + 1 ≤ i
                · rw [show i - s % m + m - 1 = (i - (s % m + 1)) + m by omega, Nat.add_mod_right,
                      show i + m - (s % m + 1) = (i - (s % m + 1)) + m by omega, Nat.add_mod_right]
                · have heq_s : i = s % m := by omega
                  rw [heq_s, Nat.sub_self, zero_add, show s % m + m - (s % m + 1) = m - 1 by omega]
              · rw [Nat.mod_eq_of_lt (by omega : i + m - s % m < m)]
                have heq1 : i + m - s % m + m - 1 = (i + m - (s % m + 1)) + m := by omega
                rw [heq1, Nat.add_mod_right]
          have heq' : q = K[(i + m - (s + 1) % m) % m]'(Nat.mod_lt _ (by omega)) := by
            simpa [hidx] using heq
          exact heq' ▸ hqp
    have hcontra := hback m (by omega)
    have hcontra' : D.adj (K[i]'hi) p := by
      have hi' : i < m := hi
      have h1 : (i + m - m % m) % m = i := by
        rw [Nat.mod_self, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi']
      have heq_el : K[(i + m - m % m) % m]'(Nat.mod_lt _ (by omega)) = K[i]'hi := by
        congr 1
      exact heq_el ▸ hcontra
    exact h.hori p (K[i]'hi) hpk hcontra'
  -- `D.induce P` cannot be acyclic (by `exists_source_on`), so it contains a directed cycle.
  have hnot_acyc : ¬ AcyclicOn D P := fun hacyc => by
    obtain ⟨s, hs, hsrc⟩ := exists_source_on hacyc hP_ne
    obtain ⟨q, hq, hqs⟩ := hP_pred s hs
    exact hsrc q hq hqs
  unfold AcyclicOn at hnot_acyc
  push Not at hnot_acyc
  obtain ⟨c, hc⟩ := hnot_acyc
  obtain ⟨hcD, hcP⟩ := lift_dirCycle_from_induce hc
  exact ⟨c.map Subtype.val, hcD, fun p hp => (Finset.mem_filter.mp (hcP p hp)).2⟩

/-- Any two disjoint induced directed cycles send arcs in both directions. -/
lemma two_way_arcs_of_disjoint_induced {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {c₁ c₂ : List (Fin n)}
    (hc₁ : BT.IsDirCycle D c₁) (hc₂ : IsInducedDirCycle D c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂) :
    ∃ u ∈ c₁, ∃ v ∈ c₂, D.adj u v := by
  by_contra hno
  push Not at hno
  exact h.hno3 ((hasDisjointDirCycles_iff_hasKDisjointDirCycles D 3).mp
    (arcDominated_three_disjoint_of_no_arc_to_induced h.hori h.hdom hc₁ hc₂ hdisj hno))

/-- If a vertex `z` dominates a directed cycle `c`, then `z` lies on a witness triangle
`z → u → p → z` with `u ∈ c` and `p ∉ c` (in fact `p` on an in-cycle of `z`). -/
lemma exists_witness_triangle_of_dom_cycle {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {z : Fin n} {c : List (Fin n)}
    (hc : BT.IsDirCycle D c) (hz : ∀ u ∈ c, D.adj z u) :
    ∃ u p : Fin n, u ∈ c ∧ p ∉ c ∧ IsTriangle D z u p := by
  obtain ⟨c', hc'_ind, hc'_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc
  obtain ⟨cz, hcz_ind, hcz_in⟩ := h.exists_inCycle z
  have hdisj : ∀ x, x ∈ c' → x ∉ cz := fun x hx1 hx2 =>
    h.hori z x (hz x (hc'_sub x hx1)) (hcz_in x hx2)
  obtain ⟨u, hu_c', p, hp_cz, hup⟩ := h.two_way_arcs_of_disjoint_induced hc'_ind.1 hcz_ind hdisj
  have hu_c : u ∈ c := hc'_sub u hu_c'
  have hp_not_c : p ∉ c := fun hpc => h.hori z p (hz p hpc) (hcz_in p hp_cz)
  exact ⟨u, p, hu_c, hp_not_c, isTriangle_of_adj (hz u hu_c) hup (hcz_in p hp_cz)⟩

/-- Every `MinCEK3One` contains at least one directed triangle (since `4n ≤ ∑ |C_y| ≤ 4n - 1`
if all out-neighborhoods are acyclic). -/
lemma exists_triangle {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w) :
    ∃ a b c : Fin n, IsTriangle D a b c := by
  by_contra hntri
  push Not at hntri
  have hNout_acyc : ∀ v : Fin n, AcyclicOn D (outNeighbors D v) := by
    intro v c hc
    obtain ⟨hcD, hcOut⟩ := lift_dirCycle_from_induce hc
    obtain ⟨u, p, _, _, htri⟩ := h.exists_witness_triangle_of_dom_cycle hcD fun x hx =>
      (Finset.mem_filter.mp (hcOut x hx)).2
    exact hntri v u p htri
  choose C hC_ind hC_in using h.exists_inCycle
  have hC_ge4 : ∀ u : Fin n, 4 ≤ (C u).length := by
    intro u
    have h3 := oriented_dicycle_length_ge_three h.hori (hC_ind u).1
    by_contra hlt4
    have hlen3 : (C u).length = 3 := by omega
    generalize hCu : C u = l at hlen3
    have hl : BT.IsDirCycle D l := hCu ▸ (hC_ind u).1
    rcases hl with ⟨_, _, hw', hcl⟩
    match l, hlen3 with
    | [a, b, c], _ =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw' hcl
      exact hntri a b c (isTriangle_of_adj hw'.1 hw'.2.1 hcl)
  let inA' : Fin n → Fin n → Prop := fun v u => v ∈ C u
  have houtA'_le : ∀ v : Fin n, (Finset.univ.filter fun u => inA' v u).card ≤ outDeg D v - 1 := by
    intro v
    have hpos : 0 < (outNeighbors D v).card := by
      have := h.outDeg_ge_four v; change 4 ≤ (outNeighbors D v).card at this; omega
    obtain ⟨u₀, hu₀, hsrc⟩ := exists_source_on (hNout_acyc v) (Finset.card_pos.mp hpos)
    have hnot : ¬ inA' v u₀ := fun hvu₀ => by
      obtain ⟨r, hrot, _, hmem⟩ := dicycle_rotate (hC_ind u₀).1 hvu₀
      have hlen2 := dicycle_length_ge_two hrot
      cases r with
      | nil => simp at hlen2
      | cons x rest =>
        have hvx : D.adj v x := hrot.2.2.1.1
        have hxc : x ∈ C u₀ := (hmem x).mp (List.mem_cons_of_mem _ List.mem_cons_self)
        exact hsrc x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hvx⟩) (hC_in u₀ x hxc)
    have hsub : (Finset.univ.filter fun u => inA' v u) ⊆ (outNeighbors D v).erase u₀ := by
      intro u hu
      have hvu := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hvu),
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hC_in u v hvu⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu₀] at hc
    exact hc
  have hsum_eq : ∑ v : Fin n, (Finset.univ.filter fun u => inA' v u).card =
      ∑ u : Fin n, (C u).length := by
    have hcard_in : ∀ u : Fin n, (Finset.univ.filter fun v => inA' v u).card = (C u).length := fun u => by
      have heq : (Finset.univ.filter fun v => inA' v u) = (C u).toFinset := by
        ext v; simp [inA']
      rw [heq, List.toFinset_card_of_nodup (hC_ind u).1.2.1]
    simp_rw [← hcard_in]
    calc ∑ v : Fin n, (Finset.univ.filter fun u => inA' v u).card
        = ∑ v : Fin n, ∑ u : Fin n, if inA' v u then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ u : Fin n, ∑ v : Fin n, if inA' v u then 1 else 0 := Finset.sum_comm
      _ = ∑ u : Fin n, (Finset.univ.filter fun v => inA' v u).card := by
          refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_boole, Nat.cast_id]
  have hge : 4 * n ≤ ∑ u : Fin n, (C u).length := by
    calc 4 * n = ∑ _u : Fin n, 4 := by simp [mul_comm]
      _ ≤ ∑ u : Fin n, (C u).length := Finset.sum_le_sum fun u _ => hC_ge4 u
  have hle : ∑ v : Fin n, (outDeg D v - 1) = 4 * n - 1 := by
    have h1 : ∀ v : Fin n, (outDeg D v - 1) + (if v = w then 1 else 0) = 4 := fun v => by
      by_cases hvw : v = w
      · simp [hvw, h.hout_w]
      · simp [hvw, h.hout_hi v hvw]
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun v _ => h1 v
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hs
    omega
  have hupper : ∑ u : Fin n, (C u).length ≤ 4 * n - 1 := by
    rw [← hsum_eq, ← hle]
    exact Finset.sum_le_sum fun v _ => houtA'_le v
  have hn_pos := h.hn
  omega

/-- **Formula (1) (Universal Predecessor Bound):**
For every triangle `T = {a, b, c}`, either `w ∈ U(T)`, or
`|U(T)| ≥ 3 - 1_{w ∉ T ∧ |O(w) ∩ T| = 2}`. -/
theorem universal_pred_bound {n : ℕ} {D : Digraph (Fin n)} {w : Fin n} (h : MinCEK3One n D w)
    {a b c : Fin n} (htri : IsTriangle D a b c) :
    w ∈ univPreds D a b c ∨
    3 - (if w ∉ ({a, b, c} : Finset (Fin n)) ∧
            (({a, b, c} : Finset (Fin n)).filter fun x => D.adj w x).card = 2
         then 1 else 0) ≤ (univPreds D a b c).card := by
  by_cases hwdom : w ∈ univPreds D a b c
  · exact Or.inl hwdom
  right
  let Tset : Finset (Fin n) := {a, b, c}
  let S : Finset (Fin n) := Finset.univ \ Tset
  have hTcard : Tset.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hScard : S.card = n - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
  have hn11 := h.card_ge_eleven
  have : Nonempty {v : Fin n // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
  have hT_le2_w : (Tset.filter fun x => D.adj w x).card ≤ 2 := by
    by_contra hgt
    have heq : Tset.filter (fun x => D.adj w x) = Tset :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard]; omega)
    have hall : ∀ x ∈ Tset, D.adj w x := fun x hx => (Finset.mem_filter.mp (heq.symm ▸ hx)).2
    exact hwdom (mem_univPreds.mpr ⟨hall a (by simp [Tset]), hall b (by simp [Tset]), hall c (by simp [Tset])⟩)
  have houtS_ge2 : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := fun u => by
    have hs := outDeg_split_sdiff D Tset u
    change outDeg D u.1 = outDeg (D.induce S) u + (Tset.filter fun x => D.adj u.1 x).card at hs
    by_cases huw : u.1 = w
    · have h4 := h.hout_w; rw [huw] at hs; omega
    · have h5 := h.hout_hi u.1 huw
      have hle3 : (Tset.filter fun x => D.adj u.1 x).card ≤ 3 :=
        (Finset.card_filter_le _ _).trans hTcard.le
      omega
  -- If `|U(T)|` were strictly smaller than the RHS, `D.induce S` has at most 2 degree-2 vertices.
  by_contra hlt
  have hexc_sub : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
    let bad : Finset (Fin n) := Finset.univ.filter fun u : Fin n =>
      u ∉ Tset ∧ ((u = w ∧ (Tset.filter fun x => D.adj w x).card = 2) ∨ u ∈ univPreds D a b c)
    have hle_bad : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤
        bad.card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
        (fun _ _ _ _ heq => Subtype.ext heq)
      have h2 := (Finset.mem_filter.mp hu).2
      have hs := outDeg_split_sdiff D Tset u
      change outDeg D u.1 = outDeg (D.induce S) u + (Tset.filter fun x => D.adj u.1 x).card at hs
      have hu_notT : u.1 ∉ Tset := (Finset.mem_sdiff.mp u.2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notT, ?_⟩
      by_cases huw : u.1 = w
      · left; refine ⟨huw, ?_⟩; rw [huw] at hs; have := h.hout_w; omega
      · right
        have h5 := h.hout_hi u.1 huw
        have hfilt_eq : Tset.filter (fun x => D.adj u.1 x) = Tset :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard]; omega)
        have hall : ∀ x ∈ Tset, D.adj u.1 x := fun x hx => (Finset.mem_filter.mp (hfilt_eq.symm ▸ hx)).2
        exact mem_univPreds.mpr ⟨hall a (by simp [Tset]), hall b (by simp [Tset]), hall c (by simp [Tset])⟩
    have hbad_le2 : bad.card ≤ 2 := by
      split_ifs at hlt with hw2
      · have hbad_sub : bad ⊆ insert w (univPreds D a b c) := by
          intro u hu
          rcases (Finset.mem_filter.mp hu).2.2 with ⟨heqw, _⟩ | hU
          · rw [heqw]; exact Finset.mem_insert_self w _
          · exact Finset.mem_insert_of_mem hU
        have hc := (Finset.card_le_card hbad_sub).trans (Finset.card_insert_le _ _)
        omega
      · have hbad_sub : bad ⊆ univPreds D a b c := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, hu_notT, hcase⟩
          rcases hcase with ⟨rfl, hc2⟩ | hU
          · exact absurd ⟨hu_notT, hc2⟩ hw2
          · exact hU
        have hc := Finset.card_le_card hbad_sub
        omega
    exact hle_bad.trans hbad_le2
  obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k2_two_exceptions (D.induce S) houtS_ge2 hexc_sub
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

/-- Predicate for a **strong** triangle in `MinCEK3One`: neither `w`-dominated nor a weak triangle
(`w ∉ T ∧ |O(w) ∩ T| = 2`). By Formula (1), every strong triangle has `|U(T)| ≥ 3`. -/
def IsStrongTri {n : ℕ} (D : Digraph (Fin n)) (w a b c : Fin n) : Prop :=
  ¬ (D.adj w a ∧ D.adj w b ∧ D.adj w c) ∧
  ¬ (w ∉ ({a, b, c} : Finset (Fin n)) ∧
      (({a, b, c} : Finset (Fin n)).filter fun x => D.adj w x).card = 2)

lemma IsStrongTri.rot1 {n : ℕ} {D : Digraph (Fin n)} {w a b c : Fin n}
    (hs : IsStrongTri D w a b c) : IsStrongTri D w b c a := by
  have hset : ({b, c, a} : Finset (Fin n)) = {a, b, c} := by ext x; simp; tauto
  refine ⟨fun ⟨hb, hc, ha⟩ => hs.1 ⟨ha, hb, hc⟩, ?_⟩
  rw [hset]; exact hs.2

lemma IsStrongTri.rot2 {n : ℕ} {D : Digraph (Fin n)} {w a b c : Fin n}
    (hs : IsStrongTri D w a b c) : IsStrongTri D w c a b :=
  hs.rot1.rot1

lemma IsStrongTri.three_univPreds {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {a b c : Fin n} (htri : IsTriangle D a b c)
    (hs : IsStrongTri D w a b c) : 3 ≤ (univPreds D a b c).card := by
  rcases h.universal_pred_bound htri with hdom | hbound
  · exact absurd (mem_univPreds.mp hdom) hs.1
  · simp only [hs.2, ↓reduceIte, Nat.sub_zero] at hbound
    exact hbound

lemma isStrongTri_of_mem {n : ℕ} {D : Digraph (Fin n)} {w a b c : Fin n}
    (hw : w ∈ ({a, b, c} : Finset (Fin n))) : IsStrongTri D w a b c := by
  refine ⟨fun ⟨ha, hb, hc⟩ => ?_, fun ⟨hnw, _⟩ => hnw hw⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact D.loopless w ha
  · exact D.loopless w hb
  · exact D.loopless w hc

lemma two_univPreds_of_not_dom {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (h : MinCEK3One n D w) {a b c : Fin n} (htri : IsTriangle D a b c)
    (hnot : w ∉ univPreds D a b c) : 2 ≤ (univPreds D a b c).card := by
  rcases h.universal_pred_bound htri with hdom | hbound
  · exact absurd hdom hnot
  · split_ifs at hbound <;> omega

lemma weak_tri_hits_two {n : ℕ} {D : Digraph (Fin n)} {w : Fin n}
    (_ : MinCEK3One n D w) {a b c : Fin n} (_ : IsTriangle D a b c)
    (hnot_dom : w ∉ univPreds D a b c) (hnot_strong : ¬ IsStrongTri D w a b c) :
    w ∉ ({a, b, c} : Finset (Fin n)) ∧
    (({a, b, c} : Finset (Fin n)).filter fun x => D.adj w x).card = 2 := by
  unfold IsStrongTri at hnot_strong
  push Not at hnot_strong
  exact hnot_strong fun ha hb hc => hnot_dom (mem_univPreds.mpr ⟨ha, hb, hc⟩)

end MinCEK3One

end DATG.Targets.BT.K3OneException

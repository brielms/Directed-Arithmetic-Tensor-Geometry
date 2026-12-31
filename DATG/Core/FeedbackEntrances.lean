/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.InCyclePacking
import DATG.Core.CyclePacking
import DATG.Core.DirectedOriginSeparation
import Mathlib.Tactic

/-!
# DATG.Core.FeedbackEntrances — Higher-Order First-Exit Theorem, Directed Return-Paths 1-Separator, & Multi-Token DAG Marked-Path Routing

Pure directed-graph theory engine for common feedback sets, directed return-path separators, and
multi-token marked-path routing in finite acyclic digraphs:

1. **Section 1 — Higher-Order First-Exit Theorem:**
   - `common_feedback_first_exit`: in any finite oriented digraph with minimum in-degree `≥ d`,
     positive out-degrees, and no directed biclique `K_{d, t+1}`, any feedback vertex set `X`
     sending completely to a `t`-vertex set `W` (`t, d ≥ 1`) satisfies `X = univPreds D W`,
     contains all predecessors of sources of `D - X` (all sources of `D - X` lie in `W`), and
     forces a first exit `a ∈ O(W) \ W` outside `X` with `I(a) ⊆ X ∪ W`, `1 ≤ |I(a) ∩ W|`,
     `d ≤ inDeg D a ≤ d - 1 + t`, and acyclic `I(a)` whenever girth is at least `d`.
   - `three_strong_common_inNbr_first_exit`: specialization to `d = 3, t = 2` under `IsKStrong D 3`
     and `¬ HasDirBiclique D 3 3`.
   - `arcDominated_degFour_common_inNbr_not_fvs` and
     `arcDominated_degFour_delete_common_inNbr_has_cycle`: in any finite nonempty arc-dominated
     orientation with `δ⁺ ≥ 4` and `¬ HasDisjointDirCycles D 3`, deleting `I(u) ∩ I(v)` for any
     distinct `u ≠ v` always leaves a directed cycle.
2. **Section 2 — Directed Return-Paths 1-Separator:**
   - `return_paths_separator`: given `k` pairwise vertex-disjoint directed cycles `C` in a digraph
     with `¬ HasDisjointDirCycles D (k + 1)` and any subset `Q ⊆ C i₀`, there exists a vertex set
     `Z ⊆ Q ∪ R` (`R = V \ ⋃ C`) of size at most `1` hitting every simple directed path starting in
     `Q`, staying thereafter in `R`, and ending in `R ∩ univPreds D Q`.
3. **Section 3 — Multi-Token DAG Marked-Path Routing:**
   - `dag_marked_paths`: in any finite acyclic digraph `D`, given `b` distinct starting vertices
     `start : Fin b → V`, mark sets `M i` (`start i ∈ M i`), and terminal sets `E i` such that
     every `v ∈ M i \ E i` has at least `b` out-neighbors in `M i`, there exist `b` pairwise
     vertex-disjoint simple directed paths routing each `start i` through `M i` into `E i`.
   - `dagMarkedSet` and `no_b_distinct_marked_reps_of_nu`: backward `b`-marking closure in a
     feedback-cycle complement `R = V \ ⋃ C` (`ν ≤ k`), proving that no `b ≥ 2` distinct roots on a
     cycle `C i₀` possess `b` distinct marked exits in `R`.
-/

namespace DATG.Core.FeedbackEntrances

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.CyclePacking (directed_menger IsABSeparator IsWalk IsLinkage)
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.DirectedOriginSeparation (isDirWalk_iff_isWalk)

/-! ## Section 1: Higher-Order First-Exit Theorem -/

section FirstExit

variable {V : Type*}

/-- Helper: if a directed cycle contains both a vertex satisfying `P` and a vertex failing `P`,
then it contains a consecutive arc from a `P`-vertex to a `¬ P`-vertex. -/
private lemma dicycle_exists_arc_crossing_fe {D : Digraph V} {c : List V}
    (hc : IsDirCycle D c) {P : V → Prop} {x y : V}
    (hx : x ∈ c) (hPx : P x) (hy : y ∈ c) (hny : ¬ P y) :
    ∃ u ∈ c, ∃ v ∈ c, D.adj u v ∧ P u ∧ ¬ P v := by
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨iy, hiy, rfl⟩ := List.mem_iff_getElem.mp hy
  have hlen_pos : 0 < c.length := by omega
  by_contra hno
  push Not at hno
  have hall : ∀ d : ℕ, P (c[(ix + d) % c.length]'(Nat.mod_lt _ hlen_pos)) := by
    intro d
    induction d with
    | zero =>
      have hge : c[(ix + 0) % c.length]'(Nat.mod_lt _ hlen_pos) = c[ix]'hix := by
        congr 1; simp [Nat.mod_eq_of_lt hix]
      rwa [hge]
    | succ d ih =>
      let idx := (ix + d) % c.length
      have hidx : idx < c.length := Nat.mod_lt _ hlen_pos
      have hadj := dicycle_adj_succ hc idx hidx
      have hmod : (idx + 1) % c.length = (ix + (d + 1)) % c.length := by
        dsimp only [idx]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hge : c[(idx + 1) % c.length]'(Nat.mod_lt _ hlen_pos) =
          c[(ix + (d + 1)) % c.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
      rw [hge] at hadj
      exact hno _ (List.getElem_mem _) _ (List.getElem_mem _) hadj ih
  let d := (iy + c.length - ix) % c.length
  have hmod : (ix + d) % c.length = iy := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : ix + (iy + c.length - ix) = iy + c.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hiy]
  have hge : c[(ix + d) % c.length]'(Nat.mod_lt _ hlen_pos) = c[iy]'hiy := by congr 1
  exact hny (hge ▸ hall d)

/-- Every vertex in a `k`-strongly-connected finite digraph has in-degree at least `k`. -/
lemma inDeg_ge_of_isKStrong [Fintype V] [DecidableEq V] {D : Digraph V} {k : ℕ}
    (hstrong : IsKStrong D k) (v : V) : k ≤ inDeg D v := by
  have ⟨hcard, hcut⟩ := (isKStrong_iff_no_small_cut D k).mp hstrong
  by_contra hlt
  push Not at hlt
  let S : Finset V := inNeighbors D v
  let A : Finset V := {v}
  let B : Finset V := Finset.univ \ (S ∪ A)
  have hS_lt : S.card < k := by rwa [card_inNeighbors]
  have hv_notS : v ∉ S := fun h => D.loopless v (mem_inNeighbors_iff.mp h)
  have hSA : Disjoint S A := Finset.disjoint_singleton_right.mpr hv_notS
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_union_of_disjoint hSA, Finset.card_singleton, Finset.card_univ]
    omega
  have hAB : Disjoint A B :=
    Finset.disjoint_of_subset_left Finset.subset_union_right Finset.disjoint_sdiff
  have hSB : Disjoint S B :=
    Finset.disjoint_of_subset_left Finset.subset_union_left Finset.disjoint_sdiff
  have huniv : S ∪ A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  obtain ⟨b, hbB, a, haA, hba⟩ := hcut S A B hS_lt (Finset.singleton_nonempty v) hBne hAB hSA hSB huniv
  have hav : a = v := Finset.mem_singleton.mp haA
  subst hav
  exact (Finset.mem_sdiff.mp hbB).2 (Finset.mem_union_left A (mem_inNeighbors_iff.mpr hba))

/-- **Higher-Order First-Exit Theorem:**
In any finite oriented digraph `D` with minimum in-degree `≥ d`, positive out-degrees, and no
directed biclique `K_{d, t+1}` (`t, d ≥ 1`), if a feedback vertex set `X` sends completely to a
`t`-vertex set `W`, then:
1. `X = univPreds D W` (`X = ⋂_{w ∈ W} I(w)`);
2. every source of `D - X` lies in `W`;
3. there exists an exit `a ∈ O(W) \ (W ∪ X)` with `I(a) ⊆ X ∪ W`, `1 ≤ |I(a) ∩ W|`,
   `d ≤ inDeg D a ≤ d - 1 + t`, and `AcyclicOn D (inNeighbors D a)` whenever every directed cycle
   of `D` has length at least `d`. -/
theorem common_feedback_first_exit [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D)
    {t d : ℕ} (ht : 1 ≤ t) (hd : 1 ≤ d)
    (hmin_in : ∀ v : V, d ≤ inDeg D v)
    (hnok : ¬ HasDirBiclique D d (t + 1))
    (hmin_out : ∀ v : V, 1 ≤ outDeg D v)
    {X W : Finset V} (hX_fvs : IsFeedbackVertexSet D X)
    (hW_card : W.card = t) (hXW : ∀ x ∈ X, ∀ w ∈ W, D.adj x w) :
    X = univPreds D W ∧
    (∀ v : V, v ∉ X → (∀ u : V, u ∉ X → ¬ D.adj u v) → v ∈ W) ∧
    ∃ a : V, a ∉ W ∧ a ∉ X ∧ (∃ w ∈ W, D.adj w a) ∧
      inNeighbors D a ⊆ X ∪ W ∧
      1 ≤ (inNeighbors D a ∩ W).card ∧
      d ≤ inDeg D a ∧ inDeg D a ≤ d - 1 + t ∧
      ((∀ c : List V, IsDirCycle D c → d ≤ c.length) → AcyclicOn D (inNeighbors D a)) := by
  let R : Finset V := Finset.univ \ X
  have hdisj_XW : Disjoint X W := by
    rw [Finset.disjoint_left]
    intro x hxX hxW
    exact D.loopless x (hXW x hxX x hxW)
  have hW_sub_R : W ⊆ R := fun w hw =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwX => Finset.disjoint_left.mp hdisj_XW hwX hw⟩
  have hR_acyc : AcyclicOn D R := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hcR
    obtain ⟨v, hvc, hvX⟩ := hX_fvs c hc
    exact (Finset.mem_sdiff.mp (hcR v hvc)).2 hvX
  -- Step 1: Every `v ∉ X ∪ W` receives at most `d - 1` arcs from `X`.
  have hin_X_lt : ∀ v : V, v ∉ X → v ∉ W → (inNeighbors D v ∩ X).card ≤ d - 1 := by
    intro v hvX hvW
    by_contra hge
    have hd_le : d ≤ (inNeighbors D v ∩ X).card := by omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hd_le
    refine hnok ⟨U, insert v W, ?_, hUcard, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro u huU huW
      have huX : u ∈ X := (Finset.mem_inter.mp (hUsub huU)).2
      rcases Finset.mem_insert.mp huW with rfl | huW'
      · exact hvX huX
      · exact Finset.disjoint_left.mp hdisj_XW huX huW'
    · rw [Finset.card_insert_of_notMem hvW, hW_card]
    · intro u huU w hwW
      have hu_mem := Finset.mem_inter.mp (hUsub huU)
      rcases Finset.mem_insert.mp hwW with rfl | hwW'
      · exact mem_inNeighbors_iff.mp hu_mem.1
      · exact hXW u hu_mem.2 w hwW'
  -- Step 2: Every `v ∈ R \ W` has an in-neighbor inside `R`.
  have hex_in_R : ∀ v : V, v ∉ X → v ∉ W → ∃ u ∈ R, D.adj u v := by
    intro v hvX hvW
    have hsplit : inNeighbors D v = (inNeighbors D v ∩ X) ∪ (inNeighbors D v ∩ R) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases huX : u ∈ X <;> tauto
    have hdisj_split : Disjoint (inNeighbors D v ∩ X) (inNeighbors D v ∩ R) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hcard_eq : inDeg D v = (inNeighbors D v ∩ X).card + (inNeighbors D v ∩ R).card := by
      rw [← card_inNeighbors]
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint hdisj_split
    have h1 := hmin_in v
    have h2 := hin_X_lt v hvX hvW
    have hpos : 0 < (inNeighbors D v ∩ R).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    exact ⟨u, (Finset.mem_inter.mp hu).2, mem_inNeighbors_iff.mp (Finset.mem_inter.mp hu).1⟩
  -- Step 3: All sources of `D - X` lie in `W`.
  have hsrc_in_W : ∀ v : V, v ∉ X → (∀ u : V, u ∉ X → ¬ D.adj u v) → v ∈ W := by
    intro v hvX hvsrc
    by_contra hvW
    obtain ⟨u, huR, huv⟩ := hex_in_R v hvX hvW
    exact hvsrc u (Finset.mem_sdiff.mp huR).2 huv
  -- Step 4: Obtain a topological ordering of `D.induce R` and prove every `v ∈ R` is reached from `W`.
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic R.card (D.induce R)
    (Fintype.card_coe R) hR_acyc
  have hreach_W : ∀ v : {x : V // x ∈ R}, ∃ w : {x : V // x ∈ R}, w.1 ∈ W ∧ (D.induce R).Reaches w v := by
    intro v
    induction hk : (ord v).val using Nat.strong_induction_on generalizing v with
    | h k ih =>
      by_cases hvW : v.1 ∈ W
      · exact ⟨v, hvW, Relation.ReflTransGen.refl⟩
      · obtain ⟨u, huR, huv⟩ := hex_in_R v.1 (Finset.mem_sdiff.mp v.2).2 hvW
        have hlt : (ord ⟨u, huR⟩).val < k := hk ▸ hord ⟨u, huR⟩ v huv
        obtain ⟨w, hwW, hwu⟩ := ih (ord ⟨u, huR⟩).val hlt ⟨u, huR⟩ rfl
        exact ⟨w, hwW, hwu.tail huv⟩
  -- Step 5: `X = univPreds D W`.
  have hX_eq : X = univPreds D W := by
    apply Finset.Subset.antisymm
    · intro x hxX
      exact mem_univPreds_iff.mpr fun w hwW => hXW x hxX w hwW
    · intro z hzU
      by_contra hzX
      have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩
      obtain ⟨w, hwW, hwz⟩ := hreach_W ⟨z, hzR⟩
      obtain ⟨p, hpne, hpnd, hpwalk, hphead, hplast⟩ := reaches_iff_exists_dirPath.mp hwz
      have hzw : (D.induce R).adj ⟨z, hzR⟩ w := (mem_univPreds_iff.mp hzU) w.1 hwW
      have hcyc : IsDirCycle (D.induce R) p :=
        ⟨hpne, hpnd, hpwalk, by rw [hplast, hphead]; exact hzw⟩
      exact hR_acyc p hcyc
  -- Step 6: A sink of `W` exits into `R \ W`, so `R \ W` is nonempty.
  have hW_acyc : AcyclicOn D W := acyclicOn_subset hW_sub_R hR_acyc
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega : 0 < W.card)
  obtain ⟨w₀, hw₀W, hw₀sink⟩ := exists_sink_on hW_acyc hW_ne
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := hmin_out w₀; omega : 0 < outDeg D w₀)
  have hw₀b : D.adj w₀ b := (Finset.mem_filter.mp hb).2
  have hb_notW : b ∉ W := fun hbW => hw₀sink b hbW hw₀b
  have hb_notX : b ∉ X := fun hbX => hori w₀ b hw₀b (hXW b hbX w₀ hw₀W)
  have hb_RW : b ∈ R \ W :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb_notX⟩, hb_notW⟩
  -- Step 7: Pick the earliest vertex `a ∈ R \ W` in the topological order `ord`.
  let RW_sub : Finset {x : V // x ∈ R} := Finset.univ.filter fun x => x.1 ∉ W
  have hRW_ne : RW_sub.Nonempty :=
    ⟨⟨b, (Finset.mem_sdiff.mp hb_RW).1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_notW⟩⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image RW_sub (fun x => (ord x).val) hRW_ne
  have ha_notW : a.1 ∉ W := (Finset.mem_filter.mp ha_mem).2
  have ha_notX : a.1 ∉ X := (Finset.mem_sdiff.mp a.2).2
  have ha_in_sub : inNeighbors D a.1 ⊆ X ∪ W := by
    intro u hu
    have hua : D.adj u a.1 := mem_inNeighbors_iff.mp hu
    by_cases huX : u ∈ X
    · exact Finset.mem_union_left W huX
    · refine Finset.mem_union_right X ?_
      by_contra huW
      have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huX⟩
      have hlt : (ord ⟨u, huR⟩).val < (ord a).val := hord ⟨u, huR⟩ a hua
      have hle : (ord a).val ≤ (ord ⟨u, huR⟩).val :=
        ha_min ⟨u, huR⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huW⟩)
      omega
  obtain ⟨w₁, hw₁R, hw₁a⟩ := hex_in_R a.1 ha_notX ha_notW
  have hw₁W : w₁ ∈ W := by
    have hmem := ha_in_sub (mem_inNeighbors_iff.mpr hw₁a)
    exact (Finset.mem_union.mp hmem).resolve_left (Finset.mem_sdiff.mp hw₁R).2
  have ha_inW_pos : 1 ≤ (inNeighbors D a.1 ∩ W).card :=
    Finset.card_pos.mpr ⟨w₁, Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hw₁a, hw₁W⟩⟩
  have ha_in_ub : inDeg D a.1 ≤ d - 1 + t := by
    have hsplit : inNeighbors D a.1 = (inNeighbors D a.1 ∩ X) ∪ (inNeighbors D a.1 ∩ W) := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · intro hu
        rcases Finset.mem_union.mp (ha_in_sub hu) with huX | huW
        · exact Or.inl ⟨hu, huX⟩
        · exact Or.inr ⟨hu, huW⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisj_in : Disjoint (inNeighbors D a.1 ∩ X) (inNeighbors D a.1 ∩ W) :=
      hdisj_XW.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard_eq : inDeg D a.1 = (inNeighbors D a.1 ∩ X).card + (inNeighbors D a.1 ∩ W).card := by
      rw [← card_inNeighbors]
      conv_lhs => rw [hsplit]
      exact Finset.card_union_of_disjoint hdisj_in
    have hX_le := hin_X_lt a.1 ha_notX ha_notW
    have hW_le : (inNeighbors D a.1 ∩ W).card ≤ t :=
      (Finset.card_le_card Finset.inter_subset_right).trans hW_card.le
    omega
  have ha_acyc : (∀ c : List V, IsDirCycle D c → d ≤ c.length) → AcyclicOn D (inNeighbors D a.1) := by
    intro hgirth
    rw [acyclicOn_iff_no_dirCycle_in]
    intro c hc hc_in
    -- No vertex of `c` can lie in `W` (since `W` is acyclic and zero arcs go `W → X`).
    have hc_notW : ∀ v ∈ c, v ∉ W := by
      intro v hvc hvW
      by_cases hexX : ∃ x ∈ c, x ∈ X
      · obtain ⟨x, hxc, hxX⟩ := hexX
        have hx_notW : x ∉ W := fun hxW => Finset.disjoint_left.mp hdisj_XW hxX hxW
        obtain ⟨u, huc, y, hyc, huy, huW, hy_notW⟩ :=
          dicycle_exists_arc_crossing_fe hc (P := fun z => z ∈ W) hvc hvW hxc hx_notW
        have hyX : y ∈ X := (Finset.mem_union.mp (ha_in_sub (hc_in y hyc))).resolve_right hy_notW
        exact hori u y huy (hXW y hyX u huW)
      · push Not at hexX
        refine acyclicOn_iff_no_dirCycle_in.mp hW_acyc c hc fun u hu => ?_
        exact (Finset.mem_union.mp (ha_in_sub (hc_in u hu))).resolve_left (hexX u hu)
    have hc_sub_X : c.toFinset ⊆ inNeighbors D a.1 ∩ X := by
      intro u hu
      have huc : u ∈ c := List.mem_toFinset.mp hu
      have hu_in := hc_in u huc
      exact Finset.mem_inter.mpr ⟨hu_in, (Finset.mem_union.mp (ha_in_sub hu_in)).resolve_right (hc_notW u huc)⟩
    have hle := Finset.card_le_card hc_sub_X
    rw [List.toFinset_card_of_nodup hc.choose_spec.1] at hle
    have hd_len := hgirth c hc
    have hX_lt := hin_X_lt a.1 ha_notX ha_notW
    omega
  exact ⟨hX_eq, hsrc_in_W, a.1, ha_notW, ha_notX, ⟨w₁, hw₁W, hw₁a⟩,
    ha_in_sub, ha_inW_pos, hmin_in a.1, ha_in_ub, ha_acyc⟩

/-- **First-Exit Corollary at `d = 3, t = 2`:**
In any `3`-strongly-connected `K_{3,3}`-free orientation with positive out-degrees, if the common
in-neighborhood `X = I(u) ∩ I(v)` of two distinct vertices `u ≠ v` is a feedback vertex set, then
there exists `a ∈ O({u, v}) \ ({u, v} ∪ X)` with `inDeg D a ∈ {3, 4}` and acyclic `I(a)`. -/
theorem three_strong_common_inNbr_first_exit [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D)
    (hstrong : IsKStrong D 3) (hnoK33 : ¬ HasDirBiclique D 3 3)
    (hmin_out : ∀ v : V, 1 ≤ outDeg D v)
    {u v : V} (huv : u ≠ v)
    (hfvs : IsFeedbackVertexSet D (inNeighbors D u ∩ inNeighbors D v)) :
    ∃ a : V, a ≠ u ∧ a ≠ v ∧ a ∉ inNeighbors D u ∩ inNeighbors D v ∧
      (D.adj u a ∨ D.adj v a) ∧
      (inDeg D a = 3 ∨ inDeg D a = 4) ∧
      AcyclicOn D (inNeighbors D a) := by
  have hmin_in : ∀ z : V, 3 ≤ inDeg D z := inDeg_ge_of_isKStrong hstrong
  have hW2 : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  have hXW : ∀ x ∈ inNeighbors D u ∩ inNeighbors D v, ∀ w ∈ ({u, v} : Finset V), D.adj x w := by
    intro x hx w hw
    rcases Finset.mem_inter.mp hx with ⟨hxu, hxv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inNeighbors_iff.mp hxu
    · exact mem_inNeighbors_iff.mp hxv
  obtain ⟨_, _, a, haW, haX, ⟨w, hwW, hwa⟩, _, _, hge3, hle4, hacyc⟩ :=
    common_feedback_first_exit hori (t := 2) (d := 3) (by omega) (by omega)
      hmin_in hnoK33 hmin_out hfvs hW2 hXW
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at haW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwW
  refine ⟨a, haW.1, haW.2, haX, ?_, by omega, hacyc (fun c hc => oriented_dicycle_length_ge_three hori hc)⟩
  rcases hwW with rfl | rfl
  · exact Or.inl hwa
  · exact Or.inr hwa

/-- **No Common-In-Neighborhood Feedback Set in Arc-Dominated Packing Failures:**
In any finite nonempty arc-dominated orientation with `δ⁺ ≥ 4` and `¬ HasDisjointDirCycles D 3`,
the common in-neighborhood `I(u) ∩ I(v)` of any two distinct vertices `u ≠ v` is never a feedback
vertex set. -/
theorem arcDominated_degFour_common_inNbr_not_fvs [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v) (hnu : ¬ HasDisjointDirCycles D 3)
    {u v : V} (huv : u ≠ v) :
    ¬ IsFeedbackVertexSet D (inNeighbors D u ∩ inNeighbors D v) := by
  intro hfvs
  have hstrong : IsKStrong D 3 := arcDominated_degFour_nu_le_two_three_strong hori hdom hdeg hnu
  have hnoK33 : ¬ HasDirBiclique D 3 3 := arcDominated_degFour_nu_le_two_no_K33 hori hdom hdeg hnu
  have hmin1 : ∀ z : V, 1 ≤ outDeg D z := fun z => by have := hdeg z; omega
  obtain ⟨a, _, _, _, _, _, hacyc⟩ :=
    three_strong_common_inNbr_first_exit hori hstrong hnoK33 hmin1 huv hfvs
  obtain ⟨c, hc_ind, hc_in⟩ :=
    arcDominated_inNeighbors_has_induced_dirCycle hdom (exists_inNbr_of_arcDominated hdom hmin1 a)
  exact acyclicOn_iff_no_dirCycle_in.mp hacyc c hc_ind.1 fun z hz => mem_inNeighbors_iff.mpr (hc_in z hz)

/-- Equivalent cycle-survival form of `arcDominated_degFour_common_inNbr_not_fvs`: deleting
`I(u) ∩ I(v)` for any distinct `u ≠ v` leaves a directed cycle. -/
theorem arcDominated_degFour_delete_common_inNbr_has_cycle [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hdeg : ∀ v : V, 4 ≤ outDeg D v) (hnu : ¬ HasDisjointDirCycles D 3)
    {u v : V} (huv : u ≠ v) :
    ∃ c : List V, IsDirCycle D c ∧ ∀ z ∈ c, z ∉ inNeighbors D u ∩ inNeighbors D v := by
  have hnot := arcDominated_degFour_common_inNbr_not_fvs hori hdom hdeg hnu huv
  unfold IsFeedbackVertexSet at hnot
  push Not at hnot
  exact hnot

end FirstExit

/-! ## Section 2: Directed Return-Paths 1-Separator -/

section ReturnPathsSeparator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Directed Return-Paths 1-Separator:**
Let `C : Fin k → List V` be `k` pairwise vertex-disjoint directed cycles in a finite digraph `D`
with `¬ HasDisjointDirCycles D (k + 1)`, `X = ⋃ᵢ Cᵢ`, and `R = V \ X`. For any cycle index
`i₀ : Fin k` and any subset `Q ⊆ (C i₀).toFinset`, there exists a separator `Z ⊆ Q ∪ R` with
`Z.card ≤ 1` hitting every simple directed path in `D` starting in `Q`, staying thereafter in `R`,
and ending in `R ∩ univPreds D Q`. -/
theorem return_paths_separator
    {D : Digraph V} {k : ℕ}
    {C : Fin k → List V}
    (hC_cyc : ∀ i : Fin k, IsDirCycle D (C i))
    (hC_disj : ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j)
    (hno_succ : ¬ HasDisjointDirCycles D (k + 1))
    (i₀ : Fin k) {Q : Finset V} (hQT : Q ⊆ (C i₀).toFinset) :
    let X : Finset V := Finset.univ.biUnion fun i => (C i).toFinset
    let R : Finset V := Finset.univ \ X
    ∃ Z : Finset V, Z ⊆ Q ∪ R ∧ Z.card ≤ 1 ∧
      ∀ p : List V, ∀ hne : p ≠ [],
        p.Nodup → IsDirWalk D p → p.head hne ∈ Q →
        (∀ u ∈ p.tail, u ∈ R) → p.getLast hne ∈ R ∩ univPreds D Q →
        ∃ z ∈ p, z ∈ Z := by
  intro X R
  let D' : Digraph V :=
    { adj := fun u v => D.adj u v ∧ u ∈ Q ∪ R ∧ v ∈ R
      loopless := fun x h => D.loopless x h.1 }
  let B : Finset V := R ∩ univPreds D Q
  have hQ_sub_X : Q ⊆ X := fun v hv =>
    Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, hQT hv⟩
  have hdisj_QR : Disjoint Q R :=
    Finset.disjoint_of_subset_left hQ_sub_X Finset.disjoint_sdiff
  have hD'_tail_R : ∀ {p : List V} (hne : p ≠ []), IsWalk D' p → ∀ u ∈ p.tail, u ∈ R := by
    intro p
    induction p with
    | nil => intro hne; exact (hne rfl).elim
    | cons a t ih =>
      intro _ hw u hu
      cases t with
      | nil => simp at hu
      | cons b rest =>
        rcases List.mem_cons.mp hu with rfl | hrest
        · exact hw.1.2.2
        · exact ih (List.cons_ne_nil b rest) hw.2 u hrest
  -- Show `D'` cannot have every `(Q, B)`-separator of size `≥ 2`, else `directed_menger` gives `k + 1` cycles.
  have hnot_sep2 : ¬ ∀ W : Finset V, IsABSeparator D' Q B W → 2 ≤ W.card := by
    intro hsep2
    obtain ⟨L, hLp, hLd⟩ := directed_menger D' Q B 2 hsep2
    have hL_cyc : ∀ r : Fin 2, IsDirCycle D (L r) ∧ ∀ v ∈ L r, v ∈ Q ∪ R := by
      intro r
      obtain ⟨hne, hnd, hw, hhead, hlast⟩ := hLp r
      have hwD : IsDirWalk D (L r) :=
        isDirWalk_mono (fun _ _ (h : D'.adj _ _) => h.1) ((isDirWalk_iff_isWalk D').mpr hw)
      have hclose : D.adj ((L r).getLast hne) ((L r).head hne) :=
        (mem_univPreds_iff.mp (Finset.mem_inter.mp hlast).2) _ hhead
      refine ⟨⟨hne, hnd, hwD, hclose⟩, fun v hv => ?_⟩
      cases hLr : L r with
      | nil => exact (hne hLr).elim
      | cons a t =>
        rw [hLr] at hv
        rcases List.mem_cons.mp hv with rfl | ht
        · exact Finset.mem_union_left R (by simpa [hLr] using hhead)
        · exact Finset.mem_union_right Q (hD'_tail_R hne hw v (by simp [hLr, ht]))
    have hQR_disj_other : ∀ j : Fin k, j ≠ i₀ → ∀ v : V, v ∈ Q ∪ R → v ∉ C j := by
      intro j hji v hvQR hvj
      rcases Finset.mem_union.mp hvQR with hvQ | hvR
      · exact hC_disj i₀ j hji.symm v (List.mem_toFinset.mp (hQT hvQ)) hvj
      · exact (Finset.mem_sdiff.mp hvR).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr hvj⟩)
    -- Replace `C i₀` by `L 0` and append `L 1` as index `k`.
    let C' : Fin (k + 1) → List V := fun idx =>
      if hlt : idx.1 < k then
        if ⟨idx.1, hlt⟩ = i₀ then L 0 else C ⟨idx.1, hlt⟩
      else L 1
    refine hno_succ ⟨C', ?_, ?_⟩
    · intro idx
      dsimp only [C']
      split_ifs
      · exact (hL_cyc 0).1
      · exact hC_cyc _
      · exact (hL_cyc 1).1
    · intro idx₁ idx₂ hne v hv₁ hv₂
      dsimp only [C'] at hv₁ hv₂
      by_cases h1 : idx₁.1 < k <;> by_cases h2 : idx₂.1 < k
      · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
        by_cases hi1 : (⟨idx₁.1, h1⟩ : Fin k) = i₀ <;> by_cases hi2 : (⟨idx₂.1, h2⟩ : Fin k) = i₀
        · exact hne (Fin.ext (Fin.mk.inj (hi1.trans hi2.symm)))
        · simp only [hi1, hi2, ↓reduceIte] at hv₁ hv₂
          exact hQR_disj_other ⟨idx₂.1, h2⟩ hi2 v ((hL_cyc 0).2 v hv₁) hv₂
        · simp only [hi1, hi2, ↓reduceIte] at hv₁ hv₂
          exact hQR_disj_other ⟨idx₁.1, h1⟩ hi1 v ((hL_cyc 0).2 v hv₂) hv₁
        · simp only [hi1, hi2, ↓reduceIte] at hv₁ hv₂
          have hne' : (⟨idx₁.1, h1⟩ : Fin k) ≠ ⟨idx₂.1, h2⟩ := fun heq =>
            hne (Fin.ext (Fin.mk.inj heq))
          exact hC_disj ⟨idx₁.1, h1⟩ ⟨idx₂.1, h2⟩ hne' v hv₁ hv₂
      · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
        by_cases hi1 : (⟨idx₁.1, h1⟩ : Fin k) = i₀
        · simp only [hi1, ↓reduceIte] at hv₁
          exact hLd 0 1 (by decide) v hv₁ hv₂
        · simp only [hi1, ↓reduceIte] at hv₁
          exact hQR_disj_other ⟨idx₁.1, h1⟩ hi1 v ((hL_cyc 1).2 v hv₂) hv₁
      · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
        by_cases hi2 : (⟨idx₂.1, h2⟩ : Fin k) = i₀
        · simp only [hi2, ↓reduceIte] at hv₂
          exact hLd 1 0 (by decide) v hv₁ hv₂
        · simp only [hi2, ↓reduceIte] at hv₂
          exact hQR_disj_other ⟨idx₂.1, h2⟩ hi2 v ((hL_cyc 1).2 v hv₁) hv₂
      · exact hne (Fin.ext (by omega))
  push Not at hnot_sep2
  obtain ⟨W, hWsep, hWlt⟩ := hnot_sep2
  refine ⟨W ∩ (Q ∪ R), Finset.inter_subset_right,
    (Finset.card_le_card Finset.inter_subset_left).trans (by omega), ?_⟩
  intro p hne hnd hwalk hhead htail hlast
  have hp_in_QR : ∀ u ∈ p, u ∈ Q ∪ R := by
    intro u hu
    cases hp : p with
    | nil => exact (hne hp).elim
    | cons a t =>
      rw [hp] at hu
      rcases List.mem_cons.mp hu with rfl | ht
      · exact Finset.mem_union_left R (by simpa [hp] using hhead)
      · exact Finset.mem_union_right Q (htail u (by simp [hp, ht]))
  have hwalk' : IsWalk D' p := by
    have hgo : ∀ (l : List V), IsDirWalk D l → (∀ u ∈ l, u ∈ Q ∪ R) → (∀ u ∈ l.tail, u ∈ R) →
        IsWalk D' l := by
      intro l
      induction l with
      | nil => intro _ _ _; trivial
      | cons a t ih =>
        intro hw hall htl
        cases t with
        | nil => trivial
        | cons b rest =>
          exact ⟨⟨hw.1, hall a List.mem_cons_self, htl b List.mem_cons_self⟩,
            ih hw.2 (fun u hu => hall u (List.mem_cons_of_mem a hu))
              (fun u hu => htl u (List.mem_cons_of_mem b hu))⟩
    exact hgo p hwalk hp_in_QR htail
  obtain ⟨z, hzp, hzW⟩ := hWsep p ⟨hne, hnd, hwalk', hhead, hlast⟩
  exact ⟨z, hzp, Finset.mem_inter.mpr ⟨hzW, hp_in_QR z hzp⟩⟩

end ReturnPathsSeparator

/-! ## Section 3: Multi-Token DAG Marked-Path Routing & Backward `b`-Marking -/

section DagMarkedPaths

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Multi-Token DAG Marked-Path Routing Theorem:**
In any finite acyclic digraph `D`, given `b` distinct starting vertices `start : Fin b → V`, mark
sets `M i` containing `start i`, and terminal sets `E i` such that every `v ∈ M i \ E i` has at
least `b` out-neighbors inside `M i`, there exist `b` pairwise vertex-disjoint simple directed
paths `P i` such that each `P i` starts at `start i`, stays inside `M i`, and terminates in `E i`. -/
theorem dag_marked_paths
    (D : Digraph V) (hacyc : ∀ c : List V, ¬ IsDirCycle D c)
    {b : ℕ} (start : Fin b → V) (hstart_inj : Function.Injective start)
    (M E : Fin b → Finset V) (hstart_M : ∀ i : Fin b, start i ∈ M i)
    (hstep : ∀ i : Fin b, ∀ v ∈ M i \ E i, b ≤ ((M i).filter fun u => D.adj v u).card) :
    ∃ P : Fin b → List V,
      (∀ i : Fin b, ∃ hne : P i ≠ [],
        (P i).Nodup ∧ IsDirWalk D (P i) ∧ (P i).head hne = start i ∧
        (P i).getLast hne ∈ E i ∧ ∀ v ∈ P i, v ∈ M i) ∧
      (∀ i j : Fin b, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j) := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic (Fintype.card V) D rfl hacyc
  let n := Fintype.card V
  have hinv : ∀ (m : ℕ) (P : Fin b → List V) (hne : ∀ i : Fin b, P i ≠ []),
      (∀ i : Fin b, (P i).Nodup ∧ IsDirWalk D (P i) ∧ (P i).head (hne i) = start i ∧
        ∀ v ∈ P i, v ∈ M i) →
      (∀ i j : Fin b, i ≠ j → ∀ v : V, v ∈ P i → v ∉ P j) →
      (∀ i : Fin b, (P i).getLast (hne i) ∉ E i →
        ∀ j : Fin b, ∀ v ∈ (P j).dropLast, (ord v).1 < (ord ((P i).getLast (hne i))).1) →
      (∑ i : Fin b, if (P i).getLast (hne i) ∈ E i then 0 else n - (ord ((P i).getLast (hne i))).1) = m →
      ∃ P' : Fin b → List V,
        (∀ i : Fin b, ∃ hne' : P' i ≠ [],
          (P' i).Nodup ∧ IsDirWalk D (P' i) ∧ (P' i).head hne' = start i ∧
          (P' i).getLast hne' ∈ E i ∧ ∀ v ∈ P' i, v ∈ M i) ∧
        (∀ i j : Fin b, i ≠ j → ∀ v : V, v ∈ P' i → v ∉ P' j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro P hne hP hdisj hfront hm
      let Active : Finset (Fin b) := Finset.univ.filter fun i => (P i).getLast (hne i) ∉ E i
      by_cases hA : Active.Nonempty
      · -- Advance the unfinished token with earliest topological rank.
        obtain ⟨i₀, hi₀A, hi₀_min⟩ :=
          Finset.exists_min_image Active (fun i => (ord ((P i).getLast (hne i))).1) hA
        let e₀ : V := (P i₀).getLast (hne i₀)
        have he₀_notE : (P i₀).getLast (hne i₀) ∉ E i₀ := (Finset.mem_filter.mp hi₀A).2
        have he₀_M : e₀ ∈ M i₀ := (hP i₀).2.2.2 e₀ (List.getLast_mem (hne i₀))
        have hdeg_b : b ≤ ((M i₀).filter fun u => D.adj e₀ u).card :=
          hstep i₀ e₀ (Finset.mem_sdiff.mpr ⟨he₀_M, he₀_notE⟩)
        let Occ : Finset V := (Finset.univ.erase i₀).image fun j => (P j).getLast (hne j)
        have hOcc_lt : Occ.card < b := by
          have h1 : Occ.card ≤ (Finset.univ.erase i₀).card := Finset.card_image_le
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at h1
          have hb_pos : 0 < b := Fin.pos i₀
          omega
        have havail : (((M i₀).filter fun u => D.adj e₀ u) \ Occ).Nonempty := by
          rw [← Finset.card_pos]
          have h1 := Finset.card_sdiff_add_card_inter ((M i₀).filter fun u => D.adj e₀ u) Occ
          have h2 : (((M i₀).filter fun u => D.adj e₀ u) ∩ Occ).card ≤ Occ.card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨u, hu⟩ := havail
        obtain ⟨hu_filt, hu_notOcc⟩ := Finset.mem_sdiff.mp hu
        obtain ⟨huM, he₀u⟩ := Finset.mem_filter.mp hu_filt
        have hord_lt : (ord ((P i₀).getLast (hne i₀))).1 < (ord u).1 := hord e₀ u he₀u
        have hu_not_any : ∀ j : Fin b, u ∉ P j := by
          intro j huj
          rw [← List.dropLast_append_getLast (hne j), List.mem_append, List.mem_singleton] at huj
          rcases huj with hdrop | hlast
          · have hlt := hfront i₀ he₀_notE j u hdrop
            omega
          · by_cases hji : j = i₀
            · subst hji; exact (Nat.lt_irrefl _ (hlast ▸ hord_lt)).elim
            · exact hu_notOcc (Finset.mem_image.mpr
                ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hlast.symm⟩)
        let P' : Fin b → List V := Function.update P i₀ (P i₀ ++ [u])
        have hne' : ∀ i : Fin b, P' i ≠ [] := fun i => by
          by_cases hi : i = i₀
          · subst hi; simp [P']
          · simp [P', hi, hne i]
        have hlast_i₀ : (P' i₀).getLast (hne' i₀) = u := by
          simp [P']
        have hlast_ne : ∀ i : Fin b, i ≠ i₀ → (P' i).getLast (hne' i) = (P i).getLast (hne i) := by
          intro i hi; simp [P', hi]
        have hP' : ∀ i : Fin b, (P' i).Nodup ∧ IsDirWalk D (P' i) ∧ (P' i).head (hne' i) = start i ∧
            ∀ v ∈ P' i, v ∈ M i := by
          intro i
          by_cases hi : i = i₀
          · subst hi
            have hnd' : (P i ++ [u]).Nodup := by
              rw [List.nodup_append]
              exact ⟨(hP i).1, List.nodup_singleton u, fun a ha b hb hab => by
                rw [List.mem_singleton.mp hb] at hab; exact hu_not_any i (hab ▸ ha)⟩
            have hw' : IsDirWalk D (P i ++ [u]) :=
              isDirWalk_append_arc (hne i) (List.cons_ne_nil u []) (hP i).2.1 trivial
                (by simpa [e₀] using he₀u)
            have hh' : (P' i).head (hne' i) = start i := by
              simp only [P', Function.update_self]
              rw [List.head_append_of_ne_nil (hne i), (hP i).2.2.1]
            refine ⟨by simpa [P'] using hnd', by simpa [P'] using hw', hh', fun v hv => ?_⟩
            simp only [P', Function.update_self, List.mem_append, List.mem_singleton] at hv
            rcases hv with hvP | rfl
            · exact (hP i).2.2.2 v hvP
            · exact huM
          · simp only [P', Function.update_of_ne hi]
            exact hP i
        have hdisj' : ∀ i j : Fin b, i ≠ j → ∀ v : V, v ∈ P' i → v ∉ P' j := by
          intro i j hij v hvi hvj
          by_cases hi : i = i₀
          · subst hi
            have hj : j ≠ i := hij.symm
            simp only [P', Function.update_self, Function.update_of_ne hj, List.mem_append,
              List.mem_singleton] at hvi hvj
            rcases hvi with hvi' | rfl
            · exact hdisj i j hij v hvi' hvj
            · exact hu_not_any j hvj
          · by_cases hj : j = i₀
            · subst hj
              simp only [P', Function.update_self, Function.update_of_ne hi, List.mem_append,
                List.mem_singleton] at hvi hvj
              rcases hvj with hvj' | rfl
              · exact hdisj i j hij v hvi hvj'
              · exact hu_not_any i hvi
            · simp only [P', Function.update_of_ne hi, Function.update_of_ne hj] at hvi hvj
              exact hdisj i j hij v hvi hvj
        have hfront' : ∀ i : Fin b, (P' i).getLast (hne' i) ∉ E i →
            ∀ j : Fin b, ∀ v ∈ (P' j).dropLast, (ord v).1 < (ord ((P' i).getLast (hne' i))).1 := by
          intro i hi_notE j v hv_drop
          by_cases hj : j = i₀
          · subst hj
            have hdrop_eq : (P' j).dropLast = P j := by
              simp [P']
            rw [hdrop_eq, ← List.dropLast_append_getLast (hne j), List.mem_append,
              List.mem_singleton] at hv_drop
            rcases hv_drop with hv_old | rfl
            · by_cases hi : i = j
              · subst hi; rw [hlast_i₀]; have := hfront i he₀_notE i v hv_old; omega
              · rw [hlast_ne i hi] at hi_notE ⊢; exact hfront i hi_notE j v hv_old
            · by_cases hi : i = j
              · subst hi; rw [hlast_i₀]; exact hord_lt
              · rw [hlast_ne i hi] at hi_notE ⊢
                have hiA : i ∈ Active := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_notE⟩
                have hle := hi₀_min i hiA
                have hne_val : (P j).getLast (hne j) ≠ (P i).getLast (hne i) := fun heq =>
                  hdisj j i (Ne.symm hi) _ (List.getLast_mem (hne j)) (heq ▸ List.getLast_mem (hne i))
                have hne_ord : (ord ((P j).getLast (hne j))).1 ≠ (ord ((P i).getLast (hne i))).1 :=
                  fun heq => hne_val (ord.injective (Fin.ext heq))
                omega
          · have hdrop_eq : (P' j).dropLast = (P j).dropLast := by simp [P', hj]
            rw [hdrop_eq] at hv_drop
            by_cases hi : i = i₀
            · subst hi; rw [hlast_i₀]; have := hfront i he₀_notE j v hv_drop; omega
            · rw [hlast_ne i hi] at hi_notE ⊢; exact hfront i hi_notE j v hv_drop
        -- Potential strictly decreases at `i₀` and is unchanged elsewhere.
        have hm' : (∑ i : Fin b, if (P' i).getLast (hne' i) ∈ E i then 0
            else n - (ord ((P' i).getLast (hne' i))).1) < m := by
          rw [← hm]
          refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · intro i _
            by_cases hi : i = i₀
            · subst hi
              rw [hlast_i₀]
              simp only [he₀_notE, ↓reduceIte]
              have hbound : (ord u).1 < n := (ord u).2
              split_ifs
              · exact Nat.zero_le _
              · omega
            · rw [hlast_ne i hi]
          · rw [hlast_i₀]
            simp only [he₀_notE, ↓reduceIte]
            have hbound_e : (ord e₀).1 < n := (ord e₀).2
            have hbound_u : (ord u).1 < n := (ord u).2
            split_ifs
            · exact Nat.sub_pos_of_lt hbound_e
            · exact Nat.sub_lt_sub_left (lt_trans hord_lt hbound_u) hord_lt
        exact ih _ hm' P' hne' hP' hdisj' hfront' rfl
      · -- Every token has reached its terminal set `E i`.
        have hall : ∀ i : Fin b, (P i).getLast (hne i) ∈ E i := by
          intro i
          by_contra hi
          exact hA ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        exact ⟨P, fun i => ⟨hne i, (hP i).1, (hP i).2.1, (hP i).2.2.1, hall i, (hP i).2.2.2⟩, hdisj⟩
  -- Initialize `P₀ i = [start i]`.
  let P₀ : Fin b → List V := fun i => [start i]
  have hne₀ : ∀ i : Fin b, P₀ i ≠ [] := fun _ => List.cons_ne_nil _ _
  refine hinv _ P₀ hne₀ ?_ ?_ ?_ rfl
  · intro i
    refine ⟨List.nodup_singleton _, trivial, rfl, fun v hv => ?_⟩
    rw [List.mem_singleton.mp hv]
    exact hstart_M i
  · intro i j hij v hvi hvj
    simp only [P₀, List.mem_singleton] at hvi hvj
    exact hij (hstart_inj (hvi.symm.trans hvj))
  · intro i _ j v hv
    simp [P₀] at hv

/-- One backward-marking step in `R` for root `p` and threshold `b`: marks vertices `v ∈ R`
sending directly to `p` or having at least `b` out-neighbors in `S`. -/
noncomputable def dagMarkStep (D : Digraph V) (R : Finset V) (b : ℕ) (p : V)
    (S : Finset V) : Finset V :=
  S ∪ R.filter fun v => D.adj v p ∨ b ≤ (S.filter fun u => D.adj v u).card

/-- Backward `b`-marked set `M_p ⊆ R` obtained by iterating `dagMarkStep` to its fixed point. -/
noncomputable def dagMarkedSet (D : Digraph V) (R : Finset V) (b : ℕ) (p : V) : Finset V :=
  (dagMarkStep D R b p)^[R.card] ∅

omit [Fintype V] in
private lemma dagMarkStep_subset (D : Digraph V) (R : Finset V) (b : ℕ) (p : V)
    (S : Finset V) : S ⊆ dagMarkStep D R b p S :=
  Finset.subset_union_left

omit [Fintype V] in
private lemma dagMarkStep_sub_R (D : Digraph V) (R : Finset V) (b : ℕ) (p : V)
    {S : Finset V} (hSR : S ⊆ R) : dagMarkStep D R b p S ⊆ R :=
  Finset.union_subset hSR (Finset.filter_subset _ R)

omit [Fintype V] in
private lemma dagMarkStep_iterate_sub_R (D : Digraph V) (R : Finset V) (b : ℕ) (p : V) (n : ℕ) :
    (dagMarkStep D R b p)^[n] ∅ ⊆ R := by
  induction n with
  | zero => exact Finset.empty_subset R
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact dagMarkStep_sub_R D R b p ih

omit [Fintype V] in
private lemma dagMarkStep_iterate_mono (D : Digraph V) (R : Finset V) (b : ℕ) (p : V)
    {m n : ℕ} (h : m ≤ n) :
    (dagMarkStep D R b p)^[m] ∅ ⊆ (dagMarkStep D R b p)^[n] ∅ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (dagMarkStep_subset D R b p _)

omit [Fintype V] in
/-- Every vertex in `dagMarkedSet D R b p` lies in `R`. -/
lemma dagMarkedSet_subset (D : Digraph V) (R : Finset V) (b : ℕ) (p : V) :
    dagMarkedSet D R b p ⊆ R :=
  dagMarkStep_iterate_sub_R D R b p R.card

omit [Fintype V] in
/-- Every `v ∈ dagMarkedSet D R b p` either sends an arc directly to `p` or has at least `b`
out-neighbors inside `dagMarkedSet D R b p`. -/
lemma dagMarkedSet_mem_spec (D : Digraph V) (R : Finset V) (b : ℕ) (p : V)
    {v : V} (hv : v ∈ dagMarkedSet D R b p) :
    D.adj v p ∨ b ≤ ((dagMarkedSet D R b p).filter fun u => D.adj v u).card := by
  -- Show by induction on `n` that every element of `iter n` satisfies the property in `iter n`.
  suffices h : ∀ n : ℕ, ∀ x ∈ (dagMarkStep D R b p)^[n] ∅,
      D.adj x p ∨ b ≤ (((dagMarkStep D R b p)^[n] ∅).filter fun u => D.adj x u).card from
    h R.card v hv
  intro n
  induction n with
  | zero => intro x hx; simp at hx
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply'] at hx ⊢
    rcases Finset.mem_union.mp hx with hx_old | hx_new
    · rcases ih x hx_old with hxp | hdeg
      · exact Or.inl hxp
      · right
        exact hdeg.trans (Finset.card_le_card
          (Finset.filter_subset_filter _ (dagMarkStep_subset D R b p _)))
    · rcases (Finset.mem_filter.mp hx_new).2 with hxp | hdeg
      · exact Or.inl hxp
      · right
        exact hdeg.trans (Finset.card_le_card
          (Finset.filter_subset_filter _ (dagMarkStep_subset D R b p _)))

omit [Fintype V] in
/-- `dagMarkedSet D R b p` is a fixed point of `dagMarkStep D R b p`. -/
lemma dagMarkedSet_fixed (D : Digraph V) (R : Finset V) (b : ℕ) (p : V) :
    dagMarkStep D R b p (dagMarkedSet D R b p) = dagMarkedSet D R b p := by
  let f := dagMarkStep D R b p
  have hstab : ∃ m ≤ R.card, f (f^[m] ∅) = f^[m] ∅ := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ m ≤ R.card + 1, m ≤ (f^[m] ∅).card := by
      intro m hm
      induction m with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hsub : f^[m] ∅ ⊆ f (f^[m] ∅) := dagMarkStep_subset D R b p _
        have hne : f^[m] ∅ ≠ f (f^[m] ∅) := fun heq => hnone m (by omega) heq.symm
        have hlt : (f^[m] ∅).card < (f (f^[m] ∅)).card := Finset.card_lt_card ⟨hsub, fun h => hne (Finset.Subset.antisymm hsub h)⟩
        rw [Function.iterate_succ_apply']
        have := ih (by omega)
        omega
    have h1 := hgrow (R.card + 1) le_rfl
    have h2 : (f^[R.card + 1] ∅).card ≤ R.card := Finset.card_le_card (dagMarkStep_iterate_sub_R D R b p _)
    omega
  obtain ⟨m, hm, hfix⟩ := hstab
  have hconst : ∀ k : ℕ, f^[m + k] ∅ = f^[m] ∅ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have heq : dagMarkedSet D R b p = f^[m] ∅ := by
    unfold dagMarkedSet
    have hsub : R.card = m + (R.card - m) := by omega
    rw [hsub]
    exact hconst (R.card - m)
  rw [heq]
  exact hfix

/-- **No `b` Distinct Marked Representatives in a Cycle Complement (`ν ≤ k`):**
In a finite digraph `D` with `k` pairwise vertex-disjoint directed cycles `C : Fin k → List V` and
`¬ HasDisjointDirCycles D (k + 1)`, for any cycle `C i₀` and any `b ≥ 2`, no `b` distinct roots
`p : Fin b → V` in `C i₀` possess `b` distinct marked out-neighbors `r : Fin b → V` in `R = V \ ⋃ C`
(`D.adj (p i) (r i)` and `r i ∈ dagMarkedSet D R b (p i)`). -/
theorem no_b_distinct_marked_reps_of_nu
    {D : Digraph V} {k b : ℕ} (hb2 : 2 ≤ b)
    {C : Fin k → List V}
    (hC_cyc : ∀ i : Fin k, IsDirCycle D (C i))
    (hC_disj : ∀ i j : Fin k, i ≠ j → ∀ v : V, v ∈ C i → v ∉ C j)
    (hno_succ : ¬ HasDisjointDirCycles D (k + 1))
    (i₀ : Fin k)
    (p r : Fin b → V)
    (hp_in : ∀ i : Fin b, p i ∈ C i₀)
    (hp_inj : Function.Injective p)
    (hr_inj : Function.Injective r)
    (hpr_adj : ∀ i : Fin b, D.adj (p i) (r i))
    (hr_mark : ∀ i : Fin b,
      r i ∈ dagMarkedSet D (Finset.univ \ Finset.univ.biUnion fun j => (C j).toFinset) b (p i)) :
    False := by
  let X : Finset V := Finset.univ.biUnion fun j => (C j).toFinset
  let R : Finset V := Finset.univ \ X
  -- First, `D.induce R` is acyclic (else `k + 1` disjoint cycles).
  have hR_acyc : ∀ c : List {v : V // v ∈ R}, ¬ IsDirCycle (D.induce R) c := by
    intro c hc
    obtain ⟨hcD, hcR⟩ := lift_dirCycle_from_induce hc
    let C' : Fin (k + 1) → List V := fun idx =>
      if hlt : idx.1 < k then C ⟨idx.1, hlt⟩ else c.map Subtype.val
    refine hno_succ ⟨C', fun idx => ?_, fun idx₁ idx₂ hne v hv₁ hv₂ => ?_⟩
    · dsimp only [C']; split_ifs; exact hC_cyc _; exact hcD
    · dsimp only [C'] at hv₁ hv₂
      by_cases h1 : idx₁.1 < k <;> by_cases h2 : idx₂.1 < k
      · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
        exact hC_disj ⟨idx₁.1, h1⟩ ⟨idx₂.1, h2⟩
          (fun h => hne (Fin.ext (Fin.mk.inj h))) v hv₁ hv₂
      · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
        exact (Finset.mem_sdiff.mp (hcR v hv₂)).2
          (Finset.mem_biUnion.mpr ⟨⟨idx₁.1, h1⟩, Finset.mem_univ _, List.mem_toFinset.mpr hv₁⟩)
      · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
        exact (Finset.mem_sdiff.mp (hcR v hv₁)).2
          (Finset.mem_biUnion.mpr ⟨⟨idx₂.1, h2⟩, Finset.mem_univ _, List.mem_toFinset.mpr hv₂⟩)
      · exact hne (Fin.ext (by omega))
  -- Lift `r`, `M`, `E` into `{v : V // v ∈ R}` and apply `dag_marked_paths`.
  let r' : Fin b → {v : V // v ∈ R} := fun i => ⟨r i, dagMarkedSet_subset D R b (p i) (hr_mark i)⟩
  let M' : Fin b → Finset {v : V // v ∈ R} := fun i =>
    Finset.univ.filter fun v => v.1 ∈ dagMarkedSet D R b (p i)
  let E' : Fin b → Finset {v : V // v ∈ R} := fun i =>
    Finset.univ.filter fun v => D.adj v.1 (p i)
  have hr'_inj : Function.Injective r' := fun i j h => hr_inj (congrArg Subtype.val h)
  have hr'_M : ∀ i : Fin b, r' i ∈ M' i := fun i =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_mark i⟩
  have hstep' : ∀ i : Fin b, ∀ v ∈ M' i \ E' i,
      b ≤ ((M' i).filter fun u => (D.induce R).adj v u).card := by
    intro i v hv
    obtain ⟨hvM, hvE⟩ := Finset.mem_sdiff.mp hv
    have hv_mark : v.1 ∈ dagMarkedSet D R b (p i) := (Finset.mem_filter.mp hvM).2
    have hv_nadj : ¬ D.adj v.1 (p i) := fun h => hvE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hdeg := (dagMarkedSet_mem_spec D R b (p i) hv_mark).resolve_left hv_nadj
    have hcard_eq : ((M' i).filter fun u => (D.induce R).adj v u).card =
        ((dagMarkedSet D R b (p i)).filter fun u => D.adj v.1 u).card := by
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => ?_)
      obtain ⟨huM, hvu⟩ := Finset.mem_filter.mp hu
      exact ⟨⟨u, dagMarkedSet_subset D R b (p i) huM⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huM⟩, hvu⟩, rfl⟩
    rw [hcard_eq]
    exact hdeg
  obtain ⟨P, hP, hPdisj⟩ := dag_marked_paths (D.induce R) hR_acyc r' hr'_inj M' E' hr'_M hstep'
  -- Build two disjoint cycles from tokens `0` and `1` (since `2 ≤ b`), replacing `C i₀` to get `k + 1` cycles!
  have hmk_cyc : ∀ i : Fin b,
      let cyc : List V := p i :: (P i).map Subtype.val
      IsDirCycle D cyc ∧ ∀ v ∈ cyc, v = p i ∨ v ∈ R := by
    intro i
    obtain ⟨hne, hnd, hw, hhead, hlast, _⟩ := hP i
    have hmap_ne : (P i).map Subtype.val ≠ [] := by
      intro h; exact hne (List.map_eq_nil_iff.mp h)
    have hp_not_map : p i ∉ (P i).map Subtype.val := by
      intro hm
      rcases List.mem_map.mp hm with ⟨x, _, hxp⟩
      exact (Finset.mem_sdiff.mp x.2).2
        (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, List.mem_toFinset.mpr (hxp ▸ hp_in i)⟩)
    have hnd_cyc : (p i :: (P i).map Subtype.val).Nodup :=
      List.nodup_cons.mpr ⟨hp_not_map, hnd.map Subtype.val_injective⟩
    have hw_map : IsDirWalk D ((P i).map Subtype.val) := lift_dirWalk_from_induce hw
    have hw_cyc : IsDirWalk D (p i :: (P i).map Subtype.val) := by
      cases hmap : (P i).map Subtype.val with
      | nil => exact (hmap_ne hmap).elim
      | cons a t =>
        have ha : a = r i := by
          have h1 : ((P i).map Subtype.val).head hmap_ne = r i := by
            rw [List.head_map, hhead]
          simpa [hmap] using h1
        exact ⟨ha ▸ hpr_adj i, hmap ▸ hw_map⟩
    have hcl : D.adj ((p i :: (P i).map Subtype.val).getLast (List.cons_ne_nil _ _)) (p i) := by
      rw [List.getLast_cons hmap_ne, List.getLast_map hmap_ne]
      exact (Finset.mem_filter.mp hlast).2
    refine ⟨⟨List.cons_ne_nil _ _, hnd_cyc, hw_cyc, hcl⟩, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hvm
    · exact Or.inl rfl
    · rcases List.mem_map.mp hvm with ⟨x, _, rfl⟩
      exact Or.inr x.2
  let iA : Fin b := ⟨0, by omega⟩
  let iB : Fin b := ⟨1, by omega⟩
  have hiAB : iA ≠ iB := fun h => by simp [iA, iB] at h
  let cycA : List V := p iA :: (P iA).map Subtype.val
  let cycB : List V := p iB :: (P iB).map Subtype.val
  have hAB_disj : ∀ v : V, v ∈ cycA → v ∉ cycB := by
    intro v hvA hvB
    rcases List.mem_cons.mp hvA with rfl | hA'
    · rcases List.mem_cons.mp hvB with heq | hB'
      · exact hiAB (hp_inj heq)
      · rcases List.mem_map.mp hB' with ⟨x, _, hxp⟩
        exact (Finset.mem_sdiff.mp x.2).2
          (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, List.mem_toFinset.mpr (hxp ▸ hp_in iA)⟩)
    · rcases List.mem_map.mp hA' with ⟨x, hxA, rfl⟩
      rcases List.mem_cons.mp hvB with hxp | hB'
      · exact (Finset.mem_sdiff.mp x.2).2
          (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ i₀, List.mem_toFinset.mpr (hxp ▸ hp_in iB)⟩)
      · rcases List.mem_map.mp hB' with ⟨y, hyB, hyx⟩
        exact hPdisj iA iB hiAB x hxA (Subtype.ext hyx ▸ hyB)
  have hcyc_disj_other : ∀ i : Fin b, ∀ j : Fin k, j ≠ i₀ →
      ∀ v : V, v ∈ (p i :: (P i).map Subtype.val) → v ∉ C j := by
    intro i j hji v hv hvj
    rcases (hmk_cyc i).2 v hv with rfl | hvR
    · exact hC_disj i₀ j hji.symm (p i) (hp_in i) hvj
    · exact (Finset.mem_sdiff.mp hvR).2
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, List.mem_toFinset.mpr hvj⟩)
  let C' : Fin (k + 1) → List V := fun idx =>
    if hlt : idx.1 < k then
      if ⟨idx.1, hlt⟩ = i₀ then cycA else C ⟨idx.1, hlt⟩
    else cycB
  refine hno_succ ⟨C', ?_, ?_⟩
  · intro idx
    dsimp only [C']; split_ifs
    · exact (hmk_cyc iA).1
    · exact hC_cyc _
    · exact (hmk_cyc iB).1
  · intro idx₁ idx₂ hne v hv₁ hv₂
    dsimp only [C'] at hv₁ hv₂
    by_cases h1 : idx₁.1 < k <;> by_cases h2 : idx₂.1 < k
    · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
      by_cases hi1 : (⟨idx₁.1, h1⟩ : Fin k) = i₀ <;> by_cases hi2 : (⟨idx₂.1, h2⟩ : Fin k) = i₀
      · exact hne (Fin.ext (Fin.mk.inj (hi1.trans hi2.symm)))
      · simp only [hi1, hi2, ↓reduceIte] at hv₁ hv₂
        exact hcyc_disj_other iA ⟨idx₂.1, h2⟩ hi2 v hv₁ hv₂
      · simp only [hi1, hi2, ↓reduceIte] at hv₁ hv₂
        exact hcyc_disj_other iA ⟨idx₁.1, h1⟩ hi1 v hv₂ hv₁
      · simp only [hi1, hi2, ↓reduceIte] at hv₁ hv₂
        exact hC_disj ⟨idx₁.1, h1⟩ ⟨idx₂.1, h2⟩
          (fun h => hne (Fin.ext (Fin.mk.inj h))) v hv₁ hv₂
    · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
      by_cases hi1 : (⟨idx₁.1, h1⟩ : Fin k) = i₀
      · simp only [hi1, ↓reduceIte] at hv₁; exact hAB_disj v hv₁ hv₂
      · simp only [hi1, ↓reduceIte] at hv₁; exact hcyc_disj_other iB ⟨idx₁.1, h1⟩ hi1 v hv₂ hv₁
    · simp only [h1, h2, ↓reduceDIte] at hv₁ hv₂
      by_cases hi2 : (⟨idx₂.1, h2⟩ : Fin k) = i₀
      · simp only [hi2, ↓reduceIte] at hv₂; exact hAB_disj v hv₂ hv₁
      · simp only [hi2, ↓reduceIte] at hv₂; exact hcyc_disj_other iB ⟨idx₂.1, h2⟩ hi2 v hv₁ hv₂
    · exact hne (Fin.ext (by omega))

end DagMarkedPaths

end DATG.Core.FeedbackEntrances

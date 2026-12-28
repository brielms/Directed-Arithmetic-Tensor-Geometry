/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.MatroidIntersection
import DATG.Core.DirectedTreewidth
import Mathlib.Tactic

/-!
# DATG.Targets.Woodall.ExactK3 — Exact Unweighted Woodall `k = 3` & Planar 3-FAS Theorems

Lean 4.35 formalization of the exact unweighted Woodall `k = 3` and 3-disjoint-FAS theorems from
Astra #117 and Helium B3, built directly on top of `DATG.Core.PlanarDuality`,
`DATG.Core.LucchesiYounger`, `DATG.Core.TotalUnimodularity`, `DATG.Core.MatroidIntersection`,
`DATG.Core.CutFlow`, and `DATG.Core.DirectedTreewidth`:

1. **Section 1 — `Π`-Plane Embeddings, 3-Degenerate Graphs, Partial 3-Trees & Acyclic FVS:**
   - `three_disjoint_fas_of_pi_embedding`: any `Π`-plane embedding yields 3 pairwise edge-disjoint
     feedback arc sets partitioning `A`.
   - `pi_embedding_of_three_degenerate` & `threeDegenerate_three_disjoint_fas`: every digon-free
     orientation (allowing parallel same-direction arcs) of a finite 3-degenerate simple graph
     possesses a `Π`-plane embedding and hence 3 pairwise edge-disjoint FASs.
   - `partialThreeTree_three_disjoint_fas`: corollary via `DirectedTreewidth.isPartialKTree_degenerate`.
   - `acyclic_fvs_prefix_suffix_three_disjoint_fas`, `tauFV_le_two_three_disjoint_fas`, and
     `acyclic_threeFVS_le_two_full_three_disjoint_fas`: Astra #117 §7.2 three-order construction.
2. **Section 2 — Planar 3-FAS & Dual Woodall `k = 3` Corollaries (`DATG.Core.PlanarDuality`):**
   - `orientedToMultiDigraph`, `deleteEdgeSet_planar_submap`, `planar_k33_free`, and
     `triangleFree_planar_three_degenerate` delegated to `DATG.Core.PlanarDuality`.
   - `triangleFree_planar_three_disjoint_fas_and_dual_woodall_k3` &
     `planar_acyclic_threeFVS_three_disjoint_fas`: planar 3-FAS and dual Woodall `k = 3`.
3. **Section 3 — Two-Component Bridge-Peel Woodall `k = 3` Theorem:**
   - Two-laminar TU (`DATG.Core.TotalUnimodularity`), Frank crossing-supermodular base matroid &
     two-base decomposition, two-base rebalancing, signed forest flow routing
     (`DATG.Core.MatroidIntersection`), and bridges / bridge components (`DATG.Core.CutFlow`)
     delegated cleanly to Core.
   - `strong_crossing_orientation_le_two_odd`, `strong_crossing_orientation_le_two_bridge_comps`,
     `twoComponent_bridge_peel_woodall_k3`, and `twoComponent_bridge_peel_weighted_woodall_k3`.
4. **Section 4 — Planar `bc = 0` Induced Acyclic Partition:**
   - `isBridge_dualRes_iff_same_undirComp`, `planar_bc_zero_iff_induced_acyclic_partition`, and
     `planar_induced_acyclic_partition_three_disjoint_fas`.
5. **Section 5 — Matroid Minors & Universal Rank-2 Gluing (`DATG.Core.MatroidIntersection`):**
   - `matroidRestrict`, `matroidContract`, `matroid_combine_bases`, `PerfectPairing`,
     `IsGoodMatroid`, `rank2_universal_gluing_clean`, `exists_two_bases_of_tight`, and
     `rank2_universal_gluing` delegated to `DATG.Core.MatroidIntersection`.
-/

namespace DATG.Targets.Woodall.ExactK3

open scoped BigOperators Classical Matrix
open DATG.Core.CutFlow
open DATG.Core.TotalUnimodularity
open DATG.Core.LucchesiYounger
open DATG.Core.MatroidIntersection
open DATG.Core.DirectedTreewidth
open DATG.Core.PlanarDuality

/-! ## Section 1: `Π`-Plane Embeddings, 3-Degeneracy, Partial 3-Trees & Acyclic FVS -/

section ThreeDisjointFAS

variable {V A : Type*}

/-- A loopless directed multigraph has no directed 2-cycles (no opposite arcs). -/
def NoDigons (D : MultiDigraph V A) : Prop :=
  ∀ a b : A, ¬ (D.src a = D.tgt b ∧ D.tgt a = D.src b)

/-- The underlying simple undirected graph of a loopless directed multigraph. -/
def underlyingSimpleGraph (D : MultiDigraph V A) : SimpleGraph V where
  Adj u v := ∃ a : A, (D.src a = u ∧ D.tgt a = v) ∨ (D.src a = v ∧ D.tgt a = u)
  symm := ⟨fun _ _ ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  loopless := ⟨fun _ ⟨a, h⟩ =>
    h.elim (fun ⟨h1, h2⟩ => D.loopless a (h1.trans h2.symm))
           (fun ⟨h1, h2⟩ => D.loopless a (h1.trans h2.symm))⟩

/-- A finite simple graph `G` is `k`-degenerate if every nonempty vertex subset contains a vertex
with at most `k` neighbors inside that subset. -/
def IsDegenerate [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ k

/-- A simple graph is triangle-free if no three vertices are pairwise adjacent. -/
def TriangleFree (G : SimpleGraph V) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w

/-- A nonempty directed circulation (Eulerian directed sub-multigraph) in `D`. -/
def IsDicycleM [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (C : Finset A) : Prop :=
  C.Nonempty ∧
  ∀ v : V, (C.filter fun a => D.src a = v).card = (C.filter fun a => D.tgt a = v).card

/-- A feedback arc set of a directed multigraph: meets every nonempty directed circulation. -/
def IsFAS [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (F : Finset A) : Prop :=
  ∀ C : Finset A, IsDicycleM D C → (F ∩ C).Nonempty

/-- Existence of three pairwise edge-disjoint feedback arc sets in `D`. -/
def HasThreeDisjointFAS [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) : Prop :=
  ∃ F : Fin 3 → Finset A,
    (∀ i, IsFAS D (F i)) ∧
    Pairwise (fun i j => Disjoint (F i) (F j))

/-- A `Π`-plane embedding of `D`: points in `Π = {z ∈ ℝ³ | z₀ + z₁ + z₂ = 0}` with no coordinate
ties between distinct vertices, such that every arc strictly increases in at least 2 (hence
exactly 2) coordinates. -/
def HasPiEmbedding (D : MultiDigraph V A) : Prop :=
  ∃ z : V → Fin 3 → ℝ,
    (∀ v : V, z v 0 + z v 1 + z v 2 = 0) ∧
    (∀ u v : V, u ≠ v → ∀ i : Fin 3, z u i ≠ z v i) ∧
    (∀ a : A, 2 ≤ (Finset.univ.filter fun i : Fin 3 => z (D.src a) i < z (D.tgt a) i).card)

/-- For any real potential `f : V → ℝ`, the set of arcs not strictly increasing under `f` hits
every nonempty directed circulation. -/
lemma isFAS_of_potential [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (f : V → ℝ) :
    IsFAS D (Finset.univ.filter fun a => f (D.tgt a) ≤ f (D.src a)) := by
  intro C hC
  by_contra hdisj
  have hlt_all : ∀ a ∈ C, f (D.src a) < f (D.tgt a) := by
    intro a ha
    by_contra hle
    push Not at hle
    exact hdisj ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hle⟩, ha⟩⟩
  let S : Finset V := C.image D.tgt
  have hSne : S.Nonempty := hC.1.image D.tgt
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S f hSne
  rcases Finset.mem_image.mp hvS with ⟨a₀, ha₀, rfl⟩
  have hin_pos : 0 < (C.filter fun a => D.tgt a = D.tgt a₀).card :=
    Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
  have hout_pos : 0 < (C.filter fun a => D.src a = D.tgt a₀).card := by
    rw [hC.2 (D.tgt a₀)]; exact hin_pos
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hout_pos
  rcases Finset.mem_filter.mp hb with ⟨hbC, hbsrc⟩
  have hle : f (D.tgt b) ≤ f (D.tgt a₀) :=
    hvmax (D.tgt b) (Finset.mem_image.mpr ⟨b, hbC, rfl⟩)
  have hlt : f (D.src b) < f (D.tgt b) := hlt_all b hbC
  rw [hbsrc] at hlt
  linarith

/-- Three real vertex potentials with no ties across any arc and at least 2 strictly increasing
potentials per arc yield 3 pairwise edge-disjoint feedback arc sets. -/
theorem hasThreeDisjointFAS_of_three_orders
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (o : Fin 3 → V → ℝ)
    (hnotie : ∀ i a, o i (D.src a) ≠ o i (D.tgt a))
    (hvote : ∀ a, 2 ≤ (Finset.univ.filter fun i : Fin 3 => o i (D.src a) < o i (D.tgt a)).card) :
    HasThreeDisjointFAS D := by
  let F : Fin 3 → Finset A := fun i =>
    Finset.univ.filter fun a => o i (D.tgt a) ≤ o i (D.src a)
  refine ⟨F, fun i => isFAS_of_potential D (o i), fun i j hij => ?_⟩
  dsimp only
  rw [Finset.disjoint_left]
  intro a hai haj
  have hi : o i (D.tgt a) ≤ o i (D.src a) := (Finset.mem_filter.mp hai).2
  have hj : o j (D.tgt a) ≤ o j (D.src a) := (Finset.mem_filter.mp haj).2
  have hsub : (Finset.univ.filter fun k : Fin 3 => o k (D.src a) < o k (D.tgt a)) ⊆
      Finset.univ.erase i ∩ Finset.univ.erase j := by
    intro k hk
    have hlt := (Finset.mem_filter.mp hk).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩,
      Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hcard_le : (Finset.univ.erase i ∩ Finset.univ.erase j).card ≤ 1 := by
    have hpair : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
    have hEq : Finset.univ.erase i ∩ Finset.univ.erase j = Finset.univ \ {i, j} := by
      ext k; simp
    rw [hEq, Finset.card_sdiff_of_subset hpair, Finset.card_pair hij]
    simp
  have h2 := hvote a
  have hle := Finset.card_le_card hsub
  have _ := hnotie i a
  omega

/-- **Astra #117 Theorem C (`Π`-Plane Embedding Lemma):**
Every `Π`-plane embedding of `D` produces 3 pairwise edge-disjoint feedback arc sets that in fact
partition `A` (every arc increases in exactly 2 coordinates and decreases in exactly 1). -/
theorem three_disjoint_fas_of_pi_embedding
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (hπ : HasPiEmbedding D) :
    ∃ F : Fin 3 → Finset A,
      (∀ i, IsFAS D (F i)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      (∀ a : A, ∃! i : Fin 3, a ∈ F i) := by
  obtain ⟨z, hsum, hnotie, hvote⟩ := hπ
  let F : Fin 3 → Finset A := fun i =>
    Finset.univ.filter fun a => z (D.tgt a) i < z (D.src a) i
  have hdisj : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro a hai haj
    have hi := (Finset.mem_filter.mp hai).2
    have hj := (Finset.mem_filter.mp haj).2
    have hsub : (Finset.univ.filter fun k : Fin 3 => z (D.src a) k < z (D.tgt a) k) ⊆
        Finset.univ \ {i, j} := by
      intro k hk
      have hlt := (Finset.mem_filter.mp hk).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨by rintro rfl; linarith, by rintro rfl; linarith⟩
    have hcard_le : (Finset.univ \ ({i, j} : Finset (Fin 3))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij]
      simp
    have := Finset.card_le_card hsub
    have := hvote a
    omega
  refine ⟨F, fun i => ?_, hdisj, fun a => ?_⟩
  · have hEq : F i = Finset.univ.filter fun a => z (D.tgt a) i ≤ z (D.src a) i := by
      ext a
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne := hnotie (D.src a) (D.tgt a) (D.loopless a) i
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne.symm⟩
    rw [hEq]
    exact isFAS_of_potential D (fun v => z v i)
  · have hex : ∃ i : Fin 3, a ∈ F i := by
      by_contra hall
      push Not at hall
      have hge : ∀ i : Fin 3, z (D.src a) i ≤ z (D.tgt a) i := fun i => by
        have h := hall i
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h
        exact h
      have hgt : ∀ i : Fin 3, z (D.src a) i < z (D.tgt a) i := fun i =>
        lt_of_le_of_ne (hge i) (hnotie (D.src a) (D.tgt a) (D.loopless a) i)
      have hs := hsum (D.src a)
      have ht := hsum (D.tgt a)
      linarith [hgt 0, hgt 1, hgt 2]
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) hj hi

/-- Helper: pick a real number in an open interval `(l, u)` avoiding a finite forbidden set. -/
private lemma exists_real_in_Ioo_not_mem (l u : ℝ) (hlu : l < u) (bad : Finset ℝ) :
    ∃ x : ℝ, l < x ∧ x < u ∧ x ∉ bad := by
  by_contra hall
  push Not at hall
  let N := bad.card + 1
  let f : Fin N → ℝ := fun k => l + ((k.val + 1 : ℕ) : ℝ) * ((u - l) / ((N + 1 : ℕ) : ℝ))
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hpos : 0 < (u - l) / ((N + 1 : ℕ) : ℝ) := div_pos (by linarith) (by positivity)
    have heq : ((a.val + 1 : ℕ) : ℝ) = ((b.val + 1 : ℕ) : ℝ) := by
      dsimp only [f] at hab
      nlinarith
    have heqN : a.val + 1 = b.val + 1 := by exact_mod_cast heq
    exact Fin.ext (by omega)
  have hf_mem : ∀ k : Fin N, f k ∈ bad := by
    intro k
    have hpos_den : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlo : l < f k := by
      have : 0 < ((k.val + 1 : ℕ) : ℝ) * ((u - l) / ((N + 1 : ℕ) : ℝ)) :=
        mul_pos (by positivity) (div_pos (by linarith) hpos_den)
      dsimp only [f]; linarith
    have hhi : f k < u := by
      have hk : ((k.val + 1 : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k.val + 1 < N + 1 by omega)
      have hdiv : ((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) < 1 := (div_lt_one hpos_den).mpr hk
      have hstep : ((k.val + 1 : ℕ) : ℝ) * ((u - l) / ((N + 1 : ℕ) : ℝ)) < u - l := by
        have := mul_lt_mul_of_pos_right hdiv (show 0 < u - l by linarith)
        have hrew : ((k.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (u - l) =
            ((k.val + 1 : ℕ) : ℝ) * ((u - l) / ((N + 1 : ℕ) : ℝ)) := by ring
        linarith
      dsimp only [f]; linarith
    exact hall (f k) hlo hhi
  have hle : N ≤ bad.card := by
    calc N = (Finset.univ : Finset (Fin N)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ bad.card := Finset.card_le_card fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact hf_mem k
  omega

/-- Small-perturbation lemma inside `Π = {z ∈ ℝ³ | z₀ + z₁ + z₂ = 0}` avoiding finitely many
coordinate levels on all three axes. -/
private lemma exists_pi_perturb (S : Finset V) (z : V → Fin 3 → ℝ)
    (p₀ : Fin 3 → ℝ) (hp₀ : p₀ 0 + p₀ 1 + p₀ 2 = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Fin 3 → ℝ,
      p 0 + p 1 + p 2 = 0 ∧
      (∀ i : Fin 3, |p i - p₀ i| < ε) ∧
      (∀ u ∈ S, ∀ i : Fin 3, p i ≠ z u i) := by
  let bad₀ : Finset ℝ := S.image fun u => z u 0 - p₀ 0
  obtain ⟨t₀, ht₀_lo, ht₀_hi, ht₀_not⟩ := exists_real_in_Ioo_not_mem (-(ε / 2)) (ε / 2) (by linarith) bad₀
  let bad₁ : Finset ℝ :=
    (S.image fun u => z u 1 - p₀ 1) ∪ (S.image fun u => p₀ 2 - t₀ - z u 2)
  obtain ⟨t₁, ht₁_lo, ht₁_hi, ht₁_not⟩ := exists_real_in_Ioo_not_mem (-(ε / 2)) (ε / 2) (by linarith) bad₁
  let p : Fin 3 → ℝ := fun i =>
    if i = 0 then p₀ 0 + t₀
    else if i = 1 then p₀ 1 + t₁
    else p₀ 2 - t₀ - t₁
  have hp0 : p 0 = p₀ 0 + t₀ := by simp [p]
  have hp1 : p 1 = p₀ 1 + t₁ := by simp [p]
  have hp2 : p 2 = p₀ 2 - t₀ - t₁ := by simp [p]
  refine ⟨p, by linarith, fun i => ?_, fun u hu i => ?_⟩
  · fin_cases i
    · rw [Fin.zero_eta, hp0, abs_lt]; constructor <;> linarith
    · rw [Fin.mk_one, hp1, abs_lt]; constructor <;> linarith
    · change |p 2 - p₀ 2| < ε; rw [hp2, abs_lt]; constructor <;> linarith
  · fin_cases i
    · intro heq; apply ht₀_not
      exact Finset.mem_image.mpr ⟨u, hu, by have : p 0 = z u 0 := heq; linarith⟩
    · intro heq; apply ht₁_not
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, hu, by have : p 1 = z u 1 := heq; linarith⟩)
    · intro heq; apply ht₁_not
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, by have : p 2 = z u 2 := heq; linarith⟩)

/-- Helper: count of strictly increasing coordinates is at least 2 when two distinct indices work. -/
private lemma two_le_vote_of_pair {p q : Fin 3 → ℝ} {i j : Fin 3}
    (hij : i ≠ j) (hi : p i < q i) (hj : p j < q j) :
    2 ≤ (Finset.univ.filter fun k : Fin 3 => p k < q k).card := by
  have hsub : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ.filter fun k : Fin 3 => p k < q k := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    rcases hk with rfl | rfl <;> assumption
  calc 2 = ({i, j} : Finset (Fin 3)).card := (Finset.card_pair hij).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Astra #117 §7.1 core insertion lemma: given `a, b, c ∈ Π` with no coordinate ties between `a`
and `b` or between `a` and `c`, there exists `p₀ ∈ Π` strictly beating `a` in ≥ 2 coordinates and
strictly beaten by both `b` and `c` in ≥ 2 coordinates. -/
private lemma pi_insert_one_in_two_out (a b c : Fin 3 → ℝ)
    (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) (hc : c 0 + c 1 + c 2 = 0)
    (hab : ∀ i : Fin 3, a i ≠ b i) (hac : ∀ i : Fin 3, a i ≠ c i) :
    ∃ p₀ : Fin 3 → ℝ,
      p₀ 0 + p₀ 1 + p₀ 2 = 0 ∧
      2 ≤ (Finset.univ.filter fun i : Fin 3 => a i < p₀ i).card ∧
      2 ≤ (Finset.univ.filter fun i : Fin 3 => p₀ i < b i).card ∧
      2 ≤ (Finset.univ.filter fun i : Fin 3 => p₀ i < c i).card := by
  have hex_pos : ∀ x y : Fin 3 → ℝ,
      x 0 + x 1 + x 2 = 0 → y 0 + y 1 + y 2 = 0 → (∀ i, x i ≠ y i) →
      ∃ i : Fin 3, x i < y i := by
    intro x y hx hy hne
    by_contra hall; push Not at hall
    have h0 : y 0 < x 0 := lt_of_le_of_ne (hall 0) (hne 0).symm
    have h1 : y 1 < x 1 := lt_of_le_of_ne (hall 1) (hne 1).symm
    have h2 : y 2 < x 2 := lt_of_le_of_ne (hall 2) (hne 2).symm
    linarith
  have hthird : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧
      ∀ f : Fin 3 → ℝ, f i + f j + f k = f 0 + f 1 + f 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · exact ⟨2, by decide, by decide, fun f => by change f 0 + f 1 + f 2 = f 0 + f 1 + f 2; ring⟩
    · exact ⟨1, by decide, by decide, fun f => by change f 0 + f 2 + f 1 = f 0 + f 1 + f 2; ring⟩
    · exact ⟨2, by decide, by decide, fun f => by change f 1 + f 0 + f 2 = f 0 + f 1 + f 2; ring⟩
    · exact ⟨0, by decide, by decide, fun f => by change f 1 + f 2 + f 0 = f 0 + f 1 + f 2; ring⟩
    · exact ⟨1, by decide, by decide, fun f => by change f 2 + f 0 + f 1 = f 0 + f 1 + f 2; ring⟩
    · exact ⟨0, by decide, by decide, fun f => by change f 2 + f 1 + f 0 = f 0 + f 1 + f 2; ring⟩
  by_cases hcommon : ∃ i : Fin 3, a i < b i ∧ a i < c i
  · -- Common index `i ∈ I ∩ J`: put `p₀ i` strictly between `a i` and `min (b i) (c i)`.
    obtain ⟨i, hib, hic⟩ := hcommon
    let j : Fin 3 := if i = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases i <;> simp [j]
    obtain ⟨k, hki, hkj, hsum_perm⟩ := hthird i j hij
    let vi : ℝ := (a i + min (b i) (c i)) / 2
    have havi : a i < vi := by dsimp only [vi]; linarith [lt_min hib hic]
    have hvib : vi < b i := by dsimp only [vi]; linarith [min_le_left (b i) (c i)]
    have hvic : vi < c i := by dsimp only [vi]; linarith [min_le_right (b i) (c i)]
    let M : ℝ := max (a j) (max (-vi - b k) (-vi - c k)) + 1
    let p₀ : Fin 3 → ℝ := fun r =>
      if r = i then vi else if r = j then M else -vi - M
    have hp₀_i : p₀ i = vi := by simp [p₀]
    have hp₀_j : p₀ j = M := by simp [p₀, hij.symm]
    have hp₀_k : p₀ k = -vi - M := by simp [p₀, hki, hkj]
    refine ⟨p₀, ?_, ?_, ?_, ?_⟩
    · rw [← hsum_perm p₀, hp₀_i, hp₀_j, hp₀_k]; ring
    · exact two_le_vote_of_pair hij (by linarith)
        (by rw [hp₀_j]; dsimp only [M]; linarith [le_max_left (a j) (max (-vi - b k) (-vi - c k))])
    · exact two_le_vote_of_pair hki.symm (by linarith)
        (by rw [hp₀_k]; dsimp only [M]; linarith [le_max_right (a j) (max (-vi - b k) (-vi - c k)),
          le_max_left (-vi - b k) (-vi - c k)])
    · exact two_le_vote_of_pair hki.symm (by linarith)
        (by rw [hp₀_k]; dsimp only [M]; linarith [le_max_right (a j) (max (-vi - b k) (-vi - c k)),
          le_max_right (-vi - b k) (-vi - c k)])
  · -- Disjoint sets `I, J`: pick `i ∈ I`, `j ∈ J`, and `k` the remaining coordinate.
    push Not at hcommon
    obtain ⟨i, hib⟩ := hex_pos a b ha hb hab
    obtain ⟨j, hjc⟩ := hex_pos a c ha hc hac
    have hci : c i < a i := lt_of_le_of_ne (hcommon i hib) (hac i).symm
    have hbj : b j < a j := by
      by_contra h; push Not at h
      exact not_lt_of_ge (hcommon j (lt_of_le_of_ne h (hab j))) hjc
    have hij : i ≠ j := by rintro rfl; linarith
    obtain ⟨k, hki, hkj, hsum_perm⟩ := hthird i j hij
    let δ : ℝ := min (min (b i - a i) (c j - a j)) (min (a j - b j) (a i - c i)) / 2
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      have h1 : 0 < min (b i - a i) (c j - a j) := lt_min (by linarith) (by linarith)
      have h2 : 0 < min (a j - b j) (a i - c i) := lt_min (by linarith) (by linarith)
      linarith [lt_min h1 h2]
    have hδ1 : δ < b i - a i := by
      dsimp only [δ]; linarith [min_le_left (min (b i - a i) (c j - a j)) (min (a j - b j) (a i - c i)),
        min_le_left (b i - a i) (c j - a j)]
    have hδ2 : δ < c j - a j := by
      dsimp only [δ]; linarith [min_le_left (min (b i - a i) (c j - a j)) (min (a j - b j) (a i - c i)),
        min_le_right (b i - a i) (c j - a j)]
    have hδ3 : δ < a j - b j := by
      dsimp only [δ]; linarith [min_le_right (min (b i - a i) (c j - a j)) (min (a j - b j) (a i - c i)),
        min_le_left (a j - b j) (a i - c i)]
    have hδ4 : δ < a i - c i := by
      dsimp only [δ]; linarith [min_le_right (min (b i - a i) (c j - a j)) (min (a j - b j) (a i - c i)),
        min_le_right (a j - b j) (a i - c i)]
    let p₀ : Fin 3 → ℝ := fun r =>
      if r = i then b i - δ else if r = j then c j - δ else -(b i - δ) - (c j - δ)
    have hp₀_i : p₀ i = b i - δ := by simp [p₀]
    have hp₀_j : p₀ j = c j - δ := by simp [p₀, hij.symm]
    have hp₀_k : p₀ k = -(b i - δ) - (c j - δ) := by simp [p₀, hki, hkj]
    have hbk : b i + b j + b k = 0 := by rw [hsum_perm b, hb]
    have hck : c i + c j + c k = 0 := by rw [hsum_perm c, hc]
    refine ⟨p₀, ?_, ?_, ?_, ?_⟩
    · rw [← hsum_perm p₀, hp₀_i, hp₀_j, hp₀_k]; ring
    · exact two_le_vote_of_pair hij (by linarith) (by linarith)
    · exact two_le_vote_of_pair hki.symm (by linarith) (by linarith)
    · exact two_le_vote_of_pair hkj.symm (by linarith) (by linarith)

/-- Given a strict `Π`-embedding candidate `p₀` for a vertex `v` relative to `N_in, N_out ⊆ S'`,
perturb `p₀` inside `Π` to keep all strict majorities while avoiding all coordinate levels of `S'`. -/
private lemma exists_pi_perturb_for_vertex (S' Nin Nout : Finset V) (z : V → Fin 3 → ℝ)
    (p₀ : Fin 3 → ℝ) (hp₀ : p₀ 0 + p₀ 1 + p₀ 2 = 0)
    (hin : ∀ u ∈ Nin, 2 ≤ (Finset.univ.filter fun i : Fin 3 => z u i < p₀ i).card)
    (hout : ∀ w ∈ Nout, 2 ≤ (Finset.univ.filter fun i : Fin 3 => p₀ i < z w i).card) :
    ∃ p : Fin 3 → ℝ,
      p 0 + p 1 + p 2 = 0 ∧
      (∀ u ∈ S', ∀ i : Fin 3, p i ≠ z u i) ∧
      (∀ u ∈ Nin, 2 ≤ (Finset.univ.filter fun i : Fin 3 => z u i < p i).card) ∧
      (∀ w ∈ Nout, 2 ≤ (Finset.univ.filter fun i : Fin 3 => p i < z w i).card) := by
  let gaps : Finset ℝ :=
    ((Nin ∪ Nout).biUnion fun u => Finset.univ.image fun i : Fin 3 => |p₀ i - z u i|).filter
      fun g => 0 < g
  let ε : ℝ := if h : gaps.Nonempty then gaps.min' h else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with h
    · exact (Finset.mem_filter.mp (Finset.min'_mem gaps h)).2
    · norm_num
  have hε_le : ∀ u ∈ Nin ∪ Nout, ∀ i : Fin 3, p₀ i ≠ z u i → ε ≤ |p₀ i - z u i| := by
    intro u hu i hne
    have hmem : |p₀ i - z u i| ∈ gaps :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
    dsimp only [ε]; simp only [show gaps.Nonempty from ⟨_, hmem⟩, dite_true]
    exact Finset.min'_le gaps _ hmem
  obtain ⟨p, hpsum, hdist, hnotie⟩ := exists_pi_perturb S' z p₀ hp₀ ε hε_pos
  refine ⟨p, hpsum, hnotie, fun u hu => ?_, fun w hw => ?_⟩
  · refine (hin u hu).trans (Finset.card_le_card fun i hi => ?_)
    have hlt : z u i < p₀ i := (Finset.mem_filter.mp hi).2
    have hgap : ε ≤ p₀ i - z u i := by
      have := hε_le u (Finset.mem_union_left _ hu) i (ne_of_gt hlt)
      rwa [abs_of_pos (by linarith)] at this
    have hd : |p i - p₀ i| < ε := hdist i
    rw [abs_lt] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩
  · refine (hout w hw).trans (Finset.card_le_card fun i hi => ?_)
    have hlt : p₀ i < z w i := (Finset.mem_filter.mp hi).2
    have hgap : ε ≤ z w i - p₀ i := by
      have := hε_le w (Finset.mem_union_right _ hw) i (ne_of_lt hlt)
      rw [abs_of_neg (by linarith)] at this; linarith
    have hd : |p i - p₀ i| < ε := hdist i
    rw [abs_lt] at hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith⟩

/-- **Astra #117 Theorem C (`Π`-Embedding of 3-Degenerate Orientations):**
Every digon-free orientation (allowing parallel same-direction arcs) of a finite 3-degenerate
simple graph admits a `Π`-plane embedding. -/
theorem pi_embedding_of_three_degenerate [Fintype V] [DecidableEq V]
    (D : MultiDigraph V A) (hnd : NoDigons D)
    (hdeg : IsDegenerate (underlyingSimpleGraph D) 3) :
    HasPiEmbedding D := by
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ z : V → Fin 3 → ℝ,
        (∀ v ∈ S, z v 0 + z v 1 + z v 2 = 0) ∧
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ i : Fin 3, z u i ≠ z v i) ∧
        (∀ a : A, D.src a ∈ S → D.tgt a ∈ S →
          2 ≤ (Finset.univ.filter fun i : Fin 3 => z (D.src a) i < z (D.tgt a) i).card) by
    obtain ⟨z, hs, hnt, hv⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨z, fun v => hs v (Finset.mem_univ v),
      fun u v hne i => hnt u (Finset.mem_univ u) v (Finset.mem_univ v) hne i,
      fun a => hv a (Finset.mem_univ _) (Finset.mem_univ _)⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    subst hemp
    exact ⟨fun _ _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ m ih =>
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvdeg⟩ := hdeg S hSne
    let S' : Finset V := S.erase v
    have hcard' : S'.card = m := by rw [Finset.card_erase_of_mem hvS, hS]; rfl
    obtain ⟨z, hsum, hnotie, hvote⟩ := ih S' hcard'
    let Nin : Finset V := S'.filter fun u => ∃ a : A, D.src a = u ∧ D.tgt a = v
    let Nout : Finset V := S'.filter fun w => ∃ a : A, D.src a = v ∧ D.tgt a = w
    have hNin_disj : Disjoint Nin Nout := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rcases (Finset.mem_filter.mp hu1).2 with ⟨a, ha1, ha2⟩
      rcases (Finset.mem_filter.mp hu2).2 with ⟨b, hb1, hb2⟩
      exact hnd a b ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩
    have hNsub : Nin ∪ Nout ⊆ S.filter ((underlyingSimpleGraph D).Adj v) := by
      intro u hu
      rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_filter.mp h1 with ⟨huS', a, ha1, ha2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase huS', a, Or.inr ⟨ha1, ha2⟩⟩
      · rcases Finset.mem_filter.mp h2 with ⟨huS', a, ha1, ha2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase huS', a, Or.inl ⟨ha1, ha2⟩⟩
    have hNcard : Nin.card + Nout.card ≤ 3 := by
      calc Nin.card + Nout.card = (Nin ∪ Nout).card := (Finset.card_union_of_disjoint hNin_disj).symm
        _ ≤ (S.filter ((underlyingSimpleGraph D).Adj v)).card := Finset.card_le_card hNsub
        _ ≤ 3 := hvdeg
    -- Find `p₀ ∈ Π` satisfying all strict majority constraints for `Nin` and `Nout`.
    have hp₀_ex : ∃ p₀ : Fin 3 → ℝ,
        p₀ 0 + p₀ 1 + p₀ 2 = 0 ∧
        (∀ u ∈ Nin, 2 ≤ (Finset.univ.filter fun i : Fin 3 => z u i < p₀ i).card) ∧
        (∀ w ∈ Nout, 2 ≤ (Finset.univ.filter fun i : Fin 3 => p₀ i < z w i).card) := by
      by_cases hin0 : Nin = ∅
      · -- Pure source (or isolated): pick `(-B, -B, 2B)` for sufficiently large `B`.
        let vals : Finset ℝ := Nout.biUnion fun w => Finset.univ.image fun i : Fin 3 => |z w i|
        let B : ℝ := (if h : vals.Nonempty then vals.max' h else 0) + 1
        let p₀ : Fin 3 → ℝ := fun i => if i = 2 then 2 * B else -B
        refine ⟨p₀, by simp [p₀]; ring, fun u hu => (hin0 ▸ hu |> Finset.notMem_empty _).elim,
          fun w hw => ?_⟩
        have hlt_coord : ∀ i : Fin 3, i ≠ 2 → p₀ i < z w i := by
          intro i hi
          have hmem : |z w i| ∈ vals := Finset.mem_biUnion.mpr ⟨w, hw,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
          have hle : |z w i| ≤ vals.max' ⟨_, hmem⟩ := Finset.le_max' vals _ hmem
          have hB : |z w i| + 1 ≤ B := by
            dsimp only [B]; simp only [show vals.Nonempty from ⟨_, hmem⟩, dite_true]; linarith
          have hlo := neg_abs_le (z w i)
          simp only [p₀, hi, ite_false]; linarith
        exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 1)
          (hlt_coord 0 (by decide)) (hlt_coord 1 (by decide))
      · by_cases hout0 : Nout = ∅
        · -- Pure sink: pick `(B, B, -2B)` for sufficiently large `B`.
          let vals : Finset ℝ := Nin.biUnion fun u => Finset.univ.image fun i : Fin 3 => |z u i|
          let B : ℝ := (if h : vals.Nonempty then vals.max' h else 0) + 1
          let p₀ : Fin 3 → ℝ := fun i => if i = 2 then -2 * B else B
          refine ⟨p₀, by simp [p₀]; ring, fun u hu => ?_,
            fun w hw => (hout0 ▸ hw |> Finset.notMem_empty _).elim⟩
          have hlt_coord : ∀ i : Fin 3, i ≠ 2 → z u i < p₀ i := by
            intro i hi
            have hmem : |z u i| ∈ vals := Finset.mem_biUnion.mpr ⟨u, hu,
              Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
            have hle : |z u i| ≤ vals.max' ⟨_, hmem⟩ := Finset.le_max' vals _ hmem
            have hB : |z u i| + 1 ≤ B := by
              dsimp only [B]; simp only [show vals.Nonempty from ⟨_, hmem⟩, dite_true]; linarith
            have hhi := le_abs_self (z u i)
            simp only [p₀, hi, ite_false]; linarith
          exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 1)
            (hlt_coord 0 (by decide)) (hlt_coord 1 (by decide))
        · -- Mixed star: either `|Nin| = 1, |Nout| ≤ 2` or `|Nout| = 1, |Nin| = 2`.
          have hNin_pos : 1 ≤ Nin.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hin0)
          have hNout_pos : 1 ≤ Nout.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hout0)
          by_cases hin1 : Nin.card = 1
          · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hin1
            have ha_mem : a ∈ Nin := by rw [ha_eq]; simp
            have haS' : a ∈ S' := (Finset.mem_filter.mp ha_mem).1
            have hNout_le2 : Nout.card ≤ 2 := by omega
            have hbc_ex : ∃ b c : V, b ∈ Nout ∧ c ∈ Nout ∧ ∀ w ∈ Nout, w = b ∨ w = c := by
              have hne : Nout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hout0
              obtain ⟨b, hb⟩ := hne
              by_cases hc_ex : (Nout.erase b).Nonempty
              · obtain ⟨c, hc⟩ := hc_ex
                refine ⟨b, c, hb, Finset.mem_of_mem_erase hc, fun w hw => ?_⟩
                by_contra hnot; push Not at hnot
                have hsub : ({b, c, w} : Finset V) ⊆ Nout := by
                  intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
                  · exact hb
                  · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                    · exact Finset.mem_of_mem_erase hc
                    · rwa [Finset.mem_singleton.mp hx2]
                have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
                have hcard3 : ({b, c, w} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hbc, hnot.1.symm⟩), Finset.card_pair hnot.2.symm]
                have := Finset.card_le_card hsub; omega
              · rw [Finset.not_nonempty_iff_eq_empty] at hc_ex
                refine ⟨b, b, hb, hb, fun w hw => Or.inl ?_⟩
                by_contra hwb
                exact Finset.notMem_empty w (hc_ex ▸ Finset.mem_erase.mpr ⟨hwb, hw⟩)
            obtain ⟨b, c, hb_mem, hc_mem, hcover⟩ := hbc_ex
            have hbS' : b ∈ S' := (Finset.mem_filter.mp hb_mem).1
            have hcS' : c ∈ S' := (Finset.mem_filter.mp hc_mem).1
            have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hNin_disj ha_mem (h ▸ hb_mem)
            have hac_ne : a ≠ c := fun h => Finset.disjoint_left.mp hNin_disj ha_mem (h ▸ hc_mem)
            obtain ⟨p₀, hp0s, hpa, hpb, hpc⟩ :=
              pi_insert_one_in_two_out (z a) (z b) (z c) (hsum a haS') (hsum b hbS') (hsum c hcS')
                (hnotie a haS' b hbS' hab_ne) (hnotie a haS' c hcS' hac_ne)
            refine ⟨p₀, hp0s, fun u hu => ?_, fun w hw => ?_⟩
            · rw [ha_eq, Finset.mem_singleton] at hu; rwa [hu]
            · rcases hcover w hw with rfl | rfl <;> assumption
          · -- `|Nin| = 2`, `|Nout| = 1`: negate all three points and negate `p₀`!
            have hout1 : Nout.card = 1 := by omega
            have hin2 : Nin.card = 2 := by omega
            obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hout1
            obtain ⟨b, c, hbc, hNin_eq⟩ := Finset.card_eq_two.mp hin2
            have ha_mem : a ∈ Nout := by rw [ha_eq]; simp
            have hb_mem : b ∈ Nin := by rw [hNin_eq]; simp
            have hc_mem : c ∈ Nin := by rw [hNin_eq]; simp
            have haS' : a ∈ S' := (Finset.mem_filter.mp ha_mem).1
            have hbS' : b ∈ S' := (Finset.mem_filter.mp hb_mem).1
            have hcS' : c ∈ S' := (Finset.mem_filter.mp hc_mem).1
            have hab_ne : a ≠ b := fun h => Finset.disjoint_left.mp hNin_disj hb_mem (h ▸ ha_mem)
            have hac_ne : a ≠ c := fun h => Finset.disjoint_left.mp hNin_disj hc_mem (h ▸ ha_mem)
            obtain ⟨q₀, hq0s, hqa, hqb, hqc⟩ :=
              pi_insert_one_in_two_out (fun i => -z a i) (fun i => -z b i) (fun i => -z c i)
                (by linarith [hsum a haS']) (by linarith [hsum b hbS']) (by linarith [hsum c hcS'])
                (fun i h => hnotie a haS' b hbS' hab_ne i (by linarith))
                (fun i h => hnotie a haS' c hcS' hac_ne i (by linarith))
            let p₀ : Fin 3 → ℝ := fun i => -q₀ i
            have hflip : ∀ x : Fin 3 → ℝ,
                (Finset.univ.filter fun i : Fin 3 => x i < p₀ i) =
                (Finset.univ.filter fun i : Fin 3 => q₀ i < -x i) := fun x => by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₀]; constructor <;> intro h <;> linarith
            have hflip2 : ∀ x : Fin 3 → ℝ,
                (Finset.univ.filter fun i : Fin 3 => p₀ i < x i) =
                (Finset.univ.filter fun i : Fin 3 => -x i < q₀ i) := fun x => by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₀]; constructor <;> intro h <;> linarith
            refine ⟨p₀, by dsimp only [p₀]; linarith, fun u hu => ?_, fun w hw => ?_⟩
            · rw [hNin_eq, Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · rw [hflip]; exact hqb
              · rw [hflip]; exact hqc
            · rw [ha_eq, Finset.mem_singleton] at hw
              rw [hw, hflip2]; exact hqa
    obtain ⟨p₀, hp₀s, hp₀_in, hp₀_out⟩ := hp₀_ex
    obtain ⟨p, hpsum, hnotie_p, hpin, hpout⟩ :=
      exists_pi_perturb_for_vertex S' Nin Nout z p₀ hp₀s hp₀_in hp₀_out
    refine ⟨Function.update z v p, ?_, ?_, ?_⟩
    · intro u hu
      by_cases huv : u = v
      · subst huv; simpa only [Function.update_self] using hpsum
      · simp only [Function.update_of_ne huv]
        exact hsum u (Finset.mem_erase.mpr ⟨huv, hu⟩)
    · intro u hu w hw huw i
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := huw.symm
        simp only [Function.update_self, Function.update_of_ne hwv]
        exact hnotie_p w (Finset.mem_erase.mpr ⟨hwv, hw⟩) i
      · by_cases hwv : w = v
        · subst hwv
          simp only [Function.update_self, Function.update_of_ne huv]
          exact (hnotie_p u (Finset.mem_erase.mpr ⟨huv, hu⟩) i).symm
        · simp only [Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hnotie u (Finset.mem_erase.mpr ⟨huv, hu⟩) w (Finset.mem_erase.mpr ⟨hwv, hw⟩) huw i
    · intro a hsa hta
      by_cases hs : D.src a = v
      · have ht : D.tgt a ≠ v := fun h => D.loopless a (hs.trans h.symm)
        have hmem : D.tgt a ∈ Nout :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht, hta⟩, a, hs, rfl⟩
        simpa only [hs, Function.update_self, Function.update_of_ne ht] using hpout (D.tgt a) hmem
      · by_cases ht : D.tgt a = v
        · have hmem : D.src a ∈ Nin :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hs, hsa⟩, a, rfl, ht⟩
          simpa only [ht, Function.update_self, Function.update_of_ne hs] using hpin (D.src a) hmem
        · simp only [Function.update_of_ne hs, Function.update_of_ne ht]
          exact hvote a (Finset.mem_erase.mpr ⟨hs, hsa⟩) (Finset.mem_erase.mpr ⟨ht, hta⟩)

/-- **Astra #117 Theorem C (3-Degenerate Orientations):**
Every digon-free orientation (allowing parallel same-direction arcs) of a finite 3-degenerate
simple graph has 3 pairwise edge-disjoint feedback arc sets (in fact arising from a `Π`-plane
embedding and partitioning `A`). -/
theorem threeDegenerate_three_disjoint_fas [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (hnd : NoDigons D)
    (hdeg : IsDegenerate (underlyingSimpleGraph D) 3) :
    HasThreeDisjointFAS D := by
  obtain ⟨F, hF, hdisj, _⟩ := three_disjoint_fas_of_pi_embedding D
    (pi_embedding_of_three_degenerate D hnd hdeg)
  exact ⟨F, hF, hdisj⟩

/-- **Partial 3-Tree Corollary (via `DATG.Core.DirectedTreewidth`):**
Every digon-free orientation (allowing parallel same-direction arcs) of a partial 3-tree has 3
pairwise edge-disjoint feedback arc sets. -/
theorem partialThreeTree_three_disjoint_fas [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (hnd : NoDigons D)
    (hp3 : IsPartialKTree (underlyingSimpleGraph D) 3) :
    HasThreeDisjointFAS D :=
  threeDegenerate_three_disjoint_fas D hnd (fun S hS => isPartialKTree_degenerate hp3 S hS)

/-! ### Astra #117 §7.2: Acyclic Feedback Vertex Sets & Prefix/Suffix Criterion -/

/-- A subset `S ⊆ V` induces an acyclic sub-multigraph of `D` if it admits a strict topological
ordering on `S`. -/
def IsAcyclicSet (D : MultiDigraph V A) (S : Finset V) : Prop :=
  ∃ o : V → ℝ, ∀ a : A, D.src a ∈ S → D.tgt a ∈ S → o (D.src a) < o (D.tgt a)

/-- Every finite loopless directed multigraph with no directed circulations on `S` admits a strict
topological ordering on `S` (in particular, `IsAcyclicSet` follows from hitting all cycles). -/
lemma isAcyclicSet_of_no_dicycle [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (S : Finset V)
    (hno : ∀ C : Finset A, IsDicycleM D C → ∃ a ∈ C, D.src a ∉ S ∨ D.tgt a ∉ S) :
    IsAcyclicSet D S := by
  suffices h : ∀ (n : ℕ) (T : Finset V), T ⊆ S → T.card = n →
      ∃ o : V → ℝ, ∀ a : A, D.src a ∈ T → D.tgt a ∈ T → o (D.src a) < o (D.tgt a) by
    exact h S.card S (Finset.Subset.refl S) rfl
  intro n
  induction n with
  | zero =>
    intro T _ hT
    have hemp : T = ∅ := Finset.card_eq_zero.mp hT
    subst hemp
    exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ m ih =>
    intro T hTS hT
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    -- `T` must contain a source (a vertex with no incoming arc from inside `T`).
    have hsrc_ex : ∃ v ∈ T, ∀ a : A, D.src a ∈ T → D.tgt a ≠ v := by
      by_contra hall; push Not at hall
      let pred : V → V := fun v =>
        if hv : v ∈ T then D.src (hall v hv).choose else v
      have hpred_mem : ∀ v ∈ T, pred v ∈ T := fun v hv => by
        simp only [pred, hv, dite_true]; exact (hall v hv).choose_spec.1
      obtain ⟨v₀, hv₀⟩ := hTne
      let seq : ℕ → V := fun k => Nat.rec v₀ (fun _ u => pred u) k
      have hseq_mem : ∀ k, seq k ∈ T := fun k => by
        induction k with
        | zero => exact hv₀
        | succ k ihk => exact hpred_mem (seq k) ihk
      have hrep : ∃ j : ℕ, ∃ i < j, seq i = seq j := by
        obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
        by_cases hlt : i < j
        · exact ⟨j, i, hlt, heq⟩
        · exact ⟨i, j, by omega, heq.symm⟩
      let j₀ := @Nat.find (fun n => ∃ i < n, seq i = seq n) (Classical.decPred _) hrep
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := @Nat.find_spec (fun n => ∃ i < n, seq i = seq n) (Classical.decPred _) hrep
      have hnodup : ∀ a b : ℕ, i₀ ≤ a → a < j₀ → i₀ ≤ b → b < j₀ → seq a = seq b → a = b := by
        intro a b ha1 ha2 hb1 hb2 hab
        by_contra hne
        by_cases hlt : a < b
        · exact @Nat.find_min (fun n => ∃ i < n, seq i = seq n) (Classical.decPred _) hrep b hb2 ⟨a, hlt, hab⟩
        · exact @Nat.find_min (fun n => ∃ i < n, seq i = seq n) (Classical.decPred _) hrep a ha2 ⟨b, by omega, hab.symm⟩
      let arcAt : ℕ → A := fun k => (hall (seq k) (hseq_mem k)).choose
      have harc_src : ∀ k, D.src (arcAt k) = seq (k + 1) := fun k => by
        simp only [seq, pred, hseq_mem k, dite_true, arcAt]
      have harc_tgt : ∀ k, D.tgt (arcAt k) = seq k := fun k =>
        (hall (seq k) (hseq_mem k)).choose_spec.2
      let idxs : Finset ℕ := Finset.Ico i₀ j₀
      let C : Finset A := idxs.image arcAt
      have hC_sub : ∀ a ∈ C, D.src a ∈ S ∧ D.tgt a ∈ S := by
        intro a ha; rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
        exact ⟨hTS (harc_src k ▸ hseq_mem (k + 1)), hTS (harc_tgt k ▸ hseq_mem k)⟩
      have hC_ne : C.Nonempty := ⟨arcAt i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_Ico.mpr ⟨le_rfl, hi₀_lt⟩, rfl⟩⟩
      have hsrc_inj : Set.InjOn (fun k => D.src (arcAt k)) (idxs : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
        rw [harc_src a, harc_src b] at hab
        by_cases ha' : a + 1 = j₀
        · by_cases hb' : b + 1 = j₀
          · omega
          · rw [ha'] at hab
            have : i₀ = b + 1 := hnodup i₀ (b + 1) le_rfl hi₀_lt (by omega) (by omega)
              (hi₀_eq.trans hab)
            omega
        · by_cases hb' : b + 1 = j₀
          · have : a + 1 = i₀ := hnodup (a + 1) i₀ (by omega) (by omega) le_rfl hi₀_lt
              (hab.trans (hb' ▸ hi₀_eq.symm))
            omega
          · have := hnodup (a + 1) (b + 1) (by omega) (by omega) (by omega) (by omega) hab
            omega
      have htgt_inj : Set.InjOn (fun k => D.tgt (arcAt k)) (idxs : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
        rw [harc_tgt a, harc_tgt b] at hab
        exact hnodup a b ha.1 ha.2 hb.1 hb.2 hab
      have hbal : ∀ v : V, (C.filter fun a => D.src a = v).card =
          (C.filter fun a => D.tgt a = v).card := by
        intro v
        have hsrc_iff : (∃ k ∈ idxs, D.src (arcAt k) = v) ↔ (∃ k ∈ idxs, D.tgt (arcAt k) = v) := by
          constructor
          · rintro ⟨k, hk, rfl⟩
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            rw [harc_src k]
            by_cases hlast : k + 1 = j₀
            · exact ⟨i₀, Finset.mem_Ico.mpr ⟨le_rfl, hi₀_lt⟩, by rw [harc_tgt, hlast, ← hi₀_eq]⟩
            · exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, harc_tgt (k + 1)⟩
          · rintro ⟨k, hk, rfl⟩
            rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
            rw [harc_tgt k]
            by_cases hfirst : k = i₀
            · exact ⟨j₀ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
                rw [harc_src, Nat.sub_add_cancel (by omega : 1 ≤ j₀), hfirst, hi₀_eq]⟩
            · exact ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
                rw [harc_src, Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
        have hcard_s : (C.filter fun a => D.src a = v).card =
            if ∃ k ∈ idxs, D.src (arcAt k) = v then 1 else 0 := by
          by_cases hex : ∃ k ∈ idxs, D.src (arcAt k) = v
          · obtain ⟨k₀, hk₀, hvk₀⟩ := hex
            have hset : C.filter (fun a => D.src a = v) = {arcAt k₀} := by
              ext a; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨k, hk, rfl⟩, hvk⟩; rw [hsrc_inj hk hk₀ (hvk.trans hvk₀.symm)]
              · rintro rfl; exact ⟨⟨k₀, hk₀, rfl⟩, hvk₀⟩
            rw [hset, Finset.card_singleton, ite_eq_left ⟨k₀, hk₀, hvk₀⟩]
          · have hset : C.filter (fun a => D.src a = v) = ∅ := by
              ext a; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false]
              rintro ⟨⟨k, hk, rfl⟩, hvk⟩; exact hex ⟨k, hk, hvk⟩
            rw [hset, Finset.card_empty, ite_eq_right hex]
        have hcard_t : (C.filter fun a => D.tgt a = v).card =
            if ∃ k ∈ idxs, D.tgt (arcAt k) = v then 1 else 0 := by
          by_cases hex : ∃ k ∈ idxs, D.tgt (arcAt k) = v
          · obtain ⟨k₀, hk₀, hvk₀⟩ := hex
            have hset : C.filter (fun a => D.tgt a = v) = {arcAt k₀} := by
              ext a; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨k, hk, rfl⟩, hvk⟩; rw [htgt_inj hk hk₀ (hvk.trans hvk₀.symm)]
              · rintro rfl; exact ⟨⟨k₀, hk₀, rfl⟩, hvk₀⟩
            rw [hset, Finset.card_singleton, ite_eq_left ⟨k₀, hk₀, hvk₀⟩]
          · have hset : C.filter (fun a => D.tgt a = v) = ∅ := by
              ext a; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false]
              rintro ⟨⟨k, hk, rfl⟩, hvk⟩; exact hex ⟨k, hk, hvk⟩
            rw [hset, Finset.card_empty, ite_eq_right hex]
        rw [hcard_s, hcard_t]
        by_cases hex : ∃ k ∈ idxs, D.src (arcAt k) = v
        · rw [ite_eq_left hex, ite_eq_left (hsrc_iff.mp hex)]
        · rw [ite_eq_right hex, ite_eq_right (mt hsrc_iff.mpr hex)]
      obtain ⟨a, haC, ha_out⟩ := hno C ⟨hC_ne, hbal⟩
      have ⟨hs, ht⟩ := hC_sub a haC
      exact ha_out.elim (fun h => h hs) (fun h => h ht)
    obtain ⟨v, hvT, hvsrc⟩ := hsrc_ex
    have hcard' : (T.erase v).card = m := by rw [Finset.card_erase_of_mem hvT, hT]; rfl
    obtain ⟨o, ho⟩ := ih (T.erase v) ((Finset.erase_subset v T).trans hTS) hcard'
    let B : ℝ := (if h : (T.erase v).Nonempty then ((T.erase v).image o).min' (h.image o) else 0) - 1
    refine ⟨Function.update o v B, fun a hs ht => ?_⟩
    by_cases htv : D.tgt a = v
    · exact absurd htv (hvsrc a hs)
    · by_cases hsv : D.src a = v
      · simp only [hsv, Function.update_self, Function.update_of_ne htv]
        have ht' : D.tgt a ∈ T.erase v := Finset.mem_erase.mpr ⟨htv, ht⟩
        have hmem : o (D.tgt a) ∈ (T.erase v).image o := Finset.mem_image_of_mem o ht'
        have hle : ((T.erase v).image o).min' ⟨_, hmem⟩ ≤ o (D.tgt a) :=
          Finset.min'_le _ _ hmem
        have hne : (T.erase v).Nonempty := ⟨D.tgt a, ht'⟩
        dsimp only [B]; simp only [hne, dite_true]; linarith
      · simp only [Function.update_of_ne hsv, Function.update_of_ne htv]
        exact ho a (Finset.mem_erase.mpr ⟨hsv, hs⟩) (Finset.mem_erase.mpr ⟨htv, ht⟩)

/-- **Astra #117 §7.2 (General Acyclic FVS Prefix/Suffix Criterion):**
If `V` splits into two acyclic induced sets `Z` and `H = V \ Z`, and `Z` admits an ordering
`z : Fin m ≃ {v // v ∈ Z}` such that for every `h ∈ H` the arcs `z i → h` vs `h → z i` can be
separated by a prefix or suffix of `Fin m`, then `D` has 3 pairwise edge-disjoint FASs. -/
theorem acyclic_fvs_prefix_suffix_three_disjoint_fas
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (Z : Finset V)
    (hZ_ac : IsAcyclicSet D Z)
    (hH_ac : IsAcyclicSet D (Finset.univ \ Z))
    {m : ℕ} (z : Fin m ≃ {v : V // v ∈ Z})
    (hps : ∀ h : V, h ∉ Z →
      (∃ k : ℕ, k ≤ m ∧
        (∀ i : Fin m, (∃ a : A, D.src a = (z i).1 ∧ D.tgt a = h) → i.val < k) ∧
        (∀ i : Fin m, (∃ a : A, D.src a = h ∧ D.tgt a = (z i).1) → k ≤ i.val)) ∨
      (∃ k : ℕ, k ≤ m ∧
        (∀ i : Fin m, (∃ a : A, D.src a = (z i).1 ∧ D.tgt a = h) → k ≤ i.val) ∧
        (∀ i : Fin m, (∃ a : A, D.src a = h ∧ D.tgt a = (z i).1) → i.val < k))) :
    HasThreeDisjointFAS D := by
  obtain ⟨oZ, hoZ⟩ := hZ_ac
  obtain ⟨oH, hoH⟩ := hH_ac
  -- Normalize `oH` below `oZ` so Order 1 puts all of `H` before all of `Z`.
  let shift : ℝ :=
    (if h : (Finset.univ \ Z).Nonempty then ((Finset.univ \ Z).image oH).max' (h.image oH) else 0) -
    (if h : Z.Nonempty then (Z.image oZ).min' (h.image oZ) else 0) + 1
  let o1 : V → ℝ := fun v => if v ∈ Z then oZ v + shift else oH v
  have ho1_HZ : ∀ u v : V, u ∉ Z → v ∈ Z → o1 u < o1 v := by
    intro u v hu hv
    have hu' : u ∈ Finset.univ \ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
    have hmax : oH u ≤ ((Finset.univ \ Z).image oH).max' ⟨oH u, Finset.mem_image_of_mem oH hu'⟩ :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem oH hu')
    have hmin : (Z.image oZ).min' ⟨oZ v, Finset.mem_image_of_mem oZ hv⟩ ≤ oZ v :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem oZ hv)
    simp only [o1, hu, hv, ite_true, ite_false, shift,
      show (Finset.univ \ Z).Nonempty from ⟨u, hu'⟩,
      show Z.Nonempty from ⟨v, hv⟩, dite_true]
    linarith
  -- Choose marker `p h` for each `h ∈ H`, avoiding ties with other `h' ∈ H` and with all `L i, R i`.
  let pRaw : V → ℝ := fun h =>
    if hh : h ∉ Z then
      if hpref : ∃ k : ℕ, k ≤ m ∧
          (∀ i : Fin m, (∃ a : A, D.src a = (z i).1 ∧ D.tgt a = h) → i.val < k) ∧
          (∀ i : Fin m, (∃ a : A, D.src a = h ∧ D.tgt a = (z i).1) → k ≤ i.val)
      then (hpref.choose : ℝ) - 1 / 2
      else
        let hsuf := (hps h hh).resolve_left hpref
        (m : ℝ) + (hsuf.choose : ℝ) - 1 / 2
    else 0
  -- Perturb `pRaw h` by `< 1/4` to make `p` injective on `H` while staying in the same open slot.
  let H : Finset V := Finset.univ \ Z
  let ordH : Fin H.card ≃ {v : V // v ∈ H} := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])).symm
  let epsH : ℝ := 1 / (4 * ((H.card + 1 : ℕ) : ℝ))
  let p : V → ℝ := fun h =>
    if hh : h ∈ H then pRaw h + (((ordH.symm ⟨h, hh⟩).val + 1 : ℕ) : ℝ) * epsH else 0
  have hp_lo : ∀ h (hh : h ∉ Z), pRaw h < p h := fun h hh => by
    have hhH : h ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩
    simp only [p, hhH, dite_true]
    have : 0 < (((ordH.symm ⟨h, hhH⟩).val + 1 : ℕ) : ℝ) * epsH := by dsimp only [epsH]; positivity
    linarith
  have hp_hi : ∀ h (hh : h ∉ Z), p h < pRaw h + 1 / 4 := fun h hh => by
    have hhH : h ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩
    simp only [p, hhH, dite_true]
    have hlt : (((ordH.symm ⟨h, hhH⟩).val + 1 : ℕ) : ℝ) < ((H.card + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (ordH.symm ⟨h, hhH⟩).val + 1 < H.card + 1 by omega)
    have hpos : (0 : ℝ) < ((H.card + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((ordH.symm ⟨h, hhH⟩).val + 1 : ℕ) : ℝ) * epsH < 1 / 4 := by
      dsimp only [epsH]
      have : (((ordH.symm ⟨h, hhH⟩).val + 1 : ℕ) : ℝ) / ((H.card + 1 : ℕ) : ℝ) < 1 :=
        (div_lt_one hpos).mpr hlt
      have hrew : (((ordH.symm ⟨h, hhH⟩).val + 1 : ℕ) : ℝ) * (1 / (4 * ((H.card + 1 : ℕ) : ℝ))) =
          (((ordH.symm ⟨h, hhH⟩).val + 1 : ℕ) : ℝ) / ((H.card + 1 : ℕ) : ℝ) * (1 / 4) := by ring
      linarith
    linarith
  have hr_ex : ∀ h : V, h ∉ Z → ∃ n : ℤ, pRaw h = (n : ℝ) - 1 / 2 := fun h hh => by
    dsimp only [pRaw]
    rw [dite_eq_left hh]
    split_ifs with hpref
    · exact ⟨hpref.choose, by push_cast; ring⟩
    · exact ⟨(m : ℤ) + ((hps h hh).resolve_left hpref).choose, by push_cast; ring⟩
  have heps_pos : 0 < epsH := by
    change 0 < (1 : ℝ) / (4 * ((H.card + 1 : ℕ) : ℝ))
    exact div_pos one_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos H.card)))
  have hp_inj : ∀ h₁ h₂ : V, h₁ ∉ Z → h₂ ∉ Z → h₁ ≠ h₂ → p h₁ ≠ p h₂ := by
    intro h₁ h₂ hh1 hh2 hne heq
    have h1H : h₁ ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ h₁, hh1⟩
    have h2H : h₂ ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ h₂, hh2⟩
    obtain ⟨n₁, hn1⟩ := hr_ex h₁ hh1
    obtain ⟨n₂, hn2⟩ := hr_ex h₂ hh2
    have hneq_n : n₁ = n₂ := by
      have hlo1 := hp_lo h₁ hh1; have hhi1 := hp_hi h₁ hh1
      have hlo2 := hp_lo h₂ hh2; have hhi2 := hp_hi h₂ hh2
      have hR : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 := by rw [abs_lt]; constructor <;> linarith
      have hZ : |n₁ - n₂| < 1 := by exact_mod_cast hR
      rw [abs_lt] at hZ
      omega
    have hr_eq : pRaw h₁ = pRaw h₂ := by rw [hn1, hn2, hneq_n]
    have heq' : pRaw h₁ + (((ordH.symm ⟨h₁, h1H⟩).val + 1 : ℕ) : ℝ) * epsH =
        pRaw h₂ + (((ordH.symm ⟨h₂, h2H⟩).val + 1 : ℕ) : ℝ) * epsH := by
      change (if hh : h₁ ∈ H then pRaw h₁ + (((ordH.symm ⟨h₁, hh⟩).val + 1 : ℕ) : ℝ) * epsH else 0) =
             (if hh : h₂ ∈ H then pRaw h₂ + (((ordH.symm ⟨h₂, hh⟩).val + 1 : ℕ) : ℝ) * epsH else 0) at heq
      rw [dite_eq_left h1H, dite_eq_left h2H] at heq
      exact heq
    rw [hr_eq] at heq'
    have hmul_eq : (((ordH.symm ⟨h₁, h1H⟩).val + 1 : ℕ) : ℝ) * epsH =
        (((ordH.symm ⟨h₂, h2H⟩).val + 1 : ℕ) : ℝ) * epsH := add_left_cancel heq'
    have hval_eq : (((ordH.symm ⟨h₁, h1H⟩).val + 1 : ℕ) : ℝ) =
        (((ordH.symm ⟨h₂, h2H⟩).val + 1 : ℕ) : ℝ) := mul_right_cancel₀ (ne_of_gt heps_pos) hmul_eq
    have hvalN : (ordH.symm ⟨h₁, h1H⟩).val = (ordH.symm ⟨h₂, h2H⟩).val := by
      have : (ordH.symm ⟨h₁, h1H⟩).val + 1 = (ordH.symm ⟨h₂, h2H⟩).val + 1 := by exact_mod_cast hval_eq
      omega
    exact hne (congrArg Subtype.val (ordH.symm.injective (Fin.ext hvalN)))
  -- Key interval property: `L i < p h < R i` for `z i → h`, and outside `(L i, R i)` for `h → z i`.
  have hslot_in : ∀ (h : V) (hh : h ∉ Z) (i : Fin m),
      (∃ a : A, D.src a = (z i).1 ∧ D.tgt a = h) →
      (i.val : ℝ) < p h ∧ p h < (m : ℝ) + (i.val : ℝ) := by
    intro h hh i hex
    have hlo := hp_lo h hh; have hhi := hp_hi h hh
    have hi_lt : (i.val : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
    dsimp only [pRaw] at hlo hhi
    simp only [hh, not_false_eq_true, dite_true] at hlo hhi
    split_ifs at hlo hhi with hpref
    · have hik : i.val + 1 ≤ hpref.choose := hpref.choose_spec.2.1 i hex
      have hikR : (i.val : ℝ) + 1 ≤ (hpref.choose : ℝ) := by exact_mod_cast hik
      have hkmR : (hpref.choose : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpref.choose_spec.1
      constructor <;> linarith
    · have hsuf := (hps h hh).resolve_left hpref
      have hki : hsuf.choose ≤ i.val := hsuf.choose_spec.2.1 i hex
      have hkiR : (hsuf.choose : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hki
      have hk0 : (0 : ℝ) ≤ (hsuf.choose : ℝ) := Nat.cast_nonneg _
      have hi1 : (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
      constructor <;> linarith
  have hslot_out : ∀ (h : V) (hh : h ∉ Z) (i : Fin m),
      (∃ a : A, D.src a = h ∧ D.tgt a = (z i).1) →
      p h < (i.val : ℝ) ∨ (m : ℝ) + (i.val : ℝ) < p h := by
    intro h hh i hex
    have hlo := hp_lo h hh; have hhi := hp_hi h hh
    dsimp only [pRaw] at hlo hhi
    simp only [hh, not_false_eq_true, dite_true] at hlo hhi
    split_ifs at hlo hhi with hpref
    · left
      have hki : hpref.choose ≤ i.val := hpref.choose_spec.2.2 i hex
      have hkiR : (hpref.choose : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hki
      linarith
    · right
      have hsuf := (hps h hh).resolve_left hpref
      have hik : i.val + 1 ≤ hsuf.choose := hsuf.choose_spec.2.2 i hex
      have hikR : (i.val : ℝ) + 1 ≤ (hsuf.choose : ℝ) := by exact_mod_cast hik
      linarith
  let o2 : V → ℝ := fun v => if hv : v ∈ Z then ((z.symm ⟨v, hv⟩).val : ℝ) else p v
  let o3 : V → ℝ := fun v => if hv : v ∈ Z then -((m : ℝ) + ((z.symm ⟨v, hv⟩).val : ℝ)) else -p v
  let o : Fin 3 → V → ℝ := fun j => if j = 0 then o1 else if j = 1 then o2 else o3
  have ho0 : o 0 = o1 := by simp [o]
  have ho1 : o 1 = o2 := by simp [o]
  have ho2 : o 2 = o3 := by simp [o]
  refine hasThreeDisjointFAS_of_three_orders D o ?_ ?_
  · intro j a
    have hs_ne_t : D.src a ≠ D.tgt a := D.loopless a
    by_cases hs : D.src a ∈ Z <;> by_cases ht : D.tgt a ∈ Z
    · have hltZ := hoZ a hs ht
      have hne_idx : z.symm ⟨D.src a, hs⟩ ≠ z.symm ⟨D.tgt a, ht⟩ :=
        fun h => hs_ne_t (congrArg Subtype.val (z.symm.injective h))
      have hneR : ((z.symm ⟨D.src a, hs⟩).val : ℝ) ≠ ((z.symm ⟨D.tgt a, ht⟩).val : ℝ) :=
        fun h => hne_idx (Fin.ext (by exact_mod_cast h))
      fin_cases j
      · change o 0 (D.src a) ≠ o 0 (D.tgt a); rw [ho0]; simp only [o1, hs, ht, ite_true]; linarith
      · change o 1 (D.src a) ≠ o 1 (D.tgt a); rw [ho1]; simp only [o2, hs, ht, dite_true]; exact hneR
      · change o 2 (D.src a) ≠ o 2 (D.tgt a); rw [ho2]; simp only [o3, hs, ht, dite_true]; intro h; exact hneR (by linarith)
    · let i := z.symm ⟨D.src a, hs⟩
      have hzi : (z i).1 = D.src a := congrArg Subtype.val (z.apply_symm_apply ⟨D.src a, hs⟩)
      have ⟨h1, h2⟩ := hslot_in (D.tgt a) ht i ⟨a, hzi.symm, rfl⟩
      fin_cases j
      · change o 0 (D.src a) ≠ o 0 (D.tgt a); rw [ho0]; linarith [ho1_HZ (D.tgt a) (D.src a) ht hs]
      · change o 1 (D.src a) ≠ o 1 (D.tgt a); rw [ho1]; simp only [o2, hs, ht, dite_true, dite_false]; linarith
      · change o 2 (D.src a) ≠ o 2 (D.tgt a); rw [ho2]; simp only [o3, hs, ht, dite_true, dite_false]; linarith
    · let i := z.symm ⟨D.tgt a, ht⟩
      have hzi : (z i).1 = D.tgt a := congrArg Subtype.val (z.apply_symm_apply ⟨D.tgt a, ht⟩)
      have hout := hslot_out (D.src a) hs i ⟨a, rfl, hzi.symm⟩
      fin_cases j
      · change o 0 (D.src a) ≠ o 0 (D.tgt a); rw [ho0]; linarith [ho1_HZ (D.src a) (D.tgt a) hs ht]
      · change o 1 (D.src a) ≠ o 1 (D.tgt a); rw [ho1]; simp only [o2, hs, ht, dite_true, dite_false]
        rcases hout with h | h
        · linarith
        · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      · change o 2 (D.src a) ≠ o 2 (D.tgt a); rw [ho2]; simp only [o3, hs, ht, dite_true, dite_false]
        rcases hout with h | h
        · have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
        · linarith
    · have hltH := hoH a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩)
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)
      have hneP := hp_inj (D.src a) (D.tgt a) hs ht hs_ne_t
      fin_cases j
      · change o 0 (D.src a) ≠ o 0 (D.tgt a); rw [ho0]; simp only [o1, hs, ht, ite_false]; linarith
      · change o 1 (D.src a) ≠ o 1 (D.tgt a); rw [ho1]; simp only [o2, hs, ht, dite_false]; exact hneP
      · change o 2 (D.src a) ≠ o 2 (D.tgt a); rw [ho2]; simp only [o3, hs, ht, dite_false]; intro h; exact hneP (by linarith)
  · intro a
    have hs_ne_t : D.src a ≠ D.tgt a := D.loopless a
    by_cases hs : D.src a ∈ Z <;> by_cases ht : D.tgt a ∈ Z
    · have h1 : o 0 (D.src a) < o 0 (D.tgt a) := by
        rw [ho0]; simp only [o1, hs, ht, ite_true]; linarith [hoZ a hs ht]
      have hne_idx : z.symm ⟨D.src a, hs⟩ ≠ z.symm ⟨D.tgt a, ht⟩ :=
        fun h => hs_ne_t (congrArg Subtype.val (z.symm.injective h))
      rcases lt_or_gt_of_ne (fun h : ((z.symm ⟨D.src a, hs⟩).val : ℝ) = ((z.symm ⟨D.tgt a, ht⟩).val : ℝ) =>
        hne_idx (Fin.ext (by exact_mod_cast h))) with hlt | hgt
      · exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 1) h1
          (by rw [ho1]; simp only [o2, hs, ht, dite_true]; exact hlt)
      · exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 2) h1
          (by rw [ho2]; simp only [o3, hs, ht, dite_true]; linarith)
    · let i := z.symm ⟨D.src a, hs⟩
      have hzi : (z i).1 = D.src a := congrArg Subtype.val (z.apply_symm_apply ⟨D.src a, hs⟩)
      have ⟨h1, h2⟩ := hslot_in (D.tgt a) ht i ⟨a, hzi.symm, rfl⟩
      exact two_le_vote_of_pair (by decide : (1 : Fin 3) ≠ 2)
        (by rw [ho1]; simp only [o2, hs, ht, dite_true, dite_false]; exact h1)
        (by rw [ho2]; simp only [o3, hs, ht, dite_true, dite_false]; linarith)
    · let i := z.symm ⟨D.tgt a, ht⟩
      have hzi : (z i).1 = D.tgt a := congrArg Subtype.val (z.apply_symm_apply ⟨D.tgt a, ht⟩)
      have h1 : o 0 (D.src a) < o 0 (D.tgt a) := by rw [ho0]; exact ho1_HZ (D.src a) (D.tgt a) hs ht
      rcases hslot_out (D.src a) hs i ⟨a, rfl, hzi.symm⟩ with hlo | hhi
      · exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 1) h1
          (by rw [ho1]; simp only [o2, hs, ht, dite_true, dite_false]; exact hlo)
      · exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 2) h1
          (by rw [ho2]; simp only [o3, hs, ht, dite_true, dite_false]; linarith)
    · have h1 : o 0 (D.src a) < o 0 (D.tgt a) := by
        rw [ho0]; simp only [o1, hs, ht, ite_false]
        exact hoH a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs⟩)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)
      rcases lt_or_gt_of_ne (hp_inj (D.src a) (D.tgt a) hs ht hs_ne_t) with hlt | hgt
      · exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 1) h1
          (by rw [ho1]; simp only [o2, hs, ht, dite_false]; exact hlt)
      · exact two_le_vote_of_pair (by decide : (0 : Fin 3) ≠ 2) h1
          (by rw [ho2]; simp only [o3, hs, ht, dite_false]; linarith)

/-- **Astra #117 §7.2 (`τ_fv ≤ 2`):**
Every digon-free directed multigraph with a feedback vertex set of size `≤ 2` has 3 pairwise
edge-disjoint feedback arc sets. -/
theorem tauFV_le_two_three_disjoint_fas
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (hnd : NoDigons D)
    (Z : Finset V) (hZcard : Z.card ≤ 2)
    (hH_ac : IsAcyclicSet D (Finset.univ \ Z)) :
    HasThreeDisjointFAS D := by
  have hZ_ac : IsAcyclicSet D Z := by
    by_cases h0 : Z.card = 0
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim⟩
    · by_cases h1 : Z.card = 1
      · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
        refine ⟨fun _ => 0, fun a hs ht => ?_⟩
        rw [hv, Finset.mem_singleton] at hs ht
        exact absurd (hs.trans ht.symm) (D.loopless a)
      · have h2 : Z.card = 2 := by omega
        obtain ⟨u, v, huv, hZeq⟩ := Finset.card_eq_two.mp h2
        by_cases huv_arc : ∃ a : A, D.src a = u ∧ D.tgt a = v
        · obtain ⟨a₀, ha1, ha2⟩ := huv_arc
          refine ⟨fun x => if x = u then 0 else 1, fun a hs ht => ?_⟩
          rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hs ht
          rcases hs with rfl | rfl <;> rcases ht with ht | ht
          · exact absurd ht.symm (D.loopless a)
          · simp [ht, huv.symm]
          · exfalso; exact hnd a a₀ ⟨by rw [ha2], by rw [ht, ha1]⟩
          · exact absurd ht.symm (D.loopless a)
        · refine ⟨fun x => if x = v then 0 else 1, fun a hs ht => ?_⟩
          rw [hZeq, Finset.mem_insert, Finset.mem_singleton] at hs ht
          rcases hs with rfl | rfl <;> rcases ht with ht | ht
          · exact absurd ht.symm (D.loopless a)
          · exact absurd ⟨a, rfl, ht⟩ huv_arc
          · simp [ht, huv]
          · exact absurd ht.symm (D.loopless a)
  let z : Fin Z.card ≃ {v : V // v ∈ Z} := (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe])).symm
  refine acyclic_fvs_prefix_suffix_three_disjoint_fas D Z hZ_ac hH_ac z fun h _ => ?_
  by_cases h0 : Z.card = 0
  · left; exact ⟨0, Nat.zero_le _, fun i => Fin.elim0 (h0 ▸ i), fun i => Fin.elim0 (h0 ▸ i)⟩
  · by_cases h1 : Z.card = 1
    · have h0lt : 0 < Z.card := by omega
      let i0 : Fin Z.card := ⟨0, h0lt⟩
      by_cases hin0 : ∃ a : A, D.src a = (z i0).1 ∧ D.tgt a = h
      · left; refine ⟨1, by omega, fun i _ => by omega, fun i hex => ?_⟩
        have hi : i = i0 := Fin.ext (by omega)
        subst hi
        rcases hin0 with ⟨a, ha1, ha2⟩
        rcases hex with ⟨b, hb1, hb2⟩
        exact absurd ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩ (hnd a b)
      · left; exact ⟨0, by omega, fun i hex => by
          have hi : i = i0 := Fin.ext (by omega)
          exact absurd (hi ▸ hex) hin0, fun _ _ => Nat.zero_le _⟩
    · have h2 : Z.card = 2 := by omega
      let i0 : Fin Z.card := ⟨0, by omega⟩
      let i1 : Fin Z.card := ⟨1, by omega⟩
      have hi0v : i0.val = 0 := rfl
      have hi1v : i1.val = 1 := rfl
      have hcases : ∀ i : Fin Z.card, i = i0 ∨ i = i1 := fun i => by
        by_cases h0i : i.val = 0
        · exact Or.inl (Fin.ext h0i)
        · exact Or.inr (Fin.ext (by have := i.isLt; omega))
      by_cases hin0 : ∃ a : A, D.src a = (z i0).1 ∧ D.tgt a = h
      · left
        by_cases hin1 : ∃ a : A, D.src a = (z i1).1 ∧ D.tgt a = h
        · refine ⟨2, by omega, fun i _ => by have := i.isLt; omega, fun i hex => ?_⟩
          rcases hcases i with rfl | rfl
          · rcases hin0 with ⟨a, ha1, ha2⟩; rcases hex with ⟨b, hb1, hb2⟩
            exact absurd ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩ (hnd a b)
          · rcases hin1 with ⟨a, ha1, ha2⟩; rcases hex with ⟨b, hb1, hb2⟩
            exact absurd ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩ (hnd a b)
        · refine ⟨1, by omega, fun i hex => ?_, fun i hex => ?_⟩
          · rcases hcases i with rfl | rfl
            · rw [hi0v]; omega
            · exact absurd hex hin1
          · rcases hcases i with rfl | rfl
            · rcases hin0 with ⟨a, ha1, ha2⟩; rcases hex with ⟨b, hb1, hb2⟩
              exact absurd ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩ (hnd a b)
            · rw [hi1v]
      · right
        by_cases hin1 : ∃ a : A, D.src a = (z i1).1 ∧ D.tgt a = h
        · refine ⟨1, by omega, fun i hex => ?_, fun i hex => ?_⟩
          · rcases hcases i with rfl | rfl
            · exact absurd hex hin0
            · rw [hi1v]
          · rcases hcases i with rfl | rfl
            · rw [hi0v]; omega
            · rcases hin1 with ⟨a, ha1, ha2⟩; rcases hex with ⟨b, hb1, hb2⟩
              exact absurd ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩ (hnd a b)
        · refine ⟨2, by omega, fun i hex => ?_, fun i _ => by have := i.isLt; omega⟩
          rcases hcases i with rfl | rfl
          · exact absurd hex hin0
          · exact absurd hex hin1

private lemma fin3_prefix_or_suffix (bIn bOut : Fin 3 → Bool)
    (hd : ∀ i : Fin 3, ¬ (bIn i = true ∧ bOut i = true))
    (hb1 : ¬ (bIn 1 = true ∧ bOut 0 = true ∧ bOut 2 = true))
    (hb2 : ¬ (bOut 1 = true ∧ bIn 0 = true ∧ bIn 2 = true)) :
    (∃ k : ℕ, k ≤ 3 ∧ (∀ i : Fin 3, bIn i = true → i.val < k) ∧ (∀ i : Fin 3, bOut i = true → k ≤ i.val)) ∨
    (∃ k : ℕ, k ≤ 3 ∧ (∀ i : Fin 3, bIn i = true → k ≤ i.val) ∧ (∀ i : Fin 3, bOut i = true → i.val < k)) := by
  have hcheck : ∀ (i0 i1 i2 o0 o1 o2 : Bool),
      ¬(i0 = true ∧ o0 = true) → ¬(i1 = true ∧ o1 = true) → ¬(i2 = true ∧ o2 = true) →
      ¬(i1 = true ∧ o0 = true ∧ o2 = true) → ¬(o1 = true ∧ i0 = true ∧ i2 = true) →
      (∃ k : ℕ, k ≤ 3 ∧ ((i0 = true → 0 < k) ∧ (i1 = true → 1 < k) ∧ (i2 = true → 2 < k)) ∧
                        ((o0 = true → k ≤ 0) ∧ (o1 = true → k ≤ 1) ∧ (o2 = true → k ≤ 2))) ∨
      (∃ k : ℕ, k ≤ 3 ∧ ((i0 = true → k ≤ 0) ∧ (i1 = true → k ≤ 1) ∧ (i2 = true → k ≤ 2)) ∧
                        ((o0 = true → 0 < k) ∧ (o1 = true → 1 < k) ∧ (o2 = true → 2 < k))) := by
    intro i0 i1 i2 o0 o1 o2 d0 d1 d2 b1 b2
    cases i0 <;> cases i1 <;> cases i2
    · exact Or.inl ⟨0, by simp⟩
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨3, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact Or.inr ⟨2, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact Or.inr ⟨1, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact Or.inr ⟨2, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨2, by decide⟩
      · exact Or.inl ⟨2, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact Or.inr ⟨1, by decide⟩
      · exact absurd ⟨rfl, rfl, rfl⟩ b1
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d1
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨3, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact Or.inr ⟨1, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d1
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨1, by decide⟩
      · exact Or.inl ⟨1, by decide⟩
      · exact Or.inl ⟨1, by decide⟩
      · exact Or.inl ⟨1, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨3, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact absurd ⟨rfl, rfl, rfl⟩ b2
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨2, by decide⟩
      · exact Or.inl ⟨2, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
    · cases o0 <;> cases o1 <;> cases o2
      · exact Or.inl ⟨3, by decide⟩
      · exact absurd ⟨rfl, rfl⟩ d2
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d1
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
      · exact absurd ⟨rfl, rfl⟩ d0
  rcases hcheck (bIn 0) (bIn 1) (bIn 2) (bOut 0) (bOut 1) (bOut 2)
    (hd 0) (hd 1) (hd 2) hb1 hb2
    with ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩
  · left; exact ⟨k, hk, fun i hi => by fin_cases i; exact h1.1 hi; exact h1.2.1 hi; exact h1.2.2 hi,
                      fun i ho => by fin_cases i; exact h2.1 ho; exact h2.2.1 ho; exact h2.2.2 ho⟩
  · right; exact ⟨k, hk, fun i hi => by fin_cases i; exact h1.1 hi; exact h1.2.1 hi; exact h1.2.2 hi,
                       fun i ho => by fin_cases i; exact h2.1 ho; exact h2.2.1 ho; exact h2.2.2 ho⟩

/-- **Astra #117 §7.2 (Acyclic 3-FVS with `≤ 2` Full-Neighborhood Vertices):**
If `Z` is an acyclic 3-vertex feedback vertex set of a digon-free directed multigraph `D` and at
most 2 vertices outside `Z` are adjacent (in either direction) to all 3 vertices of `Z`, then `D`
has 3 pairwise edge-disjoint feedback arc sets. -/
theorem acyclic_threeFVS_le_two_full_three_disjoint_fas
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (hnd : NoDigons D)
    (Z : Finset V) (hZcard : Z.card = 3)
    (hZ_ac : IsAcyclicSet D Z)
    (hH_ac : IsAcyclicSet D (Finset.univ \ Z))
    (hfull : ((Finset.univ \ Z).filter fun h =>
      ∀ w ∈ Z, (underlyingSimpleGraph D).Adj h w).card ≤ 2) :
    HasThreeDisjointFAS D := by
  let Full : Finset V := (Finset.univ \ Z).filter fun h =>
    ∀ w ∈ Z, (underlyingSimpleGraph D).Adj h w
  let inNbrs : V → Finset V := fun h => Z.filter fun w => ∃ a : A, D.src a = w ∧ D.tgt a = h
  let outNbrs : V → Finset V := fun h => Z.filter fun w => ∃ a : A, D.src a = h ∧ D.tgt a = w
  -- Each `h ∈ Full` forbids at most one vertex of `Z` from sitting in the middle position.
  let forbidSet : V → Finset V := fun h =>
    if (inNbrs h).card = 1 then inNbrs h
    else if (outNbrs h).card = 1 then outNbrs h
    else ∅
  have hforb_le1 : ∀ h : V, (forbidSet h).card ≤ 1 := fun h => by
    dsimp only [forbidSet]; split_ifs with h1 <;> simp_all
  let bad : Finset V := Full.biUnion forbidSet
  have hbad_le2 : bad.card ≤ 2 := by
    calc bad.card ≤ ∑ h ∈ Full, (forbidSet h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ Full, 1 := Finset.sum_le_sum fun h _ => hforb_le1 h
      _ = Full.card := by simp
      _ ≤ 2 := hfull
  have hgood_ne : (Z \ bad).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have := Finset.card_le_card hemp; omega
  obtain ⟨z1, hz1_mem⟩ := hgood_ne
  rcases Finset.mem_sdiff.mp hz1_mem with ⟨hz1Z, hz1_not_bad⟩
  have hrem2 : (Z.erase z1).card = 2 := by rw [Finset.card_erase_of_mem hz1Z, hZcard]
  obtain ⟨z0, z2, hz02, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
  have hz0Z : z0 ∈ Z := Finset.mem_of_mem_erase (hrem_eq ▸ Finset.mem_insert_self z0 {z2})
  have hz2Z : z2 ∈ Z := Finset.mem_of_mem_erase (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2))
  have hz01 : z0 ≠ z1 := (Finset.mem_erase.mp (hrem_eq ▸ Finset.mem_insert_self z0 {z2})).1
  have hz21 : z2 ≠ z1 := (Finset.mem_erase.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z2))).1
  have hZeq : Z = {z0, z1, z2} := by
    ext w; constructor
    · intro hw
      by_cases h1 : w = z1
      · simp [h1]
      · have : w ∈ Z.erase z1 := Finset.mem_erase.mpr ⟨h1, hw⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> simp
    · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
  let f : Fin 3 → {v : V // v ∈ Z} := fun i =>
    if i = 0 then ⟨z0, hz0Z⟩ else if i = 1 then ⟨z1, hz1Z⟩ else ⟨z2, hz2Z⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij => ?_, fun ⟨w, hw⟩ => ?_⟩
    · have hv : (f i).1 = (f j).1 := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [f, hz01, hz01.symm, hz02, hz02.symm, hz21, hz21.symm] at hv ⊢
    · rw [hZeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩
      · exact ⟨2, by simp [f]⟩
  let z : Fin 3 ≃ {v : V // v ∈ Z} := Equiv.ofBijective f hf_bij
  have hz0 : (z 0).1 = z0 := by simp [z, f]
  have hz1 : (z 1).1 = z1 := by simp [z, f]
  have hz2 : (z 2).1 = z2 := by simp [z, f]
  refine acyclic_fvs_prefix_suffix_three_disjoint_fas D Z hZ_ac hH_ac z fun h hh => ?_
  let isIn : Fin 3 → Prop := fun i => ∃ a : A, D.src a = (z i).1 ∧ D.tgt a = h
  let isOut : Fin 3 → Prop := fun i => ∃ a : A, D.src a = h ∧ D.tgt a = (z i).1
  have hdisj : ∀ i : Fin 3, ¬ (isIn i ∧ isOut i) := fun i ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩ =>
    hnd a b ⟨ha1.trans hb2.symm, ha2.trans hb1.symm⟩
  -- Prove `¬ (in = {1}, out = {0, 2})` and `¬ (out = {1}, in = {0, 2})`.
  have hnot_bad : ¬ (isIn 1 ∧ isOut 0 ∧ isOut 2) ∧ ¬ (isOut 1 ∧ isIn 0 ∧ isIn 2) := by
    have hmem_full : isIn 1 ∧ isOut 0 ∧ isOut 2 ∨ isOut 1 ∧ isIn 0 ∧ isIn 2 → h ∈ Full := by
      intro hor
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hh⟩, fun w hw => ?_⟩
      rw [hZeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hor with ⟨⟨a1, ha1, hb1⟩, ⟨a0, ha0, hb0⟩, ⟨a2, ha2, hb2⟩⟩ |
                        ⟨⟨a1, ha1, hb1⟩, ⟨a0, ha0, hb0⟩, ⟨a2, ha2, hb2⟩⟩
      · rcases hw with rfl | rfl | rfl
        · exact ⟨a0, Or.inl ⟨ha0, hb0.trans hz0⟩⟩
        · exact ⟨a1, Or.inr ⟨ha1.trans hz1, hb1⟩⟩
        · exact ⟨a2, Or.inl ⟨ha2, hb2.trans hz2⟩⟩
      · rcases hw with rfl | rfl | rfl
        · exact ⟨a0, Or.inr ⟨ha0.trans hz0, hb0⟩⟩
        · exact ⟨a1, Or.inl ⟨ha1, hb1.trans hz1⟩⟩
        · exact ⟨a2, Or.inr ⟨ha2.trans hz2, hb2⟩⟩
    constructor
    · rintro ⟨h1i, h0o, h2o⟩
      have hhF : h ∈ Full := hmem_full (Or.inl ⟨h1i, h0o, h2o⟩)
      have hIn_eq : inNbrs h = {z1} := by
        ext w; simp only [inNbrs, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwZ, a, ha1, ha2⟩
          rw [hZeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwZ
          rcases hwZ with rfl | rfl | rfl
          · exact absurd ⟨⟨a, ha1.trans hz0.symm, ha2⟩, h0o⟩ (hdisj 0)
          · rfl
          · exact absurd ⟨⟨a, ha1.trans hz2.symm, ha2⟩, h2o⟩ (hdisj 2)
        · rintro rfl; refine ⟨hz1Z, ?_⟩; rcases h1i with ⟨a, ha1, ha2⟩; exact ⟨a, ha1.trans hz1, ha2⟩
      have hz1_bad : z1 ∈ bad :=
        Finset.mem_biUnion.mpr ⟨h, hhF, by simp [forbidSet, hIn_eq]⟩
      exact hz1_not_bad hz1_bad
    · rintro ⟨h1o, h0i, h2i⟩
      have hhF : h ∈ Full := hmem_full (Or.inr ⟨h1o, h0i, h2i⟩)
      have hOut_eq : outNbrs h = {z1} := by
        ext w; simp only [outNbrs, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hwZ, a, ha1, ha2⟩
          rw [hZeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwZ
          rcases hwZ with rfl | rfl | rfl
          · exact absurd ⟨h0i, ⟨a, ha1, ha2.trans hz0.symm⟩⟩ (hdisj 0)
          · rfl
          · exact absurd ⟨h2i, ⟨a, ha1, ha2.trans hz2.symm⟩⟩ (hdisj 2)
        · rintro rfl; refine ⟨hz1Z, ?_⟩; rcases h1o with ⟨a, ha1, ha2⟩; exact ⟨a, ha1, ha2.trans hz1⟩
      have hIn_card : (inNbrs h).card = 2 := by
        have hIn_eq : inNbrs h = {z0, z2} := by
          ext w; simp only [inNbrs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hwZ, a, ha1, ha2⟩
            rw [hZeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hwZ
            rcases hwZ with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact absurd ⟨⟨a, ha1.trans hz1.symm, ha2⟩, h1o⟩ (hdisj 1)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · refine ⟨hz0Z, ?_⟩; rcases h0i with ⟨a, ha1, ha2⟩; exact ⟨a, ha1.trans hz0, ha2⟩
            · refine ⟨hz2Z, ?_⟩; rcases h2i with ⟨a, ha1, ha2⟩; exact ⟨a, ha1.trans hz2, ha2⟩
        rw [hIn_eq, Finset.card_pair hz02]
      have hz1_bad : z1 ∈ bad :=
        Finset.mem_biUnion.mpr ⟨h, hhF, by simp [forbidSet, hIn_card, hOut_eq]⟩
      exact hz1_not_bad hz1_bad
  -- Any 3-element `(isIn, isOut)` pattern avoiding `({1}, {0,2})` and `({0,2}, {1})` is a prefix or suffix!
  let bIn : Fin 3 → Bool := fun i => decide (isIn i)
  let bOut : Fin 3 → Bool := fun i => decide (isOut i)
  rcases fin3_prefix_or_suffix bIn bOut
    (fun i ⟨h1, h2⟩ => hdisj i ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩)
    (fun ⟨h1, h2, h3⟩ => hnot_bad.1 ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩)
    (fun ⟨h1, h2, h3⟩ => hnot_bad.2 ⟨of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩)
    with ⟨k, hk, h1, h2⟩ | ⟨k, hk, h1, h2⟩
  · left; exact ⟨k, hk, fun i hi => h1 i (decide_eq_true hi), fun i ho => h2 i (decide_eq_true ho)⟩
  · right; exact ⟨k, hk, fun i hi => h1 i (decide_eq_true hi), fun i ho => h2 i (decide_eq_true ho)⟩

end ThreeDisjointFAS

/-! ## Section 2: Planar 3-FAS & Dual Woodall `k = 3` Corollaries (`DATG.Core.PlanarDuality`) -/

section PlanarCorollaries

variable {D : Type*} [Fintype D] [DecidableEq D]

-- Delegated to `DATG.Core.PlanarDuality.OrientedCombMap.orientedToMultiDigraph`.
export DATG.Core.PlanarDuality.OrientedCombMap (orientedToMultiDigraph)

/-- Any `IsFAS` on `orientedToMultiDigraph M` is automatically a `PlanarDuality.IsFeedbackArcSet`
of `M`. -/
lemma isFeedbackArcSet_of_isFAS (M : OrientedCombMap D)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    {F : Finset M.FwdDarts} (hF : IsFAS (orientedToMultiDigraph M hloop) F) :
    M.IsFeedbackArcSet F := fun C hC => hF C hC.1

/-- Bridge: 3 pairwise edge-disjoint FASs of `orientedToMultiDigraph M` yield both 3 disjoint
primal FASs and 3 disjoint dual dijoins (exact unweighted Woodall `k = 3` on `dualOrientedMap M`). -/
theorem planar_three_disjoint_fas_and_dual_woodall_k3_of_multi
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (h3 : HasThreeDisjointFAS (orientedToMultiDigraph M hloop)) :
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j))) := by
  obtain ⟨F, hF, hdisj⟩ := h3
  have hprimal : ∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j)) :=
    ⟨F, fun i => isFeedbackArcSet_of_isFAS M hloop (hF i), fun i j hij => hdisj hij⟩
  exact ⟨hprimal, (M.planar_disjoint_fas_iff_dual_disjoint_dijoins hconn hP 3).mp hprimal⟩

-- Delegated to `DATG.Core.PlanarDuality.CombMap`.
export DATG.Core.PlanarDuality.CombMap (deleteEdgeSet_planar_submap planar_k33_free)

/-- **Triangle-Free Planar 3-Degeneracy (delegated to `DATG.Core.PlanarDuality`):**
Every loopless planar oriented combinatorial map (allowing parallel same-direction arcs!) whose
underlying simple graph is triangle-free is 3-degenerate. -/
theorem triangleFree_planar_three_degenerate
    (M : OrientedCombMap D) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (htf : TriangleFree (underlyingSimpleGraph (orientedToMultiDigraph M hloop))) :
    IsDegenerate (underlyingSimpleGraph (orientedToMultiDigraph M hloop)) 3 := by
  have hG : underlyingSimpleGraph (orientedToMultiDigraph M hloop) = M.toSimpleGraph := by
    ext u v
    constructor
    · rintro ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨fun heq => hloop e (h1.trans (heq.trans h2.symm)), e.1, h1, h2⟩
      · exact ⟨fun heq => hloop e (h1.trans (heq.symm.trans h2.symm)), M.α e.1, h2,
          by rw [M.α_invol]; exact h1⟩
    · rintro ⟨_, d, h1, h2⟩
      cases hd : M.dir d
      · have hf : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
        exact ⟨⟨M.α d, hf⟩, Or.inr ⟨h2, by
          change M.vertOf (M.α (M.α d)) = u; rw [M.α_invol]; exact h1⟩⟩
      · exact ⟨⟨d, hd⟩, Or.inl ⟨h1, h2⟩⟩
  rw [hG] at htf ⊢
  exact M.triangleFree_planar_three_degenerate hP htf

/-- **Astra #117 Theorem C (Triangle-Free Planar 3-FAS & Exact Dual Woodall `k = 3`):**
Every connected planar digon-free loopless oriented combinatorial map whose underlying simple graph
is triangle-free (allowing parallel same-direction arcs!) possesses **3 pairwise edge-disjoint
feedback arc sets**, and its `90°`-CW dual satisfies **exact unweighted Woodall `k = 3`** (3
pairwise edge-disjoint dual dijoins). -/
theorem triangleFree_planar_three_disjoint_fas_and_dual_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (htf : TriangleFree (underlyingSimpleGraph (orientedToMultiDigraph M hloop))) :
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j))) :=
  planar_three_disjoint_fas_and_dual_woodall_k3_of_multi M hconn hP hloop
    (threeDegenerate_three_disjoint_fas (orientedToMultiDigraph M hloop) hnd
      (triangleFree_planar_three_degenerate M hP hloop htf))

/-- **Astra #117 §7.2 (Planar Acyclic 3-Vertex FVS & Dual Woodall `k = 3`):**
Every connected planar digon-free loopless oriented combinatorial map possessing an acyclic 3-vertex
feedback vertex set has 3 pairwise edge-disjoint feedback arc sets, and its `90°`-CW dual satisfies
exact unweighted Woodall `k = 3`. -/
theorem planar_acyclic_threeFVS_three_disjoint_fas
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (Z : Finset M.Vertex) (hZcard : Z.card = 3)
    (hZ_ac : IsAcyclicSet (orientedToMultiDigraph M hloop) Z)
    (hH_ac : IsAcyclicSet (orientedToMultiDigraph M hloop) (Finset.univ \ Z)) :
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j))) := by
  let MD := orientedToMultiDigraph M hloop
  let Full : Finset M.Vertex := (Finset.univ \ Z).filter fun h =>
    ∀ w ∈ Z, (underlyingSimpleGraph MD).Adj h w
  have hfull_le2 : Full.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq (show 3 ≤ Full.card by omega)
    let a : Fin 3 → M.Vertex := fun i => (S3.equivFinOfCardEq hS3card).symm i |>.1
    let b : Fin 3 → M.Vertex := fun j => (Z.equivFinOfCardEq hZcard).symm j |>.1
    have ha_inj : Function.Injective a := fun i j h =>
      (S3.equivFinOfCardEq hS3card).symm.injective (Subtype.ext h)
    have hb_inj : Function.Injective b := fun i j h =>
      (Z.equivFinOfCardEq hZcard).symm.injective (Subtype.ext h)
    have hdisj : ∀ i j : Fin 3, a i ≠ b j := fun i j heq => by
      have hmem : a i ∈ Z := by
        rw [heq]; exact ((Z.equivFinOfCardEq hZcard).symm j).2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hS3sub ((S3.equivFinOfCardEq hS3card).symm i).2)).1).2 hmem
    have hedge : ∀ i j : Fin 3, ∃ d : D, M.vertOf d = a i ∧ M.vertOf (M.α d) = b j := fun i j => by
      have hadj := (Finset.mem_filter.mp (hS3sub ((S3.equivFinOfCardEq hS3card).symm i).2)).2
        (b j) ((Z.equivFinOfCardEq hZcard).symm j).2
      rcases hadj with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨e.1, h1, h2⟩
      · exact ⟨M.α e.1, h2, by rw [M.α_invol]; exact h1⟩
    exact planar_k33_free hP a b ha_inj hb_inj hdisj hedge
  exact planar_three_disjoint_fas_and_dual_woodall_k3_of_multi M hconn hP hloop
    (acyclic_threeFVS_le_two_full_three_disjoint_fas MD hnd Z hZcard hZ_ac hH_ac hfull_le2)

end PlanarCorollaries

/-! ## Section 3: Crossing-Supermodular Base Decomposition, Rebalancing & Theorem B -/

section TheoremB

variable {V A : Type*} [Fintype V] [DecidableEq V]

-- Delegated to `DATG.Core.TotalUnimodularity` and `DATG.Core.MatroidIntersection`.
export DATG.Core.TotalUnimodularity (twoLaminar_isTotallyUnimodular)
export DATG.Core.MatroidIntersection (
  crossingBaseMatroid crossingBaseMatroid_isBasis_iff
  crossing_supermodular_two_base_decomp balance_two_bases
  exists_signed_int_flow_of_comp_sum_zero)

/-- Base case of Astra #117 Theorem B: crossing-family strong orientation whenever at most 2
connected components of `G` contain odd-degree vertices. -/
theorem strong_crossing_orientation_le_two_odd [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (_hprop : ∀ U ∈ 𝒞, U.Nonempty ∧ U ≠ Finset.univ)
    (hcut2 : ∀ U ∈ 𝒞, 2 ≤ (undirCut G U).card)
    (hodd2 : ((undirComps G Finset.univ).filter fun K =>
      ∃ v ∈ K, (div G (fun _ => (1 : ℤ)) v) % 2 = 1).card ≤ 2) :
    ∃ ori : A → Bool, ∀ U ∈ 𝒞,
      (outArcs (reorient G ori) U).Nonempty ∧ (inArcs (reorient G ori) U).Nonempty := by
  let b : V → ℤ := fun v => div G (fun _ => (1 : ℤ)) v
  let q : V → ℤ := fun v => b v / 2
  let O : Finset V := Finset.univ.filter fun v => b v % 2 = 1
  have hb_eq : ∀ v : V, b v = 2 * q v + if v ∈ O then 1 else 0 := fun v => by
    have hdiv := Int.mul_ediv_add_emod (b v) 2
    have hmod : b v % 2 = 0 ∨ b v % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [O, q, h] at hdiv ⊢ <;> omega
  have hcomp_sum0 : ∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, b v = 0 := fun K hK => by
    rcases Finset.mem_image.mp hK with ⟨r, _, rfl⟩
    have hsub := sum_div_eq_sub G (fun _ => (1 : ℤ)) (undirComp G Finset.univ r)
    have hout0 : outArcs G (undirComp G Finset.univ r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      rcases mem_outArcs.mp ha with ⟨hs, ht⟩
      exact ht (mem_undirComp.mpr ((mem_undirComp.mp hs).trans
        (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, Or.inl ⟨rfl, rfl⟩⟩)))
    have hin0 : inArcs G (undirComp G Finset.univ r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      rcases mem_inArcs.mp ha with ⟨hs, ht⟩
      exact hs (mem_undirComp.mpr ((mem_undirComp.mp ht).trans
        (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, Or.inr ⟨rfl, rfl⟩⟩)))
    change ∑ v ∈ undirComp G Finset.univ r, div G (fun _ => (1 : ℤ)) v = 0
    rw [hsub, hout0, hin0]; simp
  have hcomp_O_even : ∀ K ∈ undirComps G Finset.univ, (O ∩ K).card % 2 = 0 := fun K hK => by
    have h0 := hcomp_sum0 K hK
    have h1 : ∑ v ∈ K, b v = 2 * (∑ v ∈ K, q v) + ((O ∩ K).card : ℤ) := by
      have : ∑ v ∈ K, b v = ∑ v ∈ K, (2 * q v + if v ∈ O then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun v _ => hb_eq v
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      congr 1; exact_mod_cast (by congr 1; ext v; simp [and_comm] : (K.filter fun v => v ∈ O).card = (O ∩ K).card)
    omega
  have hO_even : O.card % 2 = 0 := by
    have h0 : ∑ v : V, b v = 0 := sum_div_univ G (fun _ => (1 : ℤ))
    have h1 : ∑ v : V, b v = 2 * (∑ v : V, q v) + (O.card : ℤ) := by
      have : ∑ v : V, b v = ∑ v : V, (2 * q v + if v ∈ O then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun v _ => hb_eq v
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      congr 1; exact_mod_cast (by congr 1; ext v; simp : (Finset.univ.filter fun v => v ∈ O).card = O.card)
    omega
  let r : ℕ := O.card / 2
  have hO_card : O.card = 2 * r := by omega
  let p : Finset V → ℤ := fun U => 1 - ((inArcs G U).card : ℤ) - ∑ v ∈ U, q v
  have hp_super : IsCrossingSupermodular 𝒞 p := fun U _ W _ _ => by
    have hin_sub : (inArcs G (U ∩ W)).card + (inArcs G (U ∪ W)).card ≤
        (inArcs G U).card + (inArcs G W).card := by
      have hrew : ∀ X : Finset V, (inArcs G X).card =
          ∑ a : A, if G.src a ∉ X ∧ G.tgt a ∈ X then (1 : ℕ) else 0 := fun X => by
        rw [inArcs, Finset.card_filter]
      rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => by
        by_cases h1 : G.src a ∈ U <;> by_cases h2 : G.src a ∈ W <;>
        by_cases h3 : G.tgt a ∈ U <;> by_cases h4 : G.tgt a ∈ W <;> simp [h1, h2, h3, h4]
    have hq_mod : (∑ v ∈ U ∩ W, q v) + (∑ v ∈ U ∪ W, q v) = (∑ v ∈ U, q v) + (∑ v ∈ W, q v) := by
      have h1 : ∀ X : Finset V, ∑ v ∈ X, q v = ∑ v : V, if v ∈ X then q v else 0 :=
        fun X => by rw [← Finset.sum_filter]; congr 1; ext v; simp
      rw [h1, h1, h1, h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by by_cases h1' : v ∈ U <;> by_cases h2' : v ∈ W <;> simp [h1', h2']
    dsimp only [p]; omega
  have hfeas : ∀ U ∈ 𝒞, 2 * p U ≤ ((O ∩ U).card : ℤ) := fun U hU => by
    have hsub := sum_div_eq_sub G (fun _ => (1 : ℤ)) U
    have hdisj_oi : Disjoint (outArcs G U) (inArcs G U) :=
      Finset.disjoint_left.mpr fun a h1 h2 => (mem_outArcs.mp h1).2 (mem_inArcs.mp h2).2
    have hcut_eq : (undirCut G U).card = (outArcs G U).card + (inArcs G U).card :=
      Finset.card_union_of_disjoint hdisj_oi
    have hcut_ge := hcut2 U hU
    have hbU : ∑ v ∈ U, b v = 2 * (∑ v ∈ U, q v) + ((O ∩ U).card : ℤ) := by
      have : ∑ v ∈ U, b v = ∑ v ∈ U, (2 * q v + if v ∈ O then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun v _ => hb_eq v
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      congr 1; exact_mod_cast (by congr 1; ext v; simp [and_comm] : (U.filter fun v => v ∈ O).card = (O ∩ U).card)
    have hdivU : ∑ v ∈ U, b v = ((outArcs G U).card : ℤ) - ((inArcs G U).card : ℤ) := by
      simpa [b] using hsub
    dsimp only [p]; omega
  -- Decompose `O` into two disjoint bases `Q₀, Q₁` of the crossing matroid!
  obtain ⟨Q₀, Q₁, hQd, hQu, hQ0c, hQ1c, hQ0p, hQ1p⟩ :=
    crossing_supermodular_two_base_decomp 𝒞 h𝒞 p hp_super O r hO_card hfeas
  let M := crossingBaseMatroid 𝒞 h𝒞 p hp_super O r ⟨Q₀, hQ0c, hQ0p⟩
  have hQ0_bas : M.IsBasis Q₀ Finset.univ :=
    (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp_super O r _ Q₀).mpr ⟨hQ0c, hQ0p⟩
  have hQ1_bas : M.IsBasis Q₁ Finset.univ :=
    (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp_super O r _ Q₁).mpr ⟨hQ1c, hQ1p⟩
  -- Balance `Q₀, Q₁` on the first odd component so EVERY component gets exact half!
  let oddComps := (undirComps G Finset.univ).filter fun K => ∃ v ∈ K, b v % 2 = 1
  have hbal_ex : ∃ Q Q' : Finset {v : V // v ∈ O},
      Disjoint Q Q' ∧ Q ∪ Q' = Finset.univ ∧ Q.card = r ∧ Q'.card = r ∧
      (∀ U ∈ 𝒞, p U ≤ ((Q.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((Q'.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ K ∈ undirComps G Finset.univ,
        (Q.filter fun a => a.1 ∈ K).card = (Q'.filter fun a => a.1 ∈ K).card) := by
    by_cases h0 : oddComps = ∅
    · refine ⟨Q₀, Q₁, hQd, hQu, hQ0c, hQ1c, hQ0p, hQ1p, fun K hK => ?_⟩
      have hno : ∀ v ∈ K, v ∉ O := fun v hv hvo =>
        Finset.notMem_empty K (h0 ▸ Finset.mem_filter.mpr ⟨hK, v, hv, (Finset.mem_filter.mp hvo).2⟩)
      have e0 : (Q₀.filter fun a => a.1 ∈ K) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun a ha => hno a.1 (Finset.mem_filter.mp ha).2 a.2
      have e1 : (Q₁.filter fun a => a.1 ∈ K) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun a ha => hno a.1 (Finset.mem_filter.mp ha).2 a.2
      rw [e0, e1]
    · obtain ⟨K₁, hK₁⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      let W₁ : Finset {v : V // v ∈ O} := Finset.univ.filter fun a => a.1 ∈ K₁
      obtain ⟨Q, Q', hQb, hQ'b, hdisjQ, hunionQ, hbal1, hbal2⟩ :=
        balance_two_bases M Q₀ Q₁ hQ0_bas hQ1_bas hQd W₁
      have ⟨hQc, hQp⟩ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp_super O r _ Q).mp hQb
      have ⟨hQ'c, hQ'p⟩ := (crossingBaseMatroid_isBasis_iff 𝒞 h𝒞 p hp_super O r _ Q').mp hQ'b
      have hunion_univ : Q ∪ Q' = Finset.univ := hunionQ.trans hQu
      have hK1_mem : K₁ ∈ undirComps G Finset.univ := (Finset.mem_filter.mp hK₁).1
      have hK1_eq : (Q.filter fun a => a.1 ∈ K₁).card = (Q'.filter fun a => a.1 ∈ K₁).card := by
        have hQW : Q ∩ W₁ = Q.filter fun a => a.1 ∈ K₁ := by ext a; simp [W₁]
        have hQ'W : Q' ∩ W₁ = Q'.filter fun a => a.1 ∈ K₁ := by ext a; simp [W₁]
        have hsum : (Q.filter fun a => a.1 ∈ K₁).card + (Q'.filter fun a => a.1 ∈ K₁).card = (O ∩ K₁).card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.disjoint_left.mp hdisjQ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)]
          refine Finset.card_bij (fun a _ => a.1)
            (fun a ha => by rcases Finset.mem_union.mp ha with h | h <;> exact Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp h).2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun v hv => by
              rcases Finset.mem_inter.mp hv with ⟨hvO, hvK⟩
              have : (⟨v, hvO⟩ : {x : V // x ∈ O}) ∈ Q ∪ Q' := hunion_univ ▸ Finset.mem_univ _
              rcases Finset.mem_union.mp this with h | h
              · exact ⟨⟨v, hvO⟩, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hvK⟩), rfl⟩
              · exact ⟨⟨v, hvO⟩, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hvK⟩), rfl⟩)
        have hev := hcomp_O_even K₁ hK1_mem
        rw [hQW, hQ'W] at hbal1 hbal2
        omega
      refine ⟨Q, Q', hdisjQ, hunion_univ, hQc, hQ'c, hQp, hQ'p, fun K hK => ?_⟩
      by_cases hKeq : K = K₁
      · exact hKeq ▸ hK1_eq
      · by_cases hoddK : ∃ v ∈ K, b v % 2 = 1
        · have hK_in : K ∈ oddComps := Finset.mem_filter.mpr ⟨hK, hoddK⟩
          -- Every odd vertex lies in `K₁ ∪ K` (since `oddComps.card ≤ 2`)!
          have hall_in : ∀ a : {v : V // v ∈ O}, a.1 ∈ K₁ ∨ a.1 ∈ K := fun a => by
            let Ka := undirComp G Finset.univ a.1
            have hKa_in : Ka ∈ oddComps := Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem _ (Finset.mem_univ a.1), a.1, self_mem_undirComp G _ a.1, (Finset.mem_filter.mp a.2).2⟩
            by_contra hnot; push Not at hnot
            have hdisj_c : ∀ C₁ ∈ undirComps G Finset.univ, ∀ C₂ ∈ undirComps G Finset.univ,
                C₁ ≠ C₂ → Disjoint C₁ C₂ := fun C₁ h1 C₂ h2 hne => by
              rcases Finset.mem_image.mp h1 with ⟨r₁, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨r₂, _, rfl⟩
              exact Finset.disjoint_left.mpr fun z hz1 hz2 => hne
                (undirComp_eq_of_reach ((mem_undirComp.mp hz1).trans (undirReach_symm (mem_undirComp.mp hz2))))
            have hne1 : Ka ≠ K₁ := fun h => hnot.1 (h ▸ self_mem_undirComp G _ a.1)
            have hne2 : Ka ≠ K := fun h => hnot.2 (h ▸ self_mem_undirComp G _ a.1)
            have h3 : ({K₁, K, Ka} : Finset (Finset V)) ⊆ oddComps := by
              intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with rfl | rfl | rfl <;> assumption
            have hcard3 : ({K₁, K, Ka} : Finset (Finset V)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨Ne.symm hKeq, hne1.symm⟩), Finset.card_pair hne2.symm]
            have hle3 : ({K₁, K, Ka} : Finset (Finset V)).card ≤ oddComps.card := Finset.card_le_card h3
            rw [hcard3] at hle3; have : oddComps.card ≤ 2 := hodd2; omega
          have hdisj_1K : Disjoint K₁ K := by
            rcases Finset.mem_image.mp hK1_mem with ⟨r₁, _, rfl⟩
            rcases Finset.mem_image.mp hK with ⟨r₂, _, rfl⟩
            exact Finset.disjoint_left.mpr fun z hz1 hz2 => hKeq
              (undirComp_eq_of_reach ((mem_undirComp.mp hz2).trans (undirReach_symm (mem_undirComp.mp hz1))))
          have hsplitQ : ∀ S : Finset {v : V // v ∈ O},
              (S.filter fun a => a.1 ∈ K₁).card + (S.filter fun a => a.1 ∈ K).card = S.card := fun S => by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun a _ h1 h2 =>
              Finset.disjoint_left.mp hdisj_1K h1 h2)]
            congr 1; ext a; simp only [Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim And.left And.left, fun ha => (hall_in a).elim (fun h => Or.inl ⟨ha, h⟩) (fun h => Or.inr ⟨ha, h⟩)⟩
          have sQ := hsplitQ Q; have sQ' := hsplitQ Q'
          omega
        · push Not at hoddK
          have e0 : (Q.filter fun a => a.1 ∈ K) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
              hoddK a.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp a.2).2
          have e1 : (Q'.filter fun a => a.1 ∈ K) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun a ha =>
              hoddK a.1 (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp a.2).2
          rw [e0, e1]
  obtain ⟨Q, Q', hQd', hQu', _, _, hQp, hQ'p, hQbal⟩ := hbal_ex
  let demand : V → ℤ := fun v => q v + if h : v ∈ O then (if ⟨v, h⟩ ∈ Q then 1 else 0) else 0
  have hd_comp0 : ∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, demand v = 0 := fun K hK => by
    have h0 := hcomp_sum0 K hK
    have hb_sum : ∑ v ∈ K, b v = 2 * (∑ v ∈ K, q v) + ((Q.filter fun a => a.1 ∈ K).card : ℤ) +
        ((Q'.filter fun a => a.1 ∈ K).card : ℤ) := by
      have h1 : ∑ v ∈ K, b v = 2 * (∑ v ∈ K, q v) + ((O ∩ K).card : ℤ) := by
        have : ∑ v ∈ K, b v = ∑ v ∈ K, (2 * q v + if v ∈ O then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun v _ => hb_eq v
        rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
        congr 1; exact_mod_cast (by congr 1; ext v; simp [and_comm] : (K.filter fun v => v ∈ O).card = (O ∩ K).card)
      have hpart : (Q.filter fun a => a.1 ∈ K).card + (Q'.filter fun a => a.1 ∈ K).card = (O ∩ K).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
          Finset.disjoint_left.mp hQd' (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)]
        refine Finset.card_bij (fun a _ => a.1)
          (fun a ha => by rcases Finset.mem_union.mp ha with h | h <;> exact Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp h).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => by
            rcases Finset.mem_inter.mp hv with ⟨hvO, hvK⟩
            have : (⟨v, hvO⟩ : {x : V // x ∈ O}) ∈ Q ∪ Q' := hQu' ▸ Finset.mem_univ _
            rcases Finset.mem_union.mp this with h | h
            · exact ⟨⟨v, hvO⟩, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hvK⟩), rfl⟩
            · exact ⟨⟨v, hvO⟩, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hvK⟩), rfl⟩)
      omega
    have hd_sum : ∑ v ∈ K, demand v = (∑ v ∈ K, q v) + ((Q.filter fun a => a.1 ∈ K).card : ℤ) := by
      dsimp only [demand]; rw [Finset.sum_add_distrib]; congr 1
      have : ∑ v ∈ K, (if h : v ∈ O then if (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q then (1 : ℤ) else 0 else 0) =
          ((K.filter fun v => ∃ h : v ∈ O, (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q).card : ℤ) := by
        calc ∑ v ∈ K, (if h : v ∈ O then if (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q then (1 : ℤ) else 0 else 0)
            = ∑ v ∈ K, (if (∃ h : v ∈ O, (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q) then (1 : ℤ) else 0) :=
              Finset.sum_congr rfl fun v _ => by
                by_cases h : v ∈ O
                · by_cases hq' : (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q <;> simp [h, hq']
                · simp [h]
          _ = ((K.filter fun v => ∃ h : v ∈ O, (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q).card : ℤ) := by
              rw [Finset.sum_boole]
      rw [this]; congr 1
      refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.choose⟩)
        (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2.choose_spec, (Finset.mem_filter.mp hv).1⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun a ha => ⟨a.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2, (Finset.mem_filter.mp ha).1⟩, rfl⟩)
    have hbalK := hQbal K hK
    omega
  obtain ⟨y, hy⟩ := exists_signed_int_flow_of_comp_sum_zero G demand hd_comp0
  let ori : A → Bool := fun a => decide (1 ≤ y a)
  refine ⟨ori, fun U hU => ?_⟩
  have hdivU : ∑ v ∈ U, demand v = (∑ a ∈ outArcs G U, y a) - (∑ a ∈ inArcs G U, y a) := by
    have : ∑ v ∈ U, demand v = ∑ v ∈ U, div G y v := Finset.sum_congr rfl fun v _ => (hy v).symm
    rw [this, sum_div_eq_sub]
  have hd_U : ∑ v ∈ U, demand v = (∑ v ∈ U, q v) + ((Q.filter fun a => a.1 ∈ U).card : ℤ) := by
    dsimp only [demand]; rw [Finset.sum_add_distrib]; congr 1
    have : ∑ v ∈ U, (if h : v ∈ O then if (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q then (1 : ℤ) else 0 else 0) =
        ((U.filter fun v => ∃ h : v ∈ O, (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q).card : ℤ) := by
      calc ∑ v ∈ U, (if h : v ∈ O then if (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q then (1 : ℤ) else 0 else 0)
          = ∑ v ∈ U, (if (∃ h : v ∈ O, (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q) then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun v _ => by
              by_cases h : v ∈ O
              · by_cases hq' : (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q <;> simp [h, hq']
              · simp [h]
        _ = ((U.filter fun v => ∃ h : v ∈ O, (⟨v, h⟩ : {x : V // x ∈ O}) ∈ Q).card : ℤ) := by
            rw [Finset.sum_boole]
    rw [this]; congr 1
    refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.choose⟩)
      (fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2.choose_spec, (Finset.mem_filter.mp hv).1⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun a ha => ⟨a.1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2, (Finset.mem_filter.mp ha).1⟩, rfl⟩)
  have hlo_bnd : 1 - ((inArcs G U).card : ℤ) ≤ ∑ v ∈ U, demand v := by
    have := hQp U hU; dsimp only [p] at this; omega
  have hhi_bnd : ∑ v ∈ U, demand v ≤ ((outArcs G U).card : ℤ) - 1 := by
    have h1 := hQ'p U hU
    have hpart : (Q.filter fun a => a.1 ∈ U).card + (Q'.filter fun a => a.1 ∈ U).card = (O ∩ U).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun a h1 h2 =>
        Finset.disjoint_left.mp hQd' (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1)]
      refine Finset.card_bij (fun a _ => a.1)
        (fun a ha => by rcases Finset.mem_union.mp ha with h | h <;> exact Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp h).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => by
          rcases Finset.mem_inter.mp hv with ⟨hvO, hvU⟩
          have : (⟨v, hvO⟩ : {x : V // x ∈ O}) ∈ Q ∪ Q' := hQu' ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp this with h | h
          · exact ⟨⟨v, hvO⟩, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hvU⟩), rfl⟩
          · exact ⟨⟨v, hvO⟩, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hvU⟩), rfl⟩)
    have hsub : ∑ v ∈ U, b v = ((outArcs G U).card : ℤ) - ((inArcs G U).card : ℤ) := by
      simpa [b] using sum_div_eq_sub G (fun _ => (1 : ℤ)) U
    have hbU : ∑ v ∈ U, b v = 2 * (∑ v ∈ U, q v) + ((O ∩ U).card : ℤ) := by
      have : ∑ v ∈ U, b v = ∑ v ∈ U, (2 * q v + if v ∈ O then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun v _ => hb_eq v
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
      congr 1; exact_mod_cast (by congr 1; ext v; simp [and_comm] : (U.filter fun v => v ∈ O).card = (O ∩ U).card)
    dsimp only [p] at h1; omega
  constructor
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ho : ∀ a ∈ outArcs G U, 1 ≤ y a := fun a ha => by
      by_contra hlt
      have hf : ori a = false := decide_eq_false hlt
      have hm : a ∈ outArcs (reorient G ori) U := by
        rw [mem_outArcs]; simp [reorient, hf, mem_outArcs.mp ha]
      rw [hemp] at hm; exact Finset.notMem_empty a hm
    have hi : ∀ a ∈ inArcs G U, y a ≤ 0 := fun a ha => by
      by_contra hgt; push Not at hgt
      have ht : ori a = true := decide_eq_true (by omega)
      have hm : a ∈ outArcs (reorient G ori) U := by
        rw [mem_outArcs]; simp [reorient, ht, (mem_inArcs.mp ha).2, (mem_inArcs.mp ha).1]
      rw [hemp] at hm; exact Finset.notMem_empty a hm
    have hso : ((outArcs G U).card : ℤ) ≤ ∑ a ∈ outArcs G U, y a := by
      simpa using Finset.sum_le_sum ho
    have hsi : ∑ a ∈ inArcs G U, y a ≤ 0 := by simpa using Finset.sum_le_sum hi
    omega
  · by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ho : ∀ a ∈ outArcs G U, y a ≤ 0 := fun a ha => by
      by_contra hgt; push Not at hgt
      have ht : ori a = true := decide_eq_true (by omega)
      have hm : a ∈ inArcs (reorient G ori) U := by
        rw [mem_inArcs]; simp [reorient, ht, (mem_outArcs.mp ha).1, (mem_outArcs.mp ha).2]
      rw [hemp] at hm; exact Finset.notMem_empty a hm
    have hi : ∀ a ∈ inArcs G U, 1 ≤ y a := fun a ha => by
      by_contra hlt
      have hf : ori a = false := decide_eq_false hlt
      have hm : a ∈ inArcs (reorient G ori) U := by
        rw [mem_inArcs]; simp [reorient, hf, mem_inArcs.mp ha]
      rw [hemp] at hm; exact Finset.notMem_empty a hm
    have hso : ∑ a ∈ outArcs G U, y a ≤ 0 := by simpa using Finset.sum_le_sum ho
    have hsi : ((inArcs G U).card : ℤ) ≤ ∑ a ∈ inArcs G U, y a := by
      simpa using Finset.sum_le_sum hi
    omega

-- Delegated to `DATG.Core.CutFlow`.
export DATG.Core.CutFlow (IsBridge bridgeComps)

/-- **Astra #117 Theorem B (Two-Component Crossing-Family Strong Orientation):**
Let `G` be a finite loopless multigraph and `𝒞` a crossing family of nonempty proper subsets of `V`
each with at least `2` boundary edges. If at most `2` connected components of `G` contain bridges,
then `G` admits an orientation with at least one outgoing and one incoming edge across every
member of `𝒞`. -/
theorem strong_crossing_orientation_le_two_bridge_comps :
    ∀ (n : ℕ) {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (G : MultiDigraph V A) (𝒞 : Finset (Finset V)),
      Fintype.card V = n →
      IsCrossingFamily 𝒞 →
      (∀ U ∈ 𝒞, U.Nonempty ∧ U ≠ Finset.univ) →
      (∀ U ∈ 𝒞, 2 ≤ (undirCut G U).card) →
      (bridgeComps G).card ≤ 2 →
      ∃ ori : A → Bool, ∀ U ∈ 𝒞,
        (outArcs (reorient G ori) U).Nonempty ∧ (inArcs (reorient G ori) U).Nonempty := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V A _ _ _ _ G 𝒞 hn h𝒞 hprop hcut2 hbc2
    classical
    by_cases hforest : ∀ a : A, IsBridge G a
    · -- Base case: every arc is a bridge, so every odd component lies in `bridgeComps G`.
      exact strong_crossing_orientation_le_two_odd G 𝒞 h𝒞 hprop hcut2
        ((Finset.card_le_card (oddComps_subset_bridgeComps_of_all_bridges G hforest)).trans hbc2)
    · -- Inductive step: pick a non-bridge arc, extract a simple cycle `S`, and contract `S`!
      push Not at hforest
      obtain ⟨a₀, ha₀_nb⟩ := hforest
      obtain ⟨L, hL, c, e, hc_inj, he_inj, hends⟩ := exists_simple_cycle_through_nonBridge G a₀ ha₀_nb
      let S : Finset V := Finset.univ.image c
      have hS_card : S.card = L := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
      have hS_ne : S.Nonempty := ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
      let G' := contractSet G S
      let V' := Option {v : V // v ∉ S}
      let A' := {a : A // ¬ (G.src a ∈ S ∧ G.tgt a ∈ S)}
      let proj : V → V' := fun v => if h : v ∈ S then none else some ⟨v, h⟩
      let expand : Finset V' → Finset V := fun X => Finset.univ.filter fun v => proj v ∈ X
      have hproj_surj : Function.Surjective proj := fun x => by
        cases x with
        | none => obtain ⟨v, hv⟩ := hS_ne; exact ⟨v, by simp [proj, hv]⟩
        | some v => exact ⟨v.1, by simp [proj, v.2]⟩
      have hexp_inter : ∀ X Y : Finset V', expand (X ∩ Y) = expand X ∩ expand Y := fun X Y => by
        ext v; simp [expand]
      have hexp_union : ∀ X Y : Finset V', expand (X ∪ Y) = expand X ∪ expand Y := fun X Y => by
        ext v; simp [expand]
      have hexp_sub : ∀ X Y : Finset V', expand X ⊆ expand Y ↔ X ⊆ Y := fun X Y => by
        constructor
        · intro h x hx; obtain ⟨v, rfl⟩ := hproj_surj x
          exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩))).2
        · intro h v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h (Finset.mem_filter.mp hv).2⟩
      have hexp_ne : ∀ X : Finset V', (expand X).Nonempty ↔ X.Nonempty := fun X => by
        constructor
        · rintro ⟨v, hv⟩; exact ⟨proj v, (Finset.mem_filter.mp hv).2⟩
        · rintro ⟨x, hx⟩; obtain ⟨v, rfl⟩ := hproj_surj x; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩⟩
      have hexp_univ : ∀ X : Finset V', expand X = Finset.univ ↔ X = Finset.univ := fun X => by
        constructor
        · intro h; ext x; obtain ⟨v, rfl⟩ := hproj_surj x
          simp [(Finset.mem_filter.mp (h ▸ Finset.mem_univ v)).2]
        · intro h; ext v; simp [expand, h]
      let 𝒞' : Finset (Finset V') := Finset.univ.filter fun X => expand X ∈ 𝒞
      have h𝒞' : IsCrossingFamily 𝒞' := fun X hX Y hY hc => by
        have hX𝒞 := (Finset.mem_filter.mp hX).2
        have hY𝒞 := (Finset.mem_filter.mp hY).2
        have hc' : Crosses (expand X) (expand Y) :=
          ⟨by rw [← hexp_inter]; exact (hexp_ne _).mpr hc.1,
           by rw [← hexp_union]; exact mt (hexp_univ _).mp hc.2.1,
           mt (hexp_sub _ _).mp hc.2.2.1,
           mt (hexp_sub _ _).mp hc.2.2.2⟩
        obtain ⟨hi, hu⟩ := h𝒞 _ hX𝒞 _ hY𝒞 hc'
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexp_inter X Y ▸ hi⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexp_union X Y ▸ hu⟩⟩
      have hprop' : ∀ X ∈ 𝒞', X.Nonempty ∧ X ≠ Finset.univ := fun X hX => by
        have ⟨h1, h2⟩ := hprop _ (Finset.mem_filter.mp hX).2
        exact ⟨(hexp_ne X).mp h1, mt (hexp_univ X).mpr h2⟩
      have hcut2' : ∀ X ∈ 𝒞', 2 ≤ (undirCut G' X).card := fun X hX => by
        have hmap : (undirCut G' X).map ⟨Subtype.val, Subtype.val_injective⟩ = undirCut G (expand X) := by
          ext a
          simp only [Core.CutFlow.undirCut, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union,
            mem_outArcs, mem_inArcs, expand, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a', _⟩, h, rfl⟩; exact h
          · intro h
            have hna : ¬ (G.src a ∈ S ∧ G.tgt a ∈ S) := by
              rintro ⟨hs, ht⟩; simp only [proj, hs, ht, dite_true] at h; tauto
            exact ⟨⟨a, hna⟩, h, rfl⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
        exact hcut2 _ (Finset.mem_filter.mp hX).2
      have hbc2' : (bridgeComps G').card ≤ 2 :=
        (bridgeComps_contractSet_card_le G S).trans hbc2
      have hcard' : Fintype.card V' < n := by
        have hsub : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        change Fintype.card (Option {v : V // v ∉ S}) < n
        rw [Fintype.card_option, hsub, hS_card, hn]
        have hle : L ≤ n := by rw [← hn, ← hS_card]; exact Finset.card_le_univ S
        omega
      obtain ⟨ori', hori'⟩ := ih _ hcard' G' 𝒞' rfl h𝒞' hprop' hcut2' hbc2'
      let ori : A → Bool := fun a =>
        if h : ¬ (G.src a ∈ S ∧ G.tgt a ∈ S) then ori' ⟨a, h⟩
        else if hC : ∃ r : Fin L, e r = a then decide (G.src a ≠ c hC.choose)
        else false
      have hori_cyc : ∀ r : Fin L,
          let nxt : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
          (reorient G ori).src (e r) = c r ∧ (reorient G ori).tgt (e r) = c nxt := by
        intro r nxt
        have hdir := hends r
        have hboth : G.src (e r) ∈ S ∧ G.tgt (e r) ∈ S := by
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1 ▸ Finset.mem_image_of_mem c (Finset.mem_univ _), h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
          · exact ⟨h1 ▸ Finset.mem_image_of_mem c (Finset.mem_univ _), h2 ▸ Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
        have hch : (⟨r, rfl⟩ : ∃ r' : Fin L, e r' = e r).choose = r :=
          he_inj (⟨r, rfl⟩ : ∃ r' : Fin L, e r' = e r).choose_spec
        have hval : ori (e r) = decide (G.src (e r) ≠ c r) := by
          dsimp only [ori]; rw [dite_eq_right (not_not.mpr hboth), dite_eq_left ⟨r, rfl⟩, hch]
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hf : ori (e r) = false := by rw [hval, h1]; simp
          exact ⟨by simp [reorient, hf]; exact h1, by simp [reorient, hf]; exact h2⟩
        · have hne : c nxt ≠ c r := fun h => by
            have := congrArg Fin.val (hc_inj h)
            have hrL := r.isLt
            by_cases hlt : r.1 + 1 < L
            · have hv : (r.1 + 1) % L = r.1 + 1 := Nat.mod_eq_of_lt hlt
              change (r.1 + 1) % L = r.1 at this; rw [hv] at this; omega
            · have hlast : r.1 + 1 = L := by omega
              have hv : (r.1 + 1) % L = 0 := by rw [hlast, Nat.mod_self]
              change (r.1 + 1) % L = r.1 at this; rw [hv] at this; omega
          have ht : ori (e r) = true := by rw [hval, h1]; exact decide_eq_true hne
          exact ⟨by simp [reorient, ht]; exact h2, by simp [reorient, ht]; exact h1⟩
      refine ⟨ori, fun U hU => ?_⟩
      by_cases hsplit : (∃ r₁ : Fin L, c r₁ ∈ U) ∧ (∃ r₂ : Fin L, c r₂ ∉ U)
      · rcases hsplit with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
        have hex_cross : ∀ (P : V → Prop) (s t : Fin L), P (c s) → ¬ P (c t) →
            ∃ r : Fin L, P (c r) ∧ ¬ P (c ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
          intro P s t hs ht; by_contra hall
          have hstep : ∀ r : Fin L, P (c r) → P (c ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
            intro r hr; by_contra hnot; exact hall ⟨r, hr, hnot⟩
          have hwalk : ∀ k : ℕ, P (c ⟨(s.1 + k) % L, Nat.mod_lt _ (by omega)⟩) := fun k => by
            induction k with
            | zero => convert hs using 2; exact Fin.ext (by simpa using Nat.mod_eq_of_lt s.isLt)
            | succ k ihk =>
              have hmod : ((s.1 + k) % L + 1) % L = (s.1 + (k + 1)) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              convert hstep ⟨(s.1 + k) % L, Nat.mod_lt _ (by omega)⟩ ihk using 2
              exact Fin.ext hmod.symm
          have hreach := hwalk (t.1 + L - s.1)
          have hmod2 : (s.1 + (t.1 + L - s.1)) % L = t.1 := by
            rw [show s.1 + (t.1 + L - s.1) = t.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
          exact ht (by convert hreach using 2; exact Fin.ext hmod2.symm)
        obtain ⟨ro, hro1, hro2⟩ := hex_cross (· ∈ U) r₁ r₂ hr₁ hr₂
        obtain ⟨ri, hri1, hri2⟩ := hex_cross (· ∉ U) r₂ r₁ hr₂ (not_not.mpr hr₁)
        exact ⟨⟨e ro, mem_outArcs.mpr ⟨(hori_cyc ro).1.symm ▸ hro1, (hori_cyc ro).2.symm ▸ hro2⟩⟩,
               ⟨e ri, mem_inArcs.mpr ⟨(hori_cyc ri).1.symm ▸ hri1, (hori_cyc ri).2.symm ▸ not_not.mp hri2⟩⟩⟩
      · -- `U` does not split `S`, so `U = expand X` for some `X ∈ 𝒞'`.
        have hconst : (∀ v ∈ S, v ∈ U) ∨ (∀ v ∈ S, v ∉ U) := by
          by_cases h : ∃ r₁ : Fin L, c r₁ ∈ U
          · left; intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
            by_contra hnot; exact hsplit ⟨h, ⟨r, hnot⟩⟩
          · right; push Not at h; intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩; exact h r
        let X : Finset V' := Finset.univ.filter fun x =>
          match x with
          | none => ∀ v ∈ S, v ∈ U
          | some v => v.1 ∈ U
        have hexp_eq : expand X = U := by
          ext v; simp only [expand, X, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hv : v ∈ S
          · simp only [proj, hv, dite_true]
            rcases hconst with hall | hnone
            · exact ⟨fun _ => hall v hv, fun _ => hall⟩
            · exact ⟨fun h => absurd (h v hv) (hnone v hv), fun h => absurd h (hnone v hv)⟩
          · simp [proj, hv]
        have hX𝒞' : X ∈ 𝒞' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexp_eq.symm ▸ hU⟩
        obtain ⟨⟨ao, hao⟩, ⟨ai, hai⟩⟩ := hori' X hX𝒞'
        have hlift_o : (reorient G ori).src ao.1 ∈ U ∧ (reorient G ori).tgt ao.1 ∉ U := by
          have ho : ori ao.1 = ori' ao := by dsimp only [ori]; exact dite_eq_left ao.2
          have h := mem_outArcs.mp hao
          rw [← hexp_eq]
          cases hori_v : ori' ao <;> simp [reorient, ho, hori_v, expand, G', contractSet, proj] at h ⊢ <;> exact h
        have hlift_i : (reorient G ori).src ai.1 ∉ U ∧ (reorient G ori).tgt ai.1 ∈ U := by
          have hi : ori ai.1 = ori' ai := by dsimp only [ori]; exact dite_eq_left ai.2
          have h := mem_inArcs.mp hai
          rw [← hexp_eq]
          cases hori_v : ori' ai <;> simp [reorient, hi, hori_v, expand, G', contractSet, proj] at h ⊢ <;> exact h
        exact ⟨⟨ao.1, mem_outArcs.mpr hlift_o⟩, ⟨ai.1, mem_inArcs.mpr hlift_i⟩⟩

/-- **Astra #117 Theorem B — Exact Unweighted Woodall `k = 3` from a Two-Component Bridge Peel:**
If `J₁` is a `(1, 2)`-peel of a finite loopless digraph `D` (i.e., `J₁` is a dijoin and every dicut
of `D` has at least `2` arcs outside `J₁`) whose residual support `D \ J₁` has at most `2`
connected components containing bridges, then `D` admits **3 pairwise edge-disjoint dijoins**. -/
theorem twoComponent_bridge_peel_woodall_k3 [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (J₁ : Finset A)
    (hJ₁ : IsDijoin D J₁)
    (hres2 : ∀ U : Finset V, IsDicutShore D U → 2 ≤ ((dicut D U) \ J₁).card)
    (hbc2 : (bridgeComps
      ({ src := fun a : {a : A // a ∉ J₁} => D.src a.1
         tgt := fun a : {a : A // a ∉ J₁} => D.tgt a.1
         loopless := fun a => D.loopless a.1 } : MultiDigraph V {a : A // a ∉ J₁})).card ≤ 2) :
    HasDijoinPacking D (fun _ => 1) 3 := by
  let G : MultiDigraph V {a : A // a ∉ J₁} :=
    { src := fun a => D.src a.1, tgt := fun a => D.tgt a.1, loopless := fun a => D.loopless a.1 }
  have hcut2 : ∀ U ∈ dicutShores D, 2 ≤ (undirCut G U).card := fun U hU => by
    have hU' := mem_dicutShores.mp hU
    have hmap : (undirCut G U).map ⟨Subtype.val, Subtype.val_injective⟩ = (dicut D U) \ J₁ := by
      ext a; simp only [Core.CutFlow.undirCut, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union,
        mem_outArcs, mem_inArcs, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨a', hna⟩, h1 | h2, rfl⟩
        · exact ⟨⟨h1.1, h1.2⟩, hna⟩
        · exfalso; have hin : a' ∈ inArcs D U := mem_inArcs.mpr h2; rw [hU'.2.2] at hin; exact Finset.notMem_empty _ hin
      · rintro ⟨h1, hna⟩; exact ⟨⟨a, hna⟩, Or.inl h1, rfl⟩
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
    exact hres2 U hU'
  obtain ⟨ori, hori⟩ :=
    strong_crossing_orientation_le_two_bridge_comps (Fintype.card V) G (dicutShores D) rfl
      (isCrossingFamily_dicutShores D) (fun U hU => ⟨(mem_dicutShores.mp hU).1, (mem_dicutShores.mp hU).2.1⟩)
      hcut2 hbc2
  let J₂ : Finset A := (Finset.univ.filter fun a : {a : A // a ∉ J₁} => ori a = false).map ⟨Subtype.val, Subtype.val_injective⟩
  let J₃ : Finset A := (Finset.univ.filter fun a : {a : A // a ∉ J₁} => ori a = true).map ⟨Subtype.val, Subtype.val_injective⟩
  have hJ₂ : IsDijoin D J₂ := fun U hU => by
    obtain ⟨a, ha⟩ := (hori U (mem_dicutShores.mpr hU)).1
    have h := mem_outArcs.mp ha
    cases ho : ori a
    · simp only [reorient, ho, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩,
        mem_outArcs.mpr h⟩⟩
    · simp only [reorient, ho, ↓reduceIte] at h
      have hin : a.1 ∈ inArcs D U := mem_inArcs.mpr ⟨h.2, h.1⟩
      rw [hU.2.2] at hin; exact absurd hin (Finset.notMem_empty _)
  have hJ₃ : IsDijoin D J₃ := fun U hU => by
    obtain ⟨a, ha⟩ := (hori U (mem_dicutShores.mpr hU)).2
    have h := mem_inArcs.mp ha
    cases ho : ori a
    · simp only [reorient, ho, Bool.false_eq_true, ↓reduceIte] at h
      have hin : a.1 ∈ inArcs D U := mem_inArcs.mpr h
      rw [hU.2.2] at hin; exact absurd hin (Finset.notMem_empty _)
    · simp only [reorient, ho, ↓reduceIte] at h
      exact ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩,
        mem_outArcs.mpr ⟨h.2, h.1⟩⟩⟩
  refine ⟨fun i => if i = 0 then J₁ else if i = 1 then J₂ else J₃, fun i => ?_, fun a => ?_⟩
  · fin_cases i; exact hJ₁; exact hJ₂; exact hJ₃
  · rw [Fin.sum_univ_three]
    by_cases h1 : a ∈ J₁
    · have h2 : a ∉ J₂ := fun h => by rcases Finset.mem_map.mp h with ⟨b, _, rfl⟩; exact b.2 h1
      have h3 : a ∉ J₃ := fun h => by rcases Finset.mem_map.mp h with ⟨b, _, rfl⟩; exact b.2 h1
      simp [h1, h2, h3]
    · cases ho : ori ⟨a, h1⟩
      · have h2 : a ∈ J₂ := Finset.mem_map.mpr ⟨⟨a, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩
        have h3 : a ∉ J₃ := fun h => by rcases Finset.mem_map.mp h with ⟨b, hb, hba⟩; have hb' : b = ⟨a, h1⟩ := Subtype.ext hba; rw [hb'] at hb; have := (Finset.mem_filter.mp hb).2; simp [ho] at this
        simp [h1, h2, h3]
      · have h2 : a ∉ J₂ := fun h => by rcases Finset.mem_map.mp h with ⟨b, hb, hba⟩; have hb' : b = ⟨a, h1⟩ := Subtype.ext hba; rw [hb'] at hb; have := (Finset.mem_filter.mp hb).2; simp [ho] at this
        have h3 : a ∈ J₃ := Finset.mem_map.mpr ⟨⟨a, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩
        simp [h1, h2, h3]

/-- **Astra #117 Theorem B — Weighted Zero-Capacity-Safe Extension:**
For ANY capacity vector `w : A → ℕ` (allowing zero-capacity arcs), if `f₁ ≤ w` is a dijoin unit
flow whose residual `w - f₁` has value `≥ 2` on every dicut of `D` and whose positive residual
support has at most `2` components containing bridges, then `(D, w)` packs `3` dijoins. -/
theorem twoComponent_bridge_peel_weighted_woodall_k3 [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (w f₁ : A → ℕ)
    (hf₁_le : ∀ a, f₁ a ≤ w a)
    (hf₁_dj : ∀ U : Finset V, IsDicutShore D U → 1 ≤ ∑ a ∈ dicut D U, f₁ a)
    (hres2 : ∀ U : Finset V, IsDicutShore D U → 2 ≤ ∑ a ∈ dicut D U, (w a - f₁ a))
    (hbc2 : (bridgeComps
      ({ src := fun a : {a : A // 0 < w a - f₁ a} => D.src a.1
         tgt := fun a : {a : A // 0 < w a - f₁ a} => D.tgt a.1
         loopless := fun a => D.loopless a.1 } : MultiDigraph V {a : A // 0 < w a - f₁ a})).card ≤ 2) :
    HasDijoinPacking D w 3 := by
  let A_res := Σ a : {a : A // 0 < w a - f₁ a}, Fin (w a.1 - f₁ a)
  let G : MultiDigraph V A_res :=
    { src := fun p => D.src p.1.1, tgt := fun p => D.tgt p.1.1, loopless := fun p => D.loopless p.1.1 }
  let Gsup : MultiDigraph V {a : A // 0 < w a - f₁ a} :=
    { src := fun a => D.src a.1, tgt := fun a => D.tgt a.1, loopless := fun a => D.loopless a.1 }
  have hcut2 : ∀ U ∈ dicutShores D, 2 ≤ (undirCut G U).card := fun U hU => by
    have hU' := mem_dicutShores.mp hU
    have hcard_eq : (undirCut G U).card = ∑ a ∈ dicut D U, (w a - f₁ a) := by
      have hfilt : undirCut G U = Finset.univ.filter fun p : A_res => p.1.1 ∈ dicut D U := by
        ext p; simp only [Core.CutFlow.undirCut, Finset.mem_union, mem_outArcs, mem_inArcs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (h | h); exact h
          exfalso; have hm : p.1.1 ∈ inArcs D U := mem_inArcs.mpr h; rw [hU'.2.2] at hm; exact Finset.notMem_empty _ hm
        · exact Or.inl
      rw [hfilt]
      calc (Finset.univ.filter fun p : A_res => p.1.1 ∈ dicut D U).card
          = ∑ a : {a : A // 0 < w a - f₁ a}, if a.1 ∈ dicut D U then (w a.1 - f₁ a.1) else 0 := by
            rw [Finset.card_filter, Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a.1 ∈ dicut D U <;> simp [ha]
        _ = ∑ a ∈ dicut D U, (w a - f₁ a) := by
            rw [← Finset.sum_filter]
            calc ∑ a ∈ Finset.univ.filter (fun a : {a : A // 0 < w a - f₁ a} => a.1 ∈ dicut D U), (w a.1 - f₁ a.1)
                = ∑ a ∈ (dicut D U).filter (fun a => 0 < w a - f₁ a), (w a - f₁ a) :=
                  Finset.sum_bij (fun a _ => a.1)
                    (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩)
                    (fun _ _ _ _ h => Subtype.ext h)
                    (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).1⟩, rfl⟩)
                    (fun _ _ => rfl)
              _ = ∑ a ∈ dicut D U, (w a - f₁ a) :=
                  Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => by
                    simp only [Finset.mem_filter, ha, true_and, not_lt] at hna; omega
    rw [hcard_eq]; exact hres2 U hU'
  have hbc_eq : (bridgeComps G).card ≤ 2 :=
    (Finset.card_le_card
      (bridgeComps_parallelExpand_subset Gsup (fun a => w a.1 - f₁ a.1) (fun a => a.2))).trans hbc2
  obtain ⟨ori, hori⟩ :=
    strong_crossing_orientation_le_two_bridge_comps (Fintype.card V) G (dicutShores D) rfl
      (isCrossingFamily_dicutShores D) (fun U hU => ⟨(mem_dicutShores.mp hU).1, (mem_dicutShores.mp hU).2.1⟩)
      hcut2 hbc_eq
  let J₁ : Finset A := Finset.univ.filter fun a => 0 < f₁ a
  let J₂ : Finset A := (Finset.univ.filter fun p : A_res => ori p = false).image fun p => p.1.1
  let J₃ : Finset A := (Finset.univ.filter fun p : A_res => ori p = true).image fun p => p.1.1
  have hJ₁ : IsDijoin D J₁ := fun U hU => by
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ a ∈ dicut D U, f₁ a ≠ 0 by have := hf₁_dj U hU; omega)
    exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩, ha⟩⟩
  have hJ₂ : IsDijoin D J₂ := fun U hU => by
    obtain ⟨p, hp⟩ := (hori U (mem_dicutShores.mpr hU)).1
    have h := mem_outArcs.mp hp
    cases ho : ori p
    · simp only [reorient, ho, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨p.1.1, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩,
        mem_outArcs.mpr h⟩⟩
    · simp only [reorient, ho, ↓reduceIte] at h
      have hin : p.1.1 ∈ inArcs D U := mem_inArcs.mpr ⟨h.2, h.1⟩
      rw [hU.2.2] at hin; exact absurd hin (Finset.notMem_empty _)
  have hJ₃ : IsDijoin D J₃ := fun U hU => by
    obtain ⟨p, hp⟩ := (hori U (mem_dicutShores.mpr hU)).2
    have h := mem_inArcs.mp hp
    cases ho : ori p
    · simp only [reorient, ho, Bool.false_eq_true, ↓reduceIte] at h
      have hin : p.1.1 ∈ inArcs D U := mem_inArcs.mpr h
      rw [hU.2.2] at hin; exact absurd hin (Finset.notMem_empty _)
    · simp only [reorient, ho, ↓reduceIte] at h
      exact ⟨p.1.1, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩,
        mem_outArcs.mpr ⟨h.2, h.1⟩⟩⟩
  refine ⟨fun i => if i = 0 then J₁ else if i = 1 then J₂ else J₃, fun i => ?_, fun a => ?_⟩
  · fin_cases i; exact hJ₁; exact hJ₂; exact hJ₃
  · rw [Fin.sum_univ_three]
    have h1_le : (if a ∈ J₁ then 1 else 0) ≤ f₁ a := by
      simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h <;> omega
    have h23_le : (if a ∈ J₂ then 1 else 0) + (if a ∈ J₃ then 1 else 0) ≤ w a - f₁ a := by
      by_cases hp : 0 < w a - f₁ a
      · have h2 : a ∈ J₂ → 1 ≤ (Finset.univ.filter fun p : A_res => p.1.1 = a ∧ ori p = false).card := fun ha => by
          rcases Finset.mem_image.mp ha with ⟨p, hp', hpeq⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq, (Finset.mem_filter.mp hp').2⟩⟩
        have h3 : a ∈ J₃ → 1 ≤ (Finset.univ.filter fun p : A_res => p.1.1 = a ∧ ori p = true).card := fun ha => by
          rcases Finset.mem_image.mp ha with ⟨p, hp', hpeq⟩
          exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpeq, (Finset.mem_filter.mp hp').2⟩⟩
        have hsum_card : (Finset.univ.filter fun p : A_res => p.1.1 = a ∧ ori p = false).card +
            (Finset.univ.filter fun p : A_res => p.1.1 = a ∧ ori p = true).card = w a - f₁ a := by
          let S_a : Finset A_res := Finset.univ.filter fun p : A_res => p.1.1 = a
          have hEqU : (Finset.univ.filter fun p : A_res => p.1.1 = a ∧ ori p = false) ∪
              (Finset.univ.filter fun p : A_res => p.1.1 = a ∧ ori p = true) = S_a := by
            ext p; simp only [Finset.mem_union, S_a, Finset.mem_filter, Finset.mem_univ, true_and]
            cases ori p <;> simp
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun p _ h1 h2 => by simp [h1.2] at h2), hEqU]
          have hSa_eq : S_a = Finset.univ.image (fun k : Fin (w a - f₁ a) => (⟨⟨a, hp⟩, k⟩ : A_res)) := by
            ext p; simp only [S_a, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hpa
              cases p with | mk a' k' =>
                dsimp only at hpa
                have ha' : a' = ⟨a, hp⟩ := Subtype.ext hpa
                subst ha'
                exact ⟨k', rfl⟩
            · rintro ⟨k, rfl⟩; rfl
          rw [hSa_eq, Finset.card_image_of_injective _ (fun k₁ k₂ h => by
            cases h; rfl), Finset.card_univ, Fintype.card_fin]
        by_cases ha2 : a ∈ J₂ <;> by_cases ha3 : a ∈ J₃
        · have := h2 ha2; have := h3 ha3; simp [ha2, ha3]; omega
        · have := h2 ha2; simp [ha2, ha3]; omega
        · have := h3 ha3; simp [ha2, ha3]; omega
        · simp [ha2, ha3]
      · have h2 : a ∉ J₂ := fun h => by rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact hp p.1.2
        have h3 : a ∉ J₃ := fun h => by rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩; exact hp p.1.2
        simp [h2, h3]
    have hle := hf₁_le a; by_cases h1 : a ∈ J₁ <;> simp [h1] at h1_le ⊢ <;> omega

end TheoremB

/-! ## Section 4: Helium B3 Proposition 7 — Planar `bc = 0` Induced Acyclic Partition -/

section PlanarBCZero

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The residual dual multigraph `G* \ J*` (excluding primal bridges, which are dual loops). -/
def dualRes (M : OrientedCombMap D) (J : Finset M.FwdDarts) :
    MultiDigraph M.Face {a : M.NonBridgeDarts // a.1 ∉ J} where
  src a := M.dualMultiDigraph.src a.1
  tgt a := M.dualMultiDigraph.tgt a.1
  loopless a := M.dualMultiDigraph.loopless a.1

/-- Helper: reorient an `OrientedCombMap` on a chosen subset of edges without changing `toCombMap`. -/
private def reorientMap (M : OrientedCombMap D) (swap : D → Bool)
    (hswap_α : ∀ d : D, swap (M.α d) = swap d) : OrientedCombMap D where
  toCombMap := M.toCombMap
  dir d := xor (M.dir d) (swap d)
  dir_α d := by rw [M.dir_α, hswap_α]; cases M.dir d <;> cases swap d <;> rfl

/-- Helper: given `e ∉ J` in a connected planar loopless oriented map whose endpoints lie in the
same undirected component of `(M.Vertex, J)`, produce a reorientation `M'` and a dual dicut shore
`U` separating `faceOf e.1` from `faceOf (α e.1)` whose crossing edges all lie in `J ∪ {e}`. -/
private theorem exists_dual_cut_separating_of_same_undirComp (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (J : Finset M.FwdDarts) (e : M.FwdDarts) (he_notJ : e ∉ J)
    (hreach : UndirReach (orientedToMultiDigraph M hloop) J (M.src e) (M.tgt e)) :
    ∃ (U : Finset M.Face),
      M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U ∧
      (∀ (a : M.FwdDarts), a ∉ J → a ≠ e →
        ¬ (M.faceOf a.1 ∈ U ∧ M.faceOf (M.α a.1) ∉ U) ∧
        ¬ (M.faceOf a.1 ∉ U ∧ M.faceOf (M.α a.1) ∈ U)) := by
  let MD := orientedToMultiDigraph M hloop
  have hPex : ∃ len : ℕ, ∃ (vs : List M.Vertex) (es : List M.FwdDarts),
      vs.length = len + 1 ∧ es.length = len ∧
      vs.head? = some (M.tgt e) ∧ vs.getLast? = some (M.src e) ∧
      (∀ a ∈ es, a ∈ J) ∧
      ∀ (i : ℕ) (hi : i < es.length) (hv : i + 1 < vs.length),
        (M.src (es[i]'hi) = vs[i]'(by omega) ∧ M.tgt (es[i]'hi) = vs[i + 1]'hv) ∨
        (M.src (es[i]'hi) = vs[i + 1]'hv ∧ M.tgt (es[i]'hi) = vs[i]'(by omega)) := by
    suffices h : ∀ v : M.Vertex, UndirReach MD J (M.tgt e) v →
        ∃ (len : ℕ) (vs : List M.Vertex) (es : List M.FwdDarts),
          vs.length = len + 1 ∧ es.length = len ∧
          vs.head? = some (M.tgt e) ∧ vs.getLast? = some v ∧
          (∀ a ∈ es, a ∈ J) ∧
          ∀ (i : ℕ) (hi : i < es.length) (hv : i + 1 < vs.length),
            (M.src (es[i]'hi) = vs[i]'(by omega) ∧ M.tgt (es[i]'hi) = vs[i + 1]'hv) ∨
            (M.src (es[i]'hi) = vs[i + 1]'hv ∧ M.tgt (es[i]'hi) = vs[i]'(by omega)) from
      h (M.src e) (undirReach_symm hreach)
    intro v hv
    induction hv with
    | refl => exact ⟨0, [M.tgt e], [], rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @tail x y _ hs ih =>
      rcases hs with ⟨b, hb, hd⟩
      obtain ⟨len, vs, es, hvl, hel, hvh, hvlst, hJ', hadj⟩ := ih
      refine ⟨len + 1, vs ++ [y], es ++ [b], by simp [hvl], by simp [hel],
        by rw [List.head?_append_of_ne_nil vs (List.ne_nil_of_length_pos (by omega)), hvh], by simp,
        fun a ha => by rcases List.mem_append.mp ha with h | h; exact hJ' a h; simp at h; rwa [h],
        fun i hi hv => by
          by_cases hlt : i < len
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            exact hadj i (by omega) (by omega)
          · have hi_eq : i = len := by simp [hel] at hi; omega
            have hne_v : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hlst : vs.getLast? = some (vs[vs.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_some_getLast hne_v, List.getLast_eq_getElem]
            rw [hvlst] at hlst
            have hvx : vs[len]'(by omega) = x := by simpa [hvl] using Option.some.inj hlst.symm
            subst hi_eq
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hel, hvl, Nat.sub_self, List.getElem_singleton, hvx]
            exact hd⟩
  let len := @Nat.find _ (Classical.decPred _) hPex
  obtain ⟨vs, es, hvl, hel, hvh, hvlst, hJ', hadj⟩ := @Nat.find_spec _ (Classical.decPred _) hPex
  have hnodup : ∀ i j : ℕ, (hi : i < vs.length) → (hj : j < vs.length) → vs[i]'hi = vs[j]'hj → i = j := by
    intro i j hi hj heq; by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne_ij) (by omega)
    let vs' := vs.take (i + 1) ++ vs.drop (j + 1)
    let es' := es.take i ++ es.drop j
    have hv'_len : vs'.length = (len - (j - i)) + 1 := by
      simp [vs', List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ vs.length)]; omega
    have he'_len : es'.length = len - (j - i) := by
      simp [es', List.length_take, List.length_drop, Nat.min_eq_left (by omega : i ≤ es.length)]; omega
    have hv'_h : vs'.head? = some (M.tgt e) := by
      rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
          List.head?_take, ite_eq_right (by omega), hvh]
    have hv'_l : vs'.getLast? = some (M.src e) := by
      by_cases hlast : j + 1 = vs.length
      · have hd : vs.drop (j + 1) = [] := by simp [List.drop_eq_nil_iff]; omega
        rw [show vs' = vs.take (i + 1) from by simp [vs', hd],
            List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
            List.getLast_eq_getElem]
        have h1 : vs.getLast? = some (vs[j]'hj) := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
          simp [show vs.length - 1 = j by omega]
        rw [hvlst] at h1
        have hmin : (vs.take (i + 1)).length = i + 1 := by simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ vs.length)]
        have hjt : vs[j]'hj = M.src e := Option.some.inj h1.symm
        have hval : (vs.take (i + 1))[(vs.take (i + 1)).length - 1]'(by rw [hmin]; omega) = M.src e := by
          rw [List.getElem_take]; convert heq.trans hjt using 2; omega
        rw [hval]
      · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
            List.getLast?_drop, ite_eq_right (by omega), hvlst]
    refine @Nat.find_min _ (Classical.decPred _) hPex (len - (j - i)) (by omega)
      ⟨vs', es', hv'_len, he'_len, hv'_h, hv'_l, fun a ha => by
        rcases List.mem_append.mp ha with h | h
        · exact hJ' a (List.mem_of_mem_take h)
        · exact hJ' a (List.mem_of_mem_drop h), fun r hr hv => ?_⟩
    have htl_v : (vs.take (i + 1)).length = i + 1 := by simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ vs.length)]
    have htl_e : (es.take i).length = i := by simp [List.length_take, Nat.min_eq_left (by omega : i ≤ es.length)]
    by_cases h1 : r < i
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take, List.getElem_take]; exact hadj r (by omega) (by omega)
    · by_cases h2 : r = i
      · subst h2
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_take, List.getElem_drop]
        simpa [htl_e, htl_v, heq] using hadj j (by omega) (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop, List.getElem_drop]
        have h := hadj (j + (r - i)) (by omega) (by omega)
        have e1' : j + (r - (es.take i).length) = j + (r - i) := by rw [htl_e]
        have e2 : j + 1 + (r + 1 - (vs.take (i + 1)).length) = j + (r - i) + 1 := by rw [htl_v]; omega
        have e2' : j + 1 + (r - (vs.take (i + 1)).length) = j + (r - i) := by rw [htl_v]; omega
        simp only [e1', e2', e2]; exact h
  let L : ℕ := len + 1
  let c : Fin L → M.Vertex := fun r => vs[r.1]'(by have := r.isLt; omega)
  let cyc : Fin L → M.FwdDarts := fun r => if h : r.1 < len then es[r.1]'(by omega) else e
  have hc_inj : Function.Injective c := fun r₁ r₂ h =>
    Fin.ext (hnodup r₁.1 r₂.1 (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h)
  have hcyc_ne : Function.Injective cyc := by
    intro r₁ r₂ h
    by_cases h1 : r₁.1 < len <;> by_cases h2 : r₂.1 < len
    · simp only [cyc, h1, h2, dite_true] at h
      have ha1 := hadj r₁.1 (by omega) (by omega); have ha2 := hadj r₂.1 (by omega) (by omega); rw [← h] at ha2
      rcases ha1 with ⟨s1, t1⟩ | ⟨s1, t1⟩ <;> rcases ha2 with ⟨s2, t2⟩ | ⟨s2, t2⟩
      · exact Fin.ext (hnodup r₁.1 r₂.1 (by omega) (by omega) (s1.symm.trans s2))
      · have p1 := hnodup r₁.1 (r₂.1 + 1) (by omega) (by omega) (s1.symm.trans s2)
        have p2 := hnodup (r₁.1 + 1) r₂.1 (by omega) (by omega) (t1.symm.trans t2); omega
      · have p1 := hnodup (r₁.1 + 1) r₂.1 (by omega) (by omega) (s1.symm.trans s2)
        have p2 := hnodup r₁.1 (r₂.1 + 1) (by omega) (by omega) (t1.symm.trans t2); omega
      · have := hnodup (r₁.1 + 1) (r₂.1 + 1) (by omega) (by omega) (s1.symm.trans s2); exact Fin.ext (by omega)
    · simp only [cyc, h1, h2, dite_true, dite_false] at h
      exact absurd (h ▸ hJ' _ (List.getElem_mem _)) he_notJ
    · simp only [cyc, h1, h2, dite_true, dite_false] at h
      exact absurd (h.symm ▸ hJ' _ (List.getElem_mem _)) he_notJ
    · exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
  have hcyc_ends : ∀ r : Fin L,
      let nxt : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
      (M.src (cyc r) = c r ∧ M.tgt (cyc r) = c nxt) ∨ (M.src (cyc r) = c nxt ∧ M.tgt (cyc r) = c r) := by
    intro r nxt
    by_cases h1 : r.1 < len
    · simpa [cyc, c, nxt, h1, Nat.mod_eq_of_lt (by omega : r.1 + 1 < L)] using hadj r.1 (by omega) (by omega)
    · have hr_eq : r.1 = len := by have := r.isLt; omega
      have h0 : vs[0]'(by omega) = M.tgt e := by
        have := List.head?_eq_getElem? (l := vs); rw [List.getElem?_eq_getElem (by omega), hvh] at this
        exact Option.some.inj this.symm
      have hl : vs[len]'(by omega) = M.src e := by
        have h1' : vs.getLast? = some (vs[vs.length - 1]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
        rw [hvlst] at h1'; have := Option.some.inj h1'.symm; convert this using 2; omega
      exact Or.inl (by simp [cyc, c, nxt, hr_eq, show (len + 1) % L = 0 by simp [L], h0, hl])
  let cycD : Fin L → D := fun r => if M.src (cyc r) = c r then (cyc r).1 else M.α (cyc r).1
  have hcycD_s : ∀ r : Fin L, M.vertOf (cycD r) = c r := fun r => by
    dsimp only [cycD]; split_ifs with h
    · exact h
    · rcases hcyc_ends r with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 h
      · exact h2
  have hcycD_t : ∀ r : Fin L, M.vertOf (M.α (cycD r)) = c ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := fun r => by
    dsimp only [cycD]; split_ifs with h
    · rcases hcyc_ends r with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · exfalso; exact hloop (cyc r) (h.trans h2.symm)
    · rw [M.α_invol]
      rcases hcyc_ends r with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact absurd h1 h
      · exact h1
  let swapEdge : D → Bool := fun d => decide (∃ r : Fin L, (d = (cyc r).1 ∨ d = M.α (cyc r).1) ∧ M.src (cyc r) ≠ c r)
  have hswapEdge_α : ∀ d : D, swapEdge (M.α d) = swapEdge d := fun d => by
    apply decide_eq_decide.mpr
    constructor <;> rintro ⟨r, h1 | h2, hne⟩
    · exact ⟨r, Or.inr (by simpa [M.α_invol] using congrArg M.α h1), hne⟩
    · exact ⟨r, Or.inl (by simpa [M.α_invol] using congrArg M.α h2), hne⟩
    · exact ⟨r, Or.inr (by simpa [M.α_invol] using congrArg M.α h1), hne⟩
    · exact ⟨r, Or.inl (by simpa [M.α_invol] using congrArg M.α h2), hne⟩
  let M' : OrientedCombMap D := reorientMap M swapEdge hswapEdge_α
  have hcycD_fwd : ∀ r : Fin L, M'.dir (cycD r) = true := fun r => by
    have huniq : ∀ r' : Fin L, (cycD r = (cyc r').1 ∨ cycD r = M.α (cyc r').1) → r' = r := by
      intro r' hor
      have h1 : M.edgeOf (cyc r).1 = M.edgeOf (cyc r').1 := by
        apply orbitOf_eq_iff.mpr
        have ha : M.α.SameCycle (cycD r) (cyc r).1 := by
          dsimp only [cycD]; split_ifs
          · exact Equiv.Perm.SameCycle.refl _ _
          · exact ⟨1, by simp [M.α_invol]⟩
        have hb : M.α.SameCycle (cycD r) (cyc r').1 := by
          rcases hor with heq | heq
          · rw [heq]
          · rw [heq]; exact ⟨1, by simp [M.α_invol]⟩
        exact ha.symm.trans hb
      have h2 : cyc r = cyc r' := by
        rcases (sameCycle_iff_exists_nat_pow M.α (cyc r).1 (cyc r').1).mp (orbitOf_eq_iff.mp h1) with ⟨k, hk⟩
        have hpow : ∀ n : ℕ, (M.α ^ n) (cyc r).1 = (cyc r).1 ∨ (M.α ^ n) (cyc r).1 = M.α (cyc r).1 := fun n => by
          induction n with | zero => left; simp | succ n ihn =>
            rw [pow_succ', Equiv.Perm.mul_apply]; rcases ihn with p | p
            · right; rw [p]
            · left; rw [p, M.α_invol]
        rcases hpow k with p | p
        · exact Subtype.ext (p.symm.trans hk)
        · exfalso; have := M.dir_α (cyc r).1; rw [← p, hk, (cyc r').2, (cyc r).2] at this; simp at this
      exact (hcyc_ne h2).symm
    dsimp only [M', reorientMap, cycD]
    split_ifs with h
    · have hsw : swapEdge (cyc r).1 = false := decide_eq_false fun ⟨r', hor, hne⟩ => by
        have hr' : r' = r := huniq r' (by simpa [cycD, h] using hor)
        exact hne (hr' ▸ h)
      rw [hsw, (cyc r).2]; rfl
    · have hsw : swapEdge (M.α (cyc r).1) = true := decide_eq_true ⟨r, Or.inr rfl, h⟩
      rw [hsw, M.dir_α, (cyc r).2]; rfl
  let C' : Finset M'.FwdDarts := Finset.univ.image fun r : Fin L => (⟨cycD r, hcycD_fwd r⟩ : M'.FwdDarts)
  have hC'_simple : M'.IsSimpleDicycle C' := by
    have hout : ∀ v : M'.Vertex, M'.outDegC C' v = if ∃ r : Fin L, c r = v then 1 else 0 := fun v => by
      by_cases hex : ∃ r : Fin L, c r = v
      · obtain ⟨r₀, hr₀⟩ := hex
        have hflt : C'.filter (fun f' => M'.src f' = v) = {⟨cycD r₀, hcycD_fwd r₀⟩} := by
          ext f'; simp only [C', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨r, rfl⟩, hs⟩; have : c r = c r₀ := (hcycD_s r).symm.trans (hs.trans hr₀.symm)
            rw [hc_inj this]
          · rintro rfl; exact ⟨⟨r₀, rfl⟩, (hcycD_s r₀).trans hr₀⟩
        rw [OrientedCombMap.outDegC, hflt, Finset.card_singleton, ite_eq_left ⟨r₀, hr₀⟩]
      · have hflt : C'.filter (fun f' => M'.src f' = v) = ∅ := by
          ext f'; simp only [C', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨r, rfl⟩, hs⟩; exact hex ⟨r, (hcycD_s r).symm.trans hs⟩
        rw [OrientedCombMap.outDegC, hflt, Finset.card_empty, ite_eq_right hex]
    have hin : ∀ v : M'.Vertex, M'.inDegC C' v = if ∃ r : Fin L, c r = v then 1 else 0 := fun v => by
      by_cases hex : ∃ r : Fin L, c r = v
      · obtain ⟨r₀, hr₀⟩ := hex
        let rprev : Fin L := ⟨(r₀.1 + L - 1) % L, Nat.mod_lt _ (by omega)⟩
        have hnxt : (⟨(rprev.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = r₀ := Fin.ext (by
          change ((r₀.1 + L - 1) % L + 1) % L = r₀.1
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show r₀.1 + L - 1 + 1 = r₀.1 + L by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt r₀.isLt])
        have hflt : C'.filter (fun f' => M'.tgt f' = v) = {⟨cycD rprev, hcycD_fwd rprev⟩} := by
          ext f'; simp only [C', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨r, rfl⟩, ht⟩
            have heq : (⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = r₀ :=
              hc_inj ((hcycD_t r).symm.trans (ht.trans hr₀.symm))
            have hreq : r = rprev := Fin.ext (by
              have h1 := congrArg Fin.val heq; change (r.1 + 1) % L = r₀.1 at h1
              change r.1 = (r₀.1 + L - 1) % L
              have hrL := r.isLt
              by_cases hlast : r.1 + 1 = L
              · rw [hlast, Nat.mod_self] at h1
                have hr0 : r₀.1 = 0 := h1.symm
                rw [hr0]; simp [Nat.mod_eq_of_lt (show L - 1 < L by omega)]; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h1
                rw [← h1, show r.1 + 1 + L - 1 = r.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrL])
            rw [hreq]
          · rintro rfl; exact ⟨⟨rprev, rfl⟩, by have := hcycD_t rprev; rwa [hnxt, hr₀] at this⟩
        rw [OrientedCombMap.inDegC, hflt, Finset.card_singleton, ite_eq_left ⟨r₀, hr₀⟩]
      · have hflt : C'.filter (fun f' => M'.tgt f' = v) = ∅ := by
          ext f'; simp only [C', Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨⟨r, rfl⟩, ht⟩; exact hex ⟨_, (hcycD_t r).symm.trans ht⟩
        rw [OrientedCombMap.inDegC, hflt, Finset.card_empty, ite_eq_right hex]
    refine ⟨⟨⟨⟨cycD ⟨0, by omega⟩, hcycD_fwd _⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
      fun v => by rw [hout v, hin v]⟩,
      fun v => by rw [hout v]; split_ifs <;> omega, fun C'' hsub hdc'' => ?_⟩
    by_contra hne
    obtain ⟨f₀, hf₀⟩ := hdc''.1
    rcases Finset.mem_image.mp (hsub hf₀) with ⟨r₀, _, rfl⟩
    have hwalk : ∀ k : ℕ, (⟨cycD ⟨(r₀.1 + k) % L, Nat.mod_lt _ (by omega)⟩, hcycD_fwd _⟩ : M'.FwdDarts) ∈ C'' := fun k => by
      induction k with
      | zero =>
        have hval_eq : cycD ⟨(r₀.1 + 0) % L, Nat.mod_lt _ (by omega)⟩ = cycD r₀ :=
          congrArg cycD (Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt r₀.isLt]))
        exact (show (⟨cycD ⟨(r₀.1 + 0) % L, Nat.mod_lt _ (by omega)⟩, hcycD_fwd _⟩ : M'.FwdDarts) =
          ⟨cycD r₀, hcycD_fwd r₀⟩ from Subtype.ext hval_eq) ▸ hf₀
      | succ k ihk =>
        let rk : Fin L := ⟨(r₀.1 + k) % L, Nat.mod_lt _ (by omega)⟩
        let rnxt : Fin L := ⟨(rk.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        have htg : M'.tgt (⟨cycD rk, hcycD_fwd rk⟩ : M'.FwdDarts) = c rnxt := hcycD_t rk
        have hin_pos : 0 < M'.inDegC C'' (c rnxt) := by
          unfold OrientedCombMap.inDegC
          refine Finset.card_pos.mpr ⟨⟨cycD rk, hcycD_fwd rk⟩, ?_⟩
          have hihk : (⟨cycD rk, hcycD_fwd rk⟩ : M'.FwdDarts) ∈ C'' := ihk
          have hmem : (⟨cycD rk, hcycD_fwd rk⟩ : M'.FwdDarts) ∈
              @Finset.filter _ (fun a => M'.tgt a = c rnxt) (Classical.decPred _) C'' :=
            Finset.mem_filter.mpr ⟨hihk, htg⟩
          convert hmem
        have hout_pos : 0 < M'.outDegC C'' (c rnxt) := by
          have := hdc''.2 (c rnxt); omega
        have hex_g : ∃ g ∈ C'', M'.src g = c rnxt := by
          unfold OrientedCombMap.outDegC at hout_pos
          obtain ⟨g, hg⟩ := Finset.card_pos.mp hout_pos
          have hg' : g ∈ @Finset.filter _ (fun a => M'.src a = c rnxt) (Classical.decPred _) C'' := by
            convert hg
          exact ⟨g, (Finset.mem_filter.mp hg').1, (Finset.mem_filter.mp hg').2⟩
        obtain ⟨g, hgC'', hgs⟩ := hex_g
        rcases Finset.mem_image.mp (hsub hgC'') with ⟨r', _, rfl⟩
        have hr'eq : r' = rnxt := hc_inj ((hcycD_s r').symm.trans hgs)
        have hmod : rnxt = ⟨(r₀.1 + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
          change ((r₀.1 + k) % L + 1) % L = (r₀.1 + (k + 1)) % L
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc])
        have hval_eq : cycD r' = cycD ⟨(r₀.1 + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩ :=
          congrArg cycD (hr'eq.trans hmod)
        exact (show (⟨cycD ⟨(r₀.1 + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩, hcycD_fwd _⟩ : M'.FwdDarts) =
          ⟨cycD r', hcycD_fwd r'⟩ from Subtype.ext hval_eq.symm) ▸ hgC''
    apply hne; apply Finset.Subset.antisymm hsub
    intro f' hf'; rcases Finset.mem_image.mp hf' with ⟨r, _, rfl⟩
    have hmod2 : (r₀.1 + (r.1 + L - r₀.1)) % L = r.1 := by
      rw [show r₀.1 + (r.1 + L - r₀.1) = r.1 + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hval_eq : cycD ⟨(r₀.1 + (r.1 + L - r₀.1)) % L, Nat.mod_lt _ (by omega)⟩ = cycD r :=
      congrArg cycD (Fin.ext hmod2)
    exact (show (⟨cycD r, hcycD_fwd r⟩ : M'.FwdDarts) =
      ⟨cycD ⟨(r₀.1 + (r.1 + L - r₀.1)) % L, Nat.mod_lt _ (by omega)⟩, hcycD_fwd _⟩ from Subtype.ext hval_eq.symm) ▸
      hwalk (r.1 + L - r₀.1)
  obtain ⟨U, hU_dc, hU_out⟩ := M'.exists_dual_dicut_of_simple_dicycle hconn hP hC'_simple
  let rlast : Fin L := ⟨len, by omega⟩
  have hrlast_cyc : cyc rlast = e := by simp [cyc, rlast]
  have hrlast_d : cycD rlast = e.1 := by
    have hl : vs[len]'(by omega) = M.src e := by
      have h1' : vs.getLast? = some (vs[vs.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
      rw [hvlst] at h1'; have := Option.some.inj h1'.symm; convert this using 2; omega
    simp [cycD, hrlast_cyc, c, rlast, hl]
  have he_out : (⟨e.1, by rw [← hrlast_d]; exact hcycD_fwd rlast⟩ : M'.FwdDarts) ∈ M'.dualOutDarts U := by
    rw [hU_out]; exact Finset.mem_image.mpr ⟨rlast, Finset.mem_univ _, Subtype.ext hrlast_d⟩
  have ⟨he_inU, he_outU⟩ := (Finset.mem_filter.mp he_out).2
  refine ⟨U, he_inU, he_outU, fun a ha_notJ ha_ne => ?_⟩
  have hno : ∀ (f' : M'.FwdDarts), f' ∉ M'.dualOutDarts U →
      ¬ (M.faceOf f'.1 ∈ U ∧ M.faceOf (M.α f'.1) ∉ U) ∧
      ¬ (M.faceOf f'.1 ∉ U ∧ M.faceOf (M.α f'.1) ∈ U) := fun f' hno' => by
    refine ⟨fun h => hno' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), fun h => ?_⟩
    have hm : f' ∈ M'.dualInDarts U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    rw [hU_dc.2.2] at hm; exact Finset.notMem_empty _ hm
  cases hda : M'.dir a.1
  · have hda' : M'.dir (M.α a.1) = true := by
      change M'.dir (M'.α a.1) = true; rw [M'.dir_α, hda]; rfl
    have hnotC : (⟨M.α a.1, hda'⟩ : M'.FwdDarts) ∉ C' := fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨r, _, hreq⟩
      have hval : cycD r = M.α a.1 := congrArg Subtype.val hreq
      by_cases hr : r.1 < len
      · have h1 : (cyc r).1 = a.1 := by
          dsimp only [cycD] at hval; split_ifs at hval
          · exfalso; have := M.dir_α a.1; rw [← hval, (cyc r).2, a.2] at this; simp at this
          · exact M.α.injective hval
        have hcyc_r : cyc r ∈ J := by simp [cyc, hr]; exact hJ' _ (List.getElem_mem _)
        exact ha_notJ (Subtype.ext h1 ▸ hcyc_r)
      · have hr_eq : r = rlast := Fin.ext (by have := r.isLt; change r.1 = len; omega)
        rw [hr_eq, hrlast_d] at hval
        have hda2 := M.dir_α a.1; rw [← hval, e.2, a.2] at hda2; exact Bool.false_ne_true (by simpa using hda2.symm)
    have hnotOut : (⟨M.α a.1, hda'⟩ : M'.FwdDarts) ∉ M'.dualOutDarts U :=
      fun hm => hnotC (hU_out ▸ hm)
    have h1_no : ¬ (M.faceOf a.1 ∈ U ∧ M.faceOf (M.α a.1) ∉ U) := fun h =>
      (hno ⟨M.α a.1, hda'⟩ hnotOut).2 ⟨h.2, by rw [M.α_invol]; exact h.1⟩
    have h2_no : ¬ (M.faceOf a.1 ∉ U ∧ M.faceOf (M.α a.1) ∈ U) := fun h =>
      (hno ⟨M.α a.1, hda'⟩ hnotOut).1 ⟨h.2, by rw [M.α_invol]; exact h.1⟩
    exact ⟨h1_no, h2_no⟩
  · have hnotC : (⟨a.1, hda⟩ : M'.FwdDarts) ∉ C' := fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨r, _, hreq⟩
      have hval : cycD r = a.1 := congrArg Subtype.val hreq
      by_cases hr : r.1 < len
      · have h1 : (cyc r).1 = a.1 := by
          dsimp only [cycD] at hval; split_ifs at hval
          · exact hval
          · exfalso; have := M.dir_α (cyc r).1; rw [hval, a.2, (cyc r).2] at this; simp at this
        exact ha_notJ (Subtype.ext h1 ▸ by simp [cyc, hr]; exact hJ' _ (List.getElem_mem _))
      · have hr_eq : r = rlast := Fin.ext (by have := r.isLt; change r.1 = len; omega)
        rw [hr_eq, hrlast_d] at hval
        exact ha_ne (Subtype.ext hval.symm)
    exact hno ⟨a.1, hda⟩ (hU_out.symm ▸ hnotC)

/-- **Planar Dual-Bridge ↔ Same-Primal-Component Lemma:**
In a connected planar loopless oriented combinatorial map `M`, a surviving non-bridge edge
`e ∉ J` is a bridge of the residual dual `G* \ J*` iff its primal endpoints lie in the same
undirected connected component of `(M.Vertex, J)`. -/
theorem isBridge_dualRes_iff_same_undirComp (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (J : Finset M.FwdDarts) (e : {a : M.NonBridgeDarts // a.1 ∉ J}) :
    IsBridge (dualRes M J) e ↔
      UndirReach (orientedToMultiDigraph M hloop) J (M.src e.1.1) (M.tgt e.1.1) := by
  let MD := orientedToMultiDigraph M hloop
  let DR := dualRes M J
  constructor
  · intro hbr
    let U : Finset M.Face := undirComp DR (Finset.univ.erase e) (DR.src e)
    have hf_in : M.faceOf e.1.1.1 ∈ U := self_mem_undirComp DR _ _
    have hf_out : M.faceOf (M.α e.1.1.1) ∉ U := fun h => hbr (mem_undirComp.mp h)
    -- Reorient every crossing edge so it leaves `U`!
    let dir' : D → Bool := fun d =>
      if M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U then true
      else if M.faceOf d ∉ U ∧ M.faceOf (M.α d) ∈ U then false
      else M.dir d
    have hdir'_α : ∀ d : D, dir' (M.α d) = !dir' d := fun d => by
      dsimp only [dir']; rw [M.α_invol, M.dir_α]
      by_cases h1 : M.faceOf d ∈ U <;> by_cases h2 : M.faceOf (M.α d) ∈ U <;> simp [h1, h2]
    let M' : OrientedCombMap D := { toCombMap := M.toCombMap, dir := dir', dir_α := hdir'_α }
    have hU_dc : M'.IsDualDicutShore U := by
      refine ⟨⟨_, hf_in⟩, fun hu => hf_out (hu ▸ Finset.mem_univ _), ?_⟩
      ext f'; simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      have hd : M'.dir f'.1 = true := f'.2
      simp only [M', dir', h1, h2, not_false_eq_true, and_self, ite_true] at hd
      exact Bool.false_ne_true hd
    have hC_dc : M'.IsDicycle (M'.dualOutDarts U) := M'.dual_dicut_is_dicycle hconn hU_dc
    let C := M'.dualOutDarts U
    -- Every edge of `C` corresponds to an edge in `insert e.1.1 J`!
    have hC_in_Je : ∀ f' ∈ C, ∃ a ∈ insert e.1.1 J,
        (a.1 = f'.1 ∨ a.1 = M.α f'.1) := fun f' hf' => by
      rcases (Finset.mem_filter.mp hf').2 with ⟨h1, h2⟩
      have hnb : M.faceOf f'.1 ≠ M.faceOf (M.α f'.1) := fun heq => h2 (heq ▸ h1)
      cases hd : M.dir f'.1
      · have hf : M.dir (M.α f'.1) = true := by rw [M.dir_α, hd]; rfl
        let a : M.NonBridgeDarts := ⟨⟨M.α f'.1, hf⟩, by simpa [M.α_invol] using hnb.symm⟩
        by_cases haJ : a.1 ∈ J
        · exact ⟨a.1, Finset.mem_insert_of_mem haJ, Or.inr rfl⟩
        · have ha_ne : (⟨a, haJ⟩ : {x : M.NonBridgeDarts // x.1 ∉ J}) = e := by
            by_contra hne
            have : M.faceOf (M.α f'.1) ∈ U := mem_undirComp.mpr
              ((mem_undirComp.mp h1).trans (Relation.ReflTransGen.single
                ⟨⟨a, haJ⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
                  Or.inr ⟨rfl, congrArg M.faceOf (M.α_invol f'.1)⟩⟩))
            exact h2 this
          exact ⟨e.1.1, Finset.mem_insert_self _ _, Or.inr (congrArg (fun x => x.1.1.1) ha_ne).symm⟩
      · let a : M.NonBridgeDarts := ⟨⟨f'.1, hd⟩, hnb⟩
        by_cases haJ : a.1 ∈ J
        · exact ⟨a.1, Finset.mem_insert_of_mem haJ, Or.inl rfl⟩
        · have ha_ne : (⟨a, haJ⟩ : {x : M.NonBridgeDarts // x.1 ∉ J}) = e := by
            by_contra hne
            have : M.faceOf (M.α f'.1) ∈ U := mem_undirComp.mpr
              ((mem_undirComp.mp h1).trans (Relation.ReflTransGen.single
                ⟨⟨a, haJ⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Or.inl ⟨rfl, rfl⟩⟩))
            exact h2 this
          exact ⟨e.1.1, Finset.mem_insert_self _ _, Or.inl (congrArg (fun x => x.1.1.1) ha_ne).symm⟩
    have he_in_C : (⟨e.1.1.1, by simp [M', dir', hf_in, hf_out]⟩ : M'.FwdDarts) ∈ C :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_in, hf_out⟩
    let e' : M'.FwdDarts := ⟨e.1.1.1, by simp [M', dir', hf_in, hf_out]⟩
    -- Let `R` be vertices reachable from `M'.tgt e'` in `C \ {e'}`; circulation balance forces `M'.src e' ∈ R`!
    let ReachC : M.Vertex → Prop :=
      Relation.ReflTransGen (fun u v => ∃ f' ∈ C.erase e', M'.src f' = u ∧ M'.tgt f' = v) (M'.tgt e')
    let R : Finset M.Vertex := Finset.univ.filter ReachC
    have hsrc_in_R : M'.src e' ∈ R := by
      by_contra hns
      have hbal_R : ∑ v ∈ R, (M'.outDegC C v : ℤ) = ∑ v ∈ R, (M'.inDegC C v : ℤ) :=
        Finset.sum_congr rfl fun v _ => by exact_mod_cast hC_dc.2 v
      have hout_R : ∑ v ∈ R, M'.outDegC C v = (C.filter fun f' => M'.src f' ∈ R).card := by
        calc ∑ v ∈ R, (C.filter fun f' => M'.src f' = v).card
            = ∑ v ∈ R, ∑ f' ∈ C, if M'.src f' = v then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
          _ = ∑ f' ∈ C, ∑ v ∈ R, if M'.src f' = v then 1 else 0 := Finset.sum_comm
          _ = ∑ f' ∈ C, if M'.src f' ∈ R then 1 else 0 := Finset.sum_congr rfl fun f' _ => by
              rw [Finset.sum_ite_eq]
          _ = (C.filter fun f' => M'.src f' ∈ R).card := (Finset.card_filter _ _).symm
      have hin_R : ∑ v ∈ R, M'.inDegC C v = (C.filter fun f' => M'.tgt f' ∈ R).card := by
        calc ∑ v ∈ R, (C.filter fun f' => M'.tgt f' = v).card
            = ∑ v ∈ R, ∑ f' ∈ C, if M'.tgt f' = v then 1 else 0 := Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
          _ = ∑ f' ∈ C, ∑ v ∈ R, if M'.tgt f' = v then 1 else 0 := Finset.sum_comm
          _ = ∑ f' ∈ C, if M'.tgt f' ∈ R then 1 else 0 := Finset.sum_congr rfl fun f' _ => by
              rw [Finset.sum_ite_eq]
          _ = (C.filter fun f' => M'.tgt f' ∈ R).card := (Finset.card_filter _ _).symm
      have hsub : (C.filter fun f' => M'.src f' ∈ R) ⊆ (C.filter fun f' => M'.tgt f' ∈ R).erase e' := by
        intro f' hf'
        rcases Finset.mem_filter.mp hf' with ⟨hf'C, hf's⟩
        have hne : f' ≠ e' := fun h => hns (h ▸ hf's)
        refine Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hf'C,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hf's).2.tail ⟨f', Finset.mem_erase.mpr ⟨hne, hf'C⟩, rfl, rfl⟩⟩⟩⟩
      have he'_in : e' ∈ C.filter fun f' => M'.tgt f' ∈ R :=
        Finset.mem_filter.mpr ⟨he_in_C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩⟩
      have hlt := Finset.card_erase_lt_of_mem he'_in
      have hle := Finset.card_le_card hsub
      have hEq : (C.filter fun f' => M'.src f' ∈ R).card = (C.filter fun f' => M'.tgt f' ∈ R).card := by
        rw [← hout_R, ← hin_R]; exact_mod_cast hbal_R
      omega
    have hreach_J : ∀ u : M.Vertex, ReachC u → UndirReach MD J (M.tgt e.1.1) u := fun u hr => by
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hs ih' =>
        rcases hs with ⟨f', hf', hfx, hfy⟩
        rcases Finset.mem_erase.mp hf' with ⟨hf'ne, hf'C⟩
        obtain ⟨a, haJe, ha_eq⟩ := hC_in_Je f' hf'C
        have ha_ne : a ≠ e.1.1 := fun h => by
          subst h; rcases ha_eq with h1 | h1
          · exact hf'ne (Subtype.ext h1.symm)
          · have : M.faceOf (M.α e.1.1.1) ∈ U := by
              have h1' : M.α e.1.1.1 = f'.1 := by simpa [M.α_invol] using congrArg M.α h1
              rw [h1']; exact (Finset.mem_filter.mp hf'C).2.1
            exact hf_out this
        have haJ : a ∈ J := (Finset.mem_insert.mp haJe).resolve_left ha_ne
        have hadj : UndirAdj MD J x y := by
          rcases ha_eq with h1 | h1
          · exact ⟨a, haJ, Or.inl ⟨by change M.vertOf a.1 = x; rw [h1]; exact hfx,
                                    by change M.vertOf (M.α a.1) = y; rw [h1]; exact hfy⟩⟩
          · exact ⟨a, haJ, Or.inr ⟨by change M.vertOf a.1 = y; rw [h1]; exact hfy,
                                    by change M.vertOf (M.α a.1) = x; rw [h1, M.α_invol]; exact hfx⟩⟩
        exact ih'.tail hadj
    exact undirReach_symm (hreach_J (M.src e.1.1) (Finset.mem_filter.mp hsrc_in_R).2)
  · -- `(⇐)` Apply `exists_dual_cut_separating_of_same_undirComp`!
    intro hreach
    obtain ⟨U, he_inU, he_outU, hnot_cross⟩ :=
      exists_dual_cut_separating_of_same_undirComp M hconn hP hloop J e.1.1 e.2 hreach
    intro hreach_star
    have hstay : ∀ u v : M.Face, UndirReach DR (Finset.univ.erase e) u v → (u ∈ U ↔ v ∈ U) := fun u v hr => by
      induction hr with
      | refl => rfl
      | @tail x y _ hs ih' =>
        rcases hs with ⟨a, ha_er, hd⟩
        have ha_ne : a ≠ e := (Finset.mem_erase.mp ha_er).1
        have ha_ne' : a.1.1 ≠ e.1.1 := fun h => ha_ne (Subtype.ext (Subtype.ext h))
        have ⟨p1, p2⟩ := hnot_cross a.1.1 a.2 ha_ne'
        have hxy : x ∈ U ↔ y ∈ U := by
          rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · change M.faceOf a.1.1.1 = x at h1; change M.faceOf (M.α a.1.1.1) = y at h2
            rw [← h1, ← h2]
            exact ⟨fun hx => by_contra fun hy => p1 ⟨hx, hy⟩, fun hy => by_contra fun hx => p2 ⟨hx, hy⟩⟩
          · change M.faceOf a.1.1.1 = y at h1; change M.faceOf (M.α a.1.1.1) = x at h2
            rw [← h1, ← h2]
            exact ⟨fun hy => by_contra fun hx => p2 ⟨hx, hy⟩, fun hx => by_contra fun hy => p1 ⟨hx, hy⟩⟩
        exact ih'.trans hxy
    exact he_outU ((hstay _ _ hreach_star).mp he_inU)

/-- **Helium B3 Proposition 7 (Exact Dual Reformulation of `bc = 0` `(1, 2)`-Peels):**
In a connected planar loopless oriented combinatorial map `M`, a primal arc set `J` induces a
`bc = 0` `(1, 2)`-peel of `dualOrientedMap M` iff there exists a vertex partition `part : M.Vertex → ι`
such that `J = {e | part (src e) = part (tgt e)}`, every induced part `M[S_i]` is acyclic, and
`M \ J` is acyclic! -/
theorem planar_bc_zero_iff_induced_acyclic_partition (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e) (J : Finset M.FwdDarts) :
    (M.IsFeedbackArcSet J ∧
      (∀ C : Finset M.FwdDarts, M.IsSimpleDicycle C → 2 ≤ (C \ J).card) ∧
      (bridgeComps (dualRes M J)).card = 0) ↔
    (∃ (part : M.Vertex → M.Vertex),
      (∀ e : M.FwdDarts, e ∈ J ↔ part (M.src e) = part (M.tgt e)) ∧
      (∀ p : M.Vertex, IsAcyclicSet (orientedToMultiDigraph M hloop)
        (Finset.univ.filter fun v => part v = p)) ∧
      (∀ C : Finset M.FwdDarts, M.IsSimpleDicycle C → (J ∩ C).Nonempty)) := by
  let MD := orientedToMultiDigraph M hloop
  constructor
  · rintro ⟨hfas, hres2, hbc0⟩
    -- Partition `M.Vertex` by connected components of `(M.Vertex, J)` (canonical rep = `undirComp.min'` or `part` via `Quotient`!).
    let eV := Fintype.equivFin M.Vertex
    let part : M.Vertex → M.Vertex := fun v =>
      eV.symm (((undirComp MD J v).image eV).min' ⟨eV v, Finset.mem_image_of_mem eV (self_mem_undirComp MD J v)⟩)
    have hpart_eq_iff : ∀ u v : M.Vertex, part u = part v ↔ UndirReach MD J u v := fun u v => by
      constructor
      · intro h
        have h1m : ((undirComp MD J u).image eV).min' ⟨eV u, Finset.mem_image_of_mem eV (self_mem_undirComp MD J u)⟩ ∈ (undirComp MD J u).image eV := Finset.min'_mem _ _
        have h2m : ((undirComp MD J v).image eV).min' ⟨eV v, Finset.mem_image_of_mem eV (self_mem_undirComp MD J v)⟩ ∈ (undirComp MD J v).image eV := Finset.min'_mem _ _
        rcases Finset.mem_image.mp h1m with ⟨w1, hw1, he1⟩
        rcases Finset.mem_image.mp h2m with ⟨w2, hw2, he2⟩
        have hw1eq : w1 = part u := eV.injective (by simpa [part] using he1)
        have hw2eq : w2 = part v := eV.injective (by simpa [part] using he2)
        have h1 : part u ∈ undirComp MD J u := hw1eq ▸ hw1
        have h2 : part v ∈ undirComp MD J v := hw2eq ▸ hw2
        rw [h] at h1
        exact (mem_undirComp.mp h1).trans (undirReach_symm (mem_undirComp.mp h2))
      · intro hr; dsimp only [part]; congr 1; simp only [undirComp_eq_of_reach hr]
    have hJ_iff : ∀ e : M.FwdDarts, e ∈ J ↔ part (M.src e) = part (M.tgt e) := fun e => by
      constructor
      · intro heJ
        exact (hpart_eq_iff _ _).mpr (Relation.ReflTransGen.single ⟨e, heJ, Or.inl ⟨rfl, rfl⟩⟩)
      · intro hsame
        by_contra hnotJ
        have hreach : UndirReach MD J (M.src e) (M.tgt e) := (hpart_eq_iff _ _).mp hsame
        by_cases hbr_p : M.faceOf e.1 = M.faceOf (M.α e.1)
        · obtain ⟨U, he_inU, he_outU, _⟩ :=
            exists_dual_cut_separating_of_same_undirComp M hconn hP hloop J e hnotJ hreach
          exact he_outU (hbr_p ▸ he_inU)
        · let e' : {a : M.NonBridgeDarts // a.1 ∉ J} := ⟨⟨e, hbr_p⟩, hnotJ⟩
          have hbr_d : IsBridge (dualRes M J) e' :=
            (isBridge_dualRes_iff_same_undirComp M hconn hP hloop J e').mpr hreach
          have hmem : undirComp (dualRes M J) Finset.univ ((dualRes M J).src e') ∈ bridgeComps (dualRes M J) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), e', hbr_d,
              self_mem_undirComp _ _ _⟩
          have hpos : 0 < (bridgeComps (dualRes M J)).card := Finset.card_pos.mpr ⟨_, hmem⟩
          omega
    refine ⟨part, hJ_iff, fun p => ?_, hfas⟩
    refine isAcyclicSet_of_no_dicycle MD _ fun C hC => ?_
    by_contra hall; push Not at hall
    obtain ⟨C', hC'sub, hC'simple⟩ := M.exists_simple_dicycle_subset hC
    have hge2 := hres2 C' hC'simple
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (C' \ J).card)
    rcases Finset.mem_sdiff.mp he with ⟨heC', henotJ⟩
    have ⟨hs, ht⟩ := hall e (hC'sub heC')
    exact henotJ ((hJ_iff e).mpr (((Finset.mem_filter.mp hs).2).trans ((Finset.mem_filter.mp ht).2).symm))
  · rintro ⟨part, hJ_iff, hpart_ac, hfas⟩
    refine ⟨hfas, fun C hC => ?_, ?_⟩
    · -- `C` cannot lie wholly in `J` (since each part is acyclic), and cannot have exactly 1 crossing arc!
      have hex_out : ∃ e ∈ C, e ∉ J := by
        by_contra hall; push Not at hall
        obtain ⟨e₀, he₀⟩ := hC.1.1
        let p₀ := part (M.src e₀)
        obtain ⟨o, ho⟩ := hpart_ac p₀
        let C₀ := C.filter fun a => part (M.src a) = p₀
        have hC₀_ne : C₀.Nonempty := ⟨e₀, Finset.mem_filter.mpr ⟨he₀, rfl⟩⟩
        let S₀ : Finset M.Vertex := C₀.image M.tgt
        obtain ⟨v₀, hv₀S, hv₀max⟩ := Finset.exists_max_image S₀ o (hC₀_ne.image M.tgt)
        rcases Finset.mem_image.mp hv₀S with ⟨a₁, ha₁, rfl⟩
        have ⟨ha₁C, ha₁p⟩ := Finset.mem_filter.mp ha₁
        have ha₁tp : part (M.tgt a₁) = p₀ := ((hJ_iff a₁).mp (hall a₁ ha₁C)).symm.trans ha₁p
        have hin1 : 0 < M.inDegC C (M.tgt a₁) := Finset.card_pos.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha₁C, rfl⟩⟩
        have hout1 : 0 < M.outDegC C (M.tgt a₁) := by rw [hC.1.2]; exact hin1
        obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp hout1
        rcases Finset.mem_filter.mp hb₁ with ⟨hb₁C, hb₁s⟩
        have hb₁p : part (M.src b₁) = p₀ := by rw [hb₁s, ha₁tp]
        have hb₁tp : part (M.tgt b₁) = p₀ := ((hJ_iff b₁).mp (hall b₁ hb₁C)).symm.trans hb₁p
        have hb₁C₀ : b₁ ∈ C₀ := Finset.mem_filter.mpr ⟨hb₁C, hb₁p⟩
        have hle : o (M.tgt b₁) ≤ o (M.tgt a₁) := hv₀max _ (Finset.mem_image.mpr ⟨b₁, hb₁C₀, rfl⟩)
        have hlt : o (M.src b₁) < o (M.tgt b₁) := ho b₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁p⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁tp⟩)
        rw [hb₁s] at hlt; linarith
      obtain ⟨e₀, he₀C, he₀notJ⟩ := hex_out
      have hne_p : part (M.src e₀) ≠ part (M.tgt e₀) := mt (hJ_iff e₀).mpr he₀notJ
      -- If `C \ J = {e₀}`, every other edge preserves `part`, so `R = {v | part v = part (tgt e₀)}` has `inDeg_C ≥ 1` and `outDeg_C = 0`!
      by_contra hlt2
      have hcard1 : (C \ J).card = 1 := by
        have hpos : 0 < (C \ J).card := Finset.card_pos.mpr ⟨e₀, Finset.mem_sdiff.mpr ⟨he₀C, he₀notJ⟩⟩
        omega
      have hEq : C \ J = {e₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_sdiff.mpr ⟨he₀C, he₀notJ⟩, fun x hx =>
          Finset.card_le_one.mp (le_of_eq hcard1) x hx e₀ (Finset.mem_sdiff.mpr ⟨he₀C, he₀notJ⟩)⟩
      let R : Finset M.Vertex := Finset.univ.filter fun v => part v = part (M.tgt e₀)
      have hbal_R : ∑ v ∈ R, (M.outDegC C v : ℤ) = ∑ v ∈ R, (M.inDegC C v : ℤ) :=
        Finset.sum_congr rfl fun v _ => by exact_mod_cast hC.1.2 v
      have hout_R : ∑ v ∈ R, M.outDegC C v = (C.filter fun f' => M.src f' ∈ R).card := by
        calc ∑ v ∈ R, (C.filter fun f' => M.src f' = v).card
            = ∑ f' ∈ C, ∑ v ∈ R, if M.src f' = v then 1 else 0 := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ = (C.filter fun f' => M.src f' ∈ R).card := by
              rw [Finset.card_filter]; refine Finset.sum_congr rfl fun f' _ => by
                rw [Finset.sum_ite_eq]
      have hin_R : ∑ v ∈ R, M.inDegC C v = (C.filter fun f' => M.tgt f' ∈ R).card := by
        calc ∑ v ∈ R, (C.filter fun f' => M.tgt f' = v).card
            = ∑ f' ∈ C, ∑ v ∈ R, if M.tgt f' = v then 1 else 0 := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
          _ = (C.filter fun f' => M.tgt f' ∈ R).card := by
              rw [Finset.card_filter]; refine Finset.sum_congr rfl fun f' _ => by
                rw [Finset.sum_ite_eq]
      have hsub : (C.filter fun f' => M.src f' ∈ R) ⊆ (C.filter fun f' => M.tgt f' ∈ R).erase e₀ := by
        intro f' hf'; rcases Finset.mem_filter.mp hf' with ⟨hf'C, hf's⟩
        have hne : f' ≠ e₀ := fun h => hne_p (h ▸ (Finset.mem_filter.mp hf's).2)
        have hf'J : f' ∈ J := by
          by_contra hnf
          have : f' ∈ C \ J := Finset.mem_sdiff.mpr ⟨hf'C, hnf⟩
          rw [hEq, Finset.mem_singleton] at this; exact hne this
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hf'C,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hJ_iff f').mp hf'J).symm.trans (Finset.mem_filter.mp hf's).2⟩⟩⟩
      have he_in : e₀ ∈ C.filter fun f' => M.tgt f' ∈ R :=
        Finset.mem_filter.mpr ⟨he₀C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hlt := Finset.card_erase_lt_of_mem he_in
      have hle := Finset.card_le_card hsub
      have hEqc : (C.filter fun f' => M.src f' ∈ R).card = (C.filter fun f' => M.tgt f' ∈ R).card := by
        rw [← hout_R, ← hin_R]; exact_mod_cast hbal_R
      omega
    · -- Zero bridges in `dualRes M J` because no `e ∉ J` connects two vertices in the same `part`-class!
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro K hK
      rcases (Finset.mem_filter.mp hK).2 with ⟨e, hbr, _⟩
      have hreach := (isBridge_dualRes_iff_same_undirComp M hconn hP hloop J e).mp hbr
      have hsame_p : ∀ u v : M.Vertex, UndirReach MD J u v → part u = part v := fun u v hr => by
        induction hr with
        | refl => rfl
        | tail _ hs ih =>
          rcases hs with ⟨a, haJ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · exact ih.trans (by rw [← h1, ← h2]; exact (hJ_iff a).mp haJ)
          · exact ih.trans (by rw [← h1, ← h2]; exact ((hJ_iff a).mp haJ).symm)
      exact e.2 ((hJ_iff e.1.1).mpr (hsame_p _ _ hreach))

/-- **Helium B3 Proposition 7 — 3 Disjoint FASs & Dual Woodall `k = 3` from an Induced Acyclic Partition:**
Every connected planar loopless oriented combinatorial map whose vertices partition into parts
`part : M.Vertex → ι` such that every induced part `M[S_i]` and the crossing subgraph `M \ J`
(where `J = {e | part (src e) = part (tgt e)}`) are acyclic possesses **3 pairwise edge-disjoint
feedback arc sets**, and its `90°`-CW dual satisfies **exact unweighted Woodall `k = 3`**. -/
theorem planar_induced_acyclic_partition_three_disjoint_fas {ι : Type*}
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (part : M.Vertex → ι)
    (hpart_ac : ∀ i : ι, IsAcyclicSet (orientedToMultiDigraph M hloop)
      (Finset.univ.filter fun v => part v = i))
    (hcross_fas : M.IsFeedbackArcSet (Finset.univ.filter fun e => part (M.src e) = part (M.tgt e))) :
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j))) := by
  let J : Finset M.FwdDarts := Finset.univ.filter fun e => part (M.src e) = part (M.tgt e)
  let MD := orientedToMultiDigraph M hloop
  let eV := Fintype.equivFin M.Vertex
  let partV : M.Vertex → M.Vertex := fun v =>
    eV.symm (((Finset.univ.filter fun u : M.Vertex => part u = part v).image eV).min'
      ⟨eV v, Finset.mem_image_of_mem eV (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)⟩)
  have hpartV_mem : ∀ v : M.Vertex, part (partV v) = part v := fun v => by
    have hm := Finset.min'_mem ((Finset.univ.filter fun u : M.Vertex => part u = part v).image eV)
      ⟨eV v, Finset.mem_image_of_mem eV (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)⟩
    rcases Finset.mem_image.mp hm with ⟨w, hw, hwe⟩
    have : w = partV v := eV.injective (by simpa [partV] using hwe)
    exact this ▸ (Finset.mem_filter.mp hw).2
  have hpartV_iff : ∀ u v : M.Vertex, partV u = partV v ↔ part u = part v := fun u v => by
    constructor
    · intro h; rw [← hpartV_mem u, ← hpartV_mem v, h]
    · intro h; dsimp only [partV]; congr 1
      have : (Finset.univ.filter fun w : M.Vertex => part w = part u) =
          (Finset.univ.filter fun w : M.Vertex => part w = part v) := by ext w; simp [h]
      simp only [this]
  have hbc_res : M.IsFeedbackArcSet J ∧
      (∀ C : Finset M.FwdDarts, M.IsSimpleDicycle C → 2 ≤ (C \ J).card) ∧
      (bridgeComps (dualRes M J)).card = 0 :=
    (planar_bc_zero_iff_induced_acyclic_partition M hconn hP hloop J).mpr
      ⟨partV, fun e => by simp [J, hpartV_iff], fun p => by
        obtain ⟨o, ho⟩ := hpart_ac (part p)
        refine ⟨o, fun a h1 h2 => ho a ?_ ?_⟩
        · have hs : partV (M.src a) = p := (Finset.mem_filter.mp h1).2
          have hps : part (M.src a) = part p := by rw [← hpartV_mem (M.src a), hs]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps⟩
        · have ht : partV (M.tgt a) = p := (Finset.mem_filter.mp h2).2
          have hpt : part (M.tgt a) = part p := by rw [← hpartV_mem (M.tgt a), ht]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpt⟩,
       hcross_fas⟩
  obtain ⟨hfas, hres2, hbc0⟩ := hbc_res
  let Dstar := M.dualMultiDigraph
  let Jstar : Finset M.NonBridgeDarts := Finset.univ.filter fun a => a.1 ∈ J
  have hJstar_dj : IsDijoin Dstar Jstar := fun U hU => by
    have hU' := (M.isDicutShore_dualMultiDigraph_iff U).mp hU
    obtain ⟨e, he⟩ := (M.planar_isFAS_iff_dual_isDijoin hconn hP J).mp hfas U hU'
    rcases Finset.mem_inter.mp he with ⟨heJ, heOut⟩
    have hnb : M.faceOf e.1 ≠ M.faceOf (M.α e.1) := fun h => by
      have := (Finset.mem_filter.mp heOut).2; exact this.2 (h ▸ this.1)
    refine ⟨⟨e, hnb⟩, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heJ⟩, ?_⟩⟩
    exact mem_outArcs.mpr (Finset.mem_filter.mp heOut).2
  have hres2_star : ∀ U : Finset M.Face, IsDicutShore Dstar U → 2 ≤ ((dicut Dstar U) \ Jstar).card := by
    intro U hU
    have hU' := (M.isDicutShore_dualMultiDigraph_iff U).mp hU
    obtain ⟨C, hCsub, hCsimple⟩ := M.exists_simple_dicycle_subset (M.dual_dicut_is_dicycle hconn hU')
    have hsub : (C \ J) ⊆ ((dicut Dstar U) \ Jstar).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      intro e he; rcases Finset.mem_sdiff.mp he with ⟨heC, henotJ⟩
      have heOut := hCsub heC
      have hnb : M.faceOf e.1 ≠ M.faceOf (M.α e.1) := fun h => by
        have := (Finset.mem_filter.mp heOut).2; exact this.2 (h ▸ this.1)
      exact Finset.mem_map.mpr ⟨⟨e, hnb⟩, Finset.mem_sdiff.mpr
        ⟨mem_outArcs.mpr (Finset.mem_filter.mp heOut).2, by simp [Jstar, henotJ]⟩, rfl⟩
    calc 2 ≤ (C \ J).card := hres2 C hCsimple
      _ ≤ (((dicut Dstar U) \ Jstar).map ⟨Subtype.val, Subtype.val_injective⟩).card := Finset.card_le_card hsub
      _ = ((dicut Dstar U) \ Jstar).card := Finset.card_map _
  have hbc2_star : (bridgeComps
      ({ src := fun a : {a : M.NonBridgeDarts // a ∉ Jstar} => Dstar.src a.1
         tgt := fun a : {a : M.NonBridgeDarts // a ∉ Jstar} => Dstar.tgt a.1
         loopless := fun a => Dstar.loopless a.1 } :
        MultiDigraph M.Face {a : M.NonBridgeDarts // a ∉ Jstar})).card ≤ 2 := by
    have hEq : (bridgeComps
      ({ src := fun a : {a : M.NonBridgeDarts // a ∉ Jstar} => Dstar.src a.1
         tgt := fun a : {a : M.NonBridgeDarts // a ∉ Jstar} => Dstar.tgt a.1
         loopless := fun a => Dstar.loopless a.1 } :
        MultiDigraph M.Face {a : M.NonBridgeDarts // a ∉ Jstar})) = bridgeComps (dualRes M J) := by
      -- Exact equivalence on the subtype `{a : M.NonBridgeDarts // a ∉ Jstar} ≃ {a : M.NonBridgeDarts // a.1 ∉ J}`!
      let G1 : MultiDigraph M.Face {a : M.NonBridgeDarts // a ∉ Jstar} :=
        { src := fun a => Dstar.src a.1, tgt := fun a => Dstar.tgt a.1, loopless := fun a => Dstar.loopless a.1 }
      have hiff : ∀ a : {a : M.NonBridgeDarts // a ∉ Jstar}, a.1.1 ∉ J := fun a => by
        intro h; exact a.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hiff2 : ∀ a : {a : M.NonBridgeDarts // a.1 ∉ J}, a.1 ∉ Jstar := fun a h =>
        a.2 (Finset.mem_filter.mp h).2
      have hr : ∀ u v : M.Face, UndirReach G1 Finset.univ u v ↔ UndirReach (dualRes M J) Finset.univ u v := by
        intro u v; constructor <;> intro h
        · induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih => rcases hs with ⟨a, _, hd⟩; exact ih.tail ⟨⟨a.1, hiff a⟩, Finset.mem_univ _, hd⟩
        · induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih => rcases hs with ⟨a, _, hd⟩; exact ih.tail ⟨⟨a.1, hiff2 a⟩, Finset.mem_univ _, hd⟩
      have hc : ∀ u : M.Face, undirComp G1 Finset.univ u = undirComp (dualRes M J) Finset.univ u :=
        fun u => by ext v; exact (mem_undirComp.trans ((hr u v).trans mem_undirComp.symm))
      have hb : ∀ a : {a : M.NonBridgeDarts // a ∉ Jstar}, IsBridge G1 a ↔ IsBridge (dualRes M J) ⟨a.1, hiff a⟩ := by
        intro a; apply not_congr
        have hfwd : ∀ u v, UndirReach G1 (Finset.univ.erase a) u v →
            UndirReach (dualRes M J) (Finset.univ.erase ⟨a.1, hiff a⟩) u v := by
          intro u v h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            rcases hs with ⟨b, hb', hd⟩
            exact ih.tail ⟨⟨b.1, hiff b⟩, Finset.mem_erase.mpr ⟨fun heq =>
              (Finset.mem_erase.mp hb').1 (Subtype.ext (Subtype.mk.inj heq)), Finset.mem_univ _⟩, hd⟩
        have hbwd : ∀ u v, UndirReach (dualRes M J) (Finset.univ.erase ⟨a.1, hiff a⟩) u v →
            UndirReach G1 (Finset.univ.erase a) u v := by
          intro u v h
          induction h with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih =>
            rcases hs with ⟨b, hb', hd⟩
            exact ih.tail ⟨⟨b.1, hiff2 b⟩, Finset.mem_erase.mpr ⟨fun heq => by
              have hv : b.1 = a.1 := congrArg Subtype.val heq
              exact (Finset.mem_erase.mp hb').1 (Subtype.ext hv), Finset.mem_univ _⟩, hd⟩
        exact ⟨hfwd _ _, hbwd _ _⟩
      ext K; simp only [bridgeComps, Finset.mem_filter, undirComps, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨u, rfl⟩, a, ha, hs⟩
        exact ⟨⟨u, (hc u).symm⟩, ⟨a.1, hiff a⟩, (hb a).mp ha, (hc u) ▸ hs⟩
      · rintro ⟨⟨u, rfl⟩, a, ha, hs⟩
        exact ⟨⟨u, hc u⟩, ⟨a.1, hiff2 a⟩, (hb ⟨a.1, hiff2 a⟩).mpr ha, (hc u).symm ▸ hs⟩
    rw [hEq, hbc0]; decide
  obtain ⟨K, hK_dj, hK_cap⟩ := twoComponent_bridge_peel_woodall_k3 Dstar Jstar hJstar_dj hres2_star hbc2_star
  have hdual : ∃ Jd : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (Jd i)) ∧ (∀ i j, i ≠ j → Disjoint (Jd i) (Jd j)) := by
    refine ⟨fun i => (K i).map ⟨Subtype.val, Subtype.val_injective⟩, fun i U hU => ?_, fun i j hij => ?_⟩
    · obtain ⟨a, ha⟩ := hK_dj i U ((M.isDicutShore_dualMultiDigraph_iff U).mpr hU)
      rcases Finset.mem_inter.mp ha with ⟨haK, haC⟩
      refine ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, haK, rfl⟩, ?_⟩⟩
      rw [← M.map_dicut_dualMultiDigraph U]; exact Finset.mem_map.mpr ⟨a, haC, rfl⟩
    · rw [Finset.disjoint_left]; intro e h1 h2
      rcases Finset.mem_map.mp h1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp h2 with ⟨b, hb, hab⟩
      have heq : a = b := Subtype.ext hab.symm
      subst heq
      have hcap := hK_cap a
      have h2le : 2 ≤ ∑ t : Fin 3, if a ∈ K t then 1 else 0 := by
        calc 2 = (if a ∈ K i then 1 else 0) + (if a ∈ K j then 1 else 0) := by simp [ha, hb]
          _ = ∑ t ∈ ({i, j} : Finset (Fin 3)), if a ∈ K t then 1 else 0 :=
              (Finset.sum_pair (f := fun t => if a ∈ K t then 1 else 0) hij).symm
          _ ≤ ∑ t : Fin 3, if a ∈ K t then 1 else 0 := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      dsimp only at hcap; omega
  exact ⟨(M.planar_disjoint_fas_iff_dual_disjoint_dijoins hconn hP 3).mpr hdual, hdual⟩

end PlanarBCZero

/-! ## Section 5: Universal Rank-2 Matroid Gluing (Delegated to `DATG.Core.MatroidIntersection`) -/

export DATG.Core.MatroidIntersection (
  matroidRestrict matroidContract
  matroidRestrict_rank matroidContract_rank
  matroidContract_indep_of_isBasis matroid_combine_bases
  PerfectPairing IsGoodMatroid
  rank2_universal_gluing_clean exists_two_bases_of_tight rank2_universal_gluing)

end DATG.Targets.Woodall.ExactK3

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
   - `triangleFree_planar_three_degenerate` & `triangleFree_planar_three_disjoint_fas_and_dual_woodall_k3`:
     every connected planar digon-free loopless oriented map whose underlying simple graph is
     triangle-free (allowing parallel same-direction arcs) has 3 pairwise edge-disjoint FASs and
     its `90°`-CW dual satisfies exact unweighted Woodall `k = 3`.
   - `planar_k33_free_bipartite` & `planar_acyclic_threeFVS_three_disjoint_fas`: planar orientations
     with an acyclic 3-vertex feedback vertex set have 3 pairwise edge-disjoint FASs (and dual
     Woodall `k = 3`).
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

/-- Convert a loopless oriented combinatorial map into a `DATG.Core.CutFlow.MultiDigraph`. -/
def orientedToMultiDigraph (M : OrientedCombMap D) (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e) :
    MultiDigraph M.Vertex M.FwdDarts where
  src := M.src
  tgt := M.tgt
  loopless := hloop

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

/-- Delete any `α`-invariant dart subset from a planar combinatorial map, preserving planarity,
vertex-orbit equivalence on surviving darts, and `α`. -/
lemma deleteEdgeSet_planar_submap :
    ∀ (k : ℕ) {D₀ : Type*} [Fintype D₀] [DecidableEq D₀] (M : CombMap D₀)
      (S : Finset D₀), S.card = k → (∀ d ∈ S, M.α d ∈ S) →
      M.IsPlanarMap →
      ∃ M' : CombMap {d : D₀ // d ∉ S},
        M'.IsPlanarMap ∧
        (∀ x y : {d : D₀ // d ∉ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
        (∀ x : {d : D₀ // d ∉ S}, (M'.α x).1 = M.α x.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D₀ _ _ M S hcard hSα hP
    by_cases hemp : S = ∅
    · subst hemp
      let e : D₀ ≃ {d : D₀ // d ∉ (∅ : Finset D₀)} :=
        { toFun := fun d => ⟨d, Finset.notMem_empty d⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' : CombMap {d : D₀ // d ∉ (∅ : Finset D₀)} :=
        { α := e.symm.trans (M.α.trans e)
          σ := e.symm.trans (M.σ.trans e)
          α_invol := fun z => Subtype.ext (M.α_invol z.1)
          α_ne := fun z h => M.α_ne z.1 (congrArg Subtype.val h) }
      have hVeq : ∀ x y : {d : D₀ // d ∉ (∅ : Finset D₀)},
          M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := fun x y => by
        simp only [CombMap.vertOf, orbitOf_eq_iff]
        exact CombMap.restrictSub_sameCycle_iff M.σ M'.σ (fun _ => rfl) x y
      have hφeq : M'.φ = e.symm.trans (M.φ.trans e) := by
        ext z
        have hinv : M'.σ⁻¹ = e.symm.trans (M.σ⁻¹.trans e) :=
          (eq_inv_of_mul_eq_one_right (by ext w; simp [M'])).symm
        change (M'.σ⁻¹ (M'.α z)).1 = M.σ⁻¹ (M.α z.1)
        rw [hinv]; simp [M', e]
      have hV : M'.numVertices = M.numVertices := numOrbits_conj_equiv e M.σ
      have hE : M'.numEdges = M.numEdges := numOrbits_conj_equiv e M.α
      have hF : M'.numFaces = M.numFaces := by
        unfold CombMap.numFaces; rw [hφeq]; exact numOrbits_conj_equiv e M.φ
      have hC : M'.numComps = M.numComps := Fintype.card_congr
        { toFun := Quotient.lift (fun x => M.compOf x.1) fun x y h =>
            M.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv => rcases huv with rfl | rfl; exact M.compRel_σ u.1; exact M.compRel_α u.1
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun d => M'.compOf (e d)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv => rcases huv with rfl | rfl; exact M'.compRel_σ (e u); exact M'.compRel_α (e u)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; rfl
          right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
      refine ⟨M', ?_, hVeq, fun _ => rfl⟩
      rw [CombMap.IsPlanarMap, CombMap.eulerChar, hV, hE, hF, hC]; exact hP
    · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hd₁ : M.α d₀ ∈ S := hSα d₀ hd₀
      let M1 := M.deleteEdge d₀
      have hP1 : M1.IsPlanarMap := CombMap.isPlanarMap_deleteEdge hP d₀
      let S1 : Finset {d : D₀ // d ≠ d₀ ∧ d ≠ M.α d₀} := Finset.univ.filter fun x => x.1 ∈ S
      have hS1_lt : S1.card < k := by
        have hsub : S1.image Subtype.val ⊆ S.erase d₀ := fun d hd => by
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          exact Finset.mem_erase.mpr ⟨x.2.1, (Finset.mem_filter.mp hx).2⟩
        calc S1.card = (S1.image Subtype.val).card := (Finset.card_image_of_injective S1 Subtype.val_injective).symm
          _ ≤ (S.erase d₀).card := Finset.card_le_card hsub
          _ < S.card := Finset.card_erase_lt_of_mem hd₀
          _ = k := hcard
      have hS1α : ∀ x ∈ S1, M1.α x ∈ S1 := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSα x.1 (Finset.mem_filter.mp hx).2⟩
      obtain ⟨M2, hP2, hV2, hα2⟩ := ih S1.card hS1_lt M1 S1 rfl hS1α hP1
      let e : {x : {d : D₀ // d ≠ d₀ ∧ d ≠ M.α d₀} // x ∉ S1} ≃ {d : D₀ // d ∉ S} :=
        { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          invFun := fun z => ⟨⟨z.1, fun h => z.2 (h ▸ hd₀), fun h => z.2 (h ▸ hd₁)⟩,
            fun h => z.2 (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' : CombMap {d : D₀ // d ∉ S} :=
        { α := e.symm.trans (M2.α.trans e)
          σ := e.symm.trans (M2.σ.trans e)
          α_invol := fun z => by
            change e (M2.α (e.symm (e (M2.α (e.symm z))))) = z; simp [M2.α_invol]
          α_ne := fun z h => by
            have := congrArg e.symm h
            simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
            exact M2.α_ne (e.symm z) this }
      have hVeq : ∀ x y : {d : D₀ // d ∉ S},
          M'.vertOf x = M'.vertOf y ↔ M2.vertOf (e.symm x) = M2.vertOf (e.symm y) := fun x y => by
        have hpow : ∀ (m : ℕ) (z : {d : D₀ // d ∉ S}),
            (M'.σ ^ m) z = e ((M2.σ ^ m) (e.symm z)) := fun m z => by
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]; simp [M']
        simp only [CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
        constructor <;> rintro ⟨m, hm⟩
        · exact ⟨m, e.injective (by rw [← hpow m x, hm, Equiv.apply_symm_apply])⟩
        · exact ⟨m, by rw [hpow m x, hm, Equiv.apply_symm_apply]⟩
      have hφeq : M'.φ = e.symm.trans (M2.φ.trans e) := by
        ext z
        have hinv : M'.σ⁻¹ = e.symm.trans (M2.σ⁻¹.trans e) :=
          (eq_inv_of_mul_eq_one_right (by ext w; simp [M'])).symm
        change (M'.σ⁻¹ (M'.α z)).1 = (e (M2.σ⁻¹ (M2.α (e.symm z)))).1
        rw [hinv]; simp [M']
      have hV : M'.numVertices = M2.numVertices := numOrbits_conj_equiv e M2.σ
      have hE : M'.numEdges = M2.numEdges := numOrbits_conj_equiv e M2.α
      have hF : M'.numFaces = M2.numFaces := by
        unfold CombMap.numFaces; rw [hφeq]; exact numOrbits_conj_equiv e M2.φ
      have hC : M'.numComps = M2.numComps := Fintype.card_congr
        { toFun := Quotient.lift (fun x => M2.compOf (e.symm x)) fun x y h =>
            M2.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · rw [show e.symm (M'.σ u) = M2.σ (e.symm u) from by simp [M']]; exact M2.compRel_σ _
                · rw [show e.symm (M'.α u) = M2.α (e.symm u) from by simp [M']]; exact M2.compRel_α _
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · rw [show e (M2.σ u) = M'.σ (e u) from by simp [M']]; exact M'.compRel_σ _
                · rw [show e (M2.α u) = M'.α (e u) from by simp [M']]; exact M'.compRel_α _
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; change M'.compOf (e (e.symm x)) = M'.compOf x; simp
          right_inv := fun c => by obtain ⟨x, rfl⟩ := M2.compOf_surjective c; change M2.compOf (e.symm (e x)) = M2.compOf x; simp }
      refine ⟨M', ?_, fun x y => ?_, fun x => congrArg Subtype.val (hα2 (e.symm x))⟩
      · rw [CombMap.IsPlanarMap, CombMap.eulerChar, hV, hE, hF, hC]; exact hP2
      · rw [hVeq x y, hV2 (e.symm x) (e.symm y), M.deleteEdge_vertOf_eq_iff d₀]; rfl

/-- Every face in a simple, triangle-free combinatorial map with minimum vertex degree `≥ 2` has
degree `≥ 4`. -/
private lemma triangleFree_faceDeg_ge_four {D₀ : Type*} [Fintype D₀] [DecidableEq D₀]
    (M : CombMap D₀) (hS : M.IsSimpleMap)
    (htf : ∀ d₁ d₂ d₃ : D₀,
      M.vertOf (M.α d₁) = M.vertOf d₂ →
      M.vertOf (M.α d₂) = M.vertOf d₃ →
      M.vertOf (M.α d₃) ≠ M.vertOf d₁)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (f : M.Face) : 4 ≤ M.faceDeg f := by
  have hge3 := M.simple_faceDeg_ge_three hS hmin f
  by_contra hlt4
  have h3 : M.faceDeg f = 3 := by omega
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
  let d1 := M.φ d
  let d2 := M.φ d1
  have hv12 : M.vertOf (M.α d) = M.vertOf d1 := by
    have hα : M.α d = M.σ d1 := by simp [d1, CombMap.φ_apply]
    rw [hα, M.vertOf_σ]
  have hv23 : M.vertOf (M.α d1) = M.vertOf d2 := by
    have hα : M.α d1 = M.σ d2 := by simp [d2, CombMap.φ_apply]
    rw [hα, M.vertOf_σ]
  have hne01 : d ≠ d1 := by
    intro h; have hα : M.α d = M.σ d := by have := congrArg M.σ h; simpa [d1, CombMap.φ_apply] using this.symm
    exact hS.1 d (by rw [hα, M.vertOf_σ])
  have hne02 : d ≠ d2 := by
    intro h
    have hα' : M.α d1 = M.σ d := by have := congrArg M.σ h; simpa [d2, CombMap.φ_apply] using this.symm
    have hhead : M.vertOf (M.α d1) = M.vertOf d := by rw [hα', M.vertOf_σ]
    have heq : d1 = M.α d := hS.2 d1 (M.α d) hv12.symm (by simpa [M.α_invol] using hhead)
    have hfix : M.σ (M.α d) = M.α d := by
      have := congrArg M.σ heq; have hφ' : M.σ d1 = M.α d := by simp [d1, CombMap.φ_apply]
      rw [hφ'] at this; exact this.symm
    have hset : (Finset.univ.filter fun x => orbitOf M.σ x = M.vertOf (M.α d)) = {M.α d} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨m, hm⟩
        have hpow : ∀ k : ℕ, (M.σ ^ k) (M.α d) = M.α d := fun k => by
          induction k with | zero => simp | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix]
        obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M.σ (M.α d) x).mp
          (((sameCycle_iff_exists_nat_pow M.σ x (M.α d)).mpr ⟨m, hm⟩).symm)
        exact hr.symm.trans (hpow r)
      · rintro rfl; exact ⟨0, by simp⟩
    have hd1 : M.vertexDeg (M.vertOf (M.α d)) = 1 := by
      unfold CombMap.vertexDeg orbitSize; rw [hset]; simp
    have := hmin (M.vertOf (M.α d)); omega
  have hne12 : d1 ≠ d2 := fun h => hne01 (M.φ.injective h)
  have htri : ({d, d1, d2} : Finset D₀) ⊆
      Finset.univ.filter fun x => orbitOf M.φ x = M.faceOf d := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact orbitOf_apply M.φ d
    · exact (orbitOf_apply M.φ d1).trans (orbitOf_apply M.φ d)
  have hcard3 : ({d, d1, d2} : Finset D₀).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
      Finset.card_pair hne12]
  have hEq : ({d, d1, d2} : Finset D₀) = Finset.univ.filter fun x => orbitOf M.φ x = M.faceOf d :=
    Finset.eq_of_subset_of_card_le htri (by
      have hfd : M.faceDeg (M.faceOf d) = 3 := h3
      show M.faceDeg (M.faceOf d) ≤ ({d, d1, d2} : Finset D₀).card
      rw [hcard3, hfd])
  have hφd2_mem : M.φ d2 ∈ ({d, d1, d2} : Finset D₀) := by
    rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (orbitOf_apply M.φ d2).trans ((orbitOf_apply M.φ d1).trans (orbitOf_apply M.φ d))⟩
  have hφd2_eq : M.φ d2 = d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hφd2_mem
    rcases hφd2_mem with h | h | h
    · exact h
    · exact absurd (M.φ.injective h) hne02.symm
    · exact absurd (M.φ.injective h) hne12.symm
  have hv31 : M.vertOf (M.α d2) = M.vertOf d := by
    have hα2 : M.α d2 = M.σ d := by have := congrArg M.σ hφd2_eq; simpa [CombMap.φ_apply] using this
    rw [hα2, M.vertOf_σ]
  exact htf d d1 d2 hv12 hv23 hv31

/-- **Triangle-Free Planar 3-Degeneracy (via `PlanarDuality.triangleFree_planar_exists_vertex_deg_le_three`):**
Every loopless planar oriented combinatorial map (allowing parallel same-direction arcs!) whose
underlying simple graph is triangle-free is 3-degenerate. -/
theorem triangleFree_planar_three_degenerate
    (M : OrientedCombMap D) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (htf : TriangleFree (underlyingSimpleGraph (orientedToMultiDigraph M hloop))) :
    IsDegenerate (underlyingSimpleGraph (orientedToMultiDigraph M hloop)) 3 := by
  intro S hS
  let G := underlyingSimpleGraph (orientedToMultiDigraph M hloop)
  -- Check if some vertex `v ∈ S` has no neighbors in `S`.
  by_cases hno_edge : ∀ v ∈ S, ∀ w ∈ S, ¬ G.Adj v w
  · obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    have hemp : S.filter (G.Adj v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
        hno_edge v hv w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
    change (S.filter (G.Adj v)).card ≤ 3
    rw [hemp]; simp
  · -- Keep exactly one edge `{d, α d}` per unordered adjacent pair `{u, w}` inside `S`!
    push Not at hno_edge
    let edgeKey : D → Sym2 M.Vertex := fun d => s(M.vertOf d, M.vertOf (M.α d))
    let inS : D → Prop := fun d => M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S
    let repOf : Sym2 M.Vertex → Option D := fun e =>
      if h : ∃ d : D, inS d ∧ edgeKey d = e then some h.choose else none
    have hrep_some : ∀ {e : Sym2 M.Vertex} {d₀ : D}, repOf e = some d₀ →
        inS d₀ ∧ edgeKey d₀ = e := fun {e d₀} hr => by
      dsimp only [repOf] at hr
      split_ifs at hr with h
      · have heq : h.choose = d₀ := Option.some.inj hr
        exact heq ▸ h.choose_spec
    have hrep_exists : ∀ {e : Sym2 M.Vertex}, (∃ d : D, inS d ∧ edgeKey d = e) →
        ∃ d₀ : D, repOf e = some d₀ ∧ inS d₀ ∧ edgeKey d₀ = e := fun h => by
      refine ⟨h.choose, ?_, h.choose_spec⟩
      dsimp only [repOf]; rw [dite_eq_left h]
    let keep : D → Prop := fun d =>
      ∃ d₀ : D, repOf (edgeKey d) = some d₀ ∧ (d = d₀ ∨ d = M.α d₀)
    have hkeep_inS : ∀ {d : D}, keep d → inS d := fun {d} ⟨d₀, hr, hor⟩ => by
      have hspec := (hrep_some hr).1
      rcases hor with rfl | rfl
      · exact hspec
      · exact ⟨hspec.2, by rw [M.α_invol]; exact hspec.1⟩
    have hkeep_α : ∀ d : D, keep d → keep (M.α d) := fun d ⟨d₀, hr, hor⟩ => by
      have hkey : edgeKey (M.α d) = edgeKey d := by simp [edgeKey, M.α_invol, Sym2.eq_swap]
      refine ⟨d₀, hkey ▸ hr, ?_⟩
      rcases hor with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (M.α_invol d₀)
    let delSet : Finset D := Finset.univ.filter fun d => ¬ keep d
    have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
      simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      intro hk; exact hd (by simpa [M.α_invol] using hkeep_α (M.α d) hk)
    obtain ⟨M', hP', hV', hα'⟩ := deleteEdgeSet_planar_submap delSet.card M.toCombMap delSet rfl hdel_α hP
    have hkeep_iff : ∀ d : D, d ∉ delSet ↔ keep d := fun d => by simp [delSet]
    have hM'_loop : ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ M.vertOf (M.α x.1) := by
      intro x heq
      cases hd : M.dir x.1
      · have hf : M.dir (M.α x.1) = true := by rw [M.dir_α, hd]; rfl
        exact hloop ⟨M.α x.1, hf⟩ (by change M.vertOf (M.α x.1) = M.vertOf (M.α (M.α x.1)); rw [M.α_invol]; exact heq.symm)
      · exact hloop ⟨x.1, hd⟩ heq
    have hM'_simple : M'.IsSimpleMap := by
      refine ⟨fun x h => hM'_loop x (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
        fun x y h1 h2 => ?_⟩
      have hv1 : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp h1
      have hv2 : M.vertOf (M.α x.1) = M.vertOf (M.α y.1) := by
        have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this
      have hkey : edgeKey x.1 = edgeKey y.1 := by simp [edgeKey, hv1, hv2]
      obtain ⟨d₁, hr₁, hxor⟩ := (hkeep_iff x.1).mp x.2
      obtain ⟨d₂, hr₂, hyor⟩ := (hkeep_iff y.1).mp y.2
      have hd_eq : d₁ = d₂ := Option.some.inj (hr₁.symm.trans (hkey ▸ hr₂))
      subst hd_eq
      rcases hxor with hx0 | hx0 <;> rcases hyor with hy0 | hy0
      · exact Subtype.ext (hx0.trans hy0.symm)
      · exfalso
        have hbad : M.vertOf (M.α y.1) = M.vertOf y.1 := by
          have : M.α y.1 = x.1 := by rw [hy0, M.α_invol, hx0]
          rw [this, hv1]
        exact hM'_loop y hbad.symm
      · exfalso
        have hbad : M.vertOf (M.α x.1) = M.vertOf x.1 := by
          have : M.α x.1 = y.1 := by rw [hx0, M.α_invol, hy0]
          rw [this, hv1.symm]
        exact hM'_loop x hbad.symm
      · exact Subtype.ext (hx0.trans hy0.symm)
    have hD'_adj : ∀ d : {d : D // d ∉ delSet}, G.Adj (M.vertOf d.1) (M.vertOf (M.α d.1)) := by
      intro d
      cases hd : M.dir d.1
      · have hf : M.dir (M.α d.1) = true := by rw [M.dir_α, hd]; rfl
        exact ⟨⟨M.α d.1, hf⟩, Or.inr ⟨rfl, by change M.vertOf (M.α (M.α d.1)) = M.vertOf d.1; rw [M.α_invol]⟩⟩
      · exact ⟨⟨d.1, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hM'_tf : ∀ d₁ d₂ d₃ : {d : D // d ∉ delSet},
        M'.vertOf (M'.α d₁) = M'.vertOf d₂ →
        M'.vertOf (M'.α d₂) = M'.vertOf d₃ →
        M'.vertOf (M'.α d₃) ≠ M'.vertOf d₁ := by
      intro d₁ d₂ d₃ h12 h23 h31
      have a12 := hD'_adj d₁
      have a23 := hD'_adj d₂
      have a31 := hD'_adj d₃
      have e12 : M.vertOf (M.α d₁.1) = M.vertOf d₂.1 := by simpa [hα'] using (hV' (M'.α d₁) d₂).mp h12
      have e23 : M.vertOf (M.α d₂.1) = M.vertOf d₃.1 := by simpa [hα'] using (hV' (M'.α d₂) d₃).mp h23
      have e31 : M.vertOf (M.α d₃.1) = M.vertOf d₁.1 := by simpa [hα'] using (hV' (M'.α d₃) d₁).mp h31
      rw [e12] at a12
      rw [e23] at a23
      rw [e31] at a31
      exact htf _ _ _ a12 a23 a31.symm
    have hex_kept_edge : ∀ {u w : M.Vertex}, u ∈ S → w ∈ S → G.Adj u w →
        ∃ d₀ : D, keep d₀ ∧ edgeKey d₀ = s(u, w) := by
      rintro u w hu hw ⟨e, he⟩
      have hdd : ∃ d : D, inS d ∧ edgeKey d = s(u, w) := by
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change M.vertOf e.1 = u at h1; change M.vertOf (M.α e.1) = w at h2
          exact ⟨e.1, ⟨h1.symm ▸ hu, h2.symm ▸ hw⟩, by simp [edgeKey, h1, h2]⟩
        · change M.vertOf e.1 = w at h1; change M.vertOf (M.α e.1) = u at h2
          exact ⟨M.α e.1, ⟨h2.symm ▸ hu, by rw [M.α_invol]; exact h1.symm ▸ hw⟩,
            by simp [edgeKey, M.α_invol, h1, h2]⟩
      obtain ⟨d, hd, hdk⟩ := hdd
      obtain ⟨d₀, hr, _, hk0⟩ := hrep_exists ⟨d, hd, hdk⟩
      exact ⟨d₀, ⟨d₀, hk0.symm ▸ hr, Or.inl rfl⟩, hk0⟩
    -- If some vertex of `S` has no incident surviving dart, its degree in `S` is `0 ≤ 3`.
    by_cases hiso : ∃ v ∈ S, ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ v
    · obtain ⟨v, hvS, hvno⟩ := hiso
      refine ⟨v, hvS, ?_⟩
      have hemp : S.filter (G.Adj v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
        have hv_mem : v ∈ s(M.vertOf d₀, M.vertOf (M.α d₀)) := by
          change v ∈ edgeKey d₀; rw [hd0_key]; exact Sym2.mem_mk_left v w
        rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
        · exact hvno ⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩ hv1.symm
        · exact hvno ⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩ hv2.symm
      change (S.filter (G.Adj v)).card ≤ 3
      rw [hemp]; simp
    · push Not at hiso
      obtain ⟨v₀, hv₀S, w₀, hw₀S, hvw₀⟩ := hno_edge
      obtain ⟨x₀, _⟩ := hiso v₀ hv₀S
      have hne' : Nonempty {d : D // d ∉ delSet} := ⟨x₀⟩
      have hex_le3 : ∃ v' : M'.Vertex, M'.vertexDeg v' ≤ 3 := by
        by_cases hmin2 : ∀ v' : M'.Vertex, 2 ≤ M'.vertexDeg v'
        · exact M'.triangleFree_planar_exists_vertex_deg_le_three hne' hP'
            (triangleFree_faceDeg_ge_four M' hM'_simple hM'_tf hmin2)
        · push Not at hmin2; obtain ⟨v', hv'⟩ := hmin2; exact ⟨v', by omega⟩
      obtain ⟨v', hv'_deg⟩ := hex_le3
      obtain ⟨xv, hxv⟩ := orbitOf_surjective M'.σ v'
      have hvS : M.vertOf xv.1 ∈ S := (hkeep_inS ((hkeep_iff xv.1).mp xv.2)).1
      refine ⟨M.vertOf xv.1, hvS, ?_⟩
      -- Map every neighbor `w ∈ S` of `M.vertOf xv.1` injectively to a dart at `v'` in `M'`.
      have hle : (S.filter (G.Adj (M.vertOf xv.1))).card ≤ M'.vertexDeg v' := by
        have hinj : ∀ w ∈ S.filter (G.Adj (M.vertOf xv.1)),
            ∃ y : {d : D // d ∉ delSet}, M'.vertOf y = v' ∧ M.vertOf (M.α y.1) = w := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
          obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
          have heq_sym : s(M.vertOf d₀, M.vertOf (M.α d₀)) = s(M.vertOf xv.1, w) := hd0_key
          rcases Sym2.eq_iff.mp heq_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩,
              ((hV' _ xv).mpr h1).trans hxv, h2⟩
          · exact ⟨⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩,
              ((hV' _ xv).mpr h2).trans hxv, by rwa [M.α_invol]⟩
        let f : M.Vertex → {d : D // d ∉ delSet} := fun w =>
          if h : w ∈ S.filter (G.Adj (M.vertOf xv.1)) then (hinj w h).choose else xv
        calc (S.filter (G.Adj (M.vertOf xv.1))).card
            ≤ (Finset.univ.filter fun y : {d : D // d ∉ delSet} => M'.vertOf y = v').card := by
              refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hfeq => ?_)
              · have hw' : w ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [f]; rw [dite_eq_left hw']
                exact (hinj w hw').choose_spec.1
              · have hw₁' : w₁ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₁
                have hw₂' : w₂ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₂
                dsimp only [f] at hfeq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at hfeq
                have h1 := (hinj w₁ hw₁').choose_spec.2
                have h2 := (hinj w₂ hw₂').choose_spec.2
                rw [hfeq] at h1; exact h1.symm.trans h2
          _ = M'.vertexDeg v' := rfl
      exact hle.trans hv'_deg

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

/-- **Nonplanarity of `K_{3,3}` (via `PlanarDuality.triangleFree_planar_edge_bound`):**
No planar combinatorial map contains 3 vertices on side `A` and 3 distinct vertices on side `B`
with an edge joining every `a ∈ A` to every `b ∈ B`. -/
theorem planar_k33_free {M : CombMap D} (hP : M.IsPlanarMap)
    (a b : Fin 3 → M.Vertex)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ i j : Fin 3, a i ≠ b j)
    (hedge : ∀ i j : Fin 3, ∃ d : D, M.vertOf d = a i ∧ M.vertOf (M.α d) = b j) : False := by
  let rep : Fin 3 × Fin 3 → D := fun p => (hedge p.1 p.2).choose
  have hrep_s : ∀ p, M.vertOf (rep p) = a p.1 := fun p => (hedge p.1 p.2).choose_spec.1
  have hrep_t : ∀ p, M.vertOf (M.α (rep p)) = b p.2 := fun p => (hedge p.1 p.2).choose_spec.2
  let kept : Finset D := (Finset.univ.image rep) ∪ (Finset.univ.image fun p => M.α (rep p))
  have hkept_α : ∀ d ∈ kept, M.α d ∈ kept := by
    intro d hd; rcases Finset.mem_union.mp hd with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
      rw [M.α_invol]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  let delSet : Finset D := Finset.univ \ kept
  have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hk => ?_⟩
    exact (Finset.mem_sdiff.mp hd).2 (by simpa [M.α_invol] using hkept_α (M.α d) hk)
  obtain ⟨M', hP', hV', hα'⟩ := deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
  have hmem_kept : ∀ d : D, d ∉ delSet ↔ d ∈ kept := fun d => by simp [delSet]
  have hdisj_img : Disjoint (Finset.univ.image rep) (Finset.univ.image fun p => M.α (rep p)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q, _, heq⟩
    have hv1 : M.vertOf (rep p) = a p.1 := hrep_s p
    have hv2 : M.vertOf (M.α (rep q)) = b q.2 := hrep_t q
    rw [heq] at hv2; exact hdisj p.1 q.2 (hv1.symm.trans hv2)
  have hrep_inj : Function.Injective rep := fun p q h => by
    have h1 : a p.1 = a q.1 := by rw [← hrep_s p, h, hrep_s q]
    have h2 : b p.2 = b q.2 := by rw [← hrep_t p, h, hrep_t q]
    exact Prod.ext (ha_inj h1) (hb_inj h2)
  have hkept_card : kept.card = 18 := by
    have hinj2 : Function.Injective (fun p : Fin 3 × Fin 3 => M.α (rep p)) :=
      fun p q h => hrep_inj (M.α.injective h)
    rw [Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injective _ hrep_inj,
      Finset.card_image_of_injective _ hinj2]
    simp
  have hD'_card : Fintype.card {d : D // d ∉ delSet} = 18 := by
    have hfilt : (Finset.univ.filter fun d : D => d ∉ delSet) = kept := by ext d; simp [hmem_kept]
    calc Fintype.card {d : D // d ∉ delSet}
        = (Finset.univ.filter fun d : D => d ∉ delSet).card := Fintype.card_subtype _
      _ = kept.card := congrArg Finset.card hfilt
      _ = 18 := hkept_card
  have hE' : M'.numEdges = 9 := by
    have hh := M'.sum_vertex_deg_eq_two_edges
    have hsum : ∑ v : M'.Vertex, M'.vertexDeg v = Fintype.card {d : D // d ∉ delSet} :=
      sum_orbitSize_eq_card M'.σ
    omega
  -- Map `Fin 3 ⊕ Fin 3` bijectively onto `M'.Vertex`.
  let dA : Fin 3 → {d : D // d ∉ delSet} := fun i =>
    ⟨rep (i, 0), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩))⟩
  let dB : Fin 3 → {d : D // d ∉ delSet} := fun j =>
    ⟨M.α (rep (0, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩))⟩
  let vmap : Fin 3 ⊕ Fin 3 → M'.Vertex
    | Sum.inl i => M'.vertOf (dA i)
    | Sum.inr j => M'.vertOf (dB j)
  have hvmap_bij : Function.Bijective vmap := by
    refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases x with i | i <;> rcases y with j | j
      · have := (hV' (dA i) (dA j)).mp hxy; simp only [dA, hrep_s] at this; exact congrArg Sum.inl (ha_inj this)
      · have := (hV' (dA i) (dB j)).mp hxy; simp only [dA, dB, hrep_s, hrep_t] at this; exact absurd this (hdisj i j)
      · have := (hV' (dB i) (dA j)).mp hxy; simp only [dA, dB, hrep_s, hrep_t] at this; exact absurd this.symm (hdisj j i)
      · have := (hV' (dB i) (dB j)).mp hxy; simp only [dB, hrep_t] at this; exact congrArg Sum.inr (hb_inj this)
    · obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, _, hp⟩
        refine ⟨Sum.inl p.1, (hV' (dA p.1) x).mpr ?_⟩
        simp only [dA, ← hp, hrep_s]
      · rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        refine ⟨Sum.inr p.2, (hV' (dB p.2) x).mpr ?_⟩
        simp only [dB, ← hp, hrep_t]
  have hV'_card : M'.numVertices = 6 := by
    have := Fintype.card_congr (Equiv.ofBijective vmap hvmap_bij)
    simpa [CombMap.numVertices, numOrbits] using this.symm
  -- `M'` is simple, bipartite, connected, and every vertex has degree 3 ≥ 2.
  have hM'_simple : M'.IsSimpleMap := by
    have hloop' : ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ M.vertOf (M.α x.1) := fun x => by
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, _, hp⟩
        rw [← hp, hrep_s, hrep_t]; exact hdisj p.1 p.2
      · rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        rw [← hp, M.α_invol, hrep_t, hrep_s]; exact (hdisj p.1 p.2).symm
    refine ⟨fun x h => hloop' x (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
      fun x y h1 h2 => Subtype.ext ?_⟩
    have hv1 : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp h1
    have hv2 : M.vertOf (M.α x.1) = M.vertOf (M.α y.1) := by
      have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this
    rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with hx1 | hx2 <;>
    rcases Finset.mem_union.mp ((hmem_kept y.1).mp y.2) with hy1 | hy2
    · rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_s, hrep_s] at hv1
      rw [← hp, ← hq, hrep_t, hrep_t] at hv2
      rw [← hp, ← hq, Prod.ext (ha_inj hv1) (hb_inj hv2)]
    · rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_s, hrep_t] at hv1; exact absurd hv1 (hdisj p.1 q.2)
    · rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_t, hrep_s] at hv1; exact absurd hv1.symm (hdisj q.1 p.2)
    · rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_t, hrep_t] at hv1
      rw [← hp, ← hq, M.α_invol, M.α_invol, hrep_s, hrep_s] at hv2
      rw [← hp, ← hq, Prod.ext (ha_inj hv2) (hb_inj hv1)]
  let isA : {d : D // d ∉ delSet} → Prop := fun x => x.1 ∈ Finset.univ.image rep
  have hbip : ∀ x : {d : D // d ∉ delSet}, isA (M'.α x) ↔ ¬ isA x := fun x => by
    constructor
    · intro h1 h2
      have hα_in : M.α x.1 ∈ Finset.univ.image rep := by simpa [isA, hα' x] using h1
      exact Finset.disjoint_left.mp hdisj_img hα_in
        (by rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
            exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, by rw [hp]⟩)
    · intro hnot
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with h1 | h2
      · exact absurd h1 hnot
      · rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        simp only [isA, hα' x, ← hp, M.α_invol]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  have hisA_σ : ∀ x : {d : D // d ∉ delSet}, isA (M'.σ x) ↔ isA x := by
    suffices hsame : ∀ x y : {d : D // d ∉ delSet}, M'.vertOf x = M'.vertOf y → (isA x ↔ isA y) by
      intro x; exact hsame (M'.σ x) x (M'.vertOf_σ x)
    intro x y hv
    have hvM : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp hv
    rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with hx1 | hx2 <;>
    rcases Finset.mem_union.mp ((hmem_kept y.1).mp y.2) with hy1 | hy2
    · exact ⟨fun _ => hy1, fun _ => hx1⟩
    · exfalso
      rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_s, hrep_t] at hvM; exact hdisj p.1 q.2 hvM
    · exfalso
      rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_t, hrep_s] at hvM; exact hdisj q.1 p.2 hvM.symm
    · exact ⟨fun hx => absurd hx (by intro h; exact Finset.disjoint_left.mp hdisj_img h hx2),
             fun hy => absurd hy (by intro h; exact Finset.disjoint_left.mp hdisj_img h hy2)⟩
  have hM'_tf : ∀ d₁ d₂ d₃ : {d : D // d ∉ delSet},
      M'.vertOf (M'.α d₁) = M'.vertOf d₂ →
      M'.vertOf (M'.α d₂) = M'.vertOf d₃ →
      M'.vertOf (M'.α d₃) ≠ M'.vertOf d₁ := by
    intro d₁ d₂ d₃ h12 h23 h31
    have hc : ∀ x y, M'.vertOf x = M'.vertOf y → (isA x ↔ isA y) := fun x y hv => by
      have hvM := (hV' x y).mp hv
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with hx1 | hx2 <;>
      rcases Finset.mem_union.mp ((hmem_kept y.1).mp y.2) with hy1 | hy2
      · exact ⟨fun _ => hy1, fun _ => hx1⟩
      · rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩; rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
        rw [← hp, ← hq, hrep_s, hrep_t] at hvM; exact absurd hvM (hdisj p.1 q.2)
      · rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩; rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
        rw [← hp, ← hq, hrep_t, hrep_s] at hvM; exact absurd hvM.symm (hdisj q.1 p.2)
      · exact ⟨fun hx => absurd hx fun h => Finset.disjoint_left.mp hdisj_img h hx2,
               fun hy => absurd hy fun h => Finset.disjoint_left.mp hdisj_img h hy2⟩
    have s1 := (hbip d₁).symm.trans (hc (M'.α d₁) d₂ h12)
    have s2 := (hbip d₂).symm.trans (hc (M'.α d₂) d₃ h23)
    have s3 := (hbip d₃).symm.trans (hc (M'.α d₃) d₁ h31)
    exact (by
      intro P Q R h1 h2 h3
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all
      : ∀ P Q R : Prop, (¬P ↔ Q) → (¬Q ↔ R) → (¬R ↔ P) → False) _ _ _ s1 s2 s3
  have hmin2 : ∀ v : M'.Vertex, 2 ≤ M'.vertexDeg v := by
    intro v
    obtain ⟨x, rfl⟩ := hvmap_bij.2 v
    rcases x with i | j
    · let y0 : {d : D // d ∉ delSet} := ⟨rep (i, 0), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩))⟩
      let y1 : {d : D // d ∉ delSet} := ⟨rep (i, 1), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 1), Finset.mem_univ _, rfl⟩))⟩
      have hne : y0 ≠ y1 := fun h => by
        have := congrArg (fun z : {d : D // d ∉ delSet} => M.vertOf (M.α z.1)) h
        simp only [y0, y1, hrep_t] at this; exact absurd (hb_inj this) (by decide)
      have hsub : ({y0, y1} : Finset {d : D // d ∉ delSet}) ⊆
          Finset.univ.filter fun w => orbitOf M'.σ w = vmap (Sum.inl i) := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y0 (dA i)).mpr (by simp [y0, dA, hrep_s])⟩
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y1 (dA i)).mpr (by simp [y1, dA, hrep_s])⟩
      calc 2 = ({y0, y1} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ M'.vertexDeg (vmap (Sum.inl i)) := Finset.card_le_card hsub
    · let y0 : {d : D // d ∉ delSet} := ⟨M.α (rep (0, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩))⟩
      let y1 : {d : D // d ∉ delSet} := ⟨M.α (rep (1, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(1, j), Finset.mem_univ _, rfl⟩))⟩
      have hne : y0 ≠ y1 := fun h => by
        have := congrArg (fun z : {d : D // d ∉ delSet} => M.vertOf (M.α z.1)) h
        simp only [y0, y1, M.α_invol, hrep_s] at this; exact absurd (ha_inj this) (by decide)
      have hsub : ({y0, y1} : Finset {d : D // d ∉ delSet}) ⊆
          Finset.univ.filter fun w => orbitOf M'.σ w = vmap (Sum.inr j) := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y0 (dB j)).mpr (by simp [y0, dB, hrep_t])⟩
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y1 (dB j)).mpr (by simp [y1, dB, hrep_t])⟩
      calc 2 = ({y0, y1} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ M'.vertexDeg (vmap (Sum.inr j)) := Finset.card_le_card hsub
  have hconn' : M'.numComps = 1 := by
    have hcomp_v : ∀ x y : {d : D // d ∉ delSet}, M'.vertOf x = M'.vertOf y → M'.compRel x y :=
      fun x y h => M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h)
    have hsub : Subsingleton M'.Comp := ⟨fun c1 c2 => by
      obtain ⟨x1, rfl⟩ := M'.compOf_surjective c1
      obtain ⟨x2, rfl⟩ := M'.compOf_surjective c2
      have hto0 : ∀ x : {d : D // d ∉ delSet}, M'.compRel x (dA 0) := fun x => by
        obtain ⟨s, hs⟩ := hvmap_bij.2 (M'.vertOf x)
        have h1 : M'.compRel x (match s with | Sum.inl i => dA i | Sum.inr j => dB j) := by
          cases s <;> exact hcomp_v _ _ hs.symm
        refine Relation.EqvGen.trans _ _ _ h1 ?_
        cases s with
        | inl i =>
          let e1 : {d : D // d ∉ delSet} := ⟨rep (i, 0), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩))⟩
          let e2 : {d : D // d ∉ delSet} := ⟨M.α (rep (0, 0)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩))⟩
          exact Relation.EqvGen.trans _ _ _ (hcomp_v (dA i) e1 ((hV' _ _).mpr (by simp [dA, e1, hrep_s])))
            (Relation.EqvGen.trans _ _ _ (M'.compRel_α e1)
              (Relation.EqvGen.trans _ _ _ (hcomp_v (M'.α e1) e2 ((hV' _ _).mpr (by simp [hα', e1, e2, hrep_t])))
                (Relation.EqvGen.trans _ _ _ (M'.compRel_α e2)
                  (hcomp_v (M'.α e2) (dA 0) ((hV' _ _).mpr (by simp [hα', e2, dA, M.α_invol, hrep_s]))))))
        | inr j =>
          let e1 : {d : D // d ∉ delSet} := ⟨M.α (rep (0, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩))⟩
          exact Relation.EqvGen.trans _ _ _ (hcomp_v (dB j) e1 ((hV' _ _).mpr (by simp [dB, e1, hrep_t])))
            (Relation.EqvGen.trans _ _ _ (M'.compRel_α e1)
              (hcomp_v (M'.α e1) (dA 0) ((hV' _ _).mpr (by simp [hα', e1, dA, M.α_invol, hrep_s]))))
      exact M'.compOf_eq_iff.mpr (Relation.EqvGen.trans _ _ _ (hto0 x1) (Relation.EqvGen.symm _ _ (hto0 x2)))⟩
    have : Unique M'.Comp := ⟨⟨M'.compOf (dA 0)⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  have hbound := M'.triangleFree_planar_edge_bound hconn' hP'
    (triangleFree_faceDeg_ge_four M' hM'_simple hM'_tf hmin2)
  rw [hE', hV'_card] at hbound
  omega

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

omit [Fintype V] in
/-- **Two-Laminar Hypergraph Total Unimodularity (via `TotalUnimodularity.laminar_alternating_vertex_sum`):**
Stacking vertex-indicator matrices of any two laminar families `ℒ₁, ℒ₂` yields a totally unimodular
integer matrix. -/
theorem twoLaminar_isTotallyUnimodular (ℒ₁ ℒ₂ : Finset (Finset V))
    (h₁ : IsLaminar ℒ₁) (h₂ : IsLaminar ℒ₂) :
    IsTotallyUnimodular
      (fun (r : {U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) (v : V) =>
        match r with
        | Sum.inl U => if v ∈ U.1 then (1 : ℤ) else 0
        | Sum.inr U => if v ∈ U.1 then (1 : ℤ) else 0) := by
  let M : Matrix ({U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) V ℤ :=
    fun r v => match r with
      | Sum.inl U => if v ∈ U.1 then 1 else 0
      | Sum.inr U => if v ∈ U.1 then 1 else 0
  apply isTotallyUnimodular_of_equitableRowSigning (M := M)
  intro S _
  let S₁ : Finset (Finset V) := S.biUnion fun r => match r with | Sum.inl U => {U.1} | Sum.inr _ => ∅
  let S₂ : Finset (Finset V) := S.biUnion fun r => match r with | Sum.inl _ => ∅ | Sum.inr U => {U.1}
  have hS₁_lam : IsLaminar S₁ := fun U hU W hW => by
    have hU' : U ∈ ℒ₁ := by
      rcases Finset.mem_biUnion.mp hU with ⟨r, _, hr⟩
      cases r with | inl X => rw [Finset.mem_singleton.mp hr]; exact X.2 | inr _ => simp at hr
    have hW' : W ∈ ℒ₁ := by
      rcases Finset.mem_biUnion.mp hW with ⟨r, _, hr⟩
      cases r with | inl X => rw [Finset.mem_singleton.mp hr]; exact X.2 | inr _ => simp at hr
    exact h₁ U hU' W hW'
  have hS₂_lam : IsLaminar S₂ := fun U hU W hW => by
    have hU' : U ∈ ℒ₂ := by
      rcases Finset.mem_biUnion.mp hU with ⟨r, _, hr⟩
      cases r with | inl _ => simp at hr | inr X => rw [Finset.mem_singleton.mp hr]; exact X.2
    have hW' : W ∈ ℒ₂ := by
      rcases Finset.mem_biUnion.mp hW with ⟨r, _, hr⟩
      cases r with | inl _ => simp at hr | inr X => rw [Finset.mem_singleton.mp hr]; exact X.2
    exact h₂ U hU' W hW'
  let sgn : ({U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) → ℤ := fun r =>
    match r with
    | Sum.inl U => (-1 : ℤ) ^ laminarDepth S₁ U.1
    | Sum.inr U => -((-1 : ℤ) ^ laminarDepth S₂ U.1)
  refine ⟨sgn, fun r _ => ?_, fun v => ?_⟩
  · cases r with
    | inl U =>
      rcases neg_one_pow_eq_or ℤ (laminarDepth S₁ U.1) with h | h <;> simp [sgn, h]
    | inr U =>
      rcases neg_one_pow_eq_or ℤ (laminarDepth S₂ U.1) with h | h <;> simp [sgn, h]
  · let T₁ := S.filter fun r => match r with | Sum.inl _ => True | Sum.inr _ => False
    let T₂ := S.filter fun r => match r with | Sum.inl _ => False | Sum.inr _ => True
    have hsplit : S = T₁ ∪ T₂ := by
      ext r; cases r <;> simp [T₁, T₂]
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; cases r <;> simp [T₁, T₂] at hr1 hr2
    have hsum1 : ∑ r ∈ T₁, sgn r * M r v =
        ∑ U ∈ S₁, (-1 : ℤ) ^ laminarDepth S₁ U * (if v ∈ U then 1 else 0) := by
      refine Finset.sum_bij (fun r _ => match r with | Sum.inl U => U.1 | Sum.inr U => U.1)
        (fun r hr => by
          cases r with
          | inl U => exact Finset.mem_biUnion.mpr ⟨Sum.inl U, (Finset.mem_filter.mp hr).1, Finset.mem_singleton_self _⟩
          | inr U => simp [T₁] at hr)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          cases r₁ with
          | inl U₁ => cases r₂ with | inl U₂ => exact congrArg Sum.inl (Subtype.ext heq) | inr _ => simp [T₁] at hr₂
          | inr _ => simp [T₁] at hr₁)
        (fun U hU => by
          rcases Finset.mem_biUnion.mp hU with ⟨r, hrS, hrU⟩
          cases r with
          | inl X =>
            rw [Finset.mem_singleton.mp hrU]
            exact ⟨Sum.inl X, Finset.mem_filter.mpr ⟨hrS, trivial⟩, rfl⟩
          | inr _ => simp at hrU)
        (fun r hr => by cases r with | inl U => rfl | inr _ => simp [T₁] at hr)
    have hsum2 : ∑ r ∈ T₂, sgn r * M r v =
        -(∑ U ∈ S₂, (-1 : ℤ) ^ laminarDepth S₂ U * (if v ∈ U then 1 else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ => match r with | Sum.inl U => U.1 | Sum.inr U => U.1)
        (fun r hr => by
          cases r with
          | inl _ => simp [T₂] at hr
          | inr U => exact Finset.mem_biUnion.mpr ⟨Sum.inr U, (Finset.mem_filter.mp hr).1, Finset.mem_singleton_self _⟩)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          cases r₁ with
          | inl _ => simp [T₂] at hr₁
          | inr U₁ => cases r₂ with | inl _ => simp [T₂] at hr₂ | inr U₂ => exact congrArg Sum.inr (Subtype.ext heq))
        (fun U hU => by
          rcases Finset.mem_biUnion.mp hU with ⟨r, hrS, hrU⟩
          cases r with
          | inl _ => simp at hrU
          | inr X =>
            rw [Finset.mem_singleton.mp hrU]
            exact ⟨Sum.inr X, Finset.mem_filter.mpr ⟨hrS, trivial⟩, rfl⟩)
        (fun r hr => by cases r with | inl _ => simp [T₂] at hr | inr U => dsimp only [sgn, M]; split_ifs <;> ring)
    rw [hsplit, Finset.sum_union hdisj, hsum1, hsum2]
    have hl1 : ∑ U ∈ S₁, (-1 : ℤ) ^ laminarDepth S₁ U * (if v ∈ U then 1 else 0) =
        if (S₁.filter fun U => v ∈ U).card % 2 = 1 then 1 else 0 := by
      convert laminar_alternating_vertex_sum S₁ hS₁_lam v
    have hl2 : ∑ U ∈ S₂, (-1 : ℤ) ^ laminarDepth S₂ U * (if v ∈ U then 1 else 0) =
        if (S₂.filter fun U => v ∈ U).card % 2 = 1 then 1 else 0 := by
      convert laminar_alternating_vertex_sum S₂ hS₂_lam v
    rw [hl1, hl2]; split_ifs <;> decide

/-- Convert a cross-free family into a laminar family by complementing every set containing `v₀`. -/
private lemma laminar_of_crossFree_root (v₀ : V) (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) :
    IsLaminar (ℱ.image fun U => if v₀ ∈ U then Uᶜ else U) := by
  intro X hX Y hY
  rcases Finset.mem_image.mp hX with ⟨U, hU, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨W, hW, rfl⟩
  have hrel := hcf U hU W hW
  by_cases hu : v₀ ∈ U <;> by_cases hw : v₀ ∈ W
  · simp only [hu, hw, ite_true]
    rcases hrel with hsub | hsub | hdisj | huniv
    · exact Or.inr (Or.inl (Finset.compl_subset_compl.mpr hsub))
    · exact Or.inl (Finset.compl_subset_compl.mpr hsub)
    · exfalso; exact Finset.disjoint_left.mp hdisj hu hw
    · right; right; rw [Finset.disjoint_left]; intro x hx1 hx2
      have : x ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
      rcases Finset.mem_union.mp this with h | h
      · exact (Finset.mem_compl.mp hx1) h
      · exact (Finset.mem_compl.mp hx2) h
  · simp only [hu, hw, ite_true, ite_false]
    rcases hrel with hsub | hsub | hdisj | huniv
    · exfalso; exact hw (hsub hu)
    · right; right; rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_compl.mp hx1) (hsub hx2)
    · exact Or.inr (Or.inl fun x hx => Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hx))
    · exact Or.inl fun x hx => by
        have h' : x ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
        exact (Finset.mem_union.mp h').resolve_left (Finset.mem_compl.mp hx)
  · simp only [hu, hw, ite_true, ite_false]
    rcases hrel with hsub | hsub | hdisj | huniv
    · right; right; rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_compl.mp hx2) (hsub hx1)
    · exfalso; exact hu (hsub hw)
    · exact Or.inl fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hx)
    · exact Or.inr (Or.inl fun x hx => by
        have h' : x ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
        exact (Finset.mem_union.mp h').resolve_right (Finset.mem_compl.mp hx))
  · simp only [hu, hw, ite_false]
    rcases hrel with hsub | hsub | hdisj | huniv
    · exact Or.inl hsub
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj)
    · exfalso
      have : v₀ ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv v₀).mpr (Finset.mem_univ v₀)
      exact (Finset.mem_union.mp this).elim hu hw

/-- **Astra #117 Lemma 2.1 (Part 1 — Crossing-Supermodular Base Matroid):**
Given a crossing family `𝒞` on `V`, ground set `E : Finset V`, integer `r : ℕ`, and
crossing-supermodular `p : Finset V → ℤ`, if `{B ⊆ E | |B| = r ∧ ∀ U ∈ 𝒞, p U ≤ |B ∩ U|}` is
nonempty, it forms the basis family of a `FinMatroid {v // v ∈ E}`. -/
def crossingBaseMatroid (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ)
    (hne : ∃ B : Finset {v : V // v ∈ E}, B.card = r ∧
      ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ)) :
    FinMatroid {v : V // v ∈ E} := by
  let IsBase : Finset {v : V // v ∈ E} → Prop := fun B =>
    B.card = r ∧ ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ)
  -- Symmetric basis exchange (Astra #117 Lemma 2.1 proof!).
  have hexch : ∀ B C : Finset {v : V // v ∈ E}, IsBase B → IsBase C →
      ∀ e ∈ B \ C, ∃ f ∈ C \ B, IsBase (insert f (B.erase e)) := by
    intro B C hB hC e he
    rcases Finset.mem_sdiff.mp he with ⟨heB, heC⟩
    let 𝒯 : Finset (Finset V) := 𝒞.filter fun U =>
      e.1 ∈ U ∧ ((B.filter fun a => a.1 ∈ U).card : ℤ) = p U
    -- `𝒯` is closed under intersection whenever `U ∪ W ≠ univ`.
    have h𝒯_inter : ∀ U ∈ 𝒯, ∀ W ∈ 𝒯, U ∪ W ≠ Finset.univ → U ∩ W ∈ 𝒯 := by
      intro U hU W hW hne_univ
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, heU, hUtight⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, heW, hWtight⟩
      by_cases hsub1 : U ⊆ W
      · rwa [Finset.inter_eq_left.mpr hsub1]
      · by_cases hsub2 : W ⊆ U
        · rwa [Finset.inter_eq_right.mpr hsub2]
        · have hcross : Crosses U W := ⟨⟨e.1, Finset.mem_inter.mpr ⟨heU, heW⟩⟩, hne_univ, hsub1, hsub2⟩
          obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hcross
          have hmod : (B.filter fun a => a.1 ∈ U ∩ W).card + (B.filter fun a => a.1 ∈ U ∪ W).card =
              (B.filter fun a => a.1 ∈ U).card + (B.filter fun a => a.1 ∈ W).card := by
            have h1 : ∀ X : Finset V, (B.filter fun a => a.1 ∈ X).card =
                ∑ a ∈ B, if a.1 ∈ X then (1 : ℕ) else 0 := fun X => by rw [Finset.card_filter]
            rw [h1, h1, h1, h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ => by by_cases h1' : a.1 ∈ U <;> by_cases h2' : a.1 ∈ W <;> simp [h1', h2']
          have hI_ge := hB.2 (U ∩ W) hI𝒞
          have hUcup_ge := hB.2 (U ∪ W) hUcup𝒞
          have hps := hp U hU𝒞 W hW𝒞 hcross
          have hmodZ : ((B.filter fun a => a.1 ∈ U ∩ W).card : ℤ) +
              ((B.filter fun a => a.1 ∈ U ∪ W).card : ℤ) =
              ((B.filter fun a => a.1 ∈ U).card : ℤ) + ((B.filter fun a => a.1 ∈ W).card : ℤ) := by
            exact_mod_cast hmod
          exact Finset.mem_filter.mpr ⟨hI𝒞, Finset.mem_inter.mpr ⟨heU, heW⟩, by linarith⟩
    -- Maximal complements `Uᶜ` for `U ∈ 𝒯` are pairwise disjoint!
    let ℳ : Finset (Finset V) := 𝒯.filter fun U => ∀ W ∈ 𝒯, W ⊆ U → W = U
    let comps : Finset (Finset V) := ℳ.image fun U => Uᶜ
    have hdisj_comps : ∀ X ∈ comps, ∀ Y ∈ comps, X ≠ Y → Disjoint X Y := by
      intro X hX Y hY hneXY
      rcases Finset.mem_image.mp hX with ⟨U, hUℳ, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨W, hWℳ, rfl⟩
      have hneUW : U ≠ W := fun h => hneXY (by rw [h])
      rcases Finset.mem_filter.mp hUℳ with ⟨hU𝒯, hUmin⟩
      rcases Finset.mem_filter.mp hWℳ with ⟨hW𝒯, hWmin⟩
      by_contra hnd
      rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      obtain ⟨z, hz⟩ := hnd
      have hne_univ : U ∪ W ≠ Finset.univ := fun hu => by
        have := hu ▸ Finset.mem_univ z
        rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
        exact (Finset.mem_union.mp this).elim (Finset.mem_compl.mp hz1) (Finset.mem_compl.mp hz2)
      have hI𝒯 : U ∩ W ∈ 𝒯 := h𝒯_inter U hU𝒯 W hW𝒯 hne_univ
      have hIU : U ∩ W = U := hUmin (U ∩ W) hI𝒯 Finset.inter_subset_left
      have hIW : U ∩ W = W := hWmin (U ∩ W) hI𝒯 Finset.inter_subset_right
      exact hneUW (hIU.symm.trans hIW)
    let K : Finset V := comps.biUnion id
    -- On every `X ∈ comps`, `|C ∩ X| ≤ |B ∩ X|`, so on `Kᶜ` we have `|B ∩ Kᶜ| ≤ |C ∩ Kᶜ|`.
    have hle_on_comp : ∀ X ∈ comps,
        (C.filter fun a => a.1 ∈ X).card ≤ (B.filter fun a => a.1 ∈ X).card := by
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨U, hUℳ, rfl⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hUℳ).1 with ⟨hU𝒞, _, hUtight⟩
      have hCU : ((C.filter fun a => a.1 ∈ U).card : ℤ) ≥ p U := hC.2 U hU𝒞
      have hBsplit : (B.filter fun a => a.1 ∈ U).card + (B.filter fun a => a.1 ∈ Uᶜ).card = B.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun a _ h1 h2 => (Finset.mem_compl.mp h2) h1)]
        congr 1; ext a; by_cases h : a.1 ∈ U <;> simp [h]
      have hCsplit : (C.filter fun a => a.1 ∈ U).card + (C.filter fun a => a.1 ∈ Uᶜ).card = C.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun a _ h1 h2 => (Finset.mem_compl.mp h2) h1)]
        congr 1; ext a; by_cases h : a.1 ∈ U <;> simp [h]
      have hBC : B.card = C.card := hB.1.trans hC.1.symm
      omega
    have hle_K : (C.filter fun a => a.1 ∈ K).card ≤ (B.filter fun a => a.1 ∈ K).card := by
      have hsum_card : ∀ S : Finset {v : V // v ∈ E},
          (S.filter fun a => a.1 ∈ K).card = ∑ X ∈ comps, (S.filter fun a => a.1 ∈ X).card := by
        intro S
        have hEq : (S.filter fun a => a.1 ∈ K) = comps.biUnion fun X => S.filter fun a => a.1 ∈ X := by
          ext a; simp only [Finset.mem_filter, Finset.mem_biUnion, K, id]
          exact ⟨fun ⟨h1, X, hX, h2⟩ => ⟨X, hX, h1, h2⟩, fun ⟨X, hX, h1, h2⟩ => ⟨h1, X, hX, h2⟩⟩
        rw [hEq, Finset.card_biUnion]
        intro X hX Y hY hne
        exact Finset.disjoint_filter.mpr fun a _ h1 h2 =>
          Finset.disjoint_left.mp (hdisj_comps X hX Y hY hne) h1 h2
      rw [hsum_card C, hsum_card B]
      exact Finset.sum_le_sum hle_on_comp
    -- `e ∈ B \ C` lies in `Kᶜ`, so `(C \ B) ∩ Kᶜ` is nonempty!
    have he_notK : e.1 ∉ K := by
      intro hmem
      rcases Finset.mem_biUnion.mp hmem with ⟨X, hX, heX⟩
      rcases Finset.mem_image.mp hX with ⟨U, hUℳ, rfl⟩
      exact (Finset.mem_compl.mp heX) (Finset.mem_filter.mp (Finset.mem_filter.mp hUℳ).1).2.1
    have hB_K_le_C_K : (B.filter fun a => a.1 ∉ K).card ≤ (C.filter fun a => a.1 ∉ K).card := by
      have hBsplit : (B.filter fun a => a.1 ∈ K).card + (B.filter fun a => a.1 ∉ K).card = B.card :=
        Finset.card_filter_add_card_filter_not _
      have hCsplit : (C.filter fun a => a.1 ∈ K).card + (C.filter fun a => a.1 ∉ K).card = C.card :=
        Finset.card_filter_add_card_filter_not _
      have hBC : B.card = C.card := hB.1.trans hC.1.symm
      omega
    have hex_f : ∃ f ∈ C \ B, f.1 ∉ K := by
      by_contra hall; push Not at hall
      have hsub : (C.filter fun a => a.1 ∉ K) ⊆ (B.filter fun a => a.1 ∉ K).erase e := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haC, haK⟩
        have haB : a ∈ B := by by_contra hna; exact haK (hall a (Finset.mem_sdiff.mpr ⟨haC, hna⟩))
        have hne : a ≠ e := fun h => heC (h ▸ haC)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨haB, haK⟩⟩
      have he_in : e ∈ B.filter fun a => a.1 ∉ K := Finset.mem_filter.mpr ⟨heB, he_notK⟩
      have hlt : ((B.filter fun a => a.1 ∉ K).erase e).card < (B.filter fun a => a.1 ∉ K).card :=
        Finset.card_erase_lt_of_mem he_in
      have := Finset.card_le_card hsub
      omega
    obtain ⟨f, hfCB, hf_notK⟩ := hex_f
    rcases Finset.mem_sdiff.mp hfCB with ⟨hfC, hfB⟩
    refine ⟨f, hfCB, ?_, ?_⟩
    · have hnot : f ∉ B.erase e := fun h => hfB (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one heB, hB.1]
    · intro U hU𝒞
      by_cases heU : e.1 ∈ U
      · by_cases htight : ((B.filter fun a => a.1 ∈ U).card : ℤ) = p U
        · -- `U ∈ 𝒯`, so `U` contains some minimal `W ∈ ℳ`, hence `Uᶜ ⊆ Wᶜ ⊆ K`, so `f.1 ∈ U`!
          have hU𝒯 : U ∈ 𝒯 := Finset.mem_filter.mpr ⟨hU𝒞, heU, htight⟩
          let subs := 𝒯.filter fun W => W ⊆ U
          obtain ⟨W, hWsubs, hWmin⟩ := subs.exists_min_image Finset.card ⟨U, Finset.mem_filter.mpr ⟨hU𝒯, Finset.Subset.refl U⟩⟩
          rcases Finset.mem_filter.mp hWsubs with ⟨hW𝒯, hWU⟩
          have hWℳ : W ∈ ℳ := Finset.mem_filter.mpr ⟨hW𝒯, fun W' hW' hW'W =>
            Finset.eq_of_subset_of_card_le hW'W (hWmin W' (Finset.mem_filter.mpr ⟨hW', hW'W.trans hWU⟩))⟩
          have hfU : f.1 ∈ U := by
            by_contra hnfU
            have hnfW : f.1 ∈ Wᶜ := Finset.mem_compl.mpr fun h => hnfU (hWU h)
            exact hf_notK (Finset.mem_biUnion.mpr ⟨Wᶜ, Finset.mem_image.mpr ⟨W, hWℳ, rfl⟩, hnfW⟩)
          have hfilt : ((insert f (B.erase e)).filter fun a => a.1 ∈ U) =
              insert f ((B.filter fun a => a.1 ∈ U).erase e) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hne, haB⟩, haU⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hne, haB, haU⟩
            · rintro (rfl | ⟨hne, haB, haU⟩)
              · exact ⟨Or.inl rfl, hfU⟩
              · exact ⟨Or.inr ⟨hne, haB⟩, haU⟩
          have hfn : f ∉ (B.filter fun a => a.1 ∈ U).erase e :=
            fun h => hfB (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
          have hein : e ∈ B.filter fun a => a.1 ∈ U := Finset.mem_filter.mpr ⟨heB, heU⟩
          rw [hfilt, Finset.card_insert_of_notMem hfn, Finset.card_erase_add_one hein, htight]
        · have hgt : p U + 1 ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ) := by
            have := hB.2 U hU𝒞; omega
          have hsub : ((B.filter fun a => a.1 ∈ U).erase e) ⊆
              ((insert f (B.erase e)).filter fun a => a.1 ∈ U) := by
            intro a ha; rcases Finset.mem_erase.mp ha with ⟨hne, ha'⟩
            rcases Finset.mem_filter.mp ha' with ⟨haB, haU⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, haB⟩), haU⟩
          have hein : e ∈ B.filter fun a => a.1 ∈ U := Finset.mem_filter.mpr ⟨heB, heU⟩
          have hcard_le := Finset.card_le_card hsub
          have hdrop := Finset.card_erase_add_one hein
          omega
      · have hsub : (B.filter fun a => a.1 ∈ U) ⊆
            ((insert f (B.erase e)).filter fun a => a.1 ∈ U) := by
          intro a ha; rcases Finset.mem_filter.mp ha with ⟨haB, haU⟩
          have hne : a ≠ e := fun h => heU (h ▸ haU)
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, haB⟩), haU⟩
        have hle := Finset.card_le_card hsub
        have := hB.2 U hU𝒞
        omega
  exact
    { Indep := fun I => ∃ B : Finset {v : V // v ∈ E}, IsBase B ∧ I ⊆ B
      indep_empty := let ⟨B, hB⟩ := hne; ⟨B, hB, Finset.empty_subset B⟩
      indep_subset := fun hIJ ⟨B, hB, hJB⟩ => ⟨B, hB, hIJ.trans hJB⟩
      indep_aug := by
        -- Standard augmentation from symmetric basis exchange (Astra #117 §2).
        intro I J ⟨B0, hB0, hIB0⟩ ⟨C, hC, hJC⟩ hlt
        let Cands : Finset (Finset {v : V // v ∈ E}) :=
          Finset.univ.filter fun B => IsBase B ∧ I ⊆ B
        obtain ⟨B, hBmem, hBmax⟩ :=
          Cands.exists_max_image (fun B => (B ∩ C).card)
            ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0, hIB0⟩⟩
        rcases Finset.mem_filter.mp hBmem with ⟨_, hB, hIB⟩
        have hsub_BC : B \ C ⊆ I := by
          intro e he
          by_contra heI
          obtain ⟨f, hfCB, hB'⟩ := hexch B C hB hC e he
          have hIB' : I ⊆ insert f (B.erase e) := fun x hx =>
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => heI (h ▸ hx), hIB hx⟩)
          have hmem' : insert f (B.erase e) ∈ Cands :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB', hIB'⟩
          rcases Finset.mem_sdiff.mp hfCB with ⟨hfC, hfB⟩
          rcases Finset.mem_sdiff.mp he with ⟨heB, heC⟩
          have hinc : (B ∩ C).card < ((insert f (B.erase e)) ∩ C).card := by
            have hEq : (insert f (B.erase e)) ∩ C = insert f (B ∩ C) := by
              ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨rfl | ⟨_, hxB⟩, hxC⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxB, hxC⟩
              · rintro (rfl | ⟨hxB, hxC⟩)
                · exact ⟨Or.inl rfl, hfC⟩
                · exact ⟨Or.inr ⟨fun h => heC (h ▸ hxC), hxB⟩, hxC⟩
            rw [hEq, Finset.card_insert_of_notMem (fun h => hfB (Finset.mem_inter.mp h).1)]
            exact Nat.lt_succ_self _
          exact not_lt_of_ge (hBmax _ hmem') hinc
        have hex_j : (J \ I).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact not_lt_of_ge (Finset.card_le_card hemp) hlt
        have hex_f : ∃ f ∈ J \ I, f ∈ B := by
          by_contra hall; push Not at hall
          have hJI_sub : J \ I ⊆ C \ B := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hJC (Finset.mem_sdiff.mp hx).1, hall x hx⟩
          have hBC_sub : B \ C ⊆ I \ J := fun x hx =>
            Finset.mem_sdiff.mpr ⟨hsub_BC hx, fun hxJ => (Finset.mem_sdiff.mp hx).2 (hJC hxJ)⟩
          have h1 : (J \ I).card ≤ (C \ B).card := Finset.card_le_card hJI_sub
          have h2 : (B \ C).card ≤ (I \ J).card := Finset.card_le_card hBC_sub
          have h3 : (B \ C).card + (B ∩ C).card = B.card := Finset.card_sdiff_add_card_inter B C
          have h4 : (C \ B).card + (B ∩ C).card = C.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter C B
          have h5 : B.card = C.card := hB.1.trans hC.1.symm
          have h6 : (I \ J).card + (I ∩ J).card = I.card := Finset.card_sdiff_add_card_inter I J
          have h7 : (J \ I).card + (I ∩ J).card = J.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter J I
          omega
        obtain ⟨f, hfJI, hfB⟩ := hex_f
        refine ⟨f, hfJI, B, hB, Finset.insert_subset_iff.mpr ⟨hfB, hIB⟩⟩ }

lemma crossingBaseMatroid_isBasis_iff (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ)
    (hne : ∃ B : Finset {v : V // v ∈ E}, B.card = r ∧
      ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ))
    (B : Finset {v : V // v ∈ E}) :
    (crossingBaseMatroid 𝒞 h𝒞 p hp E r hne).IsBasis B Finset.univ ↔
      B.card = r ∧ ∀ U ∈ 𝒞, p U ≤ ((B.filter fun a => a.1 ∈ U).card : ℤ) := by
  let M := crossingBaseMatroid 𝒞 h𝒞 p hp E r hne
  have hrank : M.rank Finset.univ = r := by
    apply le_antisymm
    · refine M.rank_le_of_forall fun I _ ⟨B', hB', hIB'⟩ => ?_
      calc I.card ≤ B'.card := Finset.card_le_card hIB'
        _ = r := hB'.1
    · obtain ⟨B₀, hB₀⟩ := hne
      calc r = B₀.card := hB₀.1.symm
        _ ≤ M.rank Finset.univ := M.card_le_rank (Finset.subset_univ B₀) ⟨B₀, hB₀, Finset.Subset.refl B₀⟩
  constructor
  · intro hBas
    have hcard : B.card = r := ((M.isBasis_iff_card_eq_rank hBas.1 hBas.2.1).mp hBas).trans hrank
    obtain ⟨B', hB', hBB'⟩ := hBas.2.1
    have hEq : B = B' := Finset.eq_of_subset_of_card_le hBB' (by rw [hcard, hB'.1])
    exact hEq ▸ hB'
  · intro hB
    exact (M.isBasis_iff_card_eq_rank (Finset.subset_univ B) ⟨B, hB, Finset.Subset.refl B⟩).mpr
      (hB.1.trans hrank.symm)

/-- **Astra #117 Lemma 2.1 (Part 2 — Exact `j = 2` Crossing-Supermodular Base Decomposition):**
If `|E| = 2r` and every `U ∈ 𝒞` satisfies `2 * p U ≤ |E ∩ U|`, then `E` partitions into two bases
`Q, Q'` of `{B ⊆ E | |B| = r ∧ ∀ U ∈ 𝒞, p U ≤ |B ∩ U|}`. -/
theorem crossing_supermodular_two_base_decomp (𝒞 : Finset (Finset V)) (h𝒞 : IsCrossingFamily 𝒞)
    (p : Finset V → ℤ) (hp : IsCrossingSupermodular 𝒞 p)
    (E : Finset V) (r : ℕ) (hcard : E.card = 2 * r)
    (hfeas : ∀ U ∈ 𝒞, 2 * p U ≤ ((E ∩ U).card : ℤ)) :
    ∃ Q Q' : Finset {v : V // v ∈ E},
      Disjoint Q Q' ∧ Q ∪ Q' = Finset.univ ∧
      Q.card = r ∧ Q'.card = r ∧
      (∀ U ∈ 𝒞, p U ≤ ((Q.filter fun a => a.1 ∈ U).card : ℤ)) ∧
      (∀ U ∈ 𝒞, p U ≤ ((Q'.filter fun a => a.1 ∈ U).card : ℤ)) := by
  -- Handle `E = ∅` (so `r = 0`) cleanly; otherwise pick a root `v₀ ∈ V`.
  by_cases hE0 : E = ∅
  · subst hE0
    have hr0 : r = 0 := by simp at hcard; omega
    subst hr0
    refine ⟨∅, ∅, Finset.disjoint_empty_left _, ?_, rfl, rfl, ?_, ?_⟩
    · ext a; exact (Finset.notMem_empty a.1 a.2).elim
    · intro U hU; have := hfeas U hU; simp at this ⊢; omega
    · intro U hU; have := hfeas U hU; simp at this ⊢; omega
  · obtain ⟨v₀, _⟩ := Finset.nonempty_iff_ne_empty.mpr hE0
    let α := {v : V // v ∈ E}
    let row : Finset V → α → ℝ := fun U a => if a.1 ∈ U then 1 else 0
    let loR : Finset V → ℝ := fun U => (p U : ℝ)
    let hiR : Finset V → ℝ := fun U => ((E ∩ U).card : ℝ) - (p U : ℝ)
    have hcard_flt : ∀ U : Finset V, (Finset.univ.filter fun a : α => a.1 ∈ U).card = (E ∩ U).card := by
      intro U
      refine Finset.card_bij (fun a _ => a.1)
        (fun a ha => Finset.mem_inter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_inter.mp hv).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).2⟩, rfl⟩)
    let P : Set (α → ℝ) :=
      {x | (∀ a : α, 0 ≤ x a ∧ x a ≤ 1) ∧
           (∑ a : α, x a = (r : ℝ)) ∧
           (∀ U ∈ 𝒞, loR U ≤ (∑ a : α, row U a * x a) ∧ (∑ a : α, row U a * x a) ≤ hiR U)}
    have hhalf_mem : (fun _ : α => (1 / 2 : ℝ)) ∈ P := by
      refine ⟨fun _ => by norm_num, ?_, fun U hU => ?_⟩
      · have hcardα : Fintype.card α = 2 * r := by simpa [α, Fintype.card_coe] using hcard
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardα]
        push_cast; ring
      · have hsum : ∑ a : α, row U a * (1 / 2 : ℝ) = ((E ∩ U).card : ℝ) / 2 := by
          calc ∑ a : α, row U a * (1 / 2 : ℝ)
              = (∑ a : α, if a.1 ∈ U then (1 : ℝ) else 0) * (1 / 2) := by
                rw [Finset.sum_mul]
            _ = ((Finset.univ.filter fun a : α => a.1 ∈ U).card : ℝ) * (1 / 2) := by simp [Finset.sum_boole]
            _ = ((E ∩ U).card : ℝ) / 2 := by rw [hcard_flt]; ring
        have h2p : 2 * (p U : ℝ) ≤ ((E ∩ U).card : ℝ) := by exact_mod_cast hfeas U hU
        rw [hsum]; dsimp only [loR, hiR]; constructor <;> linarith
    -- Compactness + maximize tight-constraint count to obtain a vertex `xStar` with trivial tight kernel!
    let idxType := (α ⊕ α) ⊕ (𝒞 ⊕ 𝒞)
    let isTight : (α → ℝ) → idxType → Prop
      | x, Sum.inl (Sum.inl a) => x a = 0
      | x, Sum.inl (Sum.inr a) => x a = 1
      | x, Sum.inr (Sum.inl U) => ∑ a : α, row U.1 a * x a = loR U.1
      | x, Sum.inr (Sum.inr U) => ∑ a : α, row U.1 a * x a = hiR U.1
    let tightCard : (α → ℝ) → ℕ := fun x => (Finset.univ.filter fun t : idxType => isTight x t).card
    have hP_bdd : ∀ x ∈ P, ∀ a : α, x a ∈ Set.Icc (0 : ℝ) 1 := fun x hx a => hx.1 a
    have hex_max : ∃ xStar ∈ P, ∀ x ∈ P, tightCard x ≤ tightCard xStar := by
      let vals : Finset ℕ := (Finset.range (Fintype.card idxType + 1)).filter fun k =>
        ∃ x ∈ P, tightCard x = k
      have hne_v : vals.Nonempty := ⟨tightCard (fun _ => 1 / 2), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), _, hhalf_mem, rfl⟩⟩
      let m := vals.max' hne_v
      obtain ⟨xStar, hxStarP, hxStar_m⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals hne_v)).2
      refine ⟨xStar, hxStarP, fun x hx => ?_⟩
      have hmem : tightCard x ∈ vals := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)), x, hx, rfl⟩
      rw [hxStar_m]; exact Finset.le_max' vals _ hmem
    obtain ⟨xStar, hxStarP, hxStar_max⟩ := hex_max
    -- Trivial tight kernel at `xStar`!
    have hker : ∀ d : α → ℝ,
        (∀ a : α, (xStar a = 0 ∨ xStar a = 1) → d a = 0) →
        (∑ a : α, d a = 0) →
        (∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = loR U) → ∑ a : α, row U a * d a = 0) →
        (∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = hiR U) → ∑ a : α, row U a * d a = 0) →
        d = 0 := by
      intro d hd_box hd_sum hd_lo hd_hi
      by_contra hd_ne
      have hex_nz : ∃ a₀ : α, d a₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hd_ne (funext hall)
      obtain ⟨a₀, ha₀⟩ := hex_nz
      -- Flip sign so `d₁ a₀ > 0` (thus `xStar a₀ < 1`).
      let sgn : ℝ := if 0 < d a₀ then 1 else -1
      let d₁ : α → ℝ := fun a => sgn * d a
      have hd₁_pos : 0 < d₁ a₀ := by
        dsimp only [d₁, sgn]; split_ifs with h
        · linarith
        · have hlt : d a₀ < 0 := lt_of_le_of_ne (not_lt.mp h) ha₀; linarith
      have hd₁_box : ∀ a : α, (xStar a = 0 ∨ xStar a = 1) → d₁ a = 0 := fun a h => by
        dsimp only [d₁]; rw [hd_box a h, mul_zero]
      have hd₁_sum : ∑ a : α, d₁ a = 0 := by
        dsimp only [d₁]; rw [← Finset.mul_sum, hd_sum, mul_zero]
      have hd₁_lo : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = loR U) → ∑ a : α, row U a * d₁ a = 0 :=
        fun U hU ht => by
          have : ∑ a : α, row U a * d₁ a = sgn * ∑ a : α, row U a * d a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp only [d₁]; ring
          rw [this, hd_lo U hU ht, mul_zero]
      have hd₁_hi : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = hiR U) → ∑ a : α, row U a * d₁ a = 0 :=
        fun U hU ht => by
          have : ∑ a : α, row U a * d₁ a = sgn * ∑ a : α, row U a * d a := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by dsimp only [d₁]; ring
          rw [this, hd_hi U hU ht, mul_zero]
      -- Compute slack/rate for every non-tight constraint pushed positively by `d₁`.
      let ratio : idxType → ℝ
        | Sum.inl (Sum.inl a) => if d₁ a < 0 then xStar a / (-d₁ a) else 0
        | Sum.inl (Sum.inr a) => if 0 < d₁ a then (1 - xStar a) / d₁ a else 0
        | Sum.inr (Sum.inl U) =>
            let v := ∑ a : α, row U.1 a * d₁ a
            if v < 0 then (∑ a : α, row U.1 a * xStar a - loR U.1) / (-v) else 0
        | Sum.inr (Sum.inr U) =>
            let v := ∑ a : α, row U.1 a * d₁ a
            if 0 < v then (hiR U.1 - ∑ a : α, row U.1 a * xStar a) / v else 0
      let isAppr : idxType → Prop
        | Sum.inl (Sum.inl a) => ¬ isTight xStar (Sum.inl (Sum.inl a)) ∧ d₁ a < 0
        | Sum.inl (Sum.inr a) => ¬ isTight xStar (Sum.inl (Sum.inr a)) ∧ 0 < d₁ a
        | Sum.inr (Sum.inl U) => ¬ isTight xStar (Sum.inr (Sum.inl U)) ∧ ∑ a : α, row U.1 a * d₁ a < 0
        | Sum.inr (Sum.inr U) => ¬ isTight xStar (Sum.inr (Sum.inr U)) ∧ 0 < ∑ a : α, row U.1 a * d₁ a
      let appr := Finset.univ.filter isAppr
      have happr_ne : appr.Nonempty := ⟨Sum.inl (Sum.inr a₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun ht => by have := hd₁_box a₀ (Or.inr ht); linarith, hd₁_pos⟩⟩
      obtain ⟨tStar, htStar_mem, htStar_min⟩ := appr.exists_min_image ratio happr_ne
      let ε := ratio tStar
      have hε_pos : 0 < ε := by
        have ha := (Finset.mem_filter.mp htStar_mem).2
        cases tStar with
        | inl s => cases s with
          | inl a =>
            rcases ha with ⟨hnt, hneg⟩
            have hpos : 0 < xStar a := lt_of_le_of_ne (hxStarP.1 a).1 (Ne.symm hnt)
            dsimp only [ε, ratio]; rw [ite_eq_left hneg]; exact div_pos hpos (by linarith)
          | inr a =>
            rcases ha with ⟨hnt, hposd⟩
            have hlt1 : xStar a < 1 := lt_of_le_of_ne (hxStarP.1 a).2 hnt
            dsimp only [ε, ratio]; rw [ite_eq_left hposd]; exact div_pos (by linarith) hposd
        | inr s => cases s with
          | inl U =>
            rcases ha with ⟨hnt, hneg⟩
            have hgt : loR U.1 < ∑ a : α, row U.1 a * xStar a := lt_of_le_of_ne (hxStarP.2.2 U.1 U.2).1 (Ne.symm hnt)
            dsimp only [ε, ratio]; rw [ite_eq_left hneg]; exact div_pos (by linarith) (by linarith)
          | inr U =>
            rcases ha with ⟨hnt, hposd⟩
            have hlt : ∑ a : α, row U.1 a * xStar a < hiR U.1 := lt_of_le_of_ne (hxStarP.2.2 U.1 U.2).2 hnt
            dsimp only [ε, ratio]; rw [ite_eq_left hposd]; exact div_pos (by linarith) hposd
      let x' : α → ℝ := fun a => xStar a + ε * d₁ a
      have hx'_lin : ∀ U : Finset V,
          ∑ a : α, row U a * x' a = (∑ a : α, row U a * xStar a) + ε * ∑ a : α, row U a * d₁ a := fun U => by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by dsimp only [x']; ring
      have hx'_P : x' ∈ P := by
        refine ⟨fun a => ⟨?_, ?_⟩, ?_, fun U hU => ⟨?_, ?_⟩⟩
        · by_cases ht : xStar a = 0
          · dsimp only [x']; rw [ht, hd₁_box a (Or.inl ht)]; linarith
          · by_cases hneg : d₁ a < 0
            · have hle : ε ≤ xStar a / (-d₁ a) := by
                have := htStar_min (Sum.inl (Sum.inl a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hneg⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hneg] at this
              have := (le_div_iff₀ (show 0 < -d₁ a by linarith)).mp hle
              dsimp only [x']; linarith
            · dsimp only [x']; nlinarith [(hxStarP.1 a).1]
        · by_cases ht : xStar a = 1
          · dsimp only [x']; rw [ht, hd₁_box a (Or.inr ht)]; linarith
          · by_cases hpos : 0 < d₁ a
            · have hle : ε ≤ (1 - xStar a) / d₁ a := by
                have := htStar_min (Sum.inl (Sum.inr a)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hpos⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hpos] at this
              have := (le_div_iff₀ hpos).mp hle
              dsimp only [x']; linarith
            · dsimp only [x']; nlinarith [(hxStarP.1 a).2]
        · have : ∑ a : α, x' a = (∑ a : α, xStar a) + ε * ∑ a : α, d₁ a := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [this, hxStarP.2.1, hd₁_sum]; ring
        · rw [hx'_lin]
          by_cases ht : ∑ a : α, row U a * xStar a = loR U
          · rw [ht, hd₁_lo U hU ht]; linarith
          · by_cases hneg : ∑ a : α, row U a * d₁ a < 0
            · have hle : ε ≤ (∑ a : α, row U a * xStar a - loR U) / (-(∑ a : α, row U a * d₁ a)) := by
                have := htStar_min (Sum.inr (Sum.inl ⟨U, hU⟩)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hneg⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hneg] at this
              have := (le_div_iff₀ (show 0 < -(∑ a : α, row U a * d₁ a) by linarith)).mp hle
              linarith
            · nlinarith [(hxStarP.2.2 U hU).1]
        · rw [hx'_lin]
          by_cases ht : ∑ a : α, row U a * xStar a = hiR U
          · rw [ht, hd₁_hi U hU ht]; linarith
          · by_cases hpos : 0 < ∑ a : α, row U a * d₁ a
            · have hle : ε ≤ (hiR U - ∑ a : α, row U a * xStar a) / ∑ a : α, row U a * d₁ a := by
                have := htStar_min (Sum.inr (Sum.inr ⟨U, hU⟩)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hpos⟩)
                dsimp only [ratio] at this; rwa [ite_eq_left hpos] at this
              have := (le_div_iff₀ hpos).mp hle
              linarith
            · nlinarith [(hxStarP.2.2 U hU).2]
      have htight_sub : (Finset.univ.filter fun t : idxType => isTight xStar t) ⊆
          Finset.univ.filter fun t : idxType => isTight x' t := by
        intro t ht
        have h := (Finset.mem_filter.mp ht).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases t with
        | inl s => cases s with
          | inl a => dsimp only [isTight, x'] at h ⊢; rw [h, hd₁_box a (Or.inl h)]; ring
          | inr a => dsimp only [isTight, x'] at h ⊢; rw [h, hd₁_box a (Or.inr h)]; ring
        | inr s => cases s with
          | inl U => dsimp only [isTight] at h ⊢; rw [hx'_lin, h, hd₁_lo U.1 U.2 h]; ring
          | inr U => dsimp only [isTight] at h ⊢; rw [hx'_lin, h, hd₁_hi U.1 U.2 h]; ring
      have htStar_tight : isTight x' tStar := by
        have ha := (Finset.mem_filter.mp htStar_mem).2
        cases tStar with
        | inl s => cases s with
          | inl a =>
            dsimp only [isTight, x', ε, ratio]; rw [ite_eq_left ha.2]
            have hne : -d₁ a ≠ 0 := by linarith [ha.2]
            have : xStar a / (-d₁ a) * d₁ a = -xStar a := by
              have h := div_mul_cancel₀ (xStar a) hne; linarith
            linarith
          | inr a =>
            dsimp only [isTight, x', ε, ratio]; rw [ite_eq_left ha.2]
            have := div_mul_cancel₀ (1 - xStar a) (ne_of_gt ha.2); linarith
        | inr s => cases s with
          | inl U =>
            dsimp only [isTight]; rw [hx'_lin]; dsimp only [ε, ratio]; rw [ite_eq_left ha.2]
            have hne : -(∑ a : α, row U.1 a * d₁ a) ≠ 0 := by linarith [ha.2]
            have h := div_mul_cancel₀ (∑ a : α, row U.1 a * xStar a - loR U.1) hne
            linarith
          | inr U =>
            dsimp only [isTight]; rw [hx'_lin]; dsimp only [ε, ratio]; rw [ite_eq_left ha.2]
            have h := div_mul_cancel₀ (hiR U.1 - ∑ a : α, row U.1 a * xStar a) (ne_of_gt ha.2)
            linarith
      have htStar_nottight : ¬ isTight xStar tStar := by
        have ha := (Finset.mem_filter.mp htStar_mem).2
        cases tStar with
        | inl s => cases s with | inl _ => exact ha.1 | inr _ => exact ha.1
        | inr s => cases s with | inl _ => exact ha.1 | inr _ => exact ha.1
      have hlt : tightCard xStar < tightCard x' :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨htight_sub, fun heq => htStar_nottight
            ((Finset.mem_filter.mp (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htStar_tight⟩)).2)⟩)
      exact not_lt_of_ge (hxStar_max x' hx'_P) hlt
    -- Extract cross-free spanning bases of the lower-tight and upper-tight crossing families!
    let ℒall := 𝒞.filter fun U => ∑ a : α, row U a * xStar a = loR U
    let 𝒰all := 𝒞.filter fun U => ∑ a : α, row U a * xStar a = hiR U
    have hmod_row : ∀ U W : Finset V, ∀ a : α, row (U ∩ W) a + row (U ∪ W) a = row U a + row W a :=
      fun U W a => by dsimp only [row]; by_cases h1 : a.1 ∈ U <;> by_cases h2 : a.1 ∈ W <;> simp [h1, h2]
    have hmod_sum : ∀ U W : Finset V,
        (∑ a : α, row (U ∩ W) a * xStar a) + (∑ a : α, row (U ∪ W) a * xStar a) =
        (∑ a : α, row U a * xStar a) + (∑ a : α, row W a * xStar a) := fun U W => by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← add_mul, ← add_mul, hmod_row]
    have hℒ_cross : IsCrossingFamily ℒall := fun U hU W hW hc => by
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, hUt⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, hWt⟩
      obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hc
      have h1 := (hxStarP.2.2 (U ∩ W) hI𝒞).1
      have h2 := (hxStarP.2.2 (U ∪ W) hUcup𝒞).1
      have hm := hmod_sum U W
      have hps : loR U + loR W ≤ loR (U ∩ W) + loR (U ∪ W) := by
        dsimp only [loR]; exact_mod_cast hp U hU𝒞 W hW𝒞 hc
      exact ⟨Finset.mem_filter.mpr ⟨hI𝒞, by linarith⟩, Finset.mem_filter.mpr ⟨hUcup𝒞, by linarith⟩⟩
    have h𝒰_cross : IsCrossingFamily 𝒰all := fun U hU W hW hc => by
      rcases Finset.mem_filter.mp hU with ⟨hU𝒞, hUt⟩
      rcases Finset.mem_filter.mp hW with ⟨hW𝒞, hWt⟩
      obtain ⟨hI𝒞, hUcup𝒞⟩ := h𝒞 U hU𝒞 W hW𝒞 hc
      have h1 := (hxStarP.2.2 (U ∩ W) hI𝒞).2
      have h2 := (hxStarP.2.2 (U ∪ W) hUcup𝒞).2
      have hm := hmod_sum U W
      have hcm : (E ∩ (U ∩ W)).card + (E ∩ (U ∪ W)).card = (E ∩ U).card + (E ∩ W).card := by
        have h := Finset.card_union_add_card_inter (E ∩ U) (E ∩ W)
        rw [← Finset.inter_union_distrib_left] at h
        have hi : (E ∩ U) ∩ (E ∩ W) = E ∩ (U ∩ W) := by ext v; simp; tauto
        rw [hi] at h; omega
      have hcmR : ((E ∩ (U ∩ W)).card : ℝ) + ((E ∩ (U ∪ W)).card : ℝ) =
          ((E ∩ U).card : ℝ) + ((E ∩ W).card : ℝ) := by exact_mod_cast hcm
      have hps : (p U : ℝ) + (p W : ℝ) ≤ (p (U ∩ W) : ℝ) + (p (U ∪ W) : ℝ) := by
        exact_mod_cast hp U hU𝒞 W hW𝒞 hc
      have hsub : hiR (U ∩ W) + hiR (U ∪ W) ≤ hiR U + hiR W := by dsimp only [hiR]; linarith
      exact ⟨Finset.mem_filter.mpr ⟨hI𝒞, by linarith⟩, Finset.mem_filter.mpr ⟨hUcup𝒞, by linarith⟩⟩
    obtain ⟨ℒcf, hℒsub, hℒcf, hℒspan⟩ :=
      exists_crossFree_span_basis ℒall hℒ_cross row (fun U _ W _ _ a => hmod_row U W a)
    obtain ⟨𝒰cf, h𝒰sub, h𝒰cf, h𝒰span⟩ :=
      exists_crossFree_span_basis 𝒰all h𝒰_cross row (fun U _ W _ _ a => hmod_row U W a)
    -- Root-complement both cross-free families to obtain two laminar families `ℒ₁` (with `univ`) and `ℒ₂`!
    let rootComp : Finset V → Finset V := fun U => if v₀ ∈ U then Uᶜ else U
    let ℒ₁ : Finset (Finset V) := insert Finset.univ (ℒcf.image rootComp)
    let ℒ₂ : Finset (Finset V) := 𝒰cf.image rootComp
    have hℒ₁_lam : IsLaminar ℒ₁ := fun X hX Y hY => by
      rcases Finset.mem_insert.mp hX with rfl | hX'
      · exact Or.inr (Or.inl (Finset.subset_univ Y))
      · rcases Finset.mem_insert.mp hY with rfl | hY'
        · exact Or.inl (Finset.subset_univ X)
        · exact laminar_of_crossFree_root v₀ ℒcf hℒcf X hX' Y hY'
    have hℒ₂_lam : IsLaminar ℒ₂ := laminar_of_crossFree_root v₀ 𝒰cf h𝒰cf
    -- Stack `ℒ₁` and `ℒ₂` into a TU matrix `M`; every row value at `xStar` is an integer!
    let R := {U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}
    let M : Matrix R α ℤ := fun s a =>
      match s with
      | Sum.inl U => if a.1 ∈ U.1 then 1 else 0
      | Sum.inr U => if a.1 ∈ U.1 then 1 else 0
    have hTU : IsTotallyUnimodular M := fun k f g =>
      twoLaminar_isTotallyUnimodular ℒ₁ ℒ₂ hℒ₁_lam hℒ₂_lam k f (fun j => (g j).1)
    have hrow_int : ∀ s : R, ∃ k : ℤ, ∑ a : α, (M s a : ℝ) * xStar a = (k : ℝ) := by
      intro s
      have hcomp_sum : ∀ U : Finset V,
          ∑ a : α, (if a.1 ∈ Uᶜ then (1 : ℝ) else 0) * xStar a =
          (r : ℝ) - ∑ a : α, row U a * xStar a := fun U => by
        have h1 : ∑ a : α, ((if a.1 ∈ Uᶜ then (1 : ℝ) else 0) + row U a) * xStar a =
            ∑ a : α, xStar a :=
          Finset.sum_congr rfl fun a _ => by by_cases h : a.1 ∈ U <;> simp [row, h]
        simp_rw [add_mul, Finset.sum_add_distrib] at h1
        rw [hxStarP.2.1] at h1; linarith
      cases s with
      | inl U =>
        rcases Finset.mem_insert.mp U.2 with hEq | hImg
        · refine ⟨r, ?_⟩
          have : ∑ a : α, (M (Sum.inl U) a : ℝ) * xStar a = ∑ a : α, xStar a :=
            Finset.sum_congr rfl fun a _ => by simp [M, hEq]
          rw [this, hxStarP.2.1]; push_cast; rfl
        · rcases Finset.mem_image.mp hImg with ⟨W, hWcf, hWrc⟩
          have hWt : ∑ a : α, row W a * xStar a = (p W : ℝ) := (Finset.mem_filter.mp (hℒsub hWcf)).2
          by_cases hv : v₀ ∈ W
          · refine ⟨(r : ℤ) - p W, ?_⟩
            have : ∑ a : α, (M (Sum.inl U) a : ℝ) * xStar a =
                ∑ a : α, (if a.1 ∈ Wᶜ then (1 : ℝ) else 0) * xStar a :=
              Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv]
            rw [this, hcomp_sum, hWt]; push_cast; ring
          · refine ⟨p W, ?_⟩
            have : ∑ a : α, (M (Sum.inl U) a : ℝ) * xStar a = ∑ a : α, row W a * xStar a :=
              Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv, row]
            rw [this, hWt]
      | inr U =>
        rcases Finset.mem_image.mp U.2 with ⟨W, hWcf, hWrc⟩
        have hWt : ∑ a : α, row W a * xStar a = ((E ∩ W).card : ℝ) - (p W : ℝ) :=
          (Finset.mem_filter.mp (h𝒰sub hWcf)).2
        by_cases hv : v₀ ∈ W
        · refine ⟨(r : ℤ) - ((E ∩ W).card : ℤ) + p W, ?_⟩
          have : ∑ a : α, (M (Sum.inr U) a : ℝ) * xStar a =
              ∑ a : α, (if a.1 ∈ Wᶜ then (1 : ℝ) else 0) * xStar a :=
            Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv]
          rw [this, hcomp_sum, hWt]; push_cast; ring
        · refine ⟨((E ∩ W).card : ℤ) - p W, ?_⟩
          have : ∑ a : α, (M (Sum.inr U) a : ℝ) * xStar a = ∑ a : α, row W a * xStar a :=
            Finset.sum_congr rfl fun a _ => by simp [M, ← hWrc, rootComp, hv, row]
          rw [this, hWt]; push_cast; ring
    let rhs : R → ℤ := fun s => (hrow_int s).choose
    have hrhs_eq : ∀ s : R, ∑ a : α, (M s a : ℝ) * xStar a = (rhs s : ℝ) := fun s =>
      (hrow_int s).choose_spec
    let l' : α → ℤ := fun a => if xStar a = 1 then 1 else 0
    let u' : α → ℤ := fun a => if xStar a = 0 then 0 else 1
    have hxStar_box : xStar ∈ BoxPoly M l' u' rhs rhs :=
      ⟨fun a =>
        ⟨by dsimp only [l']; by_cases h : xStar a = 1
            · rw [ite_eq_left h, h]; norm_num
            · rw [ite_eq_right h]; norm_num; exact (hxStarP.1 a).1,
         by dsimp only [u']; by_cases h : xStar a = 0
            · rw [ite_eq_left h, h]; norm_num
            · rw [ite_eq_right h]; norm_num; exact (hxStarP.1 a).2⟩,
       fun s => by rw [hrhs_eq s]; exact ⟨le_rfl, le_rfl⟩⟩
    obtain ⟨z, hz_box, _⟩ := tu_box_polytope_exists_int_min hTU l' u' rhs rhs (fun _ => 0) ⟨xStar, hxStar_box⟩
    -- Prove `z = xStar` by applying `hker` to `z - xStar`!
    have hz_eq_xStar : ∀ a : α, (z a : ℝ) = xStar a := by
      let d : α → ℝ := fun a => (z a : ℝ) - xStar a
      have hd_sum : ∑ a : α, d a = 0 := by
        have hU0 : (Finset.univ : Finset V) ∈ ℒ₁ := Finset.mem_insert_self _ _
        have hzU := le_antisymm (hz_box.2 (Sum.inl ⟨Finset.univ, hU0⟩)).2
          (hz_box.2 (Sum.inl ⟨Finset.univ, hU0⟩)).1
        have hxU := hrhs_eq (Sum.inl ⟨Finset.univ, hU0⟩)
        have hrew : ∀ x : α → ℝ, ∑ a : α, (M (Sum.inl ⟨Finset.univ, hU0⟩) a : ℝ) * x a = ∑ a : α, x a :=
          fun x => Finset.sum_congr rfl fun a _ => by simp [M]
        rw [hrew] at hzU hxU
        dsimp only [d]; rw [Finset.sum_sub_distrib]; linarith
      have hφ_zero_rc : ∀ (U : Finset V) (h1 : U ∈ ℒ₁ ∨ U ∈ ℒ₂),
          ∑ a : α, (if a.1 ∈ U then (1 : ℝ) else 0) * d a = 0 := by
        intro U h1
        rcases h1 with hL1 | hL2
        · have hzU := le_antisymm (hz_box.2 (Sum.inl ⟨U, hL1⟩)).2 (hz_box.2 (Sum.inl ⟨U, hL1⟩)).1
          have hxU := hrhs_eq (Sum.inl ⟨U, hL1⟩)
          have hsub : ∑ a : α, (M (Sum.inl ⟨U, hL1⟩) a : ℝ) * d a = 0 := by
            dsimp only [d]; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
          simpa [M] using hsub
        · have hzU := le_antisymm (hz_box.2 (Sum.inr ⟨U, hL2⟩)).2 (hz_box.2 (Sum.inr ⟨U, hL2⟩)).1
          have hxU := hrhs_eq (Sum.inr ⟨U, hL2⟩)
          have hsub : ∑ a : α, (M (Sum.inr ⟨U, hL2⟩) a : ℝ) * d a = 0 := by
            dsimp only [d]; simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
          simpa [M] using hsub
      let φ : (α → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v => ∑ a : α, v a * d a
          map_add' := fun v₁ v₂ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring }
      have hφ_of_rc : ∀ W : Finset V, (rootComp W ∈ ℒ₁ ∨ rootComp W ∈ ℒ₂) → φ (row W) = 0 := by
        intro W hmem
        have hzrc := hφ_zero_rc (rootComp W) hmem
        by_cases hv : v₀ ∈ W
        · simp only [rootComp, hv, ite_true] at hzrc
          have htot : ∑ a : α, ((if a.1 ∈ Wᶜ then (1 : ℝ) else 0) + row W a) * d a = 0 := by
            have : ∑ a : α, ((if a.1 ∈ Wᶜ then (1 : ℝ) else 0) + row W a) * d a = ∑ a : α, d a :=
              Finset.sum_congr rfl fun a _ => by by_cases h : a.1 ∈ W <;> simp [row, h]
            rw [this, hd_sum]
          simp_rw [add_mul, Finset.sum_add_distrib] at htot
          change ∑ a : α, row W a * d a = 0; linarith
        · simp only [rootComp, hv, ite_false] at hzrc; exact hzrc
      have hφ_lo : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = loR U) → ∑ a : α, row U a * d a = 0 := by
        intro U hU ht
        have hmem : row U ∈ Submodule.span ℝ (row '' (ℒcf : Set (Finset V))) := by
          rw [hℒspan]; exact Submodule.subset_span ⟨U, Finset.mem_filter.mpr ⟨hU, ht⟩, rfl⟩
        have hle : Submodule.span ℝ (row '' (ℒcf : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
          exact hφ_of_rc W (Or.inl (Finset.mem_insert_of_mem (Finset.mem_image_of_mem rootComp hW)))
        exact hle hmem
      have hφ_hi : ∀ U ∈ 𝒞, (∑ a : α, row U a * xStar a = hiR U) → ∑ a : α, row U a * d a = 0 := by
        intro U hU ht
        have hmem : row U ∈ Submodule.span ℝ (row '' (𝒰cf : Set (Finset V))) := by
          rw [h𝒰span]; exact Submodule.subset_span ⟨U, Finset.mem_filter.mpr ⟨hU, ht⟩, rfl⟩
        have hle : Submodule.span ℝ (row '' (𝒰cf : Set (Finset V))) ≤ LinearMap.ker φ := by
          rw [Submodule.span_le]; rintro _ ⟨W, hW, rfl⟩
          exact hφ_of_rc W (Or.inr (Finset.mem_image_of_mem rootComp hW))
        exact hle hmem
      have hd0 : d = 0 := hker d (fun a ha => by
        have ⟨hlo, hhi⟩ := hz_box.1 a; dsimp only [l', u'] at hlo hhi
        have : (z a : ℝ) = xStar a := by
          rcases ha with h | h
          · simp only [h, show (0 : ℝ) ≠ 1 by norm_num, ite_false, ite_true, Int.cast_zero] at hlo hhi ⊢; linarith
          · simp only [h, show (1 : ℝ) ≠ 0 by norm_num, ite_false, ite_true, Int.cast_one] at hlo hhi ⊢; linarith
        simp [d, this]) hd_sum hφ_lo hφ_hi
      intro a; have := congrFun hd0 a; dsimp only [d, Pi.zero_apply] at this; linarith
    -- `z` is a `{0, 1}` vector partitioning `α` into `Q` and `Q'`!
    have hz01 : ∀ a : α, z a = 0 ∨ z a = 1 := fun a => by
      have ⟨hlo, hhi⟩ := hxStarP.1 a
      rw [← hz_eq_xStar a] at hlo hhi
      have h0 : 0 ≤ z a := by exact_mod_cast hlo
      have h1 : z a ≤ 1 := by exact_mod_cast hhi
      omega
    let Q : Finset α := Finset.univ.filter fun a => z a = 1
    let Q' : Finset α := Finset.univ.filter fun a => z a = 0
    have hQ_disj : Disjoint Q Q' :=
      Finset.disjoint_filter.mpr fun a _ h1 h0 => by omega
    have hQ_union : Q ∪ Q' = Finset.univ := by
      ext a; simp only [Finset.mem_union, Q, Q', Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hz01 a).symm
    have hQ_sum : (Q.card : ℝ) = ∑ a : α, xStar a := by
      calc (Q.card : ℝ) = ∑ a : α, if z a = 1 then (1 : ℝ) else 0 := by simp [Q, Finset.sum_boole]
        _ = ∑ a : α, (z a : ℝ) := Finset.sum_congr rfl fun a _ => by rcases hz01 a with h | h <;> simp [h]
        _ = ∑ a : α, xStar a := Finset.sum_congr rfl fun a _ => hz_eq_xStar a
    have hQ_card : Q.card = r := by
      have hR : (Q.card : ℝ) = (r : ℝ) := hQ_sum.trans hxStarP.2.1
      exact_mod_cast hR
    have hQ'_card : Q'.card = r := by
      have htot : Q.card + Q'.card = Fintype.card α := by
        rw [← Finset.card_union_of_disjoint hQ_disj, hQ_union, Finset.card_univ]
      have hαcard : Fintype.card α = 2 * r := by simpa [α, Fintype.card_coe] using hcard
      omega
    have hQU : ∀ U ∈ 𝒞, ((Q.filter fun a => a.1 ∈ U).card : ℝ) = ∑ a : α, row U a * xStar a := by
      intro U _
      calc ((Q.filter fun a => a.1 ∈ U).card : ℝ)
          = ∑ a : α, if a.1 ∈ U ∧ z a = 1 then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]; congr 2; ext a; simp [Q, and_comm]
        _ = ∑ a : α, row U a * (z a : ℝ) := Finset.sum_congr rfl fun a _ => by
            rcases hz01 a with h | h <;> by_cases hU' : a.1 ∈ U <;> simp [row, h, hU']
        _ = ∑ a : α, row U a * xStar a := Finset.sum_congr rfl fun a _ => by rw [hz_eq_xStar a]
    refine ⟨Q, Q', hQ_disj, hQ_union, hQ_card, hQ'_card, fun U hU => ?_, fun U hU => ?_⟩
    · have hge : loR U ≤ ((Q.filter fun a => a.1 ∈ U).card : ℝ) := by rw [hQU U hU]; exact (hxStarP.2.2 U hU).1
      dsimp only [loR] at hge; exact_mod_cast hge
    · have hle : ((Q.filter fun a => a.1 ∈ U).card : ℝ) ≤ hiR U := by rw [hQU U hU]; exact (hxStarP.2.2 U hU).2
      have hsplit : (Q.filter fun a => a.1 ∈ U).card + (Q'.filter fun a => a.1 ∈ U).card = (E ∩ U).card := by
        have hdF : Disjoint (Q.filter fun a => a.1 ∈ U) (Q'.filter fun a => a.1 ∈ U) :=
          Finset.disjoint_left.mpr fun a h1 h2 =>
            Finset.disjoint_left.mp hQ_disj (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
        rw [← Finset.card_union_of_disjoint hdF, ← hcard_flt U]
        congr 1; ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Q, Q']
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h; exact (hz01 a).elim (fun h0 => Or.inr ⟨h0, h⟩) (fun h1 => Or.inl ⟨h1, h⟩)
      have hQR : ((Q.filter fun a => a.1 ∈ U).card : ℤ) ≤ ((E ∩ U).card : ℤ) - p U := by
        dsimp only [hiR] at hle; exact_mod_cast hle
      have hspZ : ((Q.filter fun a => a.1 ∈ U).card : ℤ) + ((Q'.filter fun a => a.1 ∈ U).card : ℤ) = ((E ∩ U).card : ℤ) := by
        exact_mod_cast hsplit
      linarith

/-- **Astra #117 Lemma 6.1 (Akrami–Liu–Raj–Végh Subset Balancing Between Two Bases):**
If a finite matroid has two disjoint bases `A, B`, then for any subset `W` there exist disjoint
bases `A', B'` with `A' ∪ B' = A ∪ B` whose counts in `W` differ by at most `1`. -/
theorem balance_two_bases {E : Type*} [Fintype E] [DecidableEq E]
    (M : FinMatroid E) (A B : Finset E)
    (hA : M.IsBasis A Finset.univ) (hB : M.IsBasis B Finset.univ)
    (hdisj : Disjoint A B) (W : Finset E) :
    ∃ A' B' : Finset E,
      M.IsBasis A' Finset.univ ∧ M.IsBasis B' Finset.univ ∧
      Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
      (A' ∩ W).card ≤ (B' ∩ W).card + 1 ∧
      (B' ∩ W).card ≤ (A' ∩ W).card + 1 := by
  -- Helper: single balancing step strictly reducing `|B ∩ W| - |A ∩ W|` whenever `|A ∩ W| + 2 ≤ |B ∩ W|`.
  have hstep : ∀ A B : Finset E,
      M.IsBasis A Finset.univ → M.IsBasis B Finset.univ → Disjoint A B →
      (A ∩ W).card + 2 ≤ (B ∩ W).card →
      ∃ A' B' : Finset E,
        M.IsBasis A' Finset.univ ∧ M.IsBasis B' Finset.univ ∧
        Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
        (A' ∩ W).card = (A ∩ W).card + 1 ∧
        (B' ∩ W).card + 1 = (B ∩ W).card := by
    intro A B hA hB hdisj hgap
    have hAB_card : A.card = B.card := by
      rw [(M.isBasis_iff_card_eq_rank hA.1 hA.2.1).mp hA,
          (M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB]
    -- Bipartite exchange relation between `A` and `B`.
    let Ex : E → E → Prop := fun x y =>
      (x ∈ A ∧ y ∈ B ∧ M.Indep (insert y (A.erase x))) ∨
      (x ∈ B ∧ y ∈ A ∧ M.Indep (insert y (B.erase x)))
    let ExW : E → E → Prop := fun x y => x ∈ W ∧ y ∈ W ∧ Ex x y
    let ReachW : E → E → Prop := Relation.ReflTransGen ExW
    let SameSCC : E → E → Prop := fun x y => ReachW x y ∧ ReachW y x
    let sccOf : E → Finset E := fun x => (W ∩ (A ∪ B)).filter fun y => SameSCC x y
    have hscc_eq_iff : ∀ x y : E, x ∈ W ∩ (A ∪ B) → y ∈ W ∩ (A ∪ B) →
        (sccOf x = sccOf y ↔ SameSCC x y) := fun x y hx hy => by
      constructor
      · intro heq
        have : y ∈ sccOf x := heq ▸ Finset.mem_filter.mpr ⟨hy, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
        exact (Finset.mem_filter.mp this).2
      · intro hxy; ext z; simp only [sccOf, Finset.mem_filter]
        exact and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => ⟨hxy.2.trans h1, h2.trans hxy.1⟩,
          fun ⟨h1, h2⟩ => ⟨hxy.1.trans h1, h2.trans hxy.2⟩⟩
    -- Partition `W ∩ (A ∪ B)` by SCCs; some SCC `K` has `|K ∩ A| < |K ∩ B|`.
    let sccs : Finset (Finset E) := (W ∩ (A ∪ B)).image sccOf
    have hpart_sum : ∀ S : Finset E, S ⊆ W ∩ (A ∪ B) →
        ∑ K ∈ sccs, (K ∩ S).card = S.card := fun S hS => by
      have hU : sccs.biUnion (fun K => K ∩ S) = S := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_inter, sccs, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hx⟩; exact hx.2
        · intro hxS
          have hmem : x ∈ W ∩ (A ∪ B) := hS hxS
          exact ⟨sccOf x, ⟨x, by rcases Finset.mem_inter.mp hmem with ⟨h1, h2⟩; exact ⟨h1, h2⟩, rfl⟩,
            Finset.mem_filter.mpr ⟨hmem, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, hxS⟩
      rw [← Finset.card_biUnion]
      · exact congrArg Finset.card hU
      · intro K1 hK1 K2 hK2 hne
        rcases Finset.mem_image.mp hK1 with ⟨x1, hx1, rfl⟩
        rcases Finset.mem_image.mp hK2 with ⟨x2, hx2, rfl⟩
        refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
        have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz1).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hz2).1).2
        have h12 : SameSCC x1 x2 := ⟨h1.1.trans h2.2, h2.1.trans h1.2⟩
        exact hne ((hscc_eq_iff x1 x2 hx1 hx2).mpr h12)
    have hA_sum := hpart_sum (A ∩ W) (fun x hx => by
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxW⟩
      exact Finset.mem_inter.mpr ⟨hxW, Finset.mem_union_left _ hxA⟩)
    have hB_sum := hpart_sum (B ∩ W) (fun x hx => by
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxW⟩
      exact Finset.mem_inter.mpr ⟨hxW, Finset.mem_union_right _ hxB⟩)
    have hK_ex : ∃ K ∈ sccs, (K ∩ (A ∩ W)).card < (K ∩ (B ∩ W)).card := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum hall; omega
    obtain ⟨K, hKsccs, hKlt⟩ := hK_ex
    rcases Finset.mem_image.mp hKsccs with ⟨root, hroot_mem, hK_eq⟩
    have hK_sub_W : K ⊆ W := fun x hx =>
      (Finset.mem_inter.mp (Finset.mem_filter.mp (hK_eq ▸ hx)).1).1
    have hK_same : ∀ x ∈ K, ∀ y ∈ K, SameSCC x y := fun x hx y hy => by
      have h1 := (Finset.mem_filter.mp (hK_eq ▸ hx)).2
      have h2 := (Finset.mem_filter.mp (hK_eq ▸ hy)).2
      exact ⟨h1.2.trans h2.1, h2.2.trans h1.1⟩
    let KA := K ∩ A; let KB := K ∩ B
    let HA := A \ K; let HB := B \ K
    have hKA_eq : KA = K ∩ (A ∩ W) := by ext x; simp only [KA, Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hK_sub_W h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    have hKB_eq : KB = K ∩ (B ∩ W) := by ext x; simp only [KB, Finset.mem_inter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, hK_sub_W h1⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩
    have hKcard_lt : KA.card < KB.card := by rwa [hKA_eq, hKB_eq]
    -- Find `t ∈ HA \ cl(HB)` with an arc `t → y₁ ∈ KB`.
    have hex_t : ∃ t ∈ HA, t ∉ M.closure HB ∧ ∃ y₁ ∈ KB, M.Indep (insert y₁ (A.erase t)) := by
      by_contra hall; push Not at hall
      have hB_sub_cl : B ⊆ M.closure (KA ∪ HB) := by
        intro y hyB
        by_cases hyK : y ∈ K
        · have hyKB : y ∈ KB := Finset.mem_inter.mpr ⟨hyK, hyB⟩
          have hy_notA : y ∉ A := Finset.disjoint_right.mp hdisj hyB
          have hy_dep : ¬ M.Indep (insert y A) := fun hi => by
            have := hA.2.2 (insert y A) (Finset.subset_insert y A) (Finset.subset_univ _) hi
            exact hy_notA (this ▸ Finset.mem_insert_self y A)
          obtain ⟨hCcirc, hCsub, hyC, _⟩ := M.fundCircuit_spec hA.2.1 hy_notA hy_dep
          have hCer_sub : (M.fundCircuit A y).erase y ⊆ M.closure (KA ∪ HB) := by
            intro x hx
            have hx_ne : x ≠ y := (Finset.mem_erase.mp hx).1
            have hxC : x ∈ M.fundCircuit A y := (Finset.mem_erase.mp hx).2
            have hxA : x ∈ A := (Finset.mem_insert.mp (hCsub hxC)).resolve_left hx_ne
            by_cases hxK : x ∈ K
            · exact M.subset_closure _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxK, hxA⟩))
            · have hxHA : x ∈ HA := Finset.mem_sdiff.mpr ⟨hxA, hxK⟩
              have hsw : M.Indep (insert y (A.erase x)) :=
                (M.indep_insert_erase_iff_mem_fundCircuit hxA hy_notA).mpr hxC
              have hxcl := hall x hxHA
              by_contra hncl
              exact hxcl (fun hc => hncl (M.closure_mono Finset.subset_union_right hc)) y hyKB hsw
          have hy_cl_er : y ∈ M.closure ((M.fundCircuit A y).erase y) := by
            rw [M.mem_closure, Finset.insert_erase hyC]
            have h1 := M.isCircuit_rank hCcirc
            have h2 := M.rank_eq_card_iff_indep.mpr (hCcirc.2 y hyC)
            have h3 := Finset.card_erase_add_one hyC
            omega
          have := M.closure_mono hCer_sub hy_cl_er
          rwa [M.closure_idem] at this
        · exact M.subset_closure _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hyB, hyK⟩))
      have hrank_le : M.rank B ≤ (KA ∪ HB).card := by
        calc M.rank B ≤ M.rank (M.closure (KA ∪ HB)) := M.rank_mono hB_sub_cl
          _ = M.rank (KA ∪ HB) := M.rank_closure _
          _ ≤ (KA ∪ HB).card := M.rank_le_card _
      have hB_rank : M.rank B = B.card := M.rank_eq_card_iff_indep.mpr hB.2.1
      have hHB_card : KB.card + HB.card = B.card := by
        change (K ∩ B).card + (B \ K).card = B.card
        rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff B K
      have hU_le : (KA ∪ HB).card ≤ KA.card + HB.card := Finset.card_union_le _ _
      omega
    obtain ⟨t, htHA, ht_notcl, y₁, hy₁KB, ht_y1⟩ := hex_t
    rcases Finset.mem_sdiff.mp htHA with ⟨htA, ht_notK⟩
    -- Since `B` spans `t` and `HB` does not, there exists `y₂ ∈ KB` with `y₂ → t`.
    have ht_notB : t ∉ B := Finset.disjoint_left.mp hdisj htA
    have ht_depB : ¬ M.Indep (insert t B) := fun hi => by
      have := hB.2.2 (insert t B) (Finset.subset_insert t B) (Finset.subset_univ _) hi
      exact ht_notB (this ▸ Finset.mem_insert_self t B)
    obtain ⟨hCBcirc, hCBsub, htCB, _⟩ := M.fundCircuit_spec hB.2.1 ht_notB ht_depB
    have hex_y2 : ∃ y₂ ∈ KB, M.Indep (insert t (B.erase y₂)) := by
      by_contra hall; push Not at hall
      have hsub : (M.fundCircuit B t).erase t ⊆ HB := by
        intro y hy
        have hy_ne : y ≠ t := (Finset.mem_erase.mp hy).1
        have hyC : y ∈ M.fundCircuit B t := (Finset.mem_erase.mp hy).2
        have hyB : y ∈ B := (Finset.mem_insert.mp (hCBsub hyC)).resolve_left hy_ne
        have hy_sw : M.Indep (insert t (B.erase y)) :=
          (M.indep_insert_erase_iff_mem_fundCircuit hyB ht_notB).mpr hyC
        have hy_notK : y ∉ K := fun hyK => hall y (Finset.mem_inter.mpr ⟨hyK, hyB⟩) hy_sw
        exact Finset.mem_sdiff.mpr ⟨hyB, hy_notK⟩
      have ht_cl : t ∈ M.closure ((M.fundCircuit B t).erase t) := by
        rw [M.mem_closure, Finset.insert_erase htCB]
        have h1 := M.isCircuit_rank hCBcirc
        have h2 := M.rank_eq_card_iff_indep.mpr (hCBcirc.2 t htCB)
        have h3 := Finset.card_erase_add_one htCB
        omega
      exact ht_notcl (M.closure_mono hsub ht_cl)
    obtain ⟨y₂, hy₂KB, hy2_t⟩ := hex_y2
    -- `t ∉ W` because otherwise `t` would belong to the SCC `K`.
    have ht_notW : t ∉ W := fun htW => by
      have h1 : ExW t y₁ := ⟨htW, hK_sub_W (Finset.mem_inter.mp hy₁KB).1, Or.inl ⟨htA, (Finset.mem_inter.mp hy₁KB).2, ht_y1⟩⟩
      have h2 : ExW y₂ t := ⟨hK_sub_W (Finset.mem_inter.mp hy₂KB).1, htW, Or.inr ⟨(Finset.mem_inter.mp hy₂KB).2, htA, hy2_t⟩⟩
      have hsame_12 := hK_same y₁ (Finset.mem_inter.mp hy₁KB).1 y₂ (Finset.mem_inter.mp hy₂KB).1
      have ht_mem : t ∈ W ∩ (A ∪ B) := Finset.mem_inter.mpr ⟨htW, Finset.mem_union_left _ htA⟩
      have hsame_t1 : SameSCC t y₁ := ⟨Relation.ReflTransGen.single h1,
        (hsame_12.1).tail h2⟩
      have hr1 := (Finset.mem_filter.mp (hK_eq ▸ (Finset.mem_inter.mp hy₁KB).1)).2
      exact ht_notK (hK_eq.symm ▸ Finset.mem_filter.mpr ⟨ht_mem, hr1.1.trans hsame_t1.2, hsame_t1.1.trans hr1.2⟩)
    -- Extract a shortest directed path `p : List E` inside `K` from some `b₀ ∈ KB` (`t → b₀`) to some `b_last ∈ KB` (`b_last → t`).
    let GoodPath : ℕ → Prop := fun len =>
      ∃ p : List E, p.length = len ∧ 0 < len ∧
        (∀ x ∈ p, x ∈ K) ∧
        (∀ i : ℕ, (hi : i + 1 < p.length) → Ex (p[i]'(by omega)) (p[i + 1]'hi)) ∧
        (∃ b₀ : E, p.head? = some b₀ ∧ b₀ ∈ KB ∧ Ex t b₀) ∧
        (∃ bl : E, p.getLast? = some bl ∧ bl ∈ KB ∧ Ex bl t)
    have hGood_ex : ∃ len, GoodPath len := by
      -- Build a path inside `K` from `y₁` to `y₂` via `ReachW y₁ y₂`.
      have hreach_list : ∀ u v : E, ReachW u v → u ∈ K → v ∈ K →
          ∃ p : List E, p ≠ [] ∧ (∀ x ∈ p, x ∈ K) ∧
            p.head? = some u ∧ p.getLast? = some v ∧
            ∀ i : ℕ, (hi : i + 1 < p.length) → Ex (p[i]'(by omega)) (p[i + 1]'hi) := by
        intro u v hr huK hvK
        -- Walk stays inside `K` because every vertex reachable from `u ∈ K` that can reach `v ∈ K` lies in `K`!
        have hstep_ind : ∀ w : E, ReachW u w → ReachW w v →
            ∃ p : List E, p ≠ [] ∧ (∀ x ∈ p, x ∈ K) ∧
              p.head? = some u ∧ p.getLast? = some w ∧
              ∀ i : ℕ, (hi : i + 1 < p.length) → Ex (p[i]'(by omega)) (p[i + 1]'hi) := by
          intro w huw
          induction huw with
          | refl =>
            intro _
            exact ⟨[u], by simp, fun x hx => by simp at hx; rwa [hx], rfl, rfl, fun i hi => by simp at hi⟩
          | @tail x y hux hxy ih =>
            intro hyv
            have hxK : x ∈ K := by
              have hsame : SameSCC root x := ⟨(Finset.mem_filter.mp (hK_eq ▸ huK)).2.1.trans hux,
                (hxy.2 |> fun _ => (Relation.ReflTransGen.single hxy).trans hyv).trans (Finset.mem_filter.mp (hK_eq ▸ hvK)).2.2⟩
              have hx_mem : x ∈ W ∩ (A ∪ B) := by
                rcases hxy.2.2 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
                · exact Finset.mem_inter.mpr ⟨hxy.1, Finset.mem_union_left _ h1⟩
                · exact Finset.mem_inter.mpr ⟨hxy.1, Finset.mem_union_right _ h1⟩
              exact hK_eq.symm ▸ Finset.mem_filter.mpr ⟨hx_mem, hsame⟩
            have hyK : y ∈ K := by
              have hsame : SameSCC root y := ⟨(Finset.mem_filter.mp (hK_eq ▸ huK)).2.1.trans (hux.tail hxy),
                hyv.trans (Finset.mem_filter.mp (hK_eq ▸ hvK)).2.2⟩
              have hy_mem : y ∈ W ∩ (A ∪ B) := by
                rcases hxy.2.2 with ⟨_, h2, _⟩ | ⟨_, h2, _⟩
                · exact Finset.mem_inter.mpr ⟨hxy.2.1, Finset.mem_union_right _ h2⟩
                · exact Finset.mem_inter.mpr ⟨hxy.2.1, Finset.mem_union_left _ h2⟩
              exact hK_eq.symm ▸ Finset.mem_filter.mpr ⟨hy_mem, hsame⟩
            obtain ⟨p, hpne, hpK, hph, hpl, hpadj⟩ := ih ((Relation.ReflTransGen.single hxy).trans hyv)
            refine ⟨p ++ [y], by simp, fun z hz => by
              rcases List.mem_append.mp hz with h | h; exact hpK z h; simp at h; rwa [h], ?_, ?_, ?_⟩
            · rw [List.head?_append_of_ne_nil p hpne, hph]
            · simp
            · intro i hi
              rw [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < p.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact hpadj i hlt
              · have heq : i + 1 = p.length := by omega
                have hlast : p[i]'(by omega) = x := by
                  have h1 : p.getLast? = some (p[p.length - 1]'(by
                    have := List.length_pos_of_ne_nil hpne; omega)) := List.getLast?_eq_some_getLast hpne ▸ by
                    simp [List.getLast_eq_getElem]
                  rw [hpl] at h1
                  have := Option.some.inj h1
                  have hidx : i = p.length - 1 := by omega
                  simp [hidx, this]
                rw [List.getElem_append_left (by omega), hlast,
                    List.getElem_append_right (by omega)]
                simp only [heq, Nat.sub_self, List.getElem_singleton]
                exact hxy.2.2
        exact hstep_ind v hr Relation.ReflTransGen.refl
      obtain ⟨p, hpne, hpK, hph, hpl, hpadj⟩ :=
        hreach_list y₁ y₂ (hK_same y₁ (Finset.mem_inter.mp hy₁KB).1 y₂ (Finset.mem_inter.mp hy₂KB).1).1
          (Finset.mem_inter.mp hy₁KB).1 (Finset.mem_inter.mp hy₂KB).1
      exact ⟨p.length, p, rfl, List.length_pos_of_ne_nil hpne, hpK, hpadj,
        ⟨y₁, hph, hy₁KB, Or.inl ⟨htA, (Finset.mem_inter.mp hy₁KB).2, ht_y1⟩⟩,
        ⟨y₂, hpl, hy₂KB, Or.inr ⟨(Finset.mem_inter.mp hy₂KB).2, htA, hy2_t⟩⟩⟩
    let L := @Nat.find GoodPath (Classical.decPred _) hGood_ex
    obtain ⟨p, hp_len, hp_pos, hpK, hpadj, ⟨b0, hb0_h, hb0_KB, htb0⟩, ⟨bl, hbl_l, hbl_KB, hblt⟩⟩ :=
      @Nat.find_spec GoodPath (Classical.decPred _) hGood_ex
    have hp_min : ∀ q : List E, 0 < q.length → (∀ x ∈ q, x ∈ K) →
        (∀ i : ℕ, (hi : i + 1 < q.length) → Ex (q[i]'(by omega)) (q[i + 1]'hi)) →
        (∃ b₀ : E, q.head? = some b₀ ∧ b₀ ∈ KB ∧ Ex t b₀) →
        (∃ bl' : E, q.getLast? = some bl' ∧ bl' ∈ KB ∧ Ex bl' t) →
        p.length ≤ q.length := fun q hpos hK hE hb hbl => by
      rw [hp_len]
      by_contra hlt; push Not at hlt
      exact @Nat.find_min GoodPath (Classical.decPred _) hGood_ex q.length hlt ⟨q, rfl, hpos, hK, hE, hb, hbl⟩
    -- Even indices lie in `KB` and odd indices lie in `KA`.
    have hp_parity : ∀ i : ℕ, (hi : i < p.length) →
        (i % 2 = 0 → p[i]'hi ∈ KB) ∧ (i % 2 = 1 → p[i]'hi ∈ KA) := by
      intro i
      induction i with
      | zero =>
        intro hi
        refine ⟨fun _ => ?_, fun h => by omega⟩
        have : p[0]'hi = b0 := by
          have := List.head?_eq_getElem? (l := p)
          rw [List.getElem?_eq_getElem hi, hb0_h] at this
          exact Option.some.inj this.symm
        rwa [this]
      | succ i ih =>
        intro hi
        have ⟨heven, hodd⟩ := ih (by omega)
        have hstep_i := hpadj i hi
        have hK_next : p[i + 1]'hi ∈ K := hpK _ (List.getElem_mem hi)
        constructor
        · intro hpar
          have hprevA : p[i]'(by omega) ∈ KA := hodd (by omega)
          rcases hstep_i with ⟨_, hyB, _⟩ | ⟨hxB, _, _⟩
          · exact Finset.mem_inter.mpr ⟨hK_next, hyB⟩
          · exact absurd hxB (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hprevA).2)
        · intro hpar
          have hprevB : p[i]'(by omega) ∈ KB := heven (by omega)
          rcases hstep_i with ⟨hxA, _, _⟩ | ⟨_, hyA, _⟩
          · exact absurd hxA (Finset.disjoint_right.mp hdisj (Finset.mem_inter.mp hprevB).2)
          · exact Finset.mem_inter.mpr ⟨hK_next, hyA⟩
    have hlast_eq : p[p.length - 1]'(by omega) = bl := by
      have h1 : p.getLast? = some (p[p.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
      rw [hbl_l] at h1; exact Option.some.inj h1.symm
    have hp_odd : p.length % 2 = 1 := by
      by_contra hne
      have hlast_A : p[p.length - 1]'(by omega) ∈ KA := (hp_parity (p.length - 1) (by omega)).2 (by omega)
      rw [hlast_eq] at hlast_A
      exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hlast_A).2 (Finset.mem_inter.mp hbl_KB).2
    let m : ℕ := p.length / 2 + 1
    have hplen_eq : p.length = 2 * m - 1 := by omega
    have hm_pos : 0 < m := by omega
    -- Assemble `a : Fin m → E` (`a 0 = t`, `a (j+1) = p[2j+1] ∈ KA`) and `b : Fin m → E` (`b j = p[2j] ∈ KB`).
    let a : Fin m → E := fun j =>
      if h : j.val = 0 then t else p[2 * j.val - 1]'(by have := j.isLt; omega)
    let b : Fin m → E := fun j => p[2 * j.val]'(by have := j.isLt; omega)
    have ha_inA : ∀ j : Fin m, a j ∈ A := fun j => by
      dsimp only [a]; split_ifs with h
      · exact htA
      · exact (Finset.mem_inter.mp ((hp_parity (2 * j.val - 1) (by have := j.isLt; omega)).2 (by omega))).2
    have ha_inK_pos : ∀ j : Fin m, 0 < j.val → a j ∈ K := fun j hj => by
      dsimp only [a]; rw [dite_eq_right (by omega)]
      exact hpK _ (List.getElem_mem _)
    have hb_inKB : ∀ j : Fin m, b j ∈ KB := fun j =>
      (hp_parity (2 * j.val) (by have := j.isLt; omega)).1 (by omega)
    have hb_inB : ∀ j : Fin m, b j ∈ B := fun j => (Finset.mem_inter.mp (hb_inKB j)).2
    have hb_inK : ∀ j : Fin m, b j ∈ K := fun j => (Finset.mem_inter.mp (hb_inKB j)).1
    -- Helper: splicing out any proper middle chunk preserves endpoints and validity!
    have hno_chord_p : ∀ i j : ℕ, (hi : i < p.length) → (hj : j < p.length) → i + 1 < j →
        ¬ Ex (p[i]'hi) (p[j]'hj) := by
      intro i j hi hj hlt hex
      let q : List E := p.take (i + 1) ++ p.drop j
      have hq_len : q.length = (i + 1) + (p.length - j) := by
        simp [q, List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
      have hq_lt : q.length < p.length := by omega
      have hq_pos : 0 < q.length := by omega
      have hq_K : ∀ x ∈ q, x ∈ K := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · exact hpK x (List.mem_of_mem_take h1)
        · exact hpK x (List.mem_of_mem_drop h2)
      have hq_head : q.head? = some b0 := by
        have ht_ne : p.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_take]; omega)
        rw [List.head?_append_of_ne_nil _ ht_ne, List.head?_take, ite_eq_right (by omega), hb0_h]
      have hq_last : q.getLast? = some bl := by
        have hd_ne : p.drop j ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
        rw [List.getLast?_append_of_ne_nil _ hd_ne, List.getLast?_drop, ite_eq_right (by omega), hbl_l]
      have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := by
        intro r hr
        have hlen_t : (p.take (i + 1)).length = i + 1 := by simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
        by_cases h1 : r + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
              List.getElem_take, List.getElem_take]
          exact hpadj r (by omega)
        · by_cases h2 : r = i
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
            convert hex using 2
            · rw [hlen_t]; omega
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
            have hidx : j + (r - (i + 1)) + 1 = j + (r + 1 - (i + 1)) := by omega
            have := hpadj (j + (r - (i + 1))) (by omega)
            simpa [hlen_t, hidx] using this
      exact not_lt_of_ge (hp_min q hq_pos hq_K hq_ex ⟨b0, hq_head, hb0_KB, htb0⟩ ⟨bl, hq_last, hbl_KB, hblt⟩) hq_lt
    have hp_nodup : ∀ i j : ℕ, (hi : i < p.length) → (hj : j < p.length) → p[i]'hi = p[j]'hj → i = j := by
      intro i j hi hj heq
      by_contra hne
      wlog hlt : i < j generalizing i j
      · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
      have hsucc : i + 1 < j := by
        by_contra hge
        have hj1 : j = i + 1 := by omega
        have := hpadj i (by omega)
        have hself : Ex (p[i]'hi) (p[i]'hi) := by simpa [hj1, heq] using this
        rcases hself with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Finset.disjoint_left.mp hdisj h1 h2
        · exact Finset.disjoint_right.mp hdisj h1 h2
      have hj_lt : j + 1 < p.length := by
        by_contra hge
        have hpar_eq : i % 2 = j % 2 := by
          by_cases hip : i % 2 = 0
          · by_contra hne'
            have hjp : j % 2 = 1 := by omega
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp ((hp_parity j hj).2 hjp)).2
              (heq ▸ (Finset.mem_inter.mp ((hp_parity i hi).1 hip)).2)
          · by_contra hne'
            have hjp : j % 2 = 0 := by omega
            exact Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp ((hp_parity i hi).2 (by omega))).2
              (heq.symm ▸ (Finset.mem_inter.mp ((hp_parity j hj).1 hjp)).2)
        -- If `j = p.length - 1`, then `p[i] = p[j] = bl` so we can truncate `p` to `p.take (i + 1)`!
        have hjlast : j = p.length - 1 := by omega
        let q := p.take (i + 1)
        have hq_len : q.length = i + 1 := by simp [q, List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ p.length)]
        have hq_last : q.getLast? = some bl := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
          have hbl' : p[j]'hj = bl := by simpa [hjlast] using hlast_eq
          simp [q, hq_len, heq.trans hbl']
        have hq_head : q.head? = some b0 := by
          rw [List.head?_take, ite_eq_right (by omega), hb0_h]
        have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := fun r hr => by
          rw [List.getElem_take, List.getElem_take]; exact hpadj r (by omega)
        have hle := hp_min q (by omega) (fun x hx => hpK x (List.mem_of_mem_take hx)) hq_ex
          ⟨b0, hq_head, hb0_KB, htb0⟩ ⟨bl, hq_last, hbl_KB, hblt⟩
        omega
      have hchord : Ex (p[i]'hi) (p[j + 1]'hj_lt) := by
        have h := hpadj j hj_lt
        exact heq.symm ▸ h
      exact absurd hchord (hno_chord_p i (j + 1) hi hj_lt (by omega))
    have ha_inj : Function.Injective a := by
      intro i j hij
      dsimp only [a] at hij
      split_ifs at hij with h1 h2 h2
      · exact Fin.ext (by omega)
      · exact absurd (hij ▸ hpK _ (List.getElem_mem _)) ht_notK
      · exact absurd (hij.symm ▸ hpK _ (List.getElem_mem _)) ht_notK
      · have := hp_nodup (2 * i.val - 1) (2 * j.val - 1) (by have := i.isLt; omega) (by have := j.isLt; omega) hij
        exact Fin.ext (by omega)
    have hb_inj : Function.Injective b := fun i j hij => by
      have := hp_nodup (2 * i.val) (2 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega) hij
      exact Fin.ext (by omega)
    -- No early chord from `t` to `b j` (`j > 0`) and no early return from `b j` (`j < m - 1`) to `t`.
    have hno_t_to_b : ∀ j : Fin m, 0 < j.val → ¬ Ex t (b j) := fun j hj hex => by
      let q := p.drop (2 * j.val)
      have hq_len : q.length = p.length - 2 * j.val := List.length_drop
      have hq_lt : q.length < p.length := by omega
      have hq_pos : 0 < q.length := by have := j.isLt; omega
      have hq_head : q.head? = some (b j) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hq_pos, List.getElem_drop]; simp [b]
      have hq_last : q.getLast? = some bl := by rw [List.getLast?_drop, ite_eq_right (by omega), hbl_l]
      have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := fun r hr => by
        rw [List.getElem_drop, List.getElem_drop]
        exact hpadj (2 * j.val + r) (by omega)
      exact not_lt_of_ge (hp_min q hq_pos (fun x hx => hpK x (List.mem_of_mem_drop hx)) hq_ex
        ⟨b j, hq_head, hb_inKB j, hex⟩ ⟨bl, hq_last, hbl_KB, hblt⟩) hq_lt
    have hno_b_to_t : ∀ j : Fin m, j.val + 1 < m → ¬ Ex (b j) t := fun j hj hex => by
      let q := p.take (2 * j.val + 1)
      have hq_len : q.length = 2 * j.val + 1 := by simp [q, List.length_take, Nat.min_eq_left (by omega : 2 * j.val + 1 ≤ p.length)]
      have hq_lt : q.length < p.length := by omega
      have hq_pos : 0 < q.length := by omega
      have hq_head : q.head? = some b0 := by
        rw [List.head?_take, ite_eq_right (by omega), hb0_h]
      have hq_last : q.getLast? = some (b j) := by
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hq_pos), List.getLast_eq_getElem]
        simp [q, hq_len, b]
      have hq_ex : ∀ r : ℕ, (hr : r + 1 < q.length) → Ex (q[r]'(by omega)) (q[r + 1]'hr) := fun r hr => by
        rw [List.getElem_take, List.getElem_take]
        exact hpadj r (by omega)
      exact not_lt_of_ge (hp_min q hq_pos (fun x hx => hpK x (List.mem_of_mem_take hx)) hq_ex
        ⟨b0, hq_head, hb0_KB, htb0⟩ ⟨b j, hq_last, hb_inKB j, hex⟩) hq_lt
    -- Triangular swap 1: replace `a_i` by `b_i` in `A`!
    have hA'_ind := M.indep_swap_of_triangular m A b a hA.2.1 hb_inj ha_inj
      (fun j => Finset.disjoint_right.mp hdisj (hb_inB j)) ha_inA
      (fun j hi => by
        have := hA.2.2 (insert (b j) A) (Finset.subset_insert _ _) (Finset.subset_univ _) hi
        exact Finset.disjoint_right.mp hdisj (hb_inB j) (this ▸ Finset.mem_insert_self _ _))
      (fun j => by
        have hEx_j : Ex (a j) (b j) := by
          dsimp only [a, b]; split_ifs with h
          · simp only [h, Nat.mul_zero]
            have : p[0]'(by omega) = b0 := by
              have := List.head?_eq_getElem? (l := p)
              rw [List.getElem?_eq_getElem (by omega), hb0_h] at this; exact Option.some.inj this.symm
            rwa [this]
          · have := hpadj (2 * j.val - 1) (by have := j.isLt; omega)
            have hidx : 2 * j.val - 1 + 1 = 2 * j.val := by omega
            simpa [hidx] using this
        rcases hEx_j with ⟨_, _, hind⟩ | ⟨hB', _, _⟩
        · exact hind
        · exact absurd hB' (Finset.disjoint_left.mp hdisj (ha_inA j)))
      (fun i j hij hind => by
        have hEx_ij : Ex (a i) (b j) := Or.inl ⟨ha_inA i, hb_inB j, hind⟩
        dsimp only [a] at hEx_ij
        split_ifs at hEx_ij with hi0
        · exact hno_t_to_b j (by omega) hEx_ij
        · exact hno_chord_p (2 * i.val - 1) (2 * j.val) (by have := i.isLt; omega) (by have := j.isLt; omega)
            (by omega) hEx_ij)
    -- Triangular swap 2: replace `b_j` by `a_{(j+1) mod m}` in `B`!
    let aShift : Fin m → E := fun j => a ⟨(j.val + 1) % m, Nat.mod_lt _ hm_pos⟩
    have haShift_inj : Function.Injective aShift := fun i j hij => by
      have hidx := congrArg Fin.val (ha_inj hij)
      dsimp only at hidx
      have hi := i.isLt; have hj := j.isLt
      by_cases hiL : i.val + 1 = m <;> by_cases hjL : j.val + 1 = m
      · exact Fin.ext (by omega)
      · rw [hiL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx; omega
      · rw [hjL, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hidx; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx; exact Fin.ext (by omega)
    have hB'_ind := M.indep_swap_of_triangular m B aShift b hB.2.1 haShift_inj hb_inj
      (fun j => Finset.disjoint_left.mp hdisj (ha_inA _)) hb_inB
      (fun j hi => by
        have := hB.2.2 (insert (aShift j) B) (Finset.subset_insert _ _) (Finset.subset_univ _) hi
        exact Finset.disjoint_left.mp hdisj (ha_inA _) (this ▸ Finset.mem_insert_self _ _))
      (fun j => by
        have hEx_j : Ex (b j) (aShift j) := by
          dsimp only [aShift, a, b]
          by_cases hlast : j.val + 1 = m
          · have hmod0 : (j.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
            simp only [hmod0, dite_true]
            have hidx : 2 * j.val = p.length - 1 := by omega
            have : p[2 * j.val]'(by have := j.isLt; omega) = bl := by simpa [hidx] using hlast_eq
            rwa [this]
          · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
            simp only [hmod, show j.val + 1 ≠ 0 by omega, dite_false]
            have := hpadj (2 * j.val) (by have := j.isLt; omega)
            have hidx : 2 * (j.val + 1) - 1 = 2 * j.val + 1 := by omega
            simpa [hidx] using this
        rcases hEx_j with ⟨hA', _, _⟩ | ⟨_, _, hind⟩
        · exact absurd hA' (Finset.disjoint_right.mp hdisj (hb_inB j))
        · exact hind)
      (fun i j hij hind => by
        have hEx_ij : Ex (b i) (aShift j) := Or.inr ⟨hb_inB i, ha_inA _, hind⟩
        dsimp only [aShift, a] at hEx_ij
        by_cases hlast : j.val + 1 = m
        · have hmod0 : (j.val + 1) % m = 0 := by rw [hlast, Nat.mod_self]
          simp only [hmod0, dite_true] at hEx_ij
          exact hno_b_to_t i (by have := j.isLt; omega) hEx_ij
        · have hmod : (j.val + 1) % m = j.val + 1 := Nat.mod_eq_of_lt (by have := j.isLt; omega)
          simp only [hmod, show j.val + 1 ≠ 0 by omega, dite_false] at hEx_ij
          exact hno_chord_p (2 * i.val) (2 * (j.val + 1) - 1)
            (by have := i.isLt; omega) (by have := j.isLt; omega) (by omega) hEx_ij)
    let Sa : Finset E := Finset.univ.image a
    let Sb : Finset E := Finset.univ.image b
    have haShift_img : Finset.univ.image aShift = Sa := by
      ext x; simp only [Sa, Finset.mem_image, Finset.mem_univ, true_and, aShift]
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k.val = 0
        · refine ⟨⟨m - 1, by omega⟩, congrArg a (Fin.ext ?_)⟩
          change (m - 1 + 1) % m = k.val; rw [Nat.sub_add_cancel hm_pos, Nat.mod_self, hk0]
        · refine ⟨⟨k.val - 1, by have := k.isLt; omega⟩, congrArg a (Fin.ext ?_)⟩
          change (k.val - 1 + 1) % m = k.val
          rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.isLt]
    let A' := (A \ Sa) ∪ Sb
    let B' := (B \ Sb) ∪ Sa
    have hSa_sub : Sa ⊆ A := fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact ha_inA j
    have hSb_sub : Sb ⊆ B := fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hb_inB j
    have hSa_card : Sa.card = m := by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin]
    have hSb_card : Sb.card = m := by rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
    have hA'_card : A'.card = A.card := by
      have hd : Disjoint (A \ Sa) Sb := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1).1 (hSb_sub h2)
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hSa_sub, hSa_card, hSb_card]
      have := Finset.card_le_card hSa_sub; omega
    have hB'_card : B'.card = B.card := by
      have hd : Disjoint (B \ Sb) Sa := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mp h1).1 (hSa_sub h2)
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hSb_sub, hSa_card, hSb_card]
      have := Finset.card_le_card hSb_sub; omega
    have hA'_bas : M.IsBasis A' Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ A') hA'_ind.1).mpr
        (hA'_card.trans ((M.isBasis_iff_card_eq_rank hA.1 hA.2.1).mp hA))
    have hB'_bas : M.IsBasis B' Finset.univ :=
      (M.isBasis_iff_card_eq_rank (Finset.subset_univ B') (by
        have hEqB : (B \ Sb) ∪ Finset.univ.image aShift = B' := by
          dsimp only [B']; rw [haShift_img]
        rw [← hEqB]; exact hB'_ind.1)).mpr
        (hB'_card.trans ((M.isBasis_iff_card_eq_rank hB.1 hB.2.1).mp hB))
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]; intro x hxA' hxB'
      rcases Finset.mem_union.mp hxA' with h1 | h1 <;> rcases Finset.mem_union.mp hxB' with h2 | h2
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
      · exact (Finset.mem_sdiff.mp h1).2 h2
      · exact (Finset.mem_sdiff.mp h2).2 h1
      · exact Finset.disjoint_right.mp hdisj (hSb_sub h1) (hSa_sub h2)
    have hunion' : A' ∪ B' = A ∪ B := by
      ext x; simp only [A', B', Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((⟨h, _⟩ | h) | (⟨h, _⟩ | h))
        · exact Or.inl h
        · exact Or.inr (hSb_sub h)
        · exact Or.inr h
        · exact Or.inl (hSa_sub h)
      · rintro (h | h)
        · by_cases hs : x ∈ Sa; exact Or.inr (Or.inr hs); exact Or.inl (Or.inl ⟨h, hs⟩)
        · by_cases hs : x ∈ Sb; exact Or.inl (Or.inr hs); exact Or.inr (Or.inl ⟨h, hs⟩)
    -- `Sa ∩ W = Sa.erase t` (size `m - 1`) while `Sb ∩ W = Sb` (size `m`)!
    have hSaW : Sa ∩ W = Sa.erase t := by
      ext x; simp only [Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hxW⟩; exact ⟨fun h => ht_notW (h ▸ hxW), hx⟩
      · rintro ⟨hne, hx⟩
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hj0 : j.val = 0
        · exfalso; apply hne; dsimp only [a]; rw [dite_eq_left hj0]
        · exact ⟨hx, hK_sub_W (ha_inK_pos j (by omega))⟩
    have hSbW : Sb ∩ W = Sb := Finset.inter_eq_left.mpr fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hK_sub_W (hb_inK j)
    have ht_in_Sa : t ∈ Sa := Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, by simp [a]⟩
    have hAW_inc : (A' ∩ W).card = (A ∩ W).card + 1 := by
      have hd : Disjoint ((A \ Sa) ∩ W) (Sb ∩ W) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
          (hSb_sub (Finset.mem_inter.mp h2).1)
      have hEq : A' ∩ W = ((A \ Sa) ∩ W) ∪ (Sb ∩ W) := Finset.union_inter_distrib_right _ _ _
      have hsplitA : ((A \ Sa) ∩ W).card + (Sa ∩ W).card = (A ∩ W).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨by rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2⟩; exact ⟨hSa_sub h1, h2⟩,
               fun ⟨h1, h2⟩ => by by_cases hs : x ∈ Sa; exact Or.inr ⟨hs, h2⟩; exact Or.inl ⟨⟨h1, hs⟩, h2⟩⟩
      rw [hEq, Finset.card_union_of_disjoint hd, hSbW, hSb_card]
      rw [hSaW] at hsplitA
      have := Finset.card_erase_add_one ht_in_Sa
      omega
    have hBW_dec : (B' ∩ W).card + 1 = (B ∩ W).card := by
      have hd : Disjoint ((B \ Sb) ∩ W) (Sa ∩ W) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_right.mp hdisj (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
          (hSa_sub (Finset.mem_inter.mp h2).1)
      have hEq : B' ∩ W = ((B \ Sb) ∩ W) ∪ (Sa ∩ W) := Finset.union_inter_distrib_right _ _ _
      have hsplitB : ((B \ Sb) ∩ W).card + (Sb ∩ W).card = (B ∩ W).card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 (Finset.mem_inter.mp h2).1)]
        congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨by rintro (⟨⟨h1, _⟩, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, h2⟩; exact ⟨hSb_sub h1, h2⟩,
               fun ⟨h1, h2⟩ => by by_cases hs : x ∈ Sb; exact Or.inr ⟨hs, h2⟩; exact Or.inl ⟨⟨h1, hs⟩, h2⟩⟩
      rw [hEq, Finset.card_union_of_disjoint hd, hSaW]
      rw [hSbW, hSb_card] at hsplitB
      have := Finset.card_erase_add_one ht_in_Sa
      omega
    exact ⟨A', B', hA'_bas, hB'_bas, hdisj', hunion', hAW_inc, hBW_dec⟩
  -- Strong induction on `|(A ∩ W).card - (B ∩ W).card|`.
  suffices hind : ∀ (g : ℕ) (A B : Finset E),
      M.IsBasis A Finset.univ → M.IsBasis B Finset.univ → Disjoint A B →
      ((A ∩ W).card - (B ∩ W).card) + ((B ∩ W).card - (A ∩ W).card) = g →
      ∃ A' B' : Finset E,
        M.IsBasis A' Finset.univ ∧ M.IsBasis B' Finset.univ ∧
        Disjoint A' B' ∧ A' ∪ B' = A ∪ B ∧
        (A' ∩ W).card ≤ (B' ∩ W).card + 1 ∧
        (B' ∩ W).card ≤ (A' ∩ W).card + 1 from
    hind _ A B hA hB hdisj rfl
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro A B hA hB hdisj hg
    by_cases h1 : (A ∩ W).card + 2 ≤ (B ∩ W).card
    · obtain ⟨A', B', hA', hB', hd', hu', hinc, hdec⟩ := hstep A B hA hB hdisj h1
      obtain ⟨A'', B'', hA'', hB'', hd'', hu'', hl1, hl2⟩ :=
        ih _ (by omega) A' B' hA' hB' hd' rfl
      exact ⟨A'', B'', hA'', hB'', hd'', hu''.trans hu', hl1, hl2⟩
    · by_cases h2 : (B ∩ W).card + 2 ≤ (A ∩ W).card
      · obtain ⟨B', A', hB', hA', hd', hu', hinc, hdec⟩ := hstep B A hB hA hdisj.symm h2
        obtain ⟨A'', B'', hA'', hB'', hd'', hu'', hl1, hl2⟩ :=
          ih _ (by omega) A' B' hA' hB' hd'.symm rfl
        exact ⟨A'', B'', hA'', hB'', hd'', by rw [hu'', Finset.union_comm A' B', hu', Finset.union_comm B A], hl1, hl2⟩
      · exact ⟨A, B, hA, hB, hdisj, rfl, by omega, by omega⟩

/-- **Signed Integral Flow Routing on Spanning Forests:**
On any finite loopless directed multigraph `G`, any integer demand `d : V → ℤ` summing to `0` on
every undirected connected component of `G` is the divergence `CutFlow.div G y` of a signed
integral flow `y : A → ℤ`. -/
theorem exists_signed_int_flow_of_comp_sum_zero [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (d : V → ℤ)
    (hzero : ∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, d v = 0) :
    ∃ y : A → ℤ, ∀ v : V, div G y v = d v := by
  suffices h : ∀ (n : ℕ) (S : Finset V) (d : V → ℤ), S.card = n →
      (∀ K ∈ undirComps G Finset.univ, ∑ v ∈ K, d v = 0) →
      (∀ v : V, v ∉ S → d v = 0) →
      (∀ u ∈ S, ∀ v ∈ S, UndirReach G Finset.univ u v →
        Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ UndirAdj G Finset.univ x y) u v) →
      ∃ y : A → ℤ, ∀ v : V, div G y v = d v by
    exact h (Fintype.card V) Finset.univ d Finset.card_univ hzero
      (fun _ hv => absurd (Finset.mem_univ _) hv)
      (fun u _ v _ hr => by
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => exact (ih (Finset.mem_univ _)).tail ⟨Finset.mem_univ _, Finset.mem_univ _, hs⟩)
  intro n
  induction n with
  | zero =>
    intro S d hS _ hout _
    have hemp : S = ∅ := Finset.card_eq_zero.mp hS
    subst hemp
    refine ⟨fun _ => 0, fun v => ?_⟩
    simp [div, hout v (Finset.notMem_empty v)]
  | succ m ih =>
    intro S d hS hzero hout hconnS
    -- Pick any `v ∈ S`. If `v` has no neighbor in `S`, then `d v = 0` and delete `v`.
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let ReachS : V → V → Prop :=
      Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ UndirAdj G Finset.univ x y)
    let nbrs : V → Finset V := fun u => S.filter (UndirAdj G Finset.univ u)
    by_cases hiso : ∃ v ∈ S, nbrs v = ∅
    · obtain ⟨v, hvS, hvno⟩ := hiso
      -- Check `∑ u ∈ undirComp G univ v, d u = 0` where all `u ≠ v` have `u ∉ S` so `d u = 0`.
      have hdv0 : d v = 0 := by
        have hsum := hzero (undirComp G Finset.univ v)
          (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        have hEq : ∑ u ∈ undirComp G Finset.univ v, d u = d v := by
          refine Finset.sum_eq_single v (fun u hu hne => ?_) (fun h => absurd (self_mem_undirComp G _ v) h)
          by_cases huS : u ∈ S
          · exfalso
            have hrs := hconnS v hvS u huS (mem_undirComp.mp hu)
            have hstay : ∀ x y, ReachS x y → x = v → y = v := fun x y h => by
              induction h with
              | refl => exact id
              | tail _ hs ih =>
                intro hx; have hxv := ih hx; subst hxv
                exact absurd (show _ ∈ nbrs _ → False from fun hm => by rw [hvno] at hm; exact Finset.notMem_empty _ hm) (fun f => f (Finset.mem_filter.mpr ⟨hs.2.1, hs.2.2⟩))
            exact hne (hstay v u hrs rfl)
          · exact hout u huS
        linarith
      have hcard' : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hS]; rfl
      refine ih (S.erase v) d hcard' hzero (fun u hu => ?_) (fun u hu w hw hr => ?_)
      · by_cases huv : u = v; exact huv ▸ hdv0; exact hout u (fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩))
      · have hstay : ∀ x y, ReachS x y → x ≠ v → y ≠ v →
            Relation.ReflTransGen (fun a b => a ∈ S.erase v ∧ b ∈ S.erase v ∧ UndirAdj G Finset.univ a b) x y := by
          intro x y h
          induction h with
          | refl => intro _ _; exact Relation.ReflTransGen.refl
          | @tail a b hab hstep ih' =>
            intro hxv hbv
            have hav : a ≠ v := fun h => by
              subst h
              exact absurd (Finset.mem_filter.mpr ⟨hstep.2.1, hstep.2.2⟩) (show _ ∉ nbrs _ from by rw [hvno]; simp)
            exact (ih' hxv hav).tail ⟨Finset.mem_erase.mpr ⟨hav, hstep.1⟩,
              Finset.mem_erase.mpr ⟨hbv, hstep.2.1⟩, hstep.2.2⟩
        exact hstay u w (hconnS u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw) hr)
          (Finset.ne_of_mem_erase hu) (Finset.ne_of_mem_erase hw)
    · -- Non-isolated: take a vertex `v ∈ compS(v₀)` maximizing shortest-path distance from `v₀` in `S`!
      push Not at hiso
      let compS : Finset V := S.filter (ReachS v₀)
      have hpath_ex : ∀ u ∈ compS, ∃ k : ℕ, ∃ l : List V, l.length = k + 1 ∧ l.head? = some v₀ ∧ l.getLast? = some u ∧
          (∀ x ∈ l, x ∈ S) ∧ ∀ i (hi : i + 1 < l.length), UndirAdj G Finset.univ (l[i]'(by omega)) (l[i + 1]'hi) := by
        intro u hu
        have hr := (Finset.mem_filter.mp hu).2
        induction hr with
        | refl => exact ⟨0, [v₀], rfl, rfl, rfl, fun x hx => by simp at hx; rwa [hx], fun _ h => by simp at h⟩
        | @tail x y hux hstep ih' =>
          obtain ⟨k, l, hl, hh, hlt, hS', hadj⟩ := ih' (Finset.mem_filter.mpr ⟨hstep.1, hux⟩)
          refine ⟨k + 1, l ++ [y], by simp [hl], ?_, by simp,
            fun z hz => by
              rcases List.mem_append.mp hz with h | h
              · exact hS' z h
              · simp at h; rw [h]; exact hstep.2.1, ?_⟩
          · rw [List.head?_append_of_ne_nil l (List.ne_nil_of_length_pos (by omega)), hh]
          · intro i hi; rw [List.length_append, List.length_singleton] at hi
            by_cases h1 : i + 1 < l.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hadj i h1
            · have hlast : l[i]'(by omega) = x := by
                have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
                have h1' : l.getLast? = some (l[l.length - 1]'(by omega)) := by
                  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
                rw [hlt] at h1'; have := Option.some.inj h1'
                have hidx : i = l.length - 1 := by omega
                simp [hidx, this]
              rw [List.getElem_append_left (by omega), hlast, List.getElem_append_right (by omega)]
              simp only [show i + 1 - l.length = 0 by omega, List.getElem_singleton]
              exact hstep.2.2
      let dist : V → ℕ := fun u =>
        if hu : u ∈ compS then
          @Nat.find (fun k => ∃ l : List V, l.length = k + 1 ∧ l.head? = some v₀ ∧ l.getLast? = some u ∧
            (∀ x ∈ l, x ∈ S) ∧ ∀ i (hi : i + 1 < l.length), UndirAdj G Finset.univ (l[i]'(by omega)) (l[i + 1]'hi))
            (Classical.decPred _) (hpath_ex u hu)
        else 0
      obtain ⟨v, hv_comp, hv_max⟩ := compS.exists_max_image dist
        ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, Relation.ReflTransGen.refl⟩⟩
      have hvS : v ∈ S := (Finset.mem_filter.mp hv_comp).1
      -- `v` has a neighbor `p ∈ compS` with `dist p < dist v` (so `v ≠ v₀` since `v` is non-isolated!).
      have hv_ne_v0 : v ≠ v₀ := fun heq => by
        subst heq
        obtain ⟨w, hw⟩ := hiso v hvS
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        have hw_comp : w ∈ compS := Finset.mem_filter.mpr ⟨hwS, Relation.ReflTransGen.single ⟨hvS, hwS, hadj⟩⟩
        have hdv0 : dist v = 0 := by
          dsimp only [dist]; rw [dite_eq_left hv_comp]
          exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) _ 0
            ⟨[v], rfl, rfl, rfl, fun x hx => by simp at hx; rwa [hx], fun _ h => by simp at h⟩)
        have hdw_pos : 0 < dist w := by
          dsimp only [dist]; rw [dite_eq_left hw_comp]
          by_contra h0; push Not at h0
          have hspec := @Nat.find_spec _ (Classical.decPred _) (hpath_ex w hw_comp)
          have hlen1 : @Nat.find _ (Classical.decPred _) _ = 0 := Nat.eq_zero_of_le_zero h0
          obtain ⟨l, hl, hh, hlt, _, _⟩ := hspec
          rw [hlen1] at hl
          cases l with
          | nil => simp at hl
          | cons x xs =>
            cases xs with
            | nil =>
              simp at hh hlt
              have hvw : v = w := hh.symm.trans hlt
              rcases hadj with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact G.loopless e (h1.trans (hvw.trans h2.symm))
              · exact G.loopless e (h1.trans (hvw.symm.trans h2.symm))
            | cons _ _ => simp at hl
        have := hv_max w hw_comp; omega
      -- Extract parent `par ∈ compS` and connecting edge `e : A` between `par` and `v`.
      have hex_par : ∃ par ∈ compS, par ≠ v ∧ UndirAdj G Finset.univ par v := by
        have hv_hr := (Finset.mem_filter.mp hv_comp).2
        cases hv_hr with
        | refl => exact absurd rfl hv_ne_v0
        | @tail x _ hux hstep =>
          exact ⟨x, Finset.mem_filter.mpr ⟨hstep.1, hux⟩,
            fun heq => by rcases hstep.2.2 with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> exact G.loopless e (by rw [h1, h2, heq]),
            hstep.2.2⟩
      obtain ⟨par, hpar_comp, hpar_ne, e, _, he_dir⟩ := hex_par
      have hparS : par ∈ S := (Finset.mem_filter.mp hpar_comp).1
      -- Actually route `d v` along `e` from `v` to `par` by updating `d` at `v ↦ 0` and `par ↦ d par + d v`!
      let d' : V → ℤ := fun u => if u = v then 0 else if u = par then d par + d v else d u
      let ye : ℤ := if G.src e = v then d v else -d v
      have hdiv_e : ∀ u : V, div G (fun a => if a = e then ye else 0) u =
          if u = v then d v else if u = par then -d v else 0 := by
        intro u
        rcases he_dir with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · have hye : ye = -d v := by simp [ye, hs, hpar_ne]
          simp only [div, hye, outArcs_singleton, inArcs_singleton, Finset.sum_ite_eq',
            Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu1 : u = v
          · subst hu1; simp [hs, ht, hpar_ne]
          · by_cases hu2 : u = par
            · subst hu2; simp [hs, ht, hpar_ne, hpar_ne.symm]
            · simp [hs, ht, hu1, hu2, Ne.symm hu1, Ne.symm hu2]
        · have hye : ye = d v := by simp [ye, hs]
          simp only [div, hye, outArcs_singleton, inArcs_singleton, Finset.sum_ite_eq',
            Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hu1 : u = v
          · subst hu1; simp [hs, ht, hpar_ne]
          · by_cases hu2 : u = par
            · subst hu2; simp [hs, ht, hpar_ne, hpar_ne.symm]
            · simp [hs, ht, hu1, hu2, Ne.symm hu1, Ne.symm hu2]
      have hzero' : ∀ K ∈ undirComps G Finset.univ, ∑ u ∈ K, d' u = 0 := fun K hK => by
        have hsumK : ∑ u ∈ K, d' u = ∑ u ∈ K, d u := by
          have hpair : v ∈ K ↔ par ∈ K := by
            rcases Finset.mem_image.mp hK with ⟨r, _, rfl⟩
            simp only [mem_undirComp]
            exact ⟨fun h => h.trans (Relation.ReflTransGen.single (undirAdj_symm ⟨e, Finset.mem_univ e, he_dir⟩)),
                   fun h => h.trans (Relation.ReflTransGen.single ⟨e, Finset.mem_univ e, he_dir⟩)⟩
          by_cases hvK : v ∈ K
          · have hpK : par ∈ K := hpair.mp hvK
            have hdiff : ∑ u ∈ K, (d' u - d u) = 0 := by
              have hterm : ∀ u ∈ K, d' u - d u = (if u = par then d v else 0) - (if u = v then d v else 0) := by
                intro u _; dsimp only [d']; by_cases h1 : u = v
                · subst h1; simp [hpar_ne.symm]
                · by_cases h2 : u = par
                  · subst h2; simp [h1]
                  · simp [h1, h2]
              rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
              simp [hvK, hpK]
            rw [Finset.sum_sub_distrib] at hdiff; linarith
          · have hpK : par ∉ K := mt hpair.mpr hvK
            exact Finset.sum_congr rfl fun u hu => by
              have h1 : u ≠ v := fun h => hvK (h ▸ hu)
              have h2 : u ≠ par := fun h => hpK (h ▸ hu)
              simp [d', h1, h2]
        rw [hsumK, hzero K hK]
      --WAIT: to guarantee `S.erase v` stays connected, delete `v` ONLY using the distance-maximizer parent property!
      -- Every vertex `w ∈ compS` with `w ≠ v` has a shortest path from `v₀` of length `≤ dist v`,
      -- and `v` can only appear as the LAST vertex of a shortest path — never strictly before the end!
      have hconn' : ∀ u ∈ S.erase v, ∀ w ∈ S.erase v, UndirReach G Finset.univ u w →
          Relation.ReflTransGen (fun x y => x ∈ S.erase v ∧ y ∈ S.erase v ∧ UndirAdj G Finset.univ x y) u w := by
        -- Prove any `u ∈ compS \ {v}` reaches `v₀` in `S.erase v`!
        let ReachEr : V → V → Prop :=
          Relation.ReflTransGen (fun x y => x ∈ S.erase v ∧ y ∈ S.erase v ∧ UndirAdj G Finset.univ x y)
        have hto_v0 : ∀ u ∈ compS, u ≠ v → ReachEr u v₀ := by
          intro u hu huv
          have hpl := hpath_ex u hu
          let du := @Nat.find _ (Classical.decPred _) hpl
          obtain ⟨l, hl, hh, hlt, hlS, hladj⟩ := @Nat.find_spec _ (Classical.decPred _) hpl
          have hdu_eq : dist u = du := by dsimp only [dist, du]; rw [dite_eq_left hu]
          have hno_v : ∀ i : ℕ, (hi : i < l.length) → l[i]'hi ≠ v := by
            intro i hi heq
            have hprefix_dist : dist v ≤ i := by
              dsimp only [dist]; rw [dite_eq_left hv_comp]
              refine @Nat.find_min' _ (Classical.decPred _) _ i ⟨l.take (i + 1),
                by simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length)],
                by rw [List.head?_take, ite_eq_right (by omega), hh],
                by rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
                       List.getLast_eq_getElem]; simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length), heq],
                fun z hz => hlS z (List.mem_of_mem_take hz),
                fun r hr => by
                  rw [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ l.length)] at hr
                  rw [List.getElem_take, List.getElem_take]; exact hladj r (by omega)⟩
            have hlt_len : i < du := by
              by_contra hge
              have heqi : i = l.length - 1 := by omega
              have hlast_eq : l[l.length - 1]'(by omega) = u := by
                have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
                have h1' : l.getLast? = some (l[l.length - 1]'(by omega)) := by
                  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
                rw [hlt] at h1'; exact Option.some.inj h1'.symm
              have heqi' : l[l.length - 1]'(by omega) = l[i]'hi := by congr 1; exact heqi.symm
              exact huv (hlast_eq.symm.trans (heqi'.trans heq))
            have := hv_max u hu; omega
          have hwalk : ∀ i : ℕ, (hi : i < l.length) → ReachEr (l[i]'hi) v₀ := by
            intro i; induction i with
            | zero =>
              intro hi
              have : l[0]'hi = v₀ := by
                have := List.head?_eq_getElem? (l := l); rw [List.getElem?_eq_getElem hi, hh] at this
                exact Option.some.inj this.symm
              rw [this]
            | succ i ih' =>
              intro hi
              exact (Relation.ReflTransGen.single
                ⟨Finset.mem_erase.mpr ⟨hno_v (i + 1) hi, hlS _ (List.getElem_mem hi)⟩,
                 Finset.mem_erase.mpr ⟨hno_v i (by omega), hlS _ (List.getElem_mem (by omega))⟩,
                 undirAdj_symm (hladj i hi)⟩).trans (ih' (by omega))
          have hlast_u : l[l.length - 1]'(by omega) = u := by
            have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
            have h1' : l.getLast? = some (l[l.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
            rw [hlt] at h1'; exact Option.some.inj h1'.symm
          exact hlast_u ▸ hwalk (l.length - 1) (by omega)
        -- If `u ∈ compS`, then `w ∈ compS` (since `UndirReach` in `S` stays in `compS`), so both reach `v₀`!
        -- Wait: what if `u, w ∉ compS`? Then ANY path in `S` between `u, w` NEVER hits `v ∈ compS`!
        intro u hu w hw hr
        have huS := Finset.mem_of_mem_erase hu; have hwS := Finset.mem_of_mem_erase hw
        have huv := Finset.ne_of_mem_erase hu; have hwv := Finset.ne_of_mem_erase hw
        have hsym_er : ∀ x y, ReachEr x y → ReachEr y x := fun x y hr' => by
          induction hr' with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hs ih' => exact (Relation.ReflTransGen.single ⟨hs.2.1, hs.1, undirAdj_symm hs.2.2⟩).trans ih'
        by_cases huc : u ∈ compS
        · have hwc : w ∈ compS :=
            Finset.mem_filter.mpr ⟨hwS, (Finset.mem_filter.mp huc).2.trans (hconnS u huS w hwS hr)⟩
          exact (hto_v0 u huc huv).trans (hsym_er w v₀ (hto_v0 w hwc hwv))
        · have hrs := hconnS u huS w hwS hr
          have hno_in_comp : ∀ x y, ReachS x y → x ∉ compS → y ∉ compS := fun x y h => by
            induction h with
            | refl => exact id
            | tail _ hs ih' =>
              intro hx hyc
              apply ih' hx
              exact Finset.mem_filter.mpr ⟨hs.1, (Finset.mem_filter.mp hyc).2.tail ⟨hs.2.1, hs.1, undirAdj_symm hs.2.2⟩⟩
          have hstay : ∀ x y, ReachS x y → x ∉ compS → ReachEr x y := fun x y h => by
            induction h with
            | refl => intro _; exact Relation.ReflTransGen.refl
            | @tail a b hab hs ih' =>
              intro hx
              have ha_nc := hno_in_comp x a hab hx
              have hb_nc := hno_in_comp x b (hab.tail hs) hx
              exact (ih' hx).tail ⟨Finset.mem_erase.mpr ⟨fun h => ha_nc (h ▸ hv_comp), hs.1⟩,
                Finset.mem_erase.mpr ⟨fun h => hb_nc (h ▸ hv_comp), hs.2.1⟩, hs.2.2⟩
          exact hstay u w hrs huc
      have hcard' : (S.erase v).card = m := by rw [Finset.card_erase_of_mem hvS, hS]; rfl
      obtain ⟨y', hy'⟩ := ih (S.erase v) d' hcard' hzero' (fun u hu => by
        by_cases huv : u = v; simp [d', huv]
        have hu_notS : u ∉ S := fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)
        have hup : u ≠ par := fun h => hu_notS (h ▸ hparS)
        simp [d', huv, hup, hout u hu_notS]) hconn'
      refine ⟨fun a => y' a + (if a = e then ye else 0), fun u => ?_⟩
      rw [div_add, hy' u, hdiv_e u]
      dsimp only [d']
      by_cases hu1 : u = v
      · subst hu1; simp
      · by_cases hu2 : u = par
        · subst hu2; simp [hu1]
        · simp [hu1, hu2]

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

/-- An arc `a` is a bridge of `G` if deleting `a` disconnects its endpoints. -/
def IsBridge [Fintype A] [DecidableEq A] (G : MultiDigraph V A) (a : A) : Prop :=
  ¬ UndirReach G (Finset.univ.erase a) (G.src a) (G.tgt a)

/-- The set of connected components of `G` that contain at least one bridge. -/
noncomputable def bridgeComps [Fintype A] [DecidableEq A] (G : MultiDigraph V A) :
    Finset (Finset V) :=
  (undirComps G Finset.univ).filter fun K =>
    ∃ a : A, IsBridge G a ∧ G.src a ∈ K

omit [Fintype V] [DecidableEq V] in
/-- Helper: every non-bridge arc lies in a simple undirected cycle of length `≥ 2`. -/
private lemma exists_simple_cycle_through_nonBridge [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (a₀ : A) (hnb : ¬ IsBridge G a₀) :
    ∃ (L : ℕ) (_ : 2 ≤ L) (c : Fin L → V) (e : Fin L → A),
      Function.Injective c ∧ Function.Injective e ∧
      ∀ r : Fin L,
        let nxt : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        (G.src (e r) = c r ∧ G.tgt (e r) = c nxt) ∨
        (G.src (e r) = c nxt ∧ G.tgt (e r) = c r) := by
  have hr : UndirReach G (Finset.univ.erase a₀) (G.src a₀) (G.tgt a₀) := not_not.mp hnb
  have hPex : ∃ len : ℕ, ∃ (vs : List V) (es : List A),
      vs.length = len + 1 ∧ es.length = len ∧
      vs.head? = some (G.src a₀) ∧ vs.getLast? = some (G.tgt a₀) ∧
      (∀ e ∈ es, e ≠ a₀) ∧
      ∀ (i : ℕ) (hi : i < es.length) (hv : i + 1 < vs.length),
        (G.src (es[i]'hi) = vs[i]'(by omega) ∧ G.tgt (es[i]'hi) = vs[i + 1]'hv) ∨
        (G.src (es[i]'hi) = vs[i + 1]'hv ∧ G.tgt (es[i]'hi) = vs[i]'(by omega)) := by
    suffices h : ∀ v : V, UndirReach G (Finset.univ.erase a₀) (G.src a₀) v →
        ∃ (len : ℕ) (vs : List V) (es : List A),
          vs.length = len + 1 ∧ es.length = len ∧
          vs.head? = some (G.src a₀) ∧ vs.getLast? = some v ∧
          (∀ e ∈ es, e ≠ a₀) ∧
          ∀ (i : ℕ) (hi : i < es.length) (hv : i + 1 < vs.length),
            (G.src (es[i]'hi) = vs[i]'(by omega) ∧ G.tgt (es[i]'hi) = vs[i + 1]'hv) ∨
            (G.src (es[i]'hi) = vs[i + 1]'hv ∧ G.tgt (es[i]'hi) = vs[i]'(by omega)) from
      h (G.tgt a₀) hr
    intro v hv
    induction hv with
    | refl => exact ⟨0, [G.src a₀], [], rfl, rfl, rfl, rfl, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @tail x y _ hstep ih =>
      rcases hstep with ⟨b, hb, hdir⟩
      obtain ⟨len, vs, es, hvl, hel, hvh, hvlst, hne, hadj⟩ := ih
      refine ⟨len + 1, vs ++ [y], es ++ [b], by simp [hvl], by simp [hel],
        by rw [List.head?_append_of_ne_nil vs (List.ne_nil_of_length_pos (by omega)), hvh],
        by simp, fun e he => by
          rcases List.mem_append.mp he with h | h
          · exact hne e h
          · simp at h; rw [h]; exact (Finset.mem_erase.mp hb).1,
        fun i hi hv => by
          by_cases hlt : i < len
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
                List.getElem_append_left (by omega)]
            exact hadj i (by omega) (by omega)
          · have hi_eq : i = len := by simp [hel] at hi; omega
            have hne_v : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
            have hlst : vs.getLast? = some (vs[vs.length - 1]'(by omega)) := by
              rw [List.getLast?_eq_some_getLast hne_v, List.getLast_eq_getElem]
            rw [hvlst] at hlst
            have hvx : vs[len]'(by omega) = x := by
              have := Option.some.inj hlst.symm; simpa [hvl] using this
            subst hi_eq
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
                List.getElem_append_right (by omega)]
            simp only [hel, hvl, Nat.sub_self, List.getElem_singleton, hvx]
            exact hdir⟩
  let len := @Nat.find _ (Classical.decPred _) hPex
  obtain ⟨vs, es, hvl, hel, hvh, hvlst, hne, hadj⟩ := @Nat.find_spec _ (Classical.decPred _) hPex
  have hlen_pos : 0 < len := by
    by_contra h0; push Not at h0
    have hl0 : len = 0 := Nat.eq_zero_of_le_zero h0
    have hvl1 : vs.length = 1 := by omega
    cases vs with
    | nil => simp at hvl1
    | cons x xs => cases xs with
      | nil => simp at hvh hvlst; exact G.loopless a₀ (hvh.symm.trans hvlst)
      | cons _ _ => simp at hvl1
  have hnodup : ∀ i j : ℕ, (hi : i < vs.length) → (hj : j < vs.length) → vs[i]'hi = vs[j]'hj → i = j := by
    intro i j hi hj heq
    by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne_ij) (by omega)
    let vs' := vs.take (i + 1) ++ vs.drop (j + 1)
    let es' := es.take i ++ es.drop j
    have hv'_len : vs'.length = (len - (j - i)) + 1 := by
      simp [vs', List.length_take, List.length_drop, Nat.min_eq_left (by omega : i + 1 ≤ vs.length)]; omega
    have he'_len : es'.length = len - (j - i) := by
      simp [es', List.length_take, List.length_drop, Nat.min_eq_left (by omega : i ≤ es.length)]; omega
    have hv'_h : vs'.head? = some (G.src a₀) := by
      rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
          List.head?_take, ite_eq_right (by omega), hvh]
    have hv'_l : vs'.getLast? = some (G.tgt a₀) := by
      by_cases hlast : j + 1 = vs.length
      · have hd : vs.drop (j + 1) = [] := by simp [List.drop_eq_nil_iff]; omega
        rw [show vs' = vs.take (i + 1) from by simp [vs', hd]]
        rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by simp [List.length_take]; omega)),
            List.getLast_eq_getElem]
        have h1 : vs.getLast? = some (vs[j]'hj) := by
          rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
          have : vs.length - 1 = j := by omega
          simp [this]
        rw [hvlst] at h1
        have hmin : (vs.take (i + 1)).length = i + 1 := by
          simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ vs.length)]
        have hjt : vs[j]'hj = G.tgt a₀ := Option.some.inj h1.symm
        have hval : (vs.take (i + 1))[(vs.take (i + 1)).length - 1]'(by rw [hmin]; omega) = G.tgt a₀ := by
          rw [List.getElem_take]; convert heq.trans hjt using 2; omega
        rw [hval]
      · have hd_ne : vs.drop (j + 1) ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
        rw [List.getLast?_append_of_ne_nil _ hd_ne, List.getLast?_drop, ite_eq_right (by omega), hvlst]
    have he'_ne : ∀ e ∈ es', e ≠ a₀ := fun e he => by
      rcases List.mem_append.mp he with h | h
      · exact hne e (List.mem_of_mem_take h)
      · exact hne e (List.mem_of_mem_drop h)
    have hlt_len : len - (j - i) < len := by omega
    refine @Nat.find_min _ (Classical.decPred _) hPex (len - (j - i)) hlt_len
      ⟨vs', es', hv'_len, he'_len, hv'_h, hv'_l, he'_ne, fun r hr hv => ?_⟩
    have htl_v : (vs.take (i + 1)).length = i + 1 := by
      simp [List.length_take, Nat.min_eq_left (by omega : i + 1 ≤ vs.length)]
    have htl_e : (es.take i).length = i := by
      simp [List.length_take, Nat.min_eq_left (by omega : i ≤ es.length)]
    by_cases h1 : r < i
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_left (by omega), List.getElem_take, List.getElem_take, List.getElem_take]
      exact hadj r (by omega) (by omega)
    · by_cases h2 : r = i
      · subst h2
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega),
            List.getElem_append_right (by omega), List.getElem_drop, List.getElem_take, List.getElem_drop]
        simpa [htl_e, htl_v, heq] using hadj j (by omega) (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_append_right (by omega), List.getElem_drop, List.getElem_drop, List.getElem_drop]
        have h := hadj (j + (r - i)) (by omega) (by omega)
        have e0 : j + (r - (i)) = j + (r - i) := rfl
        have e1 : j + 1 + (r - (es.take i).length) - 1 = j + (r - i) := by rw [htl_e]; omega
        have e2 : j + 1 + (r + 1 - (vs.take (i + 1)).length) = j + (r - i) + 1 := by rw [htl_v]; omega
        have e1' : j + (r - (es.take i).length) = j + (r - i) := by rw [htl_e]
        have e2' : j + 1 + (r - (vs.take (i + 1)).length) = j + (r - i) := by rw [htl_v]; omega
        simp only [e1', e2', e2]; exact h
  let L : ℕ := len + 1
  let c : Fin L → V := fun r => vs[r.1]'(by have := r.isLt; omega)
  let e : Fin L → A := fun r => if hr' : r.1 < len then es[r.1]'(by omega) else a₀
  have hc_inj : Function.Injective c := fun r₁ r₂ h =>
    Fin.ext (hnodup r₁.1 r₂.1 (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h)
  have he_inj : Function.Injective e := by
    intro r₁ r₂ h
    by_cases h1 : r₁.1 < len <;> by_cases h2 : r₂.1 < len
    · simp only [e, h1, h2, dite_true] at h
      -- Two distinct edges in a simple path cannot coincide (their vertex pairs share at most 1 vertex!).
      have ha1 := hadj r₁.1 (by omega) (by omega)
      have ha2 := hadj r₂.1 (by omega) (by omega)
      rw [← h] at ha2
      rcases ha1 with ⟨s1, t1⟩ | ⟨s1, t1⟩ <;> rcases ha2 with ⟨s2, t2⟩ | ⟨s2, t2⟩
      · exact Fin.ext (hnodup r₁.1 r₂.1 (by omega) (by omega) (s1.symm.trans s2))
      · have p1 := hnodup r₁.1 (r₂.1 + 1) (by omega) (by omega) (s1.symm.trans s2)
        have p2 := hnodup (r₁.1 + 1) r₂.1 (by omega) (by omega) (t1.symm.trans t2); omega
      · have p1 := hnodup (r₁.1 + 1) r₂.1 (by omega) (by omega) (s1.symm.trans s2)
        have p2 := hnodup r₁.1 (r₂.1 + 1) (by omega) (by omega) (t1.symm.trans t2); omega
      · exact Fin.ext (hnodup (r₁.1 + 1) (r₂.1 + 1) (by omega) (by omega) (s1.symm.trans s2) |> fun q => by omega)
    · simp only [e, h1, h2, dite_true, dite_false] at h
      exact absurd h (hne _ (List.getElem_mem _))
    · simp only [e, h1, h2, dite_true, dite_false] at h
      exact absurd h.symm (hne _ (List.getElem_mem _))
    · exact Fin.ext (by have := r₁.isLt; have := r₂.isLt; omega)
  refine ⟨L, by omega, c, e, hc_inj, he_inj, fun r => ?_⟩
  by_cases h1 : r.1 < len
  · have hmod : (r.1 + 1) % L = r.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [e, c, h1, hmod] using hadj r.1 (by omega) (by omega)
  · have hr_eq : r.1 = len := by have := r.isLt; omega
    have hmod : (r.1 + 1) % L = 0 := by rw [show r.1 + 1 = L by omega, Nat.mod_self]
    have h0 : vs[0]'(by omega) = G.src a₀ := by
      have := List.head?_eq_getElem? (l := vs); rw [List.getElem?_eq_getElem (by omega), hvh] at this
      exact Option.some.inj this.symm
    have hl : vs[len]'(by omega) = G.tgt a₀ := by
      have hne_v : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
      have h1' : vs.getLast? = some (vs[vs.length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast hne_v, List.getLast_eq_getElem]
      rw [hvlst] at h1'
      have := Option.some.inj h1'.symm
      convert this using 2; omega
    exact Or.inr (by
      have he' : e r = a₀ := by simp [e, h1]
      rw [he']
      exact ⟨by dsimp only [c]; simp only [hmod]; exact h0.symm,
             by dsimp only [c]; rw [← hl]; simp only [hr_eq]⟩)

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
    · -- Base case: every arc is a bridge, so every component with an odd-degree vertex contains a bridge!
      refine strong_crossing_orientation_le_two_odd G 𝒞 h𝒞 hprop hcut2 ?_
      refine (Finset.card_le_card fun K hK => ?_).trans hbc2
      rcases Finset.mem_filter.mp hK with ⟨hKcomp, v, hvK, hodd⟩
      have hinc : ∃ a : A, G.src a = v ∨ G.tgt a = v := by
        by_contra hnone; push Not at hnone
        have ho : outArcs G {v} = ∅ := by rw [outArcs_singleton]; exact Finset.filter_eq_empty_iff.mpr fun a _ => (hnone a).1
        have hi : inArcs G {v} = ∅ := by rw [inArcs_singleton]; exact Finset.filter_eq_empty_iff.mpr fun a _ => (hnone a).2
        simp [div, ho, hi] at hodd
      obtain ⟨a, ha⟩ := hinc
      have hsK : G.src a ∈ K := by
        rcases Finset.mem_image.mp hKcomp with ⟨r, _, rfl⟩
        rcases ha with hs | ht
        · exact hs ▸ hvK
        · exact mem_undirComp.mpr ((mem_undirComp.mp (ht ▸ hvK)).trans
            (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, Or.inr ⟨rfl, rfl⟩⟩))
      exact Finset.mem_filter.mpr ⟨hKcomp, a, hforest a, hsK⟩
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
          simp only [undirCut, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union,
            mem_outArcs, mem_inArcs, expand, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨a', _⟩, h, rfl⟩; exact h
          · intro h
            have hna : ¬ (G.src a ∈ S ∧ G.tgt a ∈ S) := by
              rintro ⟨hs, ht⟩; simp only [proj, hs, ht, dite_true] at h; tauto
            exact ⟨⟨a, hna⟩, h, rfl⟩
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
        exact hcut2 _ (Finset.mem_filter.mp hX).2
      -- Contraction cannot increase the number of bridge-containing components!
      have hreach_proj : ∀ (T : Finset A) (u v : V), UndirReach G T u v →
          UndirReach G' (Finset.univ.filter fun a' : A' => a'.1 ∈ T) (proj u) (proj v) := by
        intro T u v hr
        induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y _ hs ih' =>
          rcases hs with ⟨a, haT, hdir⟩
          by_cases hboth : G.src a ∈ S ∧ G.tgt a ∈ S
          · have hxy : proj x = proj y := by
              rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hxS : x ∈ S := h1 ▸ hboth.1; have hyS : y ∈ S := h2 ▸ hboth.2; simp [proj, hxS, hyS]
              · have hxS : x ∈ S := h2 ▸ hboth.2; have hyS : y ∈ S := h1 ▸ hboth.1; simp [proj, hxS, hyS]
            exact hxy ▸ ih'
          · exact ih'.tail ⟨⟨a, hboth⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haT⟩,
              hdir.imp (fun ⟨h1, h2⟩ => ⟨congrArg proj h1, congrArg proj h2⟩)
                       (fun ⟨h1, h2⟩ => ⟨congrArg proj h1, congrArg proj h2⟩)⟩
      have hbc2' : (bridgeComps G').card ≤ 2 := by
        let liftComp : Finset V' → Finset V := fun K' =>
          if h : ∃ a' : A', IsBridge G' a' ∧ G'.src a' ∈ K' then
            undirComp G Finset.univ (G.src h.choose.1)
          else ∅
        have hmaps : ∀ K' ∈ bridgeComps G', liftComp K' ∈ bridgeComps G := fun K' hK' => by
          have hex : ∃ a' : A', IsBridge G' a' ∧ G'.src a' ∈ K' := (Finset.mem_filter.mp hK').2
          dsimp only [liftComp]; rw [dite_eq_left hex]
          have ha' := hex.choose_spec.1
          have hb : IsBridge G hex.choose.1 := fun hr => ha' (by
            have h1 := hreach_proj (Finset.univ.erase hex.choose.1) _ _ hr
            have hsub : (Finset.univ.filter fun a'' : A' => a''.1 ∈ Finset.univ.erase hex.choose.1) ⊆
                Finset.univ.erase hex.choose := fun a'' ha'' =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp ha'').2).1 (congrArg Subtype.val h),
                Finset.mem_univ _⟩
            exact undirReach_mono hsub h1)
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            hex.choose.1, hb, self_mem_undirComp G _ _⟩
        have hinj : Set.InjOn liftComp (bridgeComps G' : Set (Finset V')) := fun K₁ hK₁ K₂ hK₂ heq => by
          have h1c := (Finset.mem_filter.mp hK₁).1; have h1e := (Finset.mem_filter.mp hK₁).2
          have h2c := (Finset.mem_filter.mp hK₂).1; have h2e := (Finset.mem_filter.mp hK₂).2
          dsimp only [liftComp] at heq; rw [dite_eq_left h1e, dite_eq_left h2e] at heq
          have hr : UndirReach G Finset.univ (G.src h1e.choose.1) (G.src h2e.choose.1) :=
            undirComp_eq_iff_reach.mp heq
          have hr' : UndirReach G' Finset.univ (G'.src h1e.choose) (G'.src h2e.choose) :=
            undirReach_mono (Finset.subset_univ _) (hreach_proj Finset.univ _ _ hr)
          rcases Finset.mem_image.mp h1c with ⟨r₁, _, rfl⟩
          rcases Finset.mem_image.mp h2c with ⟨r₂, _, rfl⟩
          exact undirComp_eq_of_reach ((mem_undirComp.mp h1e.choose_spec.2).trans
            (hr'.trans (undirReach_symm (mem_undirComp.mp h2e.choose_spec.2))))
        calc (bridgeComps G').card
            = ((bridgeComps G').image liftComp).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (bridgeComps G).card := Finset.card_le_card fun K hK => by
              rcases Finset.mem_image.mp hK with ⟨K', hK', rfl⟩; exact hmaps K' hK'
          _ ≤ 2 := hbc2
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
      ext a; simp only [undirCut, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union,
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
        ext p; simp only [undirCut, Finset.mem_union, mem_outArcs, mem_inArcs, Finset.mem_filter, Finset.mem_univ, true_and]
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
  -- Positive parallel copies have the exact same bridge components as `Gsup`!
  have hbc_eq : (bridgeComps G).card ≤ 2 := by
    have hreach_iff : ∀ (T : Finset A_res) (u v : V),
        UndirReach G T u v ↔ UndirReach Gsup (T.image Sigma.fst) u v := fun T u v => by
      constructor <;> intro hr
      · induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih => rcases hs with ⟨p, hp, hd⟩; exact ih.tail ⟨p.1, Finset.mem_image_of_mem _ hp, hd⟩
      · induction hr with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hs ih =>
          rcases hs with ⟨a, ha, hd⟩; rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          exact ih.tail ⟨p, hp, hd⟩
    have hbr_imp : ∀ p : A_res, IsBridge G p → IsBridge Gsup p.1 := fun p hbp hr => by
      apply hbp
      have hsub : (Finset.univ.erase p).image Sigma.fst ⊇ Finset.univ.erase p.1 := fun a ha => by
        have hne : a ≠ p.1 := (Finset.mem_erase.mp ha).1
        exact Finset.mem_image.mpr ⟨⟨a, ⟨0, a.2⟩⟩, Finset.mem_erase.mpr ⟨fun h => hne (congrArg Sigma.fst h), Finset.mem_univ _⟩, rfl⟩
      exact (hreach_iff _ _ _).mpr (undirReach_mono hsub hr)
    have hcomp_eq : ∀ u : V, undirComp G Finset.univ u = undirComp Gsup Finset.univ u := fun u => by
      ext v; simp only [mem_undirComp, hreach_iff]
      have himg : Finset.univ.image (Sigma.fst : A_res → {a : A // 0 < w a - f₁ a}) = Finset.univ := by
        ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨a, ⟨0, a.2⟩⟩, rfl⟩
      rw [himg]
    have hsub : bridgeComps G ⊆ bridgeComps Gsup := fun K hK => by
      rcases Finset.mem_filter.mp hK with ⟨hKc, p, hp, hps⟩
      rcases Finset.mem_image.mp hKc with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨by rw [hcomp_eq r]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r),
        p.1, hbr_imp p hp, hcomp_eq r ▸ hps⟩
    exact (Finset.card_le_card hsub).trans hbc2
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

/-! ## Section 5: Helium B3 Theorem 1 — Universal Rank-2 Matroid Gluing -/

section Rank2Gluing

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- Restriction of a finite matroid `M` to a subset `F : Finset E`. -/
def matroidRestrict (M : FinMatroid E) (F : Finset E) : FinMatroid {e : E // e ∈ F} where
  Indep I := M.Indep (I.image Subtype.val)
  indep_empty := by simpa using M.indep_empty
  indep_subset hIJ hJ := M.indep_subset (Finset.image_subset_image hIJ) hJ
  indep_aug := fun {I J} hI hJ hlt => by
    have hlt' : (I.image Subtype.val).card < (J.image Subtype.val).card := by
      rwa [Finset.card_image_of_injective _ Subtype.val_injective,
           Finset.card_image_of_injective _ Subtype.val_injective]
    obtain ⟨x, hx, hind⟩ := M.indep_aug hI hJ hlt'
    rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hxI⟩
    rcases Finset.mem_image.mp hxJ with ⟨e, heJ, rfl⟩
    refine ⟨e, Finset.mem_sdiff.mpr ⟨heJ, fun heI => hxI (Finset.mem_image_of_mem _ heI)⟩, ?_⟩
    simpa [Finset.image_insert] using hind

/-- Contraction of a finite matroid `M` by a subset `F : Finset E`. -/
noncomputable def matroidContract (M : FinMatroid E) (F : Finset E) : FinMatroid {e : E // e ∉ F} :=
  let BF := (M.exists_basis F).choose
  let hBF : M.IsBasis BF F := (M.exists_basis F).choose_spec
  { Indep := fun I => M.Indep (I.image Subtype.val ∪ BF)
    indep_empty := by simpa using hBF.2.1
    indep_subset := fun hIJ hJ =>
      M.indep_subset (Finset.union_subset_union_left (Finset.image_subset_image hIJ)) hJ
    indep_aug := fun {I J} hI hJ hlt => by
      have hdI : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
      have hdJ : Disjoint (J.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
      have hlt' : (I.image Subtype.val ∪ BF).card < (J.image Subtype.val ∪ BF).card := by
        rw [Finset.card_union_of_disjoint hdI, Finset.card_union_of_disjoint hdJ,
            Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injective _ Subtype.val_injective]
        omega
      obtain ⟨x, hx, hind⟩ := M.indep_aug hI hJ hlt'
      rcases Finset.mem_sdiff.mp hx with ⟨hxJ, hxI⟩
      have hxnotBF : x ∉ BF := fun h => hxI (Finset.mem_union_right _ h)
      rcases Finset.mem_union.mp hxJ with hxJi | hxBF
      · rcases Finset.mem_image.mp hxJi with ⟨e, heJ, rfl⟩
        refine ⟨e, Finset.mem_sdiff.mpr ⟨heJ, fun heI => hxI (Finset.mem_union_left _ (Finset.mem_image_of_mem _ heI))⟩, ?_⟩
        simpa [Finset.image_insert, Finset.insert_union] using hind
      · exact absurd hxBF hxnotBF }

lemma matroidRestrict_rank (M : FinMatroid E) (F : Finset E) (S : Finset {e : E // e ∈ F}) :
    (matroidRestrict M F).rank S = M.rank (S.image Subtype.val) := by
  apply le_antisymm
  · refine (matroidRestrict M F).rank_le_of_forall fun I hIS hI => ?_
    calc I.card = (I.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank (S.image Subtype.val) := M.card_le_rank (Finset.image_subset_image hIS) hI
  · obtain ⟨B, hBS, hBind, hBcard⟩ := M.exists_indep_card_eq_rank (S.image Subtype.val)
    let B' : Finset {e : E // e ∈ F} := S.filter fun e => e.1 ∈ B
    have himg : B'.image Subtype.val = B := by
      ext x; simp only [B', Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨_, heB⟩, rfl⟩; exact heB
      · intro hxB; rcases Finset.mem_image.mp (hBS hxB) with ⟨e, heS, rfl⟩; exact ⟨e, ⟨heS, hxB⟩, rfl⟩
    calc M.rank (S.image Subtype.val) = B.card := hBcard.symm
      _ = B'.card := by rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
      _ ≤ (matroidRestrict M F).rank S := (matroidRestrict M F).card_le_rank (Finset.filter_subset _ _) (by change M.Indep (B'.image Subtype.val); rw [himg]; exact hBind)

lemma matroidContract_rank (M : FinMatroid E) (F : Finset E) (S : Finset {e : E // e ∉ F}) :
    (matroidContract M F).rank S = M.rank (S.image Subtype.val ∪ F) - M.rank F := by
  let BF := (M.exists_basis F).choose
  have hBF : M.IsBasis BF F := (M.exists_basis F).choose_spec
  have hBFc : BF.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF.1 hBF.2.1).mp hBF
  apply le_antisymm
  · refine (matroidContract M F).rank_le_of_forall fun I hIS hI => ?_
    have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
    have hle := M.card_le_rank (Finset.union_subset_union (Finset.image_subset_image hIS) hBF.1) hI
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective, hBFc] at hle
    omega
  · obtain ⟨B, hsub, hBbas⟩ := M.exists_basis_superset (hBF.1.trans Finset.subset_union_right) hBF.2.1
    have hBcard : B.card = M.rank (S.image Subtype.val ∪ F) := (M.isBasis_iff_card_eq_rank hBbas.1 hBbas.2.1).mp hBbas
    let I : Finset {e : E // e ∉ F} := S.filter fun e => e.1 ∈ B
    have hEq : I.image Subtype.val ∪ BF = B := by
      apply Finset.Subset.antisymm
      · refine Finset.union_subset (fun x hx => ?_) hsub
        rcases Finset.mem_image.mp hx with ⟨e, heI, rfl⟩; exact (Finset.mem_filter.mp heI).2
      · intro x hxB
        by_cases hxF : x ∈ F
        · refine Finset.mem_union_right _ ?_
          by_contra hxBF
          have hind : M.Indep (insert x BF) := M.indep_subset (Finset.insert_subset_iff.mpr ⟨hxB, hsub⟩) hBbas.2.1
          exact hxBF (hBF.2.2 (insert x BF) (Finset.subset_insert _ _) (Finset.insert_subset_iff.mpr ⟨hxF, hBF.1⟩) hind ▸ Finset.mem_insert_self _ _)
        · rcases Finset.mem_union.mp (hBbas.1 hxB) with hSi | hF
          · rcases Finset.mem_image.mp hSi with ⟨e, heS, rfl⟩
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heS, hxB⟩, rfl⟩)
          · exact absurd hF hxF
    have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
    have hIcard : I.card = M.rank (S.image Subtype.val ∪ F) - M.rank F := by
      have : (I.image Subtype.val ∪ BF).card = B.card := congrArg Finset.card hEq
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective, hBFc, hBcard] at this
      omega
    rw [← hIcard]
    exact (matroidContract M F).card_le_rank (Finset.filter_subset _ _) (by change M.Indep (I.image Subtype.val ∪ BF); rw [hEq]; exact hBbas.2.1)

/-- Independence in `matroidContract M F` is independent of the chosen basis of `F`! -/
lemma matroidContract_indep_of_isBasis (M : FinMatroid E) (F : Finset E)
    {BF : Finset E} (hBF : M.IsBasis BF F) {I : Finset {e : E // e ∉ F}}
    (hI : (matroidContract M F).Indep I) :
    M.Indep (I.image Subtype.val ∪ BF) := by
  let BF₀ := (M.exists_basis F).choose
  have hBF₀ : M.IsBasis BF₀ F := (M.exists_basis F).choose_spec
  have hBFc : BF.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF.1 hBF.2.1).mp hBF
  have hBF₀c : BF₀.card = M.rank F := (M.isBasis_iff_card_eq_rank hBF₀.1 hBF₀.2.1).mp hBF₀
  have hcl : M.closure BF = M.closure BF₀ := by
    have h1 : M.closure BF = M.closure F := M.closure_eq_of_indep_subset_closure hBF.2.1
      (hBF.1.trans (M.subset_closure F)) hBFc
    have h2 : M.closure BF₀ = M.closure F := M.closure_eq_of_indep_subset_closure hBF₀.2.1
      (hBF₀.1.trans (M.subset_closure F)) hBF₀c
    exact h1.trans h2.symm
  have hd : Disjoint (I.image Subtype.val) BF := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF.1 h2)
  have hd0 : Disjoint (I.image Subtype.val) BF₀ := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e, _, rfl⟩; exact e.2 (hBF₀.1 h2)
  -- `rank(I ∪ BF) = rank(I ∪ BF₀) = |I| + |BF₀| = |I| + |BF|`!
  have hcl_u : M.rank (I.image Subtype.val ∪ BF) = M.rank (I.image Subtype.val ∪ BF₀) := by
    have hsub1 : I.image Subtype.val ∪ BF₀ ⊆ M.closure (I.image Subtype.val ∪ BF) := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact M.subset_closure _ (Finset.mem_union_left _ h)
      · exact M.closure_mono Finset.subset_union_right (hcl.symm ▸ M.subset_closure BF₀ h)
    have hsub2 : I.image Subtype.val ∪ BF ⊆ M.closure (I.image Subtype.val ∪ BF₀) := fun x hx => by
      rcases Finset.mem_union.mp hx with h | h
      · exact M.subset_closure _ (Finset.mem_union_left _ h)
      · exact M.closure_mono Finset.subset_union_right (hcl ▸ M.subset_closure BF h)
    exact le_antisymm ((M.rank_mono hsub2).trans (by rw [M.rank_closure]))
                      ((M.rank_mono hsub1).trans (by rw [M.rank_closure]))
  rw [← M.rank_eq_card_iff_indep, hcl_u, M.rank_eq_card_iff_indep.mpr hI,
      Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd, hBF₀c, hBFc]

/-- Bases of `matroidRestrict M F` and `matroidContract M F` combine freely into bases of `M`. -/
theorem matroid_combine_bases (M : FinMatroid E) (F : Finset E)
    {B₁ : Finset {e : E // e ∈ F}} {B₂ : Finset {e : E // e ∉ F}}
    (h₁ : (matroidRestrict M F).IsBasis B₁ Finset.univ)
    (h₂ : (matroidContract M F).IsBasis B₂ Finset.univ) :
    M.IsBasis (B₁.image Subtype.val ∪ B₂.image Subtype.val) Finset.univ := by
  have huniv1 : (Finset.univ : Finset {e : E // e ∈ F}).image Subtype.val = F := by
    ext x; simp
  have huniv2 : (Finset.univ : Finset {e : E // e ∉ F}).image Subtype.val ∪ F = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases h : x ∈ F; exact Or.inr h; exact Or.inl ⟨⟨x, h⟩, rfl⟩
  have hB₁_F : M.IsBasis (B₁.image Subtype.val) F := by
    have hcard : B₁.card = M.rank F := by
      have := ((matroidRestrict M F).isBasis_iff_card_eq_rank h₁.1 h₁.2.1).mp h₁
      rwa [matroidRestrict_rank, huniv1] at this
    exact (M.isBasis_iff_card_eq_rank
      (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) h₁.2.1).mpr
      ((Finset.card_image_of_injective _ Subtype.val_injective).trans hcard)
  have hind : M.Indep (B₁.image Subtype.val ∪ B₂.image Subtype.val) := by
    rw [Finset.union_comm]; exact matroidContract_indep_of_isBasis M F hB₁_F h₂.2.1
  have hB₂_card : B₂.card = M.rank Finset.univ - M.rank F := by
    have := ((matroidContract M F).isBasis_iff_card_eq_rank h₂.1 h₂.2.1).mp h₂
    rwa [matroidContract_rank, huniv2] at this
  have hd : Disjoint (B₁.image Subtype.val) (B₂.image Subtype.val) := Finset.disjoint_left.mpr fun x h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨e1, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨e2, _, heq⟩
    exact e2.2 (heq ▸ e1.2)
  have hcard : (B₁.image Subtype.val ∪ B₂.image Subtype.val).card = M.rank Finset.univ := by
    have hB1c : B₁.card = M.rank F := by
      have h := (M.isBasis_iff_card_eq_rank hB₁_F.1 hB₁_F.2.1).mp hB₁_F
      rwa [Finset.card_image_of_injective _ Subtype.val_injective] at h
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ Subtype.val_injective, hB1c, hB₂_card]
    have := M.rank_mono (Finset.subset_univ F); omega
  exact (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hind).mpr hcard

/-- A perfect pairing of a type `α`: a fixed-point-free involution `mate : α → α`. -/
structure PerfectPairing (α : Type*) where
  /-- Partner map. -/
  mate : α → α
  /-- Involution property. -/
  invol : ∀ x : α, mate (mate x) = x
  /-- No fixed points. -/
  ne_self : ∀ x : α, mate x ≠ x

/-- A finite matroid `M` on `2r` elements is **good** (Astra #117 / Helium B3) if every perfect
pairing of its ground set splits into two disjoint bases. -/
def IsGoodMatroid {α : Type*} [Fintype α] [DecidableEq α] (M : FinMatroid α) : Prop :=
  Fintype.card α = 2 * M.rank Finset.univ ∧
  ∀ P : PerfectPairing α,
    ∃ B₀ B₁ : Finset α,
      M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ ∧
      ∀ x : α, x ∈ B₀ ↔ P.mate x ∈ B₁

/-- In a rank-2 matroid on 4 elements partitioning into two bases, there exists a pairing `Q` of
the 4 elements such that every transversal of `Q` is a basis. -/
private lemma rank2_four_exists_good_pairing {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (_hcard : Fintype.card α = 4) (hrank : M.rank Finset.univ = 2)
    (A₀ A₁ : Finset α) (hA₀ : M.IsBasis A₀ Finset.univ) (hA₁ : M.IsBasis A₁ Finset.univ)
    (hdisj : Disjoint A₀ A₁) (hunion : A₀ ∪ A₁ = Finset.univ) :
    ∃ q : PerfectPairing α,
      ∀ T : Finset α, T.card = 2 → (∀ x : α, x ∈ T ↔ q.mate x ∉ T) → M.IsBasis T Finset.univ := by
  have hc0 : A₀.card = 2 := ((M.isBasis_iff_card_eq_rank hA₀.1 hA₀.2.1).mp hA₀).trans hrank
  have hc1 : A₁.card = 2 := ((M.isBasis_iff_card_eq_rank hA₁.1 hA₁.2.1).mp hA₁).trans hrank
  obtain ⟨a, b, hab, hA0eq⟩ := Finset.card_eq_two.mp hc0
  obtain ⟨c, d, hcd, hA1eq⟩ := Finset.card_eq_two.mp hc1
  have hac : a ≠ c := fun h =>
    Finset.disjoint_left.mp hdisj
      (show a ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_self a {b})
      (show a ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_self c {d})
  have had : a ≠ d := fun h =>
    Finset.disjoint_left.mp hdisj
      (show a ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_self a {b})
      (show a ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hbc : b ≠ c := fun h =>
    Finset.disjoint_left.mp hdisj
      (show b ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (show b ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_self c {d})
  have hbd : b ≠ d := fun h =>
    Finset.disjoint_left.mp hdisj
      (show b ∈ A₀ by rw [hA0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      (show b ∈ A₁ by rw [hA1eq, h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have hcov : ∀ x : α, x = a ∨ x = b ∨ x = c ∨ x = d := fun x => by
    have : x ∈ A₀ ∪ A₁ := hunion ▸ Finset.mem_univ x
    rw [hA0eq, hA1eq] at this; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this; tauto
  have hpair_bas : ∀ u v : α, u ≠ v → M.Indep {u, v} → M.IsBasis {u, v} Finset.univ := fun u v huv hi =>
    (M.isBasis_iff_card_eq_rank (Finset.subset_univ _) hi).mpr (by rw [Finset.card_pair huv, hrank])
  have hmk_pairing : ∀ (x y z w : α), x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (∀ t : α, t = x ∨ t = y ∨ t = z ∨ t = w) →
      M.Indep {x, z} → M.Indep {x, w} → M.Indep {y, z} → M.Indep {y, w} →
      ∃ q : PerfectPairing α,
        ∀ T : Finset α, T.card = 2 → (∀ t : α, t ∈ T ↔ q.mate t ∉ T) → M.IsBasis T Finset.univ := by
    intro x y z w hxy hxz hxw hyz hyw hzw hcv hxzI hxwI hyzI hywI
    let m : α → α := fun t => if t = x then y else if t = y then x else if t = z then w else z
    let q : PerfectPairing α :=
      { mate := m
        invol := fun t => by rcases hcv t with rfl | rfl | rfl | rfl <;> simp [m, hxy.symm, hxz.symm, hxw.symm, hyz.symm, hyw.symm, hzw.symm]
        ne_self := fun t => by rcases hcv t with rfl | rfl | rfl | rfl <;> simp [m, hxy, hxy.symm, hxz.symm, hxw.symm, hyz.symm, hyw.symm, hzw, hzw.symm] }
    refine ⟨q, fun T _ hT => ?_⟩
    by_cases hxT : x ∈ T
    · have hy_not : y ∉ T := fun h => ((hT x).mp hxT) (by simp [q, m, h])
      by_cases hzT : z ∈ T
      · have hw_not : w ∉ T := fun h => ((hT z).mp hzT) (by simp [q, m, hxz.symm, hyz.symm, h])
        have hEq : T = {x, z} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hy_not, hzT, hw_not, hxy.symm, hxz, hxz.symm, hxw.symm, hyz, hzw.symm]
        exact hEq ▸ hpair_bas x z hxz hxzI
      · have hwT : w ∈ T := (hT w).mpr (by simp [q, m, hxw.symm, hyw.symm, hzw.symm, hzT])
        have hEq : T = {x, w} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hy_not, hzT, hwT, hxy.symm, hxz.symm, hxw, hxw.symm, hyw, hzw]
        exact hEq ▸ hpair_bas x w hxw hxwI
    · have hyT : y ∈ T := (hT y).mpr (by simp [q, m, hxy.symm, hxT])
      by_cases hzT : z ∈ T
      · have hw_not : w ∉ T := fun h => ((hT z).mp hzT) (by simp [q, m, hxz.symm, hyz.symm, h])
        have hEq : T = {y, z} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hyT, hzT, hw_not, hxy, hxz, hyz, hyz.symm, hyw.symm, hzw.symm]
        exact hEq ▸ hpair_bas y z hyz hyzI
      · have hwT : w ∈ T := (hT w).mpr (by simp [q, m, hxw.symm, hyw.symm, hzw.symm, hzT])
        have hEq : T = {y, w} := by
          ext t; rcases hcv t with rfl | rfl | rfl | rfl <;> simp [hxT, hyT, hzT, hwT, hxy, hxw, hyz.symm, hyw, hyw.symm, hzw]
        exact hEq ▸ hpair_bas y w hyw hywI
  have habI : M.Indep {a, b} := hA0eq ▸ hA₀.2.1
  have hcdI : M.Indep {c, d} := hA1eq ▸ hA₁.2.1
  have ha_ind : M.Indep {a} := M.indep_subset (by simp) habI
  have hb_ind : M.Indep {b} := M.indep_subset (by simp) habI
  have hc_ind : M.Indep {c} := M.indep_subset (by simp) hcdI
  have hd_ind : M.Indep {d} := M.indep_subset (by simp) hcdI
  have hpar_safe : ∀ u v w : α, u ≠ w → M.Indep {v} → ¬ M.Indep {u, v} → M.Indep {u, w} → M.Indep {v, w} := by
    intro u v w huw_ne hv_ind hdep huw
    by_contra hvw_dep
    have hu_ind : M.Indep {u} := M.indep_subset (by simp) huw
    have huv : u ≠ v := fun h => by subst h; exact hdep (by simpa using hv_ind)
    have hvw : v ≠ w := fun h => hdep (by rwa [h])
    have huv_r : M.rank {u, v} = 1 := by
      have h1 := M.card_le_rank (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u {v})) hu_ind
      have h2 := M.rank_le_card {u, v}
      have h3 : M.rank {u, v} ≠ 2 := fun h => hdep (M.rank_eq_card_iff_indep.mp (by rwa [Finset.card_pair huv]))
      rw [Finset.card_singleton] at h1; rw [Finset.card_pair huv] at h2; omega
    have hvw_r : M.rank {v, w} = 1 := by
      have h1 := M.card_le_rank (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {w})) hv_ind
      have h2 := M.rank_le_card {v, w}
      have h3 : M.rank {v, w} ≠ 2 := fun h => hvw_dep (M.rank_eq_card_iff_indep.mp (by rwa [Finset.card_pair hvw]))
      rw [Finset.card_singleton] at h1; rw [Finset.card_pair hvw] at h2; omega
    have hu_cl_v : u ∈ M.closure {v} := by
      rw [M.mem_closure, huv_r, M.rank_eq_card_iff_indep.mpr hv_ind, Finset.card_singleton]
    have hw_cl_v : w ∈ M.closure {v} := by
      rw [M.mem_closure, Finset.pair_comm w v, hvw_r, M.rank_eq_card_iff_indep.mpr hv_ind, Finset.card_singleton]
    have hle : M.rank {u, w} ≤ 1 := by
      calc M.rank {u, w} ≤ M.rank (M.closure {v}) := M.rank_mono (by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)
        _ = M.rank {v} := M.rank_closure _
        _ = 1 := by rw [M.rank_eq_card_iff_indep.mpr hv_ind, Finset.card_singleton]
    have := M.rank_eq_card_iff_indep.mpr huw; rw [Finset.card_pair huw_ne] at this; omega
  by_cases h1 : M.Indep {a, c}
  · by_cases h2 : M.Indep {a, d}
    · by_cases h3 : M.Indep {b, c}
      · exact hmk_pairing b d a c hbd hab.symm hbc had.symm hcd.symm hac
          (fun t => by rcases hcov t with h | h | h | h <;> tauto)
          (by rwa [Finset.pair_comm]) h3 (by rwa [Finset.pair_comm]) (by rwa [Finset.pair_comm])
      · have hbd_I : M.Indep {b, d} := hpar_safe c b d hcd hb_ind (by rwa [Finset.pair_comm]) hcdI
        exact hmk_pairing b c a d hbc hab.symm hbd hac.symm hcd had
          (fun t => by rcases hcov t with h | h | h | h <;> tauto)
          (by rwa [Finset.pair_comm]) hbd_I (by rwa [Finset.pair_comm]) hcdI
    · have hdb_I : M.Indep {d, b} := hpar_safe a d b hab hd_ind h2 habI
      exact hmk_pairing a d b c had hab hac hbd.symm hcd.symm hbc
        (fun t => by rcases hcov t with h | h | h | h <;> tauto)
        habI h1 hdb_I (by rwa [Finset.pair_comm])
  · have had_I : M.Indep {a, d} := hpar_safe c a d hcd ha_ind (by rwa [Finset.pair_comm]) hcdI
    have hcb_I : M.Indep {c, b} := hpar_safe a c b hab hc_ind h1 habI
    exact hmk_pairing a c b d hac hab had hbc.symm hcd hbd
      (fun t => by rcases hcov t with h | h | h | h <;> tauto)
      habI had_I hcb_I hcdI

/-- **Helium B3 Theorem 1 — Universal Rank-2 Gluing (`rank2_universal_gluing`):**
Let `M` be a finite matroid on `2r` elements partitioning into two bases, and let `F ⊆ E` be a tight
rank-2 flat (`|F| = 4`, `r(F) = 2`). If the contraction `M / F` is good, then `M` is good. -/
theorem rank2_universal_gluing_clean {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (S : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hS_card : S.card = 4)
    (hS_rank : M.rank S = 2)
    (hM₁_split : ∃ A₀ A₁ : Finset {x : α // x ∈ S},
      (matroidRestrict M S).IsBasis A₀ Finset.univ ∧ (matroidRestrict M S).IsBasis A₁ Finset.univ ∧
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = Finset.univ)
    (hM₂_good : IsGoodMatroid (matroidContract M S)) :
    IsGoodMatroid M := by
  let M₁ := matroidRestrict M S
  let M₂ := matroidContract M S
  have hS_tcard : Fintype.card {x : α // x ∈ S} = 4 := by simpa [Fintype.card_coe] using hS_card
  have hM₁_rank : M₁.rank Finset.univ = 2 := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ S}).image Subtype.val = S by ext x; simp, hS_rank]
  obtain ⟨A₀, A₁, hA₀, hA₁, hAd, hAu⟩ := hM₁_split
  obtain ⟨q, hq_bas⟩ := rank2_four_exists_good_pairing M₁ hS_tcard hM₁_rank A₀ A₁ hA₀ hA₁ hAd hAu
  have hglue : ∀ (P : PerfectPairing α)
      (F₀ F₁ : Finset {x : α // x ∈ S}) (C₀ C₁ : Finset {x : α // x ∉ S}),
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
            matroid_combine_bases M S hF₀ hC₀, matroid_combine_bases M S hF₁ hC₁, ?_, ?_, hsep⟩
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
      by_cases hx : x ∈ S
      · rcases Finset.mem_union.mp (hFu ▸ Finset.mem_univ (⟨x, hx⟩ : {y : α // y ∈ S})) with h | h
        · exact Or.inl (Or.inl ⟨⟨x, hx⟩, h, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨x, hx⟩, h, rfl⟩)
      · rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨x, hx⟩ : {y : α // y ∉ S})) with h | h
        · exact Or.inl (Or.inr ⟨⟨x, hx⟩, h, rfl⟩)
        · exact Or.inr (Or.inr ⟨⟨x, hx⟩, h, rfl⟩)
  -- Enumerate `S = {y₁, y₂, y₃, y₄}` with `q` pairing `(y₁, y₂)` and `(y₃, y₄)`.
  have hQ_ex : ∃ y₁ y₂ y₃ y₄ : {x : α // x ∈ S},
      y₁ ≠ y₂ ∧ y₁ ≠ y₃ ∧ y₁ ≠ y₄ ∧ y₂ ≠ y₃ ∧ y₂ ≠ y₄ ∧ y₃ ≠ y₄ ∧
      q.mate y₁ = y₂ ∧ q.mate y₂ = y₁ ∧ q.mate y₃ = y₄ ∧ q.mate y₄ = y₃ ∧
      ∀ y : {x : α // x ∈ S}, y = y₁ ∨ y = y₂ ∨ y = y₃ ∨ y = y₄ := by
    obtain ⟨y₁, _⟩ := Finset.card_pos.mp (by rw [Finset.card_univ, hS_tcard]; omega : 0 < (Finset.univ : Finset {x : α // x ∈ S}).card)
    let y₂ := q.mate y₁
    have h12 : y₁ ≠ y₂ := (q.ne_self y₁).symm
    have hrem_card : ((Finset.univ.erase y₁).erase y₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hS_tcard]
    obtain ⟨y₃, y₄, h34, hrem⟩ := Finset.card_eq_two.mp hrem_card
    have h3m : y₃ ∈ (Finset.univ.erase y₁).erase y₂ := hrem ▸ by simp
    have h4m : y₄ ∈ (Finset.univ.erase y₁).erase y₂ := hrem ▸ by simp
    have h13 : y₁ ≠ y₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h3m)).1.symm
    have h23 : y₂ ≠ y₃ := (Finset.mem_erase.mp h3m).1.symm
    have h14 : y₁ ≠ y₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h4m)).1.symm
    have h24 : y₂ ≠ y₄ := (Finset.mem_erase.mp h4m).1.symm
    have hcv : ∀ y : {x : α // x ∈ S}, y = y₁ ∨ y = y₂ ∨ y = y₃ ∨ y = y₄ := fun y => by
      by_cases hy1 : y = y₁; exact Or.inl hy1
      by_cases hy2 : y = y₂; exact Or.inr (Or.inl hy2)
      have : y ∈ (Finset.univ.erase y₁).erase y₂ := Finset.mem_erase.mpr ⟨hy2, Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩⟩
      rw [hrem, Finset.mem_insert, Finset.mem_singleton] at this; tauto
    have h34m : q.mate y₃ = y₄ := by
      rcases hcv (q.mate y₃) with h | h | h | h
      · exact absurd (by simpa [q.invol] using congrArg q.mate h) h23.symm
      · exact absurd (by simpa [y₂, q.invol] using congrArg q.mate h) h13.symm
      · exact absurd h (q.ne_self y₃)
      · exact h
    exact ⟨y₁, y₂, y₃, y₄, h12, h13, h14, h23, h24, h34, rfl, q.invol y₁, h34m, h34m ▸ q.invol y₃, hcv⟩
  obtain ⟨y₁, y₂, y₃, y₄, h12, h13, h14, h23, h24, h34, hq12, hq21, hq34, hq43, hcov⟩ := hQ_ex
  refine ⟨hcard_tot, fun P => ?_⟩
  let cross : Finset {x : α // x ∈ S} := Finset.univ.filter fun y => P.mate y.1 ∉ S
  -- Case split on `cross.card ∈ {0, 2, 4}`!
  have hcross_even : cross.card = 0 ∨ cross.card = 2 ∨ cross.card = 4 := by
    have htot_even : ∀ n : ℕ, ∀ U : Finset {x : α // x ∈ S}, U.card = n →
        (∀ y ∈ U, P.mate y.1 ∈ S) →
        (∀ y ∈ U, ∀ h : P.mate y.1 ∈ S, (⟨P.mate y.1, h⟩ : {x : α // x ∈ S}) ∈ U) →
        U.card % 2 = 0 := fun n => by
      induction n using Nat.strong_induction_on with
      | h n ihn =>
        intro U hUn hUin hUcl
        by_cases h0 : U = ∅
        · simp [h0]
        · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h0
          have hm := hUin a ha
          let b : {x : α // x ∈ S} := ⟨P.mate a.1, hm⟩
          have hb := hUcl a ha hm
          have hab : a ≠ b := fun h => P.ne_self a.1 (congrArg Subtype.val h).symm
          have hge2 : 2 ≤ n := by
            have := Finset.card_le_card (show ({a, b} : Finset _) ⊆ U by intro x hx; rcases Finset.mem_insert.mp hx with rfl | h; exact ha; rwa [Finset.mem_singleton.mp h])
            rw [Finset.card_pair hab] at this; omega
          let U' := (U.erase a).erase b
          have hU'c : U'.card = n - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
                Finset.card_erase_of_mem ha, hUn]; omega
          have hrec := ihn (n - 2) (by omega) U' hU'c
            (fun y hy => hUin y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)))
            (fun y hy hmy => Finset.mem_erase.mpr ⟨fun heq => by
              have hval : P.mate y.1 = b.1 := congrArg Subtype.val heq
              have : y.1 = a.1 := by rw [← P.invol y.1, hval]; exact P.invol a.1
              exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1 (Subtype.ext this),
              Finset.mem_erase.mpr ⟨fun heq => by
              have hval : P.mate y.1 = a.1 := congrArg Subtype.val heq
              have : y.1 = b.1 := by rw [← P.invol y.1, hval]
              exact (Finset.mem_erase.mp hy).1 (Subtype.ext this),
              hUcl y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)) hmy⟩⟩)
          omega
    have hrem_ev := htot_even (Finset.univ \ cross).card (Finset.univ \ cross) rfl
      (fun y hy => not_not.mp fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (fun y hy hmy => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [cross, P.invol, y.2]⟩)
    have hsplit : (Finset.univ \ cross).card + cross.card = 4 := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, hS_tcard]
    omega
  rcases hcross_even with hc0 | hc2 | hc4
  · -- **Case `c = 0`:** `P` splits into independent pairings on `S` and `Sᶜ`!
    have hall_in : ∀ y : {x : α // x ∈ S}, P.mate y.1 ∈ S := fun y => by
      by_contra h; exact Finset.notMem_empty y (Finset.card_eq_zero.mp hc0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hall_out : ∀ z : {x : α // x ∉ S}, P.mate z.1 ∉ S := fun z hz =>
      z.2 (by simpa [P.invol] using hall_in ⟨P.mate z.1, hz⟩)
    let PR : PerfectPairing {x : α // x ∉ S} :=
      { mate := fun z => ⟨P.mate z.1, hall_out z⟩
        invol := fun z => Subtype.ext (P.invol z.1)
        ne_self := fun z h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep⟩ := hM₂_good.2 PR
    -- Pick a common transversal `(F₀, F₁)` of `q` and `P|_S` directly!
    have hF_ex : ∃ F₀ F₁ : Finset {x : α // x ∈ S},
        F₀.card = 2 ∧ F₁.card = 2 ∧ Disjoint F₀ F₁ ∧ F₀ ∪ F₁ = Finset.univ ∧
        (∀ y, y ∈ F₀ ↔ q.mate y ∉ F₀) ∧ (∀ y, y ∈ F₁ ↔ q.mate y ∉ F₁) ∧
        (∀ y, y ∈ F₀ ↔ P.mate y.1 ∈ F₁.image Subtype.val) := by
      have hm1 : (⟨P.mate y₁.1, hall_in y₁⟩ : {x : α // x ∈ S}) = y₂ ∨
          (⟨P.mate y₁.1, hall_in y₁⟩ : {x : α // x ∈ S}) = y₃ ∨
          (⟨P.mate y₁.1, hall_in y₁⟩ : {x : α // x ∈ S}) = y₄ := by
        rcases hcov ⟨P.mate y₁.1, hall_in y₁⟩ with h | h | h | h
        · exact absurd (congrArg Subtype.val h) (P.ne_self y₁.1)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hdisj2 : ∀ (u₁ u₂ v₁ v₂ : {x : α // x ∈ S}),
          u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ → Disjoint ({u₁, u₂} : Finset _) {v₁, v₂} :=
        fun u₁ u₂ v₁ v₂ a1 a2 a3 a4 => Finset.disjoint_left.mpr fun y hy1 hy2 => by
          rcases Finset.mem_insert.mp hy1 with rfl | h1
          · rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a1 h2
            · exact a2 (Finset.mem_singleton.mp h2)
          · have h1' := Finset.mem_singleton.mp h1; subst h1'
            rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a3 h2
            · exact a4 (Finset.mem_singleton.mp h2)
      rcases hm1 with hP12 | hP13 | hP14
      · have hP12' : P.mate y₁.1 = y₂.1 := congrArg Subtype.val hP12
        have hP21 : P.mate y₂.1 = y₁.1 := by rw [← hP12', P.invol]
        have hP34 : P.mate y₃.1 = y₄.1 := by
          rcases hcov ⟨P.mate y₃.1, hall_in y₃⟩ with h | h | h | h
          · have h1 : P.mate y₃.1 = y₁.1 := congrArg Subtype.val h
            have he : y₃.1 = y₂.1 := by rw [← P.invol y₃.1, h1, hP12']
            exact absurd (Subtype.ext he) h23.symm
          · have h1 : P.mate y₃.1 = y₂.1 := congrArg Subtype.val h
            have he : y₃.1 = y₁.1 := by rw [← P.invol y₃.1, h1, hP21]
            exact absurd (Subtype.ext he) h13.symm
          · exact absurd (congrArg Subtype.val h) (P.ne_self y₃.1)
          · exact congrArg Subtype.val h
        have hP43 : P.mate y₄.1 = y₃.1 := by rw [← hP34, P.invol]
        refine ⟨{y₁, y₃}, {y₂, y₄}, Finset.card_pair h13, Finset.card_pair h24,
          hdisj2 y₁ y₃ y₂ y₄ h12 h14 h23.symm h34,
          by ext y; rcases hcov y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12.symm, h13, h13.symm, h14.symm, h23, h34.symm],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12, h14, h23.symm, h24, h24.symm, h34],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;>
            simp [hP12', hP21, hP34, hP43, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm, Subtype.val_injective.eq_iff]⟩
      · have hP13' : P.mate y₁.1 = y₃.1 := congrArg Subtype.val hP13
        have hP31 : P.mate y₃.1 = y₁.1 := by rw [← hP13', P.invol]
        have hP24 : P.mate y₂.1 = y₄.1 := by
          rcases hcov ⟨P.mate y₂.1, hall_in y₂⟩ with h | h | h | h
          · have h1 : P.mate y₂.1 = y₁.1 := congrArg Subtype.val h
            have he : y₂.1 = y₃.1 := by rw [← P.invol y₂.1, h1, hP13']
            exact absurd (Subtype.ext he) h23
          · exact absurd (congrArg Subtype.val h) (P.ne_self y₂.1)
          · have h1 : P.mate y₂.1 = y₃.1 := congrArg Subtype.val h
            have he : y₂.1 = y₁.1 := by rw [← P.invol y₂.1, h1, hP31]
            exact absurd (Subtype.ext he) h12.symm
          · exact congrArg Subtype.val h
        have hP42 : P.mate y₄.1 = y₂.1 := by rw [← hP24, P.invol]
        refine ⟨{y₁, y₄}, {y₂, y₃}, Finset.card_pair h14, Finset.card_pair h23,
          hdisj2 y₁ y₄ y₂ y₃ h12 h13 h24.symm h34.symm,
          by ext y; rcases hcov y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12.symm, h13.symm, h14, h14.symm, h24, h34],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12, h13, h23, h23.symm, h24.symm, h34.symm],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;>
            simp [hP13', hP31, hP24, hP42, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm, Subtype.val_injective.eq_iff]⟩
      · have hP14' : P.mate y₁.1 = y₄.1 := congrArg Subtype.val hP14
        have hP41 : P.mate y₄.1 = y₁.1 := by rw [← hP14', P.invol]
        have hP23 : P.mate y₂.1 = y₃.1 := by
          rcases hcov ⟨P.mate y₂.1, hall_in y₂⟩ with h | h | h | h
          · have h1 : P.mate y₂.1 = y₁.1 := congrArg Subtype.val h
            have he : y₂.1 = y₄.1 := by rw [← P.invol y₂.1, h1, hP14']
            exact absurd (Subtype.ext he) h24
          · exact absurd (congrArg Subtype.val h) (P.ne_self y₂.1)
          · exact congrArg Subtype.val h
          · have h1 : P.mate y₂.1 = y₄.1 := congrArg Subtype.val h
            have he : y₂.1 = y₁.1 := by rw [← P.invol y₂.1, h1, hP41]
            exact absurd (Subtype.ext he) h12.symm
        have hP32 : P.mate y₃.1 = y₂.1 := by rw [← hP23, P.invol]
        refine ⟨{y₁, y₃}, {y₂, y₄}, Finset.card_pair h13, Finset.card_pair h24,
          hdisj2 y₁ y₃ y₂ y₄ h12 h14 h23.symm h34,
          by ext y; rcases hcov y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12.symm, h13, h13.symm, h14.symm, h23, h34.symm],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;> simp [hq12, hq21, hq34, hq43, h12, h14, h23.symm, h24, h24.symm, h34],
          fun y => by rcases hcov y with rfl | rfl | rfl | rfl <;>
            simp [hP14', hP41, hP23, hP32, h12, h12.symm, h13, h13.symm, h14, h14.symm, h23, h23.symm, h24, h24.symm, h34, h34.symm, Subtype.val_injective.eq_iff]⟩
    obtain ⟨F₀, F₁, hF0c, hF1c, hFd, hFu, hFq0, hFq1, hFsep⟩ := hF_ex
    refine hglue P F₀ F₁ C₀ C₁ (hq_bas F₀ hF0c hFq0) (hq_bas F₁ hF1c hFq1) hFd hFu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ S
    · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ F₀ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, ha, he⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext he; rwa [← this]) (fun ⟨b, _, he⟩ => absurd (he ▸ hx) b.2),
               fun h => Or.inl ⟨⟨x, hx⟩, h, rfl⟩⟩
      have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ P.mate x ∈ F₁.image Subtype.val := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim id (fun ⟨b, _, he⟩ => absurd (he ▸ hall_in ⟨x, hx⟩) b.2), Or.inl⟩
      rw [h1, h2]; exact hFsep ⟨x, hx⟩
    · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) hx) (fun ⟨b, hb, he⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
               fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
      have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, he⟩ => absurd (he ▸ a.2) (hall_out ⟨x, hx⟩))
          (fun ⟨b, hb, he⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext he; rwa [← this]),
               fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, rfl⟩⟩
      rw [h1, h2]; exact hCsep ⟨x, hx⟩
  · -- **Case `c = 2`:** pair the two cross-mates `{x₁, x₂}` in `Sᶜ`, separate in `M₂`, and place the internal pair `{w₃, w₄}` to separate both `q` and `P`!
    obtain ⟨w₁, w₂, hw12, hcross_eq⟩ := Finset.card_eq_two.mp hc2
    have hw1_m : w₁ ∈ cross := by rw [hcross_eq]; exact Finset.mem_insert_self w₁ {w₂}
    have hw2_m : w₂ ∈ cross := by rw [hcross_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
    have hw1_out : P.mate w₁.1 ∉ S := (Finset.mem_filter.mp hw1_m).2
    have hw2_out : P.mate w₂.1 ∉ S := (Finset.mem_filter.mp hw2_m).2
    let x₁ : {x : α // x ∉ S} := ⟨P.mate w₁.1, hw1_out⟩
    let x₂ : {x : α // x ∉ S} := ⟨P.mate w₂.1, hw2_out⟩
    have hx12 : x₁ ≠ x₂ := fun h => hw12 (Subtype.ext (by
      have hm := congrArg (fun z : {x : α // x ∉ S} => P.mate z.1) h
      dsimp only [x₁, x₂] at hm
      rwa [P.invol, P.invol] at hm))
    let PR : PerfectPairing {x : α // x ∉ S} :=
      { mate := fun z =>
          if h1 : z = x₁ then x₂ else if h2 : z = x₂ then x₁
          else ⟨P.mate z.1, fun hm => by
            have hmem : (⟨P.mate z.1, hm⟩ : {x : α // x ∈ S}) ∈ cross :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P.invol] using z.2⟩
            rw [hcross_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact h1 (Subtype.ext (by simpa [x₁, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h2 (Subtype.ext (by simpa [x₂, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))⟩
        invol := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; simp [hx12.symm]
            · rw [dite_eq_right h1, dite_eq_right h2]
              have hn1 : P.mate z.1 ≠ x₁.1 := fun h => z.2 (by
                have hm := congrArg P.mate h; dsimp only [x₁] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ w₁.2)
              have hn2 : P.mate z.1 ≠ x₂.1 := fun h => z.2 (by
                have hm := congrArg P.mate h; dsimp only [x₂] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ w₂.2)
              rw [dite_eq_right (fun h => hn1 (congrArg Subtype.val h)),
                  dite_eq_right (fun h => hn2 (congrArg Subtype.val h))]
              exact Subtype.ext (P.invol z.1)
        ne_self := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; rw [dite_eq_right hx12.symm, dite_eq_left rfl]; exact hx12
            · rw [dite_eq_right h1, dite_eq_right h2]; exact fun h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀', C₁', hC₀', hC₁', hCd', hCu', hCsep'⟩ := hM₂_good.2 PR
    -- WLOG `x₁ ∈ C₀` and `x₂ ∈ C₁` (swap `C₀', C₁'` if needed).
    have hC_ex : ∃ C₀ C₁ : Finset {x : α // x ∉ S},
        M₂.IsBasis C₀ Finset.univ ∧ M₂.IsBasis C₁ Finset.univ ∧
        Disjoint C₀ C₁ ∧ C₀ ∪ C₁ = Finset.univ ∧
        (∀ z, z ∈ C₀ ↔ PR.mate z ∈ C₁) ∧ x₁ ∈ C₀ ∧ x₂ ∈ C₁ := by
      have hPR12 : PR.mate x₁ = x₂ := by simp [PR]
      rcases Finset.mem_union.mp (hCu' ▸ Finset.mem_univ x₁) with hx10 | hx11
      · exact ⟨C₀', C₁', hC₀', hC₁', hCd', hCu', hCsep', hx10, hPR12 ▸ (hCsep' x₁).mp hx10⟩
      · have hx20 : x₂ ∈ C₀' := by
          by_contra hn; exact Finset.disjoint_left.mp hCd' (by
            rcases Finset.mem_union.mp (hCu' ▸ Finset.mem_univ x₂) with h | h; exact absurd h hn
            have : x₁ ∈ C₀' := (hCsep' x₁).mpr (hPR12.symm ▸ h); exact this) hx11
        exact ⟨C₁', C₀', hC₁', hC₀', hCd'.symm, (Finset.union_comm C₁' C₀').trans hCu',
          fun z => by have := hCsep' (PR.mate z); rw [PR.invol] at this; exact this.symm, hx11, hx20⟩
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep, hx1_C0, hx2_C1⟩ := hC_ex
    have hrem2 : (Finset.univ \ cross).card = 2 := by
      have hsp : cross.card + (Finset.univ \ cross).card = 4 := by
        rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ, hS_tcard]
      omega
    obtain ⟨w₃, w₄, hw34, hrem_eq⟩ := Finset.card_eq_two.mp hrem2
    have hcov_w : ∀ y : {x : α // x ∈ S}, y = w₁ ∨ y = w₂ ∨ y = w₃ ∨ y = w₄ := fun y => by
      by_cases hc : y ∈ cross
      · rw [hcross_eq, Finset.mem_insert, Finset.mem_singleton] at hc; tauto
      · have : y ∈ Finset.univ \ cross := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hc⟩
        rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at this; tauto
    have hw3_in : P.mate w₃.1 ∈ S := not_not.mp fun h => by
      have hw3_mem : w₃ ∈ Finset.univ \ cross := by rw [hrem_eq]; exact Finset.mem_insert_self w₃ {w₄}
      exact (Finset.mem_sdiff.mp hw3_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hw13 : w₁ ≠ w₃ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self w₃ {w₄})).2 (h ▸ hcross_eq ▸ by simp)
    have hw14 : w₁ ≠ w₄ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₄))).2 (h ▸ hcross_eq ▸ by simp)
    have hw23 : w₂ ≠ w₃ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self w₃ {w₄})).2 (h ▸ hcross_eq ▸ by simp)
    have hw24 : w₂ ≠ w₄ := fun h => (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₄))).2 (h ▸ hcross_eq ▸ by simp)
    have hPw34 : P.mate w₃.1 = w₄.1 := by
      rcases hcov_w ⟨P.mate w₃.1, hw3_in⟩ with h | h | h | h
      · exfalso
        have hm := congrArg (fun z : {x : α // x ∈ S} => P.mate z.1) h
        dsimp only at hm; rw [P.invol] at hm
        exact hw1_out (hm ▸ w₃.2)
      · exfalso
        have hm := congrArg (fun z : {x : α // x ∈ S} => P.mate z.1) h
        dsimp only at hm; rw [P.invol] at hm
        exact hw2_out (hm ▸ w₃.2)
      · exact absurd (congrArg Subtype.val h) (P.ne_self w₃.1)
      · exact congrArg Subtype.val h
    have hPw43 : P.mate w₄.1 = w₃.1 := by
      have hm := congrArg P.mate hPw34; rw [P.invol] at hm; exact hm.symm
    -- Choose `(F₀, F₁) = ({w₂, w₃}, {w₁, w₄})` if `q.mate w₁ ≠ w₄`, else `({w₂, w₄}, {w₁, w₃})`.
    have hF_ex : ∃ F₀ F₁ : Finset {x : α // x ∈ S},
        F₀.card = 2 ∧ F₁.card = 2 ∧ Disjoint F₀ F₁ ∧ F₀ ∪ F₁ = Finset.univ ∧
        (∀ y, y ∈ F₀ ↔ q.mate y ∉ F₀) ∧ (∀ y, y ∈ F₁ ↔ q.mate y ∉ F₁) ∧
        w₁ ∈ F₁ ∧ w₂ ∈ F₀ ∧ (w₃ ∈ F₀ ∧ w₄ ∈ F₁ ∨ w₄ ∈ F₀ ∧ w₃ ∈ F₁) := by
      have hdisj2w : ∀ (u₁ u₂ v₁ v₂ : {x : α // x ∈ S}),
          u₁ ≠ v₁ → u₁ ≠ v₂ → u₂ ≠ v₁ → u₂ ≠ v₂ → Disjoint ({u₁, u₂} : Finset _) {v₁, v₂} :=
        fun u₁ u₂ v₁ v₂ a1 a2 a3 a4 => Finset.disjoint_left.mpr fun y hy1 hy2 => by
          rcases Finset.mem_insert.mp hy1 with rfl | h1
          · rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a1 h2
            · exact a2 (Finset.mem_singleton.mp h2)
          · have h1' := Finset.mem_singleton.mp h1; subst h1'
            rcases Finset.mem_insert.mp hy2 with h2 | h2
            · exact a3 h2
            · exact a4 (Finset.mem_singleton.mp h2)
      rcases hcov_w (q.mate w₁) with h | h | h | h
      · exact absurd h (q.ne_self w₁)
      · -- `q` pairs `{w₁, w₂}` and `{w₃, w₄}`!
        have hq34' : q.mate w₃ = w₄ := by
          rcases hcov_w (q.mate w₃) with h' | h' | h' | h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [h]; exact hw23.symm)
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [← h, q.invol]; exact hw13.symm)
          · exact absurd h' (q.ne_self w₃)
          · exact h'
        have hq21' : q.mate w₂ = w₁ := by rw [← h, q.invol]
        have hq43' : q.mate w₄ = w₃ := by rw [← hq34', q.invol]
        refine ⟨{w₂, w₃}, {w₁, w₄}, Finset.card_pair hw23, Finset.card_pair hw14,
          hdisj2w w₂ w₃ w₁ w₄ hw12.symm hw24 hw13.symm hw34,
          by ext y; rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq21', hq34', hq43', hw12, hw13, hw23, hw24.symm, hw34.symm],
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq21', hq34', hq43', hw14, hw24, hw34, hw12.symm, hw13.symm, hw14.symm],
          by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩
      · -- `q` pairs `{w₁, w₃}` and `{w₂, w₄}`!
        have hq24' : q.mate w₂ = w₄ := by
          rcases hcov_w (q.mate w₂) with h' | h' | h' | h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [h]; exact hw23)
          · exact absurd h' (q.ne_self w₂)
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [← h, q.invol]; exact hw12.symm)
          · exact h'
        have hq31' : q.mate w₃ = w₁ := by rw [← h, q.invol]
        have hq42' : q.mate w₄ = w₂ := by rw [← hq24', q.invol]
        refine ⟨{w₂, w₃}, {w₁, w₄}, Finset.card_pair hw23, Finset.card_pair hw14,
          hdisj2w w₂ w₃ w₁ w₄ hw12.symm hw24 hw13.symm hw34,
          by ext y; rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq24', hq31', hq42', hw12, hw13, hw23, hw24.symm, hw34.symm],
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq24', hq31', hq42', hw14, hw24, hw34, hw12.symm, hw13.symm, hw14.symm],
          by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩
      · -- `q` pairs `{w₁, w₄}` and `{w₂, w₃}`!
        have hq23' : q.mate w₂ = w₃ := by
          rcases hcov_w (q.mate w₂) with h' | h' | h' | h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [h]; exact hw24)
          · exact absurd h' (q.ne_self w₂)
          · exact h'
          · exact absurd (by simpa [q.invol] using congrArg q.mate h') (by rw [← h, q.invol]; exact hw12.symm)
        have hq41' : q.mate w₄ = w₁ := by rw [← h, q.invol]
        have hq32' : q.mate w₃ = w₂ := by rw [← hq23', q.invol]
        refine ⟨{w₂, w₄}, {w₁, w₃}, Finset.card_pair hw24, Finset.card_pair hw13,
          hdisj2w w₂ w₄ w₁ w₃ hw12.symm hw23 hw14.symm hw34.symm,
          by ext y; rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp,
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq23', hq41', hq32', hw12, hw14, hw24, hw34, hw23.symm, hw24.symm],
          fun y => by rcases hcov_w y with rfl | rfl | rfl | rfl <;> simp [h, hq23', hq41', hq32', hw13, hw23, hw12.symm, hw13.symm, hw14.symm, hw34.symm],
          by simp, by simp, Or.inr ⟨by simp, by simp⟩⟩
    obtain ⟨F₀, F₁, hF0c, hF1c, hFd, hFu, hFq0, hFq1, hw1_F1, hw2_F0, hw34_opp⟩ := hF_ex
    refine hglue P F₀ F₁ C₀ C₁ (hq_bas F₀ hF0c hFq0) (hq_bas F₁ hF1c hFq1) hFd hFu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ S
    · rcases hcov_w ⟨x, hx⟩ with heq | heq | heq | heq
      · have hx1 : x = w₁.1 := congrArg Subtype.val heq; subst hx1
        have hn0 : w₁.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd ha (Subtype.ext e ▸ hw1_F1), fun ⟨b, _, e⟩ => b.2 (e ▸ w₁.2)⟩
        have hn1 : P.mate w₁.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
          simp only [Finset.mem_union, Finset.mem_image, not_or]
          exact ⟨fun ⟨a, _, e⟩ => hw1_out (e ▸ a.2),
                 fun ⟨b, hb, e⟩ => Finset.disjoint_left.mp hCd hx1_C0 (by have : b = x₁ := Subtype.ext e; rwa [← this])⟩
        simp [hn0, hn1]
      · have hx2 : x = w₂.1 := congrArg Subtype.val heq; subst hx2
        exact iff_of_true
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₂, hw2_F0, rfl⟩))
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₂, hx2_C1, rfl⟩))
      · have hx3 : x = w₃.1 := congrArg Subtype.val heq; subst hx3
        rcases hw34_opp with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · simp [Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₃, h3, rfl⟩), hPw34,
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₄, h4, rfl⟩)]
        · have hn3 : w₃.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd ha (Subtype.ext e ▸ h3), fun ⟨b, _, e⟩ => b.2 (e ▸ w₃.2)⟩
          have hn4 : w₄.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd h4 (Subtype.ext e.symm ▸ ha), fun ⟨b, _, e⟩ => b.2 (e ▸ w₄.2)⟩
          simp [hn3, hPw34, hn4]
      · have hx4 : x = w₄.1 := congrArg Subtype.val heq; subst hx4
        rcases hw34_opp with ⟨h3, h4⟩ | ⟨h4, h3⟩
        · have hn4 : w₄.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd ha (Subtype.ext e ▸ h4), fun ⟨b, _, e⟩ => b.2 (e ▸ w₄.2)⟩
          have hn3 : w₃.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd h3 (Subtype.ext e.symm ▸ ha), fun ⟨b, _, e⟩ => b.2 (e ▸ w₃.2)⟩
          simp [hn4, hPw43, hn3]
        · simp [Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₄, h4, rfl⟩), hPw43,
                Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₃, h3, rfl⟩)]
    · by_cases hx1 : (⟨x, hx⟩ : {y : α // y ∉ S}) = x₁
      · have hx_eq : x = P.mate w₁.1 := congrArg Subtype.val hx1; subst hx_eq
        exact iff_of_true
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x₁, hx1_C0, rfl⟩))
          (by rw [P.invol]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w₁, hw1_F1, rfl⟩))
      · by_cases hx2 : (⟨x, hx⟩ : {y : α // y ∉ S}) = x₂
        · have hx_eq : x = P.mate w₂.1 := congrArg Subtype.val hx2; subst hx_eq
          have hn0 : x₂.1 ∉ F₀.image Subtype.val ∪ C₀.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, _, e⟩ => x₂.2 (e ▸ a.2), fun ⟨b, hb, e⟩ => Finset.disjoint_left.mp hCd hb (by have : b = x₂ := Subtype.ext e; rwa [this])⟩
          have hn1 : w₂.1 ∉ F₁.image Subtype.val ∪ C₁.image Subtype.val := by
            simp only [Finset.mem_union, Finset.mem_image, not_or]; exact ⟨fun ⟨a, ha, e⟩ => Finset.disjoint_left.mp hFd hw2_F0 (by have : a = w₂ := Subtype.ext e; rwa [← this]), fun ⟨b, _, e⟩ => b.2 (e ▸ w₂.2)⟩
          exact iff_of_false hn0 (by rw [P.invol]; exact hn1)
        · have hPR_eq : (PR.mate ⟨x, hx⟩).1 = P.mate x := by simp [PR, hx1, hx2]
          have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
            simp only [Finset.mem_union, Finset.mem_image]
            exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hx) (fun ⟨b, hb, e⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext e; rwa [← this]),
                   fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
          have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
            simp only [Finset.mem_union, Finset.mem_image]
            exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) (hPR_eq ▸ (PR.mate ⟨x, hx⟩).2))
              (fun ⟨b, hb, e⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext (e.trans hPR_eq.symm); rwa [← this]),
                   fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, hPR_eq⟩⟩
          rw [h1, h2]; exact hCsep ⟨x, hx⟩
  · -- **Case `c = 4`:** pair `{x₁, x₂}` and `{x₃, x₄}` in `Sᶜ`, separate in `M₂`, put each `yᵢ` opposite `xᵢ`!
    have hall_out : ∀ y : {x : α // x ∈ S}, P.mate y.1 ∉ S := fun y => by
      have hmem : y ∈ cross := by
        rw [Finset.eq_univ_of_card cross (by rw [hc4, hS_tcard])]
        exact Finset.mem_univ y
      exact (Finset.mem_filter.mp hmem).2
    let x₁ : {x : α // x ∉ S} := ⟨P.mate y₁.1, hall_out y₁⟩
    let x₂ : {x : α // x ∉ S} := ⟨P.mate y₂.1, hall_out y₂⟩
    let x₃ : {x : α // x ∉ S} := ⟨P.mate y₃.1, hall_out y₃⟩
    let x₄ : {x : α // x ∉ S} := ⟨P.mate y₄.1, hall_out y₄⟩
    have hxinj : ∀ a b : {x : α // x ∈ S}, P.mate a.1 = P.mate b.1 → a = b := fun a b h =>
      Subtype.ext (by simpa [P.invol] using congrArg P.mate h)
    have hx12 : x₁ ≠ x₂ := fun h => h12 (hxinj _ _ (congrArg Subtype.val h))
    have hx13 : x₁ ≠ x₃ := fun h => h13 (hxinj _ _ (congrArg Subtype.val h))
    have hx14 : x₁ ≠ x₄ := fun h => h14 (hxinj _ _ (congrArg Subtype.val h))
    have hx23 : x₂ ≠ x₃ := fun h => h23 (hxinj _ _ (congrArg Subtype.val h))
    have hx24 : x₂ ≠ x₄ := fun h => h24 (hxinj _ _ (congrArg Subtype.val h))
    have hx34 : x₃ ≠ x₄ := fun h => h34 (hxinj _ _ (congrArg Subtype.val h))
    let PR : PerfectPairing {x : α // x ∉ S} :=
      { mate := fun z =>
          if h1 : z = x₁ then x₂ else if h2 : z = x₂ then x₁
          else if h3 : z = x₃ then x₄ else if h4 : z = x₄ then x₃
          else ⟨P.mate z.1, fun hm => by
            rcases hcov ⟨P.mate z.1, hm⟩ with h | h | h | h
            · exact h1 (Subtype.ext (by simpa [x₁, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h2 (Subtype.ext (by simpa [x₂, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h3 (Subtype.ext (by simpa [x₃, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))
            · exact h4 (Subtype.ext (by simpa [x₄, P.invol] using congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) h))⟩
        invol := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; simp [hx12.symm]
            · by_cases h3 : z = x₃
              · subst h3; simp [hx13.symm, hx23.symm, hx14.symm, hx24.symm, hx34.symm]
              · by_cases h4 : z = x₄
                · subst h4; simp [hx14.symm, hx24.symm, hx13.symm, hx23.symm, hx34.symm]
                · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
                  have hn1 : P.mate z.1 ≠ x₁.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₁] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₁.2)
                  have hn2 : P.mate z.1 ≠ x₂.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₂] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₂.2)
                  have hn3 : P.mate z.1 ≠ x₃.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₃] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₃.2)
                  have hn4 : P.mate z.1 ≠ x₄.1 := fun h => z.2 (by
                    have hm := congrArg P.mate h; dsimp only [x₄] at hm; rw [P.invol, P.invol] at hm; exact hm ▸ y₄.2)
                  rw [dite_eq_right (fun h => hn1 (congrArg Subtype.val h)),
                      dite_eq_right (fun h => hn2 (congrArg Subtype.val h)),
                      dite_eq_right (fun h => hn3 (congrArg Subtype.val h)),
                      dite_eq_right (fun h => hn4 (congrArg Subtype.val h))]
                  exact Subtype.ext (P.invol z.1)
        ne_self := fun z => by
          by_cases h1 : z = x₁
          · subst h1; simp [hx12.symm]
          · by_cases h2 : z = x₂
            · subst h2; rw [dite_eq_right hx12.symm, dite_eq_left rfl]; exact hx12
            · by_cases h3 : z = x₃
              · subst h3; simp [hx13.symm, hx23.symm, hx34.symm]
              · by_cases h4 : z = x₄
                · subst h4; rw [dite_eq_right hx14.symm, dite_eq_right hx24.symm, dite_eq_right hx34.symm, dite_eq_left rfl]; exact hx34
                · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4]
                  exact fun h => P.ne_self z.1 (congrArg Subtype.val h) }
    obtain ⟨C₀, C₁, hC₀, hC₁, hCd, hCu, hCsep⟩ := hM₂_good.2 PR
    let F₀ : Finset {x : α // x ∈ S} := Finset.univ.filter fun y => (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S}) ∈ C₁
    let F₁ : Finset {x : α // x ∈ S} := Finset.univ.filter fun y => (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S}) ∈ C₀
    have hPR12 : PR.mate x₁ = x₂ := by simp [PR]
    have hPR34 : PR.mate x₃ = x₄ := by simp [PR, hx13.symm, hx23.symm]
    have hqm : ∀ y : {x : α // x ∈ S},
        (⟨P.mate (q.mate (q.mate y)).1, hall_out (q.mate (q.mate y))⟩ : {x : α // x ∉ S}) =
          ⟨P.mate y.1, hall_out y⟩ := fun y =>
      Subtype.ext (congrArg (fun u : {x : α // x ∈ S} => P.mate u.1) (q.invol y))
    have hq_opp : ∀ y : {x : α // x ∈ S}, (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S}) ∈ C₀ ↔
        (⟨P.mate (q.mate y).1, hall_out (q.mate y)⟩ : {x : α // x ∉ S}) ∈ C₁ := fun y => by
      rcases hcov y with rfl | rfl | rfl | rfl
      · simp only [hq12]; have h1 := hCsep x₁; rwa [hPR12] at h1
      · simp only [hq21]
        have h2 := hCsep x₂; simp only [show PR.mate x₂ = x₁ by simp [PR, hx12.symm]] at h2; exact h2
      · simp only [hq34]; have h3 := hCsep x₃; rwa [hPR34] at h3
      · simp only [hq43]
        have h4 := hCsep x₄; simp only [show PR.mate x₄ = x₃ by simp [PR, hx14.symm, hx24.symm, hx34.symm]] at h4; exact h4
    have hFq0 : ∀ y, y ∈ F₀ ↔ q.mate y ∉ F₀ := fun y => by
      simp only [F₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2; exact Finset.disjoint_left.mp hCd ((hq_opp (q.mate y)).mpr ((hqm y).symm ▸ h1)) h2
      · intro hn
        rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨P.mate (q.mate y).1, hall_out (q.mate y)⟩ : {x : α // x ∉ S})) with hc | hc
        · exact hqm y ▸ (hq_opp (q.mate y)).mp hc
        · exact absurd hc hn
    have hFq1 : ∀ y, y ∈ F₁ ↔ q.mate y ∉ F₁ := fun y => by
      simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1 h2; exact Finset.disjoint_left.mp hCd h2 ((hq_opp y).mp h1)
      · intro hn
        rcases Finset.mem_union.mp (hCu ▸ Finset.mem_univ (⟨P.mate y.1, hall_out y⟩ : {x : α // x ∉ S})) with hc | hc
        · exact hc
        · exact absurd ((hq_opp (q.mate y)).mpr ((hqm y).symm ▸ hc)) hn
    have hF0c : F₀.card = 2 := by
      have hpart : F₀.card + F₁.card = 4 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun y _ h1 h2 => Finset.disjoint_left.mp hCd h2 h1),
            show F₀ ∪ F₁ = Finset.univ by ext y; simp only [Finset.mem_union, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (Finset.mem_union.mp (hCu ▸ Finset.mem_univ _)).symm,
            Finset.card_univ, hS_tcard]
      have heq : F₀.card = F₁.card := Finset.card_bij (fun y _ => q.mate y)
        (fun y hy => by simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact (hq_opp (q.mate y)).mpr ((hqm y).symm ▸ hy))
        (fun a _ b _ h => by simpa [q.invol] using congrArg q.mate h)
        (fun y hy => ⟨q.mate y, by simp only [F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact (hq_opp y).mp hy, q.invol y⟩)
      omega
    have hF1c : F₁.card = 2 := by
      have hpart : F₀.card + F₁.card = 4 := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun y _ h1 h2 => Finset.disjoint_left.mp hCd h2 h1),
            show F₀ ∪ F₁ = Finset.univ by ext y; simp only [Finset.mem_union, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact (Finset.mem_union.mp (hCu ▸ Finset.mem_univ _)).symm,
            Finset.card_univ, hS_tcard]
      omega
    have hFd : Disjoint F₀ F₁ := Finset.disjoint_filter.mpr fun y _ h1 h2 => Finset.disjoint_left.mp hCd h2 h1
    have hFu : F₀ ∪ F₁ = Finset.univ := by
      ext y; simp only [Finset.mem_union, F₀, F₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (Finset.mem_union.mp (hCu ▸ Finset.mem_univ _)).symm
    refine hglue P F₀ F₁ C₀ C₁ (hq_bas F₀ hF0c hFq0) (hq_bas F₁ hF1c hFq1) hFd hFu hC₀ hC₁ hCd hCu fun x => ?_
    by_cases hx : x ∈ S
    · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ (⟨P.mate x, hall_out ⟨x, hx⟩⟩ : {y : α // y ∉ S}) ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, ha, e⟩ => by have : a = ⟨x, hx⟩ := Subtype.ext e; subst this; exact (Finset.mem_filter.mp ha).2)
                              (fun ⟨b, _, e⟩ => absurd (e ▸ hx) b.2),
               fun h => Or.inl ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩⟩
      have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ (⟨P.mate x, hall_out ⟨x, hx⟩⟩ : {y : α // y ∉ S}) ∈ C₁ := by
        simp only [Finset.mem_union, Finset.mem_image]
        exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) (hall_out ⟨x, hx⟩))
                              (fun ⟨b, hb, e⟩ => by have : b = ⟨P.mate x, hall_out ⟨x, hx⟩⟩ := Subtype.ext e; rwa [← this]),
               fun h => Or.inr ⟨⟨P.mate x, hall_out ⟨x, hx⟩⟩, h, rfl⟩⟩
      rw [h1, h2]
    · by_cases hxm : P.mate x ∈ S
      · have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hx)
                                (fun ⟨b, hb, e⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext e; rwa [← this]),
                 fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
        have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, ha, e⟩ => by
              have : (⟨P.mate a.1, hall_out a⟩ : {y : α // y ∉ S}) = ⟨x, hx⟩ :=
                Subtype.ext (by dsimp only; rw [e, P.invol])
              exact this ▸ (Finset.mem_filter.mp ha).2)
            (fun ⟨b, _, e⟩ => absurd (e ▸ hxm) b.2),
            fun h => Or.inl ⟨⟨P.mate x, hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [P.invol] using h⟩, rfl⟩⟩
        rw [h1, h2]
      · have hn1 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₁ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₁] at hm; rw [P.invol] at hm; exact hm ▸ y₁.2)
        have hn2 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₂ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₂] at hm; rw [P.invol] at hm; exact hm ▸ y₂.2)
        have hn3 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₃ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₃] at hm; rw [P.invol] at hm; exact hm ▸ y₃.2)
        have hn4 : (⟨x, hx⟩ : {y : α // y ∉ S}) ≠ x₄ := fun h => hxm (by
          have hm := congrArg (fun u : {y : α // y ∉ S} => P.mate u.1) h; dsimp only [x₄] at hm; rw [P.invol] at hm; exact hm ▸ y₄.2)
        have hPR_eq : (PR.mate ⟨x, hx⟩).1 = P.mate x := by simp [PR, hn1, hn2, hn3, hn4]
        have h1 : x ∈ F₀.image Subtype.val ∪ C₀.image Subtype.val ↔ ⟨x, hx⟩ ∈ C₀ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hx)
                                (fun ⟨b, hb, e⟩ => by have : b = ⟨x, hx⟩ := Subtype.ext e; rwa [← this]),
                 fun h => Or.inr ⟨⟨x, hx⟩, h, rfl⟩⟩
        have h2 : P.mate x ∈ F₁.image Subtype.val ∪ C₁.image Subtype.val ↔ PR.mate ⟨x, hx⟩ ∈ C₁ := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact ⟨fun h => h.elim (fun ⟨a, _, e⟩ => absurd (e ▸ a.2) hxm)
            (fun ⟨b, hb, e⟩ => by have : b = PR.mate ⟨x, hx⟩ := Subtype.ext (e.trans hPR_eq.symm); rwa [← this]),
                 fun h => Or.inr ⟨PR.mate ⟨x, hx⟩, h, hPR_eq⟩⟩
        rw [h1, h2]; exact hCsep ⟨x, hx⟩

/-- Helper: if `M` splits into two disjoint bases and `F` is tight (`F.card = 2 * M.rank F`),
then `F` splits into two disjoint bases of `matroidRestrict M F`. -/
theorem exists_two_bases_of_tight {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (F : Finset α)
    (hsplit : ∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ)
    (htight : F.card = 2 * M.rank F) :
    ∃ A₀ A₁ : Finset {x : α // x ∈ F},
      (matroidRestrict M F).IsBasis A₀ Finset.univ ∧
      (matroidRestrict M F).IsBasis A₁ Finset.univ ∧
      Disjoint A₀ A₁ ∧ A₀ ∪ A₁ = Finset.univ := by
  obtain ⟨B₀, B₁, hB₀, hB₁, hd, hu⟩ := hsplit
  let A₀ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₀
  let A₁ : Finset {x : α // x ∈ F} := Finset.univ.filter fun e => e.1 ∈ B₁
  have hle0 : A₀.card ≤ M.rank F := by
    have hi : M.Indep (A₀.image Subtype.val) := M.indep_subset (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₀.2.1
    calc A₀.card = (A₀.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank F := M.card_le_rank (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) hi
  have hle1 : A₁.card ≤ M.rank F := by
    have hi : M.Indep (A₁.image Subtype.val) := M.indep_subset (fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₁.2.1
    calc A₁.card = (A₁.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ M.rank F := M.card_le_rank (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩; exact e.2) hi
  have hAd : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun e _ h0 h1 => Finset.disjoint_left.mp hd h0 h1
  have hAu : A₀ ∪ A₁ = Finset.univ := by
    ext e; simp only [Finset.mem_union, A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.mem_union.mp (hu ▸ Finset.mem_univ e.1)
  have hsum : A₀.card + A₁.card = F.card := by
    rw [← Finset.card_union_of_disjoint hAd, hAu, Finset.card_univ, Fintype.card_coe]
  have hr : (matroidRestrict M F).rank Finset.univ = M.rank F := by
    rw [matroidRestrict_rank, show (Finset.univ : Finset {x : α // x ∈ F}).image Subtype.val = F by ext x; simp]
  refine ⟨A₀, A₁,
    ((matroidRestrict M F).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (M.indep_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₀.2.1)).mpr (by rw [hr]; omega),
    ((matroidRestrict M F).isBasis_iff_card_eq_rank (Finset.subset_univ _)
      (M.indep_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩; exact (Finset.mem_filter.mp he).2) hB₁.2.1)).mpr (by rw [hr]; omega),
    hAd, hAu⟩

/-- **Helium B3 Theorem 1 — Universal Rank-2 Matroid Gluing (`rank2_universal_gluing`):**
If a finite matroid `M` on `2r` elements partitions into two bases, has a tight rank-2 flat `F`
(`|F| = 4`, `r(F) = 2`), and the contraction `M / F` is good, then `M` is good. -/
theorem rank2_universal_gluing {α : Type*} [Fintype α] [DecidableEq α]
    (M : FinMatroid α) (F : Finset α)
    (hcard_tot : Fintype.card α = 2 * M.rank Finset.univ)
    (hsplit : ∃ B₀ B₁ : Finset α, M.IsBasis B₀ Finset.univ ∧ M.IsBasis B₁ Finset.univ ∧
      Disjoint B₀ B₁ ∧ B₀ ∪ B₁ = Finset.univ)
    (hF_card : F.card = 4) (hF_rank : M.rank F = 2)
    (hcontract_good : IsGoodMatroid (matroidContract M F)) :
    IsGoodMatroid M :=
  rank2_universal_gluing_clean M F hcard_tot hF_card hF_rank
    (exists_two_bases_of_tight M F hsplit (by omega)) hcontract_good

end Rank2Gluing

end DATG.Targets.Woodall.ExactK3

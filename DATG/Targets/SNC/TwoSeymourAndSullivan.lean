/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import DATG.Core.PlanarDuality
import DATG.Core.DirectedConnectivity
import DATG.Core.DirectedTreewidth
import DATG.Core.SpectralPerron
import DATG.Targets.SNC
import Mathlib.Tactic

/-!
# DATG.Targets.SNC.TwoSeymourAndSullivan — Sink-Free Two-Seymour-Vertices, Weighted / Eulerian / Perron-Spectral Sullivan, and Oriented Split Sullivan

Open SNC-sibling conjecture closures built on `DATG.Core.GaloisResidual`, `DATG.Core.PlanarDuality`,
`DATG.Core.DirectedConnectivity`, `DATG.Core.DirectedTreewidth`, `DATG.Core.SpectralPerron`, and
`DATG.Targets.SNC`:

1. **Section 1 — Underlying Graphs, Simple Planar Edge Bound, Partial-`k`-Tree Edge Bound, & Mader's
   `$K_5$-Minor-Free` Edge Bound (`|E| ≤ 3|V| - 6`):**
   - `underlyingGraph`, `HasK5Minor`, `K5MinorFree`.
   - `simple_planar_numEdges_le_three_sub_six` and `planar_subgraph_edgeFinset_card_le`.
   - `isPartialKTree_edgeFinset_card_le` and self-contained `k5MinorFree_edgeFinset_card_le`
     (Mader 1968).
2. **Section 2 — Theorem 2.1 (Sink-Free Two-Seymour-Vertices Theorem):**
   - `IsSeymourVertex`, `IsSullivanVertex`.
   - `sinkFree_two_seymour_of_two_deg_le_two` & `sinkFree_two_seymour_of_arc_bound`: every finite
     sink-free oriented graph with at least two vertices of out-degree `≤ 2` (or `|A| ≤ 3|V| - 3`)
     has at least `2` distinct Seymour vertices.
   - `planar_sinkFree_two_seymour`, `planar_deltaOut_two_six_seymour` (`≥ 6` Seymour vertices when
     `δ⁺ ≥ 2`), `k5MinorFree_sinkFree_two_seymour`, `partialThreeTree_sinkFree_two_seymour`, and
     `multiTerminalSCC_seymour_vertices` (`≥ t` Seymour vertices when condensation has `t` terminal
     SCCs).
3. **Section 3 — Theorem 2.2 (Real-Weighted Sub-Balanced / All-Degree Eulerian Sullivan &
   Perron-Spectral SNC):**
   - `weighted_subBalanced_sullivan`, `weighted_inLeOut_sullivan`, `eulerian_sullivan_all_deg`.
   - `perron_spectral_snc`: on every finite strongly connected oriented graph (`|V| ≥ 2`), the
     positive right Perron eigenvector `w` satisfies `∃ v, ρ(D) * w v ≤ w(N⁺⁺(v))`.
4. **Section 4 — Theorem 2.3 (Oriented Split Sullivan & Explicit 12-Vertex Core-Localization
   Refutation):**
   - `IsOrientedSplit`, `split_sullivan_of_sourceCore`, `split_sullivan_of_transitiveCore`,
     `split_sullivan_of_card_le_three`, `split_sullivan_sourceCore_and_le_three`.
   - `split12_core_sullivan_refutation`: explicit 12-vertex source-free (`δ⁻ ≥ 1`) oriented split
     graph (`|Y| = 4, |X| = 8`) where every `y ∈ Y` has exact Sullivan deficit `(-1, -2, -2, -1)`.
-/

namespace DATG.Targets.SNC.TwoSeymourAndSullivan

open Finset
open scoped BigOperators Classical Matrix

open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.PlanarDuality
open DATG.Core.DirectedConnectivity
open DATG.Core.DirectedTreewidth
open DATG.Core.SpectralPerron
open DATG.Targets.SNC

/-! ## Section 1: Underlying Graphs, Planar / Partial-`k`-Tree / `$K_5$-Minor-Free` Edge Bounds -/

section SparseHostEdgeBounds

/-- Underlying simple undirected graph of a loopless `Coverage.Digraph`. -/
def underlyingGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => h.elim (D.loopless v) (D.loopless v)⟩

/-- `G` contains a `K_5` graph minor (`HasMinor G (⊤ : SimpleGraph (Fin 5))`). -/
def HasK5Minor {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  HasMinor G (⊤ : SimpleGraph (Fin 5))

/-- `G` is `$K_5$-minor-free`. -/
def K5MinorFree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ¬ HasK5Minor G

/-- In any oriented graph, the number of directed arcs equals the number of underlying undirected
edges. -/
lemma oriented_arcFinset_card_eq_underlying_edgeFinset_card {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : IsOriented D) :
    (arcFinset D).card = (underlyingGraph D).edgeFinset.card := by
  refine Finset.card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · intro e he
    have hadj : D.adj e.1 e.2 := (Finset.mem_filter.mp he).2
    exact SimpleGraph.mem_edgeFinset.mpr (Or.inl hadj)
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : D.adj e₁.1 e₁.2 := (Finset.mem_filter.mp he₁).2
    have h2 : D.adj e₂.1 e₂.2 := (Finset.mem_filter.mp he₂).2
    rcases Sym2.eq_iff.mp heq with ⟨h11, h22⟩ | ⟨h12, h21⟩
    · exact Prod.ext h11 h22
    · exact False.elim (hOr e₁.1 e₁.2 h1 (h12 ▸ h21 ▸ h2))
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hadj : D.adj u v ∨ D.adj v u := SimpleGraph.mem_edgeFinset.mp he
      rcases hadj with huv | hvu
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩, Sym2.eq_swap⟩

lemma sum_outN_card_eq_arcFinset_card {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∑ v : V, (D.outN {v}).card = (arcFinset D).card := by
  have h1 : ∀ v : V, (D.outN {v}).card = ((arcFinset D).filter fun e => e.1 = v).card := by
    intro v
    refine Finset.card_bij (fun w _ => (v, w)) ?_ ?_ ?_
    · intro w hw
      have hvw : D.adj v w := by simpa [Digraph.mem_outN] using hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, rfl⟩
    · intro _ _ _ _ h; exact congrArg Prod.snd h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨harc, rfl⟩
      exact ⟨e.2, by simpa [Digraph.mem_outN] using (Finset.mem_filter.mp harc).2, rfl⟩
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

lemma sum_inN_card_eq_arcFinset_card {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    ∑ v : V, (D.inN {v}).card = (arcFinset D).card := by
  have h1 : ∀ v : V, (D.inN {v}).card = ((arcFinset D).filter fun e => e.2 = v).card := by
    intro v
    refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
    · intro u hu
      have huv : D.adj u v := by simpa [Digraph.mem_inN] using hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
    · intro _ _ _ _ h; exact congrArg Prod.fst h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨harc, rfl⟩
      exact ⟨e.1, by simpa [Digraph.mem_inN] using (Finset.mem_filter.mp harc).2, rfl⟩
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]

/-! ### Simple Planar Edge Bound (`E ≤ 3V - 6` for `V ≥ 3`, Connected or Disconnected) -/

private lemma simpleMap_numEdges_eq_toSimpleGraph_card {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) :
    M.numEdges = M.toSimpleGraph.edgeFinset.card := by
  unfold CombMap.numEdges numOrbits
  rw [← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun e : M.Edge =>
    (⟨Quotient.lift (fun d : D => s(M.vertOf d, M.vertOf (M.α d))) (fun x y h => by
      obtain ⟨k, hk⟩ := h
      have hpow : ∀ m : ℤ, (M.α ^ m) x = x ∨ (M.α ^ m) x = M.α x := by
        intro m
        induction m using Int.induction_on with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
          rcases ih with h1 | h1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [h1, M.α_invol])
        | pred n ih =>
          rw [show -(n : ℤ) - 1 = (-1 : ℤ) + -(n : ℤ) by omega, zpow_add, zpow_neg_one,
            Equiv.Perm.mul_apply, M.α_inv]
          rcases ih with h1 | h1
          · exact Or.inr (by rw [h1])
          · exact Or.inl (by rw [h1, M.α_invol])
      rcases hpow k with h1 | h1
      · have : y = x := hk.symm.trans h1; subst this; rfl
      · have : y = M.α x := hk.symm.trans h1; subst this
        rw [M.α_invol, Sym2.eq_swap]) e, by
      obtain ⟨d, rfl⟩ := orbitOf_surjective M.α e
      exact SimpleGraph.mem_edgeFinset.mpr ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, rfl, rfl⟩)⟩ :
      {e : Sym2 M.Vertex // e ∈ M.toSimpleGraph.edgeFinset})) ⟨?_, ?_⟩
  · intro e₁ e₂ h
    obtain ⟨d₁, rfl⟩ := orbitOf_surjective M.α e₁
    obtain ⟨d₂, rfl⟩ := orbitOf_surjective M.α e₂
    have hval := congrArg Subtype.val h
    change s(M.vertOf d₁, M.vertOf (M.α d₁)) = s(M.vertOf d₂, M.vertOf (M.α d₂)) at hval
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hd : d₁ = d₂ := hS.2 d₁ d₂ h1 h2
      rw [hd]
    · have hd : d₁ = M.α d₂ := hS.2 d₁ (M.α d₂) h1 (by rwa [M.α_invol])
      rw [hd]
      exact orbitOf_eq_iff.mpr (sameCycle_apply M.α d₂).symm
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨d, hu, hv⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (SimpleGraph.mem_edgeFinset.mp he)
      refine ⟨M.edgeOf d, Subtype.ext ?_⟩
      change s(M.vertOf d, M.vertOf (M.α d)) = s(u, v)
      rw [hu, hv]

private lemma simpleMap_two_mul_numEdges_le_choose {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) :
    2 * M.numEdges ≤ M.numVertices * (M.numVertices - 1) := by
  rw [simpleMap_numEdges_eq_toSimpleGraph_card M hS]
  have hdeg : ∀ v : M.Vertex, M.toSimpleGraph.degree v ≤ M.numVertices - 1 := fun v => by
    have hsub : M.toSimpleGraph.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      exact Finset.mem_erase.mpr ⟨(M.toSimpleGraph.ne_of_adj hadj).symm, Finset.mem_univ w⟩
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hcard
    exact hcard
  have hhs := M.toSimpleGraph.sum_degrees_eq_twice_card_edges
  calc 2 * M.toSimpleGraph.edgeFinset.card
      = ∑ v : M.Vertex, M.toSimpleGraph.degree v := hhs.symm
    _ ≤ ∑ _v : M.Vertex, (M.numVertices - 1) := Finset.sum_le_sum fun v _ => hdeg v
    _ = M.numVertices * (M.numVertices - 1) := by
        simp [CombMap.numVertices, numOrbits]

private lemma σ_fix_of_deg_le_one {D : Type*} [Fintype D] [DecidableEq D]
    {M : CombMap D} {v : M.Vertex} (hv : M.vertexDeg v ≤ 1) {d : D} (hd : M.vertOf d = v) :
    M.σ d = d := by
  have h1 : d ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
  have h2 : M.σ d ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitOf_apply M.σ d).trans hd⟩
  exact Finset.card_le_one.mp hv _ h2 _ h1

/-- **Universal Simple Planar Edge Bound (`E ≤ 3V - 6` for `V ≥ 3`, Connected or Disconnected):**
Every finite simple planar combinatorial map with `3 ≤ M.numVertices` satisfies
`M.numEdges ≤ 3 * M.numVertices - 6`. -/
theorem simple_planar_numEdges_le_three_sub_six.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → 3 ≤ M.numVertices →
      M.numEdges ≤ 3 * M.numVertices - 6 := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap → 3 ≤ M.numVertices →
      M.numEdges ≤ 3 * M.numVertices - 6 from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS hV3
    by_cases hV4 : M.numVertices ≤ 4
    · have hc := simpleMap_two_mul_numEdges_le_choose M hS
      have hcases : M.numVertices = 3 ∨ M.numVertices = 4 := by omega
      rcases hcases with hVeq | hVeq <;> rw [hVeq] at hc ⊢ <;> omega
    · have hV5 : 5 ≤ M.numVertices := by omega
      have hne : Nonempty D := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        have hV0 : M.numVertices = 0 := by
          unfold CombMap.numVertices numOrbits
          exact Fintype.card_eq_zero_iff.mpr ⟨fun q => by
            obtain ⟨d, _⟩ := orbitOf_surjective M.σ q
            exact hempty.elim d⟩
        omega
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hb := M.simple_planar_edge_bound hconn hP (M.simple_faceDeg_ge_three hS hmin)
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := σ_fix_of_deg_le_one (by omega) hd₀
          have hne_d0 : d₀ ≠ M.α d₀ := (M.α_ne d₀).symm
          let M' := M.deleteEdge d₀
          have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hE' : M'.numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
          have hdrop := numOrbits_spliceOutPair M.σ hne_d0
          have hVdrop : M'.numVertices + 1 ≤ M.numVertices ∧ M.numVertices ≤ M'.numVertices + 2 := by
            have hdrop' : (M.numVertices : ℤ) - (M'.numVertices : ℤ) =
                if M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ then 2
                else if (M.σ d₀ = d₀ ∧ M.σ (M.α d₀) ≠ M.α d₀) ∨
                        (M.σ d₀ ≠ d₀ ∧ M.σ (M.α d₀) = M.α d₀) ∨
                        (M.σ d₀ = M.α d₀ ∧ M.σ (M.α d₀) = d₀) then 1
                else 0 := hdrop
            by_cases hfix1 : M.σ (M.α d₀) = M.α d₀
            · rw [ite_eq_left ⟨hσ0, hfix1⟩] at hdrop'; omega
            · rw [ite_eq_right (fun h => hfix1 h.2), ite_eq_left (Or.inl ⟨hσ0, hfix1⟩)] at hdrop'; omega
          have hih := ih _ hcard_lt M' rfl (M.isPlanarMap_deleteEdge hP d₀)
            (M.isSimpleMap_deleteEdge hS d₀) (by omega)
          omega
      · have hpos_c : 1 ≤ M.numComps := by
          obtain ⟨d₀⟩ := hne
          exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
        have hC2 : 2 ≤ M.numComps := by omega
        have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        have hcomp_bound : ∀ c : M.Comp,
            (M.compSub c).numEdges + 5 ≤ 3 * (M.compSub c).numVertices := by
          intro c
          obtain ⟨dc, hdc⟩ := M.compOf_surjective c
          have hSc := M.isSimpleMap_compSub hS c
          have hPc := M.isPlanarMap_compSub hP c
          have hVc2 : 2 ≤ (M.compSub c).numVertices := by
            let x : {d : D // M.compOf d = c} := ⟨dc, hdc⟩
            have hne_v : (M.compSub c).vertOf x ≠ (M.compSub c).vertOf ((M.compSub c).α x) :=
              hSc.1 x
            have hsub : ({(M.compSub c).vertOf x, (M.compSub c).vertOf ((M.compSub c).α x)} :
                Finset (M.compSub c).Vertex).card ≤ Fintype.card (M.compSub c).Vertex :=
              Finset.card_le_univ _
            rw [Finset.card_pair hne_v] at hsub
            exact hsub
          by_cases hVc3 : 3 ≤ (M.compSub c).numVertices
          · have hother : ∃ c' : M.Comp, c' ≠ c := by
              by_contra hall; push Not at hall
              have hsub : Subsingleton M.Comp := ⟨fun a b => (hall a).trans (hall b).symm⟩
              have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
              omega
            obtain ⟨c', hc'ne⟩ := hother
            obtain ⟨d', hd'⟩ := M.compOf_surjective c'
            have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
              rw [← hn]
              exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
                (b := d') fun ⟨x, hx⟩ =>
                  hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
            have hih := ih _ hlt (M.compSub c) rfl hPc hSc hVc3
            omega
          · have hVc_eq : (M.compSub c).numVertices = 2 := by omega
            have hc := simpleMap_two_mul_numEdges_le_choose (M.compSub c) hSc
            rw [hVc_eq] at hc
            omega
        have hsum_le : ∑ c : M.Comp, ((M.compSub c).numEdges + 5) ≤
            ∑ c : M.Comp, 3 * (M.compSub c).numVertices :=
          Finset.sum_le_sum fun c _ => hcomp_bound c
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.mul_sum, hEsum, hVsum] at hsum_le
        change M.numEdges + M.numComps * 5 ≤ 3 * M.numVertices at hsum_le
        omega

/-- Every spanning subgraph `H ≤ M.toSimpleGraph` of a simple planar combinatorial map with
`3 ≤ |V(M)|` has at most `3 * |V(M)| - 6` edges. -/
theorem planar_subgraph_edgeFinset_card_le {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hV3 : 3 ≤ Fintype.card M.Vertex) {H : SimpleGraph M.Vertex} (hle : H ≤ M.toSimpleGraph) :
    H.edgeFinset.card ≤ 3 * Fintype.card M.Vertex - 6 := by
  have hsub : H.edgeFinset ⊆ M.toSimpleGraph.edgeFinset :=
    SimpleGraph.edgeFinset_mono hle
  calc H.edgeFinset.card
      ≤ M.toSimpleGraph.edgeFinset.card := Finset.card_le_card hsub
    _ = M.numEdges := (simpleMap_numEdges_eq_toSimpleGraph_card M hS).symm
    _ ≤ 3 * M.numVertices - 6 := simple_planar_numEdges_le_three_sub_six M hP hS hV3

/-! ### Partial-`k`-Tree Edge Bound (`|E| ≤ k * |V| - k * (k + 1) / 2`) -/

/-- Every partial `3`-tree on `|V| ≥ 3` vertices has at most `3 * |V| - 6` edges. -/
theorem partialThreeTree_edgeFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h3 : IsPartialKTree G 3) (hV3 : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  have hpeel : ∀ (m : ℕ) (S : Finset V), S.card = m → 3 ≤ m →
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ 3 * m - 6 := by
    intro m
    induction m with
    | zero => intro _ _ h3m; omega
    | succ m ih =>
      intro S hSc h3m
      by_cases hm3 : m < 3
      · have hS3 : S.card = 3 := by omega
        have hle : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ 3 := by
          have hsub : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) ⊆
              (S.offDiag).image (fun p => s(p.1, p.2)) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
            induction e using Sym2.ind with
            | h u v =>
              have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
              exact Finset.mem_image.mpr ⟨(u, v),
                Finset.mem_offDiag.mpr ⟨heS u (Sym2.mem_mk_left _ _),
                  heS v (Sym2.mem_mk_right _ _), huv⟩, rfl⟩
          have hdeg : ∀ u ∈ S, (S.filter (G.Adj u)).card ≤ 2 := fun u hu => by
            have hsub' : S.filter (G.Adj u) ⊆ S.erase u := fun w hw => by
              rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
              exact Finset.mem_erase.mpr ⟨(G.ne_of_adj huw).symm, hwS⟩
            have hc := Finset.card_le_card hsub'
            rw [Finset.card_erase_of_mem hu, hS3] at hc; exact hc
          -- Direct double counting on `S`: `2 * |E(S)| = ∑_{u ∈ S} deg_S(u) ≤ 3 * 2 = 6`.
          have h2 : 2 * (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤
              ∑ u ∈ S, (S.filter (G.Adj u)).card := by
            have hcard_pair : ∀ e ∈ (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S),
                (S.filter fun u => u ∈ e).card = 2 := by
              intro e he
              rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
              induction e using Sym2.ind with
              | h a b =>
                have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp heG)
                have hEq : S.filter (fun u => u ∈ s(a, b)) = {a, b} := by
                  ext u; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
                    Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨h.elim
                    (fun hu => hu ▸ heS a (Sym2.mem_mk_left _ _))
                    (fun hu => hu ▸ heS b (Sym2.mem_mk_right _ _)), h⟩⟩
                rw [hEq, Finset.card_pair hab]
            calc 2 * (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card
                = ∑ e ∈ (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S), 2 := by
                    simp [mul_comm]
              _ = ∑ e ∈ (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S),
                    (S.filter fun u => u ∈ e).card :=
                    Finset.sum_congr rfl fun e he => (hcard_pair e he).symm
              _ = ∑ u ∈ S, ((G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).filter
                    fun e => u ∈ e).card := by
                    simp only [Finset.card_filter]
                    rw [Finset.sum_comm]
              _ ≤ ∑ u ∈ S, (S.filter (G.Adj u)).card := by
                    refine Finset.sum_le_sum fun u hu => ?_
                    refine Finset.card_le_card_of_injOn
                      (fun e => if h : ∃ w, e = s(u, w) then h.choose else u)
                      (fun e he => ?_) (fun e₁ he₁ e₂ he₂ heq => ?_)
                    · rcases Finset.mem_filter.mp he with ⟨he1, hue⟩
                      rcases Finset.mem_filter.mp he1 with ⟨heG, heS⟩
                      have hex : ∃ w, e = s(u, w) := by
                        induction e using Sym2.ind with
                        | h a b =>
                          rcases Sym2.mem_iff.mp hue with rfl | rfl
                          · exact ⟨b, rfl⟩
                          · exact ⟨a, Sym2.eq_swap⟩
                      simp only [hex, ↓reduceDIte]
                      have heq_e := hex.choose_spec
                      have huw : G.Adj u hex.choose := by
                        rw [heq_e] at heG; exact SimpleGraph.mem_edgeFinset.mp heG
                      have hw_mem : ∀ w : V, e = s(u, w) → w ∈ e := fun w hw =>
                        hw ▸ Sym2.mem_mk_right u w
                      have hwS : hex.choose ∈ S := heS hex.choose (hw_mem hex.choose heq_e)
                      exact Finset.mem_filter.mpr ⟨hwS, huw⟩
                    · rcases Finset.mem_filter.mp he₁ with ⟨_, hu1⟩
                      rcases Finset.mem_filter.mp he₂ with ⟨_, hu2⟩
                      have hex1 : ∃ w, e₁ = s(u, w) := by
                        induction e₁ using Sym2.ind with
                        | h a b =>
                          rcases Sym2.mem_iff.mp hu1 with rfl | rfl
                          · exact ⟨b, rfl⟩
                          · exact ⟨a, Sym2.eq_swap⟩
                      have hex2 : ∃ w, e₂ = s(u, w) := by
                        induction e₂ using Sym2.ind with
                        | h a b =>
                          rcases Sym2.mem_iff.mp hu2 with rfl | rfl
                          · exact ⟨b, rfl⟩
                          · exact ⟨a, Sym2.eq_swap⟩
                      simp only [hex1, hex2, ↓reduceDIte] at heq
                      rw [hex1.choose_spec, hex2.choose_spec, heq]
          have hsum_le : ∑ u ∈ S, (S.filter (G.Adj u)).card ≤ 6 := by
            calc ∑ u ∈ S, (S.filter (G.Adj u)).card
                ≤ ∑ _u ∈ S, 2 := Finset.sum_le_sum hdeg
              _ = 6 := by simp [hS3]
          omega
        omega
      · have hm_ge3 : 3 ≤ m := by omega
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨z, hzS, hzdeg⟩ := isPartialKTree_degenerate h3 S hSne
        let S' := S.erase z
        have hS'c : S'.card = m := by rw [Finset.card_erase_of_mem hzS, hSc]; simp
        have hih := ih S' hS'c hm_ge3
        have hpart : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) ⊆
            (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S') ∪
              (S.filter (G.Adj z)).image (fun w => s(z, w)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
          by_cases hze : z ∈ e
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
            induction e using Sym2.ind with
            | h a b =>
              have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
              rcases Sym2.mem_iff.mp hze with rfl | rfl
              · exact ⟨b, Finset.mem_filter.mpr ⟨heS b (Sym2.mem_mk_right _ _), hab⟩, rfl⟩
              · exact ⟨a, Finset.mem_filter.mpr ⟨heS a (Sym2.mem_mk_left _ _), hab.symm⟩,
                  Sym2.eq_swap⟩
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heG, fun v hv =>
              Finset.mem_erase.mpr ⟨fun hvz => hze (hvz ▸ hv), heS v hv⟩⟩)
        have hcard := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        have himg : ((S.filter (G.Adj z)).image (fun w => s(z, w))).card ≤ (S.filter (G.Adj z)).card :=
          Finset.card_image_le
        omega
  have hall := hpeel (Fintype.card V) Finset.univ Finset.card_univ hV3
  have hfilt : (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ (Finset.univ : Finset V)) =
      G.edgeFinset := by ext e; simp
  rwa [hfilt] at hall

/-! ### Self-Contained Mader's Theorem (1968): `K5MinorFree G → |E(G)| ≤ 3|V| - 6` -/

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce (({x} : Finset V) : Set V)).Connected := by
  have : Nonempty {z : V // z ∈ (({x} : Finset V) : Set V)} := ⟨⟨x, by simp⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have hu' : u = x := by simpa using hu
  have hv' : v = x := by simpa using hv
  have heq : (⟨u, hu⟩ : {z : V // z ∈ (({x} : Finset V) : Set V)}) = ⟨v, hv⟩ :=
    Subtype.ext (hu'.trans hv'.symm)
  rw [heq]

private lemma hasK5Minor_of_clique5 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : Finset V} (hQ5 : Q.card = 5)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.Adj u v) :
    HasK5Minor G := by
  let e : Fin 5 ≃ {v : V // v ∈ Q} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ5])).symm
  refine ⟨fun i => {(e i).1}, fun _ => Finset.singleton_nonempty _, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_singleton]
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  · intro i
    exact connected_singleton G (e i).1
  · intro i j hij
    refine ⟨(e i).1, Finset.mem_singleton_self _, (e j).1, Finset.mem_singleton_self _,
      hclique (e i).1 (e i).2 (e j).1 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))⟩

private lemma exists_subgraph_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {m : ℕ} (hm : m ≤ G.edgeFinset.card) :
    ∃ G₀ : SimpleGraph V, G₀ ≤ G ∧ G₀.edgeFinset.card = m := by
  induction hd : G.edgeFinset.card - m generalizing G with
  | zero => exact ⟨G, le_rfl, by omega⟩
  | succ d ih =>
    have hpos : 0 < G.edgeFinset.card := by omega
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
    let G' : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ s(u, v) ≠ e₀
        symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun v ⟨h1, _⟩ => G.loopless.irrefl v h1⟩ }
    have hG'le : G' ≤ G := fun _ _ h => h.1
    have hG'edges : G'.edgeFinset = G.edgeFinset.erase e₀ := by
      ext e
      induction e using Sym2.ind with
      | h u v =>
        simp [G', SimpleGraph.mem_edgeFinset, and_comm]
    have hG'card : G'.edgeFinset.card = G.edgeFinset.card - 1 := by
      rw [hG'edges, Finset.card_erase_of_mem he₀]
    obtain ⟨G₀, h0le, h0c⟩ := ih G'
      (by convert (show m ≤ G'.edgeFinset.card by rw [hG'card]; omega))
      (by convert (show G'.edgeFinset.card - m = d by rw [hG'card]; omega))
    exact ⟨G₀, h0le.trans hG'le, h0c⟩

private lemma sym2_map_val_pmap_mk {V : Type*} {p : V → Prop} {e : Sym2 V} (he : ∀ v ∈ e, p v) :
    Sym2.map Subtype.val (e.pmap Subtype.mk he) = e := by
  induction e using Sym2.ind with
  | h a b => rfl

private lemma innerEdges_card_eq_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
      (G.induce (S : Set V)).edgeFinset.card := by
  refine Finset.card_bij
    (fun e he =>
      e.pmap Subtype.mk (fun v hv => (Finset.mem_filter.mp he).2 v hv))
    ?_ ?_ ?_
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, heS⟩
    induction e using Sym2.ind with
    | h u v =>
      have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp heG
      exact SimpleGraph.mem_edgeFinset.mpr huv
  · intro e₁ he₁ e₂ he₂ heq
    have hmap := congrArg (Sym2.map Subtype.val) heq
    rwa [sym2_map_val_pmap_mk, sym2_map_val_pmap_mk] at hmap
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
      have hadj : G.Adj u.1 v.1 := SimpleGraph.mem_edgeFinset.mp he
      refine ⟨s(u.1, v.1), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun x hx => by
        rcases Sym2.mem_iff.mp hx with rfl | rfl; exact u.2; exact v.2⟩, rfl⟩

private lemma connected_insert_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Finset V} {s : V}
    (hK : (G.induce (K : Set V)).Connected)
    (hadj : ∃ w ∈ K, G.Adj s w) :
    (G.induce ((insert s K : Finset V) : Set V)).Connected := by
  have : Nonempty {x : V // x ∈ (insert s K : Finset V)} :=
    ⟨⟨s, Finset.mem_insert_self s K⟩⟩
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  obtain ⟨w₀, hw₀K, hsw₀⟩ := hadj
  let inc : G.induce (K : Set V) →g G.induce ((insert s K : Finset V) : Set V) :=
    ⟨fun z => ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun h => h⟩
  have hto_w0 : ∀ x : V, ∀ hx : x ∈ (insert s K : Finset V),
      (G.induce ((insert s K : Finset V) : Set V)).Reachable ⟨x, hx⟩
        ⟨w₀, Finset.mem_insert_of_mem hw₀K⟩ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxK
    · exact SimpleGraph.Adj.reachable hsw₀
    · exact (hK.preconnected ⟨x, hxK⟩ ⟨w₀, hw₀K⟩).map inc
  exact (hto_w0 u hu).trans (hto_w0 v hv).symm

private lemma induce_component_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V) {o : V} (ho : o ∈ W) :
    let K : Finset V := W.filter fun w =>
      ∃ hw : w ∈ W, (G.induce (W : Set V)).Reachable ⟨o, ho⟩ ⟨w, hw⟩
    (G.induce (K : Set V)).Connected := by
  intro K
  have hoK : o ∈ K := Finset.mem_filter.mpr ⟨ho, ho, SimpleGraph.Reachable.refl _⟩
  have : Nonempty {x : V // x ∈ K} := ⟨⟨o, hoK⟩⟩
  have hwalk_in : ∀ (x y : {z : V // z ∈ W}),
      (G.induce (W : Set V)).Walk x y →
      y = ⟨o, ho⟩ →
      ∀ hxK : x.1 ∈ K,
        (G.induce (K : Set V)).Reachable ⟨x.1, hxK⟩ ⟨o, hoK⟩ := by
    intro x y p
    induction p with
    | @nil a =>
      intro hy haK
      have ha_eq : (⟨a.1, haK⟩ : {z : V // z ∈ K}) = ⟨o, hoK⟩ :=
        Subtype.ext (congrArg (fun z : {z : V // z ∈ W} => z.1) hy)
      rw [ha_eq]
    | @cons a b c hab q ih =>
      intro hc haK
      subst hc
      have hbK : b.1 ∈ K := Finset.mem_filter.mpr ⟨b.2, b.2, ⟨q.reverse⟩⟩
      have habK : (G.induce (K : Set V)).Adj ⟨a.1, haK⟩ ⟨b.1, hbK⟩ := hab
      exact (SimpleGraph.Adj.reachable habK).trans (ih rfl hbK)
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩
  have huW : u ∈ W := (Finset.mem_filter.mp hu).1
  have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
  obtain ⟨pu⟩ := (Finset.mem_filter.mp hu).2.2.symm
  obtain ⟨pv⟩ := (Finset.mem_filter.mp hv).2.2.symm
  exact (hwalk_in ⟨u, huW⟩ ⟨o, ho⟩ pu rfl hu).trans (hwalk_in ⟨v, hvW⟩ ⟨o, ho⟩ pv rfl hv).symm

private lemma k5_minor_of_five_branches {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B₀ B₁ B₂ B₃ B₄ : Finset V)
    (hne0 : B₀.Nonempty) (hne1 : B₁.Nonempty) (hne2 : B₂.Nonempty) (hne3 : B₃.Nonempty) (hne4 : B₄.Nonempty)
    (hd01 : Disjoint B₀ B₁) (hd02 : Disjoint B₀ B₂) (hd03 : Disjoint B₀ B₃) (hd04 : Disjoint B₀ B₄)
    (hd12 : Disjoint B₁ B₂) (hd13 : Disjoint B₁ B₃) (hd14 : Disjoint B₁ B₄)
    (hd23 : Disjoint B₂ B₃) (hd24 : Disjoint B₂ B₄) (hd34 : Disjoint B₃ B₄)
    (hc0 : (G.induce (B₀ : Set V)).Connected) (hc1 : (G.induce (B₁ : Set V)).Connected)
    (hc2 : (G.induce (B₂ : Set V)).Connected) (hc3 : (G.induce (B₃ : Set V)).Connected)
    (hc4 : (G.induce (B₄ : Set V)).Connected)
    (ha01 : ∃ x ∈ B₀, ∃ y ∈ B₁, G.Adj x y) (ha02 : ∃ x ∈ B₀, ∃ y ∈ B₂, G.Adj x y)
    (ha03 : ∃ x ∈ B₀, ∃ y ∈ B₃, G.Adj x y) (ha04 : ∃ x ∈ B₀, ∃ y ∈ B₄, G.Adj x y)
    (ha12 : ∃ x ∈ B₁, ∃ y ∈ B₂, G.Adj x y) (ha13 : ∃ x ∈ B₁, ∃ y ∈ B₃, G.Adj x y)
    (ha14 : ∃ x ∈ B₁, ∃ y ∈ B₄, G.Adj x y) (ha23 : ∃ x ∈ B₂, ∃ y ∈ B₃, G.Adj x y)
    (ha24 : ∃ x ∈ B₂, ∃ y ∈ B₄, G.Adj x y) (ha34 : ∃ x ∈ B₃, ∃ y ∈ B₄, G.Adj x y) :
    HasK5Minor G := by
  let br : Fin 5 → Finset V := ![B₀, B₁, B₂, B₃, B₄]
  have hsym : ∀ {A B : Finset V}, (∃ x ∈ A, ∃ y ∈ B, G.Adj x y) → (∃ x ∈ B, ∃ y ∈ A, G.Adj x y) :=
    fun ⟨x, hx, y, hy, hxy⟩ => ⟨y, hy, x, hx, hxy.symm⟩
  refine ⟨br, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hne0
    · exact hne1
    · exact hne2
    · exact hne3
    · exact hne4
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hd01
    · exact hd02
    · exact hd03
    · exact hd04
    · exact hd01.symm
    · exact False.elim (hij rfl)
    · exact hd12
    · exact hd13
    · exact hd14
    · exact hd02.symm
    · exact hd12.symm
    · exact False.elim (hij rfl)
    · exact hd23
    · exact hd24
    · exact hd03.symm
    · exact hd13.symm
    · exact hd23.symm
    · exact False.elim (hij rfl)
    · exact hd34
    · exact hd04.symm
    · exact hd14.symm
    · exact hd24.symm
    · exact hd34.symm
    · exact False.elim (hij rfl)
  · intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · exact hc4
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact ha01
    · exact ha02
    · exact ha03
    · exact ha04
    · exact hsym ha01
    · exact False.elim (hij rfl)
    · exact ha12
    · exact ha13
    · exact ha14
    · exact hsym ha02
    · exact hsym ha12
    · exact False.elim (hij rfl)
    · exact ha23
    · exact ha24
    · exact hsym ha03
    · exact hsym ha13
    · exact hsym ha23
    · exact False.elim (hij rfl)
    · exact ha34
    · exact hsym ha04
    · exact hsym ha14
    · exact hsym ha24
    · exact hsym ha34
    · exact False.elim (hij rfl)

private lemma k5_mader_deg5_contradiction {n : ℕ} (G₀ : SimpleGraph (Fin n))
    (hfree₀ : K5MinorFree G₀)
    (hcomm3 : ∀ u v : Fin n, G₀.Adj u v → 3 ≤ (G₀.neighborFinset u ∩ G₀.neighborFinset v).card)
    (hno_cut3 : ∀ S A B : Finset (Fin n),
      S.card = 3 → A.Nonempty → B.Nonempty →
      Disjoint S A → Disjoint S B → Disjoint A B →
      S ∪ A ∪ B = Finset.univ →
      ∃ x ∈ A, ∃ y ∈ B, G₀.Adj x y)
    {v : Fin n} (hv5 : G₀.degree v = 5) : False := by
  let N := G₀.neighborFinset v
  have hN5 : N.card = 5 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv5
  have hv_notN : v ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  have hnon_le1 : ∀ u ∈ N, ((N.erase u).filter fun w => ¬ G₀.Adj u w).card ≤ 1 := by
    intro u hu
    have hvu : G₀.Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    have hc3 := hcomm3 v u hvu
    have hsub : N ∩ G₀.neighborFinset u ⊆ (N.erase u).filter (G₀.Adj u) := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwN, hwu⟩
      have huw : G₀.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp hwu
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(G₀.ne_of_adj huw).symm, hwN⟩, huw⟩
    have hpos3 := hc3.trans (Finset.card_le_card hsub)
    have hsum : ((N.erase u).filter (G₀.Adj u)).card +
        ((N.erase u).filter fun w => ¬ G₀.Adj u w).card = (N.erase u).card := by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1
      ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [Finset.card_erase_of_mem hu, hN5] at hsum
    omega
  have hno_clique4 : ∀ Q : Finset (Fin n), Q ⊆ N → Q.card = 4 →
      ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬ G₀.Adj x y := by
    intro Q hQN hQ4
    by_contra hall
    push Not at hall
    have hv_notQ : v ∉ Q := fun h => hv_notN (hQN h)
    refine hfree₀ (hasK5Minor_of_clique5 (Q := insert v Q)
      (by rw [Finset.card_insert_of_notMem hv_notQ, hQ4]) fun x hx y hy hxy => ?_)
    rcases Finset.mem_insert.mp hx with rfl | hxQ
    · rcases Finset.mem_insert.mp hy with rfl | hyQ
      · exact False.elim (hxy rfl)
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mp (hQN hyQ)
    · rcases Finset.mem_insert.mp hy with rfl | hyQ
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (hQN hxQ)).symm
      · exact hall x hxQ y hyQ hxy
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  obtain ⟨a, haQ, b, hbQ, hab_ne, hnab⟩ :=
    hno_clique4 (N.erase w₀) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hw₀, hN5])
  have haN : a ∈ N := (Finset.mem_erase.mp haQ).2
  have hbN : b ∈ N := (Finset.mem_erase.mp hbQ).2
  have ha_adj : ∀ w ∈ N, w ≠ a → w ≠ b → G₀.Adj a w := by
    intro w hw hwa hwb
    by_contra hnaw
    have hsub : ({b, w} : Finset (Fin n)) ⊆ (N.erase a).filter fun t => ¬ G₀.Adj a t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab_ne.symm, hbN⟩, hnab⟩
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwa, hw⟩, hnaw⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hwb.symm] at h2
    have := hnon_le1 a haN; omega
  have hb_adj : ∀ w ∈ N, w ≠ a → w ≠ b → G₀.Adj b w := by
    intro w hw hwa hwb
    by_contra hnbw
    have hsub : ({a, w} : Finset (Fin n)) ⊆ (N.erase b).filter fun t => ¬ G₀.Adj b t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hab_ne, haN⟩, fun h => hnab h.symm⟩
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwb, hw⟩, hnbw⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hwa.symm] at h2
    have := hnon_le1 b hbN; omega
  obtain ⟨c, hcEa, d, hdEa, hcd_ne, hncd⟩ :=
    hno_clique4 (N.erase a) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem haN, hN5])
  have hcN : c ∈ N := (Finset.mem_erase.mp hcEa).2
  have hca : c ≠ a := (Finset.mem_erase.mp hcEa).1
  have hdN : d ∈ N := (Finset.mem_erase.mp hdEa).2
  have hda : d ≠ a := (Finset.mem_erase.mp hdEa).1
  have hcb : c ≠ b := fun h => hncd (h ▸ hb_adj d hdN hda (h ▸ hcd_ne.symm))
  have hdb : d ≠ b := fun h => hncd (h ▸ (hb_adj c hcN hca hcb).symm)
  have hrem_pos : 0 < (N \ {a, b, c, d}).card := by
    have hsub : ({a, b, c, d} : Finset (Fin n)) ⊆ N := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact haN; exact hbN; exact hcN; exact hdN
    rw [Finset.card_sdiff_of_subset hsub, hN5]
    have h4 : ({a, b, c, d} : Finset (Fin n)).card ≤ 4 := by
      calc ({a, b, c, d} : Finset (Fin n)).card
          ≤ ({b, c, d} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, d} : Finset (Fin n)).card + 1 + 1 := by linarith [Finset.card_insert_le b {c, d}]
        _ ≤ ({d} : Finset (Fin n)).card + 1 + 1 + 1 := by linarith [Finset.card_insert_le c {d}]
        _ = 4 := by simp
    omega
  obtain ⟨e₀, he₀_mem⟩ := Finset.card_pos.mp hrem_pos
  rcases Finset.mem_sdiff.mp he₀_mem with ⟨he₀N, he₀_not⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he₀_not
  obtain ⟨he₀a, he₀b, he₀c, he₀d⟩ := he₀_not
  have hve₀ : G₀.Adj v e₀ := (SimpleGraph.mem_neighborFinset _ _ _).mp he₀N
  have hvc : G₀.Adj v c := (SimpleGraph.mem_neighborFinset _ _ _).mp hcN
  have hvb : G₀.Adj v b := (SimpleGraph.mem_neighborFinset _ _ _).mp hbN
  have hva : G₀.Adj v a := (SimpleGraph.mem_neighborFinset _ _ _).mp haN
  have hae₀ : G₀.Adj a e₀ := ha_adj e₀ he₀N he₀a he₀b
  have hac : G₀.Adj a c := ha_adj c hcN hca hcb
  have hbe₀ : G₀.Adj b e₀ := hb_adj e₀ he₀N he₀a he₀b
  have hbc : G₀.Adj b c := hb_adj c hcN hca hcb
  have hce₀ : G₀.Adj c e₀ := by
    by_contra hnce₀
    have hsub : ({d, e₀} : Finset (Fin n)) ⊆ (N.erase c).filter fun t => ¬ G₀.Adj c t := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hcd_ne.symm, hdN⟩, hncd⟩
      · rw [Finset.mem_singleton.mp ht']
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he₀c, he₀N⟩, hnce₀⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm he₀d)] at h2
    have := hnon_le1 c hcN; omega
  let forb : Finset (Fin n) := {v, e₀, c, b}
  let W := Finset.univ \ forb
  have hva_ne : v ≠ a := G₀.ne_of_adj hva
  have hve₀_ne : v ≠ e₀ := G₀.ne_of_adj hve₀
  have hvc_ne : v ≠ c := G₀.ne_of_adj hvc
  have hvb_ne : v ≠ b := G₀.ne_of_adj hvb
  have haW : a ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by
    simp [forb, hva_ne.symm, Ne.symm he₀a, hca.symm, hab_ne]⟩
  let A₀ : Finset (Fin n) := W.filter fun w =>
    ∃ hw : w ∈ W, (G₀.induce (W : Set (Fin n))).Reachable ⟨a, haW⟩ ⟨w, hw⟩
  have haA₀ : a ∈ A₀ := Finset.mem_filter.mpr ⟨haW, haW, SimpleGraph.Reachable.refl _⟩
  have hA₀_sub : A₀ ⊆ W := Finset.filter_subset _ _
  have hA₀_conn : (G₀.induce (A₀ : Set (Fin n))).Connected :=
    induce_component_connected G₀ W haW
  have hex_b : ∃ x ∈ A₀, G₀.Adj x b := by
    by_contra hnob
    push Not at hnob
    let S₃ : Finset (Fin n) := {v, e₀, c}
    have hS₃_card : S₃.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hve₀_ne, hvc_ne]), Finset.card_pair he₀c]
    let B₃ := Finset.univ \ (S₃ ∪ A₀)
    have hb_notS₃ : b ∉ S₃ := by simp [S₃, hvb_ne.symm, Ne.symm he₀b, hcb.symm]
    have hb_notA₀ : b ∉ A₀ := fun h => (Finset.mem_sdiff.mp (hA₀_sub h)).2 (by simp [forb])
    have hB₃_ne : B₃.Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b,
      by simp [hb_notS₃, hb_notA₀]⟩⟩
    have hdisj_SA : Disjoint S₃ A₀ := Finset.disjoint_left.mpr fun x hxS hxA => by
      have hxF : x ∈ forb := by
        simp only [S₃, forb, Finset.mem_insert, Finset.mem_singleton] at hxS ⊢
        rcases hxS with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      exact (Finset.mem_sdiff.mp (hA₀_sub hxA)).2 hxF
    have hdisj_SB : Disjoint S₃ B₃ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx1)
    have hdisj_AB : Disjoint A₀ B₃ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ hx1)
    have hpart3 : S₃ ∪ A₀ ∪ B₃ = Finset.univ := by
      ext x
      simp only [B₃, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      by_cases hx : x ∈ S₃ ∪ A₀
      · exact Or.inl (Finset.mem_union.mp hx)
      · exact Or.inr (fun h => hx (Finset.mem_union.mpr h))
    obtain ⟨x, hxA₀, y, hyB₃, hxy⟩ :=
      hno_cut3 S₃ A₀ B₃ hS₃_card ⟨a, haA₀⟩ hB₃_ne hdisj_SA hdisj_SB hdisj_AB hpart3
    have hy_not : y ∉ S₃ ∪ A₀ := (Finset.mem_sdiff.mp hyB₃).2
    by_cases hyb : y = b
    · subst hyb; exact hnob x hxA₀ hxy
    · have hyW : y ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyf => by
        simp only [forb, Finset.mem_insert, Finset.mem_singleton] at hyf
        rcases hyf with rfl | rfl | rfl | rfl
        · exact hy_not (Finset.mem_union_left _ (by simp [S₃]))
        · exact hy_not (Finset.mem_union_left _ (by simp [S₃]))
        · exact hy_not (Finset.mem_union_left _ (by simp [S₃]))
        · exact hyb rfl⟩
      apply hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyW, hyW, ?_⟩))
      exact (Finset.mem_filter.mp hxA₀).2.2.trans (SimpleGraph.Adj.reachable hxy)
  obtain ⟨xb, hxbA₀, hxb_adj⟩ := hex_b
  have hnot_A₀ : ∀ z ∈ forb, z ∉ A₀ := fun z hz hzA =>
    (Finset.mem_sdiff.mp (hA₀_sub hzA)).2 hz
  have hv_nA : v ∉ A₀ := hnot_A₀ v (by simp [forb])
  have he₀_nA : e₀ ∉ A₀ := hnot_A₀ e₀ (by simp [forb])
  have hc_nA : c ∉ A₀ := hnot_A₀ c (by simp [forb])
  have hb_nA : b ∉ A₀ := hnot_A₀ b (by simp [forb])
  exact hfree₀ (k5_minor_of_five_branches G₀ {v} {e₀} {c} {b} A₀
    (Finset.singleton_nonempty v) (Finset.singleton_nonempty e₀)
    (Finset.singleton_nonempty c) (Finset.singleton_nonempty b) ⟨a, haA₀⟩
    (Finset.disjoint_singleton.mpr hve₀_ne) (Finset.disjoint_singleton.mpr hvc_ne)
    (Finset.disjoint_singleton.mpr hvb_ne) (Finset.disjoint_singleton_left.mpr hv_nA)
    (Finset.disjoint_singleton.mpr he₀c) (Finset.disjoint_singleton.mpr he₀b)
    (Finset.disjoint_singleton_left.mpr he₀_nA) (Finset.disjoint_singleton.mpr hcb)
    (Finset.disjoint_singleton_left.mpr hc_nA) (Finset.disjoint_singleton_left.mpr hb_nA)
    (connected_singleton G₀ v) (connected_singleton G₀ e₀)
    (connected_singleton G₀ c) (connected_singleton G₀ b) hA₀_conn
    ⟨v, Finset.mem_singleton_self _, e₀, Finset.mem_singleton_self _, hve₀⟩
    ⟨v, Finset.mem_singleton_self _, c, Finset.mem_singleton_self _, hvc⟩
    ⟨v, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, hvb⟩
    ⟨v, Finset.mem_singleton_self _, a, haA₀, hva⟩
    ⟨e₀, Finset.mem_singleton_self _, c, Finset.mem_singleton_self _, hce₀.symm⟩
    ⟨e₀, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, hbe₀.symm⟩
    ⟨e₀, Finset.mem_singleton_self _, a, haA₀, hae₀.symm⟩
    ⟨c, Finset.mem_singleton_self _, b, Finset.mem_singleton_self _, hbc.symm⟩
    ⟨c, Finset.mem_singleton_self _, a, haA₀, hac.symm⟩
    ⟨b, Finset.mem_singleton_self _, xb, hxbA₀, hxb_adj.symm⟩)

private lemma k5MinorFree_edgeFinset_card_le_fin :
    ∀ (n : ℕ), 3 ≤ n → ∀ (G : SimpleGraph (Fin n)),
      K5MinorFree G → G.edgeFinset.card ≤ 3 * n - 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3 G hfree
    by_contra hgt
    push Not at hgt
    -- Replace `G` by a spanning subgraph with exactly `3 * n - 5` edges.
    obtain ⟨G₀, hG₀le, hG₀card⟩ := exists_subgraph_card_eq G (by omega : 3 * n - 5 ≤ G.edgeFinset.card)
    have hfree₀ : K5MinorFree G₀ := fun hm => hfree (hasMinor_of_le hG₀le hm)
    clear G hfree hgt hG₀le
    -- Step 1: `n ≥ 6`.
    have hn6 : 6 ≤ n := by
      have hmax : 2 * G₀.edgeFinset.card ≤ n * (n - 1) := by
        have hhs := G₀.sum_degrees_eq_twice_card_edges
        have hd : ∀ v : Fin n, G₀.degree v ≤ n - 1 := fun v => by
          have hsub : G₀.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
            Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
              Finset.mem_univ w⟩
          have hc := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        calc 2 * G₀.edgeFinset.card = ∑ v : Fin n, G₀.degree v := hhs.symm
          _ ≤ ∑ _v : Fin n, (n - 1) := Finset.sum_le_sum fun v _ => hd v
          _ = n * (n - 1) := by simp
      by_contra hlt6
      have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcases with rfl | rfl | rfl
      · omega
      · omega
      · -- `n = 5` and `|E(G₀)| = 10` forces `G₀ = K_5`!
        have hall_deg : ∀ v : Fin 5, G₀.degree v = 4 := by
          have hsum : ∑ v : Fin 5, G₀.degree v = 20 := by
            rw [G₀.sum_degrees_eq_twice_card_edges, hG₀card]
          have hle4 : ∀ v : Fin 5, G₀.degree v ≤ 4 := fun v => by
            have hsub : G₀.neighborFinset v ⊆ Finset.univ.erase v := fun w hw =>
              Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
                Finset.mem_univ w⟩
            have hc := Finset.card_le_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, Fintype.card_fin] at hc
            exact hc
          by_contra hnot
          push Not at hnot
          obtain ⟨v₀, hv₀⟩ := hnot
          have hlt4 : G₀.degree v₀ < 4 := lt_of_le_of_ne (hle4 v₀) hv₀
          have hstrict : ∑ v : Fin 5, G₀.degree v < ∑ _v : Fin 5, 4 :=
            Finset.sum_lt_sum (fun v _ => hle4 v) ⟨v₀, Finset.mem_univ v₀, hlt4⟩
          simp at hstrict; omega
        have hclique : ∀ u ∈ (Finset.univ : Finset (Fin 5)),
            ∀ v ∈ (Finset.univ : Finset (Fin 5)), u ≠ v → G₀.Adj u v := by
          intro u _ v _ huv
          have hsub : G₀.neighborFinset u ⊆ Finset.univ.erase u := fun w hw =>
            Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).symm,
              Finset.mem_univ w⟩
          have hEq := Finset.eq_of_subset_of_card_le hsub (by
            rw [SimpleGraph.card_neighborFinset_eq_degree, hall_deg u,
              Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin])
          have hv_mem : v ∈ G₀.neighborFinset u := by
            rw [hEq]; exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp hv_mem
        exact hfree₀ (hasK5Minor_of_clique5 (by simp) hclique)
    -- Helper: IH transported to any `K5MinorFree` simple graph on `3 ≤ |W| < n`.
    have hIH_any : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
        3 ≤ Fintype.card W → Fintype.card W < n → K5MinorFree H →
        H.edgeFinset.card ≤ 3 * Fintype.card W - 6 := by
      intro W _ _ H hW3 hWn hHfree
      let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
      let H' : SimpleGraph (Fin (Fintype.card W)) :=
        { Adj := fun i j => H.Adj (e i) (e j)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun i h => H.loopless.irrefl (e i) h⟩ }
      let iso : H' ≃g H := ⟨e, fun {_ _} => Iff.rfl⟩
      have hH'free : K5MinorFree H' := fun hm => hHfree (hasMinor_of_iso iso hm)
      have hbound := ih (Fintype.card W) hWn hW3 H' hH'free
      have heq_card : H.edgeFinset.card = H'.edgeFinset.card := by
        refine Finset.card_bij (fun ed _ => ed.map e.symm) ?_ ?_ ?_
        · intro ed hed
          induction ed using Sym2.ind with
          | h a b =>
            have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp hed
            exact SimpleGraph.mem_edgeFinset.mpr (by simpa [H'] using hab)
        · intro _ _ _ _ h; exact Sym2.map.injective e.symm.injective h
        · intro ed hed
          induction ed using Sym2.ind with
          | h i j =>
            have hij : H.Adj (e i) (e j) := SimpleGraph.mem_edgeFinset.mp hed
            exact ⟨s(e i, e j), SimpleGraph.mem_edgeFinset.mpr hij, by simp⟩
      omega
    -- Helper: induced subgraph edge bound for proper `S` with `|S| ≥ 3`.
    have hind_bound : ∀ S : Finset (Fin n), 3 ≤ S.card → S.card < n →
        (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card ≤ 3 * S.card - 6 := by
      intro S hS3 hSn
      have heqS : (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card =
          (G₀.induce (S : Set (Fin n))).edgeFinset.card := by
        convert innerEdges_card_eq_induce G₀ S
      rw [heqS]
      have hfreeS : K5MinorFree (G₀.induce (S : Set (Fin n))) :=
        fun hm => hfree₀ (hasMinor_trans (hasMinor_induce G₀ S) hm)
      have hc : Fintype.card ↥(S : Set (Fin n)) = S.card := by simp
      have hb := hIH_any (G₀.induce (S : Set (Fin n))) (by omega) (by omega) hfreeS
      rw [hc] at hb
      convert hb
    -- Step 2: `δ(G₀) ≥ 4`.
    have hdeg4 : ∀ v : Fin n, 4 ≤ G₀.degree v := by
      intro v
      by_contra hlt
      let S : Finset (Fin n) := Finset.univ.erase v
      have hSc : S.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hpart : G₀.edgeFinset ⊆ (G₀.edgeFinset.filter fun e => ∀ x ∈ e, x ∈ S) ∪
          (G₀.neighborFinset v).image (fun w => s(v, w)) := by
        intro e he
        by_cases hve : v ∈ e
        · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
          induction e using Sym2.ind with
          | h a b =>
            have hab : G₀.Adj a b := SimpleGraph.mem_edgeFinset.mp he
            rcases Sym2.mem_iff.mp hve with rfl | rfl
            · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab, rfl⟩
            · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm, Sym2.eq_swap⟩
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun x hx =>
            Finset.mem_erase.mpr ⟨fun hxv => hve (hxv ▸ hx), Finset.mem_univ x⟩⟩)
      have hcard := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
      have himg : ((G₀.neighborFinset v).image (fun w => s(v, w))).card ≤ G₀.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_image_le
      have hb := hind_bound S (by omega) (by omega)
      omega
    -- Step 3: Every edge has at least `3` common neighbors (by edge contraction).
    have hcomm3 : ∀ u v : Fin n, G₀.Adj u v →
        3 ≤ (G₀.neighborFinset u ∩ G₀.neighborFinset v).card := by
      intro u v huv
      by_contra hlt
      have huv_ne : u ≠ v := G₀.ne_of_adj huv
      let V' := {w : Fin n // w ≠ v}
      let u' : V' := ⟨u, huv_ne⟩
      let G' : SimpleGraph V' :=
        { Adj := fun a b => a ≠ b ∧
            (G₀.Adj a.1 b.1 ∨ (a = u' ∧ G₀.Adj v b.1) ∨ (b = u' ∧ G₀.Adj v a.1))
          symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
            rcases h with h1 | h1 | h1
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inr h1)
            · exact Or.inr (Or.inl h1)⟩⟩
          loopless := ⟨fun _ h => h.1 rfl⟩ }
      -- `G'` is a minor of `G₀` via contracting `{u, v}` into `u'`.
      have hminor : HasMinor G₀ G' := by
        let br : V' → Finset (Fin n) := fun w => if w = u' then {u, v} else {w.1}
        refine ⟨br, ?_, ?_, ?_, ?_⟩
        · intro w; dsimp only [br]; split_ifs <;> simp
        · intro a b hab
          dsimp only [br]
          by_cases ha : a = u'
          · have hb : b ≠ u' := fun h => hab (ha.trans h.symm)
            simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_right, Finset.mem_insert,
              Finset.mem_singleton, not_or]
            exact ⟨fun h => hb (Subtype.ext h), b.2⟩
          · by_cases hb : b = u'
            · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_insert,
                Finset.mem_singleton, not_or]
              exact ⟨fun h => ha (Subtype.ext h), a.2⟩
            · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton]
              exact fun h => hab (Subtype.ext h)
        · intro w
          by_cases hw : w = u'
          · have hbr : br w = {u, v} := by simp [br, hw]
            rw [hbr]
            exact connected_insert_of_adj (connected_singleton G₀ v) ⟨v, Finset.mem_singleton_self v, huv⟩
          · have hbr : br w = {w.1} := by simp [br, hw]
            rw [hbr]
            exact connected_singleton G₀ w.1
        · intro a b ⟨hne, hadj⟩
          rcases hadj with h1 | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
          · exact ⟨a.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'],
              b.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'], h1⟩
          · exact ⟨v, by simp [br], b.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'], h1⟩
          · exact ⟨a.1, by dsimp only [br]; split_ifs with h <;> simp [h, u'], v, by simp [br], h1.symm⟩
      have hfree' : K5MinorFree G' := fun hm => hfree₀ (hasMinor_trans hminor hm)
      have hV'card : Fintype.card V' = n - 1 := by
        have h1 : Fintype.card V' + 1 = Fintype.card (Fin n) := by
          have hn1 : 1 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
          simpa [V', Fintype.card_subtype_compl] using (Nat.sub_add_cancel hn1)
        rw [Fintype.card_fin] at h1; omega
      have hb' := hIH_any G' (by omega) (by omega) hfree'
      rw [hV'card] at hb'
      -- Count edges in `G'` from two disjoint families: edges not at `v`, plus new edges at `u'`.
      let E₁ : Finset (Sym2 V') :=
        (G₀.edgeFinset.filter fun e => v ∉ e).attach.image fun ⟨e, he⟩ =>
          e.pmap Subtype.mk (fun x hx hxv => (Finset.mem_filter.mp he).2 (hxv ▸ hx))
      let newN : Finset (Fin n) :=
        ((G₀.neighborFinset v).erase u) \ (G₀.neighborFinset u)
      let E₂ : Finset (Sym2 V') :=
        newN.attach.image fun ⟨w, hw⟩ =>
          s(u', ⟨w, (G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
            (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw).1).2)).symm⟩)
      have hE₁_sub : E₁ ⊆ G'.edgeFinset := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
        rcases Finset.mem_filter.mp he with ⟨heG, hnv⟩
        induction e using Sym2.ind with
        | h a b =>
          have hab : G₀.Adj a b := SimpleGraph.mem_edgeFinset.mp heG
          exact SimpleGraph.mem_edgeFinset.mpr
            ⟨fun h => G₀.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩
      have hE₂_sub : E₂ ⊆ G'.edgeFinset := by
        intro e' he'
        rcases Finset.mem_image.mp he' with ⟨⟨w, hw⟩, _, rfl⟩
        have hw1 := Finset.mem_sdiff.mp hw
        have hw2 := Finset.mem_erase.mp hw1.1
        have hvw : G₀.Adj v w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw2.2
        exact SimpleGraph.mem_edgeFinset.mpr
          ⟨fun h => hw2.1 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hvw⟩)⟩
      have hdisj : Disjoint E₁ E₂ := by
        rw [Finset.disjoint_left]
        intro e' he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨⟨e, he⟩, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨⟨w, hw⟩, _, heq⟩
        have hw1 := Finset.mem_sdiff.mp hw
        have hnuw : ¬ G₀.Adj u w := by
          simpa [SimpleGraph.mem_neighborFinset] using hw1.2
        have hmap := congrArg (Sym2.map Subtype.val) heq
        rw [sym2_map_val_pmap_mk] at hmap
        have hr : Sym2.map Subtype.val
            (s(u', ⟨w, (G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp
              (Finset.mem_erase.mp hw1.1).2)).symm⟩) : Sym2 V') = s(u, w) := rfl
        rw [hr] at hmap
        have heG : e ∈ G₀.edgeFinset := (Finset.mem_filter.mp he).1
        rw [← hmap] at heG
        exact hnuw (SimpleGraph.mem_edgeFinset.mp heG)
      have hE₁_card : E₁.card = (G₀.edgeFinset.filter fun e => v ∉ e).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ heq
        apply Subtype.ext
        have hmap := congrArg (Sym2.map Subtype.val) heq
        rwa [sym2_map_val_pmap_mk, sym2_map_val_pmap_mk] at hmap
      have hE₂_card : E₂.card = newN.card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ heq
        apply Subtype.ext
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact congrArg (fun z : V' => z.1) h
        · exact False.elim ((Finset.mem_erase.mp (Finset.mem_sdiff.mp h₂).1).1
            (congrArg (fun z : V' => z.1) h).symm)
      have hnotv_card : G₀.edgeFinset.card ≤
          (G₀.edgeFinset.filter fun e => v ∉ e).card + G₀.degree v := by
        have hpart : G₀.edgeFinset ⊆ (G₀.edgeFinset.filter fun e => v ∉ e) ∪
            (G₀.neighborFinset v).image (fun w => s(v, w)) := by
          intro e he
          by_cases hve : v ∈ e
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ?_)
            induction e using Sym2.ind with
            | h a b =>
              have hab : G₀.Adj a b := SimpleGraph.mem_edgeFinset.mp he
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · exact ⟨b, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab, rfl⟩
              · exact ⟨a, (SimpleGraph.mem_neighborFinset _ _ _).mpr hab.symm, Sym2.eq_swap⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hve⟩)
        have h1 := (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
        have h2 : ((G₀.neighborFinset v).image (fun w => s(v, w))).card ≤ G₀.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_image_le
        omega
      have hnewN_card : G₀.degree v ≤
          newN.card + 1 + (G₀.neighborFinset u ∩ G₀.neighborFinset v).card := by
        have hsub : (G₀.neighborFinset v).erase u ⊆
            newN ∪ (G₀.neighborFinset u ∩ G₀.neighborFinset v) := by
          intro w hw
          by_cases hwu : w ∈ G₀.neighborFinset u
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwu, (Finset.mem_erase.mp hw).2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hwu⟩)
        have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hu_mem : u ∈ G₀.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr huv.symm
        rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree] at h1
        omega
      have hG'_ge : E₁.card + E₂.card ≤ G'.edgeFinset.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hE₁_sub hE₂_sub)
      rw [hE₁_card, hE₂_card] at hG'_ge
      have hb'' : G'.edgeFinset.card ≤ 3 * (n - 1) - 6 := by convert hb'
      omega
    -- Step 4: `δ(G₀) ≥ 5` (any degree-4 vertex gives a `K_5`).
    have hdeg5 : ∀ v : Fin n, 5 ≤ G₀.degree v := by
      intro v
      have h4 := hdeg4 v
      by_contra hlt5
      have hv4 : (G₀.neighborFinset v).card = 4 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
      let Q : Finset (Fin n) := insert v (G₀.neighborFinset v)
      have hv_not : v ∉ G₀.neighborFinset v := by simp [SimpleGraph.mem_neighborFinset]
      have hQ5 : Q.card = 5 := by rw [Finset.card_insert_of_notMem hv_not, hv4]
      have hclique : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G₀.Adj a b := by
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haN
        · rcases Finset.mem_insert.mp hb with rfl | hbN
          · exact False.elim (hab rfl)
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mp hbN
        · rcases Finset.mem_insert.mp hb with rfl | hbN
          · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp haN).symm
          · have hva : G₀.Adj v a := (SimpleGraph.mem_neighborFinset _ _ _).mp haN
            have hc3 := hcomm3 v a hva
            have hsub : G₀.neighborFinset v ∩ G₀.neighborFinset a ⊆
                (G₀.neighborFinset v).erase a := by
              intro w hw
              rcases Finset.mem_inter.mp hw with ⟨hwv, hwa⟩
              exact Finset.mem_erase.mpr ⟨(G₀.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp hwa)).symm, hwv⟩
            have hEq := Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_erase_of_mem haN, hv4]; omega)
            have hb_mem : b ∈ G₀.neighborFinset v ∩ G₀.neighborFinset a := by
              rw [hEq]; exact Finset.mem_erase.mpr ⟨hab.symm, hbN⟩
            exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hb_mem).2
      exact hfree₀ (hasK5Minor_of_clique5 hQ5 hclique)
    -- Step 5a: No vertex cut of size `≤ 2` (`G₀` is 3-connected).
    have hno_cut2 : ∀ S A B : Finset (Fin n),
        S.card ≤ 2 → A.Nonempty → B.Nonempty →
        Disjoint S A → Disjoint S B → Disjoint A B →
        S ∪ A ∪ B = Finset.univ →
        ∃ a ∈ A, ∃ b ∈ B, G₀.Adj a b := by
      intro S A B hS2 hA hB hSA hSB hAB hpart
      by_contra hno
      push Not at hno
      -- Size bounds: `3 ≤ |S ∪ A| < n` and `3 ≤ |S ∪ B| < n` (since `δ ≥ 5`).
      have hSA_ge3 : 3 ≤ (S ∪ A).card := by
        obtain ⟨a, ha⟩ := hA
        have hsub : G₀.neighborFinset a ⊆ S ∪ A := by
          intro w hw
          have haw : G₀.Adj a w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          have hwU : w ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hwU with hwSA | hwB
          · exact hwSA
          · exact False.elim (hno a ha w hwB haw)
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 a; omega
      have hSB_ge3 : 3 ≤ (S ∪ B).card := by
        obtain ⟨b, hb⟩ := hB
        have hsub : G₀.neighborFinset b ⊆ S ∪ B := by
          intro w hw
          have hbw : G₀.Adj b w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          have hwU : w ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hwU with hwSA | hwB
          · rcases Finset.mem_union.mp hwSA with hwS | hwA
            · exact Finset.mem_union_left _ hwS
            · exact False.elim (hno w hwA b hb hbw.symm)
          · exact Finset.mem_union_right _ hwB
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 b; omega
      have htot : S.card + A.card + B.card = n := by
        have h1 : (S ∪ A ∪ B).card = n := by rw [hpart, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
          Finset.card_union_of_disjoint hSA] at h1
        exact h1
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
      have hSA_card : (S ∪ A).card = S.card + A.card := Finset.card_union_of_disjoint hSA
      have hSB_card : (S ∪ B).card = S.card + B.card := Finset.card_union_of_disjoint hSB
      have hcov : G₀.edgeFinset ⊆
          (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ A) ∪
          (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ B) := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hxy : G₀.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          have hx : x ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ x
          have hy : y ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ y
          by_cases hxA : x ∈ A
          · have hySA : y ∈ S ∪ A := by
              rcases Finset.mem_union.mp hy with h1 | h2
              · exact h1
              · exact False.elim (hno x hxA y h2 hxy)
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_right _ hxA
              · exact hySA⟩)
          · by_cases hyA : y ∈ A
            · have hxSA : x ∈ S ∪ A := by
                rcases Finset.mem_union.mp hx with h1 | h2
                · exact h1
                · exact False.elim (hno y hyA x h2 hxy.symm)
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl
                · exact hxSA
                · exact Finset.mem_union_right _ hyA⟩)
            · have hxSB : x ∈ S ∪ B := by
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'
                  · exact Finset.mem_union_left _ hS
                  · exact False.elim (hxA hA')
                · exact Finset.mem_union_right _ h2
              have hySB : y ∈ S ∪ B := by
                rcases Finset.mem_union.mp hy with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'
                  · exact Finset.mem_union_left _ hS
                  · exact False.elim (hyA hA')
                · exact Finset.mem_union_right _ h2
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hxSB; exact hySB⟩)
      have hbA := hind_bound (S ∪ A) hSA_ge3 (by omega)
      have hbB := hind_bound (S ∪ B) hSB_ge3 (by omega)
      have hcard := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega
    -- Step 5b: No vertex cut of size `3` (`G₀` is 4-connected).
    have hno_cut3 : ∀ S A B : Finset (Fin n),
        S.card = 3 → A.Nonempty → B.Nonempty →
        Disjoint S A → Disjoint S B → Disjoint A B →
        S ∪ A ∪ B = Finset.univ →
        ∃ a ∈ A, ∃ b ∈ B, G₀.Adj a b := by
      intro S A B hS3 hA hB hSA hSB hAB hpart
      by_contra hno
      push Not at hno
      have hSA_ge3 : 3 ≤ (S ∪ A).card := by
        obtain ⟨a, ha⟩ := hA
        have hsub : G₀.neighborFinset a ⊆ S ∪ A := by
          intro w hw
          have haw : G₀.Adj a w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ w) with h1 | h2
          · exact h1
          · exact False.elim (hno a ha w h2 haw)
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 a; omega
      have hSB_ge3 : 3 ≤ (S ∪ B).card := by
        obtain ⟨b, hb⟩ := hB
        have hsub : G₀.neighborFinset b ⊆ S ∪ B := by
          intro w hw
          have hbw : G₀.Adj b w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (hpart ▸ Finset.mem_univ w) with h1 | h2
          · rcases Finset.mem_union.mp h1 with hS | hA'
            · exact Finset.mem_union_left _ hS
            · exact False.elim (hno w hA' b hb hbw.symm)
          · exact Finset.mem_union_right _ h2
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hdeg5 b; omega
      have htot : S.card + A.card + B.card = n := by
        have h1 : (S ∪ A ∪ B).card = n := by rw [hpart, Finset.card_univ, Fintype.card_fin]
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSB, hAB⟩),
          Finset.card_union_of_disjoint hSA] at h1
        exact h1
      have hApos : 1 ≤ A.card := Finset.card_pos.mpr hA
      have hBpos : 1 ≤ B.card := Finset.card_pos.mpr hB
      have hSA_card : (S ∪ A).card = S.card + A.card := Finset.card_union_of_disjoint hSA
      have hSB_card : (S ∪ B).card = S.card + B.card := Finset.card_union_of_disjoint hSB
      let E_A := G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ A
      let E_B := G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ B
      let E_S := G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
      have hcov : G₀.edgeFinset ⊆ E_A ∪ E_B := by
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          have hxy : G₀.Adj x y := SimpleGraph.mem_edgeFinset.mp he
          have hx : x ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ x
          have hy : y ∈ S ∪ A ∪ B := hpart ▸ Finset.mem_univ y
          by_cases hxA : x ∈ A
          · have hySA : y ∈ S ∪ A := by
              rcases Finset.mem_union.mp hy with h1 | h2
              · exact h1
              · exact False.elim (hno x hxA y h2 hxy)
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
              rcases Sym2.mem_iff.mp hv with rfl | rfl
              · exact Finset.mem_union_right _ hxA
              · exact hySA⟩)
          · by_cases hyA : y ∈ A
            · have hxSA : x ∈ S ∪ A := by
                rcases Finset.mem_union.mp hx with h1 | h2
                · exact h1
                · exact False.elim (hno y hyA x h2 hxy.symm)
              exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl
                · exact hxSA
                · exact Finset.mem_union_right _ hyA⟩)
            · have hxSB : x ∈ S ∪ B := by
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'
                  · exact Finset.mem_union_left _ hS
                  · exact False.elim (hxA hA')
                · exact Finset.mem_union_right _ h2
              have hySB : y ∈ S ∪ B := by
                rcases Finset.mem_union.mp hy with h1 | h2
                · rcases Finset.mem_union.mp h1 with hS | hA'
                  · exact Finset.mem_union_left _ hS
                  · exact False.elim (hyA hA')
                · exact Finset.mem_union_right _ h2
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun v hv => by
                rcases Sym2.mem_iff.mp hv with rfl | rfl; exact hxSB; exact hySB⟩)
      have hinter : E_A ∩ E_B = E_S := by
        ext e
        simp only [E_A, E_B, E_S, Finset.mem_inter, Finset.mem_filter]
        constructor
        · rintro ⟨⟨he, h1⟩, ⟨_, h2⟩⟩
          refine ⟨he, fun v hv => ?_⟩
          rcases Finset.mem_union.mp (h1 v hv) with hS | hAv
          · exact hS
          · rcases Finset.mem_union.mp (h2 v hv) with hS | hBv
            · exact hS
            · exact False.elim ((Finset.disjoint_left.mp hAB hAv) hBv)
        · rintro ⟨he, hS⟩
          exact ⟨⟨he, fun v hv => Finset.mem_union_left _ (hS v hv)⟩,
            ⟨he, fun v hv => Finset.mem_union_left _ (hS v hv)⟩⟩
      have hEdge_eq : G₀.edgeFinset.card + E_S.card ≤ E_A.card + E_B.card := by
        have h1 := Finset.card_le_card hcov
        have h2 := Finset.card_union_add_card_inter E_A E_B
        rw [hinter] at h2
        omega
      -- If `E_S.card = 3`, we are immediately done!
      by_cases hES3 : 3 ≤ E_S.card
      · have hbA : E_A.card ≤ 3 * (S ∪ A).card - 6 := hind_bound (S ∪ A) hSA_ge3 (by omega)
        have hbB : E_B.card ≤ 3 * (S ∪ B).card - 6 := hind_bound (S ∪ B) hSB_ge3 (by omega)
        omega
      · -- Otherwise `E_S.card ≤ 2`. Pick `s₁ ∈ S` maximizing missing edges in `S`.
        obtain ⟨s₁, s₂, s₃, hs12, hs13, hs23, hS_eq⟩ := Finset.card_eq_three.mp hS3
        have hex_s1 : ∃ s₀ ∈ S,
            4 ≤ E_S.card + 2 * ((S.erase s₀).filter fun t => ¬ G₀.Adj s₀ t).card := by
          -- Case split on the 3 pairs `(s₁, s₂)`, `(s₁, s₃)`, `(s₂, s₃)`.
          have hES_count : E_S.card =
              (if G₀.Adj s₁ s₂ then 1 else 0) +
              (if G₀.Adj s₁ s₃ then 1 else 0) +
              (if G₀.Adj s₂ s₃ then 1 else 0) := by
            have hE_eq : E_S =
                (if G₀.Adj s₁ s₂ then {s(s₁, s₂)} else ∅) ∪
                (if G₀.Adj s₁ s₃ then {s(s₁, s₃)} else ∅) ∪
                (if G₀.Adj s₂ s₃ then {s(s₂, s₃)} else ∅) := by
              ext e
              induction e using Sym2.ind with
              | h x y =>
                simp only [E_S, Finset.mem_filter, SimpleGraph.mem_edgeFinset, hS_eq,
                  Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
                constructor
                · rintro ⟨hxy, hxyS⟩
                  have hx := hxyS x (Sym2.mem_mk_left _ _)
                  have hy := hxyS y (Sym2.mem_mk_right _ _)
                  have hne := G₀.ne_of_adj hxy
                  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
                  · exact False.elim (hne rfl)
                  · left; left; split_ifs with h
                    · exact Finset.mem_singleton_self _
                    · exact absurd hxy h
                  · left; right; split_ifs with h
                    · exact Finset.mem_singleton_self _
                    · exact absurd hxy h
                  · left; left; split_ifs with h
                    · exact Finset.mem_singleton.mpr Sym2.eq_swap
                    · exact absurd hxy.symm h
                  · exact False.elim (hne rfl)
                  · right; split_ifs with h
                    · exact Finset.mem_singleton_self _
                    · exact absurd hxy h
                  · left; right; split_ifs with h
                    · exact Finset.mem_singleton.mpr Sym2.eq_swap
                    · exact absurd hxy.symm h
                  · right; split_ifs with h
                    · exact Finset.mem_singleton.mpr Sym2.eq_swap
                    · exact absurd hxy.symm h
                  · exact False.elim (hne rfl)
                · rintro ((h1 | h2) | h3)
                  · split_ifs at h1 with hadj
                    · simp only [Finset.mem_singleton] at h1
                      refine ⟨by rw [h1]; exact hadj, fun v hv => by
                        rw [h1, Sym2.mem_iff] at hv; tauto⟩
                    · simp at h1
                  · split_ifs at h2 with hadj
                    · simp only [Finset.mem_singleton] at h2
                      refine ⟨by rw [h2]; exact hadj, fun v hv => by
                        rw [h2, Sym2.mem_iff] at hv; tauto⟩
                    · simp at h2
                  · split_ifs at h3 with hadj
                    · simp only [Finset.mem_singleton] at h3
                      refine ⟨by rw [h3]; exact hadj, fun v hv => by
                        rw [h3, Sym2.mem_iff] at hv; tauto⟩
                    · simp at h3
            have hd12 : Disjoint (if G₀.Adj s₁ s₂ then ({s(s₁, s₂)} : Finset (Sym2 (Fin n))) else ∅)
                (if G₀.Adj s₁ s₃ then {s(s₁, s₃)} else ∅) := by
              split_ifs <;> simp [hs23, hs13]
            have hd13 : Disjoint
                ((if G₀.Adj s₁ s₂ then ({s(s₁, s₂)} : Finset (Sym2 (Fin n))) else ∅) ∪
                 (if G₀.Adj s₁ s₃ then {s(s₁, s₃)} else ∅))
                (if G₀.Adj s₂ s₃ then {s(s₂, s₃)} else ∅) := by
              rw [Finset.disjoint_union_left]
              constructor <;> split_ifs <;> simp [hs12, hs13, hs23, hs23.symm]
            rw [hE_eq, Finset.card_union_of_disjoint hd13, Finset.card_union_of_disjoint hd12]
            split_ifs <;> simp
          have hmiss1 : ((S.erase s₁).filter fun t => ¬ G₀.Adj s₁ t).card =
              (if G₀.Adj s₁ s₂ then 0 else 1) + (if G₀.Adj s₁ s₃ then 0 else 1) := by
            have hEq : S.erase s₁ = {s₂, s₃} := by
              ext t; simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨ht1, rfl | rfl | rfl⟩; exact False.elim (ht1 rfl); exact Or.inl rfl; exact Or.inr rfl
              · rintro (rfl | rfl); exact ⟨hs12.symm, Or.inr (Or.inl rfl)⟩; exact ⟨hs13.symm, Or.inr (Or.inr rfl)⟩
            rw [hEq, Finset.filter_insert, Finset.filter_singleton]
            by_cases h12 : G₀.Adj s₁ s₂ <;> by_cases h13 : G₀.Adj s₁ s₃ <;> simp [h12, h13, hs23]
          have hmiss2 : ((S.erase s₂).filter fun t => ¬ G₀.Adj s₂ t).card =
              (if G₀.Adj s₁ s₂ then 0 else 1) + (if G₀.Adj s₂ s₃ then 0 else 1) := by
            have hEq : S.erase s₂ = {s₁, s₃} := by
              ext t; simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨ht2, rfl | rfl | rfl⟩; exact Or.inl rfl; exact False.elim (ht2 rfl); exact Or.inr rfl
              · rintro (rfl | rfl); exact ⟨hs12, Or.inl rfl⟩; exact ⟨hs23.symm, Or.inr (Or.inr rfl)⟩
            rw [hEq, Finset.filter_insert, Finset.filter_singleton]
            have hsym : G₀.Adj s₂ s₁ ↔ G₀.Adj s₁ s₂ := G₀.adj_comm s₂ s₁
            by_cases h12 : G₀.Adj s₁ s₂ <;> by_cases h23 : G₀.Adj s₂ s₃ <;>
              simp [hsym, h12, h23, hs13]
          have hmiss3 : ((S.erase s₃).filter fun t => ¬ G₀.Adj s₃ t).card =
              (if G₀.Adj s₁ s₃ then 0 else 1) + (if G₀.Adj s₂ s₃ then 0 else 1) := by
            have hEq : S.erase s₃ = {s₁, s₂} := by
              ext t; simp only [hS_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨ht3, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact False.elim (ht3 rfl)
              · rintro (rfl | rfl); exact ⟨hs13, Or.inl rfl⟩; exact ⟨hs23, Or.inr (Or.inl rfl)⟩
            rw [hEq, Finset.filter_insert, Finset.filter_singleton]
            have hsym1 : G₀.Adj s₃ s₁ ↔ G₀.Adj s₁ s₃ := G₀.adj_comm s₃ s₁
            have hsym2 : G₀.Adj s₃ s₂ ↔ G₀.Adj s₂ s₃ := G₀.adj_comm s₃ s₂
            by_cases h13 : G₀.Adj s₁ s₃ <;> by_cases h23 : G₀.Adj s₂ s₃ <;>
              simp [hsym1, hsym2, h13, h23, hs12]
          by_cases h12 : G₀.Adj s₁ s₂ <;> by_cases h13 : G₀.Adj s₁ s₃ <;> by_cases h23 : G₀.Adj s₂ s₃
          · simp only [h12, h13, h23, ↓reduceIte] at hES_count; omega
          · exact ⟨s₂, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss2; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
          · exact ⟨s₃, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss3; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
          · exact ⟨s₂, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss2; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
          · exact ⟨s₁, by simp [hS_eq], by simp only [h12, h13, h23, ↓reduceIte] at hES_count hmiss1; omega⟩
        obtain ⟨s₀, hs₀S, hs₀_ineq⟩ := hex_s1
        let dMiss := ((S.erase s₀).filter fun t => ¬ G₀.Adj s₀ t).card
        -- Helper: contracting a connected component of one side into `s₀` adds `dMiss` edges to the other side!
        have hboost : ∀ (Side Other : Finset (Fin n)),
            Side.Nonempty → Other.Nonempty →
            Disjoint S Side → Disjoint S Other → Disjoint Side Other →
            S ∪ Side ∪ Other = Finset.univ →
            (∀ x ∈ Side, ∀ y ∈ Other, ¬ G₀.Adj x y) →
            3 ≤ (S ∪ Side).card → (S ∪ Side).card < n →
            (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ Side).card + dMiss ≤
              3 * (S ∪ Side).card - 6 := by
          intro Side Other hSide hOther hSSide hSOther hSO_disj hpart' hno' hge3 hlt_n
          -- Pick a connected component `K` of `G₀.induce Other`.
          obtain ⟨o₀, ho₀⟩ := hOther
          let K : Finset (Fin n) := Other.filter fun w =>
            ∃ hw : w ∈ Other, (G₀.induce (Other : Set (Fin n))).Reachable ⟨o₀, ho₀⟩ ⟨w, hw⟩
          have hK_ne : K.Nonempty := ⟨o₀, Finset.mem_filter.mpr ⟨ho₀, ho₀, SimpleGraph.Reachable.refl _⟩⟩
          have hK_sub : K ⊆ Other := Finset.filter_subset _ _
          have hK_conn : (G₀.induce (K : Set (Fin n))).Connected :=
            induce_component_connected G₀ Other ho₀
          -- Every `s ∈ S` has a neighbor in `K` (otherwise `S.erase s` of size 2 separates `K` from `Side`!).
          have hS_adj_K : ∀ s ∈ S, ∃ w ∈ K, G₀.Adj s w := by
            intro s hs
            by_contra hno_s
            push Not at hno_s
            let S' := S.erase s
            let B' := Finset.univ \ (S' ∪ K)
            have hS'2 : S'.card ≤ 2 := by rw [Finset.card_erase_of_mem hs, hS3]
            have hdisj_S'K : Disjoint S' K := Disjoint.mono (Finset.erase_subset _ _) hK_sub hSOther
            have hdisj_S'B' : Disjoint S' B' := Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_left _ hx1)
            have hdisj_KB' : Disjoint K B' := Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp hx2).2 (Finset.mem_union_right _ hx1)
            have hpart_B' : S' ∪ K ∪ B' = Finset.univ := by
              ext x; simp only [B', Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
              tauto
            have hB'_ne : B'.Nonempty := by
              obtain ⟨a, ha⟩ := hSide
              refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun ha' => ?_⟩⟩
              rcases Finset.mem_union.mp ha' with h1 | h2
              · exact (Finset.disjoint_left.mp hSSide (Finset.mem_erase.mp h1).2) ha
              · exact (Finset.disjoint_left.mp hSO_disj ha) (hK_sub h2)
            obtain ⟨x, hxK, y, hyB', hxy⟩ :=
              hno_cut2 S' K B' hS'2 hK_ne hB'_ne hdisj_S'K hdisj_S'B' hdisj_KB' hpart_B'
            have hy_not : y ∉ S' ∪ K := (Finset.mem_sdiff.mp hyB').2
            rcases Finset.mem_union.mp (hpart' ▸ Finset.mem_univ y) with hySS | hyO
            · rcases Finset.mem_union.mp hySS with hyS | hySide
              · by_cases hys : y = s
                · subst hys; exact hno_s x hxK hxy.symm
                · exact hy_not (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hys, hyS⟩))
              · exact hno' y hySide x (hK_sub hxK) hxy.symm
            · apply hy_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyO, hyO, ?_⟩))
              have hr_x := (Finset.mem_filter.mp hxK).2.2
              exact hr_x.trans (SimpleGraph.Adj.reachable hxy)
          -- Form `H⁺` on `S ∪ Side` by adding edges `{s₀, t}` for all `t ∈ S.erase s₀`.
          let U := S ∪ Side
          let Hplus : SimpleGraph {v : Fin n // v ∈ U} :=
            { Adj := fun a b => a ≠ b ∧
                (G₀.Adj a.1 b.1 ∨ (a.1 = s₀ ∧ b.1 ∈ S) ∨ (b.1 = s₀ ∧ a.1 ∈ S))
              symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
                rcases h with h1 | h1 | h1
                · exact Or.inl h1.symm
                · exact Or.inr (Or.inr h1)
                · exact Or.inr (Or.inl h1)⟩⟩
              loopless := ⟨fun _ h => h.1 rfl⟩ }
          -- `Hplus` is a minor of `G₀` by merging `K` into `s₀`.
          have hminor_plus : HasMinor G₀ Hplus := by
            let br : {v : Fin n // v ∈ U} → Finset (Fin n) := fun w =>
              if w.1 = s₀ then insert s₀ K else {w.1}
            refine ⟨br, ?_, ?_, ?_, ?_⟩
            · intro w; dsimp only [br]; split_ifs <;> simp
            · intro a b hab
              dsimp only [br]
              have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
              by_cases ha : a.1 = s₀
              · have hb : b.1 ≠ s₀ := fun h => hne (ha.trans h.symm)
                simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_right]
                intro hb_in
                rcases Finset.mem_insert.mp hb_in with hb_eq | hbK
                · exact hb hb_eq
                · rcases Finset.mem_union.mp b.2 with hbS | hbSide
                  · exact (Finset.disjoint_left.mp hSOther hbS) (hK_sub hbK)
                  · exact (Finset.disjoint_left.mp hSO_disj hbSide) (hK_sub hbK)
              · by_cases hb : b.1 = s₀
                · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton_left]
                  intro ha_in
                  rcases Finset.mem_insert.mp ha_in with ha_eq | haK
                  · exact ha ha_eq
                  · rcases Finset.mem_union.mp a.2 with haS | haSide
                    · exact (Finset.disjoint_left.mp hSOther haS) (hK_sub haK)
                    · exact (Finset.disjoint_left.mp hSO_disj haSide) (hK_sub haK)
                · simp only [ha, hb, ↓reduceIte, Finset.disjoint_singleton]
                  exact hne
            · intro w
              by_cases hw : w.1 = s₀
              · have hbr : br w = insert s₀ K := by simp [br, hw]
                rw [hbr]
                exact connected_insert_of_adj hK_conn (hS_adj_K s₀ hs₀S)
              · have hbr : br w = {w.1} := by simp [br, hw]
                rw [hbr]
                exact connected_singleton G₀ w.1
            · intro a b ⟨hne, hadj⟩
              rcases hadj with h1 | ⟨ha, hbS⟩ | ⟨hb, haS⟩
              · exact ⟨a.1, by dsimp only [br]; split_ifs with h <;> simp [h],
                  b.1, by dsimp only [br]; split_ifs with h <;> simp [h], h1⟩
              · obtain ⟨w, hwK, hbw⟩ := hS_adj_K b.1 hbS
                have hne_b : b.1 ≠ s₀ := fun h => hne (Subtype.ext (ha.trans h.symm))
                exact ⟨w, by simp [br, ha, hwK], b.1, by simp [br, hne_b], hbw.symm⟩
              · obtain ⟨w, hwK, haw⟩ := hS_adj_K a.1 haS
                have hne_a : a.1 ≠ s₀ := fun h => hne (Subtype.ext (h.trans hb.symm))
                exact ⟨a.1, by simp [br, hne_a], w, by simp [br, hb, hwK], haw⟩
          have hfree_plus : K5MinorFree Hplus := fun hm => hfree₀ (hasMinor_trans hminor_plus hm)
          have hcardU : Fintype.card {v : Fin n // v ∈ U} = (S ∪ Side).card := Fintype.card_coe U
          have hb_plus := hIH_any Hplus (by omega) (by omega) hfree_plus
          rw [hcardU] at hb_plus
          -- Lower-bound `Hplus.edgeFinset.card` by `E(U) + dMiss`.
          let E_old := (G₀.induce (U : Set (Fin n))).edgeFinset
          let missSet := (S.erase s₀).filter fun t => ¬ G₀.Adj s₀ t
          let E_new : Finset (Sym2 {v : Fin n // v ∈ U}) :=
            missSet.attach.image fun ⟨t, ht⟩ =>
              s(⟨s₀, Finset.mem_union_left _ hs₀S⟩,
                ⟨t, Finset.mem_union_left _ (Finset.mem_erase.mp (Finset.mem_filter.mp ht).1).2⟩)
          have hOld_sub : E_old ⊆ Hplus.edgeFinset := by
            intro e he
            induction e using Sym2.ind with
            | h a b =>
              have hab : G₀.Adj a.1 b.1 := SimpleGraph.mem_edgeFinset.mp he
              exact SimpleGraph.mem_edgeFinset.mpr
                ⟨fun h => G₀.ne_of_adj hab (congrArg Subtype.val h), Or.inl hab⟩
          have hNew_sub : E_new ⊆ Hplus.edgeFinset := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨⟨t, ht⟩, _, rfl⟩
            have ht1 := Finset.mem_erase.mp (Finset.mem_filter.mp ht).1
            exact SimpleGraph.mem_edgeFinset.mpr
              ⟨fun h => ht1.1 (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, ht1.2⟩)⟩
          have hdisj_on : Disjoint E_old E_new := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases Finset.mem_image.mp he2 with ⟨⟨t, ht⟩, _, rfl⟩
            have hnot : ¬ G₀.Adj s₀ t := (Finset.mem_filter.mp ht).2
            exact hnot (SimpleGraph.mem_edgeFinset.mp he1)
          have hNew_card : E_new.card = dMiss := by
            rw [Finset.card_image_of_injective, Finset.card_attach]
            intro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
            apply Subtype.ext
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact congrArg (fun z : {v : Fin n // v ∈ U} => z.1) h
            · exact False.elim ((Finset.mem_erase.mp (Finset.mem_filter.mp h₂).1).1
                (congrArg (fun z : {v : Fin n // v ∈ U} => z.1) h).symm)
          have hge : E_old.card + E_new.card ≤ Hplus.edgeFinset.card := by
            rw [← Finset.card_union_of_disjoint hdisj_on]
            exact Finset.card_le_card (Finset.union_subset hOld_sub hNew_sub)
          have hOld_eq : (G₀.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S ∪ Side).card = E_old.card := by
            convert innerEdges_card_eq_induce G₀ U
          have hb_plus' : Hplus.edgeFinset.card ≤ 3 * (S ∪ Side).card - 6 := by convert hb_plus
          rw [hOld_eq]
          omega
        have hboostA := hboost A B hA hB hSA hSB hAB hpart hno hSA_ge3 (by omega)
        have hpart_sw : S ∪ B ∪ A = Finset.univ := by
          rw [← hpart]; ext x; simp only [Finset.mem_union]; tauto
        have hboostB := hboost B A hB hA hSB hSA hAB.symm hpart_sw
          (fun x hx y hy hxy => hno y hy x hx hxy.symm) hSB_ge3 (by omega)
        change E_A.card + dMiss ≤ 3 * (S ∪ A).card - 6 at hboostA
        change E_B.card + dMiss ≤ 3 * (S ∪ B).card - 6 at hboostB
        omega
    -- Step 6: Existence of a degree-5 vertex yields a `K_5`-minor!
    have hex_deg5 : ∃ v : Fin n, G₀.degree v = 5 := by
      have hsum : ∑ v : Fin n, G₀.degree v = 6 * n - 10 := by
        rw [G₀.sum_degrees_eq_twice_card_edges, hG₀card]; omega
      by_contra hno5
      push Not at hno5
      have hge6 : ∀ v : Fin n, 6 ≤ G₀.degree v := fun v => by
        have := hdeg5 v; have := hno5 v; omega
      have hsum6 : 6 * n ≤ ∑ v : Fin n, G₀.degree v := by
        calc 6 * n = ∑ _v : Fin n, 6 := by simp [mul_comm]
          _ ≤ ∑ v : Fin n, G₀.degree v := Finset.sum_le_sum fun v _ => hge6 v
      omega
    obtain ⟨v, hv5⟩ := hex_deg5
    exact k5_mader_deg5_contradiction G₀ hfree₀ hcomm3 hno_cut3 hv5

/-- **Mader's Theorem (1968) for `$K_5$-Minor-Free` Graphs:**
Every finite simple `$K_5$-minor-free` graph on `|V| ≥ 3` vertices has at most `3 * |V| - 6` edges. -/
theorem k5MinorFree_edgeFinset_card_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : K5MinorFree G) (hV3 : 3 ≤ Fintype.card V) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j => G.Adj (e i) (e j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => G.loopless.irrefl (e i) h⟩ }
  let iso : G' ≃g G := ⟨e, fun {_ _} => Iff.rfl⟩
  have hfree' : K5MinorFree G' := fun hm => hfree (hasMinor_of_iso iso hm)
  have hbound := k5MinorFree_edgeFinset_card_le_fin (Fintype.card V) hV3 G' hfree'
  have heq : G.edgeFinset.card = G'.edgeFinset.card := by
    refine Finset.card_bij (fun ed _ => ed.map e.symm) ?_ ?_ ?_
    · intro ed hed
      induction ed using Sym2.ind with
      | h a b => exact SimpleGraph.mem_edgeFinset.mpr (by simpa [G'] using SimpleGraph.mem_edgeFinset.mp hed)
    · intro _ _ _ _ h; exact Sym2.map.injective e.symm.injective h
    · intro ed hed
      induction ed using Sym2.ind with
      | h i j =>
        have hij : G.Adj (e i) (e j) := SimpleGraph.mem_edgeFinset.mp hed
        exact ⟨s(e i, e j), SimpleGraph.mem_edgeFinset.mpr hij, by simp⟩
  rw [heq]; exact hbound

end SparseHostEdgeBounds

/-! ## Section 2: Theorem 2.1 — Sink-Free Two-Seymour-Vertices Theorem -/

section TwoSeymourVertices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `v` is a Seymour vertex of `D`: `|N_D^+(v)| ≤ |N_D^{++}(v)|`. -/
def IsSeymourVertex (D : Digraph V) (v : V) : Prop :=
  (D.outN {v}).card ≤ (secondOutN D v).card

/-- `v` is a Sullivan vertex of `D`: `|N_D^-(v)| ≤ |N_D^{++}(v)|`. -/
def IsSullivanVertex (D : Digraph V) (v : V) : Prop :=
  (D.inN {v}).card ≤ (secondOutN D v).card

omit [DecidableEq V] in
lemma sinkFree_iff_forall_outN_pos (D : Digraph V) :
    D.SinkFree ↔ ∀ v : V, 1 ≤ (D.outN {v}).card := by
  constructor
  · intro hsf v
    obtain ⟨w, hvw⟩ := hsf v
    exact Finset.card_pos.mpr ⟨w, by simpa [Digraph.mem_outN] using hvw⟩
  · intro h v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (h v)
    exact ⟨w, by simpa [Digraph.mem_outN] using hw⟩

/-- Every nonempty finite sink-free oriented graph has at least `3` vertices. -/
lemma card_ge_three_of_sinkFree_oriented [Nonempty V] {D : Digraph V}
    (hsf : D.SinkFree) (hOr : IsOriented D) : 3 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨v₁, h01⟩ := hsf v₀
  obtain ⟨v₂, h12⟩ := hsf v₁
  have hne01 : v₀ ≠ v₁ := fun h => D.loopless v₀ (h ▸ h01)
  have hne12 : v₁ ≠ v₂ := fun h => D.loopless v₁ (h ▸ h12)
  have hne02 : v₀ ≠ v₂ := fun h => hOr v₀ v₁ h01 (h ▸ h12)
  have h3 : ({v₀, v₁, v₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
  have hle : ({v₀, v₁, v₂} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- **(Lemma L1)** In every sink-free oriented graph, every vertex of out-degree `1` is a Seymour
vertex. -/
lemma isSeymourVertex_of_outDeg_eq_one {D : Digraph V}
    (hsf : D.SinkFree) (hOr : IsOriented D) {v : V} (hv : (D.outN {v}).card = 1) :
    IsSeymourVertex D v := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hv
  have hvx : D.adj v x := by
    have : x ∈ D.outN {v} := hx ▸ Finset.mem_singleton_self x
    simpa [Digraph.mem_outN] using this
  obtain ⟨y, hxy⟩ := hsf x
  have hy_mem : y ∈ secondOutN D v := by
    refine mem_secondOutN.mpr ⟨fun h => hOr v x hvx (h ▸ hxy), fun hvy => ?_, x, hvx, hxy⟩
    have hy_in : y ∈ D.outN {v} := by simpa [Digraph.mem_outN] using hvy
    rw [hx, Finset.mem_singleton] at hy_in
    exact D.loopless x (hy_in ▸ hxy)
  unfold IsSeymourVertex
  rw [hv]
  exact Finset.card_pos.mpr ⟨y, hy_mem⟩

/-- **(Lemma L2)** In every oriented graph with minimum out-degree `≥ 2`, every vertex of
out-degree `2` is a Seymour vertex. -/
lemma isSeymourVertex_of_outDeg_eq_two {D : Digraph V}
    (hmin2 : ∀ w : V, 2 ≤ (D.outN {w}).card) (hOr : IsOriented D)
    {v : V} (hv : (D.outN {v}).card = 2) :
    IsSeymourVertex D v := by
  obtain ⟨x, y, hxy_ne, hpair⟩ := Finset.card_eq_two.mp hv
  have hvx : D.adj v x := by
    have : x ∈ D.outN {v} := hpair ▸ Finset.mem_insert_self x {y}
    simpa [Digraph.mem_outN] using this
  have hvy : D.adj v y := by
    have : y ∈ D.outN {v} := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    simpa [Digraph.mem_outN] using this
  have hpush : ∀ a b : V, D.adj v a → D.adj v b → ¬ D.adj a b →
      D.outN {v} = {a, b} → D.outN {a} ⊆ secondOutN D v := by
    intro a b hva _ hnab hset w hw
    have haw : D.adj a w := by simpa [Digraph.mem_outN] using hw
    refine mem_secondOutN.mpr ⟨fun h => hOr v a hva (h ▸ haw), fun hvw => ?_, a, hva, haw⟩
    have hw_in : w ∈ D.outN {v} := by simpa [Digraph.mem_outN] using hvw
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with hwa | hwb
    · exact D.loopless a (hwa ▸ haw)
    · exact hnab (hwb ▸ haw)
  unfold IsSeymourVertex
  rw [hv]
  by_cases hxy : D.adj x y
  · have hnyx : ¬ D.adj y x := hOr x y hxy
    have hsub := hpush y x hvy hvx hnyx (by rw [hpair, Finset.pair_comm])
    exact (hmin2 y).trans (Finset.card_le_card hsub)
  · have hsub := hpush x y hvx hvy hxy hpair
    exact (hmin2 x).trans (Finset.card_le_card hsub)

/-- **Theorem 2.1 (Universal Two-Low-Outdegree Criterion for Two Seymour Vertices):**
Every finite sink-free oriented graph containing at least `2` vertices of out-degree `≤ 2` has at
least `2` distinct Seymour vertices. -/
theorem sinkFree_two_seymour_of_two_deg_le_two {D : Digraph V}
    (hsf : D.SinkFree) (hOr : IsOriented D)
    (hlow : 2 ≤ (Finset.univ.filter fun v : V => (D.outN {v}).card ≤ 2).card) :
    2 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hpos : ∀ v : V, 1 ≤ (D.outN {v}).card := (sinkFree_iff_forall_outN_pos D).mp hsf
  let V₁ : Finset V := Finset.univ.filter fun v => (D.outN {v}).card = 1
  let Vlow : Finset V := Finset.univ.filter fun v => (D.outN {v}).card ≤ 2
  by_cases hV₁_ge2 : 2 ≤ V₁.card
  · -- Case A: `|V₁| ≥ 2` — every vertex in `V₁` is a Seymour vertex by (L1).
    have hsub : V₁ ⊆ Finset.univ.filter (IsSeymourVertex D) := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        isSeymourVertex_of_outDeg_eq_one hsf hOr (Finset.mem_filter.mp hv).2⟩
    exact hV₁_ge2.trans (Finset.card_le_card hsub)
  · by_cases hV₁_eq0 : V₁.card = 0
    · -- Case B: `|V₁| = 0`, so `δ⁺(D) ≥ 2` — every vertex in `Vlow` has `d⁺ = 2`, winning by (L2).
      have hmin2 : ∀ w : V, 2 ≤ (D.outN {w}).card := fun w => by
        have h1 := hpos w
        by_contra hlt
        have hw1 : w ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
        have := Finset.card_pos.mpr ⟨w, hw1⟩; omega
      have hsub : Vlow ⊆ Finset.univ.filter (IsSeymourVertex D) := fun v hv => by
        have hv2 : (D.outN {v}).card = 2 := by
          have := (Finset.mem_filter.mp hv).2; have := hmin2 v; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, isSeymourVertex_of_outDeg_eq_two hmin2 hOr hv2⟩
      exact hlow.trans (Finset.card_le_card hsub)
    · -- Case C: `|V₁| = 1`, write `V₁ = {v₁}`.
      have hV₁_eq1 : V₁.card = 1 := by omega
      obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hV₁_eq1
      have hv₁_deg1 : (D.outN {v₁}).card = 1 := by
        have : v₁ ∈ V₁ := hv₁_eq ▸ Finset.mem_singleton_self v₁
        exact (Finset.mem_filter.mp this).2
      have hv₁_sey : IsSeymourVertex D v₁ := isSeymourVertex_of_outDeg_eq_one hsf hOr hv₁_deg1
      have hge2_ne : ∀ w : V, w ≠ v₁ → 2 ≤ (D.outN {w}).card := fun w hne => by
        have h1 := hpos w
        by_contra hlt
        have hw1 : w ∈ V₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩
        rw [hv₁_eq, Finset.mem_singleton] at hw1
        exact hne hw1
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hv₁_deg1
      have hv₁z : D.adj v₁ z := by
        have : z ∈ D.outN {v₁} := hz_eq ▸ Finset.mem_singleton_self z
        simpa [Digraph.mem_outN] using this
      have hz_ne_v₁ : z ≠ v₁ := fun h => D.loopless v₁ (h ▸ hv₁z)
      have hz_deg2 : 2 ≤ (D.outN {z}).card := hge2_ne z hz_ne_v₁
      -- Pick `u ∈ Vlow` with `u ≠ v₁` (so `d⁺(u) = 2`).
      have hex_u : ∃ u ∈ Vlow, u ≠ v₁ := by
        by_contra hall; push Not at hall
        have hsub : Vlow ⊆ {v₁} := fun u hu => Finset.mem_singleton.mpr (hall u hu)
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        change 2 ≤ Vlow.card at hlow
        omega
      obtain ⟨u, hu_low, hu_ne_v₁⟩ := hex_u
      have hu_deg2 : (D.outN {u}).card = 2 := by
        have := (Finset.mem_filter.mp hu_low).2; have := hge2_ne u hu_ne_v₁; omega
      -- Enough to exhibit ANY Seymour vertex `w ≠ v₁`.
      suffices hsecond : ∃ w : V, w ≠ v₁ ∧ IsSeymourVertex D w by
        obtain ⟨w, hw_ne, hw_sey⟩ := hsecond
        have hsub : ({v₁, w} : Finset V) ⊆ Finset.univ.filter (IsSeymourVertex D) := by
          intro t ht
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁_sey⟩
          · rw [Finset.mem_singleton.mp ht']
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_sey⟩
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_pair hw_ne.symm] at hc
      by_cases hu_sey : IsSeymourVertex D u
      · exact ⟨u, hu_ne_v₁, hu_sey⟩
      · have hu_sec_le1 : (secondOutN D u).card ≤ 1 := by
          unfold IsSeymourVertex at hu_sey; rw [hu_deg2] at hu_sey; omega
        obtain ⟨a, b, hab_ne, hu_pair⟩ := Finset.card_eq_two.mp hu_deg2
        have hua : D.adj u a := by
          have : a ∈ D.outN {u} := hu_pair ▸ Finset.mem_insert_self a {b}
          simpa [Digraph.mem_outN] using this
        have hub : D.adj u b := by
          have : b ∈ D.outN {u} := hu_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          simpa [Digraph.mem_outN] using this
        -- Helper: if `w ∈ {a, b}`, `w ≠ v₁`, and `¬ D.adj w other`, then `N⁺(w) ⊆ N⁺⁺(u)`, contradiction!
        have hblock : ∀ p q : V, D.outN {u} = {p, q} → D.adj u p → ¬ D.adj p q → p = v₁ := by
          intro p q hset hup hnpq
          by_contra hp_ne
          have hsub : D.outN {p} ⊆ secondOutN D u := by
            intro t ht
            have hpt : D.adj p t := by simpa [Digraph.mem_outN] using ht
            refine mem_secondOutN.mpr ⟨fun h => hOr u p hup (h ▸ hpt), fun hut => ?_, p, hup, hpt⟩
            have ht_in : t ∈ D.outN {u} := by simpa [Digraph.mem_outN] using hut
            rw [hset, Finset.mem_insert, Finset.mem_singleton] at ht_in
            rcases ht_in with htp | htq
            · exact D.loopless p (htp ▸ hpt)
            · exact hnpq (htq ▸ hpt)
          have hc := (hge2_ne p hp_ne).trans (Finset.card_le_card hsub)
          omega
        -- Hence `a` and `b` MUST be adjacent, and the sink of `{a, b}` MUST be `v₁`!
        have hex_x : ∃ x : V, x ≠ v₁ ∧ D.outN {u} = {x, v₁} ∧ D.adj u x ∧ D.adj u v₁ ∧ D.adj x v₁ := by
          by_cases hab : D.adj a b
          · have hb_eq : b = v₁ := hblock b a (by rw [hu_pair, Finset.pair_comm]) hub (hOr a b hab)
            subst hb_eq
            exact ⟨a, hab_ne, hu_pair, hua, hub, hab⟩
          · by_cases hba : D.adj b a
            · have ha_eq : a = v₁ := hblock a b hu_pair hua (hOr b a hba)
              subst ha_eq
              exact ⟨b, hab_ne.symm, by rw [hu_pair, Finset.pair_comm], hub, hua, hba⟩
            · have ha_eq : a = v₁ := hblock a b hu_pair hua hab
              have hb_eq : b = v₁ := hblock b a (by rw [hu_pair, Finset.pair_comm]) hub hba
              exact False.elim (hab_ne (ha_eq.trans hb_eq.symm))
        obtain ⟨x, hx_ne_v₁, hu_xv₁, hux, huv₁, hxv₁⟩ := hex_x
        -- `z ∈ secondOutN D u`, forcing `secondOutN D u = {z}`!
        have hz_sec : z ∈ secondOutN D u := by
          refine mem_secondOutN.mpr ⟨fun h => hOr u v₁ huv₁ (h ▸ hv₁z), fun huz => ?_, v₁, huv₁, hv₁z⟩
          have hz_in : z ∈ D.outN {u} := by simpa [Digraph.mem_outN] using huz
          rw [hu_xv₁, Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with hzx | hzv₁
          · exact hOr x v₁ hxv₁ (hzx ▸ hv₁z)
          · exact hz_ne_v₁ hzv₁
        have hu_sec_eq : secondOutN D u = {z} :=
          (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hz_sec) (by simpa)).symm
        -- Every out-neighbor of `x` other than `v₁` lands in `secondOutN D u = {z}`, so `N⁺(x) = {v₁, z}`!
        have hx_out_sub : D.outN {x} ⊆ {v₁, z} := by
          intro w hw
          have hxw : D.adj x w := by simpa [Digraph.mem_outN] using hw
          by_cases hwv₁ : w = v₁
          · exact Finset.mem_insert.mpr (Or.inl hwv₁)
          · have hw_sec : w ∈ secondOutN D u := by
              refine mem_secondOutN.mpr ⟨fun h => hOr u x hux (h ▸ hxw), fun huw => ?_, x, hux, hxw⟩
              have hw_in : w ∈ D.outN {u} := by simpa [Digraph.mem_outN] using huw
              rw [hu_xv₁, Finset.mem_insert, Finset.mem_singleton] at hw_in
              rcases hw_in with hwx | hwv₁'
              · exact D.loopless x (hwx ▸ hxw)
              · exact hwv₁ hwv₁'
            rw [hu_sec_eq, Finset.mem_singleton] at hw_sec
            exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hw_sec)
        have hx_deg_eq : (D.outN {x}).card = 2 := by
          have h1 := hge2_ne x hx_ne_v₁
          have h2 := Finset.card_le_card hx_out_sub
          rw [Finset.card_pair hz_ne_v₁.symm] at h2
          omega
        have hx_out_eq : D.outN {x} = {v₁, z} :=
          Finset.eq_of_subset_of_card_le hx_out_sub (by rw [hx_deg_eq, Finset.card_pair hz_ne_v₁.symm])
        have hxz : D.adj x z := by
          have : z ∈ D.outN {x} := hx_out_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
          simpa [Digraph.mem_outN] using this
        -- Therefore `N⁺(z) ⊆ secondOutN D x`, so `x ≠ v₁` is our second Seymour vertex!
        have hz_sub_secx : D.outN {z} ⊆ secondOutN D x := by
          intro t ht
          have hzt : D.adj z t := by simpa [Digraph.mem_outN] using ht
          refine mem_secondOutN.mpr ⟨fun h => hOr x z hxz (h ▸ hzt), fun hxt => ?_, z, hxz, hzt⟩
          have ht_in : t ∈ D.outN {x} := by simpa [Digraph.mem_outN] using hxt
          rw [hx_out_eq, Finset.mem_insert, Finset.mem_singleton] at ht_in
          rcases ht_in with htv₁ | htz
          · exact hOr v₁ z hv₁z (htv₁ ▸ hzt)
          · exact D.loopless z (htz ▸ hzt)
        refine ⟨x, hx_ne_v₁, ?_⟩
        unfold IsSeymourVertex
        rw [hx_deg_eq]
        exact hz_deg2.trans (Finset.card_le_card hz_sub_secx)

/-- Two distinct Seymour vertices directly from the `|A| ≤ 3|V| - 3` arc bound. -/
theorem sinkFree_two_seymour_of_arc_bound [Nonempty V] {D : Digraph V}
    (hsf : D.SinkFree) (hOr : IsOriented D)
    (harc : (arcFinset D).card ≤ 3 * Fintype.card V - 3) :
    2 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hpos : ∀ v : V, 1 ≤ (D.outN {v}).card := (sinkFree_iff_forall_outN_pos D).mp hsf
  have hV3 : 3 ≤ Fintype.card V := card_ge_three_of_sinkFree_oriented hsf hOr
  let V₁ := Finset.univ.filter fun v : V => (D.outN {v}).card = 1
  let V₂ := Finset.univ.filter fun v : V => (D.outN {v}).card = 2
  let V₃ := Finset.univ.filter fun v : V => 3 ≤ (D.outN {v}).card
  let Vlow := Finset.univ.filter fun v : V => (D.outN {v}).card ≤ 2
  have hdisj12 : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hVlow_eq : Vlow = V₁ ∪ V₂ := by
    ext v; simp only [Vlow, V₁, V₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have := hpos v; omega
  have hdisj_low3 : Disjoint Vlow V₃ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have huniv_eq : Vlow ∪ V₃ = Finset.univ := by
    ext v; simp only [Vlow, V₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hcard_tot : V₁.card + V₂.card + V₃.card = Fintype.card V := by
    have h1 : (Vlow ∪ V₃).card = Fintype.card V := by rw [huniv_eq, Finset.card_univ]
    rw [Finset.card_union_of_disjoint hdisj_low3, hVlow_eq, Finset.card_union_of_disjoint hdisj12] at h1
    exact h1
  have hsum_lb : V₁.card + 2 * V₂.card + 3 * V₃.card ≤ (arcFinset D).card := by
    rw [← sum_outN_card_eq_arcFinset_card D, ← huniv_eq,
      Finset.sum_union hdisj_low3, hVlow_eq, Finset.sum_union hdisj12]
    have h1 : V₁.card ≤ ∑ v ∈ V₁, (D.outN {v}).card := by
      calc V₁.card = ∑ _v ∈ V₁, 1 := by simp
        _ ≤ ∑ v ∈ V₁, (D.outN {v}).card := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
    have h2 : 2 * V₂.card ≤ ∑ v ∈ V₂, (D.outN {v}).card := by
      calc 2 * V₂.card = ∑ _v ∈ V₂, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V₂, (D.outN {v}).card := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
    have h3 : 3 * V₃.card ≤ ∑ v ∈ V₃, (D.outN {v}).card := by
      calc 3 * V₃.card = ∑ _v ∈ V₃, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V₃, (D.outN {v}).card := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    omega
  have hlow2 : 2 ≤ Vlow.card := by
    rw [hVlow_eq, Finset.card_union_of_disjoint hdisj12]
    omega
  exact sinkFree_two_seymour_of_two_deg_le_two hsf hOr hlow2

/-- When `δ⁺(D) ≥ 2` and `|A| ≤ 3|V| - 6`, at least `6` vertices have out-degree `2`, yielding at
least `6` Seymour vertices. -/
theorem deltaOut_two_six_seymour_of_arc_bound [Nonempty V] {D : Digraph V}
    (hmin2 : ∀ v : V, 2 ≤ (D.outN {v}).card) (hOr : IsOriented D)
    (harc : (arcFinset D).card ≤ 3 * Fintype.card V - 6) :
    6 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hsf : D.SinkFree := (sinkFree_iff_forall_outN_pos D).mpr fun v => by have := hmin2 v; omega
  have hV3 : 3 ≤ Fintype.card V := card_ge_three_of_sinkFree_oriented hsf hOr
  let V₂ := Finset.univ.filter fun v : V => (D.outN {v}).card = 2
  let V₃ := Finset.univ.filter fun v : V => 3 ≤ (D.outN {v}).card
  have hdisj : Disjoint V₂ V₃ := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have huniv : V₂ ∪ V₃ = Finset.univ := by
    ext v; simp only [V₂, V₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hmin2 v; omega
  have hcard : V₂.card + V₃.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hsum : 2 * V₂.card + 3 * V₃.card ≤ (arcFinset D).card := by
    rw [← sum_outN_card_eq_arcFinset_card D, ← huniv, Finset.sum_union hdisj]
    have h2 : 2 * V₂.card ≤ ∑ v ∈ V₂, (D.outN {v}).card := by
      calc 2 * V₂.card = ∑ _v ∈ V₂, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V₂, (D.outN {v}).card := Finset.sum_le_sum fun v hv => by
            have := (Finset.mem_filter.mp hv).2; omega
    have h3 : 3 * V₃.card ≤ ∑ v ∈ V₃, (D.outN {v}).card := by
      calc 3 * V₃.card = ∑ _v ∈ V₃, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ V₃, (D.outN {v}).card := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    omega
  have hV₂_6 : 6 ≤ V₂.card := by omega
  have hsub : V₂ ⊆ Finset.univ.filter (IsSeymourVertex D) := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v,
      isSeymourVertex_of_outDeg_eq_two hmin2 hOr (Finset.mem_filter.mp hv).2⟩
  exact hV₂_6.trans (Finset.card_le_card hsub)

/-- **Theorem 2.1 (Planar Sink-Free Two-Seymour-Vertices Theorem):**
Every finite nonempty sink-free simple planar oriented graph has at least `2` distinct Seymour
vertices. -/
theorem planar_sinkFree_two_seymour {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    (hsf : D.SinkFree) (hOr : IsOriented D) :
    2 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hV3 : 3 ≤ Fintype.card M.Vertex := card_ge_three_of_sinkFree_oriented hsf hOr
  have harc : (arcFinset D).card ≤ 3 * Fintype.card M.Vertex - 3 := by
    rw [oriented_arcFinset_card_eq_underlying_edgeFinset_card hOr]
    have h6 := planar_subgraph_edgeFinset_card_le M hP hS hV3 hemb
    omega
  exact sinkFree_two_seymour_of_arc_bound hsf hOr harc

/-- **Theorem 2.1 (Planar `δ⁺ ≥ 2` Six-Seymour-Vertices Theorem):**
Every finite nonempty simple planar oriented graph with minimum out-degree `≥ 2` has at least `6`
distinct Seymour vertices. -/
theorem planar_deltaOut_two_six_seymour {D_dart : Type*} [Fintype D_dart] [DecidableEq D_dart]
    (M : CombMap D_dart) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    [Nonempty M.Vertex] {D : Digraph M.Vertex}
    (hemb : underlyingGraph D ≤ M.toSimpleGraph)
    (hmin2 : ∀ v : M.Vertex, 2 ≤ (D.outN {v}).card) (hOr : IsOriented D) :
    6 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hsf : D.SinkFree := (sinkFree_iff_forall_outN_pos D).mpr fun v => by have := hmin2 v; omega
  have hV3 : 3 ≤ Fintype.card M.Vertex := card_ge_three_of_sinkFree_oriented hsf hOr
  have harc : (arcFinset D).card ≤ 3 * Fintype.card M.Vertex - 6 := by
    rw [oriented_arcFinset_card_eq_underlying_edgeFinset_card hOr]
    exact planar_subgraph_edgeFinset_card_le M hP hS hV3 hemb
  exact deltaOut_two_six_seymour_of_arc_bound hmin2 hOr harc

/-- **Theorem 2.1 (`$K_5$-Minor-Free` Sink-Free Two-Seymour-Vertices Theorem):**
Every finite nonempty sink-free `$K_5$-minor-free` oriented graph has at least `2` Seymour vertices. -/
theorem k5MinorFree_sinkFree_two_seymour [Nonempty V] {D : Digraph V}
    (hfree : K5MinorFree (underlyingGraph D)) (hsf : D.SinkFree) (hOr : IsOriented D) :
    2 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hV3 : 3 ≤ Fintype.card V := card_ge_three_of_sinkFree_oriented hsf hOr
  have harc : (arcFinset D).card ≤ 3 * Fintype.card V - 3 := by
    rw [oriented_arcFinset_card_eq_underlying_edgeFinset_card hOr]
    have h6 := k5MinorFree_edgeFinset_card_le hfree hV3
    omega
  exact sinkFree_two_seymour_of_arc_bound hsf hOr harc

/-- **Theorem 2.1 (`$K_5$-Minor-Free` `δ⁺ ≥ 2` Six-Seymour-Vertices Theorem):** -/
theorem k5MinorFree_deltaOut_two_six_seymour [Nonempty V] {D : Digraph V}
    (hfree : K5MinorFree (underlyingGraph D))
    (hmin2 : ∀ v : V, 2 ≤ (D.outN {v}).card) (hOr : IsOriented D) :
    6 ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hsf : D.SinkFree := (sinkFree_iff_forall_outN_pos D).mpr fun v => by have := hmin2 v; omega
  have hV3 : 3 ≤ Fintype.card V := card_ge_three_of_sinkFree_oriented hsf hOr
  have harc : (arcFinset D).card ≤ 3 * Fintype.card V - 6 := by
    rw [oriented_arcFinset_card_eq_underlying_edgeFinset_card hOr]
    exact k5MinorFree_edgeFinset_card_le hfree hV3
  exact deltaOut_two_six_seymour_of_arc_bound hmin2 hOr harc

/-- **Theorem 2.1 (Partial-`3`-Tree Sink-Free Two-Seymour-Vertices Theorem):**
Every finite nonempty sink-free oriented partial `3`-tree (`tw ≤ 3`) has at least `2` Seymour
vertices. -/
theorem partialThreeTree_sinkFree_two_seymour [Nonempty V] {D : Digraph V}
    (h3 : IsPartialKTree (underlyingGraph D) 3) (hsf : D.SinkFree) (hOr : IsOriented D) :
    2 ≤ (Finset.univ.filter (IsSeymourVertex D)).card :=
  k5MinorFree_sinkFree_two_seymour (isPartialKTree_no_completeMinor h3) hsf hOr

/-- **Theorem 2.1 (Partial-`3`-Tree `δ⁺ ≥ 2` Six-Seymour-Vertices Theorem):** -/
theorem partialThreeTree_deltaOut_two_six_seymour [Nonempty V] {D : Digraph V}
    (h3 : IsPartialKTree (underlyingGraph D) 3)
    (hmin2 : ∀ v : V, 2 ≤ (D.outN {v}).card) (hOr : IsOriented D) :
    6 ≤ (Finset.univ.filter (IsSeymourVertex D)).card :=
  k5MinorFree_deltaOut_two_six_seymour (isPartialKTree_no_completeMinor h3) hmin2 hOr

/-! ### Multi-Terminal-SCC Closure (`GaloisResidual` × `DirectedConnectivity`) -/

/-- Terminal (sink) strongly connected components of `D`: SCCs with no outgoing arc in the
condensation DAG `condensationDigraph D`. -/
noncomputable def terminalSCCs (D : Digraph V) : Finset (SCC D) :=
  Finset.univ.filter fun C : SCC D => ∀ C' : SCC D, ¬ (condensationDigraph D).adj C C'

/-- **Theorem 2.1 (Multi-Terminal-SCC Seymour-Vertex Floor):**
If the condensation DAG of a finite oriented graph `D` has `t` terminal (sink) strongly connected
components, then `D` contains at least `t` pairwise distinct Seymour vertices. -/
theorem multiTerminalSCC_seymour_vertices {D : Digraph V} (hOr : IsOriented D) :
    (terminalSCCs D).card ≤ (Finset.univ.filter (IsSeymourVertex D)).card := by
  have hex_in_term : ∀ C ∈ terminalSCCs D,
      ∃ v : V, Quotient.mk (sccSetoid D) v = C ∧ IsSeymourVertex D v := by
    intro C hC
    have hno_out : ∀ C' : SCC D, ¬ (condensationDigraph D).adj C C' := (Finset.mem_filter.mp hC).2
    let S : Finset V := Finset.univ.filter fun v : V => Quotient.mk (sccSetoid D) v = C
    obtain ⟨v₀, hv₀⟩ := Quotient.exists_rep C
    have hSne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
    have : Nonempty {x : V // x ∈ S} := ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩⟩
    have hOutClosed : ∀ x ∈ S, ∀ y : V, D.adj x y → y ∈ S := by
      intro x hx y hxy
      have hxC : Quotient.mk (sccSetoid D) x = C := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
      by_contra hyne
      exact hno_out (Quotient.mk (sccSetoid D) y) ⟨fun h => hyne h.symm, x, y, hxC, rfl, hxy⟩
    have hOrS : IsOriented (D.induce S) := fun a b hab hba => hOr a.1 b.1 hab hba
    obtain ⟨v, hv⟩ := seymour_second_neighborhood_theorem (G := D.induce S) hOrS
    have h1 : ((D.induce S).outN {v}).card = (D.outN {v.1}).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx
        have hvx : D.adj v.1 x.1 := by simpa [Digraph.mem_outN, Digraph.induce] using hx
        simpa [Digraph.mem_outN] using hvx
      · intro y hy
        have hvy : D.adj v.1 y := by simpa [Digraph.mem_outN] using hy
        have hyS : y ∈ S := hOutClosed v.1 v.2 y hvy
        exact ⟨⟨y, hyS⟩, by simpa [Digraph.mem_outN, Digraph.induce] using hvy, rfl⟩
    have h2 : (secondOutN (D.induce S) v).card = (secondOutN D v.1).card := by
      refine Finset.card_bij (fun x _ => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro x hx
        rcases mem_secondOutN.mp hx with ⟨hne, hnadj, u, hvu, hux⟩
        exact mem_secondOutN.mpr ⟨fun h => hne (Subtype.ext h), hnadj, u.1, hvu, hux⟩
      · intro y hy
        rcases mem_secondOutN.mp hy with ⟨hne, hnadj, u, hvu, huy⟩
        have huS : u ∈ S := hOutClosed v.1 v.2 u hvu
        have hyS : y ∈ S := hOutClosed u huS y huy
        exact ⟨⟨y, hyS⟩, mem_secondOutN.mpr
          ⟨fun h => hne (congrArg Subtype.val h), hnadj, ⟨u, huS⟩, hvu, huy⟩, rfl⟩
    refine ⟨v.1, (Finset.mem_filter.mp v.2).2, ?_⟩
    unfold IsSeymourVertex
    omega
  choose f hf using hex_in_term
  let g : SCC D → V := fun C =>
    if h : C ∈ terminalSCCs D then f C h
    else Classical.choice (by
      by_cases hne : Nonempty V
      · exact hne
      · exact False.elim (by obtain ⟨x, _⟩ := Quotient.exists_rep C; exact hne ⟨x⟩))
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro C hC
    have hCm : C ∈ terminalSCCs D := hC
    have hEq : g C = f C hCm := by simp only [g, hCm, ↓reduceDIte]
    rw [Finset.mem_coe, hEq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf C hCm).2⟩
  · intro C₁ hC₁ C₂ hC₂ heq
    have h1 : C₁ ∈ terminalSCCs D := hC₁
    have h2 : C₂ ∈ terminalSCCs D := hC₂
    have heq' : f C₁ h1 = f C₂ h2 := by
      have hg1 : g C₁ = f C₁ h1 := by simp only [g, h1, ↓reduceDIte]
      have hg2 : g C₂ = f C₂ h2 := by simp only [g, h2, ↓reduceDIte]
      rw [← hg1, ← hg2]
      exact heq
    rw [← (hf C₁ h1).1, ← (hf C₂ h2).1, heq']

/-- Two distinct Seymour vertices whenever the condensation DAG has at least `2` terminal SCCs. -/
theorem two_seymour_of_two_terminalSCCs {D : Digraph V} (hOr : IsOriented D)
    (ht : 2 ≤ (terminalSCCs D).card) :
    ∃ u v : V, u ≠ v ∧ IsSeymourVertex D u ∧ IsSeymourVertex D v := by
  have h2 := ht.trans (multiTerminalSCC_seymour_vertices hOr)
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (IsSeymourVertex D)).card)
  exact ⟨u, v, huv, (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩

end TwoSeymourVertices

/-! ## Section 3: Theorem 2.2 — Real-Weighted Sub-Balanced / Eulerian Sullivan & Perron-Spectral SNC -/

section WeightedSullivanAndPerron

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 2.2(1a) (Real-Weighted Sub-Balanced Sullivan Theorem):**
For every finite nonempty oriented graph `D`, nonnegative weight `w : V → ℝ`, and demand function
`w_in : V → ℝ` satisfying `w_in v ≤ w(N_D^+(v))` for all `v`, there exists `v` with
`w_in v ≤ w(N_D^{++}(v))`. -/
theorem weighted_subBalanced_sullivan [Nonempty V] {D : Digraph V} (hOr : IsOriented D)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    {w_in : V → ℝ} (hbal : ∀ v : V, w_in v ≤ ∑ x ∈ D.outN {v}, w x) :
    ∃ v : V, w_in v ≤ ∑ y ∈ secondOutN D v, w y := by
  obtain ⟨v, hv⟩ := real_weighted_seymour_second_neighborhood_theorem hOr hw
  exact ⟨v, (hbal v).trans hv⟩

/-- **Theorem 2.2(1b) (Real-Weighted In-Le-Out Sullivan Corollary):**
If `w(N_D^-(v)) ≤ w(N_D^+(v))` for every `v` under nonnegative real weights `w`, then some vertex
satisfies `w(N_D^-(v)) ≤ w(N_D^{++}(v))`. -/
theorem weighted_inLeOut_sullivan [Nonempty V] {D : Digraph V} (hOr : IsOriented D)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hbal : ∀ v : V, ∑ x ∈ D.inN {v}, w x ≤ ∑ x ∈ D.outN {v}, w x) :
    ∃ v : V, ∑ x ∈ D.inN {v}, w x ≤ ∑ y ∈ secondOutN D v, w y :=
  weighted_subBalanced_sullivan hOr hw hbal

/-- **Theorem 2.2(1c) (All-Degree Sub-Balanced / Eulerian Sullivan Theorem):**
Every finite nonempty oriented graph `D` of arbitrary degree satisfying `d^-(v) ≤ d^+(v)` for all
`v` is automatically Eulerian (`d^-(v) = d^+(v)` everywhere) and satisfies Sullivan's Conjecture
(`∃ v, |N_D^-(v)| ≤ |N_D^{++}(v)|`). -/
theorem eulerian_sullivan_all_deg [Nonempty V] {D : Digraph V} (hOr : IsOriented D)
    (hbal : ∀ v : V, (D.inN {v}).card ≤ (D.outN {v}).card) :
    (∀ v : V, (D.inN {v}).card = (D.outN {v}).card) ∧ ∃ v : V, IsSullivanVertex D v := by
  have hsum_eq : ∑ v : V, (D.inN {v}).card = ∑ v : V, (D.outN {v}).card := by
    rw [sum_inN_card_eq_arcFinset_card, sum_outN_card_eq_arcFinset_card]
  have heq : ∀ v : V, (D.inN {v}).card = (D.outN {v}).card := fun v =>
    (Finset.sum_eq_sum_iff_of_le (fun u _ => hbal u)).mp hsum_eq v (Finset.mem_univ v)
  obtain ⟨v, hv⟩ := seymour_second_neighborhood_theorem hOr
  exact ⟨heq, v, by unfold IsSullivanVertex; rw [heq v]; exact hv⟩

/-- **Theorem 2.2(2) (Perron–Spectral Second-Neighborhood Theorem):**
On every finite strongly connected oriented graph `D` with `2 ≤ |V|`, the positive right Perron
eigenvector `w` (`adjMatrix D *ᵥ w = ρ(D) • w`, `∑ w = 1`, `ρ(D) > 0`) satisfies
`∃ v, ρ(D) * w v ≤ ∑_{y ∈ N_D^{++}(v)} w y`. -/
theorem perron_spectral_snc [Nonempty V] {D : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hOr : IsOriented D) (hSC : D.IsStronglyConnected) :
    ∃ w : V → ℝ,
      (∀ v : V, 0 < w v) ∧
      (∑ v : V, w v = 1) ∧
      0 < perronRoot (adjMatrix D) ∧
      (adjMatrix D) *ᵥ w = perronRoot (adjMatrix D) • w ∧
      ∃ v : V, perronRoot (adjMatrix D) * w v ≤ ∑ y ∈ secondOutN D v, w y := by
  have hirr : IsIrreducible (adjMatrix D) :=
    (isStronglyConnected_iff_isIrreducible_adjMatrix D hcard).mp hSC
  obtain ⟨w, hw_pos, hw_sum, hρ_pos, hAw⟩ := perron_frobenius_exists_right_eigenvector hirr
  have hmul : ∀ v : V, perronRoot (adjMatrix D) * w v = ∑ x ∈ D.outN {v}, w x := by
    intro v
    have hv := congrFun hAw v
    simp only [Matrix.mulVec, dotProduct, adjMatrix, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at hv
    rw [← hv, ← Finset.sum_filter]
    congr 1
    ext x
    simp [Digraph.mem_outN]
  obtain ⟨v, hv⟩ := weighted_subBalanced_sullivan hOr (fun u => le_of_lt (hw_pos u))
    (w_in := fun u => perronRoot (adjMatrix D) * w u) (fun u => le_of_eq (hmul u))
  exact ⟨w, hw_pos, hw_sum, hρ_pos, hAw, v, hv⟩

end WeightedSullivanAndPerron

/-! ## Section 4: Theorem 2.3 — Oriented Split Sullivan & 12-Vertex Core-Localization Refutation -/

section OrientedSplitSullivan

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `(Y, X)` is an oriented split decomposition of `D`: `D` is oriented, `Y` and `X` partition `V`,
`D[Y]` is a tournament, and `X` is an independent set. -/
def IsOrientedSplit (D : Digraph V) (Y X : Finset V) : Prop :=
  IsOriented D ∧
  Disjoint Y X ∧
  Y ∪ X = Finset.univ ∧
  (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → D.adj u v ∨ D.adj v u) ∧
  (∀ u ∈ X, ∀ v ∈ X, ¬ D.adj u v)

/-- **Theorem 2.3(1) (Source-Core Oriented Split Sullivan):**
Every finite nonempty oriented split graph `(D, Y, X)` in which `Y = ∅` or `D[Y]` has a source
vertex `y₀ ∈ Y` (`∀ y ∈ Y, ¬ D.adj y y₀`) satisfies Sullivan's Conjecture. -/
theorem split_sullivan_of_sourceCore [Nonempty V] {D : Digraph V} {Y X : Finset V}
    (hsplit : IsOrientedSplit D Y X)
    (hsrc : Y = ∅ ∨ ∃ y₀ ∈ Y, ∀ y ∈ Y, ¬ D.adj y y₀) :
    ∃ v : V, IsSullivanVertex D v := by
  obtain ⟨hOr, hdisj, huniv, htour, hind⟩ := hsplit
  rcases hsrc with rfl | ⟨y₀, hy₀Y, hy₀_src⟩
  · -- `Y = ∅`, so `X = univ` is independent and every vertex has `d⁻ = 0`.
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨v₀, ?_⟩
    have hv₀X : v₀ ∈ X := by
      have : v₀ ∈ (∅ : Finset V) ∪ X := huniv ▸ Finset.mem_univ v₀
      simpa using this
    have hin0 : D.inN {v₀} = ∅ := by
      ext u; simp only [Digraph.mem_inN, Finset.mem_singleton, exists_eq_left,
        Finset.notMem_empty, iff_false]
      have huX : u ∈ X := by
        have : u ∈ (∅ : Finset V) ∪ X := huniv ▸ Finset.mem_univ u
        simpa using this
      exact hind u huX v₀ hv₀X
    unfold IsSullivanVertex; rw [hin0]; simp
  · by_cases hzero : ∃ x ∈ X, (D.inN {x}).card = 0
    · obtain ⟨x, _, hx0⟩ := hzero
      exact ⟨x, by unfold IsSullivanVertex; rw [hx0]; exact Nat.zero_le _⟩
    · push Not at hzero
      -- Every `x ∈ X` has an in-neighbor, which must lie in `Y`. Hence `N⁻(y₀) ⊆ N⁺⁺(y₀)`!
      refine ⟨y₀, ?_⟩
      unfold IsSullivanVertex
      refine Finset.card_le_card fun x hx => ?_
      have hxy₀ : D.adj x y₀ := by simpa [Digraph.mem_inN] using hx
      have hxX : x ∈ X := by
        have hxU : x ∈ Y ∪ X := huniv ▸ Finset.mem_univ x
        rcases Finset.mem_union.mp hxU with hxY | hxX
        · exact False.elim (hy₀_src x hxY hxy₀)
        · exact hxX
      have hx_pos : 0 < (D.inN {x}).card := Nat.pos_of_ne_zero (hzero x hxX)
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
      have hwx : D.adj w x := by simpa [Digraph.mem_inN] using hw
      have hwY : w ∈ Y := by
        have hwU : w ∈ Y ∪ X := huniv ▸ Finset.mem_univ w
        rcases Finset.mem_union.mp hwU with hwY | hwX
        · exact hwY
        · exact False.elim (hind w hwX x hxX hwx)
      have hw_ne : w ≠ y₀ := fun h => hOr x y₀ hxy₀ (h ▸ hwx)
      have hy₀w : D.adj y₀ w := (htour y₀ hy₀Y w hwY hw_ne.symm).resolve_right (hy₀_src w hwY)
      exact mem_secondOutN.mpr
        ⟨fun h => D.loopless y₀ (h ▸ hxy₀), hOr x y₀ hxy₀, w, hy₀w, hwx⟩

/-- Every finite oriented split graph whose tournament core `D[Y]` is transitive satisfies Sullivan's
Conjecture. -/
theorem split_sullivan_of_transitiveCore [Nonempty V] {D : Digraph V} {Y X : Finset V}
    (hsplit : IsOrientedSplit D Y X)
    (htrans : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, D.adj a b → D.adj b c → D.adj a c) :
    ∃ v : V, IsSullivanVertex D v := by
  apply split_sullivan_of_sourceCore hsplit
  by_cases hY : Y = ∅
  · exact Or.inl hY
  · right
    have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY
    obtain ⟨y₀, hy₀Y, hmin⟩ := Finset.exists_min_image Y (fun y => (Y.filter fun z => D.adj z y).card) hYne
    refine ⟨y₀, hy₀Y, fun z hzY hzy₀ => ?_⟩
    -- If `z → y₀` in transitive `Y`, then `N⁻_Y(z) ⊂ N⁻_Y(y₀)` (strictly smaller since `z` is in the latter!).
    have hsub : Y.filter (fun w => D.adj w z) ⊂ Y.filter (fun w => D.adj w y₀) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heq => ?_⟩
      · rcases Finset.mem_filter.mp hw with ⟨hwY, hwz⟩
        exact Finset.mem_filter.mpr ⟨hwY, htrans w hwY z hzY y₀ hy₀Y hwz hzy₀⟩
      · have hz_mem : z ∈ Y.filter (fun w => D.adj w y₀) := Finset.mem_filter.mpr ⟨hzY, hzy₀⟩
        rw [← heq] at hz_mem
        exact D.loopless z (Finset.mem_filter.mp hz_mem).2
    have hlt := Finset.card_lt_card hsub
    have hle := hmin z hzY
    omega

/-- **Theorem 2.3(2) (All `|Y| ≤ 3` Oriented Split Sullivan, Arbitrary `|X|`):**
Every finite nonempty oriented split graph `(D, Y, X)` with `Y.card ≤ 3` satisfies Sullivan's
Conjecture. -/
theorem split_sullivan_of_card_le_three [Nonempty V] {D : Digraph V} {Y X : Finset V}
    (hsplit : IsOrientedSplit D Y X) (hY3 : Y.card ≤ 3) :
    ∃ v : V, IsSullivanVertex D v := by
  by_cases hsrc : Y = ∅ ∨ ∃ y₀ ∈ Y, ∀ y ∈ Y, ¬ D.adj y y₀
  · exact split_sullivan_of_sourceCore hsplit hsrc
  · push Not at hsrc
    obtain ⟨hY_ne, hno_src⟩ := hsrc
    obtain ⟨hOr, hdisj, huniv, htour, hind⟩ := hsplit
    -- Since `Y ≠ ∅` and `Y` has no source, `Y.card = 3` and `D[Y]` is a directed 3-cycle!
    have hY_eq3 : Y.card = 3 := by
      by_contra hne3
      have hcases : Y.card = 1 ∨ Y.card = 2 := by
        have := Finset.card_pos.mpr hY_ne; omega
      rcases hcases with h1 | h2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        obtain ⟨b, hb, hba⟩ := hno_src a (Finset.mem_singleton_self a)
        rw [Finset.mem_singleton.mp hb] at hba
        exact D.loopless a hba
      · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
        rcases htour a (Finset.mem_insert_self a {b}) b
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hab with h1 | h1
        · obtain ⟨z, hz, hza⟩ := hno_src a (Finset.mem_insert_self a {b})
          rcases Finset.mem_insert.mp hz with hza_eq | hz'
          · exact D.loopless a (hza_eq ▸ hza)
          · rw [Finset.mem_singleton.mp hz'] at hza
            exact hOr a b h1 hza
        · obtain ⟨z, hz, hzb⟩ := hno_src b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          rcases Finset.mem_insert.mp hz with hza_eq | hz'
          · exact hOr b a h1 (hza_eq ▸ hzb)
          · rw [Finset.mem_singleton.mp hz'] at hzb
            exact D.loopless b hzb
    obtain ⟨a, b, c, hab, hac, hbc, hY_eq⟩ := Finset.card_eq_three.mp hY_eq3
    have haY : a ∈ Y := by simp [hY_eq]
    have hbY : b ∈ Y := by simp [hY_eq]
    have hcY : c ∈ Y := by simp [hY_eq]
    -- Relabel `{a, b, c}` as `{y₀, y₁, y₂}` forming `y₀ → y₁ → y₂ → y₀`.
    have hex_cyc : ∃ y₀ y₁ y₂ : V,
        y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₁ ≠ y₂ ∧ Y = {y₀, y₁, y₂} ∧
        D.adj y₀ y₁ ∧ D.adj y₁ y₂ ∧ D.adj y₂ y₀ := by
      rcases htour a haY b hbY hab with h1 | h1
      · -- `a → b`. Since `a` has an in-neighbor in `Y`, it must be `c → a`.
        obtain ⟨z, hzY, hza⟩ := hno_src a haY
        have hca : D.adj c a := by
          rw [hY_eq] at hzY; simp only [Finset.mem_insert, Finset.mem_singleton] at hzY
          rcases hzY with hz_eq | hz_eq | hz_eq
          · exact False.elim (D.loopless a (hz_eq ▸ hza))
          · exact False.elim (hOr a b h1 (hz_eq ▸ hza))
          · exact hz_eq ▸ hza
        -- Since `c` has an in-neighbor in `Y`, it must be `b → c`.
        obtain ⟨w, hwY, hwc⟩ := hno_src c hcY
        have hbc_adj : D.adj b c := by
          rw [hY_eq] at hwY; simp only [Finset.mem_insert, Finset.mem_singleton] at hwY
          rcases hwY with hw_eq | hw_eq | hw_eq
          · exact False.elim (hOr c a hca (hw_eq ▸ hwc))
          · exact hw_eq ▸ hwc
          · exact False.elim (D.loopless c (hw_eq ▸ hwc))
        exact ⟨a, b, c, hab, hac, hbc, hY_eq, h1, hbc_adj, hca⟩
      · -- `b → a`. Since `b` has an in-neighbor in `Y`, it must be `c → b`, and then `a → c`.
        obtain ⟨z, hzY, hzb⟩ := hno_src b hbY
        have hcb : D.adj c b := by
          rw [hY_eq] at hzY; simp only [Finset.mem_insert, Finset.mem_singleton] at hzY
          rcases hzY with hz_eq | hz_eq | hz_eq
          · exact False.elim (hOr b a h1 (hz_eq ▸ hzb))
          · exact False.elim (D.loopless b (hz_eq ▸ hzb))
          · exact hz_eq ▸ hzb
        obtain ⟨w, hwY, hwc⟩ := hno_src c hcY
        have hac_adj : D.adj a c := by
          rw [hY_eq] at hwY; simp only [Finset.mem_insert, Finset.mem_singleton] at hwY
          rcases hwY with hw_eq | hw_eq | hw_eq
          · exact hw_eq ▸ hwc
          · exact False.elim (hOr c b hcb (hw_eq ▸ hwc))
          · exact False.elim (D.loopless c (hw_eq ▸ hwc))
        have hY_sw : Y = {b, a, c} := by rw [hY_eq]; ext t; simp; tauto
        exact ⟨b, a, c, hab.symm, hbc, hac, hY_sw, h1, hac_adj, hcb⟩
    obtain ⟨y₀, y₁, y₂, h01, h02, h12, hY_cyc, ha01, ha12, ha20⟩ := hex_cyc
    have hy₀Y : y₀ ∈ Y := by simp [hY_cyc]
    have hy₁Y : y₁ ∈ Y := by simp [hY_cyc]
    have hy₂Y : y₂ ∈ Y := by simp [hY_cyc]
    -- Suppose for contradiction NO vertex of `V` is a Sullivan vertex.
    by_contra hno_sul
    push Not at hno_sul
    have hlt : ∀ v : V, (secondOutN D v).card < (D.inN {v}).card :=
      fun v => Nat.lt_of_not_ge (hno_sul v)
    -- Helper: for any `x ∈ X`, `N⁺(x)` and `N⁻(x)` are disjoint subsets of `Y`.
    have hx_subY : ∀ x ∈ X, D.outN {x} ⊆ Y ∧ D.inN {x} ⊆ Y ∧ Disjoint (D.outN {x}) (D.inN {x}) := by
      intro x hxX
      refine ⟨fun w hw => ?_, fun w hw => ?_, Finset.disjoint_left.mpr fun w hw1 hw2 => ?_⟩
      · have hxw : D.adj x w := by simpa [Digraph.mem_outN] using hw
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hY | hX
        · exact hY
        · exact False.elim (hind x hxX w hX hxw)
      · have hwx : D.adj w x := by simpa [Digraph.mem_inN] using hw
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hY | hX
        · exact hY
        · exact False.elim (hind w hX x hxX hwx)
      · exact hOr x w (by simpa [Digraph.mem_outN] using hw1) (by simpa [Digraph.mem_inN] using hw2)
    -- Every `x ∈ X` with an out-neighbor `y ∈ Y` must satisfy `N⁺(x) = {y}` and `N⁻(x) = Y \ {y}`!
    have hx_deg21 : ∀ x ∈ X, ∀ y ∈ Y, D.adj x y →
        (D.inN {x}).card = 2 ∧ D.outN {x} = {y} ∧ ∀ z ∈ Y, z ≠ y → D.adj z x := by
      intro x hxX y hyY hxy
      obtain ⟨hsub_out, hsub_in, hdisj_io⟩ := hx_subY x hxX
      have hin_pos : 1 ≤ (D.inN {x}).card := by have := hlt x; omega
      have hout_pos : 1 ≤ (D.outN {x}).card :=
        Finset.card_pos.mpr ⟨y, by simpa [Digraph.mem_outN] using hxy⟩
      have hsum_le3 : (D.outN {x}).card + (D.inN {x}).card ≤ 3 := by
        rw [← Finset.card_union_of_disjoint hdisj_io, ← hY_eq3]
        exact Finset.card_le_card (Finset.union_subset hsub_out hsub_in)
      -- Exclude `(d⁻(x), d⁺(x))` with `d⁻(x) = 1`: `N⁺(x)` is a nonempty proper subset of the 3-cycle `Y`,
      -- so some arc of `Y` exits `N⁺(x)` into `N⁺⁺(x)`, giving `|N⁺⁺(x)| ≥ 1 = d⁻(x)`!
      have hin_ge2 : 2 ≤ (D.inN {x}).card := by
        by_contra hlt2
        have hin1 : (D.inN {x}).card = 1 := by omega
        have hproper : ¬ (y₀ ∈ D.outN {x} ∧ y₁ ∈ D.outN {x} ∧ y₂ ∈ D.outN {x}) := by
          rintro ⟨h0, h1, h2⟩
          have hYsub : Y ⊆ D.outN {x} := by
            intro t ht; rw [hY_cyc] at ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl; exact h0; exact h1; exact h2
          have := Finset.card_le_card hYsub; omega
        have hex_exit : ∃ a b : V, a ∈ D.outN {x} ∧ b ∈ Y ∧ b ∉ D.outN {x} ∧ D.adj a b := by
          by_cases h0 : y₀ ∈ D.outN {x}
          · by_cases h1 : y₁ ∈ D.outN {x}
            · have h2 : y₂ ∉ D.outN {x} := fun h2 => hproper ⟨h0, h1, h2⟩
              exact ⟨y₁, y₂, h1, hy₂Y, h2, ha12⟩
            · exact ⟨y₀, y₁, h0, hy₁Y, h1, ha01⟩
          · by_cases h1 : y₁ ∈ D.outN {x}
            · by_cases h2 : y₂ ∈ D.outN {x}
              · exact ⟨y₂, y₀, h2, hy₀Y, h0, ha20⟩
              · exact ⟨y₁, y₂, h1, hy₂Y, h2, ha12⟩
            · have h2 : y₂ ∈ D.outN {x} := by
                have hy_in : y ∈ D.outN {x} := by simpa [Digraph.mem_outN] using hxy
                rw [hY_cyc] at hyY; simp only [Finset.mem_insert, Finset.mem_singleton] at hyY
                rcases hyY with rfl | rfl | rfl
                · exact False.elim (h0 hy_in)
                · exact False.elim (h1 hy_in)
                · exact hy_in
              exact ⟨y₂, y₀, h2, hy₀Y, h0, ha20⟩
        obtain ⟨u, w, hu_out, hwY, hw_not, huw⟩ := hex_exit
        have hxu : D.adj x u := by simpa [Digraph.mem_outN] using hu_out
        have hxw_not : ¬ D.adj x w := fun h => hw_not (by simpa [Digraph.mem_outN] using h)
        have hw_ne_x : w ≠ x := fun h => (Finset.disjoint_left.mp hdisj hwY) (h ▸ hxX)
        have hw_sec : w ∈ secondOutN D x := mem_secondOutN.mpr ⟨hw_ne_x, hxw_not, u, hxu, huw⟩
        have h1 : 1 ≤ (secondOutN D x).card := Finset.card_pos.mpr ⟨w, hw_sec⟩
        have := hlt x; omega
      have hin2 : (D.inN {x}).card = 2 := by omega
      have hout1 : (D.outN {x}).card = 1 := by omega
      have hout_eq : D.outN {x} = {y} :=
        (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
          (by simpa [Digraph.mem_outN] using hxy)) (by rw [Finset.card_singleton, hout1])).symm
      have hin_eq : D.inN {x} = Y.erase y := by
        refine Finset.eq_of_subset_of_card_le (fun z hz => ?_)
          (by rw [Finset.card_erase_of_mem hyY, hY_eq3, hin2])
        refine Finset.mem_erase.mpr ⟨fun hzy => ?_, hsub_in hz⟩
        subst hzy
        exact hOr x z hxy (by simpa [Digraph.mem_inN] using hz)
      refine ⟨hin2, hout_eq, fun z hzY hzy => ?_⟩
      have hz_in : z ∈ D.inN {x} := by rw [hin_eq]; exact Finset.mem_erase.mpr ⟨hzy, hzY⟩
      simpa [Digraph.mem_inN] using hz_in
    -- `y₀ ∈ N⁺⁺(y₁)`, so `|N⁻(y₁)| ≥ 2`, forcing an in-neighbor `x* ∈ X` of `y₁`.
    have hy₀_sec_y₁ : y₀ ∈ secondOutN D y₁ :=
      mem_secondOutN.mpr ⟨h01, hOr y₀ y₁ ha01, y₂, ha12, ha20⟩
    have hy₁_in_ge2 : 2 ≤ (D.inN {y₁}).card := by
      have h1 : 1 ≤ (secondOutN D y₁).card := Finset.card_pos.mpr ⟨y₀, hy₀_sec_y₁⟩
      have := hlt y₁; omega
    have hex_xstar : ∃ xstar ∈ X, D.adj xstar y₁ := by
      by_contra hno
      push Not at hno
      have hsub : D.inN {y₁} ⊆ {y₀} := by
        intro w hw
        have hwy₁ : D.adj w y₁ := by simpa [Digraph.mem_inN] using hw
        rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwY | hwX
        · rw [hY_cyc] at hwY; simp only [Finset.mem_insert, Finset.mem_singleton] at hwY
          rcases hwY with hw_eq | hw_eq | hw_eq
          · exact Finset.mem_singleton.mpr hw_eq
          · exact False.elim (D.loopless y₁ (hw_eq ▸ hwy₁))
          · exact False.elim (hOr y₁ y₂ ha12 (hw_eq ▸ hwy₁))
        · exact False.elim (hno w hwX hwy₁)
      have := Finset.card_le_card hsub; simp at this; omega
    obtain ⟨xstar, hxstarX, hxstar_y₁⟩ := hex_xstar
    obtain ⟨hxstar_in2, hxstar_out_eq, _⟩ := hx_deg21 xstar hxstarX y₁ hy₁Y hxstar_y₁
    -- `y₂ ∈ N⁺⁺(xstar)` (via `xstar → y₁ → y₂`).
    have hy₂_sec_xstar : y₂ ∈ secondOutN D xstar := by
      refine mem_secondOutN.mpr ⟨fun h => (Finset.disjoint_left.mp hdisj hy₂Y) (h ▸ hxstarX),
        fun h => ?_, y₁, hxstar_y₁, ha12⟩
      have : y₂ ∈ D.outN {xstar} := by simpa [Digraph.mem_outN] using h
      rw [hxstar_out_eq, Finset.mem_singleton] at this
      exact h12 this.symm
    -- Hence `y₁` has NO out-neighbor in `X` (otherwise that out-neighbor is a 2nd vertex in `N⁺⁺(xstar)`!).
    have hy₁_no_outX : ∀ x' ∈ X, ¬ D.adj y₁ x' := by
      intro x' hx'X hy₁x'
      have hx'_ne : x' ≠ xstar := fun h => hOr xstar y₁ hxstar_y₁ (h ▸ hy₁x')
      have hx'_sec : x' ∈ secondOutN D xstar :=
        mem_secondOutN.mpr ⟨hx'_ne, hind xstar hxstarX x' hx'X, y₁, hxstar_y₁, hy₁x'⟩
      have hy₂_ne_x' : y₂ ≠ x' := fun h => (Finset.disjoint_left.mp hdisj hy₂Y) (h ▸ hx'X)
      have hsub : ({y₂, x'} : Finset V) ⊆ secondOutN D xstar := by
        intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hy₂_sec_xstar
        · rw [Finset.mem_singleton.mp ht']; exact hx'_sec
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hy₂_ne_x'] at h2
      have := hlt xstar; omega
    -- Consequently `y₂` has NO in-neighbor in `X` (any such `x` would need `y₁ → x`), so `d⁻(y₂) ≤ 1`!
    have hy₂_in_sub : D.inN {y₂} ⊆ {y₁} := by
      intro w hw
      have hwy₂ : D.adj w y₂ := by simpa [Digraph.mem_inN] using hw
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwY | hwX
      · rw [hY_cyc] at hwY; simp only [Finset.mem_insert, Finset.mem_singleton] at hwY
        rcases hwY with hw_eq | hw_eq | hw_eq
        · exact False.elim (hOr y₂ y₀ ha20 (hw_eq ▸ hwy₂))
        · exact Finset.mem_singleton.mpr hw_eq
        · exact False.elim (D.loopless y₂ (hw_eq ▸ hwy₂))
      · obtain ⟨_, _, hall⟩ := hx_deg21 w hwX y₂ hy₂Y hwy₂
        exact False.elim (hy₁_no_outX w hwX (hall y₁ hy₁Y h12))
    have hy₂_in_le1 : (D.inN {y₂}).card ≤ 1 := by
      have := Finset.card_le_card hy₂_in_sub; simpa using this
    have hy₁_sec_y₂ : y₁ ∈ secondOutN D y₂ :=
      mem_secondOutN.mpr ⟨h12, hOr y₁ y₂ ha12, y₀, ha20, ha01⟩
    have hy₂_sec_ge1 : 1 ≤ (secondOutN D y₂).card := Finset.card_pos.mpr ⟨y₁, hy₁_sec_y₂⟩
    have := hlt y₂
    omega

/-- **Theorem 2.3(1–2) (Combined Oriented Split Sullivan Closure):**
Every finite nonempty oriented split graph `(D, Y, X)` with either `Y = ∅`, a source in `D[Y]`
(including all transitive `D[Y]`), or `|Y| ≤ 3` (with unbounded `|X|`) satisfies Sullivan's
Conjecture. -/
theorem split_sullivan_sourceCore_and_le_three [Nonempty V] {D : Digraph V} {Y X : Finset V}
    (hsplit : IsOrientedSplit D Y X)
    (hcond : Y = ∅ ∨ (∃ y₀ ∈ Y, ∀ y ∈ Y, ¬ D.adj y y₀) ∨ Y.card ≤ 3) :
    ∃ v : V, IsSullivanVertex D v := by
  rcases hcond with h1 | h2 | h3
  · exact split_sullivan_of_sourceCore hsplit (Or.inl h1)
  · exact split_sullivan_of_sourceCore hsplit (Or.inr h2)
  · exact split_sullivan_of_card_le_three hsplit h3

/-! ### Explicit 12-Vertex `|Y| = 4` Core-Localization Refutation (`split12_core_sullivan_refutation`) -/

/-- Boolean adjacency matrix of the explicit 12-vertex source-free (`δ⁻ ≥ 1`) oriented split graph
`D₁₂ = (Y ⊔ X, A)` with `Y = {0, 1, 2, 3}` and `X = {4, …, 11}` where every `y ∈ Y` strictly fails
Sullivan's inequality with exact deficits `(-1, -2, -2, -1)`. -/
def split12AdjB (u v : Fin 12) : Bool :=
  match u.val with
  | 0 => v.val ∈ [3, 5, 8, 10]
  | 1 => v.val ∈ [0, 2, 4, 5, 6, 10, 11]
  | 2 => v.val ∈ [0, 5, 6]
  | 3 => v.val ∈ [1, 2, 4, 5, 6, 7, 9, 10]
  | 4 => v.val ∈ [0]
  | 5 => false
  | 6 => v.val ∈ [0]
  | 7 => v.val ∈ [0, 1]
  | 8 => v.val ∈ [1, 2, 3]
  | 9 => v.val ∈ [0, 1]
  | 10 => v.val ∈ [2]
  | 11 => v.val ∈ [0, 2, 3]
  | _ => false

/-- The 12-vertex oriented split graph `D₁₂` refuting tournament-core Sullivan localization at
`|Y| = 4`. -/
def split12Digraph : Digraph (Fin 12) where
  adj u v := split12AdjB u v = true
  loopless v := by fin_cases v <;> decide

/-- Tournament core `Y = {0, 1, 2, 3}` of `split12Digraph`. -/
def split12Y : Finset (Fin 12) := {0, 1, 2, 3}

/-- Independent set `X = {4, 5, 6, 7, 8, 9, 10, 11}` of `split12Digraph`. -/
def split12X : Finset (Fin 12) := {4, 5, 6, 7, 8, 9, 10, 11}

private def split12InDegB (v : Fin 12) : ℕ :=
  ((List.finRange 12).filter fun u => split12AdjB u v).length

private def split12SecDegB (v : Fin 12) : ℕ :=
  ((List.finRange 12).filter fun w =>
    !(w == v) && !(split12AdjB v w) &&
      (List.finRange 12).any fun u => split12AdjB v u && split12AdjB u w).length

private lemma split12_inN_card_eq (v : Fin 12) :
    (split12Digraph.inN {v}).card = split12InDegB v := by
  unfold split12InDegB
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter _)]
  congr 1; ext u
  simp [split12Digraph, Digraph.mem_inN]

private lemma split12_secondOutN_card_eq (v : Fin 12) :
    (secondOutN split12Digraph v).card = split12SecDegB v := by
  unfold split12SecDegB
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 12).filter _)]
  congr 1; ext w
  simp [split12Digraph, mem_secondOutN, and_assoc]

private lemma split12_oriented_b :
    (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
      !(split12AdjB u v && split12AdjB v u)) = true := by decide

private lemma split12_tour_b :
    (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
      !(u.val < 4 && v.val < 4 && u != v) || (split12AdjB u v || split12AdjB v u)) = true := by
  decide

private lemma split12_indep_b :
    (List.finRange 12).all (fun u => (List.finRange 12).all fun v =>
      !(4 ≤ u.val && 4 ≤ v.val) || !(split12AdjB u v)) = true := by decide

private lemma split12_sourceFree_b :
    (List.finRange 12).all (fun v => decide (1 ≤ split12InDegB v)) = true := by decide

private lemma split12_core_deficits_b :
    (split12SecDegB 0 + 1 == split12InDegB 0 &&
     split12SecDegB 1 + 2 == split12InDegB 1 &&
     split12SecDegB 2 + 2 == split12InDegB 2 &&
     split12SecDegB 3 + 1 == split12InDegB 3) = true := by decide

private lemma split12_sullivan_X_b :
    ([4, 6, 7, 8, 9, 10, 11] : List (Fin 12)).all
      (fun x => decide (split12InDegB x ≤ split12SecDegB x)) = true := by decide

/-- **Theorem 2.3(3) (Explicit 12-Vertex `|Y| = 4` Core-Localization Refutation):**
`split12Digraph` is a source-free (`δ⁻ ≥ 1`) oriented split graph with `|Y| = 4` and `|X| = 8` in
which EVERY tournament-core vertex `y ∈ Y` strictly violates Sullivan's inequality with exact
deficits `(-1, -2, -2, -1)`, while Sullivan vertices exist in the independent set `X`. -/
theorem split12_core_sullivan_refutation :
    IsOrientedSplit split12Digraph split12Y split12X ∧
    split12Y.card = 4 ∧
    split12X.card = 8 ∧
    (∀ v : Fin 12, 1 ≤ (split12Digraph.inN {v}).card) ∧
    (secondOutN split12Digraph 0).card + 1 = (split12Digraph.inN {0}).card ∧
    (secondOutN split12Digraph 1).card + 2 = (split12Digraph.inN {1}).card ∧
    (secondOutN split12Digraph 2).card + 2 = (split12Digraph.inN {2}).card ∧
    (secondOutN split12Digraph 3).card + 1 = (split12Digraph.inN {3}).card ∧
    (∀ y ∈ split12Y, ¬ IsSullivanVertex split12Digraph y) ∧
    (∃ x ∈ split12X, IsSullivanVertex split12Digraph x) := by
  have hOr : IsOriented split12Digraph := by
    intro u v huv hvu
    have h := List.all_eq_true.mp (List.all_eq_true.mp split12_oriented_b u (List.mem_finRange u))
      v (List.mem_finRange v)
    simp [split12Digraph] at huv hvu
    simp [huv, hvu] at h
  have hdisj : Disjoint split12Y split12X := by decide
  have huniv : split12Y ∪ split12X = Finset.univ := by decide
  have hY_iff : ∀ u : Fin 12, u ∈ split12Y ↔ u.val < 4 := by
    intro u; fin_cases u <;> decide
  have hX_iff : ∀ u : Fin 12, u ∈ split12X ↔ 4 ≤ u.val := by
    intro u; fin_cases u <;> decide
  have htour : ∀ u ∈ split12Y, ∀ v ∈ split12Y, u ≠ v →
      split12Digraph.adj u v ∨ split12Digraph.adj v u := by
    intro u hu v hv huv
    have h := List.all_eq_true.mp (List.all_eq_true.mp split12_tour_b u (List.mem_finRange u))
      v (List.mem_finRange v)
    have hu4 : u.val < 4 := (hY_iff u).mp hu
    have hv4 : v.val < 4 := (hY_iff v).mp hv
    simp [hu4, hv4, huv, split12Digraph] at h ⊢
    exact h
  have hind : ∀ u ∈ split12X, ∀ v ∈ split12X, ¬ split12Digraph.adj u v := by
    intro u hu v hv hadj
    have h := List.all_eq_true.mp (List.all_eq_true.mp split12_indep_b u (List.mem_finRange u))
      v (List.mem_finRange v)
    have hu4 : 4 ≤ u.val := (hX_iff u).mp hu
    have hv4 : 4 ≤ v.val := (hX_iff v).mp hv
    simp [split12Digraph] at hadj
    simp [hu4, hv4, hadj] at h
  have hsf_in : ∀ v : Fin 12, 1 ≤ (split12Digraph.inN {v}).card := by
    intro v
    rw [split12_inN_card_eq]
    have h := List.all_eq_true.mp split12_sourceFree_b v (List.mem_finRange v)
    simpa using h
  have hdef := split12_core_deficits_b
  simp only [Bool.and_eq_true, beq_iff_eq] at hdef
  obtain ⟨⟨⟨hd0, hd1⟩, hd2⟩, hd3⟩ := hdef
  have hc0 : (secondOutN split12Digraph 0).card + 1 = (split12Digraph.inN {0}).card := by
    rw [split12_secondOutN_card_eq, split12_inN_card_eq]; exact hd0
  have hc1 : (secondOutN split12Digraph 1).card + 2 = (split12Digraph.inN {1}).card := by
    rw [split12_secondOutN_card_eq, split12_inN_card_eq]; exact hd1
  have hc2 : (secondOutN split12Digraph 2).card + 2 = (split12Digraph.inN {2}).card := by
    rw [split12_secondOutN_card_eq, split12_inN_card_eq]; exact hd2
  have hc3 : (secondOutN split12Digraph 3).card + 1 = (split12Digraph.inN {3}).card := by
    rw [split12_secondOutN_card_eq, split12_inN_card_eq]; exact hd3
  have hfail : ∀ y ∈ split12Y, ¬ IsSullivanVertex split12Digraph y := by
    intro y hy hys
    unfold IsSullivanVertex at hys
    simp only [split12Y, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  have hwin4 : IsSullivanVertex split12Digraph 4 := by
    unfold IsSullivanVertex
    rw [split12_inN_card_eq, split12_secondOutN_card_eq]
    have h := List.all_eq_true.mp split12_sullivan_X_b 4 (by simp)
    simpa using h
  exact ⟨⟨hOr, hdisj, huniv, htour, hind⟩, by decide, by decide, hsf_in,
    hc0, hc1, hc2, hc3, hfail, ⟨4, by decide, hwin4⟩⟩

end OrientedSplitSullivan

end DATG.Targets.SNC.TwoSeymourAndSullivan

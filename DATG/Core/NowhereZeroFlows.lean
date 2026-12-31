/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CutFlow
import DATG.Core.DirectedConnectivity
import DATG.Core.SpanningTreeFlows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DATG.Core.NowhereZeroFlows — Nowhere-Zero Flows, Tutte Equivalence, Jaeger 4-Flow, DeVos–Nurse 6-Flow, and Circular-Flow Cut-Transversal Packing

Pure, maximum-generality engine formalizing the classical theory of nowhere-zero group, integer,
and circular flows on finite multigraphs (allowing parallel edges and self-loops), together with
cut-balanced orientations and exact-ceiling directed-cut transversal packing bounds:

1. **Section 1 — Group-Valued & Integer `k`-Flows on `FiniteMultigraph`:**
   - Defines `mDivA`, `IsMAFlow`, `IsNowhereZeroAFlow` for any additive abelian group `A`,
     integer `k`-flows (`IsIntKFlow`, `IsNowhereZeroKFlow`), connectivity predicates
     (`IsTwoEdgeConnected`, `IsBridgeless`, `IsFourEdgeConnected`), multigraph contraction
     `contract`, and component restriction `restrictComp`.
   - Links `CutFlow.MultiDigraph` directly to `SpanningTreeFlows.FiniteMultigraph` via
     `ofMultiDigraph`, proving that `2 ≤ tauDC D (fun _ => 1)` implies
     `IsBridgeless (ofMultiDigraph D)` (even when `D` is disconnected).

2. **Section 2 — Tutte's Equivalence Theorem (1954) & Product-Group Flow Lifting:**
   - Original theory by **W. T. Tutte (1954)** (*A contribution to the theory of chromatic
     polynomials*, Canad. J. Math. 6, 80–91).
   - `lift_zmod_flow_to_int`: residual-trail `±k` excess-reduction lifting any `ZMod k`-flow `f`
     to an integer circulation `g` with `|g e| ≤ k - 1` and `(g e : ZMod k) = f e`.
   - `nz_zmod_flow_iff_nz_k_flow` and `nz_prod_zmod_implies_nz_mul_flow` (works for any `a, b ≥ 1`,
     including non-coprime factors such as `ZMod 2 × ZMod 2 → 4`-flow).
   - `card_nz_a_flows_eq_of_card_eq`, `exists_nz_groupFlow_iff_of_card_eq`, and
     `exists_nz_intFlow_iff_groupFlow`: full deletion–contraction proof that for any finite
     additive abelian group `A` of cardinality `k`, a finite multigraph admits a nowhere-zero
     integer `k`-flow if and only if it admits a nowhere-zero `A`-flow.

3. **Section 3 — Jaeger's 4-Flow Theorem (1979):**
   - Original theorem by **François Jaeger (1979)** (*Flows and generalized coloring theorems in
     graphs*, J. Combin. Theory Ser. B 26, 205–216).
   - `jaeger_four_flow_of_two_spanning_trees` and `four_edge_connected_has_nz_four_flow`, derived
     directly from `SpanningTreeFlows.four_edge_connected_two_spanning_trees` and
     `SpanningTreeFlows.exists_unit_circulation_matching_parity`.

4. **Section 4 — Seymour's 6-Flow Theorem (1981) via DeVos–Nurse (2025) & Jaeger 8-Flow:**
   - Original theorem by **P. D. Seymour (1981)** (*Nowhere-zero 6-flows*, J. Combin. Theory Ser. B
     30(2), 130–135), via the compact 1.5-page contraction-induction proof of **Matt DeVos and
     Kathryn Nurse (2025)** (*A short proof of Seymour's 6-flow theorem*, Electron. J. Combin. 32(4),
     #P4.13; `arXiv:2307.04768v1`, 2023).
   - `devos_nurse_nowhere_zero_z2_z3_flow`: every finite 2-edge-connected multigraph `G` and vertex
     `u` admits a nowhere-zero `ZMod 2 × ZMod 3`-flow `(f₂, f₃)` with `f₂ = 0` on all edges incident
     to `u`.
   - `two_edge_connected_has_nz_six_flow`, `bridgeless_has_nz_six_flow` (arbitrary possibly
     disconnected bridgeless finite multigraphs), `bridgeless_has_nz_eight_flow`, and
     `bridgeless_has_nz_z2_cubed_flow`.

5. **Section 5 — Hoffman Circulation, Jaeger's `r`-Cut-Balanced Equivalence, Exact-Ceiling
   Directed-Cut Transversal Packing, and Strongly Connected Orientation Reformulations:**
   - Integral Hoffman circulation theorem (`hoffman_circulation_iff`) via
     `DirectedConnectivity.maxFlow_minCut_integral`.
   - **François Jaeger (1979)** and **Gérard Cornuéjols, Siyue Liu & R. Ravi (2025)**
     (*Combinatorica* 45(3):32; `arXiv:2311.04337v2`), Lemma 1, Theorems 10–11:
     `jaeger_cut_balanced_iff_circular_flow` and `jaeger_cut_balanced_iff_integral_circular_flow`.
   - Direct bridges into `CutFlow.master_circular_flow_packing`:
     - `nz_circular_flow_cut_transversal_packing`;
     - `universal_cut_transversal_packing_ceil_sixth`: unconditional `⌈τ_dc / 6⌉ ≤ nuDJ` on
       every finite directed multigraph with a directed cut;
     - `four_edge_connected_cut_transversal_packing_ceil_fourth`: unconditional `⌈τ_dc / 4⌉ ≤ nuDJ`
       on every 4-edge-connected finite directed multigraph with a directed cut.
   - **Cornuéjols–Liu–Ravi (`arXiv:2311.04337v2`)** Lemma 2, Theorem 10, and Theorem 11:
     per-`τ` equivalences between unweighted directed-cut transversal exact packing and nowhere-zero
     `τ`-SCO decomposition, and between `{0, 1}`-weighted exact packing and `τ`-SCO decomposition.
-/

namespace DATG.Core.NowhereZeroFlows

open scoped BigOperators Classical
open DATG.Core.CutFlow
open DATG.Core.SpanningTreeFlows

/-! ## Section 1: Group-Valued & Integer `k`-Flows on `FiniteMultigraph` -/

section FlowDefs

variable {V E : Type*}

/-- Canonical `FiniteMultigraph` underlying a loopless `CutFlow.MultiDigraph`. -/
def ofMultiDigraph (D : MultiDigraph V E) : FiniteMultigraph V E where
  u := D.src
  v := D.tgt

/-- Delete a single edge `e₀` from a finite multigraph. -/
def deleteEdge (G : FiniteMultigraph V E) (e₀ : E) : FiniteMultigraph V {e : E // e ≠ e₀} where
  u e := G.u e.1
  v e := G.v e.1

/-- Restriction of a finite multigraph to a vertex subset `C` and all edges with both endpoints
in `C`. -/
def restrictVerts (G : FiniteMultigraph V E) (C : Finset V) :
    FiniteMultigraph {x : V // x ∈ C} {e : E // G.u e ∈ C ∧ G.v e ∈ C} where
  u e := ⟨G.u e.1, e.2.1⟩
  v e := ⟨G.v e.1, e.2.2⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Group-valued divergence `(∂ f)_x = ∑_{u e = x} f e - ∑_{v e = x} f e` on a `FiniteMultigraph`
(self-loops cancel identically). -/
def mDivA (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (f : E → A) (x : V) : A :=
  (∑ e ∈ Finset.univ.filter (fun e => G.u e = x), f e) -
  (∑ e ∈ Finset.univ.filter (fun e => G.v e = x), f e)

/-- An `A`-flow (group-valued circulation) satisfies `mDivA G f x = 0` at every vertex. -/
def IsMAFlow (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (f : E → A) : Prop :=
  ∀ x : V, mDivA G f x = 0

/-- A nowhere-zero `A`-flow is an `A`-flow taking no zero value on any edge. -/
def IsNowhereZeroAFlow (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (f : E → A) : Prop :=
  IsMAFlow G f ∧ ∀ e : E, f e ≠ 0

/-- An integer `k`-flow is an integer circulation with `|f e| ≤ k - 1` on every edge. -/
def IsIntKFlow (G : FiniteMultigraph V E) (k : ℕ) (f : E → ℤ) : Prop :=
  IsMCirculation G f ∧ ∀ e : E, |f e| ≤ (k : ℤ) - 1

/-- A nowhere-zero integer `k`-flow is an integer circulation with `1 ≤ |f e| ≤ k - 1` on every
edge. -/
def IsNowhereZeroKFlow (G : FiniteMultigraph V E) (k : ℕ) (f : E → ℤ) : Prop :=
  IsMCirculation G f ∧ ∀ e : E, 1 ≤ |f e| ∧ |f e| ≤ (k : ℤ) - 1

/-- A finite multigraph is `2`-edge-connected if every nonempty proper cut has at least `2` edges. -/
def IsTwoEdgeConnected (G : FiniteMultigraph V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 2 ≤ (cutEdges G S).card

/-- A finite multigraph is bridgeless if no cut has cardinality exactly `1` (allows disconnected
components, each of which is `2`-edge-connected). -/
def IsBridgeless (G : FiniteMultigraph V E) : Prop :=
  ∀ S : Finset V, (cutEdges G S).card ≠ 1

/-- A finite multigraph is `4`-edge-connected if every nonempty proper cut has at least `4` edges. -/
def IsFourEdgeConnected (G : FiniteMultigraph V E) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 4 ≤ (cutEdges G S).card

/-- Contraction `G / S` of an edge subset `S`: vertices are connected components of `(V, S)`,
edges are `E \ S` (edges with both endpoints in the same component become self-loops). -/
noncomputable def contract (G : FiniteMultigraph V E) (S : Finset E) :
    FiniteMultigraph {C : Finset V // C ∈ mComps G S} {e : E // e ∉ S} where
  u e := ⟨mComp G S (G.u e.1), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  v e := ⟨mComp G S (G.v e.1), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

omit [Fintype V] [DecidableEq E] in
lemma mDivA_int_eq_mDiv (G : FiniteMultigraph V E) (f : E → ℤ) (x : V) :
    mDivA G f x = mDiv G f x := rfl

omit [Fintype V] [DecidableEq E] in
lemma mDivA_zero (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (x : V) :
    mDivA G (fun _ : E => (0 : A)) x = 0 := by
  simp [mDivA]

omit [Fintype V] [DecidableEq E] in
lemma mDivA_add (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (f g : E → A) (x : V) :
    mDivA G (fun e => f e + g e) x = mDivA G f x + mDivA G g x := by
  simp only [mDivA, Finset.sum_add_distrib]
  abel

omit [Fintype V] [DecidableEq E] in
lemma mDivA_neg (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (f : E → A) (x : V) :
    mDivA G (fun e => -f e) x = -mDivA G f x := by
  simp only [mDivA, Finset.sum_neg_distrib]
  abel

omit [Fintype V] [DecidableEq E] in
lemma mDivA_sub (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] (f g : E → A) (x : V) :
    mDivA G (fun e => f e - g e) x = mDivA G f x - mDivA G g x := by
  simp only [mDivA, Finset.sum_sub_distrib]
  abel

omit [Fintype V] in
lemma mDivA_single (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A]
    (e₀ : E) (a : A) (x : V) :
    mDivA G (fun e => if e = e₀ then a else 0) x =
      (if G.u e₀ = x then a else 0) - (if G.v e₀ = x then a else 0) := by
  simp only [mDivA, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype V] [DecidableEq E] in
lemma mDivA_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (G : FiniteMultigraph V E) (φ : A →+ B) (f : E → A) (x : V) :
    mDivA G (fun e => φ (f e)) x = φ (mDivA G f x) := by
  simp only [mDivA, map_sub, map_sum]

omit [Fintype V] [DecidableEq E] in
lemma mDivA_sum {ι A : Type*} [AddCommGroup A]
    (G : FiniteMultigraph V E) (s : Finset ι) (f : ι → E → A) (x : V) :
    mDivA G (fun e => ∑ i ∈ s, f i e) x = ∑ i ∈ s, mDivA G (f i) x := by
  simp only [mDivA, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ.filter (fun e => G.u e = x)),
      Finset.sum_comm (s := Finset.univ.filter (fun e => G.v e = x))]

omit [Fintype V] [DecidableEq E] in
lemma isMAFlow_add {G : FiniteMultigraph V E} {A : Type*} [AddCommGroup A] {f g : E → A}
    (hf : IsMAFlow G f) (hg : IsMAFlow G g) : IsMAFlow G (fun e => f e + g e) :=
  fun x => by rw [mDivA_add, hf x, hg x, add_zero]

omit [Fintype V] [DecidableEq E] in
lemma isMAFlow_neg {G : FiniteMultigraph V E} {A : Type*} [AddCommGroup A] {f : E → A}
    (hf : IsMAFlow G f) : IsMAFlow G (fun e => -f e) :=
  fun x => by rw [mDivA_neg, hf x, neg_zero]

omit [Fintype V] [DecidableEq E] in
lemma isMAFlow_map {G : FiniteMultigraph V E} {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (φ : A →+ B) {f : E → A} (hf : IsMAFlow G f) : IsMAFlow G (fun e => φ (f e)) :=
  fun x => by rw [mDivA_map, hf x, map_zero]

omit [Fintype V] [DecidableEq E] in
/-- Group-valued divergence–cut identity on `FiniteMultigraph`. -/
lemma sum_mDivA_eq_cut_sub (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A]
    (f : E → A) (S : Finset V) :
    ∑ x ∈ S, mDivA G f x =
      (∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ S ∧ G.v e ∉ S), f e) -
      (∑ e ∈ Finset.univ.filter (fun e => G.u e ∉ S ∧ G.v e ∈ S), f e) := by
  have hsum : ∀ p : E → V, ∑ x ∈ S, ∑ e ∈ Finset.univ.filter (fun e => p e = x), f e =
      ∑ e ∈ Finset.univ.filter (fun e => p e ∈ S), f e := by
    intro p
    calc ∑ x ∈ S, ∑ e ∈ Finset.univ.filter (fun e => p e = x), f e
        = ∑ x ∈ S, ∑ e : E, if p e = x then f e else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
      _ = ∑ e : E, ∑ x ∈ S, if p e = x then f e else 0 := Finset.sum_comm
      _ = ∑ e : E, if p e ∈ S then f e else 0 :=
            Finset.sum_congr rfl fun e _ => by by_cases h : p e ∈ S <;> simp [h]
      _ = ∑ e ∈ Finset.univ.filter (fun e => p e ∈ S), f e := (Finset.sum_filter _ _).symm
  let Sint := Finset.univ.filter fun e => G.u e ∈ S ∧ G.v e ∈ S
  let Sout := Finset.univ.filter fun e => G.u e ∈ S ∧ G.v e ∉ S
  let Sin := Finset.univ.filter fun e => G.u e ∉ S ∧ G.v e ∈ S
  have hu_eq : Finset.univ.filter (fun e => G.u e ∈ S) = Sint ∪ Sout := by
    ext e; simp only [Sint, Sout, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hv_eq : Finset.univ.filter (fun e => G.v e ∈ S) = Sint ∪ Sin := by
    ext e; simp only [Sint, Sin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hdu : Disjoint Sint Sout := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1.2
  have hdv : Disjoint Sint Sin := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
  calc ∑ x ∈ S, mDivA G f x
      = (∑ x ∈ S, ∑ e ∈ Finset.univ.filter (fun e => G.u e = x), f e) -
        (∑ x ∈ S, ∑ e ∈ Finset.univ.filter (fun e => G.v e = x), f e) := by
          simp [mDivA, Finset.sum_sub_distrib]
    _ = (∑ e ∈ Sint, f e + ∑ e ∈ Sout, f e) - (∑ e ∈ Sint, f e + ∑ e ∈ Sin, f e) := by
          rw [hsum G.u, hsum G.v, hu_eq, hv_eq, Finset.sum_union hdu, Finset.sum_union hdv]
    _ = ∑ e ∈ Sout, f e - ∑ e ∈ Sin, f e := by abel

omit [Fintype V] [DecidableEq E] in
/-- For a loopless `MultiDigraph`, `mDivA` on `ofMultiDigraph D` agrees identically with
`CutFlow.div`. -/
lemma mDivA_ofMultiDigraph (D : MultiDigraph V E) {A : Type*} [AddCommGroup A]
    (f : E → A) (x : V) :
    mDivA (ofMultiDigraph D) f x = CutFlow.div D f x := by
  unfold mDivA CutFlow.div ofMultiDigraph
  congr 1
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_outArcs,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨h, fun ht => D.loopless e (h.trans ht.symm)⟩, fun h => h.1⟩
  · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_inArcs,
      Finset.mem_singleton]
    exact ⟨fun h => ⟨fun hu => D.loopless e (hu.trans h.symm), h⟩, fun h => h.2⟩

omit [Fintype V] [DecidableEq E] in
/-- Passing from `FiniteMultigraph` to `toMultiDigraph` discards only self-loops, which cancel in
divergence. -/
lemma div_toMultiDigraph (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A]
    (f : E → A) (x : V) :
    CutFlow.div G.toMultiDigraph (fun e => f e.1) x = mDivA G f x := by
  let Lu := Finset.univ.filter fun e => G.u e = x ∧ G.v e = x
  let Ou := Finset.univ.filter fun e => G.u e = x ∧ G.v e ≠ x
  let Iu := Finset.univ.filter fun e => G.u e ≠ x ∧ G.v e = x
  have hu : Finset.univ.filter (fun e => G.u e = x) = Ou ∪ Lu := by
    ext e; simp only [Ou, Lu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hv : Finset.univ.filter (fun e => G.v e = x) = Iu ∪ Lu := by
    ext e; simp only [Iu, Lu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have hdo : Disjoint Ou Lu := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  have hdi : Disjoint Iu Lu := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.1 h2.1
  have ho_eq : ∑ a ∈ outArcs G.toMultiDigraph {x}, f a.1 = ∑ e ∈ Ou, f e :=
    Finset.sum_bij (fun a _ => a.1)
      (fun a ha => by
        rcases mem_outArcs.mp ha with ⟨h1, h2⟩
        simp only [FiniteMultigraph.toMultiDigraph, Finset.mem_singleton] at h1 h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
        refine ⟨⟨e, fun hl => h2 (hl.symm.trans h1)⟩, ?_, rfl⟩
        exact mem_outArcs.mpr ⟨by simp [FiniteMultigraph.toMultiDigraph, h1],
          by simp [FiniteMultigraph.toMultiDigraph, h2]⟩)
      (fun _ _ => rfl)
  have hi_eq : ∑ a ∈ inArcs G.toMultiDigraph {x}, f a.1 = ∑ e ∈ Iu, f e :=
    Finset.sum_bij (fun a _ => a.1)
      (fun a ha => by
        rcases mem_inArcs.mp ha with ⟨h1, h2⟩
        simp only [FiniteMultigraph.toMultiDigraph, Finset.mem_singleton] at h1 h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
        refine ⟨⟨e, fun hl => h1 (hl.trans h2)⟩, ?_, rfl⟩
        exact mem_inArcs.mpr ⟨by simp [FiniteMultigraph.toMultiDigraph, h1],
          by simp [FiniteMultigraph.toMultiDigraph, h2]⟩)
      (fun _ _ => rfl)
  unfold CutFlow.div mDivA
  rw [ho_eq, hi_eq, hu, hv, Finset.sum_union hdo, Finset.sum_union hdi]
  abel

omit [DecidableEq E] in
lemma isTwoEdgeConnected_imp_bridgeless {G : FiniteMultigraph V E}
    (h2 : IsTwoEdgeConnected G) : IsBridgeless G := by
  intro S hcard
  by_cases he : S = ∅
  · subst he; simp [cutEdges] at hcard
  · by_cases hu : S = Finset.univ
    · subst hu; simp [cutEdges] at hcard
    · have := h2 S (Finset.nonempty_iff_ne_empty.mpr he) hu
      omega

omit [DecidableEq E] in
lemma isFourEdgeConnected_imp_twoEdgeConnected {G : FiniteMultigraph V E}
    (h4 : IsFourEdgeConnected G) : IsTwoEdgeConnected G :=
  fun S hne hnu => le_trans (by norm_num) (h4 S hne hnu)

omit [DecidableEq E] in
/-- Every directed multigraph with minimum directed-cut size `≥ 2` has a bridgeless underlying
multigraph (even if it is disconnected). -/
lemma bridgeless_of_two_le_tauDC {D : MultiDigraph V E} (_hD : HasDicut D)
    (hτ : 2 ≤ tauDC D (fun _ => 1)) : IsBridgeless (ofMultiDigraph D) := by
  intro S hcard
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard
  have he_mem : e ∈ cutEdges (ofMultiDigraph D) S := he_eq ▸ Finset.mem_singleton_self e
  have hS_ne : S.Nonempty := by
    rcases mem_cutEdges.mp he_mem with ⟨hu, _⟩ | ⟨_, hv⟩
    · exact ⟨D.src e, hu⟩
    · exact ⟨D.tgt e, hv⟩
  have hS_nu : S ≠ Finset.univ := by
    intro hU
    rcases mem_cutEdges.mp he_mem with ⟨_, hv⟩ | ⟨hu, _⟩
    · exact hv (hU ▸ Finset.mem_univ _)
    · exact hu (hU ▸ Finset.mem_univ _)
  rcases mem_cutEdges.mp he_mem with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hin : inArcs D S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have ha_cut : a ∈ cutEdges (ofMultiDigraph D) S :=
        mem_cutEdges.mpr (Or.inr (mem_inArcs.mp ha))
      have hae : a = e := Finset.mem_singleton.mp (he_eq ▸ ha_cut)
      subst hae
      exact (mem_inArcs.mp ha).1 hu
    have hsh : IsDicutShore D S := ⟨hS_ne, hS_nu, hin⟩
    have hle := tauDC_le (w := fun _ => 1) hsh
    have hcap : cutCap D (fun _ => 1) S ≤ 1 := by
      rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : dicut D S ⊆ {e} := fun a ha => by
        rw [← he_eq]
        exact mem_cutEdges.mpr (Or.inl (mem_outArcs.mp ha))
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · have hin : inArcs D Sᶜ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_inArcs.mp ha with ⟨ha1, ha2⟩
      simp only [Finset.mem_compl, not_not] at ha1 ha2
      have ha_cut : a ∈ cutEdges (ofMultiDigraph D) S :=
        mem_cutEdges.mpr (Or.inl ⟨ha1, ha2⟩)
      have hae : a = e := Finset.mem_singleton.mp (he_eq ▸ ha_cut)
      subst hae
      exact hu ha1
    have hSc_ne : Sᶜ.Nonempty := by
      obtain ⟨x, hx⟩ := exists_not_mem_of_ne_univ hS_nu
      exact ⟨x, Finset.mem_compl.mpr hx⟩
    have hSc_nu : Sᶜ ≠ Finset.univ := by
      intro hU
      rcases hS_ne with ⟨x, hx⟩
      have : x ∈ Sᶜ := hU ▸ Finset.mem_univ x
      exact (Finset.mem_compl.mp this) hx
    have hsh : IsDicutShore D Sᶜ := ⟨hSc_ne, hSc_nu, hin⟩
    have hle := tauDC_le (w := fun _ => 1) hsh
    have hcap : cutCap D (fun _ => 1) Sᶜ ≤ 1 := by
      rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one]
      have hsub : dicut D Sᶜ ⊆ {e} := fun a ha => by
        rcases mem_outArcs.mp ha with ⟨ha1, ha2⟩
        simp only [Finset.mem_compl, not_not] at ha1 ha2
        rw [← he_eq]
        exact mem_cutEdges.mpr (Or.inr ⟨ha1, ha2⟩)
      exact (Finset.card_le_card hsub).trans (by simp)
    omega

/-- Contraction preserves `2`-edge-connectivity. -/
lemma isTwoEdgeConnected_contract {G : FiniteMultigraph V E} (h2 : IsTwoEdgeConnected G)
    (S : Finset E) : IsTwoEdgeConnected (contract G S) := by
  intro A' hA'_ne hA'_nu
  let A : Finset V := Finset.univ.filter fun x =>
    (⟨mComp G S x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
      {C : Finset V // C ∈ mComps G S}) ∈ A'
  have hA_ne : A.Nonempty := by
    rcases hA'_ne with ⟨C, hC⟩
    rcases Finset.mem_image.mp C.2 with ⟨x, _, hx⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : (⟨mComp G S x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
        {C : Finset V // C ∈ mComps G S}) = C := Subtype.ext hx
    rwa [this]
  have hA_nu : A ≠ Finset.univ := by
    intro hU
    apply hA'_nu
    ext C
    simp only [Finset.mem_univ, iff_true]
    rcases Finset.mem_image.mp C.2 with ⟨x, _, hx⟩
    have hxA : x ∈ A := hU ▸ Finset.mem_univ x
    have hmem := (Finset.mem_filter.mp hxA).2
    have : (⟨mComp G S x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
        {C : Finset V // C ∈ mComps G S}) = C := Subtype.ext hx
    rwa [this] at hmem
  have hle : (cutEdges G A).card ≤ (cutEdges (contract G S) A').card := by
    have hnotS : ∀ e ∈ cutEdges G A, e ∉ S := by
      intro e he heS
      have hcomp_eq : mComp G S (G.u e) = mComp G S (G.v e) :=
        mComp_eq_of_reach (Relation.ReflTransGen.single ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩)
      have hiff : G.u e ∈ A ↔ G.v e ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have : (⟨mComp G S (G.u e), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :
            {C : Finset V // C ∈ mComps G S}) =
            ⟨mComp G S (G.v e), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ :=
          Subtype.ext hcomp_eq
        rw [this]
      rcases mem_cutEdges.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hv (hiff.mp hu)
      · exact hu (hiff.mpr hv)
    let emb : {e : E // e ∈ cutEdges G A} → {e : E // e ∉ S} :=
      fun e => ⟨e.1, hnotS e.1 e.2⟩
    have hemb_inj : Function.Injective emb :=
      fun _ _ h => Subtype.ext (congrArg (fun x : {e : E // e ∉ S} => x.1) h)
    have hcard_eq : (cutEdges G A).card = ((cutEdges G A).attach.image emb).card := by
      rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_attach]
    rw [hcard_eq]
    refine Finset.card_le_card fun e' he' => ?_
    rcases Finset.mem_image.mp he' with ⟨⟨e, he⟩, _, rfl⟩
    rw [mem_cutEdges]
    rcases mem_cutEdges.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨(Finset.mem_filter.mp hu).2, fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
    · exact Or.inr ⟨fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), (Finset.mem_filter.mp hv).2⟩
  exact le_trans (h2 A hA_ne hA_nu) hle

omit [Fintype E] [DecidableEq E] in
/-- Contracting an edge set containing a non-loop edge strictly decreases vertex cardinality. -/
lemma card_mComps_lt_of_nonloop {G : FiniteMultigraph V E} {S : Finset E} {e₀ : E}
    (he₀ : e₀ ∈ S) (hnl : G.u e₀ ≠ G.v e₀) :
    Fintype.card {C : Finset V // C ∈ mComps G S} < Fintype.card V := by
  rw [Fintype.card_coe]
  let f : V → Finset V := mComp G S
  have hcard_eq : (mComps G S).card = (Finset.univ.image f).card := rfl
  rw [hcard_eq]
  have hle := Finset.card_image_le (s := (Finset.univ : Finset V)) (f := f)
  have hne : (Finset.univ.image f).card ≠ (Finset.univ : Finset V).card := by
    intro heq
    have hinj := (Finset.card_image_iff (s := (Finset.univ : Finset V)) (f := f)).mp heq
    have hcomp_eq : f (G.u e₀) = f (G.v e₀) :=
      mComp_eq_of_reach (Relation.ReflTransGen.single ⟨e₀, he₀, Or.inl ⟨rfl, rfl⟩⟩)
    exact hnl (hinj (Finset.mem_univ _) (Finset.mem_univ _) hcomp_eq)
  exact lt_of_le_of_ne (by simpa [Finset.card_univ] using hle) hne

/-- Divergence in `contract G S` equals the summed divergence in `G` over the component `C`. -/
lemma mDivA_contract_eq_sum {G : FiniteMultigraph V E} {A : Type*} [AddCommGroup A]
    (S : Finset E) (f' : {e : E // e ∉ S} → A)
    (C : {C : Finset V // C ∈ mComps G S}) :
    mDivA (contract G S) f' C =
      ∑ x ∈ C.1, mDivA G (fun e => if h : e ∉ S then f' ⟨e, h⟩ else 0) x := by
  let f₀ : E → A := fun e => if h : e ∉ S then f' ⟨e, h⟩ else 0
  have hmem_comp_iff : ∀ x : V, mComp G S x = C.1 ↔ x ∈ C.1 := by
    intro x
    rcases Finset.mem_image.mp C.2 with ⟨x₀, _, hx₀⟩
    rw [← hx₀]
    constructor
    · intro h; rw [← h]; exact self_mem_mComp G S x
    · intro h; exact mComp_eq_of_reach (mReach_symm (mem_mComp.mp h))
  rw [sum_mDivA_eq_cut_sub G f₀ C.1]
  have hsub_out :
      ∑ e ∈ Finset.univ.filter (fun e : {e : E // e ∉ S} => (contract G S).u e = C), f' e =
      (∑ e ∈ Finset.univ.filter (fun e : E => G.u e ∈ C.1 ∧ G.v e ∉ C.1), f₀ e) +
      (∑ e ∈ Finset.univ.filter (fun e : E => e ∉ S ∧ G.u e ∈ C.1 ∧ G.v e ∈ C.1), f₀ e) := by
    let O := Finset.univ.filter (fun e : E => e ∉ S ∧ G.u e ∈ C.1 ∧ G.v e ∉ C.1)
    let I := Finset.univ.filter (fun e : E => e ∉ S ∧ G.u e ∈ C.1 ∧ G.v e ∈ C.1)
    have hO_eq : O = Finset.univ.filter (fun e : E => G.u e ∈ C.1 ∧ G.v e ∉ C.1) := by
      ext e; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun ⟨hu, hv⟩ => ⟨fun heS => ?_, hu, hv⟩⟩
      have hreach : mReach G S (G.u e) (G.v e) :=
        Relation.ReflTransGen.single ⟨e, heS, Or.inl ⟨rfl, rfl⟩⟩
      have heq := (hmem_comp_iff (G.u e)).mpr hu
      exact hv ((hmem_comp_iff (G.v e)).mp ((mComp_eq_of_reach hreach).symm.trans heq))
    have hd : Disjoint O I := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2.2 h2.2.2
    rw [← hO_eq, ← Finset.sum_union hd]
    refine Finset.sum_bij (fun e _ => e.1)
      (fun e he => by
        have huc : mComp G S (G.u e.1) = C.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
        have hmem := (hmem_comp_iff (G.u e.1)).mp huc
        rw [Finset.mem_union]
        by_cases hv : G.v e.1 ∈ C.1
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, hmem, hv⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, hmem, hv⟩))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        rcases Finset.mem_union.mp he with h | h <;>
          rcases Finset.mem_filter.mp h with ⟨_, hns, hu, _⟩
        · exact ⟨⟨e, hns⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.ext ((hmem_comp_iff (G.u e)).mpr hu)⟩, rfl⟩
        · exact ⟨⟨e, hns⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.ext ((hmem_comp_iff (G.u e)).mpr hu)⟩, rfl⟩)
      (fun e _ => by simp [f₀, e.2])
  have hsub_in :
      ∑ e ∈ Finset.univ.filter (fun e : {e : E // e ∉ S} => (contract G S).v e = C), f' e =
      (∑ e ∈ Finset.univ.filter (fun e : E => G.u e ∉ C.1 ∧ G.v e ∈ C.1), f₀ e) +
      (∑ e ∈ Finset.univ.filter (fun e : E => e ∉ S ∧ G.u e ∈ C.1 ∧ G.v e ∈ C.1), f₀ e) := by
    let O := Finset.univ.filter (fun e : E => e ∉ S ∧ G.u e ∉ C.1 ∧ G.v e ∈ C.1)
    let I := Finset.univ.filter (fun e : E => e ∉ S ∧ G.u e ∈ C.1 ∧ G.v e ∈ C.1)
    have hO_eq : O = Finset.univ.filter (fun e : E => G.u e ∉ C.1 ∧ G.v e ∈ C.1) := by
      ext e; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun ⟨hu, hv⟩ => ⟨fun heS => ?_, hu, hv⟩⟩
      have hreach : mReach G S (G.v e) (G.u e) :=
        Relation.ReflTransGen.single ⟨e, heS, Or.inr ⟨rfl, rfl⟩⟩
      have heq := (hmem_comp_iff (G.v e)).mpr hv
      exact hu ((hmem_comp_iff (G.u e)).mp ((mComp_eq_of_reach hreach).symm.trans heq))
    have hd : Disjoint O I := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2.1 h2.2.1
    rw [← hO_eq, ← Finset.sum_union hd]
    refine Finset.sum_bij (fun e _ => e.1)
      (fun e he => by
        have hvc : mComp G S (G.v e.1) = C.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
        have hmem := (hmem_comp_iff (G.v e.1)).mp hvc
        rw [Finset.mem_union]
        by_cases hu : G.u e.1 ∈ C.1
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, hu, hmem⟩)
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, hu, hmem⟩))
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => by
        rcases Finset.mem_union.mp he with h | h <;>
          rcases Finset.mem_filter.mp h with ⟨_, hns, _, hv⟩
        · exact ⟨⟨e, hns⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.ext ((hmem_comp_iff (G.v e)).mpr hv)⟩, rfl⟩
        · exact ⟨⟨e, hns⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.ext ((hmem_comp_iff (G.v e)).mpr hv)⟩, rfl⟩)
      (fun e _ => by simp [f₀, e.2])
  unfold mDivA
  rw [hsub_out, hsub_in]
  abel

omit [DecidableEq E] in
/-- Each connected component of a bridgeless finite multigraph induces a `2`-edge-connected
multigraph. -/
lemma isTwoEdgeConnected_restrictComp {G : FiniteMultigraph V E} (hbr : IsBridgeless G)
    (x₀ : V) : IsTwoEdgeConnected (restrictVerts G (mComp G Finset.univ x₀)) := by
  let C := mComp G Finset.univ x₀
  intro S' hS'_ne hS'_nu
  let S : Finset V := S'.image Subtype.val
  have hS_sub : S ⊆ C := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hS_ne : S.Nonempty := hS'_ne.image _
  have hS_ne_C : S ≠ C := by
    intro heq
    apply hS'_nu
    ext y
    simp only [Finset.mem_univ, iff_true]
    have : y.1 ∈ S := heq ▸ y.2
    rcases Finset.mem_image.mp this with ⟨z, hz, hzy⟩
    have : z = y := Subtype.ext hzy
    rwa [← this]
  have hcross_in_C : ∀ e ∈ cutEdges G S, G.u e ∈ C ∧ G.v e ∈ C := by
    intro e he
    have hsame : G.u e ∈ C ↔ G.v e ∈ C := by
      simp only [C, mem_mComp]
      exact ⟨fun h => h.tail ⟨e, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩,
        fun h => h.tail ⟨e, Finset.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩⟩
    rcases mem_cutEdges.mp he with ⟨hu, _⟩ | ⟨_, hv⟩
    · have huC := hS_sub hu; exact ⟨huC, hsame.mp huC⟩
    · have hvC := hS_sub hv; exact ⟨hsame.mpr hvC, hvC⟩
  have hpos : 0 < (cutEdges G S).card := by
    rcases hS_ne with ⟨a, ha⟩
    obtain ⟨b, hbC, hbS⟩ : ∃ b ∈ C, b ∉ S := by
      by_contra hall; push Not at hall
      exact hS_ne_C (Finset.Subset.antisymm hS_sub hall)
    have hr : mReach G Finset.univ a b :=
      (mReach_symm (mem_mComp.mp (hS_sub ha))).trans (mem_mComp.mp hbC)
    have hex : ∃ e ∈ cutEdges G S, True := by
      have haux : ∀ p q : V, mReach G Finset.univ p q → p ∈ S → q ∉ S →
          ∃ e ∈ cutEdges G S, True := by
        intro p q hr'
        induction hr' with
        | refl => intro hp hnp; exact (hnp hp).elim
        | @tail x y _ hstep ih =>
          intro hp hny
          by_cases hx : x ∈ S
          · rcases hstep with ⟨e, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
            · exact ⟨e, mem_cutEdges.mpr (Or.inl ⟨h1.symm ▸ hx, h2.symm ▸ hny⟩), trivial⟩
            · exact ⟨e, mem_cutEdges.mpr (Or.inr ⟨h1.symm ▸ hny, h2.symm ▸ hx⟩), trivial⟩
          · exact ih hp hx
      exact haux a b hr ha hbS
    rcases hex with ⟨e, he, _⟩
    exact Finset.card_pos.mpr ⟨e, he⟩
  have hne1 : (cutEdges G S).card ≠ 1 := hbr S
  have hge2 : 2 ≤ (cutEdges G S).card := by omega
  have hcard_eq : (cutEdges G S).card =
      (cutEdges (restrictVerts G C) S').card := by
    refine Finset.card_bij
      (fun e he => (⟨e, hcross_in_C e he⟩ : {e : E // G.u e ∈ C ∧ G.v e ∈ C}))
      ?_ ?_ ?_
    · intro e he
      have hc := hcross_in_C e he
      rw [mem_cutEdges]
      have hmem_iff : ∀ x (hx : x ∈ C), (⟨x, hx⟩ : {x : V // x ∈ C}) ∈ S' ↔ x ∈ S := by
        intro x hx; simp only [S, Finset.mem_image]
        exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨y, hy, hxy⟩ => by
          have : y = ⟨x, hx⟩ := Subtype.ext hxy; rwa [← this]⟩
      rcases mem_cutEdges.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨(hmem_iff _ hc.1).mpr hu, fun h => hv ((hmem_iff _ hc.2).mp h)⟩
      · exact Or.inr ⟨fun h => hu ((hmem_iff _ hc.1).mp h), (hmem_iff _ hc.2).mpr hv⟩
    · intro _ _ _ _ heq
      exact congrArg Subtype.val heq
    · intro e' he'
      have hmem_iff : ∀ x (hx : x ∈ C), (⟨x, hx⟩ : {x : V // x ∈ C}) ∈ S' ↔ x ∈ S := by
        intro x hx; simp only [S, Finset.mem_image]
        exact ⟨fun h => ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨y, hy, hxy⟩ => by
          have : y = ⟨x, hx⟩ := Subtype.ext hxy; rwa [← this]⟩
      have he_cut : e'.1 ∈ cutEdges G S := by
        rw [mem_cutEdges]
        rcases mem_cutEdges.mp he' with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨(hmem_iff _ e'.2.1).mp hu, fun h => hv ((hmem_iff _ e'.2.2).mpr h)⟩
        · exact Or.inr ⟨fun h => hu ((hmem_iff _ e'.2.1).mpr h), (hmem_iff _ e'.2.2).mp hv⟩
      exact ⟨e'.1, he_cut, Subtype.ext rfl⟩
  change 2 ≤ (cutEdges (restrictVerts G C) S').card
  omega

end FlowDefs

/-! ## Section 2: Tutte's Equivalence Theorem (1954) & Product-Group Flow Lifting -/

section TutteEquivalence

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Residual oriented walk for Tutte's `±k` excess-reduction lifting. -/
private def IsResWalk (G : FiniteMultigraph V E) (g : E → ℤ) :
    V → V → List (E × Bool) → Prop
  | s, t, [] => s = t
  | s, t, (e, fwd) :: rest =>
      (if fwd then 0 < g e ∧ G.u e = s ∧ IsResWalk G g (G.v e) t rest
       else g e < 0 ∧ G.v e = s ∧ IsResWalk G g (G.u e) t rest)

omit [Fintype V] [DecidableEq V] [Fintype E] in
private lemma exists_simple_res_trail (G : FiniteMultigraph V E) (g : E → ℤ)
    {s t : V} (hr : Relation.ReflTransGen
      (fun a b => ∃ e : E, (0 < g e ∧ G.u e = a ∧ G.v e = b) ∨
                           (g e < 0 ∧ G.v e = a ∧ G.u e = b)) s t) :
    ∃ l : List (E × Bool), (l.map Prod.fst).Nodup ∧ IsResWalk G g s t l := by
  have happ : ∀ {a b c : V} {w₁ w₂ : List (E × Bool)},
      IsResWalk G g a b w₁ → IsResWalk G g b c w₂ → IsResWalk G g a c (w₁ ++ w₂) := by
    intro a b c w₁ w₂
    induction w₁ generalizing a with
    | nil => intro h1 h2; change a = b at h1; subst h1; exact h2
    | cons hd tl ih =>
      intro h1 h2
      rcases hd with ⟨e, fwd⟩
      cases fwd <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      · exact ⟨h1.1, h1.2.1, ih h1.2.2 h2⟩
      · exact ⟨h1.1, h1.2.1, ih h1.2.2 h2⟩
  have hex : ∃ w, IsResWalk G g s t w := by
    induction hr with
    | refl => exact ⟨[], rfl⟩
    | @tail p q _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      rcases hstep with ⟨e, ⟨hpos, hu, hv⟩ | ⟨hneg, hv, hu⟩⟩
      · exact ⟨w ++ [(e, true)], happ hw ⟨hpos, hu, hv⟩⟩
      · exact ⟨w ++ [(e, false)], happ hw ⟨hneg, hv, hu⟩⟩
  have hsplit : ∀ {a b : V} {w : List (E × Bool)}, IsResWalk G g a b w →
      ∀ (e : E) (fwd : Bool) (w₁ w₂ : List (E × Bool)),
        w = w₁ ++ (e, fwd) :: w₂ →
        IsResWalk G g a (if fwd then G.u e else G.v e) w₁ ∧
        IsResWalk G g (if fwd then G.v e else G.u e) b w₂ := by
    intro a b w hw e fwd w₁ w₂ heq
    induction w₁ generalizing a w with
    | nil =>
      subst heq
      cases fwd <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      · exact ⟨hw.2.1.symm, hw.2.2⟩
      · exact ⟨hw.2.1.symm, hw.2.2⟩
    | cons hd tl ih =>
      subst heq
      rcases hd with ⟨e', fwd'⟩
      cases fwd' <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      · obtain ⟨h1, h2⟩ := ih hw.2.2 rfl
        exact ⟨⟨hw.1, hw.2.1, h1⟩, h2⟩
      · obtain ⟨h1, h2⟩ := ih hw.2.2 rfl
        exact ⟨⟨hw.1, hw.2.1, h1⟩, h2⟩
  have hmem_res : ∀ {a b : V} {w : List (E × Bool)}, IsResWalk G g a b w →
      ∀ p ∈ w, if p.2 then 0 < g p.1 else g p.1 < 0 := by
    intro a b w hw
    induction w generalizing a with
    | nil => intro _ h; cases h
    | cons hd tl ih =>
      rcases hd with ⟨e', fwd'⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hptl
      · cases fwd' <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;> exact hw.1
      · cases fwd' <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hw
        · exact ih hw.2.2 p hptl
        · exact ih hw.2.2 p hptl
  have hshort : ∀ (n : ℕ) (w : List (E × Bool)), w.length ≤ n → IsResWalk G g s t w →
      ∃ l : List (E × Bool), (l.map Prod.fst).Nodup ∧ IsResWalk G g s t l := by
    intro n
    induction n with
    | zero =>
      intro w hl hw
      have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; exact ⟨[], List.nodup_nil, hw⟩
    | succ n ih =>
      intro w hl hw
      by_cases hnd : (w.map Prod.fst).Nodup
      · exact ⟨w, hnd, hw⟩
      · have hdup : ∃ i j : ℕ, ∃ (hi : i < w.length) (hj : j < w.length),
            i < j ∧ (w[i]'hi).1 = (w[j]'hj).1 := by
          by_contra hno
          apply hnd
          rw [List.nodup_iff_injective_getElem]
          intro i j hij
          by_contra hne
          have hi : i.1 < w.length := by simpa using i.2
          have hj : j.1 < w.length := by simpa using j.2
          have heq : (w[i.1]'hi).1 = (w[j.1]'hj).1 := by simpa [List.getElem_map] using hij
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hno ⟨i.1, j.1, hi, hj, hlt, heq⟩
          · exact hno ⟨j.1, i.1, hj, hi, hgt, heq.symm⟩
        obtain ⟨i, j, hi, hj, hlt, heq⟩ := hdup
        let w₁ := w.take i
        let s₁ := w[i]'hi
        let w₂ := (w.drop (i + 1)).take (j - i - 1)
        let s₂ := w[j]'hj
        let w₃ := w.drop (j + 1)
        have hsp1 : w = w₁ ++ s₁ :: (w.drop (i + 1)) := by
          rw [List.cons_getElem_drop_succ (h := hi)]
          exact (List.take_append_drop i w).symm
        have hsp2 : w.drop (i + 1) = w₂ ++ s₂ :: w₃ := by
          have hj' : j - i - 1 < (w.drop (i + 1)).length := by simp; omega
          have hget : (w.drop (i + 1))[j - i - 1]'hj' = s₂ := by
            simp [s₂, List.getElem_drop]; congr 1; omega
          have hdrop : (w.drop (i + 1)).drop (j - i - 1 + 1) = w₃ := by
            simp [w₃, List.drop_drop]; congr 1; omega
          rw [← hget, ← hdrop, List.cons_getElem_drop_succ (h := hj')]
          exact (List.take_append_drop (j - i - 1) (w.drop (i + 1))).symm
        obtain ⟨hw₁, hw_rest⟩ := hsplit hw s₁.1 s₁.2 w₁ (w.drop (i + 1)) hsp1
        obtain ⟨_, hw₃⟩ := hsplit hw_rest s₂.1 s₂.2 w₂ w₃ hsp2
        have hdir : s₁.2 = s₂.2 := by
          have hm1 := hmem_res hw s₁ (List.getElem_mem hi)
          have hm2 := hmem_res hw s₂ (List.getElem_mem hj)
          rw [heq] at hm1
          cases h1 : s₁.2 <;> cases h2 : s₂.2
          · rfl
          · rw [h1] at hm1; rw [h2] at hm2
            simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2
            change g s₂.1 < 0 at hm1; change 0 < g s₂.1 at hm2; omega
          · rw [h1] at hm1; rw [h2] at hm2
            simp only [Bool.false_eq_true, ↓reduceIte] at hm1 hm2
            change 0 < g s₂.1 at hm1; change g s₂.1 < 0 at hm2; omega
          · rfl
        have hw' : IsResWalk G g s t (w₁ ++ s₂ :: w₃) := by
          apply happ hw₁
          have hsrc : (if s₂.2 then G.u s₂.1 else G.v s₂.1) =
              (if s₁.2 then G.u s₁.1 else G.v s₁.1) := by rw [heq, hdir]
          have hm2 := hmem_res hw s₂ (List.getElem_mem hj)
          rcases s₂ with ⟨e₂, b₂⟩
          cases b₂ <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hm2 hsrc hw₃ ⊢
          · exact ⟨hm2, hsrc, hw₃⟩
          · exact ⟨hm2, hsrc, hw₃⟩
        have hlen' : (w₁ ++ s₂ :: w₃).length < w.length := by
          simp only [w₁, w₃, List.length_append, List.length_take, List.length_cons,
            List.length_drop]
          omega
        exact ih (w₁ ++ s₂ :: w₃) (by omega) hw'
  obtain ⟨w₀, hw₀⟩ := hex
  exact hshort w₀.length w₀ le_rfl hw₀

omit [Fintype V] in
private lemma resWalk_div_delta (G : FiniteMultigraph V E) (g : E → ℤ) (k : ℤ) :
    ∀ {s t : V} {l : List (E × Bool)}, IsResWalk G g s t l →
      ∀ x : V,
        ∑ i : Fin l.length,
          mDiv G (fun e => if e = l[i].1 then (if l[i].2 then -k else k) else 0) x =
        k * ((if t = x then (1 : ℤ) else 0) - (if s = x then (1 : ℤ) else 0)) := by
  intro s t l hl x
  induction l generalizing s with
  | nil =>
    change s = t at hl; subst hl; simp
  | cons hd tl ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    rcases hd with ⟨e, fwd⟩
    have hhead : mDiv G (fun e' => if e' = e then (if fwd then -k else k) else 0) x =
        k * ((if (if fwd then G.v e else G.u e) = x then (1 : ℤ) else 0) -
             (if s = x then (1 : ℤ) else 0)) := by
      rw [mDiv_single]
      cases fwd <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      · rw [hl.2.1]
        by_cases h1 : G.u e = x <;> by_cases h2 : s = x <;> simp [h1, h2]
      · rw [hl.2.1]
        by_cases h1 : G.v e = x <;> by_cases h2 : s = x <;> simp [h1, h2]
    have htail : ∑ i : Fin tl.length,
        mDiv G (fun e' => if e' = tl[i].1 then (if tl[i].2 then -k else k) else 0) x =
        k * ((if t = x then (1 : ℤ) else 0) -
             (if (if fwd then G.v e else G.u e) = x then (1 : ℤ) else 0)) := by
      cases fwd <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      · exact ih hl.2.2
      · exact ih hl.2.2
    change mDiv G (fun e' => if e' = e then (if fwd then -k else k) else 0) x +
      ∑ i : Fin tl.length,
        mDiv G (fun e' => if e' = tl[i].1 then (if tl[i].2 then -k else k) else 0) x = _
    linarith

/-- **Tutte's `ZMod k → ℤ` Flow Lifting Theorem (1954):**
For any `k ≥ 1`, every `ZMod k`-flow `f` on a finite multigraph lifts to an integer circulation
`g : E → ℤ` with `|g e| ≤ k - 1` and `(g e : ZMod k) = f e` on every edge (in particular,
zero edges stay zero and nonzero edges lift to `1 ≤ |g e| ≤ k - 1`). -/
theorem lift_zmod_flow_to_int (G : FiniteMultigraph V E) {k : ℕ} (hk : 1 ≤ k)
    (f : E → ZMod k) (hf : IsMAFlow G f) :
    ∃ g : E → ℤ,
      IsMCirculation G g ∧
      (∀ e : E, |g e| ≤ (k : ℤ) - 1) ∧
      (∀ e : E, (g e : ZMod k) = f e) := by
  have : NeZero k := ⟨by omega⟩
  have hstep : ∀ (m : ℕ) (g : E → ℤ),
      (∀ e : E, |g e| ≤ (k : ℤ) - 1) →
      (∀ e : E, (g e : ZMod k) = f e) →
      (∑ x : V, (max (mDiv G g x) 0).toNat) = m →
      ∃ g' : E → ℤ,
        IsMCirculation G g' ∧
        (∀ e : E, |g' e| ≤ (k : ℤ) - 1) ∧
        (∀ e : E, (g' e : ZMod k) = f e) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro g hg_bd hg_mod hm
      have hdiv_dvd : ∀ x : V, (k : ℤ) ∣ mDiv G g x := by
        intro x
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hmap := mDivA_map G (Int.castAddHom (ZMod k)) g x
        have heq : (fun e => (Int.castAddHom (ZMod k)) (g e)) = f := funext hg_mod
        rw [heq, hf x] at hmap
        exact hmap.symm
      by_cases hm0 : m = 0
      · subst hm0
        have hle0 : ∀ x : V, mDiv G g x ≤ 0 := by
          intro x
          have h0 : (max (mDiv G g x) 0).toNat = 0 :=
            Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ x)).trans hm.le)
          omega
        have hsum0 : ∑ x : V, mDiv G g x = 0 := by
          simpa using sum_mDiv_eq_cut_sub G g Finset.univ
        have hall0 : IsMCirculation G g := by
          intro x
          by_contra hne
          have hlt : mDiv G g x < 0 := lt_of_le_of_ne (hle0 x) hne
          have hneg_sum : ∑ y : V, (-mDiv G g y) = 0 := by
            rw [Finset.sum_neg_distrib, hsum0, neg_zero]
          have hpos : 0 < -mDiv G g x := by omega
          have hle_sum : -mDiv G g x ≤ ∑ y : V, (-mDiv G g y) :=
            Finset.single_le_sum (f := fun y => -mDiv G g y)
              (fun y _ => by have := hle0 y; omega) (Finset.mem_univ x)
          omega
        exact ⟨g, hall0, hg_bd, hg_mod⟩
      · have hex_s : ∃ s : V, 0 < mDiv G g s := by
          by_contra hall; push Not at hall
          have hz : ∑ x : V, (max (mDiv G g x) 0).toNat = 0 :=
            Finset.sum_eq_zero fun x _ => by have := hall x; omega
          omega
        obtain ⟨s, hs_pos⟩ := hex_s
        have hs_ge_k : (k : ℤ) ≤ mDiv G g s := by
          rcases hdiv_dvd s with ⟨q, hq⟩
          have hqp : 0 < q := by nlinarith
          nlinarith
        let resAdj : V → V → Prop := fun a b =>
          ∃ e : E, (0 < g e ∧ G.u e = a ∧ G.v e = b) ∨
                   (g e < 0 ∧ G.v e = a ∧ G.u e = b)
        let R : Finset V := Finset.univ.filter (Relation.ReflTransGen resAdj s)
        have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
        have hsum_R_le : ∑ x ∈ R, mDiv G g x ≤ 0 := by
          rw [sum_mDiv_eq_cut_sub G g R]
          have h1 : ∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ R ∧ G.v e ∉ R), g e ≤ 0 :=
            Finset.sum_nonpos fun e he => by
              rcases (Finset.mem_filter.mp he).2 with ⟨hu, hv⟩
              by_contra hgt; push Not at hgt
              exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hu).2.tail ⟨e, Or.inl ⟨hgt, rfl, rfl⟩⟩⟩)
          have h2 : 0 ≤ ∑ e ∈ Finset.univ.filter (fun e => G.u e ∉ R ∧ G.v e ∈ R), g e :=
            Finset.sum_nonneg fun e he => by
              rcases (Finset.mem_filter.mp he).2 with ⟨hu, hv⟩
              by_contra hlt; push Not at hlt
              exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hv).2.tail ⟨e, Or.inr ⟨hlt, rfl, rfl⟩⟩⟩)
          linarith
        have hex_t : ∃ t ∈ R, mDiv G g t < 0 := by
          by_contra hall; push Not at hall
          have hnn : 0 ≤ ∑ x ∈ R.erase s, mDiv G g x :=
            Finset.sum_nonneg fun x hx => hall x (Finset.mem_of_mem_erase hx)
          have hsp := Finset.add_sum_erase R (mDiv G g) hsR
          linarith
        obtain ⟨t, htR, ht_neg⟩ := hex_t
        have ht_le_k : mDiv G g t ≤ -(k : ℤ) := by
          rcases hdiv_dvd t with ⟨q, hq⟩
          have hqn : q < 0 := by nlinarith
          nlinarith
        have hst : s ≠ t := fun h => by subst h; omega
        obtain ⟨l, hnd, hlw⟩ := exists_simple_res_trail G g (Finset.mem_filter.mp htR).2
        let δ : E → ℤ := fun e =>
          ∑ i : Fin l.length, if e = l[i].1 then (if l[i].2 then -(k : ℤ) else (k : ℤ)) else 0
        let g' : E → ℤ := fun e => g e + δ e
        have hmem_res : ∀ i : Fin l.length,
            if l[i].2 then 0 < g l[i].1 else g l[i].1 < 0 := by
          have haux : ∀ {a b : V} {w : List (E × Bool)}, IsResWalk G g a b w →
              ∀ p ∈ w, if p.2 then 0 < g p.1 else g p.1 < 0 := by
            intro a b w hw
            induction w generalizing a with
            | nil => intro _ h; cases h
            | cons hd tl iht =>
              rcases hd with ⟨e', fwd'⟩
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hptl
              · cases fwd' <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hw ⊢ <;>
                  exact hw.1
              · cases fwd' <;> simp only [IsResWalk, Bool.false_eq_true, ↓reduceIte] at hw
                · exact iht hw.2.2 p hptl
                · exact iht hw.2.2 p hptl
          exact fun i => haux hlw l[i] (List.getElem_mem i.2)
        have hδ_val : ∀ e : E,
            δ e = 0 ∨
            (0 < g e ∧ δ e = -(k : ℤ)) ∨
            (g e < 0 ∧ δ e = (k : ℤ)) := by
          intro e
          by_cases hex_i : ∃ i : Fin l.length, e = l[i].1
          · obtain ⟨i₀, hi₀⟩ := hex_i
            have hinj := List.nodup_iff_injective_getElem.mp hnd
            have hsum_eq : δ e = if l[i₀].2 then -(k : ℤ) else (k : ℤ) := by
              dsimp only [δ]
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro j _ hji
                have hne : e ≠ l[j].1 := by
                  intro h
                  have heq : (l.map Prod.fst)[j.1]'(by simp) =
                      (l.map Prod.fst)[i₀.1]'(by simp) := by
                    simp only [List.getElem_map]
                    exact h.symm.trans hi₀
                  have hfeq := hinj (a₁ := ⟨j.1, by simp⟩) (a₂ := ⟨i₀.1, by simp⟩) heq
                  have hval : j.1 = i₀.1 := congrArg (fun x : Fin (l.map Prod.fst).length => x.1) hfeq
                  exact hji (Fin.ext hval)
                exact ite_eq_right hne
              · intro hi; exact (hi (Finset.mem_univ _)).elim
            have hr := hmem_res i₀
            rw [← hi₀] at hr
            cases hb : l[i₀].2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hsum_eq hr
            · exact Or.inr (Or.inr ⟨hr, hsum_eq⟩)
            · exact Or.inr (Or.inl ⟨hr, hsum_eq⟩)
          · left
            push Not at hex_i
            exact Finset.sum_eq_zero fun i _ => ite_eq_right (hex_i i)
        have hg'_bd : ∀ e : E, |g' e| ≤ (k : ℤ) - 1 := by
          intro e
          have hb := hg_bd e
          rcases hδ_val e with h0 | ⟨hp, hd⟩ | ⟨hn, hd⟩
          · dsimp only [g']; rw [h0, add_zero]; exact hb
          · dsimp only [g']; rw [hd]; rw [abs_le] at hb ⊢; constructor <;> omega
          · dsimp only [g']; rw [hd]; rw [abs_le] at hb ⊢; constructor <;> omega
        have hg'_mod : ∀ e : E, (g' e : ZMod k) = f e := by
          intro e
          dsimp only [g']
          rcases hδ_val e with h0 | ⟨_, hd⟩ | ⟨_, hd⟩
          · rw [h0, add_zero]; exact hg_mod e
          · rw [hd]; push_cast; simp [hg_mod e]
          · rw [hd]; push_cast; simp [hg_mod e]
        have hg'_div : ∀ x : V, mDiv G g' x =
            mDiv G g x + (k : ℤ) * ((if t = x then (1 : ℤ) else 0) -
                                    (if s = x then (1 : ℤ) else 0)) := by
          intro x
          dsimp only [g']
          rw [mDiv_add]
          dsimp only [δ]
          rw [mDiv_sum, resWalk_div_delta G g (k : ℤ) hlw x]
        have hlt_m : ∑ x : V, (max (mDiv G g' x) 0).toNat < m := by
          rw [← hm]
          have hle_pt : ∀ x : V, (max (mDiv G g' x) 0).toNat ≤ (max (mDiv G g x) 0).toNat := by
            intro x
            rw [hg'_div x]
            by_cases htx : t = x
            · subst htx; simp only [↓reduceIte, hst, sub_zero, mul_one]; omega
            · by_cases hsx : s = x
              · subst hsx; simp only [htx, ↓reduceIte, zero_sub, mul_neg, mul_one]; omega
              · simp [htx, hsx]
          have hlt_s : (max (mDiv G g' s) 0).toNat < (max (mDiv G g s) 0).toNat := by
            rw [hg'_div s]; simp only [hst.symm, ↓reduceIte, zero_sub, mul_neg, mul_one]; omega
          exact Finset.sum_lt_sum (fun x _ => hle_pt x) ⟨s, Finset.mem_univ s, hlt_s⟩
        exact ih _ hlt_m g' hg'_bd hg'_mod rfl
  let g₀ : E → ℤ := fun e => ((f e).val : ℤ)
  have hg₀_bd : ∀ e : E, |g₀ e| ≤ (k : ℤ) - 1 := fun e => by
    have hlt := ZMod.val_lt (f e)
    dsimp only [g₀]
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega
  have hg₀_mod : ∀ e : E, (g₀ e : ZMod k) = f e := fun e => by
    dsimp only [g₀]
    simp
  exact hstep _ g₀ hg₀_bd hg₀_mod rfl

/-- **Tutte's `ZMod k ↔ Integer k`-Flow Equivalence (1954):**
For any `k ≥ 1`, a finite multigraph admits a nowhere-zero integer `k`-flow if and only if it
admits a nowhere-zero `ZMod k`-flow. -/
theorem nz_zmod_flow_iff_nz_k_flow (G : FiniteMultigraph V E) {k : ℕ} (hk : 1 ≤ k) :
    (∃ g : E → ℤ, IsNowhereZeroKFlow G k g) ↔
      (∃ f : E → ZMod k, IsNowhereZeroAFlow G f) := by
  constructor
  · rintro ⟨g, hcirc, hbd⟩
    refine ⟨fun e => (g e : ZMod k), fun x => ?_, fun e he => ?_⟩
    · have hmap := mDivA_map G (Int.castAddHom (ZMod k)) g x
      rw [mDivA_int_eq_mDiv, hcirc x, map_zero] at hmap
      exact hmap
    · have hdvd : (k : ℤ) ∣ g e := (ZMod.intCast_zmod_eq_zero_iff_dvd (g e) k).mp he
      rcases hdvd with ⟨q, hq⟩
      have ⟨h1, h2⟩ := hbd e
      rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg k)] at h1 h2
      by_cases hq0 : q = 0
      · simp [hq0] at h1
      · have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
        nlinarith
  · rintro ⟨f, hf_flow, hf_nz⟩
    obtain ⟨g, hcirc, hbd, hmod⟩ := lift_zmod_flow_to_int G hk f hf_flow
    refine ⟨g, hcirc, fun e => ⟨?_, hbd e⟩⟩
    have hne : g e ≠ 0 := fun h0 => hf_nz e (by rw [← hmod e, h0]; simp)
    exact Int.one_le_abs hne

/-- **Product-Group Flow Lifting (`ZMod a × ZMod b → (a * b)`-Flow):**
For any `a, b ≥ 1`, a nowhere-zero `ZMod a × ZMod b`-flow yields a nowhere-zero integer
`(a * b)`-flow (no coprimality assumption on `a, b` is needed). -/
theorem nz_prod_zmod_implies_nz_mul_flow (G : FiniteMultigraph V E) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f₁ : E → ZMod a) (f₂ : E → ZMod b)
    (hf₁ : IsMAFlow G f₁) (hf₂ : IsMAFlow G f₂)
    (hnz : ∀ e : E, f₁ e ≠ 0 ∨ f₂ e ≠ 0) :
    ∃ φ : E → ℤ, IsNowhereZeroKFlow G (a * b) φ := by
  obtain ⟨c₁, hc₁_circ, hc₁_bd, hc₁_mod⟩ := lift_zmod_flow_to_int G ha f₁ hf₁
  obtain ⟨c₂, hc₂_circ, hc₂_bd, hc₂_mod⟩ := lift_zmod_flow_to_int G hb f₂ hf₂
  refine ⟨fun e => (b : ℤ) * c₁ e + c₂ e, fun x => ?_, fun e => ?_⟩
  · rw [mDiv_add, mDiv_smul, hc₁_circ x, hc₂_circ x]; ring
  · have h1 := hc₁_bd e
    have h2 := hc₂_bd e
    have hab : ((a * b : ℕ) : ℤ) = (a : ℤ) * (b : ℤ) := Nat.cast_mul a b
    rw [hab]
    constructor
    · by_cases h0 : c₁ e = 0
      · have hf10 : f₁ e = 0 := by rw [← hc₁_mod e, h0]; simp
        have hf2n : f₂ e ≠ 0 := (hnz e).resolve_left (not_not.mpr hf10)
        have hc2n : c₂ e ≠ 0 := fun h => hf2n (by rw [← hc₂_mod e, h]; simp)
        simp only [h0, mul_zero, zero_add]
        exact Int.one_le_abs hc2n
      · have hc1 : 1 ≤ |c₁ e| := Int.one_le_abs h0
        have htri : |(b : ℤ) * c₁ e| - |c₂ e| ≤ |(b : ℤ) * c₁ e + c₂ e| := by
          have := abs_add_le ((b : ℤ) * c₁ e + c₂ e) (-c₂ e)
          have heq : (b : ℤ) * c₁ e + c₂ e + -c₂ e = (b : ℤ) * c₁ e := by ring
          rw [heq, abs_neg] at this
          linarith
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg b)] at htri
        nlinarith
    · calc |(b : ℤ) * c₁ e + c₂ e|
          ≤ |(b : ℤ) * c₁ e| + |c₂ e| := abs_add_le _ _
        _ = (b : ℤ) * |c₁ e| + |c₂ e| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
        _ ≤ (b : ℤ) * ((a : ℤ) - 1) + ((b : ℤ) - 1) := by nlinarith
        _ = (a : ℤ) * (b : ℤ) - 1 := by ring

/-- Number of nowhere-zero `A`-flows on a finite multigraph `G`. -/
noncomputable def nzAFlowCard (G : FiniteMultigraph V E) (A : Type*) [AddCommGroup A] [Fintype A] :
    ℕ :=
  (Finset.univ.filter fun f : E → A => IsNowhereZeroAFlow G f).card

private lemma nzAFlowCard_empty {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FiniteMultigraph V E) (hemp : IsEmpty E) (C : Type*) [AddCommGroup C] [Fintype C] :
    nzAFlowCard G C = 1 := by
  have hall : (Finset.univ.filter fun f : E → C => IsNowhereZeroAFlow G f) = Finset.univ := by
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun x => by simp [mDivA], fun e => (hemp.false e).elim⟩
  rw [nzAFlowCard, hall, Finset.card_univ, Fintype.card_fun,
    Fintype.card_eq_zero (α := E), pow_zero]

private lemma nzAFlowCard_loop {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FiniteMultigraph V E) (e₀ : E) (hloop : G.u e₀ = G.v e₀)
    (C : Type*) [AddCommGroup C] [Fintype C] :
    nzAFlowCard G C = (Fintype.card C - 1) * nzAFlowCard (deleteEdge G e₀) C := by
  let nzC := Finset.univ.filter fun c : C => c ≠ 0
  have hcard_nzC : nzC.card = Fintype.card C - 1 := by
    have heq : nzC = Finset.univ.erase (0 : C) := by ext c; simp [nzC]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hdiv_del : ∀ (f' : {e : E // e ≠ e₀} → C) (x : V),
      mDivA G (fun e => if h : e ≠ e₀ then f' ⟨e, h⟩ else 0) x =
      mDivA (deleteEdge G e₀) f' x := by
    intro f' x; unfold mDivA deleteEdge
    congr 1 <;> (
      rw [← Finset.sum_filter_ne_zero]
      symm; rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_bij (fun e _ => e.1)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact ⟨he.1, by simpa [e.2] using he.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          have hne : e ≠ e₀ := fun h => by simp [h] at he
          exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.1⟩, by simpa [hne] using he.2⟩, rfl⟩)
        (fun e _ => by simp [e.2]))
  rw [nzAFlowCard, nzAFlowCard, ← hcard_nzC, ← Finset.card_product]
  refine Finset.card_bij
    (fun (f : E → C) _ => (f e₀, fun e : {e : E // e ≠ e₀} => f e.1))
    (fun f hf => by
      have hnz := (Finset.mem_filter.mp hf).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz.2 e₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_, fun e => hnz.2 e.1⟩⟩
      have hdiv := hnz.1 x
      have hsplit : f = fun e => (if e = e₀ then f e₀ else 0) +
          (if h : e ≠ e₀ then f e else 0) := by
        funext e; by_cases he : e = e₀ <;> simp [he]
      rw [hsplit, mDivA_add, mDivA_single, hloop, sub_self, zero_add] at hdiv
      have hd := hdiv_del (fun e => f e.1) x
      simpa using hd.symm.trans hdiv)
    (fun f₁ _ f₂ _ heq => by
      funext e
      by_cases hne : e = e₀
      · subst hne; exact congrArg Prod.fst heq
      · exact congrFun (congrArg Prod.snd heq) ⟨e, hne⟩)
    (fun p hp => by
      rcases p with ⟨c, f'⟩
      rcases Finset.mem_product.mp hp with ⟨hc, hf'⟩
      have hc_nz : c ≠ 0 := (Finset.mem_filter.mp hc).2
      have hf'_nz := (Finset.mem_filter.mp hf').2
      let f : E → C := fun e => if h : e = e₀ then c else f' ⟨e, h⟩
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_, fun e => ?_⟩, ?_⟩
      · have hsplit : f = fun e => (if e = e₀ then c else 0) +
            (if h : e ≠ e₀ then f' ⟨e, h⟩ else 0) := by
          funext e; by_cases he : e = e₀ <;> simp [f, he]
        rw [hsplit, mDivA_add, mDivA_single, hloop, sub_self, zero_add, hdiv_del f' x, hf'_nz.1 x]
      · by_cases he : e = e₀
        · simp [f, he, hc_nz]
        · simp [f, he, hf'_nz.2 ⟨e, he⟩]
      · exact Prod.ext (by simp [f]) (funext fun e => by simp [f, e.2]))

private lemma nzAFlowCard_nonloop {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : FiniteMultigraph V E) (e₀ : E) (hnl : G.u e₀ ≠ G.v e₀)
    (C : Type*) [AddCommGroup C] [Fintype C] :
    nzAFlowCard (contract G {e₀}) C =
      nzAFlowCard G C + nzAFlowCard (deleteEdge G e₀) C := by
  let Gc := contract G {e₀}
  let Gd := deleteEdge G e₀
  let ext : ({e : E // e ∉ ({e₀} : Finset E)} → C) → (E → C) :=
    fun f' e => if h : e ≠ e₀ then f' ⟨e, by simp [h]⟩ else 0
  have hcomp_other : ∀ x : V, x ≠ G.u e₀ → x ≠ G.v e₀ → mComp G {e₀} x = {x} := by
    intro x hxu hxv; ext y; simp only [mem_mComp, Finset.mem_singleton]
    constructor
    · intro hr; induction hr with
      | refl => rfl
      | @tail a b _ hstep iha =>
        subst iha
        rcases hstep with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · have hee : e = e₀ := Finset.mem_singleton.mp he; subst hee; exact (hxu h1.symm).elim
        · have hee : e = e₀ := Finset.mem_singleton.mp he; subst hee; exact (hxv h2.symm).elim
    · rintro rfl; exact mReach_refl _ _ _
  have hcomp_uv : mComp G {e₀} (G.u e₀) = {G.u e₀, G.v e₀} := by
    ext y; simp only [mem_mComp, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hr; induction hr with
      | refl => exact Or.inl rfl
      | @tail a b _ hstep _ =>
        rcases hstep with ⟨e, he, ⟨_, h2⟩ | ⟨h1, _⟩⟩
        · have hee : e = e₀ := Finset.mem_singleton.mp he; subst hee; exact Or.inr h2.symm
        · have hee : e = e₀ := Finset.mem_singleton.mp he; subst hee; exact Or.inl h1.symm
    · rintro (rfl | rfl)
      · exact mReach_refl _ _ _
      · exact Relation.ReflTransGen.single ⟨e₀, Finset.mem_singleton_self _, Or.inl ⟨rfl, rfl⟩⟩
  have hdiv_ext_of_other : ∀ (f' : {e : E // e ∉ ({e₀} : Finset E)} → C) (x : V),
      x ≠ G.u e₀ → x ≠ G.v e₀ →
      mDivA G (ext f') x =
        mDivA Gc f' ⟨mComp G {e₀} x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
    intro f' x hxu hxv
    have hsum := mDivA_contract_eq_sum ({e₀} : Finset E) f'
      ⟨mComp G {e₀} x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hs : ∑ y ∈ mComp G {e₀} x,
        mDivA G (fun e => if h : e ∉ ({e₀} : Finset E) then f' ⟨e, h⟩ else 0) y =
        mDivA G (ext f') x := by
      have hext_eq : (fun e => if h : e ∉ ({e₀} : Finset E) then f' ⟨e, h⟩ else 0) = ext f' := by
        funext e; by_cases h : e = e₀ <;> simp [ext, h]
      rw [hcomp_other x hxu hxv, Finset.sum_singleton, hext_eq]
    exact hs.symm.trans hsum.symm
  have hdiv_ext_uv : ∀ (f' : {e : E // e ∉ ({e₀} : Finset E)} → C),
      mDivA G (ext f') (G.u e₀) + mDivA G (ext f') (G.v e₀) =
        mDivA Gc f' ⟨mComp G {e₀} (G.u e₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
    intro f'
    have hsum := mDivA_contract_eq_sum ({e₀} : Finset E) f'
      ⟨mComp G {e₀} (G.u e₀), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hs : ∑ y ∈ mComp G {e₀} (G.u e₀),
        mDivA G (fun e => if h : e ∉ ({e₀} : Finset E) then f' ⟨e, h⟩ else 0) y =
        mDivA G (ext f') (G.u e₀) + mDivA G (ext f') (G.v e₀) := by
      have hext_eq : (fun e => if h : e ∉ ({e₀} : Finset E) then f' ⟨e, h⟩ else 0) = ext f' := by
        funext e; by_cases h : e = e₀ <;> simp [ext, h]
      rw [hcomp_uv, Finset.sum_pair hnl, hext_eq]
    exact hs.symm.trans hsum.symm
  let nzCon := Finset.univ.filter fun f' : {e : E // e ∉ ({e₀} : Finset E)} → C =>
    IsNowhereZeroAFlow Gc f'
  let S_nz := nzCon.filter fun f' => mDivA G (ext f') (G.u e₀) ≠ 0
  let S_z := nzCon.filter fun f' => mDivA G (ext f') (G.u e₀) = 0
  have hpart : nzCon.card = S_nz.card + S_z.card := by
    have hd : Disjoint S_nz S_z := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    have hun : S_nz ∪ S_z = nzCon := by
      ext f'; simp only [S_nz, S_z, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hun, Finset.card_union_of_disjoint hd]
  have hcard_nz : S_nz.card = nzAFlowCard G C := by
    refine Finset.card_bij
      (fun f' _ e => if h : e = e₀ then -mDivA G (ext f') (G.u e₀) else f' ⟨e, by simp [h]⟩)
      (fun f' hf' => by
        rcases Finset.mem_filter.mp hf' with ⟨hc, hnz_u⟩
        have hfc := (Finset.mem_filter.mp hc).2
        let f : E → C := fun e => if h : e = e₀ then -mDivA G (ext f') (G.u e₀)
                                  else f' ⟨e, by simp [h]⟩
        have hf_eq : f = fun e =>
            (if e = e₀ then -mDivA G (ext f') (G.u e₀) else 0) + ext f' e := by
          funext e; by_cases h : e = e₀ <;> simp [f, ext, h]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_, fun e => ?_⟩
        · change mDivA G f x = 0
          rw [hf_eq, mDivA_add, mDivA_single]
          by_cases hxu : x = G.u e₀
          · subst hxu; simp [hnl.symm]
          · by_cases hxv : x = G.v e₀
            · subst hxv
              have hsum := hdiv_ext_uv f'
              rw [hfc.1 _] at hsum
              have hv : mDivA G (ext f') (G.v e₀) = -mDivA G (ext f') (G.u e₀) :=
                eq_neg_of_add_eq_zero_right hsum
              simp [hnl, hv]
            · simp only [Ne.symm hxu, Ne.symm hxv, ↓reduceIte, sub_self, zero_add]
              rw [hdiv_ext_of_other f' x hxu hxv, hfc.1 _]
        · by_cases h : e = e₀
          · simp [h, hnz_u]
          · simp [h, hfc.2 ⟨e, by simp [h]⟩])
      (fun _ _ _ _ heq => by
        funext e
        have hne : e.1 ≠ e₀ := by simpa using e.2
        have := congrFun heq e.1
        simpa [hne] using this)
      (fun f hf => by
        have hfnz := (Finset.mem_filter.mp hf).2
        let f' : {e : E // e ∉ ({e₀} : Finset E)} → C := fun e => f e.1
        have hf_eq : f = fun e => (if e = e₀ then f e₀ else 0) + ext f' e := by
          funext e; by_cases h : e = e₀ <;> simp [ext, f', h]
        have hf_u : f e₀ = -mDivA G (ext f') (G.u e₀) := by
          have h0 := hfnz.1 (G.u e₀)
          rw [hf_eq, mDivA_add, mDivA_single] at h0
          simp only [↓reduceIte, hnl.symm, sub_zero] at h0
          exact eq_neg_of_add_eq_zero_left h0
        refine ⟨f', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun C' => ?_, fun e => hfnz.2 e.1⟩, ?_⟩, ?_⟩
        · rw [mDivA_contract_eq_sum]
          have hcongr : ∀ x : V, mDivA G (ext f') x =
              -((if G.u e₀ = x then f e₀ else 0) - (if G.v e₀ = x then f e₀ else 0)) := by
            intro x
            have h0 := hfnz.1 x
            rw [hf_eq, mDivA_add, mDivA_single] at h0
            exact eq_neg_of_add_eq_zero_right h0
          have hsum_eq : ∑ x ∈ C'.1, mDivA G (fun e => if h : e ∉ ({e₀} : Finset E)
              then f' ⟨e, h⟩ else 0) x = ∑ x ∈ C'.1, mDivA G (ext f') x :=
            Finset.sum_congr rfl fun _ _ => by
              congr 1; funext e; by_cases h : e = e₀ <;> simp [ext, h]
          rw [hsum_eq]
          simp_rw [hcongr, Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq]
          have hmem_iff : G.u e₀ ∈ C'.1 ↔ G.v e₀ ∈ C'.1 := by
            rcases Finset.mem_image.mp C'.2 with ⟨x₀, _, hx₀⟩
            rw [← hx₀]; simp only [mem_mComp]
            exact ⟨fun h => h.tail ⟨e₀, Finset.mem_singleton_self _, Or.inl ⟨rfl, rfl⟩⟩,
              fun h => h.tail ⟨e₀, Finset.mem_singleton_self _, Or.inr ⟨rfl, rfl⟩⟩⟩
          by_cases hu : G.u e₀ ∈ C'.1
          · simp [hu, hmem_iff.mp hu]
          · have hv : G.v e₀ ∉ C'.1 := fun hv' => hu (hmem_iff.mpr hv')
            simp [hu, hv]
        · intro h0; rw [h0, neg_zero] at hf_u; exact hfnz.2 e₀ hf_u
        · funext e; by_cases h : e = e₀
          · subst h; simp [hf_u]
          · simp [f', h])
  have hcard_z : S_z.card = nzAFlowCard Gd C := by
    have hdiv_eq : ∀ (f' : {e : E // e ∉ ({e₀} : Finset E)} → C) (x : V),
        mDivA Gd (fun e => f' ⟨e.1, by simp [e.2]⟩) x = mDivA G (ext f') x := by
      intro f' x
      have hsum_p : ∀ p : E → V,
          ∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ e₀} => p e.1 = x),
            f' ⟨e.1, by simp [e.2]⟩ =
          ∑ e ∈ Finset.univ.filter (fun e : E => p e = x), ext f' e := by
        intro p
        have hzero : ext f' e₀ = 0 := by simp [ext]
        have h1 : ∑ e ∈ Finset.univ.filter (fun e : E => p e = x), ext f' e =
            ∑ e ∈ (Finset.univ.erase e₀).filter (fun e : E => p e = x), ext f' e := by
          by_cases hp : p e₀ = x
          · have hmem : e₀ ∈ Finset.univ.filter (fun e : E => p e = x) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            rw [← Finset.add_sum_erase _ _ hmem, hzero, zero_add]
            congr 1; ext e
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
          · congr 1; ext e
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            exact ⟨fun h => ⟨fun he => hp (he ▸ h), h⟩, fun h => h.2⟩
        rw [h1]
        refine Finset.sum_bij (fun e _ => e.1)
          (fun e he => Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun e he => by
            rcases Finset.mem_filter.mp he with ⟨her, hp⟩
            exact ⟨⟨e, (Finset.mem_erase.mp her).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩)
          (fun e _ => by simp [ext, e.2])
      unfold mDivA Gd deleteEdge
      change (∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ e₀} => G.u e.1 = x),
                f' ⟨e.1, by simp [e.2]⟩) -
             (∑ e ∈ Finset.univ.filter (fun e : {e : E // e ≠ e₀} => G.v e.1 = x),
                f' ⟨e.1, by simp [e.2]⟩) =
             (∑ e ∈ Finset.univ.filter (fun e : E => G.u e = x), ext f' e) -
             (∑ e ∈ Finset.univ.filter (fun e : E => G.v e = x), ext f' e)
      rw [hsum_p G.u, hsum_p G.v]
    refine Finset.card_bij
      (fun f' _ e => f' ⟨e.1, by simp [e.2]⟩)
      (fun f' hf' => by
        rcases Finset.mem_filter.mp hf' with ⟨hc, hz_u⟩
        have hfc := (Finset.mem_filter.mp hc).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_,
          fun e => hfc.2 ⟨e.1, by simp [e.2]⟩⟩
        rw [hdiv_eq f' x]
        by_cases hxu : x = G.u e₀
        · subst hxu; exact hz_u
        · by_cases hxv : x = G.v e₀
          · subst hxv
            have hsum := hdiv_ext_uv f'
            rw [hz_u, zero_add, hfc.1 _] at hsum; exact hsum
          · rw [hdiv_ext_of_other f' x hxu hxv, hfc.1 _])
      (fun _ _ _ _ heq => by
        funext e
        have hne : e.1 ≠ e₀ := by simpa using e.2
        exact congrFun heq ⟨e.1, hne⟩)
      (fun f' hf' => by
        have hfnz := (Finset.mem_filter.mp hf').2
        let fc : {e : E // e ∉ ({e₀} : Finset E)} → C := fun e => f' ⟨e.1, by simpa using e.2⟩
        have hdiv_c : ∀ x : V, mDivA G (ext fc) x = mDivA Gd f' x := fun x =>
          (hdiv_eq fc x).symm
        refine ⟨fc, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun C' => ?_, fun e => hfnz.2 ⟨e.1, by simpa using e.2⟩⟩, ?_⟩, ?_⟩
        · rw [mDivA_contract_eq_sum]
          have hsum_eq : ∑ x ∈ C'.1, mDivA G (fun e => if h : e ∉ ({e₀} : Finset E)
              then fc ⟨e, h⟩ else 0) x = ∑ x ∈ C'.1, mDivA G (ext fc) x :=
            Finset.sum_congr rfl fun _ _ => by
              congr 1; funext e; by_cases h : e = e₀ <;> simp [ext, h]
          rw [hsum_eq]
          exact Finset.sum_eq_zero fun x _ => by rw [hdiv_c x, hfnz.1 x]
        · rw [hdiv_c, hfnz.1]
        · funext e; rfl)
  rw [nzAFlowCard, hpart, hcard_nz, hcard_z]

/-- **Tutte's Deletion–Contraction Invariance Theorem (1954):**
The number of nowhere-zero `A`-flows of a finite multigraph depends only on `|A|`, not on the
group structure of `A`. -/
theorem card_nz_a_flows_eq_of_card_eq :
    ∀ (m : ℕ) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : FiniteMultigraph V E) (A B : Type*)
      [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B],
      Fintype.card E = m → Fintype.card A = Fintype.card B →
      nzAFlowCard G A = nzAFlowCard G B := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ _ _ G A B _ _ _ _ hm hcard
    by_cases hemp : IsEmpty E
    · rw [nzAFlowCard_empty G hemp A, nzAFlowCard_empty G hemp B]
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨e₀⟩ := hemp
      have hcard_del : Fintype.card {e : E // e ≠ e₀} < m := by
        have h1 : Fintype.card {e : E // e ≠ e₀} = Fintype.card E - 1 := by
          rw [Fintype.card_subtype_compl (p := fun e : E => e = e₀)]
          simp
        have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
        omega
      by_cases hloop : G.u e₀ = G.v e₀
      · rw [nzAFlowCard_loop G e₀ hloop A, nzAFlowCard_loop G e₀ hloop B, hcard,
          ih _ hcard_del (deleteEdge G e₀) A B rfl hcard]
      · have hcard_con : Fintype.card {e : E // e ∉ ({e₀} : Finset E)} < m := by
          have := Fintype.card_subtype_compl (p := fun e : E => e ∈ ({e₀} : Finset E))
          have h1 : Fintype.card {e : E // e ∈ ({e₀} : Finset E)} = 1 := by simp
          rw [h1] at this
          have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
          omega
        have hA := nzAFlowCard_nonloop G e₀ hloop A
        have hB := nzAFlowCard_nonloop G e₀ hloop B
        have heq_con := ih _ hcard_con (contract G {e₀}) A B rfl hcard
        have heq_del := ih _ hcard_del (deleteEdge G e₀) A B rfl hcard
        omega

omit [Fintype V] in
private lemma exists_nz_aflow_iff_card_pos (G : FiniteMultigraph V E)
    (C : Type*) [AddCommGroup C] [Fintype C] :
    (∃ f : E → C, IsNowhereZeroAFlow G f) ↔ 0 < nzAFlowCard G C := by
  unfold nzAFlowCard
  rw [Finset.card_pos]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩,
    fun ⟨f, hf⟩ => ⟨f, (Finset.mem_filter.mp hf).2⟩⟩

/-- **Tutte's Group-Invariance Theorem (1954):**
For any finite additive abelian groups `A, B` of equal cardinality, a finite multigraph admits a
nowhere-zero `A`-flow if and only if it admits a nowhere-zero `B`-flow. -/
theorem exists_nz_groupFlow_iff_of_card_eq (G : FiniteMultigraph V E)
    (A B : Type*) [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B]
    (hcard : Fintype.card A = Fintype.card B) :
    (∃ f : E → A, IsNowhereZeroAFlow G f) ↔ (∃ f : E → B, IsNowhereZeroAFlow G f) := by
  rw [exists_nz_aflow_iff_card_pos G A, exists_nz_aflow_iff_card_pos G B,
    card_nz_a_flows_eq_of_card_eq (Fintype.card E) G A B rfl hcard]

/-- **Tutte's Equivalence Theorem (1954):**
For any finite additive abelian group `A` of cardinality `k = Fintype.card A`, a finite
multigraph admits a nowhere-zero integer `k`-flow if and only if it admits a nowhere-zero
`A`-flow. -/
theorem exists_nz_intFlow_iff_groupFlow (G : FiniteMultigraph V E)
    (A : Type*) [AddCommGroup A] [Fintype A] :
    (∃ g : E → ℤ, IsNowhereZeroKFlow G (Fintype.card A) g) ↔
      (∃ f : E → A, IsNowhereZeroAFlow G f) := by
  have hpos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  have : NeZero (Fintype.card A) := ⟨by omega⟩
  rw [nz_zmod_flow_iff_nz_k_flow G hpos]
  exact exists_nz_groupFlow_iff_of_card_eq G (ZMod (Fintype.card A)) A (ZMod.card _)

end TutteEquivalence

/-! ## Section 3: Jaeger's 4-Flow Theorem (1979) -/

section JaegerFourFlow

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Jaeger's 4-Flow Theorem (from two edge-disjoint spanning trees):**
Every finite multigraph containing two edge-disjoint spanning trees admits a nowhere-zero integer
`4`-flow (`1 ≤ |φ e| ≤ 3`). -/
theorem jaeger_four_flow_of_two_spanning_trees (G : FiniteMultigraph V E)
    {A₁ A₂ : Finset E} (hA₁ : IsMSpanningTree G A₁) (hA₂ : IsMSpanningTree G A₂)
    (hdisj : Disjoint A₁ A₂) :
    ∃ φ : E → ℤ, IsNowhereZeroKFlow G 4 φ := by
  obtain ⟨c₁, hc₁_circ, hc₁_bd, hc₁_iff, _⟩ :=
    exists_unit_circulation_matching_parity G hA₁ (S := Finset.univ \ A₁)
      disjoint_sdiff_self_left
  let S₂ : Finset E := (Finset.univ \ A₂).filter fun e => c₁ e = 0
  have hS₂_disj : Disjoint S₂ A₂ := by
    rw [Finset.disjoint_left]
    intro e he h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 h2
  obtain ⟨c₂, hc₂_circ, hc₂_bd, hc₂_iff, _⟩ :=
    exists_unit_circulation_matching_parity G hA₂ (S := S₂) hS₂_disj
  refine ⟨fun e => 2 * c₁ e + c₂ e, fun x => ?_, fun e => ?_⟩
  · rw [mDiv_add, mDiv_smul, hc₁_circ x, hc₂_circ x]; ring
  · have h1 := hc₁_bd e
    have h2 := hc₂_bd e
    constructor
    · by_cases h0 : c₁ e = 0
      · have he1 : e ∈ A₁ := by
          by_contra hnot
          have habs : |c₁ e| = 1 :=
            (hc₁_iff e hnot).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
          simp [h0] at habs
        have he2 : e ∉ A₂ := fun h => Finset.disjoint_left.mp hdisj he1 h
        have heS₂ : e ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, he2⟩, h0⟩
        have habs2 : |c₂ e| = 1 := (hc₂_iff e he2).mpr heS₂
        simp [h0, habs2]
      · have habs1 : |c₁ e| = 1 := by
          have := Int.one_le_abs h0
          omega
        have htri : |2 * c₁ e| - |c₂ e| ≤ |2 * c₁ e + c₂ e| := by
          have := abs_add_le (2 * c₁ e + c₂ e) (-c₂ e)
          have heq : 2 * c₁ e + c₂ e + -c₂ e = 2 * c₁ e := by ring
          rw [heq, abs_neg] at this
          linarith
        rw [abs_mul, habs1] at htri
        norm_num at htri
        dsimp only; omega
    · calc |2 * c₁ e + c₂ e|
          ≤ |2 * c₁ e| + |c₂ e| := abs_add_le _ _
        _ = 2 * |c₁ e| + |c₂ e| := by rw [abs_mul]; norm_num
        _ ≤ 2 * 1 + 1 := by omega
        _ = (4 : ℤ) - 1 := by norm_num

/-- **Jaeger's 4-Flow Theorem (1979):**
Every finite `4`-edge-connected multigraph admits a nowhere-zero integer `4`-flow
(`1 ≤ |φ e| ≤ 3`). -/
theorem four_edge_connected_has_nz_four_flow (G : FiniteMultigraph V E)
    (h4 : IsFourEdgeConnected G) :
    ∃ φ : E → ℤ, IsNowhereZeroKFlow G 4 φ := by
  by_cases hV : Nonempty V
  · obtain ⟨A₁, A₂, hA₁, hA₂, hdisj⟩ := four_edge_connected_two_spanning_trees G hV h4
    exact jaeger_four_flow_of_two_spanning_trees G hA₁ hA₂ hdisj
  · refine ⟨fun e => (hV ⟨G.u e⟩).elim, fun x => (hV ⟨x⟩).elim, fun e => (hV ⟨G.u e⟩).elim⟩

end JaegerFourFlow

/-! ## Section 4: Seymour's 6-Flow Theorem (1981) via DeVos–Nurse (2025) & Jaeger 8-Flow -/

section DeVosNurseSixFlow

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- Every nonempty finite forest has a vertex of incidence degree `1`. -/
private lemma forest_exists_leaf (G : FiniteMultigraph V E) {F : Finset E}
    (hF : IsMForest G F) (hne : F.Nonempty) :
    ∃ (e₀ : E) (x₀ : V), e₀ ∈ F ∧ (G.u e₀ = x₀ ∨ G.v e₀ = x₀) ∧ incDeg G F x₀ = 1 := by
  obtain ⟨e₁, he₁⟩ := hne
  let C := mComp G F (G.u e₁)
  let FC := F.filter fun e => G.u e ∈ C ∧ G.v e ∈ C
  have hC_ge2 : 2 ≤ C.card := by
    have h1 : G.u e₁ ∈ C := self_mem_mComp G F (G.u e₁)
    have h2 : G.v e₁ ∈ C := mem_mComp.mpr
      (Relation.ReflTransGen.single ⟨e₁, he₁, Or.inl ⟨rfl, rfl⟩⟩)
    have hne_uv : G.u e₁ ≠ G.v e₁ := isMForest_loopless hF he₁
    have hsub : ({G.u e₁, G.v e₁} : Finset V) ⊆ C := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact h1
      · rw [Finset.mem_singleton.mp h]; exact h2
    calc 2 = ({G.u e₁, G.v e₁} : Finset V).card := (Finset.card_pair hne_uv).symm
      _ ≤ C.card := Finset.card_le_card hsub
  let H : MultiDigraph C {e : E // e ∈ FC} :=
    { src := fun e => ⟨G.u e.1, (Finset.mem_filter.mp e.2).2.1⟩
      tgt := fun e => ⟨G.v e.1, (Finset.mem_filter.mp e.2).2.2⟩
      loopless := fun e h => isMForest_loopless hF (Finset.mem_filter.mp e.2).1
        (congrArg Subtype.val h) }
  have hFC_card_lt : FC.card < C.card := by
    have hforH : DATG.Core.MatroidIntersection.IsForest H Finset.univ := by
      intro e _ hreach
      have hlift : ∀ p q : C, UndirReach H (Finset.univ.erase e) p q →
          mReach G (F.erase e.1) p.1 q.1 := by
        intro p q hr'
        induction hr' with
        | refl => exact mReach_refl _ _ _
        | tail _ hstep ih =>
          rcases hstep with ⟨e', he', hdir⟩
          have hne' : e'.1 ≠ e.1 := fun h => (Finset.mem_erase.mp he').1 (Subtype.ext h)
          have he'F : e'.1 ∈ F := (Finset.mem_filter.mp e'.2).1
          rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ih.tail ⟨e'.1, Finset.mem_erase.mpr ⟨hne', he'F⟩,
              Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
          · exact ih.tail ⟨e'.1, Finset.mem_erase.mpr ⟨hne', he'F⟩,
              Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
      exact hF e.1 (Finset.mem_filter.mp e.2).1 (hlift (H.src e) (H.tgt e) hreach)
    have heq := (DATG.Core.MatroidIntersection.isForest_iff_card_add_numComps H Finset.univ).mp hforH
    have hnc_pos : 1 ≤ DATG.Core.MatroidIntersection.numComps H Finset.univ := by
      unfold DATG.Core.MatroidIntersection.numComps undirComps
      exact Finset.card_pos.mpr ⟨undirComp H Finset.univ ⟨G.u e₁, self_mem_mComp G F (G.u e₁)⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hcE : (Finset.univ : Finset {e : E // e ∈ FC}).card = FC.card := by
      rw [Finset.card_univ, Fintype.card_coe]
    have hcV : Fintype.card C = C.card := Fintype.card_coe C
    omega
  have hsum_deg : ∑ x ∈ C, incDeg G F x = 2 * FC.card := by
    have hsame : ∀ e ∈ F, (G.u e ∈ C ↔ G.v e ∈ C) := by
      intro e he; simp only [C, mem_mComp]
      exact ⟨fun h => h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
        fun h => h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
    have hfw : ∀ (p : E → V), (∀ e ∈ F, p e ∈ C ↔ e ∈ FC) →
        ∑ x ∈ C, (F.filter fun e => p e = x).card = FC.card := by
      intro p hiff
      have heq : FC = F.filter (fun e => p e ∈ C) := by
        ext e; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨(Finset.mem_filter.mp h).1, (hiff e (Finset.mem_filter.mp h).1).mpr h⟩,
          fun ⟨he, hp⟩ => (hiff e he).mp hp⟩
      rw [heq, Finset.card_eq_sum_card_fiberwise
        (s := F.filter fun e => p e ∈ C) (f := p) (t := C)
        (fun e he => (Finset.mem_filter.mp he).2)]
      refine Finset.sum_congr rfl fun x hx => ?_
      congr 1; ext e
      exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.symm ▸ hx⟩, (Finset.mem_filter.mp h).2⟩,
        fun h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1, (Finset.mem_filter.mp h).2⟩⟩
    simp_rw [incDeg, Finset.sum_add_distrib]
    rw [hfw G.u (fun e he => by
          simp only [FC, Finset.mem_filter, he, true_and]
          exact ⟨fun h => ⟨h, (hsame e he).mp h⟩, fun h => h.1⟩),
        hfw G.v (fun e he => by
          simp only [FC, Finset.mem_filter, he, true_and]
          exact ⟨fun h => ⟨(hsame e he).mpr h, h⟩, fun h => h.2⟩)]
    omega
  have hpos_deg : ∀ x ∈ C, 1 ≤ incDeg G F x := by
    intro x hx
    have hex_e : ∃ e ∈ F, G.u e = x ∨ G.v e = x := by
      have hr : mReach G F (G.u e₁) x := mem_mComp.mp hx
      have haux : ∀ y : V, mReach G F (G.u e₁) y → ∃ e ∈ F, G.u e = y ∨ G.v e = y := by
        intro y hy
        induction hy with
        | refl => exact ⟨e₁, he₁, Or.inl rfl⟩
        | tail _ hstep _ =>
          rcases hstep with ⟨e, he, ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · exact ⟨e, he, Or.inr h2⟩
          · exact ⟨e, he, Or.inl h1⟩
      exact haux x hr
    rcases hex_e with ⟨e, he, hu | hv⟩
    · have : 1 ≤ (F.filter fun e => G.u e = x).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩⟩
      unfold incDeg; omega
    · have : 1 ≤ (F.filter fun e => G.v e = x).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
      unfold incDeg; omega
  have hex_deg1 : ∃ x₀ ∈ C, incDeg G F x₀ = 1 := by
    by_contra hall; push Not at hall
    have hge2 : ∀ x ∈ C, 2 ≤ incDeg G F x := fun x hx => by
      have h1 := hpos_deg x hx
      have hne := hall x hx
      omega
    have hsum_ge : 2 * C.card ≤ ∑ x ∈ C, incDeg G F x := by
      calc 2 * C.card = ∑ _x ∈ C, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ C, incDeg G F x := Finset.sum_le_sum hge2
    omega
  obtain ⟨x₀, _, hdeg1⟩ := hex_deg1
  have hex_e₀ : ∃ e₀ ∈ F, G.u e₀ = x₀ ∨ G.v e₀ = x₀ := by
    unfold incDeg at hdeg1
    by_cases hu : (F.filter fun e => G.u e = x₀).Nonempty
    · rcases hu with ⟨e₀, he₀⟩
      exact ⟨e₀, (Finset.mem_filter.mp he₀).1, Or.inl (Finset.mem_filter.mp he₀).2⟩
    · have hv : (F.filter fun e => G.v e = x₀).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty] at hu
        rw [hu, Finset.card_empty, zero_add] at hdeg1
        exact Finset.card_pos.mp (by omega)
      rcases hv with ⟨e₀, he₀⟩
      exact ⟨e₀, (Finset.mem_filter.mp he₀).1, Or.inr (Finset.mem_filter.mp he₀).2⟩
  rcases hex_e₀ with ⟨e₀, he₀, hinc⟩
  exact ⟨e₀, x₀, he₀, hinc, hdeg1⟩

/-- **Forest Flow-Realization Lemma (arbitrary abelian group `A`):**
Given a forest `F` in `G` and demands `b : V → A` summing to `0` on every connected component of
`(V, F)`, there exists an `A`-valued flow supported on `F` realizing `b`. -/
lemma exists_flow_on_forest (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A] :
    ∀ (m : ℕ) (F : Finset E) (b : V → A),
      F.card = m → IsMForest G F →
      (∀ C ∈ mComps G F, ∑ x ∈ C, b x = 0) →
      ∃ g : E → A, (∀ e ∉ F, g e = 0) ∧ (∀ x : V, mDivA G g x = b x) := by
  intro m
  induction m with
  | zero =>
    intro F b hcard _ hsum
    have hFe : F = ∅ := Finset.card_eq_zero.mp hcard
    subst hFe
    refine ⟨fun _ => 0, fun _ _ => rfl, fun x => ?_⟩
    rw [mDivA_zero]
    have hcomp : mComp G ∅ x = {x} := by
      ext y; simp only [mem_mComp, Finset.mem_singleton]
      constructor
      · intro hr; induction hr with
        | refl => rfl
        | tail _ hstep _ => rcases hstep with ⟨_, h, _⟩; exact (Finset.notMem_empty _ h).elim
      · rintro rfl; exact mReach_refl _ _ _
    have h := hsum (mComp G ∅ x) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hcomp, Finset.sum_singleton] at h
    exact h.symm
  | succ m ih =>
    intro F b hcard hF hsum
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, x₀, he₀, hinc, hdeg1⟩ := forest_exists_leaf G hF hne
    have hnl : G.u e₀ ≠ G.v e₀ := isMForest_loopless hF he₀
    let y₀ : V := if G.u e₀ = x₀ then G.v e₀ else G.u e₀
    have hxy : x₀ ≠ y₀ := by
      dsimp only [y₀]; split_ifs with h
      · exact fun heq => hnl (h.trans heq)
      · exact Ne.symm h
    let val : A := if G.u e₀ = x₀ then b x₀ else -b x₀
    let g₀ : E → A := fun e => if e = e₀ then val else 0
    have hg₀_div : ∀ x : V, mDivA G g₀ x =
        (if x = x₀ then b x₀ else 0) - (if x = y₀ then b x₀ else 0) := by
      intro x
      dsimp only [g₀]
      rw [mDivA_single]
      dsimp only [val, y₀]
      rcases hinc with hu | hv
      · simp only [hu, ↓reduceIte]
        by_cases h1 : x₀ = x
        · subst h1; simp [show x₀ ≠ G.v e₀ from fun h => hnl (hu.trans h), show G.v e₀ ≠ x₀ from fun h => hnl (hu.trans h.symm)]
        · by_cases h2 : G.v e₀ = x
          · subst h2; simp [h1, Ne.symm h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
      · have hnu : G.u e₀ ≠ x₀ := fun h => hnl (h.trans hv.symm)
        simp only [hnu, ↓reduceIte, hv]
        by_cases h1 : G.u e₀ = x
        · subst h1; simp [hnu, hnu.symm]
        · by_cases h2 : x₀ = x
          · subst h2; simp [h1, Ne.symm h1]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    let b' : V → A := fun x => b x - mDivA G g₀ x
    let F' := F.erase e₀
    have hF'_card : F'.card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
    have hF'_for : IsMForest G F' := fun e he hr =>
      hF e (Finset.mem_of_mem_erase he) (mReach_mono (Finset.erase_subset_erase _ (Finset.erase_subset e₀ F)) hr)
    have hx₀_iso : ∀ e ∈ F', G.u e ≠ x₀ ∧ G.v e ≠ x₀ := by
      intro e he
      have hne_e : e ≠ e₀ := (Finset.mem_erase.mp he).1
      have heF : e ∈ F := Finset.mem_of_mem_erase he
      have hboth : ∀ (p : E → V), p e₀ = x₀ → p e = x₀ → 2 ≤ (F.filter fun e' => p e' = x₀).card := by
        intro p hp₀ hpe
        calc 2 = ({e₀, e} : Finset E).card := (Finset.card_pair hne_e.symm).symm
          _ ≤ (F.filter fun e' => p e' = x₀).card :=
            Finset.card_le_card fun e' he' => by
              rcases Finset.mem_insert.mp he' with rfl | h
              · exact Finset.mem_filter.mpr ⟨he₀, hp₀⟩
              · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨heF, hpe⟩
      unfold incDeg at hdeg1
      constructor
      · intro hue
        rcases hinc with hu₀ | hv₀
        · have := hboth G.u hu₀ hue; omega
        · have h1 : 0 < (F.filter fun e' => G.v e' = x₀).card :=
            Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hv₀⟩⟩
          have h2 : 0 < (F.filter fun e' => G.u e' = x₀).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hue⟩⟩
          omega
      · intro hve
        rcases hinc with hu₀ | hv₀
        · have h1 : 0 < (F.filter fun e' => G.u e' = x₀).card :=
            Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀, hu₀⟩⟩
          have h2 : 0 < (F.filter fun e' => G.v e' = x₀).card :=
            Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heF, hve⟩⟩
          omega
        · have := hboth G.v hv₀ hve; omega
    have hcomp_x₀ : mComp G F' x₀ = {x₀} := by
      ext z; simp only [mem_mComp, Finset.mem_singleton]
      constructor
      · intro hr
        induction hr with
        | refl => rfl
        | @tail a b _ hstep iha =>
          subst iha
          rcases hstep with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
          · exact ((hx₀_iso e he).1 h1).elim
          · exact ((hx₀_iso e he).2 h2).elim
      · rintro rfl; exact mReach_refl _ _ _
    have hsum' : ∀ C' ∈ mComps G F', ∑ x ∈ C', b' x = 0 := by
      intro C' hC'
      rcases Finset.mem_image.mp hC' with ⟨z, _, rfl⟩
      by_cases hzx : z = x₀
      · rw [hzx, hcomp_x₀, Finset.sum_singleton]
        dsimp only [b']; rw [hg₀_div x₀]; simp [hxy]
      · by_cases hzy : mReach G F' y₀ z
        · have hC'_eq : mComp G F' z = mComp G F' y₀ := mComp_eq_of_reach (mReach_symm hzy)
          rw [hC'_eq]
          have hnot_x₀ : x₀ ∉ mComp G F' y₀ := fun h => by
            have := mComp_eq_of_reach (mem_mComp.mp h)
            rw [hcomp_x₀] at this
            have : y₀ ∈ ({x₀} : Finset V) := this ▸ self_mem_mComp G F' y₀
            exact hxy (Finset.mem_singleton.mp this).symm
          have hC_eq : mComp G F y₀ = insert x₀ (mComp G F' y₀) := by
            ext w; simp only [mem_mComp, Finset.mem_insert]
            constructor
            · intro hr
              induction hr with
              | refl => exact Or.inr (mReach_refl _ _ _)
              | @tail a b _ hstep iha =>
                rcases hstep with ⟨e, he, hdir⟩
                by_cases hee : e = e₀
                · subst hee
                  rcases hdir with ⟨_, h2⟩ | ⟨h1, _⟩
                  · rcases hinc with hu | hv
                    · have hby : b = y₀ := by rw [← h2]; simp [y₀, hu]
                      exact Or.inr (hby ▸ mReach_refl _ _ _)
                    · exact Or.inl (h2.symm.trans hv)
                  · rcases hinc with hu | hv
                    · exact Or.inl (h1.symm.trans hu)
                    · have hnu : G.u e ≠ x₀ := fun h => hnl (h.trans hv.symm)
                      have hby : b = y₀ := by rw [← h1]; simp [y₀, hnu]
                      exact Or.inr (hby ▸ mReach_refl _ _ _)
                · have he' : e ∈ F' := Finset.mem_erase.mpr ⟨hee, he⟩
                  rcases iha with rfl | hra
                  · rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
                    · exact ((hx₀_iso e he').1 h1).elim
                    · exact ((hx₀_iso e he').2 h2).elim
                  · exact Or.inr (hra.tail ⟨e, he', hdir⟩)
            · rintro (hw | hr)
              · rw [hw]
                rcases hinc with hu | hv
                · exact Relation.ReflTransGen.single ⟨e₀, he₀, Or.inr ⟨hu, by simp [y₀, hu]⟩⟩
                · have hnu : G.u e₀ ≠ x₀ := fun h => hnl (h.trans hv.symm)
                  exact Relation.ReflTransGen.single ⟨e₀, he₀, Or.inl ⟨by simp [y₀, hnu], hv⟩⟩
              · exact mReach_mono (Finset.erase_subset e₀ F) hr
          have hsum_F := hsum (mComp G F y₀) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [hC_eq, Finset.sum_insert hnot_x₀] at hsum_F
          have hsum_b' : b' x₀ + ∑ x ∈ mComp G F' y₀, b' x =
              (b x₀ + ∑ x ∈ mComp G F' y₀, b x) -
              (mDivA G g₀ x₀ + ∑ x ∈ mComp G F' y₀, mDivA G g₀ x) := by
            dsimp only [b']; simp only [Finset.sum_sub_distrib]; abel
          have hsum_g₀ : mDivA G g₀ x₀ + ∑ x ∈ mComp G F' y₀, mDivA G g₀ x = 0 := by
            have hy_mem : y₀ ∈ mComp G F' y₀ := self_mem_mComp G F' y₀
            have h1 : mDivA G g₀ x₀ = b x₀ := by rw [hg₀_div x₀]; simp [hxy]
            have h2 : ∑ x ∈ mComp G F' y₀, mDivA G g₀ x = -b x₀ := by
              rw [Finset.sum_eq_single y₀]
              · rw [hg₀_div y₀]; simp [hxy.symm]
              · intro w hw hwy
                have hwx : w ≠ x₀ := fun h => hnot_x₀ (h ▸ hw)
                rw [hg₀_div w]; simp [hwx, hwy]
              · intro hy; exact (hy hy_mem).elim
            rw [h1, h2, add_neg_cancel]
          have hb'x : b' x₀ = 0 := by dsimp only [b']; rw [hg₀_div x₀]; simp [hxy]
          rw [hb'x, zero_add, hsum_F, hsum_g₀, sub_zero] at hsum_b'
          exact hsum_b'
        · have hnot_x₀ : x₀ ∉ mComp G F' z := fun h => by
            have := mComp_eq_of_reach (mem_mComp.mp h)
            rw [hcomp_x₀] at this
            have : z ∈ ({x₀} : Finset V) := this ▸ self_mem_mComp G F' z
            exact hzx (Finset.mem_singleton.mp this)
          have hnot_y₀ : y₀ ∉ mComp G F' z := fun h => hzy (mReach_symm (mem_mComp.mp h))
          have hC_eq : mComp G F' z = mComp G F z := by
            ext w; simp only [mem_mComp]
            constructor
            · exact mReach_mono (Finset.erase_subset e₀ F)
            · intro hr
              induction hr with
              | refl => exact mReach_refl _ _ _
              | @tail a b _ hstep iha =>
                rcases hstep with ⟨e, he, hdir⟩
                by_cases hee : e = e₀
                · subst hee
                  exfalso
                  rcases hdir with ⟨h1, _⟩ | ⟨_, h2⟩
                  · rcases hinc with hu | hv
                    · exact hnot_x₀ (mem_mComp.mpr (by rwa [← h1, hu] at iha))
                    · have hnu : G.u e ≠ x₀ := fun h => hnl (h.trans hv.symm)
                      have hy_eq : y₀ = G.u e := by simp [y₀, hnu]
                      exact hnot_y₀ (mem_mComp.mpr (by rwa [← h1, ← hy_eq] at iha))
                  · rcases hinc with hu | hv
                    · have hy_eq : y₀ = G.v e := by simp [y₀, hu]
                      exact hnot_y₀ (mem_mComp.mpr (by rwa [← h2, ← hy_eq] at iha))
                    · exact hnot_x₀ (mem_mComp.mpr (by rwa [← h2, hv] at iha))
                · exact iha.tail ⟨e, Finset.mem_erase.mpr ⟨hee, he⟩, hdir⟩
          have hsum_F := hsum (mComp G F z) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          rw [← hC_eq] at hsum_F
          have hzero : ∀ x ∈ mComp G F' z, mDivA G g₀ x = 0 := by
            intro x hx
            have hx1 : x ≠ x₀ := fun h => hnot_x₀ (h ▸ hx)
            have hx2 : x ≠ y₀ := fun h => hnot_y₀ (h ▸ hx)
            rw [hg₀_div x]; simp [hx1, hx2]
          calc ∑ x ∈ mComp G F' z, b' x
              = ∑ x ∈ mComp G F' z, b x :=
                Finset.sum_congr rfl fun x hx => by dsimp only [b']; rw [hzero x hx, sub_zero]
            _ = 0 := hsum_F
    obtain ⟨g₁, hg₁_out, hg₁_div⟩ := ih F' b' hF'_card hF'_for hsum'
    refine ⟨fun e => g₀ e + g₁ e, ?_, ?_⟩
    · intro e he
      have hne0 : e ≠ e₀ := fun h => he (h ▸ he₀)
      have hne' : e ∉ F' := fun h => he (Finset.mem_of_mem_erase h)
      simp [g₀, hne0, hg₁_out e hne']
    · intro x
      rw [mDivA_add, hg₁_div x]
      dsimp only [b']; abel

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Extract a maximal forest contained in `S` whose connected components match `mComps G S`. -/
private lemma exists_spanning_forest_of_subset (G : FiniteMultigraph V E) (S : Finset E) :
    ∃ F : Finset E, F ⊆ S ∧ IsMForest G F ∧ ∀ x y : V, mReach G F x y ↔ mReach G S x y := by
  have haux : ∀ (m : ℕ) (F : Finset E), F ⊆ S → IsMForest G F → S.card - F.card = m →
      ∃ F' : Finset E, F' ⊆ S ∧ IsMForest G F' ∧ ∀ x y : V, mReach G F' x y ↔ mReach G S x y := by
    intro m
    induction m with
    | zero =>
      intro F hFS hF hrem
      have hFS_eq : F = S := Finset.eq_of_subset_of_card_le hFS (by omega)
      subst hFS_eq
      exact ⟨F, Finset.Subset.rfl, hF, fun _ _ => Iff.rfl⟩
    | succ m ih =>
      intro F hFS hF hrem
      by_cases hred : ∃ e ∈ S \ F, ¬ mReach G F (G.u e) (G.v e)
      · obtain ⟨e, heSF, hnr⟩ := hred
        have heS : e ∈ S := (Finset.mem_sdiff.mp heSF).1
        have heF : e ∉ F := (Finset.mem_sdiff.mp heSF).2
        have hF'_sub : insert e F ⊆ S := Finset.insert_subset heS hFS
        have hF'_for : IsMForest G (insert e F) := by
          intro e' he' hreach
          rcases Finset.mem_insert.mp he' with rfl | he'F
          · rw [Finset.erase_insert heF] at hreach; exact hnr hreach
          · have hne : e' ≠ e := fun h => heF (h ▸ he'F)
            have her_eq : (insert e F).erase e' = insert e (F.erase e') :=
              Finset.erase_insert_of_ne hne.symm
            rw [her_eq] at hreach
            have hbridge_split : ∀ {p q : V}, mReach G (insert e (F.erase e')) p q →
                mReach G (F.erase e') p q ∨
                (mReach G (F.erase e') p (G.u e) ∧ mReach G (F.erase e') (G.v e) q) ∨
                (mReach G (F.erase e') p (G.v e) ∧ mReach G (F.erase e') (G.u e) q) := by
              intro p q hr
              induction hr with
              | refl => exact Or.inl (mReach_refl _ _ _)
              | @tail a b _ hstep ihh =>
                rcases hstep with ⟨e'', he'', hdir⟩
                rcases Finset.mem_insert.mp he'' with rfl | he''F
                · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · rcases ihh with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact Or.inr (Or.inl ⟨h1, mReach_refl _ _ _⟩)
                    · exact Or.inr (Or.inl ⟨h1, mReach_refl _ _ _⟩)
                    · exact Or.inl h1
                  · rcases ihh with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
                    · exact Or.inr (Or.inr ⟨h1, mReach_refl _ _ _⟩)
                    · exact Or.inl h1
                    · exact Or.inr (Or.inr ⟨h1, mReach_refl _ _ _⟩)
                · rcases ihh with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl (h1.tail ⟨e'', he''F, hdir⟩)
                  · exact Or.inr (Or.inl ⟨h1, h2.tail ⟨e'', he''F, hdir⟩⟩)
                  · exact Or.inr (Or.inr ⟨h1, h2.tail ⟨e'', he''F, hdir⟩⟩)
            rcases hbridge_split hreach with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hF e' he'F h1
            · apply hnr
              have hr1 : mReach G F (G.u e) (G.u e') :=
                mReach_symm (mReach_mono (Finset.erase_subset e' F) h1)
              have hr2 : mReach G F (G.v e') (G.v e) :=
                mReach_symm (mReach_mono (Finset.erase_subset e' F) h2)
              exact hr1.trans ((Relation.ReflTransGen.single ⟨e', he'F, Or.inl ⟨rfl, rfl⟩⟩).trans hr2)
            · apply hnr
              have hr1 : mReach G F (G.u e) (G.v e') :=
                mReach_mono (Finset.erase_subset e' F) h2
              have hr2 : mReach G F (G.u e') (G.v e) :=
                mReach_mono (Finset.erase_subset e' F) h1
              exact hr1.trans ((Relation.ReflTransGen.single ⟨e', he'F, Or.inr ⟨rfl, rfl⟩⟩).trans hr2)
        have hrem' : S.card - (insert e F).card = m := by
          rw [Finset.card_insert_of_notMem heF]
          have := Finset.card_le_card hFS
          omega
        exact ih (insert e F) hF'_sub hF'_for hrem'
      · push Not at hred
        refine ⟨F, hFS, hF, fun x y => ⟨mReach_mono hFS, fun hr => ?_⟩⟩
        induction hr with
        | refl => exact mReach_refl _ _ _
        | @tail a b _ hstep ihh =>
          rcases hstep with ⟨e, heS, hdir⟩
          by_cases heF : e ∈ F
          · exact ihh.tail ⟨e, heF, hdir⟩
          · have hconn := hred e (Finset.mem_sdiff.mpr ⟨heS, heF⟩)
            rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ihh.trans hconn
            · exact ihh.trans (mReach_symm hconn)
  exact haux S.card ∅ (Finset.empty_subset _) (fun _ h => (Finset.notMem_empty _ h).elim) (by simp)

/-- **DeVos–Nurse Observation 1 (General Contraction Extension):**
Every `A`-flow on `contract G S` extends to an `A`-flow on `G` (for any additive abelian group
`A`). -/
theorem exists_flow_extending_contract (G : FiniteMultigraph V E) {A : Type*} [AddCommGroup A]
    (S : Finset E) (f' : {e : E // e ∉ S} → A) (hf' : IsMAFlow (contract G S) f') :
    ∃ f : E → A, IsMAFlow G f ∧ ∀ (e : E) (h : e ∉ S), f e = f' ⟨e, h⟩ := by
  obtain ⟨F, hFS, hF_for, hreach_eq⟩ := exists_spanning_forest_of_subset G S
  let f₀ : E → A := fun e => if h : e ∉ S then f' ⟨e, h⟩ else 0
  have hcomp_eq : ∀ x : V, mComp G F x = mComp G S x := fun x => by
    ext y; simp only [mem_mComp, hreach_eq]
  have hsum0 : ∀ C ∈ mComps G F, ∑ x ∈ C, (-mDivA G f₀ x) = 0 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x₀, _, rfl⟩
    rw [hcomp_eq x₀, Finset.sum_neg_distrib,
      ← mDivA_contract_eq_sum S f' ⟨mComp G S x₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
      hf' _, neg_zero]
  obtain ⟨g, hg_out, hg_div⟩ := exists_flow_on_forest G F.card F (fun x => -mDivA G f₀ x)
    rfl hF_for hsum0
  refine ⟨fun e => f₀ e + g e, fun x => ?_, fun e he => ?_⟩
  · rw [mDivA_add, hg_div x, add_neg_cancel]
  · have hnotF : e ∉ F := fun h => he (hFS h)
    simp [f₀, he, hg_out e hnotF]

/-- **DeVos–Nurse Observation 2 (`ZMod 3` Nonzero Extension on `≥ 2` Parallel Edges):**
For any finite set `S` with `|S| ≥ 2` and any target `d : ZMod 3`, there exists `h : E → ZMod 3`
supported on `S`, strictly nonzero on `S`, and summing to `d` over `S`. -/
private lemma exists_nz_zmod3_sum {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (S : Finset α) (d : ZMod 3),
      S.card = m → 2 ≤ m →
      ∃ h : α → ZMod 3, (∀ x ∈ S, h x ≠ 0) ∧ (∑ x ∈ S, h x = d) := by
  intro m
  induction m with
  | zero => intro _ _ _ h2; omega
  | succ m ih =>
    intro S d hcard h2
    by_cases hm1 : m = 1
    · subst hm1
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      have h2_ne_0 : (2 : ZMod 3) ≠ 0 := by
        intro h0; have hv := congrArg ZMod.val h0; change (2 : ℕ) % 3 = 0 at hv; omega
      fin_cases d
      · refine ⟨fun x => if x = e₁ then 1 else 2, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | h
          · simp only [↓reduceIte]; exact one_ne_zero
          · rw [Finset.mem_singleton.mp h]; simp only [hne.symm, ↓reduceIte]; exact h2_ne_0
        · rw [Finset.sum_pair hne]; simp only [↓reduceIte, hne.symm]
          change ((1 + 2 : ℕ) : ZMod 3) = 0; exact ZMod.natCast_self 3
      · refine ⟨fun _ => 2, fun _ _ => h2_ne_0, ?_⟩
        rw [Finset.sum_pair hne]
        change ((2 + 2 : ℕ) : ZMod 3) = ((1 : ℕ) : ZMod 3)
        rw [show (2 + 2 : ℕ) = 3 + 1 from rfl, Nat.cast_add, ZMod.natCast_self, zero_add]
      · refine ⟨fun _ => 1, fun _ _ => one_ne_zero, ?_⟩
        rw [Finset.sum_pair hne]
        change ((1 + 1 : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3); rfl
    · obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      have hcard' : (S.erase e₀).card = m := by rw [Finset.card_erase_of_mem he₀, hcard]; omega
      obtain ⟨h', h'_nz, h'_sum⟩ := ih (S.erase e₀) (d - 1) hcard' (by omega)
      refine ⟨fun x => if x = e₀ then 1 else h' x, fun x hx => ?_, ?_⟩
      · by_cases hx0 : x = e₀
        · subst hx0; simp only [↓reduceIte]; exact one_ne_zero
        · simp [hx0, h'_nz x (Finset.mem_erase.mpr ⟨hx0, hx⟩)]
      · rw [← Finset.add_sum_erase S _ he₀]
        simp only [↓reduceIte]
        have hcongr : ∑ x ∈ S.erase e₀, (if x = e₀ then (1 : ZMod 3) else h' x) =
            ∑ x ∈ S.erase e₀, h' x :=
          Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.ne_of_mem_erase hx)
        rw [hcongr, h'_sum]; ring

/-- In a `FiniteMultigraph` where every `x₁–x₂` cut has at least `2` edges (`x₁ ≠ x₂`), there
exists a `ZMod 2`-flow `h` whose support `H` is nonempty, connects `x₁` to `x₂`, and whose every
incident vertex reaches `x₁` through `H` (the union of two edge-disjoint `x₁–x₂` paths). -/
private lemma exists_z2_flow_two_paths (G : FiniteMultigraph V E) {x₁ x₂ : V} (hxne : x₁ ≠ x₂)
    (hcut : ∀ S : Finset V, x₁ ∈ S → x₂ ∉ S → 2 ≤ (cutEdges G S).card) :
    ∃ (H : Finset E) (h : E → ZMod 2),
      IsMAFlow G h ∧
      (∀ e : E, h e = if e ∈ H then 1 else 0) ∧
      (∀ e ∈ H, G.u e ≠ G.v e) ∧
      mReach G H x₁ x₂ ∧
      (∀ e ∈ H, mReach G H x₁ (G.u e) ∧ mReach G H x₁ (G.v e)) := by
  let DH : MultiDigraph V (NonLoop G × Bool) :=
    { src := fun a => if a.2 then G.u a.1.1 else G.v a.1.1
      tgt := fun a => if a.2 then G.v a.1.1 else G.u a.1.1
      loopless := fun a h => by
        cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
        · exact a.1.2 h.symm
        · exact a.1.2 h }
  let cap : NonLoop G × Bool → ℕ := fun _ => 1
  obtain ⟨g, S₀, hg, hx₁S₀, hx₂S₀, hmfmc⟩ :=
    DATG.Core.DirectedConnectivity.maxFlow_minCut_integral DH cap hxne
  have hcut_eq : cutCap DH cap S₀ = (cutEdges G S₀).card := by
    rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one]
    refine Finset.card_bij (fun a _ => a.1.1)
      (fun a ha => by
        rcases mem_outArcs.mp ha with ⟨h1, h2⟩
        cases hb : a.2 <;> simp only [DH, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · exact mem_cutEdges.mpr (Or.inr ⟨h2, h1⟩)
        · exact mem_cutEdges.mpr (Or.inl ⟨h1, h2⟩))
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have hsub : a₁.1 = a₂.1 := Subtype.ext heq
        rcases mem_outArcs.mp ha₁ with ⟨h1s, h1t⟩
        rcases mem_outArcs.mp ha₂ with ⟨h2s, h2t⟩
        cases hb₁ : a₁.2 <;> cases hb₂ : a₂.2 <;>
          simp only [DH, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h1s h1t h2s h2t
        · exact Prod.ext hsub (hb₁.trans hb₂.symm)
        · rw [heq] at h1s h1t; exact (h2t h1s).elim
        · rw [heq] at h1s h1t; exact (h2t h1s).elim
        · exact Prod.ext hsub (hb₁.trans hb₂.symm))
      (fun e he => by
        have hnl : G.u e ≠ G.v e := fun hl => by
          rcases mem_cutEdges.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 (hl ▸ h1); exact h1 (hl.symm ▸ h2)]
        rcases mem_cutEdges.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact ⟨(⟨e, hnl⟩, true), mem_outArcs.mpr ⟨by simp [DH, hu], by simp [DH, hv]⟩, rfl⟩
        · exact ⟨(⟨e, hnl⟩, false), mem_outArcs.mpr ⟨by simp [DH, hv], by simp [DH, hu]⟩, rfl⟩)
  -- Cancel opposite flow units on each undirected edge so every undirected edge carries at most 1 unit.
  let g' : NonLoop G × Bool → ℕ := fun a => g a - min (g (a.1, true)) (g (a.1, false))
  have hdiv_g' : ∀ v : V, CutFlow.div DH (fun a => (g' a : ℤ)) v =
      CutFlow.div DH (fun a => (g a : ℤ)) v := by
    intro v
    have hdiff : ∀ e : NonLoop G,
        (g' (e, true) : ℤ) - (g' (e, false) : ℤ) = (g (e, true) : ℤ) - (g (e, false) : ℤ) := by
      intro e; dsimp only [g']; omega
    have hpair : ∀ (f : NonLoop G × Bool → ℤ),
        CutFlow.div DH f v =
          ∑ e : NonLoop G,
            ((if G.u e.1 = v then (1 : ℤ) else 0) - (if G.v e.1 = v then (1 : ℤ) else 0)) *
            (f (e, true) - f (e, false)) := by
      intro f
      unfold CutFlow.div
      have hf_out : ∑ a ∈ outArcs DH {v}, f a =
          ∑ e : NonLoop G,
            ((if G.u e.1 = v then f (e, true) else 0) +
             (if G.v e.1 = v then f (e, false) else 0)) := by
        unfold outArcs
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_bool]
        have h1 : G.u e.1 = v → G.v e.1 ≠ v := fun hu hv => e.2 (hu.trans hv.symm)
        by_cases hu : G.u e.1 = v
        · simp [DH, hu, h1 hu]
        · by_cases hv : G.v e.1 = v
          · simp [DH, hu, hv]
          · simp [DH, hu, hv]
      have hf_in : ∑ a ∈ inArcs DH {v}, f a =
          ∑ e : NonLoop G,
            ((if G.v e.1 = v then f (e, true) else 0) +
             (if G.u e.1 = v then f (e, false) else 0)) := by
        unfold inArcs
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_bool]
        have h1 : G.u e.1 = v → G.v e.1 ≠ v := fun hu hv => e.2 (hu.trans hv.symm)
        by_cases hu : G.u e.1 = v
        · simp [DH, hu, h1 hu]
        · by_cases hv : G.v e.1 = v
          · simp [DH, hu, hv]
          · simp [DH, hu, hv]
      rw [hf_out, hf_in, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hu : G.u e.1 = v <;> by_cases hv : G.v e.1 = v <;> simp [hu, hv]
    rw [hpair, hpair]
    exact Finset.sum_congr rfl fun e _ => by rw [hdiff e]
  have hg' : DATG.Core.DirectedConnectivity.IsSTFlow DH cap x₁ x₂ g' :=
    ⟨fun a => le_trans (Nat.sub_le _ _) (hg.1 a),
     fun v h1 h2 => by rw [hdiv_g' v]; exact hg.2 v h1 h2⟩
  have hval' : (2 : ℤ) ≤ DATG.Core.DirectedConnectivity.flowVal DH x₁ g' := by
    have hfv : DATG.Core.DirectedConnectivity.flowVal DH x₁ g' =
        DATG.Core.DirectedConnectivity.flowVal DH x₁ g := hdiv_g' x₁
    rw [hfv, hmfmc, hcut_eq]
    exact Int.ofNat_le.mpr (hcut S₀ hx₁S₀ hx₂S₀)
  obtain ⟨P, hP_simple, hP_cap⟩ :=
    DATG.Core.DirectedConnectivity.integral_flow_path_decomp DH cap 2 g' hg' hval'
  have hcap_single : ∀ (i : Fin 2) (a : NonLoop G × Bool), a ∈ P i → 1 ≤ g' a := by
    intro i a ha
    have hsum : (if a ∈ P 0 then 1 else 0) + (if a ∈ P 1 then 1 else 0) ≤ g' a := by
      have h0 := hP_cap a
      rw [Fin.sum_univ_two] at h0
      refine le_trans ?_ h0
      refine add_le_add (by by_cases h : a ∈ P 0 <;> simp [h]) (by by_cases h : a ∈ P 1 <;> simp [h])
    have hpos : 1 ≤ if a ∈ P i then 1 else 0 := by simp [ha]
    have hle : (if a ∈ P i then 1 else 0) ≤
        (if a ∈ P 0 then 1 else 0) + (if a ∈ P 1 then 1 else 0) := by
      fin_cases i
      · exact Nat.le_add_right _ _
      · exact Nat.le_add_left _ _
    exact le_trans hpos (le_trans hle hsum)
  have hdisj_edge : ∀ (i j : Fin 2), i ≠ j →
      ∀ a ∈ P i, ∀ b ∈ P j, a.1 ≠ b.1 := by
    intro i j hij a ha b hb heq
    have hle1 : g' a ≤ 1 := hg'.1 a
    have hga : 1 ≤ g' a := hcap_single i a ha
    have hgb : 1 ≤ g' b := hcap_single j b hb
    by_cases hdir : a.2 = b.2
    · have hab : a = b := Prod.ext heq hdir
      rw [hab] at ha
      have hpair := hP_cap b
      rw [Fin.sum_univ_two] at hpair
      have h0 : b ∈ P 0 := by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact ha | exact hb
      have h1 : b ∈ P 1 := by fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact ha | exact hb
      simp only [h0, h1, ↓reduceIte] at hpair
      rw [hab] at hle1; omega
    · cases h1 : a.2 <;> cases h2 : b.2
      · exact hdir (h1.trans h2.symm)
      · have hgt : 1 ≤ g' (a.1, false) := by rw [← h1]; exact hga
        have hgf : 1 ≤ g' (a.1, true) := by rw [heq, ← h2]; exact hgb
        dsimp only [g'] at hgt hgf; omega
      · have hgt : 1 ≤ g' (a.1, true) := by rw [← h1]; exact hga
        have hgf : 1 ≤ g' (a.1, false) := by rw [heq, ← h2]; exact hgb
        dsimp only [g'] at hgt hgf; omega
      · exact hdir (h1.trans h2.symm)
  have hnodup_edge : ∀ i : Fin 2, ∀ a ∈ P i, ∀ b ∈ P i, a.1 = b.1 → a = b := by
    intro i a ha b hb heq
    by_cases hdir : a.2 = b.2
    · exact Prod.ext heq hdir
    · exfalso
      have hga : 1 ≤ g' a := hcap_single i a ha
      have hgb : 1 ≤ g' b := hcap_single i b hb
      cases h1 : a.2 <;> cases h2 : b.2
      · exact hdir (h1.trans h2.symm)
      · have ha' : 1 ≤ g' (a.1, false) := by rw [← h1]; exact hga
        have hb' : 1 ≤ g' (a.1, true) := by rw [heq, ← h2]; exact hgb
        dsimp only [g'] at ha' hb'; omega
      · have ha' : 1 ≤ g' (a.1, true) := by rw [← h1]; exact hga
        have hb' : 1 ≤ g' (a.1, false) := by rw [heq, ← h2]; exact hgb
        dsimp only [g'] at ha' hb'; omega
      · exact hdir (h1.trans h2.symm)
  let H₀ : Finset E := (P 0).toFinset.image (fun a => a.1.1)
  let H₁ : Finset E := (P 1).toFinset.image (fun a => a.1.1)
  let H : Finset E := H₀ ∪ H₁
  have hH_disj : Disjoint H₀ H₁ := by
    rw [Finset.disjoint_left]
    intro e h0 h1
    rcases Finset.mem_image.mp h0 with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨b, hb, hab⟩
    exact hdisj_edge 0 1 (Fin.zero_ne_one) a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
      (Subtype.ext hab.symm)
  have hp_flow : ∀ i : Fin 2, ∀ v : V,
      mDivA G (fun e => if e ∈ (P i).toFinset.image (fun a => a.1.1) then (1 : ZMod 2) else 0) v =
        ((if x₁ = v then (1 : ZMod 2) else 0) - (if x₂ = v then (1 : ZMod 2) else 0)) := by
    intro i v
    have hdiv := DATG.Core.DirectedConnectivity.div_indicator_arcWalk
      (hP_simple i).1 (DATG.Core.DirectedConnectivity.isSimpleArcPath_nodup (hP_simple i)) v
    have hcast := congrArg (Int.castAddHom (ZMod 2)) hdiv
    have hdiv_eq :
        Int.castAddHom (ZMod 2) (CutFlow.div DH (fun a => if a ∈ P i then (1 : ℤ) else 0) v) =
        mDivA G (fun e => if e ∈ (P i).toFinset.image (fun a => a.1.1) then (1 : ZMod 2) else 0) v := by
      unfold CutFlow.div mDivA
      simp only [map_sub, map_sum, Int.coe_castAddHom]
      have hneg_eq : ∀ z : ZMod 2, -z = z := fun z => by
        fin_cases z
        · exact neg_zero
        · exact neg_eq_iff_add_eq_zero.mpr (ZMod.natCast_self 2)
      rw [show (∑ a ∈ outArcs DH {v}, (Int.cast (if a ∈ P i then (1 : ℤ) else 0) : ZMod 2)) =
            ∑ a ∈ (outArcs DH {v}).filter (· ∈ P i), (1 : ZMod 2) by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp]
      rw [show (∑ a ∈ inArcs DH {v}, (Int.cast (if a ∈ P i then (1 : ℤ) else 0) : ZMod 2)) =
            ∑ a ∈ (inArcs DH {v}).filter (· ∈ P i), (1 : ZMod 2) by
              rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp]
      rw [sub_eq_add_neg, hneg_eq, ← Finset.sum_union (Finset.disjoint_left.mpr fun a ha1 ha2 =>
        (mem_inArcs.mp (Finset.mem_filter.mp ha2).1).1 (mem_outArcs.mp (Finset.mem_filter.mp ha1).1).1)]
      -- Now match each undirected edge `e` incident to `v` with the unique arc `a ∈ P i` over `e`!
      rw [sub_eq_add_neg, hneg_eq]
      let Ei := (P i).toFinset.image (fun a => a.1.1)
      have hbij :
          ∑ a ∈ (outArcs DH {v}).filter (· ∈ P i) ∪ (inArcs DH {v}).filter (· ∈ P i), (1 : ZMod 2) =
          ∑ e ∈ (Finset.univ.filter fun e => G.u e = v ∧ e ∈ Ei), (1 : ZMod 2) +
          ∑ e ∈ (Finset.univ.filter fun e => G.v e = v ∧ e ∈ Ei), (1 : ZMod 2) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun e _ h1 h2 => by
          rcases Finset.mem_image.mp h1.2 with ⟨a, _, ha⟩
          exact a.1.2 (ha.symm ▸ h1.1.trans (ha ▸ h2.1.symm)))]
        refine Finset.sum_bij (fun a _ => a.1.1)
          (fun a ha => by
            have hmem : a.1.1 ∈ Ei := Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr
              (by rcases Finset.mem_union.mp ha with h | h <;> exact (Finset.mem_filter.mp h).2), rfl⟩
            rcases Finset.mem_union.mp ha with h | h
            · have hs := (mem_outArcs.mp (Finset.mem_filter.mp h).1).1
              simp only [DH, Finset.mem_singleton] at hs
              cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hs
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hmem⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hmem⟩)
            · have ht := (mem_inArcs.mp (Finset.mem_filter.mp h).1).2
              simp only [DH, Finset.mem_singleton] at ht
              cases hb : a.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at ht
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hmem⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hmem⟩))
          (fun a₁ ha₁ a₂ ha₂ heq => by
            have hm1 : a₁ ∈ P i := by rcases Finset.mem_union.mp ha₁ with h | h <;> exact (Finset.mem_filter.mp h).2
            have hm2 : a₂ ∈ P i := by rcases Finset.mem_union.mp ha₂ with h | h <;> exact (Finset.mem_filter.mp h).2
            exact hnodup_edge i a₁ hm1 a₂ hm2 (Subtype.ext heq))
          (fun e he => by
            have hmem : e ∈ Ei := by rcases Finset.mem_union.mp he with h | h <;> exact (Finset.mem_filter.mp h).2.2
            rcases Finset.mem_image.mp hmem with ⟨a, ha, hae⟩
            have haP : a ∈ P i := List.mem_toFinset.mp ha
            refine ⟨a, ?_, hae⟩
            rcases Finset.mem_union.mp he with h | h
            · have hu : G.u e = v := (Finset.mem_filter.mp h).2.1
              cases hb : a.2
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_inArcs.mpr
                  ⟨by simp [DH, hb]; exact fun hv => a.1.2 (by rw [hae, hu, ← hv, hae]),
                   by simp [DH, hb, hae, hu]⟩, haP⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_outArcs.mpr
                  ⟨by simp [DH, hb, hae, hu],
                   by simp [DH, hb]; exact fun hv => a.1.2 (by rw [hae, hu, ← hv, hae])⟩, haP⟩)
            · have hv : G.v e = v := (Finset.mem_filter.mp h).2.1
              cases hb : a.2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_outArcs.mpr
                  ⟨by simp [DH, hb, hae, hv],
                   by simp [DH, hb]; exact fun hu => a.1.2 (by rw [hu, ← hv, hae])⟩, haP⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_inArcs.mpr
                  ⟨by simp [DH, hb]; exact fun hu => a.1.2 (by rw [hu, ← hv, hae]),
                   by simp [DH, hb, hae, hv]⟩, haP⟩))
          (fun _ _ => rfl)
      have hsum_u : ∑ e ∈ Finset.univ.filter (fun e => G.u e = v), (if e ∈ Ei then (1 : ZMod 2) else 0) =
          ∑ e ∈ Finset.univ.filter (fun e => G.u e = v ∧ e ∈ Ei), (1 : ZMod 2) := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      have hsum_v : ∑ e ∈ Finset.univ.filter (fun e => G.v e = v), (if e ∈ Ei then (1 : ZMod 2) else 0) =
          ∑ e ∈ Finset.univ.filter (fun e => G.v e = v ∧ e ∈ Ei), (1 : ZMod 2) := by
        rw [← Finset.sum_filter, Finset.filter_filter]
      rw [hsum_u, hsum_v]
      exact hbij
    rw [← hdiv_eq]
    have hcast' : Int.castAddHom (ZMod 2) (CutFlow.div DH (fun a => if a ∈ P i then (1 : ℤ) else 0) v) =
        Int.castAddHom (ZMod 2) ((if x₁ = v then (1 : ℤ) else 0) - if x₂ = v then (1 : ℤ) else 0) := by
      rw [← hcast]; congr 1
      unfold CutFlow.div
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => by by_cases h : a ∈ P i <;> simp [h]
    refine hcast'.trans ?_
    simp only [Int.coe_castAddHom]
    by_cases h1 : x₁ = v <;> by_cases h2 : x₂ = v <;> simp [h1, h2]
  have hflow_h : IsMAFlow G (fun e => if e ∈ H then (1 : ZMod 2) else 0) := by
    intro v
    have hsplit : (fun e => if e ∈ H then (1 : ZMod 2) else 0) =
        fun e => (if e ∈ H₀ then (1 : ZMod 2) else 0) + (if e ∈ H₁ then (1 : ZMod 2) else 0) := by
      funext e
      by_cases h0 : e ∈ H₀
      · have h1 : e ∉ H₁ := Finset.disjoint_left.mp hH_disj h0
        simp [H, h0, h1]
      · by_cases h1 : e ∈ H₁ <;> simp [H, h0, h1]
    rw [hsplit, mDivA_add, hp_flow 0 v, hp_flow 1 v]
    have hz2 : ∀ z : ZMod 2, z + z = 0 := fun z => by
      fin_cases z
      · exact add_zero 0
      · exact ZMod.natCast_self 2
    exact hz2 _
  have hwalk_reach : ∀ {i : Fin 2} {s t : V} {pa : List (NonLoop G × Bool)},
      DATG.Core.DirectedConnectivity.IsArcWalk DH s t pa →
      (∀ a ∈ pa, a ∈ P i) →
      mReach G H s t ∧ ∀ a ∈ pa, mReach G H s (DH.src a) ∧ mReach G H s (DH.tgt a) := by
    intro i s t pa hw hsub
    induction pa generalizing s with
    | nil =>
      change s = t at hw; subst hw
      exact ⟨mReach_refl _ _ _, fun _ h => (List.not_mem_nil h).elim⟩
    | cons a rest ih =>
      obtain ⟨hsrc, hrest⟩ := hw
      have haP : a ∈ P i := hsub a (List.mem_cons_self ..)
      have haH : a.1.1 ∈ H := by
        have hmem_i : a.1.1 ∈ (P i).toFinset.image (fun x => x.1.1) :=
          Finset.mem_image.mpr ⟨a, List.mem_toFinset.mpr haP, rfl⟩
        fin_cases i
        · exact Finset.mem_union_left _ hmem_i
        · exact Finset.mem_union_right _ hmem_i
      have hstep : mAdj G H s (DH.tgt a) := by
        cases hb : a.2 <;> simp only [DH, hb, Bool.false_eq_true, ↓reduceIte] at hsrc ⊢
        · exact ⟨a.1.1, haH, Or.inr ⟨rfl, hsrc⟩⟩
        · exact ⟨a.1.1, haH, Or.inl ⟨hsrc, rfl⟩⟩
      have hst_r : mReach G H s (DH.tgt a) := Relation.ReflTransGen.single hstep
      obtain ⟨hr_rest, hall_rest⟩ := ih hrest (fun b hb => hsub b (List.mem_cons_of_mem a hb))
      refine ⟨hst_r.trans hr_rest, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨hsrc.symm ▸ mReach_refl _ _ _, hst_r⟩
      · obtain ⟨h1, h2⟩ := hall_rest b hb'
        exact ⟨hst_r.trans h1, hst_r.trans h2⟩
  obtain ⟨hr0, hall0⟩ := hwalk_reach (i := 0) (hP_simple 0).1 (fun _ h => h)
  obtain ⟨_, hall1⟩ := hwalk_reach (i := 1) (hP_simple 1).1 (fun _ h => h)
  refine ⟨H, fun e => if e ∈ H then 1 else 0, hflow_h, fun _ => rfl, ?_, hr0, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h <;>
      rcases Finset.mem_image.mp h with ⟨a, _, rfl⟩ <;> exact a.1.2
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := hall0 a (List.mem_toFinset.mp ha)
      cases hb : a.2 <;> simp only [DH, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩
    · rcases Finset.mem_image.mp h with ⟨a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := hall1 a (List.mem_toFinset.mp ha)
      cases hb : a.2 <;> simp only [DH, hb, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩

/-- **DeVos–Nurse Theorem (2025, `arXiv:2307.04768v1`, Theorem 2) — Seymour's 6-Flow Theorem:**
For every finite `2`-edge-connected multigraph `G` (parallel edges and self-loops allowed) and
every vertex `u : V`, there exist a `ZMod 2`-flow `f₂` and a `ZMod 3`-flow `f₃` such that
`(f₂, f₃)` is nowhere-zero (`∀ e, f₂ e ≠ 0 ∨ f₃ e ≠ 0`) and `f₂` vanishes on every edge incident
to `u`. -/
theorem devos_nurse_nowhere_zero_z2_z3_flow :
    ∀ (n : ℕ) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : FiniteMultigraph V E),
      Fintype.card V = n → IsTwoEdgeConnected G → ∀ u : V,
      ∃ (f₂ : E → ZMod 2) (f₃ : E → ZMod 3),
        IsMAFlow G f₂ ∧ IsMAFlow G f₃ ∧
        (∀ e : E, f₂ e ≠ 0 ∨ f₃ e ≠ 0) ∧
        (∀ e : E, G.u e = u ∨ G.v e = u → f₂ e = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E _ _ _ _ G hn h2 u
    by_cases h1 : n ≤ 1
    · -- Base case `|V| ≤ 1`: every edge is a self-loop at `u`.
      have huniq : ∀ x : V, x = u := fun x =>
        (Fintype.card_le_one_iff.mp (by omega : Fintype.card V ≤ 1)) x u
      refine ⟨fun _ => 0, fun _ => 1, fun x => mDivA_zero G x, fun x => ?_,
        fun _ => Or.inr one_ne_zero, fun _ _ => rfl⟩
      unfold mDivA
      have hfu : Finset.univ.filter (fun e : E => G.u e = x) = Finset.univ := by
        ext e; simp [(huniq (G.u e)).trans (huniq x).symm]
      have hfv : Finset.univ.filter (fun e : E => G.v e = x) = Finset.univ := by
        ext e; simp [(huniq (G.v e)).trans (huniq x).symm]
      rw [hfu, hfv, sub_self]
    · -- Inductive step `|V| ≥ 2`.
      let Vu : Finset V := Finset.univ.erase u
      have hVu_ne : Vu.Nonempty := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega)
      let Gsub : FiniteMultigraph {x : V // x ∈ Vu} {e : E // G.u e ∈ Vu ∧ G.v e ∈ Vu} :=
        restrictVerts G Vu
      by_cases hbridge : ∃ A : Finset {x : V // x ∈ Vu}, (cutEdges Gsub A).card = 1
      · -- Case 1: `G - u` has a 1-edge-cut `{e₀}` separating `V₁` and `V₂`.
        obtain ⟨A₁, hA₁_card⟩ := hbridge
        obtain ⟨e₀', he₀'_eq⟩ := Finset.card_eq_one.mp hA₁_card
        let e₀ : E := e₀'.1
        let V₁ : Finset V := A₁.image Subtype.val
        let V₂ : Finset V := Vu \ V₁
        have hV₁_sub : V₁ ⊆ Vu := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩; exact y.2
        have hV₁_ne : V₁.Nonempty := by
          have hmem : e₀' ∈ cutEdges Gsub A₁ := he₀'_eq ▸ Finset.mem_singleton_self _
          rcases mem_cutEdges.mp hmem with ⟨hu, _⟩ | ⟨_, hv⟩
          · exact ⟨G.u e₀, Finset.mem_image_of_mem _ hu⟩
          · exact ⟨G.v e₀, Finset.mem_image_of_mem _ hv⟩
        have hV₂_ne : V₂.Nonempty := by
          have hmem : e₀' ∈ cutEdges Gsub A₁ := he₀'_eq ▸ Finset.mem_singleton_self _
          rcases mem_cutEdges.mp hmem with ⟨_, hv⟩ | ⟨hu, _⟩
          · refine ⟨G.v e₀, Finset.mem_sdiff.mpr ⟨e₀'.2.2, fun h => ?_⟩⟩
            rcases Finset.mem_image.mp h with ⟨y, hy, hye⟩
            exact hv (by convert hy using 1; exact Subtype.ext hye.symm)
          · refine ⟨G.u e₀, Finset.mem_sdiff.mpr ⟨e₀'.2.1, fun h => ?_⟩⟩
            rcases Finset.mem_image.mp h with ⟨y, hy, hye⟩
            exact hu (by convert hy using 1; exact Subtype.ext hye.symm)
        have hV₁₂_disj : Disjoint V₁ V₂ := disjoint_sdiff_self_right
        have hV₁₂_un : V₁ ∪ V₂ = Vu := Finset.union_sdiff_of_subset hV₁_sub
        have hu_n1 : u ∉ V₁ := fun h => (Finset.mem_erase.mp (hV₁_sub h)).1 rfl
        have hu_n2 : u ∉ V₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hV_cases : ∀ x : V, x = u ∨ x ∈ V₁ ∨ x ∈ V₂ := fun x => by
          by_cases hxu : x = u
          · exact Or.inl hxu
          · have hxVu : x ∈ Vu := Finset.mem_erase.mpr ⟨hxu, Finset.mem_univ _⟩
            rw [← hV₁₂_un] at hxVu
            exact Or.inr (Finset.mem_union.mp hxVu)
        have he₀_ends : (G.u e₀ ∈ V₁ ∧ G.v e₀ ∈ V₂) ∨ (G.u e₀ ∈ V₂ ∧ G.v e₀ ∈ V₁) := by
          have hmem : e₀' ∈ cutEdges Gsub A₁ := he₀'_eq ▸ Finset.mem_singleton_self _
          rcases mem_cutEdges.mp hmem with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · left
            refine ⟨Finset.mem_image_of_mem _ hu, Finset.mem_sdiff.mpr ⟨e₀'.2.2, fun h => ?_⟩⟩
            rcases Finset.mem_image.mp h with ⟨y, hy, hye⟩
            exact hv (by convert hy using 1; exact Subtype.ext hye.symm)
          · right
            refine ⟨Finset.mem_sdiff.mpr ⟨e₀'.2.1, fun h => ?_⟩, Finset.mem_image_of_mem _ hv⟩
            rcases Finset.mem_image.mp h with ⟨y, hy, hye⟩
            exact hu (by convert hy using 1; exact Subtype.ext hye.symm)
        have huniq_cross : ∀ e : E,
            ((G.u e ∈ V₁ ∧ G.v e ∈ V₂) ∨ (G.u e ∈ V₂ ∧ G.v e ∈ V₁)) → e = e₀ := by
          intro e hcr
          have he_in : G.u e ∈ Vu ∧ G.v e ∈ Vu := by
            rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨hV₁_sub h1, (Finset.mem_sdiff.mp h2).1⟩
            · exact ⟨(Finset.mem_sdiff.mp h1).1, hV₁_sub h2⟩
          have he_cut : (⟨e, he_in⟩ : {e : E // G.u e ∈ Vu ∧ G.v e ∈ Vu}) ∈ cutEdges Gsub A₁ := by
            rw [mem_cutEdges]
            rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              rcases Finset.mem_image.mp h1 with ⟨y, hy, hye⟩
              refine ⟨by convert hy using 1; exact Subtype.ext hye.symm, fun hv => ?_⟩
              exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_image_of_mem _ hv)
            · right
              rcases Finset.mem_image.mp h2 with ⟨y, hy, hye⟩
              refine ⟨fun hu => (Finset.mem_sdiff.mp h1).2 (Finset.mem_image_of_mem _ hu),
                by convert hy using 1; exact Subtype.ext hye.symm⟩
          have : (⟨e, he_in⟩ : {e : E // G.u e ∈ Vu ∧ G.v e ∈ Vu}) = e₀' :=
            Finset.mem_singleton.mp (he₀'_eq ▸ he_cut)
          exact congrArg Subtype.val this
        let E₁ : Finset E := Finset.univ.filter fun e => e ≠ e₀ ∧ (G.u e ∈ V₁ ∨ G.v e ∈ V₁)
        let E₂ : Finset E := Finset.univ.filter fun e => e ≠ e₀ ∧ (G.u e ∈ V₂ ∨ G.v e ∈ V₂)
        have hE₁₂_disj : Disjoint E₁ E₂ := by
          rw [Finset.disjoint_left]
          intro e h1 h2
          rcases (Finset.mem_filter.mp h1).2 with ⟨hne, hu1 | hv1⟩ <;>
            rcases (Finset.mem_filter.mp h2).2 with ⟨_, hu2 | hv2⟩
          · exact Finset.disjoint_left.mp hV₁₂_disj hu1 hu2
          · exact hne (huniq_cross e (Or.inl ⟨hu1, hv2⟩))
          · exact hne (huniq_cross e (Or.inr ⟨hu2, hv1⟩))
          · exact Finset.disjoint_left.mp hV₁₂_disj hv1 hv2
        have he₀_nE₁ : e₀ ∉ E₁ := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have he₀_nE₂ : e₀ ∉ E₂ := fun h => (Finset.mem_filter.mp h).2.1 rfl
        have hE₁_ends : ∀ e ∈ E₁, G.u e ∈ insert u V₁ ∧ G.v e ∈ insert u V₁ := by
          intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨hne, hu1 | hv1⟩
          · refine ⟨Finset.mem_insert_of_mem hu1, ?_⟩
            rcases hV_cases (G.v e) with rfl | h1 | h2
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem h1
            · exact (hne (huniq_cross e (Or.inl ⟨hu1, h2⟩))).elim
          · refine ⟨?_, Finset.mem_insert_of_mem hv1⟩
            rcases hV_cases (G.u e) with rfl | h1 | h2
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem h1
            · exact (hne (huniq_cross e (Or.inr ⟨h2, hv1⟩))).elim
        have hE₂_ends : ∀ e ∈ E₂, G.u e ∈ insert u V₂ ∧ G.v e ∈ insert u V₂ := by
          intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨hne, hu2 | hv2⟩
          · refine ⟨Finset.mem_insert_of_mem hu2, ?_⟩
            rcases hV_cases (G.v e) with rfl | h1 | h2
            · exact Finset.mem_insert_self _ _
            · exact (hne (huniq_cross e (Or.inr ⟨hu2, h1⟩))).elim
            · exact Finset.mem_insert_of_mem h2
          · refine ⟨?_, Finset.mem_insert_of_mem hv2⟩
            rcases hV_cases (G.u e) with rfl | h1 | h2
            · exact Finset.mem_insert_self _ _
            · exact (hne (huniq_cross e (Or.inl ⟨h1, hv2⟩))).elim
            · exact Finset.mem_insert_of_mem h2
        -- Each `Eᵢ` contains a non-loop edge between `Vᵢ` and `u`, so `G / Eᵢ` is strictly smaller.
        have hex_e₁ : ∃ e₁ ∈ E₁, G.u e₁ ≠ G.v e₁ := by
          have hge2 := h2 V₁ hV₁_ne (fun hU => hu_n1 (hU ▸ Finset.mem_univ u))
          have hlt : ({e₀} : Finset E).card < (cutEdges G V₁).card := by simp; omega
          obtain ⟨e₁, he₁_cut, he₁_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          rw [Finset.mem_singleton] at he₁_ne
          rcases mem_cutEdges.mp he₁_cut with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
          · exact ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_ne, Or.inl hu1⟩,
              fun hl => hv1 (hl ▸ hu1)⟩
          · exact ⟨e₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁_ne, Or.inr hv1⟩,
              fun hl => hu1 (hl.symm ▸ hv1)⟩
        have hex_e₂ : ∃ e₂ ∈ E₂, G.u e₂ ≠ G.v e₂ := by
          have hge2 := h2 V₂ hV₂_ne (fun hU => hu_n2 (hU ▸ Finset.mem_univ u))
          have hlt : ({e₀} : Finset E).card < (cutEdges G V₂).card := by simp; omega
          obtain ⟨e₂, he₂_cut, he₂_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          rw [Finset.mem_singleton] at he₂_ne
          rcases mem_cutEdges.mp he₂_cut with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
          · exact ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂_ne, Or.inl hu2⟩,
              fun hl => hv2 (hl ▸ hu2)⟩
          · exact ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂_ne, Or.inr hv2⟩,
              fun hl => hu2 (hl.symm ▸ hv2)⟩
        obtain ⟨e₁, he₁, hnl₁⟩ := hex_e₁
        obtain ⟨e₂, he₂, hnl₂⟩ := hex_e₂
        let G₁ := contract G E₁
        let G₂ := contract G E₂
        have hlt₁ : Fintype.card {C : Finset V // C ∈ mComps G E₁} < n := by
          rw [← hn]; exact card_mComps_lt_of_nonloop he₁ hnl₁
        have hlt₂ : Fintype.card {C : Finset V // C ∈ mComps G E₂} < n := by
          rw [← hn]; exact card_mComps_lt_of_nonloop he₂ hnl₂
        let u₁ : {C : Finset V // C ∈ mComps G E₁} :=
          ⟨mComp G E₁ u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        let u₂ : {C : Finset V // C ∈ mComps G E₂} :=
          ⟨mComp G E₂ u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        obtain ⟨f₂₁, f₃₁_raw, hf₂₁_flow, hf₃₁_raw_flow, hnz₁_raw, hzero₁⟩ :=
          ih _ hlt₁ G₁ rfl (isTwoEdgeConnected_contract h2 E₁) u₁
        obtain ⟨f₂₂, f₃₂, hf₂₂_flow, hf₃₂_flow, hnz₂, hzero₂⟩ :=
          ih _ hlt₂ G₂ rfl (isTwoEdgeConnected_contract h2 E₂) u₂
        -- Show `e₀` is incident to `u₁` in `G₁` and to `u₂` in `G₂`.
        have hreach_u_in_E₁ : ∀ x ∈ V₁, mReach G E₁ x u := by
          intro x hx
          let C := mComp G E₁ x
          have hC_sub : C ⊆ insert u V₁ := fun y hy => by
            have hr := mem_mComp.mp hy
            induction hr with
            | refl => exact Finset.mem_insert_of_mem hx
            | @tail a b _ hstep _ =>
              rcases hstep with ⟨e, he, ⟨_, h2e⟩ | ⟨h1e, _⟩⟩
              · rw [← h2e]; exact (hE₁_ends e he).2
              · rw [← h1e]; exact (hE₁_ends e he).1
          by_contra hnr
          have hu_nC : u ∉ C := fun h => hnr (mem_mComp.mp h)
          have hC_ge2 := h2 C ⟨x, self_mem_mComp G E₁ x⟩ (fun hU => hu_nC (hU ▸ Finset.mem_univ u))
          have hsub_e₀ : cutEdges G C ⊆ {e₀} := by
            intro e he
            rw [Finset.mem_singleton]
            by_contra hne
            have hmem_V₁ : ∀ y ∈ C, y ∈ V₁ := fun y hy =>
              (Finset.mem_insert.mp (hC_sub hy)).resolve_left (fun h => hu_nC (h ▸ hy))
            rcases mem_cutEdges.mp he with ⟨huC, hvC⟩ | ⟨huC, hvC⟩
            · have heE₁ : e ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inl (hmem_V₁ _ huC)⟩
              exact hvC (mem_mComp.mpr ((mem_mComp.mp huC).tail ⟨e, heE₁, Or.inl ⟨rfl, rfl⟩⟩))
            · have heE₁ : e ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inr (hmem_V₁ _ hvC)⟩
              exact huC (mem_mComp.mpr ((mem_mComp.mp hvC).tail ⟨e, heE₁, Or.inr ⟨rfl, rfl⟩⟩))
          have hle1 : (cutEdges G C).card ≤ 1 := by
            calc (cutEdges G C).card ≤ ({e₀} : Finset E).card := Finset.card_le_card hsub_e₀
              _ = 1 := Finset.card_singleton e₀
          omega
        have hreach_u_in_E₂ : ∀ x ∈ V₂, mReach G E₂ x u := by
          intro x hx
          let C := mComp G E₂ x
          have hC_sub : C ⊆ insert u V₂ := fun y hy => by
            have hr := mem_mComp.mp hy
            induction hr with
            | refl => exact Finset.mem_insert_of_mem hx
            | @tail a b _ hstep _ =>
              rcases hstep with ⟨e, he, ⟨_, h2e⟩ | ⟨h1e, _⟩⟩
              · rw [← h2e]; exact (hE₂_ends e he).2
              · rw [← h1e]; exact (hE₂_ends e he).1
          by_contra hnr
          have hu_nC : u ∉ C := fun h => hnr (mem_mComp.mp h)
          have hC_ge2 := h2 C ⟨x, self_mem_mComp G E₂ x⟩ (fun hU => hu_nC (hU ▸ Finset.mem_univ u))
          have hsub_e₀ : cutEdges G C ⊆ {e₀} := by
            intro e he
            rw [Finset.mem_singleton]
            by_contra hne
            have hmem_V₂ : ∀ y ∈ C, y ∈ V₂ := fun y hy =>
              (Finset.mem_insert.mp (hC_sub hy)).resolve_left (fun h => hu_nC (h ▸ hy))
            rcases mem_cutEdges.mp he with ⟨huC, hvC⟩ | ⟨huC, hvC⟩
            · have heE₂ : e ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inl (hmem_V₂ _ huC)⟩
              exact hvC (mem_mComp.mpr ((mem_mComp.mp huC).tail ⟨e, heE₂, Or.inl ⟨rfl, rfl⟩⟩))
            · have heE₂ : e ∈ E₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, Or.inr (hmem_V₂ _ hvC)⟩
              exact huC (mem_mComp.mpr ((mem_mComp.mp hvC).tail ⟨e, heE₂, Or.inr ⟨rfl, rfl⟩⟩))
          have hle1 : (cutEdges G C).card ≤ 1 := by
            calc (cutEdges G C).card ≤ ({e₀} : Finset E).card := Finset.card_le_card hsub_e₀
              _ = 1 := Finset.card_singleton e₀
          omega
        have he₀_inc₁ : G₁.u ⟨e₀, he₀_nE₁⟩ = u₁ ∨ G₁.v ⟨e₀, he₀_nE₁⟩ = u₁ := by
          rcases he₀_ends with ⟨hu1, _⟩ | ⟨_, hv1⟩
          · exact Or.inl (Subtype.ext (mComp_eq_of_reach (hreach_u_in_E₁ _ hu1)))
          · exact Or.inr (Subtype.ext (mComp_eq_of_reach (hreach_u_in_E₁ _ hv1)))
        have he₀_inc₂ : G₂.u ⟨e₀, he₀_nE₂⟩ = u₂ ∨ G₂.v ⟨e₀, he₀_nE₂⟩ = u₂ := by
          rcases he₀_ends with ⟨_, hv2⟩ | ⟨hu2, _⟩
          · exact Or.inr (Subtype.ext (mComp_eq_of_reach (hreach_u_in_E₂ _ hv2)))
          · exact Or.inl (Subtype.ext (mComp_eq_of_reach (hreach_u_in_E₂ _ hu2)))
        have hf₃₁_raw_nz : f₃₁_raw ⟨e₀, he₀_nE₁⟩ ≠ 0 :=
          (hnz₁_raw ⟨e₀, he₀_nE₁⟩).resolve_left (not_not.mpr (hzero₁ ⟨e₀, he₀_nE₁⟩ he₀_inc₁))
        have hf₃₂_nz : f₃₂ ⟨e₀, he₀_nE₂⟩ ≠ 0 :=
          (hnz₂ ⟨e₀, he₀_nE₂⟩).resolve_left (not_not.mpr (hzero₂ ⟨e₀, he₀_nE₂⟩ he₀_inc₂))
        -- Align signs in `ZMod 3` so `f₃₁ e₀ = f₃₂ e₀`.
        let f₃₁ : {e : E // e ∉ E₁} → ZMod 3 :=
          if f₃₁_raw ⟨e₀, he₀_nE₁⟩ = f₃₂ ⟨e₀, he₀_nE₂⟩ then f₃₁_raw else fun e => -f₃₁_raw e
        have hf₃₁_flow : IsMAFlow G₁ f₃₁ := by
          dsimp only [f₃₁]; split_ifs
          · exact hf₃₁_raw_flow
          · exact isMAFlow_neg hf₃₁_raw_flow
        have hnz₁ : ∀ e, f₂₁ e ≠ 0 ∨ f₃₁ e ≠ 0 := fun e => by
          dsimp only [f₃₁]; split_ifs
          · exact hnz₁_raw e
          · rcases hnz₁_raw e with h | h
            · exact Or.inl h
            · exact Or.inr (neg_ne_zero.mpr h)
        have hf₃_eq : f₃₁ ⟨e₀, he₀_nE₁⟩ = f₃₂ ⟨e₀, he₀_nE₂⟩ := by
          dsimp only [f₃₁]
          split_ifs with heq
          · exact heq
          · have ha := hf₃₁_raw_nz
            have hb := hf₃₂_nz
            have hcases : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ b → -a = b := by
              intro a b ha' hb' hne'
              fin_cases a
              · exact (ha' rfl).elim
              · fin_cases b
                · exact (hb' rfl).elim
                · exact (hne' rfl).elim
                · exact neg_eq_iff_add_eq_zero.mpr (by change ((1 + 2 : ℕ) : ZMod 3) = 0; exact ZMod.natCast_self 3)
              · fin_cases b
                · exact (hb' rfl).elim
                · exact neg_eq_iff_add_eq_zero.mpr (by change ((2 + 1 : ℕ) : ZMod 3) = 0; exact ZMod.natCast_self 3)
                · exact (hne' rfl).elim
            exact hcases _ _ ha hb heq
        -- Combine flows on `G`.
        let f₂ : E → ZMod 2 := fun e =>
          if h2e : e ∈ E₂ then f₂₁ ⟨e, fun h1e => Finset.disjoint_left.mp hE₁₂_disj h1e h2e⟩
          else if h1e : e ∈ E₁ then f₂₂ ⟨e, h2e⟩
          else 0
        let f₃ : E → ZMod 3 := fun e =>
          if h2e : e ∈ E₂ then f₃₁ ⟨e, fun h1e => Finset.disjoint_left.mp hE₁₂_disj h1e h2e⟩
          else if h1e : e ∈ E₁ then f₃₂ ⟨e, h2e⟩
          else if e = e₀ then f₃₂ ⟨e₀, he₀_nE₂⟩
          else 1
        have hcomp_iso₁ : ∀ x ∈ V₂, mComp G E₁ x = {x} := fun x hx => by
          ext y; simp only [mem_mComp, Finset.mem_singleton]
          constructor
          · intro hr; induction hr with
            | refl => rfl
            | @tail a b _ hstep iha =>
              subst iha
              rcases hstep with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact ((Finset.disjoint_left.mp hV₁₂_disj
                  ((Finset.mem_insert.mp (hE₁_ends e he).1).resolve_left (fun h => hu_n2 (h ▸ h1.symm ▸ hx)))
                  (h1.symm ▸ hx))).elim
              · exact ((Finset.disjoint_left.mp hV₁₂_disj
                  ((Finset.mem_insert.mp (hE₁_ends e he).2).resolve_left (fun h => hu_n2 (h ▸ h2.symm ▸ hx)))
                  (h2.symm ▸ hx))).elim
          · rintro rfl; exact mReach_refl _ _ _
        have hcomp_iso₂ : ∀ x ∈ V₁, mComp G E₂ x = {x} := fun x hx => by
          ext y; simp only [mem_mComp, Finset.mem_singleton]
          constructor
          · intro hr; induction hr with
            | refl => rfl
            | @tail a b _ hstep iha =>
              subst iha
              rcases hstep with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact ((Finset.disjoint_left.mp hV₁₂_disj (h1.symm ▸ hx)
                  ((Finset.mem_insert.mp (hE₂_ends e he).1).resolve_left (fun h => hu_n1 (h ▸ h1.symm ▸ hx))))).elim
              · exact ((Finset.disjoint_left.mp hV₁₂_disj (h2.symm ▸ hx)
                  ((Finset.mem_insert.mp (hE₂_ends e he).2).resolve_left (fun h => hu_n1 (h ▸ h2.symm ▸ hx))))).elim
          · rintro rfl; exact mReach_refl _ _ _
        have hsum_V₁ : ∀ (A : Type) [AddCommGroup A] (g : E → A) (g₂ : {e : E // e ∉ E₂} → A),
            (∀ e, e ∈ E₁ ∨ e = e₀ → g e = if h : e ∉ E₂ then g₂ ⟨e, h⟩ else 0) →
            (∀ x ∈ V₁, mDivA G g x = mDivA G₂ g₂ ⟨mComp G E₂ x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) := by
          intro A _ g g₂ hagree x hx
          have hsum := mDivA_contract_eq_sum E₂ g₂
            ⟨mComp G E₂ x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have hsum_rhs : ∑ y ∈ mComp G E₂ x,
              mDivA G (fun e => if h : e ∉ E₂ then g₂ ⟨e, h⟩ else 0) y =
              mDivA G (fun e => if h : e ∉ E₂ then g₂ ⟨e, h⟩ else 0) x := by
            rw [hcomp_iso₂ x hx, Finset.sum_singleton]
          rw [hsum.trans hsum_rhs]
          unfold mDivA
          congr 1
          · refine Finset.sum_congr rfl fun e he => hagree e ?_
            have hux : G.u e = x := (Finset.mem_filter.mp he).2
            by_cases hee : e = e₀
            · exact Or.inr hee
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl (hux ▸ hx)⟩)
          · refine Finset.sum_congr rfl fun e he => hagree e ?_
            have hvx : G.v e = x := (Finset.mem_filter.mp he).2
            by_cases hee : e = e₀
            · exact Or.inr hee
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr (hvx ▸ hx)⟩)
        have hsum_V₂ : ∀ (A : Type) [AddCommGroup A] (g : E → A) (g₁ : {e : E // e ∉ E₁} → A),
            (∀ e, e ∈ E₂ ∨ e = e₀ → g e = if h : e ∉ E₁ then g₁ ⟨e, h⟩ else 0) →
            (∀ x ∈ V₂, mDivA G g x = mDivA G₁ g₁ ⟨mComp G E₁ x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩) := by
          intro A _ g g₁ hagree x hx
          have hsum := mDivA_contract_eq_sum E₁ g₁
            ⟨mComp G E₁ x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          have hsum_rhs : ∑ y ∈ mComp G E₁ x,
              mDivA G (fun e => if h : e ∉ E₁ then g₁ ⟨e, h⟩ else 0) y =
              mDivA G (fun e => if h : e ∉ E₁ then g₁ ⟨e, h⟩ else 0) x := by
            rw [hcomp_iso₁ x hx, Finset.sum_singleton]
          rw [hsum.trans hsum_rhs]
          unfold mDivA
          congr 1
          · refine Finset.sum_congr rfl fun e he => hagree e ?_
            have hux : G.u e = x := (Finset.mem_filter.mp he).2
            by_cases hee : e = e₀
            · exact Or.inr hee
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl (hux ▸ hx)⟩)
          · refine Finset.sum_congr rfl fun e he => hagree e ?_
            have hvx : G.v e = x := (Finset.mem_filter.mp he).2
            by_cases hee : e = e₀
            · exact Or.inr hee
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr (hvx ▸ hx)⟩)
        have hf₂_zero_u : ∀ e : E, G.u e = u ∨ G.v e = u → f₂ e = 0 := by
          intro e hinc
          dsimp only [f₂]
          split_ifs with h2e h1e
          · apply hzero₁ ⟨e, fun h => Finset.disjoint_left.mp hE₁₂_disj h h2e⟩
            rcases hinc with hu | hv
            · exact Or.inl (Subtype.ext (by change mComp G E₁ (G.u e) = mComp G E₁ u; rw [hu]))
            · exact Or.inr (Subtype.ext (by change mComp G E₁ (G.v e) = mComp G E₁ u; rw [hv]))
          · apply hzero₂ ⟨e, h2e⟩
            rcases hinc with hu | hv
            · exact Or.inl (Subtype.ext (by change mComp G E₂ (G.u e) = mComp G E₂ u; rw [hu]))
            · exact Or.inr (Subtype.ext (by change mComp G E₂ (G.v e) = mComp G E₂ u; rw [hv]))
          · rfl
        have hflow_all : ∀ (A : Type) [AddCommGroup A] (g : E → A)
            (g₁ : {e : E // e ∉ E₁} → A) (g₂ : {e : E // e ∉ E₂} → A),
            IsMAFlow G₁ g₁ → IsMAFlow G₂ g₂ →
            (∀ e, e ∈ E₂ ∨ e = e₀ → g e = if h : e ∉ E₁ then g₁ ⟨e, h⟩ else 0) →
            (∀ e, e ∈ E₁ ∨ e = e₀ → g e = if h : e ∉ E₂ then g₂ ⟨e, h⟩ else 0) →
            IsMAFlow G g := by
          intro A _ g g₁ g₂ hg₁ hg₂ hag₁ hag₂ x
          rcases hV_cases x with hxu | hx1 | hx2
          · rw [hxu]
            -- At `x = u`, add the component balances `mDivA G₁ g₁ u₁ = 0` and `mDivA G₂ g₂ u₂ = 0`.
            have hu₁_eq : mComp G E₁ u = insert u (V₁.filter fun y => mReach G E₁ u y) := by
              ext y; simp only [mem_mComp, Finset.mem_insert, Finset.mem_filter]
              constructor
              · intro hr
                have hmem : y ∈ insert u V₁ := by
                  induction hr with
                  | refl => exact Finset.mem_insert_self _ _
                  | @tail a b _ hstep _ =>
                    rcases hstep with ⟨e, he, ⟨_, h2e⟩ | ⟨h1e, _⟩⟩
                    · rw [← h2e]; exact (hE₁_ends e he).2
                    · rw [← h1e]; exact (hE₁_ends e he).1
                rcases Finset.mem_insert.mp hmem with rfl | hy1
                · exact Or.inl rfl
                · exact Or.inr ⟨hy1, hr⟩
              · rintro (rfl | ⟨_, hr⟩)
                · exact mReach_refl _ _ _
                · exact hr
            have hu₂_eq : mComp G E₂ u = insert u (V₂.filter fun y => mReach G E₂ u y) := by
              ext y; simp only [mem_mComp, Finset.mem_insert, Finset.mem_filter]
              constructor
              · intro hr
                have hmem : y ∈ insert u V₂ := by
                  induction hr with
                  | refl => exact Finset.mem_insert_self _ _
                  | @tail a b _ hstep _ =>
                    rcases hstep with ⟨e, he, ⟨_, h2e⟩ | ⟨h1e, _⟩⟩
                    · rw [← h2e]; exact (hE₂_ends e he).2
                    · rw [← h1e]; exact (hE₂_ends e he).1
                rcases Finset.mem_insert.mp hmem with rfl | hy2
                · exact Or.inl rfl
                · exact Or.inr ⟨hy2, hr⟩
              · rintro (rfl | ⟨_, hr⟩)
                · exact mReach_refl _ _ _
                · exact hr
            have h0₁ := hg₁ u₁
            rw [mDivA_contract_eq_sum] at h0₁
            dsimp only [u₁] at h0₁
            have h0₂ := hg₂ u₂
            rw [mDivA_contract_eq_sum] at h0₂
            dsimp only [u₂] at h0₂
            have he₀_not_u : G.u e₀ ≠ u ∧ G.v e₀ ≠ u := by
              rcases he₀_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => hu_n1 (h ▸ h1), fun h => hu_n2 (h ▸ h2)⟩
              · exact ⟨fun h => hu_n2 (h ▸ h1), fun h => hu_n1 (h ▸ h2)⟩
            have hsum_all_1 : mDivA G g u =
                ∑ e ∈ E₂.filter (fun e => G.u e = u), g e -
                ∑ e ∈ E₂.filter (fun e => G.v e = u), g e +
                (∑ e ∈ E₁.filter (fun e => G.u e = u), g e -
                 ∑ e ∈ E₁.filter (fun e => G.v e = u), g e) := by
              unfold mDivA
              have hsplit_u : ∀ (p : E → V), (p = G.u ∨ p = G.v) →
                  ∑ e ∈ Finset.univ.filter (fun e => p e = u), g e =
                    ∑ e ∈ E₂.filter (fun e => p e = u), g e +
                    ∑ e ∈ E₁.filter (fun e => p e = u), g e +
                    ∑ e ∈ Finset.univ.filter (fun e => G.u e = u ∧ G.v e = u), g e := by
                intro p hp_uv
                have hd12 : Disjoint (E₂.filter fun e => p e = u) (E₁.filter fun e => p e = u) :=
                  hE₁₂_disj.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                have hd_l : Disjoint ((E₂.filter fun e => p e = u) ∪ (E₁.filter fun e => p e = u))
                    (Finset.univ.filter fun e => G.u e = u ∧ G.v e = u) := by
                  rw [Finset.disjoint_left]; intro e he hl
                  rcases Finset.mem_filter.mp hl with ⟨_, hu, hv⟩
                  rcases Finset.mem_union.mp he with h | h
                  · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 with ⟨_, h2 | h2⟩ <;>
                      [exact hu_n2 (hu ▸ h2); exact hu_n2 (hv ▸ h2)]
                  · rcases (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 with ⟨_, h1 | h1⟩ <;>
                      [exact hu_n1 (hu ▸ h1); exact hu_n1 (hv ▸ h1)]
                rw [← Finset.sum_union hd12, ← Finset.sum_union hd_l]
                congr 1; ext e
                simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hp
                  by_cases hloop : G.u e = u ∧ G.v e = u
                  · exact Or.inr hloop
                  · left
                    have hne0 : e ≠ e₀ := by
                      intro heq; subst heq
                      rcases hp_uv with rfl | rfl
                      · exact he₀_not_u.1 hp
                      · exact he₀_not_u.2 hp
                    by_cases h2e : e ∈ E₂
                    · exact Or.inl ⟨h2e, hp⟩
                    · exact Or.inr ⟨by
                        have : G.u e ∈ V₁ ∨ G.v e ∈ V₁ := by
                          rcases hV_cases (G.u e) with hgu | hgu1 | hgu2 <;>
                            rcases hV_cases (G.v e) with hgv | hgv1 | hgv2
                          · exact (hloop ⟨hgu, hgv⟩).elim
                          · exact Or.inr hgv1
                          · exact (h2e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, Or.inr hgv2⟩)).elim
                          · exact Or.inl hgu1
                          · exact Or.inl hgu1
                          · exact (hne0 (huniq_cross e (Or.inl ⟨hgu1, hgv2⟩))).elim
                          · exact (h2e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, Or.inl hgu2⟩)).elim
                          · exact Or.inr hgv1
                          · exact (h2e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, Or.inl hgu2⟩)).elim
                        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, this⟩, hp⟩
                · rintro ((⟨_, hp⟩ | ⟨_, hp⟩) | ⟨hu, hv⟩)
                  · exact hp
                  · exact hp
                  · rcases hp_uv with rfl | rfl <;> assumption
              rw [hsplit_u G.u (Or.inl rfl), hsplit_u G.v (Or.inr rfl)]; abel
            have h0₁_cut :
                (∑ e ∈ E₂.filter (fun e => G.u e = u), g e -
                 ∑ e ∈ E₂.filter (fun e => G.v e = u), g e) +
                ((if G.u e₀ ∈ V₁ then g e₀ else 0) - (if G.v e₀ ∈ V₁ then g e₀ else 0)) = 0 := by
              rw [sum_mDivA_eq_cut_sub] at h0₁
              have hO : ∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ mComp G E₁ u ∧ G.v e ∉ mComp G E₁ u),
                  (if h : e ∉ E₁ then g₁ ⟨e, h⟩ else 0) =
                  ∑ e ∈ E₂.filter (fun e => G.u e = u), g e + (if G.u e₀ ∈ V₁ then g e₀ else 0) := by
                have hsub1 : (Finset.univ.filter fun e => G.u e ∈ mComp G E₁ u ∧ G.v e ∉ mComp G E₁ u) =
                    (E₂.filter fun e => G.u e = u) ∪ (if G.u e₀ ∈ V₁ then {e₀} else ∅) := by
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨hu, hv⟩
                    have hne1 : e ∉ E₁ := fun he1 =>
                      hv (mem_mComp.mpr ((mem_mComp.mp hu).tail ⟨e, he1, Or.inl ⟨rfl, rfl⟩⟩))
                    by_cases hee : e = e₀
                    · subst hee
                      right
                      have hu1 : G.u e₀ ∈ V₁ := by
                        rcases he₀_ends with ⟨h1, _⟩ | ⟨h2, _⟩
                        · exact h1
                        · exfalso
                          have : G.u e₀ ∈ insert u V₁ := by rw [hu₁_eq] at hu; rcases Finset.mem_insert.mp hu with h | h; exact Finset.mem_insert.mpr (Or.inl h); exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                          rcases Finset.mem_insert.mp this with h | h
                          · exact hu_n2 (h ▸ h2)
                          · exact Finset.disjoint_left.mp hV₁₂_disj h h2
                      simp [hu1]
                    · left
                      have hu_in : G.u e ∈ insert u V₁ := by
                        rw [hu₁_eq] at hu
                        rcases Finset.mem_insert.mp hu with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      have hgu_u : G.u e = u := by
                        rcases Finset.mem_insert.mp hu_in with h | h
                        · exact h
                        · exact (hne1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl h⟩)).elim
                      have hgv_2 : G.v e ∈ V₂ := by
                        rcases hV_cases (G.v e) with h | h | h
                        · exact (hv (h ▸ self_mem_mComp G E₁ u)).elim
                        · exact (hne1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr h⟩)).elim
                        · exact h
                      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr hgv_2⟩, hgu_u⟩
                  · intro hr
                    rcases hr with ⟨h2e, hgu⟩ | he0
                    · refine ⟨hgu ▸ self_mem_mComp G E₁ u, fun hv => ?_⟩
                      have hgv2 : G.v e ∈ V₂ := by
                        rcases (Finset.mem_filter.mp h2e).2 with ⟨_, h | h⟩
                        · exact (hu_n2 (hgu ▸ h)).elim
                        · exact h
                      have hv_in : G.v e ∈ insert u V₁ := by
                        rw [hu₁_eq] at hv
                        rcases Finset.mem_insert.mp hv with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      rcases Finset.mem_insert.mp hv_in with h | h
                      · exact hu_n2 (h ▸ hgv2)
                      · exact Finset.disjoint_left.mp hV₁₂_disj h hgv2
                    · split_ifs at he0 with hu1
                      · rw [Finset.mem_singleton.mp he0]
                        refine ⟨mem_mComp.mpr (mReach_symm (hreach_u_in_E₁ _ hu1)), fun hv => ?_⟩
                        have hv2 : G.v e₀ ∈ V₂ := he₀_ends.elim (fun h => h.2) (fun h => (Finset.disjoint_left.mp hV₁₂_disj hu1 h.1).elim)
                        have hv_in : G.v e₀ ∈ insert u V₁ := by
                          rw [hu₁_eq] at hv
                          rcases Finset.mem_insert.mp hv with h | h
                          · exact Finset.mem_insert.mpr (Or.inl h)
                          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                        rcases Finset.mem_insert.mp hv_in with h | h
                        · exact hu_n2 (h ▸ hv2)
                        · exact Finset.disjoint_left.mp hV₁₂_disj h hv2
                      · exact (Finset.notMem_empty _ he0).elim
                rw [hsub1, Finset.sum_union (by
                  split_ifs <;> simp [Finset.disjoint_singleton_right, he₀_nE₂])]
                congr 1
                · exact Finset.sum_congr rfl fun e he => (hag₁ e (Or.inl (Finset.mem_filter.mp he).1)).symm
                · split_ifs
                  · rw [Finset.sum_singleton]; exact (hag₁ e₀ (Or.inr rfl)).symm
                  · simp
              have hI : ∑ e ∈ Finset.univ.filter (fun e => G.u e ∉ mComp G E₁ u ∧ G.v e ∈ mComp G E₁ u),
                  (if h : e ∉ E₁ then g₁ ⟨e, h⟩ else 0) =
                  ∑ e ∈ E₂.filter (fun e => G.v e = u), g e + (if G.v e₀ ∈ V₁ then g e₀ else 0) := by
                have hsub1 : (Finset.univ.filter fun e => G.u e ∉ mComp G E₁ u ∧ G.v e ∈ mComp G E₁ u) =
                    (E₂.filter fun e => G.v e = u) ∪ (if G.v e₀ ∈ V₁ then {e₀} else ∅) := by
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨hu, hv⟩
                    have hne1 : e ∉ E₁ := fun he1 =>
                      hu (mem_mComp.mpr ((mem_mComp.mp hv).tail ⟨e, he1, Or.inr ⟨rfl, rfl⟩⟩))
                    by_cases hee : e = e₀
                    · subst hee; right
                      have hv1 : G.v e₀ ∈ V₁ := by
                        rcases he₀_ends with ⟨_, h2⟩ | ⟨_, h1⟩
                        · exfalso
                          have : G.v e₀ ∈ insert u V₁ := by rw [hu₁_eq] at hv; rcases Finset.mem_insert.mp hv with h | h; exact Finset.mem_insert.mpr (Or.inl h); exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                          rcases Finset.mem_insert.mp this with h | h
                          · exact hu_n2 (h ▸ h2)
                          · exact Finset.disjoint_left.mp hV₁₂_disj h h2
                        · exact h1
                      simp [hv1]
                    · left
                      have hv_in : G.v e ∈ insert u V₁ := by
                        rw [hu₁_eq] at hv
                        rcases Finset.mem_insert.mp hv with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      have hgv_u : G.v e = u := by
                        rcases Finset.mem_insert.mp hv_in with h | h
                        · exact h
                        · exact (hne1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr h⟩)).elim
                      have hgu_2 : G.u e ∈ V₂ := by
                        rcases hV_cases (G.u e) with h | h | h
                        · exact (hu (h ▸ self_mem_mComp G E₁ u)).elim
                        · exact (hne1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl h⟩)).elim
                        · exact h
                      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl hgu_2⟩, hgv_u⟩
                  · intro hr
                    rcases hr with ⟨h2e, hgv⟩ | he0
                    · refine ⟨fun hu => ?_, hgv ▸ self_mem_mComp G E₁ u⟩
                      have hgu2 : G.u e ∈ V₂ := by
                        rcases (Finset.mem_filter.mp h2e).2 with ⟨_, h | h⟩
                        · exact h
                        · exact (hu_n2 (hgv ▸ h)).elim
                      have hu_in : G.u e ∈ insert u V₁ := by
                        rw [hu₁_eq] at hu
                        rcases Finset.mem_insert.mp hu with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      rcases Finset.mem_insert.mp hu_in with h | h
                      · exact hu_n2 (h ▸ hgu2)
                      · exact Finset.disjoint_left.mp hV₁₂_disj h hgu2
                    · split_ifs at he0 with hv1
                      · rw [Finset.mem_singleton.mp he0]
                        refine ⟨fun hu => ?_, mem_mComp.mpr (mReach_symm (hreach_u_in_E₁ _ hv1))⟩
                        have hu2 : G.u e₀ ∈ V₂ := he₀_ends.elim (fun h => (Finset.disjoint_left.mp hV₁₂_disj hv1 h.2).elim) (fun h => h.1)
                        have hu_in : G.u e₀ ∈ insert u V₁ := by
                          rw [hu₁_eq] at hu
                          rcases Finset.mem_insert.mp hu with h | h
                          · exact Finset.mem_insert.mpr (Or.inl h)
                          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                        rcases Finset.mem_insert.mp hu_in with h | h
                        · exact hu_n2 (h ▸ hu2)
                        · exact Finset.disjoint_left.mp hV₁₂_disj h hu2
                      · exact (Finset.notMem_empty _ he0).elim
                rw [hsub1, Finset.sum_union (by
                  split_ifs <;> simp [Finset.disjoint_singleton_right, he₀_nE₂])]
                congr 1
                · exact Finset.sum_congr rfl fun e he => (hag₁ e (Or.inl (Finset.mem_filter.mp he).1)).symm
                · split_ifs
                  · rw [Finset.sum_singleton]; exact (hag₁ e₀ (Or.inr rfl)).symm
                  · simp
              rw [hO, hI] at h0₁
              convert h0₁ using 1; abel
            have h0₂_cut :
                (∑ e ∈ E₁.filter (fun e => G.u e = u), g e -
                 ∑ e ∈ E₁.filter (fun e => G.v e = u), g e) +
                ((if G.u e₀ ∈ V₂ then g e₀ else 0) - (if G.v e₀ ∈ V₂ then g e₀ else 0)) = 0 := by
              rw [sum_mDivA_eq_cut_sub] at h0₂
              have hO : ∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ mComp G E₂ u ∧ G.v e ∉ mComp G E₂ u),
                  (if h : e ∉ E₂ then g₂ ⟨e, h⟩ else 0) =
                  ∑ e ∈ E₁.filter (fun e => G.u e = u), g e + (if G.u e₀ ∈ V₂ then g e₀ else 0) := by
                have hsub1 : (Finset.univ.filter fun e => G.u e ∈ mComp G E₂ u ∧ G.v e ∉ mComp G E₂ u) =
                    (E₁.filter fun e => G.u e = u) ∪ (if G.u e₀ ∈ V₂ then {e₀} else ∅) := by
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨hu, hv⟩
                    have hne2 : e ∉ E₂ := fun he2 =>
                      hv (mem_mComp.mpr ((mem_mComp.mp hu).tail ⟨e, he2, Or.inl ⟨rfl, rfl⟩⟩))
                    by_cases hee : e = e₀
                    · subst hee; right
                      have hu2 : G.u e₀ ∈ V₂ := by
                        rcases he₀_ends with ⟨h1, _⟩ | ⟨h2, _⟩
                        · exfalso
                          have : G.u e₀ ∈ insert u V₂ := by rw [hu₂_eq] at hu; rcases Finset.mem_insert.mp hu with h | h; exact Finset.mem_insert.mpr (Or.inl h); exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                          rcases Finset.mem_insert.mp this with h | h
                          · exact hu_n1 (h ▸ h1)
                          · exact Finset.disjoint_left.mp hV₁₂_disj h1 h
                        · exact h2
                      simp [hu2]
                    · left
                      have hu_in : G.u e ∈ insert u V₂ := by
                        rw [hu₂_eq] at hu
                        rcases Finset.mem_insert.mp hu with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      have hgu_u : G.u e = u := by
                        rcases Finset.mem_insert.mp hu_in with h | h
                        · exact h
                        · exact (hne2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl h⟩)).elim
                      have hgv_1 : G.v e ∈ V₁ := by
                        rcases hV_cases (G.v e) with h | h | h
                        · exact (hv (h ▸ self_mem_mComp G E₂ u)).elim
                        · exact h
                        · exact (hne2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr h⟩)).elim
                      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr hgv_1⟩, hgu_u⟩
                  · intro hr
                    rcases hr with ⟨h1e, hgu⟩ | he0
                    · refine ⟨hgu ▸ self_mem_mComp G E₂ u, fun hv => ?_⟩
                      have hgv1 : G.v e ∈ V₁ := by
                        rcases (Finset.mem_filter.mp h1e).2 with ⟨_, h | h⟩
                        · exact (hu_n1 (hgu ▸ h)).elim
                        · exact h
                      have hv_in : G.v e ∈ insert u V₂ := by
                        rw [hu₂_eq] at hv
                        rcases Finset.mem_insert.mp hv with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      rcases Finset.mem_insert.mp hv_in with h | h
                      · exact hu_n1 (h ▸ hgv1)
                      · exact Finset.disjoint_left.mp hV₁₂_disj hgv1 h
                    · split_ifs at he0 with hu2
                      · rw [Finset.mem_singleton.mp he0]
                        refine ⟨mem_mComp.mpr (mReach_symm (hreach_u_in_E₂ _ hu2)), fun hv => ?_⟩
                        have hv1 : G.v e₀ ∈ V₁ := he₀_ends.elim (fun h => (Finset.disjoint_left.mp hV₁₂_disj h.1 hu2).elim) (fun h => h.2)
                        have hv_in : G.v e₀ ∈ insert u V₂ := by
                          rw [hu₂_eq] at hv
                          rcases Finset.mem_insert.mp hv with h | h
                          · exact Finset.mem_insert.mpr (Or.inl h)
                          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                        rcases Finset.mem_insert.mp hv_in with h | h
                        · exact hu_n1 (h ▸ hv1)
                        · exact Finset.disjoint_left.mp hV₁₂_disj hv1 h
                      · exact (Finset.notMem_empty _ he0).elim
                rw [hsub1, Finset.sum_union (by
                  split_ifs <;> simp [Finset.disjoint_singleton_right, he₀_nE₁])]
                congr 1
                · exact Finset.sum_congr rfl fun e he => (hag₂ e (Or.inl (Finset.mem_filter.mp he).1)).symm
                · split_ifs
                  · rw [Finset.sum_singleton]; exact (hag₂ e₀ (Or.inr rfl)).symm
                  · simp
              have hI : ∑ e ∈ Finset.univ.filter (fun e => G.u e ∉ mComp G E₂ u ∧ G.v e ∈ mComp G E₂ u),
                  (if h : e ∉ E₂ then g₂ ⟨e, h⟩ else 0) =
                  ∑ e ∈ E₁.filter (fun e => G.v e = u), g e + (if G.v e₀ ∈ V₂ then g e₀ else 0) := by
                have hsub1 : (Finset.univ.filter fun e => G.u e ∉ mComp G E₂ u ∧ G.v e ∈ mComp G E₂ u) =
                    (E₁.filter fun e => G.v e = u) ∪ (if G.v e₀ ∈ V₂ then {e₀} else ∅) := by
                  ext e
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
                  constructor
                  · rintro ⟨hu, hv⟩
                    have hne2 : e ∉ E₂ := fun he2 =>
                      hu (mem_mComp.mpr ((mem_mComp.mp hv).tail ⟨e, he2, Or.inr ⟨rfl, rfl⟩⟩))
                    by_cases hee : e = e₀
                    · subst hee; right
                      have hv2 : G.v e₀ ∈ V₂ := by
                        rcases he₀_ends with ⟨_, h2⟩ | ⟨_, h1⟩
                        · exact h2
                        · exfalso
                          have : G.v e₀ ∈ insert u V₂ := by rw [hu₂_eq] at hv; rcases Finset.mem_insert.mp hv with h | h; exact Finset.mem_insert.mpr (Or.inl h); exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                          rcases Finset.mem_insert.mp this with h | h
                          · exact hu_n1 (h ▸ h1)
                          · exact Finset.disjoint_left.mp hV₁₂_disj h1 h
                      simp [hv2]
                    · left
                      have hv_in : G.v e ∈ insert u V₂ := by
                        rw [hu₂_eq] at hv
                        rcases Finset.mem_insert.mp hv with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      have hgv_u : G.v e = u := by
                        rcases Finset.mem_insert.mp hv_in with h | h
                        · exact h
                        · exact (hne2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inr h⟩)).elim
                      have hgu_1 : G.u e ∈ V₁ := by
                        rcases hV_cases (G.u e) with h | h | h
                        · exact (hu (h ▸ self_mem_mComp G E₂ u)).elim
                        · exact h
                        · exact (hne2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl h⟩)).elim
                      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hee, Or.inl hgu_1⟩, hgv_u⟩
                  · intro hr
                    rcases hr with ⟨h1e, hgv⟩ | he0
                    · refine ⟨fun hu => ?_, hgv ▸ self_mem_mComp G E₂ u⟩
                      have hgu1 : G.u e ∈ V₁ := by
                        rcases (Finset.mem_filter.mp h1e).2 with ⟨_, h | h⟩
                        · exact h
                        · exact (hu_n1 (hgv ▸ h)).elim
                      have hu_in : G.u e ∈ insert u V₂ := by
                        rw [hu₂_eq] at hu
                        rcases Finset.mem_insert.mp hu with h | h
                        · exact Finset.mem_insert.mpr (Or.inl h)
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                      rcases Finset.mem_insert.mp hu_in with h | h
                      · exact hu_n1 (h ▸ hgu1)
                      · exact Finset.disjoint_left.mp hV₁₂_disj hgu1 h
                    · split_ifs at he0 with hv2
                      · rw [Finset.mem_singleton.mp he0]
                        refine ⟨fun hu => ?_, mem_mComp.mpr (mReach_symm (hreach_u_in_E₂ _ hv2))⟩
                        have hu1 : G.u e₀ ∈ V₁ := he₀_ends.elim (fun h => h.1) (fun h => (Finset.disjoint_left.mp hV₁₂_disj h.2 hv2).elim)
                        have hu_in : G.u e₀ ∈ insert u V₂ := by
                          rw [hu₂_eq] at hu
                          rcases Finset.mem_insert.mp hu with h | h
                          · exact Finset.mem_insert.mpr (Or.inl h)
                          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1
                        rcases Finset.mem_insert.mp hu_in with h | h
                        · exact hu_n1 (h ▸ hu1)
                        · exact Finset.disjoint_left.mp hV₁₂_disj hu1 h
                      · exact (Finset.notMem_empty _ he0).elim
                rw [hsub1, Finset.sum_union (by
                  split_ifs <;> simp [Finset.disjoint_singleton_right, he₀_nE₁])]
                congr 1
                · exact Finset.sum_congr rfl fun e he => (hag₂ e (Or.inl (Finset.mem_filter.mp he).1)).symm
                · split_ifs
                  · rw [Finset.sum_singleton]; exact (hag₂ e₀ (Or.inr rfl)).symm
                  · simp
              rw [hO, hI] at h0₂
              convert h0₂ using 1; abel
            have hcancel :
                ((if G.u e₀ ∈ V₁ then g e₀ else 0) - (if G.v e₀ ∈ V₁ then g e₀ else 0)) +
                ((if G.u e₀ ∈ V₂ then g e₀ else 0) - (if G.v e₀ ∈ V₂ then g e₀ else 0)) = 0 := by
              rcases he₀_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have hnv1 : G.v e₀ ∉ V₁ := fun h => Finset.disjoint_left.mp hV₁₂_disj h h2
                have hnu2 : G.u e₀ ∉ V₂ := fun h => Finset.disjoint_left.mp hV₁₂_disj h1 h
                simp [h1, h2, hnv1, hnu2]
              · have hnv2 : G.v e₀ ∉ V₂ := fun h => Finset.disjoint_left.mp hV₁₂_disj h2 h
                have hnu1 : G.u e₀ ∉ V₁ := fun h => Finset.disjoint_left.mp hV₁₂_disj h h1
                simp [h1, h2, hnv2, hnu1]
            have hadd := congrArg₂ (· + ·) h0₁_cut h0₂_cut
            rw [add_zero] at hadd
            rw [hsum_all_1]
            calc _ = ((∑ e ∈ E₂.filter (fun e => G.u e = u), g e -
                       ∑ e ∈ E₂.filter (fun e => G.v e = u), g e) +
                      ((if G.u e₀ ∈ V₁ then g e₀ else 0) - (if G.v e₀ ∈ V₁ then g e₀ else 0))) +
                     ((∑ e ∈ E₁.filter (fun e => G.u e = u), g e -
                       ∑ e ∈ E₁.filter (fun e => G.v e = u), g e) +
                      ((if G.u e₀ ∈ V₂ then g e₀ else 0) - (if G.v e₀ ∈ V₂ then g e₀ else 0))) -
                     (((if G.u e₀ ∈ V₁ then g e₀ else 0) - (if G.v e₀ ∈ V₁ then g e₀ else 0)) +
                      ((if G.u e₀ ∈ V₂ then g e₀ else 0) - (if G.v e₀ ∈ V₂ then g e₀ else 0))) := by abel
              _ = 0 - 0 := by rw [hadd, hcancel]
              _ = 0 := sub_zero 0
          · rw [hsum_V₁ A g g₂ hag₂ x hx1, hg₂ _]
          · rw [hsum_V₂ A g g₁ hag₁ x hx2, hg₁ _]
        have hf₂_flow : IsMAFlow G f₂ :=
          hflow_all (ZMod 2) f₂ f₂₁ f₂₂ hf₂₁_flow hf₂₂_flow
            (fun e he => by
              rcases he with h2e | rfl
              · have hne1 : e ∉ E₁ := fun h1e => Finset.disjoint_left.mp hE₁₂_disj h1e h2e
                simp [f₂, h2e, hne1]
              · simp [f₂, he₀_nE₂, he₀_nE₁, hzero₁ ⟨e₀, he₀_nE₁⟩ he₀_inc₁])
            (fun e he => by
              rcases he with h1e | rfl
              · have hne2 : e ∉ E₂ := fun h2e => Finset.disjoint_left.mp hE₁₂_disj h1e h2e
                simp [f₂, hne2, h1e]
              · simp [f₂, he₀_nE₂, he₀_nE₁, hzero₂ ⟨e₀, he₀_nE₂⟩ he₀_inc₂])
        have hf₃_flow : IsMAFlow G f₃ :=
          hflow_all (ZMod 3) f₃ f₃₁ f₃₂ hf₃₁_flow hf₃₂_flow
            (fun e he => by
              rcases he with h2e | rfl
              · have hne1 : e ∉ E₁ := fun h1e => Finset.disjoint_left.mp hE₁₂_disj h1e h2e
                simp [f₃, h2e, hne1]
              · simp [f₃, he₀_nE₂, he₀_nE₁, hf₃_eq])
            (fun e he => by
              rcases he with h1e | rfl
              · have hne2 : e ∉ E₂ := fun h2e => Finset.disjoint_left.mp hE₁₂_disj h1e h2e
                simp [f₃, hne2, h1e]
              · simp [f₃, he₀_nE₂, he₀_nE₁])
        refine ⟨f₂, f₃, hf₂_flow, hf₃_flow, fun e => ?_, hf₂_zero_u⟩
        dsimp only [f₂, f₃]
        split_ifs with h2e h1e hee
        · exact hnz₁ ⟨e, fun h => Finset.disjoint_left.mp hE₁₂_disj h h2e⟩
        · exact hnz₂ ⟨e, h2e⟩
        · exact Or.inr hf₃₂_nz
        · exact Or.inr one_ne_zero
      · -- Case 2: `G - u` is bridgeless!
        push Not at hbridge
        obtain ⟨x₀, hx₀⟩ := hVu_ne
        let C₀ := mComp Gsub Finset.univ ⟨x₀, hx₀⟩
        let C : Finset V := C₀.image Subtype.val
        have hC_ne : C.Nonempty := ⟨x₀, Finset.mem_image_of_mem _ (self_mem_mComp Gsub Finset.univ _)⟩
        have hu_nC : u ∉ C := fun h => by
          rcases Finset.mem_image.mp h with ⟨y, _, hy⟩
          exact (Finset.mem_erase.mp y.2).1 hy
        have hC_ge2 : 2 ≤ (cutEdges G C).card :=
          h2 C hC_ne (fun hU => hu_nC (hU ▸ Finset.mem_univ u))
        have hC_to_u : ∀ e ∈ cutEdges G C,
            (G.u e = u ∧ G.v e ∈ C) ∨ (G.v e = u ∧ G.u e ∈ C) := by
          intro e he
          have hno_Vu : ∀ a ∈ C, ∀ b ∈ Vu, b ∉ C → ¬ (G.u e = a ∧ G.v e = b) ∧ ¬ (G.u e = b ∧ G.v e = a) := by
            intro a ha b hb hbnC
            rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
            constructor
            · rintro ⟨h1, h2⟩
              have he_in : G.u e ∈ Vu ∧ G.v e ∈ Vu := ⟨h1.symm ▸ a'.2, h2.symm ▸ hb⟩
              have hr : mReach Gsub Finset.univ ⟨x₀, hx₀⟩ ⟨b, hb⟩ :=
                (mem_mComp.mp ha').tail ⟨⟨e, he_in⟩, Finset.mem_univ _, Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
              exact hbnC (Finset.mem_image_of_mem _ (mem_mComp.mpr hr))
            · rintro ⟨h1, h2⟩
              have he_in : G.u e ∈ Vu ∧ G.v e ∈ Vu := ⟨h1.symm ▸ hb, h2.symm ▸ a'.2⟩
              have hr : mReach Gsub Finset.univ ⟨x₀, hx₀⟩ ⟨b, hb⟩ :=
                (mem_mComp.mp ha').tail ⟨⟨e, he_in⟩, Finset.mem_univ _, Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩⟩
              exact hbnC (Finset.mem_image_of_mem _ (mem_mComp.mpr hr))
          rcases mem_cutEdges.mp he with ⟨huC, hvC⟩ | ⟨huC, hvC⟩
          · right
            by_cases hvu : G.v e = u
            · exact ⟨hvu, huC⟩
            · exact ((hno_Vu _ huC _ (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ _⟩) hvC).1 ⟨rfl, rfl⟩).elim
          · left
            by_cases huu : G.u e = u
            · exact ⟨huu, hvC⟩
            · exact ((hno_Vu _ hvC _ (Finset.mem_erase.mpr ⟨huu, Finset.mem_univ _⟩) huC).2 ⟨rfl, rfl⟩).elim
        obtain ⟨e₁, he₁, e₂, he₂, hne₁₂⟩ := Finset.one_lt_card.mp (show 1 < (cutEdges G C).card by omega)
        let x₁ : V := if G.u e₁ = u then G.v e₁ else G.u e₁
        let x₂ : V := if G.u e₂ = u then G.v e₂ else G.u e₂
        have hx₁C : x₁ ∈ C := by
          dsimp only [x₁]; rcases hC_to_u e₁ he₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · have hnu : G.u e₁ ≠ u := fun h => hu_nC (h ▸ h2); simp [hnu, h2]
        have hx₂C : x₂ ∈ C := by
          dsimp only [x₂]; rcases hC_to_u e₂ he₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp [h1, h2]
          · have hnu : G.u e₂ ≠ u := fun h => hu_nC (h ▸ h2); simp [hnu, h2]
        have hx₁Vu : x₁ ∈ Vu := Finset.mem_erase.mpr ⟨fun h => hu_nC (h ▸ hx₁C), Finset.mem_univ _⟩
        have hx₂Vu : x₂ ∈ Vu := Finset.mem_erase.mpr ⟨fun h => hu_nC (h ▸ hx₂C), Finset.mem_univ _⟩
        -- Build `H : Finset E` (empty if `x₁ = x₂`, union of two edge-disjoint paths if `x₁ ≠ x₂`),
        -- `h : E → ZMod 2` supported on `H`, and `HV` (vertices of `H`, containing `x₁, x₂` and excluding `u`).
        have hex_H : ∃ (H : Finset E) (HV : Finset V) (h : E → ZMod 2),
            IsMAFlow G h ∧
            (∀ e : E, h e = if e ∈ H then 1 else 0) ∧
            x₁ ∈ HV ∧ x₂ ∈ HV ∧ u ∉ HV ∧
            (∀ e ∈ H, G.u e ∈ HV ∧ G.v e ∈ HV) ∧
            (∀ y ∈ HV, mReach G H x₁ y) ∧
            (∀ e ∈ H, G.u e ≠ u ∧ G.v e ≠ u) := by
          by_cases hxeq : x₁ = x₂
          · refine ⟨∅, {x₁}, fun _ => 0, fun x => mDivA_zero G x, fun _ => by simp,
              Finset.mem_singleton_self _, by rw [← hxeq]; exact Finset.mem_singleton_self _,
              fun h => hu_nC (Finset.mem_singleton.mp h ▸ hx₁C),
              fun _ h => (Finset.notMem_empty _ h).elim,
              fun y hy => by rw [Finset.mem_singleton.mp hy]; exact mReach_refl _ _ _,
              fun _ h => (Finset.notMem_empty _ h).elim⟩
          · have hxne' : (⟨x₁, hx₁Vu⟩ : {x : V // x ∈ Vu}) ≠ ⟨x₂, hx₂Vu⟩ :=
              fun h => hxeq (congrArg Subtype.val h)
            have hcut_sub : ∀ A : Finset {x : V // x ∈ Vu},
                ⟨x₁, hx₁Vu⟩ ∈ A → ⟨x₂, hx₂Vu⟩ ∉ A → 2 ≤ (cutEdges Gsub A).card := by
              intro A h1 h2
              have hne1 : (cutEdges Gsub A).card ≠ 1 := hbridge A
              have hpos : 0 < (cutEdges Gsub A).card := by
                rcases Finset.mem_image.mp hx₁C with ⟨y₁, hy₁, hy₁eq⟩
                rcases Finset.mem_image.mp hx₂C with ⟨y₂, hy₂, hy₂eq⟩
                have hr : mReach Gsub Finset.univ ⟨x₁, hx₁Vu⟩ ⟨x₂, hx₂Vu⟩ := by
                  have h1' : y₁ = ⟨x₁, hx₁Vu⟩ := Subtype.ext hy₁eq
                  have h2' : y₂ = ⟨x₂, hx₂Vu⟩ := Subtype.ext hy₂eq
                  rw [h1'] at hy₁; rw [h2'] at hy₂
                  exact (mReach_symm (mem_mComp.mp hy₁)).trans (mem_mComp.mp hy₂)
                have hex_cut_gen : ∀ a b : {x : V // x ∈ Vu}, mReach Gsub Finset.univ a b →
                    a ∈ A → b ∉ A → ∃ e ∈ cutEdges Gsub A, True := by
                  intro a b hrr
                  induction hrr with
                  | refl => intro ha hb; exact (hb ha).elim
                  | @tail p q _ hstep ihh =>
                    intro ha hq
                    by_cases hp : p ∈ A
                    · rcases hstep with ⟨e, _, ⟨hpa, hqb⟩ | ⟨hqa, hpb⟩⟩
                      · exact ⟨e, mem_cutEdges.mpr (Or.inl ⟨hpa.symm ▸ hp, hqb.symm ▸ hq⟩), trivial⟩
                      · exact ⟨e, mem_cutEdges.mpr (Or.inr ⟨hqa.symm ▸ hq, hpb.symm ▸ hp⟩), trivial⟩
                    · exact ihh ha hp
                rcases hex_cut_gen _ _ hr h1 h2 with ⟨e, he, _⟩
                exact Finset.card_pos.mpr ⟨e, he⟩
              omega
            obtain ⟨Hsub, hsub, hsub_flow, hsub_eq, _, hr12, hall_r⟩ :=
              exists_z2_flow_two_paths Gsub hxne' hcut_sub
            let H : Finset E := Hsub.image Subtype.val
            let HV : Finset V := Finset.univ.filter fun y => ∃ e ∈ H, G.u e = y ∨ G.v e = y
            let h : E → ZMod 2 := fun e => if e ∈ H then 1 else 0
            have hno_u : ∀ e ∈ H, G.u e ≠ u ∧ G.v e ≠ u := by
              intro e he
              rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
              exact ⟨(Finset.mem_erase.mp e'.2.1).1, (Finset.mem_erase.mp e'.2.2).1⟩
            have hreach_lift : ∀ a b : {x : V // x ∈ Vu}, mReach Gsub Hsub a b → mReach G H a.1 b.1 := by
              intro a b hr
              induction hr with
              | refl => exact mReach_refl _ _ _
              | tail _ hstep ihh =>
                rcases hstep with ⟨e', he', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
                · exact ihh.tail ⟨e'.1, Finset.mem_image_of_mem _ he',
                    Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
                · exact ihh.tail ⟨e'.1, Finset.mem_image_of_mem _ he',
                    Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
            have hreach_last : ∀ a b : {x : V // x ∈ Vu}, mReach Gsub Hsub a b → a ≠ b →
                ∃ e' ∈ Hsub, Gsub.u e' = b ∨ Gsub.v e' = b := by
              intro a b hr hne
              cases hr with
              | refl => exact (hne rfl).elim
              | tail _ hstep =>
                rcases hstep with ⟨e', he', ⟨_, h2⟩ | ⟨h1, _⟩⟩
                · exact ⟨e', he', Or.inr h2⟩
                · exact ⟨e', he', Or.inl h1⟩
            have hx₁HV : x₁ ∈ HV := by
              rcases hreach_last _ _ (mReach_symm hr12) hxne'.symm with ⟨e', he', hu' | hv'⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.1,
                  Finset.mem_image_of_mem _ he', Or.inl (congrArg Subtype.val hu')⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.1,
                  Finset.mem_image_of_mem _ he', Or.inr (congrArg Subtype.val hv')⟩
            have hx₂HV : x₂ ∈ HV := by
              rcases hreach_last _ _ hr12 hxne' with ⟨e', he', hu' | hv'⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.1,
                  Finset.mem_image_of_mem _ he', Or.inl (congrArg Subtype.val hu')⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.1,
                  Finset.mem_image_of_mem _ he', Or.inr (congrArg Subtype.val hv')⟩
            have hflow_G : IsMAFlow G h := by
              intro y
              by_cases hyu : y = u
              · rw [hyu]
                unfold mDivA
                have hfu : ∑ e ∈ Finset.univ.filter (fun e => G.u e = u), h e = 0 :=
                  Finset.sum_eq_zero fun e he => by
                    have hne : e ∉ H := fun hm => (hno_u e hm).1 (Finset.mem_filter.mp he).2
                    simp [h, hne]
                have hfv : ∑ e ∈ Finset.univ.filter (fun e => G.v e = u), h e = 0 :=
                  Finset.sum_eq_zero fun e he => by
                    have hne : e ∉ H := fun hm => (hno_u e hm).2 (Finset.mem_filter.mp he).2
                    simp [h, hne]
                rw [hfu, hfv, sub_self]
              · have hyVu : y ∈ Vu := Finset.mem_erase.mpr ⟨hyu, Finset.mem_univ _⟩
                have hf0 := hsub_flow ⟨y, hyVu⟩
                have hsum_eq : ∀ (p : E → V) (psub : {e : E // G.u e ∈ Vu ∧ G.v e ∈ Vu} → {x : V // x ∈ Vu}),
                    (∀ e', (psub e').1 = p e'.1) →
                    ∑ e ∈ Finset.univ.filter (fun e => p e = y), h e =
                    ∑ e' ∈ Finset.univ.filter (fun e' => psub e' = ⟨y, hyVu⟩), hsub e' := by
                  intro p psub hps
                  have hL : ∑ e ∈ Finset.univ.filter (fun e => p e = y), h e =
                      ∑ e ∈ H.filter (fun e => p e = y), h e := by
                    symm; refine Finset.sum_subset (fun e he =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
                      fun e he hnot => ?_
                    have hneH : e ∉ H := fun hH => hnot (Finset.mem_filter.mpr ⟨hH, (Finset.mem_filter.mp he).2⟩)
                    simp [h, hneH]
                  have hR : ∑ e' ∈ Finset.univ.filter (fun e' => psub e' = ⟨y, hyVu⟩), hsub e' =
                      ∑ e' ∈ Hsub.filter (fun e' => psub e' = ⟨y, hyVu⟩), hsub e' := by
                    symm; refine Finset.sum_subset (fun e' he' =>
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩)
                      fun e' he' hnot => ?_
                    have hneH : e' ∉ Hsub := fun hH => hnot (Finset.mem_filter.mpr ⟨hH, (Finset.mem_filter.mp he').2⟩)
                    rw [hsub_eq e']; simp [hneH]
                  rw [hL, hR]
                  symm
                  refine Finset.sum_bij (fun e' _ => e'.1)
                    (fun e' he' => Finset.mem_filter.mpr
                      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp he').1,
                       by rw [← hps]; exact congrArg (fun x : {z : V // z ∈ Vu} => x.1) (Finset.mem_filter.mp he').2⟩)
                    (fun _ _ _ _ heq => Subtype.ext heq)
                    (fun e he => by
                      rcases Finset.mem_filter.mp he with ⟨hH, hpe⟩
                      rcases Finset.mem_image.mp hH with ⟨e', he', rfl⟩
                      exact ⟨e', Finset.mem_filter.mpr
                        ⟨he', Subtype.ext (by rw [hps]; exact hpe)⟩, rfl⟩)
                    (fun e' he' => by
                      have heH : e'.1 ∈ H := Finset.mem_image_of_mem Subtype.val (Finset.mem_filter.mp he').1
                      rw [hsub_eq e']; simp [h, (Finset.mem_filter.mp he').1, heH])
                unfold mDivA at hf0 ⊢
                rw [hsum_eq G.u Gsub.u (fun _ => rfl), hsum_eq G.v Gsub.v (fun _ => rfl)]
                exact hf0
            refine ⟨H, HV, h, hflow_G, fun _ => rfl, hx₁HV, hx₂HV,
              fun hu => by
                rcases (Finset.mem_filter.mp hu).2 with ⟨e, he, hu1 | hv1⟩
                · exact (hno_u e he).1 hu1
                · exact (hno_u e he).2 hv1,
              fun e he => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inl rfl⟩,
                           Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, Or.inr rfl⟩⟩,
              fun y hy => by
                rcases (Finset.mem_filter.mp hy).2 with ⟨e, he, rfl | rfl⟩
                · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
                  exact hreach_lift _ _ (hall_r e' he').1
                · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
                  exact hreach_lift _ _ (hall_r e' he').2,
              hno_u⟩
        obtain ⟨H, HV, h, h_flow, h_eq, hx₁HV, hx₂HV, hu_nHV, hH_ends, hHV_reach, hH_no_u⟩ := hex_H
        let S : Finset E := Finset.univ.filter fun e =>
          (G.u e = u ∧ G.v e ∈ HV) ∨ (G.v e = u ∧ G.u e ∈ HV)
        have hS_disj_H : Disjoint S H := by
          rw [Finset.disjoint_left]; intro e heS heH
          rcases (Finset.mem_filter.mp heS).2 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hH_no_u e heH).1 h1
          · exact (hH_no_u e heH).2 h1
        have he₁S : e₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [x₁] at hx₁HV
          rcases hC_to_u e₁ he₁ with ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp only [h1, ↓reduceIte] at hx₁HV; exact Or.inl ⟨h1, hx₁HV⟩
          · have hnu : G.u e₁ ≠ u := fun h => hu_nC (h ▸ h2)
            simp only [hnu, ↓reduceIte] at hx₁HV; exact Or.inr ⟨h1, hx₁HV⟩⟩
        have he₂S : e₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only [x₂] at hx₂HV
          rcases hC_to_u e₂ he₂ with ⟨h1, _⟩ | ⟨h1, h2⟩
          · simp only [h1, ↓reduceIte] at hx₂HV; exact Or.inl ⟨h1, hx₂HV⟩
          · have hnu : G.u e₂ ≠ u := fun h => hu_nC (h ▸ h2)
            simp only [hnu, ↓reduceIte] at hx₂HV; exact Or.inr ⟨h1, hx₂HV⟩⟩
        have hS_ge2 : 2 ≤ S.card := by
          calc 2 = ({e₁, e₂} : Finset E).card := (Finset.card_pair hne₁₂).symm
            _ ≤ S.card := Finset.card_le_card fun e he => by
              rcases Finset.mem_insert.mp he with rfl | h
              · exact he₁S
              · rw [Finset.mem_singleton.mp h]; exact he₂S
        let T : Finset E := H ∪ S
        have hnl_e₁ : G.u e₁ ≠ G.v e₁ := by
          rcases (Finset.mem_filter.mp he₁S).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact fun hl => hu_nHV (h1.symm ▸ hl.symm ▸ h2)
          · exact fun hl => hu_nHV (h1.symm ▸ hl ▸ h2)
        let G₁ := contract G H
        let G₂ := contract G T
        have hlt₂ : Fintype.card {C : Finset V // C ∈ mComps G T} < n := by
          rw [← hn]
          exact card_mComps_lt_of_nonloop (Finset.mem_union_right H he₁S) hnl_e₁
        let u₂ : {C : Finset V // C ∈ mComps G T} :=
          ⟨mComp G T u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        obtain ⟨f₂', f₃', hf₂'_flow, hf₃'_flow, hnz', hzero'⟩ :=
          ih _ hlt₂ G₂ rfl (isTwoEdgeConnected_contract h2 T) u₂
        -- Characterize components of `G` under `H` and under `T = H ∪ S`.
        have hcomp_H_HV : ∀ y ∈ HV, mComp G H y = HV := fun y hy => by
          ext z; simp only [mem_mComp]
          constructor
          · intro hr
            have hrz : mReach G H x₁ z := (hHV_reach y hy).trans hr
            cases hrz with
            | refl => exact hx₁HV
            | @tail a b _ hstep =>
              rcases hstep with ⟨e, he, ⟨_, h2⟩ | ⟨h1, _⟩⟩
              · rw [← h2]; exact (hH_ends e he).2
              · rw [← h1]; exact (hH_ends e he).1
          · intro hz
            exact (mReach_symm (hHV_reach y hy)).trans (hHV_reach z hz)
        have hcomp_H_out : ∀ y ∉ HV, mComp G H y = {y} := fun y hy => by
          ext z; simp only [mem_mComp, Finset.mem_singleton]
          constructor
          · intro hr; induction hr with
            | refl => rfl
            | @tail a b _ hstep iha =>
              subst iha
              rcases hstep with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · exact (hy (h1 ▸ (hH_ends e he).1)).elim
              · exact (hy (h2 ▸ (hH_ends e he).2)).elim
          · rintro rfl; exact mReach_refl _ _ _
        have hcomp_T_u : mComp G T u = insert u HV := by
          ext z; simp only [mem_mComp, Finset.mem_insert]
          constructor
          · intro hr; induction hr with
            | refl => exact Or.inl rfl
            | @tail a b _ hstep _ =>
              rcases hstep with ⟨e, he, ⟨_, h2⟩ | ⟨h1, _⟩⟩
              · rcases Finset.mem_union.mp he with heH | heS
                · exact Or.inr (h2 ▸ (hH_ends e heH).2)
                · rcases (Finset.mem_filter.mp heS).2 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact Or.inr (h2 ▸ h)
                  · exact Or.inl (h2.symm.trans h)
              · rcases Finset.mem_union.mp he with heH | heS
                · exact Or.inr (h1 ▸ (hH_ends e heH).1)
                · rcases (Finset.mem_filter.mp heS).2 with ⟨h, _⟩ | ⟨_, h⟩
                  · exact Or.inl (h1.symm.trans h)
                  · exact Or.inr (h1 ▸ h)
          · rintro (rfl | hz)
            · exact mReach_refl _ _ _
            · have hstep_e₁ : mReach G T u x₁ := by
                have he₁T : e₁ ∈ T := Finset.mem_union_right H he₁S
                dsimp only [x₁]
                rcases (Finset.mem_filter.mp he₁S).2 with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact Relation.ReflTransGen.single ⟨e₁, he₁T, Or.inl ⟨h1, by simp [h1]⟩⟩
                · have hnu : G.u e₁ ≠ u := fun h => hu_nHV (h ▸ h2)
                  exact Relation.ReflTransGen.single ⟨e₁, he₁T, Or.inr ⟨by simp [hnu], h1⟩⟩
              exact hstep_e₁.trans (mReach_mono (Finset.subset_union_left) (hHV_reach z hz))
        have hcomp_T_out : ∀ y ∉ insert u HV, mComp G T y = {y} := fun y hy => by
          ext z; simp only [mem_mComp, Finset.mem_singleton]
          constructor
          · intro hr; induction hr with
            | refl => rfl
            | @tail a b _ hstep iha =>
              subst iha
              rcases hstep with ⟨e, he, ⟨h1, _⟩ | ⟨_, h2⟩⟩
              · rcases Finset.mem_union.mp he with heH | heS
                · exact (hy (Finset.mem_insert_of_mem (h1 ▸ (hH_ends e heH).1))).elim
                · rcases (Finset.mem_filter.mp heS).2 with ⟨hu', _⟩ | ⟨_, hv'⟩
                  · exact (hy (Finset.mem_insert.mpr (Or.inl (h1.symm.trans hu')))).elim
                  · exact (hy (Finset.mem_insert_of_mem (h1 ▸ hv'))).elim
              · rcases Finset.mem_union.mp he with heH | heS
                · exact (hy (Finset.mem_insert_of_mem (h2 ▸ (hH_ends e heH).2))).elim
                · rcases (Finset.mem_filter.mp heS).2 with ⟨_, hv'⟩ | ⟨hu', _⟩
                  · exact (hy (Finset.mem_insert_of_mem (h2 ▸ hv'))).elim
                  · exact (hy (Finset.mem_insert.mpr (Or.inl (h2.symm.trans hu')))).elim
          · rintro rfl; exact mReach_refl _ _ _
        -- Step A: Extend `f₃'` from `G₂ = G / T` to `G₁ = G / H` so `f₃₁` is nonzero on all of `S`.
        let uG₁ : {C : Finset V // C ∈ mComps G H} :=
          ⟨mComp G H u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        let wG₁ : {C : Finset V // C ∈ mComps G H} :=
          ⟨mComp G H x₁, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have huw_ne : uG₁ ≠ wG₁ := fun heq => by
          have := congrArg Subtype.val heq
          dsimp only [uG₁, wG₁] at this
          rw [hcomp_H_out u hu_nHV, hcomp_H_HV x₁ hx₁HV] at this
          have : x₁ ∈ ({u} : Finset V) := this.symm ▸ hx₁HV
          exact hu_nHV (Finset.mem_singleton.mp this ▸ hx₁HV)
        let f₃₀ : {e : E // e ∉ H} → ZMod 3 := fun e =>
          if h : e.1 ∉ T then f₃' ⟨e.1, h⟩ else 0
        let embS : {e : E // e ∈ S} → {e : E // e ∉ H} :=
          fun e => ⟨e.1, fun h => Finset.disjoint_left.mp hS_disj_H e.2 h⟩
        have hembS_inj : Function.Injective embS :=
          fun _ _ h => Subtype.ext (congrArg (fun x : {e : E // e ∉ H} => x.1) h)
        have hS_inj : (S.attach.image embS).card = S.card := by
          rw [Finset.card_image_of_injective _ hembS_inj, Finset.card_attach]
        let S₁ : Finset {e : E // e ∉ H} := S.attach.image embS
        obtain ⟨k₃, hk₃_nz, hk₃_sum⟩ :=
          exists_nz_zmod3_sum S₁.card S₁ (-mDivA G₁ f₃₀ uG₁) rfl (by rw [hS_inj]; exact hS_ge2)
        let f₃₁ : {e : E // e ∉ H} → ZMod 3 := fun e =>
          if e ∈ S₁ then (if G₁.u e = uG₁ then k₃ e else -k₃ e) else f₃₀ e
        have hf₃₁_flow : IsMAFlow G₁ f₃₁ := by
          intro C
          have hf₃₁_eq : f₃₁ = fun e => f₃₀ e +
              (if e ∈ S₁ then (if G₁.u e = uG₁ then k₃ e else -k₃ e) else 0) := by
            funext e; by_cases he : e ∈ S₁
            · have heT : e.1 ∈ T := by
                rcases Finset.mem_image.mp he with ⟨e', _, heq⟩
                have : e.1 = e'.1 := congrArg Subtype.val heq.symm
                exact this ▸ Finset.mem_union_right H e'.2
              simp [f₃₁, f₃₀, he, heT]
            · simp [f₃₁, he]
          have hS₁_ends : ∀ e ∈ S₁, (G₁.u e = uG₁ ∧ G₁.v e = wG₁) ∨ (G₁.u e = wG₁ ∧ G₁.v e = uG₁) := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨e', _, heq⟩
            have heval : e.1 = e'.1 := congrArg Subtype.val heq.symm
            rcases (Finset.mem_filter.mp e'.2).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
              · change mComp G H (G.u e.1) = mComp G H u; rw [heval, h1]
              · change mComp G H (G.v e.1) = mComp G H x₁; rw [heval, hcomp_H_HV _ h2, hcomp_H_HV _ hx₁HV]
            · right; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
              · change mComp G H (G.u e.1) = mComp G H x₁; rw [heval, hcomp_H_HV _ h2, hcomp_H_HV _ hx₁HV]
              · change mComp G H (G.v e.1) = mComp G H u; rw [heval, h1]
          have hdiv_delta : ∀ D : {C : Finset V // C ∈ mComps G H},
              mDivA G₁ (fun e => if e ∈ S₁ then (if G₁.u e = uG₁ then k₃ e else -k₃ e) else 0) D =
                (if D = uG₁ then ∑ e ∈ S₁, k₃ e else 0) -
                (if D = wG₁ then ∑ e ∈ S₁, k₃ e else 0) := by
            intro D
            have hpt : (fun e => if e ∈ S₁ then (if G₁.u e = uG₁ then k₃ e else -k₃ e) else 0) =
                fun e => ∑ e' ∈ S₁, if e = e' then (if G₁.u e' = uG₁ then k₃ e' else -k₃ e') else 0 := by
              funext e
              rw [Finset.sum_ite_eq S₁ e (fun e' => if G₁.u e' = uG₁ then k₃ e' else -k₃ e')]
            rw [hpt, mDivA_sum]
            have hterm : ∀ e' ∈ S₁,
                mDivA G₁ (fun e => if e = e' then (if G₁.u e' = uG₁ then k₃ e' else -k₃ e') else 0) D =
                  (if D = uG₁ then k₃ e' else 0) - (if D = wG₁ then k₃ e' else 0) := by
              intro e' he'
              rw [mDivA_single]
              rcases hS₁_ends e' he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp only [h1, h2, ↓reduceIte]
                by_cases hu : D = uG₁ <;> by_cases hw : D = wG₁ <;> simp [hu, hw, eq_comm, huw_ne]
              · have hne : G₁.u e' ≠ uG₁ := by rw [h1]; exact huw_ne.symm
                rw [ite_eq_right hne]
                simp only [h1, h2]
                by_cases hu : D = uG₁ <;> by_cases hw : D = wG₁ <;> simp [hu, hw, eq_comm, huw_ne]
            rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
            by_cases hu : D = uG₁ <;> by_cases hw : D = wG₁ <;> simp [hu, hw]
          rw [hf₃₁_eq, mDivA_add, hdiv_delta C, hk₃_sum]
          by_cases hCu : C = uG₁
          · subst hCu; simp [huw_ne]
          · by_cases hCw : C = wG₁
            · subst hCw
              have hsum_uw : mDivA G₁ f₃₀ uG₁ + mDivA G₁ f₃₀ wG₁ = mDivA G₂ f₃' u₂ := by
                have h2s := mDivA_contract_eq_sum T f₃' u₂
                have h2s_eq : ∑ x ∈ mComp G T u, mDivA G (fun e => if h : e ∉ T then f₃' ⟨e, h⟩ else 0) x =
                    ∑ x ∈ insert u HV, mDivA G (fun e => if h : e ∉ T then f₃' ⟨e, h⟩ else 0) x := by
                  rw [hcomp_T_u]
                have h1u := mDivA_contract_eq_sum H f₃₀ uG₁
                have h1u_eq : ∑ x ∈ mComp G H u, mDivA G (fun e => if h : e ∉ H then f₃₀ ⟨e, h⟩ else 0) x =
                    mDivA G (fun e => if h : e ∉ H then f₃₀ ⟨e, h⟩ else 0) u := by
                  rw [hcomp_H_out u hu_nHV, Finset.sum_singleton]
                have h1w := mDivA_contract_eq_sum H f₃₀ wG₁
                have h1w_eq : ∑ x ∈ mComp G H x₁, mDivA G (fun e => if h : e ∉ H then f₃₀ ⟨e, h⟩ else 0) x =
                    ∑ x ∈ HV, mDivA G (fun e => if h : e ∉ H then f₃₀ ⟨e, h⟩ else 0) x := by
                  rw [hcomp_H_HV x₁ hx₁HV]
                have hf_eq : (fun e => if h : e ∉ H then f₃₀ ⟨e, h⟩ else 0) =
                    fun e => if h : e ∉ T then f₃' ⟨e, h⟩ else 0 := by
                  funext e; by_cases h1 : e ∉ H
                  · by_cases h2 : e ∉ T <;> simp [f₃₀, h1, h2]
                  · have h2 : e ∈ T := Finset.mem_union_left S (not_not.mp h1)
                    simp [h1, h2]
                rw [hf_eq] at h1u h1w h1u_eq h1w_eq
                rw [h1u.trans h1u_eq, h1w.trans h1w_eq, h2s.trans h2s_eq, Finset.sum_insert hu_nHV]
              rw [hf₃'_flow u₂] at hsum_uw
              have hw_val : mDivA G₁ f₃₀ wG₁ = -mDivA G₁ f₃₀ uG₁ := eq_neg_of_add_eq_zero_right hsum_uw
              simp [huw_ne.symm, hw_val]
            · simp only [hCu, hCw, ↓reduceIte, sub_self, add_zero]
              have hC_img : C.1 ∈ Finset.image (mComp G H) Finset.univ :=
                (C : {S : Finset V // S ∈ mComps G H}).2
              rcases Finset.mem_image.mp hC_img with ⟨z, _, hz⟩
              have hC_out : ∀ y ∈ C.1, y ∉ insert u HV := by
                intro y hy hmem
                rcases Finset.mem_insert.mp hmem with rfl | hyHV
                · apply hCu; apply Subtype.ext
                  rw [← hz] at hy ⊢
                  exact mComp_eq_of_reach (mem_mComp.mp hy)
                · apply hCw; apply Subtype.ext
                  rw [← hz] at hy ⊢
                  exact (mComp_eq_of_reach (mem_mComp.mp hy)).trans
                    ((hcomp_H_HV y hyHV).trans (hcomp_H_HV x₁ hx₁HV).symm)
              have hz_out : z ∉ insert u HV := hC_out z (hz ▸ self_mem_mComp G H z)
              have hC_sing : C.1 = {z} := by
                rw [← hz]; exact hcomp_H_out z (fun h => hz_out (Finset.mem_insert_of_mem h))
              have h1s := mDivA_contract_eq_sum H f₃₀ C
              rw [hC_sing, Finset.sum_singleton] at h1s
              have h2s := mDivA_contract_eq_sum T f₃'
                ⟨mComp G T z, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
              have h2s_eq : ∑ x ∈ mComp G T z, mDivA G (fun e => if h : e ∉ T then f₃' ⟨e, h⟩ else 0) x =
                  mDivA G (fun e => if h : e ∉ T then f₃' ⟨e, h⟩ else 0) z := by
                rw [hcomp_T_out z hz_out, Finset.sum_singleton]
              have hf_eq : (fun e => if h : e ∉ H then f₃₀ ⟨e, h⟩ else 0) =
                  fun e => if h : e ∉ T then f₃' ⟨e, h⟩ else 0 := by
                funext e; by_cases h1 : e ∉ H
                · by_cases h2 : e ∉ T <;> simp [f₃₀, h1, h2]
                · have h2 : e ∈ T := Finset.mem_union_left S (not_not.mp h1)
                  simp [h1, h2]
              rw [hf_eq] at h1s
              rw [h1s, ← h2s.trans h2s_eq, hf₃'_flow _]
        -- Step B: Extend `f₃₁` from `G₁ = G / H` to `G` (DeVos–Nurse Observation 1).
        obtain ⟨f₃, hf₃_flow, hf₃_ext⟩ := exists_flow_extending_contract G H f₃₁ hf₃₁_flow
        -- Step C: Extend `f₂'` to `G` by setting `f₂ = 0` on `S` and `f₂ = 1` on `H` (adding `h`).
        let f₂₀ : E → ZMod 2 := fun e => if h : e ∉ T then f₂' ⟨e, h⟩ else 0
        have hf₂₀_flow : IsMAFlow G f₂₀ := by
          intro y
          by_cases hy : y ∈ insert u HV
          · unfold mDivA
            have hfu : ∑ e ∈ Finset.univ.filter (fun e => G.u e = y), f₂₀ e = 0 :=
              Finset.sum_eq_zero fun e he => by
                by_cases hnt : e ∉ T
                · simp only [f₂₀, hnt]
                  apply hzero' ⟨e, hnt⟩
                  left; apply Subtype.ext
                  change mComp G T (G.u e) = mComp G T u
                  rw [(Finset.mem_filter.mp he).2]
                  have hyT : y ∈ mComp G T u := by rw [hcomp_T_u]; exact hy
                  exact mComp_eq_of_reach (mReach_symm (mem_mComp.mp hyT))
                · simp [f₂₀, hnt]
            have hfv : ∑ e ∈ Finset.univ.filter (fun e => G.v e = y), f₂₀ e = 0 :=
              Finset.sum_eq_zero fun e he => by
                by_cases hnt : e ∉ T
                · simp only [f₂₀, hnt]
                  apply hzero' ⟨e, hnt⟩
                  right; apply Subtype.ext
                  change mComp G T (G.v e) = mComp G T u
                  rw [(Finset.mem_filter.mp he).2]
                  have hyT : y ∈ mComp G T u := by rw [hcomp_T_u]; exact hy
                  exact mComp_eq_of_reach (mReach_symm (mem_mComp.mp hyT))
                · simp [f₂₀, hnt]
            rw [hfu, hfv, sub_self]
          · have h2s := mDivA_contract_eq_sum T f₂'
              ⟨mComp G T y, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
            have h2s_eq : ∑ x ∈ mComp G T y, mDivA G (fun e => if h : e ∉ T then f₂' ⟨e, h⟩ else 0) x =
                mDivA G f₂₀ y := by
              rw [hcomp_T_out y hy, Finset.sum_singleton]
            rw [← h2s.trans h2s_eq, hf₂'_flow _]
        let f₂ : E → ZMod 2 := fun e => f₂₀ e + h e
        refine ⟨f₂, f₃, isMAFlow_add hf₂₀_flow h_flow, hf₃_flow, fun e => ?_, fun e hinc => ?_⟩
        · by_cases heH : e ∈ H
          · left
            have heT : e ∈ T := Finset.mem_union_left S heH
            simp [f₂, f₂₀, heT, h_eq e, heH]
          · by_cases heS : e ∈ S
            · right
              have hS₁_mem : (⟨e, heH⟩ : {e : E // e ∉ H}) ∈ S₁ :=
                Finset.mem_image.mpr ⟨⟨e, heS⟩, Finset.mem_attach _ _, rfl⟩
              rw [hf₃_ext e heH]
              simp only [f₃₁, hS₁_mem, ↓reduceIte]
              split_ifs
              · exact hk₃_nz _ hS₁_mem
              · exact neg_ne_zero.mpr (hk₃_nz _ hS₁_mem)
            · have heT : e ∉ T := by simp [T, heH, heS]
              rw [hf₃_ext e heH]
              have hS₁_nmem : (⟨e, heH⟩ : {e : E // e ∉ H}) ∉ S₁ := fun hm => by
                rcases Finset.mem_image.mp hm with ⟨e', _, heq⟩
                have : e'.1 = e := congrArg Subtype.val heq
                exact heS (this ▸ e'.2)
              simpa [f₂, f₂₀, f₃₁, f₃₀, h_eq e, heH, heT, hS₁_nmem] using hnz' ⟨e, heT⟩
        · have he_nH : e ∉ H := fun hm => by
            rcases hinc with hu | hv
            · exact (hH_no_u e hm).1 hu
            · exact (hH_no_u e hm).2 hv
          have hf₂₀_0 : f₂₀ e = 0 := by
            by_cases hnt : e ∉ T
            · simp only [f₂₀, hnt]
              apply hzero' ⟨e, hnt⟩
              rcases hinc with hu | hv
              · exact Or.inl (Subtype.ext (by change mComp G T (G.u e) = mComp G T u; rw [hu]))
              · exact Or.inr (Subtype.ext (by change mComp G T (G.v e) = mComp G T u; rw [hv]))
            · simp [f₂₀, hnt]
          simp [f₂, hf₂₀_0, h_eq e, he_nH]

/-- **Seymour's 6-Flow Theorem (1981) for `2`-Edge-Connected Multigraphs (via DeVos–Nurse 2025):**
Every finite `2`-edge-connected multigraph admits a nowhere-zero integer `6`-flow
(`1 ≤ |φ e| ≤ 5`). -/
theorem two_edge_connected_has_nz_six_flow (G : FiniteMultigraph V E)
    (h2 : IsTwoEdgeConnected G) :
    ∃ φ : E → ℤ, IsNowhereZeroKFlow G 6 φ := by
  by_cases hV : Nonempty V
  · obtain ⟨u⟩ := hV
    obtain ⟨f₂, f₃, hf₂, hf₃, hnz, _⟩ :=
      devos_nurse_nowhere_zero_z2_z3_flow (Fintype.card V) G rfl h2 u
    exact nz_prod_zmod_implies_nz_mul_flow G (by norm_num) (by norm_num) f₂ f₃ hf₂ hf₃ hnz
  · refine ⟨fun e => (hV ⟨G.u e⟩).elim, fun x => (hV ⟨x⟩).elim, fun e => (hV ⟨G.u e⟩).elim⟩

/-- **Seymour's 6-Flow Theorem (1981) for Arbitrary Bridgeless Multigraphs:**
Every finite bridgeless multigraph (possibly disconnected, parallel edges and self-loops allowed)
admits a nowhere-zero integer `6`-flow (`1 ≤ |φ e| ≤ 5`). -/
theorem bridgeless_has_nz_six_flow (G : FiniteMultigraph V E) (hbr : IsBridgeless G) :
    ∃ φ : E → ℤ, IsNowhereZeroKFlow G 6 φ := by
  have hcomp_flow : ∀ C : Finset V, C ∈ mComps G Finset.univ →
      ∃ φC : {e : E // G.u e ∈ C ∧ G.v e ∈ C} → ℤ,
        IsNowhereZeroKFlow (restrictVerts G C) 6 φC := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨x₀, _, rfl⟩
    exact two_edge_connected_has_nz_six_flow (restrictVerts G (mComp G Finset.univ x₀))
      (isTwoEdgeConnected_restrictComp hbr x₀)
  choose φC hφC using hcomp_flow
  have hsame : ∀ e : E, G.u e ∈ mComp G Finset.univ (G.u e) ∧
      G.v e ∈ mComp G Finset.univ (G.u e) := fun e =>
    ⟨self_mem_mComp G Finset.univ (G.u e),
     mem_mComp.mpr (Relation.ReflTransGen.single ⟨e, Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩)⟩
  let φ : E → ℤ := fun e =>
    φC (mComp G Finset.univ (G.u e)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ⟨e, hsame e⟩
  refine ⟨φ, fun x => ?_, fun e => ?_⟩
  · let Cx := mComp G Finset.univ x
    have hCx : Cx ∈ mComps G Finset.univ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have h0 := (hφC Cx hCx).1 ⟨x, self_mem_mComp G Finset.univ x⟩
    have hsum_eq : ∀ (p : E → V), (∀ e, p e = x → G.u e ∈ Cx ∧ G.v e ∈ Cx) →
        ∑ e ∈ Finset.univ.filter (fun e => p e = x), φ e =
        ∑ e' ∈ Finset.univ.filter (fun e' : {e : E // G.u e ∈ Cx ∧ G.v e ∈ Cx} => p e'.1 = x),
          φC Cx hCx e' := by
      intro p hp
      refine Finset.sum_bij
        (fun e he => ⟨e, hp e (Finset.mem_filter.mp he).2⟩)
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun e' he' => ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he').2⟩,
          Subtype.ext rfl⟩)
        (fun e he => by
          have hcomp_eq : mComp G Finset.univ (G.u e) = Cx :=
            mComp_eq_of_reach (mReach_symm (mem_mComp.mp (hp e (Finset.mem_filter.mp he).2).1))
          have hφ_eq : ∀ (C₁ C₂ : Finset V) (h₁ : C₁ ∈ mComps G Finset.univ)
              (h₂ : C₂ ∈ mComps G Finset.univ), C₁ = C₂ →
              ∀ (e₁ : {e : E // G.u e ∈ C₁ ∧ G.v e ∈ C₁})
                (e₂ : {e : E // G.u e ∈ C₂ ∧ G.v e ∈ C₂}), e₁.1 = e₂.1 →
              φC C₁ h₁ e₁ = φC C₂ h₂ e₂ := by
            rintro C₁ _ h₁ _ rfl e₁ e₂ hval
            have : e₁ = e₂ := Subtype.ext hval
            rw [this]
          exact hφ_eq _ _ _ _ hcomp_eq ⟨e, hsame e⟩ ⟨e, hp e (Finset.mem_filter.mp he).2⟩ rfl)
    have hpu : ∀ e, G.u e = x → G.u e ∈ Cx ∧ G.v e ∈ Cx := fun e hu =>
      ⟨hu.symm ▸ self_mem_mComp G Finset.univ x,
       by have h := (hsame e).2; rw [hu] at h; exact h⟩
    have hpv : ∀ e, G.v e = x → G.u e ∈ Cx ∧ G.v e ∈ Cx := fun e hv =>
      ⟨mem_mComp.mpr (Relation.ReflTransGen.single ⟨e, Finset.mem_univ _, Or.inr ⟨rfl, hv⟩⟩),
       hv.symm ▸ self_mem_mComp G Finset.univ x⟩
    unfold mDiv
    rw [hsum_eq G.u hpu, hsum_eq G.v hpv]
    convert h0 using 1
    unfold mDiv restrictVerts
    congr 1 <;> (congr 1; ext e'; simp [Subtype.ext_iff])
  · exact (hφC (mComp G Finset.univ (G.u e))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))).2 ⟨e, hsame e⟩

/-- **Jaeger's 8-Flow Theorem (1979) (corollary of Seymour's 6-flow theorem):**
Every finite bridgeless multigraph admits a nowhere-zero integer `8`-flow. -/
theorem bridgeless_has_nz_eight_flow (G : FiniteMultigraph V E) (hbr : IsBridgeless G) :
    ∃ φ : E → ℤ, IsNowhereZeroKFlow G 8 φ := by
  obtain ⟨φ, hcirc, hbd⟩ := bridgeless_has_nz_six_flow G hbr
  exact ⟨φ, hcirc, fun e => ⟨(hbd e).1, le_trans (hbd e).2 (by norm_num)⟩⟩

/-- **Jaeger's `(ZMod 2)³`-Flow Theorem (corollary of Seymour's 6-flow + Tutte equivalence):**
Every finite bridgeless multigraph admits a nowhere-zero `ZMod 2 × ZMod 2 × ZMod 2`-flow. -/
theorem bridgeless_has_nz_z2_cubed_flow (G : FiniteMultigraph V E) (hbr : IsBridgeless G) :
    ∃ f : E → ZMod 2 × ZMod 2 × ZMod 2, IsNowhereZeroAFlow G f := by
  have hcard : Fintype.card (ZMod 2 × ZMod 2 × ZMod 2) = 8 := by
    simp [Fintype.card_prod, ZMod.card]
  rw [← exists_nz_intFlow_iff_groupFlow G (ZMod 2 × ZMod 2 × ZMod 2), hcard]
  exact bridgeless_has_nz_eight_flow G hbr

end DeVosNurseSixFlow

/-! ## Section 5: Hoffman Circulation, Jaeger Cut-Balanced Equivalence, Exact-Ceiling Directed-Cut Transversal Packing & SCO Reformulations -/

section HoffmanAndCLR

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **Integral Directed Demand-Flow Theorem** (via `DirectedConnectivity.maxFlow_minCut_integral`):
A demand vector `b : V → ℤ` is realized by an integral flow `0 ≤ g ≤ cap` on a `MultiDigraph`
if and only if `∑ v, b v = 0` and `∑ v ∈ U, b v ≤ ∑ a ∈ outArcs D U, cap a` for every `U ⊆ V`. -/
theorem exists_directed_demand_flow_iff (D : MultiDigraph V A) (cap : A → ℕ) (b : V → ℤ) :
    (∃ g : A → ℕ, (∀ a : A, g a ≤ cap a) ∧ (∀ v : V, CutFlow.div D (fun a => (g a : ℤ)) v = b v)) ↔
      (∑ v : V, b v = 0) ∧
      (∀ U : Finset V, ∑ v ∈ U, b v ≤ (cutCap D cap U : ℤ)) := by
  constructor
  · rintro ⟨g, hcap, hdiv⟩
    refine ⟨?_, ?_⟩
    · have hcongr : ∑ v : V, b v = ∑ v : V, CutFlow.div D (fun a => (g a : ℤ)) v :=
        Finset.sum_congr rfl fun v _ => (hdiv v).symm
      rw [hcongr, sum_div_univ]
    · intro U
      have hcongr : ∑ v ∈ U, b v = ∑ v ∈ U, CutFlow.div D (fun a => (g a : ℤ)) v :=
        Finset.sum_congr rfl fun v _ => (hdiv v).symm
      rw [hcongr, sum_div_eq_sub]
      have h1 : ∑ a ∈ outArcs D U, (g a : ℤ) ≤ ∑ a ∈ outArcs D U, (cap a : ℤ) :=
        Finset.sum_le_sum fun a _ => Int.ofNat_le.mpr (hcap a)
      have h2 : (0 : ℤ) ≤ ∑ a ∈ inArcs D U, (g a : ℤ) :=
        Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
      have hcc : (cutCap D cap U : ℤ) = ∑ a ∈ outArcs D U, (cap a : ℤ) := by
        simp [cutCap, dicut]
      linarith
  · rintro ⟨hsum0, hcut⟩
    let VAug := Option (Option V)
    let srcV : VAug := none
    let snkV : VAug := some none
    let embV : V → VAug := fun x => some (some x)
    let AAug := A ⊕ V ⊕ V
    let DAug : MultiDigraph VAug AAug :=
      { src := fun a => match a with
          | Sum.inl e => embV (D.src e)
          | Sum.inr (Sum.inl _) => srcV
          | Sum.inr (Sum.inr x) => embV x
        tgt := fun a => match a with
          | Sum.inl e => embV (D.tgt e)
          | Sum.inr (Sum.inl x) => embV x
          | Sum.inr (Sum.inr _) => snkV
        loopless := fun a h => by
          rcases a with e | x | x
          · exact D.loopless e (Option.some.inj (Option.some.inj h))
          · simp [srcV, embV] at h
          · cases h }
    let capAug : AAug → ℕ := fun a => match a with
      | Sum.inl e => cap e
      | Sum.inr (Sum.inl x) => (b x).toNat
      | Sum.inr (Sum.inr x) => (-b x).toNat
    have hst : srcV ≠ snkV := by simp [srcV, snkV]
    obtain ⟨f, S, hf, hsrcS, hsnkS, hmfmc⟩ :=
      DATG.Core.DirectedConnectivity.maxFlow_minCut_integral DAug capAug hst
    let Bpos : ℕ := ∑ x : V, (b x).toNat
    let Bneg : ℕ := ∑ x : V, (-b x).toNat
    have hB_eq : Bpos = Bneg := by
      have h : (Bpos : ℤ) - (Bneg : ℤ) = ∑ x : V, b x := by
        simp only [Bpos, Bneg, Nat.cast_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by omega
      rw [hsum0] at h; omega
    have hcap_src : cutCap DAug capAug {srcV} = Bpos := by
      have hEq : dicut DAug {srcV} = Finset.univ.image (fun x : V => (Sum.inr (Sum.inl x) : AAug)) := by
        ext a; simp only [dicut, mem_outArcs, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and]
        rcases a with e | x | x
        · simp [DAug, srcV, embV]
        · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => by simp [DAug, srcV, embV]⟩
        · exact ⟨fun ⟨h1, _⟩ => by simp [DAug, srcV, embV] at h1, fun ⟨_, hy⟩ => by cases hy⟩
      rw [cutCap, hEq, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))]
    have hval_le : DATG.Core.DirectedConnectivity.flowVal DAug srcV f ≤ (Bpos : ℤ) := by
      have h := DATG.Core.DirectedConnectivity.stFlow_le_cutCap hf
        (Finset.mem_singleton_self srcV) (by simp [hst.symm])
      rwa [hcap_src] at h
    have hcut_ge : (Bpos : ℤ) ≤ (cutCap DAug capAug S : ℤ) := by
      let U : Finset V := Finset.univ.filter fun x => embV x ∈ S
      let Asrc : Finset AAug := (Finset.univ \ U).image (fun x : V => (Sum.inr (Sum.inl x) : AAug))
      let Asnk : Finset AAug := U.image (fun x : V => (Sum.inr (Sum.inr x) : AAug))
      let Aarc : Finset AAug := (outArcs D U).image (fun e : A => (Sum.inl e : AAug))
      have hd1 : Disjoint Asrc Asnk := by
        rw [Finset.disjoint_left]; intro a h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      have hd2 : Disjoint (Asrc ∪ Asnk) Aarc := by
        rw [Finset.disjoint_left]; intro a h1 h2
        rcases Finset.mem_union.mp h1 with h1 | h1 <;>
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩ <;>
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩ <;> cases h
      have hcut_eq : dicut DAug S = (Asrc ∪ Asnk) ∪ Aarc := by
        ext a; simp only [dicut, mem_outArcs, Finset.mem_union, Asrc, Asnk, Aarc,
          Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter, U]
        rcases a with e | x | x
        · constructor
          · rintro ⟨h1, h2⟩; exact Or.inr ⟨e, ⟨h1, h2⟩, rfl⟩
          · rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨e', ⟨h1, h2⟩, h⟩)
            · cases h
            · cases h
            · cases h; exact ⟨h1, h2⟩
        · constructor
          · rintro ⟨_, h2⟩; exact Or.inl (Or.inl ⟨x, h2, rfl⟩)
          · rintro ((⟨x', hx', h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩)
            · cases h; exact ⟨hsrcS, hx'⟩
            · cases h
            · cases h
        · constructor
          · rintro ⟨h1, _⟩; exact Or.inl (Or.inr ⟨x, h1, rfl⟩)
          · rintro ((⟨_, _, h⟩ | ⟨x', hx', h⟩) | ⟨_, _, h⟩)
            · cases h
            · cases h; exact ⟨hx', hsnkS⟩
            · cases h
      have hsum_cut : cutCap DAug capAug S =
          (∑ x ∈ Finset.univ \ U, (b x).toNat) +
          (∑ x ∈ U, (-b x).toNat) +
          cutCap D cap U := by
        rw [cutCap, hcut_eq, Finset.sum_union hd2, Finset.sum_union hd1,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h)),
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h)),
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        rfl
      rw [hsum_cut]
      have hB_split : (Bpos : ℤ) = (∑ x ∈ Finset.univ \ U, ((b x).toNat : ℤ)) +
          (∑ x ∈ U, ((b x).toNat : ℤ)) := by
        dsimp only [Bpos]; rw [Nat.cast_sum]
        rw [← Finset.sum_union (disjoint_sdiff_self_left (x := U) (y := Finset.univ)),
          Finset.sdiff_union_of_subset (Finset.subset_univ U)]
      have hU_diff : (∑ x ∈ U, ((b x).toNat : ℤ)) - (∑ x ∈ U, ((-b x).toNat : ℤ)) = ∑ x ∈ U, b x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by omega
      have hcU := hcut U
      push_cast; linarith
    have hval_eq : DATG.Core.DirectedConnectivity.flowVal DAug srcV f = (Bpos : ℤ) := by omega
    have hsrc_sat : ∀ x : V, f (Sum.inr (Sum.inl x)) = (b x).toNat := by
      have hout : outArcs DAug {srcV} = Finset.univ.image (fun x : V => (Sum.inr (Sum.inl x) : AAug)) := by
        ext a; simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
        rcases a with e | x | x
        · simp [DAug, srcV, embV]
        · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => by simp [DAug, srcV, embV]⟩
        · exact ⟨fun ⟨h1, _⟩ => by simp [DAug, srcV, embV] at h1, fun ⟨_, hy⟩ => by cases hy⟩
      have hin : inArcs DAug {srcV} = ∅ := by
        ext a; simp only [mem_inArcs, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rcases a with e | x | x <;> simp [DAug, srcV, embV]
      have hfv : ∑ x : V, (f (Sum.inr (Sum.inl x)) : ℤ) = ∑ x : V, ((b x).toNat : ℤ) := by
        unfold DATG.Core.DirectedConnectivity.flowVal CutFlow.div at hval_eq
        rw [hout, hin, Finset.sum_empty, sub_zero,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h))] at hval_eq
        simpa [Bpos] using hval_eq
      intro x
      by_contra hne
      have hlt : (f (Sum.inr (Sum.inl x)) : ℤ) < ((b x).toNat : ℤ) :=
        lt_of_le_of_ne (Int.ofNat_le.mpr (hf.1 _)) (fun h => hne (Int.ofNat.inj h))
      have hlt_sum := Finset.sum_lt_sum (fun y _ => Int.ofNat_le.mpr (hf.1 (Sum.inr (Sum.inl y))))
        ⟨x, Finset.mem_univ x, hlt⟩
      have hcap_eq : ∀ y : V, (capAug (Sum.inr (Sum.inl y)) : ℤ) = ((b y).toNat : ℤ) := fun _ => rfl
      simp_rw [hcap_eq] at hlt_sum
      omega
    have hsnk_sat : ∀ x : V, f (Sum.inr (Sum.inr x)) = (-b x).toNat := by
      have hout : outArcs DAug {snkV} = ∅ := by
        ext a; simp only [mem_outArcs, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rcases a with e | x | x
        · exact fun ⟨h1, _⟩ => by dsimp [DAug, srcV, snkV, embV] at h1; cases h1
        · exact fun ⟨h1, _⟩ => by dsimp [DAug, srcV, snkV, embV] at h1; cases h1
        · exact fun ⟨h1, _⟩ => by dsimp [DAug, srcV, snkV, embV] at h1; cases h1
      have hin : inArcs DAug {snkV} = Finset.univ.image (fun x : V => (Sum.inr (Sum.inr x) : AAug)) := by
        ext a; simp only [mem_inArcs, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
        rcases a with e | x | x
        · exact ⟨fun ⟨_, h2⟩ => (by dsimp [DAug, snkV, embV] at h2; cases h2), fun ⟨_, hy⟩ => by cases hy⟩
        · exact ⟨fun ⟨_, h2⟩ => (by dsimp [DAug, snkV, embV] at h2; cases h2), fun ⟨_, hy⟩ => by cases hy⟩
        · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => ⟨(by intro h; dsimp [DAug, snkV, embV] at h; cases h), rfl⟩⟩
      have hsum_snk : CutFlow.div DAug (fun a => (f a : ℤ)) snkV = -(Bpos : ℤ) := by
        have htot := sum_div_univ DAug (fun a => (f a : ℤ))
        have hpair : ∑ v : VAug, CutFlow.div DAug (fun a => (f a : ℤ)) v =
            CutFlow.div DAug (fun a => (f a : ℤ)) srcV +
            CutFlow.div DAug (fun a => (f a : ℤ)) snkV := by
          rw [Finset.sum_eq_add srcV snkV hst]
          · intro v _ hvs; exact hf.2 v hvs.1 hvs.2
          · intro h; exact (h (Finset.mem_univ _)).elim
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hpair] at htot
        have : CutFlow.div DAug (fun a => (f a : ℤ)) srcV = (Bpos : ℤ) := hval_eq
        linarith
      have hfv : ∑ x : V, (f (Sum.inr (Sum.inr x)) : ℤ) = ∑ x : V, ((-b x).toNat : ℤ) := by
        unfold CutFlow.div at hsum_snk
        rw [hout, hin, Finset.sum_empty, zero_sub,
          Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))] at hsum_snk
        have : ∑ x : V, (f (Sum.inr (Sum.inr x)) : ℤ) = (Bneg : ℤ) := by
          rw [← hB_eq]; linarith
        simpa [Bneg] using this
      intro x
      by_contra hne
      have hlt : (f (Sum.inr (Sum.inr x)) : ℤ) < ((-b x).toNat : ℤ) :=
        lt_of_le_of_ne (Int.ofNat_le.mpr (hf.1 _)) (fun h => hne (Int.ofNat.inj h))
      have hlt_sum := Finset.sum_lt_sum (fun y _ => Int.ofNat_le.mpr (hf.1 (Sum.inr (Sum.inr y))))
        ⟨x, Finset.mem_univ x, hlt⟩
      have hcap_eq : ∀ y : V, (capAug (Sum.inr (Sum.inr y)) : ℤ) = ((-b y).toNat : ℤ) := fun _ => rfl
      simp_rw [hcap_eq] at hlt_sum
      omega
    refine ⟨fun a => f (Sum.inl a), fun a => hf.1 (Sum.inl a), fun x => ?_⟩
    have h0 := hf.2 (embV x) (by intro h; dsimp [srcV, embV] at h; cases h)
      (by intro h; dsimp [snkV, embV] at h; cases h)
    have hout_eq : outArcs DAug {embV x} =
        ((outArcs D {x}).image (fun e : A => (Sum.inl e : AAug))) ∪ {Sum.inr (Sum.inr x)} := by
      ext a; simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_union, Finset.mem_image]
      rcases a with e | y | y
      · constructor
        · rintro ⟨h1, h2⟩
          exact Or.inl ⟨e, ⟨Option.some.inj (Option.some.inj h1), fun h => h2 (congrArg embV h)⟩, rfl⟩
        · rintro (⟨e', he', h⟩ | h)
          · cases h; rcases he' with ⟨h1, h2⟩
            exact ⟨congrArg embV h1, fun h => h2 (Option.some.inj (Option.some.inj h))⟩
          · cases h
      · constructor
        · rintro ⟨h1, _⟩; dsimp [DAug, srcV, embV] at h1; cases h1
        · rintro (⟨_, _, h⟩ | h) <;> cases h
      · constructor
        · rintro ⟨h1, _⟩; right; congr 2; exact Option.some.inj (Option.some.inj h1)
        · rintro (⟨_, _, h⟩ | h)
          · cases h
          · cases h; exact ⟨rfl, (by intro h; dsimp [DAug, snkV, embV] at h; cases h)⟩
    have hin_eq : inArcs DAug {embV x} =
        ((inArcs D {x}).image (fun e : A => (Sum.inl e : AAug))) ∪ {Sum.inr (Sum.inl x)} := by
      ext a; simp only [mem_inArcs, Finset.mem_singleton, Finset.mem_union, Finset.mem_image]
      rcases a with e | y | y
      · constructor
        · rintro ⟨h1, h2⟩
          exact Or.inl ⟨e, ⟨fun h => h1 (congrArg embV h), Option.some.inj (Option.some.inj h2)⟩, rfl⟩
        · rintro (⟨e', he', h⟩ | h)
          · cases h; rcases he' with ⟨h1, h2⟩
            exact ⟨fun h => h1 (Option.some.inj (Option.some.inj h)), congrArg embV h2⟩
          · cases h
      · constructor
        · rintro ⟨_, h2⟩; right; congr 2; exact Option.some.inj (Option.some.inj h2)
        · rintro (⟨_, _, h⟩ | h)
          · cases h
          · cases h; exact ⟨(by intro h; dsimp [DAug, srcV, embV] at h; cases h), rfl⟩
      · constructor
        · rintro ⟨_, h2⟩; dsimp [DAug, snkV, embV] at h2; cases h2
        · rintro (⟨_, _, h⟩ | h) <;> cases h
    have hd_out : Disjoint ((outArcs D {x}).image (fun e : A => (Sum.inl e : AAug))) {Sum.inr (Sum.inr x)} := by
      rw [Finset.disjoint_singleton_right]; intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
    have hd_in : Disjoint ((inArcs D {x}).image (fun e : A => (Sum.inl e : AAug))) {Sum.inr (Sum.inl x)} := by
      rw [Finset.disjoint_singleton_right]; intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
    unfold CutFlow.div at h0 ⊢
    rw [hout_eq, hin_eq, Finset.sum_union hd_out, Finset.sum_union hd_in,
      Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
      hsrc_sat x, hsnk_sat x] at h0
    dsimp only at h0 ⊢
    have hbx : ((b x).toNat : ℤ) - ((-b x).toNat : ℤ) = b x := by omega
    linarith

/-- **Hoffman's Integral Circulation Theorem (1960):**
Given integer bounds `l ≤ u : A → ℤ` on a finite directed multigraph `D`, there exists an integral
circulation `f : A → ℤ` with `l a ≤ f a ≤ u a` if and only if
`∑_{a ∈ δ⁻(U)} l a ≤ ∑_{a ∈ δ⁺(U)} u a` for every vertex subset `U ⊆ V`. -/
theorem hoffman_circulation_iff (D : MultiDigraph V A) (l u : A → ℤ) (hlu : ∀ a, l a ≤ u a) :
    (∃ f : A → ℤ, (∀ v : V, CutFlow.div D f v = 0) ∧ (∀ a : A, l a ≤ f a ∧ f a ≤ u a)) ↔
      ∀ U : Finset V, ∑ a ∈ inArcs D U, l a ≤ ∑ a ∈ outArcs D U, u a := by
  constructor
  · rintro ⟨f, hcirc, hbd⟩ U
    have h0 : ∑ v ∈ U, CutFlow.div D f v = 0 := Finset.sum_eq_zero fun v _ => hcirc v
    rw [sum_div_eq_sub] at h0
    have h1 : ∑ a ∈ inArcs D U, l a ≤ ∑ a ∈ inArcs D U, f a :=
      Finset.sum_le_sum fun a _ => (hbd a).1
    have h2 : ∑ a ∈ outArcs D U, f a ≤ ∑ a ∈ outArcs D U, u a :=
      Finset.sum_le_sum fun a _ => (hbd a).2
    linarith
  · intro hcut
    let cap : A → ℕ := fun a => (u a - l a).toNat
    let b : V → ℤ := fun v => -CutFlow.div D l v
    have hsum0 : ∑ v : V, b v = 0 := by
      dsimp only [b]; rw [Finset.sum_neg_distrib, sum_div_univ, neg_zero]
    have hcut_b : ∀ U : Finset V, ∑ v ∈ U, b v ≤ (cutCap D cap U : ℤ) := by
      intro U
      dsimp only [b]; rw [Finset.sum_neg_distrib, sum_div_eq_sub]
      have hcc : (cutCap D cap U : ℤ) = ∑ a ∈ outArcs D U, (u a - l a) := by
        simp only [cutCap, dicut, Nat.cast_sum]
        exact Finset.sum_congr rfl fun a _ => by have := hlu a; dsimp only [cap]; omega
      rw [hcc, Finset.sum_sub_distrib]
      linarith [hcut U]
    obtain ⟨g, hg_cap, hg_div⟩ := (exists_directed_demand_flow_iff D cap b).mpr ⟨hsum0, hcut_b⟩
    refine ⟨fun a => l a + (g a : ℤ), fun v => ?_, fun a => ?_⟩
    · rw [div_add, hg_div v]; dsimp only [b]; abel
    · have hc := hg_cap a
      have hl := hlu a
      dsimp only [cap] at hc ⊢; omega

/-- A directed multigraph is `r`-cut-balanced (for rational `r ≥ 2`) if on every proper nonempty
cut `(U, Uᶜ)`, `|δ⁻(U)| ≤ (r - 1) |δ⁺(U)|` and `|δ⁺(U)| ≤ (r - 1) |δ⁻(U)|`. -/
def IsCutBalanced (D : MultiDigraph V A) (r : ℚ) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
    ((inArcs D U).card : ℚ) ≤ (r - 1) * ((outArcs D U).card : ℚ) ∧
    ((outArcs D U).card : ℚ) ≤ (r - 1) * ((inArcs D U).card : ℚ)

omit [DecidableEq A] in
/-- Equivalence with the fractional-share form
`(1 / r) |δ(U)| ≤ |δ⁺(U)| ≤ ((r - 1) / r) |δ(U)|`. -/
lemma isCutBalanced_iff_frac_bounds (D : MultiDigraph V A) {r : ℚ} (hr : 0 < r) :
    IsCutBalanced D r ↔
      ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
        (1 / r) * ((outArcs D U).card + (inArcs D U).card : ℚ) ≤ (outArcs D U).card ∧
        ((outArcs D U).card : ℚ) ≤ ((r - 1) / r) * ((outArcs D U).card + (inArcs D U).card : ℚ) := by
  constructor <;> intro h U hne hnu
  · obtain ⟨h1, h2⟩ := h U hne hnu
    constructor
    · rw [one_div, inv_mul_le_iff₀ hr]; linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
  · obtain ⟨h1, h2⟩ := h U hne hnu
    constructor
    · rw [one_div, inv_mul_le_iff₀ hr] at h1; linarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hr] at h2; linarith

/-- **Jaeger (1979) / Cornuéjols–Liu–Ravi (`arXiv:2311.04337v2`, Lemma 1), Integral Form:**
For integers `0 < p ≤ q`, a finite directed multigraph `D` is `(1 + q / p)`-cut-balanced if and
only if it admits an integral circulation `f : A → ℤ` with `p ≤ f a ≤ q` on every arc. -/
theorem jaeger_cut_balanced_iff_integral_circular_flow (D : MultiDigraph V A)
    {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    IsCutBalanced D (1 + (q : ℚ) / (p : ℚ)) ↔
      ∃ f : A → ℤ, (∀ v : V, CutFlow.div D f v = 0) ∧
        ∀ a : A, (p : ℤ) ≤ f a ∧ f a ≤ (q : ℤ) := by
  have hp_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hsub1 : (1 + (q : ℚ) / (p : ℚ)) - 1 = (q : ℚ) / (p : ℚ) := by ring
  rw [hoffman_circulation_iff D (fun _ => (p : ℤ)) (fun _ => (q : ℤ))
    (fun _ => Int.ofNat_le.mpr hpq)]
  constructor
  · intro hbal U
    by_cases he : U = ∅
    · subst he
      have h1 : inArcs D ∅ = ∅ := by ext a; simp [mem_inArcs]
      have h2 : outArcs D ∅ = ∅ := by ext a; simp [mem_outArcs]
      simp [h1, h2]
    · by_cases hu : U = Finset.univ
      · subst hu
        have h1 : inArcs D Finset.univ = ∅ := by ext a; simp [mem_inArcs]
        have h2 : outArcs D Finset.univ = ∅ := by ext a; simp [mem_outArcs]
        simp [h1, h2]
      · have h1 := (hbal U (Finset.nonempty_iff_ne_empty.mpr he) hu).1
        rw [hsub1, div_mul_eq_mul_div, le_div_iff₀ hp_q] at h1
        have hnat : ((inArcs D U).card : ℤ) * (p : ℤ) ≤ (q : ℤ) * ((outArcs D U).card : ℤ) := by
          exact_mod_cast (by linarith : ((inArcs D U).card : ℚ) * (p : ℚ) ≤ (q : ℚ) * ((outArcs D U).card : ℚ))
        simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hnat
  · intro hhoff U hne hnu
    have h1 := hhoff U
    have h2 := hhoff Uᶜ
    rw [show inArcs D Uᶜ = outArcs D U by rw [inArcs_eq_outArcs_compl, compl_compl],
        show outArcs D Uᶜ = inArcs D U by rw [outArcs_eq_inArcs_compl, compl_compl]] at h2
    simp only [Finset.sum_const, nsmul_eq_mul] at h1 h2
    have h1q : ((inArcs D U).card : ℚ) * (p : ℚ) ≤ (q : ℚ) * ((outArcs D U).card : ℚ) := by
      have : ((inArcs D U).card : ℤ) * (p : ℤ) ≤ (q : ℤ) * ((outArcs D U).card : ℤ) := by linarith
      exact_mod_cast this
    have h2q : ((outArcs D U).card : ℚ) * (p : ℚ) ≤ (q : ℚ) * ((inArcs D U).card : ℚ) := by
      have : ((outArcs D U).card : ℤ) * (p : ℤ) ≤ (q : ℤ) * ((inArcs D U).card : ℤ) := by linarith
      exact_mod_cast this
    rw [hsub1, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hp_q, le_div_iff₀ hp_q]
    exact ⟨h1q, h2q⟩

/-- **Jaeger (1979) / Cornuéjols–Liu–Ravi (`arXiv:2311.04337v2`, Lemma 1), Rational Form:**
For any rational `r ≥ 2`, a finite directed multigraph `D` is `r`-cut-balanced if and only if it
admits a rational circulation `φ : A → ℚ` with `1 ≤ φ a ≤ r - 1` on every arc. -/
theorem jaeger_cut_balanced_iff_circular_flow (D : MultiDigraph V A) {r : ℚ} (hr : 2 ≤ r) :
    IsCutBalanced D r ↔
      ∃ φ : A → ℚ, IsCirculation D φ ∧ ∀ a : A, 1 ≤ φ a ∧ φ a ≤ r - 1 := by
  let p : ℕ := r.den
  have hp : 0 < p := r.den_pos
  have hp_q : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hr_eq : r = (r.num : ℚ) / (p : ℚ) := (Rat.num_div_den r).symm
  have hnum_ge : 2 * (p : ℤ) ≤ r.num := by
    have : (2 : ℚ) * (p : ℚ) ≤ (r.num : ℚ) := by
      have := (le_div_iff₀ hp_q).mp (hr_eq ▸ hr); linarith
    exact_mod_cast this
  let q : ℕ := (r.num - (p : ℤ)).toNat
  have hpq : p ≤ q := by omega
  have hr_pq : r = 1 + (q : ℚ) / (p : ℚ) := by
    rw [hr_eq]
    have hq_cast : (q : ℚ) = (r.num : ℚ) - (p : ℚ) := by
      have hqi : (q : ℤ) = r.num - (p : ℤ) := by dsimp only [q]; omega
      exact_mod_cast hqi
    rw [hq_cast]; field_simp; ring
  constructor
  · intro hbal
    rw [hr_pq] at hbal
    obtain ⟨f, hcirc, hbd⟩ := (jaeger_cut_balanced_iff_integral_circular_flow D hp hpq).mp hbal
    refine ⟨fun a => (f a : ℚ) / (p : ℚ), fun v => ?_, fun a => ?_⟩
    · have hcast : CutFlow.div D (fun a => (f a : ℚ) / (p : ℚ)) v =
          ((CutFlow.div D f v : ℤ) : ℚ) / (p : ℚ) := by
        simp [CutFlow.div, Finset.sum_div, sub_div]
      rw [hcast, hcirc v]; simp
    · have ⟨h1, h2⟩ := hbd a
      have h1q : (p : ℚ) ≤ (f a : ℚ) := by exact_mod_cast h1
      have h2q : (f a : ℚ) ≤ (q : ℚ) := by exact_mod_cast h2
      constructor
      · rw [one_le_div hp_q]; exact h1q
      · rw [hr_pq, div_le_iff₀ hp_q]; have : 1 + (q : ℚ) / (p : ℚ) - 1 = (q : ℚ) / (p : ℚ) := by ring
        rw [this, div_mul_cancel₀ _ (ne_of_gt hp_q)]; exact h2q
  · rintro ⟨φ, hcirc, hbd⟩ U hne hnu
    have h0 : ∑ v ∈ U, CutFlow.div D φ v = 0 := Finset.sum_eq_zero fun v _ => hcirc v
    rw [sum_div_eq_sub] at h0
    have hsum_eq : ∑ a ∈ outArcs D U, φ a = ∑ a ∈ inArcs D U, φ a := sub_eq_zero.mp h0
    have hlo_out : ((outArcs D U).card : ℚ) ≤ ∑ a ∈ outArcs D U, φ a := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := outArcs D U) fun a _ => (hbd a).1
    have hhi_out : ∑ a ∈ outArcs D U, φ a ≤ (r - 1) * ((outArcs D U).card : ℚ) := by
      have hsum := Finset.sum_le_sum (s := outArcs D U) fun a _ => (hbd a).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum; exact hsum
    have hlo_in : ((inArcs D U).card : ℚ) ≤ ∑ a ∈ inArcs D U, φ a := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        Finset.sum_le_sum (s := inArcs D U) fun a _ => (hbd a).1
    have hhi_in : ∑ a ∈ inArcs D U, φ a ≤ (r - 1) * ((inArcs D U).card : ℚ) := by
      have hsum := Finset.sum_le_sum (s := inArcs D U) fun a _ => (hbd a).2
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at hsum; exact hsum
    exact ⟨by linarith, by linarith⟩

/-- Reorient a `FiniteMultigraph` along the signs of an integer circulation `φ` (`φ e ≥ 0` keeps
the reference orientation, `φ e < 0` reverses it) to obtain an `r`-cut-balanced orientation. -/
theorem reorient_of_nz_k_flow_isCutBalanced (G : FiniteMultigraph V A) {k : ℕ} (hk : 2 ≤ k)
    (φ : A → ℤ) (hφ : IsNowhereZeroKFlow G k φ) :
    let D' : MultiDigraph V (NonLoop G) :=
      { src := fun e => if 0 < φ e.1 then G.u e.1 else G.v e.1
        tgt := fun e => if 0 < φ e.1 then G.v e.1 else G.u e.1
        loopless := fun e h => by split_ifs at h <;> [exact e.2 h; exact e.2 h.symm] }
    IsCutBalanced D' (k : ℚ) := by
  intro D'
  have hk_eq : (k : ℚ) = 1 + ((k - 1 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
    simp only [Nat.cast_one, div_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
  rw [hk_eq, jaeger_cut_balanced_iff_integral_circular_flow D' (p := 1) (q := k - 1) (by norm_num) (by omega)]
  refine ⟨fun e => |φ e.1|, fun v => ?_, fun e => ?_⟩
  · have hdiv_eq : CutFlow.div D' (fun e => |φ e.1|) v =
        CutFlow.div G.toMultiDigraph (fun e => φ e.1) v := by
      unfold CutFlow.div
      have hrewrite : ∀ (p : NonLoop G → V) (f : NonLoop G → ℤ),
          ∑ a ∈ Finset.univ.filter (fun a : NonLoop G => p a = v), f a =
          ∑ a : NonLoop G, if p a = v then f a else 0 := fun p f => Finset.sum_filter _ _
      have hout_eq : ∀ (H : MultiDigraph V (NonLoop G)),
          outArcs H {v} = Finset.univ.filter (fun a => H.src a = v) := fun H => by
        ext a; simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, fun ht => H.loopless a (h.trans ht.symm)⟩⟩
      have hin_eq : ∀ (H : MultiDigraph V (NonLoop G)),
          inArcs H {v} = Finset.univ.filter (fun a => H.tgt a = v) := fun H => by
        ext a; simp only [mem_inArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun h => h.2, fun h => ⟨fun hs => H.loopless a (hs.trans h.symm), h⟩⟩
      rw [hout_eq, hin_eq, hout_eq, hin_eq, hrewrite, hrewrite, hrewrite, hrewrite,
        ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hpos : 0 < φ e.1
      · simp [D', FiniteMultigraph.toMultiDigraph, hpos, abs_of_pos hpos]
        by_cases hu : G.u e.1 = v <;> by_cases hv : G.v e.1 = v <;> simp [hu, hv]
      · have hneg : φ e.1 < 0 := by
          have h1 := (hφ.2 e.1).1
          have hne : φ e.1 ≠ 0 := fun h => by simp [h] at h1
          omega
        simp only [D', FiniteMultigraph.toMultiDigraph, hpos, ↓reduceIte, abs_of_neg hneg]
        by_cases hu : G.u e.1 = v <;> by_cases hv : G.v e.1 = v <;> simp [hu, hv]
    rw [hdiv_eq, div_toMultiDigraph G φ v, mDivA_int_eq_mDiv, hφ.1 v]
  · have ⟨h1, h2⟩ := hφ.2 e.1
    exact ⟨h1, by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; exact h2⟩

/-- Every finite bridgeless multigraph admits a `6`-cut-balanced orientation (corollary of
Seymour's 6-flow theorem via DeVos–Nurse 2025). -/
theorem bridgeless_has_cut_balanced_orientation (G : FiniteMultigraph V A) (hbr : IsBridgeless G) :
    ∃ (dir : A → Bool),
      let D' : MultiDigraph V (NonLoop G) :=
        { src := fun e => if dir e.1 then G.u e.1 else G.v e.1
          tgt := fun e => if dir e.1 then G.v e.1 else G.u e.1
          loopless := fun e h => by split_ifs at h <;> [exact e.2 h; exact e.2 h.symm] }
      IsCutBalanced D' 6 := by
  obtain ⟨φ, hφ⟩ := bridgeless_has_nz_six_flow G hbr
  exact ⟨fun e => decide (0 < φ e), by
    simpa [decide_eq_true_iff] using reorient_of_nz_k_flow_isCutBalanced G (by norm_num) φ hφ⟩

/-- Every finite `4`-edge-connected multigraph admits a `4`-cut-balanced orientation (corollary of
Jaeger's 4-flow theorem). -/
theorem four_edge_connected_has_cut_balanced_orientation (G : FiniteMultigraph V A)
    (h4 : IsFourEdgeConnected G) :
    ∃ (dir : A → Bool),
      let D' : MultiDigraph V (NonLoop G) :=
        { src := fun e => if dir e.1 then G.u e.1 else G.v e.1
          tgt := fun e => if dir e.1 then G.v e.1 else G.u e.1
          loopless := fun e h => by split_ifs at h <;> [exact e.2 h; exact e.2 h.symm] }
      IsCutBalanced D' 4 := by
  obtain ⟨φ, hφ⟩ := four_edge_connected_has_nz_four_flow G h4
  exact ⟨fun e => decide (0 < φ e), by
    simpa [decide_eq_true_iff] using reorient_of_nz_k_flow_isCutBalanced G (by norm_num) φ hφ⟩

/-- **Nowhere-Zero Circular `r`-Flow → `⌈τ_dc / r⌉` Directed-Cut Transversal Packing Bridge:**
Direct wrapper around `CutFlow.master_circular_flow_packing`: any rational `r ≥ 2` and
integer/rational circulation `φ` with `1 ≤ |φ a| ≤ r - 1` yields at least `⌈τ_dc(D, 1) / r⌉`
arc-disjoint directed-cut transversals. -/
theorem nz_circular_flow_cut_transversal_packing (D : MultiDigraph V A) (hD : HasDicut D)
    {r : ℚ} (hr : 2 ≤ r) (φ : A → ℚ) (hcirc : IsCirculation D φ)
    (hφ : ∀ a : A, 1 ≤ |φ a| ∧ |φ a| ≤ r - 1) :
    ⌈(tauDC D (fun _ => 1) : ℚ) / r⌉.toNat ≤ nuDJ D (fun _ => 1) :=
  master_circular_flow_packing (fun _ => 1) hD hr φ hcirc (fun a => by simpa using hφ a)

/-- **Unconditional Universal `⌈τ_dc / 6⌉` Directed-Cut Transversal Packing Theorem:**
Every finite directed multigraph `D` with at least one directed cut admits at least
`⌈τ_dc(D, 1) / 6⌉` pairwise arc-disjoint directed-cut transversals (combining Seymour's 6-flow
theorem via DeVos–Nurse 2025 with `CutFlow.master_circular_flow_packing`; zero planarity,
connectivity, or coloring assumptions required). -/
theorem universal_cut_transversal_packing_ceil_sixth (D : MultiDigraph V A) (hD : HasDicut D) :
    ⌈(tauDC D (fun _ => 1) : ℚ) / 6⌉.toNat ≤ nuDJ D (fun _ => 1) := by
  by_cases hτ : tauDC D (fun _ => 1) ≤ 1
  · have hceil : ⌈(tauDC D (fun _ => 1) : ℚ) / 6⌉.toNat ≤ tauDC D (fun _ => 1) := by
      interval_cases hval : tauDC D (fun _ => 1) <;> norm_num
    by_cases h0 : tauDC D (fun _ => 1) = 0
    · rw [h0]; simp
    · have h1 : tauDC D (fun _ => 1) = 1 := by omega
      rw [h1] at hceil ⊢
      have huniv : 1 ≤ nuDJ D (fun _ => 1) := by
        refine (le_nuDJ_iff hD).mpr ?_
        refine ⟨fun _ => Finset.univ, fun _ U hU => ?_, fun _ => by simp⟩
        have hpos : 1 ≤ cutCap D (fun _ => 1) U := by
          have := tauDC_le (w := fun _ => 1) hU; omega
        rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one] at hpos
        simpa using Finset.card_pos.mp (by omega)
      omega
  · have hbr : IsBridgeless (ofMultiDigraph D) := bridgeless_of_two_le_tauDC hD (by omega)
    obtain ⟨φ, hcirc, hbd⟩ := bridgeless_has_nz_six_flow (ofMultiDigraph D) hbr
    refine nz_circular_flow_cut_transversal_packing D hD (r := 6) (by norm_num)
      (fun a => (φ a : ℚ)) ?_ ?_
    · intro v
      have hcast : CutFlow.div D (fun a => (φ a : ℚ)) v = ((mDiv (ofMultiDigraph D) φ v : ℤ) : ℚ) := by
        rw [← mDivA_ofMultiDigraph D (fun a => (φ a : ℚ)) v]
        simp [mDivA, mDiv]
      rw [hcast, hcirc v]; simp
    · intro a
      have ⟨h1, h2⟩ := hbd a
      have habs : |(φ a : ℚ)| = ((|φ a| : ℤ) : ℚ) := by exact_mod_cast (Int.cast_abs (R := ℚ)).symm
      rw [habs]
      exact ⟨by exact_mod_cast h1, by
        have h5 : (|φ a| : ℚ) ≤ 5 := by exact_mod_cast (by omega : |φ a| ≤ 5)
        norm_num; exact h5⟩

/-- **Unconditional `⌈τ_dc / 4⌉` Directed-Cut Transversal Packing on `4`-Edge-Connected Digraphs:**
Every finite directed multigraph `D` with a directed cut whose underlying multigraph is
`4`-edge-connected admits at least `⌈τ_dc(D, 1) / 4⌉` pairwise arc-disjoint directed-cut
transversals (combining Jaeger's 4-flow theorem via `SpanningTreeFlows` with
`CutFlow.master_circular_flow_packing`). -/
theorem four_edge_connected_cut_transversal_packing_ceil_fourth (D : MultiDigraph V A)
    (hD : HasDicut D) (h4 : IsFourEdgeConnected (ofMultiDigraph D)) :
    ⌈(tauDC D (fun _ => 1) : ℚ) / 4⌉.toNat ≤ nuDJ D (fun _ => 1) := by
  obtain ⟨φ, hcirc, hbd⟩ := four_edge_connected_has_nz_four_flow (ofMultiDigraph D) h4
  refine nz_circular_flow_cut_transversal_packing D hD (r := 4) (by norm_num)
    (fun a => (φ a : ℚ)) ?_ ?_
  · intro v
    have hcast : CutFlow.div D (fun a => (φ a : ℚ)) v = ((mDiv (ofMultiDigraph D) φ v : ℤ) : ℚ) := by
      rw [← mDivA_ofMultiDigraph D (fun a => (φ a : ℚ)) v]
      simp [mDivA, mDiv]
    rw [hcast, hcirc v]; simp
  · intro a
    have ⟨h1, h2⟩ := hbd a
    have habs : |(φ a : ℚ)| = ((|φ a| : ℤ) : ℚ) := by exact_mod_cast (Int.cast_abs (R := ℚ)).symm
    rw [habs]
    exact ⟨by exact_mod_cast h1, by
      have h3 : (|φ a| : ℚ) ≤ 3 := by exact_mod_cast (by omega : |φ a| ≤ 3)
      norm_num; exact h3⟩

/-! ### Cornuéjols–Liu–Ravi (`arXiv:2311.04337v2`) Theorems 10 & 11: SCO Reformulations -/

/-- A strongly connected orientation of a finite multigraph `G` (`true` keeps `u → v`,
`false` reverses to `v → u`). -/
def IsSCO (G : FiniteMultigraph V A) (O : A → Bool) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
    ∃ e : A, (O e = true ∧ G.u e ∈ U ∧ G.v e ∉ U) ∨ (O e = false ∧ G.v e ∈ U ∧ G.u e ∉ U)

/-- A `τ`-strongly connected orientation (`τ`-SCO) of `G`: assigns multiplicities
`x (e, true) + x (e, false) = τ` with leaving weight at least `τ` across every proper nonempty
vertex cut. -/
def IsTauSCO (G : FiniteMultigraph V A) (τ : ℕ) (x : A × Bool → ℕ) : Prop :=
  (∀ e : A, x (e, true) + x (e, false) = τ) ∧
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
    τ ≤ (∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ U ∧ G.v e ∉ U), x (e, true)) +
        (∑ e ∈ Finset.univ.filter (fun e => G.v e ∈ U ∧ G.u e ∉ U), x (e, false))

/-- A nowhere-zero `τ`-SCO additionally satisfies `x (e, b) ≥ 1` on every oriented copy. -/
def IsNowhereZeroTauSCO (G : FiniteMultigraph V A) (τ : ℕ) (x : A × Bool → ℕ) : Prop :=
  IsTauSCO G τ x ∧ ∀ (e : A) (b : Bool), 1 ≤ x (e, b)

/-- A `τ`-SCO decomposes into `τ` strongly connected orientations realizing its multiplicities. -/
def DecomposesIntoSCOs (G : FiniteMultigraph V A) (τ : ℕ) (x : A × Bool → ℕ) : Prop :=
  ∃ O : Fin τ → A → Bool,
    (∀ i : Fin τ, IsSCO G (O i)) ∧
    ∀ (e : A) (b : Bool), (∑ i : Fin τ, if O i e = b then 1 else 0) = x (e, b)

/-- **Cornuéjols–Liu–Ravi (`arXiv:2311.04337v2`, Lemma 2):**
In a `{0, 1}`-weighted directed multigraph with `τ_dc(D, w) ≥ 2`, if a weight-`1` arc `e` is the
unique outgoing arc of some cut `U` whose incoming arcs all have weight `0`, then `e` belongs to
no minimum-weight directed cut (so its weight may be lowered to `0` without reducing `τ_dc`). -/
theorem clr_lemma_two_redundant_unit_arc (D : MultiDigraph V A) (w : A → ℕ) (_hD : HasDicut D)
    (_hw : ∀ a, w a ≤ 1) (hτ : 2 ≤ tauDC D w)
    (e : A) (hwe : w e = 1) (U : Finset V)
    (houtU : outArcs D U = {e}) (hinU : ∀ a ∈ inArcs D U, w a = 0) :
    ∀ W : Finset V, IsDicutShore D W → e ∈ dicut D W → tauDC D w < cutCap D w W := by
  intro W hW heW
  by_contra hle; push Not at hle
  have hW_min : cutCap D w W = tauDC D w := le_antisymm hle (tauDC_le hW)
  have he_srcU : D.src e ∈ U := (mem_outArcs.mp (houtU ▸ Finset.mem_singleton_self e)).1
  have he_tgtU : D.tgt e ∉ U := (mem_outArcs.mp (houtU ▸ Finset.mem_singleton_self e)).2
  have he_srcW : D.src e ∈ W := (mem_outArcs.mp heW).1
  have he_tgtW : D.tgt e ∉ W := (mem_outArcs.mp heW).2
  -- Work with `Wᶜ` (where `e` enters `Wᶜ` and `outArcs D Wᶜ = ∅`), matching CLR Lemma 2.
  let W' := Wᶜ
  have he_srcW' : D.src e ∉ W' := by simp [W', he_srcW]
  have he_tgtW' : D.tgt e ∈ W' := by simp [W', he_tgtW]
  have hcheck_inter : IsClosedShore D (Uᶜ ∩ W) := by
    rw [IsClosedShore, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨hs, ht⟩
    rw [Finset.mem_inter] at hs ht
    push Not at hs
    by_cases htU : D.src a ∈ U
    · have ha_outU : a ∈ outArcs D U := mem_outArcs.mpr ⟨htU, Finset.mem_compl.mp ht.1⟩
      have hae : a = e := Finset.mem_singleton.mp (houtU ▸ ha_outU)
      subst hae; exact he_tgtW ht.2
    · have ha_inW : a ∈ inArcs D W := mem_inArcs.mpr ⟨hs (by simpa using htU), ht.2⟩
      rw [hW.2.2] at ha_inW; exact Finset.notMem_empty a ha_inW
  have hcheck_union : IsClosedShore D (Uᶜ ∪ W) := by
    rw [IsClosedShore, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rcases mem_inArcs.mp ha with ⟨hs, ht⟩
    rw [Finset.mem_union] at hs ht
    push Not at hs
    have hsU : D.src a ∈ U := by simpa using hs.1
    rcases ht with htUc | htW
    · have ha_outU : a ∈ outArcs D U := mem_outArcs.mpr ⟨hsU, Finset.mem_compl.mp htUc⟩
      have hae : a = e := Finset.mem_singleton.mp (houtU ▸ ha_outU)
      subst hae; exact hs.2 he_srcW
    · have ha_inW : a ∈ inArcs D W := mem_inArcs.mpr ⟨hs.2, htW⟩
      rw [hW.2.2] at ha_inW; exact Finset.notMem_empty a ha_inW
  have hsum_le : cutCap D w (Uᶜ ∩ W) + cutCap D w (Uᶜ ∪ W) ≤ cutCap D w W - 1 := by
    have hdisj_sub : ∀ a : A,
        (if a ∈ dicut D (Uᶜ ∩ W) then w a else 0) + (if a ∈ dicut D (Uᶜ ∪ W) then w a else 0) ≤
        (if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0) -
        (if a = e then 1 else 0) := by
      intro a
      by_cases hae : a = e
      · subst hae
        have h1 : a ∉ dicut D (Uᶜ ∩ W) := fun h =>
          (Finset.mem_compl.mp (Finset.mem_inter.mp (mem_outArcs.mp h).1).1) he_srcU
        have h2 : a ∉ dicut D (Uᶜ ∪ W) := fun h =>
          (mem_outArcs.mp h).2 (Finset.mem_union_left _ (Finset.mem_compl.mpr he_tgtU))
        simp [h1, h2, heW, hwe]
      · simp only [hae, ↓reduceIte, Nat.sub_zero]
        have h_outUc : a ∈ dicut D Uᶜ ↔ a ∈ inArcs D U := by
          simp [dicut, inArcs_eq_outArcs_compl]
        have h1 : (if a ∈ dicut D (Uᶜ ∩ W) then 1 else 0) + (if a ∈ dicut D (Uᶜ ∪ W) then 1 else 0) ≤
            (if a ∈ dicut D Uᶜ then 1 else 0) + (if a ∈ dicut D W then 1 else 0) := by
          simp only [dicut, mem_outArcs, Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
          by_cases hsu : D.src a ∈ U <;> by_cases htu : D.tgt a ∈ U <;>
            by_cases hsw : D.src a ∈ W <;> by_cases htw : D.tgt a ∈ W <;>
            simp [hsu, htu, hsw, htw]
        by_cases hiu : a ∈ inArcs D U
        · have hwa0 : w a = 0 := hinU a hiu
          by_cases hm1 : a ∈ dicut D (Uᶜ ∩ W) <;> by_cases hm2 : a ∈ dicut D (Uᶜ ∪ W) <;>
            simp [hiu, hm1, hm2, hwa0]
        · have hnu : a ∉ dicut D Uᶜ := fun h => hiu (h_outUc.mp h)
          rw [ite_eq_right hnu, zero_add] at h1
          by_cases hw' : a ∈ dicut D W
          · rw [ite_eq_left hw'] at h1
            simp only [hiu, hw', ↓reduceIte, add_zero]
            by_cases hm1 : a ∈ dicut D (Uᶜ ∩ W) <;> by_cases hm2 : a ∈ dicut D (Uᶜ ∪ W) <;>
              simp only [hm1, hm2, ↓reduceIte] at h1 ⊢ <;> omega
          · rw [ite_eq_right hw'] at h1
            simp only [hiu, hw', ↓reduceIte, add_zero]
            by_cases hm1 : a ∈ dicut D (Uᶜ ∩ W) <;> by_cases hm2 : a ∈ dicut D (Uᶜ ∪ W) <;>
              simp only [hm1, hm2, ↓reduceIte] at h1 ⊢ <;> omega
    have hsum_ineq :
        ∑ a : A, ((if a ∈ dicut D (Uᶜ ∩ W) then w a else 0) + (if a ∈ dicut D (Uᶜ ∪ W) then w a else 0)) ≤
        ∑ a : A, ((if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0) -
                  (if a = e then 1 else 0)) :=
      Finset.sum_le_sum fun a _ => hdisj_sub a
    have hsum_lhs :
        ∑ a : A, ((if a ∈ dicut D (Uᶜ ∩ W) then w a else 0) + (if a ∈ dicut D (Uᶜ ∪ W) then w a else 0)) =
        cutCap D w (Uᶜ ∩ W) + cutCap D w (Uᶜ ∪ W) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.univ_inter]
      rfl
    have hsum_in0 : ∑ a : A, (if a ∈ inArcs D U then w a else 0) = 0 :=
      Finset.sum_eq_zero fun a _ => by by_cases h : a ∈ inArcs D U <;> simp [h, hinU]
    have hsum_rhs :
        ∑ a : A, ((if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0) -
                  (if a = e then 1 else 0)) = cutCap D w W - 1 := by
      have hge : ∀ a : A, (if a = e then 1 else 0) ≤
          (if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0) := by
        intro a; by_cases h : a = e
        · subst h; simp [heW, hwe]
        · simp [h]
      have hadd :
          (∑ a : A, ((if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0) -
                     (if a = e then 1 else 0))) + (∑ a : A, if a = e then 1 else 0) =
          ∑ a : A, ((if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hge a)
      have he_sum : ∑ a : A, (if a = e then 1 else 0) = 1 := by simp
      have htot : ∑ a : A, ((if a ∈ dicut D W then w a else 0) + (if a ∈ inArcs D U then w a else 0)) =
          cutCap D w W := by
        rw [Finset.sum_add_distrib, hsum_in0, add_zero, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        rfl
      omega
    rw [hsum_lhs, hsum_rhs] at hsum_ineq
    exact hsum_ineq
  -- At least one of `Uᶜ ∩ W` (nonempty) or `Uᶜ ∪ W` (proper) is a directed-cut shore.
  by_cases h1 : (Uᶜ ∩ W).Nonempty
  · have hsh : IsDicutShore D (Uᶜ ∩ W) :=
      ⟨h1, fun hU => by
        have hm : D.src e ∈ Uᶜ ∩ W := hU ▸ Finset.mem_univ _
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hm).1) he_srcU,
       hcheck_inter⟩
    have := tauDC_le (w := w) hsh
    omega
  · by_cases h2 : Uᶜ ∪ W ≠ Finset.univ
    · have hsh : IsDicutShore D (Uᶜ ∪ W) :=
        ⟨hW.1.mono Finset.subset_union_right, h2, hcheck_union⟩
      have := tauDC_le (w := w) hsh
      omega
    · -- Otherwise `Uᶜ ∩ W = ∅` and `Uᶜ ∪ W = univ`, so `W = U` and `outArcs D U = {e}`, forcing `tauDC ≤ 1`!
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      push Not at h2
      have hWU : W = U := by
        ext x
        have h1x : ¬ (x ∉ U ∧ x ∈ W) := by
          intro h; exact Finset.notMem_empty x (h1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr h.1, h.2⟩)
        have h2x : x ∉ U ∨ x ∈ W := by
          have := h2 ▸ Finset.mem_univ x
          simpa [Finset.mem_union, Finset.mem_compl] using this
        tauto
      rw [hWU] at hW_min
      have hcap1 : cutCap D w U = 1 := by
        rw [cutCap, dicut, houtU, Finset.sum_singleton, hwe]
      omega

/-- **Cornuéjols–Liu–Ravi (`arXiv:2311.04337v2`, Theorem 11 — Per-`τ` Form):**
For any fixed `τ : ℕ` (in any universe `u`), every finite directed multigraph with `τ_dc(D, 1) = τ`
admits `τ` pairwise arc-disjoint directed-cut transversals if and only if every nowhere-zero
`τ`-SCO of every finite loopless multigraph decomposes into `τ` strongly connected orientations. -/
theorem clr_nowhere_zero_tau_sco_equiv.{u} (τ : ℕ) :
    (∀ (V A : Type u) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
        (D : MultiDigraph V A), HasDicut D → tauDC D (fun _ => 1) = τ →
        ∃ J : Fin τ → Finset A,
          (∀ i U, IsDicutShore D U → (J i ∩ dicut D U).Nonempty) ∧
          (∀ a : A, (∑ i : Fin τ, if a ∈ J i then 1 else 0) ≤ 1)) ↔
    (∀ (V E : Type u) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (G : FiniteMultigraph V E) (x : E × Bool → ℕ),
        (∀ e : E, G.u e ≠ G.v e) → IsNowhereZeroTauSCO G τ x → DecomposesIntoSCOs G τ x) := by
  constructor
  · -- `(→)` Subdivision gadget: replace each edge `e` by `w_e` with `x(e, true)` arcs `u → w_e`
    -- and `x(e, false)` arcs `v → w_e`.
    intro hpack V E _ _ _ _ G x hnl hx
    by_cases hτ0 : τ = 0
    · subst hτ0
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun e b => by
        have := hx.1.1 e; cases b <;> simp <;> omega⟩
    · by_cases hE : IsEmpty E
      · by_cases hV : Fintype.card V ≤ 1
        · refine ⟨fun _ e => (hE.false e).elim, fun _ U hne hnu => ?_, fun e => (hE.false e).elim⟩
          exfalso
          rcases hne with ⟨a, ha⟩
          obtain ⟨b, hb⟩ := exists_not_mem_of_ne_univ hnu
          exact hb ((Fintype.card_le_one_iff.mp hV a b) ▸ ha)
        · exfalso
          obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
          have hge := hx.1.2 {a} (Finset.singleton_nonempty a)
            (fun hU => hab.symm (Finset.mem_singleton.mp (hU ▸ Finset.mem_univ b)))
          have h0 : ∑ e ∈ (Finset.univ.filter fun e : E => G.u e ∈ ({a} : Finset V) ∧ G.v e ∉ ({a} : Finset V)),
              x (e, true) = 0 := Finset.sum_eq_zero fun e _ => (hE.false e).elim
          have h0' : ∑ e ∈ (Finset.univ.filter fun e : E => G.v e ∈ ({a} : Finset V) ∧ G.u e ∉ ({a} : Finset V)),
              x (e, false) = 0 := Finset.sum_eq_zero fun e _ => (hE.false e).elim
          omega
      rw [not_isEmpty_iff] at hE
      obtain ⟨e₀⟩ := hE
      have hτ_ge2 : 2 ≤ τ := by
        have h1 := hx.2 e₀ true
        have h2 := hx.2 e₀ false
        have hs := hx.1.1 e₀
        omega
      let V' : Type u := V ⊕ E
      let A' : Type u := Σ e : E, (Fin (x (e, true)) ⊕ Fin (x (e, false)))
      let D' : MultiDigraph V' A' :=
        { src := fun a => match a.2 with
            | Sum.inl _ => Sum.inl (G.u a.1)
            | Sum.inr _ => Sum.inl (G.v a.1)
          tgt := fun a => Sum.inr a.1
          loopless := fun a h => by rcases a with ⟨_, _ | _⟩ <;> cases h }
      have hshore_we : ∀ e : E, IsDicutShore D' ({Sum.inr e}ᶜ) := by
        intro e
        refine ⟨⟨Sum.inl (G.u e), by simp⟩,
          fun hU => by have : (Sum.inr e : V') ∈ ({Sum.inr e}ᶜ : Finset V') := hU ▸ Finset.mem_univ _; simp at this,
          ?_⟩
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rcases mem_inArcs.mp ha with ⟨hs, _⟩
        rcases a with ⟨e', _ | _⟩ <;> simp [D'] at hs
      have hcap_we : ∀ e : E, cutCap D' (fun _ => 1) ({Sum.inr e}ᶜ) = τ := by
        intro e
        rw [cutCap, dicut, Finset.sum_const, smul_eq_mul, mul_one]
        have hfilt : outArcs D' ({Sum.inr e}ᶜ) =
            Finset.univ.image (fun p : Fin (x (e, true)) ⊕ Fin (x (e, false)) => (⟨e, p⟩ : A')) := by
          ext ⟨e', p⟩; simp only [mem_outArcs, Finset.mem_compl, Finset.mem_singleton,
            Finset.mem_image, Finset.mem_univ, true_and, D']
          cases p <;> constructor
          · rintro ⟨_, h2⟩; have heq : e' = e := Sum.inr.inj (not_not.mp h2); subst heq; exact ⟨_, rfl⟩
          · rintro ⟨p', heq⟩; cases heq; exact ⟨by simp, by simp⟩
          · rintro ⟨_, h2⟩; have heq : e' = e := Sum.inr.inj (not_not.mp h2); subst heq; exact ⟨_, rfl⟩
          · rintro ⟨p', heq⟩; cases heq; exact ⟨by simp, by simp⟩
        rw [hfilt, Finset.card_image_of_injective _ (fun p₁ p₂ h => by cases h; rfl),
          Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hx.1.1 e]
      have hD' : HasDicut D' := ⟨{Sum.inr e₀}ᶜ, hshore_we e₀⟩
      have hτ_eq : tauDC D' (fun _ => 1) = τ := by
        apply le_antisymm
        · rw [← hcap_we e₀]; exact tauDC_le (hshore_we e₀)
        · apply le_tauDC hD'
          intro W hW
          rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one]
          by_cases hbad : ∃ e : E, Sum.inl (G.u e) ∈ W ∧ Sum.inl (G.v e) ∈ W ∧ Sum.inr e ∉ W
          · obtain ⟨e, huW, hvW, hwe⟩ := hbad
            have hsub : outArcs D' ({Sum.inr e}ᶜ) ⊆ outArcs D' W := by
              intro ⟨e', p⟩ ha
              rcases mem_outArcs.mp ha with ⟨_, h2⟩
              have heq : e' = e := by
                simp only [D', Finset.mem_compl, Finset.mem_singleton, not_not] at h2
                exact Sum.inr.inj h2
              subst heq
              cases p with
              | inl _ => exact mem_outArcs.mpr ⟨by simpa [D'] using huW, by simpa [D'] using hwe⟩
              | inr _ => exact mem_outArcs.mpr ⟨by simpa [D'] using hvW, by simpa [D'] using hwe⟩
            have hc := hcap_we e
            rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one] at hc
            exact hc ▸ Finset.card_le_card hsub
          · push Not at hbad
            let U : Finset V := Finset.univ.filter fun v => Sum.inl v ∈ W
            have hwe_out_if_uv_out : ∀ e : E, G.u e ∉ U → G.v e ∉ U → Sum.inr e ∉ W := by
              intro e hu hv hw
              have ha : (⟨e, Sum.inl ⟨0, hx.2 e true⟩⟩ : A') ∈ inArcs D' W :=
                mem_inArcs.mpr ⟨by simpa [U, D'] using hu, by simpa [D'] using hw⟩
              rw [hW.2.2] at ha; exact Finset.notMem_empty _ ha
            have hwe_out_if_u_v : ∀ e : E, G.u e ∈ U → G.v e ∉ U → Sum.inr e ∉ W := by
              intro e _ hv hw
              have ha : (⟨e, Sum.inr ⟨0, hx.2 e false⟩⟩ : A') ∈ inArcs D' W :=
                mem_inArcs.mpr ⟨by simpa [U, D'] using hv, by simpa [D'] using hw⟩
              rw [hW.2.2] at ha; exact Finset.notMem_empty _ ha
            have hwe_out_if_v_u : ∀ e : E, G.v e ∈ U → G.u e ∉ U → Sum.inr e ∉ W := by
              intro e _ hu hw
              have ha : (⟨e, Sum.inl ⟨0, hx.2 e true⟩⟩ : A') ∈ inArcs D' W :=
                mem_inArcs.mpr ⟨by simpa [U, D'] using hu, by simpa [D'] using hw⟩
              rw [hW.2.2] at ha; exact Finset.notMem_empty _ ha
            have hU_ne : U.Nonempty := by
              rcases hW.1 with ⟨v' | e, hmem⟩
              · exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
              · by_contra hU_e
                rw [Finset.not_nonempty_iff_eq_empty] at hU_e
                exact hwe_out_if_uv_out e (by simp [hU_e]) (by simp [hU_e]) hmem
            have hU_nu : U ≠ Finset.univ := by
              intro hUu
              apply hW.2.1; ext v'
              simp only [Finset.mem_univ, iff_true]
              rcases v' with v | e
              · have hvU : v ∈ U := hUu ▸ Finset.mem_univ v
                exact (Finset.mem_filter.mp hvU).2
              · have huU : G.u e ∈ U := hUu ▸ Finset.mem_univ (G.u e)
                have hvU : G.v e ∈ U := hUu ▸ Finset.mem_univ (G.v e)
                exact hbad e (Finset.mem_filter.mp huU).2 (Finset.mem_filter.mp hvU).2
            have hge := hx.1.2 U hU_ne hU_nu
            have hcard_eq : (outArcs D' W).card =
                (∑ e ∈ Finset.univ.filter (fun e => G.u e ∈ U ∧ G.v e ∉ U), x (e, true)) +
                (∑ e ∈ Finset.univ.filter (fun e => G.v e ∈ U ∧ G.u e ∉ U), x (e, false)) := by
              let O1 := (Finset.univ.filter fun e : E => G.u e ∈ U ∧ G.v e ∉ U).sigma
                fun e => (Finset.univ : Finset (Fin (x (e, true))))
              let O2 := (Finset.univ.filter fun e : E => G.v e ∈ U ∧ G.u e ∉ U).sigma
                fun e => (Finset.univ : Finset (Fin (x (e, false))))
              have hdisj : Disjoint (O1.image fun p => (⟨p.1, Sum.inl p.2⟩ : A'))
                  (O2.image fun p => (⟨p.1, Sum.inr p.2⟩ : A')) := by
                rw [Finset.disjoint_left]; intro a h1 h2
                rcases Finset.mem_image.mp h1 with ⟨⟨e1, j1⟩, _, heq1⟩
                rcases Finset.mem_image.mp h2 with ⟨⟨e2, j2⟩, _, heq2⟩
                rw [← heq1] at heq2
                rcases Sigma.mk.inj heq2 with ⟨he, hh⟩
                dsimp only at he; subst he
                cases eq_of_heq hh
              have hEq : outArcs D' W =
                  (O1.image fun p => (⟨p.1, Sum.inl p.2⟩ : A')) ∪
                  (O2.image fun p => (⟨p.1, Sum.inr p.2⟩ : A')) := by
                ext ⟨e, p⟩; simp only [mem_outArcs, Finset.mem_union, Finset.mem_image,
                  O1, O2, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
                cases p with
                | inl j =>
                  constructor
                  · rintro ⟨hu, hw⟩
                    have hv : G.v e ∉ U := fun hvU =>
                      hw (hbad e hu (Finset.mem_filter.mp hvU).2)
                    exact Or.inl ⟨⟨e, j⟩, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, hv⟩, rfl⟩
                  · rintro (⟨⟨e', j'⟩, ⟨hu, hv⟩, heq⟩ | ⟨_, _, heq⟩)
                    · cases heq; exact ⟨(Finset.mem_filter.mp hu).2, hwe_out_if_u_v e' hu hv⟩
                    · cases heq
                | inr j =>
                  constructor
                  · rintro ⟨hv, hw⟩
                    have hu : G.u e ∉ U := fun huU =>
                      hw (hbad e (Finset.mem_filter.mp huU).2 hv)
                    exact Or.inr ⟨⟨e, j⟩, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hu⟩, rfl⟩
                  · rintro (⟨_, _, heq⟩ | ⟨⟨e', j'⟩, ⟨hv, hu⟩, heq⟩)
                    · cases heq
                    · cases heq; exact ⟨(Finset.mem_filter.mp hv).2, hwe_out_if_v_u e' hv hu⟩
              rw [hEq, Finset.card_union_of_disjoint hdisj,
                Finset.card_image_of_injective _ (fun ⟨e1, j1⟩ ⟨e2, j2⟩ h => by
                  dsimp only at h
                  rcases Sigma.mk.inj h with ⟨rfl, hj⟩
                  exact Sigma.ext rfl (heq_of_eq (Sum.inl.inj (eq_of_heq hj)))),
                Finset.card_image_of_injective _ (fun ⟨e1, j1⟩ ⟨e2, j2⟩ h => by
                  dsimp only at h
                  rcases Sigma.mk.inj h with ⟨rfl, hj⟩
                  exact Sigma.ext rfl (heq_of_eq (Sum.inr.inj (eq_of_heq hj)))),
                Finset.card_sigma, Finset.card_sigma]
              simp
            rw [dicut, hcard_eq]; exact hge
      obtain ⟨J, hJ, hcap⟩ := hpack V' A' D' hD' hτ_eq
      -- Each `J i` hits each dicut `outArcs D' {w_e}ᶜ` (of size `τ`) in exactly one arc!
      have hexact : ∀ (e : E) (a : A'), a ∈ outArcs D' ({Sum.inr e}ᶜ) →
          (∑ i : Fin τ, if a ∈ J i then 1 else 0) = 1 := by
        intro e
        have hsum_all : ∑ a ∈ outArcs D' ({Sum.inr e}ᶜ), ∑ i : Fin τ, (if a ∈ J i then 1 else 0) = τ := by
          rw [Finset.sum_comm]
          have hge1 : ∀ i : Fin τ, 1 ≤ ∑ a ∈ outArcs D' ({Sum.inr e}ᶜ), if a ∈ J i then 1 else 0 := by
            intro i
            obtain ⟨a, ha⟩ := hJ i _ (hshore_we e)
            rcases Finset.mem_inter.mp ha with ⟨haJ, haO⟩
            exact le_trans (by simp [haJ]) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) haO)
          have hle_tot : ∑ a ∈ outArcs D' ({Sum.inr e}ᶜ), ∑ i : Fin τ, (if a ∈ J i then 1 else 0) ≤ τ := by
            calc _ ≤ ∑ _a ∈ outArcs D' ({Sum.inr e}ᶜ), (1 : ℕ) := Finset.sum_le_sum fun a _ => hcap a
              _ = cutCap D' (fun _ => 1) ({Sum.inr e}ᶜ) := by simp [cutCap]
              _ = τ := hcap_we e
          have hge_tot : τ ≤ ∑ i : Fin τ, ∑ a ∈ outArcs D' ({Sum.inr e}ᶜ), (if a ∈ J i then 1 else 0) := by
            calc τ = ∑ _i : Fin τ, (1 : ℕ) := by simp
              _ ≤ _ := Finset.sum_le_sum fun i _ => hge1 i
          rw [Finset.sum_comm] at hle_tot
          omega
        intro a ha
        by_contra hne
        have hlt : (∑ i : Fin τ, if a ∈ J i then 1 else 0) < 1 := lt_of_le_of_ne (hcap a) hne
        have hlt_s := Finset.sum_lt_sum (fun b _ => hcap b) ⟨a, ha, hlt⟩
        have hc : ∑ _b ∈ outArcs D' ({Sum.inr e}ᶜ), (1 : ℕ) = τ := by
          have := hcap_we e; simpa [cutCap] using this
        omega
      have huniq_i : ∀ (i : Fin τ) (e : E),
          ∃! a : A', a ∈ J i ∩ outArcs D' ({Sum.inr e}ᶜ) := by
        intro i e
        have hge1 : ∀ j : Fin τ, 1 ≤ (J j ∩ outArcs D' ({Sum.inr e}ᶜ)).card := fun j =>
          Finset.card_pos.mpr (hJ j _ (hshore_we e))
        have hsum : ∑ j : Fin τ, (J j ∩ outArcs D' ({Sum.inr e}ᶜ)).card = τ := by
          have hrew : ∀ j : Fin τ, (J j ∩ outArcs D' ({Sum.inr e}ᶜ)).card =
              ∑ a ∈ outArcs D' ({Sum.inr e}ᶜ), if a ∈ J j then 1 else 0 := fun j => by
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext a
            rw [Finset.mem_inter, Finset.mem_filter, and_comm]
          simp_rw [hrew]; rw [Finset.sum_comm]
          calc _ = ∑ a ∈ outArcs D' ({Sum.inr e}ᶜ), (1 : ℕ) := Finset.sum_congr rfl fun a ha => hexact e a ha
            _ = τ := by have := hcap_we e; simpa [cutCap] using this
        have hcard1 : (J i ∩ outArcs D' ({Sum.inr e}ᶜ)).card = 1 := by
          by_contra hne
          have hgt : 1 < (J i ∩ outArcs D' ({Sum.inr e}ᶜ)).card := by have := hge1 i; omega
          have hgt_s := Finset.sum_lt_sum (fun j _ => hge1 j) ⟨i, Finset.mem_univ i, hgt⟩
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hgt_s
          omega
        obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
        exact ⟨a, ha_eq ▸ Finset.mem_singleton_self a, fun b hb => Finset.mem_singleton.mp (ha_eq ▸ hb)⟩
      let arcDir : A' → Bool := fun a => match a.2 with | Sum.inl _ => true | Sum.inr _ => false
      let O : Fin τ → E → Bool := fun i e => arcDir (Classical.choose (huniq_i i e))
      have hO_eq_of_mem : ∀ (i : Fin τ) (e : E) (p : Fin (x (e, true)) ⊕ Fin (x (e, false))),
          (⟨e, p⟩ : A') ∈ J i → O i e = arcDir ⟨e, p⟩ := by
        intro i e p hpJ
        have hmem_out : (⟨e, p⟩ : A') ∈ outArcs D' ({Sum.inr e}ᶜ) :=
          mem_outArcs.mpr ⟨by cases p <;> simp [D'], by simp [D']⟩
        have huniq := (Classical.choose_spec (huniq_i i e)).2 ⟨e, p⟩
          (Finset.mem_inter.mpr ⟨hpJ, hmem_out⟩)
        exact congrArg arcDir huniq.symm
      refine ⟨O, fun i U hU_ne hU_nu => ?_, fun e b => ?_⟩
      · let W : Finset V' := (U.image Sum.inl) ∪
          ((Finset.univ.filter fun e : E => G.u e ∈ U ∧ G.v e ∈ U).image Sum.inr)
        have hW_ne : W.Nonempty := by
          rcases hU_ne with ⟨v, hv⟩; exact ⟨Sum.inl v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)⟩
        have hW_nu : W ≠ Finset.univ := by
          intro hWu
          obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU_nu
          have hmem : (Sum.inl v : V') ∈ W := hWu ▸ Finset.mem_univ _
          rcases Finset.mem_union.mp hmem with h | h
          · rcases Finset.mem_image.mp h with ⟨v', hv', heq⟩; cases heq; exact hv hv'
          · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
        have hW_in : inArcs D' W = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro ⟨e, p⟩ ha
          rcases mem_inArcs.mp ha with ⟨hs, ht⟩
          have hw_in : e ∈ Finset.univ.filter fun e => G.u e ∈ U ∧ G.v e ∈ U := by
            rcases Finset.mem_union.mp ht with h | h
            · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
            · rcases Finset.mem_image.mp h with ⟨e', he', heq⟩; cases heq; exact he'
          rcases (Finset.mem_filter.mp hw_in).2 with ⟨huU, hvU⟩
          cases p
          · exact hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huU))
          · exact hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvU))
        obtain ⟨a, ha⟩ := hJ i W ⟨hW_ne, hW_nu, hW_in⟩
        rcases Finset.mem_inter.mp ha with ⟨haJ, haO⟩
        rcases mem_outArcs.mp haO with ⟨hsW, htW⟩
        rcases a with ⟨e, p⟩
        refine ⟨e, ?_⟩
        cases p with
        | inl j =>
          left
          have hOe : O i e = true := hO_eq_of_mem i e (Sum.inl j) haJ
          have huU : G.u e ∈ U := by
            rcases Finset.mem_union.mp hsW with h | h
            · rcases Finset.mem_image.mp h with ⟨v', hv', heq⟩; cases heq; exact hv'
            · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
          have hvU : G.v e ∉ U := fun hv =>
            htW (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huU, hv⟩)))
          exact ⟨hOe, huU, hvU⟩
        | inr j =>
          right
          have hOe : O i e = false := hO_eq_of_mem i e (Sum.inr j) haJ
          have hvU : G.v e ∈ U := by
            rcases Finset.mem_union.mp hsW with h | h
            · rcases Finset.mem_image.mp h with ⟨v', hv', heq⟩; cases heq; exact hv'
            · rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
          have huU : G.u e ∉ U := fun hu =>
            htW (Finset.mem_union_right _ (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hvU⟩)))
          exact ⟨hOe, hvU, huU⟩
      · cases b with
        | true =>
          have hcount :
              (∑ i : Fin τ, if O i e = true then 1 else 0) =
              ∑ j : Fin (x (e, true)), ∑ i : Fin τ,
                if (⟨e, Sum.inl j⟩ : A') ∈ J i then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hspec := (Classical.choose_spec (huniq_i i e)).1
            have huniq := (Classical.choose_spec (huniq_i i e)).2
            rcases Finset.mem_inter.mp hspec with ⟨hcJ, hcO⟩
            have hce : (Classical.choose (huniq_i i e)).1 = e := by
              have h := (mem_outArcs.mp hcO).2
              simp only [D', Finset.mem_compl, Finset.mem_singleton, not_not] at h
              exact Sum.inr.inj h
            by_cases hOi : O i e = true
            · simp only [hOi, ↓reduceIte]
              have haux_t : ∀ a : A', a.1 = e → arcDir a = true →
                  ∃ j₀ : Fin (x (e, true)), a = ⟨e, Sum.inl j₀⟩ := by
                rintro ⟨e', p⟩ rfl hp
                cases p with
                | inl j₀ => exact ⟨j₀, rfl⟩
                | inr _ => cases hp
              obtain ⟨j₀, hj₀⟩ := haux_t _ hce hOi
              rw [hj₀] at hcJ huniq
              symm; rw [Finset.sum_eq_single j₀]
              · simp [hcJ]
              · intro j _ hne
                have hnot : (⟨e, Sum.inl j⟩ : A') ∉ J i := fun hm =>
                  hne (by
                    have heq := huniq ⟨e, Sum.inl j⟩ (Finset.mem_inter.mpr
                      ⟨hm, mem_outArcs.mpr ⟨by simp [D'], by simp [D']⟩⟩)
                    exact Sum.inl.inj (eq_of_heq (Sigma.mk.inj heq).2))
                simp [hnot]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · simp only [hOi]; symm
              refine Finset.sum_eq_zero fun j _ => ?_
              have hnot : (⟨e, Sum.inl j⟩ : A') ∉ J i := fun hm =>
                hOi (hO_eq_of_mem i e (Sum.inl j) hm)
              simp [hnot]
          rw [hcount]
          calc ∑ j : Fin (x (e, true)), ∑ i : Fin τ, (if (⟨e, Sum.inl j⟩ : A') ∈ J i then 1 else 0)
              = ∑ _j : Fin (x (e, true)), (1 : ℕ) :=
                Finset.sum_congr rfl fun _ _ => hexact e _ (mem_outArcs.mpr ⟨by simp [D'], by simp [D']⟩)
            _ = x (e, true) := by simp
        | false =>
          have hcount :
              (∑ i : Fin τ, if O i e = false then 1 else 0) =
              ∑ j : Fin (x (e, false)), ∑ i : Fin τ,
                if (⟨e, Sum.inr j⟩ : A') ∈ J i then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hspec := (Classical.choose_spec (huniq_i i e)).1
            have huniq := (Classical.choose_spec (huniq_i i e)).2
            rcases Finset.mem_inter.mp hspec with ⟨hcJ, hcO⟩
            have hce : (Classical.choose (huniq_i i e)).1 = e := by
              have h := (mem_outArcs.mp hcO).2
              simp only [D', Finset.mem_compl, Finset.mem_singleton, not_not] at h
              exact Sum.inr.inj h
            by_cases hOi : O i e = false
            · simp only [hOi, ↓reduceIte]
              have haux_f : ∀ a : A', a.1 = e → arcDir a = false →
                  ∃ j₀ : Fin (x (e, false)), a = ⟨e, Sum.inr j₀⟩ := by
                rintro ⟨e', p⟩ rfl hp
                cases p with
                | inl _ => cases hp
                | inr j₀ => exact ⟨j₀, rfl⟩
              obtain ⟨j₀, hj₀⟩ := haux_f _ hce hOi
              rw [hj₀] at hcJ huniq
              symm; rw [Finset.sum_eq_single j₀]
              · simp [hcJ]
              · intro j _ hne
                have hnot : (⟨e, Sum.inr j⟩ : A') ∉ J i := fun hm =>
                  hne (by
                    have heq := huniq ⟨e, Sum.inr j⟩ (Finset.mem_inter.mpr
                      ⟨hm, mem_outArcs.mpr ⟨by simp [D'], by simp [D']⟩⟩)
                    exact Sum.inr.inj (eq_of_heq (Sigma.mk.inj heq).2))
                simp [hnot]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · simp only [hOi]; symm
              refine Finset.sum_eq_zero fun j _ => ?_
              have hnot : (⟨e, Sum.inr j⟩ : A') ∉ J i := fun hm =>
                hOi (hO_eq_of_mem i e (Sum.inr j) hm)
              simp [hnot]
          rw [hcount]
          calc ∑ j : Fin (x (e, false)), ∑ i : Fin τ, (if (⟨e, Sum.inr j⟩ : A') ∈ J i then 1 else 0)
              = ∑ _j : Fin (x (e, false)), (1 : ℕ) :=
                Finset.sum_congr rfl fun _ _ => hexact e _ (mem_outArcs.mpr ⟨by simp [D'], by simp [D']⟩)
            _ = x (e, false) := by simp
  · -- `(←)` Given `D` with `tauDC D 1 = τ`, apply `hsco` to `x(e, true) = τ - 1, x(e, false) = 1`.
    intro hsco V A _ _ _ _ D hD hτ
    by_cases hτ0 : τ = 0
    · subst hτ0; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
    · by_cases hτ1 : τ = 1
      · subst hτ1
        refine ⟨fun _ => Finset.univ, fun _ U hU => ?_, fun _ => by simp⟩
        have hpos : 1 ≤ cutCap D (fun _ => 1) U := by
          have := tauDC_le (w := fun _ => 1) hU; omega
        rw [cutCap, Finset.sum_const, smul_eq_mul, mul_one] at hpos
        simpa using Finset.card_pos.mp (by omega)
      · have hτ_ge2 : 2 ≤ τ := by omega
        have hbr : IsBridgeless (ofMultiDigraph D) := bridgeless_of_two_le_tauDC hD (by omega)
        let x : A × Bool → ℕ := fun p => if p.2 then τ - 1 else 1
        have hx : IsNowhereZeroTauSCO (ofMultiDigraph D) τ x := by
          refine ⟨⟨fun e => by dsimp [x]; omega, fun U hU_ne hU_nu => ?_⟩,
            fun e b => by cases b <;> dsimp [x] <;> omega⟩
          by_cases hout : outArcs D U = ∅
          · have hsh : IsDicutShore D Uᶜ := by
              refine ⟨by obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU_nu; exact ⟨v, Finset.mem_compl.mpr hv⟩,
                fun hUu => by rcases hU_ne with ⟨v, hv⟩; exact (Finset.mem_compl.mp (hUu ▸ Finset.mem_univ v)) hv,
                by rw [inArcs_eq_outArcs_compl, compl_compl]; exact hout⟩
            have hle := tauDC_le (w := fun _ => 1) hsh
            rw [hτ, cutCap, dicut, Finset.sum_const, smul_eq_mul, mul_one, ← inArcs_eq_outArcs_compl] at hle
            have hf : (Finset.univ.filter fun e : A => (ofMultiDigraph D).v e ∈ U ∧ (ofMultiDigraph D).u e ∉ U) =
                inArcs D U := by ext e; simp [ofMultiDigraph, and_comm]
            rw [hf]; simp only [x, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, smul_eq_mul, mul_one]
            omega
          · have ho_ne : (outArcs D U).Nonempty := Finset.nonempty_iff_ne_empty.mpr hout
            have hcut_ge2 : 2 ≤ (outArcs D U).card + (inArcs D U).card := by
              have hd : Disjoint (outArcs D U) (inArcs D U) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
              have hun : outArcs D U ∪ inArcs D U = cutEdges (ofMultiDigraph D) U := by
                ext e; simp [ofMultiDigraph, mem_outArcs, mem_inArcs, mem_cutEdges]
              have hne1 := hbr U
              have hpos : 0 < (cutEdges (ofMultiDigraph D) U).card := by
                rw [← hun, Finset.card_union_of_disjoint hd]
                have := Finset.card_pos.mpr ho_ne; omega
              rw [← hun, Finset.card_union_of_disjoint hd] at hne1 hpos; omega
            have hfo : (Finset.univ.filter fun e : A => (ofMultiDigraph D).u e ∈ U ∧ (ofMultiDigraph D).v e ∉ U) =
                outArcs D U := by
              ext e; rw [Finset.mem_filter, mem_outArcs]; simp [ofMultiDigraph]
            have hfi : (Finset.univ.filter fun e : A => (ofMultiDigraph D).v e ∈ U ∧ (ofMultiDigraph D).u e ∉ U) =
                inArcs D U := by ext e; simp [ofMultiDigraph, mem_inArcs, and_comm]
            rw [hfo, hfi]; simp only [x, ↓reduceIte, Bool.false_eq_true, Finset.sum_const, smul_eq_mul, mul_one]
            have ho1 : 1 ≤ (outArcs D U).card := Finset.card_pos.mpr ho_ne
            by_cases ho2 : 2 ≤ (outArcs D U).card
            · have hm : 2 * (τ - 1) ≤ (outArcs D U).card * (τ - 1) := Nat.mul_le_mul_right (τ - 1) ho2
              omega
            · have ho_eq : (outArcs D U).card = 1 := by omega
              rw [ho_eq, one_mul]; omega
        obtain ⟨O, hO_sco, hO_cnt⟩ := hsco V A (ofMultiDigraph D) x D.loopless hx
        let J : Fin τ → Finset A := fun i => Finset.univ.filter fun e => O i e = false
        refine ⟨J, fun i U hU => ?_, fun a => ?_⟩
        · have hUc_ne : Uᶜ.Nonempty := by
            obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hU.2.1; exact ⟨v, Finset.mem_compl.mpr hv⟩
          have hUc_nu : Uᶜ ≠ Finset.univ := fun hUu => by
            rcases hU.1 with ⟨v, hv⟩; exact (Finset.mem_compl.mp (hUu ▸ Finset.mem_univ v)) hv
          obtain ⟨e, ⟨h1, hs, ht⟩ | ⟨h1, ht, hs⟩⟩ := hO_sco i Uᶜ hUc_ne hUc_nu
          · exfalso
            have hm : e ∈ inArcs D U := mem_inArcs.mpr
              ⟨Finset.mem_compl.mp hs, not_not.mp (Finset.mem_compl.not.mp ht)⟩
            rw [hU.2.2] at hm; exact Finset.notMem_empty e hm
          · exact ⟨e, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              mem_outArcs.mpr ⟨not_not.mp (Finset.mem_compl.not.mp hs), Finset.mem_compl.mp ht⟩⟩⟩
        · have h := hO_cnt a false
          have hrew : (∑ i : Fin τ, if a ∈ J i then 1 else 0) =
              ∑ i : Fin τ, if O i a = false then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => by simp [J]
          rw [hrew, h]; dsimp [x]; omega

end HoffmanAndCLR

end DATG.Core.NowhereZeroFlows

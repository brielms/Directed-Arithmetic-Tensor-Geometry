import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Relation
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import DATG.Core.TotalUnimodularity

/-!
# DATG.Core.CutFlow — Cut–Flow Integrality, Arborescence Packing & Periodic Ehrhart Dilation

Pure, maximum-generality cut–flow integrality, arborescence packing, and clutter periodic Ehrhart
dilation engine for Directed Arithmetic Tensor Geometry (DATG):

1. **Dicut Lattice, Birkhoff Indicator Modularity, & Unique-Shore Bijection:**
   Finite capacitated directed multigraphs, dicut shores, exact ring-family closure, exact
   indicator modularity, divergence–dicut identity, and unique-shore bijection.
2. **Exact Functorial Reductions & Operadic Laws:**
   Weak duality, capacitated tight-dicut splitting, internal-vertex `k`-arc splitting, exact
   bipartite dicut–independent-set duality, vertex 1-cut and `st`-series–parallel `(min, +)`
   semiring laws, and denominator-killing homogenization.
3. **Robbins's Strong Orientation Theorem (1939):**
   Unconditional cycle-contraction proof of Robbins's strong orientation theorem and strong
   orientation `⇒` 2 disjoint dijoins.
4. **Integral Flow Rounding, Reversal Duality, Modular Peeling, & Gupta's Theorem:**
   Self-contained cycle/path fractional-arc rounding engine, exact reversal duality
   `ρ(k, D, w) + ρ(k, D.rev, w) = N_{≠0}(k, D, w)`, equitable modular peeling, and Gupta's
   bipartite cover-index theorem.
5. **Edmonds's Disjoint Spanning Out-Arborescence Theorem (1973) & Circular `r`-Flow Packer:**
   Self-contained Lovász submodular-peeling proof of capacitated Edmonds arborescence packing,
   exact-ceiling circular `r`-flow `⌈τ / r⌉` packing, and Eulerian `⌈τ / 2⌉` packing.
6. **General Clutter Periodic Ehrhart Dilation Theory:**
   Superadditivity of dilated packing, subadditivity of dilation rounding loss, zero-gap at
   multiples of any optimal denominator `Q`, monotone stabilization and eventual periodicity
   with `P_asym ∣ Q`, exact denominator spectrum (`HasOptDenom ↔ Δ = 0`, `P_asym` as exact gcd of
   all optimal denominators, dyadic and general base-`b` optimal packing criteria), basic-solution
   rationality & support bound (`|supp| ≤ |E|`), sharp strict rounding bound
   `Δ(c) < max 1 |E|`, Sylvester's Frobenius coin theorem, Frobenius period-collapse law, and
   canonical bridge to the dijoin clutter.
7. **Box-Polyhedron Extreme-Point Kernel & Basic Solutions:**
   `boxPoly_exists_min_trivial_tight_kernel` for compact integer-bounded box polyhedra.
8. **Undirected Connectivity, Bridges, & Bridge-Component Decomposition:**
   Undirected adjacency and reachability (`UndirAdj`, `UndirReach`), connected components
   (`undirComp`, `undirComps`), bridges (`IsBridge`), bridge-containing components (`bridgeComps`),
   non-bridge simple-cycle extraction (`exists_simple_cycle_through_nonBridge`), and monotonicity of
   bridge components under vertex-set contraction and parallel-arc replication.
-/

namespace DATG.Core.CutFlow

open scoped BigOperators

/-! ### Auxiliary Combinatorial Helpers -/

lemma exists_not_mem_of_ne_univ {α : Type*} [Fintype α] {s : Finset α}
    (hs : s ≠ Finset.univ) : ∃ x : α, x ∉ s := by
  by_contra h
  apply hs
  rw [Finset.eq_univ_iff_forall]
  intro x
  by_contra hx
  exact h ⟨x, hx⟩

/-- Any two maps with identical fiber cardinalities are intertwined by a bijection. -/
lemma equiv_of_fiber_card_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (e₁ e₂ : α → β)
    (hcard : ∀ b : β,
      (Finset.univ.filter fun a => e₁ a = b).card =
      (Finset.univ.filter fun a => e₂ a = b).card) :
    ∃ π : α ≃ α, ∀ a : α, e₂ (π a) = e₁ a := by
  classical
  have hfib : ∀ b : β, Fintype.card {a : α // e₁ a = b} = Fintype.card {a : α // e₂ a = b} := by
    intro b
    simpa [Fintype.card_subtype] using hcard b
  let φ : ∀ b : β, {a : α // e₁ a = b} ≃ {a : α // e₂ a = b} :=
    fun b => Fintype.equivOfCardEq (hfib b)
  let toF : α → α := fun a => (φ (e₁ a) ⟨a, rfl⟩).1
  let invF : α → α := fun a => ((φ (e₂ a)).symm ⟨a, rfl⟩).1
  have hto : ∀ a, e₂ (toF a) = e₁ a := fun a => (φ (e₁ a) ⟨a, rfl⟩).2
  have hinv : ∀ a, e₁ (invF a) = e₂ a := fun a => ((φ (e₂ a)).symm ⟨a, rfl⟩).2
  have hto_eq : ∀ a b (h : e₁ a = b), (φ b ⟨a, h⟩).1 = toF a := by
    rintro a _ rfl; rfl
  have hinv_eq : ∀ a b (h : e₂ a = b), ((φ b).symm ⟨a, h⟩).1 = invF a := by
    rintro a _ rfl; rfl
  have hleft : Function.LeftInverse invF toF := by
    intro a
    rw [← hinv_eq (toF a) (e₁ a) (hto a)]
    have hpair : (⟨toF a, hto a⟩ : {x : α // e₂ x = e₁ a}) = φ (e₁ a) ⟨a, rfl⟩ :=
      Subtype.ext rfl
    rw [hpair, Equiv.symm_apply_apply]
  have hright : Function.RightInverse invF toF := by
    intro a
    rw [← hto_eq (invF a) (e₂ a) (hinv a)]
    have hpair : (⟨invF a, hinv a⟩ : {x : α // e₁ x = e₂ a}) = (φ (e₂ a)).symm ⟨a, rfl⟩ :=
      Subtype.ext rfl
    rw [hpair, Equiv.apply_symm_apply]
  exact ⟨⟨toF, invF, hleft, hright⟩, hto⟩

/-- Build a finite family realizing prescribed multiplicities over a finite set. -/
lemma exists_fn_of_sum_card {α : Type*} [DecidableEq α] (s : Finset α) (m : α → ℕ) :
    ∃ f : Fin (∑ x ∈ s, m x) → α,
      (∀ i, f i ∈ s) ∧
      ∀ x ∈ s, (Finset.univ.filter fun i => f i = x).card = m x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert a s ha ih =>
    rcases ih with ⟨f, hfmem, hfcard⟩
    have hsum : ∑ x ∈ insert a s, m x = m a + ∑ x ∈ s, m x := Finset.sum_insert ha
    let g : Fin (m a + ∑ x ∈ s, m x) → α := Fin.addCases (fun _ => a) f
    let f' : Fin (∑ x ∈ insert a s, m x) → α := fun i => g (i.cast hsum)
    refine ⟨f', ?_, ?_⟩
    · intro i
      dsimp only [f', g]
      refine Fin.addCases ?_ ?_ (i.cast hsum)
      · intro _; simp
      · intro j; simp [hfmem j]
    · intro x hx
      have hcard_cast :
          (Finset.univ.filter fun i : Fin (∑ y ∈ insert a s, m y) => f' i = x).card =
          (Finset.univ.filter fun i : Fin (m a + ∑ y ∈ s, m y) => g i = x).card := by
        rw [Finset.card_filter, Finset.card_filter]
        exact Equiv.sum_comp (finCongr hsum) (fun i => if g i = x then (1 : ℕ) else 0)
      rw [hcard_cast, Finset.card_filter, Fin.sum_univ_add]
      have h1 : (∑ i : Fin (m a), if g (Fin.castAdd (∑ y ∈ s, m y) i) = x then (1 : ℕ) else 0) =
          if a = x then m a else 0 := by
        simp [g]
      have h2 : (∑ j : Fin (∑ y ∈ s, m y), if g (Fin.natAdd (m a) j) = x then (1 : ℕ) else 0) =
          (Finset.univ.filter fun j : Fin (∑ y ∈ s, m y) => f j = x).card := by
        rw [Finset.card_filter]
        simp [g]
      rw [h1, h2]
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · have hzero : (Finset.univ.filter fun j : Fin (∑ y ∈ s, m y) => f j = x).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hj
          exact ha (hj ▸ hfmem j)
        simp [hzero]
      · have hne : a ≠ x := fun h => ha (h ▸ hxs)
        simp [hne, hfcard x hxs]

/-! ## Section 1: Dicut Lattice, Birkhoff Indicator Modularity, & Unique-Shore Bijection -/

/-- A finite loopless directed multigraph with vertex type `V` and arc type `A`. -/
structure MultiDigraph (V A : Type*) where
  /-- Tail (source) vertex of an arc. -/
  src : A → V
  /-- Head (target) vertex of an arc. -/
  tgt : A → V
  /-- No arc is a self-loop. -/
  loopless : ∀ a : A, src a ≠ tgt a

section BasicDigraph

variable {V A : Type*} [DecidableEq V] [Fintype A]

/-- Arcs leaving a vertex subset `U` (`δ⁺(U)`). -/
def outArcs (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.src a ∈ U ∧ D.tgt a ∉ U

/-- Arcs entering a vertex subset `U` (`δ⁻(U)`). -/
def inArcs (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  Finset.univ.filter fun a => D.src a ∉ U ∧ D.tgt a ∈ U

/-- The dicut `δ⁺(U)` determined by a vertex set `U`. -/
abbrev dicut (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  outArcs D U

/-- Extended ring-family predicate: `δ⁻(U) = ∅` (includes `∅` and `univ`). -/
def IsClosedShore (D : MultiDigraph V A) (U : Finset V) : Prop :=
  inArcs D U = ∅

/-- Total capacity `w(δ⁺(U))` crossing out of `U`. -/
def cutCap (D : MultiDigraph V A) (w : A → ℕ) (U : Finset V) : ℕ :=
  ∑ a ∈ dicut D U, w a

/-- Boundary divergence `(∂ f)_v = f(δ⁺(v)) - f(δ⁻(v))` for any additive group `G`. -/
def div {G : Type*} [AddCommGroup G] (D : MultiDigraph V A) (f : A → G) (v : V) : G :=
  (∑ a ∈ outArcs D {v}, f a) - (∑ a ∈ inArcs D {v}, f a)

@[simp]
lemma mem_outArcs {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ outArcs D U ↔ D.src a ∈ U ∧ D.tgt a ∉ U := by
  simp [outArcs]

@[simp]
lemma mem_inArcs {D : MultiDigraph V A} {U : Finset V} {a : A} :
    a ∈ inArcs D U ↔ D.src a ∉ U ∧ D.tgt a ∈ U := by
  simp [inArcs]

lemma outArcs_singleton (D : MultiDigraph V A) (v : V) :
    outArcs D {v} = Finset.univ.filter fun a => D.src a = v := by
  ext a
  simp only [mem_outArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, fun ht => D.loopless a (h.trans ht.symm)⟩⟩

lemma inArcs_singleton (D : MultiDigraph V A) (v : V) :
    inArcs D {v} = Finset.univ.filter fun a => D.tgt a = v := by
  ext a
  simp only [mem_inArcs, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨fun hs => D.loopless a (hs.trans h.symm), h⟩⟩

lemma no_arc_entering {D : MultiDigraph V A} {U : Finset V} (hU : IsClosedShore D U)
    {a : A} (hsrc : D.src a ∉ U) : D.tgt a ∉ U := by
  intro htgt
  have ha : a ∈ inArcs D U := mem_inArcs.mpr ⟨hsrc, htgt⟩
  rw [hU] at ha
  exact Finset.notMem_empty a ha

lemma src_mem_of_tgt_mem {D : MultiDigraph V A} {U : Finset V} (hU : IsClosedShore D U)
    {a : A} (htgt : D.tgt a ∈ U) : D.src a ∈ U := by
  by_contra hsrc
  exact no_arc_entering hU hsrc htgt

lemma cutCap_scale (D : MultiDigraph V A) (w : A → ℕ) (c : ℕ) (U : Finset V) :
    cutCap D (fun a => c * w a) U = c * cutCap D w U := by
  simp [cutCap, Finset.mul_sum]

/-- Closed shores form a ring family (closed under `∪`). -/
theorem isClosedShore_union {D : MultiDigraph V A} {U₁ U₂ : Finset V}
    (h₁ : IsClosedShore D U₁) (h₂ : IsClosedShore D U₂) :
    IsClosedShore D (U₁ ∪ U₂) := by
  rw [IsClosedShore, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_inArcs, Finset.mem_union, Finset.mem_union, not_or] at ha
  rcases ha.2 with ht | ht
  · exact ha.1.1 (src_mem_of_tgt_mem h₁ ht)
  · exact ha.1.2 (src_mem_of_tgt_mem h₂ ht)

/-- Closed shores are closed under `∩`. -/
theorem isClosedShore_inter {D : MultiDigraph V A} {U₁ U₂ : Finset V}
    (h₁ : IsClosedShore D U₁) (h₂ : IsClosedShore D U₂) :
    IsClosedShore D (U₁ ∩ U₂) := by
  rw [IsClosedShore, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_inArcs, Finset.mem_inter, Finset.mem_inter] at ha
  exact ha.1 ⟨src_mem_of_tgt_mem h₁ ha.2.1, src_mem_of_tgt_mem h₂ ha.2.2⟩

section DecEqABasic

variable [DecidableEq A]

/-- **Exact Indicator Modularity:**
For any two closed shores `U₁, U₂`, the arc indicators of their dicuts satisfy
`1_{δ⁺(U₁)} + 1_{δ⁺(U₂)} = 1_{δ⁺(U₁ ∪ U₂)} + 1_{δ⁺(U₁ ∩ U₂)}` identically on every arc. -/
theorem dicut_indicator_modularity {D : MultiDigraph V A} {U₁ U₂ : Finset V}
    (h₁ : IsClosedShore D U₁) (h₂ : IsClosedShore D U₂) (a : A) :
    (if a ∈ dicut D U₁ then (1 : ℕ) else 0) + (if a ∈ dicut D U₂ then 1 else 0) =
    (if a ∈ dicut D (U₁ ∪ U₂) then 1 else 0) + (if a ∈ dicut D (U₁ ∩ U₂) then 1 else 0) := by
  by_cases hs1 : D.src a ∈ U₁ <;> by_cases hs2 : D.src a ∈ U₂ <;>
    by_cases ht1 : D.tgt a ∈ U₁ <;> by_cases ht2 : D.tgt a ∈ U₂
  all_goals
    first
    | (exfalso; exact hs1 (src_mem_of_tgt_mem h₁ ht1))
    | (exfalso; exact hs2 (src_mem_of_tgt_mem h₂ ht2))
    | simp [hs1, hs2, ht1, ht2]

/-- Weighted cut capacities are exact-modular on closed shores. -/
theorem cutCap_modularity {D : MultiDigraph V A} (w : A → ℕ) {U₁ U₂ : Finset V}
    (h₁ : IsClosedShore D U₁) (h₂ : IsClosedShore D U₂) :
    cutCap D w U₁ + cutCap D w U₂ = cutCap D w (U₁ ∪ U₂) + cutCap D w (U₁ ∩ U₂) := by
  have hrew : ∀ U : Finset V, cutCap D w U =
      ∑ a : A, (if a ∈ dicut D U then 1 else 0) * w a := by
    intro U
    calc cutCap D w U
        = ∑ a ∈ Finset.univ.filter (fun a => a ∈ dicut D U), w a := by
          rw [cutCap]; congr 1; ext a; simp
      _ = ∑ a : A, if a ∈ dicut D U then w a else 0 := Finset.sum_filter _ _
      _ = ∑ a : A, (if a ∈ dicut D U then 1 else 0) * w a :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [hrew U₁, hrew U₂, hrew (U₁ ∪ U₂), hrew (U₁ ∩ U₂), ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_mul, ← add_mul, dicut_indicator_modularity h₁ h₂ a]

/-- **Exact Intersection Identity:**
`δ⁺(U₁) ∩ δ⁺(U₂) = δ⁺(U₁ ∪ U₂) ∩ δ⁺(U₁ ∩ U₂)` holds for any two vertex sets `U₁, U₂`. -/
theorem dicut_inter_eq_union_inter (D : MultiDigraph V A) (U₁ U₂ : Finset V) :
    dicut D U₁ ∩ dicut D U₂ = dicut D (U₁ ∪ U₂) ∩ dicut D (U₁ ∩ U₂) := by
  ext a
  simp only [Finset.mem_inter, mem_outArcs, Finset.mem_union, not_or, not_and]
  constructor
  · rintro ⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩
    exact ⟨⟨Or.inl hs1, ⟨ht1, ht2⟩⟩, ⟨⟨hs1, hs2⟩, fun _ => ht2⟩⟩
  · rintro ⟨⟨_, ⟨ht1, ht2⟩⟩, ⟨⟨hs1, hs2⟩, _⟩⟩
    exact ⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩

/-- Exact union identity `δ⁺(U₁) ∪ δ⁺(U₂) = δ⁺(U₁ ∪ U₂) ∪ δ⁺(U₁ ∩ U₂)` for closed shores. -/
theorem dicut_union_eq_union_union {D : MultiDigraph V A} {U₁ U₂ : Finset V}
    (h₁ : IsClosedShore D U₁) (h₂ : IsClosedShore D U₂) :
    dicut D U₁ ∪ dicut D U₂ = dicut D (U₁ ∪ U₂) ∪ dicut D (U₁ ∩ U₂) := by
  ext a
  by_cases hs1 : D.src a ∈ U₁ <;> by_cases hs2 : D.src a ∈ U₂ <;>
    by_cases ht1 : D.tgt a ∈ U₁ <;> by_cases ht2 : D.tgt a ∈ U₂
  all_goals
    first
    | (exfalso; exact hs1 (src_mem_of_tgt_mem h₁ ht1))
    | (exfalso; exact hs2 (src_mem_of_tgt_mem h₂ ht2))
    | simp [hs1, hs2, ht1, ht2]

/-- Complement inclusion used in tight-dicut gluing: `δ⁺(W ∩ U) \ δ⁺(U) ⊆ δ⁺(W)`. -/
lemma dicut_inter_sdiff_subset (D : MultiDigraph V A) (W U : Finset V) :
    dicut D (W ∩ U) \ dicut D U ⊆ dicut D W := by
  intro a ha
  rw [Finset.mem_sdiff, mem_outArcs, mem_outArcs, Finset.mem_inter, Finset.mem_inter] at ha
  have hsW : D.src a ∈ W := ha.1.1.1
  have hsU : D.src a ∈ U := ha.1.1.2
  have htU : D.tgt a ∈ U := by
    by_contra ht
    exact ha.2 ⟨hsU, ht⟩
  have htW : D.tgt a ∉ W := fun ht => ha.1.2 ⟨ht, htU⟩
  exact mem_outArcs.mpr ⟨hsW, htW⟩

/-- Complement inclusion used in tight-dicut gluing: `δ⁺(W ∪ U) \ δ⁺(U) ⊆ δ⁺(W)`. -/
lemma dicut_union_sdiff_subset (D : MultiDigraph V A) (W U : Finset V) :
    dicut D (W ∪ U) \ dicut D U ⊆ dicut D W := by
  intro a ha
  rw [Finset.mem_sdiff, mem_outArcs, mem_outArcs, Finset.mem_union, Finset.mem_union] at ha
  have htW : D.tgt a ∉ W := fun ht => ha.1.2 (Or.inl ht)
  have htU : D.tgt a ∉ U := fun ht => ha.1.2 (Or.inr ht)
  have hsW : D.src a ∈ W := by
    rcases ha.1.1 with h | h
    · exact h
    · exfalso; exact ha.2 ⟨h, htU⟩
  exact mem_outArcs.mpr ⟨hsW, htW⟩

/-- General divergence–cut identity on any vertex subset `U`. -/
theorem sum_div_eq_sub {G : Type*} [AddCommGroup G] (D : MultiDigraph V A)
    (f : A → G) (U : Finset V) :
    ∑ v ∈ U, div D f v = (∑ a ∈ outArcs D U, f a) - (∑ a ∈ inArcs D U, f a) := by
  have h1 : ∑ v ∈ U, ∑ a ∈ outArcs D {v}, f a =
      ∑ a ∈ Finset.univ.filter (fun a => D.src a ∈ U), f a := by
    trans ∑ v ∈ U, ∑ a : A, if D.src a = v then f a else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [outArcs_singleton, Finset.sum_filter]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : D.src a ∈ U <;> simp [h]
  have h2 : ∑ v ∈ U, ∑ a ∈ inArcs D {v}, f a =
      ∑ a ∈ Finset.univ.filter (fun a => D.tgt a ∈ U), f a := by
    trans ∑ v ∈ U, ∑ a : A, if D.tgt a = v then f a else 0
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [inArcs_singleton, Finset.sum_filter]
    · rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : D.tgt a ∈ U <;> simp [h]
  let S_int : Finset A := Finset.univ.filter fun a => D.src a ∈ U ∧ D.tgt a ∈ U
  have hsrc_split :
      (Finset.univ.filter fun a => D.src a ∈ U) = S_int ∪ outArcs D U := by
    ext a
    simp only [S_int, outArcs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsrc_disj : Disjoint S_int (outArcs D U) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [S_int, outArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact ha2.2 ha1.2
  have htgt_split :
      (Finset.univ.filter fun a => D.tgt a ∈ U) = S_int ∪ inArcs D U := by
    ext a
    simp only [S_int, inArcs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have htgt_disj : Disjoint S_int (inArcs D U) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [S_int, inArcs, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact ha2.1 ha1.1
  calc ∑ v ∈ U, div D f v
      = (∑ v ∈ U, ∑ a ∈ outArcs D {v}, f a) - (∑ v ∈ U, ∑ a ∈ inArcs D {v}, f a) := by
        simp [div, Finset.sum_sub_distrib]
    _ = (∑ a ∈ S_int, f a + ∑ a ∈ outArcs D U, f a) -
        (∑ a ∈ S_int, f a + ∑ a ∈ inArcs D U, f a) := by
        rw [h1, h2, hsrc_split, htgt_split, Finset.sum_union hsrc_disj, Finset.sum_union htgt_disj]
    _ = (∑ a ∈ outArcs D U, f a) - (∑ a ∈ inArcs D U, f a) := by
        abel

/-- **Exact Divergence–Dicut Identity:**
For every closed shore (in particular every dicut shore) `U`,
`∑ v ∈ U, div D f v = ∑ a ∈ dicut D U, f a`. -/
theorem sum_div_dicutShore {G : Type*} [AddCommGroup G] (D : MultiDigraph V A)
    (f : A → G) {U : Finset V} (hU : IsClosedShore D U) :
    ∑ v ∈ U, div D f v = ∑ a ∈ dicut D U, f a := by
  rw [sum_div_eq_sub, hU]
  simp

end DecEqABasic

section FiniteV

variable [Fintype V]

lemma inArcs_eq_outArcs_compl (D : MultiDigraph V A) (U : Finset V) :
    inArcs D U = outArcs D Uᶜ := by
  ext a
  simp

lemma outArcs_eq_inArcs_compl (D : MultiDigraph V A) (U : Finset V) :
    outArcs D U = inArcs D Uᶜ := by
  ext a
  simp

/-- A proper nonempty dicut shore `U ∈ 𝒰(D)`: nonempty, proper, with `δ⁻(U) = ∅`. -/
def IsDicutShore (D : MultiDigraph V A) (U : Finset V) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ inArcs D U = ∅

/-- Predicate asserting that `D` is not strongly connected (admits at least one dicut shore). -/
def HasDicut (D : MultiDigraph V A) : Prop :=
  ∃ U : Finset V, IsDicutShore D U

/-- Cut-based weak connectivity: no nonempty proper subset is isolated in both directions. -/
def WeaklyConnected (D : MultiDigraph V A) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ →
    (outArcs D U).Nonempty ∨ (inArcs D U).Nonempty

/-- An arc subset `J` is a dijoin if it intersects every dicut of `D`. -/
def IsDijoin [DecidableEq A] (D : MultiDigraph V A) (J : Finset A) : Prop :=
  ∀ U : Finset V, IsDicutShore D U → (J ∩ dicut D U).Nonempty

/-- Existence of a `w`-capacitated integral packing of `m` dijoins. -/
def HasDijoinPacking [DecidableEq A] (D : MultiDigraph V A) (w : A → ℕ) (m : ℕ) : Prop :=
  ∃ J : Fin m → Finset A,
    (∀ i, IsDijoin D (J i)) ∧
    (∀ a : A, (∑ i : Fin m, if a ∈ J i then 1 else 0) ≤ w a)

/-- Minimum dicut capacity `τ_dc(D, w)`. -/
noncomputable def tauDC (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  sInf { k : ℕ | ∃ U : Finset V, IsDicutShore D U ∧ cutCap D w U = k }

/-- Maximum integral `w`-capacitated dijoin packing number `ν_dj(D, w)`. -/
noncomputable def nuDJ [DecidableEq A] (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  sSup { m : ℕ | HasDijoinPacking D w m }

lemma isClosedShore_of_isDicutShore {D : MultiDigraph V A} {U : Finset V}
    (hU : IsDicutShore D U) : IsClosedShore D U :=
  hU.2.2

lemma dicut_nonempty_of_weaklyConnected {D : MultiDigraph V A} (hW : WeaklyConnected D)
    {U : Finset V} (hU : IsDicutShore D U) : (dicut D U).Nonempty := by
  rcases hW U hU.1 hU.2.1 with h | h
  · exact h
  · rw [hU.2.2] at h
    exact (Finset.not_nonempty_empty h).elim

/-- Dicut shores are closed under proper union. -/
theorem isDicutShore_union {D : MultiDigraph V A} {U₁ U₂ : Finset V}
    (h₁ : IsDicutShore D U₁) (h₂ : IsDicutShore D U₂) (hproper : U₁ ∪ U₂ ≠ Finset.univ) :
    IsDicutShore D (U₁ ∪ U₂) :=
  ⟨h₁.1.mono Finset.subset_union_left, hproper, isClosedShore_union h₁.2.2 h₂.2.2⟩

/-- Dicut shores are closed under nonempty intersection. -/
theorem isDicutShore_inter {D : MultiDigraph V A} {U₁ U₂ : Finset V}
    (h₁ : IsDicutShore D U₁) (h₂ : IsDicutShore D U₂) (hne : (U₁ ∩ U₂).Nonempty) :
    IsDicutShore D (U₁ ∩ U₂) := by
  refine ⟨hne, ?_, isClosedShore_inter h₁.2.2 h₂.2.2⟩
  intro hEq
  apply h₁.2.1
  exact Finset.eq_univ_iff_forall.mpr fun v => (Finset.mem_inter.mp (hEq ▸ Finset.mem_univ v)).1

/-- Conservation of total divergence: `∑ v : V, div D f v = 0`. -/
theorem sum_div_univ [DecidableEq A] {G : Type*} [AddCommGroup G] (D : MultiDigraph V A)
    (f : A → G) : ∑ v : V, div D f v = 0 := by
  rw [sum_div_eq_sub]
  have ho : outArcs D Finset.univ = ∅ := by ext a; simp
  have hi : inArcs D Finset.univ = ∅ := by ext a; simp
  simp [ho, hi]

/-- **Unique-Shore Bijection (Injectivity):**
On any weakly connected digraph, distinct dicut shores determine distinct dicuts. -/
theorem dicut_inj_on_shores {D : MultiDigraph V A} (hW : WeaklyConnected D)
    {U₁ U₂ : Finset V} (h₁ : IsDicutShore D U₁) (h₂ : IsDicutShore D U₂)
    (heq : dicut D U₁ = dicut D U₂) : U₁ = U₂ := by
  have hsdiff_empty : ∀ {X Y : Finset V},
      IsDicutShore D X → IsDicutShore D Y → dicut D X = dicut D Y → X \ Y = ∅ := by
    intro X Y hX hY hXY
    by_contra hne
    have hnonempty : (X \ Y).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hne_univ : X \ Y ≠ Finset.univ := by
      intro hu
      rcases hY.1 with ⟨y, hy⟩
      have : y ∈ X \ Y := hu ▸ Finset.mem_univ y
      exact (Finset.mem_sdiff.mp this).2 hy
    have hout : outArcs D (X \ Y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [mem_outArcs, Finset.mem_sdiff, Finset.mem_sdiff] at ha
      rcases ha with ⟨⟨hsX, hsY⟩, htXY⟩
      by_cases htY : D.tgt a ∈ Y
      · exact hsY (src_mem_of_tgt_mem hY.2.2 htY)
      · have htX : D.tgt a ∉ X := fun h => htXY ⟨h, htY⟩
        have haX : a ∈ dicut D X := mem_outArcs.mpr ⟨hsX, htX⟩
        rw [hXY, mem_outArcs] at haX
        exact hsY haX.1
    have hin : inArcs D (X \ Y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [mem_inArcs, Finset.mem_sdiff, Finset.mem_sdiff] at ha
      rcases ha with ⟨hsXY, ⟨htX, htY⟩⟩
      have hsX : D.src a ∈ X := src_mem_of_tgt_mem hX.2.2 htX
      have hsY : D.src a ∈ Y := by
        by_contra h
        exact hsXY ⟨hsX, h⟩
      have haY : a ∈ dicut D Y := mem_outArcs.mpr ⟨hsY, htY⟩
      rw [← hXY, mem_outArcs] at haY
      exact haY.2 htX
    rcases hW (X \ Y) hnonempty hne_univ with ho | hi
    · rw [hout] at ho; exact Finset.not_nonempty_empty ho
    · rw [hin] at hi; exact Finset.not_nonempty_empty hi
  have h12 : U₁ \ U₂ = ∅ := hsdiff_empty h₁ h₂ heq
  have h21 : U₂ \ U₁ = ∅ := hsdiff_empty h₂ h₁ heq.symm
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h12)
    (Finset.sdiff_eq_empty_iff_subset.mp h21)

/-- The canonical bijection between dicut shores and dicuts on a weakly connected digraph. -/
noncomputable def uniqueShoreEquiv {D : MultiDigraph V A} (hW : WeaklyConnected D) :
    { U : Finset V // IsDicutShore D U } ≃
    { C : Finset A // ∃ U : Finset V, IsDicutShore D U ∧ dicut D U = C } :=
  Equiv.ofBijective
    (fun U => ⟨dicut D U.1, ⟨U.1, U.2, rfl⟩⟩)
    ⟨fun U₁ U₂ h => Subtype.ext (dicut_inj_on_shores hW U₁.2 U₂.2 (congrArg Subtype.val h)),
     fun ⟨C, hC⟩ => by
       rcases hC with ⟨U, hU, rfl⟩
       exact ⟨⟨U, hU⟩, rfl⟩⟩

/-! #### Basic `tauDC`, `nuDJ`, and Weak Duality Lemmas -/

lemma tauDC_le {D : MultiDigraph V A} {w : A → ℕ} {U : Finset V} (hU : IsDicutShore D U) :
    tauDC D w ≤ cutCap D w U :=
  Nat.sInf_le ⟨U, hU, rfl⟩

lemma le_tauDC {D : MultiDigraph V A} {w : A → ℕ} {k : ℕ} (hD : HasDicut D)
    (hk : ∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U) :
    k ≤ tauDC D w := by
  rcases hD with ⟨U₀, hU₀⟩
  refine le_csInf ⟨cutCap D w U₀, U₀, hU₀, rfl⟩ ?_
  rintro _ ⟨U, hU, rfl⟩
  exact hk U hU

lemma exists_min_dicut {D : MultiDigraph V A} (w : A → ℕ) (hD : HasDicut D) :
    ∃ U : Finset V, IsDicutShore D U ∧ cutCap D w U = tauDC D w := by
  rcases hD with ⟨U₀, hU₀⟩
  exact Nat.sInf_mem (s := { k : ℕ | ∃ U : Finset V, IsDicutShore D U ∧ cutCap D w U = k })
    ⟨cutCap D w U₀, U₀, hU₀, rfl⟩

lemma tauDC_scale {D : MultiDigraph V A} (w : A → ℕ) (c : ℕ) (hD : HasDicut D) :
    tauDC D (fun a => c * w a) = c * tauDC D w := by
  refine le_antisymm ?_ ?_
  · rcases exists_min_dicut w hD with ⟨U, hU, hmin⟩
    calc tauDC D (fun a => c * w a)
        ≤ cutCap D (fun a => c * w a) U := tauDC_le hU
      _ = c * cutCap D w U := cutCap_scale D w c U
      _ = c * tauDC D w := by rw [hmin]
  · refine le_tauDC hD fun U hU => ?_
    rw [cutCap_scale]
    exact Nat.mul_le_mul_left c (tauDC_le hU)

section DecEqA

variable [DecidableEq A]

lemma hasDijoinPacking_zero (D : MultiDigraph V A) (w : A → ℕ) :
    HasDijoinPacking D w 0 :=
  ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩

lemma hasDijoinPacking_mono {D : MultiDigraph V A} {w : A → ℕ} {m₁ m₂ : ℕ}
    (h : m₁ ≤ m₂) (hpack : HasDijoinPacking D w m₂) : HasDijoinPacking D w m₁ := by
  rcases hpack with ⟨J, hJ, hcap⟩
  refine ⟨fun i => J (i.castLE h), fun i => hJ _, fun a => ?_⟩
  refine le_trans ?_ (hcap a)
  calc (∑ i : Fin m₁, if a ∈ J (i.castLE h) then 1 else 0)
      = ∑ i ∈ Finset.univ.image (Fin.castLE h), if a ∈ J i then 1 else 0 := by
        rw [Finset.sum_image]
        intro x _ y _ hxy
        exact Fin.ext (by simpa using congrArg Fin.val hxy)
    _ ≤ ∑ i : Fin m₂, if a ∈ J i then 1 else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Every capacitated dijoin packing has size at most the capacity of any dicut. -/
lemma packing_le_cutCap {D : MultiDigraph V A} {w : A → ℕ} {m : ℕ}
    (hpack : HasDijoinPacking D w m) {U : Finset V} (hU : IsDicutShore D U) :
    m ≤ cutCap D w U := by
  rcases hpack with ⟨J, hJ, hcap⟩
  calc m = ∑ _i : Fin m, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin m, ∑ a ∈ dicut D U, if a ∈ J i then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases hJ i U hU with ⟨a, ha⟩
        rw [Finset.mem_inter] at ha
        calc (1 : ℕ) = if a ∈ J i then 1 else 0 := by simp [ha.1]
          _ ≤ ∑ b ∈ dicut D U, if b ∈ J i then 1 else 0 :=
              Finset.single_le_sum (f := fun b => if b ∈ J i then 1 else 0)
                (fun _ _ => Nat.zero_le _) ha.2
    _ = ∑ a ∈ dicut D U, ∑ i : Fin m, if a ∈ J i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ a ∈ dicut D U, w a := Finset.sum_le_sum fun a _ => hcap a

lemma hasDijoinPacking_bddAbove {D : MultiDigraph V A} (w : A → ℕ) (hD : HasDicut D) :
    BddAbove { m : ℕ | HasDijoinPacking D w m } := by
  rcases hD with ⟨U, hU⟩
  exact ⟨cutCap D w U, fun _ hm => packing_le_cutCap hm hU⟩

lemma hasDijoinPacking_nuDJ {D : MultiDigraph V A} (w : A → ℕ) (hD : HasDicut D) :
    HasDijoinPacking D w (nuDJ D w) :=
  Nat.sSup_mem ⟨0, hasDijoinPacking_zero D w⟩ (hasDijoinPacking_bddAbove w hD)

lemma le_nuDJ_of_hasDijoinPacking {D : MultiDigraph V A} {w : A → ℕ} {m : ℕ}
    (hD : HasDicut D) (hpack : HasDijoinPacking D w m) : m ≤ nuDJ D w :=
  le_csSup (hasDijoinPacking_bddAbove w hD) hpack

lemma le_nuDJ_iff {D : MultiDigraph V A} {w : A → ℕ} {m : ℕ} (hD : HasDicut D) :
    m ≤ nuDJ D w ↔ HasDijoinPacking D w m :=
  ⟨fun h => hasDijoinPacking_mono h (hasDijoinPacking_nuDJ w hD),
   le_nuDJ_of_hasDijoinPacking hD⟩

/-- **Weak Duality:** On every non-strongly-connected capacitated digraph,
`ν_dj(D, w) ≤ τ_dc(D, w)`. -/
theorem weak_duality {D : MultiDigraph V A} (w : A → ℕ) (hD : HasDicut D) :
    nuDJ D w ≤ tauDC D w := by
  rcases exists_min_dicut w hD with ⟨U, hU, hmin⟩
  rw [← hmin]
  exact packing_le_cutCap (hasDijoinPacking_nuDJ w hD) hU

/-! ## Section 2: Exact Functorial Reductions & Operadic Laws -/

/-! #### 2.1 Capacitated Tight-Dicut Splitting Law -/

/-- Contract `Uᶜ` to a single sink `none`, keeping `u ∈ U` as `some u` (`D / Uᶜ`). -/
def contractOutside (D : MultiDigraph V A) (U : Finset V) :
    MultiDigraph (Option {v : V // v ∈ U}) {a : A // D.src a ∈ U} where
  src a := some ⟨D.src a.1, a.2⟩
  tgt a := if h : D.tgt a.1 ∈ U then some ⟨D.tgt a.1, h⟩ else none
  loopless a h := by
    by_cases ht : D.tgt a.1 ∈ U
    · simp only [ht, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
      exact D.loopless a.1 h
    · simp [ht] at h

/-- Contract `U` to a single source `none`, keeping `v ∉ U` as `some v` (`D / U`). -/
def contractInside (D : MultiDigraph V A) (U : Finset V) :
    MultiDigraph (Option {v : V // v ∉ U}) {a : A // D.tgt a ∉ U} where
  src a := if h : D.src a.1 ∈ U then none else some ⟨D.src a.1, h⟩
  tgt a := some ⟨D.tgt a.1, a.2⟩
  loopless a h := by
    by_cases hs : D.src a.1 ∈ U
    · simp [hs] at h
    · simp only [hs, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
      exact D.loopless a.1 h

/-- Lift a vertex subset of `D / Uᶜ` to `V` (mapping `none` to `Uᶜ`). -/
def liftOutside (U : Finset V) (X : Finset (Option {v : V // v ∈ U})) : Finset V :=
  Finset.univ.filter fun v => if h : v ∈ U then some ⟨v, h⟩ ∈ X else none ∈ X

/-- Lift a vertex subset of `D / U` to `V` (mapping `none` to `U`). -/
def liftInside (U : Finset V) (X : Finset (Option {v : V // v ∉ U})) : Finset V :=
  Finset.univ.filter fun v => if h : v ∈ U then none ∈ X else some ⟨v, h⟩ ∈ X

omit [DecidableEq A] in
lemma isDicutShore_liftOutside {D : MultiDigraph V A} {U : Finset V}
    (hU : IsDicutShore D U) {X : Finset (Option {v : V // v ∈ U})}
    (hX : IsDicutShore (contractOutside D U) X) :
    IsDicutShore D (liftOutside U X) ∧
    (dicut (contractOutside D U) X).map ⟨Subtype.val, Subtype.val_injective⟩ =
      dicut D (liftOutside U X) := by
  have hne : (liftOutside U X).Nonempty := by
    rcases hX.1 with ⟨x, hx⟩
    rcases x with _ | ⟨v, hv⟩
    · rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨v, hv⟩
      exact ⟨v, by simp [liftOutside, hv, hx]⟩
    · exact ⟨v, by simp [liftOutside, hv, hx]⟩
  have hproper : liftOutside U X ≠ Finset.univ := by
    intro hEq
    apply hX.2.1
    rw [Finset.eq_univ_iff_forall]
    intro x
    rcases x with _ | ⟨v, hv⟩
    · rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨v, hv⟩
      have := hEq ▸ Finset.mem_univ v
      simpa [liftOutside, hv] using this
    · have := hEq ▸ Finset.mem_univ v
      simpa [liftOutside, hv] using this
  have hin : inArcs D (liftOutside U X) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_inArcs] at ha
    by_cases hs : D.src a ∈ U
    · have ha_in : ⟨a, hs⟩ ∈ inArcs (contractOutside D U) X := by
        rw [mem_inArcs]
        refine ⟨by simpa [contractOutside, liftOutside, hs] using ha.1, ?_⟩
        by_cases ht : D.tgt a ∈ U <;> simpa [contractOutside, liftOutside, ht] using ha.2
      rw [hX.2.2] at ha_in
      exact Finset.notMem_empty _ ha_in
    · have ht : D.tgt a ∉ U := no_arc_entering hU.2.2 hs
      simp only [liftOutside, Finset.mem_filter, Finset.mem_univ, true_and, hs, ht,
        ↓reduceDIte] at ha
      exact ha.1 ha.2
  refine ⟨⟨hne, hproper, hin⟩, ?_⟩
  ext a
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_outArcs]
  constructor
  · rintro ⟨⟨a', hs'⟩, ⟨hsrc, htgt⟩, rfl⟩
    refine ⟨by simpa [contractOutside, liftOutside, hs'] using hsrc, ?_⟩
    by_cases ht : D.tgt a' ∈ U <;> simpa [contractOutside, liftOutside, ht] using htgt
  · rintro ⟨hsrc, htgt⟩
    have hs : D.src a ∈ U := by
      by_contra hs
      have ht : D.tgt a ∉ U := no_arc_entering hU.2.2 hs
      simp only [liftOutside, Finset.mem_filter, Finset.mem_univ, true_and, hs, ht,
        ↓reduceDIte] at hsrc htgt
      exact htgt hsrc
    refine ⟨⟨a, hs⟩, ⟨by simpa [contractOutside, liftOutside, hs] using hsrc, ?_⟩, rfl⟩
    by_cases ht : D.tgt a ∈ U <;> simpa [contractOutside, liftOutside, ht] using htgt

omit [DecidableEq A] in
lemma isDicutShore_liftInside {D : MultiDigraph V A} {U : Finset V}
    (hU : IsDicutShore D U) {X : Finset (Option {v : V // v ∉ U})}
    (hX : IsDicutShore (contractInside D U) X) :
    IsDicutShore D (liftInside U X) ∧
    (dicut (contractInside D U) X).map ⟨Subtype.val, Subtype.val_injective⟩ =
      dicut D (liftInside U X) := by
  have hne : (liftInside U X).Nonempty := by
    rcases hX.1 with ⟨x, hx⟩
    rcases x with _ | ⟨v, hv⟩
    · rcases hU.1 with ⟨v, hv⟩
      exact ⟨v, by simp [liftInside, hv, hx]⟩
    · exact ⟨v, by simp [liftInside, hv, hx]⟩
  have hproper : liftInside U X ≠ Finset.univ := by
    intro hEq
    apply hX.2.1
    rw [Finset.eq_univ_iff_forall]
    intro x
    rcases x with _ | ⟨v, hv⟩
    · rcases hU.1 with ⟨v, hv⟩
      have := hEq ▸ Finset.mem_univ v
      simpa [liftInside, hv] using this
    · have := hEq ▸ Finset.mem_univ v
      simpa [liftInside, hv] using this
  have hin : inArcs D (liftInside U X) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    rw [mem_inArcs] at ha
    by_cases ht : D.tgt a ∈ U
    · have hs : D.src a ∈ U := src_mem_of_tgt_mem hU.2.2 ht
      simp only [liftInside, Finset.mem_filter, Finset.mem_univ, true_and, hs, ht,
        ↓reduceDIte] at ha
      exact ha.1 ha.2
    · have ha_in : ⟨a, ht⟩ ∈ inArcs (contractInside D U) X := by
        rw [mem_inArcs]
        refine ⟨?_, by simpa [contractInside, liftInside, ht] using ha.2⟩
        by_cases hs : D.src a ∈ U <;> simpa [contractInside, liftInside, hs] using ha.1
      rw [hX.2.2] at ha_in
      exact Finset.notMem_empty _ ha_in
  refine ⟨⟨hne, hproper, hin⟩, ?_⟩
  ext a
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_outArcs]
  constructor
  · rintro ⟨⟨a', ht'⟩, ⟨hsrc, htgt⟩, rfl⟩
    refine ⟨?_, by simpa [contractInside, liftInside, ht'] using htgt⟩
    by_cases hs : D.src a' ∈ U <;> simpa [contractInside, liftInside, hs] using hsrc
  · rintro ⟨hsrc, htgt⟩
    have ht : D.tgt a ∉ U := by
      intro htU
      have hsU : D.src a ∈ U := src_mem_of_tgt_mem hU.2.2 htU
      simp only [liftInside, Finset.mem_filter, Finset.mem_univ, true_and, hsU, htU,
        ↓reduceDIte] at hsrc htgt
      exact htgt hsrc
    refine ⟨⟨a, ht⟩, ⟨?_, by simpa [contractInside, liftInside, ht] using htgt⟩, rfl⟩
    by_cases hs : D.src a ∈ U <;> simpa [contractInside, liftInside, hs] using hsrc

omit [DecidableEq A] in
lemma hasDicut_contractOutside {D : MultiDigraph V A} {U : Finset V} (hU : IsDicutShore D U) :
    HasDicut (contractOutside D U) := by
  let X : Finset (Option {v : V // v ∈ U}) := Finset.univ.filter fun x => x.isSome = true
  refine ⟨X, ?_, ?_, ?_⟩
  · rcases hU.1 with ⟨v, hv⟩
    exact ⟨some ⟨v, hv⟩, by simp [X]⟩
  · intro hEq
    have : (none : Option {v : V // v ∈ U}) ∈ X := hEq ▸ Finset.mem_univ none
    simp [X] at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp [X, contractOutside] at ha

omit [DecidableEq A] in
lemma hasDicut_contractInside {D : MultiDigraph V A} {U : Finset V} (hU : IsDicutShore D U) :
    HasDicut (contractInside D U) := by
  refine ⟨{none}, Finset.singleton_nonempty none, ?_, ?_⟩
  · intro hEq
    rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨v, hv⟩
    have : (some ⟨v, hv⟩ : Option {v : V // v ∉ U}) ∈ ({none} : Finset _) :=
      hEq ▸ Finset.mem_univ _
    simp at this
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    simp [contractInside] at ha

/-- In a tight dicut `X` of capacity `k`, every dijoin in a `k`-packing hits `X` in a unique arc
and every arc of `X` is saturated to capacity `wB b`. -/
lemma tight_dicut_packing_exact {W B : Type*} [Fintype W] [DecidableEq W]
    [Fintype B] [DecidableEq B] {k : ℕ}
    (E : MultiDigraph W B) (wB : B → ℕ) (X : Finset W) (J : Fin k → Finset B)
    (hX : IsDicutShore E X) (hJB : ∀ i, IsDijoin E (J i))
    (hcapB : ∀ b, (∑ i : Fin k, if b ∈ J i then 1 else 0) ≤ wB b)
    (hcutB : cutCap E wB X = k) :
    (∀ i, (J i ∩ dicut E X).card = 1) ∧
    (∀ b ∈ dicut E X, (∑ i : Fin k, if b ∈ J i then 1 else 0) = wB b) := by
  have hge1 : ∀ i : Fin k, 1 ≤ (J i ∩ dicut E X).card := fun i =>
    Finset.card_pos.mpr (hJB i X hX)
  have hsum_eq : ∑ i : Fin k, (J i ∩ dicut E X).card = ∑ b ∈ dicut E X, wB b := by
    have h1 : k ≤ ∑ i : Fin k, (J i ∩ dicut E X).card := by
      calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, (J i ∩ dicut E X).card := Finset.sum_le_sum fun i _ => hge1 i
    have h2 : ∑ i : Fin k, (J i ∩ dicut E X).card ≤ ∑ b ∈ dicut E X, wB b := by
      calc ∑ i : Fin k, (J i ∩ dicut E X).card
          = ∑ i : Fin k, ∑ b ∈ dicut E X, if b ∈ J i then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
        _ = ∑ b ∈ dicut E X, ∑ i : Fin k, if b ∈ J i then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ b ∈ dicut E X, wB b := Finset.sum_le_sum fun b _ => hcapB b
    rw [cutCap] at hcutB
    omega
  have hsum_i : ∑ i : Fin k, (J i ∩ dicut E X).card = ∑ _i : Fin k, 1 := by
    rw [hsum_eq, ← cutCap, hcutB]; simp
  have hcard1 : ∀ i : Fin k, (J i ∩ dicut E X).card = 1 := by
    intro i
    by_contra hne
    have hlt : 1 < (J i ∩ dicut E X).card := lt_of_le_of_ne (hge1 i) (Ne.symm hne)
    have := Finset.sum_lt_sum (s := Finset.univ)
      (f := fun _ : Fin k => 1) (g := fun j => (J j ∩ dicut E X).card)
      (fun j _ => hge1 j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  have hsum_b : ∑ b ∈ dicut E X, (∑ i : Fin k, if b ∈ J i then 1 else 0) =
      ∑ b ∈ dicut E X, wB b := by
    rw [← hsum_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]
  have hsat : ∀ b ∈ dicut E X, (∑ i : Fin k, if b ∈ J i then 1 else 0) = wB b := by
    intro b hb
    by_contra hne
    have hlt : (∑ i : Fin k, if b ∈ J i then 1 else 0) < wB b :=
      lt_of_le_of_ne (hcapB b) hne
    have := Finset.sum_lt_sum (s := dicut E X)
      (f := fun c => ∑ i : Fin k, if c ∈ J i then 1 else 0) (g := wB)
      (fun c _ => hcapB c) ⟨b, hb, hlt⟩
    omega
  exact ⟨hcard1, hsat⟩

/-- **Capacitated Tight-Dicut Splitting Law:**
If `U` is a tight dicut shore (`cutCap D w U = k = tauDC D w`), then
`nuDJ D w = k ↔ nuDJ (D / Uᶜ) w₁ = k ∧ nuDJ (D / U) w₂ = k`. -/
theorem tight_dicut_splitting {D : MultiDigraph V A} {w : A → ℕ} {U : Finset V} {k : ℕ}
    (hU : IsDicutShore D U) (htau : tauDC D w = k) (htight : cutCap D w U = k) :
    nuDJ D w = k ↔
      nuDJ (contractOutside D U) (fun a => w a.1) = k ∧
      nuDJ (contractInside D U) (fun a => w a.1) = k := by
  classical
  let D₁ := contractOutside D U
  let D₂ := contractInside D U
  let w₁ : {a : A // D.src a ∈ U} → ℕ := fun a => w a.1
  let w₂ : {a : A // D.tgt a ∉ U} → ℕ := fun a => w a.1
  have hD : HasDicut D := ⟨U, hU⟩
  have hD₁ : HasDicut D₁ := hasDicut_contractOutside hU
  have hD₂ : HasDicut D₂ := hasDicut_contractInside hU
  let X₁U : Finset (Option {v : V // v ∈ U}) := Finset.univ.filter fun x => x.isSome = true
  have hX₁U : IsDicutShore D₁ X₁U := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hU.1 with ⟨v, hv⟩; exact ⟨some ⟨v, hv⟩, by simp [X₁U]⟩
    · intro hEq; have : (none : Option _) ∈ X₁U := hEq ▸ Finset.mem_univ none; simp [X₁U] at this
    · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; simp [X₁U, D₁, contractOutside] at ha
  have hX₁U_cut : (dicut D₁ X₁U).map ⟨Subtype.val, Subtype.val_injective⟩ = dicut D U := by
    ext a
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_outArcs, X₁U, D₁, contractOutside,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a', hs'⟩, ⟨_, ht⟩, rfl⟩
      refine ⟨hs', fun htU => ?_⟩
      simp [htU] at ht
    · rintro ⟨hs, ht⟩
      exact ⟨⟨a, hs⟩, ⟨by simp, by simp [ht]⟩, rfl⟩
  have hX₂U : IsDicutShore D₂ {none} := by
    refine ⟨Finset.singleton_nonempty none, ?_, ?_⟩
    · intro hEq
      rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨v, hv⟩
      have : (some ⟨v, hv⟩ : Option {v : V // v ∉ U}) ∈ ({none} : Finset _) :=
        hEq ▸ Finset.mem_univ _
      simp at this
    · rw [Finset.eq_empty_iff_forall_notMem]; intro a ha; simp [D₂, contractInside] at ha
  have hX₂U_cut : (dicut D₂ {none}).map ⟨Subtype.val, Subtype.val_injective⟩ = dicut D U := by
    ext a
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_outArcs, D₂, contractInside,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a', ht'⟩, ⟨hs, _⟩, rfl⟩
      refine ⟨by by_contra hns; simp [hns] at hs, ht'⟩
    · rintro ⟨hs, ht⟩
      exact ⟨⟨a, ht⟩, ⟨by simp [hs], by simp⟩, rfl⟩
  have hcap₁U : cutCap D₁ w₁ X₁U = k := by
    rw [← htight, cutCap, cutCap, ← hX₁U_cut, Finset.sum_map]
    rfl
  have hcap₂U : cutCap D₂ w₂ {none} = k := by
    rw [← htight, cutCap, cutCap, ← hX₂U_cut, Finset.sum_map]
    rfl
  have htau₁ : tauDC D₁ w₁ = k := by
    refine le_antisymm (hcap₁U ▸ tauDC_le hX₁U) (le_tauDC hD₁ fun X hX => ?_)
    have ⟨hlift, hcut⟩ := isDicutShore_liftOutside hU hX
    have hEq : cutCap D₁ w₁ X = cutCap D w (liftOutside U X) := by
      rw [cutCap, cutCap, ← hcut, Finset.sum_map]; rfl
    rw [hEq, ← htau]
    exact tauDC_le hlift
  have htau₂ : tauDC D₂ w₂ = k := by
    refine le_antisymm (hcap₂U ▸ tauDC_le hX₂U) (le_tauDC hD₂ fun X hX => ?_)
    have ⟨hlift, hcut⟩ := isDicutShore_liftInside hU hX
    have hEq : cutCap D₂ w₂ X = cutCap D w (liftInside U X) := by
      rw [cutCap, cutCap, ← hcut, Finset.sum_map]; rfl
    rw [hEq, ← htau]
    exact tauDC_le hlift
  constructor
  · intro hnu
    have hpack : HasDijoinPacking D w k := (le_nuDJ_iff hD).mp hnu.ge
    rcases hpack with ⟨J, hJ, hcap⟩
    refine ⟨le_antisymm (htau₁ ▸ weak_duality w₁ hD₁) ((le_nuDJ_iff hD₁).mpr ?_),
            le_antisymm (htau₂ ▸ weak_duality w₂ hD₂) ((le_nuDJ_iff hD₂).mpr ?_)⟩
    · refine ⟨fun i => Finset.univ.filter fun a => a.1 ∈ J i, ?_, ?_⟩
      · intro i X hX
        have ⟨hlift, hcut⟩ := isDicutShore_liftOutside hU hX
        rcases hJ i _ hlift with ⟨a, ha⟩
        simp only [Finset.mem_inter, ← hcut, Finset.mem_map, Function.Embedding.coeFn_mk] at ha
        rcases ha.2 with ⟨a', ha'X, rfl⟩
        exact ⟨a', Finset.mem_inter.mpr ⟨by simp [ha.1], ha'X⟩⟩
      · intro a
        simpa using hcap a.1
    · refine ⟨fun i => Finset.univ.filter fun a => a.1 ∈ J i, ?_, ?_⟩
      · intro i X hX
        have ⟨hlift, hcut⟩ := isDicutShore_liftInside hU hX
        rcases hJ i _ hlift with ⟨a, ha⟩
        simp only [Finset.mem_inter, ← hcut, Finset.mem_map, Function.Embedding.coeFn_mk] at ha
        rcases ha.2 with ⟨a', ha'X, rfl⟩
        exact ⟨a', Finset.mem_inter.mpr ⟨by simp [ha.1], ha'X⟩⟩
      · intro a
        simpa using hcap a.1
  · rintro ⟨hnu₁, hnu₂⟩
    refine le_antisymm (htau ▸ weak_duality w hD) ((le_nuDJ_iff hD).mpr ?_)
    rcases (le_nuDJ_iff hD₁).mp hnu₁.ge with ⟨J₁, hJ₁, hcap₁⟩
    rcases (le_nuDJ_iff hD₂).mp hnu₂.ge with ⟨J₂, hJ₂, hcap₂⟩
    rcases tight_dicut_packing_exact D₁ w₁ X₁U J₁ hX₁U hJ₁ hcap₁ hcap₁U with ⟨hcard1, hsat1⟩
    rcases tight_dicut_packing_exact D₂ w₂ {none} J₂ hX₂U hJ₂ hcap₂ hcap₂U with ⟨hcard2, hsat2⟩
    let e₁ : Fin k → A := fun i => (Finset.card_eq_one.mp (hcard1 i)).choose.1
    let e₂ : Fin k → A := fun j => (Finset.card_eq_one.mp (hcard2 j)).choose.1
    have he₁_spec : ∀ i, J₁ i ∩ dicut D₁ X₁U =
        {(Finset.card_eq_one.mp (hcard1 i)).choose} :=
      fun i => (Finset.card_eq_one.mp (hcard1 i)).choose_spec
    have he₂_spec : ∀ j, J₂ j ∩ dicut D₂ {none} =
        {(Finset.card_eq_one.mp (hcard2 j)).choose} :=
      fun j => (Finset.card_eq_one.mp (hcard2 j)).choose_spec
    have he₁_mem : ∀ i, ∀ a : {a : A // D.src a ∈ U},
        a ∈ J₁ i ∩ dicut D₁ X₁U ↔ a.1 = e₁ i := by
      intro i a
      rw [he₁_spec i, Finset.mem_singleton]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have he₂_mem : ∀ j, ∀ a : {a : A // D.tgt a ∉ U},
        a ∈ J₂ j ∩ dicut D₂ {none} ↔ a.1 = e₂ j := by
      intro j a
      rw [he₂_spec j, Finset.mem_singleton]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have hfib : ∀ a : A,
        (Finset.univ.filter fun i => e₁ i = a).card =
        (Finset.univ.filter fun j => e₂ j = a).card := by
      intro a
      by_cases haU : a ∈ dicut D U
      · have hs : D.src a ∈ U := (mem_outArcs.mp haU).1
        have ht : D.tgt a ∉ U := (mem_outArcs.mp haU).2
        have ha1 : ⟨a, hs⟩ ∈ dicut D₁ X₁U := by
          have := haU; rw [← hX₁U_cut, Finset.mem_map] at this
          rcases this with ⟨x, hx, hxa⟩
          exact (Subtype.ext hxa : x = ⟨a, hs⟩) ▸ hx
        have ha2 : ⟨a, ht⟩ ∈ dicut D₂ {none} := by
          have := haU; rw [← hX₂U_cut, Finset.mem_map] at this
          rcases this with ⟨x, hx, hxa⟩
          exact (Subtype.ext hxa : x = ⟨a, ht⟩) ▸ hx
        have h1 : (Finset.univ.filter fun i => e₁ i = a).card = w a := by
          have hEq : (Finset.univ.filter fun i => e₁ i = a) =
              Finset.univ.filter fun i => ⟨a, hs⟩ ∈ J₁ i := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [eq_comm, ← he₁_mem i ⟨a, hs⟩, Finset.mem_inter]
            exact ⟨fun h => h.1, fun h => ⟨h, ha1⟩⟩
          rw [hEq, Finset.card_filter]
          exact hsat1 ⟨a, hs⟩ ha1
        have h2 : (Finset.univ.filter fun j => e₂ j = a).card = w a := by
          have hEq : (Finset.univ.filter fun j => e₂ j = a) =
              Finset.univ.filter fun j => ⟨a, ht⟩ ∈ J₂ j := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [eq_comm, ← he₂_mem j ⟨a, ht⟩, Finset.mem_inter]
            exact ⟨fun h => h.1, fun h => ⟨h, ha2⟩⟩
          rw [hEq, Finset.card_filter]
          exact hsat2 ⟨a, ht⟩ ha2
        rw [h1, h2]
      · have h1 : (Finset.univ.filter fun i => e₁ i = a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _ hi
          have hmem : (Finset.card_eq_one.mp (hcard1 i)).choose ∈ J₁ i ∩ dicut D₁ X₁U :=
            (he₁_mem i _).mpr rfl
          have hcut := (Finset.mem_inter.mp hmem).2
          have : e₁ i ∈ dicut D U := by
            rw [← hX₁U_cut, Finset.mem_map]
            exact ⟨_, hcut, rfl⟩
          exact haU (hi ▸ this)
        have h2 : (Finset.univ.filter fun j => e₂ j = a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hj
          have hmem : (Finset.card_eq_one.mp (hcard2 j)).choose ∈ J₂ j ∩ dicut D₂ {none} :=
            (he₂_mem j _).mpr rfl
          have hcut := (Finset.mem_inter.mp hmem).2
          have : e₂ j ∈ dicut D U := by
            rw [← hX₂U_cut, Finset.mem_map]
            exact ⟨_, hcut, rfl⟩
          exact haU (hj ▸ this)
        rw [h1, h2]
    rcases equiv_of_fiber_card_eq e₁ e₂ hfib with ⟨π, hπ⟩
    let J : Fin k → Finset A := fun i =>
      (J₁ i).map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      (J₂ (π i)).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨J, ?_, ?_⟩
    · intro i W hW
      by_cases hWU_empty : W ∩ U = ∅
      · let X₂ : Finset (Option {v : V // v ∉ U}) :=
          Finset.univ.filter fun x => match x with | none => False | some v => v.1 ∈ W
        have hX₂ : IsDicutShore D₂ X₂ := by
          refine ⟨?_, ?_, ?_⟩
          · rcases hW.1 with ⟨v, hv⟩
            have hvU : v ∉ U := fun h =>
              Finset.notMem_empty v (hWU_empty ▸ Finset.mem_inter.mpr ⟨hv, h⟩)
            exact ⟨some ⟨v, hvU⟩, by simp [X₂, hv]⟩
          · intro hEq
            have : (none : Option _) ∈ X₂ := hEq ▸ Finset.mem_univ none
            simp [X₂] at this
          · rw [Finset.eq_empty_iff_forall_notMem]
            intro a ha
            rw [mem_inArcs] at ha
            have htW : D.tgt a.1 ∈ W := by simpa [X₂, D₂, contractInside] using ha.2
            have hsW : D.src a.1 ∈ W := src_mem_of_tgt_mem hW.2.2 htW
            have hsU : D.src a.1 ∉ U := fun h =>
              Finset.notMem_empty _ (hWU_empty ▸ Finset.mem_inter.mpr ⟨hsW, h⟩)
            apply ha.1
            simp [X₂, D₂, contractInside, hsU, hsW]
        rcases hJ₂ (π i) X₂ hX₂ with ⟨a, ha⟩
        rw [Finset.mem_inter, mem_outArcs] at ha
        have hsU : D.src a.1 ∉ U := by
          intro hs
          simp [X₂, D₂, contractInside, hs] at ha
        have hsW : D.src a.1 ∈ W := by simpa [X₂, D₂, contractInside, hsU] using ha.2.1
        have htW : D.tgt a.1 ∉ W := by simpa [X₂, D₂, contractInside] using ha.2.2
        refine ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ?_, mem_outArcs.mpr ⟨hsW, htW⟩⟩⟩
        exact Finset.mem_map.mpr ⟨a, ha.1, rfl⟩
      · by_cases hWU_univ : W ∪ U = Finset.univ
        · let X₁ : Finset (Option {v : V // v ∈ U}) :=
            Finset.univ.filter fun x => match x with | none => True | some v => v.1 ∈ W
          have hX₁ : IsDicutShore D₁ X₁ := by
            refine ⟨⟨none, by simp [X₁]⟩, ?_, ?_⟩
            · intro hEq
              rcases exists_not_mem_of_ne_univ hW.2.1 with ⟨v, hv⟩
              have hvU : v ∈ U := by
                have := hWU_univ ▸ Finset.mem_univ v
                rcases Finset.mem_union.mp this with h | h
                · exact (hv h).elim
                · exact h
              have : some ⟨v, hvU⟩ ∈ X₁ := hEq ▸ Finset.mem_univ _
              simp [X₁, hv] at this
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro a ha
              rw [mem_inArcs] at ha
              have hsW : D.src a.1 ∉ W := by simpa [X₁, D₁, contractOutside] using ha.1
              have htW : D.tgt a.1 ∈ W := by
                by_cases ht : D.tgt a.1 ∈ U
                · simpa [X₁, D₁, contractOutside, ht] using ha.2
                · have := hWU_univ ▸ Finset.mem_univ (D.tgt a.1)
                  rcases Finset.mem_union.mp this with h | h
                  · exact h
                  · exact (ht h).elim
              exact hsW (src_mem_of_tgt_mem hW.2.2 htW)
          rcases hJ₁ i X₁ hX₁ with ⟨a, ha⟩
          rw [Finset.mem_inter, mem_outArcs] at ha
          have htU : D.tgt a.1 ∈ U := by
            by_contra ht
            simp [X₁, D₁, contractOutside, ht] at ha
          have hsW : D.src a.1 ∈ W := by simpa [X₁, D₁, contractOutside] using ha.2.1
          have htW : D.tgt a.1 ∉ W := by simpa [X₁, D₁, contractOutside, htU] using ha.2.2
          refine ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ?_, mem_outArcs.mpr ⟨hsW, htW⟩⟩⟩
          exact Finset.mem_map.mpr ⟨a, ha.1, rfl⟩
        · have hWU_ne : (W ∩ U).Nonempty := Finset.nonempty_iff_ne_empty.mpr hWU_empty
          let X₁ : Finset (Option {v : V // v ∈ U}) :=
            Finset.univ.filter fun x => match x with | none => False | some v => v.1 ∈ W
          have hX₁ : IsDicutShore D₁ X₁ := by
            refine ⟨?_, ?_, ?_⟩
            · rcases hWU_ne with ⟨v, hv⟩
              rw [Finset.mem_inter] at hv
              exact ⟨some ⟨v, hv.2⟩, by simp [X₁, hv.1]⟩
            · intro hEq
              have : (none : Option _) ∈ X₁ := hEq ▸ Finset.mem_univ none
              simp [X₁] at this
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro a ha
              rw [mem_inArcs] at ha
              have htU : D.tgt a.1 ∈ U := by
                by_contra ht; simp [X₁, D₁, contractOutside, ht] at ha
              have htW : D.tgt a.1 ∈ W := by simpa [X₁, D₁, contractOutside, htU] using ha.2
              have hsW : D.src a.1 ∈ W := src_mem_of_tgt_mem hW.2.2 htW
              apply ha.1
              simp [X₁, D₁, contractOutside, hsW]
          let X₂ : Finset (Option {v : V // v ∉ U}) :=
            Finset.univ.filter fun x => match x with | none => True | some v => v.1 ∈ W
          have hX₂ : IsDicutShore D₂ X₂ := by
            refine ⟨⟨none, by simp [X₂]⟩, ?_, ?_⟩
            · intro hEq
              rcases exists_not_mem_of_ne_univ hWU_univ with ⟨v, hv⟩
              rw [Finset.mem_union, not_or] at hv
              have : some ⟨v, hv.2⟩ ∈ X₂ := hEq ▸ Finset.mem_univ _
              simp [X₂, hv.1] at this
            · rw [Finset.eq_empty_iff_forall_notMem]
              intro a ha
              rw [mem_inArcs] at ha
              have hsU : D.src a.1 ∉ U := by
                intro hs; simp [X₂, D₂, contractInside, hs] at ha
              have hsW : D.src a.1 ∉ W := by simpa [X₂, D₂, contractInside, hsU] using ha.1
              have htW : D.tgt a.1 ∈ W := by simpa [X₂, D₂, contractInside] using ha.2
              exact hsW (src_mem_of_tgt_mem hW.2.2 htW)
          rcases hJ₁ i X₁ hX₁ with ⟨a₁, ha₁⟩
          rcases hJ₂ (π i) X₂ hX₂ with ⟨a₂, ha₂⟩
          rw [Finset.mem_inter, mem_outArcs] at ha₁ ha₂
          have ha₁_cut : a₁.1 ∈ dicut D (W ∩ U) := by
            rw [mem_outArcs, Finset.mem_inter, Finset.mem_inter]
            refine ⟨⟨by simpa [X₁, D₁, contractOutside] using ha₁.2.1, a₁.2⟩, ?_⟩
            rintro ⟨htW, htU⟩
            apply ha₁.2.2
            simp [X₁, D₁, contractOutside, htU, htW]
          have ha₂_cut : a₂.1 ∈ dicut D (W ∪ U) := by
            rw [mem_outArcs, Finset.mem_union, Finset.mem_union, not_or]
            refine ⟨?_, ⟨by simpa [X₂, D₂, contractInside] using ha₂.2.2, a₂.2⟩⟩
            by_cases hsU : D.src a₂.1 ∈ U
            · exact Or.inr hsU
            · exact Or.inl (by simpa [X₂, D₂, contractInside, hsU] using ha₂.2.1)
          by_cases h1U : a₁.1 ∈ dicut D U
          · by_cases h2U : a₂.1 ∈ dicut D U
            · have ha₁_X1U : a₁ ∈ J₁ i ∩ dicut D₁ X₁U := by
                refine Finset.mem_inter.mpr ⟨ha₁.1, ?_⟩
                have := h1U; rw [← hX₁U_cut, Finset.mem_map] at this
                rcases this with ⟨x, hx, hxa⟩
                exact (Subtype.ext hxa : x = a₁) ▸ hx
              have ha₂_X2U : a₂ ∈ J₂ (π i) ∩ dicut D₂ {none} := by
                refine Finset.mem_inter.mpr ⟨ha₂.1, ?_⟩
                have := h2U; rw [← hX₂U_cut, Finset.mem_map] at this
                rcases this with ⟨x, hx, hxa⟩
                exact (Subtype.ext hxa : x = a₂) ▸ hx
              have heq12 : a₁.1 = a₂.1 := by
                rw [(he₁_mem i a₁).mp ha₁_X1U, ← hπ i, ← (he₂_mem (π i) a₂).mp ha₂_X2U]
              have hboth : a₁.1 ∈ dicut D (W ∪ U) ∩ dicut D (W ∩ U) :=
                Finset.mem_inter.mpr ⟨heq12 ▸ ha₂_cut, ha₁_cut⟩
              rw [← dicut_inter_eq_union_inter D W U, Finset.mem_inter] at hboth
              exact ⟨a₁.1, Finset.mem_inter.mpr ⟨Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨a₁, ha₁.1, rfl⟩), hboth.1⟩⟩
            · have hW2 : a₂.1 ∈ dicut D W :=
                dicut_union_sdiff_subset D W U (Finset.mem_sdiff.mpr ⟨ha₂_cut, h2U⟩)
              exact ⟨a₂.1, Finset.mem_inter.mpr ⟨Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨a₂, ha₂.1, rfl⟩), hW2⟩⟩
          · have hW1 : a₁.1 ∈ dicut D W :=
              dicut_inter_sdiff_subset D W U (Finset.mem_sdiff.mpr ⟨ha₁_cut, h1U⟩)
            exact ⟨a₁.1, Finset.mem_inter.mpr ⟨Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨a₁, ha₁.1, rfl⟩), hW1⟩⟩
    · intro a
      by_cases hs : D.src a ∈ U
      · by_cases ht : D.tgt a ∈ U
        · have hEq : ∀ i, (a ∈ J i) ↔ (⟨a, hs⟩ ∈ J₁ i) := by
            intro i
            simp only [J, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro (⟨x, hx, rfl⟩ | ⟨y, _, rfl⟩)
              · exact hx
              · exact (y.2 ht).elim
            · intro h; exact Or.inl ⟨⟨a, hs⟩, h, rfl⟩
          calc (∑ i : Fin k, if a ∈ J i then 1 else 0)
              = ∑ i : Fin k, if (⟨a, hs⟩ : {x : A // D.src x ∈ U}) ∈ J₁ i then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => by simp [hEq i]
            _ ≤ w a := hcap₁ ⟨a, hs⟩
        · have haU : a ∈ dicut D U := mem_outArcs.mpr ⟨hs, ht⟩
          have ha1 : ⟨a, hs⟩ ∈ dicut D₁ X₁U := by
            have := haU; rw [← hX₁U_cut, Finset.mem_map] at this
            rcases this with ⟨x, hx, hxa⟩; exact (Subtype.ext hxa : x = ⟨a, hs⟩) ▸ hx
          have ha2 : ⟨a, ht⟩ ∈ dicut D₂ {none} := by
            have := haU; rw [← hX₂U_cut, Finset.mem_map] at this
            rcases this with ⟨x, hx, hxa⟩; exact (Subtype.ext hxa : x = ⟨a, ht⟩) ▸ hx
          have hEq : ∀ i, (a ∈ J i) ↔ (⟨a, hs⟩ ∈ J₁ i) := by
            intro i
            simp only [J, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
            constructor
            · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
              · exact hx
              · have he2 : y.1 = e₂ (π i) :=
                  (he₂_mem (π i) y).mp (Finset.mem_inter.mpr ⟨hy, ha2⟩)
                rw [hπ i] at he2
                exact (Finset.mem_inter.mp ((he₁_mem i ⟨y.1, hs⟩).mpr he2)).1
            · intro h; exact Or.inl ⟨⟨a, hs⟩, h, rfl⟩
          calc (∑ i : Fin k, if a ∈ J i then 1 else 0)
              = ∑ i : Fin k, if (⟨a, hs⟩ : {x : A // D.src x ∈ U}) ∈ J₁ i then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => by simp [hEq i]
            _ ≤ w a := hcap₁ ⟨a, hs⟩
      · have ht : D.tgt a ∉ U := no_arc_entering hU.2.2 hs
        have hEq : ∀ i, (a ∈ J i) ↔ (⟨a, ht⟩ ∈ J₂ (π i)) := by
          intro i
          simp only [J, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨x, _, rfl⟩ | ⟨y, hy, rfl⟩)
            · exact (hs x.2).elim
            · exact hy
          · intro h; exact Or.inr ⟨⟨a, ht⟩, h, rfl⟩
        calc (∑ i : Fin k, if a ∈ J i then 1 else 0)
            = ∑ i : Fin k, if (⟨a, ht⟩ : {x : A // D.tgt x ∉ U}) ∈ J₂ (π i) then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => by simp [hEq i]
          _ = ∑ j : Fin k, if (⟨a, ht⟩ : {x : A // D.tgt x ∉ U}) ∈ J₂ j then 1 else 0 :=
              Equiv.sum_comp π (fun j => if (⟨a, ht⟩ : {x : A // D.tgt x ∉ U}) ∈ J₂ j then 1 else 0)
          _ ≤ w a := hcap₂ ⟨a, ht⟩

/-! #### 2.2 Internal-Vertex `k`-Arc Splitting -/

/-- Split vertex `v` into a pure source `some v` (`v⁺`) and a pure sink `none` (`v⁻`) linked
by `k` parallel arcs `v⁺ → v⁻`. -/
def splitVertex (D : MultiDigraph V A) (v : V) (k : ℕ) :
    MultiDigraph (Option V) (A ⊕ Fin k) where
  src
    | Sum.inl a => some (D.src a)
    | Sum.inr _ => some v
  tgt
    | Sum.inl a => if D.tgt a = v then none else some (D.tgt a)
    | Sum.inr _ => none
  loopless
    | Sum.inl a => by
      by_cases h : D.tgt a = v
      · simp [h]
      · simp [h, D.loopless a]
    | Sum.inr _ => by simp

omit [Fintype V] [DecidableEq A] in
lemma splitVertex_some_isSource (D : MultiDigraph V A) (v : V) (k : ℕ) :
    inArcs (splitVertex D v k) {some v} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_inArcs, Finset.mem_singleton, Finset.mem_singleton] at ha
  rcases a with a | j
  · dsimp [splitVertex] at ha
    split_ifs at ha with h
    · simp at ha
    · exact h (Option.some.inj ha.2)
  · simp [splitVertex] at ha

omit [Fintype V] [DecidableEq A] in
lemma splitVertex_none_isSink (D : MultiDigraph V A) (v : V) (k : ℕ) :
    outArcs (splitVertex D v k) {none} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [mem_outArcs, Finset.mem_singleton] at ha
  rcases a with a | j <;> simp [splitVertex] at ha

/-- **Internal-Vertex `k`-Arc Splitting:**
Splitting any vertex `v` into `v⁺ → v⁻` with `k = τ_dc(D) ≥ 1` parallel arcs preserves both
`τ_dc` and `ν_dj` identically (unweighted). -/
theorem splitVertex_preserves_tau_nu {D : MultiDigraph V A} (v : V) {k : ℕ}
    (hD : HasDicut D) (hk : 1 ≤ k) (htau : tauDC D (fun _ => 1) = k) :
    HasDicut (splitVertex D v k) ∧
    tauDC (splitVertex D v k) (fun _ => 1) = k ∧
    nuDJ (splitVertex D v k) (fun _ => 1) = nuDJ D (fun _ => 1) := by
  classical
  let D' := splitVertex D v k
  have hlift : ∀ U : Finset V, IsDicutShore D U →
      ∃ U' : Finset (Option V), IsDicutShore D' U' ∧
        dicut D' U' = (dicut D U).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro U hU
    let U' : Finset (Option V) :=
      Finset.univ.filter fun x => match x with | none => v ∈ U | some u => u ∈ U
    refine ⟨U', ⟨?_, ?_, ?_⟩, ?_⟩
    · rcases hU.1 with ⟨u, hu⟩
      exact ⟨some u, by simp [U', hu]⟩
    · intro hEq
      rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨u, hu⟩
      have : some u ∈ U' := hEq ▸ Finset.mem_univ (some u)
      simp [U', hu] at this
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_inArcs] at he
      rcases e with a | j
      · dsimp [D', splitVertex, U'] at he
        by_cases ht : D.tgt a = v
        · simp only [ht, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact he.1 (src_mem_of_tgt_mem hU.2.2 (ht.symm ▸ he.2))
        · simp only [ht, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at he
          exact he.1 (src_mem_of_tgt_mem hU.2.2 he.2)
      · simp [D', splitVertex, U'] at he
    · ext e
      rcases e with a | j
      · simp only [mem_outArcs, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
          exists_eq_right, D', splitVertex, U', Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ht : D.tgt a = v <;> simp [ht]
      · simp [mem_outArcs, D', splitVertex, U']
  have hD' : HasDicut D' := by
    rcases hD with ⟨U, hU⟩
    rcases hlift U hU with ⟨U', hU', _⟩
    exact ⟨U', hU'⟩
  have hproj : ∀ U' : Finset (Option V), IsDicutShore D' U' →
      (∀ j : Fin k, Sum.inr j ∈ dicut D' U') ∨
      ∃ U : Finset V, IsDicutShore D U ∧
        dicut D' U' = (dicut D U).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro U' hU'
    by_cases hvs : some v ∈ U'
    · by_cases hvn : none ∈ U'
      · right
        let U : Finset V := Finset.univ.filter fun u => some u ∈ U'
        refine ⟨U, ⟨⟨v, by simp [U, hvs]⟩, ?_, ?_⟩, ?_⟩
        · intro hEq
          apply hU'.2.1
          rw [Finset.eq_univ_iff_forall]
          intro x
          rcases x with _ | u
          · exact hvn
          · have : u ∈ U := hEq ▸ Finset.mem_univ u
            simpa [U] using this
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rw [mem_inArcs] at ha
          have ha' : Sum.inl a ∈ inArcs D' U' := by
            rw [mem_inArcs]
            refine ⟨by simpa [D', splitVertex, U] using ha.1, ?_⟩
            by_cases ht : D.tgt a = v
            · simpa [D', splitVertex, ht] using hvn
            · simpa [D', splitVertex, ht, U] using ha.2
          rw [hU'.2.2] at ha'
          exact Finset.notMem_empty _ ha'
        · ext e
          rcases e with a | j
          · simp only [mem_outArcs, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
              exists_eq_right, D', splitVertex, U, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ht : D.tgt a = v <;> simp [ht, hvn, hvs]
          · simp [mem_outArcs, D', splitVertex, hvn]
      · left
        intro j
        simp [mem_outArcs, D', splitVertex, hvs, hvn]
    · by_cases hvn : none ∈ U'
      · exfalso
        have ha : (Sum.inr ⟨0, hk⟩ : A ⊕ Fin k) ∈ inArcs D' U' := by
          simp [mem_inArcs, D', splitVertex, hvs, hvn]
        rw [hU'.2.2] at ha
        exact Finset.notMem_empty _ ha
      · right
        let U : Finset V := Finset.univ.filter fun u => some u ∈ U'
        refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
        · rcases hU'.1 with ⟨x, hx⟩
          rcases x with _ | u
          · exact (hvn hx).elim
          · exact ⟨u, by simp [U, hx]⟩
        · intro hEq
          have : v ∈ U := hEq ▸ Finset.mem_univ v
          exact hvs (by simpa [U] using this)
        · rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          rw [mem_inArcs] at ha
          have ha' : Sum.inl a ∈ inArcs D' U' := by
            rw [mem_inArcs]
            refine ⟨by simpa [D', splitVertex, U] using ha.1, ?_⟩
            by_cases ht : D.tgt a = v
            · exfalso
              have : v ∈ U := ht ▸ ha.2
              exact hvs (by simpa [U] using this)
            · simpa [D', splitVertex, ht, U] using ha.2
          rw [hU'.2.2] at ha'
          exact Finset.notMem_empty _ ha'
        · ext e
          rcases e with a | j
          · simp only [mem_outArcs, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inl.injEq,
              exists_eq_right, D', splitVertex, U, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases ht : D.tgt a = v <;> simp [ht, hvn, hvs]
          · simp [mem_outArcs, D', splitVertex, hvs]
  have htau' : tauDC D' (fun _ => 1) = k := by
    refine le_antisymm ?_ (le_tauDC hD' fun U' hU' => ?_)
    · rcases exists_min_dicut (fun _ : A => 1) hD with ⟨U, hU, hmin⟩
      rcases hlift U hU with ⟨U', hU', hcut⟩
      calc tauDC D' (fun _ => 1)
          ≤ cutCap D' (fun _ => 1) U' := tauDC_le hU'
        _ = cutCap D (fun _ => 1) U := by simp [cutCap, hcut]
        _ = k := by rw [hmin, htau]
    · rcases hproj U' hU' with hall | ⟨U, hU, hcut⟩
      · calc k = (Finset.univ.image (Sum.inr : Fin k → A ⊕ Fin k)).card := by
              rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_fin]
          _ ≤ (dicut D' U').card := Finset.card_le_card fun e he => by
              rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
              exact hall j
          _ = cutCap D' (fun _ => 1) U' := by simp [cutCap]
      · calc k = tauDC D (fun _ => 1) := htau.symm
          _ ≤ cutCap D (fun _ => 1) U := tauDC_le hU
          _ = cutCap D' (fun _ => 1) U' := by simp [cutCap, hcut]
  have hnu' : nuDJ D' (fun _ => 1) = nuDJ D (fun _ => 1) := by
    refine le_antisymm ?_ ?_
    · rw [le_nuDJ_iff hD]
      rcases hasDijoinPacking_nuDJ (fun _ => 1) hD' with ⟨J', hJ', hcap'⟩
      refine ⟨fun i => Finset.univ.filter fun a => Sum.inl a ∈ J' i, ?_, ?_⟩
      · intro i U hU
        rcases hlift U hU with ⟨U', hU', hcut⟩
        rcases hJ' i U' hU' with ⟨e, he⟩
        simp only [Finset.mem_inter, hcut, Finset.mem_map, Function.Embedding.coeFn_mk] at he
        rcases he.2 with ⟨a, haU, rfl⟩
        exact ⟨a, Finset.mem_inter.mpr ⟨by simp [he.1], haU⟩⟩
      · intro a
        simpa using hcap' (Sum.inl a)
    · rw [le_nuDJ_iff hD']
      rcases hasDijoinPacking_nuDJ (fun _ => 1) hD with ⟨J, hJ, hcap⟩
      have hle_k : nuDJ D (fun _ => 1) ≤ k := htau ▸ weak_duality (fun _ => 1) hD
      refine ⟨fun i =>
        insert (Sum.inr (i.castLE hle_k)) ((J i).map ⟨Sum.inl, Sum.inl_injective⟩), ?_, ?_⟩
      · intro i U' hU'
        rcases hproj U' hU' with hall | ⟨U, hU, hcut⟩
        · exact ⟨Sum.inr (i.castLE hle_k),
            Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hall _⟩⟩
        · rcases hJ i U hU with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          refine ⟨Sum.inl a, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ?_, ?_⟩⟩
          · exact Finset.mem_map.mpr ⟨a, ha.1, rfl⟩
          · rw [hcut]; exact Finset.mem_map.mpr ⟨a, ha.2, rfl⟩
      · intro e
        rcases e with a | j
        · simpa using hcap a
        · have hsub :
            (Finset.univ.filter fun i : Fin (nuDJ D fun _ => 1) =>
              Sum.inr j ∈ insert (Sum.inr (i.castLE hle_k))
                ((J i).map ⟨Sum.inl, Sum.inl_injective⟩)).card ≤ 1 := by
            refine Finset.card_le_one.mpr ?_
            intro i₁ hi₁ i₂ hi₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
              exists_false, or_false, Sum.inr.injEq] at hi₁ hi₂
            exact Fin.ext (by
              have h1 := congrArg Fin.val hi₁
              have h2 := congrArg Fin.val hi₂
              dsimp at h1 h2; omega)
          rw [← Finset.card_filter]
          exact hsub
  exact ⟨hD', htau', hnu'⟩

end DecEqA

end FiniteV

/-! #### 2.3 Exact Bipartite Dicut–Independent-Set Duality -/

/-- A bipartite source–sink digraph on `S ⊕ T` has every arc directed from `S` to `T`. -/
def IsBipartiteSourceSink {S T : Type*} (D : MultiDigraph (S ⊕ T) A) : Prop :=
  ∀ a : A, (∃ s : S, D.src a = Sum.inl s) ∧ (∃ t : T, D.tgt a = Sum.inr t)

/-- Proper independent set pair `(I_S, I_T)` in a bipartite source–sink digraph:
`I_S ⊊ S`, `I_T ⊊ T`, and no arc goes from `I_S` to `I_T`. -/
def IsProperBipIndep {S T : Type*} [Fintype S] [Fintype T]
    (D : MultiDigraph (S ⊕ T) A) (I_S : Finset S) (I_T : Finset T) : Prop :=
  I_S ≠ Finset.univ ∧ I_T ≠ Finset.univ ∧
  ∀ a : A, ∀ s : S, ∀ t : T, D.src a = Sum.inl s → D.tgt a = Sum.inr t → ¬ (s ∈ I_S ∧ t ∈ I_T)

/-- Shore `(S \ I_S) ⊔ I_T` associated to a bipartite independent-set pair `(I_S, I_T)`. -/
def shoreOfBipIndep {S T : Type*} [Fintype S] [DecidableEq S] [DecidableEq T]
    (I_S : Finset S) (I_T : Finset T) : Finset (S ⊕ T) :=
  I_Sᶜ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I_T.map ⟨Sum.inr, Sum.inr_injective⟩

/-- **Exact Bipartite Dicut–Independent-Set Duality:**
On any weakly connected bipartite source–sink digraph `D = (S ⊕ T, A)`, dicut shores are in exact
bijection with proper independent sets `(I_S, I_T)`, with dicut `A(S \ I_S, T \ I_T)`. -/
noncomputable def bipDicutIndepEquiv {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T]
    {D : MultiDigraph (S ⊕ T) A} (hB : IsBipartiteSourceSink D) (hW : WeaklyConnected D) :
    { p : Finset S × Finset T // IsProperBipIndep D p.1 p.2 } ≃
    { U : Finset (S ⊕ T) // IsDicutShore D U } where
  toFun p := ⟨shoreOfBipIndep p.1.1 p.1.2, by
    rcases p with ⟨⟨I_S, I_T⟩, hS, hT, hind⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases exists_not_mem_of_ne_univ hS with ⟨s, hs⟩
      exact ⟨Sum.inl s, Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨s, Finset.mem_compl.mpr hs, rfl⟩)⟩
    · intro hEq
      rcases exists_not_mem_of_ne_univ hT with ⟨t, ht⟩
      have : Sum.inr t ∈ shoreOfBipIndep I_S I_T := hEq ▸ Finset.mem_univ (Sum.inr t)
      simp only [shoreOfBipIndep, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        reduceCtorEq, and_false, exists_false, Sum.inr.injEq, exists_eq_right, false_or] at this
      exact ht this
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rw [mem_inArcs] at ha
      rcases hB a with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
      rw [hs, ht] at ha
      simp only [shoreOfBipIndep, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false, exists_false, or_false,
        Finset.mem_compl, not_not, Sum.inr.injEq, false_or] at ha
      exact hind a s t hs ht ha⟩
  invFun U := ⟨(Finset.univ.filter fun s => Sum.inl s ∉ U.1,
                Finset.univ.filter fun t => Sum.inr t ∈ U.1), by
    rcases U with ⟨U, hne, hproper, hin⟩
    have hno : ∀ a : A, ∀ s : S, ∀ t : T, D.src a = Sum.inl s → D.tgt a = Sum.inr t →
        ¬ (Sum.inl s ∉ U ∧ Sum.inr t ∈ U) := by
      intro a s t hs ht ⟨h1, h2⟩
      have ha : a ∈ inArcs D U := mem_inArcs.mpr ⟨hs.symm ▸ h1, ht.symm ▸ h2⟩
      rw [hin] at ha
      exact Finset.notMem_empty a ha
    have hS : (Finset.univ.filter fun s : S => Sum.inl s ∉ U) ≠ Finset.univ := by
      intro hEq
      have hnoS : ∀ s : S, Sum.inl s ∉ U := fun s => by
        have := hEq ▸ Finset.mem_univ s; simpa using this
      have hout : outArcs D U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rcases hB a with ⟨⟨s, hs⟩, _⟩
        rw [mem_outArcs, hs] at ha
        exact hnoS s ha.1
      rcases hW U hne hproper with ho | hi
      · rw [hout] at ho; exact Finset.not_nonempty_empty ho
      · rw [hin] at hi; exact Finset.not_nonempty_empty hi
    have hT : (Finset.univ.filter fun t : T => Sum.inr t ∈ U) ≠ Finset.univ := by
      intro hEq
      have hallT : ∀ t : T, Sum.inr t ∈ U := fun t => by
        have := hEq ▸ Finset.mem_univ t; simpa using this
      have hUc_ne : Uᶜ.Nonempty := by
        rcases exists_not_mem_of_ne_univ hproper with ⟨x, hx⟩
        exact ⟨x, Finset.mem_compl.mpr hx⟩
      have hUc_prop : Uᶜ ≠ Finset.univ := fun h => by
        rcases hne with ⟨x, hx⟩
        have : x ∈ Uᶜ := h ▸ Finset.mem_univ x
        exact (Finset.mem_compl.mp this) hx
      have hin_Uc : inArcs D Uᶜ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rcases hB a with ⟨_, ⟨t, ht⟩⟩
        simp only [mem_inArcs, ht, Finset.mem_compl] at ha
        exact ha.2 (hallT t)
      have hout_Uc : outArcs D Uᶜ = ∅ := by
        rw [← inArcs_eq_outArcs_compl]; exact hin
      rcases hW Uᶜ hUc_ne hUc_prop with ho | hi
      · rw [hout_Uc] at ho; exact Finset.not_nonempty_empty ho
      · rw [hin_Uc] at hi; exact Finset.not_nonempty_empty hi
    refine ⟨hS, hT, fun a s t hs ht h => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact hno a s t hs ht h⟩
  left_inv p := by
    rcases p with ⟨⟨I_S, I_T⟩, _⟩
    apply Subtype.ext
    ext s
    · simp [shoreOfBipIndep]
    · simp [shoreOfBipIndep]
  right_inv U := by
    rcases U with ⟨U, _⟩
    apply Subtype.ext
    ext x
    rcases x with s | t <;> simp [shoreOfBipIndep]

/-- Exact dicut formula `δ⁺((S \ I_S) ⊔ I_T) = A(S \ I_S, T \ I_T)` for bipartite digraphs. -/
theorem dicut_shoreOfBipIndep {S T : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq T] {D : MultiDigraph (S ⊕ T) A} (hB : IsBipartiteSourceSink D)
    (I_S : Finset S) (I_T : Finset T) (a : A) :
    a ∈ dicut D (shoreOfBipIndep I_S I_T) ↔
      (∃ s : S, D.src a = Sum.inl s ∧ s ∉ I_S) ∧
      (∃ t : T, D.tgt a = Sum.inr t ∧ t ∉ I_T) := by
  rcases hB a with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  simp [mem_outArcs, shoreOfBipIndep, hs, ht]

end BasicDigraph

/-! #### 2.4 Vertex 1-Cut & `st`-Series–Parallel `(min, +)` Semiring Laws -/

section OperadicSemiring

/-- Vertex 1-cut gluing `D₁ ∪_v D₂` identifying `v₁ : V₁` with `v₂ : V₂`. -/
def wedge {V₁ A₁ V₂ A₂ : Type*} [DecidableEq V₂]
    (D₁ : MultiDigraph V₁ A₁) (D₂ : MultiDigraph V₂ A₂) (v₁ : V₁) (v₂ : V₂) :
    MultiDigraph (V₁ ⊕ {v : V₂ // v ≠ v₂}) (A₁ ⊕ A₂) where
  src
    | Sum.inl a => Sum.inl (D₁.src a)
    | Sum.inr a =>
      if h : D₂.src a = v₂ then Sum.inl v₁ else Sum.inr ⟨D₂.src a, h⟩
  tgt
    | Sum.inl a => Sum.inl (D₁.tgt a)
    | Sum.inr a =>
      if h : D₂.tgt a = v₂ then Sum.inl v₁ else Sum.inr ⟨D₂.tgt a, h⟩
  loopless
    | Sum.inl a => by simp [D₁.loopless a]
    | Sum.inr a => by
      by_cases hs : D₂.src a = v₂ <;> by_cases ht : D₂.tgt a = v₂
      · exfalso; exact D₂.loopless a (hs.trans ht.symm)
      · simp [hs, ht]
      · simp [hs, ht]
      · simp [hs, ht, D₂.loopless a]

/-- Canonical embedding of `V₂` into `V₁ ⊕ {v : V₂ // v ≠ v₂}` sending `v₂` to `inl v₁`. -/
def wedgeInr {V₁ V₂ : Type*} [DecidableEq V₂] (v₁ : V₁) (v₂ : V₂) (v : V₂) :
    V₁ ⊕ {u : V₂ // u ≠ v₂} :=
  if h : v = v₂ then Sum.inl v₁ else Sum.inr ⟨v, h⟩

/-- **Vertex 1-Cut `(min, min)` Law (Capacitated):**
Gluing `(D₁, w₁)` and `(D₂, w₂)` at a single cut-vertex `v₁ = v₂` obeys `min` for both
`τ_dc` and `ν_dj`. -/
theorem wedge_min_laws {V₁ A₁ V₂ A₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype A₁] [DecidableEq A₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype A₂] [DecidableEq A₂]
    (D₁ : MultiDigraph V₁ A₁) (w₁ : A₁ → ℕ) (v₁ : V₁)
    (D₂ : MultiDigraph V₂ A₂) (w₂ : A₂ → ℕ) (v₂ : V₂)
    (hD₁ : HasDicut D₁) (hD₂ : HasDicut D₂) :
    HasDicut (wedge D₁ D₂ v₁ v₂) ∧
    tauDC (wedge D₁ D₂ v₁ v₂) (Sum.elim w₁ w₂) = min (tauDC D₁ w₁) (tauDC D₂ w₂) ∧
    nuDJ (wedge D₁ D₂ v₁ v₂) (Sum.elim w₁ w₂) = min (nuDJ D₁ w₁) (nuDJ D₂ w₂) := by
  classical
  let D := wedge D₁ D₂ v₁ v₂
  let w : A₁ ⊕ A₂ → ℕ := Sum.elim w₁ w₂
  have hlift₁ : ∀ U₁ : Finset V₁, IsDicutShore D₁ U₁ →
      ∃ U : Finset (V₁ ⊕ {v : V₂ // v ≠ v₂}), IsDicutShore D U ∧
        dicut D U = (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    intro U₁ hU₁
    let U : Finset (V₁ ⊕ {v : V₂ // v ≠ v₂}) :=
      Finset.univ.filter fun x => match x with | Sum.inl v => v ∈ U₁ | Sum.inr _ => v₁ ∈ U₁
    refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
    · rcases hU₁.1 with ⟨v, hv⟩
      exact ⟨Sum.inl v, by simp [U, hv]⟩
    · intro hEq
      rcases exists_not_mem_of_ne_univ hU₁.2.1 with ⟨v, hv⟩
      have : Sum.inl v ∈ U := hEq ▸ Finset.mem_univ (Sum.inl v)
      exact hv (by simpa [U] using this)
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_inArcs] at he
      rcases e with a | a
      · have : a ∈ inArcs D₁ U₁ := by simpa [D, wedge, U] using he
        rw [hU₁.2.2] at this; exact Finset.notMem_empty a this
      · dsimp [D, wedge] at he
        by_cases hs : D₂.src a = v₂ <;> by_cases ht : D₂.tgt a = v₂ <;>
          simp [hs, ht, U] at he
    · ext e
      rcases e with a | a
      · simp [mem_outArcs, D, wedge, U]
      · simp only [mem_outArcs, Finset.mem_map, Function.Embedding.coeFn_mk, reduceCtorEq,
          and_false, exists_false, iff_false, D, wedge]
        by_cases hs : D₂.src a = v₂ <;> by_cases ht : D₂.tgt a = v₂ <;>
          simp [hs, ht, U]
  have hlift₂ : ∀ U₂ : Finset V₂, IsDicutShore D₂ U₂ →
      ∃ U : Finset (V₁ ⊕ {v : V₂ // v ≠ v₂}), IsDicutShore D U ∧
        dicut D U = (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro U₂ hU₂
    let U : Finset (V₁ ⊕ {v : V₂ // v ≠ v₂}) :=
      Finset.univ.filter fun x => match x with | Sum.inl _ => v₂ ∈ U₂ | Sum.inr v => v.1 ∈ U₂
    refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
    · rcases hU₂.1 with ⟨v, hv⟩
      by_cases h : v = v₂
      · exact ⟨Sum.inl v₁, by simp [U, h ▸ hv]⟩
      · exact ⟨(Sum.inr ⟨v, h⟩ : V₁ ⊕ {u : V₂ // u ≠ v₂}), by simp [U, hv]⟩
    · intro hEq
      rcases exists_not_mem_of_ne_univ hU₂.2.1 with ⟨v, hv⟩
      by_cases h : v = v₂
      · have : Sum.inl v₁ ∈ U := hEq ▸ Finset.mem_univ (Sum.inl v₁)
        exact hv (by simpa [U, h] using this)
      · have : (Sum.inr ⟨v, h⟩ : V₁ ⊕ {u : V₂ // u ≠ v₂}) ∈ U :=
          hEq ▸ Finset.mem_univ (Sum.inr ⟨v, h⟩ : V₁ ⊕ {u : V₂ // u ≠ v₂})
        exact hv (by simpa [U] using this)
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_inArcs] at he
      rcases e with a | a
      · simp [D, wedge, U] at he
      · have ha : a ∈ inArcs D₂ U₂ := by
          rw [mem_inArcs]
          dsimp [D, wedge] at he
          by_cases hs : D₂.src a = v₂ <;> by_cases ht : D₂.tgt a = v₂
          · simp [hs, ht, U] at he
          · simp only [hs, ht, ↓reduceDIte, U, Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact ⟨hs.symm ▸ he.1, he.2⟩
          · simp only [hs, ht, ↓reduceDIte, U, Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact ⟨he.1, ht.symm ▸ he.2⟩
          · simp only [hs, ht, ↓reduceDIte, U, Finset.mem_filter, Finset.mem_univ, true_and] at he
            exact he
        rw [hU₂.2.2] at ha; exact Finset.notMem_empty a ha
    · ext e
      rcases e with a | a
      · simp [mem_outArcs, D, wedge, U]
      · simp only [mem_outArcs, Finset.mem_map, Function.Embedding.coeFn_mk, Sum.inr.injEq,
          exists_eq_right, D, wedge]
        by_cases hs : D₂.src a = v₂ <;> by_cases ht : D₂.tgt a = v₂
        · exfalso; exact D₂.loopless a (hs.trans ht.symm)
        · simp [hs, ht, U]
        · simp [hs, ht, U]
        · simp [hs, ht, U]
  have hD : HasDicut D := by
    rcases hD₁ with ⟨U₁, hU₁⟩; rcases hlift₁ U₁ hU₁ with ⟨U, hU, _⟩; exact ⟨U, hU⟩
  have hdecomp : ∀ U : Finset (V₁ ⊕ {v : V₂ // v ≠ v₂}), IsDicutShore D U →
      let U₁ := Finset.univ.filter fun v : V₁ => Sum.inl v ∈ U
      let U₂ := Finset.univ.filter fun v : V₂ => wedgeInr v₁ v₂ v ∈ U
      (IsDicutShore D₁ U₁ ∨ IsDicutShore D₂ U₂) ∧
      dicut D U = (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                  (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro U hU
    let U₁ : Finset V₁ := Finset.univ.filter fun v => Sum.inl v ∈ U
    let U₂ : Finset V₂ := Finset.univ.filter fun v => wedgeInr v₁ v₂ v ∈ U
    have hin₁ : inArcs D₁ U₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have : Sum.inl a ∈ inArcs D U := by simpa [D, wedge, U₁] using ha
      rw [hU.2.2] at this; exact Finset.notMem_empty _ this
    have hin₂ : inArcs D₂ U₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have : Sum.inr a ∈ inArcs D U := by
        rw [mem_inArcs] at ha ⊢
        simpa [D, wedge, U₂, wedgeInr] using ha
      rw [hU.2.2] at this; exact Finset.notMem_empty _ this
    have hcut : dicut D U = (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext e
      rcases e with a | a
      · simp [mem_outArcs, D, wedge, U₁]
      · simp [mem_outArcs, D, wedge, U₂, wedgeInr]
    refine ⟨?_, hcut⟩
    by_cases hv : Sum.inl v₁ ∈ U
    · have hne1 : U₁.Nonempty := ⟨v₁, by simp [U₁, hv]⟩
      have hne2 : U₂.Nonempty := ⟨v₂, by simp [U₂, wedgeInr, hv]⟩
      by_cases hu1 : U₁ = Finset.univ
      · right
        refine ⟨hne2, ?_, hin₂⟩
        intro hu2
        apply hU.2.1
        rw [Finset.eq_univ_iff_forall]
        intro x
        rcases x with v | ⟨v, hv2⟩
        · have := hu1 ▸ Finset.mem_univ v; simpa [U₁] using this
        · have := hu2 ▸ Finset.mem_univ v; simpa [U₂, wedgeInr, hv2] using this
      · exact Or.inl ⟨hne1, hu1, hin₁⟩
    · have hu1 : U₁ ≠ Finset.univ := fun h => by
        have hmem : v₁ ∈ U₁ := h ▸ Finset.mem_univ v₁
        exact hv (by simpa [U₁] using hmem)
      have hu2 : U₂ ≠ Finset.univ := fun h => by
        have hmem : v₂ ∈ U₂ := h ▸ Finset.mem_univ v₂
        exact hv (by simpa [U₂, wedgeInr] using hmem)
      by_cases hne1 : U₁.Nonempty
      · exact Or.inl ⟨hne1, hu1, hin₁⟩
      · right
        refine ⟨?_, hu2, hin₂⟩
        rcases hU.1 with ⟨x, hx⟩
        rcases x with v | ⟨v, hv2⟩
        · exact (hne1 ⟨v, by simp [U₁, hx]⟩).elim
        · exact ⟨v, by simp [wedgeInr, hv2, hx]⟩
  have htau : tauDC D w = min (tauDC D₁ w₁) (tauDC D₂ w₂) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · rcases exists_min_dicut w₁ hD₁ with ⟨U₁, hU₁, hmin⟩
        rcases hlift₁ U₁ hU₁ with ⟨U, hU, hcut⟩
        calc tauDC D w ≤ cutCap D w U := tauDC_le hU
          _ = cutCap D₁ w₁ U₁ := by simp [cutCap, hcut, w]
          _ = tauDC D₁ w₁ := hmin
      · rcases exists_min_dicut w₂ hD₂ with ⟨U₂, hU₂, hmin⟩
        rcases hlift₂ U₂ hU₂ with ⟨U, hU, hcut⟩
        calc tauDC D w ≤ cutCap D w U := tauDC_le hU
          _ = cutCap D₂ w₂ U₂ := by simp [cutCap, hcut, w]
          _ = tauDC D₂ w₂ := hmin
    · refine le_tauDC hD fun U hU => ?_
      let U₁ : Finset V₁ := Finset.univ.filter fun v => Sum.inl v ∈ U
      let U₂ : Finset V₂ := Finset.univ.filter fun v => wedgeInr v₁ v₂ v ∈ U
      rcases hdecomp U hU with ⟨h1 | h2, hcut⟩
      · calc min (tauDC D₁ w₁) (tauDC D₂ w₂) ≤ tauDC D₁ w₁ := min_le_left _ _
          _ ≤ cutCap D₁ w₁ U₁ := tauDC_le h1
          _ = ∑ e ∈ (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩, w e := by simp [cutCap, w]
          _ ≤ cutCap D w U := by
              rw [cutCap, hcut]
              exact Finset.sum_le_sum_of_subset Finset.subset_union_left
      · calc min (tauDC D₁ w₁) (tauDC D₂ w₂) ≤ tauDC D₂ w₂ := min_le_right _ _
          _ ≤ cutCap D₂ w₂ U₂ := tauDC_le h2
          _ = ∑ e ∈ (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩, w e := by simp [cutCap, w]
          _ ≤ cutCap D w U := by
              rw [cutCap, hcut]
              exact Finset.sum_le_sum_of_subset Finset.subset_union_right
  have hnu : nuDJ D w = min (nuDJ D₁ w₁) (nuDJ D₂ w₂) := by
    refine le_antisymm ?_ ?_
    · refine le_min ?_ ?_
      · rw [le_nuDJ_iff hD₁]
        rcases hasDijoinPacking_nuDJ w hD with ⟨J, hJ, hcap⟩
        refine ⟨fun i => Finset.univ.filter fun a => Sum.inl a ∈ J i, ?_, ?_⟩
        · intro i U₁ hU₁
          rcases hlift₁ U₁ hU₁ with ⟨U, hU, hcut⟩
          rcases hJ i U hU with ⟨e, he⟩
          simp only [Finset.mem_inter, hcut, Finset.mem_map, Function.Embedding.coeFn_mk] at he
          rcases he.2 with ⟨a, ha, rfl⟩
          exact ⟨a, Finset.mem_inter.mpr ⟨by simp [he.1], ha⟩⟩
        · intro a; simpa [w] using hcap (Sum.inl a)
      · rw [le_nuDJ_iff hD₂]
        rcases hasDijoinPacking_nuDJ w hD with ⟨J, hJ, hcap⟩
        refine ⟨fun i => Finset.univ.filter fun a => Sum.inr a ∈ J i, ?_, ?_⟩
        · intro i U₂ hU₂
          rcases hlift₂ U₂ hU₂ with ⟨U, hU, hcut⟩
          rcases hJ i U hU with ⟨e, he⟩
          simp only [Finset.mem_inter, hcut, Finset.mem_map, Function.Embedding.coeFn_mk] at he
          rcases he.2 with ⟨a, ha, rfl⟩
          exact ⟨a, Finset.mem_inter.mpr ⟨by simp [he.1], ha⟩⟩
        · intro a; simpa [w] using hcap (Sum.inr a)
    · rw [le_nuDJ_iff hD]
      have h1 : HasDijoinPacking D₁ w₁ (min (nuDJ D₁ w₁) (nuDJ D₂ w₂)) :=
        hasDijoinPacking_mono (min_le_left _ _) (hasDijoinPacking_nuDJ w₁ hD₁)
      have h2 : HasDijoinPacking D₂ w₂ (min (nuDJ D₁ w₁) (nuDJ D₂ w₂)) :=
        hasDijoinPacking_mono (min_le_right _ _) (hasDijoinPacking_nuDJ w₂ hD₂)
      rcases h1 with ⟨J₁, hJ₁, hcap₁⟩
      rcases h2 with ⟨J₂, hJ₂, hcap₂⟩
      refine ⟨fun i => (J₁ i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (J₂ i).map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ?_⟩
      · intro i U hU
        rcases hdecomp U hU with ⟨hU1 | hU2, hcut⟩
        · rcases hJ₁ i _ hU1 with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          refine ⟨Sum.inl a, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ?_, ?_⟩⟩
          · exact Finset.mem_map.mpr ⟨a, ha.1, rfl⟩
          · rw [hcut]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, ha.2, rfl⟩)
        · rcases hJ₂ i _ hU2 with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          refine ⟨Sum.inr a, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩⟩
          · exact Finset.mem_map.mpr ⟨a, ha.1, rfl⟩
          · rw [hcut]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, ha.2, rfl⟩)
      · intro e
        rcases e with a | a
        · simpa [w] using hcap₁ a
        · simpa [w] using hcap₂ a
  exact ⟨hD, htau, hnu⟩

/-- A two-terminal `st`-digraph: `s ≠ t`, has a dicut, and every dicut shore contains `s`
and omits `t`. -/
def IsSTDigraph {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (D : MultiDigraph V A) (s t : V) : Prop :=
  s ≠ t ∧ HasDicut D ∧ ∀ U : Finset V, IsDicutShore D U → s ∈ U ∧ t ∉ U

/-- Single-arc base `st`-digraph on `Bool` (`false → true`). -/
def singleArcDigraph : MultiDigraph Bool Unit where
  src _ := false
  tgt _ := true
  loopless _ := by decide

lemma singleArcDigraph_isST : IsSTDigraph singleArcDigraph false true := by
  refine ⟨by decide, ⟨{false}, ?_⟩, ?_⟩
  · refine ⟨Finset.singleton_nonempty false, by decide, ?_⟩
    ext a; simp [singleArcDigraph]
  · intro U ⟨hne, hprop, hin⟩
    by_cases hf : false ∈ U
    · refine ⟨hf, ?_⟩
      intro ht
      apply hprop
      ext b; cases b <;> simp [hf, ht]
    · exfalso
      have ht : true ∈ U := by
        rcases hne with ⟨b, hb⟩; cases b
        · exact (hf hb).elim
        · exact hb
      have : () ∈ inArcs singleArcDigraph U := mem_inArcs.mpr ⟨hf, ht⟩
      rw [hin] at this
      exact Finset.notMem_empty () this

lemma singleArcDigraph_tau_nu (c : ℕ) :
    tauDC singleArcDigraph (fun _ => c) = c ∧ nuDJ singleArcDigraph (fun _ => c) = c := by
  have hU0 : IsDicutShore singleArcDigraph {false} := by
    refine ⟨Finset.singleton_nonempty false, by decide, ?_⟩
    ext a; simp [singleArcDigraph]
  have hcut0 : dicut singleArcDigraph {false} = Finset.univ := by
    ext a; simp [singleArcDigraph]
  have htau : tauDC singleArcDigraph (fun _ => c) = c := by
    refine le_antisymm ?_ (le_tauDC ⟨{false}, hU0⟩ fun U hU => ?_)
    · calc tauDC singleArcDigraph (fun _ => c)
          ≤ cutCap singleArcDigraph (fun _ => c) {false} := tauDC_le hU0
        _ = c := by simp [cutCap, hcut0]
    · have ⟨hf, ht⟩ := singleArcDigraph_isST.2.2 U hU
      have hUeq : U = {false} := by ext b; cases b <;> simp [hf, ht]
      simp [hUeq, cutCap, hcut0]
  have hnu : nuDJ singleArcDigraph (fun _ => c) = c := by
    refine le_antisymm (le_trans (weak_duality (fun _ => c) ⟨{false}, hU0⟩) htau.le)
      ((le_nuDJ_iff ⟨{false}, hU0⟩).mpr ?_)
    refine ⟨fun _ => Finset.univ, fun _ U hU => ?_, fun _ => by simp⟩
    have ⟨hf, ht⟩ := singleArcDigraph_isST.2.2 U hU
    have hUeq : U = {false} := by ext b; cases b <;> simp [hf, ht]
    simp [hUeq, hcut0]
  exact ⟨htau, hnu⟩

/-- Series composition `D₁ ∘ D₂` identifies `t₁` of `D₁` with `s₂` of `D₂`. -/
abbrev seriesDigraph {V₁ A₁ V₂ A₂ : Type*} [DecidableEq V₂]
    (D₁ : MultiDigraph V₁ A₁) (D₂ : MultiDigraph V₂ A₂) (t₁ : V₁) (s₂ : V₂) :=
  wedge D₁ D₂ t₁ s₂

lemma seriesDigraph_isST {V₁ A₁ V₂ A₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype A₁] [DecidableEq A₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype A₂] [DecidableEq A₂]
    {D₁ : MultiDigraph V₁ A₁} {s₁ t₁ : V₁} {D₂ : MultiDigraph V₂ A₂} {s₂ t₂ : V₂}
    (h₁ : IsSTDigraph D₁ s₁ t₁) (h₂ : IsSTDigraph D₂ s₂ t₂) :
    IsSTDigraph (seriesDigraph D₁ D₂ t₁ s₂) (Sum.inl s₁) (wedgeInr t₁ s₂ t₂) := by
  have hne : (Sum.inl s₁ : V₁ ⊕ {v : V₂ // v ≠ s₂}) ≠ wedgeInr t₁ s₂ t₂ := by
    simp [wedgeInr, h₂.1.symm]
  have hD : HasDicut (seriesDigraph D₁ D₂ t₁ s₂) :=
    (wedge_min_laws D₁ (fun _ => 1) t₁ D₂ (fun _ => 1) s₂ h₁.2.1 h₂.2.1).1
  refine ⟨hne, hD, fun U hU => ?_⟩
  let U₁ : Finset V₁ := Finset.univ.filter fun v => Sum.inl v ∈ U
  let U₂ : Finset V₂ := Finset.univ.filter fun v => wedgeInr t₁ s₂ v ∈ U
  have hin₁ : inArcs D₁ U₁ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    have : Sum.inl a ∈ inArcs (seriesDigraph D₁ D₂ t₁ s₂) U := by simpa [wedge, U₁] using ha
    rw [hU.2.2] at this; exact Finset.notMem_empty _ this
  have hin₂ : inArcs D₂ U₂ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    have : Sum.inr a ∈ inArcs (seriesDigraph D₁ D₂ t₁ s₂) U := by
      rw [mem_inArcs] at ha ⊢; simpa [wedge, U₂, wedgeInr] using ha
    rw [hU.2.2] at this; exact Finset.notMem_empty _ this
  have hmem_s1 : Sum.inl s₁ ∈ U ↔ s₁ ∈ U₁ := by simp [U₁]
  have hmem_t2 : wedgeInr t₁ s₂ t₂ ∈ U ↔ t₂ ∈ U₂ := by simp [U₂]
  rw [hmem_s1, hmem_t2]
  by_cases hmid : Sum.inl t₁ ∈ U
  · have ht1 : t₁ ∈ U₁ := by simpa [U₁] using hmid
    have hs2 : s₂ ∈ U₂ := by simpa [U₂, wedgeInr] using hmid
    have hU1_univ : U₁ = Finset.univ := by
      by_contra hprop
      have hsh1 : IsDicutShore D₁ U₁ := ⟨⟨t₁, ht1⟩, hprop, hin₁⟩
      exact (h₁.2.2 U₁ hsh1).2 ht1
    have hU2_prop : U₂ ≠ Finset.univ := by
      intro hu2
      apply hU.2.1
      rw [Finset.eq_univ_iff_forall]
      intro x
      rcases x with v | ⟨v, hv⟩
      · have := hU1_univ ▸ Finset.mem_univ v; simpa [U₁] using this
      · have := hu2 ▸ Finset.mem_univ v; simpa [U₂, wedgeInr, hv] using this
    have hsh2 : IsDicutShore D₂ U₂ := ⟨⟨s₂, hs2⟩, hU2_prop, hin₂⟩
    exact ⟨hU1_univ ▸ Finset.mem_univ s₁, (h₂.2.2 U₂ hsh2).2⟩
  · have ht1 : t₁ ∉ U₁ := by simpa [U₁] using hmid
    have hs2 : s₂ ∉ U₂ := by simpa [U₂, wedgeInr] using hmid
    have hU2_empty : U₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hsh2 : IsDicutShore D₂ U₂ :=
        ⟨⟨v, hv⟩, fun h => hs2 (h ▸ Finset.mem_univ s₂), hin₂⟩
      exact hs2 (h₂.2.2 U₂ hsh2).1
    have hU1_ne : U₁.Nonempty := by
      rcases hU.1 with ⟨x, hx⟩
      rcases x with v | ⟨v, hv⟩
      · exact ⟨v, by simp [U₁, hx]⟩
      · exfalso
        have : v ∈ U₂ := by simp [U₂, wedgeInr, hv, hx]
        rw [hU2_empty] at this; exact Finset.notMem_empty v this
    have hsh1 : IsDicutShore D₁ U₁ :=
      ⟨hU1_ne, fun h => ht1 (h ▸ Finset.mem_univ t₁), hin₁⟩
    exact ⟨(h₁.2.2 U₁ hsh1).1, by simp [hU2_empty]⟩

/-- Parallel composition `D₁ ∥ D₂` identifies `s₁ = s₂` and `t₁ = t₂`. -/
def parallelInr {V₁ V₂ : Type*} [DecidableEq V₂] (s₁ t₁ : V₁) (s₂ t₂ : V₂) (v : V₂) :
    V₁ ⊕ {u : V₂ // u ≠ s₂ ∧ u ≠ t₂} :=
  if h1 : v = s₂ then Sum.inl s₁
  else if h2 : v = t₂ then Sum.inl t₁
  else Sum.inr ⟨v, h1, h2⟩

/-- Parallel composition `D₁ ∥ D₂` of two `st`-digraphs (`s₁ ≠ t₁`, `s₂ ≠ t₂`). -/
def parallelDigraph {V₁ A₁ V₂ A₂ : Type*} [DecidableEq V₂]
    (D₁ : MultiDigraph V₁ A₁) (s₁ t₁ : V₁) (hst₁ : s₁ ≠ t₁)
    (D₂ : MultiDigraph V₂ A₂) (s₂ t₂ : V₂) (hst₂ : s₂ ≠ t₂) :
    MultiDigraph (V₁ ⊕ {u : V₂ // u ≠ s₂ ∧ u ≠ t₂}) (A₁ ⊕ A₂) where
  src
    | Sum.inl a => Sum.inl (D₁.src a)
    | Sum.inr a => parallelInr s₁ t₁ s₂ t₂ (D₂.src a)
  tgt
    | Sum.inl a => Sum.inl (D₁.tgt a)
    | Sum.inr a => parallelInr s₁ t₁ s₂ t₂ (D₂.tgt a)
  loopless
    | Sum.inl a => by simp [D₁.loopless a]
    | Sum.inr a => by
      dsimp [parallelInr]
      by_cases hs1 : D₂.src a = s₂
      · by_cases ht1 : D₂.tgt a = s₂
        · exact (D₂.loopless a (hs1.trans ht1.symm)).elim
        · by_cases ht2 : D₂.tgt a = t₂
          · simp [hs1, ht2, hst₁, hst₂.symm]
          · simp [hs1, ht1, ht2]
      · by_cases hs2 : D₂.src a = t₂
        · by_cases ht1 : D₂.tgt a = s₂
          · simp [hs2, ht1, hst₁.symm, hst₂.symm]
          · by_cases ht2 : D₂.tgt a = t₂
            · exact (D₂.loopless a (hs2.trans ht2.symm)).elim
            · simp [hs2, ht1, ht2, hst₂.symm]
        · by_cases ht1 : D₂.tgt a = s₂
          · simp [hs1, hs2, ht1]
          · by_cases ht2 : D₂.tgt a = t₂
            · simp [hs1, hs2, ht2, hst₂.symm]
            · simp [hs1, hs2, ht1, ht2, D₂.loopless a]

/-- **Parallel Composition `(+, +)` Law (Capacitated):**
For any two `st`-digraphs `(D₁, w₁)` and `(D₂, w₂)`, their parallel composition is an
`st`-digraph obeying exact addition for both `τ_dc` and `ν_dj`. -/
theorem parallel_add_laws {V₁ A₁ V₂ A₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype A₁] [DecidableEq A₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype A₂] [DecidableEq A₂]
    (D₁ : MultiDigraph V₁ A₁) (w₁ : A₁ → ℕ) (s₁ t₁ : V₁)
    (D₂ : MultiDigraph V₂ A₂) (w₂ : A₂ → ℕ) (s₂ t₂ : V₂)
    (h₁ : IsSTDigraph D₁ s₁ t₁) (h₂ : IsSTDigraph D₂ s₂ t₂) :
    let D := parallelDigraph D₁ s₁ t₁ h₁.1 D₂ s₂ t₂ h₂.1
    IsSTDigraph D (Sum.inl s₁) (Sum.inl t₁) ∧
    tauDC D (Sum.elim w₁ w₂) = tauDC D₁ w₁ + tauDC D₂ w₂ ∧
    nuDJ D (Sum.elim w₁ w₂) = nuDJ D₁ w₁ + nuDJ D₂ w₂ := by
  classical
  intro D
  let w : A₁ ⊕ A₂ → ℕ := Sum.elim w₁ w₂
  have hglue : ∀ (U₁ : Finset V₁) (U₂ : Finset V₂),
      IsDicutShore D₁ U₁ → IsDicutShore D₂ U₂ →
      ∃ U : Finset (V₁ ⊕ {u : V₂ // u ≠ s₂ ∧ u ≠ t₂}), IsDicutShore D U ∧
        dicut D U = (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                    (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro U₁ U₂ hU₁ hU₂
    have hs1 : s₁ ∈ U₁ := (h₁.2.2 U₁ hU₁).1
    have ht1 : t₁ ∉ U₁ := (h₁.2.2 U₁ hU₁).2
    have hs2 : s₂ ∈ U₂ := (h₂.2.2 U₂ hU₂).1
    have ht2 : t₂ ∉ U₂ := (h₂.2.2 U₂ hU₂).2
    let U : Finset (V₁ ⊕ {u : V₂ // u ≠ s₂ ∧ u ≠ t₂}) :=
      Finset.univ.filter fun x => match x with | Sum.inl v => v ∈ U₁ | Sum.inr v => v.1 ∈ U₂
    have hpar_mem : ∀ v : V₂, parallelInr s₁ t₁ s₂ t₂ v ∈ U ↔ v ∈ U₂ := by
      intro v
      dsimp [parallelInr]
      split_ifs with hv1 hv2
      · subst hv1; simp [U, hs1, hs2]
      · subst hv2; simp [U, ht1, ht2]
      · simp [U]
    refine ⟨U, ⟨⟨Sum.inl s₁, by simp [U, hs1]⟩, ?_, ?_⟩, ?_⟩
    · intro hEq
      have : Sum.inl t₁ ∈ U := hEq ▸ Finset.mem_univ (Sum.inl t₁)
      exact ht1 (by simpa [U] using this)
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [mem_inArcs] at he
      rcases e with a | a
      · have : a ∈ inArcs D₁ U₁ := by simpa [D, parallelDigraph, U] using he
        rw [hU₁.2.2] at this; exact Finset.notMem_empty a this
      · have : a ∈ inArcs D₂ U₂ := by
          rw [mem_inArcs]; simpa [D, parallelDigraph, hpar_mem] using he
        rw [hU₂.2.2] at this; exact Finset.notMem_empty a this
    · ext e
      rcases e with a | a
      · simp [mem_outArcs, D, parallelDigraph, U]
      · simp [mem_outArcs, D, parallelDigraph, hpar_mem]
  have hsplit : ∀ U : Finset (V₁ ⊕ {u : V₂ // u ≠ s₂ ∧ u ≠ t₂}), IsDicutShore D U →
      let U₁ := Finset.univ.filter fun v : V₁ => Sum.inl v ∈ U
      let U₂ := Finset.univ.filter fun v : V₂ => parallelInr s₁ t₁ s₂ t₂ v ∈ U
      IsDicutShore D₁ U₁ ∧ IsDicutShore D₂ U₂ ∧
      dicut D U = (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                  (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro U hU
    let U₁ : Finset V₁ := Finset.univ.filter fun v => Sum.inl v ∈ U
    let U₂ : Finset V₂ := Finset.univ.filter fun v => parallelInr s₁ t₁ s₂ t₂ v ∈ U
    have hin₁ : inArcs D₁ U₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have : Sum.inl a ∈ inArcs D U := by simpa [D, parallelDigraph, U₁] using ha
      rw [hU.2.2] at this; exact Finset.notMem_empty _ this
    have hin₂ : inArcs D₂ U₂ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
      have : Sum.inr a ∈ inArcs D U := by
        rw [mem_inArcs] at ha ⊢; simpa [D, parallelDigraph, U₂] using ha
      rw [hU.2.2] at this; exact Finset.notMem_empty _ this
    have hs_iff : s₁ ∈ U₁ ↔ s₂ ∈ U₂ := by simp [U₁, U₂, parallelInr]
    have ht_iff : t₁ ∈ U₁ ↔ t₂ ∈ U₂ := by simp [U₁, U₂, parallelInr, h₂.1.symm]
    have hne1 : U₁.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hs2 : s₂ ∉ U₂ := fun hs => by
        have : s₁ ∈ U₁ := hs_iff.mpr hs; rw [h] at this; exact Finset.notMem_empty _ this
      have hne2 : U₂.Nonempty := by
        rcases hU.1 with ⟨x, hx⟩
        rcases x with v | ⟨v, hv1, hv2⟩
        · have : v ∈ U₁ := by simp [U₁, hx]
          rw [h] at this; exact (Finset.notMem_empty _ this).elim
        · exact ⟨v, by simp [U₂, parallelInr, hv1, hv2, hx]⟩
      have hsh2 : IsDicutShore D₂ U₂ :=
        ⟨hne2, fun hu => hs2 (hu ▸ Finset.mem_univ s₂), hin₂⟩
      exact hs2 (h₂.2.2 U₂ hsh2).1
    have hprop1 : U₁ ≠ Finset.univ := by
      intro h
      have ht2 : t₂ ∈ U₂ := ht_iff.mp (h ▸ Finset.mem_univ t₁)
      have hprop2 : U₂ ≠ Finset.univ := by
        intro hu2
        apply hU.2.1
        rw [Finset.eq_univ_iff_forall]
        intro x
        rcases x with v | ⟨v, hv1, hv2⟩
        · have := h ▸ Finset.mem_univ v; simpa [U₁] using this
        · have := hu2 ▸ Finset.mem_univ v; simpa [U₂, parallelInr, hv1, hv2] using this
      have hsh2 : IsDicutShore D₂ U₂ := ⟨⟨t₂, ht2⟩, hprop2, hin₂⟩
      exact (h₂.2.2 U₂ hsh2).2 ht2
    have hsh1 : IsDicutShore D₁ U₁ := ⟨hne1, hprop1, hin₁⟩
    have hs2 : s₂ ∈ U₂ := hs_iff.mp (h₁.2.2 U₁ hsh1).1
    have ht2 : t₂ ∉ U₂ := fun ht => (h₁.2.2 U₁ hsh1).2 (ht_iff.mpr ht)
    have hsh2 : IsDicutShore D₂ U₂ :=
      ⟨⟨s₂, hs2⟩, fun hu => ht2 (hu ▸ Finset.mem_univ t₂), hin₂⟩
    have hcut : dicut D U = (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext e
      rcases e with a | a
      · simp [mem_outArcs, D, parallelDigraph, U₁]
      · simp [mem_outArcs, D, parallelDigraph, U₂]
    exact ⟨hsh1, hsh2, hcut⟩
  have hD : HasDicut D := by
    rcases h₁.2.1 with ⟨U₁, hU₁⟩; rcases h₂.2.1 with ⟨U₂, hU₂⟩
    rcases hglue U₁ U₂ hU₁ hU₂ with ⟨U, hU, _⟩; exact ⟨U, hU⟩
  have hST : IsSTDigraph D (Sum.inl s₁) (Sum.inl t₁) := by
    refine ⟨fun h => h₁.1 (Sum.inl.inj h), hD, fun U hU => ?_⟩
    have ⟨hsh1, _, _⟩ := hsplit U hU
    have ⟨hs1, ht1⟩ := h₁.2.2 _ hsh1
    exact ⟨by simpa using hs1, by simpa using ht1⟩
  have hdisj : ∀ (S₁ : Finset A₁) (S₂ : Finset A₂),
      Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩) (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    intro S₁ S₂
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_map.mp he1 with ⟨a₁, _, rfl⟩
    rcases Finset.mem_map.mp he2 with ⟨a₂, _, h⟩
    simp at h
  have htau : tauDC D w = tauDC D₁ w₁ + tauDC D₂ w₂ := by
    refine le_antisymm ?_ (le_tauDC hD fun U hU => ?_)
    · rcases exists_min_dicut w₁ h₁.2.1 with ⟨U₁, hU₁, hmin₁⟩
      rcases exists_min_dicut w₂ h₂.2.1 with ⟨U₂, hU₂, hmin₂⟩
      rcases hglue U₁ U₂ hU₁ hU₂ with ⟨U, hU, hcut⟩
      calc tauDC D w ≤ cutCap D w U := tauDC_le hU
        _ = cutCap D₁ w₁ U₁ + cutCap D₂ w₂ U₂ := by
            rw [cutCap, hcut, Finset.sum_union (hdisj _ _)]
            simp [cutCap, w]
        _ = tauDC D₁ w₁ + tauDC D₂ w₂ := by rw [hmin₁, hmin₂]
    · let U₁ : Finset V₁ := Finset.univ.filter fun v => Sum.inl v ∈ U
      let U₂ : Finset V₂ := Finset.univ.filter fun v => parallelInr s₁ t₁ s₂ t₂ v ∈ U
      rcases hsplit U hU with ⟨hU₁, hU₂, hcut⟩
      rw [cutCap, hcut, Finset.sum_union (hdisj _ _)]
      have h1 : tauDC D₁ w₁ ≤ ∑ e ∈ (dicut D₁ U₁).map ⟨Sum.inl, Sum.inl_injective⟩, w e := by
        simpa [cutCap, w] using tauDC_le (w := w₁) hU₁
      have h2 : tauDC D₂ w₂ ≤ ∑ e ∈ (dicut D₂ U₂).map ⟨Sum.inr, Sum.inr_injective⟩, w e := by
        simpa [cutCap, w] using tauDC_le (w := w₂) hU₂
      exact Nat.add_le_add h1 h2
  have hnu : nuDJ D w = nuDJ D₁ w₁ + nuDJ D₂ w₂ := by
    refine le_antisymm ?_ ((le_nuDJ_iff hD).mpr ?_)
    · rcases hasDijoinPacking_nuDJ w hD with ⟨J, hJ, hcap⟩
      let J₁ : Fin (nuDJ D w) → Finset A₁ := fun i => Finset.univ.filter fun a => Sum.inl a ∈ J i
      let J₂ : Fin (nuDJ D w) → Finset A₂ := fun i => Finset.univ.filter fun a => Sum.inr a ∈ J i
      have hor : ∀ i, IsDijoin D₁ (J₁ i) ∨ IsDijoin D₂ (J₂ i) := by
        intro i
        by_contra hnot
        rw [not_or] at hnot
        simp only [IsDijoin, not_forall, Finset.not_nonempty_iff_eq_empty] at hnot
        rcases hnot with ⟨⟨U₁, hU₁, he₁⟩, ⟨U₂, hU₂, he₂⟩⟩
        rcases hglue U₁ U₂ hU₁ hU₂ with ⟨U, hU, hcut⟩
        rcases hJ i U hU with ⟨e, he⟩
        simp only [Finset.mem_inter, hcut, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk] at he
        rcases he.2 with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Finset.notMem_empty a (he₁ ▸ Finset.mem_inter.mpr ⟨by simp [J₁, he.1], ha⟩)
        · exact Finset.notMem_empty a (he₂ ▸ Finset.mem_inter.mpr ⟨by simp [J₂, he.1], ha⟩)
      let S₁ : Finset (Fin (nuDJ D w)) := Finset.univ.filter fun i => IsDijoin D₁ (J₁ i)
      let S₂ : Finset (Fin (nuDJ D w)) := Finset.univ.filter fun i => ¬ IsDijoin D₁ (J₁ i)
      have hS_disj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hS_union : S₁ ∪ S₂ = Finset.univ := by
        ext i
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_true_intro (em _)
      have hsum_card : S₁.card + S₂.card = nuDJ D w := by
        rw [← Finset.card_union_of_disjoint hS_disj, hS_union, Finset.card_fin]
      have hle₁ : S₁.card ≤ nuDJ D₁ w₁ := by
        rw [le_nuDJ_iff h₁.2.1]
        let e₁ := S₁.equivFin.symm
        refine ⟨fun idx => J₁ (e₁ idx).1, fun idx => ?_, fun a => ?_⟩
        · exact (Finset.mem_filter.mp (e₁ idx).2).2
        · calc (∑ idx : Fin S₁.card, if a ∈ J₁ (e₁ idx).1 then 1 else 0)
              = ∑ x : {i // i ∈ S₁}, if a ∈ J₁ x.1 then 1 else 0 :=
                Equiv.sum_comp e₁ (fun x : {i // i ∈ S₁} => if a ∈ J₁ x.1 then 1 else 0)
            _ = ∑ i ∈ S₁, if a ∈ J₁ i then 1 else 0 :=
                Finset.sum_coe_sort S₁ (fun i => if a ∈ J₁ i then 1 else 0)
            _ ≤ ∑ i : Fin (nuDJ D w), if a ∈ J₁ i then 1 else 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ ≤ w₁ a := by simpa [J₁, w] using hcap (Sum.inl a)
      have hle₂ : S₂.card ≤ nuDJ D₂ w₂ := by
        rw [le_nuDJ_iff h₂.2.1]
        let e₂ := S₂.equivFin.symm
        refine ⟨fun idx => J₂ (e₂ idx).1, fun idx => ?_, fun a => ?_⟩
        · exact (hor (e₂ idx).1).resolve_left (Finset.mem_filter.mp (e₂ idx).2).2
        · calc (∑ idx : Fin S₂.card, if a ∈ J₂ (e₂ idx).1 then 1 else 0)
              = ∑ x : {i // i ∈ S₂}, if a ∈ J₂ x.1 then 1 else 0 :=
                Equiv.sum_comp e₂ (fun x : {i // i ∈ S₂} => if a ∈ J₂ x.1 then 1 else 0)
            _ = ∑ i ∈ S₂, if a ∈ J₂ i then 1 else 0 :=
                Finset.sum_coe_sort S₂ (fun i => if a ∈ J₂ i then 1 else 0)
            _ ≤ ∑ i : Fin (nuDJ D w), if a ∈ J₂ i then 1 else 0 :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
            _ ≤ w₂ a := by simpa [J₂, w] using hcap (Sum.inr a)
      omega
    · rcases hasDijoinPacking_nuDJ w₁ h₁.2.1 with ⟨J₁, hJ₁, hcap₁⟩
      rcases hasDijoinPacking_nuDJ w₂ h₂.2.1 with ⟨J₂, hJ₂, hcap₂⟩
      let J : Fin (nuDJ D₁ w₁ + nuDJ D₂ w₂) → Finset (A₁ ⊕ A₂) :=
        Fin.addCases
          (fun i => (J₁ i).map ⟨Sum.inl, Sum.inl_injective⟩)
          (fun j => (J₂ j).map ⟨Sum.inr, Sum.inr_injective⟩)
      refine ⟨J, ?_, ?_⟩
      · intro idx U hU
        rcases hsplit U hU with ⟨hU₁, hU₂, hcut⟩
        refine Fin.addCases ?_ ?_ idx
        · intro i
          rcases hJ₁ i _ hU₁ with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          refine ⟨Sum.inl a, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · simp [J, ha.1]
          · rw [hcut]; exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, ha.2, rfl⟩)
        · intro j
          rcases hJ₂ j _ hU₂ with ⟨a, ha⟩
          rw [Finset.mem_inter] at ha
          refine ⟨Sum.inr a, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · simp [J, ha.1]
          · rw [hcut]; exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨a, ha.2, rfl⟩)
      · intro e
        rw [Fin.sum_univ_add]
        rcases e with a | a
        · have hzero : (∑ j : Fin (nuDJ D₂ w₂),
              if Sum.inl a ∈ J (Fin.natAdd (nuDJ D₁ w₁) j) then 1 else 0) = 0 := by
            simp [J]
          rw [hzero, add_zero]
          simpa [J, w] using hcap₁ a
        · have hzero : (∑ i : Fin (nuDJ D₁ w₁),
              if Sum.inr a ∈ J (Fin.castAdd (nuDJ D₂ w₂) i) then 1 else 0) = 0 := by
            simp [J]
          rw [hzero, zero_add]
          simpa [J, w] using hcap₂ a
  exact ⟨hST, htau, hnu⟩

/-- Inductive syntax tree of capacitated two-terminal `st`-series–parallel multigraphs. -/
inductive STSeriesParallel : Type
  | arc (cap : ℕ) : STSeriesParallel
  | series (T₁ T₂ : STSeriesParallel) : STSeriesParallel
  | parallel (T₁ T₂ : STSeriesParallel) : STSeriesParallel

/-- Bundled finite capacitated two-terminal `st`-digraph semantics for `STSeriesParallel`. -/
structure STModel where
  /-- Vertex type. -/
  V : Type
  /-- Arc type. -/
  A : Type
  /-- Finiteness of vertices. -/
  instFintypeV : Fintype V
  /-- Decidable equality on vertices. -/
  instDecEqV : DecidableEq V
  /-- Finiteness of arcs. -/
  instFintypeA : Fintype A
  /-- Decidable equality on arcs. -/
  instDecEqA : DecidableEq A
  /-- Directed multigraph structure. -/
  D : MultiDigraph V A
  /-- Arc capacity vector. -/
  w : A → ℕ
  /-- Distinguished source terminal. -/
  s : V
  /-- Distinguished sink terminal. -/
  t : V
  /-- Source and sink terminals are distinct. -/
  hst : s ≠ t

/-- Semantics mapping an `st`-series–parallel syntax tree to its finite capacitated digraph. -/
def STSeriesParallel.eval : STSeriesParallel → STModel
  | .arc c =>
    { V := Bool
      A := Unit
      instFintypeV := inferInstance
      instDecEqV := inferInstance
      instFintypeA := inferInstance
      instDecEqA := inferInstance
      D := singleArcDigraph
      w := fun _ => c
      s := false
      t := true
      hst := by decide }
  | .series T₁ T₂ =>
    let M₁ := T₁.eval
    let M₂ := T₂.eval
    letI := M₁.instFintypeV; letI := M₁.instDecEqV
    letI := M₁.instFintypeA; letI := M₁.instDecEqA
    letI := M₂.instFintypeV; letI := M₂.instDecEqV
    letI := M₂.instFintypeA; letI := M₂.instDecEqA
    { V := M₁.V ⊕ {v : M₂.V // v ≠ M₂.s}
      A := M₁.A ⊕ M₂.A
      instFintypeV := inferInstance
      instDecEqV := inferInstance
      instFintypeA := inferInstance
      instDecEqA := inferInstance
      D := seriesDigraph M₁.D M₂.D M₁.t M₂.s
      w := Sum.elim M₁.w M₂.w
      s := Sum.inl M₁.s
      t := wedgeInr M₁.t M₂.s M₂.t
      hst := by simp [wedgeInr, M₂.hst.symm] }
  | .parallel T₁ T₂ =>
    let M₁ := T₁.eval
    let M₂ := T₂.eval
    letI := M₁.instFintypeV; letI := M₁.instDecEqV
    letI := M₁.instFintypeA; letI := M₁.instDecEqA
    letI := M₂.instFintypeV; letI := M₂.instDecEqV
    letI := M₂.instFintypeA; letI := M₂.instDecEqA
    { V := M₁.V ⊕ {v : M₂.V // v ≠ M₂.s ∧ v ≠ M₂.t}
      A := M₁.A ⊕ M₂.A
      instFintypeV := inferInstance
      instDecEqV := inferInstance
      instFintypeA := inferInstance
      instDecEqA := inferInstance
      D := parallelDigraph M₁.D M₁.s M₁.t M₁.hst M₂.D M₂.s M₂.t M₂.hst
      w := Sum.elim M₁.w M₂.w
      s := Sum.inl M₁.s
      t := Sum.inl M₁.t
      hst := fun h => M₁.hst (Sum.inl.inj h) }


end OperadicSemiring

/-! #### 2.5 Denominator-Killing Homogenization -/

section Homogenization

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- Existence of a rational fractional dijoin packing of value `k` with common denominator `Q`. -/
def HasFracDijoinPacking (D : MultiDigraph V A) (w : A → ℕ) (k Q : ℕ) : Prop :=
  0 < Q ∧
  ∃ y : Finset A → ℚ,
    (∀ J, 0 ≤ y J) ∧
    (∀ J, y J ≠ 0 → IsDijoin D J) ∧
    (∀ a : A, (∑ J : Finset A, if a ∈ J then y J else 0) ≤ (w a : ℚ)) ∧
    (∑ J : Finset A, y J) = (k : ℚ) ∧
    (∀ J : Finset A, ∃ n : ℕ, y J = (n : ℚ) / (Q : ℚ))

/-- **Denominator-Killing Homogenization:**
If `(D, w)` has minimum dicut capacity `k` and admits a rational fractional dijoin packing of
value `k` with common denominator `Q`, then scaling capacities by `c * Q` kills the integrality
gap identically: `ν_dj(D, c * Q * w) = c * Q * k = τ_dc(D, c * Q * w)`. -/
theorem denominator_killing_homogenization {D : MultiDigraph V A} {w : A → ℕ} {k Q : ℕ}
    (hD : HasDicut D) (htau : tauDC D w = k)
    (hfrac : HasFracDijoinPacking D w k Q) (c : ℕ) :
    tauDC D (fun a => c * Q * w a) = c * Q * k ∧
    nuDJ D (fun a => c * Q * w a) = c * Q * k := by
  rcases hfrac with ⟨hQpos, y, _, hsupp, hcap, hsum, hden⟩
  have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  let n : Finset A → ℕ := fun J => (hden J).choose
  have hn : ∀ J, y J = (n J : ℚ) / (Q : ℚ) := fun J => (hden J).choose_spec
  have hsum_nat : ∑ J : Finset A, n J = Q * k := by
    have hq : ((∑ J : Finset A, n J : ℕ) : ℚ) = ((Q * k : ℕ) : ℚ) := by
      calc ((∑ J : Finset A, n J : ℕ) : ℚ)
          = ∑ J : Finset A, (n J : ℚ) := by push_cast; rfl
        _ = (Q : ℚ) * ∑ J : Finset A, ((n J : ℚ) / (Q : ℚ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun J _ => ?_
            rw [mul_div_cancel₀ _ hQne]
        _ = (Q : ℚ) * ∑ J : Finset A, y J := by
            congr 1; exact Finset.sum_congr rfl fun J _ => (hn J).symm
        _ = (Q : ℚ) * (k : ℚ) := by rw [hsum]
        _ = ((Q * k : ℕ) : ℚ) := by push_cast; rfl
    exact Nat.cast_injective hq
  have hcap_nat : ∀ a : A, (∑ J : Finset A, if a ∈ J then n J else 0) ≤ Q * w a := by
    intro a
    have hq : ((∑ J : Finset A, if a ∈ J then n J else 0 : ℕ) : ℚ) ≤ ((Q * w a : ℕ) : ℚ) := by
      have h1 : ((∑ J : Finset A, if a ∈ J then n J else 0 : ℕ) : ℚ) =
          (Q : ℚ) * (∑ J : Finset A, if a ∈ J then y J else 0) := by
        rw [Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun J _ => ?_
        split_ifs
        · rw [hn J, mul_div_cancel₀ _ hQne]
        · simp
      rw [h1]
      push_cast
      exact mul_le_mul_of_nonneg_left (hcap a) (Nat.cast_nonneg Q)
    exact Nat.cast_le.mp hq
  have htau_scaled : tauDC D (fun a => c * Q * w a) = c * Q * k := by
    rw [tauDC_scale w (c * Q) hD, htau]
  refine ⟨htau_scaled, le_antisymm (htau_scaled ▸ weak_duality _ hD) ((le_nuDJ_iff hD).mpr ?_)⟩
  let m : Finset A → ℕ := fun J => c * n J
  have hm_sum : ∑ J : Finset A, m J = c * Q * k := by
    calc ∑ J : Finset A, c * n J = c * ∑ J : Finset A, n J := by rw [← Finset.mul_sum]
      _ = c * (Q * k) := by rw [hsum_nat]
      _ = c * Q * k := by ring
  rcases exists_fn_of_sum_card (Finset.univ : Finset (Finset A)) m with ⟨f, _, hfcard⟩
  refine ⟨fun i => f (i.cast hm_sum.symm), ?_, ?_⟩
  · intro i
    have hpos : 0 < m (f (i.cast hm_sum.symm)) := by
      rw [← hfcard _ (Finset.mem_univ _)]
      exact Finset.card_pos.mpr ⟨i.cast hm_sum.symm, by simp⟩
    have hn_ne : n (f (i.cast hm_sum.symm)) ≠ 0 := by
      intro h0; simp [m, h0] at hpos
    apply hsupp
    rw [hn]
    exact div_ne_zero (Nat.cast_ne_zero.mpr hn_ne) hQne
  · intro a
    have hrew : (∑ i : Fin (c * Q * k), if a ∈ f (i.cast hm_sum.symm) then 1 else 0) =
        ∑ i : Fin (∑ J : Finset A, m J), if a ∈ f i then 1 else 0 := by
      refine Equiv.sum_comp (finCongr hm_sum.symm) (fun i => if a ∈ f i then 1 else 0)
    rw [hrew]
    have hgroup : (∑ i : Fin (∑ J : Finset A, m J), if a ∈ f i then 1 else 0) =
        ∑ J : Finset A, if a ∈ J then m J else 0 := by
      calc (∑ i : Fin (∑ J : Finset A, m J), if a ∈ f i then 1 else 0)
          = ∑ i : Fin (∑ J : Finset A, m J),
              ∑ J : Finset A, if f i = J ∧ a ∈ J then 1 else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases ha : a ∈ f i
            · simp only [ha, ↓reduceIte]
              rw [← Finset.card_filter]
              have hsing : (Finset.univ.filter fun J : Finset A => f i = J ∧ a ∈ J) = {f i} := by
                ext J
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, h.symm ▸ ha⟩⟩
              rw [hsing, Finset.card_singleton]
            · have h0 : ∀ J : Finset A, ¬ (f i = J ∧ a ∈ J) := fun J ⟨h1, h2⟩ => ha (h1 ▸ h2)
              simp [ha, h0]
        _ = ∑ J : Finset A, ∑ i : Fin (∑ J : Finset A, m J),
              if f i = J ∧ a ∈ J then 1 else 0 := Finset.sum_comm
        _ = ∑ J : Finset A, if a ∈ J then m J else 0 := by
            refine Finset.sum_congr rfl fun J _ => ?_
            by_cases ha : a ∈ J
            · simp only [ha, and_true, ↓reduceIte, ← Finset.card_filter]
              exact hfcard J (Finset.mem_univ J)
            · simp [ha]
    rw [hgroup]
    calc (∑ J : Finset A, if a ∈ J then c * n J else 0)
        = c * ∑ J : Finset A, if a ∈ J then n J else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => by split_ifs <;> simp
      _ ≤ c * (Q * w a) := Nat.mul_le_mul_left c (hcap_nat a)
      _ = c * Q * w a := by ring

end Homogenization

/-! ## Section 3: Robbins's Strong Orientation & 2-Dijoin Packing -/

section RobbinsStrongOrientation

/-- Reorient selected arcs of `D` (`ori a = true` reverses arc `a`). -/
def reorient {V A : Type*} (D : MultiDigraph V A) (ori : A → Bool) : MultiDigraph V A where
  src a := if ori a then D.tgt a else D.src a
  tgt a := if ori a then D.src a else D.tgt a
  loopless a := by
    cases h : ori a <;> simp [D.loopless a, (D.loopless a).symm]

/-- A reorientation `ori` is strong if every nonempty proper subset has an outgoing arc. -/
def IsStrongReorientation {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (D : MultiDigraph V A) (ori : A → Bool) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → (outArcs (reorient D ori) U).Nonempty

/-- Undirected cut `δ(U) = δ⁺(U) ∪ δ⁻(U)` crossing between `U` and `Uᶜ`. -/
def undirCut {V A : Type*} [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (U : Finset V) : Finset A :=
  outArcs D U ∪ inArcs D U

/-- A multigraph is 2-edge-connected (bridgeless and connected) if every nonempty proper cut
has at least 2 edges. -/
def TwoEdgeConnected {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) : Prop :=
  ∀ U : Finset V, U.Nonempty → U ≠ Finset.univ → 2 ≤ (undirCut D U).card

/-- Arcs incident to a vertex `v`. -/
def incidentArcs {V A : Type*} [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (v : V) : Finset A :=
  undirCut D {v}

/-- The opposite endpoint of arc `a` relative to vertex `v`. -/
def otherEnd {V A : Type*} [DecidableEq V] (D : MultiDigraph V A) (a : A) (v : V) : V :=
  if D.src a = v then D.tgt a else D.src a

lemma mem_incidentArcs {V A : Type*} [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} {v : V} {a : A} :
    a ∈ incidentArcs D v ↔ D.src a = v ∨ D.tgt a = v := by
  simp [incidentArcs, undirCut, outArcs_singleton, inArcs_singleton]

lemma otherEnd_ne {V A : Type*} [DecidableEq V]
    {D : MultiDigraph V A} {v : V} {a : A} :
    otherEnd D a v ≠ v := by
  dsimp [otherEnd]
  split_ifs with hs
  · exact fun ht => D.loopless a (hs.trans ht.symm)
  · exact hs

lemma otherEnd_mem_incident {V A : Type*} [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} {v : V} {a : A} :
    a ∈ incidentArcs D (otherEnd D a v) := by
  rw [mem_incidentArcs]
  dsimp [otherEnd]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma endpoints_of_incident {V A : Type*} [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} {v : V} {a : A} (ha : a ∈ incidentArcs D v) :
    (D.src a = v ∧ D.tgt a = otherEnd D a v) ∨
    (D.src a = otherEnd D a v ∧ D.tgt a = v) := by
  rw [mem_incidentArcs] at ha
  dsimp [otherEnd]
  split_ifs with hs
  · exact Or.inl ⟨hs, rfl⟩
  · exact Or.inr ⟨rfl, ha.resolve_left hs⟩

/-- **Robbins 4-Line Bridge:** Any strong reorientation of `D` splits `A` into 2 disjoint
dijoins (`A_keep` and `A_rev`). -/
theorem strongOrientation_implies_two_dijoins {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} {ori : A → Bool} (hstrong : IsStrongReorientation D ori) :
    HasDijoinPacking D (fun _ => 1) 2 := by
  let J₀ : Finset A := Finset.univ.filter fun a => ori a = false
  let J₁ : Finset A := Finset.univ.filter fun a => ori a = true
  have hJ₀ : IsDijoin D J₀ := by
    intro U hU
    rcases hstrong U hU.1 hU.2.1 with ⟨a, ha⟩
    rw [mem_outArcs] at ha
    cases hori : ori a
    · simp only [reorient, hori, Bool.false_eq_true, ↓reduceIte] at ha
      exact ⟨a, Finset.mem_inter.mpr ⟨by simp [J₀, hori], mem_outArcs.mpr ha⟩⟩
    · exfalso
      simp only [reorient, hori, ↓reduceIte] at ha
      have hin : a ∈ inArcs D U := mem_inArcs.mpr ⟨ha.2, ha.1⟩
      rw [hU.2.2] at hin
      exact Finset.notMem_empty a hin
  have hJ₁ : IsDijoin D J₁ := by
    intro U hU
    have hUc_ne : Uᶜ.Nonempty := by
      rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨v, hv⟩
      exact ⟨v, Finset.mem_compl.mpr hv⟩
    have hUc_prop : Uᶜ ≠ Finset.univ := fun h => by
      rcases hU.1 with ⟨v, hv⟩
      exact (Finset.mem_compl.mp (h ▸ Finset.mem_univ v)) hv
    rcases hstrong Uᶜ hUc_ne hUc_prop with ⟨a, ha⟩
    rw [mem_outArcs, Finset.mem_compl, Finset.mem_compl, not_not] at ha
    cases hori : ori a
    · exfalso
      simp only [reorient, hori, Bool.false_eq_true, ↓reduceIte] at ha
      have hin : a ∈ inArcs D U := mem_inArcs.mpr ha
      rw [hU.2.2] at hin
      exact Finset.notMem_empty a hin
    · simp only [reorient, hori, ↓reduceIte] at ha
      exact ⟨a, Finset.mem_inter.mpr ⟨by simp [J₁, hori], mem_outArcs.mpr ⟨ha.2, ha.1⟩⟩⟩
  refine ⟨fun i => if i.1 = 0 then J₀ else J₁, fun i => ?_, fun a => ?_⟩
  · rcases i with ⟨_ | n, hn⟩
    · simpa using hJ₀
    · simpa using hJ₁
  · rw [Fin.sum_univ_two]
    cases hori : ori a <;> simp [J₀, J₁, hori]

/-- Any finite loopless multigraph with `|V| ≥ 2` and minimum undirected degree `≥ 2` contains a
simple undirected cycle of length `L ≥ 2`. -/
lemma exists_simple_cycle_of_min_deg_two {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : MultiDigraph V A) (hV : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ (incidentArcs D v).card) :
    ∃ (L : ℕ) (hL : 2 ≤ L) (c : Fin L → V) (e : Fin L → A),
      Function.Injective c ∧
      Function.Injective e ∧
      ∀ r : Fin L,
        let nxt : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        (D.src (e r) = c r ∧ D.tgt (e r) = c nxt) ∨
        (D.src (e r) = c nxt ∧ D.tgt (e r) = c r) := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let v₀ : V := Classical.arbitrary V
  have hstep_ne : ∀ (v : V) (e : A), ((incidentArcs D v).erase e).Nonempty := by
    intro v e
    refine Finset.card_pos.mp ?_
    have h1 : 2 ≤ (incidentArcs D v).card := hdeg v
    have h2 : (incidentArcs D v).card - 1 ≤ ((incidentArcs D v).erase e).card :=
      Finset.pred_card_le_card_erase
    omega
  have he₀_ne : (incidentArcs D v₀).Nonempty := Finset.card_pos.mp (by have := hdeg v₀; omega)
  let walk : ℕ → V × A := Nat.rec
    (v₀, he₀_ne.choose)
    (fun _ p =>
      let v' := otherEnd D p.2 p.1
      (v', (hstep_ne v' p.2).choose))
  let vs : ℕ → V := fun t => (walk t).1
  let es : ℕ → A := fun t => (walk t).2
  have hwalk_inc : ∀ t, es t ∈ incidentArcs D (vs t) := by
    intro t
    induction t with
    | zero => exact he₀_ne.choose_spec
    | succ t _ =>
      exact Finset.mem_of_mem_erase (hstep_ne (otherEnd D (es t) (vs t)) (es t)).choose_spec
  have hwalk_next : ∀ t, vs (t + 1) = otherEnd D (es t) (vs t) := fun _ => rfl
  have hwalk_ne_arc : ∀ t, es (t + 1) ≠ es t := fun t =>
    (Finset.mem_erase.mp (hstep_ne (otherEnd D (es t) (vs t)) (es t)).choose_spec).1
  have hwalk_ne_v : ∀ t, vs (t + 1) ≠ vs t := fun _ =>
    otherEnd_ne
  have hex_repeat : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, vs i = vs (i + d) := by
    have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
      simp
    rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => vs i.1) hcard
      with ⟨i, j, hij, hEq⟩
    have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, i.1, by simpa [Nat.add_sub_cancel' hlt.le] using hEq⟩
    · exact ⟨i.1 - j.1, by omega, j.1, by simpa [Nat.add_sub_cancel' hgt.le] using hEq.symm⟩
  let L : ℕ := Nat.find hex_repeat
  have hL_spec : 1 ≤ L ∧ ∃ i : ℕ, vs i = vs (i + L) := Nat.find_spec hex_repeat
  have hL_min : ∀ d < L, ¬ (1 ≤ d ∧ ∃ i : ℕ, vs i = vs (i + d)) := fun d hd =>
    Nat.find_min hex_repeat hd
  rcases hL_spec.2 with ⟨i₀, hi₀⟩
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    rw [hL1] at hi₀
    exact hwalk_ne_v i₀ hi₀.symm
  let c : Fin L → V := fun r => vs (i₀ + r.1)
  let e : Fin L → A := fun r => es (i₀ + r.1)
  have hc_inj : Function.Injective c := by
    intro r₁ r₂ hEq
    by_contra hne
    have hne' : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · refine hL_min (r₂.1 - r₁.1) (by omega) ⟨by omega, i₀ + r₁.1, ?_⟩
      have hidx : i₀ + r₁.1 + (r₂.1 - r₁.1) = i₀ + r₂.1 := by omega
      rw [hidx]
      exact hEq
    · refine hL_min (r₁.1 - r₂.1) (by omega) ⟨by omega, i₀ + r₂.1, ?_⟩
      have hidx : i₀ + r₂.1 + (r₁.1 - r₂.1) = i₀ + r₁.1 := by omega
      rw [hidx]
      exact hEq.symm
  have hends_raw : ∀ r : Fin L,
      (D.src (e r) = vs (i₀ + r.1) ∧ D.tgt (e r) = vs (i₀ + r.1 + 1)) ∨
      (D.src (e r) = vs (i₀ + r.1 + 1) ∧ D.tgt (e r) = vs (i₀ + r.1)) := by
    intro r
    simpa [e, hwalk_next] using endpoints_of_incident (hwalk_inc (i₀ + r.1))
  have he_inj : Function.Injective e := by
    have hlt_ne : ∀ r₁ r₂ : Fin L, r₁.1 < r₂.1 → e r₁ ≠ e r₂ := by
      intro r₁ r₂ hlt hEq
      have h1 := hends_raw r₁
      have h2 := hends_raw r₂
      rw [hEq] at h1
      have hne_v : vs (i₀ + r₁.1) ≠ vs (i₀ + r₂.1) := fun hv =>
        Nat.ne_of_lt hlt (congrArg Fin.val (hc_inj hv))
      have hsucc : vs (i₀ + r₁.1 + 1) = vs (i₀ + r₂.1) := by
        rcases h1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases h2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
        · exact (hne_v (hs1.symm.trans hs2)).elim
        · exact ht1.symm.trans ht2
        · exact hs1.symm.trans hs2
        · exact (hne_v (ht1.symm.trans ht2)).elim
      have hr1_lt : r₁.1 + 1 < L := by omega
      have hidx_eq : (⟨r₁.1 + 1, hr1_lt⟩ : Fin L) = r₂ := by
        apply hc_inj
        simpa [c, Nat.add_assoc] using hsucc
      have hr2_eq : r₂.1 = r₁.1 + 1 := (congrArg Fin.val hidx_eq).symm
      have : es (i₀ + r₁.1 + 1) = es (i₀ + r₁.1) := by
        have hstep : i₀ + r₂.1 = i₀ + r₁.1 + 1 := by omega
        simpa [e, hstep] using hEq.symm
      exact hwalk_ne_arc (i₀ + r₁.1) this
    intro r₁ r₂ hEq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hlt_ne r₁ r₂ hlt hEq
    · exact hlt_ne r₂ r₁ hgt hEq.symm
  refine ⟨L, hL2, c, e, hc_inj, he_inj, fun r => ?_⟩
  have hnext_eq : c ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = vs (i₀ + r.1 + 1) := by
    by_cases hlt : r.1 + 1 < L
    · simp [c, Nat.mod_eq_of_lt hlt, Nat.add_assoc]
    · have heqL : r.1 + 1 = L := by omega
      simp [c, heqL, Nat.add_assoc, hi₀]
  dsimp only
  rw [hnext_eq]
  exact hends_raw r

/-- Contract an arbitrary vertex set `S` into a single vertex `none`, deleting arcs with both
endpoints in `S`. -/
def contractSet {V A : Type*} [DecidableEq V] (D : MultiDigraph V A) (S : Finset V) :
    MultiDigraph (Option {v : V // v ∉ S}) {a : A // ¬ (D.src a ∈ S ∧ D.tgt a ∈ S)} where
  src a := if h : D.src a.1 ∈ S then none else some ⟨D.src a.1, h⟩
  tgt a := if h : D.tgt a.1 ∈ S then none else some ⟨D.tgt a.1, h⟩
  loopless a h := by
    by_cases hs : D.src a.1 ∈ S <;> by_cases ht : D.tgt a.1 ∈ S
    · exact a.2 ⟨hs, ht⟩
    · simp [hs, ht] at h
    · simp [hs, ht] at h
    · simp only [hs, ht, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
      exact D.loopless a.1 h

/-- **Robbins's Strong Orientation Theorem (1939) — Unconditional Self-Contained Proof:**
Every finite 2-edge-connected directed multigraph admits a strong reorientation. -/
theorem robbins_strong_orientation :
    ∀ (n : ℕ) {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
      (D : MultiDigraph V A), Fintype.card V = n → TwoEdgeConnected D →
      ∃ ori : A → Bool, IsStrongReorientation D ori := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V A _ _ _ _ D hcard h2ec
    classical
    by_cases hsmall : n ≤ 1
    · refine ⟨fun _ => false, fun U hne hprop => ?_⟩
      exfalso
      rcases hne with ⟨v, hv⟩
      rcases exists_not_mem_of_ne_univ hprop with ⟨w, hw⟩
      have hne_vw : v ≠ w := fun h => hw (h ▸ hv)
      have h2 : 2 ≤ Fintype.card V := by
        calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hne_vw).symm
          _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card V := Finset.card_univ
      omega
    · have hV2 : 2 ≤ Fintype.card V := by omega
      have hdeg : ∀ v : V, 2 ≤ (incidentArcs D v).card := by
        intro v
        refine h2ec {v} (Finset.singleton_nonempty v) ?_
        intro hEq
        have h1 : Fintype.card V = 1 := by
          rw [← Finset.card_univ, ← hEq, Finset.card_singleton]
        omega
      rcases exists_simple_cycle_of_min_deg_two D hV2 hdeg with
        ⟨L, hL, c, e, hc_inj, he_inj, hends⟩
      let S : Finset V := Finset.univ.image c
      have hS_card : S.card = L := by
        rw [Finset.card_image_of_injective _ hc_inj, Finset.card_fin]
      have hS_ne : S.Nonempty := ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
      let D' := contractSet D S
      have hcard' : Fintype.card (Option {v : V // v ∉ S}) < n := by
        have hsub : Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe]
        rw [Fintype.card_option, hsub, hS_card, hcard]
        have hle : L ≤ n := by
          rw [← hcard, ← hS_card]
          exact Finset.card_le_univ S
        omega
      have h2ec' : TwoEdgeConnected D' := by
        intro X hXne hXprop
        let U : Finset V :=
          Finset.univ.filter fun v => if h : v ∈ S then none ∈ X else some ⟨v, h⟩ ∈ X
        have hUne : U.Nonempty := by
          rcases hXne with ⟨x, hx⟩
          rcases x with _ | ⟨v, hv⟩
          · rcases hS_ne with ⟨v, hv⟩
            exact ⟨v, by simp [U, hv, hx]⟩
          · exact ⟨v, by simp [U, hv, hx]⟩
        have hUprop : U ≠ Finset.univ := by
          intro hEq
          apply hXprop
          rw [Finset.eq_univ_iff_forall]
          intro x
          rcases x with _ | ⟨v, hv⟩
          · rcases hS_ne with ⟨v, hv⟩
            have := hEq ▸ Finset.mem_univ v
            simpa [U, hv] using this
          · have := hEq ▸ Finset.mem_univ v
            simpa [U, hv] using this
        have hcut_eq : (undirCut D' X).map ⟨Subtype.val, Subtype.val_injective⟩ = undirCut D U := by
          ext a
          simp only [undirCut, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_union,
            mem_outArcs, mem_inArcs]
          constructor
          · rintro ⟨⟨a', hna⟩, h | h, rfl⟩
            · left
              refine ⟨?_, ?_⟩
              · by_cases hs : D.src a' ∈ S <;> simpa [D', contractSet, U, hs] using h.1
              · by_cases ht : D.tgt a' ∈ S <;> simpa [D', contractSet, U, ht] using h.2
            · right
              refine ⟨?_, ?_⟩
              · by_cases hs : D.src a' ∈ S <;> simpa [D', contractSet, U, hs] using h.1
              · by_cases ht : D.tgt a' ∈ S <;> simpa [D', contractSet, U, ht] using h.2
          · intro h
            have hna : ¬ (D.src a ∈ S ∧ D.tgt a ∈ S) := by
              rintro ⟨hs, ht⟩
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, hs, ht, ↓reduceDIte] at h
              tauto
            refine ⟨⟨a, hna⟩, ?_, rfl⟩
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              refine ⟨?_, ?_⟩
              · by_cases hs : D.src a ∈ S <;> simpa [D', contractSet, U, hs] using h1
              · by_cases ht : D.tgt a ∈ S <;> simpa [D', contractSet, U, ht] using h2
            · right
              refine ⟨?_, ?_⟩
              · by_cases hs : D.src a ∈ S <;> simpa [D', contractSet, U, hs] using h1
              · by_cases ht : D.tgt a ∈ S <;> simpa [D', contractSet, U, ht] using h2
        have hcard_cut : (undirCut D' X).card = (undirCut D U).card := by
          rw [← hcut_eq, Finset.card_map]
        rw [hcard_cut]
        exact h2ec U hUne hUprop
      rcases ih _ hcard' D' rfl h2ec' with ⟨ori', hori'⟩
      let ori : A → Bool := fun a =>
        if h : ¬ (D.src a ∈ S ∧ D.tgt a ∈ S) then ori' ⟨a, h⟩
        else if hC : ∃ r : Fin L, e r = a then decide (D.src a ≠ c hC.choose)
        else false
      refine ⟨ori, fun U hUne hUprop => ?_⟩
      by_cases hsplit : (∃ r₁ : Fin L, c r₁ ∈ U) ∧ (∃ r₂ : Fin L, c r₂ ∉ U)
      · rcases hsplit with ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩
        have hex_step : ∃ r : Fin L,
            c r ∈ U ∧ c ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∉ U := by
          by_contra hall
          have hstep : ∀ r : Fin L,
              c r ∈ U → c ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ U := by
            intro r hr
            by_contra hnot
            exact hall ⟨r, hr, hnot⟩
          have hwalkU : ∀ t : ℕ, c ⟨(r₁.1 + t) % L, Nat.mod_lt _ (by omega)⟩ ∈ U := by
            intro t
            induction t with
            | zero =>
              have hmod : (r₁.1 + 0) % L = r₁.1 := by simpa using Nat.mod_eq_of_lt r₁.2
              convert hr₁ using 2
              exact Fin.ext hmod
            | succ t iht =>
              have hmod : ((r₁.1 + t) % L + 1) % L = (r₁.1 + (t + 1)) % L := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
              have hnext := hstep ⟨(r₁.1 + t) % L, Nat.mod_lt _ (by omega)⟩ iht
              convert hnext using 2
              exact Fin.ext hmod.symm
          have hreach := hwalkU (r₂.1 + L - r₁.1)
          have hmod2 : (r₁.1 + (r₂.1 + L - r₁.1)) % L = r₂.1 := by
            have hsum : r₁.1 + (r₂.1 + L - r₁.1) = r₂.1 + L := by omega
            rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt r₂.2]
          have : c r₂ ∈ U := by
            convert hreach using 2
            exact Fin.ext hmod2.symm
          exact hr₂ this
        rcases hex_step with ⟨r, hru, hrnxt⟩
        let nxt : Fin L := ⟨(r.1 + 1) % L, Nat.mod_lt _ (by omega)⟩
        have hr_ne_nxt : c r ≠ c nxt := fun h => hrnxt (h ▸ hru)
        have hsrcS : D.src (e r) ∈ S := by
          rcases hends r with ⟨hs, _⟩ | ⟨hs, _⟩
          · exact hs.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ r)
          · exact hs.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ nxt)
        have htgtS : D.tgt (e r) ∈ S := by
          rcases hends r with ⟨_, ht⟩ | ⟨_, ht⟩
          · exact ht.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ nxt)
          · exact ht.symm ▸ Finset.mem_image_of_mem c (Finset.mem_univ r)
        have hna : ¬ ¬ (D.src (e r) ∈ S ∧ D.tgt (e r) ∈ S) := not_not.mpr ⟨hsrcS, htgtS⟩
        have hC : ∃ r' : Fin L, e r' = e r := ⟨r, rfl⟩
        have hch : hC.choose = r := he_inj hC.choose_spec
        have hori_er : ori (e r) = decide (D.src (e r) ≠ c r) := by
          simp only [ori, hna, ↓reduceDIte, hC, hch]
        refine ⟨e r, mem_outArcs.mpr ?_⟩
        rcases hends r with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · have hori_f : ori (e r) = false := by rw [hori_er, decide_eq_false_iff_not]; exact not_not.mpr hs
          simp [reorient, hori_f, hs, ht, hru, hrnxt]
        · have hori_t : ori (e r) = true := by
            rw [hori_er, decide_eq_true_iff]
            exact fun h => hr_ne_nxt (h.symm.trans hs)
          simp [reorient, hori_t, hs, ht, hru, hrnxt]
      · -- `S` is not split by `U`: either `S ⊆ U` or `S ∩ U = ∅`.
        have hS_const : (∀ v ∈ S, v ∈ U) ∨ (∀ v ∈ S, v ∉ U) := by
          by_cases h1 : ∃ r₁ : Fin L, c r₁ ∈ U
          · left
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
            by_contra hnot
            exact hsplit ⟨h1, ⟨r, hnot⟩⟩
          · right
            intro v hv hvU
            rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
            exact h1 ⟨r, hvU⟩
        let inS : Prop := ∀ v ∈ S, v ∈ U
        let X : Finset (Option {v : V // v ∉ S}) :=
          Finset.univ.filter fun x => match x with | none => inS | some v => v.1 ∈ U
        have hXne : X.Nonempty := by
          rcases hUne with ⟨v, hv⟩
          by_cases hvS : v ∈ S
          · have hinS : inS := by
              rcases hS_const with h | h
              · exact h
              · exact (h v hvS hv).elim
            exact ⟨(none : Option {u : V // u ∉ S}), by simp [X, hinS]⟩
          · exact ⟨(some ⟨v, hvS⟩ : Option {u : V // u ∉ S}), by simp [X, hv]⟩
        have hXprop : X ≠ Finset.univ := by
          intro hEq
          rcases exists_not_mem_of_ne_univ hUprop with ⟨v, hv⟩
          by_cases hvS : v ∈ S
          · have : (none : Option {u : V // u ∉ S}) ∈ X := hEq ▸ Finset.mem_univ none
            exact hv ((by simpa [X] using this : inS) v hvS)
          · have : (some ⟨v, hvS⟩ : Option {u : V // u ∉ S}) ∈ X :=
              hEq ▸ Finset.mem_univ (some ⟨v, hvS⟩ : Option {u : V // u ∉ S})
            exact hv (by simpa [X] using this)
        rcases hori' X hXne hXprop with ⟨a', ha'⟩
        rw [mem_outArcs] at ha'
        have hori_eq : ori a'.1 = ori' a' := by simp [ori, a'.2]
        have hmem_v : ∀ v : V,
            (if h : v ∈ S then (none : Option {u : V // u ∉ S}) else some ⟨v, h⟩) ∈ X ↔
              v ∈ U := by
          intro v
          by_cases hvS : v ∈ S
          · simp only [hvS, ↓reduceDIte, X, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; exact h v hvS
            · intro hvU
              rcases hS_const with h | h
              · exact h
              · exact (h v hvS hvU).elim
          · simp [hvS, X]
        refine ⟨a'.1, mem_outArcs.mpr ?_⟩
        cases hbo : ori' a'
        · simp only [reorient, hbo, Bool.false_eq_true, ↓reduceIte, D', contractSet] at ha'
          simp only [reorient, hori_eq, hbo, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(hmem_v (D.src a'.1)).mp ha'.1, fun h => ha'.2 ((hmem_v (D.tgt a'.1)).mpr h)⟩
        · simp only [reorient, hbo, ↓reduceIte, D', contractSet] at ha'
          simp only [reorient, hori_eq, hbo, ↓reduceIte]
          exact ⟨(hmem_v (D.tgt a'.1)).mp ha'.1, fun h => ha'.2 ((hmem_v (D.src a'.1)).mpr h)⟩

/-- Any unweighted digraph with `τ_dc(D) ≥ 2` is 2-edge-connected. -/
theorem twoEdgeConnected_of_tauDC_ge_two {V A : Type*}
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    {D : MultiDigraph V A} (htau : 2 ≤ tauDC D (fun _ => 1)) :
    TwoEdgeConnected D := by
  intro U hne hprop
  by_contra hlt
  have hle1 : (undirCut D U).card ≤ 1 := by omega
  have hdisj : Disjoint (outArcs D U) (inArcs D U) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    exact (mem_outArcs.mp ha1).2 (mem_inArcs.mp ha2).2
  have hsum : (outArcs D U).card + (inArcs D U).card ≤ 1 := by
    rwa [undirCut, Finset.card_union_of_disjoint hdisj] at hle1
  by_cases hin : (inArcs D U).card = 0
  · have hU : IsDicutShore D U := ⟨hne, hprop, Finset.card_eq_zero.mp hin⟩
    have h2 : 2 ≤ cutCap D (fun _ => 1) U := le_trans htau (tauDC_le hU)
    dsimp only [cutCap, dicut] at h2
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  · have hout : (outArcs D U).card = 0 := by omega
    have hUc_ne : Uᶜ.Nonempty := by
      rcases exists_not_mem_of_ne_univ hprop with ⟨v, hv⟩
      exact ⟨v, Finset.mem_compl.mpr hv⟩
    have hUc_prop : Uᶜ ≠ Finset.univ := fun h => by
      rcases hne with ⟨v, hv⟩
      exact (Finset.mem_compl.mp (h ▸ Finset.mem_univ v)) hv
    have hUc : IsDicutShore D Uᶜ := by
      refine ⟨hUc_ne, hUc_prop, ?_⟩
      rw [inArcs_eq_outArcs_compl, compl_compl]
      exact Finset.card_eq_zero.mp hout
    have h2 : 2 ≤ cutCap D (fun _ => 1) Uᶜ := le_trans htau (tauDC_le hUc)
    simp only [cutCap, Finset.sum_const, smul_eq_mul, mul_one, ← inArcs_eq_outArcs_compl] at h2
    omega


end RobbinsStrongOrientation

/-! ## Section 4: Integral Flow Rounding, Reversal Duality, Modular Peeling, & Gupta's Theorem -/

section DivLinear

variable {V A : Type*} [DecidableEq V] [Fintype A]

/-- Additivity of divergence `div D (f + g) v = div D f v + div D g v`. -/
lemma div_add {G : Type*} [AddCommGroup G] (D : MultiDigraph V A) (f g : A → G) (v : V) :
    div D (fun a => f a + g a) v = div D f v + div D g v := by
  simp only [div, Finset.sum_add_distrib]
  abel

/-- Negation of divergence `div D (-f) v = - div D f v`. -/
lemma div_neg {G : Type*} [AddCommGroup G] (D : MultiDigraph V A) (f : A → G) (v : V) :
    div D (fun a => -f a) v = -div D f v := by
  simp only [div, Finset.sum_neg_distrib]
  abel

/-- Scalar multiplication of divergence on `ℚ`. -/
lemma div_smul_rat (D : MultiDigraph V A) (c : ℚ) (f : A → ℚ) (v : V) :
    div D (fun a => c * f a) v = c * div D f v := by
  simp only [div, ← Finset.mul_sum, mul_sub]

/-- Divergence of a single-arc impulse flow `a ↦ if a = a₀ then val else 0`. -/
lemma div_single [DecidableEq A] {G : Type*} [AddCommGroup G] (D : MultiDigraph V A)
    (a₀ : A) (val : G) (v : V) :
    div D (fun a => if a = a₀ then val else 0) v =
      (if D.src a₀ = v then val else 0) - (if D.tgt a₀ = v then val else 0) := by
  simp only [div, outArcs_singleton, inArcs_singleton]
  congr 1
  · by_cases hs : D.src a₀ = v
    · have hmem : a₀ ∈ Finset.univ.filter (fun a => D.src a = v) := by simp [hs]
      simp [Finset.sum_ite_eq', hmem, hs]
    · have hmem : a₀ ∉ Finset.univ.filter (fun a => D.src a = v) := by simp [hs]
      simp [Finset.sum_ite_eq', hmem, hs]
  · by_cases ht : D.tgt a₀ = v
    · have hmem : a₀ ∈ Finset.univ.filter (fun a => D.tgt a = v) := by simp [ht]
      simp [Finset.sum_ite_eq', hmem, ht]
    · have hmem : a₀ ∉ Finset.univ.filter (fun a => D.tgt a = v) := by simp [ht]
      simp [Finset.sum_ite_eq', hmem, ht]

/-- Divergence of a finite sum of flows. -/
lemma div_sum {ι G : Type*} [AddCommGroup G] (D : MultiDigraph V A)
    (s : Finset ι) (f : ι → A → G) (v : V) :
    div D (fun a => ∑ i ∈ s, f i a) v = ∑ i ∈ s, div D (f i) v := by
  simp only [div, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := outArcs D {v}), Finset.sum_comm (s := inArcs D {v})]

/-- Set of non-integral (fractional) arcs of a rational flow `x : A → ℚ`. -/
noncomputable def fracArcs (x : A → ℚ) : Finset A :=
  by classical exact Finset.univ.filter fun a => ¬ ∃ z : ℤ, x a = z

lemma mem_fracArcs {x : A → ℚ} {a : A} :
    a ∈ fracArcs x ↔ ¬ ∃ z : ℤ, x a = z := by
  classical
  simp [fracArcs]

lemma floor_lt_of_mem_fracArcs {x : A → ℚ} {a : A} (ha : a ∈ fracArcs x) :
    (⌊x a⌋ : ℚ) < x a := by
  refine lt_of_le_of_ne (Int.floor_le (x a)) ?_
  intro hEq
  exact (mem_fracArcs.mp ha) ⟨⌊x a⌋, hEq.symm⟩

lemma lt_ceil_of_mem_fracArcs {x : A → ℚ} {a : A} (ha : a ∈ fracArcs x) :
    x a < (⌈x a⌉ : ℚ) := by
  refine lt_of_le_of_ne (Int.le_ceil (x a)) ?_
  intro hEq
  exact (mem_fracArcs.mp ha) ⟨⌈x a⌉, hEq⟩

/-- Telescoping perturbation along a trail of distinct fractional arcs: strictly reduces the
number of fractional arcs while changing divergence only at the trail endpoints `w 0` and `w k`. -/
lemma perturb_fractional_trail [DecidableEq A] (D : MultiDigraph V A) (l u : A → ℤ) (x : A → ℚ)
    (hx : ∀ a, (l a : ℚ) ≤ x a ∧ x a ≤ (u a : ℚ))
    {k : ℕ} (hk : 1 ≤ k) (w : Fin (k + 1) → V) (ae : Fin k → A)
    (hae_inj : Function.Injective ae)
    (hae_frac : ∀ i : Fin k, ae i ∈ fracArcs x)
    (hae_ends : ∀ i : Fin k,
      (D.src (ae i) = w i.castSucc ∧ D.tgt (ae i) = w i.succ) ∨
      (D.src (ae i) = w i.succ ∧ D.tgt (ae i) = w i.castSucc)) :
    ∃ (ε : ℚ) (x' : A → ℚ),
      0 < ε ∧
      (∀ i : Fin k,
        let sgn : ℚ := if D.src (ae i) = w i.castSucc then 1 else -1
        x' (ae i) = x (ae i) + sgn * ε ∧
        (⌊x (ae i)⌋ : ℚ) ≤ x' (ae i) ∧ x' (ae i) ≤ (⌈x (ae i)⌉ : ℚ)) ∧
      (∀ a : A, (∀ i : Fin k, ae i ≠ a) → x' a = x a) ∧
      (∀ a : A, (l a : ℚ) ≤ x' a ∧ x' a ≤ (u a : ℚ)) ∧
      (∀ v : V, div D x' v = div D x v + (if w 0 = v then ε else 0) -
        (if w (Fin.last k) = v then ε else 0)) ∧
      (fracArcs x').card < (fracArcs x).card := by
  classical
  let sgn : Fin k → ℚ := fun i => if D.src (ae i) = w i.castSucc then 1 else -1
  let δ : Fin k → ℚ := fun i =>
    if D.src (ae i) = w i.castSucc then (⌈x (ae i)⌉ : ℚ) - x (ae i)
    else x (ae i) - (⌊x (ae i)⌋ : ℚ)
  have hδ_pos : ∀ i : Fin k, 0 < δ i := by
    intro i
    dsimp only [δ]
    split_ifs
    · linarith [lt_ceil_of_mem_fracArcs (hae_frac i)]
    · linarith [floor_lt_of_mem_fracArcs (hae_frac i)]
  have hS_ne : (Finset.univ.image δ).Nonempty :=
    ⟨δ ⟨0, hk⟩, Finset.mem_image_of_mem δ (Finset.mem_univ _)⟩
  let ε : ℚ := (Finset.univ.image δ).min' hS_ne
  have hε_mem : ε ∈ Finset.univ.image δ := Finset.min'_mem _ hS_ne
  rcases Finset.mem_image.mp hε_mem with ⟨i₀, _, hi₀⟩
  have hε_pos : 0 < ε := hi₀ ▸ hδ_pos i₀
  have hε_le : ∀ i : Fin k, ε ≤ δ i := fun i =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem δ (Finset.mem_univ i))
  let Δ : A → ℚ := fun a => ∑ i : Fin k, if a = ae i then sgn i * ε else 0
  let x' : A → ℚ := fun a => x a + Δ a
  have hΔ_on : ∀ i : Fin k, Δ (ae i) = sgn i * ε := by
    intro i
    dsimp only [Δ]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : ae i ≠ ae j := fun h => hji (hae_inj h).symm
      simp [this]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hΔ_off : ∀ a : A, (∀ i : Fin k, ae i ≠ a) → Δ a = 0 := by
    intro a ha
    dsimp only [Δ]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [(ha i).symm]
  have hx'_on : ∀ i : Fin k,
      x' (ae i) = x (ae i) + sgn i * ε ∧
      (⌊x (ae i)⌋ : ℚ) ≤ x' (ae i) ∧ x' (ae i) ≤ (⌈x (ae i)⌉ : ℚ) := by
    intro i
    have heq : x' (ae i) = x (ae i) + sgn i * ε := by simp [x', hΔ_on i]
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]
      dsimp only [sgn]
      have hle := hε_le i
      dsimp only [δ] at hle
      split_ifs at hle ⊢
      · linarith [Int.floor_le (x (ae i))]
      · linarith
    · rw [heq]
      dsimp only [sgn]
      have hle := hε_le i
      dsimp only [δ] at hle
      split_ifs at hle ⊢
      · linarith
      · linarith [Int.le_ceil (x (ae i))]
  have hx'_bounds : ∀ a : A, (l a : ℚ) ≤ x' a ∧ x' a ≤ (u a : ℚ) := by
    intro a
    by_cases ha : ∃ i : Fin k, ae i = a
    · rcases ha with ⟨i, rfl⟩
      have ⟨_, hfl, hce⟩ := hx'_on i
      have hlf : (l (ae i) : ℚ) ≤ (⌊x (ae i)⌋ : ℚ) :=
        Int.cast_le.mpr (Int.le_floor.mpr (hx (ae i)).1)
      have hcu : (⌈x (ae i)⌉ : ℚ) ≤ (u (ae i) : ℚ) :=
        Int.cast_le.mpr (Int.ceil_le.mpr (hx (ae i)).2)
      exact ⟨le_trans hlf hfl, le_trans hce hcu⟩
    · have hoff : ∀ i : Fin k, ae i ≠ a := fun i h => ha ⟨i, h⟩
      have hEq : x' a = x a := by simp [x', hΔ_off a hoff]
      rw [hEq]
      exact hx a
  have hdiv' : ∀ v : V,
      div D x' v = div D x v + (if w 0 = v then ε else 0) -
        (if w (Fin.last k) = v then ε else 0) := by
    intro v
    have hdiv_step : ∀ i : Fin k,
        div D (fun a => if a = ae i then sgn i * ε else 0) v =
          (if w i.castSucc = v then ε else 0) - (if w i.succ = v then ε else 0) := by
      intro i
      rw [div_single]
      rcases hae_ends i with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have hsgn : sgn i = 1 := by simp [sgn, hs]
        simp [hsgn, hs, ht]
      · have hne : D.src (ae i) ≠ w i.castSucc := fun h =>
          D.loopless (ae i) (h.trans ht.symm)
        have hsgn : sgn i = -1 := by simp [sgn, hne]
        simp only [hsgn, neg_mul, one_mul, hs, ht]
        by_cases h1 : w i.succ = v <;> by_cases h2 : w i.castSucc = v <;> simp [h1, h2]
    have htele : ∑ i : Fin k,
        ((if w i.castSucc = v then ε else 0) - (if w i.succ = v then ε else 0)) =
        (if w 0 = v then ε else 0) - (if w (Fin.last k) = v then ε else 0) := by
      let g : Fin (k + 1) → ℚ := fun j => if w j = v then ε else 0
      change ∑ i : Fin k, (g i.castSucc - g i.succ) = g 0 - g (Fin.last k)
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin k, g i.castSucc + g (Fin.last k) = ∑ j : Fin (k + 1), g j :=
        (Fin.sum_univ_castSucc g).symm
      have h2 : g 0 + ∑ i : Fin k, g i.succ = ∑ j : Fin (k + 1), g j :=
        (Fin.sum_univ_succ g).symm
      linarith
    have hΔ_div : div D Δ v = (if w 0 = v then ε else 0) - (if w (Fin.last k) = v then ε else 0) := by
      rw [div_sum]
      calc ∑ i : Fin k, div D (fun a => if a = ae i then sgn i * ε else 0) v
          = ∑ i : Fin k, ((if w i.castSucc = v then ε else 0) - (if w i.succ = v then ε else 0)) :=
            Finset.sum_congr rfl fun i _ => hdiv_step i
        _ = (if w 0 = v then ε else 0) - (if w (Fin.last k) = v then ε else 0) := htele
    rw [div_add, hΔ_div]
    ring
  have hsub : fracArcs x' ⊆ fracArcs x := by
    intro a ha
    by_cases hmem : ∃ i : Fin k, ae i = a
    · rcases hmem with ⟨i, rfl⟩; exact hae_frac i
    · have hoff : ∀ i : Fin k, ae i ≠ a := fun i h => hmem ⟨i, h⟩
      have hEq : x' a = x a := by simp [x', hΔ_off a hoff]
      rw [mem_fracArcs] at ha ⊢
      rwa [← hEq]
  have hi₀_int : ae i₀ ∉ fracArcs x' := by
    rw [mem_fracArcs, not_not]
    have heq := (hx'_on i₀).1
    rw [heq, ← hi₀]
    dsimp only [sgn, δ]
    split_ifs
    · exact ⟨⌈x (ae i₀)⌉, by ring⟩
    · exact ⟨⌊x (ae i₀)⌋, by ring⟩
  have hssub : fracArcs x' ⊂ fracArcs x :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => hi₀_int (hEq ▸ hae_frac i₀)⟩
  exact ⟨ε, x', hε_pos, hx'_on, fun a ha => by simp [x', hΔ_off a ha], hx'_bounds, hdiv',
    Finset.card_lt_card hssub⟩

end DivLinear

section FlowRoundingAndPeeling

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **Self-Contained Integral Flow Rounding Engine:**
Any rational flow `x` satisfying integer arc bounds `l ≤ x ≤ u` and integer divergence box
bounds `L ≤ div D x ≤ U` rounds to an **integer** flow `f : A → ℤ` inside the exact same arc
and divergence boxes (zero black boxes). -/
theorem integral_flow_rounding_box (D : MultiDigraph V A) (l u : A → ℤ) (L U : V → ℤ) :
    ∀ (n : ℕ) (x : A → ℚ), (fracArcs x).card = n →
      (∀ a, (l a : ℚ) ≤ x a ∧ x a ≤ (u a : ℚ)) →
      (∀ v, (L v : ℚ) ≤ div D x v ∧ div D x v ≤ (U v : ℚ)) →
      ∃ f : A → ℤ,
        (∀ a, l a ≤ f a ∧ f a ≤ u a) ∧
        (∀ v, L v ≤ div D f v ∧ div D f v ≤ U v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hcard hx hdiv
    classical
    by_cases h0 : (fracArcs x).card = 0
    · have hint : ∀ a : A, ∃ z : ℤ, x a = z := by
        intro a
        by_contra hnot
        have : a ∈ fracArcs x := mem_fracArcs.mpr hnot
        exact Finset.notMem_empty a (Finset.card_eq_zero.mp h0 ▸ this)
      let f : A → ℤ := fun a => (hint a).choose
      have hf : ∀ a, (f a : ℚ) = x a := fun a => (hint a).choose_spec.symm
      have hdiv_cast : ∀ v, ((div D f v : ℤ) : ℚ) = div D x v := by
        intro v
        simp only [div]
        push_cast
        congr 1 <;> exact Finset.sum_congr rfl fun a _ => hf a
      refine ⟨f, fun a => ?_, fun v => ?_⟩
      · exact ⟨Int.cast_le.mp (hf a ▸ (hx a).1), Int.cast_le.mp (hf a ▸ (hx a).2)⟩
      · exact ⟨Int.cast_le.mp (hdiv_cast v ▸ (hdiv v).1),
               Int.cast_le.mp (hdiv_cast v ▸ (hdiv v).2)⟩
    · have hF_ne : (fracArcs x).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      -- Existence of a simple fractional trail of length `m` (bounded by `|V|`).
      let IsTrail : ℕ → Prop := fun m =>
        1 ≤ m ∧ ∃ (vs : Fin (m + 1) → V) (es : Fin m → A),
          Function.Injective vs ∧
          (∀ i : Fin m, es i ∈ fracArcs x) ∧
          (∀ i : Fin m,
            (D.src (es i) = vs i.castSucc ∧ D.tgt (es i) = vs i.succ) ∨
            (D.src (es i) = vs i.succ ∧ D.tgt (es i) = vs i.castSucc))
      have hT1 : IsTrail 1 := by
        rcases hF_ne with ⟨a₀, ha₀⟩
        let vs : Fin 2 → V := fun i => if i.1 = 0 then D.src a₀ else D.tgt a₀
        refine ⟨le_rfl, vs, fun _ => a₀, ?_, fun _ => ha₀, fun i => ?_⟩
        · intro i j hEq
          rcases i with ⟨_ | i', hi⟩ <;> rcases j with ⟨_ | j', hj⟩
          · rfl
          · exfalso; simp only [vs, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hEq
            exact D.loopless a₀ hEq
          · exfalso; simp only [vs, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hEq
            exact D.loopless a₀ hEq.symm
          · exact Fin.ext (by dsimp; omega)
        · have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          exact Or.inl ⟨by simp [vs], by simp [vs]⟩
      have hTbdd : ∀ m, IsTrail m → m ≤ Fintype.card V := by
        rintro m ⟨_, vs, _, hvinj, _, _⟩
        have hle := Fintype.card_le_of_injective vs hvinj
        simp only [Fintype.card_fin] at hle
        omega
      let S_len : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter IsTrail
      have hS_ne : S_len.Nonempty := by
        refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hT1⟩⟩
        have := hTbdd 1 hT1; omega
      let m : ℕ := S_len.max' hS_ne
      have hm_spec : IsTrail m := (Finset.mem_filter.mp (Finset.max'_mem S_len hS_ne)).2
      have hm_max : ∀ m', IsTrail m' → m' ≤ m := fun m' hm' =>
        Finset.le_max' S_len m'
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hTbdd m' hm'; omega), hm'⟩)
      rcases hm_spec with ⟨hm1, vs, es, hvinj, hes_frac, hes_ends⟩
      have hes_inj : Function.Injective es := by
        have hlt_ne : ∀ i j : Fin m, i.1 < j.1 → es i ≠ es j := by
          intro i j hlt hEq
          have hi := hes_ends i
          have hj := hes_ends j
          rw [hEq] at hi
          have hne : vs i.castSucc ≠ vs j.castSucc := fun hv => by
            have hval := congrArg Fin.val (hvinj hv)
            dsimp at hval
            omega
          have hcross : vs i.castSucc = vs j.succ := by
            rcases hi with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases hj with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
            · exact (hne (hs1.symm.trans hs2)).elim
            · exact hs1.symm.trans hs2
            · exact ht1.symm.trans ht2
            · exact (hne (ht1.symm.trans ht2)).elim
          have hval := congrArg Fin.val (hvinj hcross)
          dsimp at hval; omega
        intro i j hEq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hlt_ne i j hlt hEq
        · exact hlt_ne j i hgt hEq.symm
      -- Helper: any extra fractional arc at the right endpoint `vs (last m)` closes a cycle!
      have hclose_cycle : ∀ (vs' : Fin (m + 1) → V) (es' : Fin m → A),
          Function.Injective vs' →
          Function.Injective es' →
          (∀ i : Fin m, es' i ∈ fracArcs x) →
          (∀ i : Fin m,
            (D.src (es' i) = vs' i.castSucc ∧ D.tgt (es' i) = vs' i.succ) ∨
            (D.src (es' i) = vs' i.succ ∧ D.tgt (es' i) = vs' i.castSucc)) →
          (∃ a_ex ∈ fracArcs x, a_ex ∈ incidentArcs D (vs' (Fin.last m)) ∧
            a_ex ≠ es' ⟨m - 1, by omega⟩) →
          ∃ f : A → ℤ,
            (∀ a, l a ≤ f a ∧ f a ≤ u a) ∧
            (∀ v, L v ≤ div D f v ∧ div D f v ≤ U v) := by
        intro vs' es' hvinj' heinj' hes_f' hes_e' ⟨a_ex, ha_f, ha_inc, ha_ne⟩
        let u_ex : V := otherEnd D a_ex (vs' (Fin.last m))
        have hu_mem : ∃ j : Fin (m + 1), vs' j = u_ex := by
          by_contra hnot
          -- Extend trail by `(u_ex, a_ex)` to length `m + 1`, contradicting maximality of `m`.
          let vs_ext : Fin (m + 2) → V := fun i =>
            if h : i.1 < m + 1 then vs' ⟨i.1, h⟩ else u_ex
          let es_ext : Fin (m + 1) → A := fun i =>
            if h : i.1 < m then es' ⟨i.1, h⟩ else a_ex
          have hT_ext : IsTrail (m + 1) := by
            refine ⟨by omega, vs_ext, es_ext, ?_, ?_, ?_⟩
            · intro i₁ i₂ hEq
              dsimp only [vs_ext] at hEq
              by_cases h1 : i₁.1 < m + 1 <;> by_cases h2 : i₂.1 < m + 1
              · simp only [h1, h2, ↓reduceDIte] at hEq
                have hval := congrArg Fin.val (hvinj' hEq)
                dsimp at hval
                exact Fin.ext hval
              · simp only [h1, h2, ↓reduceDIte] at hEq
                exact (hnot ⟨⟨i₁.1, h1⟩, hEq⟩).elim
              · simp only [h1, h2, ↓reduceDIte] at hEq
                exact (hnot ⟨⟨i₂.1, h2⟩, hEq.symm⟩).elim
              · exact Fin.ext (by omega)
            · intro i
              dsimp only [es_ext]
              split_ifs
              · exact hes_f' _
              · exact ha_f
            · intro i
              dsimp only [es_ext, vs_ext]
              by_cases h : i.1 < m
              · have h1 : i.1 < m + 1 := by omega
                have h2 : i.1 + 1 < m + 1 := by omega
                simp only [h, h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
                exact hes_e' ⟨i.1, h⟩
              · have hm_eq : i.1 = m := by omega
                have h1 : i.1 < m + 1 := by omega
                have h2 : ¬ (i.1 + 1 < m + 1) := by omega
                simp only [h, h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
                have hlast : (⟨i.1, h1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hm_eq
                rw [hlast]
                exact endpoints_of_incident ha_inc
          have := hm_max (m + 1) hT_ext
          omega
        rcases hu_mem with ⟨j, hj⟩
        have hj_lt : j.1 < m := by
          by_contra hge
          have hjm : j = Fin.last m := Fin.ext (by have := j.2; dsimp [Fin.last]; omega)
          exact otherEnd_ne (D := D) (a := a_ex) (v := vs' (Fin.last m))
            (hj.symm.trans (congrArg vs' hjm))
        let k : ℕ := m - j.1 + 1
        have hk2 : 2 ≤ k := by omega
        let w : Fin (k + 1) → V := fun r =>
          if h : r.1 < k then vs' ⟨j.1 + r.1, by omega⟩ else vs' j
        let ae : Fin k → A := fun r =>
          if h : r.1 < m - j.1 then es' ⟨j.1 + r.1, by omega⟩ else a_ex
        have hae_inj : Function.Injective ae := by
          intro r₁ r₂ hEq
          dsimp only [ae] at hEq
          by_cases h1 : r₁.1 < m - j.1 <;> by_cases h2 : r₂.1 < m - j.1
          · simp only [h1, h2, ↓reduceDIte] at hEq
            have := congrArg Fin.val (heinj' hEq)
            dsimp at this
            exact Fin.ext (by omega)
          · exfalso
            simp only [h1, h2, ↓reduceDIte] at hEq
            have he1 := hes_e' ⟨j.1 + r₁.1, by omega⟩
            have he2 : (D.src a_ex = vs' (Fin.last m) ∧ D.tgt a_ex = u_ex) ∨
                (D.src a_ex = u_ex ∧ D.tgt a_ex = vs' (Fin.last m)) :=
              endpoints_of_incident ha_inc
            rw [← hj] at he2
            rw [hEq] at he1
            have hne_m : vs' ⟨j.1 + r₁.1, by omega⟩ ≠ vs' (Fin.last m) := fun hv => by
              have := congrArg Fin.val (hvinj' hv); dsimp at this; omega
            have hsucc_m : vs' ⟨j.1 + r₁.1 + 1, by omega⟩ = vs' (Fin.last m) := by
              rcases he1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases he2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
              · exact (hne_m (hs1.symm.trans hs2)).elim
              · exact ht1.symm.trans ht2
              · exact hs1.symm.trans hs2
              · exact (hne_m (ht1.symm.trans ht2)).elim
            have hidx := congrArg Fin.val (hvinj' hsucc_m)
            dsimp at hidx
            have heq_last : (⟨j.1 + r₁.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq_last] at hEq
            exact ha_ne hEq.symm
          · exfalso
            simp only [h1, h2, ↓reduceDIte] at hEq
            have he1 := hes_e' ⟨j.1 + r₂.1, by omega⟩
            have he2 : (D.src a_ex = vs' (Fin.last m) ∧ D.tgt a_ex = u_ex) ∨
                (D.src a_ex = u_ex ∧ D.tgt a_ex = vs' (Fin.last m)) :=
              endpoints_of_incident ha_inc
            rw [← hj] at he2
            rw [← hEq] at he1
            have hne_m : vs' ⟨j.1 + r₂.1, by omega⟩ ≠ vs' (Fin.last m) := fun hv => by
              have := congrArg Fin.val (hvinj' hv); dsimp at this; omega
            have hsucc_m : vs' ⟨j.1 + r₂.1 + 1, by omega⟩ = vs' (Fin.last m) := by
              rcases he1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;> rcases he2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩
              · exact (hne_m (hs1.symm.trans hs2)).elim
              · exact ht1.symm.trans ht2
              · exact hs1.symm.trans hs2
              · exact (hne_m (ht1.symm.trans ht2)).elim
            have hidx := congrArg Fin.val (hvinj' hsucc_m)
            dsimp at hidx
            have heq_last : (⟨j.1 + r₂.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [heq_last] at hEq
            exact ha_ne hEq
          · exact Fin.ext (by omega)
        have hae_frac : ∀ r : Fin k, ae r ∈ fracArcs x := by
          intro r; dsimp only [ae]; split_ifs
          · exact hes_f' _
          · exact ha_f
        have hae_ends : ∀ r : Fin k,
            (D.src (ae r) = w r.castSucc ∧ D.tgt (ae r) = w r.succ) ∨
            (D.src (ae r) = w r.succ ∧ D.tgt (ae r) = w r.castSucc) := by
          intro r
          dsimp only [ae, w]
          by_cases h : r.1 < m - j.1
          · have h1 : r.1 < k := by omega
            have h2 : r.1 + 1 < k := by omega
            simp only [h, h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
            have hcs : (⟨j.1 + r.1, by omega⟩ : Fin m).castSucc = ⟨j.1 + r.1, by omega⟩ := rfl
            have hsc : (⟨j.1 + r.1, by omega⟩ : Fin m).succ = ⟨j.1 + (r.1 + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have htmp := hes_e' ⟨j.1 + r.1, by omega⟩
            rwa [hcs, hsc] at htmp
          · have hr : r.1 = m - j.1 := by omega
            have h1 : r.1 < k := by omega
            have h2 : ¬ (r.1 + 1 < k) := by omega
            simp only [h, h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
            have hlast : (⟨j.1 + r.1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext (by dsimp; omega)
            rw [hlast, hj]
            exact endpoints_of_incident ha_inc
        rcases perturb_fractional_trail D l u x hx (by omega) w ae hae_inj hae_frac hae_ends with
          ⟨ε, x', _, _, _, hx'b, hdiv', hlt⟩
        have hw_closed : w 0 = w (Fin.last k) := by
          have h0k : (0 : ℕ) < k := by omega
          simp [w, h0k]
        have hdiv'_eq : ∀ v, div D x' v = div D x v := by
          intro v; rw [hdiv' v, hw_closed]; ring
        exact ih (fracArcs x').card (hcard ▸ hlt) x' rfl hx'b (fun v => by rw [hdiv'_eq v]; exact hdiv v)
      by_cases hR : ∃ a_ex ∈ fracArcs x, a_ex ∈ incidentArcs D (vs (Fin.last m)) ∧
          a_ex ≠ es ⟨m - 1, by omega⟩
      · exact hclose_cycle vs es hvinj hes_inj hes_frac hes_ends hR
      · -- Reverse the trail to check the left endpoint `vs 0`.
        let vs_rev : Fin (m + 1) → V := fun i => vs ⟨m - i.1, by omega⟩
        let es_rev : Fin m → A := fun i => es ⟨m - 1 - i.1, by omega⟩
        have hvinj_rev : Function.Injective vs_rev := fun i₁ i₂ hEq => by
          have := congrArg Fin.val (hvinj hEq); dsimp at this; exact Fin.ext (by omega)
        have heinj_rev : Function.Injective es_rev := fun i₁ i₂ hEq => by
          have := congrArg Fin.val (hes_inj hEq); dsimp at this; exact Fin.ext (by omega)
        have hes_f_rev : ∀ i : Fin m, es_rev i ∈ fracArcs x := fun i => hes_frac _
        have hes_e_rev : ∀ i : Fin m,
            (D.src (es_rev i) = vs_rev i.castSucc ∧ D.tgt (es_rev i) = vs_rev i.succ) ∨
            (D.src (es_rev i) = vs_rev i.succ ∧ D.tgt (es_rev i) = vs_rev i.castSucc) := by
          intro i
          have h := hes_ends ⟨m - 1 - i.1, by omega⟩
          have h1 : (⟨m - 1 - i.1, by omega⟩ : Fin m).castSucc = ⟨m - (i.1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨m - 1 - i.1, by omega⟩ : Fin m).succ = ⟨m - i.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, h2] at h
          exact h.symm
        by_cases hL : ∃ a_ex ∈ fracArcs x, a_ex ∈ incidentArcs D (vs_rev (Fin.last m)) ∧
            a_ex ≠ es_rev ⟨m - 1, by omega⟩
        · exact hclose_cycle vs_rev es_rev hvinj_rev heinj_rev hes_f_rev hes_e_rev hL
        · -- Both endpoints `vs 0` and `vs (last m)` have degree 1 in `fracArcs x`!
          rcases perturb_fractional_trail D l u x hx hm1 vs es hes_inj hes_frac hes_ends with
            ⟨ε, x', hε_pos, hx'_on, _, hx'b, hdiv', hlt⟩
          have hne_ends : vs 0 ≠ vs (Fin.last m) := fun hEq => by
            have := congrArg Fin.val (hvinj hEq); dsimp at this; omega
          -- Helper: if `a₀` is the unique fractional arc incident to `v`, then `div D x v`
          -- differs from `± x a₀` by an integer!
          have hdiv_unique_frac : ∀ (v : V) (a₀ : A),
              a₀ ∈ incidentArcs D v →
              (∀ a ∈ incidentArcs D v, a ∈ fracArcs x → a = a₀) →
              ∃ K : ℤ, div D x v = (K : ℚ) + (if D.src a₀ = v then x a₀ else -x a₀) := by
            intro v a₀ ha₀ huniq
            have hother_int : ∀ a : A, a ∈ incidentArcs D v → a ≠ a₀ → ∃ z : ℤ, x a = z := by
              intro a ha hne
              by_contra hnot
              exact hne (huniq a ha (mem_fracArcs.mpr hnot))
            let rest : A → ℚ := fun a => if a = a₀ then 0 else x a
            have hx_split : ∀ a : A, x a = rest a + (if a = a₀ then x a₀ else 0) := by
              intro a; dsimp only [rest]; split_ifs with h <;> simp [h]
            have hrest_int : ∀ a ∈ incidentArcs D v, ∃ z : ℤ, rest a = z := by
              intro a ha
              dsimp only [rest]
              split_ifs with h
              · exact ⟨0, by simp⟩
              · exact hother_int a ha h
            have hsum_int : ∀ (S : Finset A), S ⊆ incidentArcs D v →
                ∃ z : ℤ, (∑ a ∈ S, rest a) = z := by
              intro S hS
              induction S using Finset.induction_on with
              | empty => exact ⟨0, by simp⟩
              | @insert a S' haS ihS =>
                rcases hrest_int a (hS (Finset.mem_insert_self a S')) with ⟨z₁, hz₁⟩
                rcases ihS (Finset.Subset.trans (Finset.subset_insert a S') hS) with ⟨z₂, hz₂⟩
                exact ⟨z₁ + z₂, by rw [Finset.sum_insert haS, hz₁, hz₂]; push_cast; ring⟩
            rcases hsum_int (outArcs D {v}) Finset.subset_union_left with ⟨z₁, hz₁⟩
            rcases hsum_int (inArcs D {v}) Finset.subset_union_right with ⟨z₂, hz₂⟩
            refine ⟨z₁ - z₂, ?_⟩
            have hx_eq : x = fun a => rest a + (if a = a₀ then x a₀ else 0) := funext hx_split
            rw [hx_eq, div_add, div_single]
            have hdiv_rest : div D rest v = ((z₁ - z₂ : ℤ) : ℚ) := by
              simp only [div, hz₁, hz₂]; push_cast; ring
            rw [hdiv_rest]
            rw [mem_incidentArcs] at ha₀
            by_cases hs : D.src a₀ = v
            · have ht : D.tgt a₀ ≠ v := fun ht => D.loopless a₀ (hs.trans ht.symm)
              simp [hs, ht, rest]
            · have ht : D.tgt a₀ = v := ha₀.resolve_left hs
              simp [hs, ht, rest, sub_eq_add_neg]
          have hdiv'_box : ∀ v : V, (L v : ℚ) ≤ div D x' v ∧ div D x' v ≤ (U v : ℚ) := by
            intro v
            rw [hdiv' v]
            by_cases hv0 : v = vs 0
            · subst hv0
              have hne_last : vs (Fin.last m) ≠ vs 0 := hne_ends.symm
              simp only [↓reduceIte, hne_last, sub_zero]
              let a₀ := es ⟨0, hm1⟩
              have ha₀_inc : a₀ ∈ incidentArcs D (vs 0) := by
                rw [mem_incidentArcs]
                rcases hes_ends ⟨0, hm1⟩ with ⟨hs, _⟩ | ⟨_, ht⟩
                · exact Or.inl hs
                · exact Or.inr ht
              have huniq0 : ∀ a ∈ incidentArcs D (vs 0), a ∈ fracArcs x → a = a₀ := by
                intro a ha haf
                by_contra hne
                apply hL
                have hvrev : vs_rev (Fin.last m) = vs 0 := by
                  simp [vs_rev]
                have herev : es_rev ⟨m - 1, by omega⟩ = a₀ := by
                  simp only [es_rev, a₀]
                  congr 1; exact Fin.ext (by dsimp; omega)
                exact ⟨a, haf, hvrev.symm ▸ ha, herev.symm ▸ hne⟩
              rcases hdiv_unique_frac (vs 0) a₀ ha₀_inc huniq0 with ⟨K, hK⟩
              have ⟨heq_a₀, hfl_a₀, hce_a₀⟩ := hx'_on ⟨0, hm1⟩
              have hdiv0 := hdiv (vs 0)
              have hL_le : (L (vs 0) : ℚ) ≤ div D x (vs 0) + ε := by linarith [hdiv0.1]
              have hle_U : div D x (vs 0) + ε ≤ (U (vs 0) : ℚ) := by
                rw [hK] at hdiv0 ⊢
                by_cases hs : D.src a₀ = vs 0
                · simp only [hs, ↓reduceIte] at hdiv0 ⊢
                  have hxa' : x' a₀ = x a₀ + ε := by
                    have hs0 : (⟨0, hm1⟩ : Fin m).castSucc = 0 := Fin.ext rfl
                    simpa [a₀, hs0, hs] using heq_a₀
                  have hceil_le : (⌈x a₀⌉ : ℚ) + (K : ℚ) ≤ (U (vs 0) : ℚ) := by
                    have h1 : (K : ℚ) + x a₀ ≤ (U (vs 0) : ℚ) := hdiv0.2
                    have h2 : x a₀ ≤ ((U (vs 0) - K : ℤ) : ℚ) := by push_cast; linarith
                    have h3 : (⌈x a₀⌉ : ℚ) ≤ ((U (vs 0) - K : ℤ) : ℚ) :=
                      Int.cast_le.mpr (Int.ceil_le.mpr h2)
                    push_cast at h3; linarith
                  linarith
                · simp only [hs, ↓reduceIte] at hdiv0 ⊢
                  have hxa' : x' a₀ = x a₀ - ε := by
                    have hs0 : (⟨0, hm1⟩ : Fin m).castSucc = 0 := Fin.ext rfl
                    have h := heq_a₀
                    simp only [a₀, hs0, hs, ↓reduceIte, neg_mul, one_mul] at h
                    linarith
                  have hfl_ge : (K : ℚ) - (⌊x a₀⌋ : ℚ) ≤ (U (vs 0) : ℚ) := by
                    have h1 : (K : ℚ) + -x a₀ ≤ (U (vs 0) : ℚ) := hdiv0.2
                    have h2 : ((K - U (vs 0) : ℤ) : ℚ) ≤ x a₀ := by push_cast; linarith
                    have h3 : ((K - U (vs 0) : ℤ) : ℚ) ≤ (⌊x a₀⌋ : ℚ) :=
                      Int.cast_le.mpr (Int.le_floor.mpr h2)
                    push_cast at h3; linarith
                  linarith
              exact ⟨hL_le, hle_U⟩
            · by_cases hvm : v = vs (Fin.last m)
              · subst hvm
                simp only [hne_ends, ↓reduceIte, add_zero]
                let aL := es ⟨m - 1, by omega⟩
                have haL_inc : aL ∈ incidentArcs D (vs (Fin.last m)) := by
                  rw [mem_incidentArcs]
                  have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
                    Fin.ext (by dsimp; omega)
                  rcases hes_ends ⟨m - 1, by omega⟩ with ⟨_, ht⟩ | ⟨hs, _⟩
                  · exact Or.inr (hsucc ▸ ht)
                  · exact Or.inl (hsucc ▸ hs)
                have huniqL : ∀ a ∈ incidentArcs D (vs (Fin.last m)), a ∈ fracArcs x → a = aL := by
                  intro a ha haf
                  by_contra hne
                  exact hR ⟨a, haf, ha, hne⟩
                rcases hdiv_unique_frac (vs (Fin.last m)) aL haL_inc huniqL with ⟨K, hK⟩
                have ⟨heq_aL, hfl_aL, hce_aL⟩ := hx'_on ⟨m - 1, by omega⟩
                have hdivL := hdiv (vs (Fin.last m))
                have hle_U : div D x (vs (Fin.last m)) - ε ≤ (U (vs (Fin.last m)) : ℚ) := by
                  linarith [hdivL.2]
                have hL_le : (L (vs (Fin.last m)) : ℚ) ≤ div D x (vs (Fin.last m)) - ε := by
                  rw [hK] at hdivL ⊢
                  have hsucc : (⟨m - 1, by omega⟩ : Fin m).succ = Fin.last m :=
                    Fin.ext (by dsimp; omega)
                  by_cases hs : D.src aL = vs (Fin.last m)
                  · simp only [hs, ↓reduceIte] at hdivL ⊢
                    have hne_cs : D.src aL ≠ vs (⟨m - 1, by omega⟩ : Fin m).castSucc := fun h => by
                      have := congrArg Fin.val (hvinj (hs.symm.trans h)); dsimp at this; omega
                    have hxa' : x' aL = x aL - ε := by
                      have h := heq_aL
                      simp only [aL, hne_cs, ↓reduceIte, neg_mul, one_mul] at h
                      linarith
                    have hfl_ge : (L (vs (Fin.last m)) : ℚ) ≤ (K : ℚ) + (⌊x aL⌋ : ℚ) := by
                      have h1 : (L (vs (Fin.last m)) : ℚ) ≤ (K : ℚ) + x aL := hdivL.1
                      have h2 : ((L (vs (Fin.last m)) - K : ℤ) : ℚ) ≤ x aL := by
                        push_cast; linarith
                      have h3 : ((L (vs (Fin.last m)) - K : ℤ) : ℚ) ≤ (⌊x aL⌋ : ℚ) :=
                        Int.cast_le.mpr (Int.le_floor.mpr h2)
                      push_cast at h3; linarith
                    linarith
                  · simp only [hs, ↓reduceIte] at hdivL ⊢
                    have hcs : D.src aL = vs (⟨m - 1, by omega⟩ : Fin m).castSucc := by
                      rcases hes_ends ⟨m - 1, by omega⟩ with ⟨h1, _⟩ | ⟨h1, _⟩
                      · exact h1
                      · exact (hs (hsucc ▸ h1)).elim
                    have hxa' : x' aL = x aL + ε := by
                      simpa [aL, hcs] using heq_aL
                    have hce_le : (L (vs (Fin.last m)) : ℚ) ≤ (K : ℚ) - (⌈x aL⌉ : ℚ) := by
                      have h1 : (L (vs (Fin.last m)) : ℚ) ≤ (K : ℚ) + -x aL := hdivL.1
                      have h2 : x aL ≤ ((K - L (vs (Fin.last m)) : ℤ) : ℚ) := by
                        push_cast; linarith
                      have h3 : (⌈x aL⌉ : ℚ) ≤ ((K - L (vs (Fin.last m)) : ℤ) : ℚ) :=
                        Int.cast_le.mpr (Int.ceil_le.mpr h2)
                      push_cast at h3; linarith
                    linarith
                exact ⟨hL_le, hle_U⟩
              · have h1 : vs 0 ≠ v := Ne.symm hv0
                have h2 : vs (Fin.last m) ≠ v := Ne.symm hvm
                simp only [h1, h2, ↓reduceIte, add_zero, sub_zero]
                exact hdiv v
          exact ih (fracArcs x').card (hcard ▸ hlt) x' rfl hx'b hdiv'_box

/-- **Integral Flow Rounding Corollary (`⌊div x⌋ ≤ div f ≤ ⌈div x⌉`):**
Every rational flow `x` with integer arc bounds `l ≤ x ≤ u` rounds to an integer flow `f`
within `[l, u]` whose divergence stays in `[⌊div x⌋, ⌈div x⌉]` at every vertex. -/
theorem integral_flow_rounding (D : MultiDigraph V A) (l u : A → ℤ) (x : A → ℚ)
    (hx : ∀ a, (l a : ℚ) ≤ x a ∧ x a ≤ (u a : ℚ)) :
    ∃ f : A → ℤ,
      (∀ a, l a ≤ f a ∧ f a ≤ u a) ∧
      (∀ v, ⌊div D x v⌋ ≤ div D f v ∧ div D f v ≤ ⌈div D x v⌉) :=
  integral_flow_rounding_box D l u (fun v => ⌊div D x v⌋) (fun v => ⌈div D x v⌉)
    (fracArcs x).card x rfl hx (fun _ => ⟨Int.floor_le _, Int.le_ceil _⟩)

/-! #### 4.2 Exact Reversal Duality -/

/-- Reversal `D.rev` reverses the direction of every arc of `D`. -/
def MultiDigraph.rev (D : MultiDigraph V A) : MultiDigraph V A where
  src := D.tgt
  tgt := D.src
  loopless a h := D.loopless a h.symm

omit [Fintype V] [DecidableEq A] in
lemma outArcs_rev (D : MultiDigraph V A) (U : Finset V) :
    outArcs D.rev U = inArcs D U := by
  ext a; simp [MultiDigraph.rev, and_comm]

omit [Fintype V] [DecidableEq A] in
lemma inArcs_rev (D : MultiDigraph V A) (U : Finset V) :
    inArcs D.rev U = outArcs D U := by
  ext a; simp [MultiDigraph.rev, and_comm]

omit [DecidableEq A] in
lemma isDicutShore_rev_iff (D : MultiDigraph V A) (U : Finset V) :
    IsDicutShore D.rev U ↔ IsDicutShore D Uᶜ := by
  have h1 : U.Nonempty ↔ Uᶜ ≠ Finset.univ := by
    constructor
    · rintro ⟨v, hv⟩ hEq
      exact (Finset.mem_compl.mp (hEq ▸ Finset.mem_univ v)) hv
    · intro h
      rcases exists_not_mem_of_ne_univ h with ⟨v, hv⟩
      exact ⟨v, not_not.mp (by simpa using hv)⟩
  have h2 : U ≠ Finset.univ ↔ Uᶜ.Nonempty := by
    constructor
    · intro h
      rcases exists_not_mem_of_ne_univ h with ⟨v, hv⟩
      exact ⟨v, Finset.mem_compl.mpr hv⟩
    · rintro ⟨v, hv⟩ hEq
      exact (Finset.mem_compl.mp hv) (hEq ▸ Finset.mem_univ v)
  have h3 : inArcs D.rev U = inArcs D Uᶜ := by
    rw [inArcs_rev, inArcs_eq_outArcs_compl, compl_compl]
  rw [IsDicutShore, IsDicutShore, h3, h1, h2]
  tauto

omit [DecidableEq A] in
lemma dicut_rev_eq (D : MultiDigraph V A) (U : Finset V) :
    dicut D.rev U = dicut D Uᶜ := by
  rw [dicut, outArcs_rev, inArcs_eq_outArcs_compl]

omit [DecidableEq A] in
lemma hasDicut_rev_iff (D : MultiDigraph V A) : HasDicut D.rev ↔ HasDicut D := by
  constructor
  · rintro ⟨U, hU⟩; exact ⟨Uᶜ, (isDicutShore_rev_iff D U).mp hU⟩
  · rintro ⟨U, hU⟩; exact ⟨Uᶜ, (isDicutShore_rev_iff D Uᶜ).mpr (by simpa using hU)⟩

lemma isDijoin_rev_iff (D : MultiDigraph V A) (J : Finset A) :
    IsDijoin D.rev J ↔ IsDijoin D J := by
  constructor
  · intro hJ U hU
    have hU' : IsDicutShore D.rev Uᶜ := (isDicutShore_rev_iff D Uᶜ).mpr (by simpa using hU)
    simpa [dicut_rev_eq] using hJ Uᶜ hU'
  · intro hJ U hU
    rw [dicut_rev_eq]
    exact hJ Uᶜ ((isDicutShore_rev_iff D U).mp hU)

omit [DecidableEq A] in
lemma tauDC_rev (D : MultiDigraph V A) (w : A → ℕ) : tauDC D.rev w = tauDC D w := by
  dsimp only [tauDC]
  congr 1
  ext k
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨Uᶜ, (isDicutShore_rev_iff D U).mp hU, by simp [cutCap, dicut_rev_eq]⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨Uᶜ, (isDicutShore_rev_iff D Uᶜ).mpr (by simpa using hU),
      by simp [cutCap, dicut_rev_eq]⟩

lemma nuDJ_rev (D : MultiDigraph V A) (w : A → ℕ) : nuDJ D.rev w = nuDJ D w := by
  dsimp only [nuDJ]
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq, HasDijoinPacking, isDijoin_rev_iff]

omit [Fintype V] [DecidableEq A] in
lemma div_rev {G : Type*} [AddCommGroup G] (D : MultiDigraph V A) (f : A → G) (v : V) :
    div D.rev f v = -div D f v := by
  simp only [div, outArcs_rev, inArcs_rev, neg_sub]

/-- Integer divergence vector `b_w(v) = (∂ w)_v` of capacity vector `w : A → ℕ`. -/
def capDiv (D : MultiDigraph V A) (w : A → ℕ) (v : V) : ℤ :=
  div D (fun a => (w a : ℤ)) v

/-- Sum of Euclidean remainders `∑ v, (b_w(v) mod k)`. -/
def remSum (k : ℕ) (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  ∑ v : V, (capDiv D w v % (k : ℤ)).toNat

/-- Abdi–Cornuéjols–Zlatin modular remainder index `ρ(k, D, w) = (1/k) ∑ v, (b_w(v) mod k)`. -/
def rho (k : ℕ) (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  remSum k D w / k

/-- Number of vertices whose divergence is not divisible by `k`: `N_{≠0}(k, D, w)`. -/
def nonDivCount (k : ℕ) (D : MultiDigraph V A) (w : A → ℕ) : ℕ :=
  (Finset.univ.filter fun v : V => capDiv D w v % (k : ℤ) ≠ 0).card

lemma remSum_eq_k_mul_rho {k : ℕ} (hk : 0 < k) (D : MultiDigraph V A) (w : A → ℕ) :
    remSum k D w = k * rho k D w := by
  have hsum0 : ∑ v : V, capDiv D w v = 0 := sum_div_univ D (fun a => (w a : ℤ))
  have hdiv : (k : ℤ) ∣ ∑ v : V, (capDiv D w v % (k : ℤ)) := by
    have hEq : ∑ v : V, (capDiv D w v % (k : ℤ)) =
        (∑ v : V, capDiv D w v) - (k : ℤ) * (∑ v : V, capDiv D w v / (k : ℤ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have := Int.mul_ediv_add_emod (capDiv D w v) (k : ℤ)
      linarith
    rw [hEq, hsum0, zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hcast : ((remSum k D w : ℕ) : ℤ) = ∑ v : V, (capDiv D w v % (k : ℤ)) := by
    simp only [remSum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hk)))
  have hdvd_nat : k ∣ remSum k D w := Int.ofNat_dvd.mp (hcast ▸ hdiv)
  exact (Nat.mul_div_cancel' hdvd_nat).symm

/-- **Exact Reversal Duality:**
`ρ(k, D, w) + ρ(k, D.rev, w) = N_{≠0}(k, D, w)` for every `k ≥ 1`. -/
theorem reversal_duality {k : ℕ} (hk : 0 < k) (D : MultiDigraph V A) (w : A → ℕ) :
    rho k D w + rho k D.rev w = nonDivCount k D w := by
  have hkZ : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
  have hpair : ∀ v : V,
      (capDiv D w v % (k : ℤ)).toNat + (capDiv D.rev w v % (k : ℤ)).toNat =
        if capDiv D w v % (k : ℤ) ≠ 0 then k else 0 := by
    intro v
    have hrev : capDiv D.rev w v = -capDiv D w v := div_rev D (fun a => (w a : ℤ)) v
    rw [hrev]
    set b := capDiv D w v
    have hnonneg1 : 0 ≤ b % (k : ℤ) := Int.emod_nonneg b (ne_of_gt hkZ)
    have hlt1 : b % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos b hkZ
    by_cases h0 : b % (k : ℤ) = 0
    · have hneg0 : (-b) % (k : ℤ) = 0 := by
        rw [Int.emod_eq_zero_of_dvd]
        exact dvd_neg.mpr (Int.dvd_of_emod_eq_zero h0)
      simp [h0, hneg0]
    · have hpos1 : 0 < b % (k : ℤ) := lt_of_le_of_ne hnonneg1 (Ne.symm h0)
      have hneg_mod : (-b) % (k : ℤ) = (k : ℤ) - b % (k : ℤ) := by
        have hq := Int.mul_ediv_add_emod b (k : ℤ)
        have hrew : -b = (k : ℤ) * (-(b / (k : ℤ)) - 1) + ((k : ℤ) - b % (k : ℤ)) := by linarith
        rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
      have hnonneg2 : 0 ≤ (-b) % (k : ℤ) := by linarith
      simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]
      have hz : (((b % (k : ℤ)).toNat + ((-b) % (k : ℤ)).toNat : ℕ) : ℤ) = (k : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg hnonneg1, Int.toNat_of_nonneg hnonneg2, hneg_mod]
        ring
      exact Int.ofNat.inj hz
  have hsum : remSum k D w + remSum k D.rev w = k * nonDivCount k D w := by
    calc remSum k D w + remSum k D.rev w
        = ∑ v : V, ((capDiv D w v % (k : ℤ)).toNat + (capDiv D.rev w v % (k : ℤ)).toNat) := by
          simp [remSum, Finset.sum_add_distrib]
      _ = ∑ v : V, if capDiv D w v % (k : ℤ) ≠ 0 then k else 0 :=
          Finset.sum_congr rfl fun v _ => hpair v
      _ = k * nonDivCount k D w := by
          simp [nonDivCount, Finset.sum_ite, mul_comm]
  have h1 := remSum_eq_k_mul_rho hk D w
  have h2 := remSum_eq_k_mul_rho hk D.rev w
  have hmul : k * (rho k D w + rho k D.rev w) = k * nonDivCount k D w := by
    rw [mul_add, ← h1, ← h2, hsum]
  exact Nat.eq_of_mul_eq_mul_left hk hmul

lemma min_rho_le_half_nonDivCount {k : ℕ} (hk : 0 < k) (D : MultiDigraph V A) (w : A → ℕ) :
    min (rho k D w) (rho k D.rev w) ≤ nonDivCount k D w / 2 := by
  have h := reversal_duality hk D w
  omega

/-! #### 4.3 Equitable Modular Peeling (`ρ ≤ 1`, `ρ = 0`, `N_{≠0} ≤ 3`, Regular/Biregular) -/

/-- **Self-Contained Equitable Weighted Modular Peeling (`ρ ≤ 1`):**
If `τ_dc(D, w) ≥ k ≥ 1` and `ρ(k, D, w) ≤ 1`, then `(D, w)` packs `k` integral dijoins. -/
theorem dijoin_packing_of_rho_le_one (D : MultiDigraph V A) :
    ∀ (k : ℕ) (w : A → ℕ), 1 ≤ k →
      (∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w U) →
      rho k D w ≤ 1 → HasDijoinPacking D w k := by
  intro k
  induction k with
  | zero => intro _ h1; omega
  | succ k ih =>
    intro w _ htau hrho
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨fun _ => Finset.univ.filter (fun a => 0 < w a), ?_, ?_⟩
      · intro _ U hU
        have hpos : 0 < ∑ a ∈ dicut D U, w a := lt_of_lt_of_le Nat.zero_lt_one (htau U hU)
        have hex : ∃ a ∈ dicut D U, 0 < w a := by
          by_contra hnot
          have hzero : ∑ a ∈ dicut D U, w a = 0 := Finset.sum_eq_zero fun a ha => by
            by_contra hne; exact hnot ⟨a, ha, Nat.pos_of_ne_zero hne⟩
          omega
        rcases hex with ⟨a, haU, haw⟩
        exact ⟨a, Finset.mem_inter.mpr ⟨by simp [haw], haU⟩⟩
      · intro a
        rw [Fin.sum_univ_one]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      let K : ℕ := k + 1
      have hKpos : 0 < K := Nat.succ_pos k
      have hKZ : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hKpos
      let q : V → ℤ := fun v => capDiv D w v / (K : ℤ)
      let r : V → ℤ := fun v => capDiv D w v % (K : ℤ)
      have hqr : ∀ v, capDiv D w v = (K : ℤ) * q v + r v := fun v =>
        (Int.mul_ediv_add_emod (capDiv D w v) (K : ℤ)).symm
      have hr_nonneg : ∀ v, 0 ≤ r v := fun v => Int.emod_nonneg _ (ne_of_gt hKZ)
      have hr_lt : ∀ v, r v < (K : ℤ) := fun v => Int.emod_lt_of_pos _ hKZ
      let x : A → ℚ := fun a => (w a : ℚ) / (K : ℚ)
      have hK_qpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hKpos
      have hx_bounds : ∀ a, ((0 : ℤ) : ℚ) ≤ x a ∧ x a ≤ ((w a : ℤ) : ℚ) := by
        intro a
        refine ⟨div_nonneg (Nat.cast_nonneg _) hK_qpos.le, ?_⟩
        rw [div_le_iff₀ hK_qpos]
        have hK1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : 1 ≤ K)
        have hwa : (0 : ℚ) ≤ (w a : ℚ) := Nat.cast_nonneg _
        have : (w a : ℚ) * 1 ≤ (w a : ℚ) * (K : ℚ) := mul_le_mul_of_nonneg_left hK1 hwa
        simpa using this
      have hdiv_x : ∀ v, div D x v = (capDiv D w v : ℚ) / (K : ℚ) := by
        intro v
        have hrew : x = fun a => (1 / (K : ℚ)) * ((w a : ℤ) : ℚ) := by
          ext a; simp [x, div_eq_mul_inv, mul_comm]
        rw [hrew, div_smul_rat]
        have hcast : div D (fun a => ((w a : ℤ) : ℚ)) v = (capDiv D w v : ℚ) := by
          simp [capDiv, div]
        rw [hcast]
        ring
      let L : V → ℤ := q
      let U : V → ℤ := fun v => q v + if r v = 0 then 0 else 1
      have hdiv_box : ∀ v, (L v : ℚ) ≤ div D x v ∧ div D x v ≤ (U v : ℚ) := by
        intro v
        rw [hdiv_x v, hqr v]
        push_cast
        have hr0 : (0 : ℚ) ≤ (r v : ℚ) := by exact_mod_cast hr_nonneg v
        have hrK : (r v : ℚ) < (K : ℚ) := by exact_mod_cast hr_lt v
        have hK_ne : (K : ℚ) ≠ 0 := ne_of_gt hK_qpos
        have hsplit : ((K : ℚ) * (q v : ℚ) + (r v : ℚ)) / (K : ℚ) =
            (q v : ℚ) + (r v : ℚ) / (K : ℚ) := by
          rw [add_div, mul_div_cancel_left₀ _ hK_ne]
        rw [hsplit]
        refine ⟨by dsimp [L]; linarith [div_nonneg hr0 hK_qpos.le], ?_⟩
        dsimp [U]
        split_ifs with h0
        · simp [h0]
        · push_cast
          have hle1 : (r v : ℚ) / (K : ℚ) ≤ 1 := (div_le_one hK_qpos).mpr hrK.le
          linarith
      rcases integral_flow_rounding_box D (fun _ => 0) (fun a => (w a : ℤ)) L U
          (fracArcs x).card x rfl hx_bounds hdiv_box with ⟨f, hf_b, hf_div⟩
      let f_nat : A → ℕ := fun a => (f a).toNat
      have hf_cast : ∀ a, (f_nat a : ℤ) = f a := fun a => Int.toNat_of_nonneg (hf_b a).1
      have hf_le : ∀ a, f_nat a ≤ w a := fun a => Int.ofNat_le.mp ((hf_cast a).symm ▸ (hf_b a).2)
      let s : V → ℤ := fun v => div D f v - q v
      have hs_01 : ∀ v, 0 ≤ s v ∧ s v ≤ (if r v = 0 then 0 else 1) := by
        intro v
        have ⟨h1, h2⟩ := hf_div v
        dsimp [s, L, U] at h1 h2 ⊢
        omega
      have hs_le_r : ∀ v, s v ≤ r v := by
        intro v
        have h := (hs_01 v).2
        have hr0 := hr_nonneg v
        split_ifs at h with h0 <;> omega
      have hr_sum_eq : ∑ v : V, r v = (K : ℤ) * (rho K D w : ℤ) := by
        have h1 := remSum_eq_k_mul_rho hKpos D w
        have hcast : ((remSum K D w : ℕ) : ℤ) = ∑ v : V, r v := by
          simp only [remSum, Nat.cast_sum]
          exact Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (hr_nonneg v)
        rw [← hcast, h1]
        push_cast; rfl
      have hq_sum_eq : ∑ v : V, q v = -(rho K D w : ℤ) := by
        have h0 : ∑ v : V, capDiv D w v = 0 := sum_div_univ D (fun a => (w a : ℤ))
        have hsplit : ∑ v : V, capDiv D w v = (K : ℤ) * (∑ v : V, q v) + ∑ v : V, r v := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => hqr v
        rw [h0, hr_sum_eq] at hsplit
        have : (K : ℤ) * ((∑ v : V, q v) + (rho K D w : ℤ)) = 0 := by linarith
        rcases mul_eq_zero.mp this with hK0 | hq0
        · exact (ne_of_gt hKZ hK0).elim
        · linarith
      have hs_sum_eq : ∑ v : V, s v = (rho K D w : ℤ) := by
        have h0 : ∑ v : V, div D f v = 0 := sum_div_univ D f
        simp only [s, Finset.sum_sub_distrib, h0, hq_sum_eq, zero_sub, neg_neg]
      -- Verify `J₁ := supp(f_nat)` is a dijoin and `w' := w - f_nat` has `τ_dc ≥ k`, `ρ(k) ≤ 1`.
      let J₁ : Finset A := Finset.univ.filter fun a => 0 < f_nat a
      let w' : A → ℕ := fun a => w a - f_nat a
      have hf_cut_ge : ∀ U : Finset V, IsDicutShore D U →
          1 ≤ ∑ a ∈ dicut D U, f a ∧ (k : ℤ) ≤ ∑ a ∈ dicut D U, ((w' a : ℕ) : ℤ) := by
        intro U hU
        have hw_cut : ∑ v ∈ U, capDiv D w v = ((cutCap D w U : ℕ) : ℤ) := by
          rw [show (∑ v ∈ U, capDiv D w v) = ∑ a ∈ dicut D U, (w a : ℤ) from
            sum_div_dicutShore D (fun a => (w a : ℤ)) hU.2.2]
          simp [cutCap]
        have hf_cut : ∑ a ∈ dicut D U, f a = ∑ v ∈ U, div D f v :=
          (sum_div_dicutShore D f hU.2.2).symm
        have hw'_cut : ∑ a ∈ dicut D U, ((w' a : ℕ) : ℤ) =
            ((cutCap D w U : ℕ) : ℤ) - ∑ a ∈ dicut D U, f a := by
          rw [show ((cutCap D w U : ℕ) : ℤ) = ∑ a ∈ dicut D U, (w a : ℤ) by simp [cutCap],
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp only [w']
          rw [← hf_cast a]
          have hle := hf_le a
          omega
        have hU_b : ∑ v ∈ U, capDiv D w v = (K : ℤ) * (∑ v ∈ U, q v) + ∑ v ∈ U, r v := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ => hqr v
        have hU_f : ∑ v ∈ U, div D f v = (∑ v ∈ U, q v) + ∑ v ∈ U, s v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => by dsimp [s]; ring
        have hgeK : (K : ℤ) ≤ (K : ℤ) * (∑ v ∈ U, q v) + ∑ v ∈ U, r v := by
          rw [← hU_b, hw_cut]
          exact Int.ofNat_le.mpr (htau U hU)
        have hrU_le : ∑ v ∈ U, r v ≤ (K : ℤ) := by
          calc ∑ v ∈ U, r v ≤ ∑ v : V, r v :=
                Finset.sum_le_univ_sum_of_nonneg fun v => hr_nonneg v
            _ = (K : ℤ) * (rho K D w : ℤ) := hr_sum_eq
            _ ≤ (K : ℤ) * 1 := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hrho) hKZ.le
            _ = (K : ℤ) := mul_one _
        have hsU_nn : 0 ≤ ∑ v ∈ U, s v := Finset.sum_nonneg fun v _ => (hs_01 v).1
        have hrs_U : ∑ v ∈ U, s v ≤ ∑ v ∈ U, r v := Finset.sum_le_sum fun v _ => hs_le_r v
        rw [hw'_cut, hf_cut, hU_f, ← hw_cut, hU_b]
        by_cases hr_ltK : ∑ v ∈ U, r v < (K : ℤ)
        · have hq_pos : 1 ≤ ∑ v ∈ U, q v := by
            by_contra hle0
            have hq0 : ∑ v ∈ U, q v ≤ 0 := by omega
            have hmul0 : (K : ℤ) * (∑ v ∈ U, q v) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hKZ.le hq0
            omega
          refine ⟨by omega, ?_⟩
          have hK_eq : (K : ℤ) = (k : ℤ) + 1 := by simp [K]
          nlinarith
        · have hrU_eq : ∑ v ∈ U, r v = (K : ℤ) := le_antisymm hrU_le (not_lt.mp hr_ltK)
          have hrho1 : rho K D w = 1 := by
            have hge : (K : ℤ) ≤ (K : ℤ) * (rho K D w : ℤ) := by
              calc (K : ℤ) = ∑ v ∈ U, r v := hrU_eq.symm
                _ ≤ ∑ v : V, r v := Finset.sum_le_univ_sum_of_nonneg fun v => hr_nonneg v
                _ = (K : ℤ) * (rho K D w : ℤ) := hr_sum_eq
            have h1 : 1 ≤ (rho K D w : ℤ) := by nlinarith
            have hrhoK : rho K D w ≤ 1 := hrho
            omega
          have hr_out0 : ∀ v : V, v ∉ U → r v = 0 := by
            have hsum_out : ∑ v ∈ Uᶜ, r v = 0 := by
              have hsplit_r := Finset.sum_add_sum_compl U r
              rw [hrU_eq, hr_sum_eq, hrho1] at hsplit_r
              simp only [Nat.cast_one, mul_one] at hsplit_r
              linarith
            intro v hv
            have hmem : v ∈ Uᶜ := Finset.mem_compl.mpr hv
            exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hr_nonneg u).mp hsum_out v hmem
          have hs_out0 : ∀ v : V, v ∉ U → s v = 0 := by
            intro v hv
            have h0 := hr_out0 v hv
            have ⟨h1, h2⟩ := hs_01 v
            simp [h0] at h2
            omega
          have hsU_eq : ∑ v ∈ U, s v = 1 := by
            have hsplit_s := Finset.sum_add_sum_compl U s
            have hcompl0 : ∑ v ∈ Uᶜ, s v = 0 := Finset.sum_eq_zero fun v hv =>
              hs_out0 v (Finset.mem_compl.mp hv)
            rw [hcompl0, add_zero, hs_sum_eq, hrho1] at hsplit_s
            simpa using hsplit_s
          have hq_nn : 0 ≤ ∑ v ∈ U, q v := by
            by_contra hneg
            have hq_neg : ∑ v ∈ U, q v ≤ -1 := by omega
            nlinarith
          have hK_eq : (K : ℤ) = (k : ℤ) + 1 := by simp [K]
          refine ⟨by omega, ?_⟩
          nlinarith
      have hJ₁ : IsDijoin D J₁ := by
        intro U hU
        have h1 := (hf_cut_ge U hU).1
        have hex : ∃ a ∈ dicut D U, 0 < f_nat a := by
          by_contra hnot
          have hzero : ∑ a ∈ dicut D U, f a = 0 := Finset.sum_eq_zero fun a ha => by
            rw [← hf_cast a]
            have hfn0 : f_nat a = 0 := by
              by_contra hne; exact hnot ⟨a, ha, Nat.pos_of_ne_zero hne⟩
            simp [hfn0]
          omega
        rcases hex with ⟨a, haU, haf⟩
        exact ⟨a, Finset.mem_inter.mpr ⟨by simp [J₁, haf], haU⟩⟩
      have htau' : ∀ U : Finset V, IsDicutShore D U → k ≤ cutCap D w' U := by
        intro U hU
        have h2 := (hf_cut_ge U hU).2
        have hcast : ((cutCap D w' U : ℕ) : ℤ) = ∑ a ∈ dicut D U, ((w' a : ℕ) : ℤ) := by
          simp [cutCap]
        exact Int.ofNat_le.mp (hcast.symm ▸ h2)
      have hrho' : rho k D w' ≤ 1 := by
        have hb' : ∀ v, capDiv D w' v = (k : ℤ) * q v + (r v - s v) := by
          intro v
          have hw'_eq : (fun a => ((w' a : ℕ) : ℤ)) = fun a => (w a : ℤ) - f a := by
            ext a; dsimp only [w']; rw [← hf_cast a]; have := hf_le a; omega
          have hdiv_sub : capDiv D w' v = capDiv D w v - div D f v := by
            dsimp only [capDiv]
            rw [hw'_eq, show (fun a => (w a : ℤ) - f a) = fun a => (w a : ℤ) + (-f a) from
              funext fun a => sub_eq_add_neg _ _, div_add, div_neg]
            ring
          rw [hdiv_sub, hqr v]
          have hfs : div D f v = q v + s v := by dsimp [s]; ring
          have hK_eq : (K : ℤ) = (k : ℤ) + 1 := by simp [K]
          rw [hfs, hK_eq]
          ring
        have hrem_le : ∀ v, (capDiv D w' v % (k : ℤ)).toNat ≤ (r v - s v).toNat := by
          intro v
          rw [hb' v, Int.mul_add_emod_self_left]
          have hnn : 0 ≤ r v - s v := by linarith [hs_le_r v]
          have hkZ' : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk1
          have hqnn : 0 ≤ (r v - s v) / (k : ℤ) := Int.ediv_nonneg hnn hkZ'.le
          have hmod_le : (r v - s v) % (k : ℤ) ≤ r v - s v := by
            have hdiv_eq := Int.mul_ediv_add_emod (r v - s v) (k : ℤ)
            nlinarith
          exact Int.toNat_le_toNat hmod_le
        have hsum_le : remSum k D w' ≤ k := by
          calc remSum k D w'
              ≤ ∑ v : V, (r v - s v).toNat := Finset.sum_le_sum fun v _ => hrem_le v
            _ = (∑ v : V, (r v - s v)).toNat := by
                have hnn : ∀ v, 0 ≤ r v - s v := fun v => by linarith [hs_le_r v]
                have hcast : ((∑ v : V, (r v - s v).toNat : ℕ) : ℤ) =
                    (((∑ v : V, (r v - s v)).toNat : ℕ) : ℤ) := by
                  rw [Nat.cast_sum, Int.toNat_of_nonneg (Finset.sum_nonneg fun v _ => hnn v)]
                  exact Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (hnn v)
                exact Int.ofNat.inj hcast
            _ = ((k : ℤ) * (rho K D w : ℤ)).toNat := by
                rw [Finset.sum_sub_distrib, hr_sum_eq, hs_sum_eq]
                congr 1
                have hK_eq : (K : ℤ) = (k : ℤ) + 1 := by simp [K]
                rw [hK_eq]; ring
            _ = k * rho K D w := by
                have : ((k * rho K D w : ℕ) : ℤ) = (k : ℤ) * (rho K D w : ℤ) := by push_cast; rfl
                rw [← this, Int.toNat_natCast]
            _ ≤ k * 1 := Nat.mul_le_mul_left k hrho
            _ = k := mul_one k
        have hEq := remSum_eq_k_mul_rho hk1 D w'
        have : k * rho k D w' ≤ k * 1 := by omega
        exact Nat.le_of_mul_le_mul_left this hk1
      rcases ih w' hk1 htau' hrho' with ⟨J', hJ', hcap'⟩
      refine ⟨Fin.cases (motive := fun _ => Finset A) J₁ J', fun i => ?_, fun a => ?_⟩
      · refine Fin.cases ?_ ?_ i
        · exact hJ₁
        · intro j; exact hJ' j
      · rw [Fin.sum_univ_succ]
        have htail : (∑ j : Fin k, if a ∈ Fin.cases (motive := fun _ => Finset A) J₁ J' j.succ
            then 1 else 0) = ∑ j : Fin k, if a ∈ J' j then 1 else 0 :=
          Finset.sum_congr rfl fun j _ => by by_cases h : a ∈ J' j <;> simp [h]
        rw [htail]
        have h1 : (if a ∈ Fin.cases (motive := fun _ => Finset A) J₁ J' 0 then 1 else 0) ≤
            f_nat a := by
          simp only [Fin.cases_zero, J₁, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> omega
        have h2 := hcap' a
        have hle := hf_le a
        dsimp only [w'] at h2
        omega


/-! #### 4.4 Gupta's Bipartite Cover-Index Theorem -/

/-- A bipartite edge cover touches every source star `δ⁺(s)` and every sink star `δ⁻(t)`. -/
def IsBipEdgeCover {S T : Type*} [DecidableEq S] [DecidableEq T]
    (D : MultiDigraph (S ⊕ T) A) (J : Finset A) : Prop :=
  (∀ s : S, (J ∩ outArcs D {Sum.inl s}).Nonempty) ∧
  (∀ t : T, (J ∩ inArcs D {Sum.inr t}).Nonempty)

/-- **Gupta's Bipartite Cover-Index Theorem (Weighted, Self-Contained via Flow Rounding):**
Every capacitated bipartite source–sink multigraph with minimum source/sink vertex capacity `≥ k`
packs `k` capacitated edge covers. -/
theorem gupta_bipartite_cover_packing {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] [DecidableEq T]
    (D : MultiDigraph (S ⊕ T) A) (hB : IsBipartiteSourceSink D) :
    ∀ (k : ℕ) (w : A → ℕ),
      (∀ s : S, k ≤ ∑ a ∈ outArcs D {Sum.inl s}, w a) →
      (∀ t : T, k ≤ ∑ a ∈ inArcs D {Sum.inr t}, w a) →
      ∃ J : Fin k → Finset A,
        (∀ i, IsBipEdgeCover D (J i)) ∧
        (∀ a : A, (∑ i : Fin k, if a ∈ J i then 1 else 0) ≤ w a) := by
  have hS_in0 : ∀ s : S, inArcs D {Sum.inl s} = ∅ := by
    intro s; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rcases hB a with ⟨_, ⟨t, ht⟩⟩
    rw [mem_inArcs, ht, Finset.mem_singleton] at ha; simp at ha
  have hT_out0 : ∀ t : T, outArcs D {Sum.inr t} = ∅ := by
    intro t; rw [Finset.eq_empty_iff_forall_notMem]; intro a ha
    rcases hB a with ⟨⟨s, hs⟩, _⟩
    rw [mem_outArcs, hs, Finset.mem_singleton] at ha; simp at ha
  intro k
  induction k with
  | zero =>
    intro w _ _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
  | succ k ih =>
    intro w hdegS hdegT
    let K : ℕ := k + 1
    have hKpos : 0 < K := Nat.succ_pos k
    have hK_qpos : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hKpos
    let x : A → ℚ := fun a => (w a : ℚ) / (K : ℚ)
    have hx_bounds : ∀ a, ((0 : ℤ) : ℚ) ≤ x a ∧ x a ≤ ((w a : ℤ) : ℚ) := by
      intro a
      refine ⟨div_nonneg (Nat.cast_nonneg _) hK_qpos.le, ?_⟩
      rw [div_le_iff₀ hK_qpos]
      have hK1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : 1 ≤ K)
      have := mul_le_mul_of_nonneg_left hK1 (Nat.cast_nonneg (w a) : (0 : ℚ) ≤ w a)
      simpa using this
    rcases integral_flow_rounding D (fun _ => 0) (fun a => (w a : ℤ)) x hx_bounds with
      ⟨f, hf_b, hf_div⟩
    let f_nat : A → ℕ := fun a => (f a).toNat
    have hf_cast : ∀ a, (f_nat a : ℤ) = f a := fun a => Int.toNat_of_nonneg (hf_b a).1
    have hf_le : ∀ a, f_nat a ≤ w a := fun a => Int.ofNat_le.mp ((hf_cast a).symm ▸ (hf_b a).2)
    let J₁ : Finset A := Finset.univ.filter fun a => 0 < f_nat a
    let w' : A → ℕ := fun a => w a - f_nat a
    have hdiv_xS : ∀ s : S, div D x (Sum.inl s) =
        ((∑ a ∈ outArcs D {Sum.inl s}, w a : ℕ) : ℚ) / (K : ℚ) := by
      intro s
      simp only [div, hS_in0 s, Finset.sum_empty, x, div_eq_mul_inv,
        ← Finset.sum_mul, Nat.cast_sum, zero_mul, sub_zero]
    have hdiv_xT : ∀ t : T, div D x (Sum.inr t) =
        -(((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ)) := by
      intro t
      simp only [div, hT_out0 t, Finset.sum_empty, x, div_eq_mul_inv,
        ← Finset.sum_mul, Nat.cast_sum, zero_mul, zero_sub]
    have hdiv_fS : ∀ s : S, div D f (Sum.inl s) = ((∑ a ∈ outArcs D {Sum.inl s}, f_nat a : ℕ) : ℤ) := by
      intro s
      simp only [div, hS_in0 s, Finset.sum_empty, sub_zero, Nat.cast_sum]
      exact Finset.sum_congr rfl fun a _ => (hf_cast a).symm
    have hdiv_fT : ∀ t : T, div D f (Sum.inr t) = -((∑ a ∈ inArcs D {Sum.inr t}, f_nat a : ℕ) : ℤ) := by
      intro t
      simp only [div, hT_out0 t, Finset.sum_empty, zero_sub, Nat.cast_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => (hf_cast a).symm
    have hrem_nat : ∀ (M : ℕ) (g : ℕ), K ≤ M →
        1 ≤ (g : ℤ) ∧ (g : ℤ) ≤ ⌈(M : ℚ) / (K : ℚ)⌉ → k ≤ M - g := by
      intro M g hKM ⟨_, hce⟩
      have hceil_lt : (⌈(M : ℚ) / (K : ℚ)⌉ : ℚ) < (M : ℚ) / (K : ℚ) + 1 := Int.ceil_lt_add_one _
      have hg_lt : (g : ℚ) < (M : ℚ) / (K : ℚ) + 1 := lt_of_le_of_lt (by exact_mod_cast hce) hceil_lt
      have hmul_lt : (g : ℚ) * (K : ℚ) < (M : ℚ) + (K : ℚ) := by
        have := (mul_lt_mul_of_pos_right hg_lt hK_qpos)
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hK_qpos), one_mul] at this
        exact this
      have hmul_nat : g * K < M + K := by exact_mod_cast hmul_lt
      have hK_eq : K = k + 1 := rfl
      by_contra hlt
      have hg_ge : M - k + 1 ≤ g := by omega
      have h1 : (M - k + 1) * K ≤ g * K := Nat.mul_le_mul_right K hg_ge
      have h2 : 1 ≤ M - k := by omega
      have h3 : (M - k) + k = M := Nat.sub_add_cancel (by omega)
      nlinarith
    have hJ₁ : IsBipEdgeCover D J₁ := by
      constructor
      · intro s
        have h1 := (hf_div (Sum.inl s)).1
        rw [hdiv_xS s, hdiv_fS s] at h1
        have hge1 : (1 : ℤ) ≤ ⌊((∑ a ∈ outArcs D {Sum.inl s}, w a : ℕ) : ℚ) / (K : ℚ)⌋ :=
          Int.le_floor.mpr ((one_le_div hK_qpos).mpr (by exact_mod_cast hdegS s))
        have hpos : 0 < ∑ a ∈ outArcs D {Sum.inl s}, f_nat a := by omega
        have hex : ∃ a ∈ outArcs D {Sum.inl s}, 0 < f_nat a := by
          by_contra hnot
          have h0 : ∑ a ∈ outArcs D {Sum.inl s}, f_nat a = 0 := Finset.sum_eq_zero fun a ha => by
            by_contra hne; exact hnot ⟨a, ha, Nat.pos_of_ne_zero hne⟩
          omega
        rcases hex with ⟨a, ha, hfpos⟩
        exact ⟨a, Finset.mem_inter.mpr ⟨by simp [J₁, hfpos], ha⟩⟩
      · intro t
        have h2 := (hf_div (Sum.inr t)).2
        rw [hdiv_xT t, hdiv_fT t] at h2
        have hle_neg1 : ⌈-(((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ))⌉ ≤ (-1 : ℤ) :=
          Int.ceil_le.mpr (by
            have : (1 : ℚ) ≤ ((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ) :=
              (one_le_div hK_qpos).mpr (by exact_mod_cast hdegT t)
            linarith)
        have hpos : 0 < ∑ a ∈ inArcs D {Sum.inr t}, f_nat a := by omega
        have hex : ∃ a ∈ inArcs D {Sum.inr t}, 0 < f_nat a := by
          by_contra hnot
          have h0 : ∑ a ∈ inArcs D {Sum.inr t}, f_nat a = 0 := Finset.sum_eq_zero fun a ha => by
            by_contra hne; exact hnot ⟨a, ha, Nat.pos_of_ne_zero hne⟩
          omega
        rcases hex with ⟨a, ha, hfpos⟩
        exact ⟨a, Finset.mem_inter.mpr ⟨by simp [J₁, hfpos], ha⟩⟩
    have hdegS' : ∀ s : S, k ≤ ∑ a ∈ outArcs D {Sum.inl s}, w' a := by
      intro s
      have hsub : ∑ a ∈ outArcs D {Sum.inl s}, w' a =
          (∑ a ∈ outArcs D {Sum.inl s}, w a) - ∑ a ∈ outArcs D {Sum.inl s}, f_nat a := by
        have hadd : (∑ a ∈ outArcs D {Sum.inl s}, w' a) + ∑ a ∈ outArcs D {Sum.inl s}, f_nat a =
            ∑ a ∈ outArcs D {Sum.inl s}, w a := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hf_le a)
        omega
      rw [hsub]
      have ⟨h1, h2⟩ := hf_div (Sum.inl s)
      rw [hdiv_xS s, hdiv_fS s] at h1 h2
      have hge1 : (1 : ℤ) ≤ ⌊((∑ a ∈ outArcs D {Sum.inl s}, w a : ℕ) : ℚ) / (K : ℚ)⌋ :=
        Int.le_floor.mpr ((one_le_div hK_qpos).mpr (by exact_mod_cast hdegS s))
      exact hrem_nat _ _ (hdegS s) ⟨le_trans hge1 h1, h2⟩
    have hdegT' : ∀ t : T, k ≤ ∑ a ∈ inArcs D {Sum.inr t}, w' a := by
      intro t
      have hsub : ∑ a ∈ inArcs D {Sum.inr t}, w' a =
          (∑ a ∈ inArcs D {Sum.inr t}, w a) - ∑ a ∈ inArcs D {Sum.inr t}, f_nat a := by
        have hadd : (∑ a ∈ inArcs D {Sum.inr t}, w' a) + ∑ a ∈ inArcs D {Sum.inr t}, f_nat a =
            ∑ a ∈ inArcs D {Sum.inr t}, w a := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hf_le a)
        omega
      rw [hsub]
      have ⟨h1, h2⟩ := hf_div (Sum.inr t)
      rw [hdiv_xT t, hdiv_fT t] at h1 h2
      have hle_neg1 : ⌈-(((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ))⌉ ≤ (-1 : ℤ) :=
        Int.ceil_le.mpr (by
          have : (1 : ℚ) ≤ ((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ) :=
            (one_le_div hK_qpos).mpr (by exact_mod_cast hdegT t)
          linarith)
      have hfl_neg : -⌈((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ)⌉ =
          ⌊-(((∑ a ∈ inArcs D {Sum.inr t}, w a : ℕ) : ℚ) / (K : ℚ))⌋ := by
        rw [Int.floor_neg]
      exact hrem_nat _ _ (hdegT t) ⟨by omega, by omega⟩
    rcases ih w' hdegS' hdegT' with ⟨J', hJ', hcap'⟩
    refine ⟨Fin.cases (motive := fun _ => Finset A) J₁ J', fun i => ?_, fun a => ?_⟩
    · refine Fin.cases ?_ ?_ i
      · exact hJ₁
      · intro j; exact hJ' j
    · rw [Fin.sum_univ_succ]
      have htail : (∑ j : Fin k, if a ∈ Fin.cases (motive := fun _ => Finset A) J₁ J' j.succ
          then 1 else 0) = ∑ j : Fin k, if a ∈ J' j then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases h : a ∈ J' j <;> simp [h]
      rw [htail]
      have h1 : (if a ∈ Fin.cases (motive := fun _ => Finset A) J₁ J' 0 then 1 else 0) ≤
          f_nat a := by
        simp only [Fin.cases_zero, J₁, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with h <;> omega
      have h2 := hcap' a
      have hle := hf_le a
      dsimp only [w'] at h2
      omega


end FlowRoundingAndPeeling

/-! ## Section 5: Edmonds's Arborescence Packing & Master Circular `r`-Flow Packer -/

section EdmondsInCap

variable {V B : Type*} [DecidableEq V] [Fintype B] [DecidableEq B]

/-- Total capacity entering a vertex subset `W`: `cap(δ⁻(W))`. -/
def inCap (H : MultiDigraph V B) (cap : B → ℕ) (W : Finset V) : ℕ :=
  ∑ b ∈ inArcs H W, cap b

/-- In-cut capacity is submodular on `2^V`:
`cap(δ⁻(X ∪ Y)) + cap(δ⁻(X ∩ Y)) ≤ cap(δ⁻(X)) + cap(δ⁻(Y))`. -/
theorem inCap_submodular (H : MultiDigraph V B) (cap : B → ℕ) (X Y : Finset V) :
    inCap H cap (X ∪ Y) + inCap H cap (X ∩ Y) ≤ inCap H cap X + inCap H cap Y := by
  have hrew : ∀ W : Finset V, inCap H cap W =
      ∑ b : B, (if b ∈ inArcs H W then 1 else 0) * cap b := by
    intro W
    calc inCap H cap W
        = ∑ b ∈ Finset.univ.filter (fun b => b ∈ inArcs H W), cap b := by
          rw [inCap]; congr 1; ext b; simp
      _ = ∑ b : B, if b ∈ inArcs H W then cap b else 0 := Finset.sum_filter _ _
      _ = ∑ b : B, (if b ∈ inArcs H W then 1 else 0) * cap b :=
          Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  rw [hrew (X ∪ Y), hrew (X ∩ Y), hrew X, hrew Y, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← add_mul, ← add_mul]
  refine Nat.mul_le_mul_right (cap b) ?_
  by_cases hs1 : H.src b ∈ X <;> by_cases hs2 : H.src b ∈ Y <;>
    by_cases ht1 : H.tgt b ∈ X <;> by_cases ht2 : H.tgt b ∈ Y <;>
    simp [hs1, hs2, ht1, ht2]

end EdmondsInCap

/-- Directed reachability from `r` to `v` using arcs of `T`. -/
def ArbReach {V B : Type*} (H : MultiDigraph V B) (T : Finset B) (r v : V) : Prop :=
  Relation.ReflTransGen (fun u w => ∃ b ∈ T, H.src b = u ∧ H.tgt b = w) r v

lemma arbReach_mono {V B : Type*} {H : MultiDigraph V B} {T T' : Finset B} (hsub : T ⊆ T')
    {u v : V} (h : ArbReach H T u v) : ArbReach H T' u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨b, hbT, h1, h2⟩
    exact Relation.ReflTransGen.tail ih ⟨b, hsub hbT, h1, h2⟩

section EdmondsArborescence

variable {V B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- A spanning out-arborescence rooted at `r`: every vertex is reachable from `r` via `T` and
`|T| + 1 = |V|`. -/
def IsSpanningOutArb (H : MultiDigraph V B) (r : V) (T : Finset B) : Prop :=
  (∀ v : V, ArbReach H T r v) ∧ T.card + 1 = Fintype.card V

/-- Every spanning out-arborescence rooted at `r` enters every nonempty `W ⊆ V \ {r}`. -/
lemma isSpanningOutArb_enters_cut {H : MultiDigraph V B} {r : V} {T : Finset B}
    (hT : IsSpanningOutArb H r T) {W : Finset V} (hW : W.Nonempty) (hr : r ∉ W) :
    (T ∩ inArcs H W).Nonempty := by
  have haux : ∀ u v : V, ArbReach H T u v → u ∉ W → v ∈ W → (T ∩ inArcs H W).Nonempty := by
    intro u v hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl => intro hu hv; exact (hu hv).elim
    | @head a c hstep _ ih =>
      intro ha hv
      by_cases hc : c ∈ W
      · rcases hstep with ⟨b, hbT, hsrc, htgt⟩
        exact ⟨b, Finset.mem_inter.mpr ⟨hbT, mem_inArcs.mpr ⟨hsrc.symm ▸ ha, htgt.symm ▸ hc⟩⟩⟩
      · exact ih hc hv
  rcases hW with ⟨v, hv⟩
  exact haux r v (hT.1 v) hr hv

/-- **Lovász's (1976) Submodular-Peeling Step for Edmonds's Arborescence Theorem:**
Given `k ≥ 1` and `inCap H cap W ≥ k` for every nonempty `W ⊆ V \ {r}`, there exists a spanning
out-arborescence `T` rooted at `r` with `1 ≤ cap b` on `T` whose removal leaves
`inCap H (cap - 1_T) W ≥ k - 1` on every nonempty `W ⊆ V \ {r}`. -/
lemma edmonds_peel_one (H : MultiDigraph V B) (cap : B → ℕ) (r : V) {k : ℕ} (hk : 1 ≤ k)
    (hcut : ∀ W : Finset V, W.Nonempty → r ∉ W → k ≤ inCap H cap W) :
    ∃ T : Finset B,
      IsSpanningOutArb H r T ∧
      (∀ b ∈ T, 1 ≤ cap b) ∧
      (∀ W : Finset V, W.Nonempty → r ∉ W →
        k - 1 ≤ inCap H (fun b => cap b - if b ∈ T then 1 else 0) W) := by
  classical
  let Good : Finset V → Finset B → Prop := fun S T =>
    r ∈ S ∧
    (∀ v ∈ S, ArbReach H T r v) ∧
    (∀ b ∈ T, H.src b ∈ S ∧ H.tgt b ∈ S ∧ 1 ≤ cap b) ∧
    T.card + 1 = S.card ∧
    (∀ W : Finset V, W.Nonempty → r ∉ W →
      k - 1 ≤ inCap H (fun b => cap b - if b ∈ T then 1 else 0) W)
  have hgrow : ∀ (n : ℕ) (S : Finset V) (T : Finset B),
      Good S T → Fintype.card V - S.card = n →
      ∃ T_full : Finset B,
        IsSpanningOutArb H r T_full ∧
        (∀ b ∈ T_full, 1 ≤ cap b) ∧
        (∀ W : Finset V, W.Nonempty → r ∉ W →
          k - 1 ≤ inCap H (fun b => cap b - if b ∈ T_full then 1 else 0) W) := by
    intro n
    induction n with
    | zero =>
      intro S T ⟨_, hreach, hTcap, hcard, hres⟩ hzero
      have hS_le : S.card ≤ Fintype.card V := Finset.card_le_univ S
      have hS_eq : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
      refine ⟨T, ⟨fun v => hreach v (hS_eq ▸ Finset.mem_univ v), by rw [hcard, hS_eq, Finset.card_univ]⟩,
        fun b hb => (hTcap b hb).2.2, hres⟩
    | succ n ih =>
      intro S T hG hdiff
      rcases hG with ⟨hrS, hreach, hTcap, hcard, hres⟩
      let cap' : B → ℕ := fun b => cap b - if b ∈ T then 1 else 0
      let IsCrit : Finset V → Prop := fun W => r ∉ W ∧ (W \ S).Nonempty ∧ inCap H cap' W = k - 1
      have hextend : ∀ e : B, H.src e ∈ S → H.tgt e ∉ S → 1 ≤ cap e →
          (∀ W : Finset V, IsCrit W → e ∉ inArcs H W) →
          ∃ T_full : Finset B,
            IsSpanningOutArb H r T_full ∧
            (∀ b ∈ T_full, 1 ≤ cap b) ∧
            (∀ W : Finset V, W.Nonempty → r ∉ W →
              k - 1 ≤ inCap H (fun b => cap b - if b ∈ T_full then 1 else 0) W) := by
        intro e hsrcS htgtS hcap_e hsafe
        let S' : Finset V := insert (H.tgt e) S
        let T' : Finset B := insert e T
        have he_notT : e ∉ T := fun h => htgtS (hTcap e h).2.1
        have hG' : Good S' T' := by
          refine ⟨Finset.mem_insert_of_mem hrS, ?_, ?_, ?_, ?_⟩
          · intro v hv
            have hTsub : T ⊆ T' := Finset.subset_insert e T
            rcases Finset.mem_insert.mp hv with rfl | hvS
            · exact Relation.ReflTransGen.tail (arbReach_mono hTsub (hreach (H.src e) hsrcS))
                ⟨e, Finset.mem_insert_self e T, rfl, rfl⟩
            · exact arbReach_mono hTsub (hreach v hvS)
          · intro b hb
            rcases Finset.mem_insert.mp hb with rfl | hbT
            · exact ⟨Finset.mem_insert_of_mem hsrcS, Finset.mem_insert_self _ _, hcap_e⟩
            · have ⟨h1, h2, h3⟩ := hTcap b hbT
              exact ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, h3⟩
          · rw [Finset.card_insert_of_notMem he_notT, Finset.card_insert_of_notMem htgtS]
            omega
          · intro W hWne hrW
            let cap'' : B → ℕ := fun b => cap b - if b ∈ T' then 1 else 0
            have hcap''_ne : ∀ b : B, b ≠ e → cap'' b = cap' b := by
              intro b hne
              simp [cap'', cap', T', hne]
            by_cases heW : e ∈ inArcs H W
            · have hWS_ne : (W \ S).Nonempty :=
                ⟨H.tgt e, Finset.mem_sdiff.mpr ⟨(mem_inArcs.mp heW).2, htgtS⟩⟩
              have hnot_crit : ¬ IsCrit W := fun hc => hsafe W hc heW
              have hge_k : k ≤ inCap H cap' W := by
                have hge : k - 1 ≤ inCap H cap' W := hres W hWne hrW
                have hne : inCap H cap' W ≠ k - 1 := fun hEq => hnot_crit ⟨hrW, hWS_ne, hEq⟩
                omega
              have hcap_diff : inCap H cap' W ≤ inCap H cap'' W + 1 := by
                have hsplit1 : inCap H cap' W = cap' e + ∑ b ∈ (inArcs H W).erase e, cap' b := by
                  rw [inCap, Finset.add_sum_erase _ _ heW]
                have hsplit2 : inCap H cap'' W = cap'' e + ∑ b ∈ (inArcs H W).erase e, cap'' b := by
                  rw [inCap, Finset.add_sum_erase _ _ heW]
                have hsum_eq : ∑ b ∈ (inArcs H W).erase e, cap'' b =
                    ∑ b ∈ (inArcs H W).erase e, cap' b :=
                  Finset.sum_congr rfl fun b hb => hcap''_ne b (Finset.mem_erase.mp hb).1
                have he_diff : cap' e ≤ cap'' e + 1 := by
                  simp only [cap', cap'', T', he_notT, Finset.mem_insert_self, ↓reduceIte,
                    Nat.sub_zero]
                  omega
                omega
              change k - 1 ≤ inCap H cap'' W
              omega
            · have hEq : inCap H cap'' W = inCap H cap' W := by
                refine Finset.sum_congr rfl fun b hb => hcap''_ne b (fun h => heW (h ▸ hb))
              rw [hEq]
              exact hres W hWne hrW
        have hdiff' : Fintype.card V - S'.card = n := by
          rw [Finset.card_insert_of_notMem htgtS]
          omega
        exact ih S' T' hG' hdiff'
      by_cases hex_crit : ∃ W : Finset V, IsCrit W
      · let C : Finset (Finset V) := Finset.univ.filter IsCrit
        have hC_ne : C.Nonempty := by
          rcases hex_crit with ⟨W, hW⟩
          exact ⟨W, Finset.mem_filter.mpr ⟨Finset.mem_univ W, hW⟩⟩
        rcases Finset.exists_min_image C Finset.card hC_ne with ⟨W₀, hW₀C, hW₀min⟩
        have hW₀ : IsCrit W₀ := (Finset.mem_filter.mp hW₀C).2
        rcases hW₀ with ⟨hrW₀, hW₀S_ne, hW₀_tight⟩
        have hrW₀S : r ∉ W₀ \ S := fun h => hrW₀ (Finset.mem_sdiff.mp h).1
        -- No arc of `T` enters `W₀ \ S`, so `inCap H cap' (W₀ \ S) = inCap H cap (W₀ \ S) ≥ k`.
        have hnoT : inCap H cap' (W₀ \ S) = inCap H cap (W₀ \ S) := by
          refine Finset.sum_congr rfl fun b hb => ?_
          have hb_notT : b ∉ T := fun h =>
            (Finset.mem_sdiff.mp (mem_inArcs.mp hb).2).2 (hTcap b h).2.1
          simp [cap', hb_notT]
        have hge_k : k ≤ inCap H cap' (W₀ \ S) := hnoT.symm ▸ hcut (W₀ \ S) hW₀S_ne hrW₀S
        let cross : Finset B :=
          Finset.univ.filter fun b => H.src b ∈ W₀ ∩ S ∧ H.tgt b ∈ W₀ \ S
        have hsub_in : inArcs H (W₀ \ S) ⊆ inArcs H W₀ ∪ cross := by
          intro b hb
          simp only [mem_inArcs, Finset.mem_sdiff] at hb
          by_cases hsW₀ : H.src b ∈ W₀
          · have hsS : H.src b ∈ S := by
              by_contra hns; exact hb.1 ⟨hsW₀, hns⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ b, Finset.mem_inter.mpr ⟨hsW₀, hsS⟩, Finset.mem_sdiff.mpr hb.2⟩)
          · exact Finset.mem_union_left _ (mem_inArcs.mpr ⟨hsW₀, hb.2.1⟩)
        have hle_split : inCap H cap' (W₀ \ S) ≤ inCap H cap' W₀ + ∑ b ∈ cross, cap' b := by
          calc inCap H cap' (W₀ \ S)
              ≤ ∑ b ∈ inArcs H W₀ ∪ cross, cap' b :=
                Finset.sum_le_sum_of_subset hsub_in
            _ ≤ inCap H cap' W₀ + ∑ b ∈ cross, cap' b := by
                have hu := Finset.sum_union_inter (s₁ := inArcs H W₀) (s₂ := cross) (f := cap')
                dsimp only [inCap]
                omega
        have hcross_pos : 0 < ∑ b ∈ cross, cap' b := by omega
        have hex_e : ∃ e ∈ cross, 0 < cap' e := by
          by_contra hnot
          have h0 : ∑ b ∈ cross, cap' b = 0 := Finset.sum_eq_zero fun b hb => by
            by_contra hne; exact hnot ⟨b, hb, Nat.pos_of_ne_zero hne⟩
          omega
        rcases hex_e with ⟨e, he_cross, he_pos⟩
        simp only [cross, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          Finset.mem_sdiff] at he_cross
        have hcap_e : 1 ≤ cap e := by dsimp [cap'] at he_pos; omega
        refine hextend e he_cross.1.2 he_cross.2.2 hcap_e ?_
        -- Prove `e` is safe via submodularity of `inCap H cap'` and minimality of `W₀`.
        intro W₁ ⟨hrW₁, _, hW₁_tight⟩ heW₁
        rw [mem_inArcs] at heW₁
        have hr_union : r ∉ W₀ ∪ W₁ := by simp [hrW₀, hrW₁]
        have hr_inter : r ∉ W₀ ∩ W₁ := by simp [hrW₀]
        have hne_interS : ((W₀ ∩ W₁) \ S).Nonempty :=
          ⟨H.tgt e, Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨he_cross.2.1, heW₁.2⟩, he_cross.2.2⟩⟩
        have hne_inter : (W₀ ∩ W₁).Nonempty := hne_interS.mono Finset.sdiff_subset
        have hne_union : (W₀ ∪ W₁).Nonempty :=
          hne_inter.mono (Finset.Subset.trans Finset.inter_subset_left Finset.subset_union_left)
        have hsubmod := inCap_submodular H cap' W₀ W₁
        have hge_u : k - 1 ≤ inCap H cap' (W₀ ∪ W₁) := hres (W₀ ∪ W₁) hne_union hr_union
        have hge_i : k - 1 ≤ inCap H cap' (W₀ ∩ W₁) := hres (W₀ ∩ W₁) hne_inter hr_inter
        have htight_i : inCap H cap' (W₀ ∩ W₁) = k - 1 := by omega
        have hcrit_i : IsCrit (W₀ ∩ W₁) := ⟨hr_inter, hne_interS, htight_i⟩
        have hle_card : W₀.card ≤ (W₀ ∩ W₁).card :=
          hW₀min (W₀ ∩ W₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcrit_i⟩)
        have hlt_card : (W₀ ∩ W₁).card < W₀.card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun hEq => ?_⟩)
          have hmem : H.src e ∈ W₀ ∩ W₁ := hEq.symm ▸ he_cross.1.1
          exact heW₁.1 (Finset.mem_inter.mp hmem).2
        omega
      · -- No critical set exists: any arc leaving `S` with positive capacity is safe.
        have hSc_ne : Sᶜ.Nonempty := by
          have hS_ne_univ : S ≠ Finset.univ := fun h => by
            rw [h, Finset.card_univ] at hdiff; omega
          rcases exists_not_mem_of_ne_univ hS_ne_univ with ⟨v, hv⟩
          exact ⟨v, Finset.mem_compl.mpr hv⟩
        have hr_Sc : r ∉ Sᶜ := by simp [hrS]
        have hpos : 0 < inCap H cap Sᶜ := lt_of_lt_of_le hk (hcut Sᶜ hSc_ne hr_Sc)
        have hex_e : ∃ e ∈ inArcs H Sᶜ, 0 < cap e := by
          by_contra hnot
          have h0 : inCap H cap Sᶜ = 0 := Finset.sum_eq_zero fun b hb => by
            by_contra hne; exact hnot ⟨b, hb, Nat.pos_of_ne_zero hne⟩
          omega
        rcases hex_e with ⟨e, he_in, he_pos⟩
        rw [mem_inArcs, Finset.mem_compl, Finset.mem_compl, not_not] at he_in
        exact hextend e he_in.1 he_in.2 he_pos (fun W hW => (hex_crit ⟨W, hW⟩).elim)
  have hG0 : Good {r} ∅ := by
    refine ⟨Finset.mem_singleton_self r, ?_, fun b hb => (Finset.notMem_empty b hb).elim,
      by simp, fun W hW hr => ?_⟩
    · intro v hv
      rw [Finset.mem_singleton.mp hv]
      exact Relation.ReflTransGen.refl
    · have hEq : inCap H (fun b => cap b - if b ∈ (∅ : Finset B) then 1 else 0) W =
          inCap H cap W := by simp [inCap]
      rw [hEq]
      have := hcut W hW hr
      omega
  exact hgrow (Fintype.card V - ({r} : Finset V).card) {r} ∅ hG0 rfl

/-- **Edmonds's Disjoint Spanning Out-Arborescence Theorem (1973) — Unconditional Capacitated Form:**
If `inCap H cap W ≥ m` for every nonempty `W ⊆ V \ {r}`, then `(H, cap)` packs `m` spanning
out-arborescences rooted at `r`. -/
theorem edmonds_arborescence_packing (H : MultiDigraph V B) (r : V) :
    ∀ (m : ℕ) (cap : B → ℕ),
      (∀ W : Finset V, W.Nonempty → r ∉ W → m ≤ inCap H cap W) →
      ∃ T : Fin m → Finset B,
        (∀ i, IsSpanningOutArb H r (T i)) ∧
        (∀ b : B, (∑ i : Fin m, if b ∈ T i then 1 else 0) ≤ cap b) := by
  intro m
  induction m with
  | zero =>
    intro cap _
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
  | succ m ih =>
    intro cap hcut
    rcases edmonds_peel_one H cap r (Nat.succ_pos m) hcut with ⟨T₀, hT₀, hcap₀, hres⟩
    let cap' : B → ℕ := fun b => cap b - if b ∈ T₀ then 1 else 0
    rcases ih cap' (fun W hW hr => by simpa using hres W hW hr) with ⟨T', hT', hcap'⟩
    refine ⟨Fin.cases (motive := fun _ => Finset B) T₀ T', fun i => ?_, fun b => ?_⟩
    · refine Fin.cases ?_ ?_ i
      · exact hT₀
      · intro j; exact hT' j
    · rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin m, if b ∈ Fin.cases (motive := fun _ => Finset B) T₀ T' i.succ
          then 1 else 0) = ∑ i : Fin m, if b ∈ T' i then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => by by_cases h : b ∈ T' j <;> simp [h]
      rw [htail]
      simp only [Fin.cases_zero]
      have h2 := hcap' b
      dsimp only [cap'] at h2
      by_cases hb : b ∈ T₀
      · have h1 := hcap₀ b hb
        simp only [hb, ↓reduceIte] at h2 ⊢
        omega
      · simp only [hb, ↓reduceIte, Nat.sub_zero] at h2 ⊢
        omega

end EdmondsArborescence

section CircularFlowPacker

variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- **Dual Auxiliary Digraph Packer:**
Given any root `v₀` and capacity split `w_pos + w_neg ≤ w` such that `w_pos` covers all dicuts
containing `v₀` to depth `≥ m` and `w_neg` covers all dicuts omitting `v₀` to depth `≥ m`,
`(D, w)` packs `m` capacitated dijoins unconditionally via Edmonds on `(H₁, H₂)`. -/
theorem dual_aux_edmonds_packing (D : MultiDigraph V A) (w w_pos w_neg : A → ℕ)
    (v₀ : V) (m : ℕ)
    (hsplit : ∀ a : A, w_pos a + w_neg a ≤ w a)
    (hpos : ∀ U : Finset V, IsDicutShore D U → v₀ ∈ U → m ≤ cutCap D w_pos U)
    (hneg : ∀ U : Finset V, IsDicutShore D U → v₀ ∉ U → m ≤ cutCap D w_neg U) :
    HasDijoinPacking D w m := by
  -- Auxiliary `H₁`: reversed arcs with capacity `w_neg`, plus free forward arcs with capacity `m`.
  let H₁ : MultiDigraph V (A ⊕ A) :=
    { src := Sum.elim D.tgt D.src
      tgt := Sum.elim D.src D.tgt
      loopless := fun e => by rcases e with a | a; exact (D.loopless a).symm; exact D.loopless a }
  let cap₁ : A ⊕ A → ℕ := Sum.elim w_neg (fun _ => m)
  have hcut₁ : ∀ W : Finset V, W.Nonempty → v₀ ∉ W → m ≤ inCap H₁ cap₁ W := by
    intro W hW hv₀
    by_cases hin : (inArcs D W).Nonempty
    · rcases hin with ⟨a, ha⟩
      have hmem : Sum.inr a ∈ inArcs H₁ W := by simpa [H₁] using ha
      calc m = cap₁ (Sum.inr a) := rfl
        _ ≤ inCap H₁ cap₁ W := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hin
      have hU : IsDicutShore D W := ⟨hW, fun h => hv₀ (h ▸ Finset.mem_univ v₀), hin⟩
      have hsub : (dicut D W).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ inArcs H₁ W := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
        rw [mem_outArcs] at ha
        exact mem_inArcs.mpr ⟨ha.2, ha.1⟩
      calc m ≤ cutCap D w_neg W := hneg W hU hv₀
        _ = ∑ e ∈ (dicut D W).map ⟨Sum.inl, Sum.inl_injective⟩, cap₁ e := by simp [cutCap, cap₁]
        _ ≤ inCap H₁ cap₁ W := Finset.sum_le_sum_of_subset hsub
  -- Auxiliary `H₂`: forward arcs with capacity `w_pos`, plus free reversed arcs with capacity `m`.
  let H₂ : MultiDigraph V (A ⊕ A) :=
    { src := Sum.elim D.src D.tgt
      tgt := Sum.elim D.tgt D.src
      loopless := fun e => by rcases e with a | a; exact D.loopless a; exact (D.loopless a).symm }
  let cap₂ : A ⊕ A → ℕ := Sum.elim w_pos (fun _ => m)
  have hcut₂ : ∀ W' : Finset V, W'.Nonempty → v₀ ∉ W' → m ≤ inCap H₂ cap₂ W' := by
    intro W' hW' hv₀
    let W : Finset V := W'ᶜ
    have hv₀W : v₀ ∈ W := Finset.mem_compl.mpr hv₀
    have hW_ne : W.Nonempty := ⟨v₀, hv₀W⟩
    have hW_prop : W ≠ Finset.univ := fun h => by
      rcases hW' with ⟨v, hv⟩
      have hmem : v ∈ W := h ▸ Finset.mem_univ v
      exact (Finset.mem_compl.mp hmem) hv
    by_cases hin : (inArcs D W).Nonempty
    · rcases hin with ⟨a, ha⟩
      rw [mem_inArcs, Finset.mem_compl, Finset.mem_compl, not_not] at ha
      have hmem : Sum.inr a ∈ inArcs H₂ W' :=
        mem_inArcs.mpr ⟨fun h => ha.2 h, ha.1⟩
      calc m = cap₂ (Sum.inr a) := rfl
        _ ≤ inCap H₂ cap₂ W' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hin
      have hU : IsDicutShore D W := ⟨hW_ne, hW_prop, hin⟩
      have hsub : (dicut D W).map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ inArcs H₂ W' := by
        intro e he
        rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
        rw [mem_outArcs, Finset.mem_compl, Finset.mem_compl, not_not] at ha
        exact mem_inArcs.mpr ⟨ha.1, ha.2⟩
      calc m ≤ cutCap D w_pos W := hpos W hU hv₀W
        _ = ∑ e ∈ (dicut D W).map ⟨Sum.inl, Sum.inl_injective⟩, cap₂ e := by simp [cutCap, cap₂]
        _ ≤ inCap H₂ cap₂ W' := Finset.sum_le_sum_of_subset hsub
  rcases edmonds_arborescence_packing H₁ v₀ m cap₁ hcut₁ with ⟨T₁, hT₁, hcap₁⟩
  rcases edmonds_arborescence_packing H₂ v₀ m cap₂ hcut₂ with ⟨T₂, hT₂, hcap₂⟩
  let J₁ : Fin m → Finset A := fun i => Finset.univ.filter fun a => Sum.inl a ∈ T₁ i
  let J₂ : Fin m → Finset A := fun i => Finset.univ.filter fun a => Sum.inl a ∈ T₂ i
  refine ⟨fun i => J₁ i ∪ J₂ i, fun i U hU => ?_, fun a => ?_⟩
  · by_cases hv₀ : v₀ ∈ U
    · have hUc_ne : Uᶜ.Nonempty := by
        rcases exists_not_mem_of_ne_univ hU.2.1 with ⟨v, hv⟩
        exact ⟨v, Finset.mem_compl.mpr hv⟩
      have hv₀c : v₀ ∉ Uᶜ := by simp [hv₀]
      rcases isSpanningOutArb_enters_cut (hT₂ i) hUc_ne hv₀c with ⟨e, he⟩
      rw [Finset.mem_inter, mem_inArcs] at he
      rcases e with a | a
      · simp only [H₂, Sum.elim_inl, Finset.mem_compl, not_not] at he
        exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (by simp [J₂, he.1]),
          mem_outArcs.mpr ⟨he.2.1, he.2.2⟩⟩⟩
      · exfalso
        simp only [H₂, Sum.elim_inr, Finset.mem_compl, not_not] at he
        have ha : a ∈ inArcs D U := mem_inArcs.mpr ⟨he.2.2, he.2.1⟩
        rw [hU.2.2] at ha
        exact Finset.notMem_empty a ha
    · rcases isSpanningOutArb_enters_cut (hT₁ i) hU.1 hv₀ with ⟨e, he⟩
      rw [Finset.mem_inter, mem_inArcs] at he
      rcases e with a | a
      · simp only [H₁, Sum.elim_inl] at he
        exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (by simp [J₁, he.1]),
          mem_outArcs.mpr ⟨he.2.2, he.2.1⟩⟩⟩
      · exfalso
        simp only [H₁, Sum.elim_inr] at he
        have ha : a ∈ inArcs D U := mem_inArcs.mpr he.2
        rw [hU.2.2] at ha
        exact Finset.notMem_empty a ha
  · calc (∑ i : Fin m, if a ∈ J₁ i ∪ J₂ i then 1 else 0)
        ≤ ∑ i : Fin m, ((if a ∈ J₁ i then 1 else 0) + (if a ∈ J₂ i then 1 else 0)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h1 : a ∈ J₁ i <;> by_cases h2 : a ∈ J₂ i <;> simp [h1, h2]
      _ = (∑ i : Fin m, if a ∈ J₁ i then 1 else 0) +
          (∑ i : Fin m, if a ∈ J₂ i then 1 else 0) := Finset.sum_add_distrib
      _ ≤ w_neg a + w_pos a := by
          have h1 : (∑ i : Fin m, if a ∈ J₁ i then 1 else 0) ≤ w_neg a := by
            simpa [J₁, cap₁] using hcap₁ (Sum.inl a)
          have h2 : (∑ i : Fin m, if a ∈ J₂ i then 1 else 0) ≤ w_pos a := by
            simpa [J₂, cap₂] using hcap₂ (Sum.inl a)
          omega
      _ ≤ w a := by have := hsplit a; omega


/-- A rational circulation satisfies `div D φ v = 0` at every vertex `v`. -/
def IsCirculation (D : MultiDigraph V A) (φ : A → ℚ) : Prop :=
  ∀ v : V, div D φ v = 0

/-- **Master Asymmetric Circular-Flow Exact-Ceiling Packer:**
Given a circulation `φ` with `w(a) ≤ φ(a) ≤ a₊ w(a)` on `A⁺ = {φ > 0}`,
`w(a) ≤ -φ(a) ≤ a₋ w(a)` on `A⁻ = {φ < 0}`, and `w(a) = 0` on `{φ = 0}`,
for any root `v₀` with `τ₁ ≤ cutCap D w U` (`v₀ ∈ U`) and `τ₀ ≤ cutCap D w U` (`v₀ ∉ U`),
`(D, w)` packs `min(⌈τ₁ / (a₊ + 1)⌉, ⌈τ₀ / (a₋ + 1)⌉)` capacitated dijoins unconditionally. -/
theorem master_asymmetric_circular_flow_packing {D : MultiDigraph V A} (w : A → ℕ)
    (φ : A → ℚ) (hcirc : IsCirculation D φ) (a_pos a_neg : ℚ)
    (ha_pos : 0 ≤ a_pos) (ha_neg : 0 ≤ a_neg)
    (hφ_pos : ∀ a : A, 0 < φ a → (w a : ℚ) ≤ φ a ∧ φ a ≤ a_pos * (w a : ℚ))
    (hφ_neg : ∀ a : A, φ a < 0 → (w a : ℚ) ≤ -φ a ∧ -φ a ≤ a_neg * (w a : ℚ))
    (hφ_zero : ∀ a : A, φ a = 0 → w a = 0)
    (v₀ : V) (τ₁ τ₀ : ℕ)
    (hτ₁ : ∀ U : Finset V, IsDicutShore D U → v₀ ∈ U → τ₁ ≤ cutCap D w U)
    (hτ₀ : ∀ U : Finset V, IsDicutShore D U → v₀ ∉ U → τ₀ ≤ cutCap D w U) :
    HasDijoinPacking D w
      (min (⌈(τ₁ : ℚ) / (a_pos + 1)⌉.toNat) (⌈(τ₀ : ℚ) / (a_neg + 1)⌉.toNat)) := by
  let w_pos : A → ℕ := fun a => if 0 < φ a then w a else 0
  let w_neg : A → ℕ := fun a => if φ a < 0 then w a else 0
  have hsplit_eq : ∀ a : A, w_pos a + w_neg a = w a := by
    intro a
    rcases lt_trichotomy (φ a) 0 with hlt | heq | hgt
    · have hnot : ¬ (0 < φ a) := not_lt.mpr hlt.le
      simp [w_pos, w_neg, hlt, hnot]
    · simp [w_pos, w_neg, heq, hφ_zero a heq]
    · have hnot : ¬ (φ a < 0) := not_lt.mpr hgt.le
      simp [w_pos, w_neg, hgt, hnot]
  have hcut_split : ∀ U : Finset V, IsDicutShore D U →
      ((cutCap D w U : ℕ) : ℚ) ≤ (a_pos + 1) * ((cutCap D w_pos U : ℕ) : ℚ) ∧
      ((cutCap D w U : ℕ) : ℚ) ≤ (a_neg + 1) * ((cutCap D w_neg U : ℕ) : ℚ) := by
    intro U hU
    have hsum_zero : ∑ a ∈ dicut D U, φ a = 0 := by
      rw [← sum_div_dicutShore D φ hU.2.2]
      exact Finset.sum_eq_zero fun v _ => hcirc v
    let P : Finset A := (dicut D U).filter fun a => 0 < φ a
    let N : Finset A := (dicut D U).filter fun a => φ a < 0
    have hsum_P_eq_N : ∑ a ∈ P, φ a = ∑ a ∈ N, (-φ a) := by
      have hdecomp : ∑ a ∈ dicut D U, φ a =
          (∑ a ∈ P, φ a) + (∑ a ∈ N, φ a) := by
        have hpart : ∑ a ∈ dicut D U, φ a =
            ∑ a ∈ dicut D U, ((if 0 < φ a then φ a else 0) + (if φ a < 0 then φ a else 0)) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rcases lt_trichotomy (φ a) 0 with hlt | heq | hgt
          · have hnot : ¬ (0 < φ a) := not_lt.mpr hlt.le
            simp [hlt, hnot]
          · simp [heq]
          · have hnot : ¬ (φ a < 0) := not_lt.mpr hgt.le
            simp [hgt, hnot]
        rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      rw [hsum_zero] at hdecomp
      rw [Finset.sum_neg_distrib]
      linarith
    have hP_cap : ((cutCap D w_pos U : ℕ) : ℚ) = ∑ a ∈ P, (w a : ℚ) := by
      dsimp only [cutCap, w_pos, P]
      rw [Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    have hN_cap : ((cutCap D w_neg U : ℕ) : ℚ) = ∑ a ∈ N, (w a : ℚ) := by
      dsimp only [cutCap, w_neg, N]
      rw [Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
    have htot : ((cutCap D w U : ℕ) : ℚ) =
        ((cutCap D w_pos U : ℕ) : ℚ) + ((cutCap D w_neg U : ℕ) : ℚ) := by
      have hnat : cutCap D w U = cutCap D w_pos U + cutCap D w_neg U := by
        rw [cutCap, cutCap, cutCap, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => (hsplit_eq a).symm
      rw [hnat]; push_cast; rfl
    have hP_lo : ∑ a ∈ P, (w a : ℚ) ≤ ∑ a ∈ P, φ a :=
      Finset.sum_le_sum fun a ha => (hφ_pos a (Finset.mem_filter.mp ha).2).1
    have hP_hi : ∑ a ∈ P, φ a ≤ a_pos * ∑ a ∈ P, (w a : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => (hφ_pos a (Finset.mem_filter.mp ha).2).2
    have hN_lo : ∑ a ∈ N, (w a : ℚ) ≤ ∑ a ∈ N, (-φ a) :=
      Finset.sum_le_sum fun a ha => (hφ_neg a (Finset.mem_filter.mp ha).2).1
    have hN_hi : ∑ a ∈ N, (-φ a) ≤ a_neg * ∑ a ∈ N, (w a : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a ha => (hφ_neg a (Finset.mem_filter.mp ha).2).2
    rw [htot, hP_cap, hN_cap]
    constructor <;> linarith
  refine dual_aux_edmonds_packing D w w_pos w_neg v₀ _ (fun a => (hsplit_eq a).le) ?_ ?_
  · intro U hU hv₀
    have h1 := (hcut_split U hU).1
    have hden : (0 : ℚ) < a_pos + 1 := by linarith
    have hdiv_le : (τ₁ : ℚ) / (a_pos + 1) ≤ (cutCap D w_pos U : ℚ) := by
      rw [div_le_iff₀ hden]
      have hτ : (τ₁ : ℚ) ≤ (cutCap D w U : ℚ) := by exact_mod_cast hτ₁ U hU hv₀
      linarith
    have hceil_le : ⌈(τ₁ : ℚ) / (a_pos + 1)⌉ ≤ (cutCap D w_pos U : ℤ) :=
      Int.ceil_le.mpr (by simpa using hdiv_le)
    have hnat_le : ⌈(τ₁ : ℚ) / (a_pos + 1)⌉.toNat ≤ cutCap D w_pos U := by
      have : (⌈(τ₁ : ℚ) / (a_pos + 1)⌉.toNat : ℤ) ≤ (cutCap D w_pos U : ℤ) := by omega
      exact Int.ofNat_le.mp this
    exact le_trans (min_le_left _ _) hnat_le
  · intro U hU hv₀
    have h2 := (hcut_split U hU).2
    have hden : (0 : ℚ) < a_neg + 1 := by linarith
    have hdiv_le : (τ₀ : ℚ) / (a_neg + 1) ≤ (cutCap D w_neg U : ℚ) := by
      rw [div_le_iff₀ hden]
      have hτ : (τ₀ : ℚ) ≤ (cutCap D w U : ℚ) := by exact_mod_cast hτ₀ U hU hv₀
      linarith
    have hceil_le : ⌈(τ₀ : ℚ) / (a_neg + 1)⌉ ≤ (cutCap D w_neg U : ℤ) :=
      Int.ceil_le.mpr (by simpa using hdiv_le)
    have hnat_le : ⌈(τ₀ : ℚ) / (a_neg + 1)⌉.toNat ≤ cutCap D w_neg U := by
      have : (⌈(τ₀ : ℚ) / (a_neg + 1)⌉.toNat : ℤ) ≤ (cutCap D w_neg U : ℤ) := by omega
      exact Int.ofNat_le.mp this
    exact le_trans (min_le_right _ _) hnat_le

/-- **Master Weighted Circular `r`-Flow `⌈τ / r⌉` Packing Theorem:**
For any rational `r ≥ 2` and circulation `φ : A → ℚ` with `w(a) ≤ |φ(a)| ≤ (r - 1) w(a)`
for every arc `a`, `(D, w)` packs at least `⌈τ_dc(D, w) / r⌉` capacitated dijoins unconditionally. -/
theorem master_circular_flow_packing {D : MultiDigraph V A} (w : A → ℕ)
    (hD : HasDicut D) {r : ℚ} (hr : 2 ≤ r) (φ : A → ℚ) (hcirc : IsCirculation D φ)
    (hφ : ∀ a : A, (w a : ℚ) ≤ |φ a| ∧ |φ a| ≤ (r - 1) * (w a : ℚ)) :
    ⌈(tauDC D w : ℚ) / r⌉.toNat ≤ nuDJ D w := by
  have hneV : Nonempty V := by
    rcases hD with ⟨U, hU⟩; rcases hU.1 with ⟨v, _⟩; exact ⟨v⟩
  let v₀ : V := Classical.arbitrary V
  have hpack := master_asymmetric_circular_flow_packing w φ hcirc (r - 1) (r - 1)
    (by linarith) (by linarith)
    (fun a ha => by simpa [abs_of_pos ha] using hφ a)
    (fun a ha => by simpa [abs_of_neg ha] using hφ a)
    (fun a ha => by
      have h0 := (hφ a).1
      rw [ha, abs_zero] at h0
      have : w a ≤ 0 := by exact_mod_cast h0
      omega)
    v₀ (tauDC D w) (tauDC D w)
    (fun U hU _ => tauDC_le hU)
    (fun U hU _ => tauDC_le hU)
  have hr_eq : (r - 1) + 1 = r := by ring
  rw [hr_eq, min_self] at hpack
  exact (le_nuDJ_iff hD).mpr hpack

/-- Every Eulerian directed multigraph (even total incident degree at every vertex) admits an
exact `±1` circulation `φ : A → ℚ` (5-line proof via `integral_flow_rounding`). -/
theorem eulerian_circulation_exists {D : MultiDigraph V A}
    (heuler : ∀ v : V, Even (incidentArcs D v).card) :
    ∃ φ : A → ℚ, IsCirculation D φ ∧ ∀ a : A, |φ a| = 1 := by
  let x : A → ℚ := fun _ => (1 : ℚ) / 2
  have hx : ∀ a : A, ((0 : ℤ) : ℚ) ≤ x a ∧ x a ≤ ((1 : ℤ) : ℚ) := fun _ => by
    dsimp [x]; constructor <;> norm_num
  have hdiv_even : ∀ v : V, ∃ k : ℤ, div D x v = (k : ℚ) := by
    intro v
    rcases heuler v with ⟨m, hm⟩
    have hdisj : Disjoint (outArcs D {v}) (inArcs D {v}) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact (mem_outArcs.mp ha1).2 (mem_inArcs.mp ha2).2
    have hsum_deg : (outArcs D {v}).card + (inArcs D {v}).card = m + m := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact hm
    refine ⟨((outArcs D {v}).card : ℤ) - (m : ℤ), ?_⟩
    have hdiv_x : div D x v =
        (((outArcs D {v}).card : ℚ) - ((inArcs D {v}).card : ℚ)) / 2 := by
      simp only [div, x, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hdiv_x]
    have hq : ((outArcs D {v}).card : ℚ) + ((inArcs D {v}).card : ℚ) = 2 * (m : ℚ) := by
      have : (((outArcs D {v}).card + (inArcs D {v}).card : ℕ) : ℚ) = ((m + m : ℕ) : ℚ) := by
        rw [hsum_deg]
      push_cast at this
      linarith
    push_cast
    linarith
  rcases integral_flow_rounding D (fun _ => 0) (fun _ => 1) x hx with ⟨f, hf_b, hf_div⟩
  let φ : A → ℚ := fun a => 2 * (f a : ℚ) - 1
  refine ⟨φ, fun v => ?_, fun a => ?_⟩
  · rcases hdiv_even v with ⟨k, hk⟩
    have hfk : div D f v = k := by
      have ⟨h1, h2⟩ := hf_div v
      rw [hk, Int.floor_intCast] at h1
      rw [hk, Int.ceil_intCast] at h2
      omega
    have hdiv_f_rat : div D (fun a => (f a : ℚ)) v = (k : ℚ) := by
      have hcast : ((div D f v : ℤ) : ℚ) = div D (fun a => (f a : ℚ)) v := by
        simp [div]
      rw [← hcast, hfk]
    have hdiv_1_rat : div D (fun _ => (1 : ℚ)) v = 2 * (k : ℚ) := by
      have h1 : (fun _ : A => (1 : ℚ)) = fun a => 2 * x a := by ext _; dsimp [x]; ring
      rw [h1, div_smul_rat, hk]
    have hφ_eq : φ = fun a => 2 * (f a : ℚ) + (-1 : ℚ) := by ext a; dsimp [φ]; ring
    rw [hφ_eq, div_add, div_smul_rat, hdiv_f_rat,
      show div D (fun _ => (-1 : ℚ)) v = -div D (fun _ => (1 : ℚ)) v from div_neg D _ v,
      hdiv_1_rat]
    ring
  · have ⟨h0, h1⟩ := hf_b a
    have hcases : f a = 0 ∨ f a = 1 := by omega
    rcases hcases with h | h <;> (simp [φ, h]; try norm_num)

/-- **Eulerian `r = 2` Exact-Ceiling Corollary:**
Every unweighted Eulerian directed multigraph packs at least `⌈τ_dc(D) / 2⌉` disjoint dijoins. -/
theorem eulerian_half_packing {D : MultiDigraph V A} (hD : HasDicut D)
    (heuler : ∀ v : V, Even (incidentArcs D v).card) :
    ⌈(tauDC D (fun _ => 1) : ℚ) / 2⌉.toNat ≤ nuDJ D (fun _ => 1) := by
  rcases eulerian_circulation_exists heuler with ⟨φ, hcirc, habs⟩
  refine master_circular_flow_packing (fun _ => 1) hD (r := 2) le_rfl φ hcirc fun a => ?_
  rw [habs a]
  norm_num

end CircularFlowPacker

/-! ## Section 6: Box-Polyhedron Extreme Points & General Clutter Periodic Ehrhart Dilation Theory -/

section BoxPolyExtremePoint

open scoped Classical Matrix

/-- **Extreme-Point Trivial-Kernel Theorem for General Box Polyhedra:**
On any nonempty compact box polyhedron `TotalUnimodularity.BoxPoly M l u L U`, any linear
functional `w · x` attains its minimum at an extreme point `xStar` whose tight box and row
constraints have trivial right kernel. -/
theorem boxPoly_exists_min_trivial_tight_kernel {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) (w : C → ℝ)
    (hne : (TotalUnimodularity.BoxPoly M l u L U).Nonempty) :
    ∃ xStar ∈ TotalUnimodularity.BoxPoly M l u L U,
      (∀ x ∈ TotalUnimodularity.BoxPoly M l u L U,
        ∑ c : C, w c * xStar c ≤ ∑ c : C, w c * x c) ∧
      ∀ d : C → ℝ,
        (∀ c : C, (xStar c = (l c : ℝ) ∨ xStar c = (u c : ℝ)) → d c = 0) →
        (∀ r : R, ((∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ)) ∨
                   (∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ))) →
          ∑ c : C, (M r c : ℝ) * d c = 0) →
        d = 0 := by
  let P := TotalUnimodularity.BoxPoly M l u L U
  let obj : (C → ℝ) → ℝ := fun x => ∑ c : C, w c * x c
  have hcont_obj : Continuous obj :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  obtain ⟨x₀, hx₀P, hx₀min⟩ :=
    (TotalUnimodularity.isCompact_boxPoly M l u L U).exists_isMinOn hne hcont_obj.continuousOn
  let m : ℝ := obj x₀
  let Pmin : Set (C → ℝ) := {x | x ∈ P ∧ obj x = m}
  let val : ((C ⊕ C) ⊕ (R ⊕ R)) → (C → ℝ) → ℝ
    | Sum.inl (Sum.inl c), x => -x c
    | Sum.inl (Sum.inr c), x => x c
    | Sum.inr (Sum.inl r), x => -(∑ c : C, (M r c : ℝ) * x c)
    | Sum.inr (Sum.inr r), x => ∑ c : C, (M r c : ℝ) * x c
  let rhs : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ
    | Sum.inl (Sum.inl c) => -(l c : ℝ)
    | Sum.inl (Sum.inr c) => (u c : ℝ)
    | Sum.inr (Sum.inl r) => -(L r : ℝ)
    | Sum.inr (Sum.inr r) => (U r : ℝ)
  have hmem_P_iff : ∀ x : C → ℝ, x ∈ P ↔ ∀ α, val α x ≤ rhs α := by
    intro x
    constructor
    · intro hx α
      rcases α with (c | c) | (r | r)
      · exact neg_le_neg (hx.1 c).1
      · exact (hx.1 c).2
      · exact neg_le_neg (hx.2 r).1
      · exact (hx.2 r).2
    · intro h
      refine ⟨fun c => ⟨?_, h (Sum.inl (Sum.inr c))⟩, fun r => ⟨?_, h (Sum.inr (Sum.inr r))⟩⟩
      · linarith [h (Sum.inl (Sum.inl c))]
      · linarith [h (Sum.inr (Sum.inl r))]
  have hval_add : ∀ α x d, val α (fun c => x c + d c) = val α x + val α d := by
    intro α x d
    rcases α with (c | c) | (r | r)
    · simp [val]; ring
    · simp [val]
    · simp only [val, mul_add, Finset.sum_add_distrib]; ring
    · simp only [val, mul_add, Finset.sum_add_distrib]
  have hval_smul : ∀ α (t : ℝ) d, val α (fun c => t * d c) = t * val α d := by
    intro α t d
    rcases α with (c | c) | (r | r)
    · simp only [val]; ring
    · rfl
    · simp only [val, mul_neg]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
    · simp only [val, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
  let tight (x : C → ℝ) : Finset ((C ⊕ C) ⊕ (R ⊕ R)) :=
    Finset.univ.filter fun α => val α x = rhs α
  let N_max : ℕ := Fintype.card ((C ⊕ C) ⊕ (R ⊕ R))
  obtain ⟨xStar, hxStar_min, hxStar_card⟩ :=
    Nat.findGreatest_spec (P := fun k => ∃ x ∈ Pmin, (tight x).card = k)
      (m := (tight x₀).card) (Finset.card_le_univ _) ⟨x₀, ⟨hx₀P, rfl⟩, rfl⟩
  have hxStar_max : ∀ x ∈ Pmin, (tight x).card ≤ (tight xStar).card := fun x hx => by
    rw [hxStar_card]
    exact Nat.le_findGreatest (Finset.card_le_univ _) ⟨x, hx, rfl⟩
  have hker_tight : ∀ d : C → ℝ, (∀ α ∈ tight xStar, val α d = 0) → d = 0 := by
    intro d hd_tight
    by_contra hd_ne
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, d c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd_ne (funext hall)
    let d₁ : C → ℝ := if 0 < d c₀ then d else fun c => -d c
    have hd₁_pos : 0 < d₁ c₀ := by
      dsimp only [d₁]
      split_ifs with h
      · exact h
      · linarith [lt_of_le_of_ne (not_lt.mp h) hc₀]
    have hd₁_tight : ∀ α ∈ tight xStar, val α d₁ = 0 := by
      intro α hα
      dsimp only [d₁]
      split_ifs
      · exact hd_tight α hα
      · have hneg := hval_smul α (-1) d
        have hfun : (fun c => -d c) = (fun c => (-1 : ℝ) * d c) := by funext c; ring
        rw [hfun, hneg, hd_tight α hα, mul_zero]
    have hobj_d₁ : obj d₁ = 0 := by
      let nonTight := Finset.univ.filter fun α => α ∉ tight xStar
      have hslack_pos : ∀ α ∈ nonTight, 0 < rhs α - val α xStar := by
        intro α hα
        have hle := (hmem_P_iff xStar).mp hxStar_min.1 α
        have hne' : val α xStar ≠ rhs α := fun heq =>
          (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ α, heq⟩)
        linarith [lt_of_le_of_ne hle hne']
      let ε : ℝ := if hnt : nonTight.Nonempty then
          nonTight.inf' hnt (fun α => (rhs α - val α xStar) / (|val α d₁| + 1))
        else 1
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hnt
        · rw [Finset.lt_inf'_iff]; intro α hα; exact div_pos (hslack_pos α hα) (by positivity)
        · norm_num
      have hpm_mem : ∀ s : ℝ, |s| ≤ ε → (fun c => xStar c + s * d₁ c) ∈ P := by
        intro s hs
        rw [hmem_P_iff]
        intro α
        rw [hval_add, hval_smul]
        by_cases hα : α ∈ tight xStar
        · rw [hd₁_tight α hα, mul_zero, add_zero]
          exact le_of_eq (Finset.mem_filter.mp hα).2
        · have hα_nt : α ∈ nonTight := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
          have hnt : nonTight.Nonempty := ⟨α, hα_nt⟩
          have hε_le : ε ≤ (rhs α - val α xStar) / (|val α d₁| + 1) := by
            dsimp only [ε]; simp only [hnt, dite_true]; exact Finset.inf'_le _ hα_nt
          have hden : 0 < |val α d₁| + 1 := by positivity
          have h1 : |s| * (|val α d₁| + 1) ≤ rhs α - val α xStar := by
            have := (le_div_iff₀ hden).mp (hs.trans hε_le); linarith
          have h2 : s * val α d₁ ≤ |s| * |val α d₁| := by
            calc s * val α d₁ ≤ |s * val α d₁| := le_abs_self _
              _ = |s| * |val α d₁| := abs_mul _ _
          nlinarith [abs_nonneg s]
      have hplus : m ≤ obj (fun c => xStar c + ε * d₁ c) :=
        hx₀min (hpm_mem ε (by rw [abs_of_pos hε_pos]))
      have hminus : m ≤ obj (fun c => xStar c + (-ε) * d₁ c) :=
        hx₀min (hpm_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
      have hlin_obj : ∀ s : ℝ, obj (fun c => xStar c + s * d₁ c) = m + s * obj d₁ := by
        intro s
        have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
        dsimp only [obj]
        calc ∑ c, w c * (xStar c + s * d₁ c)
            = (∑ c, w c * xStar c) + s * (∑ c, w c * d₁ c) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = m + s * ∑ c, w c * d₁ c := by rw [hxStar_m]
      rw [hlin_obj ε] at hplus
      rw [hlin_obj (-ε)] at hminus
      nlinarith
    let appr := Finset.univ.filter fun α => α ∉ tight xStar ∧ 0 < val α d₁
    have happr_ne : appr.Nonempty := by
      refine ⟨Sum.inl (Sum.inr c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd₁_pos⟩⟩
      intro ht
      have := hd₁_tight (Sum.inl (Sum.inr c₀)) ht
      dsimp only [val] at this; linarith
    let ratio : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ := fun α => (rhs α - val α xStar) / val α d₁
    obtain ⟨αStar, hαStar_mem, hαStar_min⟩ := appr.exists_min_image ratio happr_ne
    let tStar : ℝ := ratio αStar
    have htStar_pos : 0 < tStar := by
      rcases (Finset.mem_filter.mp hαStar_mem).2 with ⟨hnot, hpos⟩
      have hle := (hmem_P_iff xStar).mp hxStar_min.1 αStar
      have hne' : val αStar xStar ≠ rhs αStar := fun heq =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      exact div_pos (by linarith [lt_of_le_of_ne hle hne']) hpos
    let x' : C → ℝ := fun c => xStar c + tStar * d₁ c
    have hx'_P : x' ∈ P := by
      rw [hmem_P_iff]; intro α; rw [hval_add, hval_smul]
      by_cases hα : α ∈ tight xStar
      · rw [hd₁_tight α hα, mul_zero, add_zero]; exact le_of_eq (Finset.mem_filter.mp hα).2
      · by_cases hpos : 0 < val α d₁
        · have hmem : α ∈ appr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, hpos⟩
          have := (le_div_iff₀ hpos).mp (hαStar_min α hmem); linarith
        · have hle0 : val α d₁ ≤ 0 := not_lt.mp hpos
          have hbase := (hmem_P_iff xStar).mp hxStar_min.1 α; nlinarith
    have hx'_min : x' ∈ Pmin := by
      refine ⟨hx'_P, ?_⟩
      have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
      have hd₁_0 : ∑ c : C, w c * d₁ c = 0 := hobj_d₁
      dsimp only [obj, x']
      calc ∑ c, w c * (xStar c + tStar * d₁ c)
          = (∑ c, w c * xStar c) + tStar * (∑ c, w c * d₁ c) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = m + tStar * 0 := by rw [hxStar_m, hd₁_0]
        _ = m := by ring
    have htight_sub : tight xStar ⊆ tight x' := by
      intro α hα; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul, hd₁_tight α hα, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hα).2
    have hαStar_tight : αStar ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul]
      have hpos : 0 < val αStar d₁ := (Finset.mem_filter.mp hαStar_mem).2.2
      dsimp only [tStar, ratio]; rw [div_mul_cancel₀ _ (ne_of_gt hpos)]; ring
    have hcard_lt : (tight xStar).card < (tight x').card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨htight_sub, fun heq => (Finset.mem_filter.mp hαStar_mem).2.1 (heq ▸ hαStar_tight)⟩)
    exact absurd (hxStar_max x' hx'_min) (not_le.mpr hcard_lt)
  refine ⟨xStar, hxStar_min.1, fun x hx => ?_, fun d hd_box hd_row => ?_⟩
  · change obj xStar ≤ obj x; rw [hxStar_min.2]; exact hx₀min hx
  · apply hker_tight
    intro α hα
    have heq : val α xStar = rhs α := (Finset.mem_filter.mp hα).2
    rcases α with (c | c) | (r | r)
    · have hc : xStar c = (l c : ℝ) := by dsimp only [val, rhs] at heq; linarith
      simp [val, hd_box c (Or.inl hc)]
    · have hc : xStar c = (u c : ℝ) := by dsimp only [val, rhs] at heq; exact heq
      simp [val, hd_box c (Or.inr hc)]
    · have hr : ∑ c : C, (M r c : ℝ) * xStar c = (L r : ℝ) := by
        dsimp only [val, rhs] at heq; linarith
      simp [val, hd_row r (Or.inl hr)]
    · have hr : ∑ c : C, (M r c : ℝ) * xStar c = (U r : ℝ) := by
        dsimp only [val, rhs] at heq; exact heq
      simp [val, hd_row r (Or.inr hr)]

/-- Linear-algebra basis extraction: if a finite family of row vectors in `C → ℝ` has trivial
right-kernel, then `|C|` rows form a nonsingular square submatrix. -/
private lemma exists_nonsingular_row_subset_box {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    (row : ι → C → ℝ)
    (hker : ∀ d : C → ℝ, (∀ i : ι, ∑ c : C, row i c * d c = 0) → d = 0) :
    ∃ (f : Fin (Fintype.card C) → ι),
      (Matrix.of fun k j => row (f k) ((Fintype.equivFin C).symm j)).det ≠ 0 := by
  have hspan : Submodule.span ℝ (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range row))
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      apply hne
      have htop : Submodule.span ℝ (Set.range row) ⊔ W = ⊤ := hcompl.codisjoint.eq_top
      rw [hbot, sup_bot_eq] at htop
      exact htop
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hW_ne (le_antisymm (fun w hw => (Submodule.mem_bot ℝ).mpr (hall w hw)) bot_le)
    let projW : (C → ℝ) →ₗ[ℝ] W := Submodule.projectionOnto _ _ hcompl.symm
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, w₀ c₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw₀_ne (funext hall)
    let evalC₀ : W →ₗ[ℝ] ℝ := (LinearMap.proj c₀).comp W.subtype
    let φ : (C → ℝ) →ₗ[ℝ] ℝ := evalC₀.comp projW
    let d : C → ℝ := fun c => φ (Pi.single c 1)
    have hφ_eq : ∀ v : C → ℝ, φ v = ∑ c : C, v c * d c := by
      intro v
      have hv : v = ∑ c : C, v c • Pi.single c (1 : ℝ) := by
        ext c'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [d]
    have hd_zero : d = 0 := by
      apply hker
      intro i
      rw [← hφ_eq (row i)]
      have hmem : row i ∈ Submodule.span ℝ (Set.range row) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hproj0 : projW (row i) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨row i, hmem⟩
      simp [φ, hproj0]
    have hφw₀ : φ w₀ = w₀ c₀ := by
      have hprojw : projW w₀ = ⟨w₀, hw₀W⟩ :=
        Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀W⟩
      simp [φ, evalC₀, hprojw]
    have h0 : φ w₀ = 0 := by
      rw [hφ_eq w₀, hd_zero]
      simp
    exact hc₀ (hφw₀.symm.trans h0)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range row)
  rw [hspan] at ht_span
  have hrange_t : Set.range ((↑) : t → C → ℝ) = t := Subtype.range_coe
  let b : Module.Basis t ℝ (C → ℝ) := Module.Basis.mk ht_li (by rw [hrange_t, ht_span])
  have ht_fin : Set.Finite t := (Set.finite_range row).subset ht_sub
  let _instFin : Fintype t := ht_fin.fintype
  have hcard : Fintype.card t = Fintype.card C := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (C → ℝ) = Fintype.card C := Module.finrank_pi ℝ
    linarith
  let et : Fin (Fintype.card C) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ k : Fin (Fintype.card C), ∃ i : ι, row i = (et k).1 := fun k => ht_sub (et k).2
  choose f hf using hpre
  refine ⟨f, ?_⟩
  let e := (Fintype.equivFin C).symm
  let B : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    Matrix.of fun k j => row (f k) (e j)
  intro hdet0
  have hdetT : Bᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hlin : ∑ k : Fin (Fintype.card C), v k • (et k).1 = 0 := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hc := congrFun hv_mul (e.symm c)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply,
      Equiv.apply_symm_apply, Pi.zero_apply] at hc
    calc ∑ k, v k * (et k).1 c
        = ∑ k, row (f k) c * v k := Finset.sum_congr rfl fun k _ => by rw [← hf k, mul_comm]
      _ = 0 := hc
  have hli_f : LinearIndependent ℝ (fun k : Fin (Fintype.card C) => (et k).1) :=
    ht_li.comp et et.injective
  have hv0 : ∀ k, v k = 0 := fun k =>
    (Fintype.linearIndependent_iff.mp hli_f v hlin) k
  exact hv_ne (funext hv0)

end BoxPolyExtremePoint

section ClutterEhrhartDilation

/-- A finite clutter `ℋ = (E, ℰ)`: nonempty, pairwise incomparable hyperedges on `E`. -/
structure FinClutter (E : Type*) where
  /-- Finite family of hyperedges. -/
  edges : Finset (Finset E)
  /-- Every hyperedge is nonempty. -/
  nonempty_edge : ∀ H ∈ edges, H.Nonempty
  /-- Hyperedges form an inclusion antichain. -/
  antichain : ∀ H₁ ∈ edges, ∀ H₂ ∈ edges, H₁ ⊆ H₂ → H₁ = H₂

variable {E : Type*} [DecidableEq E]

/-- An integral packing `x : Finset E → ℕ` of hyperedges of `ℋ` into capacities `w`. -/
def IsIntPacking (ℋ : FinClutter E) (w : E → ℕ) (x : Finset E → ℕ) : Prop :=
  (∀ H, H ∉ ℋ.edges → x H = 0) ∧
  ∀ e : E, (∑ H ∈ ℋ.edges, if e ∈ H then x H else 0) ≤ w e

/-- Total size of an integral clutter packing. -/
def packingVal (ℋ : FinClutter E) (x : Finset E → ℕ) : ℕ :=
  ∑ H ∈ ℋ.edges, x H

/-- A rational fractional packing `y : Finset E → ℚ` of hyperedges of `ℋ` into `w`. -/
def IsFracPacking (ℋ : FinClutter E) (w : E → ℕ) (y : Finset E → ℚ) : Prop :=
  (∀ H, 0 ≤ y H) ∧
  (∀ H, H ∉ ℋ.edges → y H = 0) ∧
  ∀ e : E, (∑ H ∈ ℋ.edges, if e ∈ H then y H else 0) ≤ (w e : ℚ)

/-- Total value of a fractional clutter packing. -/
def fracPackingVal (ℋ : FinClutter E) (y : Finset E → ℚ) : ℚ :=
  ∑ H ∈ ℋ.edges, y H

/-- `νs` is the exact LP fractional packing optimum `ν*(ℋ, w)`. -/
def IsFracOpt (ℋ : FinClutter E) (w : E → ℕ) (νs : ℚ) : Prop :=
  (∃ y, IsFracPacking ℋ w y ∧ fracPackingVal ℋ y = νs) ∧
  (∀ y, IsFracPacking ℋ w y → fracPackingVal ℋ y ≤ νs)

/-- Existence of an optimal fractional packing of value `νs` with common denominator `Q ≥ 1`. -/
def HasOptDenom (ℋ : FinClutter E) (w : E → ℕ) (νs : ℚ) (Q : ℕ) : Prop :=
  0 < Q ∧ ∃ y, IsFracPacking ℋ w y ∧ fracPackingVal ℋ y = νs ∧
    ∀ H ∈ ℋ.edges, ∃ n : ℕ, y H = (n : ℚ) / (Q : ℚ)

/-- Uniform `c`-dilation of capacity vector `w`: `(c * w)(e) = c * w(e)`. -/
def dilatedCap (w : E → ℕ) (c : ℕ) : E → ℕ :=
  fun e => c * w e

/-- `c`-dilated integral packing number `ν^(c)(ℋ, w)`. -/
noncomputable def nuDilated (ℋ : FinClutter E) (w : E → ℕ) (c : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ x, IsIntPacking ℋ (dilatedCap w c) x ∧ packingVal ℋ x = k }

/-- Dilation rounding loss `Δ_{ℋ, w}(c) := c * ν* - ν^(c)(ℋ, w)`. -/
noncomputable def dilationLoss (ℋ : FinClutter E) (w : E → ℕ) (νs : ℚ) (c : ℕ) : ℚ :=
  (c : ℚ) * νs - (nuDilated ℋ w c : ℚ)

/-- Minimal positive eventual period `P_asym` of `c ↦ Δ_{ℋ, w}(c)`. -/
noncomputable def asymPeriod (ℋ : FinClutter E) (w : E → ℕ) (νs : ℚ) : ℕ :=
  sInf { p : ℕ | 0 < p ∧ ∃ C : ℕ, ∀ c ≥ C,
    dilationLoss ℋ w νs (c + p) = dilationLoss ℋ w νs c }

lemma isIntPacking_zero (ℋ : FinClutter E) (w : E → ℕ) :
    IsIntPacking ℋ w (fun _ => 0) :=
  ⟨fun _ _ => rfl, fun _ => by simp⟩

lemma intPacking_le_mul_opt {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) {x : Finset E → ℕ}
    (hx : IsIntPacking ℋ (dilatedCap w c) x) :
    (packingVal ℋ x : ℚ) ≤ (c : ℚ) * νs := by
  by_cases hc : c = 0
  · subst hc
    have hx0 : ∀ H ∈ ℋ.edges, x H = 0 := by
      intro H hH
      rcases ℋ.nonempty_edge H hH with ⟨e, he⟩
      have hle := hx.2 e
      simp only [dilatedCap, zero_mul] at hle
      have hsingle : (if e ∈ H then x H else 0) ≤ ∑ H' ∈ ℋ.edges, if e ∈ H' then x H' else 0 :=
        Finset.single_le_sum (f := fun H' => if e ∈ H' then x H' else 0)
          (fun _ _ => Nat.zero_le _) hH
      simp only [he, ↓reduceIte] at hsingle
      omega
    have hval0 : packingVal ℋ x = 0 := Finset.sum_eq_zero hx0
    simp [hval0]
  · have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    let y : Finset E → ℚ := fun H => (x H : ℚ) / (c : ℚ)
    have hy : IsFracPacking ℋ w y := by
      refine ⟨fun H => div_nonneg (Nat.cast_nonneg _) hc_pos.le,
        fun H hH => by simp [y, hx.1 H hH], fun e => ?_⟩
      have hsum : (∑ H ∈ ℋ.edges, if e ∈ H then y H else 0) =
          ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) / (c : ℚ) := by
        rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun H _ => by split_ifs <;> simp [y, div_eq_mul_inv]
      rw [hsum, div_le_iff₀ hc_pos]
      have hnat : (∑ H ∈ ℋ.edges, if e ∈ H then x H else 0) ≤ c * w e := hx.2 e
      have hq : ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) ≤ (c : ℚ) * (w e : ℚ) := by
        exact_mod_cast hnat
      linarith
    have hle := hOpt.2 y hy
    have hval : fracPackingVal ℋ y = (packingVal ℋ x : ℚ) / (c : ℚ) := by
      simp only [fracPackingVal, packingVal, y, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    rw [hval, div_le_iff₀ hc_pos] at hle
    linarith

lemma nuDilated_bddAbove {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) :
    BddAbove { k : ℕ | ∃ x, IsIntPacking ℋ (dilatedCap w c) x ∧ packingVal ℋ x = k } := by
  refine ⟨⌈(c : ℚ) * νs⌉.toNat, ?_⟩
  rintro k ⟨x, hx, rfl⟩
  have hq := intPacking_le_mul_opt hOpt c hx
  have hceil : (packingVal ℋ x : ℤ) ≤ ⌈(c : ℚ) * νs⌉ := Int.le_ceil _ |> fun h => by
    have : ((packingVal ℋ x : ℤ) : ℚ) ≤ (⌈(c : ℚ) * νs⌉ : ℚ) := le_trans (by simpa using hq) h
    exact Int.cast_le.mp this
  omega

lemma exists_opt_intPacking {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) :
    ∃ x, IsIntPacking ℋ (dilatedCap w c) x ∧ packingVal ℋ x = nuDilated ℋ w c := by
  have hne : { k : ℕ | ∃ x, IsIntPacking ℋ (dilatedCap w c) x ∧ packingVal ℋ x = k }.Nonempty :=
    ⟨0, fun _ => 0, isIntPacking_zero ℋ _, by simp [packingVal]⟩
  exact Nat.sSup_mem hne (nuDilated_bddAbove hOpt c)

lemma le_nuDilated {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) {x : Finset E → ℕ}
    (hx : IsIntPacking ℋ (dilatedCap w c) x) :
    packingVal ℋ x ≤ nuDilated ℋ w c :=
  le_csSup (nuDilated_bddAbove hOpt c) ⟨x, hx, rfl⟩

lemma nuDilated_le_mul_opt {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) :
    (nuDilated ℋ w c : ℚ) ≤ (c : ℚ) * νs := by
  rcases exists_opt_intPacking hOpt c with ⟨x, hx, hval⟩
  rw [← hval]
  exact intPacking_le_mul_opt hOpt c hx

/-- Dilation rounding loss is always nonnegative: `0 ≤ Δ_{ℋ, w}(c)`. -/
theorem dilationLoss_nonneg {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) :
    0 ≤ dilationLoss ℋ w νs c := by
  dsimp only [dilationLoss]
  linarith [nuDilated_le_mul_opt hOpt c]

/-- **Superadditivity of Dilated Packing:**
`ν^(c₁)(ℋ, w) + ν^(c₂)(ℋ, w) ≤ ν^(c₁ + c₂)(ℋ, w)`. -/
theorem nuDilated_superadditive {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c₁ c₂ : ℕ) :
    nuDilated ℋ w c₁ + nuDilated ℋ w c₂ ≤ nuDilated ℋ w (c₁ + c₂) := by
  rcases exists_opt_intPacking hOpt c₁ with ⟨x₁, hx₁, hv₁⟩
  rcases exists_opt_intPacking hOpt c₂ with ⟨x₂, hx₂, hv₂⟩
  let x : Finset E → ℕ := fun H => x₁ H + x₂ H
  have hx : IsIntPacking ℋ (dilatedCap w (c₁ + c₂)) x := by
    refine ⟨fun H hH => by simp [x, hx₁.1 H hH, hx₂.1 H hH], fun e => ?_⟩
    have hsplit : (∑ H ∈ ℋ.edges, if e ∈ H then x H else 0) =
        (∑ H ∈ ℋ.edges, if e ∈ H then x₁ H else 0) +
        (∑ H ∈ ℋ.edges, if e ∈ H then x₂ H else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun H _ => by split_ifs <;> simp [x]
    rw [hsplit]
    have h1 := hx₁.2 e
    have h2 := hx₂.2 e
    dsimp [dilatedCap] at h1 h2 ⊢
    rw [add_mul]
    exact Nat.add_le_add h1 h2
  have hv : packingVal ℋ x = nuDilated ℋ w c₁ + nuDilated ℋ w c₂ := by
    rw [← hv₁, ← hv₂]
    simp only [packingVal, x, Finset.sum_add_distrib]
  rw [← hv]
  exact le_nuDilated hOpt (c₁ + c₂) hx

/-- **Subadditivity of Dilation Rounding Loss:**
`Δ(c₁ + c₂) ≤ Δ(c₁) + Δ(c₂)`. -/
theorem dilationLoss_subadditive {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c₁ c₂ : ℕ) :
    dilationLoss ℋ w νs (c₁ + c₂) ≤ dilationLoss ℋ w νs c₁ + dilationLoss ℋ w νs c₂ := by
  dsimp only [dilationLoss]
  have hsup : ((nuDilated ℋ w c₁ + nuDilated ℋ w c₂ : ℕ) : ℚ) ≤
      (nuDilated ℋ w (c₁ + c₂) : ℚ) := by
    exact_mod_cast nuDilated_superadditive hOpt c₁ c₂
  push_cast at hsup ⊢
  linarith

/-- **Exact Zero-Gap at Multiples of Any Optimal Denominator `Q`:**
If `ℋ` admits an optimal fractional packing with denominator `Q`, then `Δ(m * Q) = 0` for all `m`. -/
theorem dilationLoss_mul_denom_eq_zero {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q : ℕ}
    (hOpt : IsFracOpt ℋ w νs) (hDen : HasOptDenom ℋ w νs Q) (m : ℕ) :
    dilationLoss ℋ w νs (m * Q) = 0 := by
  rcases hDen with ⟨hQpos, y, hy, hval, hden⟩
  have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  classical
  let x : Finset E → ℕ := fun H => if h : H ∈ ℋ.edges then m * (hden H h).choose else 0
  have hx_eq : ∀ H ∈ ℋ.edges, (x H : ℚ) = (m : ℚ) * (Q : ℚ) * y H := by
    intro H hH
    have hsp := (hden H hH).choose_spec
    have hxH : x H = m * (hden H hH).choose := by simp [x, hH]
    calc (x H : ℚ)
        = (m : ℚ) * ((hden H hH).choose : ℚ) := by rw [hxH, Nat.cast_mul]
      _ = (m : ℚ) * (Q : ℚ) * (((hden H hH).choose : ℚ) / (Q : ℚ)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hQne]
      _ = (m : ℚ) * (Q : ℚ) * y H := congrArg (fun t => (m : ℚ) * (Q : ℚ) * t) hsp.symm
  have hx_pack : IsIntPacking ℋ (dilatedCap w (m * Q)) x := by
    refine ⟨fun H hH => by simp [x, hH], fun e => ?_⟩
    have hq : ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) ≤
        ((dilatedCap w (m * Q) e : ℕ) : ℚ) := by
      have h1 : ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) =
          (m : ℚ) * (Q : ℚ) * ∑ H ∈ ℋ.edges, if e ∈ H then y H else 0 := by
        rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H hH => ?_
        split_ifs
        · exact hx_eq H hH
        · simp
      rw [h1]
      dsimp only [dilatedCap]
      push_cast
      have hmul := mul_le_mul_of_nonneg_left (hy.2.2 e)
        (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg Q))
      linarith
    exact Nat.cast_le.mp hq
  have hx_val : (packingVal ℋ x : ℚ) = ((m * Q : ℕ) : ℚ) * νs := by
    rw [packingVal, Nat.cast_sum]
    calc ∑ H ∈ ℋ.edges, (x H : ℚ)
        = ∑ H ∈ ℋ.edges, (m : ℚ) * (Q : ℚ) * y H := Finset.sum_congr rfl hx_eq
      _ = (m : ℚ) * (Q : ℚ) * fracPackingVal ℋ y := by rw [← Finset.mul_sum, fracPackingVal]
      _ = ((m * Q : ℕ) : ℚ) * νs := by rw [hval]; push_cast; rfl
  have hge : ((m * Q : ℕ) : ℚ) * νs ≤ (nuDilated ℋ w (m * Q) : ℚ) := by
    rw [← hx_val]
    exact_mod_cast le_nuDilated hOpt (m * Q) hx_pack
  have hle := nuDilated_le_mul_opt hOpt (m * Q)
  dsimp only [dilationLoss]
  linarith

lemma optDenom_mul_nuStar_nat {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q : ℕ}
    (hDen : HasOptDenom ℋ w νs Q) : ∃ N : ℕ, (Q : ℚ) * νs = (N : ℚ) := by
  rcases hDen with ⟨hQpos, y, _, hval, hden⟩
  have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  classical
  refine ⟨∑ H ∈ ℋ.edges, if h : H ∈ ℋ.edges then (hden H h).choose else 0, ?_⟩
  rw [← hval, fracPackingVal, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun H hH => ?_
  have hsp := (hden H hH).choose_spec
  have hite : (if h : H ∈ ℋ.edges then (hden H h).choose else 0) = (hden H hH).choose := by
    simp [hH]
  calc (Q : ℚ) * y H
      = (Q : ℚ) * (((hden H hH).choose : ℚ) / (Q : ℚ)) := congrArg ((Q : ℚ) * ·) hsp
    _ = ((hden H hH).choose : ℚ) := mul_div_cancel₀ _ hQne
    _ = ((if h : H ∈ ℋ.edges then (hden H h).choose else 0 : ℕ) : ℚ) := by rw [hite]

/-- For fixed residue `r`, `m ↦ Δ(m * Q + r)` is nonincreasing (`antitone`). -/
theorem dilationLoss_residue_antitone {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q : ℕ}
    (hOpt : IsFracOpt ℋ w νs) (hDen : HasOptDenom ℋ w νs Q) (r : ℕ) :
    Antitone (fun m : ℕ => dilationLoss ℋ w νs (m * Q + r)) := by
  intro m₁ m₂ hle
  dsimp only
  have hdiff : m₂ * Q + r = (m₁ * Q + r) + (m₂ - m₁) * Q := by
    have : m₁ + (m₂ - m₁) = m₂ := Nat.add_sub_cancel' hle
    calc m₂ * Q + r = (m₁ + (m₂ - m₁)) * Q + r := by rw [this]
      _ = (m₁ * Q + r) + (m₂ - m₁) * Q := by ring
  rw [hdiff]
  calc dilationLoss ℋ w νs ((m₁ * Q + r) + (m₂ - m₁) * Q)
      ≤ dilationLoss ℋ w νs (m₁ * Q + r) + dilationLoss ℋ w νs ((m₂ - m₁) * Q) :=
        dilationLoss_subadditive hOpt _ _
    _ = dilationLoss ℋ w νs (m₁ * Q + r) := by
        rw [dilationLoss_mul_denom_eq_zero hOpt hDen (m₂ - m₁), add_zero]

/-- **Monotone Stabilization & Exact Eventual Periodicity:**
There exists a finite threshold `C₀` and a residue function `δ : ℕ → ℚ` such that
`Δ(c) = δ (c % Q)` and `Δ(c + Q) = Δ(c)` for all `c ≥ C₀`. -/
theorem dilationLoss_eventually_periodic {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q : ℕ}
    (hOpt : IsFracOpt ℋ w νs) (hDen : HasOptDenom ℋ w νs Q) :
    ∃ (C₀ : ℕ) (δ : ℕ → ℚ),
      (∀ c ≥ C₀, dilationLoss ℋ w νs c = δ (c % Q)) ∧
      (∀ c ≥ C₀, dilationLoss ℋ w νs (c + Q) = dilationLoss ℋ w νs c) := by
  have hQpos : 0 < Q := hDen.1
  have hQne : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQpos)
  rcases optDenom_mul_nuStar_nat hDen with ⟨N, hN⟩
  have hscaled_nat : ∀ c : ℕ, ∃ k : ℕ, (Q : ℚ) * dilationLoss ℋ w νs c = (k : ℚ) := by
    intro c
    have hnn := dilationLoss_nonneg hOpt c
    have hq : (Q : ℚ) * dilationLoss ℋ w νs c = ((c * N : ℕ) : ℚ) - ((Q * nuDilated ℋ w c : ℕ) : ℚ) := by
      dsimp only [dilationLoss]
      push_cast
      calc (Q : ℚ) * ((c : ℚ) * νs - (nuDilated ℋ w c : ℚ))
          = (c : ℚ) * ((Q : ℚ) * νs) - (Q : ℚ) * (nuDilated ℋ w c : ℚ) := by ring
        _ = (c : ℚ) * (N : ℚ) - (Q : ℚ) * (nuDilated ℋ w c : ℚ) := by rw [hN]
    have hle_nat : Q * nuDilated ℋ w c ≤ c * N := by
      have : 0 ≤ (Q : ℚ) * dilationLoss ℋ w νs c := mul_nonneg (Nat.cast_nonneg Q) hnn
      rw [hq] at this
      have hq_le : ((Q * nuDilated ℋ w c : ℕ) : ℚ) ≤ ((c * N : ℕ) : ℚ) := by linarith
      exact Nat.cast_le.mp hq_le
    refine ⟨c * N - Q * nuDilated ℋ w c, ?_⟩
    rw [hq, Nat.cast_sub hle_nat]
  -- Every antitone `ℕ → ℕ` sequence stabilizes!
  have hstab_res : ∀ r : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      dilationLoss ℋ w νs (m * Q + r) = dilationLoss ℋ w νs (M * Q + r) := by
    intro r
    let f : ℕ → ℕ := fun m => (hscaled_nat (m * Q + r)).choose
    have hf : ∀ m, (Q : ℚ) * dilationLoss ℋ w νs (m * Q + r) = (f m : ℚ) :=
      fun m => (hscaled_nat (m * Q + r)).choose_spec
    have hanti_f : Antitone f := by
      intro m₁ m₂ hle
      have h1 := dilationLoss_residue_antitone hOpt hDen r hle
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q)
      rw [hf m₁, hf m₂] at h2
      exact Nat.cast_le.mp h2
    have hne_img : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
    let minVal : ℕ := sInf (Set.range f)
    have hmin_mem : minVal ∈ Set.range f := Nat.sInf_mem hne_img
    rcases hmin_mem with ⟨M, hM⟩
    refine ⟨M, fun m hm => ?_⟩
    have hf_le : f m ≤ f M := hanti_f hm
    have hf_ge : f M ≤ f m := hM ▸ Nat.sInf_le ⟨m, rfl⟩
    have hf_eq : f m = f M := le_antisymm hf_le hf_ge
    have hq_eq : (Q : ℚ) * dilationLoss ℋ w νs (m * Q + r) =
        (Q : ℚ) * dilationLoss ℋ w νs (M * Q + r) := by
      rw [hf m, hf M, hf_eq]
    exact mul_left_cancel₀ hQne hq_eq
  classical
  let M_of : ℕ → ℕ := fun r => (hstab_res r).choose
  have hM_spec : ∀ r m, M_of r ≤ m →
      dilationLoss ℋ w νs (m * Q + r) = dilationLoss ℋ w νs (M_of r * Q + r) :=
    fun r => (hstab_res r).choose_spec
  let Mmax : ℕ := (Finset.range Q).sup M_of
  let C₀ : ℕ := Mmax * Q
  let δ : ℕ → ℚ := fun r => dilationLoss ℋ w νs (Mmax * Q + r % Q)
  have hper_res : ∀ c ≥ C₀, dilationLoss ℋ w νs c = δ (c % Q) := by
    intro c hc
    have hdiv : (c / Q) * Q + c % Q = c := by
      have := Nat.div_add_mod c Q; linarith
    have hr_lt : c % Q < Q := Nat.mod_lt c hQpos
    have hM_le : M_of (c % Q) ≤ Mmax := Finset.le_sup (f := M_of) (Finset.mem_range.mpr hr_lt)
    have hq_ge : Mmax ≤ c / Q := by
      by_contra hlt
      have hle : c / Q + 1 ≤ Mmax := by omega
      have h1 : (c / Q + 1) * Q ≤ Mmax * Q := Nat.mul_le_mul_right Q hle
      have h2 : c < (c / Q + 1) * Q := by nlinarith
      omega
    calc dilationLoss ℋ w νs c
        = dilationLoss ℋ w νs ((c / Q) * Q + c % Q) := by rw [hdiv]
      _ = dilationLoss ℋ w νs (M_of (c % Q) * Q + c % Q) :=
          hM_spec (c % Q) (c / Q) (le_trans hM_le hq_ge)
      _ = dilationLoss ℋ w νs (Mmax * Q + c % Q) :=
          (hM_spec (c % Q) Mmax hM_le).symm
      _ = δ (c % Q) := by dsimp only [δ]; rw [Nat.mod_mod]
  refine ⟨C₀, δ, hper_res, fun c hc => ?_⟩
  rw [hper_res (c + Q) (by omega), hper_res c hc, Nat.add_mod_right]

/-- **Ultimate Period Divisibility (`P_asym ∣ Q`):**
The minimal positive eventual period `asymPeriod ℋ w νs` is positive, is an actual eventual
period of `Δ`, and divides EVERY optimal denominator `Q`. -/
theorem asymPeriod_dvd_denom {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q : ℕ}
    (hOpt : IsFracOpt ℋ w νs) (hDen : HasOptDenom ℋ w νs Q) :
    0 < asymPeriod ℋ w νs ∧
    (∃ C : ℕ, ∀ c ≥ C,
      dilationLoss ℋ w νs (c + asymPeriod ℋ w νs) = dilationLoss ℋ w νs c) ∧
    asymPeriod ℋ w νs ∣ Q := by
  rcases dilationLoss_eventually_periodic hOpt hDen with ⟨C_Q, _, _, hper_Q⟩
  let S_per : Set ℕ := { p : ℕ | 0 < p ∧ ∃ C : ℕ, ∀ c ≥ C,
    dilationLoss ℋ w νs (c + p) = dilationLoss ℋ w νs c }
  have hQ_mem : Q ∈ S_per := ⟨hDen.1, C_Q, hper_Q⟩
  have hP_mem : asymPeriod ℋ w νs ∈ S_per := Nat.sInf_mem ⟨Q, hQ_mem⟩
  rcases hP_mem with ⟨hPpos, C_P, hper_P⟩
  refine ⟨hPpos, ⟨C_P, hper_P⟩, ?_⟩
  set P := asymPeriod ℋ w νs
  have hiter : ∀ k c, C_P ≤ c → dilationLoss ℋ w νs (c + k * P) = dilationLoss ℋ w νs c := by
    intro k
    induction k with
    | zero => intro c _; simp
    | succ k ih =>
      intro c hc
      have hrew : c + (k + 1) * P = (c + k * P) + P := by ring
      rw [hrew, hper_P (c + k * P) (by omega), ih c hc]
  have hrem0 : Q % P = 0 := by
    by_contra hne
    have hr_pos : 0 < Q % P := Nat.pos_of_ne_zero hne
    have hr_lt : Q % P < P := Nat.mod_lt Q hPpos
    have hr_per : Q % P ∈ S_per := by
      refine ⟨hr_pos, max C_P C_Q, fun c hc => ?_⟩
      have hCP : C_P ≤ c + Q % P := le_trans (le_max_left C_P C_Q) (by omega)
      have hCQ : C_Q ≤ c := le_trans (le_max_right C_P C_Q) hc
      have hdiv : c + Q % P + (Q / P) * P = c + Q := by
        have := Nat.div_add_mod Q P; linarith
      calc dilationLoss ℋ w νs (c + Q % P)
          = dilationLoss ℋ w νs ((c + Q % P) + (Q / P) * P) := (hiter (Q / P) (c + Q % P) hCP).symm
        _ = dilationLoss ℋ w νs (c + Q) := by rw [hdiv]
        _ = dilationLoss ℋ w νs c := hper_Q c hCQ
    have hle : P ≤ Q % P := Nat.sInf_le hr_per
    omega
  exact Nat.dvd_of_mod_eq_zero hrem0

/-- **Dual-Face Congruence Certificate for `C₀ = 1`:**
If `δ₀(c % Q) ≤ Δ(c)` for all `c ≥ 1` and equality holds for `c ∈ {1, ..., Q}`, then
`Δ(c) = δ₀(c % Q)` holds for ALL `c ≥ 1` (zero pre-periodic transient). -/
theorem dilationLoss_congruence_cert {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q : ℕ}
    (hOpt : IsFracOpt ℋ w νs) (hDen : HasOptDenom ℋ w νs Q)
    (δ₀ : ℕ → ℚ)
    (hlower : ∀ c ≥ 1, δ₀ (c % Q) ≤ dilationLoss ℋ w νs c)
    (hbase : ∀ r, 1 ≤ r → r ≤ Q → dilationLoss ℋ w νs r = δ₀ (r % Q)) :
    ∀ c ≥ 1, dilationLoss ℋ w νs c = δ₀ (c % Q) := by
  have hQpos : 0 < Q := hDen.1
  intro c hc
  by_cases hdvd : c % Q = 0
  · have hmul : c = (c / Q) * Q := by have := Nat.div_add_mod c Q; linarith
    have h0 : dilationLoss ℋ w νs c = 0 := by
      rw [hmul]; exact dilationLoss_mul_denom_eq_zero hOpt hDen (c / Q)
    have hQ0 : δ₀ 0 = 0 := by
      have h1 := hbase Q hQpos le_rfl
      rw [Nat.mod_self] at h1
      have h2 := dilationLoss_mul_denom_eq_zero hOpt hDen 1
      rw [one_mul] at h2
      linarith
    rw [h0, hdvd, hQ0]
  · have hr_pos : 1 ≤ c % Q := Nat.pos_of_ne_zero hdvd
    have hr_le : c % Q ≤ Q := (Nat.mod_lt c hQpos).le
    have hsplit : c = (c / Q) * Q + c % Q := by have := Nat.div_add_mod c Q; linarith
    have hupper : dilationLoss ℋ w νs c ≤ δ₀ (c % Q) := by
      calc dilationLoss ℋ w νs c
          = dilationLoss ℋ w νs ((c / Q) * Q + c % Q) := by rw [← hsplit]
        _ ≤ dilationLoss ℋ w νs ((c / Q) * Q) + dilationLoss ℋ w νs (c % Q) :=
            dilationLoss_subadditive hOpt _ _
        _ = dilationLoss ℋ w νs (c % Q) := by
            rw [dilationLoss_mul_denom_eq_zero hOpt hDen (c / Q), zero_add]
        _ = δ₀ ((c % Q) % Q) := hbase (c % Q) hr_pos hr_le
        _ = δ₀ (c % Q) := by rw [Nat.mod_mod]
    exact le_antisymm hupper (hlower c hc)

/-- **Sylvester's Frobenius Coin-Exchange Theorem (Elementary 10-Line Proof):**
If `gcd(Q₁, Q₂) = 1` with `Q₁, Q₂ ≥ 1`, then every `c ≥ (Q₁ - 1) * (Q₂ - 1)` is a nonnegative
integer combination `c = a * Q₁ + b * Q₂`. -/
theorem sylvester_frobenius {Q₁ Q₂ : ℕ} (h1 : 0 < Q₁) (h2 : 0 < Q₂)
    (hcop : Nat.Coprime Q₁ Q₂) {c : ℕ} (hc : (Q₁ - 1) * (Q₂ - 1) ≤ c) :
    ∃ a b : ℕ, c = a * Q₁ + b * Q₂ := by
  have hQ1Z : (0 : ℤ) < (Q₁ : ℤ) := Int.natCast_pos.mpr h1
  have hbez : (Q₁ : ℤ) * Int.gcdA (Q₁ : ℤ) (Q₂ : ℤ) +
      (Q₂ : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ) = 1 := by
    have h := Int.gcd_eq_gcd_ab (Q₁ : ℤ) (Q₂ : ℤ)
    have hgcd : (Int.gcd (Q₁ : ℤ) (Q₂ : ℤ) : ℤ) = 1 := by
      have : Int.gcd (Q₁ : ℤ) (Q₂ : ℤ) = Nat.gcd Q₁ Q₂ := Int.gcd_natCast_natCast Q₁ Q₂
      rw [this, hcop.gcd_eq_one]
      rfl
    linarith
  let bZ : ℤ := ((c : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ)) % (Q₁ : ℤ)
  have hbZ_nn : 0 ≤ bZ := Int.emod_nonneg _ (ne_of_gt hQ1Z)
  have hbZ_lt : bZ < (Q₁ : ℤ) := Int.emod_lt_of_pos _ hQ1Z
  let b : ℕ := bZ.toNat
  have hb_cast : (b : ℤ) = bZ := Int.toNat_of_nonneg hbZ_nn
  have hb_le : b ≤ Q₁ - 1 := by omega
  have hdvd : (Q₁ : ℤ) ∣ ((c : ℤ) - (b : ℤ) * (Q₂ : ℤ)) := by
    have hmod_b : bZ % (Q₁ : ℤ) = ((c : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ)) % (Q₁ : ℤ) :=
      Int.emod_emod _ _
    have hdiff_b : (Q₁ : ℤ) ∣ ((c : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ) - bZ) := by
      have hq := Int.mul_ediv_add_emod ((c : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ)) (Q₁ : ℤ)
      exact ⟨((c : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ)) / (Q₁ : ℤ), by linarith⟩
    rcases hdiff_b with ⟨t, ht⟩
    refine ⟨(c : ℤ) * Int.gcdA (Q₁ : ℤ) (Q₂ : ℤ) + t * (Q₂ : ℤ), ?_⟩
    rw [hb_cast]
    have h1' : (c : ℤ) * ((Q₁ : ℤ) * Int.gcdA (Q₁ : ℤ) (Q₂ : ℤ) +
        (Q₂ : ℤ) * Int.gcdB (Q₁ : ℤ) (Q₂ : ℤ)) = (c : ℤ) := by rw [hbez, mul_one]
    nlinarith
  rcases hdvd with ⟨aZ, haZ⟩
  have hgt_neg : -(Q₁ : ℤ) < (c : ℤ) - (b : ℤ) * (Q₂ : ℤ) := by
    have hcZ : (((Q₁ - 1) * (Q₂ - 1) : ℕ) : ℤ) ≤ (c : ℤ) := Int.ofNat_le.mpr hc
    have hQ1_sub : ((Q₁ - 1 : ℕ) : ℤ) = (Q₁ : ℤ) - 1 := by omega
    have hQ2_sub : ((Q₂ - 1 : ℕ) : ℤ) = (Q₂ : ℤ) - 1 := by omega
    rw [Nat.cast_mul, hQ1_sub, hQ2_sub] at hcZ
    have hbZ_le : (b : ℤ) ≤ (Q₁ : ℤ) - 1 := by omega
    nlinarith
  have haZ_nn : 0 ≤ aZ := by
    by_contra hneg
    have hle : aZ ≤ -1 := by omega
    nlinarith
  refine ⟨aZ.toNat, b, ?_⟩
  have ha_cast : (aZ.toNat : ℤ) = aZ := Int.toNat_of_nonneg haZ_nn
  have hEqZ : (c : ℤ) = ((aZ.toNat * Q₁ + b * Q₂ : ℕ) : ℤ) := by
    push_cast
    rw [ha_cast]
    linarith
  exact Int.ofNat.inj hEqZ

/-- **Frobenius Period-Collapse Law:**
If `ℋ` admits optimal fractional packings of coprime denominators `Q₁, Q₂`, then
`Δ(c) = 0` for ALL `c ≥ (Q₁ - 1) * (Q₂ - 1)` and the minimal asymptotic period collapses to `1`. -/
theorem frobenius_period_collapse {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ} {Q₁ Q₂ : ℕ}
    (hOpt : IsFracOpt ℋ w νs)
    (hDen₁ : HasOptDenom ℋ w νs Q₁) (hDen₂ : HasOptDenom ℋ w νs Q₂)
    (hcop : Nat.Coprime Q₁ Q₂) :
    (∀ c : ℕ, (Q₁ - 1) * (Q₂ - 1) ≤ c → dilationLoss ℋ w νs c = 0) ∧
    asymPeriod ℋ w νs = 1 := by
  have hzero : ∀ c : ℕ, (Q₁ - 1) * (Q₂ - 1) ≤ c → dilationLoss ℋ w νs c = 0 := by
    intro c hc
    rcases sylvester_frobenius hDen₁.1 hDen₂.1 hcop hc with ⟨a, b, rfl⟩
    have hle : dilationLoss ℋ w νs (a * Q₁ + b * Q₂) ≤ 0 := by
      calc dilationLoss ℋ w νs (a * Q₁ + b * Q₂)
          ≤ dilationLoss ℋ w νs (a * Q₁) + dilationLoss ℋ w νs (b * Q₂) :=
            dilationLoss_subadditive hOpt _ _
        _ = 0 := by
            rw [dilationLoss_mul_denom_eq_zero hOpt hDen₁ a,
                dilationLoss_mul_denom_eq_zero hOpt hDen₂ b, add_zero]
    exact le_antisymm hle (dilationLoss_nonneg hOpt _)
  have ⟨hPpos, _, hP1⟩ := asymPeriod_dvd_denom hOpt hDen₁
  have ⟨_, _, hP2⟩ := asymPeriod_dvd_denom hOpt hDen₂
  have hPgcd : asymPeriod ℋ w νs ∣ Nat.gcd Q₁ Q₂ := Nat.dvd_gcd hP1 hP2
  rw [hcop.gcd_eq_one] at hPgcd
  exact ⟨hzero, Nat.dvd_one.mp hPgcd⟩

/-! #### Exact Fractional-Optimum Denominator Spectrum, Base-`b` Criterion & Basic-Solution Rounding -/

/-- **Automatic Existence of an Optimal Common Denominator:**
Every rational fractional optimum `IsFracOpt ℋ w νs` automatically admits a positive common
denominator `Q > 0` (`HasOptDenom ℋ w νs Q`). -/
theorem isFracOpt_exists_hasOptDenom {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    ∃ Q : ℕ, HasOptDenom ℋ w νs Q := by
  obtain ⟨y, hy, hval⟩ := hOpt.1
  let Q : ℕ := ∏ H ∈ ℋ.edges, (y H).den
  have hQpos : 0 < Q := Finset.prod_pos fun H _ => (y H).den_pos
  refine ⟨Q, hQpos, y, hy, hval, fun H hH => ?_⟩
  have hdvd : (y H).den ∣ Q := Finset.dvd_prod_of_mem (fun H' => (y H').den) hH
  let k : ℕ := Q / (y H).den
  have hk_mul : (y H).den * k = Q := Nat.mul_div_cancel' hdvd
  have hk_ne : (k : ℚ) ≠ 0 := by
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, mul_zero] at hk_mul
      omega
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk_pos)
  have hnum_nn : 0 ≤ (y H).num := Rat.num_nonneg.mpr (hy.1 H)
  refine ⟨(y H).num.toNat * k, ?_⟩
  have hnum_cast : (((y H).num.toNat : ℕ) : ℚ) = ((y H).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nn
  have hQ_cast : (Q : ℚ) = ((y H).den : ℚ) * (k : ℚ) := by exact_mod_cast hk_mul.symm
  rw [Nat.cast_mul, hnum_cast, hQ_cast, mul_div_mul_right _ _ hk_ne, Rat.num_div_den]

/-- **Exact Characterization of Optimal Denominators:**
For every positive `Q > 0`, `HasOptDenom ℋ w νs Q` holds iff `dilationLoss ℋ w νs Q = 0`. -/
theorem hasOptDenom_iff_dilationLoss_eq_zero {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) {Q : ℕ} (hQ : 0 < Q) :
    HasOptDenom ℋ w νs Q ↔ dilationLoss ℋ w νs Q = 0 := by
  constructor
  · intro hDen
    simpa [one_mul] using dilationLoss_mul_denom_eq_zero hOpt hDen 1
  · intro hloss
    have hQpos_rat : (0 : ℚ) < (Q : ℚ) := Nat.cast_pos.mpr hQ
    have hQne : (Q : ℚ) ≠ 0 := ne_of_gt hQpos_rat
    obtain ⟨x, hx, hval⟩ := exists_opt_intPacking hOpt Q
    have hnu_eq : (nuDilated ℋ w Q : ℚ) = (Q : ℚ) * νs := by
      dsimp only [dilationLoss] at hloss
      linarith
    let y : Finset E → ℚ := fun H => (x H : ℚ) / (Q : ℚ)
    refine ⟨hQ, y, ⟨fun H => div_nonneg (Nat.cast_nonneg _) hQpos_rat.le,
      fun H hH => by simp [y, hx.1 H hH], fun e => ?_⟩, ?_, fun H _ => ⟨x H, rfl⟩⟩
    · have hsum : (∑ H ∈ ℋ.edges, if e ∈ H then y H else 0) =
          ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) / (Q : ℚ) := by
        rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun H _ => by split_ifs <;> simp [y, div_eq_mul_inv]
      rw [hsum, div_le_iff₀ hQpos_rat]
      have hnat : (∑ H ∈ ℋ.edges, if e ∈ H then x H else 0) ≤ Q * w e := hx.2 e
      have hq : ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) ≤ (Q : ℚ) * (w e : ℚ) := by
        exact_mod_cast hnat
      linarith
    · calc fracPackingVal ℋ y
          = (packingVal ℋ x : ℚ) / (Q : ℚ) := by
            simp only [fracPackingVal, packingVal, y, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        _ = (nuDilated ℋ w Q : ℚ) / (Q : ℚ) := by rw [hval]
        _ = ((Q : ℚ) * νs) / (Q : ℚ) := by rw [hnu_eq]
        _ = νs := mul_div_cancel_left₀ νs hQne

/-- **Unconditional Period Specification (`IsFracOpt` Alone):**
Without any external denominator assumption, `asymPeriod ℋ w νs` is positive, is an eventual
period of `dilationLoss`, and divides EVERY optimal denominator `Q`. -/
theorem asymPeriod_spec_of_isFracOpt {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    0 < asymPeriod ℋ w νs ∧
    (∃ C : ℕ, ∀ c ≥ C,
      dilationLoss ℋ w νs (c + asymPeriod ℋ w νs) = dilationLoss ℋ w νs c) ∧
    ∀ Q : ℕ, HasOptDenom ℋ w νs Q → asymPeriod ℋ w νs ∣ Q := by
  obtain ⟨Q₀, hDen₀⟩ := isFracOpt_exists_hasOptDenom hOpt
  obtain ⟨hPpos, hper, _⟩ := asymPeriod_dvd_denom hOpt hDen₀
  exact ⟨hPpos, hper, fun Q hDen => (asymPeriod_dvd_denom hOpt hDen).2.2⟩

/-- **Eventual Saturation of Multiples of `asymPeriod`:**
Every sufficiently large positive multiple of `asymPeriod ℋ w νs` is an optimal common
denominator (`HasOptDenom ℋ w νs c`). -/
theorem exists_threshold_dvd_asymPeriod_hasOptDenom {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    ∃ C : ℕ, ∀ c : ℕ, C ≤ c → 0 < c → asymPeriod ℋ w νs ∣ c →
      HasOptDenom ℋ w νs c := by
  obtain ⟨Q₀, hDen₀⟩ := isFracOpt_exists_hasOptDenom hOpt
  obtain ⟨hPpos, ⟨C_P, hper_P⟩, _⟩ := asymPeriod_spec_of_isFracOpt hOpt
  set P := asymPeriod ℋ w νs
  have hiter : ∀ k c : ℕ, C_P ≤ c → dilationLoss ℋ w νs (c + k * P) = dilationLoss ℋ w νs c := by
    intro k
    induction k with
    | zero => intro c _; simp
    | succ k ih =>
      intro c hc
      have hrew : c + (k + 1) * P = (c + k * P) + P := by ring
      rw [hrew, hper_P (c + k * P) (by omega), ih c hc]
  refine ⟨C_P, fun c hc hc_pos hdvd => ?_⟩
  rcases hdvd with ⟨m, rfl⟩
  have hQ₀_pos : 0 < Q₀ := hDen₀.1
  have hmul : P * m + (m * (Q₀ - 1)) * P = (P * m) * Q₀ := by
    have h1 : Q₀ = 1 + (Q₀ - 1) := by omega
    calc P * m + (m * (Q₀ - 1)) * P
        = (P * m) * (1 + (Q₀ - 1)) := by ring
      _ = (P * m) * Q₀ := by rw [← h1]
  have hloss0 : dilationLoss ℋ w νs (P * m) = 0 := by
    calc dilationLoss ℋ w νs (P * m)
        = dilationLoss ℋ w νs (P * m + (m * (Q₀ - 1)) * P) := (hiter (m * (Q₀ - 1)) (P * m) hc).symm
      _ = dilationLoss ℋ w νs ((P * m) * Q₀) := by rw [hmul]
      _ = 0 := dilationLoss_mul_denom_eq_zero hOpt hDen₀ (P * m)
  exact (hasOptDenom_iff_dilationLoss_eq_zero hOpt hc_pos).mpr hloss0

/-- **Exact GCD Characterization of `asymPeriod`:**
`asymPeriod ℋ w νs` is the EXACT greatest common divisor of all optimal denominators:
a natural number `d` divides `asymPeriod ℋ w νs` iff `d` divides every optimal denominator `Q`. -/
theorem dvd_asymPeriod_iff_forall_hasOptDenom_dvd {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (d : ℕ) :
    d ∣ asymPeriod ℋ w νs ↔ ∀ Q : ℕ, HasOptDenom ℋ w νs Q → d ∣ Q := by
  obtain ⟨hPpos, _, hdvd_all⟩ := asymPeriod_spec_of_isFracOpt hOpt
  constructor
  · intro hdP Q hDen
    exact dvd_trans hdP (hdvd_all Q hDen)
  · intro hforall
    obtain ⟨C, hsat⟩ := exists_threshold_dvd_asymPeriod_hasOptDenom hOpt
    set P := asymPeriod ℋ w νs
    let m : ℕ := max C 1
    have hm1 : 1 ≤ m := le_max_right C 1
    have hCm : C ≤ m * P := by
      have h1 : C ≤ m := le_max_left C 1
      have h2 : m ≤ m * P := Nat.le_mul_of_pos_right m hPpos
      omega
    have hDen1 : HasOptDenom ℋ w νs (m * P) :=
      hsat (m * P) hCm (Nat.mul_pos (by omega) hPpos) (dvd_mul_left P m)
    have hDen2 : HasOptDenom ℋ w νs ((m + 1) * P) :=
      hsat ((m + 1) * P) (by nlinarith) (Nat.mul_pos (by omega) hPpos) (dvd_mul_left P (m + 1))
    have hd1 : d ∣ m * P := hforall (m * P) hDen1
    have hd2 : d ∣ m * P + P := by
      have heq : (m + 1) * P = m * P + P := by ring
      rw [← heq]
      exact hforall ((m + 1) * P) hDen2
    exact (Nat.dvd_add_right hd1).mp hd2

/-- **Two-Witness Realization of `asymPeriod` as a Pairwise GCD:**
There exist two optimal common denominators `Q₁, Q₂` with `Nat.gcd Q₁ Q₂ = asymPeriod ℋ w νs`. -/
theorem exists_two_optDenoms_gcd_eq_asymPeriod {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    ∃ Q₁ Q₂ : ℕ, HasOptDenom ℋ w νs Q₁ ∧ HasOptDenom ℋ w νs Q₂ ∧
      Nat.gcd Q₁ Q₂ = asymPeriod ℋ w νs := by
  obtain ⟨hPpos, _, _⟩ := asymPeriod_spec_of_isFracOpt hOpt
  obtain ⟨C, hsat⟩ := exists_threshold_dvd_asymPeriod_hasOptDenom hOpt
  set P := asymPeriod ℋ w νs
  let m : ℕ := max C 1
  have hm1 : 1 ≤ m := le_max_right C 1
  have hCm : C ≤ m * P := le_trans (le_max_left C 1) (Nat.le_mul_of_pos_right m hPpos)
  refine ⟨m * P, (m + 1) * P,
    hsat (m * P) hCm (Nat.mul_pos (by omega) hPpos) (dvd_mul_left P m),
    hsat ((m + 1) * P) (by nlinarith) (Nat.mul_pos (by omega) hPpos) (dvd_mul_left P (m + 1)), ?_⟩
  rw [Nat.gcd_mul_right, Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m), one_mul]

/-- **General Base-`b` Optimal Packing Criterion:**
For any base `b ≥ 2`, an optimal packing with denominator `b ^ k` exists iff `asymPeriod ℋ w νs`
divides some power `b ^ k`. -/
theorem hasOptDenom_base_pow_iff {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) {b : ℕ} (hb : 2 ≤ b) :
    (∃ k : ℕ, HasOptDenom ℋ w νs (b ^ k)) ↔
    (∃ k : ℕ, asymPeriod ℋ w νs ∣ b ^ k) := by
  constructor
  · rintro ⟨k, hDen⟩
    exact ⟨k, (asymPeriod_spec_of_isFracOpt hOpt).2.2 (b ^ k) hDen⟩
  · rintro ⟨k₀, hdvd⟩
    obtain ⟨C, hsat⟩ := exists_threshold_dvd_asymPeriod_hasOptDenom hOpt
    let k : ℕ := max k₀ C
    have hk_le : C ≤ b ^ k := by
      have hlt : k < b ^ k := Nat.lt_pow_self (by omega : 1 < b)
      have hCk : C ≤ k := le_max_right k₀ C
      omega
    have hpow_pos : 0 < b ^ k := pow_pos (by omega) k
    have hpow_dvd : asymPeriod ℋ w νs ∣ b ^ k :=
      dvd_trans hdvd (Nat.pow_dvd_pow b (le_max_left k₀ C))
    exact ⟨k, hsat (b ^ k) hk_le hpow_pos hpow_dvd⟩

/-- **Dyadic Optimal Packing Criterion (Divisibility Form):**
An optimal dyadic packing (denominator `2 ^ k`) exists iff `asymPeriod ℋ w νs ∣ 2 ^ k` for some `k`. -/
theorem hasOptDenom_dyadic_iff_dvd {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    (∃ k : ℕ, HasOptDenom ℋ w νs (2 ^ k)) ↔
    (∃ k : ℕ, asymPeriod ℋ w νs ∣ 2 ^ k) :=
  hasOptDenom_base_pow_iff hOpt le_rfl

/-- **Dyadic Optimal Packing Criterion (Exact Power-of-2 Form):**
An optimal dyadic packing (denominator `2 ^ k`) exists iff `asymPeriod ℋ w νs` is a power of `2`
(including `1 = 2 ^ 0`). -/
theorem hasOptDenom_dyadic_iff {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    (∃ k : ℕ, HasOptDenom ℋ w νs (2 ^ k)) ↔
    (∃ k : ℕ, asymPeriod ℋ w νs = 2 ^ k) := by
  rw [hasOptDenom_dyadic_iff_dvd hOpt]
  constructor
  · rintro ⟨k, hdvd⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨j, hj⟩
  · rintro ⟨k, heq⟩
    exact ⟨k, heq ▸ dvd_refl _⟩

/-- **Basic Rational Optimal Packing Theorem (`|supp| ≤ |E|`):**
Every finite clutter `(ℋ, w)` on a finite ground set `E` attains its fractional packing optimum at
a **rational** basic solution `y : Finset E → ℚ` whose positive support has cardinality at most
`Fintype.card E`. -/
theorem exists_basic_opt_fracPacking [Fintype E] (ℋ : FinClutter E) (w : E → ℕ) :
    ∃ y : Finset E → ℚ,
      IsFracPacking ℋ w y ∧
      IsFracOpt ℋ w (fracPackingVal ℋ y) ∧
      (ℋ.edges.filter fun H => 0 < y H).card ≤ Fintype.card E := by
  classical
  let C := {H : Finset E // H ∈ ℋ.edges}
  let M : Matrix E C ℤ := fun e H => if e ∈ H.1 then 1 else 0
  let Wmax : ℕ := (∑ e : E, w e) + 1
  have hM_nn : ∀ (e : E) (H : C), (0 : ℝ) ≤ (M e H : ℝ) := fun e H => by
    dsimp only [M]; split_ifs <;> norm_num
  have hP_ne : (TotalUnimodularity.BoxPoly M (fun _ => 0) (fun _ => (Wmax : ℤ))
      (fun _ => -1) (fun e => (w e : ℤ))).Nonempty := by
    refine ⟨fun _ => 0, fun _ => ⟨by simp, by positivity⟩, fun e => ?_⟩
    simp only [mul_zero, Finset.sum_const_zero, Int.cast_neg, Int.cast_one, Int.cast_natCast]
    exact ⟨by norm_num, Nat.cast_nonneg _⟩
  obtain ⟨xStar, hxStarP, hxStar_min, hker⟩ :=
    boxPoly_exists_min_trivial_tight_kernel M (fun _ => 0) (fun _ => (Wmax : ℤ))
      (fun _ => -1) (fun e => (w e : ℤ)) (fun _ => (-1 : ℝ)) hP_ne
  -- Strict slack at upper box bound `Wmax` and lower row bound `-1` for every point of `BoxPoly`.
  have hxStar_lt_Wmax : ∀ H : C, xStar H < (Wmax : ℝ) := by
    intro H
    obtain ⟨e₀, he₀⟩ := ℋ.nonempty_edge H.1 H.2
    have hle1 : xStar H ≤ ∑ H' : C, (M e₀ H' : ℝ) * xStar H' := by
      have hterm : (M e₀ H : ℝ) * xStar H = xStar H := by simp [M, he₀]
      rw [← hterm]
      exact Finset.single_le_sum (f := fun H' : C => (M e₀ H' : ℝ) * xStar H')
        (fun H' _ => mul_nonneg (hM_nn e₀ H') (by simpa using (hxStarP.1 H').1))
        (Finset.mem_univ H)
    have hle2 : ∑ H' : C, (M e₀ H' : ℝ) * xStar H' ≤ (w e₀ : ℝ) := by
      simpa using (hxStarP.2 e₀).2
    have hle3 : w e₀ ≤ ∑ e : E, w e :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₀)
    have hle3R : (w e₀ : ℝ) ≤ (∑ e : E, w e : ℕ) := by exact_mod_cast hle3
    have hW : (Wmax : ℝ) = ((∑ e : E, w e : ℕ) : ℝ) + 1 := by simp [Wmax]
    linarith
  have hrow_gt_neg1 : ∀ e : E, ((-1 : ℤ) : ℝ) < ∑ H : C, (M e H : ℝ) * xStar H := by
    intro e
    have hnn : (0 : ℝ) ≤ ∑ H : C, (M e H : ℝ) * xStar H :=
      Finset.sum_nonneg fun H _ => mul_nonneg (hM_nn e H) (by simpa using (hxStarP.1 H).1)
    simp only [Int.cast_neg, Int.cast_one]
    linarith
  let S : Finset C := Finset.univ.filter fun H => 0 < xStar H
  let T : Finset E := Finset.univ.filter fun e => ∑ H : C, (M e H : ℝ) * xStar H = (w e : ℝ)
  have hzero_off_S : ∀ H : C, H ∉ S → xStar H = 0 := by
    intro H hH
    have hge : 0 ≤ xStar H := by simpa using (hxStarP.1 H).1
    have hle : xStar H ≤ 0 := not_lt.mp fun hpos => hH (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hpos⟩)
    exact le_antisymm hle hge
  -- Trivial kernel restricted to positive support `S` and tight rows `T`.
  have hker_ST : ∀ dS : {H : C // H ∈ S} → ℝ,
      (∀ e : {e : E // e ∈ T}, ∑ H : {H : C // H ∈ S}, (M e.1 H.1 : ℝ) * dS H = 0) → dS = 0 := by
    intro dS hdS
    let d : C → ℝ := fun H => if h : H ∈ S then dS ⟨H, h⟩ else 0
    have hd_zero : d = 0 := by
      apply hker d
      · intro H hH
        rcases hH with h0 | hW
        · have hnotS : H ∉ S := fun h => by
            have := (Finset.mem_filter.mp h).2; simp only [Int.cast_zero] at h0; linarith
          simp [d, hnotS]
        · exfalso
          have hlt := hxStar_lt_Wmax H
          simp only [Int.cast_natCast] at hW
          linarith
      · intro e he
        rcases he with hL | hU
        · exact False.elim ((ne_of_gt (hrow_gt_neg1 e)) hL)
        · have heT : e ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simpa using hU⟩
          have hsum : ∑ H : C, (M e H : ℝ) * d H =
              ∑ H : {H : C // H ∈ S}, (M e H.1 : ℝ) * dS H := by
            trans ∑ H ∈ S, (M e H : ℝ) * d H
            · symm
              refine Finset.sum_subset (Finset.subset_univ S) fun H _ hnot => by simp [d, hnot]
            · rw [← Finset.sum_attach S]
              refine Finset.sum_congr rfl fun H _ => by simp [d, H.2]
          rw [hsum]
          exact hdS ⟨e, heT⟩
    funext H
    have := congrFun hd_zero H.1
    simpa [d, H.2] using this
  -- Part 1: Support size bound `|S| ≤ |T| ≤ |E|` by injectivity of the tight-row linear map.
  have hS_le_E : S.card ≤ Fintype.card E := by
    let φ : ({H : C // H ∈ S} → ℝ) →ₗ[ℝ] ({e : E // e ∈ T} → ℝ) :=
      { toFun := fun v e => ∑ H : {H : C // H ∈ S}, (M e.1 H.1 : ℝ) * v H
        map_add' := fun v₁ v₂ => by
          funext e; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          funext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun H _ => by ring }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      exact hker_ST v (fun e => congrFun hv e)
    have hfr := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [Module.finrank_pi ℝ, Module.finrank_pi ℝ, Fintype.card_coe, Fintype.card_coe] at hfr
    exact hfr.trans (Finset.card_le_univ T)
  -- Part 2: Rationality of `xStar` via Cramer's rule on a nonsingular `|S| × |S|` submatrix.
  obtain ⟨f, hdet_real_ne⟩ := exists_nonsingular_row_subset_box
    (fun (e : {e : E // e ∈ T}) (H : {H : C // H ∈ S}) => (M e.1 H.1 : ℝ)) hker_ST
  let eS : Fin (Fintype.card {H : C // H ∈ S}) ≃ {H : C // H ∈ S} :=
    (Fintype.equivFin {H : C // H ∈ S}).symm
  let B_int : Matrix (Fin (Fintype.card {H : C // H ∈ S}))
      (Fin (Fintype.card {H : C // H ∈ S})) ℤ :=
    Matrix.of fun k j => M (f k).1 (eS j).1
  have hB_map : B_int.map (Int.cast : ℤ → ℝ) =
      Matrix.of (fun k j => (M (f k).1 (eS j).1 : ℝ)) := by
    ext k j; simp [B_int]
  have hdet_int_ne : B_int.det ≠ 0 := by
    intro h0
    apply hdet_real_ne
    rw [← hB_map]
    change ((Int.castRingHom ℝ).mapMatrix B_int).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hdet_R_ne : (B_int.det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet_int_ne
  let b_int : Fin (Fintype.card {H : C // H ∈ S}) → ℤ := fun k => (w (f k).1 : ℤ)
  let q_fin : Fin (Fintype.card {H : C // H ∈ S}) → ℚ := fun j =>
    ((∑ k, B_int.adjugate j k * b_int k : ℤ) : ℚ) / (B_int.det : ℚ)
  have hxStar_eq_q : ∀ j : Fin (Fintype.card {H : C // H ∈ S}),
      xStar (eS j).1 = (q_fin j : ℝ) := by
    intro j
    have hBx : ∀ k : Fin (Fintype.card {H : C // H ∈ S}),
        ∑ l : Fin (Fintype.card {H : C // H ∈ S}), (B_int k l : ℝ) * xStar (eS l).1 =
          (b_int k : ℝ) := by
      intro k
      have htight := (Finset.mem_filter.mp (f k).2).2
      have hsub : ∑ H : C, (M (f k).1 H : ℝ) * xStar H =
          ∑ H : {H : C // H ∈ S}, (M (f k).1 H.1 : ℝ) * xStar H.1 := by
        trans ∑ H ∈ S, (M (f k).1 H : ℝ) * xStar H
        · symm
          refine Finset.sum_subset (Finset.subset_univ S) fun H _ hnot => by
            rw [hzero_off_S H hnot, mul_zero]
        · rw [← Finset.sum_attach S]; rfl
      rw [hsub, ← Equiv.sum_comp eS] at htight
      simpa [B_int, b_int] using htight
    have hmul : (B_int.det : ℝ) * xStar (eS j).1 =
        ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by
      calc (B_int.det : ℝ) * xStar (eS j).1
          = ∑ l, (if j = l then (B_int.det : ℝ) else 0) * xStar (eS l).1 := by
              rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp
        _ = ∑ l, (∑ k, (B_int.adjugate j k : ℝ) * (B_int k l : ℝ)) * xStar (eS l).1 := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have h1 := congrFun (congrFun (Matrix.adjugate_mul B_int) j) l
              simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
                mul_ite, mul_one, mul_zero] at h1
              have h1R : ∑ k, (B_int.adjugate j k : ℝ) * (B_int k l : ℝ) =
                  if j = l then (B_int.det : ℝ) else 0 := by
                have hc := congrArg (Int.cast : ℤ → ℝ) h1
                simpa using hc
              rw [h1R]
        _ = ∑ k, (B_int.adjugate j k : ℝ) * ∑ l, (B_int k l : ℝ) * xStar (eS l).1 := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) :=
              Finset.sum_congr rfl fun k _ => by rw [hBx k]
    have hq_cast : (q_fin j : ℝ) =
        (∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ)) / (B_int.det : ℝ) := by
      simp [q_fin]
    rw [hq_cast, eq_div_iff hdet_R_ne, mul_comm]
    exact hmul
  -- Assemble the rational basic vector `y : Finset E → ℚ`.
  let y : Finset E → ℚ := fun H =>
    if hH : H ∈ ℋ.edges then
      if hS : ⟨H, hH⟩ ∈ S then q_fin (eS.symm ⟨⟨H, hH⟩, hS⟩) else 0
    else 0
  have hy_cast : ∀ H : C, (y H.1 : ℝ) = xStar H := by
    intro H
    dsimp only [y]
    rw [dite_eq_left H.2]
    by_cases hS : H ∈ S
    · rw [dite_eq_left hS]
      have := hxStar_eq_q (eS.symm ⟨H, hS⟩)
      simpa using this.symm
    · rw [dite_eq_right hS, Rat.cast_zero, hzero_off_S H hS]
  have hy_pack : IsFracPacking ℋ w y := by
    refine ⟨fun H => ?_, fun H hH => by simp [y, hH], fun e => ?_⟩
    · by_cases hH : H ∈ ℋ.edges
      · have hnnR : (0 : ℝ) ≤ (y H : ℝ) := by
          rw [hy_cast ⟨H, hH⟩]; simpa using (hxStarP.1 ⟨H, hH⟩).1
        exact_mod_cast hnnR
      · simp [y, hH]
    · have hleR : ((∑ H ∈ ℋ.edges, if e ∈ H then y H else 0 : ℚ) : ℝ) ≤ ((w e : ℚ) : ℝ) := by
        rw [Rat.cast_sum]
        have h1 : (∑ H ∈ ℋ.edges, ((if e ∈ H then y H else 0 : ℚ) : ℝ)) =
            ∑ H : C, (M e H : ℝ) * xStar H := by
          rw [← Finset.sum_attach ℋ.edges]
          refine Finset.sum_congr rfl fun H _ => ?_
          dsimp only [M]
          split_ifs with heH
          · simp [hy_cast H]
          · simp
        rw [h1]
        simpa using (hxStarP.2 e).2
      exact_mod_cast hleR
  have hy_opt : IsFracOpt ℋ w (fracPackingVal ℋ y) := by
    refine ⟨⟨y, hy_pack, rfl⟩, fun y' hy' => ?_⟩
    let x' : C → ℝ := fun H => (y' H.1 : ℝ)
    have hx'_P : x' ∈ TotalUnimodularity.BoxPoly M (fun _ => 0) (fun _ => (Wmax : ℤ))
        (fun _ => -1) (fun e => (w e : ℤ)) := by
      refine ⟨fun H => ⟨by dsimp only [x']; simp only [Int.cast_zero]; exact Rat.cast_nonneg.mpr (hy'.1 H.1), ?_⟩, fun e => ?_⟩
      · obtain ⟨e₀, he₀⟩ := ℋ.nonempty_edge H.1 H.2
        have h1 : y' H.1 ≤ ∑ H' ∈ ℋ.edges, if e₀ ∈ H' then y' H' else 0 := by
          have := Finset.single_le_sum (f := fun H' => if e₀ ∈ H' then y' H' else 0)
            (fun H' _ => by split_ifs; exact hy'.1 H'; exact le_rfl) H.2
          simpa [he₀] using this
        have h2 : y' H.1 ≤ (w e₀ : ℚ) := h1.trans (hy'.2.2 e₀)
        have h3 : w e₀ ≤ Wmax := by
          have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e₀)
          omega
        have h2R : x' H ≤ (w e₀ : ℝ) := by dsimp only [x']; exact_mod_cast h2
        have h3R : (w e₀ : ℝ) ≤ ((Wmax : ℤ) : ℝ) := by exact_mod_cast h3
        exact h2R.trans h3R
      · have hsum_eq : ∑ H : C, (M e H : ℝ) * x' H =
            ((∑ H ∈ ℋ.edges, if e ∈ H then y' H else 0 : ℚ) : ℝ) := by
          rw [Rat.cast_sum, ← Finset.sum_attach ℋ.edges]
          refine Finset.sum_congr rfl fun H _ => ?_
          dsimp only [M, x']; split_ifs <;> simp
        rw [hsum_eq]
        refine ⟨?_, ?_⟩
        · have hnn : (0 : ℝ) ≤ ((∑ H ∈ ℋ.edges, if e ∈ H then y' H else 0 : ℚ) : ℝ) := by
            exact_mod_cast Finset.sum_nonneg fun H _ => by
              split_ifs; exact hy'.1 H; exact le_rfl
          simp only [Int.cast_neg, Int.cast_one]; linarith
        · exact_mod_cast hy'.2.2 e
    have hmin := hxStar_min x' hx'_P
    have hL : ∑ H : C, (-1 : ℝ) * xStar H = -((fracPackingVal ℋ y : ℚ) : ℝ) := by
      rw [fracPackingVal, Rat.cast_sum, ← Finset.sum_attach ℋ.edges, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun H _ => by rw [hy_cast H]; ring
    have hR : ∑ H : C, (-1 : ℝ) * x' H = -((fracPackingVal ℋ y' : ℚ) : ℝ) := by
      rw [fracPackingVal, Rat.cast_sum, ← Finset.sum_attach ℋ.edges, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun H _ => by dsimp only [x']; ring
    rw [hL, hR] at hmin
    have hleR : ((fracPackingVal ℋ y' : ℚ) : ℝ) ≤ ((fracPackingVal ℋ y : ℚ) : ℝ) := by linarith
    exact_mod_cast hleR
  have hsupp_card : (ℋ.edges.filter fun H => 0 < y H).card = S.card := by
    refine Finset.card_bij (fun H hH => (⟨H, (Finset.mem_filter.mp hH).1⟩ : C))
      (fun H hH => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun H hH => ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← hy_cast ⟨H, (Finset.mem_filter.mp hH).1⟩]
      exact_mod_cast (Finset.mem_filter.mp hH).2
    · refine ⟨H.1, Finset.mem_filter.mpr ⟨H.2, ?_⟩, Subtype.ext rfl⟩
      have hposR : (0 : ℝ) < (y H.1 : ℝ) := by
        rw [hy_cast H]; exact (Finset.mem_filter.mp hH).2
      exact_mod_cast hposR
  exact ⟨y, hy_pack, hy_opt, hsupp_card ▸ hS_le_E⟩

/-- Any known fractional optimum `IsFracOpt ℋ w νs` on a finite ground set `E` is attained by a
basic rational packing `y` with positive support cardinality `≤ Fintype.card E`. -/
theorem isFracOpt_exists_basic_packing [Fintype E] {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) :
    ∃ y : Finset E → ℚ,
      IsFracPacking ℋ w y ∧
      fracPackingVal ℋ y = νs ∧
      (ℋ.edges.filter fun H => 0 < y H).card ≤ Fintype.card E := by
  obtain ⟨y, hy_pack, hy_opt, hsupp⟩ := exists_basic_opt_fracPacking ℋ w
  obtain ⟨y₀, hy₀_pack, hy₀_val⟩ := hOpt.1
  have hval : fracPackingVal ℋ y = νs :=
    le_antisymm (hOpt.2 y hy_pack) (hy₀_val ▸ hy_opt.2 y₀ hy₀_pack)
  exact ⟨y, hy_pack, hval, hsupp⟩

/-- **Sharp Strict Basic-Solution Rounding Bound (`Δ(c) < max 1 |E|`):**
For EVERY finite clutter `(ℋ, w)` on a finite ground set `E` and EVERY dilation scale `c : ℕ`,
the dilation rounding loss satisfies the strict inequality `dilationLoss ℋ w νs c < max 1 |E|`
(strictly `< |E|` whenever `E` is nonempty, and `= 0 < 1` when `E` is empty). -/
theorem dilationLoss_lt_max_one_card [Fintype E] {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) :
    dilationLoss ℋ w νs c < (max 1 (Fintype.card E) : ℚ) := by
  obtain ⟨y, hy_pack, hy_val, hsupp_le⟩ := isFracOpt_exists_basic_packing hOpt
  let S : Finset (Finset E) := ℋ.edges.filter fun H => 0 < y H
  by_cases hS : S.Nonempty
  · let x : Finset E → ℕ := fun H => if H ∈ ℋ.edges then ⌊(c : ℚ) * y H⌋.toNat else 0
    have hx_cast : ∀ H ∈ ℋ.edges, (x H : ℚ) = (⌊(c : ℚ) * y H⌋ : ℚ) := by
      intro H hH
      have hnn : 0 ≤ (c : ℚ) * y H := mul_nonneg (Nat.cast_nonneg c) (hy_pack.1 H)
      have hfl_nn : 0 ≤ ⌊(c : ℚ) * y H⌋ := Int.floor_nonneg.mpr hnn
      simp only [x, hH, ite_true]
      exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hx_pack : IsIntPacking ℋ (dilatedCap w c) x := by
      refine ⟨fun H hH => by simp [x, hH], fun e => ?_⟩
      have hq : ((∑ H ∈ ℋ.edges, if e ∈ H then x H else 0 : ℕ) : ℚ) ≤
          ((dilatedCap w c e : ℕ) : ℚ) := by
        rw [Nat.cast_sum]
        calc ∑ H ∈ ℋ.edges, ((if e ∈ H then x H else 0 : ℕ) : ℚ)
            ≤ ∑ H ∈ ℋ.edges, if e ∈ H then (c : ℚ) * y H else 0 := by
              refine Finset.sum_le_sum fun H hH => ?_
              split_ifs
              · rw [hx_cast H hH]; exact Int.floor_le _
              · simp
          _ = (c : ℚ) * ∑ H ∈ ℋ.edges, if e ∈ H then y H else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun H _ => by split_ifs <;> simp
          _ ≤ (c : ℚ) * (w e : ℚ) := mul_le_mul_of_nonneg_left (hy_pack.2.2 e) (Nat.cast_nonneg c)
          _ = ((dilatedCap w c e : ℕ) : ℚ) := by simp [dilatedCap]
      exact Nat.cast_le.mp hq
    have hnu_ge : (packingVal ℋ x : ℚ) ≤ (nuDilated ℋ w c : ℚ) := by
      exact_mod_cast le_nuDilated hOpt c hx_pack
    have hdiff_eq : (c : ℚ) * νs - (packingVal ℋ x : ℚ) =
        ∑ H ∈ S, ((c : ℚ) * y H - (⌊(c : ℚ) * y H⌋ : ℚ)) := by
      rw [← hy_val, fracPackingVal, packingVal, Finset.mul_sum, Nat.cast_sum,
        ← Finset.sum_sub_distrib]
      have hsub : S ⊆ ℋ.edges := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun H hH => by rw [hx_cast H (hsub hH)]
      · intro H hH hnotS
        have hy0 : y H = 0 := le_antisymm
          (not_lt.mp fun hpos => hnotS (Finset.mem_filter.mpr ⟨hH, hpos⟩)) (hy_pack.1 H)
        rw [hx_cast H hH, hy0, mul_zero, Int.floor_zero, Int.cast_zero, sub_self]
    have hdiff_lt : ∑ H ∈ S, ((c : ℚ) * y H - (⌊(c : ℚ) * y H⌋ : ℚ)) < (S.card : ℚ) := by
      have hlt := Finset.sum_lt_sum_of_nonempty hS (f := fun H => (c : ℚ) * y H - (⌊(c : ℚ) * y H⌋ : ℚ))
        (g := fun _ => (1 : ℚ)) (fun H _ => by
          have := Int.lt_floor_add_one ((c : ℚ) * y H)
          linarith)
      simpa using hlt
    have hcard_le : (S.card : ℚ) ≤ (max 1 (Fintype.card E) : ℚ) := by
      have h1 : S.card ≤ Fintype.card E := hsupp_le
      have h2 : (S.card : ℚ) ≤ (Fintype.card E : ℚ) := by exact_mod_cast h1
      exact h2.trans (le_max_right _ _)
    dsimp only [dilationLoss]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hy0 : ∀ H ∈ ℋ.edges, y H = 0 := fun H hH =>
      le_antisymm (not_lt.mp fun hpos => by
        have : H ∈ S := Finset.mem_filter.mpr ⟨hH, hpos⟩
        rw [hS] at this
        exact Finset.notMem_empty H this) (hy_pack.1 H)
    have hν0 : νs = 0 := by
      rw [← hy_val, fracPackingVal]
      exact Finset.sum_eq_zero hy0
    have hloss0 : dilationLoss ℋ w νs c = 0 := by
      have hnn := dilationLoss_nonneg hOpt c
      dsimp only [dilationLoss] at hnn ⊢
      rw [hν0, mul_zero] at hnn ⊢
      have hnu_nn : (0 : ℚ) ≤ (nuDilated ℋ w c : ℚ) := Nat.cast_nonneg _
      linarith
    rw [hloss0]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- **Sharp Strict Basic-Solution Rounding Bound on Nonempty Ground Sets (`Δ(c) < |E|`):** -/
theorem dilationLoss_lt_card [Fintype E] [Nonempty E] {ℋ : FinClutter E} {w : E → ℕ} {νs : ℚ}
    (hOpt : IsFracOpt ℋ w νs) (c : ℕ) :
    dilationLoss ℋ w νs c < (Fintype.card E : ℚ) := by
  have h := dilationLoss_lt_max_one_card hOpt c
  have hpos : (1 : ℚ) ≤ (Fintype.card E : ℚ) := by exact_mod_cast Fintype.card_pos (α := E)
  rwa [max_eq_right hpos] at h

/-! #### Canonical Bridge from `MultiDigraph` Dijoin Packing to `FinClutter` -/

/-- The clutter of inclusion-minimal dijoins of a non-strongly-connected digraph `D`. -/
noncomputable def dijoinClutter {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (hD : HasDicut D) : FinClutter A := by
  classical
  refine
    { edges := (Finset.univ.filter (IsDijoin D)).filter fun J =>
        ∀ J' : Finset A, IsDijoin D J' → J' ⊆ J → J' = J
      nonempty_edge := fun J hJ => ?_
      antichain := fun J₁ hJ₁ J₂ hJ₂ hsub => ?_ }
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    rcases hD with ⟨U, hU⟩
    exact (hJ.1 U hU).mono Finset.inter_subset_left
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ₁ hJ₂
    exact hJ₂.2 J₁ hJ₁.1 hsub

/-- Every dijoin contains an inclusion-minimal dijoin. -/
lemma exists_min_dijoin_subset {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (hD : HasDicut D) :
    ∀ (n : ℕ) (J : Finset A), J.card = n → IsDijoin D J →
      ∃ J₀ ∈ (dijoinClutter D hD).edges, J₀ ⊆ J := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J hcard hJ
    classical
    by_cases hmin : ∀ J' : Finset A, IsDijoin D J' → J' ⊆ J → J' = J
    · refine ⟨J, ?_, Finset.Subset.refl J⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJ⟩, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨J', hJ', hsub, hne⟩
      have hlt : J'.card < n := hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      rcases ih J'.card hlt J' rfl hJ' with ⟨J₀, hJ₀, hsub₀⟩
      exact ⟨J₀, hJ₀, Finset.Subset.trans hsub₀ hsub⟩

/-- **Exact Bridge (`MultiDigraph` ↔ `FinClutter`):**
The `c`-dilated packing number of `dijoinClutter D hD` equals `nuDJ D (c * w)` identically. -/
theorem nuDilated_dijoinClutter_eq_nuDJ {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A] (D : MultiDigraph V A) (hD : HasDicut D)
    (w : A → ℕ) (c : ℕ) :
    nuDilated (dijoinClutter D hD) w c = nuDJ D (dilatedCap w c) := by
  classical
  have hiff : ∀ k : ℕ,
      (∃ x, IsIntPacking (dijoinClutter D hD) (dilatedCap w c) x ∧
        packingVal (dijoinClutter D hD) x = k) ↔
      HasDijoinPacking D (dilatedCap w c) k := by
    intro k
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases exists_fn_of_sum_card (dijoinClutter D hD).edges x with ⟨f, hfmem, hfcard⟩
      refine ⟨f, fun i => ?_, fun a => ?_⟩
      · have hm := hfmem i
        simp only [dijoinClutter, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm.1
      · have hgroup : (∑ i : Fin (∑ H ∈ (dijoinClutter D hD).edges, x H),
              if a ∈ f i then 1 else 0) =
            ∑ H ∈ (dijoinClutter D hD).edges, if a ∈ H then x H else 0 := by
          calc (∑ i : Fin (∑ H ∈ (dijoinClutter D hD).edges, x H), if a ∈ f i then 1 else 0)
              = ∑ i : Fin (∑ H ∈ (dijoinClutter D hD).edges, x H),
                  ∑ H ∈ (dijoinClutter D hD).edges, if f i = H ∧ a ∈ H then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases ha : a ∈ f i
                · simp only [ha, ↓reduceIte]
                  rw [← Finset.card_filter]
                  have hsing : ((dijoinClutter D hD).edges.filter fun H => f i = H ∧ a ∈ H) =
                      {f i} := by
                    ext H
                    simp only [Finset.mem_filter, Finset.mem_singleton]
                    exact ⟨fun h => h.2.1.symm, fun h => ⟨h ▸ hfmem i, h.symm, h.symm ▸ ha⟩⟩
                  rw [hsing, Finset.card_singleton]
                · have h0 : ∀ H, ¬ (f i = H ∧ a ∈ H) := fun H ⟨h1, h2⟩ => ha (h1 ▸ h2)
                  simp [ha, h0]
            _ = ∑ H ∈ (dijoinClutter D hD).edges,
                  ∑ i : Fin (∑ H ∈ (dijoinClutter D hD).edges, x H),
                    if f i = H ∧ a ∈ H then 1 else 0 := Finset.sum_comm
            _ = ∑ H ∈ (dijoinClutter D hD).edges, if a ∈ H then x H else 0 := by
                refine Finset.sum_congr rfl fun H hH => ?_
                by_cases ha : a ∈ H
                · simp only [ha, and_true, ↓reduceIte]
                  rw [← Finset.card_filter]
                  exact hfcard H hH
                · simp [ha]
        change (∑ i : Fin (∑ H ∈ (dijoinClutter D hD).edges, x H),
          if a ∈ f i then 1 else 0) ≤ dilatedCap w c a
        rw [hgroup]
        exact hx.2 a
    · rintro ⟨J, hJ, hcap⟩
      let Jmin : Fin k → Finset A := fun i =>
        (exists_min_dijoin_subset D hD (J i).card (J i) rfl (hJ i)).choose
      have hJmin_mem : ∀ i, Jmin i ∈ (dijoinClutter D hD).edges := fun i =>
        (exists_min_dijoin_subset D hD (J i).card (J i) rfl (hJ i)).choose_spec.1
      have hJmin_sub : ∀ i, Jmin i ⊆ J i := fun i =>
        (exists_min_dijoin_subset D hD (J i).card (J i) rfl (hJ i)).choose_spec.2
      let x : Finset A → ℕ := fun H => (Finset.univ.filter fun i : Fin k => Jmin i = H).card
      refine ⟨x, ⟨fun H hH => ?_, fun a => ?_⟩, ?_⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hi
        exact hH (hi ▸ hJmin_mem i)
      · have hgroup : (∑ H ∈ (dijoinClutter D hD).edges, if a ∈ H then x H else 0) =
            ∑ i : Fin k, if a ∈ Jmin i then 1 else 0 := by
          calc (∑ H ∈ (dijoinClutter D hD).edges, if a ∈ H then x H else 0)
              = ∑ H ∈ (dijoinClutter D hD).edges,
                  ∑ i : Fin k, if Jmin i = H ∧ a ∈ H then 1 else 0 := by
                refine Finset.sum_congr rfl fun H _ => ?_
                by_cases ha : a ∈ H
                · simp only [ha, and_true, ↓reduceIte, x]
                  rw [Finset.card_filter]
                · simp [ha]
            _ = ∑ i : Fin k, ∑ H ∈ (dijoinClutter D hD).edges,
                  if Jmin i = H ∧ a ∈ H then 1 else 0 := Finset.sum_comm
            _ = ∑ i : Fin k, if a ∈ Jmin i then 1 else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases ha : a ∈ Jmin i
                · simp only [ha, ↓reduceIte]
                  rw [← Finset.card_filter]
                  have hsing : ((dijoinClutter D hD).edges.filter fun H => Jmin i = H ∧ a ∈ H) =
                      {Jmin i} := by
                    ext H
                    simp only [Finset.mem_filter, Finset.mem_singleton]
                    exact ⟨fun h => h.2.1.symm, fun h => ⟨h ▸ hJmin_mem i, h.symm, h.symm ▸ ha⟩⟩
                  rw [hsing, Finset.card_singleton]
                · have h0 : ∀ H, ¬ (Jmin i = H ∧ a ∈ H) := fun H ⟨h1, h2⟩ => ha (h1 ▸ h2)
                  simp [ha, h0]
        rw [hgroup]
        calc (∑ i : Fin k, if a ∈ Jmin i then 1 else 0)
            ≤ ∑ i : Fin k, if a ∈ J i then 1 else 0 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases h1 : a ∈ Jmin i
              · simp [h1, hJmin_sub i h1]
              · simp [h1]
          _ ≤ dilatedCap w c a := hcap a
      · calc packingVal (dijoinClutter D hD) x
            = ∑ H ∈ (dijoinClutter D hD).edges, ∑ i : Fin k, if Jmin i = H then 1 else 0 := by
              refine Finset.sum_congr rfl fun H _ => by
                dsimp only [x]
                rw [Finset.card_filter]
          _ = ∑ i : Fin k, ∑ H ∈ (dijoinClutter D hD).edges, if Jmin i = H then 1 else 0 :=
              Finset.sum_comm
          _ = ∑ _i : Fin k, 1 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.card_filter]
              have hsing : ((dijoinClutter D hD).edges.filter fun H => Jmin i = H) = {Jmin i} := by
                ext H
                simp only [Finset.mem_filter, Finset.mem_singleton]
                exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hJmin_mem i, h.symm⟩⟩
              rw [hsing, Finset.card_singleton]
          _ = k := by simp
  dsimp only [nuDilated, nuDJ]
  congr 1
  ext k
  exact hiff k

end ClutterEhrhartDilation

/-! ## Section 7: Undirected Connectivity, Bridges, & Bridge-Component Decomposition -/

section BridgesAndComponents

open scoped Classical

section UndirBasic

variable {V B : Type*}

/-- Undirected adjacency in `H` using arcs from `S`. -/
def UndirAdj (H : MultiDigraph V B) (S : Finset B) (u v : V) : Prop :=
  ∃ b ∈ S, (H.src b = u ∧ H.tgt b = v) ∨ (H.src b = v ∧ H.tgt b = u)

/-- Undirected reachability in `H` using arcs from `S`. -/
def UndirReach (H : MultiDigraph V B) (S : Finset B) : V → V → Prop :=
  Relation.ReflTransGen (UndirAdj H S)

lemma undirAdj_symm {H : MultiDigraph V B} {S : Finset B} {u v : V}
    (h : UndirAdj H S u v) : UndirAdj H S v u := by
  rcases h with ⟨b, hb, h1 | h2⟩
  · exact ⟨b, hb, Or.inr h1⟩
  · exact ⟨b, hb, Or.inl h2⟩

lemma undirReach_refl (H : MultiDigraph V B) (S : Finset B) (v : V) :
    UndirReach H S v v := Relation.ReflTransGen.refl

lemma undirReach_trans {H : MultiDigraph V B} {S : Finset B} {u v w : V}
    (h1 : UndirReach H S u v) (h2 : UndirReach H S v w) : UndirReach H S u w :=
  h1.trans h2

lemma undirReach_symm {H : MultiDigraph V B} {S : Finset B} {u v : V}
    (h : UndirReach H S u v) : UndirReach H S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (undirAdj_symm hstep)).trans ih

lemma undirReach_mono {H : MultiDigraph V B} {S T : Finset B} (hST : S ⊆ T) {u v : V}
    (h : UndirReach H S u v) : UndirReach H T u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨b, hb, hdir⟩
    exact ih.tail ⟨b, hST hb, hdir⟩

end UndirBasic

section UndirComps

variable {V B : Type*} [Fintype V] [DecidableEq V]

/-- Undirected connected component of vertex `v` in `(V, S)`. -/
noncomputable def undirComp (H : MultiDigraph V B) (S : Finset B) (v : V) : Finset V :=
  Finset.univ.filter (UndirReach H S v)

/-- Finite set of all undirected connected components of `(V, S)`. -/
noncomputable def undirComps (H : MultiDigraph V B) (S : Finset B) : Finset (Finset V) :=
  Finset.univ.image (undirComp H S)

omit [DecidableEq V] in
@[simp]
lemma mem_undirComp {H : MultiDigraph V B} {S : Finset B} {u v : V} :
    v ∈ undirComp H S u ↔ UndirReach H S u v := by
  simp [undirComp]

omit [DecidableEq V] in
lemma self_mem_undirComp (H : MultiDigraph V B) (S : Finset B) (v : V) :
    v ∈ undirComp H S v := mem_undirComp.mpr (undirReach_refl H S v)

omit [DecidableEq V] in
lemma undirComp_eq_of_reach {H : MultiDigraph V B} {S : Finset B} {u v : V}
    (h : UndirReach H S u v) : undirComp H S u = undirComp H S v := by
  ext x
  simp only [mem_undirComp]
  exact ⟨fun hux => (undirReach_symm h).trans hux, fun hvx => h.trans hvx⟩

omit [DecidableEq V] in
lemma undirComp_eq_iff_reach {H : MultiDigraph V B} {S : Finset B} {u v : V} :
    undirComp H S u = undirComp H S v ↔ UndirReach H S u v :=
  ⟨fun h => mem_undirComp.mp (h ▸ self_mem_undirComp H S v), undirComp_eq_of_reach⟩

omit [DecidableEq V] in
lemma undirComp_empty (H : MultiDigraph V B) (v : V) : undirComp H ∅ v = {v} := by
  ext x
  simp only [mem_undirComp, Finset.mem_singleton]
  constructor
  · intro h
    cases h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ =>
      rcases hstep with ⟨b, hb, _⟩
      exact (Finset.notMem_empty b hb).elim
  · rintro rfl; exact undirReach_refl H ∅ x

end UndirComps

section BridgeDecomp

variable {V A : Type*}

/-- An arc `a` is a bridge of `G` if deleting `a` disconnects its endpoints. -/
def IsBridge [Fintype A] [DecidableEq A] (G : MultiDigraph V A) (a : A) : Prop :=
  ¬ UndirReach G (Finset.univ.erase a) (G.src a) (G.tgt a)

/-- The set of undirected connected components of `G` that contain at least one bridge. -/
noncomputable def bridgeComps [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) : Finset (Finset V) :=
  (undirComps G Finset.univ).filter fun K =>
    ∃ a : A, IsBridge G a ∧ G.src a ∈ K

/-- Every non-bridge arc of a finite loopless multigraph lies in a simple undirected cycle of
length `≥ 2`. -/
theorem exists_simple_cycle_through_nonBridge [Fintype A] [DecidableEq A]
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
  have hnodup_lt : ∀ i j : ℕ, (hi : i < vs.length) → (hj : j < vs.length) →
      i < j → vs[i]'hi ≠ vs[j]'hj := by
    intro i j hi hj hlt heq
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
          rw [List.getElem_take]
          have hidx : (vs.take (i + 1)).length - 1 = i := by rw [hmin]; omega
          simp only [hidx]
          exact heq.trans hjt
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
        have e1' : j + (r - (es.take i).length) = j + (r - i) := by rw [htl_e]
        have e2' : j + 1 + (r - (vs.take (i + 1)).length) = j + (r - i) := by rw [htl_v]; omega
        have e2 : j + 1 + (r + 1 - (vs.take (i + 1)).length) = j + (r - i) + 1 := by rw [htl_v]; omega
        simp only [e1', e2', e2]; exact h
  have hnodup : ∀ i j : ℕ, (hi : i < vs.length) → (hj : j < vs.length) → vs[i]'hi = vs[j]'hj → i = j := by
    intro i j hi hj heq
    by_contra hne_ij
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hnodup_lt i j hi hj hlt heq
    · exact hnodup_lt j i hj hi hgt heq.symm
  let L : ℕ := len + 1
  let c : Fin L → V := fun r => vs[r.1]'(by have := r.isLt; omega)
  let e : Fin L → A := fun r => if hr' : r.1 < len then es[r.1]'(by omega) else a₀
  have hc_inj : Function.Injective c := fun r₁ r₂ h =>
    Fin.ext (hnodup r₁.1 r₂.1 (by have := r₁.isLt; omega) (by have := r₂.isLt; omega) h)
  have he_inj : Function.Injective e := by
    intro r₁ r₂ h
    by_cases h1 : r₁.1 < len <;> by_cases h2 : r₂.1 < len
    · simp only [e, h1, h2, dite_true] at h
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
      have hidx : vs.length - 1 = len := by omega
      simpa [hidx] using this
    exact Or.inr (by
      have he' : e r = a₀ := by simp [e, h1]
      rw [he']
      exact ⟨by dsimp only [c]; simp only [hmod]; exact h0.symm,
             by dsimp only [c]; rw [← hl]; simp only [hr_eq]⟩)

/-- Vertex-set contraction preserves undirected reachability along projected arc sets. -/
lemma undirReach_contractSet [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (S : Finset V) (T : Finset A) {u v : V}
    (hr : UndirReach G T u v) :
    UndirReach (contractSet G S)
      (Finset.univ.filter fun a' : {a : A // ¬ (G.src a ∈ S ∧ G.tgt a ∈ S)} => a'.1 ∈ T)
      (if h : u ∈ S then none else some ⟨u, h⟩)
      (if h : v ∈ S then none else some ⟨v, h⟩) := by
  let proj : V → Option {v : V // v ∉ S} := fun x => if h : x ∈ S then none else some ⟨x, h⟩
  change UndirReach (contractSet G S) _ (proj u) (proj v)
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hs ih =>
    rcases hs with ⟨a, haT, hdir⟩
    by_cases hboth : G.src a ∈ S ∧ G.tgt a ∈ S
    · have hxy : proj x = proj y := by
        rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hxS : x ∈ S := h1 ▸ hboth.1; have hyS : y ∈ S := h2 ▸ hboth.2
          simp [proj, hxS, hyS]
        · have hxS : x ∈ S := h2 ▸ hboth.2; have hyS : y ∈ S := h1 ▸ hboth.1
          simp [proj, hxS, hyS]
      exact hxy ▸ ih
    · exact ih.tail ⟨⟨a, hboth⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haT⟩,
        hdir.imp (fun ⟨h1, h2⟩ => ⟨congrArg proj h1, congrArg proj h2⟩)
                 (fun ⟨h1, h2⟩ => ⟨congrArg proj h1, congrArg proj h2⟩)⟩

/-- Any bridge in a vertex-set contraction `contractSet G S` is already a bridge of `G`. -/
lemma isBridge_of_contractSet [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (S : Finset V)
    (a' : {a : A // ¬ (G.src a ∈ S ∧ G.tgt a ∈ S)})
    (hbr : IsBridge (contractSet G S) a') : IsBridge G a'.1 := by
  intro hr
  apply hbr
  have h1 := undirReach_contractSet G S (Finset.univ.erase a'.1) hr
  have hsub : (Finset.univ.filter fun a'' : {a : A // ¬ (G.src a ∈ S ∧ G.tgt a ∈ S)} =>
      a''.1 ∈ Finset.univ.erase a'.1) ⊆ Finset.univ.erase a' := fun a'' ha'' =>
    Finset.mem_erase.mpr ⟨fun h =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp ha'').2).1 (congrArg Subtype.val h),
      Finset.mem_univ _⟩
  exact undirReach_mono hsub h1

/-- **Contraction Monotonicity of Bridge Components:**
Contracting any vertex subset `S` never increases the number of bridge-containing connected
components: `|bridgeComps (contractSet G S)| ≤ |bridgeComps G|`. -/
theorem bridgeComps_contractSet_card_le [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (S : Finset V) :
    (bridgeComps (contractSet G S)).card ≤ (bridgeComps G).card := by
  let G' := contractSet G S
  let A' := {a : A // ¬ (G.src a ∈ S ∧ G.tgt a ∈ S)}
  let liftComp : Finset (Option {v : V // v ∉ S}) → Finset V := fun K' =>
    if h : ∃ a' : A', IsBridge G' a' ∧ G'.src a' ∈ K' then
      undirComp G Finset.univ (G.src h.choose.1)
    else ∅
  have hmaps : ∀ K' ∈ bridgeComps G', liftComp K' ∈ bridgeComps G := fun K' hK' => by
    have hex : ∃ a' : A', IsBridge G' a' ∧ G'.src a' ∈ K' := (Finset.mem_filter.mp hK').2
    dsimp only [liftComp]; rw [dite_eq_left hex]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hex.choose.1, isBridge_of_contractSet G S hex.choose hex.choose_spec.1,
      self_mem_undirComp G _ _⟩
  have hinj : Set.InjOn liftComp (bridgeComps G' : Set (Finset (Option {v : V // v ∉ S}))) := by
    intro K₁ hK₁ K₂ hK₂ heq
    have h1c := (Finset.mem_filter.mp hK₁).1; have h1e := (Finset.mem_filter.mp hK₁).2
    have h2c := (Finset.mem_filter.mp hK₂).1; have h2e := (Finset.mem_filter.mp hK₂).2
    dsimp only [liftComp] at heq; rw [dite_eq_left h1e, dite_eq_left h2e] at heq
    have hr : UndirReach G Finset.univ (G.src h1e.choose.1) (G.src h2e.choose.1) :=
      undirComp_eq_iff_reach.mp heq
    have hr' : UndirReach G' Finset.univ (G'.src h1e.choose) (G'.src h2e.choose) :=
      undirReach_mono (Finset.subset_univ _) (undirReach_contractSet G S Finset.univ hr)
    rcases Finset.mem_image.mp h1c with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp h2c with ⟨r₂, _, rfl⟩
    exact undirComp_eq_of_reach ((mem_undirComp.mp h1e.choose_spec.2).trans
      (hr'.trans (undirReach_symm (mem_undirComp.mp h2e.choose_spec.2))))
  calc (bridgeComps G').card
      = ((bridgeComps G').image liftComp).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (bridgeComps G).card := Finset.card_le_card fun K hK => by
        rcases Finset.mem_image.mp hK with ⟨K', hK', rfl⟩; exact hmaps K' hK'

/-- In a forest (where every arc is a bridge), every connected component containing an odd-degree
vertex belongs to `bridgeComps G`. -/
lemma oddComps_subset_bridgeComps_of_all_bridges
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (hforest : ∀ a : A, IsBridge G a) :
    ((undirComps G Finset.univ).filter fun K =>
      ∃ v ∈ K, (div G (fun _ => (1 : ℤ)) v) % 2 = 1) ⊆ bridgeComps G := by
  intro K hK
  rcases Finset.mem_filter.mp hK with ⟨hKcomp, v, hvK, hodd⟩
  have hinc : ∃ a : A, G.src a = v ∨ G.tgt a = v := by
    by_contra hnone; push Not at hnone
    have ho : outArcs G {v} = ∅ := by
      rw [outArcs_singleton]; exact Finset.filter_eq_empty_iff.mpr fun a _ => (hnone a).1
    have hi : inArcs G {v} = ∅ := by
      rw [inArcs_singleton]; exact Finset.filter_eq_empty_iff.mpr fun a _ => (hnone a).2
    simp [div, ho, hi] at hodd
  obtain ⟨a, ha⟩ := hinc
  have hsK : G.src a ∈ K := by
    rcases Finset.mem_image.mp hKcomp with ⟨r, _, rfl⟩
    rcases ha with hs | ht
    · exact hs ▸ hvK
    · exact mem_undirComp.mpr ((mem_undirComp.mp (ht ▸ hvK)).trans
        (Relation.ReflTransGen.single ⟨a, Finset.mem_univ a, Or.inr ⟨rfl, rfl⟩⟩))
  exact Finset.mem_filter.mpr ⟨hKcomp, a, hforest a, hsK⟩

/-- Replicating each arc `a` into `m a > 0` parallel copies preserves undirected connected components
and embeds `bridgeComps` into the base graph's `bridgeComps`. -/
theorem bridgeComps_parallelExpand_subset
    [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (G : MultiDigraph V A) (m : A → ℕ) (hm : ∀ a : A, 0 < m a) :
    bridgeComps
      ({ src := fun p : Σ a : A, Fin (m a) => G.src p.1
         tgt := fun p : Σ a : A, Fin (m a) => G.tgt p.1
         loopless := fun p => G.loopless p.1 } : MultiDigraph V (Σ a : A, Fin (m a))) ⊆
      bridgeComps G := by
  let A_exp := Σ a : A, Fin (m a)
  let G_exp : MultiDigraph V A_exp :=
    { src := fun p => G.src p.1, tgt := fun p => G.tgt p.1, loopless := fun p => G.loopless p.1 }
  have hreach_iff : ∀ (T : Finset A_exp) (u v : V),
      UndirReach G_exp T u v ↔ UndirReach G (T.image Sigma.fst) u v := fun T u v => by
    constructor <;> intro hr
    · induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih => rcases hs with ⟨p, hp, hd⟩; exact ih.tail ⟨p.1, Finset.mem_image_of_mem _ hp, hd⟩
    · induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        rcases hs with ⟨a, ha, hd⟩; rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        exact ih.tail ⟨p, hp, hd⟩
  have hbr_imp : ∀ p : A_exp, IsBridge G_exp p → IsBridge G p.1 := fun p hbp hr => by
    apply hbp
    have hsub : Finset.univ.erase p.1 ⊆ (Finset.univ.erase p).image Sigma.fst := fun a ha => by
      have hne : a ≠ p.1 := (Finset.mem_erase.mp ha).1
      exact Finset.mem_image.mpr ⟨⟨a, ⟨0, hm a⟩⟩,
        Finset.mem_erase.mpr ⟨fun h => hne (congrArg Sigma.fst h), Finset.mem_univ _⟩, rfl⟩
    exact (hreach_iff _ _ _).mpr (undirReach_mono hsub hr)
  have hcomp_eq : ∀ u : V, undirComp G_exp Finset.univ u = undirComp G Finset.univ u := fun u => by
    ext v; simp only [mem_undirComp, hreach_iff]
    have himg : Finset.univ.image (Sigma.fst : A_exp → A) = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨a, ⟨0, hm a⟩⟩, rfl⟩
    rw [himg]
  intro K hK
  rcases Finset.mem_filter.mp hK with ⟨hKc, p, hp, hps⟩
  rcases Finset.mem_image.mp hKc with ⟨r, _, rfl⟩
  exact Finset.mem_filter.mpr ⟨by rw [hcomp_eq r]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r),
    p.1, hbr_imp p hp, hcomp_eq r ▸ hps⟩

end BridgeDecomp

end BridgesAndComponents

end DATG.Core.CutFlow

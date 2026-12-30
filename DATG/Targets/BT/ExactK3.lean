/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SPaths
import DATG.Targets.BT
import DATG.Core.BlossomMatching
import DATG.Core.DirectedConnectivity
import DATG.Core.CyclePacking
import Mathlib.Tactic

/-!
# DATG.Targets.BT.ExactK3 — Lichiardopol–Pór–Sereni (2009): Bermond–Thomassen Conjecture for `k = 3`

Unconditional Lean 4 formalization of the **Bermond–Thomassen Conjecture for `k = 3`**
(N. Lichiardopol, A. Pór, J.-S. Sereni, *"A step toward the Bermond–Thomassen conjecture about
disjoint cycles in digraphs"*, *SIAM J. Discrete Math.* 23(2) (2009), 979–992), together with
the exact sharpness certificate on the bidirected `K₅`:

1. **Section 1 — Cycle Packing Bridges, Triangles, Acyclicity, & Sharpness (`completeBidir_five_vcyc_two`):**
   - Exact equivalence between `SPaths.HasDisjointDirCycles` and `BT.HasKDisjointDirCycles`.
   - Sharpness witness `completeBidirFive`: complete bidirected `K₅` satisfies `∀ v, outDeg = 4`
     and `vcycNum = 2 < 3`, proving `δ⁺ ≥ 5` is exact for `k = 3`.
   - Directed triangles (`IsTriangle`), induced-set acyclicity (`AcyclicOn`), topological ordering
     on acyclic induced subdigraphs, and oriented degree lower bounds.
2. **Section 2 — Theorem 3 (`bermond_thomassen_k2_two_exceptions`):**
   - Every finite nonempty loopless digraph with `∀ v, 2 ≤ outDeg D v` and at most `2` vertices
     of out-degree `2` contains two vertex-disjoint directed cycles (`HasKDisjointDirCycles D 2`).
3. **Section 3 — Minimal Counterexample Structure for `k = 3` (Lemma 6):**
   - Any minimal counterexample `D` to `δ⁺ ≥ 5 ⇒ HasKDisjointDirCycles D 3` is `5`-out-regular,
     oriented, arc-dominated, has `|V| ≥ 11`, has `≥ 3` distinct dominators outside every triangle,
     and satisfies Lemma 6(iv) via `SPaths.arcDominated_three_disjoint_of_no_arc_to_induced`.
4. **Section 4 — Triangle-Free Elimination (Lemmas 7, 8, 9 & Property C).**
5. **Section 5 — Triangle Case (Lemmas 10, 11, 12, Common-Vertex Elimination, & Two-Disjoint-Triangles
   Elimination).**
6. **Section 6 — Main Theorems (`bermond_thomassen_k3` & `bermond_thomassen_k3_vcycNum`).**
-/

namespace DATG.Targets.BT.ExactK3

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Targets.BT

/-! ## Section 1: Cycle Packing Bridges, Triangles, Acyclicity, & Sharpness -/

section BridgesAndSharpness

/-- Exact equivalence between `SPaths.HasDisjointDirCycles` and `BT.HasKDisjointDirCycles`. -/
theorem hasDisjointDirCycles_iff_hasKDisjointDirCycles {V : Type*} (D : Digraph V) (k : ℕ) :
    HasDisjointDirCycles D k ↔ HasKDisjointDirCycles D k :=
  Iff.rfl

/-- Complete bidirected `K₅`: every ordered pair of distinct vertices is an arc (`∀ v, outDeg = 4`). -/
def completeBidirFive : Digraph (Fin 5) where
  adj u v := u ≠ v
  loopless _ h := h rfl

/-- Every vertex of `completeBidirFive` has out-degree exactly `4`. -/
theorem completeBidirFive_outDeg (v : Fin 5) : outDeg completeBidirFive v = 4 := by
  have heq : (Finset.univ.filter fun u : Fin 5 => completeBidirFive.adj v u) = Finset.univ.erase v := by
    ext u
    rw [Finset.mem_filter, Finset.mem_erase]
    simp [completeBidirFive, ne_comm]
  unfold outDeg
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- `completeBidirFive` contains two vertex-disjoint directed cycles (digons `[0, 1]` and `[2, 3]`). -/
theorem completeBidirFive_has_two : HasKDisjointDirCycles completeBidirFive 2 := by
  refine ⟨![[(0 : Fin 5), 1], [2, 3]], ?_, ?_⟩
  · intro i; fin_cases i
    · exact isDirCycle_digon (show (0 : Fin 5) ≠ 1 by decide) (show (1 : Fin 5) ≠ 0 by decide)
    · exact isDirCycle_digon (show (2 : Fin 5) ≠ 3 by decide) (show (3 : Fin 5) ≠ 2 by decide)
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij hvi hvj
    · rcases hvi with rfl | rfl <;> rcases hvj with h | h <;> exact absurd h (by decide)
    · rcases hvi with rfl | rfl <;> rcases hvj with h | h <;> exact absurd h (by decide)

/-- `completeBidirFive` does NOT contain three vertex-disjoint directed cycles (`2 * 3 > 5`). -/
theorem completeBidirFive_not_three : ¬ HasKDisjointDirCycles completeBidirFive 3 := by
  intro h
  have hle := hasKDisjointDirCycles_two_mul_le h
  rw [Fintype.card_fin] at hle
  omega

/-- **Sharpness Certificate for Bermond–Thomassen `k = 3`:**
The complete bidirected `K₅` has minimum out-degree `4` and exact cycle-packing number `vcycNum = 2`,
certifying that `δ⁺ ≥ 5` is sharp for `k = 3`. -/
theorem completeBidir_five_vcyc_two :
    (∀ v : Fin 5, outDeg completeBidirFive v = 4) ∧ vcycNum completeBidirFive = 2 :=
  ⟨completeBidirFive_outDeg,
   vcycNum_eq_of_le_of_not_succ completeBidirFive_has_two completeBidirFive_not_three⟩

/-- Directed triangle `a → b → c → a` on three pairwise distinct vertices. -/
def IsTriangle {V : Type*} (D : Digraph V) (a b c : V) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.adj a b ∧ D.adj b c ∧ D.adj c a

lemma isTriangle_of_adj {V : Type*} {D : Digraph V}
    {a b c : V} (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) :
    IsTriangle D a b c :=
  ⟨fun h => D.loopless a (h ▸ hab),
   fun h => D.loopless b (h ▸ hbc),
   fun h => D.loopless c (h ▸ hca),
   hab, hbc, hca⟩

lemma IsTriangle.rot1 {V : Type*} {D : Digraph V} {a b c : V} (h : IsTriangle D a b c) :
    IsTriangle D b c a :=
  ⟨h.2.1, h.2.2.1, h.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩

lemma IsTriangle.rot2 {V : Type*} {D : Digraph V} {a b c : V} (h : IsTriangle D a b c) :
    IsTriangle D c a b :=
  h.rot1.rot1

lemma IsTriangle.isDirCycle {V : Type*} {D : Digraph V} {a b c : V} (h : IsTriangle D a b c) :
    BT.IsDirCycle D [a, b, c] := by
  refine ⟨List.cons_ne_nil _ _, ?_, ⟨h.2.2.2.1, h.2.2.2.2.1, trivial⟩, h.2.2.2.2.2⟩
  simp [h.1, h.2.1, h.2.2.1.symm]

lemma IsTriangle.isInducedDirCycle {V : Type*} {D : Digraph V} (hori : IsOriented D)
    {a b c : V} (h : IsTriangle D a b c) :
    IsInducedDirCycle D [a, b, c] := by
  refine ⟨h.isDirCycle, ?_⟩
  intro i j hi hj hadj
  have hi' : i < 3 := hi
  have hj' : j < 3 := hj
  interval_cases i <;> interval_cases j <;> simp at hadj ⊢
  · exact absurd hadj (D.loopless a)
  · exact absurd hadj (hori c a h.2.2.2.2.2)
  · exact absurd hadj (hori a b h.2.2.2.1)
  · exact absurd hadj (D.loopless b)
  · exact absurd hadj (hori b c h.2.2.2.2.1)
  · exact absurd hadj (D.loopless c)

/-- Induced subdigraph `D.induce S` is acyclic. -/
def AcyclicOn {V : Type*} (D : Digraph V) (S : Finset V) : Prop :=
  ∀ c : List {v : V // v ∈ S}, ¬ BT.IsDirCycle (D.induce S) c

lemma lift_dirCycle_from_induce {V : Type*} {D : Digraph V} {S : Finset V}
    {c : List {v : V // v ∈ S}} (hc : BT.IsDirCycle (D.induce S) c) :
    BT.IsDirCycle D (c.map Subtype.val) ∧ ∀ v ∈ c.map Subtype.val, v ∈ S := by
  have hwalk : ∀ l : List {v : V // v ∈ S}, IsDirWalk (D.induce S) l → IsDirWalk D (l.map Subtype.val) := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons a t ih => cases t with
      | nil => intro _; trivial
      | cons b rest => intro hw; exact ⟨hw.1, ih hw.2⟩
  rcases hc with ⟨hne, hnd, hw, hcl⟩
  refine ⟨⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm), hnd.map Subtype.val_injective,
    hwalk c hw, by rw [List.getLast_map, List.head_map]; exact hcl⟩, fun v hv => ?_⟩
  rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
  exact w.2

lemma acyclicOn_of_no_cycle_in {V : Type*} {D : Digraph V} {S : Finset V}
    (h : ∀ c : List V, BT.IsDirCycle D c → ¬ ∀ v ∈ c, v ∈ S) :
    AcyclicOn D S := by
  intro c hc
  obtain ⟨hcD, hcS⟩ := lift_dirCycle_from_induce hc
  exact h (c.map Subtype.val) hcD hcS

lemma acyclicOn_subset {V : Type*} {D : Digraph V} {S T : Finset V}
    (hST : S ⊆ T) (hT : AcyclicOn D T) : AcyclicOn D S := by
  intro c hc
  let f : {v : V // v ∈ S} → {v : V // v ∈ T} := fun x => ⟨x.1, hST x.2⟩
  have hwalk : ∀ l : List {v : V // v ∈ S}, IsDirWalk (D.induce S) l → IsDirWalk (D.induce T) (l.map f) := by
    intro l; induction l with
    | nil => intro _; trivial
    | cons a t ih => cases t with
      | nil => intro _; trivial
      | cons b rest => intro hw; exact ⟨hw.1, ih hw.2⟩
  rcases hc with ⟨hne, hnd, hw, hcl⟩
  refine hT (c.map f) ⟨by intro hm; exact hne (List.map_eq_nil_iff.mp hm),
    hnd.map (fun a b hab => Subtype.ext (Subtype.mk.inj hab)), hwalk c hw, ?_⟩
  change D.adj _ _
  rw [List.getLast_map, List.head_map]; exact hcl

lemma acyclicOn_no_dirCycle_in {V : Type*} {D : Digraph V} {S : Finset V}
    (hS : AcyclicOn D S) {c : List V} (hc : BT.IsDirCycle D c) (hcS : ∀ v ∈ c, v ∈ S) : False := by
  let liftL : ∀ (l : List V), (∀ v ∈ l, v ∈ S) → List {v : V // v ∈ S} := fun l hl => l.pmap Subtype.mk hl
  have hmap : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ S), (liftL l hl).map Subtype.val = l := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a t ih => intro hl; simp [liftL, ih]
  have hwalk : ∀ (l : List V) (hl : ∀ v ∈ l, v ∈ S), IsDirWalk D l → IsDirWalk (D.induce S) (liftL l hl) := by
    intro l; induction l with
    | nil => intro _ _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _ _; trivial
      | cons b rest =>
        intro hl hw
        exact ⟨hw.1, ih (fun v hv => hl v (List.mem_cons_of_mem a hv)) hw.2⟩
  rcases hc with ⟨hne, hnd, hw, hcl⟩
  let cl := liftL c hcS
  have hcl_ne : cl ≠ [] := by
    intro h; exact hne (by rw [← hmap c hcS]; change cl.map Subtype.val = []; rw [h]; rfl)
  have hcl_nd : cl.Nodup := by
    have h1 : (cl.map Subtype.val).Nodup := by rw [hmap c hcS]; exact hnd
    exact List.Nodup.of_map Subtype.val h1
  have hlast : (cl.getLast hcl_ne).1 = c.getLast hne := by
    have h1 := List.getLast_map (f := Subtype.val) (l := cl) (by rw [hmap c hcS]; exact hne)
    have h2 : (cl.map Subtype.val).getLast (by rw [hmap c hcS]; exact hne) = c.getLast hne := by
      congr 1; exact hmap c hcS
    exact h1.symm.trans h2
  have hhead : (cl.head hcl_ne).1 = c.head hne := by
    have h1 := List.head_map (f := Subtype.val) (l := cl) (by rw [hmap c hcS]; exact hne)
    have h2 : (cl.map Subtype.val).head (by rw [hmap c hcS]; exact hne) = c.head hne := by
      congr 1; exact hmap c hcS
    exact h1.symm.trans h2
  exact hS cl ⟨hcl_ne, hcl_nd, hwalk c hcS hw, by change D.adj _ _; rw [hlast, hhead]; exact hcl⟩

/-- Topological ordering of an acyclic induced subdigraph `D.induce S`:
returns an equivalence `f : Fin S.card ≃ {v : V // v ∈ S}` such that every arc inside `S`
goes strictly forward (`D.adj (f i).1 (f j).1 → i < j`). -/
lemma exists_topological_order_on {V : Type*} [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : AcyclicOn D S) :
    ∃ f : Fin S.card ≃ {v : V // v ∈ S},
      ∀ i j : Fin S.card, D.adj (f i).1 (f j).1 → i < j := by
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic S.card (D.induce S) (Fintype.card_coe S) hS
  refine ⟨ord.symm, fun i j hij => ?_⟩
  have hlt := hord (ord.symm i) (ord.symm j) hij
  simpa using hlt

lemma exists_source_on {V : Type*} [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : AcyclicOn D S) (hne : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, ¬ D.adj u s := by
  obtain ⟨f, hf⟩ := exists_topological_order_on hS
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  refine ⟨(f ⟨0, hpos⟩).1, (f ⟨0, hpos⟩).2, fun u hu hus => ?_⟩
  let j := f.symm ⟨u, hu⟩
  have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, hu⟩)
  have hlt := hf j ⟨0, hpos⟩ (hfj.symm ▸ hus)
  exact Nat.not_lt_zero j.val hlt

lemma exists_sink_on {V : Type*} [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : AcyclicOn D S) (hne : S.Nonempty) :
    ∃ t ∈ S, ∀ u ∈ S, ¬ D.adj t u := by
  obtain ⟨f, hf⟩ := exists_topological_order_on hS
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  let last : Fin S.card := ⟨S.card - 1, by omega⟩
  refine ⟨(f last).1, (f last).2, fun u hu htu => ?_⟩
  let j := f.symm ⟨u, hu⟩
  have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, hu⟩)
  have hlt := hf last j (hfj.symm ▸ htu)
  have hjlt : j.val < S.card := j.isLt
  change S.card - 1 < j.val at hlt
  omega

lemma oriented_dicycle_length_ge_three {V : Type*} {D : Digraph V} (hori : IsOriented D)
    {c : List V} (hc : BT.IsDirCycle D c) : 3 ≤ c.length := by
  have h2 := dicycle_length_ge_two hc
  by_contra hlt
  have hlen2 : c.length = 2 := by omega
  rcases hc with ⟨_, _, hw, hcl⟩
  match c, hlen2 with
  | [a, b], _ =>
    simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
      List.getLast_singleton, List.head_cons] at hw hcl
    exact hori a b hw.1 hcl

lemma oriented_inDeg_ge_three_of_arcDominated {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    {v : V} (hin : 1 ≤ inDeg D v) : 3 ≤ inDeg D v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hin
  obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
    ⟨u, (Finset.mem_filter.mp hu).2⟩
  have hlen3 := oriented_dicycle_length_ge_three hori hc_ind.1
  have hsub : c.toFinset ⊆ inNeighbors D v := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, hc_in x (List.mem_toFinset.mp hx)⟩
  have hc_le := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc_ind.1.2.1] at hc_le
  change c.length ≤ inDeg D v at hc_le
  omega

/-- Every finite oriented digraph with minimum out-degree `≥ d` has at least `2 * d + 1` vertices. -/
lemma oriented_card_ge_of_minOutDeg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) {d : ℕ} (hdeg : ∀ v : V, d ≤ outDeg D v) :
    2 * d + 1 ≤ Fintype.card V := by
  have hsum : d * Fintype.card V ≤ (arcFinset D).card := by
    rw [← sum_outDeg_eq_arcFinset_card]
    calc d * Fintype.card V = ∑ _v : V, d := by simp [mul_comm]
      _ ≤ ∑ v : V, outDeg D v := Finset.sum_le_sum fun v _ => hdeg v
  -- Each unordered pair `{u, v}` carries at most one arc in an oriented digraph.
  have h2arc : 2 * (arcFinset D).card ≤ Fintype.card V * (Fintype.card V - 1) := by
    let rev : V × V → V × V := fun e => (e.2, e.1)
    let A := arcFinset D
    let Arev := A.image rev
    have hdisj : Disjoint A Arev := by
      rw [Finset.disjoint_left]
      intro e he hrev
      rcases Finset.mem_image.mp hrev with ⟨e', he', heq⟩
      have h1 : D.adj e.1 e.2 := (Finset.mem_filter.mp he).2
      have h2 : D.adj e'.1 e'.2 := (Finset.mem_filter.mp he').2
      have h12 : e'.2 = e.1 ∧ e'.1 = e.2 := Prod.mk.inj heq
      exact hori e.1 e.2 h1 (h12.1 ▸ h12.2 ▸ h2)
    have hcard_rev : Arev.card = A.card :=
      Finset.card_image_of_injective A (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    have hsub : A ∪ Arev ⊆ (Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2) := by
      intro e he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
      rcases Finset.mem_union.mp he with hA | hR
      · exact fun heq => D.loopless e.1 (heq ▸ (Finset.mem_filter.mp hA).2)
      · rcases Finset.mem_image.mp hR with ⟨⟨u', v'⟩, he', rfl⟩
        exact fun heq : v' = u' => D.loopless u' (heq ▸ (Finset.mem_filter.mp he').2)
    have hcard_off : ((Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2)).card =
        Fintype.card V * (Fintype.card V - 1) := by
      have hdiag : ((Finset.univ : Finset (V × V)).filter (fun e => e.1 = e.2)).card = Fintype.card V := by
        refine Finset.card_bij (fun e _ => e.1) (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans
            (h.trans (Finset.mem_filter.mp hb).2)))
          (fun v _ => ⟨(v, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (V × V)))
        (p := fun e : V × V => e.1 = e.2)
      rw [hdiag, Finset.card_univ, Fintype.card_prod] at hpart
      have hne_eq : ((Finset.univ : Finset (V × V)).filter fun e => e.1 ≠ e.2) =
          (Finset.univ : Finset (V × V)).filter (fun e => ¬ e.1 = e.2) := rfl
      rw [hne_eq]
      have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
      have hmul : Fintype.card V * (Fintype.card V - 1) + Fintype.card V = Fintype.card V * Fintype.card V := by
        have := Nat.mul_sub_one (Fintype.card V) (Fintype.card V)
        have hle : Fintype.card V ≤ Fintype.card V * Fintype.card V :=
          Nat.le_mul_of_pos_right _ hn1
        omega
      omega
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_rev, hcard_off] at hle
    change 2 * A.card ≤ Fintype.card V * (Fintype.card V - 1)
    omega
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have h1 : 2 * d * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [mul_assoc]; omega
  have h2 : 2 * d ≤ Fintype.card V - 1 :=
    Nat.le_of_mul_le_mul_right (by simpa [mul_comm] using h1) hn_pos
  omega

/-- Every finite oriented digraph with minimum in-degree `≥ d` has at least `2 * d + 1` vertices. -/
lemma oriented_card_ge_of_minInDeg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hori : IsOriented D) {d : ℕ} (hdeg : ∀ v : V, d ≤ inDeg D v) :
    2 * d + 1 ≤ Fintype.card V := by
  have hori_op : IsOriented D.op := fun u v huv hvu => hori v u huv hvu
  have hdeg_op : ∀ v : V, d ≤ outDeg D.op v := fun v => by
    have : outDeg D.op v = inDeg D v := rfl
    rw [this]; exact hdeg v
  exact oriented_card_ge_of_minOutDeg hori_op hdeg_op

/-- Helper: `HasKDisjointDirCycles` on two disjoint subsets gives `2` disjoint cycles. -/
lemma hasKDisjointDirCycles_two_of_pair {V : Type*} {D : Digraph V} {c₁ c₂ : List V}
    (hc₁ : BT.IsDirCycle D c₁) (hc₂ : BT.IsDirCycle D c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂) :
    HasKDisjointDirCycles D 2 := by
  refine ⟨![c₁, c₂], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc₁
    · exact hc₂
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij hvi hvj
    · exact hdisj v hvi hvj
    · exact hdisj v hvj hvi

/-- Helper: `HasKDisjointDirCycles` on three pairwise disjoint cycles gives `3` disjoint cycles. -/
lemma hasKDisjointDirCycles_three_of_triple {V : Type*} {D : Digraph V} {c₁ c₂ c₃ : List V}
    (hc₁ : BT.IsDirCycle D c₁) (hc₂ : BT.IsDirCycle D c₂) (hc₃ : BT.IsDirCycle D c₃)
    (h12 : ∀ v, v ∈ c₁ → v ∉ c₂) (h13 : ∀ v, v ∈ c₁ → v ∉ c₃) (h23 : ∀ v, v ∈ c₂ → v ∉ c₃) :
    HasKDisjointDirCycles D 3 := by
  refine ⟨![c₁, c₂, c₃], ?_, ?_⟩
  · intro i; fin_cases i
    · exact hc₁
    · exact hc₂
    · exact hc₃
  · intro i j hij v hvi hvj
    fin_cases i <;> fin_cases j <;> simp at hij hvi hvj
    · exact h12 v hvi hvj
    · exact h13 v hvi hvj
    · exact h12 v hvj hvi
    · exact h23 v hvi hvj
    · exact h13 v hvj hvi
    · exact h23 v hvj hvi

end BridgesAndSharpness

/-! ## Section 2: Theorem 3 — Two Disjoint Cycles with at Most Two Out-Degree-2 Exceptions -/

section Theorem3

private lemma bermond_thomassen_k2_two_exceptions_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m →
      (∀ v : Fin n, 2 ≤ outDeg D v) →
      (Finset.univ.filter fun v : Fin n => outDeg D v = 2).card ≤ 2 →
      HasKDisjointDirCycles D 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg2 hexc
      by_contra hno2
      let V₂ : Finset (Fin n) := Finset.univ.filter fun v => outDeg D v = 2
      -- Step 1: Every vertex has `outDeg D v ≤ 3`, hence `outDeg D v ∈ {2, 3}`.
      have hout_le3 : ∀ v : Fin n, outDeg D v ≤ 3 := by
        intro v
        by_contra hgt
        have hge4 : 4 ≤ outDeg D v := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
          omega
        have hout' : ∀ u : Fin n, outDeg D' u = if u = v then outDeg D v - 1 else outDeg D u := by
          intro u
          by_cases huv : u = v
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            simp only [↓reduceIte]
            unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            simp only [huv, ↓reduceIte]
            unfold outDeg; rw [heq]
        have hdeg2' : ∀ u : Fin n, 2 ≤ outDeg D' u := by
          intro u; rw [hout' u]; split_ifs with huv
          · omega
          · exact hdeg2 u
        have hexc' : (Finset.univ.filter fun u : Fin n => outDeg D' u = 2).card ≤ 2 := by
          have hsub : (Finset.univ.filter fun u : Fin n => outDeg D' u = 2) ⊆ V₂ := by
            intro u hu
            have h2 := (Finset.mem_filter.mp hu).2
            rw [hout' u] at h2
            split_ifs at h2 with huv
            · omega
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩
          exact (Finset.card_le_card hsub).trans hexc
        exact hno2 (hasKDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg2' hexc'))
      -- Step 2: `4 ≤ n` (if `n ≤ 3`, every vertex has `outDeg ≤ 2`, forcing `|V₂| = n ≥ 3 > 2`).
      have hn4 : 4 ≤ n := by
        have hout_lt_n : ∀ v : Fin n, outDeg D v ≤ n - 1 := fun v => by
          have hsub : Finset.univ.filter (fun u => D.adj v u) ⊆ Finset.univ.erase v := fun u hu =>
            Finset.mem_erase.mpr ⟨fun h => D.loopless v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        have hn3 : 3 ≤ n := by
          have h1 := hdeg2 ⟨0, hn⟩; have h2 := hout_lt_n ⟨0, hn⟩; omega
        by_contra hlt4
        have hn_eq3 : n = 3 := by omega
        have hall2 : V₂ = Finset.univ := by
          ext v; simp only [V₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have h1 := hdeg2 v; have h2 := hout_lt_n v; omega
        have hc := hexc
        change V₂.card ≤ 2 at hc
        rw [hall2, Finset.card_univ, Fintype.card_fin, hn_eq3] at hc
        omega
      -- Helper: apply `ih_n` to any digraph on `{v : Fin n // v ≠ x}` with `δ⁺ ≥ 2` and `|V₂'| ≤ 2`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 2 ≤ outDeg D' u) →
          (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 2).card ≤ 2 →
          HasKDisjointDirCycles D' 2 := by
        intro x D' hdeg' hexc'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hout_eq : ∀ i : Fin (n - 1), outDeg D'' i = outDeg D' (e i) := fun i => by
          refine Finset.card_bij (fun j _ => e j)
            (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => e.injective h) fun w hw => ?_
          refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
          simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
        have hdeg'' : ∀ i : Fin (n - 1), 2 ≤ outDeg D'' i := fun i => by rw [hout_eq i]; exact hdeg' (e i)
        have hexc'' : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 2).card ≤ 2 := by
          have hbij : (Finset.univ.filter fun i : Fin (n - 1) => outDeg D'' i = 2).card =
              (Finset.univ.filter fun u : {v : Fin n // v ≠ x} => outDeg D' u = 2).card := by
            refine Finset.card_bij (fun i _ => e i)
              (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
              (fun _ _ _ _ h => e.injective h)
              (fun u hu => ⟨e.symm u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hu).2⟩, e.apply_symm_apply u⟩)
          rw [hbij]; exact hexc'
        have h2'' := ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg'' hexc''
        exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h2''
      -- Step 3: Every vertex has `1 ≤ inDeg D v`.
      have hin1 : ∀ v : Fin n, 1 ≤ inDeg D v := by
        intro z
        by_contra h0
        have hno_in : ∀ u : Fin n, ¬ D.adj u z := fun u huz => by
          have hpos : 0 < inDeg D z := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩⟩
          omega
        let D' : Digraph {v : Fin n // v ≠ z} :=
          { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
        have hout' : ∀ u : {v : Fin n // v ≠ z}, outDeg D' u = outDeg D u.1 := fun u => by
          refine Finset.card_bij (fun b _ => b.1)
            (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
          have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
          have hwz : w ≠ z := fun h => hno_in u.1 (h ▸ huw)
          exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
        have hdeg' : ∀ u, 2 ≤ outDeg D' u := fun u => by rw [hout' u]; exact hdeg2 u.1
        have hexc' : (Finset.univ.filter fun u : {v : Fin n // v ≠ z} => outDeg D' u = 2).card ≤ 2 := by
          have hle : (Finset.univ.filter fun u : {v : Fin n // v ≠ z} => outDeg D' u = 2).card ≤ V₂.card := by
            refine Finset.card_le_card_of_injOn Subtype.val
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [← hout' u]; exact (Finset.mem_filter.mp hu).2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          exact hle.trans hexc
        exact hno2 (hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective
          (fun _ _ h => h) (hrec_sub z D' hdeg' hexc'))
      -- Step 4 (Property A): Every 2-cycle `{a, b}` has `D[V \ {a, b}]` acyclic, and its sink `z ∈ V₂`
      -- satisfies `N⁺(z) = {a, b}`!
      have hpropA : ∀ a b : Fin n, D.adj a b → D.adj b a →
          AcyclicOn D (Finset.univ \ ({a, b} : Finset (Fin n))) ∧
          ∃ z : Fin n, z ≠ a ∧ z ≠ b ∧ z ∈ V₂ ∧ (∀ w : Fin n, D.adj z w ↔ w = a ∨ w = b) := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let W : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hWacyc : AcyclicOn D W := by
          intro c hc
          obtain ⟨hcD, hcW⟩ := lift_dirCycle_from_induce hc
          refine hno2 (hasKDisjointDirCycles_two_of_pair (isDirCycle_digon hab hba) hcD ?_)
          intro v hv1 hv2
          have hvW := hcW v hv2
          exact (Finset.mem_sdiff.mp hvW).2 (by simp at hv1; simp [hv1])
        have hWcard : W.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        obtain ⟨z, hzW, hzsink⟩ := exists_sink_on hWacyc (Finset.card_pos.mp (by omega : 0 < W.card))
        have hza : z ≠ a := fun h => (Finset.mem_sdiff.mp hzW).2 (by simp [h])
        have hzb : z ≠ b := fun h => (Finset.mem_sdiff.mp hzW).2 (by simp [h])
        have hsub : Finset.univ.filter (fun w => D.adj z w) ⊆ {a, b} := by
          intro w hw
          have hzw : D.adj z w := (Finset.mem_filter.mp hw).2
          by_contra hnot
          have hwW : w ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
          exact hzsink w hwW hzw
        have hle2 : outDeg D z ≤ 2 := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hab_ne] at hc; exact hc
        have heq2 : outDeg D z = 2 := by have := hdeg2 z; omega
        have heqset : Finset.univ.filter (fun w => D.adj z w) = {a, b} :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab_ne]; exact heq2.ge)
        refine ⟨hWacyc, z, hza, hzb, Finset.mem_filter.mpr ⟨Finset.mem_univ z, heq2⟩, fun w => ?_⟩
        have hmem : w ∈ Finset.univ.filter (fun u => D.adj z u) ↔ w ∈ ({a, b} : Finset (Fin n)) := by
          rw [heqset]
        simpa using hmem
      -- Step 5 (Property B): `IsArcDominated D` holds for ALL arcs `x → y`!
      have hdom : IsArcDominated D := by
        intro x y hxy
        by_cases hyx : D.adj y x
        · obtain ⟨_, z, _, _, _, hzw⟩ := hpropA x y hxy hyx
          exact ⟨z, (hzw x).mpr (Or.inl rfl), (hzw y).mpr (Or.inr rfl)⟩
        · by_contra hno_u
          push Not at hno_u
          have hout_ge : ∀ a : {v : Fin n // v ≠ x}, outDeg D a.1 ≤ outDeg (contractArc D x y) a := by
            intro a
            by_cases hay : a.1 = y
            · refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have hyw : D.adj y w := hay ▸ (Finset.mem_filter.mp hw).2
                have hwx : w ≠ x := fun h => hyx (h ▸ hyw)
                have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
                simp only [hwx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
                simp only [hay, ↓reduceIte]; exact hyw
              · intro w₁ hw₁ w₂ hw₂ heq
                have hw₁x : w₁ ≠ x := fun h => hyx (h ▸ hay ▸ (Finset.mem_filter.mp hw₁).2)
                have hw₂x : w₂ ≠ x := fun h => hyx (h ▸ hay ▸ (Finset.mem_filter.mp hw₂).2)
                simp only [hw₁x, hw₂x, ↓reduceDIte] at heq
                exact congrArg Subtype.val heq
            · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
              let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
              refine Finset.card_le_card_of_injOn
                (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
                by_cases hwx : w = x
                · subst hwx; simp only [↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => hay (congrArg Subtype.val h), ?_⟩
                  simp only [hay, y', ↓reduceIte]; exact Or.inr haw
                · simp only [hwx, ↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => D.loopless a.1 (congrArg Subtype.val h ▸ haw), ?_⟩
                  by_cases hwy : w = y
                  · simp only [hay, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ haw)
                  · simp only [hay, hwy, ↓reduceIte]; exact haw
              · intro w₁ hw₁ w₂ hw₂ heq
                have ha1 : D.adj a.1 w₁ := (Finset.mem_filter.mp hw₁).2
                have ha2 : D.adj a.1 w₂ := (Finset.mem_filter.mp hw₂).2
                by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
                · exact h1.trans h2.symm
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw2y : w₂ = y := (congrArg Subtype.val heq).symm
                  exact False.elim (hno_u a.1 (h1 ▸ ha1) (hw2y ▸ ha2))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw1y : w₁ = y := congrArg Subtype.val heq
                  exact False.elim (hno_u a.1 (h2 ▸ ha2) (hw1y ▸ ha1))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Subtype.val heq
          have hdeg_c : ∀ a : {v : Fin n // v ≠ x}, 2 ≤ outDeg (contractArc D x y) a := fun a =>
            (hdeg2 a.1).trans (hout_ge a)
          have hexc_c : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
              outDeg (contractArc D x y) a = 2).card ≤ 2 := by
            have hle : (Finset.univ.filter fun a : {v : Fin n // v ≠ x} =>
                outDeg (contractArc D x y) a = 2).card ≤ V₂.card := by
              refine Finset.card_le_card_of_injOn Subtype.val (fun a ha => ?_)
                (fun _ _ _ _ h => Subtype.ext h)
              have h2 := (Finset.mem_filter.mp ha).2
              have hge := hout_ge a
              have h2a := hdeg2 a.1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            exact hle.trans hexc
          exact hno2 (hasKDisjointDirCycles_of_contractArc hxy
            (hrec_sub x (contractArc D x y) hdeg_c hexc_c))
      -- Step 6: `D` has NO 2-cycles (`IsOriented D`).
      have hori : IsOriented D := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        obtain ⟨hWacyc', wr, hwr_a, hwr_b, hwr_V2, hwr_out⟩ := hpropA a b hab hba
        let W : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hWacyc : AcyclicOn D W := hWacyc'
        have hWcard : W.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        obtain ⟨f, hf⟩ := exists_topological_order_on hWacyc
        have hW2 : 2 ≤ W.card := by omega
        -- `w₁ := f 0` has no in-neighbors in `W`, hence `N⁻(w₁) ⊆ {a, b}`, forcing `a → w₁` and `b → w₁`.
        let w₁ : Fin n := (f ⟨0, by omega⟩).1
        have hw₁_W : w₁ ∈ W := (f ⟨0, by omega⟩).2
        have hw₁_ne_a : w₁ ≠ a := fun h => (Finset.mem_sdiff.mp hw₁_W).2 (by simp [h])
        have hw₁_ne_b : w₁ ≠ b := fun h => (Finset.mem_sdiff.mp hw₁_W).2 (by simp [h])
        have hw₁_no_W : ∀ u ∈ W, ¬ D.adj u w₁ := fun u hu huw => by
          let j := f.symm ⟨u, hu⟩
          have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, hu⟩)
          exact Nat.not_lt_zero j.val (hf j ⟨0, by omega⟩ (hfj.symm ▸ huw))
        have hw₁_in : ∀ u : Fin n, D.adj u w₁ → u = a ∨ u = b := fun u huw => by
          by_contra hnot
          push Not at hnot
          exact hw₁_no_W u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hnot]⟩) huw
        have ha_w₁_and_b_w₁ : D.adj a w₁ ∧ D.adj b w₁ := by
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₁)
          obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
            ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
          have hlen2 := dicycle_length_ge_two hc_ind.1
          have hsub : c.toFinset ⊆ {a, b} := fun u hu => by
            rcases hw₁_in u (hc_in u (List.mem_toFinset.mp hu)) with rfl | rfl <;> simp
          have heq : c.toFinset = {a, b} := Finset.eq_of_subset_of_card_le hsub (by
            rw [List.toFinset_card_of_nodup hc_ind.1.2.1, Finset.card_pair hab_ne]; exact hlen2)
          exact ⟨hc_in a (List.mem_toFinset.mp (by rw [heq]; simp)),
                 hc_in b (List.mem_toFinset.mp (by rw [heq]; simp))⟩
        -- Helper: if `w₁ → x` for `x ∈ {a, b}`, say `x = a` and `y = b`, derive `False`!
        have hcase1 : ∀ x y : Fin n, D.adj x y → D.adj y x →
            D.adj x w₁ → D.adj y w₁ → (∀ u : Fin n, D.adj u w₁ → u = x ∨ u = y) →
            D.adj w₁ x →
            (∀ w : Fin n, D.adj wr w ↔ w = x ∨ w = y) → wr ≠ x → wr ≠ y →
            W = Finset.univ \ ({x, y} : Finset (Fin n)) → False := by
          intro x y hxy hyx hxw₁ hyw₁ hw₁in' hw₁x hwrout hwrx hwry hWeq
          have hxy_ne : x ≠ y := fun h => D.loopless x (h ▸ hxy)
          have hw₁x_ne : w₁ ≠ x := fun h => D.loopless x (h ▸ hxw₁)
          have hw₁y_ne : w₁ ≠ y := fun h => D.loopless y (h ▸ hyw₁)
          -- `{x, w₁}` is a 2-cycle, dominated by some `z ∈ V₂` with `N⁺(z) = {x, w₁}`.
          obtain ⟨_, z, hzx, hzw₁, hzV2, hzout⟩ := hpropA x w₁ hxw₁ hw₁x
          have hzy : z = y := by
            rcases hw₁in' z ((hzout w₁).mpr (Or.inr rfl)) with rfl | rfl
            · exact (hzx rfl).elim
            · rfl
          subst hzy
          -- `V₂ = {z, wr}` since `z ≠ wr`, `z ∈ V₂`, `wr ∈ V₂`, `|V₂| ≤ 2`!
          have hV2_eq : V₂ = {z, wr} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hzV2; exact hwr_V2
            · rw [Finset.card_pair hwry.symm]; exact hexc
          have hw₁_not_V2 : w₁ ∉ V₂ := by
            rw [hV2_eq]; simp [hw₁y_ne, show w₁ ≠ wr by
              intro heq
              have h1 : D.adj w₁ z := heq.symm ▸ (hwrout z).mpr (Or.inr rfl)
              obtain ⟨_, z', hz'z, hz'w₁, hz'V2, _⟩ := hpropA z w₁ hyw₁ h1
              rw [hV2_eq] at hz'V2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz'V2
              rcases hz'V2 with hz'eq | hz'eq
              · exact hz'z hz'eq
              · exact hz'w₁ (hz'eq.trans heq.symm)]
          have hw₁_not_z : ¬ D.adj w₁ z := by
            intro hw₁z
            obtain ⟨_, z', hz'z, hz'w₁, hz'V2, hz'out⟩ := hpropA z w₁ hyw₁ hw₁z
            rw [hV2_eq] at hz'V2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'V2
            rcases hz'V2 with hz'eq | hz'eq
            · exact hz'z hz'eq
            · have hwr_w₁ : D.adj wr w₁ := hz'eq ▸ (hz'out w₁).mpr (Or.inr rfl)
              rcases (hwrout w₁).mp hwr_w₁ with h1 | h2
              · exact hw₁x_ne h1
              · exact hw₁y_ne h2
          have hw₁_deg3 : outDeg D w₁ = 3 := by
            have h1 := hdeg2 w₁; have h2 := hout_le3 w₁
            have h3 : outDeg D w₁ ≠ 2 := fun heq => hw₁_not_V2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
            omega
          -- `w₁` has `≥ 2` out-neighbors in `W \ {w₁}`, so `W.card ≥ 3`!
          have hW3 : 3 ≤ W.card := by
            have hsub : (Finset.univ.filter fun u => D.adj w₁ u) ⊆ (W.erase w₁) ∪ {x} := by
              intro u hu
              have hw₁u : D.adj w₁ u := (Finset.mem_filter.mp hu).2
              by_cases hux : u = x
              · simp [hux]
              · have huz : u ≠ z := fun h => hw₁_not_z (h ▸ hw₁u)
                have huw₁ : u ≠ w₁ := fun h => D.loopless w₁ (h ▸ hw₁u)
                refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huw₁, ?_⟩)
                rw [hWeq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hux, huz]⟩
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [Finset.card_erase_of_mem hw₁_W, Finset.card_singleton] at hc
            change outDeg D w₁ ≤ W.card - 1 + 1 at hc
            omega
          -- Look at `w₂ := f 1`: `N⁻_W(w₂) ⊆ {w₁}` and `z ↛ w₂` (since `N⁺(z) = {x, w₁}`), so `N⁻(w₂) ⊆ {x, w₁}`!
          let w₂ : Fin n := (f ⟨1, by omega⟩).1
          have hw₂_W : w₂ ∈ W := (f ⟨1, by omega⟩).2
          have hw₂_ne_x : w₂ ≠ x := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₂_W)).2 (by simp [h])
          have hw₂_ne_z : w₂ ≠ z := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₂_W)).2 (by simp [h])
          have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h => by
            have := f.injective (Subtype.ext h); simp at this
          have hw₂_in : ∀ u : Fin n, D.adj u w₂ → u = x ∨ u = w₁ := by
            intro u huw₂
            by_cases huW : u ∈ W
            · right
              let j := f.symm ⟨u, huW⟩
              have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huW⟩)
              have hlt : j.val < 1 := hf j ⟨1, by omega⟩ (hfj.symm ▸ huw₂)
              have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
              rw [← hfj, hj0]
            · rw [hWeq] at huW
              have hxy_u : u = x ∨ u = z := by
                have := Finset.mem_sdiff.not.mp huW
                simp only [Finset.mem_univ, true_and, not_not, Finset.mem_insert,
                  Finset.mem_singleton] at this
                exact this
              rcases hxy_u with rfl | rfl
              · exact Or.inl rfl
              · rcases (hzout w₂).mp huw₂ with h1 | h2
                · exact (hw₂_ne_x h1).elim
                · exact (hw₂_ne_w₁ h2).elim
          have hx_w₂ : D.adj x w₂ := by
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₂)
            obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
              ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
            have hlen2 := dicycle_length_ge_two hc_ind.1
            have hsub : c.toFinset ⊆ {x, w₁} := fun u hu => by
              rcases hw₂_in u (hc_in u (List.mem_toFinset.mp hu)) with rfl | rfl <;> simp
            have heq : c.toFinset = {x, w₁} := Finset.eq_of_subset_of_card_le hsub (by
              rw [List.toFinset_card_of_nodup hc_ind.1.2.1, Finset.card_pair hw₁x_ne.symm]; exact hlen2)
            exact hc_in x (List.mem_toFinset.mp (by rw [heq]; simp))
          -- `N⁺(x) = {z, w₁, w₂}` (size 3 = max out-degree)!
          have hx_out : ∀ u : Fin n, D.adj x u → u = z ∨ u = w₁ ∨ u = w₂ := by
            have hsub : ({z, w₁, w₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun u => D.adj x u) := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
              rcases hu with rfl | rfl | rfl; exact hxy; exact hxw₁; exact hx_w₂
            have hcard3 : ({z, w₁, w₂} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hw₁y_ne.symm, hw₂_ne_z.symm]),
                  Finset.card_pair hw₂_ne_w₁.symm]
            have heq : ({z, w₁, w₂} : Finset (Fin n)) = Finset.univ.filter (fun u => D.adj x u) :=
              Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hout_le3 x)
            intro u hxu
            have hmem : u ∈ ({z, w₁, w₂} : Finset (Fin n)) := by
              rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxu⟩
            simpa using hmem
          -- Look at `w₃ := f 2`: `x ↛ w₃` and `z ↛ w₃`, so `N⁻(w₃) ⊆ W`, giving a cycle in `D[W]`!
          let w₃ : Fin n := (f ⟨2, by omega⟩).1
          have hw₃_W : w₃ ∈ W := (f ⟨2, by omega⟩).2
          have hw₃_ne_x : w₃ ≠ x := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₃_W)).2 (by simp [h])
          have hw₃_ne_z : w₃ ≠ z := fun h => (Finset.mem_sdiff.mp (hWeq ▸ hw₃_W)).2 (by simp [h])
          have hw₃_ne_w₁ : w₃ ≠ w₁ := fun h => by
            have := f.injective (Subtype.ext h); simp at this
          have hw₃_ne_w₂ : w₃ ≠ w₂ := fun h => by
            have := f.injective (Subtype.ext h); simp at this
          obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₃)
          obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
            ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
          refine acyclicOn_no_dirCycle_in hWacyc hc_ind.1 fun u hu => ?_
          have huw₃ := hc_in u hu
          rw [hWeq]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huxz => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at huxz
          rcases huxz with rfl | rfl
          · rcases hx_out w₃ huw₃ with h1 | h2 | h3
            · exact hw₃_ne_z h1
            · exact hw₃_ne_w₁ h2
            · exact hw₃_ne_w₂ h3
          · rcases (hzout w₃).mp huw₃ with h1 | h2
            · exact hw₃_ne_x h1
            · exact hw₃_ne_w₁ h2
        -- Now split on whether `w₁ → a`, `w₁ → b`, or neither!
        by_cases hw₁a : D.adj w₁ a
        · exact hcase1 a b hab hba ha_w₁_and_b_w₁.1 ha_w₁_and_b_w₁.2 hw₁_in hw₁a
            hwr_out hwr_a hwr_b rfl
        · by_cases hw₁b : D.adj w₁ b
          · exact hcase1 b a hba hab ha_w₁_and_b_w₁.2 ha_w₁_and_b_w₁.1
              (fun u hu => (hw₁_in u hu).symm) hw₁b
              (fun w => (hwr_out w).trans or_comm) hwr_b hwr_a
              (by simp only [W, Finset.pair_comm])
          · -- Case 2: `w₁ ↛ a` and `w₁ ↛ b`, so `N⁺(w₁) ⊆ W \ {w₁}`, hence `W.card ≥ 3`.
            have hW3 : 3 ≤ W.card := by
              have hsub : (Finset.univ.filter fun u => D.adj w₁ u) ⊆ W.erase w₁ := by
                intro u hu
                have hw₁u : D.adj w₁ u := (Finset.mem_filter.mp hu).2
                have hua : u ≠ a := fun h => hw₁a (h ▸ hw₁u)
                have hub : u ≠ b := fun h => hw₁b (h ▸ hw₁u)
                have huw₁ : u ≠ w₁ := fun h => D.loopless w₁ (h ▸ hw₁u)
                exact Finset.mem_erase.mpr ⟨huw₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [hua, hub]⟩⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hw₁_W] at hc
              have h2 := hdeg2 w₁; change 2 ≤ (Finset.univ.filter fun u => D.adj w₁ u).card at h2
              omega
            -- Look at `w₂ := f 1`: `N⁻(w₂) ⊆ {a, b, w₁}`, and `w₁` has no out-neighbor in `{a, b}`,
            -- so `C_{w₂} ⊆ {a, b}`, forcing `a → w₂` and `b → w₂`!
            let w₂ : Fin n := (f ⟨1, by omega⟩).1
            have hw₂_W : w₂ ∈ W := (f ⟨1, by omega⟩).2
            have hw₂_ne_a : w₂ ≠ a := fun h => (Finset.mem_sdiff.mp hw₂_W).2 (by simp [h])
            have hw₂_ne_b : w₂ ≠ b := fun h => (Finset.mem_sdiff.mp hw₂_W).2 (by simp [h])
            have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h => by
              have := f.injective (Subtype.ext h); simp at this
            have hw₂_in : ∀ u : Fin n, D.adj u w₂ → u = a ∨ u = b ∨ u = w₁ := by
              intro u huw₂
              by_cases huW : u ∈ W
              · right; right
                let j := f.symm ⟨u, huW⟩
                have hfj : (f j).1 = u := congrArg Subtype.val (f.apply_symm_apply ⟨u, huW⟩)
                have hlt : j.val < 1 := hf j ⟨1, by omega⟩ (hfj.symm ▸ huw₂)
                have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
                rw [← hfj, hj0]
              · have hab_u : u = a ∨ u = b := by
                  have := Finset.mem_sdiff.not.mp huW
                  simp only [Finset.mem_univ, true_and, not_not, Finset.mem_insert,
                    Finset.mem_singleton] at this
                  exact this
                rcases hab_u with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
            have hab_w₂ : D.adj a w₂ ∧ D.adj b w₂ := by
              obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₂)
              obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
                ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
              have hw₁_not_c : w₁ ∉ c := by
                intro hw₁c
                obtain ⟨r, hrot, _, hmem_iff⟩ := dicycle_rotate hc_ind.1 hw₁c
                have hlen2 := dicycle_length_ge_two hrot
                cases r with
                | nil => simp at hlen2
                | cons v₁ rest =>
                  have hw₁v₁ : D.adj w₁ v₁ := hrot.2.2.1.1
                  have hv₁c : v₁ ∈ c := (hmem_iff v₁).mp (List.mem_cons_of_mem _ List.mem_cons_self)
                  rcases hw₂_in v₁ (hc_in v₁ hv₁c) with rfl | rfl | rfl
                  · exact hw₁a hw₁v₁
                  · exact hw₁b hw₁v₁
                  · exact D.loopless w₁ hw₁v₁
              have hlen2 := dicycle_length_ge_two hc_ind.1
              have hsub : c.toFinset ⊆ {a, b} := fun u hu => by
                have huc := List.mem_toFinset.mp hu
                rcases hw₂_in u (hc_in u huc) with rfl | rfl | rfl
                · simp
                · simp
                · exact (hw₁_not_c huc).elim
              have heq : c.toFinset = {a, b} := Finset.eq_of_subset_of_card_le hsub (by
                rw [List.toFinset_card_of_nodup hc_ind.1.2.1, Finset.card_pair hab_ne]; exact hlen2)
              exact ⟨hc_in a (List.mem_toFinset.mp (by rw [heq]; simp)),
                     hc_in b (List.mem_toFinset.mp (by rw [heq]; simp))⟩
            -- Now `N⁺(a) = {b, w₁, w₂}` and `N⁺(b) = {a, w₁, w₂}` (`d⁺ ≤ 3`).
            have ha_out : ∀ u : Fin n, D.adj a u → u = b ∨ u = w₁ ∨ u = w₂ := by
              have hsub : ({b, w₁, w₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun u => D.adj a u) := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                rcases hu with rfl | rfl | rfl; exact hab; exact ha_w₁_and_b_w₁.1; exact hab_w₂.1
              have hcard3 : ({b, w₁, w₂} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hw₁_ne_b.symm, hw₂_ne_b.symm]),
                    Finset.card_pair hw₂_ne_w₁.symm]
              have heq : ({b, w₁, w₂} : Finset (Fin n)) = Finset.univ.filter (fun u => D.adj a u) :=
                Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hout_le3 a)
              intro u hau
              have : u ∈ ({b, w₁, w₂} : Finset (Fin n)) := by
                rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hau⟩
              simpa using this
            have hb_out : ∀ u : Fin n, D.adj b u → u = a ∨ u = w₁ ∨ u = w₂ := by
              have hsub : ({a, w₁, w₂} : Finset (Fin n)) ⊆ Finset.univ.filter (fun u => D.adj b u) := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
                rcases hu with rfl | rfl | rfl; exact hba; exact ha_w₁_and_b_w₁.2; exact hab_w₂.2
              have hcard3 : ({a, w₁, w₂} : Finset (Fin n)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [hw₁_ne_a.symm, hw₂_ne_a.symm]),
                    Finset.card_pair hw₂_ne_w₁.symm]
              have heq : ({a, w₁, w₂} : Finset (Fin n)) = Finset.univ.filter (fun u => D.adj b u) :=
                Finset.eq_of_subset_of_card_le hsub (by rw [hcard3]; exact hout_le3 b)
              intro u hbu
              have : u ∈ ({a, w₁, w₂} : Finset (Fin n)) := by
                rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hbu⟩
              simpa using this
            -- Look at `w₃ := f 2`: `a ↛ w₃` and `b ↛ w₃`, so `N⁻(w₃) ⊆ W`, giving a cycle in `D[W]`!
            let w₃ : Fin n := (f ⟨2, by omega⟩).1
            have hw₃_W : w₃ ∈ W := (f ⟨2, by omega⟩).2
            have hw₃_ne_a : w₃ ≠ a := fun h => (Finset.mem_sdiff.mp hw₃_W).2 (by simp [h])
            have hw₃_ne_b : w₃ ≠ b := fun h => (Finset.mem_sdiff.mp hw₃_W).2 (by simp [h])
            have hw₃_ne_w₁ : w₃ ≠ w₁ := fun h => by
              have := f.injective (Subtype.ext h); simp at this
            have hw₃_ne_w₂ : w₃ ≠ w₂ := fun h => by
              have := f.injective (Subtype.ext h); simp at this
            obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (hin1 w₃)
            obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle hdom
              ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
            refine acyclicOn_no_dirCycle_in hWacyc hc_ind.1 fun u hu => ?_
            have huw₃ := hc_in u hu
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huab => ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at huab
            rcases huab with rfl | rfl
            · rcases ha_out w₃ huw₃ with h1 | h2 | h3
              · exact hw₃_ne_b h1
              · exact hw₃_ne_w₁ h2
              · exact hw₃_ne_w₂ h3
            · rcases hb_out w₃ huw₃ with h1 | h2 | h3
              · exact hw₃_ne_a h1
              · exact hw₃_ne_w₁ h2
              · exact hw₃_ne_w₂ h3
      -- Step 7: Since `D` is oriented and arc-dominated, `inDeg D v ≥ 3` everywhere, so `|V₂| = 0`,
      -- contradicting `BT.bermond_thomassen_k2`!
      have hin3 : ∀ v : Fin n, 3 ≤ inDeg D v := fun v =>
        oriented_inDeg_ge_three_of_arcDominated hori hdom (hin1 v)
      have hall3 : ∀ v : Fin n, 3 ≤ outDeg D v := by
        have hsum_in : 3 * n ≤ ∑ v : Fin n, inDeg D v := by
          calc 3 * n = ∑ _v : Fin n, 3 := by simp [mul_comm]
            _ ≤ ∑ v : Fin n, inDeg D v := Finset.sum_le_sum fun v _ => hin3 v
        have hsum_out : ∑ v : Fin n, outDeg D v + V₂.card = 3 * n := by
          have h1 : ∀ v : Fin n, outDeg D v + (if v ∈ V₂ then 1 else 0) = 3 := fun v => by
            by_cases hv : v ∈ V₂
            · simp only [hv, ↓reduceIte]
              have h2 := (Finset.mem_filter.mp hv).2; omega
            · simp only [hv, ↓reduceIte]
              have h1 := hdeg2 v; have h2 := hout_le3 v
              have hne2 : outDeg D v ≠ 2 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
              omega
          have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin n))) rfl fun v _ => h1 v
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter, Nat.cast_id] at hsum
          simpa [mul_comm] using hsum
        have heq_sum : ∑ v : Fin n, inDeg D v = ∑ v : Fin n, outDeg D v := by
          rw [sum_inDeg_eq_arcFinset_card, sum_outDeg_eq_arcFinset_card]
        have hV2_zero : V₂.card = 0 := by omega
        intro v
        have hv_not : v ∉ V₂ := fun hv => by
          have hpos : 0 < V₂.card := Finset.card_pos.mpr ⟨v, hv⟩; omega
        have h1 := hdeg2 v
        have hne2 : outDeg D v ≠ 2 := fun h => hv_not (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
        omega
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact hno2 (bermond_thomassen_k2 D hall3)

/-- **Theorem 3 (Lichiardopol–Pór–Sereni 2009):**
Every finite nonempty loopless digraph with minimum out-degree at least `2` and at most two vertices
of out-degree `2` contains two pairwise vertex-disjoint directed cycles. -/
theorem bermond_thomassen_k2_two_exceptions {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg2 : ∀ v : V, 2 ≤ outDeg D v)
    (hexc : (Finset.univ.filter fun v : V => outDeg D v = 2).card ≤ 2) :
    HasKDisjointDirCycles D 2 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hout_eq : ∀ i : Fin (Fintype.card V), outDeg D' i = outDeg D (e i) := fun i => by
    refine Finset.card_bij (fun j _ => e j)
      (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h => e.injective h) fun w hw => ?_
    refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
    simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
  have hdeg2' : ∀ i, 2 ≤ outDeg D' i := fun i => by rw [hout_eq i]; exact hdeg2 (e i)
  have hexc' : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 2).card ≤ 2 := by
    have hbij : (Finset.univ.filter fun i : Fin (Fintype.card V) => outDeg D' i = 2).card =
        (Finset.univ.filter fun v : V => outDeg D v = 2).card := by
      refine Finset.card_bij (fun i _ => e i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hout_eq i]; exact (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun v hv => ⟨e.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hout_eq, e.apply_symm_apply]; exact (Finset.mem_filter.mp hv).2⟩, e.apply_symm_apply v⟩)
    rw [hbij]; exact hexc
  have h2 := bermond_thomassen_k2_two_exceptions_fin (Fintype.card V) Fintype.card_pos
    (arcFinset D').card D' rfl hdeg2' hexc'
  exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h2

end Theorem3

/-! ## Section 3: Minimal Counterexample Structure for `k = 3` (Lemma 6) -/

section Lemma6

/-- Structural invariants of a minimal counterexample `D` to Bermond–Thomassen `k = 3`
(Lemma 6 of Lichiardopol–Pór–Sereni 2009). -/
structure MinCE (n : ℕ) (D : Digraph (Fin n)) : Prop where
  hn : 0 < n
  hout5 : ∀ v : Fin n, outDeg D v = 5
  hin1 : ∀ v : Fin n, 1 ≤ inDeg D v
  hno3 : ¬ HasKDisjointDirCycles D 3
  hori : IsOriented D
  hdom : IsArcDominated D

namespace MinCE

lemma card_ge_eleven {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D) : 11 ≤ n := by
  have : Nonempty (Fin n) := ⟨⟨0, h.hn⟩⟩
  have hle := oriented_card_ge_of_minOutDeg h.hori (d := 5) (fun v => (h.hout5 v).ge)
  rw [Fintype.card_fin] at hle
  omega

lemma inDeg_ge_three {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D) (v : Fin n) :
    3 ≤ inDeg D v :=
  oriented_inDeg_ge_three_of_arcDominated h.hori h.hdom (h.hin1 v)

/-- **Lemma 6(iii) (Generalized to any cycle `c` of length `3`):**
Every directed triangle `[a, b, c]` in `D` is dominated by at least `3` distinct vertices outside it. -/
lemma three_dominators_of_triangle {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {a b c : Fin n} (htri : IsTriangle D a b c) :
    3 ≤ (Finset.univ.filter fun z : Fin n =>
      z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ D.adj z a ∧ D.adj z b ∧ D.adj z c).card := by
  by_contra hlt
  have hle2 : (Finset.univ.filter fun z : Fin n =>
      z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ D.adj z a ∧ D.adj z b ∧ D.adj z c).card ≤ 2 := by omega
  let Tset : Finset (Fin n) := {a, b, c}
  let S : Finset (Fin n) := Finset.univ \ Tset
  have hTcard : Tset.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [htri.1, htri.2.2.1.symm]), Finset.card_pair htri.2.1]
  have hScard : S.card = n - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hTcard]
  have hn11 := h.card_ge_eleven
  have hSne : Nonempty {v : Fin n // v ∈ S} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨v, hv⟩⟩
  have houtS_ge2 : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := by
    intro u
    have hsplit : outDeg D u.1 = outDeg (D.induce S) u +
        (Tset.filter fun w => D.adj u.1 w).card := by
      have h1 : outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
        refine Finset.card_bij (fun w _ => w.1)
          (fun w hw => Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq) fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
        exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
      rw [h1]
      have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (Tset.filter fun w => D.adj u.1 w) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hdisj]
      unfold outDeg
      congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S, Finset.mem_sdiff]
      tauto
    have hT_le3 : (Tset.filter fun w => D.adj u.1 w).card ≤ 3 :=
      (Finset.card_filter_le _ _).trans hTcard.le
    have h5 := h.hout5 u.1
    omega
  have hexcS : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
    have hle : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤
        (Finset.univ.filter fun z : Fin n =>
          z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ D.adj z a ∧ D.adj z b ∧ D.adj z c).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_) (fun _ _ _ _ heq => Subtype.ext heq)
      have h2 := (Finset.mem_filter.mp hu).2
      have hu_notT : u.1 ∉ Tset := (Finset.mem_sdiff.mp u.2).2
      have hsplit : outDeg D u.1 = outDeg (D.induce S) u + (Tset.filter fun w => D.adj u.1 w).card := by
        have h1 : outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
          refine Finset.card_bij (fun w _ => w.1)
            (fun w hw => Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ _ _ heq => Subtype.ext heq) fun w hw => ?_
          rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
          exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
        rw [h1]
        have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (Tset.filter fun w => D.adj u.1 w) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        rw [← Finset.card_union_of_disjoint hdisj]
        unfold outDeg
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S, Finset.mem_sdiff]
        tauto
      have h5 := h.hout5 u.1
      have hfilt_eq : Tset.filter (fun w => D.adj u.1 w) = Tset :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hTcard]; omega)
      have hdom_all : ∀ w ∈ Tset, D.adj u.1 w := fun w hw => by
        rw [← hfilt_eq] at hw; exact (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_,
        hdom_all a (by simp [Tset]), hdom_all b (by simp [Tset]), hdom_all c (by simp [Tset])⟩
      · intro heq; exact hu_notT (by simp [Tset, heq])
      · intro heq; exact hu_notT (by simp [Tset, heq])
      · intro heq; exact hu_notT (by simp [Tset, heq])
    exact hle.trans hle2
  obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k2_two_exceptions (D.induce S) houtS_ge2 hexcS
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

/-- **Lemma 6(iv):**
If a vertex `v` dominates a directed cycle `c` (i.e. `∀ u ∈ c, D.adj v u`), then there exist
`u ∈ c` and `w ∉ c` such that `[v, u, w]` is a directed triangle (`v → u → w → v`). -/
lemma exists_triangle_of_dom_cycle {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {v : Fin n} {c : List (Fin n)} (hc : BT.IsDirCycle D c) (hv : ∀ u ∈ c, D.adj v u) :
    ∃ u w : Fin n, u ∈ c ∧ w ∉ c ∧ IsTriangle D v u w := by
  obtain ⟨c', hc'_ind, hc'_sub, _⟩ := exists_induced_dirCycle_of_dirCycle hc
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (h.hin1 v)
  obtain ⟨cv, hcv_ind, hcv_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
    ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
  have hdisj : ∀ x, x ∈ c' → x ∉ cv := fun x hx1 hx2 =>
    h.hori v x (hv x (hc'_sub x hx1)) (hcv_in x hx2)
  have hex_arc : ∃ u ∈ c', ∃ w ∈ cv, D.adj u w := by
    by_contra hno
    push Not at hno
    exact h.hno3 ((hasDisjointDirCycles_iff_hasKDisjointDirCycles D 3).mp
      (arcDominated_three_disjoint_of_no_arc_to_induced h.hori h.hdom hc'_ind.1 hcv_ind hdisj hno))
  obtain ⟨u, hu_c', w, hw_cv, huw⟩ := hex_arc
  have hu_c : u ∈ c := hc'_sub u hu_c'
  have hw_not_c : w ∉ c := fun hwc => h.hori v w (hv w hwc) (hcv_in w hw_cv)
  exact ⟨u, w, hu_c, hw_not_c, isTriangle_of_adj (hv u hu_c) huw (hcv_in w hw_cv)⟩

/-- Helper: in `MinCE`, any two disjoint induced cycles have an arc in BOTH directions
(direct corollary of `SPaths.arcDominated_three_disjoint_of_no_arc_to_induced`). -/
lemma exists_arc_between_disjoint_induced {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {c₁ c₂ : List (Fin n)} (hc₁ : BT.IsDirCycle D c₁) (hc₂ : IsInducedDirCycle D c₂)
    (hdisj : ∀ v, v ∈ c₁ → v ∉ c₂) :
    ∃ u ∈ c₁, ∃ v ∈ c₂, D.adj u v := by
  by_contra hno
  push Not at hno
  exact h.hno3 ((hasDisjointDirCycles_iff_hasKDisjointDirCycles D 3).mp
    (arcDominated_three_disjoint_of_no_arc_to_induced h.hori h.hdom hc₁ hc₂ hdisj hno))

end MinCE

end Lemma6

/-! ## Section 4: Triangle-Free Case Elimination (Lemmas 7, 8, 9 & Property C) -/

section TriangleFree

/-- Directed 4-cycle `a → b → c → d → a` on four pairwise distinct vertices. -/
def IsFourCycle {V : Type*} (D : Digraph V) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  D.adj a b ∧ D.adj b c ∧ D.adj c d ∧ D.adj d a

lemma IsFourCycle.rot1 {V : Type*} {D : Digraph V} {a b c d : V} (h : IsFourCycle D a b c d) :
    IsFourCycle D b c d a :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.1.symm, h.2.2.2.2.2.1, h.2.1.symm, h.2.2.1.symm,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

lemma IsFourCycle.isDirCycle {V : Type*} {D : Digraph V} {a b c d : V} (h : IsFourCycle D a b c d) :
    BT.IsDirCycle D [a, b, c, d] := by
  refine ⟨List.cons_ne_nil _ _, ?_,
    ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, trivial⟩,
    h.2.2.2.2.2.2.2.2.2⟩
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]

lemma isFourCycle_of_dirCycle_len4 {V : Type*} {D : Digraph V} {c : List V}
    (hc : BT.IsDirCycle D c) (hlen : c.length = 4) :
    ∃ a b x d : V, c = [a, b, x, d] ∧ IsFourCycle D a b x d := by
  rcases hc with ⟨_, hnd, hw, hcl⟩
  match c, hlen with
  | [a, b, x, d], _ =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
      List.nodup_nil, and_true] at hnd
    obtain ⟨⟨hab, hax, had⟩, ⟨hbx, hbd⟩, hxd⟩ := hnd
    simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
      List.getLast_singleton, List.head_cons] at hw hcl
    exact ⟨a, b, x, d, rfl, hab, hax, had, hbx, hbd, hxd, hw.1, hw.2.1, hw.2.2.1, hcl⟩

/-- **Triangle-Free Elimination (Lemmas 7, 8, 9 & Property C):**
No minimal counterexample `MinCE n D` can be triangle-free. -/
theorem MinCE.no_triangle_false {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (hntri : ∀ a b c : Fin n, ¬ IsTriangle D a b c) : False := by
  -- Lemma 7: Every out-neighborhood induces an acyclic subdigraph.
  have hNout_acyc : ∀ v : Fin n, AcyclicOn D (outNeighbors D v) := by
    intro v c hc
    obtain ⟨hcD, hcOut⟩ := lift_dirCycle_from_induce hc
    obtain ⟨u, w, _, _, htri⟩ := h.exists_triangle_of_dom_cycle hcD fun x hx =>
      (Finset.mem_filter.mp (hcOut x hx)).2
    exact hntri v u w htri
  -- Choose for each `u` an induced directed cycle `C u` contained in `inNeighbors D u`.
  have hex_C : ∀ u : Fin n, ∃ c : List (Fin n), IsInducedDirCycle D c ∧ ∀ x ∈ c, D.adj x u :=
    fun u => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (h.hin1 u)
      exact arcDominated_inNeighbors_has_induced_dirCycle h.hdom ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose C hC_ind hC_in using hex_C
  -- Every `C u` has length at least `4` (oriented + triangle-free).
  have hC_ge4 : ∀ u : Fin n, 4 ≤ (C u).length := by
    intro u
    have h3 := oriented_dicycle_length_ge_three h.hori (hC_ind u).1
    by_contra hlt4
    have hlen3 : (C u).length = 3 := by omega
    generalize hCu : C u = l at hlen3
    have hl : BT.IsDirCycle D l := hCu ▸ (hC_ind u).1
    rcases hl with ⟨_, _, hw, hcl⟩
    match l, hlen3 with
    | [a, b, c], _ =>
      simp only [IsDirWalk, List.getLast_cons (List.cons_ne_nil _ _),
        List.getLast_singleton, List.head_cons] at hw hcl
      exact hntri a b c (isTriangle_of_adj hw.1 hw.2.1 hcl)
  -- Define `inA' v u := v ∈ C u`.
  let inA' : Fin n → Fin n → Prop := fun v u => v ∈ C u
  have hinA'_adj : ∀ v u : Fin n, inA' v u → D.adj v u := fun v u hvu => hC_in u v hvu
  -- Every source `u₀` of `D[N⁺(v)]` has `¬ inA' v u₀`.
  have hsource_not_A' : ∀ v u₀ : Fin n, D.adj v u₀ →
      (∀ w : Fin n, D.adj v w → ¬ D.adj w u₀) → ¬ inA' v u₀ := by
    intro v u₀ _ hsrc hvu₀
    obtain ⟨r, hrot, _, hmem⟩ := dicycle_rotate (hC_ind u₀).1 hvu₀
    have hlen2 := dicycle_length_ge_two hrot
    cases r with
    | nil => simp at hlen2
    | cons w rest =>
      have hvw : D.adj v w := hrot.2.2.1.1
      have hwc : w ∈ C u₀ := (hmem w).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      exact hsrc w hvw (hC_in u₀ w hwc)
  -- Consequently, every vertex has at most `4` outgoing arcs in `A'`.
  have houtA'_le4 : ∀ v : Fin n, (Finset.univ.filter fun u => inA' v u).card ≤ 4 := by
    intro v
    have hne : (outNeighbors D v).Nonempty := Finset.card_pos.mp (by rw [show (outNeighbors D v).card = outDeg D v from rfl, h.hout5 v]; omega)
    obtain ⟨u₀, hu₀, hsrc⟩ := exists_source_on (hNout_acyc v) hne
    have hvu₀ : D.adj v u₀ := (Finset.mem_filter.mp hu₀).2
    have hnot : ¬ inA' v u₀ := hsource_not_A' v u₀ hvu₀ fun w hvw =>
      hsrc w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvw⟩)
    have hsub : (Finset.univ.filter fun u => inA' v u) ⊆ (outNeighbors D v).erase u₀ := by
      intro u hu
      have hvu := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hvu),
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hinA'_adj v u hvu⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu₀] at hc
    have h5 : (outNeighbors D v).card = 5 := h.hout5 v
    omega
  -- Handshaking on `inA'` forces `(C u).length = 4` AND `d⁺_{A'}(v) = 4` everywhere (Lemma 8).
  have hA'_sum_eq : ∑ v : Fin n, (Finset.univ.filter fun u => inA' v u).card =
      ∑ u : Fin n, (C u).length := by
    have hcard_in : ∀ u : Fin n, (Finset.univ.filter fun v => inA' v u).card = (C u).length := fun u => by
      have heq : (Finset.univ.filter fun v => inA' v u) = (C u).toFinset := by
        ext v; simp [inA']
      rw [heq, List.toFinset_card_of_nodup (hC_ind u).1.2.1]
    simp_rw [← hcard_in]
    calc ∑ v : Fin n, (Finset.univ.filter fun u => inA' v u).card
        = ∑ v : Fin n, ∑ u : Fin n, if inA' v u then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ u : Fin n, ∑ v : Fin n, if inA' v u then 1 else 0 := Finset.sum_comm
      _ = ∑ u : Fin n, (Finset.univ.filter fun v => inA' v u).card := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
  have hC_len4 : ∀ u : Fin n, (C u).length = 4 := by
    have hle : ∑ u : Fin n, (C u).length ≤ ∑ _u : Fin n, 4 := by
      rw [← hA'_sum_eq]; exact Finset.sum_le_sum fun v _ => houtA'_le4 v
    have hge : ∑ _u : Fin n, 4 ≤ ∑ u : Fin n, (C u).length :=
      Finset.sum_le_sum fun u _ => hC_ge4 u
    intro u
    exact ((Finset.sum_eq_sum_iff_of_le (fun w _ => hC_ge4 w)).mp (le_antisymm hge hle) u (Finset.mem_univ u)).symm
  have houtA'_eq4 : ∀ v : Fin n, (Finset.univ.filter fun u => inA' v u).card = 4 := by
    have heq : ∑ v : Fin n, (Finset.univ.filter fun u => inA' v u).card = ∑ _v : Fin n, 4 := by
      rw [hA'_sum_eq]; exact Finset.sum_congr rfl fun u _ => hC_len4 u
    intro v
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ => houtA'_le4 w)).mp heq v (Finset.mem_univ v)
  -- Lemma 8(iii): If `D.adj x y` and `¬ inA' x y`, then `N⁺(x) ∩ N⁻(y) = ∅`.
  have hno_common_of_not_A' : ∀ x y : Fin n, D.adj x y → ¬ inA' x y →
      ∀ w : Fin n, D.adj x w → ¬ D.adj w y := by
    intro x y hxy hnot
    have hy_mem : y ∈ outNeighbors D x := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
    have hsub : (Finset.univ.filter fun u => inA' x u) ⊆ (outNeighbors D x).erase y := fun u hu => by
      have hxu := (Finset.mem_filter.mp hu).2
      exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hxu),
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hinA'_adj x u hxu⟩⟩
    have heq : (Finset.univ.filter fun u => inA' x u) = (outNeighbors D x).erase y :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem hy_mem, houtA'_eq4 x]
        have h5 : (outNeighbors D x).card = 5 := h.hout5 x; omega)
    obtain ⟨u₀, hu₀, hsrc⟩ := exists_source_on (hNout_acyc x) ⟨y, hy_mem⟩
    have hu₀_not : ¬ inA' x u₀ := hsource_not_A' x u₀ (Finset.mem_filter.mp hu₀).2 fun w hxw =>
      hsrc w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hxw⟩)
    have hu₀_eq_y : u₀ = y := by
      by_contra hne
      have hmem : u₀ ∈ (outNeighbors D x).erase y := Finset.mem_erase.mpr ⟨hne, hu₀⟩
      rw [← heq] at hmem
      exact hu₀_not (Finset.mem_filter.mp hmem).2
    subst hu₀_eq_y
    intro w hxw
    exact hsrc w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hxw⟩)
  -- Unique predecessor on the induced 4-cycle `C u`:
  have hpred_unique : ∀ u a v₁ v₂ : Fin n, inA' a u → inA' v₁ u → inA' v₂ u →
      D.adj v₁ a → D.adj v₂ a → v₁ = v₂ := by
    intro u a v₁ v₂ ha hv₁ hv₂ h1 h2
    obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp ha
    obtain ⟨i₁, hi₁, h1eq⟩ := List.mem_iff_getElem.mp hv₁
    obtain ⟨i₂, hi₂, h2eq⟩ := List.mem_iff_getElem.mp hv₂
    have hs1 := (hC_ind u).2 i₁ ia hi₁ hia (h1eq.symm ▸ haeq.symm ▸ h1)
    have hs2 := (hC_ind u).2 i₂ ia hi₂ hia (h2eq.symm ▸ haeq.symm ▸ h2)
    have hlen := hC_len4 u
    rw [hlen] at hs1 hs2 hi₁ hi₂
    have hi_eq : i₁ = i₂ := by omega
    rw [← h1eq, ← h2eq]
    congr 1
  -- Lemma 9(i): Every 4-cycle `c₀ → c₁ → c₂ → c₃ → c₀` has at least `3` vertices outside it
  -- sending `3` arcs into it.
  have hfour_three_3doms : ∀ c₀ c₁ c₂ c₃ : Fin n, IsFourCycle D c₀ c₁ c₂ c₃ →
      3 ≤ (Finset.univ.filter fun v : Fin n =>
        v ∉ ({c₀, c₁, c₂, c₃} : Finset (Fin n)) ∧
        (({c₀, c₁, c₂, c₃} : Finset (Fin n)).filter fun w => D.adj v w).card = 3).card := by
    intro c₀ c₁ c₂ c₃ h4
    let F4 : Finset (Fin n) := {c₀, c₁, c₂, c₃}
    have hF4card : F4.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h4.1, h4.2.1, h4.2.2.1]),
          Finset.card_insert_of_notMem (by simp [h4.2.2.2.1, h4.2.2.2.2.1]),
          Finset.card_pair h4.2.2.2.2.2.1]
    -- No vertex can dominate all 4 vertices of `F4` (by Lemma 7).
    have hle3_F4 : ∀ v : Fin n, (F4.filter fun w => D.adj v w).card ≤ 3 := by
      intro v
      by_contra hgt3
      have hge4 : 4 ≤ (F4.filter fun w => D.adj v w).card := by omega
      have heq : F4.filter (fun w => D.adj v w) = F4 :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hF4card]; exact hge4)
      have hall : ∀ w ∈ [c₀, c₁, c₂, c₃], D.adj v w := fun w hw => by
        have hwF4 : w ∈ F4 := by simp [F4] at hw ⊢; exact hw
        rw [← heq] at hwF4; exact (Finset.mem_filter.mp hwF4).2
      obtain ⟨a, b, _, _, htri⟩ := h.exists_triangle_of_dom_cycle h4.isDirCycle hall
      exact hntri v a b htri
    by_contra hlt3
    change ¬ 3 ≤ (Finset.univ.filter fun v : Fin n =>
        v ∉ F4 ∧ (F4.filter fun w => D.adj v w).card = 3).card at hlt3
    have hle2 : (Finset.univ.filter fun v : Fin n =>
        v ∉ F4 ∧ (F4.filter fun w => D.adj v w).card = 3).card ≤ 2 := by omega
    let S : Finset (Fin n) := Finset.univ \ F4
    have hScard : S.card = n - 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hF4card]
    have hn11 := h.card_ge_eleven
    have hSne : Nonempty {v : Fin n // v ∈ S} := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨v, hv⟩⟩
    have hsplit : ∀ u : {v : Fin n // v ∈ S},
        outDeg D u.1 = outDeg (D.induce S) u + (F4.filter fun w => D.adj u.1 w).card := by
      intro u
      have h1 : outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
        refine Finset.card_bij (fun w _ => w.1)
          (fun w hw => Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq) fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
        exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
      rw [h1]
      have hdisj : Disjoint (S.filter fun w => D.adj u.1 w) (F4.filter fun w => D.adj u.1 w) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
      rw [← Finset.card_union_of_disjoint hdisj]
      unfold outDeg; congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S, Finset.mem_sdiff]
      tauto
    have houtS_ge2 : ∀ u : {v : Fin n // v ∈ S}, 2 ≤ outDeg (D.induce S) u := fun u => by
      have hs := hsplit u; have h5 := h.hout5 u.1; have h3 := hle3_F4 u.1; omega
    have hexcS : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤ 2 := by
      have hle : (Finset.univ.filter fun u : {v : Fin n // v ∈ S} => outDeg (D.induce S) u = 2).card ≤
          (Finset.univ.filter fun v : Fin n => v ∉ F4 ∧ (F4.filter fun w => D.adj v w).card = 3).card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_) (fun _ _ _ _ heq => Subtype.ext heq)
        have h2 := (Finset.mem_filter.mp hu).2
        have hs := hsplit u; have h5 := h.hout5 u.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp u.2).2, by omega⟩
      exact hle.trans hle2
    obtain ⟨K, hK, hKdisj⟩ := bermond_thomassen_k2_two_exceptions (D.induce S) houtS_ge2 hexcS
    obtain ⟨hk1, hk1S⟩ := lift_dirCycle_from_induce (hK 0)
    obtain ⟨hk2, hk2S⟩ := lift_dirCycle_from_induce (hK 1)
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple h4.isDirCycle hk1 hk2 ?_ ?_ ?_)
    · intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (hk1S v hv2)).2 (by simp [F4] at hv1 ⊢; exact hv1)
    · intro v hv1 hv2
      exact (Finset.mem_sdiff.mp (hk2S v hv2)).2 (by simp [F4] at hv1 ⊢; exact hv1)
    · intro v hv1 hv2
      rcases List.mem_map.mp hv1 with ⟨x₁, hx₁, rfl⟩
      rcases List.mem_map.mp hv2 with ⟨x₂, hx₂, heq⟩
      exact hKdisj 0 1 (by decide) x₁ hx₁ (Subtype.ext heq ▸ hx₂)
  -- Lemma 9(ii): Every 4-cycle has at least one arc NOT in `A'`.
  have hfour_not_all_A' : ∀ c₀ c₁ c₂ c₃ : Fin n, IsFourCycle D c₀ c₁ c₂ c₃ →
      ¬ (inA' c₀ c₁ ∧ inA' c₁ c₂ ∧ inA' c₂ c₃ ∧ inA' c₃ c₀) := by
    intro c₀ c₁ c₂ c₃ h4 ⟨h01, h12, h23, h30⟩
    let F4 : Finset (Fin n) := {c₀, c₁, c₂, c₃}
    let T3 : Finset (Fin n) := Finset.univ.filter fun v : Fin n =>
      v ∉ F4 ∧ (F4.filter fun w => D.adj v w).card = 3
    have hT3_ge3 : 3 ≤ T3.card := hfour_three_3doms c₀ c₁ c₂ c₃ h4
    let vert : Fin 4 → Fin n := ![c₀, c₁, c₂, c₃]
    have hver_adj : ∀ k : Fin 4, inA' (vert k) (vert (k + 1)) := by
      intro k; fin_cases k
      · exact h01
      · exact h12
      · exact h23
      · exact h30
    -- For each `v ∈ T3`, there are 2 distinct indices `k₁, k₂ : Fin 4` such that
    -- `v → vert k`, `v → vert (k + 1)`, and `inA' v (vert (k + 1))`!
    -- Specifically, `v` misses exactly one `m : Fin 4`, so `v` points to `m+1, m+2, m+3`,
    -- giving `inA' v (vert (m+2))` (via `m+1 → m+2`) and `inA' v (vert (m+3))` (via `m+2 → m+3`)!
    let claims : Fin n → Finset (Fin 4) := fun v =>
      Finset.univ.filter fun k : Fin 4 => D.adj v (vert k) ∧ inA' v (vert (k + 1))
    -- Any `k : Fin 4` belongs to `claims v` for AT MOST ONE `v ∈ T3` (by `hpred_unique`).
    have hclaims_disj : ∀ v₁ ∈ T3, ∀ v₂ ∈ T3, v₁ ≠ v₂ → Disjoint (claims v₁) (claims v₂) := by
      intro v₁ _ v₂ _ hne
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      exact hne (hpred_unique (vert (k + 1)) (vert k) v₁ v₂ (hver_adj k) h1.2 h2.2 h1.1 h2.1)
    -- Every `v ∈ T3` has `(claims v).card ≥ 2`!
    have hclaims_ge2 : ∀ v ∈ T3, 2 ≤ (claims v).card := by
      intro v hv
      have hcard3 : (F4.filter fun w => D.adj v w).card = 3 := (Finset.mem_filter.mp hv).2.2
      have hF4card : F4.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h4.1, h4.2.1, h4.2.2.1]),
            Finset.card_insert_of_notMem (by simp [h4.2.2.2.1, h4.2.2.2.2.1]),
            Finset.card_pair h4.2.2.2.2.2.1]
      -- Find the unique vertex `m : Fin 4` of `F4` with `¬ D.adj v (vert m)`.
      have hex_miss : ∃ m : Fin 4, ¬ D.adj v (vert m) := by
        by_contra hall
        push Not at hall
        have heq : F4.filter (fun w => D.adj v w) = F4 := by
          ext w; simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hw; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact hall 0
          · exact hall 1
          · exact hall 2
          · exact hall 3
        rw [heq, hF4card] at hcard3; omega
      obtain ⟨m, hm⟩ := hex_miss
      -- All 3 other indices `k ≠ m` satisfy `D.adj v (vert k)`!
      have hother : ∀ k : Fin 4, k ≠ m → D.adj v (vert k) := by
        intro k hkm
        by_contra hnot
        have hvert_inj : Function.Injective vert := by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp [vert] at hab ⊢
          all_goals first | exact absurd hab h4.1 | exact absurd hab h4.2.1 | exact absurd hab h4.2.2.1 |
            exact absurd hab h4.2.2.2.1 | exact absurd hab h4.2.2.2.2.1 | exact absurd hab h4.2.2.2.2.2.1 |
            exact absurd hab.symm h4.1 | exact absurd hab.symm h4.2.1 | exact absurd hab.symm h4.2.2.1 |
            exact absurd hab.symm h4.2.2.2.1 | exact absurd hab.symm h4.2.2.2.2.1 | exact absurd hab.symm h4.2.2.2.2.2.1
        have hsub : (F4.filter fun w => D.adj v w) ⊆ (F4.erase (vert m)).erase (vert k) := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwF, hvw⟩
          exact Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hvw),
            Finset.mem_erase.mpr ⟨fun heq => hm (heq ▸ hvw), hwF⟩⟩
        have hmF : vert m ∈ F4 := by fin_cases m <;> simp [vert, F4]
        have hkF : vert k ∈ F4 := by fin_cases k <;> simp [vert, F4]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun heq => hkm (hvert_inj heq), hkF⟩),
            Finset.card_erase_of_mem hmF, hF4card, hcard3] at hc
        omega
      -- Both `m + 1` and `m + 2` belong to `claims v`!
      have h1_mem : m + 1 ∈ claims v := by
        have hne1 : m + 1 ≠ m := by fin_cases m <;> decide
        have hne2 : m + 2 ≠ m := by fin_cases m <;> decide
        have ha1 : D.adj v (vert (m + 1)) := hother (m + 1) hne1
        have ha2 : D.adj v (vert (m + 2)) := hother (m + 2) hne2
        have hstep : D.adj (vert (m + 1)) (vert (m + 1 + 1)) := hinA'_adj _ _ (hver_adj (m + 1))
        have hA2 : inA' v (vert (m + 1 + 1)) := by
          by_contra hnot
          have h2eq : m + 1 + 1 = m + 2 := by fin_cases m <;> decide
          exact hno_common_of_not_A' v (vert (m + 1 + 1)) (h2eq ▸ ha2) hnot (vert (m + 1)) ha1 hstep
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1, hA2⟩
      have h2_mem : m + 2 ∈ claims v := by
        have hne2 : m + 2 ≠ m := by fin_cases m <;> decide
        have hne3 : m + 3 ≠ m := by fin_cases m <;> decide
        have ha2 : D.adj v (vert (m + 2)) := hother (m + 2) hne2
        have ha3 : D.adj v (vert (m + 3)) := hother (m + 3) hne3
        have hstep : D.adj (vert (m + 2)) (vert (m + 2 + 1)) := hinA'_adj _ _ (hver_adj (m + 2))
        have hA3 : inA' v (vert (m + 2 + 1)) := by
          by_contra hnot
          have h3eq : m + 2 + 1 = m + 3 := by fin_cases m <;> decide
          exact hno_common_of_not_A' v (vert (m + 2 + 1)) (h3eq ▸ ha3) hnot (vert (m + 2)) ha2 hstep
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, hA3⟩
      have hne12 : m + 1 ≠ m + 2 := by fin_cases m <;> decide
      have hsub : ({m + 1, m + 2} : Finset (Fin 4)) ⊆ claims v := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl; exact h1_mem; exact h2_mem
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne12] at hc; exact hc
    -- Sum `|claims v| ≥ 2` over `v ∈ T3` (`|T3| ≥ 3`) vs `|Fin 4| = 4`: `6 ≤ 4`, contradiction!
    have hsum_le : (T3.biUnion claims).card ≤ 4 := by
      calc (T3.biUnion claims).card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
        _ = 4 := by simp
    rw [Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne => hclaims_disj v₁ hv₁ v₂ hv₂ hne)] at hsum_le
    have hsum_ge : 2 * T3.card ≤ ∑ v ∈ T3, (claims v).card := by
      calc 2 * T3.card = ∑ _v ∈ T3, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ T3, (claims v).card := Finset.sum_le_sum fun v hv => hclaims_ge2 v hv
    omega
  -- Property (C): Any 4-cycle `[x, y, z, t]` with `¬ inA' x y` produces a 4-cycle `[t, b, y, z]`
  -- with `inA' t b` and `inA' b y` (strictly increasing the count of `A'`-arcs!).
  have hstep_C : ∀ x y z t : Fin n, IsFourCycle D x y z t → ¬ inA' x y →
      ∃ b : Fin n, IsFourCycle D t b y z ∧ inA' t b ∧ inA' b y := by
    intro x y z t h4 hnot_xy
    -- `C y` is disjoint from `{x, y, z, t}`.
    have hCy_disj : ∀ w ∈ C y, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ w ≠ t := by
      intro w hw
      have hwy : D.adj w y := hC_in y w hw
      refine ⟨fun heq => hnot_xy (heq ▸ hw), fun heq => D.loopless y (heq ▸ hwy),
        fun heq => h.hori y z h4.2.2.2.2.2.2.2.1 (heq ▸ hwy),
        fun heq => hntri y z t (isTriangle_of_adj h4.2.2.2.2.2.2.2.1 h4.2.2.2.2.2.2.2.2.1 (heq ▸ hwy))⟩
    -- Find an arc `a → b` on `C y` with `¬ inA' a b` (by Lemma 9(ii)).
    obtain ⟨u₀, u₁, u₂, u₃, hCy_eq, hCy4⟩ := isFourCycle_of_dirCycle_len4 (hC_ind y).1 (hC_len4 y)
    have hex_ab : ∃ a b c d : Fin n, IsFourCycle D a b c d ∧ ¬ inA' a b ∧
        ∀ w, w ∈ C y ↔ w = a ∨ w = b ∨ w = c ∨ w = d := by
      have hnot_all := hfour_not_all_A' u₀ u₁ u₂ u₃ hCy4
      have hmem0 : ∀ w, w ∈ C y ↔ w = u₀ ∨ w = u₁ ∨ w = u₂ ∨ w = u₃ := by rw [hCy_eq]; simp
      by_cases h01 : inA' u₀ u₁
      · by_cases h12 : inA' u₁ u₂
        · by_cases h23 : inA' u₂ u₃
          · have h30 : ¬ inA' u₃ u₀ := fun h30 => hnot_all ⟨h01, h12, h23, h30⟩
            exact ⟨u₃, u₀, u₁, u₂, hCy4.rot1.rot1.rot1, h30, fun w => by rw [hmem0]; tauto⟩
          · exact ⟨u₂, u₃, u₀, u₁, hCy4.rot1.rot1, h23, fun w => by rw [hmem0]; tauto⟩
        · exact ⟨u₁, u₂, u₃, u₀, hCy4.rot1, h12, fun w => by rw [hmem0]; tauto⟩
      · exact ⟨u₀, u₁, u₂, u₃, hCy4, h01, hmem0⟩
    obtain ⟨a, b, c, d, habcd, hnot_ab, hCy_mem⟩ := hex_ab
    -- `C b` is disjoint from `C y`!
    have hCb_disj_Cy : ∀ w, w ∈ C b → w ∉ C y := by
      intro w hwb hwy
      have hwb_adj : D.adj w b := hC_in b w hwb
      rcases (hCy_mem w).mp hwy with hw_eq | hw_eq | hw_eq | hw_eq
      · exact hnot_ab (hw_eq ▸ hwb)
      · exact D.loopless b (hw_eq ▸ hwb_adj)
      · exact h.hori b c habcd.2.2.2.2.2.2.2.1 (hw_eq ▸ hwb_adj)
      · exact hntri b c d (isTriangle_of_adj habcd.2.2.2.2.2.2.2.1 habcd.2.2.2.2.2.2.2.2.1 (hw_eq ▸ hwb_adj))
    -- Therefore `C b` must intersect `[x, y, z, t]` (otherwise `C y`, `C b`, `[x, y, z, t]` are 3 disjoint cycles).
    have hCb_hits : ∃ w ∈ [x, y, z, t], w ∈ C b := by
      by_contra hno
      push Not at hno
      refine h.hno3 (hasKDisjointDirCycles_three_of_triple h4.isDirCycle (hC_ind y).1 (hC_ind b).1 ?_ ?_ ?_)
      · intro w hw1 hw2
        have hd := hCy_disj w hw2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
        rcases hw1 with rfl | rfl | rfl | rfl
        · exact hd.1 rfl
        · exact hd.2.1 rfl
        · exact hd.2.2.1 rfl
        · exact hd.2.2.2 rfl
      · intro w hw1 hw2; exact hno w hw1 hw2
      · intro w hw1 hw2; exact hCb_disj_Cy w hw2 hw1
    -- Check which vertex of `[x, y, z, t]` lies in `C b`: it MUST be `t`!
    have hb_Cy : b ∈ C y := (hCy_mem b).mpr (Or.inr (Or.inl rfl))
    have hby : D.adj b y := hC_in y b hb_Cy
    have ht_Cb : t ∈ C b := by
      obtain ⟨w, hw4, hwCb⟩ := hCb_hits
      have hwb : D.adj w b := hC_in b w hwCb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw4
      rcases hw4 with hw_eq | hw_eq | hw_eq | hw_eq
      · exact False.elim (hno_common_of_not_A' x y h4.2.2.2.2.2.2.1 hnot_xy b (hw_eq ▸ hwb) hby)
      · exact False.elim (h.hori b y hby (hw_eq ▸ hwb))
      · exact False.elim (hntri b y z (isTriangle_of_adj hby h4.2.2.2.2.2.2.2.1 (hw_eq ▸ hwb)))
      · exact hw_eq ▸ hwCb
    have hb_ne := hCy_disj b hb_Cy
    refine ⟨b, ?_, ht_Cb, hb_Cy⟩
    exact ⟨hb_ne.2.2.2.symm, h4.2.2.2.2.1.symm, h4.2.2.2.2.2.1.symm,
      hb_ne.2.1, hb_ne.2.2.1, h4.2.2.2.1,
      hC_in b t ht_Cb, hby, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1⟩
  -- Count `A'`-arcs of a 4-cycle and finish by strong induction on `4 - aCount`!
  let aCount : Fin n → Fin n → Fin n → Fin n → ℕ := fun x y z t =>
    (if inA' x y then 1 else 0) + (if inA' y z then 1 else 0) +
    (if inA' z t then 1 else 0) + (if inA' t x then 1 else 0)
  have hkill : ∀ k : ℕ, ∀ x y z t : Fin n, IsFourCycle D x y z t → 4 - aCount x y z t = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y z t h4 hk
      have hnot_all := hfour_not_all_A' x y z t h4
      -- Rotate so the first arc is NOT in `A'`.
      have hrot_not : ∃ x' y' z' t' : Fin n, IsFourCycle D x' y' z' t' ∧ ¬ inA' x' y' ∧
          aCount x' y' z' t' = aCount x y z t := by
        by_cases h1 : inA' x y
        · by_cases h2 : inA' y z
          · by_cases h3 : inA' z t
            · have h4' : ¬ inA' t x := fun ht => hnot_all ⟨h1, h2, h3, ht⟩
              exact ⟨t, x, y, z, h4.rot1.rot1.rot1, h4', by dsimp only [aCount]; omega⟩
            · exact ⟨z, t, x, y, h4.rot1.rot1, h3, by dsimp only [aCount]; omega⟩
          · exact ⟨y, z, t, x, h4.rot1, h2, by dsimp only [aCount]; omega⟩
        · exact ⟨x, y, z, t, h4, h1, rfl⟩
      obtain ⟨x', y', z', t', h4', hnot', hcnt_eq⟩ := hrot_not
      obtain ⟨b, h4b, htb, hby⟩ := hstep_C x' y' z' t' h4' hnot'
      have hgt : aCount x y z t < aCount t' b y' z' := by
        rw [← hcnt_eq]
        dsimp only [aCount]
        simp only [hnot', htb, hby, ↓reduceIte]
        split_ifs <;> omega
      have hle4 : aCount x y z t ≤ 3 := by
        rw [← hcnt_eq]; dsimp only [aCount]; simp only [hnot', ↓reduceIte]; split_ifs <;> omega
      exact ih (4 - aCount t' b y' z') (by omega) t' b y' z' h4b rfl
  -- Apply `hkill` to `C ⟨0, h.hn⟩`!
  obtain ⟨a, b, c, d, _, h4⟩ := isFourCycle_of_dirCycle_len4 (hC_ind ⟨0, h.hn⟩).1 (hC_len4 ⟨0, h.hn⟩)
  exact hkill (4 - aCount a b c d) a b c d h4 rfl

end TriangleFree

/-! ## Section 5a: Triangle Case — Lemma 10, Lemma 11, & Common-Vertex Elimination -/

section TriangleCasePart1

/-- A 2-chain of triangles at `x`: `[x, y₁, z₁]` and `[x, y₂, z₂]` share only `x`,
with `z₂` dominating `[x, y₁, z₁]`. -/
def TriChain2 {V : Type*} (D : Digraph V) (x y₁ z₁ y₂ z₂ : V) : Prop :=
  IsTriangle D x y₁ z₁ ∧ IsTriangle D x y₂ z₂ ∧
  y₁ ≠ y₂ ∧ y₁ ≠ z₂ ∧ z₁ ≠ y₂ ∧ z₁ ≠ z₂ ∧
  D.adj z₂ x ∧ D.adj z₂ y₁ ∧ D.adj z₂ z₁

/-- A 3-chain of triangles at `x`: three triangles `[x, yᵢ, zᵢ]` sharing only `x`,
with `z₂` dominating `T₁` and `z₃` dominating `T₂`. -/
def TriChain3 {V : Type*} (D : Digraph V) (x y₁ z₁ y₂ z₂ y₃ z₃ : V) : Prop :=
  TriChain2 D x y₁ z₁ y₂ z₂ ∧ IsTriangle D x y₃ z₃ ∧
  y₃ ≠ y₁ ∧ y₃ ≠ z₁ ∧ y₃ ≠ y₂ ∧ y₃ ≠ z₂ ∧
  z₃ ≠ y₁ ∧ z₃ ≠ z₁ ∧ z₃ ≠ y₂ ∧ z₃ ≠ z₂ ∧
  D.adj z₃ x ∧ D.adj z₃ y₂ ∧ D.adj z₃ z₂

/-- A 4-chain of triangles at `x`: four triangles `[x, yᵢ, zᵢ]` sharing only `x`,
with `zᵢ` dominating `T_{i-1}` for `i = 2, 3, 4`. -/
def TriChain4 {V : Type*} [DecidableEq V] (D : Digraph V) (x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄ : V) : Prop :=
  TriChain3 D x y₁ z₁ y₂ z₂ y₃ z₃ ∧ IsTriangle D x y₄ z₄ ∧
  y₄ ∉ ({y₁, z₁, y₂, z₂, y₃, z₃} : Finset V) ∧
  z₄ ∉ ({y₁, z₁, y₂, z₂, y₃, z₃} : Finset V) ∧
  D.adj z₄ x ∧ D.adj z₄ y₃ ∧ D.adj z₄ z₃

/-- Existence of two vertex-disjoint directed triangles in `D`. -/
def HasTwoDisjointTriangles {V : Type*} [DecidableEq V] (D : Digraph V) : Prop :=
  ∃ a₁ b₁ c₁ a₂ b₂ c₂ : V,
    IsTriangle D a₁ b₁ c₁ ∧ IsTriangle D a₂ b₂ c₂ ∧
    Disjoint ({a₁, b₁, c₁} : Finset V) {a₂, b₂, c₂}

/-- Helper: extract 3 distinct dominators of a triangle in `MinCE`. -/
lemma MinCE.exists_three_doms {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {a b c : Fin n} (htri : IsTriangle D a b c) :
    ∃ z₁ z₂ z₃ : Fin n, z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      (z₁ ≠ a ∧ z₁ ≠ b ∧ z₁ ≠ c ∧ D.adj z₁ a ∧ D.adj z₁ b ∧ D.adj z₁ c) ∧
      (z₂ ≠ a ∧ z₂ ≠ b ∧ z₂ ≠ c ∧ D.adj z₂ a ∧ D.adj z₂ b ∧ D.adj z₂ c) ∧
      (z₃ ≠ a ∧ z₃ ≠ b ∧ z₃ ≠ c ∧ D.adj z₃ a ∧ D.adj z₃ b ∧ D.adj z₃ c) := by
  let S := Finset.univ.filter fun z : Fin n =>
    z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ D.adj z a ∧ D.adj z b ∧ D.adj z c
  have h3 : 3 ≤ S.card := h.three_dominators_of_triangle htri
  obtain ⟨z₁, hz₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨z₂, hz₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hz₁]; omega : 0 < (S.erase z₁).card)
  have hz₂_ne : z₂ ≠ z₁ := (Finset.mem_erase.mp hz₂).1
  have hz₂_S : z₂ ∈ S := (Finset.mem_erase.mp hz₂).2
  obtain ⟨z₃, hz₃⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hz₂, Finset.card_erase_of_mem hz₁]; omega : 0 < ((S.erase z₁).erase z₂).card)
  have hz₃_ne₂ : z₃ ≠ z₂ := (Finset.mem_erase.mp hz₃).1
  have hz₃_ne₁ : z₃ ≠ z₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₃).2).1
  have hz₃_S : z₃ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz₃).2).2
  exact ⟨z₁, z₂, z₃, hz₂_ne.symm, hz₃_ne₁.symm, hz₃_ne₂.symm,
    (Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂_S).2, (Finset.mem_filter.mp hz₃_S).2⟩

/-- Helper: Lemma 6(iv) specialized to a triangle `[a, b, c]`. -/
lemma MinCE.exists_tri_of_dom_tri {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {a b c z : Fin n} (htri : IsTriangle D a b c)
    (hza : D.adj z a) (hzb : D.adj z b) (hzc : D.adj z c) :
    ∃ u w : Fin n, (u = a ∨ u = b ∨ u = c) ∧ w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ IsTriangle D z u w := by
  obtain ⟨u, w, hu, hw, htu⟩ := h.exists_triangle_of_dom_cycle htri.isDirCycle fun v hv => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl; exact hza; exact hzb; exact hzc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hw
  push Not at hw
  exact ⟨u, w, hu, hw.1, hw.2.1, hw.2.2, htu⟩

private lemma lemma10_no_chain4 {n : ℕ} {D : Digraph (Fin n)}
    (hhit : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ∃ v : Fin n, (v = a₁ ∨ v = b₁ ∨ v = c₁) ∧ (v = a₂ ∨ v = b₂ ∨ v = c₂))
    (hno_common : ∀ x : Fin n, ∃ a b c : Fin n, IsTriangle D a b c ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c)
    {x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄ : Fin n}
    (hc4 : TriChain4 D x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄) : False := by
  obtain ⟨a, b, c, hT, hxa, hxb, hxc⟩ := hno_common x
  rcases hc4 with ⟨⟨⟨hT1, hT2, h12y, h12yz, h12zy, h12z, _, _, _⟩, hT3,
    hy3_1, hy3_2, hy3_3, hy3_4, hz3_1, hz3_2, hz3_3, hz3_4, _, _, _⟩,
    hT4, hy4_not, hz4_not, _, _, _⟩
  obtain ⟨v₁, hv1T, hv1_1⟩ := hhit a b c x y₁ z₁ hT hT1
  obtain ⟨v₂, hv2T, hv2_2⟩ := hhit a b c x y₂ z₂ hT hT2
  obtain ⟨v₃, hv3T, hv3_3⟩ := hhit a b c x y₃ z₃ hT hT3
  obtain ⟨v₄, hv4T, hv4_4⟩ := hhit a b c x y₄ z₄ hT hT4
  have hv_ne_x : ∀ v : Fin n, (v = a ∨ v = b ∨ v = c) → v ≠ x := fun v hv hvx => by
    subst hvx; rcases hv with h1 | h1 | h1; exact hxa h1; exact hxb h1; exact hxc h1
  have hv1' : v₁ = y₁ ∨ v₁ = z₁ := by
    rcases hv1_1 with h1 | h1 | h1; exact (hv_ne_x v₁ hv1T h1).elim; exact Or.inl h1; exact Or.inr h1
  have hv2' : v₂ = y₂ ∨ v₂ = z₂ := by
    rcases hv2_2 with h1 | h1 | h1; exact (hv_ne_x v₂ hv2T h1).elim; exact Or.inl h1; exact Or.inr h1
  have hv3' : v₃ = y₃ ∨ v₃ = z₃ := by
    rcases hv3_3 with h1 | h1 | h1; exact (hv_ne_x v₃ hv3T h1).elim; exact Or.inl h1; exact Or.inr h1
  have hv4' : v₄ = y₄ ∨ v₄ = z₄ := by
    rcases hv4_4 with h1 | h1 | h1; exact (hv_ne_x v₄ hv4T h1).elim; exact Or.inl h1; exact Or.inr h1
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy4_not hz4_not
  have h12 : v₁ ≠ v₂ := by
    rcases hv1' with h1 | h1 <;> rcases hv2' with h2 | h2 <;> rw [h1, h2] <;> assumption
  have h13 : v₁ ≠ v₃ := by
    rcases hv1' with h1 | h1 <;> rcases hv3' with h3 | h3 <;> rw [h1, h3]
    · exact hy3_1.symm
    · exact hz3_1.symm
    · exact hy3_2.symm
    · exact hz3_2.symm
  have h14 : v₁ ≠ v₄ := by
    rcases hv1' with h1 | h1 <;> rcases hv4' with h4 | h4 <;> rw [h1, h4]
    · exact Ne.symm hy4_not.1
    · exact Ne.symm hz4_not.1
    · exact Ne.symm hy4_not.2.1
    · exact Ne.symm hz4_not.2.1
  have h23 : v₂ ≠ v₃ := by
    rcases hv2' with h2 | h2 <;> rcases hv3' with h3 | h3 <;> rw [h2, h3]
    · exact hy3_3.symm
    · exact hz3_3.symm
    · exact hy3_4.symm
    · exact hz3_4.symm
  have h24 : v₂ ≠ v₄ := by
    rcases hv2' with h2 | h2 <;> rcases hv4' with h4 | h4 <;> rw [h2, h4]
    · exact Ne.symm hy4_not.2.2.1
    · exact Ne.symm hz4_not.2.2.1
    · exact Ne.symm hy4_not.2.2.2.1
    · exact Ne.symm hz4_not.2.2.2.1
  have h34 : v₃ ≠ v₄ := by
    rcases hv3' with h3 | h3 <;> rcases hv4' with h4 | h4 <;> rw [h3, h4]
    · exact Ne.symm hy4_not.2.2.2.2.1
    · exact Ne.symm hz4_not.2.2.2.2.1
    · exact Ne.symm hy4_not.2.2.2.2.2
    · exact Ne.symm hz4_not.2.2.2.2.2
  have hsub : ({v₁, v₂, v₃, v₄} : Finset (Fin n)) ⊆ {a, b, c} := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with hv | hv | hv | hv <;> rw [hv]
    · exact hv1T
    · exact hv2T
    · exact hv3T
    · exact hv4T
  have hcard4 : ({v₁, v₂, v₃, v₄} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hcard3 : ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hle := Finset.card_le_card hsub
  omega

private lemma lemma10_chain3_step {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (hhit : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ∃ v : Fin n, (v = a₁ ∨ v = b₁ ∨ v = c₁) ∧ (v = a₂ ∨ v = b₂ ∨ v = c₂))
    (hno4 : ∀ x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄ : Fin n, ¬ TriChain4 D x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄)
    {x y₁ z₁ y₂ z₂ y₃ z₃ a b c : Fin n}
    (hc3 : TriChain3 D x y₁ z₁ y₂ z₂ y₃ z₃) (hT : IsTriangle D a b c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    ∃ z₄ : Fin n, (y₁ = a ∨ y₁ = b ∨ y₁ = c) ∧ TriChain3 D x y₂ z₂ y₃ z₃ y₁ z₄ := by
  rcases hc3 with ⟨⟨hT1, hT2, h12y, h12yz, h12zy, h12z, hz2x, hz2y1, hz2z1⟩,
    hT3, hy3_1, hy3_2, hy3_3, hy3_4, hz3_1, hz3_2, hz3_3, hz3_4, hz3x, hz3y2, hz3z2⟩
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23, hdp1, hdp2, hdp3⟩ := h.exists_three_doms hT3
  have hex_z4 : ∃ z₄ : Fin n, z₄ ≠ x ∧ z₄ ≠ y₃ ∧ z₄ ≠ z₃ ∧ z₄ ≠ y₁ ∧ z₄ ≠ z₁ ∧
      D.adj z₄ x ∧ D.adj z₄ y₃ ∧ D.adj z₄ z₃ := by
    by_cases h1 : d₁ ≠ y₁ ∧ d₁ ≠ z₁
    · exact ⟨d₁, hdp1.1, hdp1.2.1, hdp1.2.2.1, h1.1, h1.2, hdp1.2.2.2.1, hdp1.2.2.2.2.1, hdp1.2.2.2.2.2⟩
    · by_cases h2 : d₂ ≠ y₁ ∧ d₂ ≠ z₁
      · exact ⟨d₂, hdp2.1, hdp2.2.1, hdp2.2.2.1, h2.1, h2.2, hdp2.2.2.2.1, hdp2.2.2.2.2.1, hdp2.2.2.2.2.2⟩
      · by_cases h3 : d₃ ≠ y₁ ∧ d₃ ≠ z₁
        · exact ⟨d₃, hdp3.1, hdp3.2.1, hdp3.2.2.1, h3.1, h3.2, hdp3.2.2.2.1, hdp3.2.2.2.2.1, hdp3.2.2.2.2.2⟩
        · exfalso
          push Not at h1 h2 h3
          have hsub : ({d₁, d₂, d₃} : Finset (Fin n)) ⊆ {y₁, z₁} := by
            intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
            rcases hv with hv | hv | hv <;> rw [hv]
            · by_cases hq : d₁ = y₁; exact Or.inl hq; exact Or.inr (h1 hq)
            · by_cases hq : d₂ = y₁; exact Or.inl hq; exact Or.inr (h2 hq)
            · by_cases hq : d₃ = y₁; exact Or.inl hq; exact Or.inr (h3 hq)
          have hc3' : ({d₁, d₂, d₃} : Finset (Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hd12, hd13]), Finset.card_pair hd23]
          have hc2' : ({y₁, z₁} : Finset (Fin n)).card ≤ 2 :=
            (Finset.card_insert_le _ _).trans (by simp)
          have hle := Finset.card_le_card hsub; omega
  obtain ⟨z₄, hz4x, hz4y3, hz4z3, hz4y1, hz4z1, hdz4x, hdz4y3, hdz4z3⟩ := hex_z4
  have hz4y2 : z₄ ≠ y₂ := fun heq => h.hori z₃ y₂ hz3y2 (heq ▸ hdz4z3)
  have hz4z2 : z₄ ≠ z₂ := fun heq => h.hori z₃ z₂ hz3z2 (heq ▸ hdz4z3)
  obtain ⟨u, w, hu3, hwx, hwy3, hwz3, hT4⟩ := h.exists_tri_of_dom_tri hT3 hdz4x hdz4y3 hdz4z3
  have hu_eq_x : u = x := by
    rcases hu3 with hu | hu | hu
    · exact hu
    · exfalso
      have hT4' : IsTriangle D z₄ y₃ w := hu ▸ hT4
      obtain ⟨v₁, hv1_4, hv1_1⟩ := hhit z₄ y₃ w x y₁ z₁ hT4' hT1
      obtain ⟨v₂, hv2_4, hv2_2⟩ := hhit z₄ y₃ w x y₂ z₂ hT4' hT2
      have hw_in1 : w = x ∨ w = y₁ ∨ w = z₁ := by
        rcases hv1_4 with hv | hv | hv <;> rw [hv] at hv1_1
        · rcases hv1_1 with h1 | h1 | h1
          · exact (hz4x h1).elim
          · exact (hz4y1 h1).elim
          · exact (hz4z1 h1).elim
        · rcases hv1_1 with h1 | h1 | h1
          · exact (hT3.1.symm h1).elim
          · exact (hy3_1 h1).elim
          · exact (hy3_2 h1).elim
        · exact hv1_1
      have hw_in2 : w = x ∨ w = y₂ ∨ w = z₂ := by
        rcases hv2_4 with hv | hv | hv <;> rw [hv] at hv2_2
        · rcases hv2_2 with h1 | h1 | h1
          · exact (hz4x h1).elim
          · exact (hz4y2 h1).elim
          · exact (hz4z2 h1).elim
        · rcases hv2_2 with h1 | h1 | h1
          · exact (hT3.1.symm h1).elim
          · exact (hy3_3 h1).elim
          · exact (hy3_4 h1).elim
        · exact hv2_2
      rcases hw_in1 with h1 | h1 | h1
      · exact hwx h1
      · rw [h1] at hw_in2
        rcases hw_in2 with h2 | h2 | h2
        · exact hT1.1.symm h2
        · exact h12y h2
        · exact h12yz h2
      · rw [h1] at hw_in2
        rcases hw_in2 with h2 | h2 | h2
        · exact hT1.2.2.1 h2
        · exact h12zy h2
        · exact h12z h2
    · exfalso
      have hT4' : IsTriangle D z₄ z₃ w := hu ▸ hT4
      obtain ⟨v₁, hv1_4, hv1_1⟩ := hhit z₄ z₃ w x y₁ z₁ hT4' hT1
      obtain ⟨v₂, hv2_4, hv2_2⟩ := hhit z₄ z₃ w x y₂ z₂ hT4' hT2
      have hw_in1 : w = x ∨ w = y₁ ∨ w = z₁ := by
        rcases hv1_4 with hv | hv | hv <;> rw [hv] at hv1_1
        · rcases hv1_1 with h1 | h1 | h1
          · exact (hz4x h1).elim
          · exact (hz4y1 h1).elim
          · exact (hz4z1 h1).elim
        · rcases hv1_1 with h1 | h1 | h1
          · exact (hT3.2.2.1 h1).elim
          · exact (hz3_1 h1).elim
          · exact (hz3_2 h1).elim
        · exact hv1_1
      have hw_in2 : w = x ∨ w = y₂ ∨ w = z₂ := by
        rcases hv2_4 with hv | hv | hv <;> rw [hv] at hv2_2
        · rcases hv2_2 with h1 | h1 | h1
          · exact (hz4x h1).elim
          · exact (hz4y2 h1).elim
          · exact (hz4z2 h1).elim
        · rcases hv2_2 with h1 | h1 | h1
          · exact (hT3.2.2.1 h1).elim
          · exact (hz3_3 h1).elim
          · exact (hz3_4 h1).elim
        · exact hv2_2
      rcases hw_in1 with h1 | h1 | h1
      · exact hwx h1
      · rw [h1] at hw_in2
        rcases hw_in2 with h2 | h2 | h2
        · exact hT1.1.symm h2
        · exact h12y h2
        · exact h12yz h2
      · rw [h1] at hw_in2
        rcases hw_in2 with h2 | h2 | h2
        · exact hT1.2.2.1 h2
        · exact h12zy h2
        · exact h12z h2
  have hT4x : IsTriangle D z₄ x w := hu_eq_x ▸ hT4
  have hw_in12 : w = y₁ ∨ w = z₁ ∨ w = y₂ ∨ w = z₂ := by
    by_contra hnot
    push Not at hnot
    refine hno4 x y₁ z₁ y₂ z₂ y₃ z₃ w z₄ ⟨⟨⟨hT1, hT2, h12y, h12yz, h12zy, h12z, hz2x, hz2y1, hz2z1⟩,
      hT3, hy3_1, hy3_2, hy3_3, hy3_4, hz3_1, hz3_2, hz3_3, hz3_4, hz3x, hz3y2, hz3z2⟩,
      hT4x.rot1, ?_, ?_, hdz4x, hdz4y3, hdz4z3⟩
    · simp [hnot, hwy3, hwz3]
    · simp [hz4y1, hz4z1, hz4y2, hz4z2, hz4y3, hz4z3]
  have hw_ne_z1 : w ≠ z₁ := fun heq => h.hori x w hT4x.2.2.2.2.1 (heq ▸ hT1.2.2.2.2.2)
  have hw_ne_z2 : w ≠ z₂ := fun heq => h.hori x w hT4x.2.2.2.2.1 (heq ▸ hT2.2.2.2.2.2)
  have hw_ne_y2 : w ≠ y₂ := by
    intro heq
    have htri_bad : IsTriangle D z₃ y₂ z₄ := isTriangle_of_adj hz3y2 (heq ▸ hT4x.2.2.2.2.2) hdz4z3
    obtain ⟨v, hv1, hv2⟩ := hhit x y₁ z₁ z₃ y₂ z₄ hT1 htri_bad
    rcases hv2 with hv | hv | hv <;> rw [hv] at hv1
    · rcases hv1 with h1 | h1 | h1
      · exact hT3.2.2.1 h1
      · exact hz3_1 h1
      · exact hz3_2 h1
    · rcases hv1 with h1 | h1 | h1
      · exact hT2.1.symm h1
      · exact h12y.symm h1
      · exact h12zy.symm h1
    · rcases hv1 with h1 | h1 | h1
      · exact hz4x h1
      · exact hz4y1 h1
      · exact hz4z1 h1
  have hw_eq_y1 : w = y₁ := by tauto
  have hT4y1 : IsTriangle D x y₁ z₄ := hw_eq_y1 ▸ hT4x.rot1
  obtain ⟨u₁, hu1T, hu1_1⟩ := hhit a b c x y₁ z₁ hT hT1
  obtain ⟨u₂, hu2T, hu2_2⟩ := hhit a b c x y₂ z₂ hT hT2
  obtain ⟨u₃, hu3T, hu3_3⟩ := hhit a b c x y₃ z₃ hT hT3
  have hu_ne_x : ∀ v : Fin n, (v = a ∨ v = b ∨ v = c) → v ≠ x := fun v hv hvx => by
    subst hvx; rcases hv with h1 | h1 | h1; exact hxa h1; exact hxb h1; exact hxc h1
  have hu1' : u₁ = y₁ ∨ u₁ = z₁ := by
    rcases hu1_1 with h1 | h1 | h1; exact (hu_ne_x u₁ hu1T h1).elim; exact Or.inl h1; exact Or.inr h1
  have hu2' : u₂ = y₂ ∨ u₂ = z₂ := by
    rcases hu2_2 with h1 | h1 | h1; exact (hu_ne_x u₂ hu2T h1).elim; exact Or.inl h1; exact Or.inr h1
  have hu3' : u₃ = y₃ ∨ u₃ = z₃ := by
    rcases hu3_3 with h1 | h1 | h1; exact (hu_ne_x u₃ hu3T h1).elim; exact Or.inl h1; exact Or.inr h1
  have hu12 : u₁ ≠ u₂ := by
    rcases hu1' with h1 | h1 <;> rcases hu2' with h2 | h2 <;> rw [h1, h2] <;> assumption
  have hu13 : u₁ ≠ u₃ := by
    rcases hu1' with h1 | h1 <;> rcases hu3' with h3 | h3 <;> rw [h1, h3]
    · exact hy3_1.symm
    · exact hz3_1.symm
    · exact hy3_2.symm
    · exact hz3_2.symm
  have hu23 : u₂ ≠ u₃ := by
    rcases hu2' with h2 | h2 <;> rcases hu3' with h3 | h3 <;> rw [h2, h3]
    · exact hy3_3.symm
    · exact hz3_3.symm
    · exact hy3_4.symm
    · exact hz3_4.symm
  have hT_eq : ({a, b, c} : Finset (Fin n)) = {u₁, u₂, u₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv | hv <;> rw [hv]; exact hu1T; exact hu2T; exact hu3T
    · have h3u : ({u₁, u₂, u₃} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
      have h3a : ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
  have hz4_not_T : z₄ ≠ a ∧ z₄ ≠ b ∧ z₄ ≠ c := by
    have hmem : z₄ ∉ ({a, b, c} : Finset (Fin n)) := by
      rw [hT_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · rcases hu1' with h1 | h1 <;> rw [h1]; exact hz4y1; exact hz4z1
      · rcases hu2' with h2 | h2 <;> rw [h2]; exact hz4y2; exact hz4z2
      · rcases hu3' with h3 | h3 <;> rw [h3]; exact hz4y3; exact hz4z3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  obtain ⟨v4, hv4_T4, hv4_T⟩ := hhit x y₁ z₄ a b c hT4y1 hT
  have hy1_in_T : y₁ = a ∨ y₁ = b ∨ y₁ = c := by
    rcases hv4_T4 with hv | hv | hv <;> rw [hv] at hv4_T
    · rcases hv4_T with h1 | h1 | h1
      · exact (hxa h1).elim
      · exact (hxb h1).elim
      · exact (hxc h1).elim
    · exact hv4_T
    · rcases hv4_T with h1 | h1 | h1
      · exact (hz4_not_T.1 h1).elim
      · exact (hz4_not_T.2.1 h1).elim
      · exact (hz4_not_T.2.2 h1).elim
  exact ⟨z₄, hy1_in_T, ⟨⟨hT2, hT3, hy3_3.symm, hz3_3.symm, hy3_4.symm, hz3_4.symm, hz3x, hz3y2, hz3z2⟩,
    hT4y1, h12y, h12yz, hy3_1.symm, hz3_1.symm, hz4y2, hz4z2, hz4y3, hz4z3, hdz4x, hdz4y3, hdz4z3⟩⟩

private lemma lemma10_no_chain3 {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (hhit : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ∃ v : Fin n, (v = a₁ ∨ v = b₁ ∨ v = c₁) ∧ (v = a₂ ∨ v = b₂ ∨ v = c₂))
    (hno_common : ∀ x : Fin n, ∃ a b c : Fin n, IsTriangle D a b c ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c)
    (hno4 : ∀ x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄ : Fin n, ¬ TriChain4 D x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄)
    {x y₁ z₁ y₂ z₂ y₃ z₃ : Fin n} (hc3 : TriChain3 D x y₁ z₁ y₂ z₂ y₃ z₃) : False := by
  obtain ⟨a, b, c, hT, hxa, hxb, hxc⟩ := hno_common x
  obtain ⟨z₄, hy1_T, hc3_2⟩ := lemma10_chain3_step h hhit hno4 hc3 hT hxa hxb hxc
  obtain ⟨z₅, hy2_T, hc3_3⟩ := lemma10_chain3_step h hhit hno4 hc3_2 hT hxa hxb hxc
  obtain ⟨_, hy3_T, _⟩ := lemma10_chain3_step h hhit hno4 hc3_3 hT hxa hxb hxc
  rcases hc3 with ⟨⟨hT1, hT2, h12y, h12yz, h12zy, h12z, _, _, _⟩,
    hT3, hy3_1, hy3_2, hy3_3, hy3_4, hz3_1, hz3_2, hz3_3, hz3_4, _, _, _⟩
  have hT_eq_y : ({a, b, c} : Finset (Fin n)) = {y₁, y₂, y₃} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv | hv <;> rw [hv]; exact hy1_T; exact hy2_T; exact hy3_T
    · have h3y : ({y₁, y₂, y₃} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12y, hy3_1.symm]), Finset.card_pair hy3_3.symm]
      have h3a : ({a, b, c} : Finset (Fin n)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
  obtain ⟨d₁, d₂, _, hd12, _, _, hdp1, hdp2, _⟩ := h.exists_three_doms hT
  have hdom_y : ∀ d : Fin n, D.adj d a → D.adj d b → D.adj d c →
      D.adj d y₁ ∧ D.adj d y₂ ∧ D.adj d y₃ := fun d ha hb hc =>
    ⟨by rcases hy1_T with h1 | h1 | h1 <;> rw [h1] <;> assumption,
     by rcases hy2_T with h2 | h2 | h2 <;> rw [h2] <;> assumption,
     by rcases hy3_T with h3 | h3 | h3 <;> rw [h3] <;> assumption⟩
  have hex_w : ∃ w : Fin n, w ≠ x ∧ w ≠ y₁ ∧ w ≠ y₂ ∧ w ≠ y₃ ∧
      D.adj w a ∧ D.adj w b ∧ D.adj w c ∧ D.adj w y₁ ∧ D.adj w y₂ ∧ D.adj w y₃ := by
    by_cases h1 : d₁ = x
    · have h2x : d₂ ≠ x := fun heq => hd12 (h1.trans heq.symm)
      have hdy := hdom_y d₂ hdp2.2.2.2.1 hdp2.2.2.2.2.1 hdp2.2.2.2.2.2
      exact ⟨d₂, h2x, fun heq => D.loopless _ (heq ▸ hdy.1), fun heq => D.loopless _ (heq ▸ hdy.2.1),
        fun heq => D.loopless _ (heq ▸ hdy.2.2), hdp2.2.2.2.1, hdp2.2.2.2.2.1, hdp2.2.2.2.2.2,
        hdy.1, hdy.2.1, hdy.2.2⟩
    · have hdy := hdom_y d₁ hdp1.2.2.2.1 hdp1.2.2.2.2.1 hdp1.2.2.2.2.2
      exact ⟨d₁, h1, fun heq => D.loopless _ (heq ▸ hdy.1), fun heq => D.loopless _ (heq ▸ hdy.2.1),
        fun heq => D.loopless _ (heq ▸ hdy.2.2), hdp1.2.2.2.1, hdp1.2.2.2.2.1, hdp1.2.2.2.2.2,
        hdy.1, hdy.2.1, hdy.2.2⟩
  obtain ⟨w, hwx, hwy1, hwy2, hwy3, hwa, hwb, hwc, hdy1, hdy2, hdy3⟩ := hex_w
  have hwz1 : w ≠ z₁ := fun heq => h.hori y₁ z₁ hT1.2.2.2.2.1 (heq ▸ hdy1)
  have hwz2 : w ≠ z₂ := fun heq => h.hori y₂ z₂ hT2.2.2.2.2.1 (heq ▸ hdy2)
  have hwz3 : w ≠ z₃ := fun heq => h.hori y₃ z₃ hT3.2.2.2.2.1 (heq ▸ hdy3)
  obtain ⟨u, v, huT, hva, hvb, hvc, hTw⟩ := h.exists_tri_of_dom_tri hT hwa hwb hwc
  have hu_y : u = y₁ ∨ u = y₂ ∨ u = y₃ := by
    have hmem : u ∈ ({a, b, c} : Finset (Fin n)) := by simp [huT]
    rw [hT_eq_y] at hmem; simpa using hmem
  have hv_not_y : v ≠ y₁ ∧ v ≠ y₂ ∧ v ≠ y₃ := by
    have hmem : v ∉ ({a, b, c} : Finset (Fin n)) := by simp [hva, hvb, hvc]
    rw [hT_eq_y] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
    exact ⟨hmem.1, hmem.2.1, hmem.2.2⟩
  have hkill_i : ∀ yᵢ yⱼ zⱼ yₖ zₖ : Fin n, u = yᵢ →
      IsTriangle D x yⱼ zⱼ → IsTriangle D x yₖ zₖ →
      yᵢ ≠ x → yᵢ ≠ yⱼ → yᵢ ≠ zⱼ → yᵢ ≠ yₖ → yᵢ ≠ zₖ →
      v ≠ yⱼ → v ≠ yₖ →
      w ≠ yⱼ → w ≠ zⱼ → w ≠ yₖ → w ≠ zₖ → zⱼ ≠ zₖ →
      D.adj x yᵢ → False := by
    intro yᵢ yⱼ zⱼ yₖ zₖ hu_eq hTj hTk hyix hyiyj hyizj hyiyk hyizk hvyj hvyk hwyj hwzj hwyk hwzk hzjk hxyi
    have hTw' : IsTriangle D w yᵢ v := hu_eq ▸ hTw
    obtain ⟨p, hp1, hp2⟩ := hhit w yᵢ v x yⱼ zⱼ hTw' hTj
    obtain ⟨q, hq1, hq2⟩ := hhit w yᵢ v x yₖ zₖ hTw' hTk
    have hv_in_j : v = x ∨ v = zⱼ := by
      rcases hp1 with hp | hp | hp <;> rw [hp] at hp2
      · rcases hp2 with h1 | h1 | h1
        · exact (hwx h1).elim
        · exact (hwyj h1).elim
        · exact (hwzj h1).elim
      · rcases hp2 with h1 | h1 | h1
        · exact (hyix h1).elim
        · exact (hyiyj h1).elim
        · exact (hyizj h1).elim
      · rcases hp2 with h1 | h1 | h1
        · exact Or.inl h1
        · exact (hvyj h1).elim
        · exact Or.inr h1
    have hv_in_k : v = x ∨ v = zₖ := by
      rcases hq1 with hq | hq | hq <;> rw [hq] at hq2
      · rcases hq2 with h1 | h1 | h1
        · exact (hwx h1).elim
        · exact (hwyk h1).elim
        · exact (hwzk h1).elim
      · rcases hq2 with h1 | h1 | h1
        · exact (hyix h1).elim
        · exact (hyiyk h1).elim
        · exact (hyizk h1).elim
      · rcases hq2 with h1 | h1 | h1
        · exact Or.inl h1
        · exact (hvyk h1).elim
        · exact Or.inr h1
    have hv_eq_x : v = x := by
      rcases hv_in_j with h1 | h1
      · exact h1
      · rcases hv_in_k with h2 | h2
        · exact h2
        · exact (hzjk (h1.symm.trans h2)).elim
    exact h.hori x yᵢ hxyi (hv_eq_x ▸ hTw'.2.2.2.2.1)
  rcases hu_y with hu1 | hu2 | hu3
  · exact hkill_i y₁ y₂ z₂ y₃ z₃ hu1 hT2 hT3 hT1.1.symm h12y h12yz hy3_1.symm hz3_1.symm
      hv_not_y.2.1 hv_not_y.2.2 hwy2 hwz2 hwy3 hwz3 hz3_4.symm hT1.2.2.2.1
  · exact hkill_i y₂ y₁ z₁ y₃ z₃ hu2 hT1 hT3 hT2.1.symm h12y.symm h12zy.symm hy3_3.symm hz3_3.symm
      hv_not_y.1 hv_not_y.2.2 hwy1 hwz1 hwy3 hwz3 hz3_2.symm hT2.2.2.2.1
  · exact hkill_i y₃ y₁ z₁ y₂ z₂ hu3 hT1 hT2 hT3.1.symm hy3_1 hy3_2 hy3_3 hy3_4
      hv_not_y.1 hv_not_y.2.1 hwy1 hwz1 hwy2 hwz2 h12z hT3.2.2.2.1

private lemma lemma10_no_chain2 {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (hhit : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ∃ v : Fin n, (v = a₁ ∨ v = b₁ ∨ v = c₁) ∧ (v = a₂ ∨ v = b₂ ∨ v = c₂))
    (hno3 : ∀ x y₁ z₁ y₂ z₂ y₃ z₃ : Fin n, ¬ TriChain3 D x y₁ z₁ y₂ z₂ y₃ z₃)
    (hex : ∃ a b c : Fin n, IsTriangle D a b c) : False := by
  obtain ⟨a₀, b₀, c₀, hT0⟩ := hex
  obtain ⟨z₂, _, _, _, _, _, hdz₂, _, _⟩ := h.exists_three_doms hT0
  obtain ⟨u₀, y₂, hu0, hy2a, hy2b, hy2c, hT2'⟩ :=
    h.exists_tri_of_dom_tri hT0 hdz₂.2.2.2.1 hdz₂.2.2.2.2.1 hdz₂.2.2.2.2.2
  have hex2 : ∃ x y₁ z₁ y₂ z₂ : Fin n, TriChain2 D x y₁ z₁ y₂ z₂ := by
    rcases hu0 with hu | hu | hu
    · exact ⟨a₀, b₀, c₀, y₂, z₂, hT0, (hu ▸ hT2').rot1, hy2b.symm, hdz₂.2.1.symm, hy2c.symm, hdz₂.2.2.1.symm,
        hdz₂.2.2.2.1, hdz₂.2.2.2.2.1, hdz₂.2.2.2.2.2⟩
    · exact ⟨b₀, c₀, a₀, y₂, z₂, hT0.rot1, (hu ▸ hT2').rot1, hy2c.symm, hdz₂.2.2.1.symm, hy2a.symm, hdz₂.1.symm,
        hdz₂.2.2.2.2.1, hdz₂.2.2.2.2.2, hdz₂.2.2.2.1⟩
    · exact ⟨c₀, a₀, b₀, y₂, z₂, hT0.rot2, (hu ▸ hT2').rot1, hy2a.symm, hdz₂.1.symm, hy2b.symm, hdz₂.2.1.symm,
        hdz₂.2.2.2.2.2, hdz₂.2.2.2.1, hdz₂.2.2.2.2.1⟩
  have hstep2 : ∀ x y₁ z₁ y₂ z₂ : Fin n, TriChain2 D x y₁ z₁ y₂ z₂ →
      ∃ b₁ z₃ : Fin n, (b₁ = y₁ ∨ b₁ = z₁) ∧
        z₃ ≠ x ∧ z₃ ≠ y₁ ∧ z₃ ≠ z₁ ∧ z₃ ≠ y₂ ∧ z₃ ≠ z₂ ∧
        D.adj z₃ x ∧ D.adj z₃ y₂ ∧ D.adj z₃ z₂ ∧ D.adj b₁ z₃ := by
    intro x y₁ z₁ y₂ z₂ ⟨hT1, hT2, h12y, h12yz, h12zy, h12z, hz2x, hz2y1, hz2z1⟩
    obtain ⟨z₃, _, _, _, _, _, hdz3, _, _⟩ := h.exists_three_doms hT2
    have hz3y1 : z₃ ≠ y₁ := fun heq => h.hori z₂ y₁ hz2y1 (heq ▸ hdz3.2.2.2.2.2)
    have hz3z1 : z₃ ≠ z₁ := fun heq => h.hori z₂ z₁ hz2z1 (heq ▸ hdz3.2.2.2.2.2)
    obtain ⟨a₁, b₁, ha1, hb1x, hb1y2, hb1z2, hT3⟩ :=
      h.exists_tri_of_dom_tri hT2 hdz3.2.2.2.1 hdz3.2.2.2.2.1 hdz3.2.2.2.2.2
    have hb1_in : b₁ = y₁ ∨ b₁ = z₁ := by
      rcases ha1 with ha | ha | ha
      · by_contra hnot
        push Not at hnot
        exact hno3 x y₁ z₁ y₂ z₂ b₁ z₃ ⟨⟨hT1, hT2, h12y, h12yz, h12zy, h12z, hz2x, hz2y1, hz2z1⟩,
          (ha ▸ hT3).rot1, hnot.1, hnot.2, hb1y2, hb1z2, hz3y1, hz3z1, hdz3.2.1, hdz3.2.2.1,
          hdz3.2.2.2.1, hdz3.2.2.2.2.1, hdz3.2.2.2.2.2⟩
      · obtain ⟨v, hv1, hv2⟩ := hhit z₃ y₂ b₁ x y₁ z₁ (ha ▸ hT3) hT1
        rcases hv1 with hv | hv | hv <;> rw [hv] at hv2
        · rcases hv2 with h1 | h1 | h1
          · exact (hdz3.1 h1).elim
          · exact (hz3y1 h1).elim
          · exact (hz3z1 h1).elim
        · rcases hv2 with h1 | h1 | h1
          · exact (hT2.1.symm h1).elim
          · exact (h12y.symm h1).elim
          · exact (h12zy.symm h1).elim
        · rcases hv2 with h1 | h1 | h1
          · exact (hb1x h1).elim
          · exact Or.inl h1
          · exact Or.inr h1
      · obtain ⟨v, hv1, hv2⟩ := hhit z₃ z₂ b₁ x y₁ z₁ (ha ▸ hT3) hT1
        rcases hv1 with hv | hv | hv <;> rw [hv] at hv2
        · rcases hv2 with h1 | h1 | h1
          · exact (hdz3.1 h1).elim
          · exact (hz3y1 h1).elim
          · exact (hz3z1 h1).elim
        · rcases hv2 with h1 | h1 | h1
          · exact (hT2.2.2.1 h1).elim
          · exact (h12yz.symm h1).elim
          · exact (h12z.symm h1).elim
        · rcases hv2 with h1 | h1 | h1
          · exact (hb1x h1).elim
          · exact Or.inl h1
          · exact Or.inr h1
    exact ⟨b₁, z₃, hb1_in, hdz3.1, hz3y1, hz3z1, hdz3.2.1, hdz3.2.2.1,
      hdz3.2.2.2.1, hdz3.2.2.2.2.1, hdz3.2.2.2.2.2, hT3.2.2.2.2.2⟩
  obtain ⟨x, y₁, z₁, y₂, z₂, hc2⟩ := hex2
  obtain ⟨b₁, z₃, hb1, hz3x, hz3y1, hz3z1, hz3y2, hz3z2, hdz3x, hdz3y2, hdz3z2, hb1z3⟩ :=
    hstep2 x y₁ z₁ y₂ z₂ hc2
  rcases hc2 with ⟨hT1, hT2, h12y, h12yz, h12zy, h12z, hz2x, hz2y1, hz2z1⟩
  have hz2b1 : D.adj z₂ b₁ := by rcases hb1 with h1 | h1 <;> rw [h1]; exact hz2y1; exact hz2z1
  have hTstar : IsTriangle D z₂ b₁ z₃ := isTriangle_of_adj hz2b1 hb1z3 hdz3z2
  have hb1x : b₁ ≠ x := by rcases hb1 with h1 | h1 <;> rw [h1]; exact hT1.1.symm; exact hT1.2.2.1
  have hb1y2 : b₁ ≠ y₂ := by rcases hb1 with h1 | h1 <;> rw [h1]; exact h12y; exact h12zy
  have hc2_star : TriChain2 D z₂ x y₂ b₁ z₃ :=
    ⟨hT2.rot2, hTstar, hb1x.symm, hz3x.symm, hb1y2.symm, hz3y2.symm, hdz3z2, hdz3x, hdz3y2⟩
  obtain ⟨b₂, z₄, hb2, hz4z2, hz4x, hz4y2, _, _, hdz4z2, _, hdz4z3, hb2z4⟩ :=
    hstep2 z₂ x y₂ b₁ z₃ hc2_star
  have hz4y1 : z₄ ≠ y₁ := fun heq => h.hori z₂ y₁ hz2y1 (heq ▸ hdz4z2)
  have hz4z1 : z₄ ≠ z₁ := fun heq => h.hori z₂ z₁ hz2z1 (heq ▸ hdz4z2)
  rcases hb2 with h2 | h2
  · have hT3' : IsTriangle D x z₄ z₃ := isTriangle_of_adj (h2 ▸ hb2z4) hdz4z3 hdz3x
    exact hno3 x y₁ z₁ y₂ z₂ z₄ z₃ ⟨⟨hT1, hT2, h12y, h12yz, h12zy, h12z, hz2x, hz2y1, hz2z1⟩,
      hT3', hz4y1, hz4z1, hz4y2, hz4z2, hz3y1, hz3z1, hz3y2, hz3z2, hdz3x, hdz3y2, hdz3z2⟩
  · have hTbad : IsTriangle D y₂ z₄ z₃ := isTriangle_of_adj (h2 ▸ hb2z4) hdz4z3 hdz3y2
    obtain ⟨v, hv1, hv2⟩ := hhit x y₁ z₁ y₂ z₄ z₃ hT1 hTbad
    rcases hv2 with hv | hv | hv <;> rw [hv] at hv1
    · rcases hv1 with h1 | h1 | h1
      · exact hT2.1.symm h1
      · exact h12y.symm h1
      · exact h12zy.symm h1
    · rcases hv1 with h1 | h1 | h1
      · exact hz4x h1
      · exact hz4y1 h1
      · exact hz4z1 h1
    · rcases hv1 with h1 | h1 | h1
      · exact hz3x h1
      · exact hz3y1 h1
      · exact hz3z1 h1

/-- **Lemma 10 (Lichiardopol–Pór–Sereni 2009):**
If `D` contains a triangle, then either `D` contains two vertex-disjoint triangles,
or all triangles of `D` share a common vertex `x`. -/
theorem MinCE.exists_disjoint_triangles_or_common_vertex {n : ℕ} {D : Digraph (Fin n)}
    (h : MinCE n D) (hex : ∃ a b c : Fin n, IsTriangle D a b c) :
    HasTwoDisjointTriangles D ∨
    ∃ x : Fin n, ∀ a b c : Fin n, IsTriangle D a b c → x = a ∨ x = b ∨ x = c := by
  by_contra hboth
  push Not at hboth
  obtain ⟨hno2tri, hno_common⟩ := hboth
  have hhit : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Fin n, IsTriangle D a₁ b₁ c₁ → IsTriangle D a₂ b₂ c₂ →
      ∃ v : Fin n, (v = a₁ ∨ v = b₁ ∨ v = c₁) ∧ (v = a₂ ∨ v = b₂ ∨ v = c₂) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ h1 h2
    by_contra hdisj
    push Not at hdisj
    refine hno2tri ⟨a₁, b₁, c₁, a₂, b₂, c₂, h1, h2, ?_⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    have hneq := hdisj v hv1
    rcases hv2 with h2' | h2' | h2'
    · exact hneq.1 h2'
    · exact hneq.2.1 h2'
    · exact hneq.2.2 h2'
  have hno4 : ∀ x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄ : Fin n, ¬ TriChain4 D x y₁ z₁ y₂ z₂ y₃ z₃ y₄ z₄ :=
    fun _ _ _ _ _ _ _ _ _ hc4 => lemma10_no_chain4 hhit hno_common hc4
  by_cases hex3 : ∃ x y₁ z₁ y₂ z₂ y₃ z₃ : Fin n, TriChain3 D x y₁ z₁ y₂ z₂ y₃ z₃
  · obtain ⟨_, _, _, _, _, _, _, hc3⟩ := hex3
    exact lemma10_no_chain3 h hhit hno_common hno4 hc3
  · push Not at hex3
    exact lemma10_no_chain2 h hhit hex3 hex

/-- `Y`: vertices belonging to at least one directed triangle of `D`. -/
noncomputable def triVerts {n : ℕ} (D : Digraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => ∃ a b : Fin n, IsTriangle D v a b

/-- `Z`: vertices dominating at least one directed triangle of `D`. -/
noncomputable def domTriVerts {n : ℕ} (D : Digraph (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n =>
    ∃ a b c : Fin n, IsTriangle D a b c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
      D.adj v a ∧ D.adj v b ∧ D.adj v c

lemma mem_triVerts_of_isTriangle {n : ℕ} {D : Digraph (Fin n)} {a b c : Fin n}
    (htri : IsTriangle D a b c) :
    a ∈ triVerts D ∧ b ∈ triVerts D ∧ c ∈ triVerts D :=
  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, c, htri⟩,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, a, htri.rot1⟩,
   Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, htri.rot2⟩⟩

/-- `Z ⊆ Y` in any minimal counterexample (by Lemma 6(iv)). -/
lemma MinCE.domTriVerts_subset_triVerts {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D) :
    domTriVerts D ⊆ triVerts D := by
  intro v hv
  obtain ⟨a, b, c, htri, _, _, _, hva, hvb, hvc⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨u, w, _, _, _, _, htu⟩ := h.exists_tri_of_dom_tri htri hva hvb hvc
  exact (mem_triVerts_of_isTriangle htu).1

/-- **Lemma 11(i) (part 1):** Every `v ∈ Y` has at least `4` in-neighbors inside `Y`. -/
lemma MinCE.inDeg_Y_ge_four {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {v : Fin n} (hv : v ∈ triVerts D) :
    4 ≤ ((triVerts D).filter fun u => D.adj u v).card := by
  obtain ⟨a, b, htri⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hz1, hz2, hz3⟩ := h.exists_three_doms htri
  have hbY : b ∈ triVerts D := (mem_triVerts_of_isTriangle htri).2.2
  have hz1Y : z₁ ∈ triVerts D := h.domTriVerts_subset_triVerts
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, a, b, htri, hz1⟩)
  have hz2Y : z₂ ∈ triVerts D := h.domTriVerts_subset_triVerts
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, a, b, htri, hz2⟩)
  have hz3Y : z₃ ∈ triVerts D := h.domTriVerts_subset_triVerts
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, a, b, htri, hz3⟩)
  have hsub : ({b, z₁, z₂, z₃} : Finset (Fin n)) ⊆ (triVerts D).filter fun u => D.adj u v := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hbY, htri.2.2.2.2.2⟩
    · exact Finset.mem_filter.mpr ⟨hz1Y, hz1.2.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨hz2Y, hz2.2.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨hz3Y, hz3.2.2.2.1⟩
  have hcard4 : ({b, z₁, z₂, z₃} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hz1.2.2.1.symm, hz2.2.2.1.symm, hz3.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle := Finset.card_le_card hsub
  omega

/-- **Lemma 11(i) (part 2):** Every `v ∈ Y` has total in-degree `inDeg D v ≥ 5`. -/
lemma MinCE.inDeg_D_Y_ge_five {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {v : Fin n} (hv : v ∈ triVerts D) :
    5 ≤ inDeg D v := by
  obtain ⟨a, b, htri⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hz1, hz2, hz3⟩ := h.exists_three_doms htri
  have hsub4 : ({b, z₁, z₂, z₃} : Finset (Fin n)) ⊆ inNeighbors D v := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    rcases hu with rfl | rfl | rfl | rfl
    · exact htri.2.2.2.2.2
    · exact hz1.2.2.2.1
    · exact hz2.2.2.2.1
    · exact hz3.2.2.2.1
  have hcard4 : ({b, z₁, z₂, z₃} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hz1.2.2.1.symm, hz2.2.2.1.symm, hz3.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hge4 : 4 ≤ inDeg D v := by
    have := Finset.card_le_card hsub4; rw [hcard4] at this; exact this
  by_contra hlt5
  have heq4 : inDeg D v = 4 := by omega
  have hNin_eq : inNeighbors D v = {b, z₁, z₂, z₃} :=
    (Finset.eq_of_subset_of_card_le hsub4 (by rw [hcard4]; exact heq4.le)).symm
  -- Take an induced cycle `c` inside `inNeighbors D v = {b, z₁, z₂, z₃}`.
  obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
    ⟨b, htri.2.2.2.2.2⟩
  -- `b` has NO out-neighbor in `{b, z₁, z₂, z₃}` (loopless + `zᵢ → b` orientation!), so `b ∉ c`.
  have hb_not_c : b ∉ c := by
    intro hbc
    obtain ⟨r, hrot, _, hmem⟩ := dicycle_rotate hc_ind.1 hbc
    have hlen2 := dicycle_length_ge_two hrot
    cases r with
    | nil => simp at hlen2
    | cons w rest =>
      have hbw : D.adj b w := hrot.2.2.1.1
      have hw_in : w ∈ inNeighbors D v := Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        hc_in w ((hmem w).mp (List.mem_cons_of_mem _ List.mem_cons_self))⟩
      rw [hNin_eq] at hw_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with hw | hw | hw | hw <;> rw [hw] at hbw
      · exact D.loopless b hbw
      · exact h.hori z₁ b hz1.2.2.2.2.2 hbw
      · exact h.hori z₂ b hz2.2.2.2.2.2 hbw
      · exact h.hori z₃ b hz3.2.2.2.2.2 hbw
  -- Hence every vertex of `c` lies in `{z₁, z₂, z₃}`, disjoint from `[v, a, b]`,
  -- and NO arc can go from `[v, a, b]` to `c` (since `zᵢ` dominates `[v, a, b]`), contradicting Corollary 5!
  have hc_sub : ∀ w ∈ c, w = z₁ ∨ w = z₂ ∨ w = z₃ := fun w hw => by
    have hwin : w ∈ inNeighbors D v := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hc_in w hw⟩
    rw [hNin_eq] at hwin
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwin
    rcases hwin with h1 | h1 | h1 | h1
    · exact (hb_not_c (h1 ▸ hw)).elim
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  have hdisj : ∀ w, w ∈ [v, a, b] → w ∉ c := fun w hw1 hw2 => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
    rcases hc_sub w hw2 with hw | hw | hw <;> rw [hw] at hw1
    · rcases hw1 with h1 | h1 | h1; exact hz1.1 h1; exact hz1.2.1 h1; exact hz1.2.2.1 h1
    · rcases hw1 with h1 | h1 | h1; exact hz2.1 h1; exact hz2.2.1 h1; exact hz2.2.2.1 h1
    · rcases hw1 with h1 | h1 | h1; exact hz3.1 h1; exact hz3.2.1 h1; exact hz3.2.2.1 h1
  obtain ⟨p, hp, q, hq, hpq⟩ := h.exists_arc_between_disjoint_induced htri.isDirCycle hc_ind hdisj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hc_sub q hq with rfl | rfl | rfl
  · rcases hp with rfl | rfl | rfl
    · exact h.hori q p hz1.2.2.2.1 hpq
    · exact h.hori q p hz1.2.2.2.2.1 hpq
    · exact h.hori q p hz1.2.2.2.2.2 hpq
  · rcases hp with rfl | rfl | rfl
    · exact h.hori q p hz2.2.2.2.1 hpq
    · exact h.hori q p hz2.2.2.2.2.1 hpq
    · exact h.hori q p hz2.2.2.2.2.2 hpq
  · rcases hp with rfl | rfl | rfl
    · exact h.hori q p hz3.2.2.2.1 hpq
    · exact h.hori q p hz3.2.2.2.2.1 hpq
    · exact h.hori q p hz3.2.2.2.2.2 hpq

/-- **Lemma 11(ii):** Every `v ∈ Z` has at least `3` in-neighbors inside `Z`. -/
lemma MinCE.inDeg_Z_ge_three {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {v : Fin n} (hv : v ∈ domTriVerts D) :
    3 ≤ ((domTriVerts D).filter fun u => D.adj u v).card := by
  obtain ⟨a, b, c, htri, _, _, _, hva, hvb, hvc⟩ := (Finset.mem_filter.mp hv).2
  obtain ⟨u, w, _, _, _, _, htu⟩ := h.exists_tri_of_dom_tri htri hva hvb hvc
  obtain ⟨z₁, z₂, z₃, h12, h13, h23, hz1, hz2, hz3⟩ := h.exists_three_doms htu
  have hsub : ({z₁, z₂, z₃} : Finset (Fin n)) ⊆ (domTriVerts D).filter fun x => D.adj x v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, u, w, htu, hz1⟩, hz1.2.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, u, w, htu, hz2⟩, hz2.2.2.2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, u, w, htu, hz3⟩, hz3.2.2.2.1⟩
  have hc3 : ({z₁, z₂, z₃} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hle := Finset.card_le_card hsub
  omega

/-- If `D` contains a triangle, then `|Y| ≥ 9` (since `D_Y` is oriented with `δ⁻ ≥ 4`). -/
lemma MinCE.triVerts_card_ge_nine {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (hex : ∃ a b c : Fin n, IsTriangle D a b c) :
    9 ≤ (triVerts D).card := by
  obtain ⟨a, b, c, htri⟩ := hex
  have hne : Nonempty {v : Fin n // v ∈ triVerts D} := ⟨⟨a, (mem_triVerts_of_isTriangle htri).1⟩⟩
  have horiY : IsOriented (D.induce (triVerts D)) := fun u v huv hvu => h.hori u.1 v.1 huv hvu
  have hinY : ∀ v : {v : Fin n // v ∈ triVerts D}, 4 ≤ inDeg (D.induce (triVerts D)) v := fun v => by
    have heq : inDeg (D.induce (triVerts D)) v = ((triVerts D).filter fun u => D.adj u v.1).card := by
      refine Finset.card_bij (fun u _ => u.1)
        (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) fun u hu => ?_
      rcases Finset.mem_filter.mp hu with ⟨huY, huv⟩
      exact ⟨⟨u, huY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
    rw [heq]; exact h.inDeg_Y_ge_four v.2
  have hcard := oriented_card_ge_of_minInDeg horiY hinY
  rw [Fintype.card_coe] at hcard
  omega

/-- **Subsection 4.2a (All Triangles Share a Common Vertex `x` ⇒ `False`):**
In a minimal counterexample `MinCE n D` containing a triangle, all triangles CANNOT share a common
vertex `x`. -/
theorem MinCE.all_triangles_share_vertex_false {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (hex : ∃ a b c : Fin n, IsTriangle D a b c)
    (x : Fin n) (hcommon : ∀ a b c : Fin n, IsTriangle D a b c → x = a ∨ x = b ∨ x = c) :
    False := by
  let Z := domTriVerts D
  -- `Z` is nonempty.
  have hZne : Z.Nonempty := by
    obtain ⟨a, b, c, htri⟩ := hex
    obtain ⟨z₁, _, _, _, _, _, hz1, _, _⟩ := h.exists_three_doms htri
    exact ⟨z₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, c, htri, hz1⟩⟩
  -- Every `v ∈ Z` dominates some `[x, y_v, z_v]`, so `v → x` and `∃ y ∈ N⁺(x), v → y`.
  have hZ_dom_x : ∀ v ∈ Z, D.adj v x ∧ ∃ y : Fin n, D.adj x y ∧ D.adj v y := by
    intro v hv
    obtain ⟨a, b, c, htri, _, _, _, hva, hvb, hvc⟩ := (Finset.mem_filter.mp hv).2
    rcases hcommon a b c htri with rfl | rfl | rfl
    · exact ⟨hva, b, htri.2.2.2.1, hvb⟩
    · exact ⟨hvb, c, htri.2.2.2.2.1, hvc⟩
    · exact ⟨hvc, a, htri.2.2.2.2.2, hva⟩
  have hZ_in_Nx : ∀ v ∈ Z, D.adj v x := fun v hv => (hZ_dom_x v hv).1
  have hx_not_Z : x ∉ Z := fun hx => D.loopless x (hZ_in_Nx x hx)
  have hNout_disj_Z : ∀ y : Fin n, D.adj x y → y ∉ Z := fun y hxy hyZ =>
    h.hori x y hxy (hZ_in_Nx y hyZ)
  -- Every `v ∈ Z` has `outDeg_{D_Z}(v) ≤ 3` (since `v → x` and `v → y_v`, both outside `Z`).
  have houtZ_le3 : ∀ v ∈ Z, (Z.filter fun u => D.adj v u).card ≤ 3 := by
    intro v hv
    obtain ⟨hvx, y, hxy, hvy⟩ := hZ_dom_x v hv
    have hxy_ne : x ≠ y := fun heq => D.loopless x (heq ▸ hxy)
    have hdisj : Disjoint (Z.filter fun u => D.adj v u) ({x, y} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]
      intro u hu hxy_u
      have huZ := (Finset.mem_filter.mp hu).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy_u
      rcases hxy_u with hu | hu <;> rw [hu] at huZ
      · exact hx_not_Z huZ
      · exact hNout_disj_Z y hxy huZ
    have hsub : (Z.filter fun u => D.adj v u) ∪ {x, y} ⊆ outNeighbors D v := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl; exact hvx; exact hvy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy_ne] at hle
    have h5 : (outNeighbors D v).card = 5 := h.hout5 v
    omega
  -- Handshaking on `D_Z` (`3 ≤ inDeg_{D_Z}` and `outDeg_{D_Z} ≤ 3`) forces `D_Z` 3-regular!
  have hsumZ_eq : ∑ v ∈ Z, (Z.filter fun u => D.adj v u).card =
      ∑ v ∈ Z, (Z.filter fun u => D.adj u v).card := by
    calc ∑ v ∈ Z, (Z.filter fun u => D.adj v u).card
        = ∑ v ∈ Z, ∑ u ∈ Z, if D.adj v u then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ u ∈ Z, ∑ v ∈ Z, if D.adj v u then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ Z, (Z.filter fun v => D.adj v u).card := by
          refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
  have hinZ_eq3 : ∀ v ∈ Z, (Z.filter fun u => D.adj u v).card = 3 := by
    have hle : ∑ v ∈ Z, (Z.filter fun u => D.adj u v).card ≤ ∑ _v ∈ Z, 3 := by
      rw [← hsumZ_eq]; exact Finset.sum_le_sum fun v hv => houtZ_le3 v hv
    have hge : ∑ _v ∈ Z, 3 ≤ ∑ v ∈ Z, (Z.filter fun u => D.adj u v).card :=
      Finset.sum_le_sum fun v hv => h.inDeg_Z_ge_three hv
    intro v hv
    exact ((Finset.sum_eq_sum_iff_of_le (fun u hu => h.inDeg_Z_ge_three hu)).mp
      (le_antisymm hge hle) v hv).symm
  have houtZ_eq3 : ∀ v ∈ Z, (Z.filter fun u => D.adj v u).card = 3 := by
    have heq : ∑ v ∈ Z, (Z.filter fun u => D.adj v u).card = ∑ _v ∈ Z, 3 := by
      rw [hsumZ_eq]; exact Finset.sum_congr rfl fun v hv => hinZ_eq3 v hv
    intro v hv
    exact (Finset.sum_eq_sum_iff_of_le (fun u hu => houtZ_le3 u hu)).mp heq v hv
  -- For every `v ∈ Z`, `outNeighbors D v = (Z.filter (D.adj v ·)) ∪ {x, y_v}`:
  -- so (a) `v` points to AT MOST ONE vertex of `N⁺(x)`, and (b) `v` points to ZERO vertices outside `Z ∪ {x} ∪ N⁺(x)`.
  have hZ_out_struct : ∀ v ∈ Z, ∃ y : Fin n, D.adj x y ∧
      ∀ u : Fin n, D.adj v u → u ∈ Z ∨ u = x ∨ u = y := by
    intro v hv
    obtain ⟨hvx, y, hxy, hvy⟩ := hZ_dom_x v hv
    have hxy_ne : x ≠ y := fun heq => D.loopless x (heq ▸ hxy)
    have hdisj : Disjoint (Z.filter fun u => D.adj v u) ({x, y} : Finset (Fin n)) := by
      rw [Finset.disjoint_left]; intro u hu hxy_u
      have huZ := (Finset.mem_filter.mp hu).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxy_u
      rcases hxy_u with hu | hu <;> rw [hu] at huZ
      · exact hx_not_Z huZ
      · exact hNout_disj_Z y hxy huZ
    have hsub : (Z.filter fun u => D.adj v u) ∪ {x, y} ⊆ outNeighbors D v := by
      intro u hu; refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl; exact hvx; exact hvy
    have heq : (Z.filter fun u => D.adj v u) ∪ {x, y} = outNeighbors D v :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy_ne, houtZ_eq3 v hv]
        exact (h.hout5 v).le)
    refine ⟨y, hxy, fun u hvu => ?_⟩
    have hmem : u ∈ (Z.filter fun w => D.adj v w) ∪ {x, y} := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvu⟩
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact Or.inl (Finset.mem_filter.mp h1).1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      exact Or.inr h2
  have hZ_unique_Nout : ∀ v ∈ Z, ∀ u₁ u₂ : Fin n, D.adj x u₁ → D.adj x u₂ →
      D.adj v u₁ → D.adj v u₂ → u₁ = u₂ := by
    intro v hv u₁ u₂ hx1 hx2 hv1 hv2
    obtain ⟨y, _, hall⟩ := hZ_out_struct v hv
    have h1 : u₁ = y := by
      rcases hall u₁ hv1 with hZ | h1' | h1'
      · exact (hNout_disj_Z u₁ hx1 hZ).elim
      · exact (D.loopless x (h1' ▸ hx1)).elim
      · exact h1'
    have h2 : u₂ = y := by
      rcases hall u₂ hv2 with hZ | h2' | h2'
      · exact (hNout_disj_Z u₂ hx2 hZ).elim
      · exact (D.loopless x (h2' ▸ hx2)).elim
      · exact h2'
    exact h1.trans h2.symm
  -- `D_Z` contains TWO vertex-disjoint directed cycles (via `bermond_thomassen_k2` on `(D.induce Z).op`)!
  have hZ_two_cycs : ∃ C₁ C₂ : List (Fin n), BT.IsDirCycle D C₁ ∧ BT.IsDirCycle D C₂ ∧
      (∀ v ∈ C₁, v ∈ Z) ∧ (∀ v ∈ C₂, v ∈ Z) ∧ (∀ v, v ∈ C₁ → v ∉ C₂) := by
    obtain ⟨z₀, hz₀⟩ := hZne
    have : Nonempty {v : Fin n // v ∈ Z} := ⟨⟨z₀, hz₀⟩⟩
    have hdeg_op : ∀ v : {v : Fin n // v ∈ Z}, 3 ≤ outDeg (D.induce Z).op v := fun v => by
      have heq : outDeg (D.induce Z).op v = (Z.filter fun u => D.adj u v.1).card := by
        refine Finset.card_bij (fun u _ => u.1)
          (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
          (fun _ _ _ _ h => Subtype.ext h) fun u hu => ?_
        rcases Finset.mem_filter.mp hu with ⟨huZ, huv⟩
        exact ⟨⟨u, huZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, rfl⟩
      rw [heq]; exact h.inDeg_Z_ge_three v.2
    have h2op : HasDisjointDirCycles (reverseDigraph (D.induce Z)) 2 :=
      (hasDisjointDirCycles_iff_hasKDisjointDirCycles _ 2).mpr (bermond_thomassen_k2 (D.induce Z).op hdeg_op)
    have h2Z : HasKDisjointDirCycles (D.induce Z) 2 :=
      (hasDisjointDirCycles_iff_hasKDisjointDirCycles _ 2).mp
        (hasDisjointDirCycles_reverseDigraph h2op)
    obtain ⟨K, hK, hKdisj⟩ := h2Z
    obtain ⟨hC1, hC1Z⟩ := lift_dirCycle_from_induce (hK 0)
    obtain ⟨hC2, hC2Z⟩ := lift_dirCycle_from_induce (hK 1)
    refine ⟨(K 0).map Subtype.val, (K 1).map Subtype.val, hC1, hC2, hC1Z, hC2Z, fun v hv1 hv2 => ?_⟩
    rcases List.mem_map.mp hv1 with ⟨u₁, hu₁, rfl⟩
    rcases List.mem_map.mp hv2 with ⟨u₂, hu₂, heq⟩
    exact hKdisj 0 1 (by decide) u₁ hu₁ (Subtype.ext heq ▸ hu₂)
  obtain ⟨C₁, C₂, hC₁, hC₂, hC₁Z, hC₂Z, hC12_disj⟩ := hZ_two_cycs
  -- Any subset `S` disjoint from `Z` is acyclic!
  have hdisj_Z_acyc : ∀ S : Finset (Fin n), Disjoint S Z → AcyclicOn D S := by
    intro S hSZ c hc
    obtain ⟨hcD, hcS⟩ := lift_dirCycle_from_induce hc
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple hC₁ hC₂ hcD hC12_disj ?_ ?_)
    · intro v hv1 hv3; exact Finset.disjoint_left.mp hSZ (hcS v hv3) (hC₁Z v hv1)
    · intro v hv2 hv3; exact Finset.disjoint_left.mp hSZ (hcS v hv3) (hC₂Z v hv2)
  let Npos : Finset (Fin n) := insert x (outNeighbors D x)
  have hNpos_disj_Z : Disjoint Npos Z := by
    rw [Finset.disjoint_left]; intro u hu huZ
    rcases Finset.mem_insert.mp hu with rfl | huOut
    · exact hx_not_Z huZ
    · exact hNout_disj_Z u (Finset.mem_filter.mp huOut).2 huZ
  have hNpos_acyc : AcyclicOn D Npos := hdisj_Z_acyc Npos hNpos_disj_Z
  -- Every `z ∈ Z` has AT MOST ONE in-neighbor in `outNeighbors D x`!
  have hZ_at_most_one_Nout : ∀ z ∈ Z, ((outNeighbors D x).filter fun u => D.adj u z).card ≤ 1 := by
    intro z hz
    by_contra hgt1
    have hge2 : 2 ≤ ((outNeighbors D x).filter fun u => D.adj u z).card := by omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < ((outNeighbors D x).filter fun u => D.adj u z).card)
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hu₁]; omega : 0 < (((outNeighbors D x).filter fun u => D.adj u z).erase u₁).card)
    have hu12 : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
    have hu₁_p := Finset.mem_filter.mp hu₁
    have hu₂_p := Finset.mem_filter.mp (Finset.mem_erase.mp hu₂).2
    have hxu₁ : D.adj x u₁ := (Finset.mem_filter.mp hu₁_p.1).2
    have hxu₂ : D.adj x u₂ := (Finset.mem_filter.mp hu₂_p.1).2
    have hT1 : IsTriangle D x u₁ z := isTriangle_of_adj hxu₁ hu₁_p.2 (hZ_in_Nx z hz)
    have hT2 : IsTriangle D x u₂ z := isTriangle_of_adj hxu₂ hu₂_p.2 (hZ_in_Nx z hz)
    let S₁ := Finset.univ.filter fun w : Fin n => w ≠ x ∧ w ≠ u₁ ∧ w ≠ z ∧ D.adj w x ∧ D.adj w u₁ ∧ D.adj w z
    let S₂ := Finset.univ.filter fun w : Fin n => w ≠ x ∧ w ≠ u₂ ∧ w ≠ z ∧ D.adj w x ∧ D.adj w u₂ ∧ D.adj w z
    have hS1_ge3 : 3 ≤ S₁.card := h.three_dominators_of_triangle hT1
    have hS2_ge3 : 3 ≤ S₂.card := h.three_dominators_of_triangle hT2
    have hS1_sub : S₁ ⊆ Z.filter fun w => D.adj w z := fun w hw => by
      have hp := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, u₁, z, hT1, hp⟩, hp.2.2.2.2.2⟩
    have hS2_sub : S₂ ⊆ Z.filter fun w => D.adj w z := fun w hw => by
      have hp := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, u₂, z, hT2, hp⟩, hp.2.2.2.2.2⟩
    have hS12_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwZ : w ∈ Z := (Finset.mem_filter.mp (hS1_sub hw1)).1
      have hp1 := (Finset.mem_filter.mp hw1).2
      have hp2 := (Finset.mem_filter.mp hw2).2
      exact hu12.symm (hZ_unique_Nout w hwZ u₁ u₂ hxu₁ hxu₂ hp1.2.2.2.2.1 hp2.2.2.2.2.1)
    have hle := Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
    rw [Finset.card_union_of_disjoint hS12_disj, hinZ_eq3 z hz] at hle
    omega
  -- Now let `W := univ \ (Z ∪ Npos)`: `W` is nonempty and acyclic!
  let W : Finset (Fin n) := Finset.univ \ (Z ∪ Npos)
  have hW_disj_Z : Disjoint W Z := by
    rw [Finset.disjoint_left]; intro u hu huZ
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ huZ)
  have hW_acyc : AcyclicOn D W := hdisj_Z_acyc W hW_disj_Z
  have hW_ne : W.Nonempty := by
    obtain ⟨z, hz⟩ := hZne
    have h5 : 5 ≤ inDeg D z := h.inDeg_D_Y_ge_five (h.domTriVerts_subset_triVerts hz)
    have hsub : inNeighbors D z ⊆ (Z.filter fun u => D.adj u z) ∪
        ((outNeighbors D x).filter fun u => D.adj u z) ∪ W := by
      intro u hu
      have huz : D.adj u z := (Finset.mem_filter.mp hu).2
      by_cases huZ : u ∈ Z
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huZ, huz⟩))
      · by_cases huN : u ∈ Npos
        · rcases Finset.mem_insert.mp huN with rfl | huOut
          · exact (h.hori z u (hZ_in_Nx z hz) huz).elim
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huOut, huz⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huZ, huN]⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le (Z.filter fun u => D.adj u z) ((outNeighbors D x).filter fun u => D.adj u z)
    have h3 := hinZ_eq3 z hz
    have h1 := hZ_at_most_one_Nout z hz
    have hpos : 0 < W.card := by change 5 ≤ (inNeighbors D z).card at h5; omega
    exact Finset.card_pos.mp hpos
  -- Take a source `w₀` of `D[W]`: its in-neighbors lie entirely inside `Npos`, contradicting `hNpos_acyc`!
  obtain ⟨w₀, hw₀W, hw₀_src⟩ := exists_source_on hW_acyc hW_ne
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (h.hin1 w₀)
  obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
    ⟨u₀, (Finset.mem_filter.mp hu₀).2⟩
  refine acyclicOn_no_dirCycle_in hNpos_acyc hc_ind.1 fun u hu => ?_
  have huw₀ : D.adj u w₀ := hc_in u hu
  by_contra hu_not_Npos
  by_cases huZ : u ∈ Z
  · obtain ⟨y, hxy, hall⟩ := hZ_out_struct u huZ
    have hw₀_not : w₀ ∉ Z ∪ Npos := (Finset.mem_sdiff.mp hw₀W).2
    rcases hall w₀ huw₀ with hwZ | rfl | rfl
    · exact hw₀_not (Finset.mem_union_left _ hwZ)
    · exact hw₀_not (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
    · exact hw₀_not (Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)))
  · exact hw₀_src u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simp [huZ, hu_not_Npos]⟩) huw₀

end TriangleCasePart1

/-! ## Section 5b: Lemma 12 (`n + ℓ ≤ 22`) & Two-Disjoint-Triangles Elimination -/

section TriangleCasePart2

/-- Number of directed arcs between two disjoint vertex sets `A` and `B` (in either direction). -/
noncomputable def crossArcs {n : ℕ} (D : Digraph (Fin n)) (A B : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun e : Fin n × Fin n =>
    ((e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)) ∧ D.adj e.1 e.2).card

/-- Helper: in an oriented digraph, a triangle `{a, b, c}` has `outDeg` inside `{a, b, c}` equal to `1`
at every vertex (hence `3` internal arcs total). -/
lemma oriented_triangle_internal_outDeg {n : ℕ} {D : Digraph (Fin n)} (hori : IsOriented D)
    {a b c : Fin n} (htri : IsTriangle D a b c) :
    ∀ u ∈ ({a, b, c} : Finset (Fin n)),
      (({a, b, c} : Finset (Fin n)).filter fun w => D.adj u w).card = 1 := by
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with hu | hu | hu <;> rw [hu]
  · have heq : (({a, b, c} : Finset (Fin n)).filter fun w => D.adj a w) = {b} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw | hw | hw, hadj⟩
        · exact (D.loopless a (hw ▸ hadj)).elim
        · exact hw
        · exact (hori c a htri.2.2.2.2.2 (hw ▸ hadj)).elim
      · rintro rfl; exact ⟨Or.inr (Or.inl rfl), htri.2.2.2.1⟩
    rw [heq, Finset.card_singleton]
  · have heq : (({a, b, c} : Finset (Fin n)).filter fun w => D.adj b w) = {c} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw | hw | hw, hadj⟩
        · exact (hori a b htri.2.2.2.1 (hw ▸ hadj)).elim
        · exact (D.loopless b (hw ▸ hadj)).elim
        · exact hw
      · rintro rfl; exact ⟨Or.inr (Or.inr rfl), htri.2.2.2.2.1⟩
    rw [heq, Finset.card_singleton]
  · have heq : (({a, b, c} : Finset (Fin n)).filter fun w => D.adj c w) = {a} := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hw | hw | hw, hadj⟩
        · exact hw
        · exact (hori b c htri.2.2.2.2.1 (hw ▸ hadj)).elim
        · exact (D.loopless c (hw ▸ hadj)).elim
      · rintro rfl; exact ⟨Or.inl rfl, htri.2.2.2.2.2⟩
    rw [heq, Finset.card_singleton]

private lemma lemma12_arc_identity {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hT1 : IsTriangle D a₁ b₁ c₁) (hT2 : IsTriangle D a₂ b₂ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂}) :
    (∑ u ∈ Finset.univ \ (({a₁, b₁, c₁} : Finset (Fin n)) ∪ {a₂, b₂, c₂}),
      ((({a₁, b₁, c₁} : Finset (Fin n)) ∪ {a₂, b₂, c₂}).filter fun z => D.adj z u).card) +
      crossArcs D {a₁, b₁, c₁} {a₂, b₂, c₂} = 24 := by
  let A : Finset (Fin n) := {a₁, b₁, c₁}
  let B : Finset (Fin n) := {a₂, b₂, c₂}
  let X : Finset (Fin n) := A ∪ B
  let X' : Finset (Fin n) := Finset.univ \ X
  have hAcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hT1.1, hT1.2.2.1.symm]), Finset.card_pair hT1.2.1]
  have hBcard : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hT2.1, hT2.2.2.1.symm]), Finset.card_pair hT2.2.1]
  change (∑ u ∈ X', (X.filter fun z => D.adj z u).card) + crossArcs D A B = 24
  have hL_eq : ∑ u ∈ X', (X.filter fun z => D.adj z u).card =
      ∑ z ∈ X, (X'.filter fun u => D.adj z u).card := by
    calc ∑ u ∈ X', (X.filter fun z => D.adj z u).card
        = ∑ u ∈ X', ∑ z ∈ X, if D.adj z u then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ z ∈ X, ∑ u ∈ X', if D.adj z u then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ X, (X'.filter fun u => D.adj z u).card := by
          refine Finset.sum_congr rfl fun z _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
  have hell_eq : crossArcs D A B =
      (∑ z ∈ A, (B.filter fun u => D.adj z u).card) +
      (∑ z ∈ B, (A.filter fun u => D.adj z u).card) := by
    let EAB := (Finset.univ : Finset (Fin n × Fin n)).filter fun e => (e.1 ∈ A ∧ e.2 ∈ B) ∧ D.adj e.1 e.2
    let EBA := (Finset.univ : Finset (Fin n × Fin n)).filter fun e => (e.1 ∈ B ∧ e.2 ∈ A) ∧ D.adj e.1 e.2
    have hdisjE : Disjoint EAB EBA := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp h1).2.1.1 (Finset.mem_filter.mp h2).2.1.1
    have hunion : (Finset.univ.filter fun e : Fin n × Fin n =>
        ((e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)) ∧ D.adj e.1 e.2) = EAB ∪ EBA := by
      ext e; simp only [EAB, EBA, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hcardEAB : EAB.card = ∑ z ∈ A, (B.filter fun u => D.adj z u).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) (fun e he => (Finset.mem_filter.mp he).2.1.1)]
      refine Finset.sum_congr rfl fun z hz => ?_
      refine Finset.card_bij (fun e _ => e.2)
        (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1.2,
          (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2⟩)
        (fun e₁ h1 e₂ h2 heq => Prod.ext
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
        (fun u hu => ⟨(z, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨hz, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
    have hcardEBA : EBA.card = ∑ z ∈ B, (A.filter fun u => D.adj z u).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := B) (fun e he => (Finset.mem_filter.mp he).2.1.1)]
      refine Finset.sum_congr rfl fun z hz => ?_
      refine Finset.card_bij (fun e _ => e.2)
        (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1.2,
          (Finset.mem_filter.mp he).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2⟩)
        (fun e₁ h1 e₂ h2 heq => Prod.ext
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
        (fun u hu => ⟨(z, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨hz, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
    unfold crossArcs; rw [hunion, Finset.card_union_of_disjoint hdisjE, hcardEAB, hcardEBA]
  have hsplitA : ∀ z ∈ A, (X'.filter fun u => D.adj z u).card + (B.filter fun u => D.adj z u).card = 4 := by
    intro z hz
    have h1 := oriented_triangle_internal_outDeg h.hori hT1 z hz
    have h5 : (outNeighbors D z).card = 5 := h.hout5 z
    have hd1 : Disjoint (X'.filter fun u => D.adj z u) (B.filter fun u => D.adj z u) := by
      rw [Finset.disjoint_left]; intro u h1' h2'
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1').1).2
        (Finset.mem_union_right _ (Finset.mem_filter.mp h2').1)
    have hd2 : Disjoint ((X'.filter fun u => D.adj z u) ∪ (B.filter fun u => D.adj z u))
        (A.filter fun u => D.adj z u) := by
      rw [Finset.disjoint_left]; intro u hu huA
      rcases Finset.mem_union.mp hu with hX'u | hBu
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX'u).1).2
          (Finset.mem_union_left _ (Finset.mem_filter.mp huA).1)
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp huA).1 (Finset.mem_filter.mp hBu).1
    have hun : ((X'.filter fun u => D.adj z u) ∪ (B.filter fun u => D.adj z u)) ∪
        (A.filter fun u => D.adj z u) = outNeighbors D z := by
      ext u; simp only [outNeighbors, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        X', X, Finset.mem_sdiff]; tauto
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, h1, h5] at hc
    omega
  have hsplitB : ∀ z ∈ B, (X'.filter fun u => D.adj z u).card + (A.filter fun u => D.adj z u).card = 4 := by
    intro z hz
    have h1 := oriented_triangle_internal_outDeg h.hori hT2 z hz
    have h5 : (outNeighbors D z).card = 5 := h.hout5 z
    have hd1 : Disjoint (X'.filter fun u => D.adj z u) (A.filter fun u => D.adj z u) := by
      rw [Finset.disjoint_left]; intro u h1' h2'
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1').1).2
        (Finset.mem_union_left _ (Finset.mem_filter.mp h2').1)
    have hd2 : Disjoint ((X'.filter fun u => D.adj z u) ∪ (A.filter fun u => D.adj z u))
        (B.filter fun u => D.adj z u) := by
      rw [Finset.disjoint_left]; intro u hu huB
      rcases Finset.mem_union.mp hu with hX'u | hAu
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hX'u).1).2
          (Finset.mem_union_right _ (Finset.mem_filter.mp huB).1)
      · exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hAu).1 (Finset.mem_filter.mp huB).1
    have hun : ((X'.filter fun u => D.adj z u) ∪ (A.filter fun u => D.adj z u)) ∪
        (B.filter fun u => D.adj z u) = outNeighbors D z := by
      ext u; simp only [outNeighbors, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        X', X, Finset.mem_sdiff]; tauto
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, h1, h5] at hc
    omega
  rw [hL_eq, hell_eq]
  have hXunion : ∑ z ∈ X, (X'.filter fun u => D.adj z u).card =
      (∑ z ∈ A, (X'.filter fun u => D.adj z u).card) +
      (∑ z ∈ B, (X'.filter fun u => D.adj z u).card) := Finset.sum_union hdisj
  have hsumA : (∑ z ∈ A, (X'.filter fun u => D.adj z u).card) +
      (∑ z ∈ A, (B.filter fun u => D.adj z u).card) = 12 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplitA, Finset.sum_const, hAcard]; rfl
  have hsumB : (∑ z ∈ B, (X'.filter fun u => D.adj z u).card) +
      (∑ z ∈ B, (A.filter fun u => D.adj z u).card) = 12 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplitB, Finset.sum_const, hBcard]; rfl
  omega

/-- **Lemma 12 (Lichiardopol–Pór–Sereni 2009):**
If `T` and `T'` are two vertex-disjoint directed triangles in a minimal counterexample `MinCE n D`,
and `ℓ = crossArcs D T T'` is the number of arcs between `T` and `T'`, then `n + ℓ ≤ 22`. -/
theorem MinCE.card_add_crossArcs_le_22 {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hT1 : IsTriangle D a₁ b₁ c₁) (hT2 : IsTriangle D a₂ b₂ c₂)
    (hdisj : Disjoint ({a₁, b₁, c₁} : Finset (Fin n)) {a₂, b₂, c₂}) :
    n + crossArcs D {a₁, b₁, c₁} {a₂, b₂, c₂} ≤ 22 := by
  let A : Finset (Fin n) := {a₁, b₁, c₁}
  let B : Finset (Fin n) := {a₂, b₂, c₂}
  let X : Finset (Fin n) := A ∪ B
  let X' : Finset (Fin n) := Finset.univ \ X
  have hAcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hT1.1, hT1.2.2.1.symm]), Finset.card_pair hT1.2.1]
  have hBcard : B.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hT2.1, hT2.2.2.1.symm]), Finset.card_pair hT2.2.1]
  have hXcard : X.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
  have hX'card : X'.card = n - 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hXcard]
  have hn11 : 11 ≤ n := h.card_ge_eleven
  let inX : Fin n → ℕ := fun u => (X.filter fun z => D.adj z u).card
  let L : ℕ := ∑ u ∈ X', inX u
  have hL_add_ell : L + crossArcs D A B = 24 := lemma12_arc_identity h hT1 hT2 hdisj
  have hX'acyc : AcyclicOn D X' := by
    intro c hc
    obtain ⟨hcD, hcX'⟩ := lift_dirCycle_from_induce hc
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple hT1.isDirCycle hT2.isDirCycle hcD ?_ ?_ ?_)
    · intro u hu1 hu2
      exact Finset.disjoint_left.mp hdisj (by simp at hu1 ⊢; exact hu1) (by simp at hu2 ⊢; exact hu2)
    · intro u hu1 hu3
      exact (Finset.mem_sdiff.mp (hcX' u hu3)).2 (Finset.mem_union_left _ (by simp [A] at hu1 ⊢; exact hu1))
    · intro u hu2 hu3
      exact (Finset.mem_sdiff.mp (hcX' u hu3)).2 (Finset.mem_union_right _ (by simp [B] at hu2 ⊢; exact hu2))
  have hinX_ge1 : ∀ u ∈ X', 1 ≤ inX u := by
    intro u _
    by_contra h0
    have hno : ∀ z ∈ X, ¬ D.adj z u := fun z hz hzu => by
      have hpos : 0 < inX u := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hzu⟩⟩
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (h.hin1 u)
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
      ⟨w, (Finset.mem_filter.mp hw).2⟩
    refine acyclicOn_no_dirCycle_in hX'acyc hc_ind.1 fun z hz => ?_
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzX => hno z hzX (hc_in z hz)⟩
  obtain ⟨f, hf⟩ := exists_topological_order_on hX'acyc
  let v : Fin n := (f ⟨0, by omega⟩).1
  let w : Fin n := (f ⟨1, by omega⟩).1
  have hvX' : v ∈ X' := (f ⟨0, by omega⟩).2
  have hwX' : w ∈ X' := (f ⟨1, by omega⟩).2
  have hvw : v ≠ w := fun heq => by have := f.injective (Subtype.ext heq); simp at this
  have hvin_eq : inX v = inDeg D v := by
    dsimp only [inX]; unfold inDeg; congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hzv
    by_contra hz_notX
    have hzX' : z ∈ X' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notX⟩
    let j := f.symm ⟨z, hzX'⟩
    have hfj : (f j).1 = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hzX'⟩)
    exact Nat.not_lt_zero j.val (hf j ⟨0, by omega⟩ (hfj.symm ▸ hzv))
  have hwin_ge : inDeg D w ≤ inX w + 1 := by
    have hsub : inNeighbors D w ⊆ (X.filter fun z => D.adj z w) ∪ {v} := by
      intro z hz
      have hzw : D.adj z w := (Finset.mem_filter.mp hz).2
      by_cases hzX : z ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzX, hzw⟩)
      · refine Finset.mem_union_right _ ?_
        have hzX' : z ∈ X' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzX⟩
        let j := f.symm ⟨z, hzX'⟩
        have hfj : (f j).1 = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hzX'⟩)
        have hlt : j.val < 1 := hf j ⟨1, by omega⟩ (hfj.symm ▸ hzw)
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
        simp only [Finset.mem_singleton, v, ← hfj, hj0]
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hc; exact hc
  have hv_ge3 : 3 ≤ inX v := by rw [hvin_eq]; exact h.inDeg_ge_three v
  have hw_ge2 : 2 ≤ inX w := by have := h.inDeg_ge_three w; omega
  have hv_Y_ge5 : v ∈ triVerts D → 5 ≤ inX v := fun hvY => by rw [hvin_eq]; exact h.inDeg_D_Y_ge_five hvY
  have hw_Y_ge4 : w ∈ triVerts D → 4 ≤ inX w := fun hwY => by have := h.inDeg_D_Y_ge_five hwY; omega
  let YX : Finset (Fin n) := triVerts D \ X
  have hYX_sub : YX ⊆ X' := fun z hz =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
  have hX_sub_Y : X ⊆ triVerts D := by
    intro z hz
    rcases Finset.mem_union.mp hz with hA | hB
    · simp only [A, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact (mem_triVerts_of_isTriangle hT1).1
      · exact (mem_triVerts_of_isTriangle hT1).2.1
      · exact (mem_triVerts_of_isTriangle hT1).2.2
    · simp only [B, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact (mem_triVerts_of_isTriangle hT2).1
      · exact (mem_triVerts_of_isTriangle hT2).2.1
      · exact (mem_triVerts_of_isTriangle hT2).2.2
  have hYX_ge3 : 3 ≤ YX.card := by
    have h9 : 9 ≤ (triVerts D).card := h.triVerts_card_ge_nine ⟨a₁, b₁, c₁, hT1⟩
    rw [Finset.card_sdiff_of_subset hX_sub_Y, hXcard]; omega
  have hYX_acyc : AcyclicOn D YX := acyclicOn_subset hYX_sub hX'acyc
  obtain ⟨g, hg⟩ := exists_topological_order_on hYX_acyc
  let a : Fin n := (g ⟨0, by omega⟩).1
  let b : Fin n := (g ⟨1, by omega⟩).1
  let c : Fin n := (g ⟨2, by omega⟩).1
  have haYX : a ∈ YX := (g ⟨0, by omega⟩).2
  have hbYX : b ∈ YX := (g ⟨1, by omega⟩).2
  have hcYX : c ∈ YX := (g ⟨2, by omega⟩).2
  have hab : a ≠ b := fun heq => by have := g.injective (Subtype.ext heq); simp at this
  have hac : a ≠ c := fun heq => by have := g.injective (Subtype.ext heq); simp at this
  have hbc : b ≠ c := fun heq => by have := g.injective (Subtype.ext heq); simp at this
  have ha_ge4 : 4 ≤ inX a := by
    have h4 := h.inDeg_Y_ge_four (Finset.mem_sdiff.mp haYX).1
    have hsub : ((triVerts D).filter fun z => D.adj z a) ⊆ X.filter fun z => D.adj z a := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzY, hza⟩
      refine Finset.mem_filter.mpr ⟨?_, hza⟩
      by_contra hz_notX
      have hzYX : z ∈ YX := Finset.mem_sdiff.mpr ⟨hzY, hz_notX⟩
      let j := g.symm ⟨z, hzYX⟩
      have hgj : (g j).1 = z := congrArg Subtype.val (g.apply_symm_apply ⟨z, hzYX⟩)
      exact Nat.not_lt_zero j.val (hg j ⟨0, by omega⟩ (hgj.symm ▸ hza))
    exact h4.trans (Finset.card_le_card hsub)
  have hb_ge3 : 3 ≤ inX b := by
    have h4 := h.inDeg_Y_ge_four (Finset.mem_sdiff.mp hbYX).1
    have hsub : ((triVerts D).filter fun z => D.adj z b) ⊆ (X.filter fun z => D.adj z b) ∪ {a} := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzY, hzb⟩
      by_cases hzX : z ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzX, hzb⟩)
      · refine Finset.mem_union_right _ ?_
        have hzYX : z ∈ YX := Finset.mem_sdiff.mpr ⟨hzY, hzX⟩
        let j := g.symm ⟨z, hzYX⟩
        have hgj : (g j).1 = z := congrArg Subtype.val (g.apply_symm_apply ⟨z, hzYX⟩)
        have hlt : j.val < 1 := hg j ⟨1, by omega⟩ (hgj.symm ▸ hzb)
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.val = 0 by omega)
        simp only [Finset.mem_singleton, a, ← hgj, hj0]
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hc
    change ((triVerts D).filter fun z => D.adj z b).card ≤ inX b + 1 at hc; omega
  have hc_ge2 : 2 ≤ inX c := by
    have h4 := h.inDeg_Y_ge_four (Finset.mem_sdiff.mp hcYX).1
    have hsub : ((triVerts D).filter fun z => D.adj z c) ⊆ (X.filter fun z => D.adj z c) ∪ {a, b} := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzY, hzc⟩
      by_cases hzX : z ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzX, hzc⟩)
      · refine Finset.mem_union_right _ ?_
        have hzYX : z ∈ YX := Finset.mem_sdiff.mpr ⟨hzY, hzX⟩
        let j := g.symm ⟨z, hzYX⟩
        have hgj : (g j).1 = z := congrArg Subtype.val (g.apply_symm_apply ⟨z, hzYX⟩)
        have hlt : j.val < 2 := hg j ⟨2, by omega⟩ (hgj.symm ▸ hzc)
        have hj01 : j.val = 0 ∨ j.val = 1 := by omega
        rcases hj01 with h0 | h1
        · have hj0 : j = ⟨0, by omega⟩ := Fin.ext h0
          simp only [Finset.mem_insert, Finset.mem_singleton, a, ← hgj, hj0, true_or]
        · have hj1 : j = ⟨1, by omega⟩ := Fin.ext h1
          simp only [Finset.mem_insert, Finset.mem_singleton, b, ← hgj, hj1, or_true]
    have hc' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_pair hab] at hc'
    change ((triVerts D).filter fun z => D.adj z c).card ≤ inX c + 2 at hc'; omega
  have hL_of_sub : ∀ K : Finset (Fin n), K ⊆ X' →
      (∑ u ∈ K, inX u) + (X'.card - K.card) ≤ L := by
    intro K hKX'
    have hdisjK : Disjoint K (X' \ K) := disjoint_sdiff_self_right
    have hunK : K ∪ (X' \ K) = X' := Finset.union_sdiff_of_subset hKX'
    have hsum_rem : (X' \ K).card ≤ ∑ u ∈ X' \ K, inX u := by
      calc (X' \ K).card = ∑ _u ∈ X' \ K, 1 := by simp
        _ ≤ ∑ u ∈ X' \ K, inX u := Finset.sum_le_sum fun u hu => hinX_ge1 u (Finset.mem_sdiff.mp hu).1
    have hLsplit : L = (∑ u ∈ K, inX u) + ∑ u ∈ X' \ K, inX u := by
      calc L = ∑ u ∈ K ∪ (X' \ K), inX u := by dsimp only [L]; rw [hunK]
        _ = (∑ u ∈ K, inX u) + ∑ u ∈ X' \ K, inX u := Finset.sum_union hdisjK
    rw [hLsplit, ← Finset.card_sdiff_of_subset hKX']; omega
  -- Step 4: Prove `n + 2 ≤ L` by splitting on `v ∈ triVerts D` and `w ∈ triVerts D`!
  have hL_ge : n + 2 ≤ L := by
    by_cases hvY : v ∈ triVerts D
    · by_cases hwY : w ∈ triVerts D
      · -- Case 1: Both `v, w ∈ Y`. Pick `u ∈ {a, b, c} \ {v, w}` (`inX u ≥ 2`).
        have hex_u : ∃ u : Fin n, u ∈ X' ∧ u ≠ v ∧ u ≠ w ∧ 2 ≤ inX u := by
          by_cases ha1 : a ≠ v ∧ a ≠ w
          · exact ⟨a, hYX_sub haYX, ha1.1, ha1.2, by omega⟩
          · by_cases hb1 : b ≠ v ∧ b ≠ w
            · exact ⟨b, hYX_sub hbYX, hb1.1, hb1.2, by omega⟩
            · by_cases hc1 : c ≠ v ∧ c ≠ w
              · exact ⟨c, hYX_sub hcYX, hc1.1, hc1.2, hc_ge2⟩
              · exfalso
                have hsub3 : ({a, b, c} : Finset (Fin n)) ⊆ {v, w} := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
                  rcases hz with hz | hz | hz <;> rw [hz]
                  · by_cases h1 : a = v; exact Or.inl h1; exact Or.inr (by_contra fun h2 => ha1 ⟨h1, h2⟩)
                  · by_cases h1 : b = v; exact Or.inl h1; exact Or.inr (by_contra fun h2 => hb1 ⟨h1, h2⟩)
                  · by_cases h1 : c = v; exact Or.inl h1; exact Or.inr (by_contra fun h2 => hc1 ⟨h1, h2⟩)
                have hc3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
                have hc2 : ({v, w} : Finset (Fin n)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
                have hle := Finset.card_le_card hsub3; omega
        obtain ⟨u, huX', huv, huw, hu_ge2⟩ := hex_u
        let K : Finset (Fin n) := {v, w, u}
        have hKX' : K ⊆ X' := by
          intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz <;> rw [hz]; exact hvX'; exact hwX'; exact huX'
        have hKcard : K.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hvw, huv.symm]), Finset.card_pair huw.symm]
        have hKsum : ∑ z ∈ K, inX z = inX v + inX w + inX u := by
          rw [Finset.sum_insert (by simp [hvw, huv.symm]), Finset.sum_pair huw.symm]; omega
        have hbound := hL_of_sub K hKX'
        rw [hKsum, hKcard, hX'card] at hbound
        have hv5 := hv_Y_ge5 hvY; have hw4 := hw_Y_ge4 hwY; omega
      · -- Case 2a: `v ∈ Y, w ∉ Y`. Pick two distinct `u₁, u₂ ∈ {a, b, c} \ {v}` with `inX u₁ + inX u₂ ≥ 5`!
        have hex_pair : ∃ u₁ u₂ : Fin n, u₁ ∈ X' ∧ u₂ ∈ X' ∧ u₁ ≠ u₂ ∧
            u₁ ≠ v ∧ u₂ ≠ v ∧ u₁ ≠ w ∧ u₂ ≠ w ∧ 5 ≤ inX u₁ + inX u₂ := by
          have haw : a ≠ w := fun heq => hwY (heq ▸ (Finset.mem_sdiff.mp haYX).1)
          have hbw : b ≠ w := fun heq => hwY (heq ▸ (Finset.mem_sdiff.mp hbYX).1)
          have hcw : c ≠ w := fun heq => hwY (heq ▸ (Finset.mem_sdiff.mp hcYX).1)
          by_cases hav : a = v
          · exact ⟨b, c, hYX_sub hbYX, hYX_sub hcYX, hbc, hav ▸ hab.symm, hav ▸ hac.symm, hbw, hcw, by omega⟩
          · by_cases hbv : b = v
            · exact ⟨a, c, hYX_sub haYX, hYX_sub hcYX, hac, hav, hbv ▸ hbc.symm, haw, hcw, by omega⟩
            · exact ⟨a, b, hYX_sub haYX, hYX_sub hbYX, hab, hav, hbv, haw, hbw, by omega⟩
        obtain ⟨u₁, u₂, hu1X', hu2X', hu12, hu1v, hu2v, hu1w, hu2w, hsum5⟩ := hex_pair
        let K : Finset (Fin n) := {v, w, u₁, u₂}
        have hKX' : K ⊆ X' := by
          intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz <;> rw [hz]; exact hvX'; exact hwX'; exact hu1X'; exact hu2X'
        have hKcard : K.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hvw, hu1v.symm, hu2v.symm]),
              Finset.card_insert_of_notMem (by simp [hu1w.symm, hu2w.symm]), Finset.card_pair hu12]
        have hKsum : ∑ z ∈ K, inX z = inX v + inX w + (inX u₁ + inX u₂) := by
          rw [Finset.sum_insert (by simp [hvw, hu1v.symm, hu2v.symm]),
              Finset.sum_insert (by simp [hu1w.symm, hu2w.symm]), Finset.sum_pair hu12]; omega
        have hbound := hL_of_sub K hKX'
        rw [hKsum, hKcard, hX'card] at hbound
        have hv5 := hv_Y_ge5 hvY; omega
    · by_cases hwY : w ∈ triVerts D
      · -- Case 2b: `v ∉ Y, w ∈ Y`.
        have hex_pair : ∃ u₁ u₂ : Fin n, u₁ ∈ X' ∧ u₂ ∈ X' ∧ u₁ ≠ u₂ ∧
            u₁ ≠ v ∧ u₂ ≠ v ∧ u₁ ≠ w ∧ u₂ ≠ w ∧ 5 ≤ inX u₁ + inX u₂ := by
          have hav : a ≠ v := fun heq => hvY (heq ▸ (Finset.mem_sdiff.mp haYX).1)
          have hbv : b ≠ v := fun heq => hvY (heq ▸ (Finset.mem_sdiff.mp hbYX).1)
          have hcv : c ≠ v := fun heq => hvY (heq ▸ (Finset.mem_sdiff.mp hcYX).1)
          by_cases haw : a = w
          · exact ⟨b, c, hYX_sub hbYX, hYX_sub hcYX, hbc, hbv, hcv, haw ▸ hab.symm, haw ▸ hac.symm, by omega⟩
          · by_cases hbw : b = w
            · exact ⟨a, c, hYX_sub haYX, hYX_sub hcYX, hac, hav, hcv, haw, hbw ▸ hbc.symm, by omega⟩
            · exact ⟨a, b, hYX_sub haYX, hYX_sub hbYX, hab, hav, hbv, haw, hbw, by omega⟩
        obtain ⟨u₁, u₂, hu1X', hu2X', hu12, hu1v, hu2v, hu1w, hu2w, hsum5⟩ := hex_pair
        let K : Finset (Fin n) := {v, w, u₁, u₂}
        have hKX' : K ⊆ X' := by
          intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz <;> rw [hz]; exact hvX'; exact hwX'; exact hu1X'; exact hu2X'
        have hKcard : K.card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hvw, hu1v.symm, hu2v.symm]),
              Finset.card_insert_of_notMem (by simp [hu1w.symm, hu2w.symm]), Finset.card_pair hu12]
        have hKsum : ∑ z ∈ K, inX z = inX v + inX w + (inX u₁ + inX u₂) := by
          rw [Finset.sum_insert (by simp [hvw, hu1v.symm, hu2v.symm]),
              Finset.sum_insert (by simp [hu1w.symm, hu2w.symm]), Finset.sum_pair hu12]; omega
        have hbound := hL_of_sub K hKX'
        rw [hKsum, hKcard, hX'card] at hbound
        have hw4 := hw_Y_ge4 hwY; omega
      · -- Case 3: Neither `v` nor `w` lies in `Y` (`{v, w, a, b, c}` are 5 distinct vertices in `X'`).
        have hav : a ≠ v := fun heq => hvY (heq ▸ (Finset.mem_sdiff.mp haYX).1)
        have hbv : b ≠ v := fun heq => hvY (heq ▸ (Finset.mem_sdiff.mp hbYX).1)
        have hcv : c ≠ v := fun heq => hvY (heq ▸ (Finset.mem_sdiff.mp hcYX).1)
        have haw : a ≠ w := fun heq => hwY (heq ▸ (Finset.mem_sdiff.mp haYX).1)
        have hbw : b ≠ w := fun heq => hwY (heq ▸ (Finset.mem_sdiff.mp hbYX).1)
        have hcw : c ≠ w := fun heq => hwY (heq ▸ (Finset.mem_sdiff.mp hcYX).1)
        let K : Finset (Fin n) := {v, w, a, b, c}
        have hKX' : K ⊆ X' := by
          intro z hz; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz | hz | hz | hz <;> rw [hz]
          · exact hvX'
          · exact hwX'
          · exact hYX_sub haYX
          · exact hYX_sub hbYX
          · exact hYX_sub hcYX
        have hKcard : K.card = 5 := by
          rw [Finset.card_insert_of_notMem (by simp [hvw, hav.symm, hbv.symm, hcv.symm]),
              Finset.card_insert_of_notMem (by simp [haw.symm, hbw.symm, hcw.symm]),
              Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
        have hKsum : ∑ z ∈ K, inX z = inX v + inX w + inX a + inX b + inX c := by
          rw [Finset.sum_insert (by simp [hvw, hav.symm, hbv.symm, hcv.symm]),
              Finset.sum_insert (by simp [haw.symm, hbw.symm, hcw.symm]),
              Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega
        have hbound := hL_of_sub K hKX'
        rw [hKsum, hKcard, hX'card] at hbound; omega
  change n + crossArcs D A B ≤ 22; omega

/-- Degree-sum lower bound in `MinCE`: given `S ⊆ triVerts D` and 3 distinct vertices `p₁, p₂, p₃ ∈ S`
with `inDeg` at least `d₁, d₂, d₃` (`5 ≤ d₁, d₂, d₃`),
`d₁ + d₂ + d₃ + 5 * (S.card - 3) + 3 * (n - S.card) ≤ 5 * n`, with exact equality characterization. -/
lemma MinCE.inDeg_sum_bound_three {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (S : Finset (Fin n)) (hSY : S ⊆ triVerts D)
    (p₁ p₂ p₃ : Fin n) (hp12 : p₁ ≠ p₂) (hp13 : p₁ ≠ p₃) (hp23 : p₂ ≠ p₃)
    (hp1S : p₁ ∈ S) (hp2S : p₂ ∈ S) (hp3S : p₃ ∈ S)
    {d₁ d₂ d₃ : ℕ} (hd1 : d₁ ≤ inDeg D p₁) (hd2 : d₂ ≤ inDeg D p₂) (hd3 : d₃ ≤ inDeg D p₃) :
    d₁ + d₂ + d₃ + 5 * (S.card - 3) + 3 * (n - S.card) ≤ 5 * n ∧
    (d₁ + d₂ + d₃ + 5 * (S.card - 3) + 3 * (n - S.card) = 5 * n →
      inDeg D p₁ = d₁ ∧ inDeg D p₂ = d₂ ∧ inDeg D p₃ = d₃ ∧
      (∀ v ∈ S, v ≠ p₁ → v ≠ p₂ → v ≠ p₃ → inDeg D v = 5) ∧
      (∀ v ∉ S, inDeg D v = 3)) := by
  let P : Finset (Fin n) := {p₁, p₂, p₃}
  have hPsub : P ⊆ S := by
    intro v hv; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv <;> rw [hv]; exact hp1S; exact hp2S; exact hp3S
  have hPcard : P.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]), Finset.card_pair hp23]
  let low : Fin n → ℕ := fun v =>
    if v = p₁ then d₁ else if v = p₂ then d₂ else if v = p₃ then d₃
    else if v ∈ S then 5 else 3
  have hlow_le : ∀ v : Fin n, low v ≤ inDeg D v := by
    intro v; dsimp only [low]
    split_ifs with h1 h2 h3 hvS
    · rw [h1]; exact hd1
    · rw [h2]; exact hd2
    · rw [h3]; exact hd3
    · exact h.inDeg_D_Y_ge_five (hSY hvS)
    · exact h.inDeg_ge_three v
  have hsum_in : ∑ v : Fin n, inDeg D v = 5 * n := by
    rw [sum_inDeg_eq_arcFinset_card, ← sum_outDeg_eq_arcFinset_card]
    rw [Finset.sum_congr rfl fun v _ => h.hout5 v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hsum_low : ∑ v : Fin n, low v = d₁ + d₂ + d₃ + 5 * (S.card - 3) + 3 * (n - S.card) := by
    have hdisj1 : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have hun1 : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hdisj2 : Disjoint P (S \ P) := disjoint_sdiff_self_right
    have hun2 : P ∪ (S \ P) = S := Finset.union_sdiff_of_subset hPsub
    have hsumP : ∑ v ∈ P, low v = d₁ + d₂ + d₃ := by
      rw [Finset.sum_insert (by simp [hp12, hp13]), Finset.sum_pair hp23]
      simp [low, hp12.symm, hp13.symm, hp23.symm]; omega
    have hsumSP : ∑ v ∈ S \ P, low v = 5 * (S.card - 3) := by
      have hcongr : ∀ v ∈ S \ P, low v = 5 := fun v hv => by
        rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvP⟩
        simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hvP
        simp [low, hvP.1, hvP.2.1, hvP.2.2, hvS]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff_of_subset hPsub, hPcard, smul_eq_mul]; omega
    have hsumRem : ∑ v ∈ Finset.univ \ S, low v = 3 * (n - S.card) := by
      have hcongr : ∀ v ∈ Finset.univ \ S, low v = 3 := fun v hv => by
        have hv_notS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        have h1 : v ≠ p₁ := fun heq => hv_notS (heq ▸ hp1S)
        have h2 : v ≠ p₂ := fun heq => hv_notS (heq ▸ hp2S)
        have h3 : v ≠ p₃ := fun heq => hv_notS (heq ▸ hp3S)
        simp [low, h1, h2, h3, hv_notS]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    have hsumS : ∑ v ∈ S, low v = d₁ + d₂ + d₃ + 5 * (S.card - 3) := by
      calc ∑ v ∈ S, low v = ∑ v ∈ P ∪ (S \ P), low v := by rw [hun2]
        _ = (∑ v ∈ P, low v) + ∑ v ∈ S \ P, low v := Finset.sum_union hdisj2
        _ = d₁ + d₂ + d₃ + 5 * (S.card - 3) := by rw [hsumP, hsumSP]
    calc ∑ v : Fin n, low v = ∑ v ∈ S ∪ (Finset.univ \ S), low v := by rw [hun1]
      _ = (∑ v ∈ S, low v) + ∑ v ∈ Finset.univ \ S, low v := Finset.sum_union hdisj1
      _ = d₁ + d₂ + d₃ + 5 * (S.card - 3) + 3 * (n - S.card) := by rw [hsumS, hsumRem]
  have hle : ∑ v : Fin n, low v ≤ ∑ v : Fin n, inDeg D v :=
    Finset.sum_le_sum fun v _ => hlow_le v
  refine ⟨by omega, fun heq => ?_⟩
  have hsum_eq : ∑ v : Fin n, low v = ∑ v : Fin n, inDeg D v := by omega
  have hall_eq : ∀ v : Fin n, low v = inDeg D v := fun v =>
    (Finset.sum_eq_sum_iff_of_le (fun u _ => hlow_le u)).mp hsum_eq v (Finset.mem_univ v)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hall_eq p₁; simp [low] at this; exact this.symm
  · have := hall_eq p₂; simp [low, hp12.symm] at this; exact this.symm
  · have := hall_eq p₃; simp [low, hp13.symm, hp23.symm] at this; exact this.symm
  · intro v hvS h1 h2 h3; have := hall_eq v; simp [low, h1, h2, h3, hvS] at this; exact this.symm
  · intro v hv_notS
    have h1 : v ≠ p₁ := fun heq => hv_notS (heq ▸ hp1S)
    have h2 : v ≠ p₂ := fun heq => hv_notS (heq ▸ hp2S)
    have h3 : v ≠ p₃ := fun heq => hv_notS (heq ▸ hp3S)
    have := hall_eq v; simp [low, h1, h2, h3, hv_notS] at this; exact this.symm

/-- Simpler degree-sum bound with a single high-in-degree vertex `p₁ ∈ S`. -/
lemma MinCE.inDeg_sum_bound_one {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (S : Finset (Fin n)) (hSY : S ⊆ triVerts D)
    (p₁ : Fin n) (hp1S : p₁ ∈ S) {d₁ : ℕ} (hd1 : d₁ ≤ inDeg D p₁) :
    d₁ + 5 * (S.card - 1) + 3 * (n - S.card) ≤ 5 * n := by
  let low : Fin n → ℕ := fun v => if v = p₁ then d₁ else if v ∈ S then 5 else 3
  have hlow_le : ∀ v : Fin n, low v ≤ inDeg D v := by
    intro v; dsimp only [low]; split_ifs with h1 hvS
    · rw [h1]; exact hd1
    · exact h.inDeg_D_Y_ge_five (hSY hvS)
    · exact h.inDeg_ge_three v
  have hsum_in : ∑ v : Fin n, inDeg D v = 5 * n := by
    rw [sum_inDeg_eq_arcFinset_card, ← sum_outDeg_eq_arcFinset_card]
    rw [Finset.sum_congr rfl fun v _ => h.hout5 v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hsum_low : ∑ v : Fin n, low v = d₁ + 5 * (S.card - 1) + 3 * (n - S.card) := by
    have hdisj1 : Disjoint S (Finset.univ \ S) := disjoint_sdiff_self_right
    have hun1 : S ∪ (Finset.univ \ S) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have h1 : low p₁ = d₁ := by simp [low]
    have h2 : ∑ v ∈ S.erase p₁, low v = 5 * (S.card - 1) := by
      have hc : ∀ v ∈ S.erase p₁, low v = 5 := fun v hv => by
        rcases Finset.mem_erase.mp hv with ⟨hne, hvS⟩; simp [low, hne, hvS]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_erase_of_mem hp1S, smul_eq_mul]; omega
    have h3 : ∑ v ∈ Finset.univ \ S, low v = 3 * (n - S.card) := by
      have hc : ∀ v ∈ Finset.univ \ S, low v = 3 := fun v hv => by
        have hv_notS := (Finset.mem_sdiff.mp hv).2
        have hne : v ≠ p₁ := fun heq => hv_notS (heq ▸ hp1S)
        simp [low, hne, hv_notS]
      rw [Finset.sum_congr rfl hc, Finset.sum_const,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
    have hsumS : ∑ v ∈ S, low v = d₁ + 5 * (S.card - 1) := by
      calc ∑ v ∈ S, low v = ∑ v ∈ insert p₁ (S.erase p₁), low v := by rw [Finset.insert_erase hp1S]
        _ = low p₁ + ∑ v ∈ S.erase p₁, low v := Finset.sum_insert (Finset.notMem_erase p₁ S)
        _ = d₁ + 5 * (S.card - 1) := by rw [h1, h2]
    calc ∑ v : Fin n, low v = ∑ v ∈ S ∪ (Finset.univ \ S), low v := by rw [hun1]
      _ = (∑ v ∈ S, low v) + ∑ v ∈ Finset.univ \ S, low v := Finset.sum_union hdisj1
      _ = d₁ + 5 * (S.card - 1) + 3 * (n - S.card) := by rw [hsumS, h3]
  have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hlow_le v
  omega

/-- Helper: `crossArcs D A B` is at least the cardinality of any subset of arcs between `A` and `B`. -/
lemma crossArcs_ge_of_subset {n : ℕ} {D : Digraph (Fin n)} {A B : Finset (Fin n)}
    (E : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, ((e.1 ∈ A ∧ e.2 ∈ B) ∨ (e.1 ∈ B ∧ e.2 ∈ A)) ∧ D.adj e.1 e.2) :
    E.card ≤ crossArcs D A B :=
  Finset.card_le_card fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, hE e he⟩

private lemma two_disjoint_setup {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (h2tri : HasTwoDisjointTriangles D) :
    ∃ x y z u x' y' z' : Fin n,
      IsTriangle D x y z ∧ IsTriangle D x' y' z' ∧
      Disjoint ({x, y, z} : Finset (Fin n)) {x', y', z'} ∧
      u ∉ ({x, y, z, x', y', z'} : Finset (Fin n)) ∧
      (∀ w : Fin n, D.adj u w ↔ w = x ∨ w = y ∨ w = z ∨ w = x' ∨ w = z') ∧
      D.adj y' u ∧ IsTriangle D u x' y' := by
  obtain ⟨a₀, b₀, c₀, a₁, b₁, c₁, hTa, hTb, hdisj_ab⟩ := h2tri
  let U0 : Finset (Fin n) := {a₀, b₀, c₀} ∪ {a₁, b₁, c₁}
  let R0 : Finset (Fin n) := Finset.univ \ U0
  have hR0_acyc : AcyclicOn D R0 := by
    intro c hc
    obtain ⟨hcD, hcR⟩ := lift_dirCycle_from_induce hc
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple hTa.isDirCycle hTb.isDirCycle hcD ?_ ?_ ?_)
    · intro v hv1 hv2
      exact Finset.disjoint_left.mp hdisj_ab (by simp at hv1 ⊢; exact hv1) (by simp at hv2 ⊢; exact hv2)
    · intro v hv1 hv3
      exact (Finset.mem_sdiff.mp (hcR v hv3)).2 (Finset.mem_union_left _ (by simp at hv1 ⊢; exact hv1))
    · intro v hv2 hv3
      exact (Finset.mem_sdiff.mp (hcR v hv3)).2 (Finset.mem_union_right _ (by simp at hv2 ⊢; exact hv2))
  have hU0_card : U0.card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj_ab,
        Finset.card_insert_of_notMem (by simp [hTa.1, hTa.2.2.1.symm]), Finset.card_pair hTa.2.1,
        Finset.card_insert_of_notMem (by simp [hTb.1, hTb.2.2.1.symm]), Finset.card_pair hTb.2.1]
  have hn11 := h.card_ge_eleven
  have hR0_ne : R0.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU0_card]; omega)
  obtain ⟨u, huR0, hu_sink⟩ := exists_sink_on hR0_acyc hR0_ne
  have hu_notU : u ∉ U0 := (Finset.mem_sdiff.mp huR0).2
  have hu_sub : outNeighbors D u ⊆ U0 := fun w hw => by
    by_contra hw_not
    exact hu_sink w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not⟩) (Finset.mem_filter.mp hw).2
  have hmiss_card : (U0 \ outNeighbors D u).card = 1 := by
    rw [Finset.card_sdiff_of_subset hu_sub, hU0_card]; have h5 : (outNeighbors D u).card = 5 := h.hout5 u; omega
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hmiss_card
  have hm_U : m ∈ U0 := (Finset.mem_sdiff.mp (by rw [hm_eq]; exact Finset.mem_singleton_self m)).1
  have hu_out_iff : ∀ w : Fin n, D.adj u w ↔ w ∈ U0 ∧ w ≠ m := by
    intro w
    have heq : outNeighbors D u = U0.erase m := by
      ext q; constructor
      · intro hq
        have hqU := hu_sub hq
        have hqm : q ≠ m := fun heq => (Finset.mem_sdiff.mp (by rw [hm_eq]; exact Finset.mem_singleton_self m)).2 (heq ▸ hq)
        exact Finset.mem_erase.mpr ⟨hqm, hqU⟩
      · intro hq
        rcases Finset.mem_erase.mp hq with ⟨hqm, hqU⟩
        by_contra hq_not
        have hmem : q ∈ U0 \ outNeighbors D u := Finset.mem_sdiff.mpr ⟨hqU, hq_not⟩
        rw [hm_eq, Finset.mem_singleton] at hmem; exact hqm hmem
    have hmem : w ∈ outNeighbors D u ↔ w ∈ U0.erase m := by rw [heq]
    simpa [outNeighbors, Finset.mem_erase, and_comm] using hmem
  have hmu : D.adj m u := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (h.hin1 u)
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
      ⟨w₀, (Finset.mem_filter.mp hw₀).2⟩
    have hex_U : ∃ w ∈ c, w ∈ U0 := by
      by_contra hno; push Not at hno
      exact acyclicOn_no_dirCycle_in hR0_acyc hc_ind.1 fun w hw =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hno w hw⟩
    obtain ⟨w, hwc, hwU⟩ := hex_U
    have hwu : D.adj w u := hc_in w hwc
    have hwm : w = m := by
      by_contra hne
      exact h.hori u w ((hu_out_iff w).mpr ⟨hwU, hne⟩) hwu
    exact hwm ▸ hwu
  have hbuild : ∀ p₁ p₂ p₃ q₁ q₂ q₃ : Fin n,
      IsTriangle D p₁ p₂ p₃ → IsTriangle D q₁ q₂ q₃ →
      Disjoint ({p₁, p₂, p₃} : Finset (Fin n)) {q₁, q₂, q₃} →
      U0 = {p₁, p₂, p₃} ∪ {q₁, q₂, q₃} → m = q₂ →
      ∃ x y z u' x' y' z' : Fin n,
        IsTriangle D x y z ∧ IsTriangle D x' y' z' ∧
        Disjoint ({x, y, z} : Finset (Fin n)) {x', y', z'} ∧
        u' ∉ ({x, y, z, x', y', z'} : Finset (Fin n)) ∧
        (∀ w : Fin n, D.adj u' w ↔ w = x ∨ w = y ∨ w = z ∨ w = x' ∨ w = z') ∧
        D.adj y' u' ∧ IsTriangle D u' x' y' := by
    intro p₁ p₂ p₃ q₁ q₂ q₃ hTp hTq hdpq hUeq hmq2
    have hq2_not_p : q₂ ∉ ({p₁, p₂, p₃} : Finset (Fin n)) :=
      Finset.disjoint_right.mp hdpq (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq2_not_p
    have hu_out' : ∀ w : Fin n, D.adj u w ↔ w = p₁ ∨ w = p₂ ∨ w = p₃ ∨ w = q₁ ∨ w = q₃ := by
      intro w; rw [hu_out_iff w, hUeq, hmq2]
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(h1 | h1 | h1) | (h1 | h1 | h1), hne⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
        · exact (hne h1).elim
        · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
      · rintro (h1 | h1 | h1 | h1 | h1)
        · exact ⟨Or.inl (Or.inl h1), h1 ▸ Ne.symm hq2_not_p.1⟩
        · exact ⟨Or.inl (Or.inr (Or.inl h1)), h1 ▸ Ne.symm hq2_not_p.2.1⟩
        · exact ⟨Or.inl (Or.inr (Or.inr h1)), h1 ▸ Ne.symm hq2_not_p.2.2⟩
        · exact ⟨Or.inr (Or.inl h1), h1 ▸ hTq.1⟩
        · exact ⟨Or.inr (Or.inr (Or.inr h1)), h1 ▸ hTq.2.1.symm⟩
    have huq1 : D.adj u q₁ := (hu_out' q₁).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hq2u : D.adj q₂ u := hmq2 ▸ hmu
    refine ⟨p₁, p₂, p₃, u, q₁, q₂, q₃, hTp, hTq, hdpq, ?_, hu_out', hq2u,
      isTriangle_of_adj huq1 hTq.2.2.2.1 hq2u⟩
    intro hu6
    apply hu_notU; rw [hUeq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu6
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases hu6 with h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl h1))
    · exact Or.inl (Or.inr (Or.inr h1))
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h1))
  have hrot2_eq : ∀ p q r : Fin n, ({r, p, q} : Finset (Fin n)) = {p, q, r} := fun p q r => by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
           fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
  have hrot1_eq : ∀ p q r : Fin n, ({q, r, p} : Finset (Fin n)) = {p, q, r} := fun p q r => by
    ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
           fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩
  rcases Finset.mem_union.mp hm_U with hmA | hmB
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmA
    rcases hmA with hm | hm | hm
    · exact hbuild a₁ b₁ c₁ c₀ a₀ b₀ hTb hTa.rot2 (by rw [hrot2_eq a₀ b₀ c₀]; exact hdisj_ab.symm)
        (by rw [hrot2_eq a₀ b₀ c₀]; exact Finset.union_comm _ _) hm
    · exact hbuild a₁ b₁ c₁ a₀ b₀ c₀ hTb hTa hdisj_ab.symm (Finset.union_comm _ _) hm
    · exact hbuild a₁ b₁ c₁ b₀ c₀ a₀ hTb hTa.rot1 (by rw [hrot1_eq a₀ b₀ c₀]; exact hdisj_ab.symm)
        (by rw [hrot1_eq a₀ b₀ c₀]; exact Finset.union_comm _ _) hm
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmB
    rcases hmB with hm | hm | hm
    · exact hbuild a₀ b₀ c₀ c₁ a₁ b₁ hTa hTb.rot2 (by rw [hrot2_eq a₁ b₁ c₁]; exact hdisj_ab)
        (by rw [hrot2_eq a₁ b₁ c₁]) hm
    · exact hbuild a₀ b₀ c₀ a₁ b₁ c₁ hTa hTb hdisj_ab rfl hm
    · exact hbuild a₀ b₀ c₀ b₁ c₁ a₁ hTa hTb.rot1 (by rw [hrot1_eq a₁ b₁ c₁]; exact hdisj_ab)
        (by rw [hrot1_eq a₁ b₁ c₁]) hm

/-- **Subsection 4.2b (Two Disjoint Triangles ⇒ `False`):**
No minimal counterexample `MinCE n D` can contain two vertex-disjoint directed triangles. -/
theorem MinCE.two_disjoint_triangles_false {n : ℕ} {D : Digraph (Fin n)} (h : MinCE n D)
    (h2tri : HasTwoDisjointTriangles D) : False := by
  obtain ⟨x0, y0, z0, u, x', y', z', hT0, hT', hdisj0, hu_not6, hu_out, hy'u, hT1⟩ :=
    two_disjoint_setup h h2tri
  have hdisj_T0_T1 : Disjoint ({x0, y0, z0} : Finset (Fin n)) {u, x', y'} := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv2 with hv | hv | hv
    · apply hu_not6; rw [← hv]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 ⊢
      rcases hv1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · exact Finset.disjoint_left.mp hdisj0 hv1 (by simp [hv])
    · exact Finset.disjoint_left.mp hdisj0 hv1 (by simp [hv])
  -- Corollary 5 on `T0` and `T1` gives an arc from `T0` to `T1`, hence `crossArcs D T0 T1 ≥ 4`, hence `n ≤ 18`!
  have hcor5_arc : ∃ w₀ : Fin n, (w₀ = x0 ∨ w₀ = y0 ∨ w₀ = z0) ∧ (D.adj w₀ x' ∨ D.adj w₀ y') := by
    have hdisj_list : ∀ v, v ∈ [x0, y0, z0] → v ∉ [u, x', y'] := fun v hv1 hv2 =>
      Finset.disjoint_left.mp hdisj_T0_T1 (by simp at hv1 ⊢; exact hv1) (by simp at hv2 ⊢; exact hv2)
    obtain ⟨w₀, hw₀, q, hq, hw₀q⟩ := h.exists_arc_between_disjoint_induced hT0.isDirCycle
      (hT1.isInducedDirCycle h.hori) hdisj_list
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw₀ hq
    have huw₀ : D.adj u w₀ := (hu_out w₀).mpr (by
      rcases hw₀ with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1)))
    rcases hq with hq | hq | hq
    · exact (h.hori u w₀ huw₀ (hq ▸ hw₀q)).elim
    · exact ⟨w₀, hw₀, Or.inl (hq ▸ hw₀q)⟩
    · exact ⟨w₀, hw₀, Or.inr (hq ▸ hw₀q)⟩
  have hn_le_18 : n ≤ 18 := by
    obtain ⟨w₀, hw₀, hwx' | hwy'⟩ := hcor5_arc
    · let E4 : Finset (Fin n × Fin n) := {(u, x0), (u, y0), (u, z0), (w₀, x')}
      have hne_u : w₀ ≠ u := fun heq => hu_not6 (by
        rw [← heq]; rcases hw₀ with h1 | h1 | h1 <;> simp [h1])
      have hE4_card : E4.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hT0.1, hT0.2.2.1.symm, hne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hT0.2.1, hne_u.symm]),
            Finset.card_pair (by intro heq; exact hne_u (Prod.mk.inj heq).1.symm)]
      have hE4_le : 4 ≤ crossArcs D {x0, y0, z0} {u, x', y'} := by
        rw [← hE4_card]
        refine crossArcs_ge_of_subset E4 fun e he => ?_
        simp only [E4, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr ⟨by simp, by simp⟩, (hu_out x0).mpr (Or.inl rfl)⟩
        · exact ⟨Or.inr ⟨by simp, by simp⟩, (hu_out y0).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Or.inr ⟨by simp, by simp⟩, (hu_out z0).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨Or.inl ⟨by simp [hw₀], by simp⟩, hwx'⟩
      have h12 := h.card_add_crossArcs_le_22 hT0 hT1 hdisj_T0_T1
      omega
    · let E4 : Finset (Fin n × Fin n) := {(u, x0), (u, y0), (u, z0), (w₀, y')}
      have hne_u : w₀ ≠ u := fun heq => hu_not6 (by
        rw [← heq]; rcases hw₀ with h1 | h1 | h1 <;> simp [h1])
      have hE4_card : E4.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hT0.1, hT0.2.2.1.symm, hne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hT0.2.1, hne_u.symm]),
            Finset.card_pair (by intro heq; exact hne_u (Prod.mk.inj heq).1.symm)]
      have hE4_le : 4 ≤ crossArcs D {x0, y0, z0} {u, x', y'} := by
        rw [← hE4_card]
        refine crossArcs_ge_of_subset E4 fun e he => ?_
        simp only [E4, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr ⟨by simp, by simp⟩, (hu_out x0).mpr (Or.inl rfl)⟩
        · exact ⟨Or.inr ⟨by simp, by simp⟩, (hu_out y0).mpr (Or.inr (Or.inl rfl))⟩
        · exact ⟨Or.inr ⟨by simp, by simp⟩, (hu_out z0).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        · exact ⟨Or.inl ⟨by simp [hw₀], by simp⟩, hwy'⟩
      have h12 := h.card_add_crossArcs_le_22 hT0 hT1 hdisj_T0_T1
      omega
  -- Step 2: Topological order on acyclic `X' := univ \ (T0 ∪ T1)`. Pick dominators `a₁, a₂, a₃` of `T₁`,
  -- ordered so `rank a₁ < rank a₂, rank a₃`; rotate `T0` to `[x, y, z]` so `z → a₁`!
  let X1 : Finset (Fin n) := {x0, y0, z0} ∪ {u, x', y'}
  let X1' : Finset (Fin n) := Finset.univ \ X1
  have hX1'_acyc : AcyclicOn D X1' := by
    intro c hc
    obtain ⟨hcD, hcX⟩ := lift_dirCycle_from_induce hc
    refine h.hno3 (hasKDisjointDirCycles_three_of_triple hT0.isDirCycle hT1.isDirCycle hcD ?_ ?_ ?_)
    · intro v hv1 hv2
      exact Finset.disjoint_left.mp hdisj_T0_T1 (by simp at hv1 ⊢; exact hv1) (by simp at hv2 ⊢; exact hv2)
    · intro v hv1 hv3
      exact (Finset.mem_sdiff.mp (hcX v hv3)).2 (Finset.mem_union_left _ (by simp at hv1 ⊢; exact hv1))
    · intro v hv2 hv3
      exact (Finset.mem_sdiff.mp (hcX v hv3)).2 (Finset.mem_union_right _ (by simp at hv2 ⊢; exact hv2))
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic X1'.card (D.induce X1') (Fintype.card_coe X1') hX1'_acyc
  let rk : Fin n → ℕ := fun v => if hv : v ∈ X1' then (ord ⟨v, hv⟩).val else n + 100
  have hrk_lt : ∀ v w : Fin n, v ∈ X1' → w ∈ X1' → D.adj v w → rk v < rk w := fun v w hv hw hvw => by
    simp only [rk, hv, hw, ↓reduceDIte]
    exact hord ⟨v, hv⟩ ⟨w, hw⟩ hvw
  have hrk_inj : ∀ v w : Fin n, v ∈ X1' → w ∈ X1' → rk v = rk w → v = w := fun v w hv hw heq => by
    simp only [rk, hv, hw, ↓reduceDIte] at heq
    exact congrArg Subtype.val (ord.injective (Fin.ext heq))
  -- Pick 3 distinct dominators `a₁, a₂, a₃` of `T₁ = [u, x', y']`, with `a₁` minimizing `rk`.
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23, hdp1, hdp2, hdp3⟩ := h.exists_three_doms hT1
  have hdomT1_X1' : ∀ d : Fin n, d ≠ u → d ≠ x' → d ≠ y' → D.adj d u → d ∈ X1' := fun d hdu hdx' hdy' hdu_adj => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ d, fun hdX => ?_⟩
    rcases Finset.mem_union.mp hdX with hdT0 | hdT1
    · refine h.hori u d ((hu_out d).mpr ?_) hdu_adj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hdT0
      rcases hdT0 with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT1
      rcases hdT1 with h1 | h1 | h1; exact hdu h1; exact hdx' h1; exact hdy' h1
  have hd1X' : d₁ ∈ X1' := hdomT1_X1' d₁ hdp1.1 hdp1.2.1 hdp1.2.2.1 hdp1.2.2.2.1
  have hd2X' : d₂ ∈ X1' := hdomT1_X1' d₂ hdp2.1 hdp2.2.1 hdp2.2.2.1 hdp2.2.2.2.1
  have hd3X' : d₃ ∈ X1' := hdomT1_X1' d₃ hdp3.1 hdp3.2.1 hdp3.2.2.1 hdp3.2.2.2.1
  have hex_a123 : ∃ a₁ a₂ a₃ : Fin n, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧
      a₁ ∈ X1' ∧ a₂ ∈ X1' ∧ a₃ ∈ X1' ∧
      rk a₁ < rk a₂ ∧ rk a₁ < rk a₃ ∧
      (D.adj a₁ u ∧ D.adj a₁ x' ∧ D.adj a₁ y') ∧
      (D.adj a₂ u ∧ D.adj a₂ x' ∧ D.adj a₂ y') ∧
      (D.adj a₃ u ∧ D.adj a₃ x' ∧ D.adj a₃ y') := by
    have hne12 : rk d₁ ≠ rk d₂ := fun heq => hd12 (hrk_inj d₁ d₂ hd1X' hd2X' heq)
    have hne13 : rk d₁ ≠ rk d₃ := fun heq => hd13 (hrk_inj d₁ d₃ hd1X' hd3X' heq)
    have hne23 : rk d₂ ≠ rk d₃ := fun heq => hd23 (hrk_inj d₂ d₃ hd2X' hd3X' heq)
    by_cases h12 : rk d₁ < rk d₂
    · by_cases h13 : rk d₁ < rk d₃
      · exact ⟨d₁, d₂, d₃, hd12, hd13, hd23, hd1X', hd2X', hd3X', h12, h13,
          hdp1.2.2.2, hdp2.2.2.2, hdp3.2.2.2⟩
      · exact ⟨d₃, d₁, d₂, hd13.symm, hd23.symm, hd12, hd3X', hd1X', hd2X', by omega, by omega,
          hdp3.2.2.2, hdp1.2.2.2, hdp2.2.2.2⟩
    · by_cases h23 : rk d₂ < rk d₃
      · exact ⟨d₂, d₁, d₃, hd12.symm, hd23, hd13, hd2X', hd1X', hd3X', by omega, h23,
          hdp2.2.2.2, hdp1.2.2.2, hdp3.2.2.2⟩
      · exact ⟨d₃, d₁, d₂, hd13.symm, hd23.symm, hd12, hd3X', hd1X', hd2X', by omega, by omega,
          hdp3.2.2.2, hdp1.2.2.2, hdp2.2.2.2⟩
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, ha1X', ha2X', ha3X', hrk12, hrk13,
    ⟨ha1u, ha1x', ha1y'⟩, ⟨ha2u, ha2x', ha2y'⟩, ⟨ha3u, ha3x', ha3y'⟩⟩ := hex_a123
  -- `a₁` has an in-neighbor in `{x0, y0, z0}` (since `C_{a₁}` cannot lie in `X1'` and cannot hit `T₁`).
  -- Rotate `T0 = [x0, y0, z0]` to `T = [x, y, z]` so that `D.adj z a₁`!
  have ha1_in_T0 : ∃ v : Fin n, (v = x0 ∨ v = y0 ∨ v = z0) ∧ D.adj v a₁ := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (h.hin1 a₁)
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
      ⟨w₀, (Finset.mem_filter.mp hw₀).2⟩
    have hex_X : ∃ v ∈ c, v ∈ X1 := by
      by_contra hno; push Not at hno
      exact acyclicOn_no_dirCycle_in hX1'_acyc hc_ind.1 fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hno v hv⟩
    obtain ⟨v, hvc, hvX⟩ := hex_X
    have hva1 : D.adj v a₁ := hc_in v hvc
    rcases Finset.mem_union.mp hvX with hvT0 | hvT1
    · exact ⟨v, by simp at hvT0; exact hvT0, hva1⟩
    · exfalso; simp only [Finset.mem_insert, Finset.mem_singleton] at hvT1
      rcases hvT1 with hv | hv | hv
      · exact h.hori a₁ u ha1u (hv ▸ hva1)
      · exact h.hori a₁ x' ha1x' (hv ▸ hva1)
      · exact h.hori a₁ y' ha1y' (hv ▸ hva1)
  have hex_rot : ∃ x y z : Fin n, IsTriangle D x y z ∧ D.adj z a₁ ∧
      ({x, y, z} : Finset (Fin n)) = {x0, y0, z0} := by
    obtain ⟨v, hv0, hva1⟩ := ha1_in_T0
    rcases hv0 with hv | hv | hv
    · exact ⟨y0, z0, x0, hT0.rot1, hv ▸ hva1, by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
               fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩
    · exact ⟨z0, x0, y0, hT0.rot2, hv ▸ hva1, by
        ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
               fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩⟩
    · exact ⟨x0, y0, z0, hT0, hv ▸ hva1, rfl⟩
  obtain ⟨x, y, z, hT, hza1, hTeq0⟩ := hex_rot
  have hu_out' : ∀ w : Fin n, D.adj u w ↔ w = x ∨ w = y ∨ w = z ∨ w = x' ∨ w = z' := by
    intro w; rw [hu_out w]
    have hmem : w ∈ ({x, y, z} : Finset (Fin n)) ↔ w ∈ ({x0, y0, z0} : Finset (Fin n)) := by rw [hTeq0]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    constructor
    · rintro (h1 | h1 | h1 | h1 | h1)
      · rcases hmem.mpr (Or.inl h1) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases hmem.mpr (Or.inr (Or.inl h1)) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases hmem.mpr (Or.inr (Or.inr h1)) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
    · rintro (h1 | h1 | h1 | h1 | h1)
      · rcases hmem.mp (Or.inl h1) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases hmem.mp (Or.inr (Or.inl h1)) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · rcases hmem.mp (Or.inr (Or.inr h1)) with h2 | h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))
  have hux : D.adj u x := (hu_out' x).mpr (Or.inl rfl)
  have huy : D.adj u y := (hu_out' y).mpr (Or.inr (Or.inl rfl))
  have huz : D.adj u z := (hu_out' z).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hux' : D.adj u x' := (hu_out' x').mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have huz' : D.adj u z' := (hu_out' z').mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hdisj_T_T1 : Disjoint ({x, y, z} : Finset (Fin n)) {u, x', y'} := hTeq0.symm ▸ hdisj_T0_T1
  have hdisj_T_T' : Disjoint ({x, y, z} : Finset (Fin n)) {x', y', z'} := hTeq0.symm ▸ hdisj0
  have hX1_eq : X1 = {x, y, z} ∪ {u, x', y'} := by dsimp only [X1]; rw [hTeq0]
  -- Step 3: `T₂ := [u, z, a₁]`, dominated by `a₄, a₅, a₆ ∈ X1'` with `rk a₄ < rk a₅, rk a₆` and `rk a₄, a₅, a₆ < rk a₁`!
  have hT2 : IsTriangle D u z a₁ := isTriangle_of_adj huz hza1 ha1u
  obtain ⟨e₁, e₂, e₃, he12, he13, he23, hep1, hep2, hep3⟩ := h.exists_three_doms hT2
  have hdomT2_X1' : ∀ e : Fin n, e ≠ u → e ≠ z → e ≠ a₁ → D.adj e u → D.adj e a₁ → e ∈ X1' := by
    intro e heu _ _ heu_adj hea1_adj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, fun heX => ?_⟩
    rw [hX1_eq] at heX
    rcases Finset.mem_union.mp heX with heT | heT1
    · refine h.hori u e ((hu_out' e).mpr ?_) heu_adj
      simp only [Finset.mem_insert, Finset.mem_singleton] at heT
      rcases heT with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h1))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at heT1
      rcases heT1 with h1 | h1 | h1
      · exact heu h1
      · exact h.hori a₁ x' ha1x' (h1 ▸ hea1_adj)
      · exact h.hori a₁ y' ha1y' (h1 ▸ hea1_adj)
  have he1X' : e₁ ∈ X1' := hdomT2_X1' e₁ hep1.1 hep1.2.1 hep1.2.2.1 hep1.2.2.2.1 hep1.2.2.2.2.2
  have he2X' : e₂ ∈ X1' := hdomT2_X1' e₂ hep2.1 hep2.2.1 hep2.2.2.1 hep2.2.2.2.1 hep2.2.2.2.2.2
  have he3X' : e₃ ∈ X1' := hdomT2_X1' e₃ hep3.1 hep3.2.1 hep3.2.2.1 hep3.2.2.2.1 hep3.2.2.2.2.2
  have hex_a456 : ∃ a₄ a₅ a₆ : Fin n, a₄ ≠ a₅ ∧ a₄ ≠ a₆ ∧ a₅ ≠ a₆ ∧
      a₄ ∈ X1' ∧ a₅ ∈ X1' ∧ a₆ ∈ X1' ∧
      rk a₄ < rk a₅ ∧ rk a₄ < rk a₆ ∧
      (D.adj a₄ u ∧ D.adj a₄ z ∧ D.adj a₄ a₁) ∧
      (D.adj a₅ u ∧ D.adj a₅ z ∧ D.adj a₅ a₁) ∧
      (D.adj a₆ u ∧ D.adj a₆ z ∧ D.adj a₆ a₁) := by
    have hne12 : rk e₁ ≠ rk e₂ := fun heq => he12 (hrk_inj e₁ e₂ he1X' he2X' heq)
    have hne13 : rk e₁ ≠ rk e₃ := fun heq => he13 (hrk_inj e₁ e₃ he1X' he3X' heq)
    have hne23 : rk e₂ ≠ rk e₃ := fun heq => he23 (hrk_inj e₂ e₃ he2X' he3X' heq)
    by_cases h12 : rk e₁ < rk e₂
    · by_cases h13 : rk e₁ < rk e₃
      · exact ⟨e₁, e₂, e₃, he12, he13, he23, he1X', he2X', he3X', h12, h13,
          hep1.2.2.2, hep2.2.2.2, hep3.2.2.2⟩
      · exact ⟨e₃, e₁, e₂, he13.symm, he23.symm, he12, he3X', he1X', he2X', by omega, by omega,
          hep3.2.2.2, hep1.2.2.2, hep2.2.2.2⟩
    · by_cases h23 : rk e₂ < rk e₃
      · exact ⟨e₂, e₁, e₃, he12.symm, he23, he13, he2X', he1X', he3X', by omega, h23,
          hep2.2.2.2, hep1.2.2.2, hep3.2.2.2⟩
      · exact ⟨e₃, e₁, e₂, he13.symm, he23.symm, he12, he3X', he1X', he2X', by omega, by omega,
          hep3.2.2.2, hep1.2.2.2, hep2.2.2.2⟩
  obtain ⟨a₄, a₅, a₆, ha45, ha46, ha56, ha4X', ha5X', ha6X', hrk45, hrk46,
    ⟨ha4u, ha4z, ha4a1⟩, ⟨ha5u, ha5z, ha5a1⟩, ⟨ha6u, ha6z, ha6a1⟩⟩ := hex_a456
  have hrk41 : rk a₄ < rk a₁ := hrk_lt a₄ a₁ ha4X' ha1X' ha4a1
  have hrk51 : rk a₅ < rk a₁ := hrk_lt a₅ a₁ ha5X' ha1X' ha5a1
  have hrk61 : rk a₆ < rk a₁ := hrk_lt a₆ a₁ ha6X' ha1X' ha6a1
  -- Assemble the 13 pairwise distinct vertices `F13 := {x, y, z, u, x', y', z', a₁, a₂, a₃, a₄, a₅, a₆} ⊆ Y`!
  have hz'_X1' : z' ∈ X1' := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z', fun hzX => ?_⟩
    rw [hX1_eq] at hzX
    rcases Finset.mem_union.mp hzX with h1 | h2
    · exact Finset.disjoint_left.mp hdisj_T_T' h1 (by simp)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 | h2
      · exact D.loopless u (h2 ▸ huz')
      · exact hT'.2.2.1 h2
      · exact hT'.2.1.symm h2
  have hX1_card : X1.card = 6 := by
    rw [hX1_eq, Finset.card_union_of_disjoint hdisj_T_T1,
        Finset.card_insert_of_notMem (by simp [hT.1, hT.2.2.1.symm]), Finset.card_pair hT.2.1,
        Finset.card_insert_of_notMem (by simp [hT1.1, hT1.2.2.1.symm]), Finset.card_pair hT1.2.1]
  let A16 : Finset (Fin n) := {a₁, a₂, a₃, a₄, a₅, a₆}
  have hA16_sub_X1' : A16 ⊆ X1' := by
    intro v hv; simp only [A16, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with hv | hv | hv | hv | hv | hv <;> rw [hv]
    · exact ha1X'
    · exact ha2X'
    · exact ha3X'
    · exact ha4X'
    · exact ha5X'
    · exact ha6X'
  have hA16_card : A16.card = 6 := by
    have h14 : a₁ ≠ a₄ := fun heq => by rw [heq] at hrk41; omega
    have h15 : a₁ ≠ a₅ := fun heq => by rw [heq] at hrk51; omega
    have h16 : a₁ ≠ a₆ := fun heq => by rw [heq] at hrk61; omega
    have h24 : a₂ ≠ a₄ := fun heq => by rw [heq] at hrk12; omega
    have h25 : a₂ ≠ a₅ := fun heq => by rw [heq] at hrk12; omega
    have h26 : a₂ ≠ a₆ := fun heq => by rw [heq] at hrk12; omega
    have h34 : a₃ ≠ a₄ := fun heq => by rw [heq] at hrk13; omega
    have h35 : a₃ ≠ a₅ := fun heq => by rw [heq] at hrk13; omega
    have h36 : a₃ ≠ a₆ := fun heq => by rw [heq] at hrk13; omega
    rw [Finset.card_insert_of_notMem (by simp [ha12, ha13, h14, h15, h16]),
        Finset.card_insert_of_notMem (by simp [ha23, h24, h25, h26]),
        Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
        Finset.card_insert_of_notMem (by simp [ha45, ha46]), Finset.card_pair ha56]
  have hz'_not_A16 : z' ∉ A16 := by
    intro hzA; simp only [A16, Finset.mem_insert, Finset.mem_singleton] at hzA
    rcases hzA with hz | hz | hz | hz | hz | hz <;> rw [hz] at huz'
    · exact h.hori u a₁ huz' ha1u
    · exact h.hori u a₂ huz' ha2u
    · exact h.hori u a₃ huz' ha3u
    · exact h.hori u a₄ huz' ha4u
    · exact h.hori u a₅ huz' ha5u
    · exact h.hori u a₆ huz' ha6u
  let F13 : Finset (Fin n) := insert z' (X1 ∪ A16)
  have hdisj_X1_A16 : Disjoint X1 A16 := by
    rw [Finset.disjoint_left]; intro v hvX hvA
    exact (Finset.mem_sdiff.mp (hA16_sub_X1' hvA)).2 hvX
  have hz'_not_X1A16 : z' ∉ X1 ∪ A16 := by
    rw [Finset.mem_union]; push Not
    exact ⟨(Finset.mem_sdiff.mp hz'_X1').2, hz'_not_A16⟩
  have hF13_card : F13.card = 13 := by
    rw [Finset.card_insert_of_notMem hz'_not_X1A16, Finset.card_union_of_disjoint hdisj_X1_A16,
        hX1_card, hA16_card]
  have hF13_sub_Y : F13 ⊆ triVerts D := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · exact (mem_triVerts_of_isTriangle hT').2.2
    · rcases Finset.mem_union.mp hv2 with hvX | hvA
      · rw [hX1_eq] at hvX
        rcases Finset.mem_union.mp hvX with hvT | hvT1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with rfl | rfl | rfl
          · exact (mem_triVerts_of_isTriangle hT).1
          · exact (mem_triVerts_of_isTriangle hT).2.1
          · exact (mem_triVerts_of_isTriangle hT).2.2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT1
          rcases hvT1 with rfl | rfl | rfl
          · exact (mem_triVerts_of_isTriangle hT1).1
          · exact (mem_triVerts_of_isTriangle hT1).2.1
          · exact (mem_triVerts_of_isTriangle hT1).2.2
      · have hdom_in_Y : ∀ d : Fin n, d ≠ u → d ≠ x' → d ≠ y' → D.adj d u → D.adj d x' → D.adj d y' →
            d ∈ triVerts D := fun d h1 h2 h3 h4 h5 h6 =>
          h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, x', y', hT1, h1, h2, h3, h4, h5, h6⟩)
        have hdom2_in_Y : ∀ d : Fin n, d ≠ u → d ≠ z → d ≠ a₁ → D.adj d u → D.adj d z → D.adj d a₁ →
            d ∈ triVerts D := fun d h1 h2 h3 h4 h5 h6 =>
          h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, z, a₁, hT2, h1, h2, h3, h4, h5, h6⟩)
        simp only [A16, Finset.mem_insert, Finset.mem_singleton] at hvA
        rcases hvA with h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1]
        · exact hdom_in_Y a₁ (fun h => D.loopless _ (h ▸ ha1u)) (fun h => D.loopless _ (h ▸ ha1x'))
            (fun h => D.loopless _ (h ▸ ha1y')) ha1u ha1x' ha1y'
        · exact hdom_in_Y a₂ (fun h => D.loopless _ (h ▸ ha2u)) (fun h => D.loopless _ (h ▸ ha2x'))
            (fun h => D.loopless _ (h ▸ ha2y')) ha2u ha2x' ha2y'
        · exact hdom_in_Y a₃ (fun h => D.loopless _ (h ▸ ha3u)) (fun h => D.loopless _ (h ▸ ha3x'))
            (fun h => D.loopless _ (h ▸ ha3y')) ha3u ha3x' ha3y'
        · exact hdom2_in_Y a₄ (fun h => D.loopless _ (h ▸ ha4u)) (fun h => D.loopless _ (h ▸ ha4z))
            (fun h => D.loopless _ (h ▸ ha4a1)) ha4u ha4z ha4a1
        · exact hdom2_in_Y a₅ (fun h => D.loopless _ (h ▸ ha5u)) (fun h => D.loopless _ (h ▸ ha5z))
            (fun h => D.loopless _ (h ▸ ha5a1)) ha5u ha5z ha5a1
        · exact hdom2_in_Y a₆ (fun h => D.loopless _ (h ▸ ha6u)) (fun h => D.loopless _ (h ▸ ha6z))
            (fun h => D.loopless _ (h ▸ ha6a1)) ha6u ha6z ha6a1
  -- Useful membership facts in `F13` and baseline in-neighbor sets of `u`, `a₁`, `x'`, `y'`.
  have hu_F13 : u ∈ F13 := Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; simp))
  have ha1_F13 : a₁ ∈ F13 := Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
  have hx'_F13 : x' ∈ F13 := Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; simp))
  have hy'_F13 : y' ∈ F13 := Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; simp))
  have hu_ne_a1 : u ≠ a₁ := fun heq => D.loopless u (heq ▸ ha1u)
  have hu_ne_y' : u ≠ y' := hT1.2.2.1.symm
  have hu_ne_x' : u ≠ x' := hT1.1
  have ha1_ne_y' : a₁ ≠ y' := fun heq => D.loopless y' (heq ▸ ha1y')
  have ha1_ne_x' : a₁ ≠ x' := fun heq => D.loopless x' (heq ▸ ha1x')
  -- `u` already has 7 distinct in-neighbors in `F13`: `insert y' A16`.
  have hNin_u_base : insert y' A16 ⊆ inNeighbors D u := by
    intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvA
    · exact hy'u
    · simp only [A16, Finset.mem_insert, Finset.mem_singleton] at hvA
      rcases hvA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha1u
      · exact ha2u
      · exact ha3u
      · exact ha4u
      · exact ha5u
      · exact ha6u
  have hy'_not_A16 : y' ∉ A16 := fun hyA => (Finset.mem_sdiff.mp (hA16_sub_X1' hyA)).2 (by rw [hX1_eq]; simp)
  have hNin_u_base_card : (insert y' A16).card = 7 := by
    rw [Finset.card_insert_of_notMem hy'_not_A16, hA16_card]
  have hu_in_ge7 : 7 ≤ inDeg D u := by
    have := Finset.card_le_card hNin_u_base; rw [hNin_u_base_card] at this; exact this
  -- `a₁` already has 4 distinct in-neighbors in `F13`: `{z, a₄, a₅, a₆}`.
  have hNin_a1_base : ({z, a₄, a₅, a₆} : Finset (Fin n)) ⊆ inNeighbors D a₁ := by
    intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl; exact hza1; exact ha4a1; exact ha5a1; exact ha6a1
  have hz_not_a456 : z ∉ ({a₄, a₅, a₆} : Finset (Fin n)) := by
    intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h1 | h1 | h1
    · exact (Finset.mem_sdiff.mp ha4X').2 (by rw [hX1_eq, ← h1]; simp)
    · exact (Finset.mem_sdiff.mp ha5X').2 (by rw [hX1_eq, ← h1]; simp)
    · exact (Finset.mem_sdiff.mp ha6X').2 (by rw [hX1_eq, ← h1]; simp)
  have hNin_a1_base_card : ({z, a₄, a₅, a₆} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem hz_not_a456, Finset.card_insert_of_notMem (by simp [ha45, ha46]), Finset.card_pair ha56]
  -- `y'` already has 4 distinct in-neighbors in `F13`: `{x', a₁, a₂, a₃}`.
  have hNin_y'_base : ({x', a₁, a₂, a₃} : Finset (Fin n)) ⊆ inNeighbors D y' := by
    intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl; exact hT1.2.2.2.2.1; exact ha1y'; exact ha2y'; exact ha3y'
  have hx'_not_a123 : x' ∉ ({a₁, a₂, a₃} : Finset (Fin n)) := by
    intro hx'; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with h1 | h1 | h1
    · exact (Finset.mem_sdiff.mp ha1X').2 (by rw [hX1_eq, ← h1]; simp)
    · exact (Finset.mem_sdiff.mp ha2X').2 (by rw [hX1_eq, ← h1]; simp)
    · exact (Finset.mem_sdiff.mp ha3X').2 (by rw [hX1_eq, ← h1]; simp)
  have hNin_y'_base_card : ({x', a₁, a₂, a₃} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem hx'_not_a123, Finset.card_insert_of_notMem (by simp [ha12, ha13]), Finset.card_pair ha23]
  -- `x'` already has 4 distinct in-neighbors in `F13`: `{u, a₁, a₂, a₃}`.
  have hNin_x'_base : ({u, a₁, a₂, a₃} : Finset (Fin n)) ⊆ inNeighbors D x' := by
    intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl; exact hux'; exact ha1x'; exact ha2x'; exact ha3x'
  have hu_not_a123 : u ∉ ({a₁, a₂, a₃} : Finset (Fin n)) := by
    intro hu'; simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
    rcases hu' with h1 | h1 | h1
    · exact (Finset.mem_sdiff.mp ha1X').2 (by rw [hX1_eq, ← h1]; simp)
    · exact (Finset.mem_sdiff.mp ha2X').2 (by rw [hX1_eq, ← h1]; simp)
    · exact (Finset.mem_sdiff.mp ha3X').2 (by rw [hX1_eq, ← h1]; simp)
  have hNin_x'_base_card : ({u, a₁, a₂, a₃} : Finset (Fin n)).card = 4 := by
    rw [Finset.card_insert_of_notMem hu_not_a123, Finset.card_insert_of_notMem (by simp [ha12, ha13]), Finset.card_pair ha23]
  -- Helper: any vertex `d` dominating `a₄` CANNOT belong to `A16`!
  have hdom_a4_not_A16 : ∀ d : Fin n, D.adj d a₄ → d ∉ A16 := by
    intro d hda4 hdA
    have hdX' := hA16_sub_X1' hdA
    have hlt := hrk_lt d a₄ hdX' ha4X' hda4
    simp only [A16, Finset.mem_insert, Finset.mem_singleton] at hdA
    rcases hdA with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  -- Helper: `d → a₁` and `d ∈ A16` forces `d ∈ {a₄, a₅, a₆}`; in particular `a₂, a₃ ↛ a₁`!
  have ha23_not_a1 : ¬ D.adj a₂ a₁ ∧ ¬ D.adj a₃ a₁ :=
    ⟨fun h2 => by have := hrk_lt a₂ a₁ ha2X' ha1X' h2; omega,
     fun h3 => by have := hrk_lt a₃ a₁ ha3X' ha1X' h3; omega⟩
  -- Step 4: `a₄` must have an in-neighbor in `{x, y, x', y'}` (since `C_{a₄}` hits `X1` and `a₄ → u, z`).
  have ha4_in : D.adj x a₄ ∨ D.adj y a₄ ∨ D.adj y' a₄ ∨ D.adj x' a₄ := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (h.hin1 a₄)
    obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom
      ⟨w₀, (Finset.mem_filter.mp hw₀).2⟩
    have hex_X : ∃ v ∈ c, v ∈ X1 := by
      by_contra hno; push Not at hno
      exact acyclicOn_no_dirCycle_in hX1'_acyc hc_ind.1 fun v hv =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hno v hv⟩
    obtain ⟨v, hvc, hvX⟩ := hex_X
    have hva4 : D.adj v a₄ := hc_in v hvc
    rw [hX1_eq] at hvX
    rcases Finset.mem_union.mp hvX with hvT | hvT1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      rcases hvT with h1 | h1 | h1
      · exact Or.inl (h1 ▸ hva4)
      · exact Or.inr (Or.inl (h1 ▸ hva4))
      · exact (h.hori a₄ z ha4z (h1 ▸ hva4)).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvT1
      rcases hvT1 with h1 | h1 | h1
      · exact (h.hori a₄ u ha4u (h1 ▸ hva4)).elim
      · exact Or.inr (Or.inr (Or.inr (h1 ▸ hva4)))
      · exact Or.inr (Or.inr (Or.inl (h1 ▸ hva4)))
  -- Case A helper: `w → a₄` for `w ∈ {x, y}` ⇒ `False`!
  have hcaseA : ∀ w : Fin n, (w = x ∨ w = y) → D.adj w a₄ → False := by
    intro w hw hwa4
    have huw : D.adj u w := by rcases hw with rfl | rfl; exact hux; exact huy
    have hT3 : IsTriangle D a₄ u w := isTriangle_of_adj ha4u huw hwa4
    obtain ⟨r, s, t, hrs, hrt, hst, hr, hs, ht⟩ := h.exists_three_doms hT3
    -- Among `F13`, ONLY `y'` can dominate `T₃ = [a₄, u, w]`!
    have hdomT3_F13 : ∀ d : Fin n, D.adj d a₄ → D.adj d u → d ∈ F13 → d = y' := by
      intro d hda4 hdu hdF
      rcases Finset.mem_insert.mp hdF with h1 | hd2
      · exact (h.hori u z' huz' (h1 ▸ hdu)).elim
      · rcases Finset.mem_union.mp hd2 with hdX | hdA
        · rw [hX1_eq] at hdX
          rcases Finset.mem_union.mp hdX with hdT | hdT1
          · refine (h.hori u d ((hu_out' d).mpr ?_) hdu).elim
            simp only [Finset.mem_insert, Finset.mem_singleton] at hdT
            rcases hdT with h1 | h1 | h1
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Or.inl h1))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT1
            rcases hdT1 with h1 | h1 | h1
            · exact (D.loopless u (h1 ▸ hdu)).elim
            · exact (h.hori u x' hux' (h1 ▸ hdu)).elim
            · exact h1
        · exact (hdom_a4_not_A16 d hda4 hdA).elim
    by_cases hy'_in : y' = r ∨ y' = s ∨ y' = t
    · -- Subcase A2: `y' ∈ {r, s, t}` ⇒ `y' → w` (so `ℓ(T, T₁) ≥ 5 ⇒ n ≤ 17`) AND `y' → a₄`!
      have hy'w : D.adj y' w := by
        rcases hy'_in with hy' | hy' | hy' <;> rw [hy']
        · exact hr.2.2.2.2.2
        · exact hs.2.2.2.2.2
        · exact ht.2.2.2.2.2
      have hy'a4 : D.adj y' a₄ := by
        rcases hy'_in with hy' | hy' | hy' <;> rw [hy']
        · exact hr.2.2.2.1
        · exact hs.2.2.2.1
        · exact ht.2.2.2.1
      -- Extract the other 2 dominators `q₁, q₂ ∉ F13` of `T₃ = [a₄, u, w]`.
      have hex_q : ∃ q₁ q₂ : Fin n, q₁ ≠ q₂ ∧ q₁ ∉ F13 ∧ q₂ ∉ F13 ∧
          q₁ ∈ triVerts D ∧ q₂ ∈ triVerts D ∧ D.adj q₁ u ∧ D.adj q₂ u := by
        have hqY : ∀ d : Fin n, (d ≠ a₄ ∧ d ≠ u ∧ d ≠ w ∧ D.adj d a₄ ∧ D.adj d u ∧ D.adj d w) → d ∈ triVerts D :=
          fun d hd => h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, u, w, hT3, hd⟩)
        rcases hy'_in with hy' | hy' | hy'
        · exact ⟨s, t, hst, fun hF => hrs (hy'.symm.trans (hdomT3_F13 s hs.2.2.2.1 hs.2.2.2.2.1 hF).symm),
            fun hF => hrt (hy'.symm.trans (hdomT3_F13 t ht.2.2.2.1 ht.2.2.2.2.1 hF).symm),
            hqY s hs, hqY t ht, hs.2.2.2.2.1, ht.2.2.2.2.1⟩
        · exact ⟨r, t, hrt, fun hF => hrs.symm (hy'.symm.trans (hdomT3_F13 r hr.2.2.2.1 hr.2.2.2.2.1 hF).symm),
            fun hF => hst (hy'.symm.trans (hdomT3_F13 t ht.2.2.2.1 ht.2.2.2.2.1 hF).symm),
            hqY r hr, hqY t ht, hr.2.2.2.2.1, ht.2.2.2.2.1⟩
        · exact ⟨r, s, hrs, fun hF => hrt.symm (hy'.symm.trans (hdomT3_F13 r hr.2.2.2.1 hr.2.2.2.2.1 hF).symm),
            fun hF => hst.symm (hy'.symm.trans (hdomT3_F13 s hs.2.2.2.1 hs.2.2.2.2.1 hF).symm),
            hqY r hr, hqY s hs, hr.2.2.2.2.1, hs.2.2.2.2.1⟩
      obtain ⟨q₁, q₂, hq12, hq1_notF, hq2_notF, hq1Y, hq2Y, hq1u, hq2u⟩ := hex_q
      -- `ℓ(T, T₁) ≥ 5` (arcs `u → x, y, z`, `y' → w`, and the Corollary 5 arc from `T` to `T₁`) ⇒ `n ≤ 17`!
      have hn_le_17 : n ≤ 17 := by
        obtain ⟨w₀, hw₀0, hwx' | hwy'⟩ := hcor5_arc
        · have hw₀T : w₀ = x ∨ w₀ = y ∨ w₀ = z := by
            have : w₀ ∈ ({x0, y0, z0} : Finset (Fin n)) := by simp [hw₀0]
            rw [← hTeq0] at this; simpa using this
          let E5 : Finset (Fin n × Fin n) := {(u, x), (u, y), (u, z), (y', w), (w₀, x')}
          have hw₀_ne_u : w₀ ≠ u := fun heq => Finset.disjoint_left.mp hdisj_T_T1 (by simpa using hw₀T) (by rw [heq]; simp)
          have hw₀_ne_y' : w₀ ≠ y' := fun heq => Finset.disjoint_left.mp hdisj_T_T1 (by simpa using hw₀T) (by rw [heq]; simp)
          have hE5_card : E5.card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hT.1, hT.2.2.1.symm, hu_ne_y', hw₀_ne_u.symm]),
                Finset.card_insert_of_notMem (by simp [hT.2.1, hu_ne_y', hw₀_ne_u.symm]),
                Finset.card_insert_of_notMem (by simp [hu_ne_y', hw₀_ne_u.symm]),
                Finset.card_pair (by intro heq; exact hw₀_ne_y' (Prod.mk.inj heq).1.symm)]
          have hE5_le : 5 ≤ crossArcs D {x, y, z} {u, x', y'} := by
            rw [← hE5_card]
            refine crossArcs_ge_of_subset E5 fun e he => ?_
            simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact ⟨Or.inr ⟨by simp, by simp⟩, hux⟩
            · exact ⟨Or.inr ⟨by simp, by simp⟩, huy⟩
            · exact ⟨Or.inr ⟨by simp, by simp⟩, huz⟩
            · exact ⟨Or.inr ⟨by simp, by rcases hw with rfl | rfl <;> simp⟩, hy'w⟩
            · exact ⟨Or.inl ⟨by simpa using hw₀T, by simp⟩, hwx'⟩
          have h12 := h.card_add_crossArcs_le_22 hT hT1 hdisj_T_T1; omega
        · have hw₀T : w₀ = x ∨ w₀ = y ∨ w₀ = z := by
            have : w₀ ∈ ({x0, y0, z0} : Finset (Fin n)) := by simp [hw₀0]
            rw [← hTeq0] at this; simpa using this
          let E5 : Finset (Fin n × Fin n) := {(u, x), (u, y), (u, z), (y', w), (w₀, y')}
          have hw₀_ne_u : w₀ ≠ u := fun heq => Finset.disjoint_left.mp hdisj_T_T1 (by simpa using hw₀T) (by rw [heq]; simp)
          have hw₀_ne_y' : w₀ ≠ y' := fun heq => Finset.disjoint_left.mp hdisj_T_T1 (by simpa using hw₀T) (by rw [heq]; simp)
          have hE5_card : E5.card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hT.1, hT.2.2.1.symm, hu_ne_y', hw₀_ne_u.symm]),
                Finset.card_insert_of_notMem (by simp [hT.2.1, hu_ne_y', hw₀_ne_u.symm]),
                Finset.card_insert_of_notMem (by simp [hu_ne_y', hw₀_ne_u.symm]),
                Finset.card_pair (by intro heq; exact hw₀_ne_y' (Prod.mk.inj heq).1.symm)]
          have hE5_le : 5 ≤ crossArcs D {x, y, z} {u, x', y'} := by
            rw [← hE5_card]
            refine crossArcs_ge_of_subset E5 fun e he => ?_
            simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl | rfl | rfl | rfl
            · exact ⟨Or.inr ⟨by simp, by simp⟩, hux⟩
            · exact ⟨Or.inr ⟨by simp, by simp⟩, huy⟩
            · exact ⟨Or.inr ⟨by simp, by simp⟩, huz⟩
            · exact ⟨Or.inr ⟨by simp, by rcases hw with rfl | rfl <;> simp⟩, hy'w⟩
            · exact ⟨Or.inl ⟨by simpa using hw₀T, by simp⟩, hwy'⟩
          have h12 := h.card_add_crossArcs_le_22 hT hT1 hdisj_T_T1; omega
      -- Now use `T₃* := [a₄, a₁, y']`: at most ONE vertex of `F13` (the element of `{x, y} \ {w}`) can dominate it!
      have hT3star : IsTriangle D a₄ a₁ y' := isTriangle_of_adj ha4a1 ha1y' hy'a4
      obtain ⟨p₁, p₂, p₃, hp12, hp13, hp23, hp1, hp2, hp3⟩ := h.exists_three_doms hT3star
      have hdomStar_F13 : ∀ d : Fin n, D.adj d a₄ → D.adj d a₁ → D.adj d y' → d ∈ F13 →
          (d = x ∨ d = y) ∧ d ≠ w := by
        intro d hda4 hda1 hdy' hdF
        have hdw : d ≠ w := fun heq => h.hori y' w hy'w (heq ▸ hdy')
        rcases Finset.mem_insert.mp hdF with h1 | hd2
        · exact (h.hori y' z' hT'.2.2.2.2.1 (h1 ▸ hdy')).elim
        · rcases Finset.mem_union.mp hd2 with hdX | hdA
          · rw [hX1_eq] at hdX
            rcases Finset.mem_union.mp hdX with hdT | hdT1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT
              rcases hdT with h1 | h1 | h1
              · exact ⟨Or.inl h1, hdw⟩
              · exact ⟨Or.inr h1, hdw⟩
              · exact (h.hori a₄ z ha4z (h1 ▸ hda4)).elim
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT1
              rcases hdT1 with h1 | h1 | h1
              · exact (h.hori a₁ u ha1u (h1 ▸ hda1)).elim
              · exact (h.hori a₁ x' ha1x' (h1 ▸ hda1)).elim
              · exact (D.loopless y' (h1 ▸ hdy')).elim
          · exact (hdom_a4_not_A16 d hda4 hdA).elim
      -- Since `{x, y} \ {w}` has size 1, at least TWO of `p₁, p₂, p₃` lie outside `F13`!
      have hex_p2 : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ j₁ ∉ F13 ∧ j₂ ∉ F13 ∧
          D.adj j₁ a₁ ∧ D.adj j₂ a₁ ∧ D.adj j₁ y' ∧ D.adj j₂ y' := by
        have huniq : ∀ d₁ d₂ : Fin n, ((d₁ = x ∨ d₁ = y) ∧ d₁ ≠ w) → ((d₂ = x ∨ d₂ = y) ∧ d₂ ≠ w) → d₁ = d₂ := by
          intro d₁ d₂ ⟨h1, h1w⟩ ⟨h2, h2w⟩
          rcases hw with rfl | rfl
          · rcases h1 with h1' | h1'; exact (h1w h1').elim
            rcases h2 with h2' | h2'; exact (h2w h2').elim; exact h1'.trans h2'.symm
          · rcases h1 with h1' | h1'
            · rcases h2 with h2' | h2'; exact h1'.trans h2'.symm; exact (h2w h2').elim
            · exact (h1w h1').elim
        by_cases h1F : p₁ ∈ F13
        · have h2F : p₂ ∉ F13 := fun h2F => hp12 (huniq p₁ p₂
            (hdomStar_F13 p₁ hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2 h1F)
            (hdomStar_F13 p₂ hp2.2.2.2.1 hp2.2.2.2.2.1 hp2.2.2.2.2.2 h2F))
          have h3F : p₃ ∉ F13 := fun h3F => hp13 (huniq p₁ p₃
            (hdomStar_F13 p₁ hp1.2.2.2.1 hp1.2.2.2.2.1 hp1.2.2.2.2.2 h1F)
            (hdomStar_F13 p₃ hp3.2.2.2.1 hp3.2.2.2.2.1 hp3.2.2.2.2.2 h3F))
          exact ⟨p₂, p₃, hp23, h2F, h3F, hp2.2.2.2.2.1, hp3.2.2.2.2.1, hp2.2.2.2.2.2, hp3.2.2.2.2.2⟩
        · by_cases h2F : p₂ ∈ F13
          · have h3F : p₃ ∉ F13 := fun h3F => hp23 (huniq p₂ p₃
              (hdomStar_F13 p₂ hp2.2.2.2.1 hp2.2.2.2.2.1 hp2.2.2.2.2.2 h2F)
              (hdomStar_F13 p₃ hp3.2.2.2.1 hp3.2.2.2.2.1 hp3.2.2.2.2.2 h3F))
            exact ⟨p₁, p₃, hp13, h1F, h3F, hp1.2.2.2.2.1, hp3.2.2.2.2.1, hp1.2.2.2.2.2, hp3.2.2.2.2.2⟩
          · exact ⟨p₁, p₂, hp12, h1F, h2F, hp1.2.2.2.2.1, hp2.2.2.2.2.1, hp1.2.2.2.2.2, hp2.2.2.2.2.2⟩
      obtain ⟨j₁, j₂, hj12, hj1_notF, hj2_notF, hj1a1, hj2a1, hj1y', hj2y'⟩ := hex_p2
      -- Count `d⁻(u) ≥ 9`, `d⁻(a₁) ≥ 6`, `d⁻(y') ≥ 6`, `|S| = 15` ⇒ `n ≥ 18`, contradicting `n ≤ 17`!
      let S15 : Finset (Fin n) := insert q₁ (insert q₂ F13)
      have hS15_card : S15.card = 15 := by
        rw [Finset.card_insert_of_notMem (by simp [hq12, hq1_notF]),
            Finset.card_insert_of_notMem hq2_notF, hF13_card]
      have hS15_Y : S15 ⊆ triVerts D := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact hq1Y
        · rcases Finset.mem_insert.mp hv2 with rfl | hvF
          · exact hq2Y
          · exact hF13_sub_Y hvF
      have hu_ge9 : 9 ≤ inDeg D u := by
        have hsub : insert q₁ (insert q₂ (insert y' A16)) ⊆ inNeighbors D u := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1u⟩
          · rcases Finset.mem_insert.mp hv2 with rfl | hv3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2u⟩
            · exact hNin_u_base hv3
        have hq2_nb : q₂ ∉ insert y' A16 := fun hm => hq2_notF (by
          rcases Finset.mem_insert.mp hm with rfl | hA
          · exact hy'_F13
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hA))
        have hq1_nb : q₁ ∉ insert q₂ (insert y' A16) := fun hm => by
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact hq12 h1
          · exact hq1_notF (by
              rcases Finset.mem_insert.mp h2 with rfl | hA
              · exact hy'_F13
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hA))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hq1_nb, Finset.card_insert_of_notMem hq2_nb, hNin_u_base_card] at hc
        exact hc
      have ha1_ge6 : 6 ≤ inDeg D a₁ := by
        have hsub : insert j₁ (insert j₂ ({z, a₄, a₅, a₆} : Finset (Fin n))) ⊆ inNeighbors D a₁ := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1a1⟩
          · rcases Finset.mem_insert.mp hv2 with rfl | hv3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2a1⟩
            · exact hNin_a1_base hv3
        have hbase_F : ({z, a₄, a₅, a₆} : Finset (Fin n)) ⊆ F13 := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; simp))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun hm => by rcases Finset.mem_insert.mp hm with h1 | h2; exact hj12 h1; exact hj1_notF (hbase_F h2)),
            Finset.card_insert_of_notMem (fun hm => hj2_notF (hbase_F hm)), hNin_a1_base_card] at hc
        exact hc
      have hy'_ge6 : 6 ≤ inDeg D y' := by
        have hsub : insert j₁ (insert j₂ ({x', a₁, a₂, a₃} : Finset (Fin n))) ⊆ inNeighbors D y' := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1y'⟩
          · rcases Finset.mem_insert.mp hv2 with rfl | hv3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2y'⟩
            · exact hNin_y'_base hv3
        have hbase_F : ({x', a₁, a₂, a₃} : Finset (Fin n)) ⊆ F13 := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl
          · exact hx'_F13
          · exact ha1_F13
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun hm => by rcases Finset.mem_insert.mp hm with h1 | h2; exact hj12 h1; exact hj1_notF (hbase_F h2)),
            Finset.card_insert_of_notMem (fun hm => hj2_notF (hbase_F hm)), hNin_y'_base_card] at hc
        exact hc
      have hsum := (h.inDeg_sum_bound_three S15 hS15_Y u a₁ y' hu_ne_a1 hu_ne_y' ha1_ne_y'
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu_F13))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1_F13))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy'_F13))
        hu_ge9 ha1_ge6 hy'_ge6).1
      rw [hS15_card] at hsum; omega
    · -- Subcase A1: `y' ∉ {r, s, t}` ⇒ `r, s, t ∉ F13`, `|S| = 16`, `d⁻(u) ≥ 10` ⇒ `n ≥ 19`, contradicting `n ≤ 18`!
      push Not at hy'_in
      have hr_notF : r ∉ F13 := fun hF => hy'_in.1 (hdomT3_F13 r hr.2.2.2.1 hr.2.2.2.2.1 hF).symm
      have hs_notF : s ∉ F13 := fun hF => hy'_in.2.1 (hdomT3_F13 s hs.2.2.2.1 hs.2.2.2.2.1 hF).symm
      have ht_notF : t ∉ F13 := fun hF => hy'_in.2.2 (hdomT3_F13 t ht.2.2.2.1 ht.2.2.2.2.1 hF).symm
      let S16 : Finset (Fin n) := insert r (insert s (insert t F13))
      have hS16_card : S16.card = 16 := by
        rw [Finset.card_insert_of_notMem (by simp [hrs, hrt, hr_notF]),
            Finset.card_insert_of_notMem (by simp [hst, hs_notF]),
            Finset.card_insert_of_notMem ht_notF, hF13_card]
      have hS16_Y : S16 ⊆ triVerts D := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, u, w, hT3, hr⟩)
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, u, w, hT3, hs⟩)
          · rcases Finset.mem_insert.mp hv3 with rfl | hvF
            · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, u, w, hT3, ht⟩)
            · exact hF13_sub_Y hvF
      have hu_ge10 : 10 ≤ inDeg D u := by
        have hsub : insert r (insert s (insert t (insert y' A16))) ⊆ inNeighbors D u := by
          intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.2.2.1⟩
          · rcases Finset.mem_insert.mp hv2 with rfl | hv3
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2.2.1⟩
            · rcases Finset.mem_insert.mp hv3 with rfl | hv4
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2.2.1⟩
              · exact hNin_u_base hv4
        have hbase_F : insert y' A16 ⊆ F13 := fun v hv => by
          rcases Finset.mem_insert.mp hv with rfl | hA; exact hy'_F13
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hA)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun hm => by
              rcases Finset.mem_insert.mp hm with h1 | hm2; exact hrs h1
              rcases Finset.mem_insert.mp hm2 with h2 | hm3; exact hrt h2; exact hr_notF (hbase_F hm3)),
            Finset.card_insert_of_notMem (fun hm => by
              rcases Finset.mem_insert.mp hm with h1 | hm2; exact hst h1; exact hs_notF (hbase_F hm2)),
            Finset.card_insert_of_notMem (fun hm => ht_notF (hbase_F hm)), hNin_u_base_card] at hc
        exact hc
      have hsum := h.inDeg_sum_bound_one S16 hS16_Y u
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu_F13))) hu_ge10
      rw [hS16_card] at hsum; omega
  -- Now rule out `x → a₄` and `y → a₄`!
  have hnot_xa4 : ¬ D.adj x a₄ := fun hxa4 => hcaseA x (Or.inl rfl) hxa4
  have hnot_ya4 : ¬ D.adj y a₄ := fun hya4 => hcaseA y (Or.inr rfl) hya4
  -- Case B: `y' → a₄` (with `x, y ↛ a₄`) ⇒ `|S| = 16`, `d⁻(u), d⁻(a₁), d⁻(y') ≥ 7` ⇒ `n ≥ 19`, contradicting `n ≤ 18`!
  have hnot_y'a4 : ¬ D.adj y' a₄ := by
    intro hy'a4
    have hT3 : IsTriangle D a₄ a₁ y' := isTriangle_of_adj ha4a1 ha1y' hy'a4
    obtain ⟨r, s, t, hrs, hrt, hst, hr, hs, ht⟩ := h.exists_three_doms hT3
    have hdomT3_notF : ∀ d : Fin n, D.adj d a₄ → D.adj d a₁ → D.adj d y' → d ∉ F13 := by
      intro d hda4 hda1 hdy' hdF
      rcases Finset.mem_insert.mp hdF with h1 | hd2
      · exact h.hori y' z' hT'.2.2.2.2.1 (h1 ▸ hdy')
      · rcases Finset.mem_union.mp hd2 with hdX | hdA
        · rw [hX1_eq] at hdX
          rcases Finset.mem_union.mp hdX with hdT | hdT1
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT
            rcases hdT with h1 | h1 | h1
            · exact hnot_xa4 (h1 ▸ hda4)
            · exact hnot_ya4 (h1 ▸ hda4)
            · exact h.hori a₄ z ha4z (h1 ▸ hda4)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT1
            rcases hdT1 with h1 | h1 | h1
            · exact h.hori a₁ u ha1u (h1 ▸ hda1)
            · exact h.hori a₁ x' ha1x' (h1 ▸ hda1)
            · exact D.loopless y' (h1 ▸ hdy')
        · exact hdom_a4_not_A16 d hda4 hdA
    have hr_notF := hdomT3_notF r hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2
    have hs_notF := hdomT3_notF s hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    have ht_notF := hdomT3_notF t ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2
    let S16 : Finset (Fin n) := insert r (insert s (insert t F13))
    have hS16_card : S16.card = 16 := by
      rw [Finset.card_insert_of_notMem (by simp [hrs, hrt, hr_notF]),
          Finset.card_insert_of_notMem (by simp [hst, hs_notF]),
          Finset.card_insert_of_notMem ht_notF, hF13_card]
    have hS16_Y : S16 ⊆ triVerts D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, y', hT3, hr⟩)
      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, y', hT3, hs⟩)
        · rcases Finset.mem_insert.mp hv3 with rfl | hvF
          · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, y', hT3, ht⟩)
          · exact hF13_sub_Y hvF
    have hbase_a1_F : ({z, a₄, a₅, a₆} : Finset (Fin n)) ⊆ F13 := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; simp))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
    have hbase_y'_F : ({x', a₁, a₂, a₃} : Finset (Fin n)) ⊆ F13 := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hx'_F13
      · exact ha1_F13
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
    have ha1_ge7 : 7 ≤ inDeg D a₁ := by
      have hsub : insert r (insert s (insert t ({z, a₄, a₅, a₆} : Finset (Fin n)))) ⊆ inNeighbors D a₁ := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.2.2.1⟩
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2.2.1⟩
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2.2.1⟩
            · exact hNin_a1_base hv4
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hrs h1
            rcases Finset.mem_insert.mp hm2 with h2 | hm3; exact hrt h2; exact hr_notF (hbase_a1_F hm3)),
          Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hst h1; exact hs_notF (hbase_a1_F hm2)),
          Finset.card_insert_of_notMem (fun hm => ht_notF (hbase_a1_F hm)), hNin_a1_base_card] at hc
      exact hc
    have hy'_ge7 : 7 ≤ inDeg D y' := by
      have hsub : insert r (insert s (insert t ({x', a₁, a₂, a₃} : Finset (Fin n)))) ⊆ inNeighbors D y' := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.2.2.2⟩
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2.2.2⟩
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2.2.2⟩
            · exact hNin_y'_base hv4
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hrs h1
            rcases Finset.mem_insert.mp hm2 with h2 | hm3; exact hrt h2; exact hr_notF (hbase_y'_F hm3)),
          Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hst h1; exact hs_notF (hbase_y'_F hm2)),
          Finset.card_insert_of_notMem (fun hm => ht_notF (hbase_y'_F hm)), hNin_y'_base_card] at hc
      exact hc
    have hsum := (h.inDeg_sum_bound_three S16 hS16_Y u a₁ y' hu_ne_a1 hu_ne_y' ha1_ne_y'
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu_F13)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1_F13)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy'_F13)))
      hu_in_ge7 ha1_ge7 hy'_ge7).1
    rw [hS16_card] at hsum; omega
  -- Case C: `x' → a₄` (with `x, y, y' ↛ a₄`)!
  have hx'a4 : D.adj x' a₄ := by
    rcases ha4_in with h1 | h1 | h1 | h1
    · exact (hnot_xa4 h1).elim
    · exact (hnot_ya4 h1).elim
    · exact (hnot_y'a4 h1).elim
    · exact h1
  have hT3 : IsTriangle D a₄ a₁ x' := isTriangle_of_adj ha4a1 ha1x' hx'a4
  obtain ⟨r, s, t, hrs, hrt, hst, hr, hs, ht⟩ := h.exists_three_doms hT3
  -- Among `F13`, ONLY `z'` can dominate `T₃ = [a₄, a₁, x']`!
  have hdomT3_F13 : ∀ d : Fin n, D.adj d a₄ → D.adj d a₁ → D.adj d x' → d ∈ F13 → d = z' := by
    intro d hda4 hda1 hdx' hdF
    rcases Finset.mem_insert.mp hdF with rfl | hd2
    · rfl
    · rcases Finset.mem_union.mp hd2 with hdX | hdA
      · rw [hX1_eq] at hdX
        rcases Finset.mem_union.mp hdX with hdT | hdT1
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT
          rcases hdT with h1 | h1 | h1
          · exact (hnot_xa4 (h1 ▸ hda4)).elim
          · exact (hnot_ya4 (h1 ▸ hda4)).elim
          · exact (h.hori a₄ z ha4z (h1 ▸ hda4)).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hdT1
          rcases hdT1 with h1 | h1 | h1
          · exact (h.hori a₁ u ha1u (h1 ▸ hda1)).elim
          · exact (D.loopless x' (h1 ▸ hdx')).elim
          · exact (hnot_y'a4 (h1 ▸ hda4)).elim
      · exact (hdom_a4_not_A16 d hda4 hdA).elim
  have hbase_a1_F : ({z, a₄, a₅, a₆} : Finset (Fin n)) ⊆ F13 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; simp))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
  have hbase_x'_F : ({u, a₁, a₂, a₃} : Finset (Fin n)) ⊆ F13 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hu_F13
    · exact ha1_F13
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16]))
  by_cases hz'_in : z' = r ∨ z' = s ∨ z' = t
  · -- Subcase C2: `z' ∈ {r, s, t}`! Extract the other 2 dominators `q₁, q₂ ∉ F13`.
    have hz'a4 : D.adj z' a₄ := by
      rcases hz'_in with h1 | h1 | h1 <;> rw [h1]; exact hr.2.2.2.1; exact hs.2.2.2.1; exact ht.2.2.2.1
    have hz'a1 : D.adj z' a₁ := by
      rcases hz'_in with h1 | h1 | h1 <;> rw [h1]; exact hr.2.2.2.2.1; exact hs.2.2.2.2.1; exact ht.2.2.2.2.1
    have hex_q : ∃ q₁ q₂ : Fin n, q₁ ≠ q₂ ∧ q₁ ∉ F13 ∧ q₂ ∉ F13 ∧
        q₁ ∈ triVerts D ∧ q₂ ∈ triVerts D ∧
        D.adj q₁ a₁ ∧ D.adj q₂ a₁ ∧ D.adj q₁ x' ∧ D.adj q₂ x' := by
      have hqY : ∀ d : Fin n, (d ≠ a₄ ∧ d ≠ a₁ ∧ d ≠ x' ∧ D.adj d a₄ ∧ D.adj d a₁ ∧ D.adj d x') → d ∈ triVerts D :=
        fun d hd => h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, x', hT3, hd⟩)
      rcases hz'_in with h1 | h1 | h1
      · exact ⟨s, t, hst, fun hF => hrs (h1.symm.trans (hdomT3_F13 s hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hF).symm),
          fun hF => hrt (h1.symm.trans (hdomT3_F13 t ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 hF).symm),
          hqY s hs, hqY t ht, hs.2.2.2.2.1, ht.2.2.2.2.1, hs.2.2.2.2.2, ht.2.2.2.2.2⟩
      · exact ⟨r, t, hrt, fun hF => hrs.symm (h1.symm.trans (hdomT3_F13 r hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2 hF).symm),
          fun hF => hst (h1.symm.trans (hdomT3_F13 t ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 hF).symm),
          hqY r hr, hqY t ht, hr.2.2.2.2.1, ht.2.2.2.2.1, hr.2.2.2.2.2, ht.2.2.2.2.2⟩
      · exact ⟨r, s, hrs, fun hF => hrt.symm (h1.symm.trans (hdomT3_F13 r hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2 hF).symm),
          fun hF => hst.symm (h1.symm.trans (hdomT3_F13 s hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hF).symm),
          hqY r hr, hqY s hs, hr.2.2.2.2.1, hs.2.2.2.2.1, hr.2.2.2.2.2, hs.2.2.2.2.2⟩
    obtain ⟨q₁, q₂, hq12, hq1_notF, hq2_notF, hq1Y, hq2Y, hq1a1, hq2a1, hq1x', hq2x'⟩ := hex_q
    let S15 : Finset (Fin n) := insert q₁ (insert q₂ F13)
    have hS15_card : S15.card = 15 := by
      rw [Finset.card_insert_of_notMem (by simp [hq12, hq1_notF]),
          Finset.card_insert_of_notMem hq2_notF, hF13_card]
    have hS15_Y : S15 ⊆ triVerts D := by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact hq1Y
      · rcases Finset.mem_insert.mp hv2 with rfl | hvF; exact hq2Y; exact hF13_sub_Y hvF
    have hz'_not_a1base : z' ∉ ({z, a₄, a₅, a₆} : Finset (Fin n)) := by
      intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1 | h1
      · exact Finset.disjoint_left.mp hdisj_T_T' (show z' ∈ ({x, y, z} : Finset (Fin n)) by rw [h1]; simp) (by simp)
      · exact hz'_not_A16 (by simp [A16, h1])
      · exact hz'_not_A16 (by simp [A16, h1])
      · exact hz'_not_A16 (by simp [A16, h1])
    have hz'_not_x'base : z' ∉ ({u, a₁, a₂, a₃} : Finset (Fin n)) := by
      intro hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h1 | h1 | h1
      · exact D.loopless u (h1 ▸ huz')
      · exact hz'_not_A16 (by simp [A16, h1])
      · exact hz'_not_A16 (by simp [A16, h1])
      · exact hz'_not_A16 (by simp [A16, h1])
    have ha1_ge7 : 7 ≤ inDeg D a₁ := by
      have hsub : insert q₁ (insert q₂ (insert z' ({z, a₄, a₅, a₆} : Finset (Fin n)))) ⊆ inNeighbors D a₁ := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1a1⟩
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2a1⟩
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'a1⟩
            · exact hNin_a1_base hv4
      have hsubF : insert z' ({z, a₄, a₅, a₆} : Finset (Fin n)) ⊆ F13 := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'; exact Finset.mem_insert_self _ _; exact hbase_a1_F hv'
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2; exact hq12 h1; exact hq1_notF (hsubF h2)),
          Finset.card_insert_of_notMem (fun hm => hq2_notF (hsubF hm)),
          Finset.card_insert_of_notMem hz'_not_a1base, hNin_a1_base_card] at hc
      exact hc
    let Nx'7 : Finset (Fin n) := insert q₁ (insert q₂ (insert z' ({u, a₁, a₂, a₃} : Finset (Fin n))))
    have hNx'7_sub : Nx'7 ⊆ inNeighbors D x' := by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1x'⟩
      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq2x'⟩
        · rcases Finset.mem_insert.mp hv3 with rfl | hv4
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'.2.2.2.2.2⟩
          · exact hNin_x'_base hv4
    have hNx'7_card : Nx'7.card = 7 := by
      have hsubF : insert z' ({u, a₁, a₂, a₃} : Finset (Fin n)) ⊆ F13 := fun v hv => by
        rcases Finset.mem_insert.mp hv with rfl | hv'; exact Finset.mem_insert_self _ _; exact hbase_x'_F hv'
      rw [Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | h2; exact hq12 h1; exact hq1_notF (hsubF h2)),
          Finset.card_insert_of_notMem (fun hm => hq2_notF (hsubF hm)),
          Finset.card_insert_of_notMem hz'_not_x'base, hNin_x'_base_card]
    have hx'_ge7 : 7 ≤ inDeg D x' := by
      have := Finset.card_le_card hNx'7_sub; rw [hNx'7_card] at this; exact this
    have hsum_pair := h.inDeg_sum_bound_three S15 hS15_Y u a₁ x' hu_ne_a1 hu_ne_x' ha1_ne_x'
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu_F13))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1_F13))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'_F13))
      hu_in_ge7 ha1_ge7 hx'_ge7
    have hn_eq_18 : n = 18 := by have h1 := hsum_pair.1; rw [hS15_card] at h1; omega
    have heq_cond : 7 + 7 + 7 + 5 * (S15.card - 3) + 3 * (n - S15.card) = 5 * n := by
      rw [hS15_card, hn_eq_18]
    obtain ⟨_, _, hx'_eq7, hS15_eq5, houtS15_eq3⟩ := hsum_pair.2 heq_cond
    -- Exact equality consequences: `N⁻(x') = Nx'7` (disjoint from `T`), `d⁻(y') = 5`, `∀ v ∉ S15, d⁻(v) = 3`!
    have hNx'_eq : inNeighbors D x' = Nx'7 :=
      (Finset.eq_of_subset_of_card_le hNx'7_sub (by rw [hNx'7_card]; exact hx'_eq7.le)).symm
    have hy'_eq5 : inDeg D y' = 5 :=
      hS15_eq5 y' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy'_F13))
        hu_ne_y'.symm ha1_ne_y'.symm hT1.2.1.symm
    -- The Corollary 5 arc from `T` to `T₁` CANNOT enter `x'` (since `Nx'7 ∩ T = ∅`), so it enters `y'`!
    have hT_to_y' : ∃ w₀ : Fin n, (w₀ = x ∨ w₀ = y ∨ w₀ = z) ∧ D.adj w₀ y' := by
      obtain ⟨w₀, hw₀0, hwx' | hwy'⟩ := hcor5_arc
      · exfalso
        have hw₀T : w₀ ∈ ({x, y, z} : Finset (Fin n)) := by rw [hTeq0]; simp [hw₀0]
        have hw₀_Nx' : w₀ ∈ Nx'7 := by rw [← hNx'_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx'⟩
        have hw₀_F : w₀ ∈ F13 := Finset.mem_insert_of_mem (Finset.mem_union_left _ (by rw [hX1_eq]; exact Finset.mem_union_left _ hw₀T))
        rcases Finset.mem_insert.mp hw₀_Nx' with h1 | h2
        · exact hq1_notF (h1 ▸ hw₀_F)
        · rcases Finset.mem_insert.mp h2 with h1 | h3
          · exact hq2_notF (h1 ▸ hw₀_F)
          · rcases Finset.mem_insert.mp h3 with h1 | h4
            · exact Finset.disjoint_left.mp hdisj_T_T' hw₀T (by simp [h1])
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
              rcases h4 with h1 | h1 | h1 | h1
              · exact Finset.disjoint_left.mp hdisj_T_T1 hw₀T (by simp [h1])
              · exact (Finset.mem_sdiff.mp ha1X').2 (by rw [hX1_eq, ← h1]; exact Finset.mem_union_left _ hw₀T)
              · exact (Finset.mem_sdiff.mp ha2X').2 (by rw [hX1_eq, ← h1]; exact Finset.mem_union_left _ hw₀T)
              · exact (Finset.mem_sdiff.mp ha3X').2 (by rw [hX1_eq, ← h1]; exact Finset.mem_union_left _ hw₀T)
      · have hw₀T : w₀ = x ∨ w₀ = y ∨ w₀ = z := by
          have : w₀ ∈ ({x0, y0, z0} : Finset (Fin n)) := by simp [hw₀0]
          rw [← hTeq0] at this; simpa using this
        exact ⟨w₀, hw₀T, hwy'⟩
    -- Since `n = 18`, `crossArcs D T T₁ ≤ 4`, so `y'` sends NO arcs to `T`!
    have hy'_not_T : ∀ w : Fin n, (w = x ∨ w = y ∨ w = z) → ¬ D.adj y' w := by
      intro w hw hy'w
      obtain ⟨w₀, hw₀T, hw₀y'⟩ := hT_to_y'
      let E5 : Finset (Fin n × Fin n) := {(u, x), (u, y), (u, z), (y', w), (w₀, y')}
      have hw₀_ne_u : w₀ ≠ u := fun heq => Finset.disjoint_left.mp hdisj_T_T1 (by simpa using hw₀T) (by rw [heq]; simp)
      have hw₀_ne_y' : w₀ ≠ y' := fun heq => Finset.disjoint_left.mp hdisj_T_T1 (by simpa using hw₀T) (by rw [heq]; simp)
      have hE5_card : E5.card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [hT.1, hT.2.2.1.symm, hu_ne_y', hw₀_ne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hT.2.1, hu_ne_y', hw₀_ne_u.symm]),
            Finset.card_insert_of_notMem (by simp [hu_ne_y', hw₀_ne_u.symm]),
            Finset.card_pair (by intro heq; exact hw₀_ne_y' (Prod.mk.inj heq).1.symm)]
      have hE5_le : 5 ≤ crossArcs D {x, y, z} {u, x', y'} := by
        rw [← hE5_card]
        refine crossArcs_ge_of_subset E5 fun e he => ?_
        simp only [E5, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact ⟨Or.inr ⟨by simp, by simp⟩, hux⟩
        · exact ⟨Or.inr ⟨by simp, by simp⟩, huy⟩
        · exact ⟨Or.inr ⟨by simp, by simp⟩, huz⟩
        · exact ⟨Or.inr ⟨by simp, by simp [hw]⟩, hy'w⟩
        · exact ⟨Or.inl ⟨by simpa using hw₀T, by simp⟩, hw₀y'⟩
      have h12 := h.card_add_crossArcs_le_22 hT hT1 hdisj_T_T1; omega
    -- For every `w ∈ {a₅, a₆, q₁, q₂}`, `¬ D.adj y' w` (else `[w, a₁, y']` has 3 dominators disjoint from `{x', a₁, a₂, a₃}`, forcing `d⁻(y') ≥ 7`, contradicting `d⁻(y') = 5`!)
    have hy'_not_dom_a1 : ∀ w : Fin n, D.adj w a₁ → ¬ D.adj y' w := by
      intro w hwa1 hy'w
      have hTw : IsTriangle D w a₁ y' := isTriangle_of_adj hwa1 ha1y' hy'w
      obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, hb1, hb2, hb3⟩ := h.exists_three_doms hTw
      have hb_not_base : ∀ b : Fin n, b ≠ a₁ → D.adj b a₁ → b ∉ ({x', a₁, a₂, a₃} : Finset (Fin n)) := by
        intro b hba1 hba1_adj hb_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with h1 | h1 | h1 | h1
        · exact h.hori a₁ x' ha1x' (h1 ▸ hba1_adj)
        · exact hba1 h1
        · exact ha23_not_a1.1 (h1 ▸ hba1_adj)
        · exact ha23_not_a1.2 (h1 ▸ hba1_adj)
      have h1nb := hb_not_base b₁ hb1.2.1 hb1.2.2.2.2.1
      have h2nb := hb_not_base b₂ hb2.2.1 hb2.2.2.2.2.1
      have h3nb := hb_not_base b₃ hb3.2.1 hb3.2.2.2.2.1
      have hsub : insert b₁ (insert b₂ (insert b₃ ({x', a₁, a₂, a₃} : Finset (Fin n)))) ⊆ inNeighbors D y' := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1.2.2.2.2.2⟩
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2.2.2.2.2.2⟩
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb3.2.2.2.2.2⟩
            · exact hNin_y'_base hv4
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hb12, hb13, h1nb]),
          Finset.card_insert_of_notMem (by simp [hb23, h2nb]),
          Finset.card_insert_of_notMem h3nb, hNin_y'_base_card] at hc
      change 7 ≤ inDeg D y' at hc; omega
    -- Therefore `outNeighbors D y' ⊆ {u, z'} ∪ (univ \ S15)` (size `2 + 3 = 5`!), forcing equality!
    let Rem3 : Finset (Fin n) := Finset.univ \ S15
    have hRem3_card : Rem3.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS15_card, hn_eq_18]
    have hy'_out_sub : outNeighbors D y' ⊆ insert u (insert z' Rem3) := by
      intro w hw
      have hy'w : D.adj y' w := (Finset.mem_filter.mp hw).2
      by_cases hwS : w ∈ S15
      · rcases Finset.mem_insert.mp hwS with h1 | hw2
        · exact (hy'_not_dom_a1 q₁ hq1a1 (h1 ▸ hy'w)).elim
        · rcases Finset.mem_insert.mp hw2 with h1 | hwF
          · exact (hy'_not_dom_a1 q₂ hq2a1 (h1 ▸ hy'w)).elim
          · rcases Finset.mem_insert.mp hwF with h1 | hwXA
            · rw [h1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp hwXA with hwX | hwA
              · rw [hX1_eq] at hwX
                rcases Finset.mem_union.mp hwX with hwT | hwT1
                · exact (hy'_not_T w (by simp at hwT; exact hwT) hy'w).elim
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hwT1
                  rcases hwT1 with h1 | h1 | h1
                  · rw [h1]; exact Finset.mem_insert_self _ _
                  · exact (h.hori x' y' hT1.2.2.2.2.1 (h1 ▸ hy'w)).elim
                  · exact (D.loopless y' (h1 ▸ hy'w)).elim
              · simp only [A16, Finset.mem_insert, Finset.mem_singleton] at hwA
                rcases hwA with h1 | h1 | h1 | h1 | h1 | h1
                · exact (h.hori a₁ y' ha1y' (h1 ▸ hy'w)).elim
                · exact (h.hori a₂ y' ha2y' (h1 ▸ hy'w)).elim
                · exact (h.hori a₃ y' ha3y' (h1 ▸ hy'w)).elim
                · exact (hnot_y'a4 (h1 ▸ hy'w)).elim
                · exact (hy'_not_dom_a1 a₅ ha5a1 (h1 ▸ hy'w)).elim
                · exact (hy'_not_dom_a1 a₆ ha6a1 (h1 ▸ hy'w)).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩))
    have hu_not_z'Rem : u ∉ insert z' Rem3 := by
      rw [Finset.mem_insert]; push Not
      exact ⟨fun heq => D.loopless u (heq ▸ huz'), fun hm => (Finset.mem_sdiff.mp hm).2
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu_F13))⟩
    have hz'_not_Rem : z' ∉ Rem3 := fun hm => (Finset.mem_sdiff.mp hm).2
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have hy'_out_eq : outNeighbors D y' = insert u (insert z' Rem3) :=
      Finset.eq_of_subset_of_card_le hy'_out_sub (by
        rw [Finset.card_insert_of_notMem hu_not_z'Rem, Finset.card_insert_of_notMem hz'_not_Rem, hRem3_card]
        exact (h.hout5 y').ge)
    -- Every `v ∈ Rem3` has `inDeg D v = 3` and `y' → v`, forcing `z' → v`!
    have hz'_to_Rem3 : ∀ v ∈ Rem3, D.adj z' v := by
      intro v hvR
      have hv_notS : v ∉ S15 := (Finset.mem_sdiff.mp hvR).2
      have hv_eq3 : inDeg D v = 3 := houtS15_eq3 v hv_notS
      have hy'v : D.adj y' v := by
        have : v ∈ outNeighbors D y' := by rw [hy'_out_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvR)
        exact (Finset.mem_filter.mp this).2
      obtain ⟨c, hc_ind, hc_in⟩ := arcDominated_inNeighbors_has_induced_dirCycle h.hdom ⟨y', hy'v⟩
      have hlen3 : c.length = 3 := by
        have hge3 := oriented_dicycle_length_ge_three h.hori hc_ind.1
        have hsub : c.toFinset ⊆ inNeighbors D v := fun q hq =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ q, hc_in q (List.mem_toFinset.mp hq)⟩
        have hle := Finset.card_le_card hsub
        rw [List.toFinset_card_of_nodup hc_ind.1.2.1] at hle
        change c.length ≤ inDeg D v at hle; omega
      have hc_eq : c.toFinset = inNeighbors D v :=
        Finset.eq_of_subset_of_card_le
          (fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_univ q, hc_in q (List.mem_toFinset.mp hq)⟩)
          (by
            rw [List.toFinset_card_of_nodup hc_ind.1.2.1, hlen3]
            change inDeg D v ≤ 3; omega)
      have hy'_c : y' ∈ c := List.mem_toFinset.mp (by rw [hc_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'v⟩)
      obtain ⟨rest, hrot, _, hmem_rot⟩ := dicycle_rotate hc_ind.1 hy'_c
      have hlen_rot : (y' :: rest).length = 3 := by
        have h1 : (y' :: rest).toFinset = c.toFinset := by
          ext q; simp only [List.mem_toFinset]; exact hmem_rot q
        have h2 := congrArg Finset.card h1
        rw [List.toFinset_card_of_nodup hrot.2.1, List.toFinset_card_of_nodup hc_ind.1.2.1] at h2
        omega
      match rest, hlen_rot with
      | [q, p], _ =>
        have hy'q : D.adj y' q := hrot.2.2.1.1
        have hqp : D.adj q p := hrot.2.2.1.2.1
        have hpy' : D.adj p y' := by
          have := hrot.2.2.2
          simp only [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton, List.head_cons] at this
          exact this
        have hqY : q ∈ triVerts D := (mem_triVerts_of_isTriangle (isTriangle_of_adj hy'q hqp hpy')).2.1
        have hqv : D.adj q v := hc_in q ((hmem_rot q).mp (by simp))
        -- `q ∈ outNeighbors D y' = insert u (insert z' Rem3)`:
        have hq_out : q ∈ insert u (insert z' Rem3) := by
          rw [← hy'_out_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hy'q⟩
        rcases Finset.mem_insert.mp hq_out with rfl | hq2
        · -- `q = u`: impossible because `N⁺(u) ⊆ F13 ⊆ S15`, whereas `v ∉ S15`!
          exfalso
          have hvS : v ∈ S15 := by
            rcases (hu_out' v).mp hqv with rfl | rfl | rfl | rfl | rfl
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (by rw [hX1_eq]; simp))))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (by rw [hX1_eq]; simp))))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ (by rw [hX1_eq]; simp))))
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'_F13)
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          exact hv_notS hvS
        · rcases Finset.mem_insert.mp hq2 with rfl | hqR
          · exact hqv
          · -- `q ∈ Rem3`: impossible because `q ∈ triVerts D` (so `inDeg D q ≥ 5`), whereas `∀ w ∈ Rem3, inDeg D w = 3`!
            exfalso
            have hq5 := h.inDeg_D_Y_ge_five hqY
            have hq3 := houtS15_eq3 q (Finset.mem_sdiff.mp hqR).2
            omega
    -- Finally, `z'` has 6 DISTINCT out-neighbors `{x', a₁, a₄} ∪ Rem3`, contradicting `outDeg D z' = 5`!
    have hdisj_z' : Disjoint ({x', a₁, a₄} : Finset (Fin n)) Rem3 := by
      rw [Finset.disjoint_left]; intro v hv hvR
      have hv_notS := (Finset.mem_sdiff.mp hvR).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hv_notS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'_F13))
      · exact hv_notS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1_F13))
      · exact hv_notS (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (by simp [A16])))))
    have hsub_z' : ({x', a₁, a₄} : Finset (Fin n)) ∪ Rem3 ⊆ outNeighbors D z' := by
      intro v hv; refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
      rcases Finset.mem_union.mp hv with hv3 | hvR
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
        rcases hv3 with rfl | rfl | rfl; exact hT'.2.2.2.2.2; exact hz'a1; exact hz'a4
      · exact hz'_to_Rem3 v hvR
    have hx'_ne_a4 : x' ≠ a₄ := fun heq => D.loopless x' (heq ▸ hx'a4)
    have ha1_ne_a4 : a₁ ≠ a₄ := fun heq => D.loopless a₁ (heq ▸ ha4a1)
    have hcard_z' := Finset.card_le_card hsub_z'
    rw [Finset.card_union_of_disjoint hdisj_z',
        Finset.card_insert_of_notMem (by simp [ha1_ne_x'.symm, hx'_ne_a4]),
        Finset.card_pair ha1_ne_a4, hRem3_card] at hcard_z'
    have h5 : (outNeighbors D z').card = 5 := h.hout5 z'
    omega
  · -- Subcase C1: `z' ∉ {r, s, t}` ⇒ `r, s, t ∉ F13`, `|S| = 16`, `d⁻(u), d⁻(a₁), d⁻(x') ≥ 7` ⇒ `n ≥ 19`, contradicting `n ≤ 18`!
    push Not at hz'_in
    have hr_notF : r ∉ F13 := fun hF => hz'_in.1 (hdomT3_F13 r hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2 hF).symm
    have hs_notF : s ∉ F13 := fun hF => hz'_in.2.1 (hdomT3_F13 s hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hF).symm
    have ht_notF : t ∉ F13 := fun hF => hz'_in.2.2 (hdomT3_F13 t ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2 hF).symm
    let S16 : Finset (Fin n) := insert r (insert s (insert t F13))
    have hS16_card : S16.card = 16 := by
      rw [Finset.card_insert_of_notMem (by simp [hrs, hrt, hr_notF]),
          Finset.card_insert_of_notMem (by simp [hst, hs_notF]),
          Finset.card_insert_of_notMem ht_notF, hF13_card]
    have hS16_Y : S16 ⊆ triVerts D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, x', hT3, hr⟩)
      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, x', hT3, hs⟩)
        · rcases Finset.mem_insert.mp hv3 with rfl | hvF
          · exact h.domTriVerts_subset_triVerts (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₄, a₁, x', hT3, ht⟩)
          · exact hF13_sub_Y hvF
    have ha1_ge7 : 7 ≤ inDeg D a₁ := by
      have hsub : insert r (insert s (insert t ({z, a₄, a₅, a₆} : Finset (Fin n)))) ⊆ inNeighbors D a₁ := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.2.2.1⟩
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2.2.1⟩
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2.2.1⟩
            · exact hNin_a1_base hv4
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hrs h1
            rcases Finset.mem_insert.mp hm2 with h2 | hm3; exact hrt h2; exact hr_notF (hbase_a1_F hm3)),
          Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hst h1; exact hs_notF (hbase_a1_F hm2)),
          Finset.card_insert_of_notMem (fun hm => ht_notF (hbase_a1_F hm)), hNin_a1_base_card] at hc
      exact hc
    have hx'_ge7 : 7 ≤ inDeg D x' := by
      have hsub : insert r (insert s (insert t ({u, a₁, a₂, a₃} : Finset (Fin n)))) ⊆ inNeighbors D x' := by
        intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2.2.2.2.2⟩
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.2.2.2.2⟩
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2.2.2.2.2⟩
            · exact hNin_x'_base hv4
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hrs h1
            rcases Finset.mem_insert.mp hm2 with h2 | hm3; exact hrt h2; exact hr_notF (hbase_x'_F hm3)),
          Finset.card_insert_of_notMem (fun hm => by
            rcases Finset.mem_insert.mp hm with h1 | hm2; exact hst h1; exact hs_notF (hbase_x'_F hm2)),
          Finset.card_insert_of_notMem (fun hm => ht_notF (hbase_x'_F hm)), hNin_x'_base_card] at hc
      exact hc
    have hsum := (h.inDeg_sum_bound_three S16 hS16_Y u a₁ x' hu_ne_a1 hu_ne_x' ha1_ne_x'
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu_F13)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha1_F13)))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx'_F13)))
      hu_in_ge7 ha1_ge7 hx'_ge7).1
    rw [hS16_card] at hsum; omega

end TriangleCasePart2

/-! ## Section 6: Main Theorems — Bermond–Thomassen Conjecture for `k = 3` -/

section MainTheorem

private lemma bermond_thomassen_k3_fin :
    ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (D : Digraph (Fin n)),
      (arcFinset D).card = m → (∀ v : Fin n, 5 ≤ outDeg D v) →
      HasKDisjointDirCycles D 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro hn m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro D hm hdeg5
      by_contra hno3
      -- Step 1: Every vertex has out-degree exactly `5`.
      have hout5 : ∀ v : Fin n, outDeg D v = 5 := by
        intro v
        have h5 := hdeg5 v
        by_contra hne5
        have hge6 : 6 ≤ outDeg D v := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < outDeg D v)
        have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
        let D' := deleteArc D v w
        have hD'_sub : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
        have harc' : arcFinset D' = (arcFinset D).erase (v, w) := by
          ext ⟨a, b⟩; simp [arcFinset, D', deleteArc, and_comm]
        have hm' : (arcFinset D').card < m := by
          have hmem : (v, w) ∈ arcFinset D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
          rw [harc', Finset.card_erase_of_mem hmem, hm]
          have hpos : 0 < (arcFinset D).card := Finset.card_pos.mpr ⟨(v, w), hmem⟩
          omega
        have hdeg5' : ∀ u : Fin n, 5 ≤ outDeg D' u := by
          intro u
          by_cases huv : u = v
          · subst huv
            have heq : (Finset.univ.filter fun x => D'.adj u x) =
                (Finset.univ.filter fun x => D.adj u x).erase w := by
              ext x; simp [D', deleteArc, and_comm]
            unfold outDeg; rw [heq, Finset.card_erase_of_mem hw]
            change 5 ≤ outDeg D u - 1; omega
          · have heq : (Finset.univ.filter fun x => D'.adj u x) =
                Finset.univ.filter fun x => D.adj u x := by
              ext x; simp [D', deleteArc, huv]
            unfold outDeg; rw [heq]; exact hdeg5 u
        exact hno3 (hasKDisjointDirCycles_of_subdigraph hD'_sub
          (ih_m (arcFinset D').card hm' D' rfl hdeg5'))
      -- Step 2: `6 ≤ n`.
      have hn6 : 6 ≤ n := by
        let v₀ : Fin n := ⟨0, hn⟩
        have hsub : Finset.univ.filter (fun u => D.adj v₀ u) ⊆ Finset.univ.erase v₀ := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => D.loopless v₀ (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ u⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hc
        change outDeg D v₀ ≤ n - 1 at hc
        have := hout5 v₀; omega
      -- Helper: apply `ih_n` to any digraph on `{v : Fin n // v ≠ x}` with `δ⁺ ≥ 5`.
      have hrec_sub : ∀ (x : Fin n) (D' : Digraph {v : Fin n // v ≠ x}),
          (∀ u, 5 ≤ outDeg D' u) → HasKDisjointDirCycles D' 3 := by
        intro x D' hdeg'
        have hcard' : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
          have h1 : Fintype.card {v : Fin n // v ≠ x} + 1 = Fintype.card (Fin n) := by
            simpa [Fintype.card_subtype_compl] using
              (Nat.sub_add_cancel (by rw [Fintype.card_fin]; omega : 1 ≤ Fintype.card (Fin n)))
          rw [Fintype.card_fin] at h1; omega
        let e : Fin (n - 1) ≃ {v : Fin n // v ≠ x} := (Fintype.equivFinOfCardEq hcard').symm
        let D'' := D'.comap e
        have hdeg'' : ∀ i : Fin (n - 1), 5 ≤ outDeg D'' i := fun i => by
          have heq : outDeg D'' i = outDeg D' (e i) := by
            refine Finset.card_bij (fun j _ => e j)
              (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ _ _ h => e.injective h) fun w hw => ?_
            refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
            simpa [D'', Digraph.comap] using (Finset.mem_filter.mp hw).2
          rw [heq]; exact hdeg' (e i)
        have h3'' := ih_n (n - 1) (by omega) (by omega) (arcFinset D'').card D'' rfl hdeg''
        exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h3''
      -- Step 3: Every vertex has `1 ≤ inDeg D v`.
      have hin1 : ∀ v : Fin n, 1 ≤ inDeg D v := by
        intro z
        by_contra h0
        have hno_in : ∀ u : Fin n, ¬ D.adj u z := fun u huz => by
          have hpos : 0 < inDeg D z := Finset.card_pos.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huz⟩⟩
          omega
        let D' : Digraph {v : Fin n // v ≠ z} :=
          { adj := fun a b => D.adj a.1 b.1, loopless := fun a => D.loopless a.1 }
        have hdeg' : ∀ u : {v : Fin n // v ≠ z}, 5 ≤ outDeg D' u := fun u => by
          have heq : outDeg D' u = outDeg D u.1 := by
            refine Finset.card_bij (fun b _ => b.1)
              (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
              (fun _ _ _ _ h => Subtype.ext h) fun w hw => ?_
            have huw : D.adj u.1 w := (Finset.mem_filter.mp hw).2
            have hwz : w ≠ z := fun h => hno_in u.1 (h ▸ huw)
            exact ⟨⟨w, hwz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
          rw [heq]; exact hdeg5 u.1
        exact hno3 (hasKDisjointDirCycles_of_inj_hom Subtype.val Subtype.val_injective
          (fun _ _ h => h) (hrec_sub z D' hdeg'))
      -- Step 4: `D` has no digons (`IsOriented D`), via deleting any digon and applying `bermond_thomassen_k2`.
      have hori : IsOriented D := by
        intro a b hab hba
        have hab_ne : a ≠ b := fun h => D.loopless a (h ▸ hab)
        let S : Finset (Fin n) := Finset.univ \ ({a, b} : Finset (Fin n))
        have hScard : S.card = n - 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, Finset.card_pair hab_ne]
        have hSne : Nonempty {v : Fin n // v ∈ S} := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card); exact ⟨⟨w, hw⟩⟩
        have hdegS : ∀ u : {v : Fin n // v ∈ S}, 3 ≤ outDeg (D.induce S) u := by
          intro u
          have h1 : outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
            refine Finset.card_bij (fun w _ => w.1)
              (fun w hw => Finset.mem_filter.mpr ⟨w.2, (Finset.mem_filter.mp hw).2⟩)
              (fun _ _ _ _ heq => Subtype.ext heq) fun w hw => ?_
            rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
            exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩
          rw [h1]
          have hsub : outNeighbors D u.1 ⊆ (S.filter fun w => D.adj u.1 w) ∪ {a, b} := by
            intro w hw
            have huw := (Finset.mem_filter.mp hw).2
            by_cases hwab : w ∈ ({a, b} : Finset (Fin n))
            · exact Finset.mem_union_right _ hwab
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwab⟩, huw⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_pair hab_ne] at hc
          have h5 : (outNeighbors D u.1).card = 5 := hout5 u.1
          omega
        obtain ⟨C, hC, hCdisj⟩ := bermond_thomassen_k2 (D.induce S) hdegS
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
      -- Step 5: `IsArcDominated D` via `contractArc D x y`!
      have hdom : IsArcDominated D := by
        intro x y hxy
        by_contra hno_u
        push Not at hno_u
        have hdeg_c : ∀ a : {v : Fin n // v ≠ x}, 5 ≤ outDeg (contractArc D x y) a := by
          intro a
          by_cases hay : a.1 = y
          · have hle : outDeg D y ≤ outDeg (contractArc D x y) a := by
              refine Finset.card_le_card_of_injOn (fun w => if h : w = x then a else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have hyw : D.adj y w := (Finset.mem_filter.mp hw).2
                have hwx : w ≠ x := fun h => hori x y hxy (h ▸ hyw)
                have hwy : w ≠ y := fun h => D.loopless y (h ▸ hyw)
                simp only [hwx, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  fun h => hwy (hay ▸ congrArg Subtype.val h).symm, ?_⟩
                simp only [hay, ↓reduceIte]; exact hyw
              · intro w₁ hw₁ w₂ hw₂ heq
                have hw₁x : w₁ ≠ x := fun h => hori x y hxy (h ▸ (Finset.mem_filter.mp hw₁).2)
                have hw₂x : w₂ ≠ x := fun h => hori x y hxy (h ▸ (Finset.mem_filter.mp hw₂).2)
                simp only [hw₁x, hw₂x, ↓reduceDIte] at heq; exact congrArg Subtype.val heq
            have := hdeg5 y; omega
          · have hne_yx : y ≠ x := fun h => D.loopless x (h ▸ hxy)
            let y' : {v : Fin n // v ≠ x} := ⟨y, hne_yx⟩
            have hle : outDeg D a.1 ≤ outDeg (contractArc D x y) a := by
              refine Finset.card_le_card_of_injOn (fun w => if h : w = x then y' else ⟨w, h⟩) ?_ ?_
              · intro w hw
                have haw : D.adj a.1 w := (Finset.mem_filter.mp hw).2
                by_cases hwx : w = x
                · subst hwx; simp only [↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => hay (congrArg Subtype.val h), ?_⟩
                  simp only [hay, y', ↓reduceIte]; exact Or.inr haw
                · simp only [hwx, ↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => D.loopless a.1 (congrArg Subtype.val h ▸ haw), ?_⟩
                  by_cases hwy : w = y
                  · simp only [hay, hwy, ↓reduceIte]; exact Or.inl (hwy ▸ haw)
                  · simp only [hay, hwy, ↓reduceIte]; exact haw
              · intro w₁ hw₁ w₂ hw₂ heq
                have ha1 : D.adj a.1 w₁ := (Finset.mem_filter.mp hw₁).2
                have ha2 : D.adj a.1 w₂ := (Finset.mem_filter.mp hw₂).2
                by_cases h1 : w₁ = x <;> by_cases h2 : w₂ = x
                · exact h1.trans h2.symm
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw2y : w₂ = y := (congrArg Subtype.val heq).symm
                  exact False.elim (hno_u a.1 (h1 ▸ ha1) (hw2y ▸ ha2))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  have hw1y : w₁ = y := congrArg Subtype.val heq
                  exact False.elim (hno_u a.1 (h2 ▸ ha2) (hw1y ▸ ha1))
                · simp only [h1, h2, ↓reduceDIte] at heq
                  exact congrArg Subtype.val heq
            have := hdeg5 a.1; omega
        exact hno3 (hasKDisjointDirCycles_of_contractArc hxy (hrec_sub x (contractArc D x y) hdeg_c))
      -- Step 6: Assemble `MinCE n D` and eliminate both the triangle-free and triangle cases!
      have hCE : MinCE n D := ⟨hn, hout5, hin1, hno3, hori, hdom⟩
      by_cases hex : ∃ a b c : Fin n, IsTriangle D a b c
      · rcases hCE.exists_disjoint_triangles_or_common_vertex hex with h2tri | ⟨x, hcommon⟩
        · exact hCE.two_disjoint_triangles_false h2tri
        · exact hCE.all_triangles_share_vertex_false hex x hcommon
      · push Not at hex
        exact hCE.no_triangle_false hex

/-- **Bermond–Thomassen Conjecture for `k = 3` (Lichiardopol–Pór–Sereni 2009):**
Every finite nonempty loopless digraph (digons allowed) with minimum out-degree at least `5`
contains three pairwise vertex-disjoint simple directed cycles. -/
theorem bermond_thomassen_k3 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 5 ≤ outDeg D v) :
    HasKDisjointDirCycles D 3 := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D' := D.comap e
  have hdeg' : ∀ i : Fin (Fintype.card V), 5 ≤ outDeg D' i := fun i => by
    have heq : outDeg D' i = outDeg D (e i) := by
      refine Finset.card_bij (fun j _ => e j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => e.injective h) fun w hw => ?_
      refine ⟨e.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply w⟩
      simpa [D', Digraph.comap] using (Finset.mem_filter.mp hw).2
    rw [heq]; exact hdeg (e i)
  have h3 := bermond_thomassen_k3_fin (Fintype.card V) Fintype.card_pos (arcFinset D').card D' rfl hdeg'
  exact hasKDisjointDirCycles_of_inj_hom e e.injective (fun _ _ h => h) h3

/-- **Bermond–Thomassen `k = 3` (`vcycNum` form):**
Every finite nonempty loopless digraph with minimum out-degree at least `5` has `3 ≤ vcycNum D`. -/
theorem bermond_thomassen_k3_vcycNum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hdeg : ∀ v : V, 5 ≤ outDeg D v) :
    3 ≤ vcycNum D :=
  (hasKDisjointDirCycles_iff_le_vcycNum D 3).mp (bermond_thomassen_k3 D hdeg)

end MainTheorem

end DATG.Targets.BT.ExactK3

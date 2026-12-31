/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.FeedbackEntrances
import DATG.Core.LayeredGirth
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# DATG.Core.SelectedCycleRotation — Arbitrary-Girth Selected-Tree Saturation, Minimum-Unselected-Edge Rotation Trichotomy, Source Test, & 342-Vertex Girth-6 Cayley Model

Pure directed-graph theory engine for girth-saturated arc-dominated orientations and minimum
unselected-edge cycle rotation:

1. **Section 1 — Arbitrary-Girth Selected-Tree Saturation:**
   - `IsRootedArborescence`, `selectedOutSubdigraph`, `isRootedArborescence_arc_card_and_unique_path`.
   - `selected_tree_of_girth_saturation`: in any finite oriented arc-dominated digraph of girth
     at least `g ≥ 3` that is `(g + 1)`-out-regular with acyclic open out-neighborhoods, every
     local in-cycle `C_y` has exact length `g`, each `O(x)` has a unique source `f(x)` (the
     unique unselected exit), every unselected exit has no `2`-step bypass, `C_y` is the unique
     cycle in `I(y)`, every selected arc `x → y` has a unique common predecessor (lying on `C_y`),
     and the selected internal arcs on `O(z)` form a `g`-arc spanning arborescence rooted at `f(z)`.
2. **Section 2 — Minimum-Unselected-Edge Rotation Trichotomy:**
   - `cycleSteps`, `unselectedCount`, `IsAdmissibleCycle`.
   - `minimum_unselected_rotation`: in any arc-dominated orientation of girth `g ≥ 4` with
     specified induced in-cycles `C_y`, unique unselected exits `f(x)` without `2`-step bypasses,
     `¬ HasDisjointDirCycles D 4`, and a cycle `A` with at least one `g`-cycle receiving no arcs
     from `A`, minimizing the unselected-edge count `m` yields an exact trichotomy:
     (1) `m = 0` (all-selected admissible `g`-cycle),
     (2) an unselected arc `x → w` on a minimizer with a length-`2` path `A → C_w → w`, or
     (3) `m = 1` with a periodic sequence `b : ZMod p → V` (`p > 0`) such that `b(i + 1) → b(i)`
         is selected, `f(b i) = b(i + g - 1)`, every consecutive `g`-window is a minimizing
         admissible `g`-cycle, and neither `b i` nor `C (b i)` receives arcs from `A`.
3. **Section 3 — Source Far-Cycle Test:**
   - `source_far_cycle` and `source_far_inCycle`: in a strongly connected girth-`≥ 6` arc-dominated
     orientation with `¬ HasDisjointDirCycles D 4`, any proper nonempty `W` receiving no arcs from
     a cycle `A` and containing two vertex-disjoint cycles forces `u ∉ W`, `w ∈ W` with `u → w`
     and a directed cycle inside `(W ∩ I(u)) \ outBall D w 3`.
4. **Section 4 — 342-Vertex Nonabelian Girth-6 Cayley Model:**
   - Explicit semidirect product `ZMod 19 × ZMod 18` (`(u, i)(v, j) = (u + 11^i v, i + j)`) with
     `7` generators realizing local girth-`6` spanning arborescences at all `342` vertices,
     exact girth `6`, strong connectivity, at most `2` common targets between any two distinct
     rows, and `19` pairwise vertex-disjoint `6`-cycles (`cayley_342_girth6_local_arborescence_model`).
-/

namespace DATG.Core.SelectedCycleRotation

open Finset
open scoped BigOperators

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking
open DATG.Core.FeedbackEntrances
open DATG.Core.GaloisResidual (ReachIn)
open DATG.Core.LayeredGirth (outBall mem_outBall dirDist dirDist_le_coe_iff HasDirWalk
  hasDirWalk_one_iff hasDirWalk_trans hasDirWalk_snoc hasDirWalk_succ_iff_snoc hasDirWalk_map)

/-! ## Private Walk Helpers -/

section WalkHelpers

open scoped Classical

variable {V : Type*}

private lemma dicycle_exists_pred {D : Digraph V} {c : List V}
    (hc : IsDirCycle D c) {v : V} (hv : v ∈ c) :
    ∃ u ∈ c, D.adj u v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have h2 := dicycle_length_ge_two hc
  let j : ℕ := (i + c.length - 1) % c.length
  have hj : j < c.length := Nat.mod_lt _ (by omega)
  have hadj := dicycle_adj_succ hc j hj
  have hmod : (j + 1) % c.length = i := by
    dsimp only [j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i + c.length - 1 + 1 = i + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hge : c[(j + 1) % c.length]'(Nat.mod_lt _ (by omega)) = c[i]'hi := by congr 1
  exact ⟨c[j]'hj, List.getElem_mem hj, hge ▸ hadj⟩

private lemma isDirWalk_of_getElem_scr {D : Digraph V} :
    ∀ {l : List V},
      (∀ (i : ℕ) (hi : i + 1 < l.length), D.adj (l[i]'(by omega)) (l[i + 1]'hi)) →
      IsDirWalk D l
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: r, h =>
    ⟨h 0 (by simp), isDirWalk_of_getElem_scr (l := b :: r) fun i hi => h (i + 1) (by simpa using hi)⟩

/-- Every nonempty closed directed walk contains a simple directed cycle of at most its length. -/
lemma exists_dirCycle_of_closed_walk {D : Digraph V} :
    ∀ {l : List V} (hne : l ≠ []),
      IsDirWalk D l → D.adj (l.getLast hne) (l.head hne) →
      ∃ c : List V, IsDirCycle D c ∧ c.length ≤ l.length := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h n ih =>
    intro hne hw hcl
    by_cases hnd : l.Nodup
    · exact ⟨l, ⟨hne, hnd, hw, hcl⟩, hn.le⟩
    · obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list hnd
      let sub : List V := a :: l₂
      have hsub_ne : sub ≠ [] := List.cons_ne_nil a l₂
      have hsub_lt : sub.length < n := by rw [← hn]; simp [sub]; omega
      have hsplit : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((sub ++ [a]) ++ l₃) := by
        simp [sub, List.append_assoc]
      have hw_sa : IsDirWalk D (sub ++ [a]) := by
        rw [hsplit] at hw
        exact isDirWalk_of_append_left (isDirWalk_of_append_right hw)
      have hsub_w : IsDirWalk D sub := isDirWalk_of_append_left hw_sa
      have hsub_cl : D.adj (sub.getLast hsub_ne) (sub.head hsub_ne) := by
        have hdrop : sub ++ [a] = sub.dropLast ++ sub.getLast hsub_ne :: a :: [] := by
          have := List.dropLast_append_getLast hsub_ne
          calc sub ++ [a] = (sub.dropLast ++ [sub.getLast hsub_ne]) ++ [a] := by rw [this]
            _ = sub.dropLast ++ sub.getLast hsub_ne :: a :: [] := by simp [List.append_assoc]
        rw [hdrop] at hw_sa
        simpa [sub] using isDirWalk_adj_of_cons_append hw_sa
      obtain ⟨c, hc, hcle⟩ := ih sub.length hsub_lt rfl hsub_ne hsub_w hsub_cl
      exact ⟨c, hc, hcle.trans (le_of_lt hsub_lt)⟩

/-- Convert a `ReachIn D k u v` witness into an explicit `IsDirWalk D p` of length `k + 1`. -/
lemma exists_dirWalk_of_reachIn {D : Digraph V} :
    ∀ {k : ℕ} {u v : V}, ReachIn D k u v →
      ∃ p : List V, ∃ hne : p ≠ [],
        p.length = k + 1 ∧ IsDirWalk D p ∧ p.head hne = u ∧ p.getLast hne = v
  | 0, u, v, h => by
    change u = v at h; subst h
    exact ⟨[u], List.cons_ne_nil _ _, rfl, trivial, rfl, rfl⟩
  | k + 1, u, v, ⟨w, huw, hwv⟩ => by
    obtain ⟨p, hpne, hplen, hpw, hphd, hplt⟩ := exists_dirWalk_of_reachIn hwv
    refine ⟨u :: p, List.cons_ne_nil u p, by simp [hplen], ?_, rfl, by rw [List.getLast_cons hpne, hplt]⟩
    cases p with
    | nil => exact (hpne rfl).elim
    | cons b r => simp only [List.head_cons] at hphd; subst hphd; exact ⟨huw, hpw⟩

/-- Any directed cycle of length equal to the girth floor `g` is automatically induced (chordless). -/
lemma isInducedDirCycle_of_girth_eq {D : Digraph V} {g : ℕ}
    (hg : ∀ c : List V, IsDirCycle D c → g ≤ c.length)
    {C : List V} (hC : IsDirCycle D C) (hClen : C.length = g) :
    IsInducedDirCycle D C := by
  refine ⟨hC, fun i j hi hj hadj => ?_⟩
  by_contra hne_succ
  have h2 : 2 ≤ C.length := dicycle_length_ge_two hC
  have hlen_pos : 0 < C.length := by omega
  let d : ℕ := (i + C.length - j) % C.length
  let p : List V := List.ofFn fun t : Fin (d + 1) => C[(j + t.1) % C.length]'(Nat.mod_lt _ hlen_pos)
  have hplen : p.length = d + 1 := List.length_ofFn
  have hpne : p ≠ [] := fun h => by rw [h] at hplen; simp at hplen
  have hphd : p.head hpne = C[j]'hj := by
    rw [List.head_eq_getElem_zero hpne]; simp [p, Nat.mod_eq_of_lt hj]
  have hplt : p.getLast hpne = C[i]'hi := by
    rw [List.getLast_eq_getElem hpne]
    simp only [p, List.getElem_ofFn]; congr 1
    have hidx : p.length - 1 = d := by omega
    rw [hidx]; dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + C.length - j) = i + C.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hpw : IsDirWalk D p := by
    refine isDirWalk_of_getElem_scr fun t ht => ?_
    simp only [p, List.getElem_ofFn]
    have hadj' := dicycle_adj_succ hC ((j + t) % C.length) (Nat.mod_lt _ hlen_pos)
    have hmod : ((j + t) % C.length + 1) % C.length = (j + (t + 1)) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hge : C[((j + t) % C.length + 1) % C.length]'(Nat.mod_lt _ hlen_pos) =
        C[(j + (t + 1)) % C.length]'(Nat.mod_lt _ hlen_pos) := by congr 1
    exact hge ▸ hadj'
  obtain ⟨c', hc', hc'_le⟩ := exists_dirCycle_of_closed_walk hpne hpw (by rw [hplt, hphd]; exact hadj)
  have hc'_ge : g ≤ c'.length := hg c' hc'
  have hd_lt : d < C.length := Nat.mod_lt _ hlen_pos
  have hd_eq : d = C.length - 1 := by omega
  have hj_add : (j + d) % C.length = i := by
    dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : j + (i + C.length - j) = i + C.length := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  rw [hd_eq] at hj_add
  apply hne_succ
  calc j = (j + C.length) % C.length := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    _ = (j + (C.length - 1) + 1) % C.length := by congr 1; omega
    _ = ((j + (C.length - 1)) % C.length + 1 % C.length) % C.length := Nat.add_mod _ _ _
    _ = (i % C.length + 1 % C.length) % C.length := by rw [hj_add, Nat.mod_eq_of_lt hi]
    _ = (i + 1) % C.length := (Nat.add_mod i 1 C.length).symm

end WalkHelpers

/-! ## Section 1: Arbitrary-Girth Selected-Tree Saturation -/

section GirthSaturation

open scoped Classical

variable {V : Type*}

/-- Spanning directed tree (arborescence) rooted at `r`: acyclic digraph where `r` has in-degree
`0`, every non-root vertex has in-degree `1`, and `r` reaches every vertex. -/
def IsRootedArborescence {W : Type*} [Fintype W] (T : Digraph W) (r : W) : Prop :=
  (∀ c : List W, ¬ IsDirCycle T c) ∧
  inDeg T r = 0 ∧
  (∀ y : W, y ≠ r → inDeg T y = 1) ∧
  (∀ y : W, T.Reaches r y)

/-- Selected-arc subdigraph inside `outNeighbors D z` induced by a source selector `f`: keeps
arcs `x → y` within `O(z)` satisfying `y ≠ f x`. -/
def selectedOutSubdigraph [Fintype V] (D : Digraph V) (f : V → V) (z : V) :
    Digraph {v : V // v ∈ outNeighbors D z} where
  adj x y := D.adj x.1 y.1 ∧ y.1 ≠ f x.1
  loopless x h := D.loopless x.1 h.1

/-- Every rooted spanning arborescence `T` on `W` has `|A(T)| + 1 = |W|` arcs and a unique simple
directed path from its root `r` to every vertex `y : W`. -/
theorem isRootedArborescence_arc_card_and_unique_path {W : Type*} [Fintype W] [DecidableEq W]
    {T : Digraph W} {r : W} (harb : IsRootedArborescence T r) :
    (arcFinset T).card + 1 = Fintype.card W ∧
    ∀ y : W, ∃! p : List W, IsDirPath T r y p := by
  rcases harb with ⟨_, hr0, hy1, hreach⟩
  have hcard : (arcFinset T).card + 1 = Fintype.card W := by
    rw [← sum_inDeg_eq_arcFinset_card]
    have hsplit := Finset.add_sum_erase Finset.univ (fun y : W => inDeg T y) (Finset.mem_univ r)
    have hrest : ∑ y ∈ Finset.univ.erase r, inDeg T y = ∑ _y ∈ Finset.univ.erase r, 1 :=
      Finset.sum_congr rfl fun y hy => hy1 y (Finset.mem_erase.mp hy).1
    rw [hr0, zero_add, hrest] at hsplit
    have her : (Finset.univ.erase r).card + 1 = Fintype.card W := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsplit
    omega
  have hrev_uniq : ∀ (l₁ l₂ : List W) (h1 : l₁ ≠ []) (h2 : l₂ ≠ []),
      IsDirWalk (reverseDigraph T) l₁ → IsDirWalk (reverseDigraph T) l₂ →
      l₁.head h1 = l₂.head h2 → l₁.getLast h1 = r → l₂.getLast h2 = r → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro _ h1; exact (h1 rfl).elim
    | cons a t₁ ih =>
      intro l₂ _ h2 hw1 hw2 hhd hl1 hl2
      cases l₂ with
      | nil => exact (h2 rfl).elim
      | cons b t₂ =>
        simp only [List.head_cons] at hhd
        subst hhd
        cases t₁ with
        | nil =>
          cases t₂ with
          | nil => rfl
          | cons c r₂ =>
            simp only [List.getLast_singleton] at hl1
            have hcr : T.adj c r := hl1 ▸ hw2.1
            have hpos : 0 < inDeg T r :=
              Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcr⟩⟩
            omega
        | cons c₁ r₁ =>
          cases t₂ with
          | nil =>
            simp only [List.getLast_singleton] at hl2
            have hcr : T.adj c₁ r := hl2 ▸ hw1.1
            have hpos : 0 < inDeg T r :=
              Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hcr⟩⟩
            omega
          | cons c₂ r₂ =>
            have h1a : T.adj c₁ a := hw1.1
            have h2a : T.adj c₂ a := hw2.1
            have har : a ≠ r := by
              rintro rfl
              have hpos : 0 < inDeg T a :=
                Finset.card_pos.mpr ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h1a⟩⟩
              omega
            have hc_eq : c₁ = c₂ := by
              have h1in : c₁ ∈ Finset.univ.filter fun u => T.adj u a :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h1a⟩
              have h2in : c₂ ∈ Finset.univ.filter fun u => T.adj u a :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, h2a⟩
              obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp (hy1 a har)
              rw [hu₀, Finset.mem_singleton] at h1in h2in
              exact h1in.trans h2in.symm
            subst hc_eq
            congr 1
            exact ih (c₁ :: r₂) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hw1.2 hw2.2 rfl
              (by simpa [List.getLast_cons (List.cons_ne_nil c₁ r₁)] using hl1)
              (by simpa [List.getLast_cons (List.cons_ne_nil c₁ r₂)] using hl2)
  have hwalk_rev : ∀ l : List W, IsDirWalk T l → IsDirWalk (reverseDigraph T) l.reverse := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b rest =>
        intro hw
        have hne_br : (b :: rest).reverse ≠ [] :=
          List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
        have hlast_rev : (b :: rest).reverse.getLast hne_br = b := by simp
        rw [List.reverse_cons]
        exact isDirWalk_append_arc hne_br (List.cons_ne_nil _ _) (ih hw.2) trivial
          (by rw [hlast_rev, List.head_cons]; exact hw.1)
  refine ⟨hcard, fun y => ?_⟩
  obtain ⟨p₀, hp₀⟩ := reaches_iff_exists_dirPath.mp (hreach y)
  refine ⟨p₀, hp₀, fun p hp => ?_⟩
  rcases hp₀ with ⟨hne₀, _, hw₀, hhd₀, hlt₀⟩
  rcases hp with ⟨hne, _, hw, hhd, hlt⟩
  have hrev := hrev_uniq p.reverse p₀.reverse
    (List.reverse_ne_nil_iff.mpr hne) (List.reverse_ne_nil_iff.mpr hne₀)
    (hwalk_rev p hw) (hwalk_rev p₀ hw₀)
    (by rw [List.head_reverse, List.head_reverse, hlt, hlt₀])
    (by rw [List.getLast_reverse, hhd])
    (by rw [List.getLast_reverse, hhd₀])
  simpa using congrArg List.reverse hrev

/-- **Arbitrary-Girth Selected-Tree Saturation Theorem:**
In any finite oriented arc-dominated digraph `D` of girth at least `g ≥ 3` that is
`(g + 1)`-out-regular with acyclic open out-neighborhoods `O(x)`:
1. Every vertex `y` has an induced in-cycle `C y ⊆ I(y)` of exact length `g`;
2. Every `O(x)` has a unique source `f x` (the unique unselected exit), with `x ∈ C y ↔ y ≠ f x`
   for all `y ∈ O(x)`;
3. Every unselected arc `x → f x` has zero `2`-step bypasses (`Disjoint (O(x)) (I(f x))`);
4. Every `x ∈ I(y) \ C y` has no out-neighbor in `I(y)`, so `C y` is the unique cycle in `I(y)`;
5. Every selected arc `x → y` (`y ≠ f x`) has a unique common predecessor `p₀ ∈ C y`;
6. For every `z`, `selectedOutSubdigraph D f z` is a `g`-arc spanning arborescence rooted at `f z`. -/
theorem selected_tree_of_girth_saturation [Fintype V] [DecidableEq V]
    {D : Digraph V} {g : ℕ} (hg3 : 3 ≤ g)
    (_hori : IsOriented D) (hdom : IsArcDominated D)
    (hgirth : ∀ c : List V, IsDirCycle D c → g ≤ c.length)
    (hreg : ∀ v : V, outDeg D v = g + 1)
    (hacyc : ∀ x : V, AcyclicOn D (outNeighbors D x)) :
    ∃ (f : V → V) (C : V → List V),
      (∀ y : V, IsInducedDirCycle D (C y) ∧ (C y).length = g ∧ ∀ u ∈ C y, D.adj u y) ∧
      (∀ x : V,
        f x ∈ outNeighbors D x ∧
        (∀ w ∈ outNeighbors D x, ¬ D.adj w (f x)) ∧
        (∀ s ∈ outNeighbors D x, (∀ w ∈ outNeighbors D x, ¬ D.adj w s) → s = f x) ∧
        ∀ y ∈ outNeighbors D x, x ∈ C y ↔ y ≠ f x) ∧
      (∀ x : V, Disjoint (outNeighbors D x) (inNeighbors D (f x))) ∧
      (∀ y : V, ∀ x ∈ inNeighbors D y, x ∉ C y → ∀ u ∈ inNeighbors D y, ¬ D.adj x u) ∧
      (∀ y : V, ∀ c : List V, IsDirCycle D c → (∀ u ∈ c, D.adj u y) → c.toFinset = (C y).toFinset) ∧
      (∀ x y : V, D.adj x y → y ≠ f x →
        ∃ p₀ ∈ C y, inNeighbors D x ∩ inNeighbors D y = {p₀}) ∧
      (∀ z : V, ∃ hfz : f z ∈ outNeighbors D z,
        let Tz := selectedOutSubdigraph D f z
        IsRootedArborescence Tz ⟨f z, hfz⟩ ∧
        (arcFinset Tz).card = g) := by
  have hmin1 : ∀ v : V, 1 ≤ outDeg D v := fun v => by rw [hreg v]; omega
  choose C hC_ind hC_in using fun y : V =>
    arcDominated_inNeighbors_has_induced_dirCycle hdom (exists_inNbr_of_arcDominated hdom hmin1 y)
  have hC_ge : ∀ y : V, g ≤ (C y).toFinset.card := fun y => by
    rw [List.toFinset_card_of_nodup (hC_ind y).1.choose_spec.1]
    exact hgirth (C y) (hC_ind y).1
  have hsrc_omit : ∀ x s : V, s ∈ outNeighbors D x →
      (∀ w ∈ outNeighbors D x, ¬ D.adj w s) → x ∉ C s := by
    intro x s _ hsrc hxC
    obtain ⟨w, hwC, hxw⟩ := dicycle_exists_succ (hC_ind s).1 hxC
    exact hsrc w (mem_outNeighbors_iff.mpr hxw) (hC_in s w hwC)
  let memY : V → Finset V := fun x => Finset.univ.filter fun y => x ∈ C y
  have hmemY_sub : ∀ x : V, memY x ⊆ outNeighbors D x := fun x y hy =>
    mem_outNeighbors_iff.mpr (hC_in y x (Finset.mem_filter.mp hy).2)
  have hmemY_le : ∀ x : V, (memY x).card ≤ g := by
    intro x
    have hne : (outNeighbors D x).Nonempty := by
      rw [← Finset.card_pos, card_outNeighbors, hreg x]; omega
    obtain ⟨s, hsO, hs_src⟩ := exists_source_on (hacyc x) hne
    have hsub : memY x ⊆ (outNeighbors D x).erase s := fun y hy =>
      Finset.mem_erase.mpr ⟨fun hys => hsrc_omit x s hsO hs_src (hys ▸ (Finset.mem_filter.mp hy).2),
        hmemY_sub x hy⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hsO, card_outNeighbors, hreg x] at hle
    simpa using hle
  have hdouble : ∑ y : V, (C y).toFinset.card = ∑ x : V, (memY x).card := by
    have h1 : ∑ y : V, (C y).toFinset.card = ∑ y : V, ∑ x : V, if x ∈ C y then 1 else 0 :=
      Finset.sum_congr rfl fun y _ => by rw [← Finset.card_filter]; congr 1; ext x; simp
    have h2 : ∑ x : V, (memY x).card = ∑ x : V, ∑ y : V, if x ∈ C y then 1 else 0 :=
      Finset.sum_congr rfl fun x _ => by dsimp only [memY]; rw [Finset.card_filter]
    rw [h1, h2, Finset.sum_comm]
  have hsum_lb : g * Fintype.card V ≤ ∑ y : V, (C y).toFinset.card := by
    calc g * Fintype.card V = ∑ _y : V, g := by simp [mul_comm]
      _ ≤ ∑ y : V, (C y).toFinset.card := Finset.sum_le_sum fun y _ => hC_ge y
  have hsum_ub : ∑ x : V, (memY x).card ≤ g * Fintype.card V := by
    calc ∑ x : V, (memY x).card ≤ ∑ _x : V, g := Finset.sum_le_sum fun x _ => hmemY_le x
      _ = g * Fintype.card V := by simp [mul_comm]
  have hsum_C_eq : ∑ y : V, (C y).toFinset.card = ∑ _y : V, g := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; omega
  have hsum_X_eq : ∑ x : V, (memY x).card = ∑ _x : V, g := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]; omega
  have hC_card : ∀ y : V, (C y).toFinset.card = g := fun y =>
    ((Finset.sum_eq_sum_iff_of_le (fun w _ => hC_ge w)).mp hsum_C_eq.symm y (Finset.mem_univ y)).symm
  have hC_len : ∀ y : V, (C y).length = g := fun y => by
    have := hC_card y
    rwa [List.toFinset_card_of_nodup (hC_ind y).1.choose_spec.1] at this
  have hmemY_eq : ∀ x : V, (memY x).card = g := fun x =>
    (Finset.sum_eq_sum_iff_of_le (fun w _ => hmemY_le w)).mp hsum_X_eq x (Finset.mem_univ x)
  have hex_f : ∀ x : V, ∃ s ∈ outNeighbors D x,
      (∀ w ∈ outNeighbors D x, ¬ D.adj w s) ∧
      (∀ s' ∈ outNeighbors D x, (∀ w ∈ outNeighbors D x, ¬ D.adj w s') → s' = s) ∧
      ∀ y ∈ outNeighbors D x, x ∈ C y ↔ y ≠ s := by
    intro x
    have hne : (outNeighbors D x).Nonempty := by
      rw [← Finset.card_pos, card_outNeighbors, hreg x]; omega
    obtain ⟨s, hsO, hs_src⟩ := exists_source_on (hacyc x) hne
    have hsub_er : memY x ⊆ (outNeighbors D x).erase s := fun y hy =>
      Finset.mem_erase.mpr ⟨fun hys => hsrc_omit x s hsO hs_src (hys ▸ (Finset.mem_filter.mp hy).2),
        hmemY_sub x hy⟩
    have her_card : ((outNeighbors D x).erase s).card = g := by
      rw [Finset.card_erase_of_mem hsO, card_outNeighbors, hreg x]; omega
    have hmemY_eq_er : memY x = (outNeighbors D x).erase s :=
      Finset.eq_of_subset_of_card_le hsub_er (by rw [hmemY_eq x, her_card])
    have hiff : ∀ y ∈ outNeighbors D x, x ∈ C y ↔ y ≠ s := by
      intro y hyO
      have h1 : y ∈ memY x ↔ y ∈ (outNeighbors D x).erase s := by rw [hmemY_eq_er]
      simpa [memY, hyO] using h1
    refine ⟨s, hsO, hs_src, fun s' hs'O hs'_src => ?_, hiff⟩
    by_contra hne_s
    exact hsrc_omit x s' hs'O hs'_src ((hiff s' hs'O).mpr hne_s)
  choose f hf_out hf_src hf_uniq hf_iff using hex_f
  have hdisj_OI : ∀ x : V, Disjoint (outNeighbors D x) (inNeighbors D (f x)) := by
    intro x; rw [Finset.disjoint_left]; intro w hwO hwI
    exact hf_src x w hwO (mem_inNeighbors_iff.mp hwI)
  have hno_exit_off : ∀ y : V, ∀ x ∈ inNeighbors D y, x ∉ C y → ∀ u ∈ inNeighbors D y, ¬ D.adj x u := by
    intro y x hxI hx_notC u huI hxu
    have hy_eq : y = f x := by
      by_contra hne
      exact hx_notC ((hf_iff x y (mem_outNeighbors_iff.mpr (mem_inNeighbors_iff.mp hxI))).mpr hne)
    exact Finset.disjoint_left.mp (hdisj_OI x) (mem_outNeighbors_iff.mpr hxu) (hy_eq ▸ huI)
  have huniq_inCyc : ∀ y : V, ∀ c : List V, IsDirCycle D c → (∀ u ∈ c, D.adj u y) →
      c.toFinset = (C y).toFinset := by
    intro y c hc hcin
    have hsub : c.toFinset ⊆ (C y).toFinset := by
      intro x hx
      have hxc : x ∈ c := List.mem_toFinset.mp hx
      refine List.mem_toFinset.mpr ?_
      by_contra hx_notC
      obtain ⟨u, huc, hxu⟩ := dicycle_exists_succ hc hxc
      exact hno_exit_off y x (mem_inNeighbors_iff.mpr (hcin x hxc)) hx_notC u
        (mem_inNeighbors_iff.mpr (hcin u huc)) hxu
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [List.toFinset_card_of_nodup hc.choose_spec.1, hC_card y]; exact hgirth c hc)
  have hdom_uniq : ∀ x y : V, D.adj x y → y ≠ f x →
      ∃ p₀ ∈ C y, inNeighbors D x ∩ inNeighbors D y = {p₀} := by
    intro x y hxy hynf
    have hxC : x ∈ C y := (hf_iff x y (mem_outNeighbors_iff.mpr hxy)).mpr hynf
    obtain ⟨j, hj, hget_x⟩ := List.mem_iff_getElem.mp hxC
    have hlen : (C y).length = g := hC_len y
    let k : ℕ := (j + (C y).length - 1) % (C y).length
    have hk : k < (C y).length := Nat.mod_lt _ (by omega)
    let p₀ : V := (C y)[k]'hk
    have hk_succ : (k + 1) % (C y).length = j := by
      dsimp only [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hsum : j + (C y).length - 1 + 1 = j + (C y).length := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have hp₀x : D.adj p₀ x := by
      have hadj := dicycle_adj_succ (hC_ind y).1 k hk
      have hge : (C y)[(k + 1) % (C y).length]'(Nat.mod_lt _ (by omega)) = (C y)[j]'hj := by congr 1
      rwa [hge, hget_x] at hadj
    have hp₀C : p₀ ∈ C y := List.getElem_mem hk
    have hp₀y : D.adj p₀ y := hC_in y p₀ hp₀C
    refine ⟨p₀, hp₀C, ?_⟩
    ext p
    simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hpx, hpy⟩
      have hpC : p ∈ C y := by
        have hynfp : y ≠ f p := fun heq =>
          hf_src p x (mem_outNeighbors_iff.mpr hpx) (heq ▸ hxy)
        exact (hf_iff p y (mem_outNeighbors_iff.mpr hpy)).mpr hynfp
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hpC
      have hsucc := (hC_ind y).2 m j hm hj (hget_x.symm ▸ hpx)
      have hmk : m = k := by
        dsimp only [k]
        by_cases hm1 : m + 1 < (C y).length
        · rw [Nat.mod_eq_of_lt hm1] at hsucc
          have hsum : j + (C y).length - 1 = m + (C y).length := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hmlast : m = (C y).length - 1 := by omega
          have hmod0 : (m + 1) % (C y).length = 0 := by
            rw [show m + 1 = (C y).length by omega, Nat.mod_self]
          rw [hmod0] at hsucc; subst hsucc
          simp [Nat.mod_eq_of_lt (by omega : (C y).length - 1 < (C y).length), hmlast]
      dsimp only [p₀]; congr 1
    · rintro rfl; exact ⟨hp₀x, hp₀y⟩
  refine ⟨f, C, fun y => ⟨hC_ind y, hC_len y, hC_in y⟩,
    fun x => ⟨hf_out x, hf_src x, hf_uniq x, hf_iff x⟩, hdisj_OI, hno_exit_off, huniq_inCyc,
    hdom_uniq, ?_⟩
  intro z
  refine ⟨hf_out z, ?_⟩
  let Oz := outNeighbors D z
  let Tz := selectedOutSubdigraph D f z
  let r : {v : V // v ∈ Oz} := ⟨f z, hf_out z⟩
  have hTz_acyc : ∀ c : List {v : V // v ∈ Oz}, ¬ IsDirCycle Tz c := by
    intro c ⟨hne, hnd, hw, hcl⟩
    exact hacyc z c ⟨hne, hnd, isDirWalk_mono (fun _ _ (h : Tz.adj _ _) => h.1) hw, hcl.1⟩
  have hr_in0 : inDeg Tz r = 0 := by
    unfold inDeg; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx; exact hf_src z x.1 x.2 (Finset.mem_filter.mp hx).2.1
  have hy_in1 : ∀ y : {v : V // v ∈ Oz}, y ≠ r → inDeg Tz y = 1 := by
    intro y hyr
    have hynf : y.1 ≠ f z := fun h => hyr (Subtype.ext h)
    have hzC : z ∈ C y.1 := (hf_iff z y.1 y.2).mpr hynf
    obtain ⟨i, hi, hget_z⟩ := List.mem_iff_getElem.mp hzC
    have hlen : (C y.1).length = g := hC_len y.1
    let x₀ : V := (C y.1)[(i + 1) % (C y.1).length]'(Nat.mod_lt _ (by omega))
    have hzx₀ : D.adj z x₀ := by
      have hadj := dicycle_adj_succ (hC_ind y.1).1 i hi; rwa [hget_z] at hadj
    have hx₀O : x₀ ∈ Oz := mem_outNeighbors_iff.mpr hzx₀
    have hx₀C : x₀ ∈ C y.1 := List.getElem_mem _
    have hx₀y : D.adj x₀ y.1 := hC_in y.1 x₀ hx₀C
    have hynfx₀ : y.1 ≠ f x₀ := (hf_iff x₀ y.1 (mem_outNeighbors_iff.mpr hx₀y)).mp hx₀C
    have hfilt_eq : (Finset.univ.filter fun u : {v : V // v ∈ Oz} => Tz.adj u y) = {⟨x₀, hx₀O⟩} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huy, hynfu⟩
        have huC : u.1 ∈ C y.1 := (hf_iff u.1 y.1 (mem_outNeighbors_iff.mpr huy)).mpr hynfu
        obtain ⟨j, hj, hget_u⟩ := List.mem_iff_getElem.mp huC
        have hzu : D.adj z u.1 := mem_outNeighbors_iff.mp u.2
        have hj_eq := (hC_ind y.1).2 i j hi hj (hget_z.symm ▸ hget_u.symm ▸ hzu)
        apply Subtype.ext; rw [← hget_u]; dsimp only [x₀]; congr 1
      · rintro rfl; exact ⟨hx₀y, hynfx₀⟩
    unfold inDeg; rw [hfilt_eq, Finset.card_singleton]
  have hTz_reach : ∀ y : {v : V // v ∈ Oz}, Tz.Reaches r y := by
    by_contra hnot; push Not at hnot
    let U : Finset {v : V // v ∈ Oz} := Finset.univ.filter fun y => ¬ Tz.Reaches r y
    have hUne : U.Nonempty := by
      obtain ⟨y, hy⟩ := hnot; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩
    have hUacyc : AcyclicOn Tz U := by
      rw [acyclicOn_iff_no_dirCycle_in]; intro c hc _; exact hTz_acyc c hc
    obtain ⟨y₀, hy₀U, hy₀_src⟩ := exists_source_on hUacyc hUne
    have hy₀_not : ¬ Tz.Reaches r y₀ := (Finset.mem_filter.mp hy₀U).2
    have hy₀_ne : y₀ ≠ r := fun h => hy₀_not (h ▸ Relation.ReflTransGen.refl)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hy_in1 y₀ hy₀_ne]; omega : 0 < inDeg Tz y₀)
    have hxy₀ : Tz.adj x y₀ := (Finset.mem_filter.mp hx).2
    have hx_reach : Tz.Reaches r x := by
      by_contra hx_not; exact hy₀_src x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_not⟩) hxy₀
    exact hy₀_not (hx_reach.tail hxy₀)
  have harb : IsRootedArborescence Tz r := ⟨hTz_acyc, hr_in0, hy_in1, hTz_reach⟩
  have harcg : (arcFinset Tz).card = g := by
    have h1 := (isRootedArborescence_arc_card_and_unique_path harb).1
    have hcardO : Fintype.card {v : V // v ∈ outNeighbors D z} = g + 1 := by
      rw [Fintype.card_coe, card_outNeighbors, hreg z]
    omega
  exact ⟨harb, harcg⟩

end GirthSaturation

/-! ## Section 2: Minimum-Unselected-Edge Rotation Trichotomy -/

section MinimumUnselectedRotation

open scoped Classical

variable {V : Type*}

/-- Cyclic consecutive vertex pairs `[(b₀, b₁), (b₁, b₂), ..., (b_{g-1}, b₀)]` of a list. -/
def cycleSteps : List V → List (V × V)
  | [] => []
  | a :: t => (a :: t).zip (t ++ [a])

/-- Number of unselected steps `(x, f x)` on a cyclic list `B`. -/
def unselectedCount [DecidableEq V] (f : V → V) (B : List V) : ℕ :=
  (cycleSteps B).countP fun e => decide (e.2 = f e.1)

/-- `B` is an admissible `g`-cycle with respect to `A`: a simple `g`-cycle receiving zero arcs from `A`. -/
def IsAdmissibleCycle (D : Digraph V) (g : ℕ) (A B : List V) : Prop :=
  IsDirCycle D B ∧ B.length = g ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b

lemma cycleSteps_length (B : List V) : (cycleSteps B).length = B.length := by
  cases B with
  | nil => rfl
  | cons a t => simp [cycleSteps]

lemma cycleSteps_getElem {B : List V} {i : ℕ} (hi : i < B.length) :
    (cycleSteps B)[i]'(by rw [cycleSteps_length]; exact hi) =
      (B[i]'hi, B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega))) := by
  cases B with
  | nil => simp at hi
  | cons a t =>
    simp only [cycleSteps, List.getElem_zip]
    congr 1
    by_cases hlt : i < t.length
    · rw [List.getElem_append_left hlt]
      have hmod : (i + 1) % (a :: t).length = i + 1 := Nat.mod_eq_of_lt (by simp; omega)
      have hge : (a :: t)[(i + 1) % (a :: t).length]'(Nat.mod_lt _ (by omega)) =
          (a :: t)[i + 1]'(by simp; omega) := by congr 1
      rw [hge, List.getElem_cons_succ]
    · have hieq : i = t.length := by simp at hi; omega
      have hmod : (i + 1) % (a :: t).length = 0 := by
        simp only [List.length_cons, hieq]; exact Nat.mod_self _
      simp only [hmod, List.getElem_cons_zero]
      rw [List.getElem_append_right (by omega)]
      simp [hieq]

lemma mem_cycleSteps_iff {B : List V} {e : V × V} :
    e ∈ cycleSteps B ↔
      ∃ (i : ℕ) (hi : i < B.length),
        e = (B[i]'hi, B[(i + 1) % B.length]'(Nat.mod_lt _ (by omega))) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < B.length := by rwa [cycleSteps_length] at hi
    exact ⟨i, hi', cycleSteps_getElem hi'⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [cycleSteps_length]; exact hi, cycleSteps_getElem hi⟩

lemma unselectedCount_eq_filter_card [DecidableEq V] (f : V → V) (B : List V) :
    unselectedCount f B =
      (Finset.univ.filter fun i : Fin B.length =>
        B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)) = f (B[i.1]'i.2)).card := by
  unfold unselectedCount
  have h1 : ∀ (l : List (V × V)) (p : V × V → Bool),
      l.countP p = (Finset.univ.filter fun i : Fin l.length => p (l[i.1]'i.2) = true).card := by
    intro l p
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.countP_cons, ih]
      conv_rhs => rw [Finset.card_filter]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
        ← Finset.card_filter]
      exact Nat.add_comm _ _
  rw [h1]
  have hlen_cs : (cycleSteps B).length = B.length := cycleSteps_length B
  refine Finset.card_bij (fun i _ => ⟨i.1, by have := i.2; omega⟩)
    (fun i hi => by
      have h := (Finset.mem_filter.mp hi).2
      have hi' : i.1 < B.length := by have := i.2; omega
      have hget := cycleSteps_getElem (B := B) hi'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hget] at h
      exact of_decide_eq_true h)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun i hi => by
      have h := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.1, by have := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [cycleSteps_getElem i.2]
      exact decide_eq_true h)

private lemma mod_add_sub_cancel {a k n : ℕ} (ha : a < n) :
    (a + k + (n - k % n)) % n = a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hdiv := Nat.div_add_mod k n
  have hlt := Nat.mod_lt k hn
  have hsum : a + k + (n - k % n) = a + (k / n + 1) * n := by
    have : k = n * (k / n) + k % n := hdiv.symm
    have hmul : (k / n + 1) * n = n * (k / n) + n := by ring
    omega
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

/-- Rotating a list by `k` steps preserves `IsAdmissibleCycle` and `unselectedCount`. -/
private lemma rotate_preserves_admissible_and_unselected [DecidableEq V]
    {D : Digraph V} {g : ℕ} {A B : List V} {f : V → V}
    (hB : IsAdmissibleCycle D g A B) (k : ℕ) :
    IsAdmissibleCycle D g A (B.rotate k) ∧ unselectedCount f (B.rotate k) = unselectedCount f B := by
  have hg_pos : 0 < B.length := by have := dicycle_length_ge_two hB.1; omega
  have hrot_len : (B.rotate k).length = B.length := List.length_rotate B k
  have hrot_get : ∀ (i : ℕ) (hi : i < (B.rotate k).length),
      (B.rotate k)[i]'hi = B[(i + k) % B.length]'(Nat.mod_lt _ hg_pos) := fun i hi => by
    rw [List.getElem_rotate]
  have hrot_cyc : IsDirCycle D (B.rotate k) := by
    have hne : B.rotate k ≠ [] := fun h => by rw [h] at hrot_len; simp at hrot_len; omega
    have hnd : (B.rotate k).Nodup := (List.rotate_perm B k).nodup_iff.mpr hB.1.choose_spec.1
    have hw : IsDirWalk D (B.rotate k) := by
      refine isDirWalk_of_getElem_scr fun i hi => ?_
      rw [hrot_get i (by omega), hrot_get (i + 1) hi]
      have hadj := dicycle_adj_succ hB.1 ((i + k) % B.length) (Nat.mod_lt _ hg_pos)
      have hmod : ((i + k) % B.length + 1) % B.length = (i + 1 + k) % B.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hge : B[((i + k) % B.length + 1) % B.length]'(Nat.mod_lt _ hg_pos) =
          B[(i + 1 + k) % B.length]'(Nat.mod_lt _ hg_pos) := by congr 1
      exact hge ▸ hadj
    have hcl : D.adj ((B.rotate k).getLast hne) ((B.rotate k).head hne) := by
      rw [List.getLast_eq_getElem hne, List.head_eq_getElem_zero hne,
        hrot_get ((B.rotate k).length - 1) (by omega), hrot_get 0 (by omega)]
      have hadj := dicycle_adj_succ hB.1 (((B.rotate k).length - 1 + k) % B.length) (Nat.mod_lt _ hg_pos)
      have hmod : (((B.rotate k).length - 1 + k) % B.length + 1) % B.length = (0 + k) % B.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hrot_len]
        have hsum : B.length - 1 + k + 1 = k + B.length := by omega
        rw [hsum, Nat.add_mod_right, zero_add]
      have hge : B[(((B.rotate k).length - 1 + k) % B.length + 1) % B.length]'(Nat.mod_lt _ hg_pos) =
          B[(0 + k) % B.length]'(Nat.mod_lt _ hg_pos) := by congr 1
      exact hge ▸ hadj
    exact ⟨hne, hnd, hw, hcl⟩
  have hrot_adm : IsAdmissibleCycle D g A (B.rotate k) :=
    ⟨hrot_cyc, hrot_len.trans hB.2.1, fun a ha b hb =>
      hB.2.2 a ha b ((List.rotate_perm B k).mem_iff.mp hb)⟩
  have hrot_unsel : unselectedCount f (B.rotate k) = unselectedCount f B := by
    rw [unselectedCount_eq_filter_card, unselectedCount_eq_filter_card]
    refine Finset.card_bij
      (fun i _ => ⟨(i.1 + k) % B.length, Nat.mod_lt _ hg_pos⟩)
      (fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        rw [hrot_get i.1 i.2, hrot_get ((i.1 + 1) % (B.rotate k).length) _] at h
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmod : ((i.1 + 1) % (B.rotate k).length + k) % B.length =
            ((i.1 + k) % B.length + 1) % B.length := by
          have h1 : (i.1 + 1) % (B.rotate k).length = (i.1 + 1) % B.length := by congr 1
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.1 + 1 + k = (i.1 + k) + 1 by omega,
            Nat.add_mod (i.1 + k) 1 B.length, ← Nat.mod_mod (i.1 + k) B.length, ← Nat.add_mod,
            Nat.mod_mod]
        have hge : B[((i.1 + 1) % (B.rotate k).length + k) % B.length]'(Nat.mod_lt _ hg_pos) =
            B[((i.1 + k) % B.length + 1) % B.length]'(Nat.mod_lt _ hg_pos) := by congr 1
        exact hge.symm.trans h)
      (fun i₁ _ i₂ _ h => by
        have hmod : (i₁.1 + k) % B.length = (i₂.1 + k) % B.length := Fin.mk.inj h
        have h1 : i₁.1 < B.length := by have := i₁.2; omega
        have h2 : i₂.1 < B.length := by have := i₂.2; omega
        have hsub : ((i₁.1 + k) + (B.length - k % B.length)) % B.length =
            ((i₂.1 + k) + (B.length - k % B.length)) % B.length := by
          rw [Nat.add_mod (i₁.1 + k), Nat.add_mod (i₂.1 + k), hmod]
        rw [mod_add_sub_cancel h1, mod_add_sub_cancel h2] at hsub
        exact Fin.ext hsub)
      (fun j hj => by
        let i0 := (j.1 + (B.length - k % B.length)) % B.length
        have hi0 : i0 < (B.rotate k).length := by rw [hrot_len]; exact Nat.mod_lt _ hg_pos
        have hback : (i0 + k) % B.length = j.1 := by
          dsimp only [i0]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.1 + (B.length - k % B.length) + k = j.1 + k + (B.length - k % B.length) by omega]
          exact mod_add_sub_cancel j.2
        refine ⟨⟨i0, hi0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hback⟩
        have h := (Finset.mem_filter.mp hj).2
        rw [hrot_get i0 hi0, hrot_get ((i0 + 1) % (B.rotate k).length) _]
        have hmod : ((i0 + 1) % (B.rotate k).length + k) % B.length = (j.1 + 1) % B.length := by
          have h1 : (i0 + 1) % (B.rotate k).length = (i0 + 1) % B.length := by congr 1
          rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i0 + 1 + k = (i0 + k) + 1 by omega, Nat.add_mod (i0 + k) 1, hback]
          rw [← Nat.mod_eq_of_lt j.2, ← Nat.add_mod]
          rw [Nat.mod_eq_of_lt j.2]
        have hge1 : B[(i0 + k) % B.length]'(Nat.mod_lt _ hg_pos) = B[j.1]'j.2 := by congr 1
        have hge2 : B[((i0 + 1) % (B.rotate k).length + k) % B.length]'(Nat.mod_lt _ hg_pos) =
            B[(j.1 + 1) % B.length]'(Nat.mod_lt _ hg_pos) := by congr 1
        rw [hge1, hge2]; exact h)
  exact ⟨hrot_adm, hrot_unsel⟩

/-- **Minimum-Unselected-Edge Rotation Trichotomy:**
Let `D` be a finite arc-dominated orientation of girth at least `g ≥ 4` with specified induced
in-cycles `C y ⊆ I(y)`, unique unselected exits `f x` without `2`-step bypasses, and
`¬ HasDisjointDirCycles D 4`. Given a cycle `A` and at least one admissible `g`-cycle receiving
zero arcs from `A`, at least one of the following holds:
1. There is an all-selected admissible `g`-cycle (`unselectedCount f B = 0`);
2. On some minimizer `B` of `unselectedCount f`, there is an unselected arc `x → f x` and a
   length-`2` path `A → C (f x) → f x`;
3. The minimum unselected count is `1`, and there exist a period `p > 0` and `b : ZMod p → V`
   with `b(i + 1) → b(i)` selected, `f(b i) = b(i + g - 1)`, every consecutive `g`-window
   `[b(i + g - 1), ..., b(i)]` a minimizing admissible `g`-cycle, and zero arcs from `A` to any
   `b i` or `C (b i)`. -/
theorem minimum_unselected_rotation [Fintype V] [DecidableEq V]
    {D : Digraph V} {g : ℕ} (hg4 : 4 ≤ g)
    (hori : IsOriented D) (hdom : IsArcDominated D)
    (hgirth : ∀ c : List V, IsDirCycle D c → g ≤ c.length)
    (C : V → List V) (hC_ind : ∀ y : V, IsInducedDirCycle D (C y))
    (hC_in : ∀ y : V, ∀ u ∈ C y, D.adj u y)
    (f : V → V) (hf_adj : ∀ x : V, D.adj x (f x))
    (hf_sel : ∀ x y : V, D.adj x y → (x ∈ C y ↔ y ≠ f x))
    (hf_nobypass : ∀ x w : V, D.adj x w → ¬ D.adj w (f x))
    (hnu3 : ¬ HasDisjointDirCycles D 4)
    {A : List V} (hA : IsDirCycle D A)
    (hex : ∃ B : List V, IsAdmissibleCycle D g A B) :
    (∃ B : List V, IsAdmissibleCycle D g A B ∧ unselectedCount f B = 0) ∨
    (∃ B : List V, IsAdmissibleCycle D g A B ∧
      (∀ B', IsAdmissibleCycle D g A B' → unselectedCount f B ≤ unselectedCount f B') ∧
      ∃ x w : V, (x, w) ∈ cycleSteps B ∧ w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, D.adj a q) ∨
    ((∀ B', IsAdmissibleCycle D g A B' → 1 ≤ unselectedCount f B') ∧
      ∃ (p : ℕ), 0 < p ∧ ∃ b : ZMod p → V,
        (∀ i : ZMod p, D.adj (b (i + 1)) (b i) ∧ b i ≠ f (b (i + 1))) ∧
        (∀ i : ZMod p, f (b i) = b (i + ((g - 1 : ℕ) : ZMod p))) ∧
        (∀ i : ZMod p,
          let win : List V := List.ofFn fun t : Fin g =>
            b (i + ((g - 1 - t.1 : ℕ) : ZMod p))
          IsAdmissibleCycle D g A win ∧ unselectedCount f win = 1) ∧
        (∀ i : ZMod p, ∀ a ∈ A, ¬ D.adj a (b i) ∧ ∀ q ∈ C (b i), ¬ D.adj a q)) := by
  have hex_m : ∃ m : ℕ, ∃ B : List V, IsAdmissibleCycle D g A B ∧ unselectedCount f B = m := by
    obtain ⟨B, hB⟩ := hex; exact ⟨unselectedCount f B, B, hB, rfl⟩
  let m : ℕ := Nat.find hex_m
  have hm_spec : ∃ B : List V, IsAdmissibleCycle D g A B ∧ unselectedCount f B = m :=
    Nat.find_spec hex_m
  have hm_min : ∀ B' : List V, IsAdmissibleCycle D g A B' → m ≤ unselectedCount f B' := fun B' hB' =>
    Nat.find_min' hex_m ⟨B', hB', rfl⟩
  by_cases hm0 : m = 0
  · obtain ⟨B, hB, hBm⟩ := hm_spec
    exact Or.inl ⟨B, hB, hBm.trans hm0⟩
  by_cases halt2 : ∃ B : List V, IsAdmissibleCycle D g A B ∧
      (∀ B', IsAdmissibleCycle D g A B' → unselectedCount f B ≤ unselectedCount f B') ∧
      ∃ x w : V, (x, w) ∈ cycleSteps B ∧ w = f x ∧ ∃ a ∈ A, ∃ q ∈ C w, D.adj a q
  · exact Or.inr (Or.inl halt2)
  right; right
  have hno_alt2 : ∀ B : List V, IsAdmissibleCycle D g A B → unselectedCount f B = m →
      ∀ x w : V, (x, w) ∈ cycleSteps B → w = f x → ∀ a ∈ A, ∀ q ∈ C w, ¬ D.adj a q := by
    intro B hB hBm x w hxw hwf a ha q hq haq
    exact halt2 ⟨B, hB, fun B' hB' => hBm.symm ▸ hm_min B' hB', x, w, hxw, hwf, a, ha, q, hq, haq⟩
  -- Core one-step replacement lemma on any normalized minimizer `B` with `B[0] = f (B[g - 1])`.
  have hreplace : ∀ (B : List V) (hB : IsAdmissibleCycle D g A B), unselectedCount f B = m →
      B[0]'(by rw [hB.2.1]; omega) = f (B[g - 1]'(by rw [hB.2.1]; omega)) →
      let z := B[g - 2]'(by rw [hB.2.1]; omega)
      let x := B[g - 1]'(by rw [hB.2.1]; omega)
      let w := B[0]'(by rw [hB.2.1]; omega)
      let B' : List V := f z :: B.dropLast
      x ≠ f z ∧ f z ∈ C w ∧ f z ∉ B ∧
      IsAdmissibleCycle D g A B' ∧ unselectedCount f B' = m ∧
      (∀ a ∈ A, ∀ q ∈ C w, ¬ D.adj a q) := by
    intro B hB hBm hwf
    have hBlen : B.length = g := hB.2.1
    set z := B[g - 2]'(by omega)
    set x := B[g - 1]'(by omega)
    set w := B[0]'(by omega)
    have hxw_step : (x, w) ∈ cycleSteps B := by
      rw [mem_cycleSteps_iff]
      refine ⟨g - 1, by omega, ?_⟩
      have hmod0 : (g - 1 + 1) % B.length = 0 := by
        rw [hBlen, show g - 1 + 1 = g by omega, Nat.mod_self]
      have hw_eq : B[(g - 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = w := by
        dsimp only [w]; congr 1
      exact Prod.ext rfl hw_eq.symm
    have hno_ACw : ∀ a ∈ A, ∀ q ∈ C w, ¬ D.adj a q := hno_alt2 B hB hBm x w hxw_step hwf
    -- `A` is disjoint from `B` and from `C w`.
    have hA_disj_B : ∀ v, v ∈ A → v ∉ B := fun v hvA hvB => by
      obtain ⟨a, haA, hav⟩ := dicycle_exists_pred hA hvA
      exact hB.2.2 a haA v hvB hav
    have hA_disj_Cw : ∀ v, v ∈ A → v ∉ C w := fun v hvA hvC => by
      obtain ⟨a, haA, hav⟩ := dicycle_exists_pred hA hvA
      exact hno_ACw a haA v hvC hav
    -- `B` is induced and completely disjoint from `C w`.
    have hB_ind : IsInducedDirCycle D B := isInducedDirCycle_of_girth_eq hgirth hB.1 hBlen
    have hB_disj_Cw : ∀ v, v ∈ B → v ∉ C w := by
      intro v hvB hvC
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hvB
      have hvw : D.adj (B[i]'hi) (B[0]'(by omega)) := hC_in w _ hvC
      have hsucc := hB_ind.2 i 0 hi (by omega) hvw
      have hi_eq : i = g - 1 := by
        by_cases hlt : i + 1 < B.length
        · rw [Nat.mod_eq_of_lt hlt] at hsucc; omega
        · omega
      have hv_eq : B[i]'hi = x := by dsimp only [x]; congr 1
      rw [hv_eq] at hvC
      have hne_fw : w ≠ f x := (hf_sel x w (hwf ▸ hf_adj x)).mp hvC
      exact hne_fw hwf
    -- There MUST be an arc from `B` to `C w`, else `A, B, C w, E(C w)` give `4` disjoint cycles!
    have hex_BCw : ∃ b ∈ B, ∃ q ∈ C w, D.adj b q := by
      by_contra hno_BCw; push Not at hno_BCw
      obtain ⟨K, hK_cyc, hK_prop⟩ := external_predecessor_cycle_of_induced hori hdom (hC_ind w)
      refine hnu3 (hasDisjointDirCycles_four_of_quad hA hB.1 (hC_ind w).1 hK_cyc
        hA_disj_B hA_disj_Cw
        (fun v hvA hvK => by obtain ⟨_, q, hqC, hvq⟩ := hK_prop v hvK; exact hno_ACw v hvA q hqC hvq)
        hB_disj_Cw
        (fun v hvB hvK => by obtain ⟨_, q, hqC, hvq⟩ := hK_prop v hvK; exact hno_BCw v hvB q hqC hvq)
        (fun v hvC hvK => (hK_prop v hvK).1 hvC))
    obtain ⟨b, hbB, q, hqCw, hbq⟩ := hex_BCw
    obtain ⟨ib, hib, rfl⟩ := List.mem_iff_getElem.mp hbB
    -- Length-2 path `B[ib] → q → w = B[0]` forces `ib ∈ {g - 2, g - 1}` by girth `≥ g`.
    have hib_ge : g - 2 ≤ ib := by
      let p : List V := List.ofFn fun t : Fin (ib + 1) => B[t.1]'(by omega)
      have hp_len : p.length = ib + 1 := List.length_ofFn
      have hp_ne : p ≠ [] := fun h => by rw [h] at hp_len; simp at hp_len
      have hp_w : IsDirWalk D p := by
        refine isDirWalk_of_getElem_scr fun t ht => ?_
        have htb : t + 1 ≤ ib := by omega
        simp only [p, List.getElem_ofFn]
        have hadj := dicycle_adj_succ hB.1 t (by omega)
        have hmod : (t + 1) % B.length = t + 1 := Nat.mod_eq_of_lt (by omega)
        have hge : B[(t + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[t + 1]'(by omega) := by congr 1
        exact hge ▸ hadj
      have hp_hd : p.head hp_ne = w := by
        rw [List.head_eq_getElem_zero hp_ne]; simp [p, w]
      have hp_lt : p.getLast hp_ne = B[ib]'hib := by
        rw [List.getLast_eq_getElem hp_ne]
        simp only [p, List.getElem_ofFn, List.length_ofFn]
        congr 1
      let l : List V := p ++ [q]
      have hl_ne : l ≠ [] := List.append_ne_nil_of_left_ne_nil hp_ne [q]
      have hl_w : IsDirWalk D l :=
        isDirWalk_append_arc hp_ne (List.cons_ne_nil q []) hp_w trivial (by rw [hp_lt, List.head_cons]; exact hbq)
      have hl_cl : D.adj (l.getLast hl_ne) (l.head hl_ne) := by
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil q []), List.getLast_singleton,
          List.head_append_of_ne_nil hp_ne, hp_hd]
        exact hC_in w q hqCw
      obtain ⟨c', hc', hc'_le⟩ := exists_dirCycle_of_closed_walk hl_ne hl_w hl_cl
      have hc'_ge : g ≤ c'.length := hgirth c' hc'
      have hl_len : l.length = ib + 2 := by simp [l, p]
      omega
    -- Cannot have `ib = g - 1` (that would bypass `x → f x = w`).
    have hib_eq : ib = g - 2 := by
      by_contra hne
      have hi1 : ib = g - 1 := by omega
      have hbx : B[ib]'hib = x := by dsimp only [x]; congr 1
      have hxq : D.adj x q := hbx ▸ hbq
      exact hf_nobypass x q hxq (hwf ▸ hC_in w q hqCw)
    have hbz : B[ib]'hib = z := by dsimp only [z]; congr 1
    have hzq : D.adj z q := hbz ▸ hbq
    have hq_notB : q ∉ B := fun hqB => hB_disj_Cw q hqB hqCw
    have hqw : D.adj q w := hC_in w q hqCw
    have hqw_sel : w ≠ f q := (hf_sel q w hqw).mp hqCw
    -- Form `B' := q :: B.dropLast` (replaces `x = B[g - 1]` with `q`, keeping `[q, B[0], ..., B[g-2]]`).
    let B' : List V := q :: B.dropLast
    have hB'_len : B'.length = g := by simp [B', hBlen]; omega
    have hB'_ne : B' ≠ [] := List.cons_ne_nil q _
    have hB'_nd : B'.Nodup :=
      List.nodup_cons.mpr ⟨fun hq => hq_notB (List.dropLast_subset B hq),
        hB.1.choose_spec.1.sublist (List.dropLast_sublist B)⟩
    have hB'_get0 : B'[0]'(by omega) = q := rfl
    have hB'_getS : ∀ (i : ℕ) (hi : i + 1 < g),
        B'[i + 1]'(by omega) = B[i]'(by omega) := fun i hi => by
      simp [B', List.getElem_dropLast]
    have hB'_walk : IsDirWalk D B' := by
      refine isDirWalk_of_getElem_scr fun i hi => ?_
      cases i with
      | zero =>
        rw [hB'_get0, hB'_getS 0 (by omega)]; exact hqw
      | succ j =>
        rw [hB'_getS j (by omega), hB'_getS (j + 1) (by omega)]
        have hadj := dicycle_adj_succ hB.1 j (by omega)
        have hmod : (j + 1) % B.length = j + 1 := Nat.mod_eq_of_lt (by omega)
        have hge : B[(j + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[j + 1]'(by omega) := by congr 1
        exact hge ▸ hadj
    have hB'_cl : D.adj (B'.getLast hB'_ne) (B'.head hB'_ne) := by
      rw [List.getLast_eq_getElem hB'_ne, List.head_eq_getElem_zero hB'_ne, hB'_get0]
      have hidx : B'.length - 1 = (g - 2) + 1 := by omega
      have hge : B'[B'.length - 1]'(by omega) = B'[(g - 2) + 1]'(by omega) := by congr 1
      rw [hge, hB'_getS (g - 2) (by omega)]
      exact hzq
    have hB'_adm : IsAdmissibleCycle D g A B' := by
      refine ⟨⟨hB'_ne, hB'_nd, hB'_walk, hB'_cl⟩, hB'_len, fun a ha v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hno_ACw a ha v hqCw
      · exact hB.2.2 a ha v (List.dropLast_subset B hv')
    -- Compare `unselectedCount f B'` and `unselectedCount f B`: only `(z, x), (x, w)` → `(z, q), (q, w)` change!
    have hcnt_rel : unselectedCount f B' + (if x = f z then 1 else 0) + 1 =
        unselectedCount f B + (if q = f z then 1 else 0) := by
      rw [unselectedCount_eq_filter_card, unselectedCount_eq_filter_card]
      let sharedB : Finset (Fin B.length) :=
        (Finset.univ.filter fun i : Fin B.length => i.1 < g - 2 ∧
          B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = f (B[i.1]'i.2))
      let sharedB' : Finset (Fin B'.length) :=
        (Finset.univ.filter fun i : Fin B'.length => 0 < i.1 ∧ i.1 < g - 1 ∧
          B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = f (B'[i.1]'i.2))
      have hshared_eq : sharedB'.card = sharedB.card := by
        refine Finset.card_bij (fun i _ => ⟨i.1 - 1, by have := i.2; omega⟩)
          (fun i hi => by
            obtain ⟨hi0, hi1, hf_eq⟩ := (Finset.mem_filter.mp hi).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
            have h1 : B'[i.1]'i.2 = B[i.1 - 1]'(by omega) := by
              have hidx : i.1 = (i.1 - 1) + 1 := by omega
              have hge : B'[i.1]'i.2 = B'[(i.1 - 1) + 1]'(by omega) := by congr 1
              exact hge.trans (hB'_getS (i.1 - 1) (by omega))
            have h2 : B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) =
                B[(i.1 - 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) := by
              have hm1 : (i.1 + 1) % B'.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hm2 : (i.1 - 1 + 1) % B.length = i.1 := by
                rw [show i.1 - 1 + 1 = i.1 by omega]; exact Nat.mod_eq_of_lt (by omega)
              have hge1 : B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = B'[i.1 + 1]'(by omega) := by congr 1
              have hge2 : B[(i.1 - 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[i.1]'(by omega) := by congr 1
              rw [hge1, hge2]; exact hB'_getS i.1 (by omega)
            rw [h1, h2] at hf_eq; exact hf_eq)
          (fun i₁ hi₁ i₂ hi₂ heq => by
            have h1 := (Finset.mem_filter.mp hi₁).2.1
            have h2 := (Finset.mem_filter.mp hi₂).2.1
            have hv : i₁.1 - 1 = i₂.1 - 1 := Fin.mk.inj heq
            exact Fin.ext (by omega))
          (fun j hj => by
            obtain ⟨hjlt, hf_eq⟩ := (Finset.mem_filter.mp hj).2
            refine ⟨⟨j.1 + 1, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega, ?_⟩,
              Fin.ext (by simp)⟩
            have h1 : B'[j.1 + 1]'(by omega) = B[j.1]'j.2 := hB'_getS j.1 (by omega)
            have h2 : B'[(j.1 + 1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) =
                B[(j.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) := by
              have hm1 : (j.1 + 1 + 1) % B'.length = (j.1 + 1) + 1 := Nat.mod_eq_of_lt (by omega)
              have hm2 : (j.1 + 1) % B.length = j.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hge1 : B'[(j.1 + 1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) =
                  B'[(j.1 + 1) + 1]'(by omega) := by congr 1
              have hge2 : B[(j.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = B[j.1 + 1]'(by omega) := by congr 1
              rw [hge1, hge2]; exact hB'_getS (j.1 + 1) (by omega)
            rw [h1, h2]; exact hf_eq)
      have hB_split : (Finset.univ.filter fun i : Fin B.length =>
            B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = f (B[i.1]'i.2)).card =
          sharedB.card + (if x = f z then 1 else 0) + 1 := by
        let i_z : Fin B.length := ⟨g - 2, by omega⟩
        let i_x : Fin B.length := ⟨g - 1, by omega⟩
        have hix_in : i_x ∈ Finset.univ.filter (fun i : Fin B.length =>
            B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = f (B[i.1]'i.2)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hmod : (g - 1 + 1) % B.length = 0 := by rw [hBlen, show g - 1 + 1 = g by omega, Nat.mod_self]
          have hge : B[(g - 1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = w := by dsimp only [w]; congr 1
          exact hge.trans hwf
        have hiz_iff : i_z ∈ Finset.univ.filter (fun i : Fin B.length =>
            B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = f (B[i.1]'i.2)) ↔ x = f z := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i_z]
          have hmod : (g - 2 + 1) % B.length = g - 1 := by
            rw [show g - 2 + 1 = g - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
          have hge : B[(g - 2 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = x := by dsimp only [x]; congr 1
          rw [hge]
        have hpart : (Finset.univ.filter fun i : Fin B.length =>
              B[(i.1 + 1) % B.length]'(Nat.mod_lt _ (by omega)) = f (B[i.1]'i.2)) =
            insert i_x (sharedB ∪ if x = f z then {i_z} else ∅) := by
          ext i; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, sharedB]
          constructor
          · intro hfi
            by_cases h1 : i.1 = g - 1
            · left; exact Fin.ext h1
            · by_cases h2 : i.1 = g - 2
              · right; right
                have hieq : i = i_z := Fin.ext h2
                subst hieq
                have hxz : x = f z := hiz_iff.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩)
                simp [hxz]
              · right; left; exact ⟨by have := i.2; omega, hfi⟩
          · rintro (rfl | ⟨_, hfi⟩ | hz)
            · exact (Finset.mem_filter.mp hix_in).2
            · exact hfi
            · split_ifs at hz with hxz
              · rw [Finset.mem_singleton.mp hz]
                exact (Finset.mem_filter.mp (hiz_iff.mpr hxz)).2
              · simp at hz
        have hix_not : i_x ∉ sharedB ∪ if x = f z then {i_z} else ∅ := by
          simp only [Finset.mem_union, Finset.mem_filter, sharedB, not_or]
          refine ⟨fun h => by dsimp only [i_x] at h; omega, ?_⟩
          split_ifs <;> simp [i_x, i_z]; omega
        have hd_sh : Disjoint sharedB (if x = f z then {i_z} else ∅) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          have hlt := (Finset.mem_filter.mp hi1).2.1
          split_ifs at hi2
          · rw [Finset.mem_singleton.mp hi2] at hlt; dsimp only [i_z] at hlt; omega
          · simp at hi2
        rw [hpart, Finset.card_insert_of_notMem hix_not, Finset.card_union_of_disjoint hd_sh]
        split_ifs <;> simp
      have hB'_split : (Finset.univ.filter fun i : Fin B'.length =>
            B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = f (B'[i.1]'i.2)).card =
          sharedB'.card + (if q = f z then 1 else 0) := by
        let i_q : Fin B'.length := ⟨0, by omega⟩
        let i_z' : Fin B'.length := ⟨g - 1, by omega⟩
        have hiq_not : i_q ∉ Finset.univ.filter (fun i : Fin B'.length =>
            B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = f (B'[i.1]'i.2)) := by
          intro h
          have hf0 := (Finset.mem_filter.mp h).2
          have hm1 : (0 + 1) % B'.length = 1 := Nat.mod_eq_of_lt (by omega)
          have hge1 : B'[(0 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = w := by
            have h' : B'[(0 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = B'[1]'(by omega) := by congr 1
            exact h'.trans (hB'_getS 0 (by omega))
          rw [hge1, hB'_get0] at hf0
          exact hqw_sel hf0
        have hiz'_iff : i_z' ∈ Finset.univ.filter (fun i : Fin B'.length =>
            B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = f (B'[i.1]'i.2)) ↔ q = f z := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i_z']
          have hm0 : (g - 1 + 1) % B'.length = 0 := by rw [hB'_len, show g - 1 + 1 = g by omega, Nat.mod_self]
          have hge0 : B'[(g - 1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = q := by
            have h' : B'[(g - 1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = B'[0]'(by omega) := by congr 1
            exact h'.trans hB'_get0
          have hgez : B'[g - 1]'(by omega) = z := by
            have h' : B'[g - 1]'(by omega) = B'[(g - 2) + 1]'(by omega) := by congr 1; omega
            exact h'.trans (hB'_getS (g - 2) (by omega))
          rw [hge0, hgez]
        have hpart : (Finset.univ.filter fun i : Fin B'.length =>
              B'[(i.1 + 1) % B'.length]'(Nat.mod_lt _ (by omega)) = f (B'[i.1]'i.2)) =
            sharedB' ∪ if q = f z then {i_z'} else ∅ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sharedB']
          constructor
          · intro hfi
            by_cases h0 : i.1 = 0
            · have hiq : i = i_q := Fin.ext h0
              exact (hiq_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiq ▸ hfi⟩)).elim
            · by_cases h1 : i.1 = g - 1
              · right
                have hieq : i = i_z' := Fin.ext h1
                subst hieq
                have hqz : q = f z := hiz'_iff.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩)
                simp [hqz]
              · left; exact ⟨by omega, by have := i.2; omega, hfi⟩
          · rintro (⟨_, _, hfi⟩ | hz)
            · exact hfi
            · split_ifs at hz with hqz
              · rw [Finset.mem_singleton.mp hz]
                exact (Finset.mem_filter.mp (hiz'_iff.mpr hqz)).2
              · simp at hz
        have hd_sh : Disjoint sharedB' (if q = f z then {i_z'} else ∅) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          have hlt := (Finset.mem_filter.mp hi1).2.2.1
          split_ifs at hi2
          · rw [Finset.mem_singleton.mp hi2] at hlt; dsimp only [i_z'] at hlt; omega
          · simp at hi2
        rw [hpart, Finset.card_union_of_disjoint hd_sh]
        split_ifs <;> simp
      rw [hB_split, hB'_split, hshared_eq]
      omega
    have hmin_B' : m ≤ unselectedCount f B' := hm_min B' hB'_adm
    have hxfz : x ≠ f z := by
      intro h; simp only [h, ↓reduceIte] at hcnt_rel; split_ifs at hcnt_rel <;> omega
    have hqfz : q = f z := by
      by_contra h; simp only [h, ↓reduceIte] at hcnt_rel; split_ifs at hcnt_rel <;> omega
    subst hqfz
    have hB'_m : unselectedCount f B' = m := by
      simp only [hxfz, ↓reduceIte] at hcnt_rel; omega
    exact ⟨hxfz, hqCw, hq_notB, hB'_adm, hB'_m, hno_ACw⟩
  -- Deduce `m = 1`: if `m ≥ 2`, minimize the gap between two unselected edges on a minimizer!
  have hm_eq1 : m = 1 := by
    by_contra hne1
    have hm_ge2 : 2 ≤ m := by omega
    have hex_gap : ∃ d : ℕ, 1 ≤ d ∧ ∃ (B : List V) (hB : IsAdmissibleCycle D g A B), unselectedCount f B = m ∧
        B[0]'(by rw [hB.2.1]; omega) = f (B[g - 1]'(by rw [hB.2.1]; omega)) ∧
        d < g ∧ B[(g - d) % g]'(by rw [hB.2.1]; exact Nat.mod_lt _ (by omega)) =
          f (B[g - 1 - d]'(by rw [hB.2.1]; omega)) := by
      obtain ⟨B₀, hB₀, hB₀m⟩ := hm_spec
      have hB₀len : B₀.length = g := hB₀.2.1
      rw [unselectedCount_eq_filter_card] at hB₀m
      obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun i : Fin B₀.length =>
        B₀[(i.1 + 1) % B₀.length]'(Nat.mod_lt _ (by omega)) = f (B₀[i.1]'i.2)).card)
      -- Rotate `B₀` so `i₁` lands at `g - 1` (i.e. rotate by `i₁.1 + 1`).
      let B := B₀.rotate (i₁.1 + 1)
      have ⟨hBadm, hBunsel⟩ := rotate_preserves_admissible_and_unselected (f := f) hB₀ (i₁.1 + 1)
      have hBlen : B.length = g := hBadm.2.1
      have hB_get : ∀ (j : ℕ) (hj : j < g),
          B[j]'(by omega) = B₀[(j + (i₁.1 + 1)) % g]'(by have := Nat.mod_lt (j + (i₁.1 + 1)) (by omega : 0 < g); omega) := by
        intro j hj; simp only [B, List.getElem_rotate, hB₀len]
      have hwf : B[0]'(by omega) = f (B[g - 1]'(by omega)) := by
        rw [hB_get 0 (by omega), hB_get (g - 1) (by omega)]
        have hi₁_lt : i₁.1 < g := by have := i₁.2; omega
        have h1 : (g - 1 + (i₁.1 + 1)) % g = i₁.1 := by
          rw [show g - 1 + (i₁.1 + 1) = i₁.1 + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi₁_lt]
        have h2 : (0 + (i₁.1 + 1)) % g = (i₁.1 + 1) % B₀.length := by rw [zero_add]; congr 1; exact hB₀len.symm
        have hf1 := (Finset.mem_filter.mp hi₁).2
        have hg1 : B₀[(0 + (i₁.1 + 1)) % g]'(by have := Nat.mod_lt (0 + (i₁.1 + 1)) (by omega : 0 < g); omega) =
            B₀[(i₁.1 + 1) % B₀.length]'(Nat.mod_lt _ (by omega)) := by congr 1
        have hg2 : B₀[(g - 1 + (i₁.1 + 1)) % g]'(by have := Nat.mod_lt (g - 1 + (i₁.1 + 1)) (by omega : 0 < g); omega) =
            B₀[i₁.1]'i₁.2 := by congr 1
        rw [hg1, hg2]; exact hf1
      let d : ℕ := (i₁.1 + g - i₂.1) % g
      have hi₁_lt : i₁.1 < g := by have := i₁.2; omega
      have hi₂_lt : i₂.1 < g := by have := i₂.2; omega
      have hd_pos : 1 ≤ d := by
        by_contra h0; have hd0 : d = 0 := by omega
        have hmod_eq : i₁.1 % g = i₂.1 % g := by
          have : (i₂.1 + d) % g = i₁.1 % g := by
            dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i₂.1 + (i₁.1 + g - i₂.1) = i₁.1 + g by omega, Nat.add_mod_right]
          rw [hd0, add_zero] at this; exact this.symm
        rw [Nat.mod_eq_of_lt hi₁_lt, Nat.mod_eq_of_lt hi₂_lt] at hmod_eq
        exact hne12 (Fin.ext hmod_eq)
      have hd_lt : d < g := Nat.mod_lt _ (by omega)
      have hsec : B[(g - d) % g]'(by rw [hBlen]; exact Nat.mod_lt _ (by omega)) =
          f (B[g - 1 - d]'(by rw [hBlen]; omega)) := by
        rw [hB_get ((g - d) % g) (Nat.mod_lt _ (by omega)), hB_get (g - 1 - d) (by omega)]
        have h1 : (g - 1 - d + (i₁.1 + 1)) % g = i₂.1 := by
          have hsum : (g - 1 - d + (i₁.1 + 1) + d) % g = i₁.1 := by
            rw [show g - 1 - d + (i₁.1 + 1) + d = i₁.1 + g by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hi₁_lt]
          have hsum2 : (i₂.1 + d) % g = i₁.1 := by
            dsimp only [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i₂.1 + (i₁.1 + g - i₂.1) = i₁.1 + g by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hi₁_lt]
          have heq_m : (g - 1 - d + (i₁.1 + 1)) % g = i₂.1 % g := by
            have hstep : ((g - 1 - d + (i₁.1 + 1) + d) + (g - d)) % g = ((i₂.1 + d) + (g - d)) % g := by
              rw [Nat.add_mod _ (g - d), hsum, ← hsum2, ← Nat.add_mod]
            rw [show g - 1 - d + (i₁.1 + 1) + d + (g - d) = (g - 1 - d + (i₁.1 + 1)) + g by omega,
                show i₂.1 + d + (g - d) = i₂.1 + g by omega,
                Nat.add_mod_right, Nat.add_mod_right] at hstep
            exact hstep
          exact heq_m.trans (Nat.mod_eq_of_lt hi₂_lt)
        have h2 : ((g - d) % g + (i₁.1 + 1)) % g = (i₂.1 + 1) % B₀.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show g - d + (i₁.1 + 1) = (g - 1 - d + (i₁.1 + 1)) + 1 by omega,
            Nat.add_mod (g - 1 - d + (i₁.1 + 1)) 1, h1, ← Nat.mod_eq_of_lt hi₂_lt, ← Nat.add_mod,
            Nat.mod_eq_of_lt hi₂_lt]
          congr 1; exact hB₀len.symm
        have hf2 := (Finset.mem_filter.mp hi₂).2
        have hg1 : B₀[((g - d) % g + (i₁.1 + 1)) % g]'(by have := Nat.mod_lt ((g - d) % g + (i₁.1 + 1)) (by omega : 0 < g); omega) =
            B₀[(i₂.1 + 1) % B₀.length]'(Nat.mod_lt _ (by omega)) := by congr 1
        have hg2 : B₀[(g - 1 - d + (i₁.1 + 1)) % g]'(by have := Nat.mod_lt (g - 1 - d + (i₁.1 + 1)) (by omega : 0 < g); omega) =
            B₀[i₂.1]'i₂.2 := by congr 1
        rw [hg1, hg2]; exact hf2
      exact ⟨d, hd_pos, B, hBadm, by rw [hBunsel, unselectedCount_eq_filter_card]; exact hB₀m, hwf, hd_lt, hsec⟩
    let d₀ : ℕ := Nat.find hex_gap
    obtain ⟨hd₀_pos, B, hB, hBm, hwf, hd₀_lt, hsec⟩ := Nat.find_spec hex_gap
    obtain ⟨hxfz, _, _, hB'_adm, hB'_m, _⟩ := hreplace B hB hBm hwf
    by_cases hd1 : d₀ = 1
    · -- `d₀ = 1` means `B[g - 1] = f (B[g - 2])`, directly contradicting `hxfz`!
      have h1 : B[(g - d₀) % g]'(by rw [hB.2.1]; exact Nat.mod_lt _ (by omega)) =
          B[g - 1]'(by rw [hB.2.1]; omega) := by
        congr 1; rw [hd1, Nat.mod_eq_of_lt (by omega)]
      have h2 : B[g - 1 - d₀]'(by rw [hB.2.1]; omega) =
          B[g - 2]'(by rw [hB.2.1]; omega) := by
        congr 1; omega
      have hsec' : B[(g - d₀) % g]'(by rw [hB.2.1]; exact Nat.mod_lt _ (by omega)) =
          f (B[g - 1 - d₀]'(by rw [hB.2.1]; omega)) := hsec
      rw [h1, h2] at hsec'
      exact hxfz hsec'
    · -- `d₀ ≥ 2`: in `B' = f z :: B.dropLast`, the unselected edges are at `g - 1` and `g - d₀`, gap `d₀ - 1 < d₀`!
      have hd₀_ge2 : 2 ≤ d₀ := by omega
      let B' : List V := f (B[g - 2]'(by rw [hB.2.1]; omega)) :: B.dropLast
      have hB'_len : B'.length = g := hB'_adm.2.1
      have hwf' : B'[0]'(by omega) = f (B'[g - 1]'(by omega)) := by
        have hidx : g - 1 = (g - 2) + 1 := by omega
        have hge : B'[g - 1]'(by omega) = B'[(g - 2) + 1]'(by omega) := by congr 1
        rw [hge]; simp [B', List.getElem_dropLast]
      have hsec' : B'[(g - (d₀ - 1)) % g]'(by rw [hB'_len]; exact Nat.mod_lt _ (by omega)) =
          f (B'[g - 1 - (d₀ - 1)]'(by rw [hB'_len]; omega)) := by
        have hm1 : (g - (d₀ - 1)) % g = (g - d₀) + 1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hm2 : g - 1 - (d₀ - 1) = (g - 1 - d₀) + 1 := by omega
        have hg1 : B'[(g - (d₀ - 1)) % g]'(by rw [hB'_len]; exact Nat.mod_lt _ (by omega)) =
            B[(g - d₀) % g]'(by rw [hB.2.1]; exact Nat.mod_lt _ (by omega)) := by
          have ha : B'[(g - (d₀ - 1)) % g]'(by rw [hB'_len]; exact Nat.mod_lt _ (by omega)) =
              B'[(g - d₀) + 1]'(by omega) := by congr 1
          rw [ha]; simp only [B', List.getElem_cons_succ, List.getElem_dropLast]
          congr 1; exact (Nat.mod_eq_of_lt (by omega)).symm
        have hg2 : B'[g - 1 - (d₀ - 1)]'(by rw [hB'_len]; omega) = B[g - 1 - d₀]'(by rw [hB.2.1]; omega) := by
          have ha : B'[g - 1 - (d₀ - 1)]'(by rw [hB'_len]; omega) = B'[(g - 1 - d₀) + 1]'(by omega) := by congr 1
          rw [ha]; simp only [B', List.getElem_cons_succ, List.getElem_dropLast]
        rw [hg1, hg2]; exact hsec
      exact Nat.find_min hex_gap (by omega : d₀ - 1 < d₀)
        ⟨by omega, B', hB'_adm, hB'_m, hwf', by omega, hsec'⟩
  -- Now `m = 1`: build the deterministic shift machine on normalized `g`-tuples!
  refine ⟨fun B' hB' => hm_eq1 ▸ hm_min B' hB', ?_⟩
  let NormState := { t : Fin g → V //
    IsAdmissibleCycle D g A (List.ofFn t) ∧ unselectedCount f (List.ofFn t) = 1 ∧
    t ⟨0, by omega⟩ = f (t ⟨g - 1, by omega⟩) }
  let step : NormState → NormState := fun s =>
    let B := List.ofFn s.1
    have hBlen : B.length = g := List.length_ofFn
    have hwf : B[0]'(by omega) = f (B[g - 1]'(by omega)) := by simpa [B] using s.2.2.2
    have hrep := hreplace B s.2.1 (s.2.2.1.trans hm_eq1.symm) hwf
    let z := s.1 ⟨g - 2, by omega⟩
    let t' : Fin g → V := fun i => if h : i.1 = 0 then f z else s.1 ⟨i.1 - 1, by omega⟩
    have hlist_eq : List.ofFn t' = f (B[g - 2]'(by omega)) :: B.dropLast := by
      apply List.ext_getElem
      · simp [B, List.length_dropLast]; omega
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, t']
        cases i with
        | zero => simp [z, B]
        | succ j => simp [B, List.getElem_dropLast]
    ⟨t', hlist_eq.symm ▸ hrep.2.2.2.1,
      hlist_eq.symm ▸ (hrep.2.2.2.2.1.trans hm_eq1),
      by simp [t', z, show g - 1 ≠ 0 by omega, show g - 1 - 1 = g - 2 by omega]⟩
  -- Construct initial state `s₀ : NormState` by rotating any minimizer to put its unselected edge at `g - 1 → 0`.
  have hex_s₀ : Nonempty NormState := by
    obtain ⟨B₀, hB₀, hB₀m⟩ := hm_spec
    rw [hm_eq1] at hB₀m
    have hB₀len : B₀.length = g := hB₀.2.1
    have hpos : 0 < (Finset.univ.filter fun i : Fin B₀.length =>
        B₀[(i.1 + 1) % B₀.length]'(Nat.mod_lt _ (by omega)) = f (B₀[i.1]'i.2)).card := by
      rw [← unselectedCount_eq_filter_card]; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hpos
    let B := B₀.rotate (i₀.1 + 1)
    have ⟨hBadm, hBunsel⟩ := rotate_preserves_admissible_and_unselected (f := f) hB₀ (i₀.1 + 1)
    have hBlen : B.length = g := hBadm.2.1
    let t₀ : Fin g → V := fun j => B[j.1]'(by omega)
    have ht₀_list : List.ofFn t₀ = B := by
      apply List.ext_getElem; simp [hBlen]; intro i _ _; simp [t₀]
    have hwf₀ : t₀ ⟨0, by omega⟩ = f (t₀ ⟨g - 1, by omega⟩) := by
      dsimp only [t₀, B]; simp only [List.getElem_rotate, hB₀len]
      have hi₀_lt : i₀.1 < g := by have := i₀.2; omega
      have h1 : (g - 1 + (i₀.1 + 1)) % g = i₀.1 := by
        rw [show g - 1 + (i₀.1 + 1) = i₀.1 + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi₀_lt]
      have h2 : (0 + (i₀.1 + 1)) % g = (i₀.1 + 1) % B₀.length := by rw [zero_add]; congr 1; exact hB₀len.symm
      have hg1 : B₀[(0 + (i₀.1 + 1)) % g]'(by have := Nat.mod_lt (0 + (i₀.1 + 1)) (by omega : 0 < g); omega) =
          B₀[(i₀.1 + 1) % B₀.length]'(Nat.mod_lt _ (by omega)) := by congr 1
      have hg2 : B₀[(g - 1 + (i₀.1 + 1)) % g]'(by have := Nat.mod_lt (g - 1 + (i₀.1 + 1)) (by omega : 0 < g); omega) =
          B₀[i₀.1]'i₀.2 := by congr 1
      rw [hg1, hg2]; exact (Finset.mem_filter.mp hi₀).2
    exact ⟨⟨t₀, ht₀_list.symm ▸ hBadm, ht₀_list.symm ▸ (hBunsel.trans hB₀m), hwf₀⟩⟩
  obtain ⟨s₀⟩ := hex_s₀
  -- Finite pigeonhole gives `t₀` and `p > 0` with `step^[t₀ + p] s₀ = step^[t₀] s₀`.
  have hrep_state : ∃ t₀ p : ℕ, 0 < p ∧ step^[t₀ + p] s₀ = step^[t₀] s₀ := by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card NormState + 1) => step^[k.1] s₀) (by simp)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i.1, j.1 - i.1, by omega, by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm⟩
    · exact ⟨j.1, i.1 - j.1, by omega, by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact heq⟩
  obtain ⟨t₀, p, hp_pos, hper⟩ := hrep_state
  have : NeZero p := ⟨by omega⟩
  let stateAt : ZMod p → NormState := fun i => step^[t₀ + i.val] s₀
  have hstep_stateAt : ∀ i : ZMod p, step (stateAt i) = stateAt (i + 1) := by
    intro i
    dsimp only [stateAt]
    rw [← Function.iterate_succ_apply' step (t₀ + i.val) s₀]
    by_cases hlt : i.val + 1 < p
    · have hval : (i + 1).val = i.val + 1 := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]
        have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, Nat.mod_eq_of_lt hlt]
      rw [hval, Nat.succ_eq_add_one, Nat.add_assoc]
    · have hieq : i.val + 1 = p := by have := ZMod.val_lt i; omega
      have hval : (i + 1).val = 0 := by
        have h1 : ((i.val + 1 : ℕ) : ZMod p) = i + 1 := by simp
        rw [← h1, hieq, ZMod.natCast_self, ZMod.val_zero]
      rw [hval, add_zero, Nat.succ_eq_add_one, Nat.add_assoc, hieq, hper]
  let b : ZMod p → V := fun i => (stateAt i).1 ⟨g - 1, by omega⟩
  have hshift_entry : ∀ (r : ℕ) (hr : r < g) (i : ZMod p),
      (stateAt i).1 ⟨g - 1 - r, by omega⟩ = b (i + (r : ZMod p)) := by
    intro r
    induction r with
    | zero => intro _ i; simp [b]
    | succ r ih =>
      intro hr i
      have hstep_eq : (stateAt (i + 1)).1 ⟨g - 1 - r, by omega⟩ =
          (stateAt i).1 ⟨g - 1 - (r + 1), by omega⟩ := by
        rw [← hstep_stateAt i]
        simp only [step, show g - 1 - r ≠ 0 by omega, ↓reduceDIte]
        congr 1
      rw [← hstep_eq, ih (by omega) (i + 1)]
      congr 1; push_cast; ring
  refine ⟨p, hp_pos, b, ?_, ?_, ?_, ?_⟩
  · -- `b (i + 1) → b i` is selected!
    intro i
    have hwin := (stateAt i).2.1
    have hlen : (List.ofFn (stateAt i).1).length = g := List.length_ofFn
    have hadj := dicycle_adj_succ hwin.1 (g - 2) (by omega)
    have hmod : (g - 2 + 1) % (List.ofFn (stateAt i).1).length = g - 1 := by
      rw [hlen, show g - 2 + 1 = g - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hget1 : (List.ofFn (stateAt i).1)[g - 2]'(by omega) = b (i + 1) := by
      rw [List.getElem_ofFn]
      have hfin : (⟨g - 2, by omega⟩ : Fin g) = ⟨g - 1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin]
      simpa using hshift_entry 1 (by omega) i
    have hget2 : (List.ofFn (stateAt i).1)[(g - 2 + 1) % (List.ofFn (stateAt i).1).length]'(Nat.mod_lt _ (by omega)) = b i := by
      have h' : (List.ofFn (stateAt i).1)[(g - 2 + 1) % (List.ofFn (stateAt i).1).length]'(Nat.mod_lt _ (by omega)) =
          (List.ofFn (stateAt i).1)[g - 1]'(by omega) := by congr 1
      rw [h', List.getElem_ofFn]
    rw [hget1, hget2] at hadj
    have hrep := hreplace (List.ofFn (stateAt i).1) (stateAt i).2.1
      ((stateAt i).2.2.1.trans hm_eq1.symm) (by simpa using (stateAt i).2.2.2)
    have hxfz : b i ≠ f (b (i + 1)) := by
      have h1 := hrep.1
      have hge1 : (List.ofFn (stateAt i).1)[g - 1]'(by omega) = b i := by rw [List.getElem_ofFn]
      rw [hge1, hget1] at h1
      exact h1
    exact ⟨hadj, hxfz⟩
  · -- `f (b i) = b (i + (g - 1))`.
    intro i
    have h0 := hshift_entry (g - 1) (by omega) i
    have hfin : (⟨g - 1 - (g - 1), by omega⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self _)
    rw [hfin, (stateAt i).2.2.2] at h0
    exact h0
  · -- Every consecutive `g`-window is `List.ofFn (stateAt i).1`.
    intro i
    have heq : (List.ofFn fun t : Fin g => b (i + ((g - 1 - t.1 : ℕ) : ZMod p))) =
        List.ofFn (stateAt i).1 := by
      congr 1; funext t
      have h := hshift_entry (g - 1 - t.1) (by omega) i
      have hfin : (⟨g - 1 - (g - 1 - t.1), by omega⟩ : Fin g) = t := Fin.ext (by dsimp only; omega)
      rw [hfin] at h
      exact h.symm
    rw [heq]
    exact ⟨(stateAt i).2.1, (stateAt i).2.2.1⟩
  · -- Zero arcs from `A` to `b i` or `C (b i)`.
    intro i a haA
    constructor
    · exact (stateAt i).2.1.2.2 a haA (b i) (List.mem_ofFn.mpr ⟨⟨g - 1, by omega⟩, rfl⟩)
    · let j : ZMod p := i - ((g - 1 : ℕ) : ZMod p)
      have hj_eq : (stateAt j).1 ⟨0, by omega⟩ = b i := by
        have h0 := hshift_entry (g - 1) (by omega) j
        have hfin : (⟨g - 1 - (g - 1), by omega⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self _)
        rw [hfin] at h0
        simpa [j] using h0
      have hrep := hreplace (List.ofFn (stateAt j).1) (stateAt j).2.1
        ((stateAt j).2.2.1.trans hm_eq1.symm) (by simpa using (stateAt j).2.2.2)
      intro q hq
      have hq' : q ∈ C ((List.ofFn (stateAt j).1)[0]'(by rw [List.length_ofFn]; omega)) := by
        simpa [hj_eq] using hq
      exact hrep.2.2.2.2.2 a haA q hq'

end MinimumUnselectedRotation

/-! ## Section 3: Source Far-Cycle Test -/

section SourceFarCycle

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Source Far-Cycle Test:**
In a strongly connected arc-dominated orientation `D` of girth `≥ 6` with `¬ HasDisjointDirCycles D 4`,
let `A` be a directed cycle and `W ⊊ V` be a nonempty vertex set receiving zero arcs from `A` and
containing two pairwise vertex-disjoint directed cycles. Then there exist `u ∉ W` and `w ∈ W` with
`D.adj u w`, together with a directed cycle `c` inside `(W ∩ I(u)) \ outBall D w 3`. -/
theorem source_far_cycle
    {D : Digraph V} (_hori : IsOriented D) (hdom : IsArcDominated D)
    (hsc : D.IsStronglyConnected)
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (hnu3 : ¬ HasDisjointDirCycles D 4)
    {A : List V} (hA : IsDirCycle D A)
    {W : Finset V} (hW_ne : W.Nonempty) (hW_prop : W ≠ Finset.univ)
    (hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ D.adj a w)
    (hW_two : HasDisjointDirCycles (D.induce W) 2) :
    ∃ u : V, u ∉ W ∧ ∃ w ∈ W, D.adj u w ∧
      ∃ c : List V, IsDirCycle D c ∧ (∀ x ∈ c, D.adj x u) ∧
        ∀ x ∈ c, x ∈ W \ outBall D w 3 := by
  let EW : Finset V := Finset.univ.filter fun v => v ∉ W ∧ ∃ w ∈ W, D.adj v w
  -- Step 1: `EW` is nonempty by strong connectivity.
  have hEW_ne : EW.Nonempty := by
    have hex_out : ∃ x : V, x ∉ W := by
      by_contra hall; push Not at hall
      exact hW_prop (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨x₀, hx₀⟩ := hex_out
    obtain ⟨w₀, hw₀⟩ := hW_ne
    obtain ⟨p, hpne, _, hpwalk, hphd, hplt⟩ := reaches_iff_exists_dirPath.mp (hsc x₀ w₀)
    -- Find the first index on `p` landing in `W`; its predecessor lies in `EW`.
    have hp_pos : 0 < p.length := List.length_pos_iff.mpr hpne
    have hex_idx : ∃ k : ℕ, ∃ hk : k < p.length, p[k]'hk ∈ W :=
      ⟨p.length - 1, by omega, by rw [← List.getLast_eq_getElem hpne, hplt]; exact hw₀⟩
    let k₀ := Nat.find hex_idx
    obtain ⟨hk₀, hk₀W⟩ := Nat.find_spec hex_idx
    have hk₀_pos : 0 < k₀ := by
      by_contra h0; have hk0 : k₀ = 0 := by omega
      have hget0 : p[k₀]'hk₀ = x₀ := by
        rw [← hphd, List.head_eq_getElem_zero hpne]; congr 1
      exact hx₀ (hget0 ▸ hk₀W)
    have hprev_notW : p[k₀ - 1]'(by omega) ∉ W := fun h =>
      Nat.find_min hex_idx (by omega : k₀ - 1 < k₀) ⟨by omega, h⟩
    have hstep := isDirWalk_adj_getElem hpwalk (k₀ - 1) (by omega)
    have hge : p[k₀ - 1 + 1]'(by omega) = p[k₀]'hk₀ := by congr 1; omega
    exact ⟨p[k₀ - 1]'(by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_notW, p[k₀]'hk₀, hk₀W, hge ▸ hstep⟩⟩
  -- Step 2: `EW` is acyclic (else `A`, `K ⊆ EW`, and the `2` cycles in `W` give `4` disjoint cycles).
  have hEW_acyc : AcyclicOn D EW := by
    rw [acyclicOn_iff_no_dirCycle_in]
    intro K hK hK_EW
    obtain ⟨C2, hC2_cyc, hC2_inW, hC2_disj⟩ := lift_hasDisjointDirCycles_from_induce hW_two
    have hA_disj_W : ∀ v, v ∈ A → v ∉ W := fun v hvA hvW => by
      obtain ⟨a, haA, hav⟩ := dicycle_exists_pred hA hvA
      exact hnoAW a haA v hvW hav
    refine hnu3 (hasDisjointDirCycles_four_of_quad hA hK (hC2_cyc 0) (hC2_cyc 1)
      (fun v hvA hvK => by
        obtain ⟨_, w, hwW, hvw⟩ := (Finset.mem_filter.mp (hK_EW v hvK)).2
        exact hnoAW v hvA w hwW hvw)
      (fun v hvA hv0 => hA_disj_W v hvA (hC2_inW 0 v hv0))
      (fun v hvA hv1 => hA_disj_W v hvA (hC2_inW 1 v hv1))
      (fun v hvK hv0 => (Finset.mem_filter.mp (hK_EW v hvK)).2.1 (hC2_inW 0 v hv0))
      (fun v hvK hv1 => (Finset.mem_filter.mp (hK_EW v hvK)).2.1 (hC2_inW 1 v hv1))
      (hC2_disj 0 1 (by decide)))
  -- Step 3: Pick a source `u` of `D[EW]` with an arc `u → w` into `W`.
  obtain ⟨u, huEW, hu_src⟩ := exists_source_on hEW_acyc hEW_ne
  obtain ⟨hu_notW, w, hwW, huw⟩ := (Finset.mem_filter.mp huEW).2
  -- Step 4: `S := W ∩ I(u)` is nonempty and every vertex of `S` has an in-neighbor in `S`.
  let S : Finset V := W ∩ inNeighbors D u
  have hS_ne : S.Nonempty := by
    obtain ⟨p₀, hp₀u, hp₀w⟩ := hdom u w huw
    have hp₀W : p₀ ∈ W := by
      by_contra hp₀_notW
      exact hu_src p₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_notW, w, hwW, hp₀w⟩) hp₀u
    exact ⟨p₀, Finset.mem_inter.mpr ⟨hp₀W, mem_inNeighbors_iff.mpr hp₀u⟩⟩
  have hS_pred : ∀ p ∈ S, ∃ q ∈ S, D.adj q p := by
    intro p hp
    obtain ⟨hpW, hpu⟩ := Finset.mem_inter.mp hp
    obtain ⟨q, hqp, hqu⟩ := hdom p u (mem_inNeighbors_iff.mp hpu)
    have hqW : q ∈ W := by
      by_contra hq_notW
      exact hu_src q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq_notW, p, hpW, hqp⟩) hqu
    exact ⟨q, Finset.mem_inter.mpr ⟨hqW, mem_inNeighbors_iff.mpr hqu⟩, hqp⟩
  have hS_not_acyc : ¬ AcyclicOn D S := by
    intro hS_acyc
    obtain ⟨p, hpS, hp_src⟩ := exists_source_on hS_acyc hS_ne
    obtain ⟨q, hqS, hqp⟩ := hS_pred p hpS
    exact hp_src q hqS hqp
  rw [acyclicOn_iff_no_dirCycle_in] at hS_not_acyc
  push Not at hS_not_acyc
  obtain ⟨c, hc, hcS⟩ := hS_not_acyc
  -- Step 5: Every `x ∈ c` avoids `outBall D w 3` by girth `≥ 6`.
  have hc_far : ∀ x ∈ c, x ∈ W \ outBall D w 3 := by
    intro x hxc
    obtain ⟨hxW, hxu⟩ := Finset.mem_inter.mp (hcS x hxc)
    refine Finset.mem_sdiff.mpr ⟨hxW, fun hxB => ?_⟩
    rw [mem_outBall, dirDist_le_coe_iff] at hxB
    obtain ⟨d, hd3, hreach⟩ := hxB
    obtain ⟨p, hpne, hplen, hpw, hphd, hplt⟩ := exists_dirWalk_of_reachIn hreach
    let l : List V := p ++ [u]
    have hlne : l ≠ [] := List.append_ne_nil_of_left_ne_nil hpne [u]
    have hlw : IsDirWalk D l :=
      isDirWalk_append_arc hpne (List.cons_ne_nil u []) hpw trivial
        (by rw [hplt, List.head_cons]; exact mem_inNeighbors_iff.mp hxu)
    have hlcl : D.adj (l.getLast hlne) (l.head hlne) := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil u []), List.getLast_singleton,
        List.head_append_of_ne_nil hpne, hphd]
      exact huw
    obtain ⟨c', hc', hc'_le⟩ := exists_dirCycle_of_closed_walk hlne hlw hlcl
    have hllen : l.length = d + 2 := by simp [l, hplen]
    have hc'_ge := hg6 c' hc'
    omega
  exact ⟨u, hu_notW, w, hwW, huw, c, hc, fun x hxc => mem_inNeighbors_iff.mp (Finset.mem_inter.mp (hcS x hxc)).2,
    hc_far⟩

/-- Corollary of `source_far_cycle` when each in-neighborhood contains a unique directed cycle
`C u`: the unique in-cycle `C u` itself lies inside `W \ outBall D w 3`. -/
theorem source_far_inCycle
    {D : Digraph V} (hori : IsOriented D) (hdom : IsArcDominated D)
    (hsc : D.IsStronglyConnected)
    (hg6 : ∀ c : List V, IsDirCycle D c → 6 ≤ c.length)
    (hnu3 : ¬ HasDisjointDirCycles D 4)
    (C : V → List V)
    (hC_uniq : ∀ y : V, ∀ c : List V, IsDirCycle D c → (∀ x ∈ c, D.adj x y) →
      c.toFinset = (C y).toFinset)
    {A : List V} (hA : IsDirCycle D A)
    {W : Finset V} (hW_ne : W.Nonempty) (hW_prop : W ≠ Finset.univ)
    (hnoAW : ∀ a ∈ A, ∀ w ∈ W, ¬ D.adj a w)
    (hW_two : HasDisjointDirCycles (D.induce W) 2) :
    ∃ u : V, u ∉ W ∧ ∃ w ∈ W, D.adj u w ∧
      (C u).toFinset ⊆ W \ outBall D w 3 := by
  obtain ⟨u, hu_notW, w, hwW, huw, c, hc, hcin, hcfar⟩ :=
    source_far_cycle hori hdom hsc hg6 hnu3 hA hW_ne hW_prop hnoAW hW_two
  refine ⟨u, hu_notW, w, hwW, huw, ?_⟩
  rw [← hC_uniq u c hc hcin]
  intro x hx
  exact hcfar x (List.mem_toFinset.mp hx)

end SourceFarCycle

/-! ## Section 4: 342-Vertex Nonabelian Girth-6 Cayley Model -/

section Cayley342Model

/-- Carrier group `ℤ/19ℤ ⋊ ℤ/18ℤ` of order `342` for the girth-6 local-arborescence Cayley model. -/
abbrev G342 := ZMod 19 × ZMod 18

/-- Action character `11^(r mod 3) mod 19` (`11^3 = 1331 ≡ 1 (mod 19)`). -/
def pow11Mod19 (r : ℕ) : ZMod 19 :=
  if r % 3 = 0 then 1 else if r % 3 = 1 then 11 else 7

/-- Semidirect product multiplication `(u, i) * (v, j) = (u + 11^i * v, i + j)`. -/
def mul342 (g h : G342) : G342 :=
  (g.1 + pow11Mod19 g.2.val * h.1, g.2 + h.2)

/-- Group inverse in `G342`. -/
def inv342 (g : G342) : G342 :=
  (-(pow11Mod19 (-g.2).val * g.1), -g.2)

private lemma pow11Mod19_zero : pow11Mod19 0 = 1 := rfl

private lemma pow11Mod19_add (i j : ZMod 18) :
    pow11Mod19 (i + j).val = pow11Mod19 i.val * pow11Mod19 j.val := by
  have hmod : (i + j).val % 3 = (i.val % 3 + j.val % 3) % 3 := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd (i.val + j.val) (show 3 ∣ 18 by decide), Nat.add_mod]
  unfold pow11Mod19
  rw [hmod]
  have hi : i.val % 3 < 3 := Nat.mod_lt _ (by omega)
  have hj : j.val % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases (i.val % 3) <;> interval_cases (j.val % 3) <;> decide

private lemma mul342_assoc (g h k : G342) :
    mul342 (mul342 g h) k = mul342 g (mul342 h k) := by
  simp only [mul342, pow11Mod19_add]
  ext <;> ring

private lemma mul342_one (g : G342) : mul342 g (0, 0) = g := by
  cases g; simp [mul342]

private lemma one_mul342 (g : G342) : mul342 (0, 0) g = g := by
  cases g; simp [mul342, pow11Mod19_zero]

private lemma mul342_inv_right (g : G342) : mul342 g (inv342 g) = (0, 0) := by
  simp only [mul342, inv342]
  have hp : pow11Mod19 g.2.val * pow11Mod19 (-g.2).val = 1 := by
    rw [← pow11Mod19_add, add_neg_cancel, ZMod.val_zero, pow11Mod19_zero]
  ext
  · calc g.1 + pow11Mod19 g.2.val * -(pow11Mod19 (-g.2).val * g.1)
        = g.1 - (pow11Mod19 g.2.val * pow11Mod19 (-g.2).val) * g.1 := by ring
      _ = g.1 - 1 * g.1 := by rw [hp]
      _ = 0 := by ring
  · simp

private lemma mul342_inv_left (g : G342) : mul342 (inv342 g) g = (0, 0) := by
  simp only [mul342, inv342]
  ext <;> ring

private lemma mul342_left_cancel {g h₁ h₂ : G342} (h : mul342 g h₁ = mul342 g h₂) : h₁ = h₂ := by
  have := congrArg (mul342 (inv342 g)) h
  rwa [← mul342_assoc, ← mul342_assoc, mul342_inv_left, one_mul342, one_mul342] at this

/-- Seven generating elements of the `342`-vertex girth-`6` Cayley orientation. -/
def gen342 : Fin 7 → G342
  | 0 => (17, 13)
  | 1 => (2, 6)
  | 2 => (1, 3)
  | 3 => (2, 8)
  | 4 => (0, 2)
  | 5 => (0, 1)
  | 6 => (14, 7)

private lemma gen342_ne_one : ∀ a : Fin 7, gen342 a ≠ (0, 0) := by decide

private lemma gen342_injective : Function.Injective gen342 := by decide

/-- Explicit `342`-vertex Cayley digraph on `G342` generated by `gen342`. -/
def cayley342Digraph : Digraph G342 where
  adj g h := ∃ a : Fin 7, mul342 g (gen342 a) = h
  loopless g := by
    rintro ⟨a, ha⟩
    have h1 : mul342 g (gen342 a) = mul342 g (0, 0) := ha.trans (mul342_one g).symm
    exact gen342_ne_one a (mul342_left_cancel h1)

private lemma cayley342_adj_left_mul (x g h : G342) :
    cayley342Digraph.adj (mul342 x g) (mul342 x h) ↔ cayley342Digraph.adj g h := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, mul342_left_cancel (by rwa [← mul342_assoc])⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [mul342_assoc, ha]⟩

private lemma cayley342_isOriented : IsOriented cayley342Digraph := by
  have hprod : ∀ a b : Fin 7, mul342 (gen342 a) (gen342 b) ≠ (0, 0) := by decide
  intro g h ⟨a, ha⟩ ⟨b, hb⟩
  have h1 : mul342 g (mul342 (gen342 a) (gen342 b)) = mul342 g (0, 0) := by
    rw [← mul342_assoc, ha, hb, mul342_one]
  exact hprod a b (mul342_left_cancel h1)

private lemma cayley342_outDeg (g : G342) : outDeg cayley342Digraph g = 7 := by
  have heq : outNeighbors cayley342Digraph g = Finset.univ.image (fun a : Fin 7 => mul342 g (gen342 a)) := by
    ext h; simp [mem_outNeighbors_iff, cayley342Digraph]
  rw [← card_outNeighbors, heq, Finset.card_image_of_injective _ (fun a b h => gen342_injective (mul342_left_cancel h)),
    Finset.card_univ, Fintype.card_fin]

private lemma cayley342_isArcDominated : IsArcDominated cayley342Digraph := by
  have hdom_gen : ∀ b : Fin 7, ∃ a c : Fin 7, mul342 (gen342 a) (gen342 b) = gen342 c := by
    intro b
    fin_cases b
    · exact ⟨1, 5, by decide⟩
    · exact ⟨6, 0, by decide⟩
    · exact ⟨2, 1, by decide⟩
    · exact ⟨0, 2, by decide⟩
    · exact ⟨1, 3, by decide⟩
    · exact ⟨5, 4, by decide⟩
    · exact ⟨0, 4, by decide⟩
  intro g h ⟨b, hb⟩
  obtain ⟨a, c, hac⟩ := hdom_gen b
  refine ⟨mul342 g (inv342 (gen342 a)), ⟨a, ?_⟩, ⟨c, ?_⟩⟩
  · rw [mul342_assoc, mul342_inv_left, mul342_one]
  · rw [← hb, mul342_assoc, ← hac, ← mul342_assoc (inv342 (gen342 a)), mul342_inv_left, one_mul342]

private lemma cayley342_outNeighbors_acyclic (x : G342) :
    AcyclicOn cayley342Digraph (outNeighbors cayley342Digraph x) := by
  let rank7 : Fin 7 → ℕ := ![1, 3, 2, 6, 5, 4, 0]
  have hrank_inc : ∀ a b c : Fin 7, mul342 (gen342 a) (gen342 c) = gen342 b → rank7 a < rank7 b := by
    decide
  rw [acyclicOn_iff_no_dirCycle_in]
  intro c hc hcO
  have hget_idx : ∀ v ∈ c, ∃ a : Fin 7, mul342 x (gen342 a) = v := fun v hv =>
    mem_outNeighbors_iff.mp (hcO v hv)
  -- Pick a vertex on `c` with maximum `rank7`, contradicting that its successor on `c` has strictly larger rank.
  let idxOf : {v : G342 // v ∈ c} → Fin 7 := fun v => Classical.choose (hget_idx v.1 v.2)
  have hidx_eq : ∀ v : {v : G342 // v ∈ c}, mul342 x (gen342 (idxOf v)) = v.1 :=
    fun v => Classical.choose_spec (hget_idx v.1 v.2)
  have hne : (Finset.univ : Finset {v : G342 // v ∈ c}).Nonempty := by
    obtain ⟨hne_c, _, _, _⟩ := hc
    exact ⟨⟨c.head hne_c, List.head_mem hne_c⟩, Finset.mem_univ _⟩
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset {v : G342 // v ∈ c}) (fun v => rank7 (idxOf v)) hne
  obtain ⟨w, hwc, hv₀w⟩ := dicycle_exists_succ hc v₀.2
  rcases hv₀w with ⟨k, hk⟩
  have hmul : mul342 (gen342 (idxOf v₀)) (gen342 k) = gen342 (idxOf ⟨w, hwc⟩) := by
    apply mul342_left_cancel (g := x)
    rw [← mul342_assoc, hidx_eq v₀, hk, hidx_eq ⟨w, hwc⟩]
  have hlt := hrank_inc (idxOf v₀) (idxOf ⟨w, hwc⟩) k hmul
  have hle := hv₀_max ⟨w, hwc⟩ (Finset.mem_univ _)
  omega

-- Pure-`Nat` encoding and BFS/parent/common-target certificates for `G342` (zero bitwise ops, pure GMP).
private def pow11Nat342 (i : ℕ) : ℕ :=
  if i % 3 = 0 then 1 else if i % 3 = 1 then 11 else 7

private def mul342Nat (k₁ k₂ : ℕ) : ℕ :=
  let u₁ := k₁ / 18
  let i₁ := k₁ % 18
  let u₂ := k₂ / 18
  let i₂ := k₂ % 18
  ((u₁ + pow11Nat342 i₁ * u₂) % 19) * 18 + (i₁ + i₂) % 18

private def inv342Nat (k : ℕ) : ℕ :=
  let u := k / 18
  let i := k % 18
  let j := (18 - i) % 18
  ((19 - (pow11Nat342 j * u) % 19) % 19) * 18 + j

private def gen342Nat : ℕ → ℕ
  | 0 => 17 * 18 + 13
  | 1 => 2 * 18 + 6
  | 2 => 1 * 18 + 3
  | 3 => 2 * 18 + 8
  | 4 => 0 * 18 + 2
  | 5 => 0 * 18 + 1
  | _ => 14 * 18 + 7

private def encode342 (g : G342) : ℕ :=
  g.1.val * 18 + g.2.val

private lemma encode342_lt (g : G342) : encode342 g < 342 := by
  have h1 : g.1.val < 19 := ZMod.val_lt g.1
  have h2 : g.2.val < 18 := ZMod.val_lt g.2
  dsimp only [encode342]; omega

private lemma encode342_eq_zero_iff (g : G342) : encode342 g = 0 ↔ g = (0, 0) := by
  constructor
  · intro h
    have h1 : g.1.val = 0 := by dsimp only [encode342] at h; omega
    have h2 : g.2.val = 0 := by dsimp only [encode342] at h; omega
    exact Prod.ext (ZMod.val_injective 19 (h1.trans ZMod.val_zero.symm))
      (ZMod.val_injective 18 (h2.trans ZMod.val_zero.symm))
  · rintro rfl; rfl

private lemma pow11Mod19_val (r : ℕ) : (pow11Mod19 r).val = pow11Nat342 r := by
  unfold pow11Mod19 pow11Nat342
  split_ifs <;> decide

private lemma encode342_mul (g h : G342) :
    encode342 (mul342 g h) = mul342Nat (encode342 g) (encode342 h) := by
  have hg1 : g.1.val < 19 := ZMod.val_lt g.1
  have hg2 : g.2.val < 18 := ZMod.val_lt g.2
  have hh1 : h.1.val < 19 := ZMod.val_lt h.1
  have hh2 : h.2.val < 18 := ZMod.val_lt h.2
  have hdiv_g : encode342 g / 18 = g.1.val := by dsimp only [encode342]; omega
  have hmod_g : encode342 g % 18 = g.2.val := by dsimp only [encode342]; omega
  have hdiv_h : encode342 h / 18 = h.1.val := by dsimp only [encode342]; omega
  have hmod_h : encode342 h % 18 = h.2.val := by dsimp only [encode342]; omega
  dsimp only [mul342Nat]
  rw [hdiv_g, hmod_g, hdiv_h, hmod_h]
  dsimp only [encode342, mul342]
  rw [ZMod.val_add, ZMod.val_add, ZMod.val_mul, pow11Mod19_val]
  congr 2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private lemma encode342_inv (g : G342) :
    encode342 (inv342 g) = inv342Nat (encode342 g) := by
  have hg1 : g.1.val < 19 := ZMod.val_lt g.1
  have hg2 : g.2.val < 18 := ZMod.val_lt g.2
  have hdiv_g : encode342 g / 18 = g.1.val := by dsimp only [encode342]; omega
  have hmod_g : encode342 g % 18 = g.2.val := by dsimp only [encode342]; omega
  have hneg18 : ∀ y : ZMod 18, (-y).val = (18 - y.val) % 18 := by decide
  have hneg19 : ∀ x : ZMod 19, (-x).val = (19 - x.val) % 19 := by decide
  dsimp only [inv342Nat]
  rw [hdiv_g, hmod_g]
  dsimp only [encode342, inv342]
  rw [hneg19, ZMod.val_mul, pow11Mod19_val, hneg18]

private lemma encode342_gen (a : Fin 7) : encode342 (gen342 a) = gen342Nat a.1 := by
  fin_cases a <;> rfl

/-- Base-`8` packed exact positive BFS distances from `(0, 0)` in `cayley342Digraph` (`dist 0 = 6`). -/
private def distPack342 : ℕ :=
  300150506568579682719295588529664352733542081398829140611212896575839858069105244336717317024030434669284309490182039580140670595618794545626095518092863553807153325341012851823414474915189326084024562193169381814322473182008281629929904244858409457451838435341411910399475199716202077329172686085645151347790

/-- Base-`8` packed BFS last-generator indices from `(0, 0)` in `cayley342Digraph`. -/
private def predPack342 : ℕ :=
  458100361973662938239769622346496651935058611016240019003497036703047313097995187123399158388423899236157318072145032258104611030283218011555444058847548315607957621890374907043808990585586336586090391630626023618850432913038854440572293472446446640751737153695522399768318909789372531123354450823845451254570

private def dist342Nat (k : ℕ) : ℕ := (distPack342 / (8 ^ k)) % 8
private def pred342Nat (k : ℕ) : ℕ := (predPack342 / (8 ^ k)) % 8

private def checkLipschitz342 : Bool :=
  (dist342Nat 0 == 6) &&
  ((List.range 7).all fun a => dist342Nat (gen342Nat a) == 1) &&
  ((List.range 341).all fun j =>
    let k := j + 1
    let dk := dist342Nat k
    (List.range 7).all fun a => dist342Nat (mul342Nat k (gen342Nat a)) <= dk + 1)

private def checkPred342 : Bool :=
  (List.range 341).all fun j =>
    let k := j + 1
    let a := pred342Nat k
    let dk := dist342Nat k
    let prev := mul342Nat k (inv342Nat (gen342Nat a))
    (a < 7) && (if dk == 1 then prev == 0 else (1 <= dk) && (dist342Nat prev < dk))

private def checkCommon2_342 : Bool :=
  (List.range 7).all fun a =>
    (List.range 7).all fun b =>
      if a == b then true else
        let x := mul342Nat (gen342Nat a) (inv342Nat (gen342Nat b))
        let cnt := ((List.range 7).map fun a' =>
          ((List.range 7).filter fun b' =>
            !(a' == b') && (mul342Nat (gen342Nat a') (inv342Nat (gen342Nat b')) == x)).length).sum
        cnt <= 2

private theorem checkLipschitz342_true : checkLipschitz342 = true := by decide +kernel
private theorem checkPred342_true : checkPred342 = true := by decide +kernel
private theorem checkCommon2_342_true : checkCommon2_342 = true := by decide +kernel

private lemma cayley342_girth_ge_six :
    ∀ c : List G342, IsDirCycle cayley342Digraph c → 6 ≤ c.length := by
  have hcheck := checkLipschitz342_true
  simp only [checkLipschitz342, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨⟨hdist0, hgen1⟩, hlip⟩
  have hwalk_lb : ∀ (k : ℕ) (h : G342), 1 ≤ k →
      ReachIn cayley342Digraph k (0, 0) h → dist342Nat (encode342 h) ≤ k := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro h _ hreach
      cases k with
      | zero =>
        obtain ⟨a, ha⟩ := (hasDirWalk_one_iff cayley342Digraph (0, 0) h).mp hreach
        rw [one_mul342] at ha
        rw [← ha, encode342_gen a, hgen1 a.1 a.2]
      | succ k' =>
        obtain ⟨g, h0g, hgh⟩ := (hasDirWalk_succ_iff_snoc cayley342Digraph (0, 0) h (k' + 1)).mp hreach
        obtain ⟨a, ha⟩ := hgh
        have hdg : dist342Nat (encode342 g) ≤ k' + 1 := ih g (by omega) h0g
        by_cases hg0 : g = (0, 0)
        · subst hg0
          rw [← ha, one_mul342, encode342_gen a, hgen1 a.1 a.2]; omega
        · have he_pos : 1 ≤ encode342 g := Nat.pos_of_ne_zero fun h0 => hg0 ((encode342_eq_zero_iff g).mp h0)
          have he_lt : encode342 g < 342 := encode342_lt g
          have hstep := hlip (encode342 g - 1) (by omega) a.1 a.2
          have hsub : encode342 g - 1 + 1 = encode342 g := by omega
          rw [hsub, ← encode342_gen a, ← encode342_mul, ha] at hstep
          omega
  intro c hc
  obtain ⟨hne, _, hw, hcl⟩ := hc
  let x₀ : G342 := c.head hne
  -- Translate the closed walk by `inv342 x₀` to a closed walk of length `c.length` at `(0, 0)`.
  have hreach_x₀ : ReachIn cayley342Digraph c.length x₀ x₀ := by
    have hpath : ∀ (l : List G342) (hl : l ≠ []), IsDirWalk cayley342Digraph l →
        ReachIn cayley342Digraph (l.length - 1) (l.head hl) (l.getLast hl) := by
      intro l
      induction l with
      | nil => intro hl; exact (hl rfl).elim
      | cons u t ih =>
        intro _ hwl
        cases t with
        | nil => exact rfl
        | cons v r =>
          have htr := ih (List.cons_ne_nil v r) hwl.2
          have hlen : (u :: v :: r).length - 1 = ((v :: r).length - 1) + 1 := by simp
          rw [hlen, List.head_cons, List.getLast_cons (List.cons_ne_nil v r)]
          exact ⟨v, hwl.1, htr⟩
    have hp := hpath c hne hw
    have hpos : 1 ≤ c.length := by cases c with | nil => exact (hne rfl).elim | cons _ _ => simp
    have hsnoc := hasDirWalk_snoc cayley342Digraph hp hcl
    rwa [show c.length - 1 + 1 = c.length by omega] at hsnoc
  have hreach_0 : ReachIn cayley342Digraph c.length (0, 0) (0, 0) := by
    have hmap := hasDirWalk_map cayley342Digraph (H := cayley342Digraph) (mul342 (inv342 x₀))
      (fun u v huv => (cayley342_adj_left_mul (inv342 x₀) u v).mpr huv) hreach_x₀
    rwa [mul342_inv_left] at hmap
  have hpos : 1 ≤ c.length := by cases c with | nil => exact (hne rfl).elim | cons _ _ => simp
  have hlb := hwalk_lb c.length (0, 0) hpos hreach_0
  change dist342Nat 0 ≤ c.length at hlb
  omega

private lemma cayley342_isStronglyConnected : cayley342Digraph.IsStronglyConnected := by
  have hcheck := checkPred342_true
  simp only [checkPred342, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hcheck
  have hreach_from_0 : ∀ g : G342, cayley342Digraph.Reaches (0, 0) g := by
    intro g
    induction hd : dist342Nat (encode342 g) using Nat.strong_induction_on generalizing g with
    | h d ih =>
      by_cases hg0 : g = (0, 0)
      · subst hg0; exact Relation.ReflTransGen.refl
      · have he_pos : 1 ≤ encode342 g := Nat.pos_of_ne_zero fun h0 => hg0 ((encode342_eq_zero_iff g).mp h0)
        have he_lt : encode342 g < 342 := encode342_lt g
        have hstep := hcheck (encode342 g - 1) (by omega)
        have hsub : encode342 g - 1 + 1 = encode342 g := by omega
        rw [hsub] at hstep
        obtain ⟨ha7, hcond⟩ := hstep
        let a : Fin 7 := ⟨pred342Nat (encode342 g), ha7⟩
        let prev : G342 := mul342 g (inv342 (gen342 a))
        have hprev_enc : encode342 prev = mul342Nat (encode342 g) (inv342Nat (gen342Nat a.1)) := by
          dsimp only [prev]; rw [encode342_mul, encode342_inv, encode342_gen]
        have hprev_adj : cayley342Digraph.adj prev g :=
          ⟨a, by dsimp only [prev]; rw [mul342_assoc, mul342_inv_left, mul342_one]⟩
        by_cases hd1 : dist342Nat (encode342 g) = 1
        · simp only [hd1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcond
          rw [← hprev_enc] at hcond
          have hprev0 : prev = (0, 0) := (encode342_eq_zero_iff prev).mp hcond
          rw [hprev0] at hprev_adj
          exact Relation.ReflTransGen.single hprev_adj
        · have hbeq_f : (dist342Nat (encode342 g) == 1) = false := beq_false_of_ne hd1
          simp only [hbeq_f, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            decide_eq_true_eq] at hcond
          rw [← hprev_enc] at hcond
          have hlt : dist342Nat (encode342 prev) < d := hd ▸ hcond.2
          exact (ih (dist342Nat (encode342 prev)) hlt prev rfl).tail hprev_adj
  intro u v
  have h0 := hreach_from_0 (mul342 (inv342 u) v)
  have hlift : ∀ {x y : G342}, cayley342Digraph.Reaches x y →
      cayley342Digraph.Reaches (mul342 u x) (mul342 u y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact ih.tail ((cayley342_adj_left_mul u _ _).mpr hadj)
  have hres := hlift h0
  rwa [mul342_one, ← mul342_assoc, mul342_inv_right, one_mul342] at hres

private lemma cayley342_common_targets_le_two :
    ∀ g h : G342, g ≠ h → (outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h).card ≤ 2 := by
  have hcheck := checkCommon2_342_true
  simp only [checkCommon2_342, List.all_eq_true, List.mem_range] at hcheck
  intro g h hgh
  let x : G342 := mul342 (inv342 g) h
  have hx_ne : x ≠ (0, 0) := by
    intro hx0
    apply hgh
    have := congrArg (mul342 g) hx0
    rw [mul342_one, ← mul342_assoc, mul342_inv_right, one_mul342] at this
    exact this.symm
  -- Map each common target `y = g * s_a = h * s_b` to `(a, b)` satisfying `s_a * s_b⁻¹ = x`.
  let Pairs : Finset (Fin 7 × Fin 7) :=
    Finset.univ.filter fun p => p.1 ≠ p.2 ∧ mul342 (gen342 p.1) (inv342 (gen342 p.2)) = x
  have hle_pairs : (outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h).card ≤ Pairs.card := by
    have hex_ab : ∀ y ∈ outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h,
        ∃ p : Fin 7 × Fin 7, p ∈ Pairs ∧ mul342 g (gen342 p.1) = y := by
      intro y hy
      obtain ⟨hyg, hyh⟩ := Finset.mem_inter.mp hy
      obtain ⟨a, ha⟩ := mem_outNeighbors_iff.mp hyg
      obtain ⟨b, hb⟩ := mem_outNeighbors_iff.mp hyh
      have hmul : mul342 (gen342 a) (inv342 (gen342 b)) = x := by
        dsimp only [x]
        have h1 : mul342 g (gen342 a) = mul342 h (gen342 b) := ha.trans hb.symm
        have h2 := congrArg (fun z => mul342 (inv342 g) z) h1
        rw [← mul342_assoc, mul342_inv_left, one_mul342, ← mul342_assoc] at h2
        have h3 := congrArg (fun z => mul342 z (inv342 (gen342 b))) h2
        rwa [mul342_assoc, mul342_inv_right, mul342_one] at h3
      have hab : a ≠ b := by
        rintro rfl
        rw [mul342_inv_right] at hmul
        exact hx_ne hmul.symm
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hmul⟩, ha⟩
    let pick : G342 → Fin 7 × Fin 7 := fun y =>
      if hy : y ∈ outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h
      then Classical.choose (hex_ab y hy) else (0, 0)
    have hcard_img : ((outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h).image pick).card =
        (outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h).card := by
      refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq => ?_
      have hy₁' := Finset.mem_coe.mp hy₁
      have hy₂' := Finset.mem_coe.mp hy₂
      have h1 := (Classical.choose_spec (hex_ab y₁ hy₁')).2
      have h2 := (Classical.choose_spec (hex_ab y₂ hy₂')).2
      simp only [pick, hy₁', hy₂', ↓reduceDIte] at heq
      rw [← h1, ← h2, heq]
    rw [← hcard_img]
    refine Finset.card_le_card fun p hp => ?_
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    simp only [pick, hy, ↓reduceDIte]
    exact (Classical.choose_spec (hex_ab y hy)).1
  by_cases hPne : Pairs.Nonempty
  · obtain ⟨⟨a₀, b₀⟩, h0⟩ := hPne
    obtain ⟨hab₀, hmul₀⟩ := (Finset.mem_filter.mp h0).2
    have hc := hcheck a₀.1 a₀.2 b₀.1 b₀.2
    have hne_b : (a₀.1 == b₀.1) = false := beq_false_of_ne (fun h => hab₀ (Fin.ext h))
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    -- Relate `Pairs.card` to the `List.range 7` nested count in `hc`.
    have hcnt_eq : Pairs.card =
        ((List.range 7).map fun a' =>
          ((List.range 7).filter fun b' =>
            !(a' == b') && (mul342Nat (gen342Nat a') (inv342Nat (gen342Nat b')) ==
              mul342Nat (gen342Nat a₀.1) (inv342Nat (gen342Nat b₀.1)))).length).sum := by
      have hx_enc : encode342 x = mul342Nat (gen342Nat a₀.1) (inv342Nat (gen342Nat b₀.1)) := by
        rw [← hmul₀, encode342_mul, encode342_inv, encode342_gen, encode342_gen]
      have hcard_sum : Pairs.card = ∑ a' : Fin 7,
          (Finset.univ.filter fun b' : Fin 7 =>
            a' ≠ b' ∧ mul342 (gen342 a') (inv342 (gen342 b')) = x).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a' _ => ?_
        refine Finset.card_bij (fun p _ => p.2)
          (fun p hp => by
            obtain ⟨hpP, rfl⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpP).2⟩)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext
            ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h)
          (fun b' hb' => ⟨(a', b'), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb').2⟩, rfl⟩, rfl⟩)
      have hfin_sum : ∀ f : ℕ → ℕ, (∑ i : Fin 7, f i.1) = ((List.range 7).map f).sum := by
        intro f; simp [Fin.sum_univ_succ, List.range_succ]
      rw [hcard_sum]
      trans (∑ a' : Fin 7, ((List.range 7).filter fun b' =>
          !(a'.1 == b') && (mul342Nat (gen342Nat a'.1) (inv342Nat (gen342Nat b')) ==
            mul342Nat (gen342Nat a₀.1) (inv342Nat (gen342Nat b₀.1)))).length)
      · refine Finset.sum_congr rfl fun a' _ => ?_
        have hlen_filter : ∀ p : ℕ → Bool, ((List.range 7).filter p).length =
            (Finset.univ.filter fun b' : Fin 7 => p b'.1 = true).card := by
          intro p
          have hnd : ((List.range 7).filter p).Nodup := (List.nodup_range).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          refine (Finset.card_bij (fun (b' : Fin 7) _ => b'.1)
            (fun b' hb' => List.mem_toFinset.mpr (List.mem_filter.mpr
              ⟨List.mem_range.mpr b'.2, (Finset.mem_filter.mp hb').2⟩))
            (fun _ _ _ _ h => Fin.ext h)
            (fun x hx => by
              obtain ⟨hx7, hpx⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
              exact ⟨⟨x, List.mem_range.mp hx7⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx⟩, rfl⟩)).symm
        rw [hlen_filter]
        congr 1; ext b'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true',
          beq_eq_false_iff_ne, beq_iff_eq]
        rw [← hx_enc, ← encode342_gen a', ← encode342_gen b', ← encode342_inv, ← encode342_mul]
        constructor
        · rintro ⟨hne, heq⟩; exact ⟨fun h => hne (Fin.ext h), congrArg encode342 heq⟩
        · rintro ⟨hne, heq⟩
          refine ⟨fun h => hne (congrArg Fin.val h), ?_⟩
          have hl1 := ZMod.val_lt (mul342 (gen342 a') (inv342 (gen342 b'))).1
          have hl2 := ZMod.val_lt (mul342 (gen342 a') (inv342 (gen342 b'))).2
          have hr1 := ZMod.val_lt x.1
          have hr2 := ZMod.val_lt x.2
          dsimp only [encode342] at heq
          exact Prod.ext (ZMod.val_injective 19 (by omega)) (ZMod.val_injective 18 (by omega))
      · exact hfin_sum (fun a' => ((List.range 7).filter fun b' =>
          !(a' == b') && (mul342Nat (gen342Nat a') (inv342Nat (gen342Nat b')) ==
            mul342Nat (gen342Nat a₀.1) (inv342Nat (gen342Nat b₀.1)))).length)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hPne, Finset.card_empty] at hle_pairs
    omega

private lemma cayley342_nineteen_disjoint_six_cycles :
    ∃ C : Fin 19 → List G342,
      (∀ i : Fin 19, IsDirCycle cayley342Digraph (C i) ∧ (C i).length = 6) ∧
      (∀ i j : Fin 19, i ≠ j → ∀ v : G342, v ∈ C i → v ∉ C j) := by
  let cyc0 : List G342 :=
    [inv342 (gen342 0), inv342 (gen342 1), inv342 (gen342 2),
     inv342 (gen342 3), inv342 (gen342 4), inv342 (gen342 5)]
  have hcyc0_nd : cyc0.Nodup := by decide
  have hcyc0_len : cyc0.length = 6 := rfl
  have hcyc0_walk : IsDirWalk cayley342Digraph cyc0 := by
    refine ⟨⟨6, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨5, by decide⟩, trivial⟩
  have hcyc0_cl : cayley342Digraph.adj (cyc0.getLast (by simp [cyc0])) (cyc0.head (by simp [cyc0])) :=
    ⟨1, by decide⟩
  have hcyc0 : IsDirCycle cayley342Digraph cyc0 := ⟨by simp [cyc0], hcyc0_nd, hcyc0_walk, hcyc0_cl⟩
  let C : Fin 19 → List G342 := fun i => cyc0.map (mul342 ((i.1 : ZMod 19), 0))
  refine ⟨C, fun i => ?_, fun i j hij v hvi hvj => ?_⟩
  · have hne : C i ≠ [] := by simp [C, cyc0]
    have hnd : (C i).Nodup := hcyc0_nd.map (fun _ _ h => mul342_left_cancel h)
    have hw : IsDirWalk cayley342Digraph (C i) := by
      have hgo : ∀ l : List G342, IsDirWalk cayley342Digraph l →
          IsDirWalk cayley342Digraph (l.map (mul342 ((i.1 : ZMod 19), 0))) := by
        intro l
        induction l with
        | nil => intro _; trivial
        | cons a t ih =>
          cases t with
          | nil => intro _; trivial
          | cons b r =>
            intro hwl
            exact ⟨(cayley342_adj_left_mul _ a b).mpr hwl.1, ih hwl.2⟩
      exact hgo cyc0 hcyc0_walk
    have hcl : cayley342Digraph.adj ((C i).getLast hne) ((C i).head hne) := by
      dsimp only [C]
      rw [List.getLast_map hne, List.head_map]
      exact (cayley342_adj_left_mul _ _ _).mpr hcyc0_cl
    exact ⟨⟨hne, hnd, hw, hcl⟩, by simp [C, hcyc0_len]⟩
  · rcases List.mem_map.mp hvi with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hvj with ⟨b, hb, hab⟩
    have h2 : a.2 = b.2 := by
      have := congrArg Prod.snd hab
      simp only [mul342, zero_add] at this
      exact this.symm
    have hab_eq : a = b := by
      simp only [cyc0, List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert h2; decide)
    subst hab_eq
    have h1 : (i.1 : ZMod 19) = (j.1 : ZMod 19) := by
      have := congrArg Prod.fst hab
      simp only [mul342, ZMod.val_zero, pow11Mod19_zero, one_mul] at this
      exact add_right_cancel this.symm
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hval
    exact hij (Fin.ext hval)

/-- **342-Vertex Nonabelian Girth-6 Local-Arborescence Cayley Model:**
`cayley342Digraph` on `G342 = ZMod 19 × ZMod 18` satisfies:
1. `Fintype.card G342 = 342`;
2. `IsOriented`, `IsArcDominated`, `IsStronglyConnected`, `7`-out-regular, acyclic `O(x)`;
3. Exact girth `6` (`∀ c, IsDirCycle → 6 ≤ c.length`) with `19` pairwise vertex-disjoint `6`-cycles
   (so `HasDisjointDirCycles cayley342Digraph 19`);
4. At most `2` common targets between any two distinct vertices;
5. Every vertex has a `6`-arc spanning arborescence on its out-neighborhood (`selected_tree_of_girth_saturation`). -/
theorem cayley_342_girth6_local_arborescence_model :
    Fintype.card G342 = 342 ∧
    IsOriented cayley342Digraph ∧
    IsArcDominated cayley342Digraph ∧
    cayley342Digraph.IsStronglyConnected ∧
    (∀ v : G342, outDeg cayley342Digraph v = 7) ∧
    (∀ x : G342, AcyclicOn cayley342Digraph (outNeighbors cayley342Digraph x)) ∧
    (∀ c : List G342, IsDirCycle cayley342Digraph c → 6 ≤ c.length) ∧
    (∀ g h : G342, g ≠ h →
      (outNeighbors cayley342Digraph g ∩ outNeighbors cayley342Digraph h).card ≤ 2) ∧
    HasDisjointDirCycles cayley342Digraph 19 ∧
    ∃ (f : G342 → G342) (C : G342 → List G342),
      (∀ y : G342, IsInducedDirCycle cayley342Digraph (C y) ∧ (C y).length = 6 ∧
        ∀ u ∈ C y, cayley342Digraph.adj u y) ∧
      (∀ z : G342, ∃ hfz : f z ∈ outNeighbors cayley342Digraph z,
        let Tz := selectedOutSubdigraph cayley342Digraph f z
        IsRootedArborescence Tz ⟨f z, hfz⟩ ∧ (arcFinset Tz).card = 6) := by
  have hcard : Fintype.card G342 = 342 := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  obtain ⟨C19, hC19, hC19_disj⟩ := cayley342_nineteen_disjoint_six_cycles
  obtain ⟨f, C, hC, _, _, _, _, _, harb⟩ :=
    selected_tree_of_girth_saturation (D := cayley342Digraph) (g := 6) (by omega)
      cayley342_isOriented cayley342_isArcDominated cayley342_girth_ge_six
      cayley342_outDeg cayley342_outNeighbors_acyclic
  exact ⟨hcard, cayley342_isOriented, cayley342_isArcDominated, cayley342_isStronglyConnected,
    cayley342_outDeg, cayley342_outNeighbors_acyclic, cayley342_girth_ge_six,
    cayley342_common_targets_le_two, ⟨C19, fun i => (hC19 i).1, hC19_disj⟩, f, C, hC, harb⟩

end Cayley342Model

end DATG.Core.SelectedCycleRotation

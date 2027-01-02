/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic

/-!
# Exact `I₃ = 0` Circulant Rigidity, `H¹(C₃(G)) = ℚ`, Weighted `SNC₃`/`CH(3)`, and Sharpness

Self-contained pure-Mathlib formalization of the `I₃ = 0` Rigidity Super-Theorem (Theorem C1-A)
and its exact corollaries and diameter-4 sharpness witnesses:

1. **Section 1 — Oriented Graphs, `C₃`-Freeness, `I₃ = 0`, `C₄`-Coverage, and Diameter `≤ 3`:**
   - `OrientedGraph`, `OrientedGraph.reverse`, `OrientedIso`, `NonEdge`, `IsC3Free`, `IsI3Zero`,
     `IsC4Covered`, `IsSaturated`, `HasDiamLeThree`, `IsLocalTournament`, `StronglyConnected`.
   - `helper_c4_diagonals`, `helper_i3_trichotomy`, `isC4Covered_of_diamLeThree`,
     `hasEdge_of_diamLeThree_nontrivial`.

2. **Section 2 — Lemma A (Purely Local 4-`C₄` Local-Tournament Theorem):**
   - Zero `Fintype`, zero induction, zero saturation:
     `outNbhd_isTournament`, `inNbhd_isTournament`,
     `isLocalTournament_of_c3Free_i3Zero_c4Covered`.

3. **Section 3 — Strong Connectivity & Self-Contained Roundness (Finite `G`):**
   - `stronglyConnected_of_c4Covered_i3Zero`.
   - Unique source/sink in finite nonempty `C₃`-free tournaments
     (`existsUnique_source_of_c3Free_tournament`, `existsUnique_sink_of_c3Free_tournament`).
   - Single-orbit Hamilton cycle via `WellFounded.not_lt_min` (`succ_single_orbit`).
   - Contiguous cyclic out-intervals and monotone periodic lift (`RoundLift`,
     `exists_roundLift_of_c3Free_localTournament`).

4. **Section 4 — Exact Circulant Rigidity Super-Theorem (Theorem C1-A):**
   - `circulantGraph r : OrientedGraph (ZMod (3 * r + 1))`.
   - `lift_iter3_le_of_c3Free`, `lift_iter3_ge_of_c4Covered`, `lift_eq_add_const`.
   - `i3Zero_c4Covered_iso_circulant`: every finite `C₃`-free, `I₃ = 0`, `C₄`-covered oriented
     graph with an arc is isomorphic to `circulantGraph r` (`n = 3r + 1`, `r ≥ 1`).
   - `i3Zero_diamLeThree_iso_circulant`: same for every finite nontrivial `C₃`-free, `I₃ = 0`
     oriented graph with `diam ≤ 3` (no saturation required!).
   - `circulant_isSaturated_and_diamLeThree`: every `circulantGraph r` (`r ≥ 1`) is `C₃`-free,
     `I₃ = 0`, saturated, `r`-regular, and has `diam ≤ 3`.

5. **Section 5 — Corollaries & Exact Diameter-4 Sharpness Witnesses:**
   - Rational triangle cohomology `Cocycle`, `Coboundary`, `H1`:
     `circulant_h1_finrank_eq_one`, `i3Zero_c4Covered_h1_finrank_eq_one`.
   - Exact column-sum zero identity (`circulant_m3_sum_eq_zero`) and unconditional Weighted `SNC₃`
     and Weighted `CH(3)` (`i3Zero_c4Covered_weighted_snc3_and_ch3`).
   - External-twin diameter lower bound (`diam_ge_four_of_extTwins`): no nontrivial blowup has
     `diam ≤ 3`.
   - Certified diameter-4 sharpness witnesses:
     - `sharp_n7_diam4_counterexample` (`S2_n7_diam4_h1_1` on `Fin 7`): twin-free, strongly
       connected, saturated, `C₃`-free, `I₃ = 0`, `diam = 4`, not a local tournament.
     - `sharp_n9_diam4_h1_zero` (`S4_n9_diam4_h1_0` on `Fin 9`): twin-free, strongly connected,
       saturated, `C₃`-free, `I₃ = 0`, `diam = 4`, not a local tournament, AND
       `Module.finrank ℚ (H1 sharpN9Graph) = 0`.
-/

open scoped BigOperators

namespace I3ZeroRigidity

/-! ## Section 1: Oriented Graphs, `C₃`-Freeness, `I₃ = 0`, `C₄`-Coverage, and Diameter `≤ 3` -/

/-- An oriented graph on a vertex type `V`: an irreflexive, asymmetric binary relation. -/
@[ext]
structure OrientedGraph (V : Type*) where
  /-- Directed adjacency relation `x → y`. -/
  adj : V → V → Prop
  /-- Irreflexivity: no vertex has a self-loop. -/
  irrefl : ∀ x : V, ¬ adj x x
  /-- Asymmetry: no pair of vertices has arcs in both directions. -/
  asymm : ∀ x y : V, adj x y → ¬ adj y x

/-- An isomorphism of oriented graphs. -/
structure OrientedIso {V W : Type*} (G : OrientedGraph V) (H : OrientedGraph W) where
  /-- Underlying bijection between vertex sets. -/
  toEquiv : V ≃ W
  /-- Adjacency is preserved in both directions. -/
  map_rel_iff' : ∀ {x y : V}, H.adj (toEquiv x) (toEquiv y) ↔ G.adj x y

section BasicDefs

variable {V W : Type*}

/-- Reversing all arcs of an oriented graph yields an oriented graph. -/
def OrientedGraph.reverse (G : OrientedGraph V) : OrientedGraph V where
  adj x y := G.adj y x
  irrefl x := G.irrefl x
  asymm x y h := G.asymm y x h

/-- Symmetry of oriented graph isomorphisms. -/
def OrientedIso.symm {G : OrientedGraph V} {H : OrientedGraph W} (e : OrientedIso G H) :
    OrientedIso H G where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {x y} := by
    have h := e.map_rel_iff' (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Non-adjacency between distinct vertices (`x ~_F y`). -/
def NonEdge (G : OrientedGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.adj x y ∧ ¬ G.adj y x

/-- `G` has no directed 3-cycles (`x → y → z → x`). -/
def IsC3Free (G : OrientedGraph V) : Prop :=
  ∀ x y z : V, G.adj x y → G.adj y z → ¬ G.adj z x

/-- `G` has independence number at most 2 (no pairwise non-adjacent triple `x, y, z`). -/
def IsI3Zero (G : OrientedGraph V) : Prop :=
  ∀ x y z : V, NonEdge G x y → NonEdge G y z → ¬ NonEdge G x z

/-- Every arc `x → y` of `G` lies in a directed 4-cycle `x → y → p → q → x`. -/
def IsC4Covered (G : OrientedGraph V) : Prop :=
  ∀ x y : V, G.adj x y → ∃ p q : V, G.adj y p ∧ G.adj p q ∧ G.adj q x

/-- `G` is saturated: every non-edge `x ~_F y` has a directed 2-path `x → z → y`. -/
def IsSaturated (G : OrientedGraph V) : Prop :=
  ∀ x y : V, NonEdge G x y → ∃ z : V, G.adj x z ∧ G.adj z y

/-- Directed diameter at most 3: every ordered pair `x ≠ y` has a directed walk of length
in `{1, 2, 3}` from `x` to `y`. -/
def HasDiamLeThree (G : OrientedGraph V) : Prop :=
  ∀ x y : V, x ≠ y →
    G.adj x y ∨
    (∃ w : V, G.adj x w ∧ G.adj w y) ∨
    (∃ p q : V, G.adj x p ∧ G.adj p q ∧ G.adj q y)

/-- Reachability in at most 2 directed steps. -/
def HasWalkLeTwo (G : OrientedGraph V) (x y : V) : Prop :=
  x = y ∨ G.adj x y ∨ ∃ w : V, G.adj x w ∧ G.adj w y

/-- Directed diameter at most 4: every ordered pair of vertices is joined by a directed walk
of length at most 4 (factored as two walks of length at most 2). -/
def HasDiamLeFour (G : OrientedGraph V) : Prop :=
  ∀ x y : V, ∃ m : V, HasWalkLeTwo G x m ∧ HasWalkLeTwo G m y

/-- Local tournament property: every out-neighborhood and every in-neighborhood is a tournament. -/
def IsLocalTournament (G : OrientedGraph V) : Prop :=
  (∀ u a b : V, G.adj u a → G.adj u b → a ≠ b → G.adj a b ∨ G.adj b a) ∧
  (∀ u a b : V, G.adj a u → G.adj b u → a ≠ b → G.adj a b ∨ G.adj b a)

/-- Strong connectivity: every ordered pair of vertices is joined by a directed walk. -/
def StronglyConnected (G : OrientedGraph V) : Prop :=
  ∀ x y : V, Relation.ReflTransGen G.adj x y

/-- Twin-freeness: no two distinct vertices have identical external out- and in-neighborhoods. -/
def IsTwinFree (G : OrientedGraph V) : Prop :=
  ∀ u v : V, u ≠ v → ∃ w : V, w ≠ u ∧ w ≠ v ∧
    (¬ (G.adj u w ↔ G.adj v w) ∨ ¬ (G.adj w u ↔ G.adj w v))

private lemma NonEdge.symm {G : OrientedGraph V} {x y : V} (h : NonEdge G x y) :
    NonEdge G y x :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

private lemma nonEdge_reverse_iff {G : OrientedGraph V} {x y : V} :
    NonEdge G.reverse x y ↔ NonEdge G x y := by
  simp only [NonEdge, OrientedGraph.reverse]
  tauto

private lemma isC3Free_reverse {G : OrientedGraph V} (h : IsC3Free G) :
    IsC3Free G.reverse := by
  intro x y z hxy hyz hzx
  exact h z y x hyz hxy hzx

private lemma isI3Zero_reverse {G : OrientedGraph V} (h : IsI3Zero G) :
    IsI3Zero G.reverse := by
  intro x y z hxy hyz hxz
  exact h x y z (nonEdge_reverse_iff.mp hxy) (nonEdge_reverse_iff.mp hyz)
    (nonEdge_reverse_iff.mp hxz)

private lemma isC4Covered_reverse {G : OrientedGraph V} (h : IsC4Covered G) :
    IsC4Covered G.reverse := by
  intro x y hxy
  rcases h y x hxy with ⟨p, q, hxp, hpq, hqy⟩
  exact ⟨q, p, hqy, hpq, hxp⟩

/-- **Helper 0 (`C₄` Diagonals):** In any `C₃`-free oriented graph, both diagonals of a directed
4-cycle `x → y → z → w → x` are non-edges (`x ~_F z` and `y ~_F w`). -/
theorem helper_c4_diagonals {G : OrientedGraph V} (hC3 : IsC3Free G)
    {x y z w : V} (hxy : G.adj x y) (hyz : G.adj y z) (hzw : G.adj z w) (hwx : G.adj w x) :
    NonEdge G x z ∧ NonEdge G y w := by
  have hdiag : ∀ {a b c d : V}, G.adj a b → G.adj b c → G.adj c d → G.adj d a →
      NonEdge G a c := by
    intro a b c d hab hbc hcd hda
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact G.asymm a b hab hbc
    · intro hac
      exact hC3 a c d hac hcd hda
    · intro hca
      exact hC3 a b c hab hbc hca
  exact ⟨hdiag hxy hyz hzw hwx, hdiag hyz hzw hwx hxy⟩

/-- **Helper 1 (`I₃ = 0` Trichotomy):** If `x ~_F y`, `y ~_F z`, and `x ≠ z` in an `I₃ = 0`
oriented graph, then `x` and `z` must be adjacent (`x → z` or `z → x`). -/
theorem helper_i3_trichotomy {G : OrientedGraph V} (hI3 : IsI3Zero G)
    {x y z : V} (hxy : NonEdge G x y) (hyz : NonEdge G y z) (hxz : x ≠ z) :
    G.adj x z ∨ G.adj z x := by
  by_contra h
  push Not at h
  exact hI3 x y z hxy hyz ⟨hxz, h.1, h.2⟩

/-- Diameter `≤ 3` in a `C₃`-free oriented graph automatically implies `C₄`-coverage. -/
theorem isC4Covered_of_diamLeThree {G : OrientedGraph V}
    (hC3 : IsC3Free G) (hDiam : HasDiamLeThree G) : IsC4Covered G := by
  intro x y hxy
  have hyx : y ≠ x := by
    rintro rfl
    exact G.irrefl y hxy
  rcases hDiam y x hyx with h1 | ⟨w, hyw, hwx⟩ | ⟨p, q, hyp, hpq, hqx⟩
  · exact absurd h1 (G.asymm x y hxy)
  · exact absurd hwx (hC3 x y w hxy hyw)
  · exact ⟨p, q, hyp, hpq, hqx⟩

/-- Any nontrivial oriented graph of diameter `≤ 3` has at least one directed arc. -/
theorem hasEdge_of_diamLeThree_nontrivial [Nontrivial V] {G : OrientedGraph V}
    (hDiam : HasDiamLeThree G) : ∃ u v : V, G.adj u v := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  rcases hDiam x y hxy with h1 | ⟨w, hxw, _⟩ | ⟨p, _, hxp, _, _⟩
  · exact ⟨x, y, h1⟩
  · exact ⟨x, w, hxw⟩
  · exact ⟨x, p, hxp⟩

end BasicDefs

/-! ## Section 2: Lemma A (Purely Local 4-`C₄` Local-Tournament Theorem) -/

section LemmaA

variable {V : Type*}

private lemma outNbhd_isTournament_aux {G : OrientedGraph V}
    (hC3 : IsC3Free G) (hI3 : IsI3Zero G) (hC4 : IsC4Covered G)
    {u a b p1 q1 p2 q2 : V}
    (hub : G.adj u b)
    (hap1 : G.adj a p1) (hp1q1 : G.adj p1 q1)
    (hbp2 : G.adj b p2) (hp2q2 : G.adj p2 q2) (hq2u : G.adj q2 u)
    (hup1 : NonEdge G u p1) (hup2 : NonEdge G u p2) (hbq2 : NonEdge G b q2)
    (hq1b : G.adj q1 b) (hq2a : G.adj q2 a) (hp1p2 : G.adj p1 p2) :
    False := by
  -- Step 4: Forced `p1 ~_F q2` and `p1 → b`.
  have hp1q2 : NonEdge G p1 q2 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hup1.2.2 hq2u
    · intro h
      exact hC3 q2 a p1 hq2a hap1 h
    · intro h
      exact hC3 p1 p2 q2 hp1p2 hp2q2 h
  have hp1b : G.adj p1 b := by
    have hne : p1 ≠ b := by
      rintro rfl
      exact hup1.2.1 hub
    rcases helper_i3_trichotomy hI3 hp1q2 hbq2.symm hne with h | h
    · exact h
    · exact absurd h (hC3 p1 q1 b hp1q1 hq1b)
  -- Step 5: Third `C₄` on `p1 → b`, forcing `u → r`.
  rcases hC4 p1 b hp1b with ⟨r, s, hbr, hrs, hsp1⟩
  have ⟨hp1r, hbs⟩ := helper_c4_diagonals hC3 hp1b hbr hrs hsp1
  have hur : G.adj u r := by
    have hne : u ≠ r := by
      rintro rfl
      exact G.asymm u b hub hbr
    rcases helper_i3_trichotomy hI3 hup1 hp1r hne with h | h
    · exact h
    · exact absurd h (hC3 u b r hub hbr)
  -- Step 6: Forced `q2 → s`.
  have hq2s : G.adj q2 s := by
    have hne : s ≠ q2 := by
      rintro rfl
      exact hp1q2.2.2 hsp1
    rcases helper_i3_trichotomy hI3 hbs.symm hbq2 hne with hsq2 | h
    · have hrq2 : NonEdge G r q2 := by
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl
          exact G.asymm u r hur hq2u
        · intro h
          exact hC3 q2 u r hq2u hur h
        · intro h
          exact hC3 r s q2 hrs hsq2 h
      exact absurd hp1q2 (hI3 p1 r q2 hp1r hrq2)
    · exact h
  -- Step 7: Forced `p2 ~_F s`, `u → s`, `q2 → r`, `¬ (r → p2)`.
  have hp2s : NonEdge G p2 s := by
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact G.asymm p2 p1 hsp1 hp1p2
    · intro h
      exact hC3 s p1 p2 hsp1 hp1p2 h
    · intro h
      exact hC3 p2 q2 s hp2q2 hq2s h
  have hus : G.adj u s := by
    have hne : u ≠ s := by
      rintro rfl
      exact hbs.2.2 hub
    rcases helper_i3_trichotomy hI3 hup2 hp2s hne with h | h
    · exact h
    · exact absurd h (hC3 u r s hur hrs)
  have hq2r : G.adj q2 r := by
    have hne : q2 ≠ r := by
      rintro rfl
      exact G.asymm u q2 hur hq2u
    rcases helper_i3_trichotomy hI3 hp1q2.symm hp1r hne with h | h
    · exact h
    · exact absurd h (hC3 q2 u r hq2u hur)
  have hnrp2 : ¬ G.adj r p2 := hC3 p2 q2 r hp2q2 hq2r
  -- Step 8: Fourth `C₄` on `u → r`, splitting on `p3 → p2` vs `p2 → p3`.
  rcases hC4 u r hur with ⟨p3, q3, hrp3, hp3q3, hq3u⟩
  have ⟨hup3, hrq3⟩ := helper_c4_diagonals hC3 hur hrp3 hp3q3 hq3u
  have hp3_ne_p1 : p3 ≠ p1 := by
    rintro rfl
    exact hp1r.2.2 hrp3
  have hp3_ne_p2 : p3 ≠ p2 := by
    rintro rfl
    exact hnrp2 hrp3
  rcases helper_i3_trichotomy hI3 hup3.symm hup2 hp3_ne_p2 with hp3p2 | hp2p3
  · -- Branch 1: `p3 → p2`.
    have hp3q2 : NonEdge G p3 q2 := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact hup3.2.2 hq2u
      · intro h
        exact hC3 q2 r p3 hq2r hrp3 h
      · intro h
        exact hC3 p3 p2 q2 hp3p2 hp2q2 h
    have hbp3 : G.adj b p3 := by
      have hne : p3 ≠ b := by
        rintro rfl
        exact hup3.2.1 hub
      rcases helper_i3_trichotomy hI3 hp3q2 hbq2.symm hne with h | h
      · exact absurd h (hC3 b r p3 hbr hrp3)
      · exact h
    have hp1p3 : G.adj p1 p3 := by
      rcases helper_i3_trichotomy hI3 hup1.symm hup3 hp3_ne_p1.symm with h | h
      · exact h
      · exact absurd h (hC3 p1 b p3 hp1b hbp3)
    have hbq3 : NonEdge G b q3 := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact G.asymm u b hub hq3u
      · intro h
        exact hC3 q3 u b hq3u hub h
      · intro h
        exact hC3 b p3 q3 hbp3 hp3q3 h
    have hq3s : G.adj q3 s := by
      have hne : s ≠ q3 := by
        rintro rfl
        exact G.asymm u s hus hq3u
      rcases helper_i3_trichotomy hI3 hbs.symm hbq3 hne with h | h
      · exact absurd h (hC3 q3 u s hq3u hus)
      · exact h
    have hp1_ne_q3 : p1 ≠ q3 := by
      rintro rfl
      exact hup1.2.2 hq3u
    rcases helper_i3_trichotomy hI3 hp1r hrq3 hp1_ne_q3 with h | h
    · exact hC3 q3 s p1 hq3s hsp1 h
    · exact hC3 p1 p3 q3 hp1p3 hp3q3 h
  · -- Branch 2: `p2 → p3`.
    have hp1p3 : G.adj p1 p3 := by
      rcases helper_i3_trichotomy hI3 hup1.symm hup3 hp3_ne_p1.symm with h | h
      · exact h
      · exact absurd h (hC3 p1 p2 p3 hp1p2 hp2p3)
    have hp1q3 : G.adj p1 q3 := by
      have hne : p1 ≠ q3 := by
        rintro rfl
        exact hup1.2.2 hq3u
      rcases helper_i3_trichotomy hI3 hp1r hrq3 hne with h | h
      · exact h
      · exact absurd h (hC3 p1 p3 q3 hp1p3 hp3q3)
    have hsq3 : NonEdge G s q3 := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact G.asymm u s hus hq3u
      · intro h
        exact hC3 q3 u s hq3u hus h
      · intro h
        exact hC3 s p1 q3 hsp1 hp1q3 h
    have hq3b : G.adj q3 b := by
      have hne : b ≠ q3 := by
        rintro rfl
        exact G.asymm u b hub hq3u
      rcases helper_i3_trichotomy hI3 hbs hsq3 hne with h | h
      · exact absurd h (hC3 q3 u b hq3u hub)
      · exact h
    have hp2q3 : NonEdge G p2 q3 := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact hup2.2.2 hq3u
      · intro h
        exact hC3 q3 b p2 hq3b hbp2 h
      · intro h
        exact hC3 p2 p3 q3 hp2p3 hp3q3 h
    exact hI3 p2 s q3 hp2s hsq3 hp2q3

/-- **Lemma A (Out-Neighborhoods):** Every out-neighborhood of a `C₃`-free, `I₃ = 0`,
`C₄`-covered oriented graph is a tournament. Purely local (no finiteness or saturation). -/
theorem outNbhd_isTournament {G : OrientedGraph V}
    (hC3 : IsC3Free G) (hI3 : IsI3Zero G) (hC4 : IsC4Covered G)
    (u a b : V) (hua : G.adj u a) (hub : G.adj u b) (hab_ne : a ≠ b) :
    G.adj a b ∨ G.adj b a := by
  by_contra hnot
  push Not at hnot
  have hab : NonEdge G a b := ⟨hab_ne, hnot.1, hnot.2⟩
  -- Step 1: First two `C₄`'s on `u → a` and `u → b`.
  rcases hC4 u a hua with ⟨p1, q1, hap1, hp1q1, hq1u⟩
  have ⟨hup1, haq1⟩ := helper_c4_diagonals hC3 hua hap1 hp1q1 hq1u
  rcases hC4 u b hub with ⟨p2, q2, hbp2, hp2q2, hq2u⟩
  have ⟨hup2, hbq2⟩ := helper_c4_diagonals hC3 hub hbp2 hp2q2 hq2u
  -- Step 2: Forced cross-arcs `q1 → b` and `q2 → a`.
  have hq1b : G.adj q1 b := by
    have hne : q1 ≠ b := by
      rintro rfl
      exact G.asymm u q1 hub hq1u
    rcases helper_i3_trichotomy hI3 haq1.symm hab hne with h | h
    · exact h
    · exact absurd h (hC3 q1 u b hq1u hub)
  have hq2a : G.adj q2 a := by
    have hne : q2 ≠ a := by
      rintro rfl
      exact G.asymm u q2 hua hq2u
    rcases helper_i3_trichotomy hI3 hbq2.symm hab.symm hne with h | h
    · exact h
    · exact absurd h (hC3 q2 u a hq2u hua)
  -- Step 3: Ordering `p1` and `p2`, then symmetric WLOG dispatch.
  have hp1_ne_p2 : p1 ≠ p2 := by
    rintro rfl
    exact hC3 b p1 q1 hbp2 hp1q1 hq1b
  rcases helper_i3_trichotomy hI3 hup1.symm hup2 hp1_ne_p2 with hp1p2 | hp2p1
  · exact outNbhd_isTournament_aux hC3 hI3 hC4 hub hap1 hp1q1 hbp2 hp2q2 hq2u
      hup1 hup2 hbq2 hq1b hq2a hp1p2
  · exact outNbhd_isTournament_aux hC3 hI3 hC4 hua hbp2 hp2q2 hap1 hp1q1 hq1u
      hup2 hup1 haq1 hq2a hq1b hp2p1

/-- **Lemma A (In-Neighborhoods):** Every in-neighborhood of a `C₃`-free, `I₃ = 0`,
`C₄`-covered oriented graph is a tournament (obtained by reversing all arcs). -/
theorem inNbhd_isTournament {G : OrientedGraph V}
    (hC3 : IsC3Free G) (hI3 : IsI3Zero G) (hC4 : IsC4Covered G)
    (u a b : V) (hau : G.adj a u) (hbu : G.adj b u) (hab_ne : a ≠ b) :
    G.adj a b ∨ G.adj b a :=
  (outNbhd_isTournament (isC3Free_reverse hC3) (isI3Zero_reverse hI3)
    (isC4Covered_reverse hC4) u a b hau hbu hab_ne).symm

/-- **Lemma A (Combined):** Every `C₃`-free, `I₃ = 0`, `C₄`-covered oriented graph is a
local tournament. -/
theorem isLocalTournament_of_c3Free_i3Zero_c4Covered {G : OrientedGraph V}
    (hC3 : IsC3Free G) (hI3 : IsI3Zero G) (hC4 : IsC4Covered G) :
    IsLocalTournament G :=
  ⟨outNbhd_isTournament hC3 hI3 hC4, inNbhd_isTournament hC3 hI3 hC4⟩

end LemmaA

/-! ## Section 3: Strong Connectivity & Self-Contained Roundness -/

section Roundness

variable {V : Type*}

/-- Every `C₃`-free, `I₃ = 0`, `C₄`-covered oriented graph with at least one arc is strongly
connected. -/
theorem stronglyConnected_of_c4Covered_i3Zero {G : OrientedGraph V}
    (hEdge : ∃ u v : V, G.adj u v) (hC3 : IsC3Free G) (hI3 : IsI3Zero G)
    (hC4 : IsC4Covered G) : StronglyConnected G := by
  have hrev : ∀ {a b : V}, G.adj a b → Relation.ReflTransGen G.adj b a := by
    intro a b hab
    rcases hC4 a b hab with ⟨p, q, hbp, hpq, hqa⟩
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hbp) hpq) hqa
  have hboth : ∀ {a b : V}, (G.adj a b ∨ G.adj b a) →
      Relation.ReflTransGen G.adj a b ∧ Relation.ReflTransGen G.adj b a := by
    intro a b h
    rcases h with hab | hba
    · exact ⟨Relation.ReflTransGen.single hab, hrev hab⟩
    · exact ⟨hrev hba, Relation.ReflTransGen.single hba⟩
  rcases hEdge with ⟨u0, v0, huv0⟩
  rcases hC4 u0 v0 huv0 with ⟨p0, q0, hv0p0, hp0q0, hq0u0⟩
  have hu0p0 : NonEdge G u0 p0 := (helper_c4_diagonals hC3 huv0 hv0p0 hp0q0 hq0u0).1
  have hreach_u0p0 : Relation.ReflTransGen G.adj u0 p0 :=
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single huv0) hv0p0
  have hreach_p0u0 : Relation.ReflTransGen G.adj p0 u0 :=
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single hp0q0) hq0u0
  have hto_u0 : ∀ z : V,
      Relation.ReflTransGen G.adj u0 z ∧ Relation.ReflTransGen G.adj z u0 := by
    intro z
    by_cases hzu0 : z = u0
    · subst hzu0
      exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    by_cases hzp0 : z = p0
    · subst hzp0
      exact ⟨hreach_u0p0, hreach_p0u0⟩
    by_cases hadj_u : G.adj u0 z ∨ G.adj z u0
    · exact hboth hadj_u
    · push Not at hadj_u
      have hne_u0z : NonEdge G u0 z := ⟨Ne.symm hzu0, hadj_u.1, hadj_u.2⟩
      have hadj_p : G.adj p0 z ∨ G.adj z p0 :=
        helper_i3_trichotomy hI3 hu0p0.symm hne_u0z (Ne.symm hzp0)
      have ⟨hpz, hzp⟩ := hboth hadj_p
      exact ⟨hreach_u0p0.trans hpz, hzp.trans hreach_p0u0⟩
  intro x y
  exact (hto_u0 x).2.trans (hto_u0 y).1

/-- Any finite nonempty `C₃`-free tournament subset has a unique source. -/
theorem existsUnique_source_of_c3Free_tournament {G : OrientedGraph V}
    (hC3 : IsC3Free G) {S : Finset V} (hS : S.Nonempty)
    (hT : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.adj a b ∨ G.adj b a) :
    ∃! m : V, m ∈ S ∧ ∀ y ∈ S, y ≠ m → G.adj m y := by
  classical
  have hex : ∃ m : V, m ∈ S ∧ ∀ y ∈ S, y ≠ m → G.adj m y := by
    induction S using Finset.induction_on with
    | empty =>
      exact absurd hS Finset.not_nonempty_empty
    | @insert a s has ih =>
      by_cases hs : s.Nonempty
      · have hTs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.adj x y ∨ G.adj y x := fun x hx y hy hne =>
          hT x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne
        obtain ⟨m, hm_mem, hm_src⟩ := ih hs hTs
        have ham_ne : a ≠ m := fun h => has (h ▸ hm_mem)
        rcases hT a (Finset.mem_insert_self a s) m (Finset.mem_insert_of_mem hm_mem) ham_ne with
          ham | hma
        · refine ⟨a, Finset.mem_insert_self a s, fun y hy hya => ?_⟩
          have hy_s : y ∈ s := (Finset.mem_insert.mp hy).resolve_left hya
          by_cases hym : y = m
          · exact hym ▸ ham
          · have hmy : G.adj m y := hm_src y hy_s hym
            rcases hT a (Finset.mem_insert_self a s) y hy hya.symm with hay | hya_adj
            · exact hay
            · exact absurd hya_adj (hC3 a m y ham hmy)
        · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun y hy hym => ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hy_s
          · exact hma
          · exact hm_src y hy_s hym
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        exact ⟨a, Finset.mem_singleton_self a, fun y hy hya =>
          absurd (Finset.mem_singleton.mp hy) hya⟩
  obtain ⟨m, hm_mem, hm_src⟩ := hex
  refine ⟨m, ⟨hm_mem, hm_src⟩, fun m' ⟨hm'_mem, hm'_src⟩ => ?_⟩
  by_contra hne
  exact G.asymm m m' (hm_src m' hm'_mem hne) (hm'_src m hm_mem (Ne.symm hne))

/-- Any finite nonempty `C₃`-free tournament subset has a unique sink. -/
theorem existsUnique_sink_of_c3Free_tournament {G : OrientedGraph V}
    (hC3 : IsC3Free G) {S : Finset V} (hS : S.Nonempty)
    (hT : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.adj a b ∨ G.adj b a) :
    ∃! m : V, m ∈ S ∧ ∀ y ∈ S, y ≠ m → G.adj y m :=
  existsUnique_source_of_c3Free_tournament (isC3Free_reverse hC3) hS (fun a ha b hb hne =>
    (hT a ha b hb hne).symm)

private lemma exists_edge_crossing {R : V → V → Prop} {S : Set V} {a b : V}
    (h : Relation.ReflTransGen R a b) (ha : a ∉ S) (hb : b ∈ S) :
    ∃ z x : V, z ∉ S ∧ x ∈ S ∧ R z x := by
  induction h with
  | refl => exact absurd hb ha
  | @tail y c _ hyc ih =>
    by_cases hy : y ∈ S
    · exact ih hy
    · exact ⟨y, c, hy, hb, hyc⟩

/-- **Single-Orbit Hamilton Cycle (`succ_single_orbit`):**
If `G` is a finite, strongly connected, `C₃`-free local tournament and `succEquiv : Equiv.Perm V`
satisfies `u → succ u` and backward minimality `(M-)` (`w → v ∧ w ≠ pred v → w → pred v`),
then `succEquiv` acts transitively in a single cycle on `V`. Proved via `WellFounded.not_lt_min`
on the strict order `G.adj` inside `N⁺(z)`. -/
theorem succ_single_orbit [Finite V] {G : OrientedGraph V}
    (hSC : StronglyConnected G) (hC3 : IsC3Free G) (hLT : IsLocalTournament G)
    (succEquiv : Equiv.Perm V)
    (hPredAdj : ∀ v : V, G.adj (succEquiv.symm v) v)
    (hMMinus : ∀ w v : V, G.adj w v → w ≠ succEquiv.symm v → G.adj w (succEquiv.symm v))
    (u0 x : V) :
    ∃ k : ℕ, (succEquiv : V → V)^[k] u0 = x := by
  let C : Set V := {y | ∃ k : ℕ, (succEquiv : V → V)^[k] u0 = y}
  -- Obtain a positive period `p` of `u0` under `succEquiv`.
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (succEquiv : V → V)^[k] u0)
  have hper : ∃ p : ℕ, 0 < p ∧ (succEquiv : V → V)^[p] u0 = u0 := by
    have cancel : ∀ {i j : ℕ}, i < j →
        (succEquiv : V → V)^[i] u0 = (succEquiv : V → V)^[j] u0 →
        ∃ p : ℕ, 0 < p ∧ (succEquiv : V → V)^[p] u0 = u0 := by
      intro i j hij heq
      refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
      have hj : (succEquiv : V → V)^[i] ((succEquiv : V → V)^[j - i] u0) =
          (succEquiv : V → V)^[i] u0 := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hij), ← heq]
      exact (succEquiv.injective.iterate i) hj
    rcases lt_or_gt_of_ne hab_ne with h | h
    · exact cancel h hab_eq
    · exact cancel h hab_eq.symm
  obtain ⟨p, hp_pos, hp_eq⟩ := hper
  have hper_mul : ∀ m : ℕ, (succEquiv : V → V)^[p * m] u0 = u0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hp_eq, ih]
  have hpred_mem : ∀ {y : V}, y ∈ C → succEquiv.symm y ∈ C := by
    rintro y ⟨k, rfl⟩
    cases k with
    | zero =>
      refine ⟨p - 1, ?_⟩
      have hstep : succEquiv ((succEquiv : V → V)^[p - 1] u0) = u0 := by
        rw [← Function.iterate_succ_apply' succEquiv (p - 1) u0,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hp_pos, hp_eq]
      rw [Function.iterate_zero_apply]
      exact succEquiv.eq_symm_apply.mpr hstep
    | succ k =>
      refine ⟨k, ?_⟩
      rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]
  by_contra hxC
  have hu0C : u0 ∈ C := ⟨0, rfl⟩
  obtain ⟨z, c0, hzC, hc0C, hzc0⟩ := exists_edge_crossing (hSC x u0) hxC hu0C
  -- Iterating `(M-)` backward from `c0` shows `C ⊆ N⁺(z)`.
  have hiter_pred : ∀ j : ℕ, G.adj z ((succEquiv.symm : V → V)^[j] c0) := by
    intro j
    induction j with
    | zero => exact hzc0
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hmem : (succEquiv.symm : V → V)^[j] c0 ∈ C := by
        clear ih
        induction j with
        | zero => exact hc0C
        | succ j ihj =>
          rw [Function.iterate_succ_apply']
          exact hpred_mem ihj
      have hne : z ≠ succEquiv.symm ((succEquiv.symm : V → V)^[j] c0) := fun heq =>
        hzC (heq ▸ hpred_mem hmem)
      exact hMMinus z _ ih hne
  have hC_sub_out : ∀ y ∈ C, G.adj z y := by
    rintro y ⟨k1, rfl⟩
    rcases hc0C with ⟨k0, rfl⟩
    let j : ℕ := k0 + p * k1 - k1
    have hj_add : j + k1 = k0 + p * k1 := by
      have hle : k1 ≤ p * k1 := Nat.le_mul_of_pos_left k1 hp_pos
      omega
    have hfwd : (succEquiv : V → V)^[j] ((succEquiv : V → V)^[k1] u0) =
        (succEquiv : V → V)^[k0] u0 := by
      rw [← Function.iterate_add_apply, hj_add, Function.iterate_add_apply, hper_mul k1]
    have hback : (succEquiv.symm : V → V)^[j] ((succEquiv : V → V)^[k0] u0) =
        (succEquiv : V → V)^[k1] u0 := by
      rw [← hfwd]
      have hinv : Function.LeftInverse succEquiv.symm succEquiv := succEquiv.symm_apply_apply
      exact (hinv.iterate j) _
    rw [← hback]
    exact hiter_pred j
  -- Strict order `G.adj` on the finite nonempty tournament `N⁺(z)` is well-founded.
  let OutZ := {w : V // G.adj z w}
  let lt : OutZ → OutZ → Prop := fun a b => G.adj a.1 b.1
  have : Std.Irrefl lt := ⟨fun a => G.irrefl a.1⟩
  have : IsTrans OutZ lt := ⟨fun a b c hab hbc => by
    have hac_ne : a.1 ≠ c.1 := by
      intro heq
      exact G.asymm a.1 b.1 hab (heq ▸ hbc)
    rcases hLT.1 z a.1 c.1 a.2 c.2 hac_ne with h | h
    · exact h
    · exact absurd h (hC3 a.1 b.1 c.1 hab hbc)⟩
  have hwf : WellFounded lt := Finite.wellFounded_of_trans_of_irrefl lt
  let A : Set OutZ := {w | w.1 ∈ C}
  have hA_ne : A.Nonempty := ⟨⟨c0, hzc0⟩, hc0C⟩
  let m : OutZ := hwf.min A hA_ne
  have hmA : m ∈ A := hwf.min_mem A hA_ne
  have hpmC : succEquiv.symm m.1 ∈ C := hpred_mem hmA
  let pm : OutZ := ⟨succEquiv.symm m.1, hC_sub_out _ hpmC⟩
  exact hwf.not_lt_min A (x := pm) hpmC (hPredAdj m.1)

/-- A round cyclic ordering `v : ℤ → V` of period `n = Fintype.card V` together with a monotone
periodic lift `f : ℤ → ℤ` encoding each out-neighborhood as the cyclic interval `[i + 1, f i]`. -/
structure RoundLift [Fintype V] (G : OrientedGraph V) where
  /-- Periodic cyclic vertex indexing. -/
  v : ℤ → V
  /-- Monotone periodic out-interval upper endpoint lift. -/
  f : ℤ → ℤ
  /-- The graph has at least 4 vertices. -/
  four_le_card : 4 ≤ Fintype.card V
  /-- Periodicity of `v` modulo `n`. -/
  v_periodic : ∀ i : ℤ, v (i + (Fintype.card V : ℤ)) = v i
  /-- Surjectivity of `v` onto `V`. -/
  v_surjective : Function.Surjective v
  /-- Equality of indexed vertices is congruence modulo `n`. -/
  v_eq_iff : ∀ i j : ℤ, v i = v j ↔ ((Fintype.card V : ℤ) ∣ (j - i))
  /-- Quasi-periodicity of `f` (`f(i + n) = f(i) + n`). -/
  f_periodic : ∀ i : ℤ, f (i + (Fintype.card V : ℤ)) = f i + (Fintype.card V : ℤ)
  /-- Positive out-degree (`i < f i`). -/
  lt_f : ∀ i : ℤ, i < f i
  /-- Upper bound on out-degree (`f i ≤ i + n - 2`). -/
  f_le : ∀ i : ℤ, f i ≤ i + (Fintype.card V : ℤ) - 2
  /-- Monotonicity of `f`. -/
  f_mono : Monotone f
  /-- Exact out-interval adjacency characterization. -/
  adj_iff : ∀ i j : ℤ, G.adj (v i) (v j) ↔ ∃ k : ℤ, i < k ∧ k ≤ f i ∧ v k = v j

private lemma downwardClosed_icc_eq {m : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 m)
    (hdown : ∀ k : ℕ, 2 ≤ k → k ∈ S → k - 1 ∈ S) :
    S = Finset.Icc 1 S.card := by
  have hle_card : ∀ k ∈ S, k ≤ S.card := by
    intro k hk
    have hIcc_sub : Finset.Icc 1 k ⊆ S := by
      intro t ht
      have h1t : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      have htk : t ≤ k := (Finset.mem_Icc.mp ht).2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htk
      clear htk ht
      induction d generalizing t with
      | zero => simpa using hk
      | succ d ih =>
        have hnext : t + 1 ∈ S := ih (t := t + 1) (by omega)
          (by rwa [show t + 1 + d = t + (d + 1) by omega])
        simpa using hdown (t + 1) (by omega) hnext
    have hcard := Finset.card_le_card hIcc_sub
    simpa using hcard
  have hS_sub : S ⊆ Finset.Icc 1 S.card := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub hk)).1, hle_card k hk⟩
  exact Finset.eq_of_subset_of_card_le hS_sub (by simp)

/-- **Self-Contained Roundness Theorem:** Every finite, strongly connected, `C₃`-free local
tournament on at least 4 vertices admits a `RoundLift`. -/
theorem exists_roundLift_of_c3Free_localTournament [Fintype V] {G : OrientedGraph V}
    (hSC : StronglyConnected G) (hCard : 4 ≤ Fintype.card V)
    (hC3 : IsC3Free G) (hLT : IsLocalTournament G) :
    Nonempty (RoundLift G) := by
  classical
  have hNontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hOut_ne : ∀ u : V, (Finset.univ.filter (fun w => G.adj u w)).Nonempty := by
    intro u
    obtain ⟨w, hwu⟩ := exists_ne u
    rcases Relation.ReflTransGen.cases_head (hSC u w) with rfl | ⟨y, huy, _⟩
    · exact absurd rfl hwu
    · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩⟩
  have hIn_ne : ∀ u : V, (Finset.univ.filter (fun w => G.adj w u)).Nonempty := by
    intro u
    obtain ⟨w, hwu⟩ := exists_ne u
    rcases Relation.ReflTransGen.cases_tail (hSC w u) with rfl | ⟨y, _, hyu⟩
    · exact absurd rfl hwu
    · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyu⟩⟩
  -- Define `succ u` (unique source of `N⁺(u)`) and `pred u` (unique sink of `N⁻(u)`).
  have hsucc_ex : ∀ u : V, ∃! m : V,
      m ∈ Finset.univ.filter (fun w => G.adj u w) ∧
      ∀ y ∈ Finset.univ.filter (fun w => G.adj u w), y ≠ m → G.adj m y := fun u =>
    existsUnique_source_of_c3Free_tournament hC3 (hOut_ne u) (fun a ha b hb hne =>
      hLT.1 u a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne)
  have hpred_ex : ∀ u : V, ∃! m : V,
      m ∈ Finset.univ.filter (fun w => G.adj w u) ∧
      ∀ y ∈ Finset.univ.filter (fun w => G.adj w u), y ≠ m → G.adj y m := fun u =>
    existsUnique_sink_of_c3Free_tournament hC3 (hIn_ne u) (fun a ha b hb hne =>
      hLT.2 u a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hne)
  let succ : V → V := fun u => Classical.choose (hsucc_ex u)
  let pred : V → V := fun u => Classical.choose (hpred_ex u)
  have hsucc_adj : ∀ u : V, G.adj u (succ u) := fun u =>
    (Finset.mem_filter.mp (Classical.choose_spec (hsucc_ex u)).1.1).2
  have hMPlus : ∀ u w : V, G.adj u w → w ≠ succ u → G.adj (succ u) w := fun u w huw hne =>
    (Classical.choose_spec (hsucc_ex u)).1.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩) hne
  have hpred_adj : ∀ u : V, G.adj (pred u) u := fun u =>
    (Finset.mem_filter.mp (Classical.choose_spec (hpred_ex u)).1.1).2
  have hMMinus : ∀ w v : V, G.adj w v → w ≠ pred v → G.adj w (pred v) := fun w v hwv hne =>
    (Classical.choose_spec (hpred_ex v)).1.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwv⟩) hne
  -- Prove `pred (succ u) = u` and `succ (pred v) = v`.
  have hpred_succ : ∀ u : V, pred (succ u) = u := by
    intro u
    have hu_sink : u ∈ Finset.univ.filter (fun w => G.adj w (succ u)) ∧
        ∀ y ∈ Finset.univ.filter (fun w => G.adj w (succ u)), y ≠ u → G.adj y u := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hsucc_adj u⟩, fun w hw hne => ?_⟩
      have hw_adj : G.adj w (succ u) := (Finset.mem_filter.mp hw).2
      rcases hLT.2 (succ u) w u hw_adj (hsucc_adj u) hne with h | h
      · exact h
      · have hw_ne : w ≠ succ u := fun heq => G.irrefl w (heq ▸ hw_adj)
        exact absurd (hMPlus u w h hw_ne) (G.asymm w (succ u) hw_adj)
    exact ((hpred_ex (succ u)).unique (Classical.choose_spec (hpred_ex (succ u))).1 hu_sink)
  have hsucc_pred : ∀ v : V, succ (pred v) = v := by
    intro v
    have hv_src : v ∈ Finset.univ.filter (fun w => G.adj (pred v) w) ∧
        ∀ y ∈ Finset.univ.filter (fun w => G.adj (pred v) w), y ≠ v → G.adj v y := by
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpred_adj v⟩, fun w hw hne => ?_⟩
      have hw_adj : G.adj (pred v) w := (Finset.mem_filter.mp hw).2
      rcases hLT.1 (pred v) v w (hpred_adj v) hw_adj hne.symm with h | h
      · exact h
      · have hw_ne : w ≠ pred v := fun heq => G.irrefl w (heq ▸ hw_adj)
        exact absurd (hMMinus w v h hw_ne) (G.asymm (pred v) w hw_adj)
    exact ((hsucc_ex (pred v)).unique (Classical.choose_spec (hsucc_ex (pred v))).1 hv_src)
  let succEquiv : Equiv.Perm V :=
    { toFun := succ
      invFun := pred
      left_inv := hpred_succ
      right_inv := hsucc_pred }
  -- Pick a base vertex `u0` and apply single-orbit Hamiltonicity.
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u0 : V := Classical.arbitrary V
  have horbit : ∀ x : V, ∃ k : ℕ, (succEquiv : V → V)^[k] u0 = x :=
    succ_single_orbit hSC hC3 hLT succEquiv hpred_adj hMMinus u0
  -- Exact minimal period equals `n = Fintype.card V`.
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hper_ex : ∃ p : ℕ, 0 < p ∧ (succEquiv : V → V)^[p] u0 = u0 := by
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (succEquiv : V → V)^[k] u0)
    have cancel : ∀ {i j : ℕ}, i < j →
        (succEquiv : V → V)^[i] u0 = (succEquiv : V → V)^[j] u0 →
        ∃ p : ℕ, 0 < p ∧ (succEquiv : V → V)^[p] u0 = u0 := by
      intro i j hij heq
      refine ⟨j - i, Nat.sub_pos_of_lt hij, (succEquiv.injective.iterate i) ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hij), ← heq]
    rcases lt_or_gt_of_ne hab_ne with h | h
    · exact cancel h hab_eq
    · exact cancel h hab_eq.symm
  let p : ℕ := Nat.find hper_ex
  have hp_spec : 0 < p ∧ (succEquiv : V → V)^[p] u0 = u0 := Nat.find_spec hper_ex
  have hp_min : ∀ q : ℕ, 0 < q → q < p → (succEquiv : V → V)^[q] u0 ≠ u0 := fun q hq hqp h =>
    Nat.find_min hper_ex hqp ⟨hq, h⟩
  have hp_eq_n : p = n := by
    let g : Fin p → V := fun k => (succEquiv : V → V)^[k.1] u0
    have hginj : Function.Injective g := by
      intro a b hab
      by_contra hne
      have cancel_lt : ∀ {x y : Fin p}, x.1 < y.1 → g x = g y → False := by
        intro x y hxy heq
        have hfix : (succEquiv : V → V)^[y.1 - x.1] u0 = u0 := by
          apply succEquiv.injective.iterate x.1
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hxy)]
          exact heq.symm
        exact hp_min (y.1 - x.1) (Nat.sub_pos_of_lt hxy) (by omega) hfix
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact cancel_lt h hab
      · exact cancel_lt h hab.symm
    have hgsurj : Function.Surjective g := by
      intro x
      obtain ⟨k, rfl⟩ := horbit x
      refine ⟨⟨k % p, Nat.mod_lt k hp_spec.1⟩, ?_⟩
      change (succEquiv : V → V)^[k % p] u0 = (succEquiv : V → V)^[k] u0
      have hmul : ∀ m : ℕ, (succEquiv : V → V)^[p * m] u0 = u0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, hp_spec.2, ih]
      conv_rhs => rw [← Nat.mod_add_div k p]
      rw [Function.iterate_add_apply, hmul (k / p)]
    have hcard_eq := Fintype.card_of_bijective ⟨hginj, hgsurj⟩
    simpa [Fintype.card_fin] using hcard_eq
  have hn_fix : (succEquiv : V → V)^[n] u0 = u0 := hp_eq_n ▸ hp_spec.2
  have hn_min : ∀ q : ℕ, 0 < q → q < n → (succEquiv : V → V)^[q] u0 ≠ u0 := fun q hq hqn =>
    hp_min q hq (hp_eq_n.symm ▸ hqn)
  -- Define the `ℤ`-indexed cyclic ordering `v i := (succEquiv ^ i) u0`.
  let v : ℤ → V := fun i => (succEquiv ^ i) u0
  have hv_nat : ∀ k : ℕ, v (k : ℤ) = (succEquiv : V → V)^[k] u0 := by
    intro k
    change (succEquiv ^ (k : ℤ)) u0 = _
    rw [zpow_natCast, Equiv.Perm.coe_pow]
  have hv_add_one : ∀ i : ℤ, v (i + 1) = succ (v i) := by
    intro i
    change (succEquiv ^ (i + 1)) u0 = succEquiv ((succEquiv ^ i) u0)
    rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
  have hv_sub_one : ∀ i : ℤ, v (i - 1) = pred (v i) := by
    intro i
    change (succEquiv ^ (i - 1)) u0 = succEquiv.symm ((succEquiv ^ i) u0)
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
    rfl
  have hv_per : ∀ i : ℤ, v (i + (n : ℤ)) = v i := by
    intro i
    change (succEquiv ^ (i + (n : ℤ))) u0 = (succEquiv ^ i) u0
    rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow, hn_fix]
  have hv_surj : Function.Surjective v := by
    intro x
    obtain ⟨k, rfl⟩ := horbit x
    exact ⟨(k : ℤ), hv_nat k⟩
  have hpow_n_eq_one : succEquiv ^ (n : ℤ) = 1 := by
    apply Equiv.ext
    intro x
    obtain ⟨k, rfl⟩ := horbit x
    have h1 := hv_per (k : ℤ)
    change (succEquiv ^ ((k : ℤ) + (n : ℤ))) u0 = (succEquiv ^ (k : ℤ)) u0 at h1
    rw [add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow] at h1
    exact h1
  have hv_eq_iff : ∀ i j : ℤ, v i = v j ↔ ((n : ℤ) ∣ (j - i)) := by
    intro i j
    constructor
    · intro hij
      have hdiff : (succEquiv ^ (j - i)) u0 = u0 := by
        have h1 : (succEquiv ^ i) ((succEquiv ^ (j - i)) u0) = (succEquiv ^ i) u0 := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
          exact hij.symm
        exact (succEquiv ^ i).injective h1
      let r : ℕ := ((j - i) % (n : ℤ)).toNat
      have hr_lt : r < n := by
        have h0 : 0 ≤ (j - i) % (n : ℤ) := Int.emod_nonneg (j - i) (by omega)
        have hlt : (j - i) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos (j - i) (by omega)
        omega
      have hr_cast : (r : ℤ) = (j - i) % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg (j - i) (by omega))
      have hv_zmul : ∀ q : ℤ, (succEquiv ^ ((n : ℤ) * q)) u0 = u0 := by
        intro q
        rw [zpow_mul, hpow_n_eq_one, one_zpow, Equiv.Perm.one_apply]
      have hr_fix : (succEquiv : V → V)^[r] u0 = u0 := by
        rw [← hv_nat r, hr_cast]
        have hdiv := Int.emod_add_mul_ediv (j - i) (n : ℤ)
        have h1 : (succEquiv ^ ((j - i) % (n : ℤ)))
            ((succEquiv ^ ((n : ℤ) * ((j - i) / (n : ℤ)))) u0) =
            (succEquiv ^ (j - i)) u0 := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, hdiv]
        rw [hv_zmul, hdiff] at h1
        exact h1
      have hr_zero : r = 0 := by
        by_contra hr_ne
        exact hn_min r (Nat.pos_of_ne_zero hr_ne) hr_lt hr_fix
      have hmod0 : (j - i) % (n : ℤ) = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hmod0
    · rintro ⟨q, hq⟩
      have hj : j = i + (n : ℤ) * q := by omega
      rw [hj]
      change (succEquiv ^ i) u0 = (succEquiv ^ (i + (n : ℤ) * q)) u0
      rw [zpow_add, zpow_mul, hpow_n_eq_one, one_zpow, mul_one]
  -- Out-degree function `d i := |N⁺(v i)|` and contiguous cyclic intervals.
  let d : ℤ → ℕ := fun i => (Finset.univ.filter (fun x : V => G.adj (v i) x)).card
  have hS_eq : ∀ i : ℤ,
      (Finset.Icc 1 (n - 1)).filter (fun k : ℕ => G.adj (v i) (v (i + (k : ℤ)))) =
        Finset.Icc 1 (d i) := by
    intro i
    let S := (Finset.Icc 1 (n - 1)).filter (fun k : ℕ => G.adj (v i) (v (i + (k : ℤ))))
    have hdown : ∀ k : ℕ, 2 ≤ k → k ∈ S → k - 1 ∈ S := by
      intro k hk2 hkS
      rcases Finset.mem_filter.mp hkS with ⟨hkIcc, hkadj⟩
      have hkle : k ≤ n - 1 := (Finset.mem_Icc.mp hkIcc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hpred_eq : pred (v (i + (k : ℤ))) = v (i + ((k - 1 : ℕ) : ℤ)) := by
        rw [← hv_sub_one]
        congr 1
        omega
      have hne : v i ≠ pred (v (i + (k : ℤ))) := by
        rw [hpred_eq, ne_eq, hv_eq_iff]
        intro ⟨q, hq⟩
        have h1 : (1 : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by omega
        have h2 : ((k - 1 : ℕ) : ℤ) < (n : ℤ) := by omega
        have : (n : ℤ) * q = ((k - 1 : ℕ) : ℤ) := by omega
        have hq_pos : 0 < q := by nlinarith
        nlinarith
      rw [← hpred_eq]
      exact hMMinus (v i) (v (i + (k : ℤ))) hkadj hne
    have hcard_eq : S.card = d i := by
      refine Finset.card_bij (fun k _ => v (i + (k : ℤ))) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro a ha b hb hab
        have haIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have hbIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
        have ha1 : (1 : ℤ) ≤ (a : ℤ) := by omega
        have han : (a : ℤ) < (n : ℤ) := by omega
        have hb1 : (1 : ℤ) ≤ (b : ℤ) := by omega
        have hbn : (b : ℤ) < (n : ℤ) := by omega
        have hdvd : (n : ℤ) ∣ ((i + (b : ℤ)) - (i + (a : ℤ))) := (hv_eq_iff _ _).mp hab
        rcases hdvd with ⟨q, hq⟩
        have hdiff : (b : ℤ) - (a : ℤ) = (n : ℤ) * q := by omega
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hdiff
        omega
      · intro x hx
        have hadj : G.adj (v i) x := (Finset.mem_filter.mp hx).2
        obtain ⟨j, rfl⟩ := hv_surj x
        let k : ℕ := ((j - i) % (n : ℤ)).toNat
        have hk_cast : (k : ℤ) = (j - i) % (n : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg (j - i) (by omega))
        have hk_lt : k < n := by
          have := Int.emod_lt_of_pos (j - i) (show (0 : ℤ) < n by omega)
          omega
        have hvk : v (i + (k : ℤ)) = v j := by
          rw [hv_eq_iff]
          have : j - (i + (k : ℤ)) = (j - i) - (j - i) % (n : ℤ) := by omega
          rw [this]
          exact ⟨(j - i) / (n : ℤ), by have := Int.emod_add_mul_ediv (j - i) (n : ℤ); omega⟩
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hk_eq0 : k = 0 := by omega
          rw [hk_eq0, Nat.cast_zero, add_zero] at hvk
          exact G.irrefl (v i) (hvk ▸ hadj)
        refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, by omega⟩, hvk.symm ▸ hadj⟩,
          hvk⟩
    rw [← hcard_eq]
    exact downwardClosed_icc_eq (Finset.filter_subset _ _) hdown
  have hd_ge_one : ∀ i : ℤ, 1 ≤ d i := by
    intro i
    have h1 : 1 ∈ Finset.Icc 1 (d i) := by
      rw [← hS_eq i]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
      simpa [hv_add_one] using hsucc_adj (v i)
    exact (Finset.mem_Icc.mp h1).2
  have hd_le : ∀ i : ℤ, d i ≤ n - 2 := by
    intro i
    have hn1_not : n - 1 ∉ Finset.Icc 1 (d i) := by
      rw [← hS_eq i]
      intro hmem
      have hadj : G.adj (v i) (v (i + ((n - 1 : ℕ) : ℤ))) := (Finset.mem_filter.mp hmem).2
      have heq : v (i + ((n - 1 : ℕ) : ℤ)) = pred (v i) := by
        rw [← hv_sub_one, hv_eq_iff]
        refine ⟨-1, ?_⟩
        omega
      rw [heq] at hadj
      exact G.asymm (pred (v i)) (v i) (hpred_adj (v i)) hadj
    by_contra hgt
    exact hn1_not (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hadj_interval : ∀ (i : ℤ) (k : ℕ), 1 ≤ k → k ≤ n - 1 →
      (G.adj (v i) (v (i + (k : ℤ))) ↔ k ≤ d i) := by
    intro i k hk1 hkn
    have hiff : k ∈ (Finset.Icc 1 (n - 1)).filter (fun t : ℕ => G.adj (v i) (v (i + (t : ℤ)))) ↔
        k ∈ Finset.Icc 1 (d i) := by rw [hS_eq i]
    simp only [Finset.mem_filter, Finset.mem_Icc, hk1, hkn, true_and] at hiff
    exact hiff
  -- Define the monotone periodic lift `f i := i + d i`.
  let f : ℤ → ℤ := fun i => i + (d i : ℤ)
  have hf_per : ∀ i : ℤ, f (i + (n : ℤ)) = f i + (n : ℤ) := by
    intro i
    have hd_per : d (i + (n : ℤ)) = d i := by simp only [d, hv_per]
    change (i + (n : ℤ)) + (d (i + (n : ℤ)) : ℤ) = (i + (d i : ℤ)) + (n : ℤ)
    rw [hd_per]
    ring
  have hf_step : ∀ i : ℤ, f i ≤ f (i + 1) := by
    intro i
    change i + (d i : ℤ) ≤ (i + 1) + (d (i + 1) : ℤ)
    by_cases h1 : d i = 1
    · have := hd_ge_one (i + 1)
      omega
    · have hd2 : 2 ≤ d i := by have := hd_ge_one i; omega
      have hdn : d i ≤ n - 1 := by have := hd_le i; omega
      have hadj_top : G.adj (v i) (v (i + (d i : ℤ))) :=
        (hadj_interval i (d i) (by omega) hdn).mpr le_rfl
      have hne_succ : v (i + (d i : ℤ)) ≠ succ (v i) := by
        rw [← hv_add_one, ne_eq, hv_eq_iff]
        intro ⟨q, hq⟩
        have hdi_lt : (d i : ℤ) < (n : ℤ) := by omega
        have hdi_ge : (2 : ℤ) ≤ (d i : ℤ) := by omega
        have hdiff : (n : ℤ) * q = 1 - (d i : ℤ) := by omega
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hdiff
        omega
      have hadj_next : G.adj (v (i + 1)) (v ((i + 1) + ((d i - 1 : ℕ) : ℤ))) := by
        have heq : (i + 1) + ((d i - 1 : ℕ) : ℤ) = i + (d i : ℤ) := by omega
        rw [heq, hv_add_one]
        exact hMPlus (v i) (v (i + (d i : ℤ))) hadj_top hne_succ
      have hle_next : d i - 1 ≤ d (i + 1) :=
        (hadj_interval (i + 1) (d i - 1) (by omega) (by omega)).mp hadj_next
      omega
  have hf_mono : Monotone f := by
    intro a b hab
    have hk : b = a + ((b - a).toNat : ℤ) := by omega
    rw [hk]
    generalize (b - a).toNat = k
    induction k with
    | zero => simp
    | succ k ih =>
      have : a + ((k + 1 : ℕ) : ℤ) = (a + (k : ℤ)) + 1 := by omega
      rw [this]
      exact ih.trans (hf_step _)
  have hf_adj : ∀ i j : ℤ, G.adj (v i) (v j) ↔ ∃ k : ℤ, i < k ∧ k ≤ f i ∧ v k = v j := by
    intro i j
    constructor
    · intro hij
      let m : ℕ := ((j - i) % (n : ℤ)).toNat
      have hm_cast : (m : ℤ) = (j - i) % (n : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg (j - i) (by omega))
      have hm_lt : m < n := by
        have := Int.emod_lt_of_pos (j - i) (show (0 : ℤ) < n by omega)
        omega
      have hvm : v (i + (m : ℤ)) = v j := by
        rw [hv_eq_iff]
        have : j - (i + (m : ℤ)) = (j - i) - (j - i) % (n : ℤ) := by omega
        rw [this]
        exact ⟨(j - i) / (n : ℤ), by have := Int.emod_add_mul_ediv (j - i) (n : ℤ); omega⟩
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hmeq : m = 0 := by omega
        rw [hmeq, Nat.cast_zero, add_zero] at hvm
        exact G.irrefl (v i) (hvm ▸ hij)
      have hm_le_d : m ≤ d i :=
        (hadj_interval i m hm_pos (by omega)).mp (hvm.symm ▸ hij)
      exact ⟨i + (m : ℤ), by omega, by change i + (m : ℤ) ≤ i + (d i : ℤ); omega, hvm⟩
    · rintro ⟨k, hik, hkf, hvk⟩
      let m : ℕ := (k - i).toNat
      have hm_cast : (m : ℤ) = k - i := Int.toNat_of_nonneg (by omega)
      have hm_pos : 1 ≤ m := by omega
      have hm_le_d : m ≤ d i := by change k ≤ i + (d i : ℤ) at hkf; omega
      have hm_le_n : m ≤ n - 1 := by have := hd_le i; omega
      have hki : i + (m : ℤ) = k := by omega
      rw [← hvk, ← hki]
      exact (hadj_interval i m hm_pos hm_le_n).mpr hm_le_d
  exact ⟨{
    v := v
    f := f
    four_le_card := hCard
    v_periodic := hv_per
    v_surjective := hv_surj
    v_eq_iff := hv_eq_iff
    f_periodic := hf_per
    lt_f := fun i => by change i < i + (d i : ℤ); have := hd_ge_one i; omega
    f_le := fun i => by change i + (d i : ℤ) ≤ i + (n : ℤ) - 2; have := hd_le i; omega
    f_mono := hf_mono
    adj_iff := hf_adj
  }⟩

end Roundness

/-! ## Section 4: Exact Circulant Rigidity Super-Theorem (Theorem C1-A) -/

section CirculantRigidity

/-- The circulant oriented graph `C_{3r+1}(1, 2, …, r)` on `ZMod (3 * r + 1)`. -/
def circulantGraph (r : ℕ) : OrientedGraph (ZMod (3 * r + 1)) where
  adj x y := ∃ k : ℕ, 1 ≤ k ∧ k ≤ r ∧ y = x + (k : ZMod (3 * r + 1))
  irrefl x := by
    rintro ⟨k, hk1, hkr, hEq⟩
    have hz : (k : ZMod (3 * r + 1)) = 0 := by
      have := congrArg (fun t => t - x) hEq
      simpa using this.symm
    have hdvd : (3 * r + 1) ∣ k := (ZMod.natCast_eq_zero_iff k (3 * r + 1)).mp hz
    have hle : 3 * r + 1 ≤ k := Nat.le_of_dvd (by omega) hdvd
    omega
  asymm x y := by
    rintro ⟨k1, hk1_1, hk1_r, h1⟩ ⟨k2, hk2_1, hk2_r, h2⟩
    have hz : ((k1 + k2 : ℕ) : ZMod (3 * r + 1)) = 0 := by
      push_cast
      have : x = x + (k1 : ZMod (3 * r + 1)) + (k2 : ZMod (3 * r + 1)) := by
        rw [← h1]; exact h2
      have := congrArg (fun t => t - x) this
      simpa [add_assoc] using this.symm
    have hdvd : (3 * r + 1) ∣ (k1 + k2) :=
      (ZMod.natCast_eq_zero_iff (k1 + k2) (3 * r + 1)).mp hz
    have hle : 3 * r + 1 ≤ k1 + k2 := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Upper bound on the 3-fold lift iterate from `C₃`-freeness: `f^[3] i ≤ i + n - 1`. -/
theorem lift_iter3_le_of_c3Free {V : Type*} [Fintype V] {G : OrientedGraph V}
    (L : RoundLift G) (hC3 : IsC3Free G) (i : ℤ) :
    L.f^[3] i ≤ i + (Fintype.card V : ℤ) - 1 := by
  let n : ℤ := (Fintype.card V : ℤ)
  let j : ℤ := L.f i
  let k : ℤ := L.f j
  have hij : i < j := L.lt_f i
  have hj_le : j ≤ i + n - 2 := L.f_le i
  have hadj_ij : G.adj (L.v i) (L.v j) := (L.adj_iff i j).mpr ⟨j, hij, le_rfl, rfl⟩
  have hk_lt : k < i + n := by
    by_contra hge
    have hadj_ji : G.adj (L.v j) (L.v i) :=
      (L.adj_iff j i).mpr ⟨i + n, by omega, by omega, L.v_periodic i⟩
    exact G.asymm (L.v i) (L.v j) hadj_ij hadj_ji
  have hjk : j < k := L.lt_f j
  have hadj_jk : G.adj (L.v j) (L.v k) := (L.adj_iff j k).mpr ⟨k, hjk, le_rfl, rfl⟩
  change L.f k ≤ i + n - 1
  by_contra hge
  have hadj_ki : G.adj (L.v k) (L.v i) :=
    (L.adj_iff k i).mpr ⟨i + n, hk_lt, by omega, L.v_periodic i⟩
  exact hC3 (L.v i) (L.v j) (L.v k) hadj_ij hadj_jk hadj_ki

/-- Lower bound on the 3-fold lift iterate from `C₄`-coverage: `i + n ≤ f^[3] (i + 1)`. -/
theorem lift_iter3_ge_of_c4Covered {V : Type*} [Fintype V] {G : OrientedGraph V}
    (L : RoundLift G) (hC4 : IsC4Covered G) (i : ℤ) :
    i + (Fintype.card V : ℤ) ≤ L.f^[3] (i + 1) := by
  have hadj_step : G.adj (L.v i) (L.v (i + 1)) :=
    (L.adj_iff i (i + 1)).mpr ⟨i + 1, by omega, by have := L.lt_f i; omega, rfl⟩
  rcases hC4 (L.v i) (L.v (i + 1)) hadj_step with ⟨x, y, h1, h2, h3⟩
  obtain ⟨tx, rfl⟩ := L.v_surjective x
  obtain ⟨ty, rfl⟩ := L.v_surjective y
  rcases (L.adj_iff (i + 1) tx).mp h1 with ⟨a, ha_gt, ha_le, hva⟩
  rw [← hva] at h2
  rcases (L.adj_iff a ty).mp h2 with ⟨b, hb_gt, hb_le, hvb⟩
  rw [← hvb] at h3
  rcases (L.adj_iff b i).mp h3 with ⟨c, hc_gt, hc_le, hvc⟩
  have hb_bound : b ≤ L.f (L.f (i + 1)) := hb_le.trans (L.f_mono ha_le)
  have hc_bound : c ≤ L.f^[3] (i + 1) := hc_le.trans (L.f_mono hb_bound)
  have hdvd : (Fintype.card V : ℤ) ∣ (c - i) := by
    have := (L.v_eq_iff i c).mp hvc.symm
    exact this
  have hpos : 0 < c - i := by omega
  have hle : (Fintype.card V : ℤ) ≤ c - i := Int.le_of_dvd hpos hdvd
  omega

/-- Exact arithmetic collapse: `f i = i + r` for a constant `r ≥ 1` and
`Fintype.card V = 3 * r + 1`. -/
theorem lift_eq_add_const {V : Type*} [Fintype V] {G : OrientedGraph V}
    (L : RoundLift G) (hC3 : IsC3Free G) (hC4 : IsC4Covered G) :
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card V = 3 * r + 1 ∧ ∀ i : ℤ, L.f i = i + (r : ℤ) := by
  let n : ℕ := Fintype.card V
  have hstep_ge : ∀ i : ℤ, 1 ≤ L.f (i + 1) - L.f i := by
    intro i
    have hle : L.f i ≤ L.f (i + 1) := L.f_mono (by omega)
    have hne : L.f i ≠ L.f (i + 1) := by
      intro heq
      have h3 : L.f^[3] i = L.f^[3] (i + 1) := by
        change L.f (L.f (L.f i)) = L.f (L.f (L.f (i + 1)))
        rw [heq]
      have hup := lift_iter3_le_of_c3Free L hC3 i
      have hlo := lift_iter3_ge_of_c4Covered L hC4 i
      omega
    omega
  -- Sum `f(k + 1) - f(k)` over `k ∈ range n`: telescoping equals `n`, forcing every step to be `1`.
  have hsum_eq : ∑ k ∈ Finset.range n, (L.f ((k : ℤ) + 1) - L.f (k : ℤ)) =
      ∑ _k ∈ Finset.range n, (1 : ℤ) := by
    have htele : ∑ k ∈ Finset.range n, (L.f ((k + 1 : ℕ) : ℤ) - L.f (k : ℤ)) =
        L.f (n : ℤ) - L.f 0 := Finset.sum_range_sub (fun k : ℕ => L.f (k : ℤ)) n
    have hcast : ∀ k ∈ Finset.range n,
        L.f ((k : ℤ) + 1) - L.f (k : ℤ) = L.f ((k + 1 : ℕ) : ℤ) - L.f (k : ℤ) := by
      intro k _
      push_cast
      rfl
    rw [Finset.sum_congr rfl hcast, htele]
    have hper0 : L.f (n : ℤ) = L.f 0 + (n : ℤ) := by
      have := L.f_periodic 0
      rwa [zero_add] at this
    simp only [hper0, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ring
  have hall_range : ∀ k ∈ Finset.range n, L.f ((k : ℤ) + 1) - L.f (k : ℤ) = 1 := by
    have hiff := Finset.sum_eq_sum_iff_of_le (s := Finset.range n)
      (f := fun _ => (1 : ℤ)) (g := fun k => L.f ((k : ℤ) + 1) - L.f (k : ℤ))
      (fun k _ => hstep_ge (k : ℤ))
    intro k hk
    exact (hiff.mp hsum_eq.symm k hk).symm
  -- Extend step-1 equality from `[0, n)` to all `i : ℤ` by `n`-periodicity of `f(i + 1) - f(i)`.
  have hdiff_per : ∀ i : ℤ, L.f (i + (n : ℤ) + 1) - L.f (i + (n : ℤ)) = L.f (i + 1) - L.f i := by
    intro i
    have h1 : i + (n : ℤ) + 1 = (i + 1) + (n : ℤ) := by ring
    rw [h1, L.f_periodic (i + 1), L.f_periodic i]
    ring
  have hdiff_zmul : ∀ (i q : ℤ),
      L.f (i + (n : ℤ) * q + 1) - L.f (i + (n : ℤ) * q) = L.f (i + 1) - L.f i := by
    intro i q
    induction q using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h1 : i + (n : ℤ) * ((k : ℤ) + 1) = (i + (n : ℤ) * (k : ℤ)) + (n : ℤ) := by ring
      rw [h1, hdiff_per, ih]
    | pred k ih =>
      have h1 : i + (n : ℤ) * (-(k : ℤ) - 1) + (n : ℤ) = i + (n : ℤ) * (-(k : ℤ)) := by ring
      have := hdiff_per (i + (n : ℤ) * (-(k : ℤ) - 1))
      rw [h1] at this
      rw [← this, ih]
  have hall_step : ∀ i : ℤ, L.f (i + 1) - L.f i = 1 := by
    intro i
    have hn_pos : (0 : ℤ) < (n : ℤ) := by have := L.four_le_card; omega
    let m : ℕ := (i % (n : ℤ)).toNat
    have hm_cast : (m : ℤ) = i % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))
    have hm_lt : m < n := by
      have := Int.emod_lt_of_pos i hn_pos
      omega
    have hi_decomp : i = (m : ℤ) + (n : ℤ) * (i / (n : ℤ)) := by
      rw [hm_cast]
      exact (Int.emod_add_mul_ediv i (n : ℤ)).symm
    conv_lhs => rw [hi_decomp]
    rw [hdiff_zmul (m : ℤ) (i / (n : ℤ))]
    exact hall_range m (Finset.mem_range.mpr hm_lt)
  -- Integrate `f(i + 1) = f(i) + 1` over `ℤ`.
  have hf_linear : ∀ i : ℤ, L.f i = i + L.f 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have := hall_step (k : ℤ)
      omega
    | pred k ih =>
      have := hall_step (-(k : ℤ) - 1)
      have h1 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
      rw [h1] at this
      omega
  have hf0_pos : 0 < L.f 0 := L.lt_f 0
  let r : ℕ := (L.f 0).toNat
  have hr_cast : (r : ℤ) = L.f 0 := Int.toNat_of_nonneg (by omega)
  have hr_ge : 1 ≤ r := by omega
  have hf_const : ∀ i : ℤ, L.f i = i + (r : ℤ) := fun i => by rw [hf_linear i, hr_cast]
  have hup0 := lift_iter3_le_of_c3Free L hC3 0
  have hlo0 := lift_iter3_ge_of_c4Covered L hC4 0
  have hiter0 : L.f^[3] 0 = 3 * (r : ℤ) := by
    change L.f (L.f (L.f 0)) = 3 * (r : ℤ)
    simp only [hf_const]; ring
  have hiter1 : L.f^[3] 1 = 3 * (r : ℤ) + 1 := by
    change L.f (L.f (L.f 1)) = 3 * (r : ℤ) + 1
    simp only [hf_const]; ring
  rw [hiter0] at hup0
  rw [zero_add, zero_add, hiter1] at hlo0
  have hn_eq : Fintype.card V = 3 * r + 1 := by omega
  exact ⟨r, hr_ge, hn_eq, hf_const⟩

/-- **Headline Super-Theorem C1-A (`i3Zero_c4Covered_iso_circulant`):**
Every finite `C₃`-free, `I₃ = 0`, `C₄`-covered oriented graph with at least one arc is
isomorphic to `circulantGraph r` (`C_{3r+1}(1, …, r)`) for some `r ≥ 1` (`|V| = 3r + 1`),
with zero saturation hypothesis. -/
theorem i3Zero_c4Covered_iso_circulant {V : Type*} [Fintype V] {G : OrientedGraph V}
    (hEdge : ∃ u v : V, G.adj u v) (hC3 : IsC3Free G) (hI3 : IsI3Zero G)
    (hC4 : IsC4Covered G) :
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card V = 3 * r + 1 ∧
      Nonempty (OrientedIso G (circulantGraph r)) := by
  classical
  have hSC : StronglyConnected G := stronglyConnected_of_c4Covered_i3Zero hEdge hC3 hI3 hC4
  have hLT : IsLocalTournament G := isLocalTournament_of_c3Free_i3Zero_c4Covered hC3 hI3 hC4
  -- From any `C₄`, the 4 vertices are pairwise distinct so `4 ≤ Fintype.card V`.
  have hCard : 4 ≤ Fintype.card V := by
    rcases hEdge with ⟨u, v, huv⟩
    rcases hC4 u v huv with ⟨p, q, hvp, hpq, hqu⟩
    have ⟨hup, hvq⟩ := helper_c4_diagonals hC3 huv hvp hpq hqu
    have huv_ne : u ≠ v := fun h => G.irrefl u (h ▸ huv)
    have hvp_ne : v ≠ p := fun h => G.irrefl v (h ▸ hvp)
    have hpq_ne : p ≠ q := fun h => G.irrefl p (h ▸ hpq)
    have hqu_ne : q ≠ u := fun h => G.irrefl q (h ▸ hqu)
    have hcard4 : ({u, v, p, q} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hpq_ne]
      · simp [hvp_ne, hvq.1]
      · simp [huv_ne, hup.1, hqu_ne.symm]
    calc 4 = ({u, v, p, q} : Finset V).card := hcard4.symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = Fintype.card V := rfl
  obtain ⟨L⟩ := exists_roundLift_of_c3Free_localTournament hSC hCard hC3 hLT
  obtain ⟨r, hr_ge, hn_eq, hf_eq⟩ := lift_eq_add_const L hC3 hC4
  -- Build the isomorphism `ZMod (3 * r + 1) ≃ V` sending `x ↦ L.v (x.val : ℤ)`.
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  let toV : ZMod (3 * r + 1) → V := fun x => L.v (x.val : ℤ)
  have htoV_inj : Function.Injective toV := by
    intro x y hxy
    have hdvd : (Fintype.card V : ℤ) ∣ ((y.val : ℤ) - (x.val : ℤ)) :=
      (L.v_eq_iff (x.val : ℤ) (y.val : ℤ)).mp hxy
    rw [hn_eq] at hdvd
    have hmod : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD ((3 * r + 1 : ℕ) : ℤ)] :=
      Int.modEq_iff_dvd.mpr hdvd
    have hcast : ((x.val : ℤ) : ZMod (3 * r + 1)) = ((y.val : ℤ) : ZMod (3 * r + 1)) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
    simpa [ZMod.natCast_zmod_val] using hcast
  have htoV_bij : Function.Bijective toV := by
    refine (Fintype.bijective_iff_injective_and_card toV).mpr ⟨htoV_inj, ?_⟩
    rw [ZMod.card, hn_eq]
  let e_inv : ZMod (3 * r + 1) ≃ V := Equiv.ofBijective toV htoV_bij
  have hrel : ∀ x y : ZMod (3 * r + 1),
      G.adj (e_inv x) (e_inv y) ↔ (circulantGraph r).adj x y := by
    intro x y
    change G.adj (L.v (x.val : ℤ)) (L.v (y.val : ℤ)) ↔ _
    rw [L.adj_iff, hf_eq]
    constructor
    · rintro ⟨k, hk_gt, hk_le, hvk⟩
      let m : ℕ := (k - (x.val : ℤ)).toNat
      have hm_cast : (m : ℤ) = k - (x.val : ℤ) := Int.toNat_of_nonneg (by omega)
      have hm1 : 1 ≤ m := by omega
      have hmr : m ≤ r := by omega
      have hdvd : ((3 * r + 1 : ℕ) : ℤ) ∣ ((y.val : ℤ) - k) := by
        have := (L.v_eq_iff k (y.val : ℤ)).mp hvk
        rwa [hn_eq] at this
      have hmod : k ≡ (y.val : ℤ) [ZMOD ((3 * r + 1 : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr hdvd
      have hcast : (k : ZMod (3 * r + 1)) = ((y.val : ℤ) : ZMod (3 * r + 1)) :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
      have hk_eq : k = (x.val : ℤ) + (m : ℤ) := by omega
      rw [hk_eq] at hcast
      have hy_eq : y = x + (m : ZMod (3 * r + 1)) := by
        simpa [ZMod.natCast_zmod_val] using hcast.symm
      exact ⟨m, hm1, hmr, hy_eq⟩
    · rintro ⟨m, hm1, hmr, hy_eq⟩
      refine ⟨(x.val : ℤ) + (m : ℤ), by omega, by omega, ?_⟩
      rw [L.v_eq_iff, hn_eq]
      apply Int.modEq_iff_dvd.mp
      rw [← ZMod.intCast_eq_intCast_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hy_eq.symm
  let iso : OrientedIso (circulantGraph r) G :=
    { toEquiv := e_inv
      map_rel_iff' := fun {x y} => hrel x y }
  exact ⟨r, hr_ge, hn_eq, ⟨iso.symm⟩⟩

/-- **Strengthened Carbon #2 Rigidity Theorem (`i3Zero_diamLeThree_iso_circulant`):**
Every finite nontrivial `C₃`-free, `I₃ = 0` oriented graph of diameter `≤ 3` is isomorphic to
`circulantGraph r` (`C_{3r+1}(1, …, r)`) for some `r ≥ 1` (`|V| = 3r + 1`), with no saturation
assumption. -/
theorem i3Zero_diamLeThree_iso_circulant {V : Type*} [Fintype V] [Nontrivial V]
    {G : OrientedGraph V} (hC3 : IsC3Free G) (hI3 : IsI3Zero G) (hDiam : HasDiamLeThree G) :
    ∃ r : ℕ, 1 ≤ r ∧ Fintype.card V = 3 * r + 1 ∧
      Nonempty (OrientedIso G (circulantGraph r)) :=
  i3Zero_c4Covered_iso_circulant
    (hasEdge_of_diamLeThree_nontrivial hDiam) hC3 hI3 (isC4Covered_of_diamLeThree hC3 hDiam)

/-- Distance-1 out-neighborhood `N₁(v) = N⁺(v)` as a `Finset`. -/
noncomputable def outN1 {V : Type*} [Fintype V] (G : OrientedGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.adj v x)

/-- Distance-1 in-neighborhood `N⁻(v)` as a `Finset`. -/
noncomputable def inN1 {V : Type*} [Fintype V] (G : OrientedGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.adj x v)

private lemma circulant_adj_iff_val {r : ℕ} {x y : ZMod (3 * r + 1)} :
    (circulantGraph r).adj x y ↔ 1 ≤ (y - x).val ∧ (y - x).val ≤ r := by
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  constructor
  · rintro ⟨k, hk1, hkr, rfl⟩
    have hsub : x + (k : ZMod (3 * r + 1)) - x = (k : ZMod (3 * r + 1)) := by ring
    rw [hsub, ZMod.val_natCast_of_lt (by omega)]
    exact ⟨hk1, hkr⟩
  · rintro ⟨h1, hr⟩
    refine ⟨(y - x).val, h1, hr, ?_⟩
    rw [ZMod.natCast_zmod_val]
    ring

private lemma circulant_nonEdge_iff_val {r : ℕ} {x y : ZMod (3 * r + 1)} :
    NonEdge (circulantGraph r) x y ↔ r + 1 ≤ (y - x).val ∧ (y - x).val ≤ 2 * r := by
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  have hlt : (y - x).val < 3 * r + 1 := ZMod.val_lt (y - x)
  have hval_neg : ∀ z : ZMod (3 * r + 1), z ≠ 0 → (-z).val = 3 * r + 1 - z.val := by
    intro z hz
    rw [ZMod.neg_val]
    simp [hz]
  constructor
  · rintro ⟨hne, hxy, hyx⟩
    have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
    have hval_pos : 1 ≤ (y - x).val := by
      have : (y - x).val ≠ 0 := fun h => hsub_ne ((ZMod.val_eq_zero (y - x)).mp h)
      omega
    have hnot1 : ¬ (y - x).val ≤ r := fun hle => hxy (circulant_adj_iff_val.mpr ⟨hval_pos, hle⟩)
    have hneg_eq : (x - y).val = 3 * r + 1 - (y - x).val := by
      rw [show x - y = -(y - x) by ring, hval_neg (y - x) hsub_ne]
    have hnot2 : ¬ (x - y).val ≤ r := fun hle =>
      hyx (circulant_adj_iff_val.mpr ⟨by omega, hle⟩)
    omega
  · rintro ⟨h1, h2⟩
    have hsub_ne : y - x ≠ 0 := by
      intro hz
      rw [hz, ZMod.val_zero] at h1
      omega
    have hne : x ≠ y := fun h => hsub_ne (sub_eq_zero.mpr h.symm)
    refine ⟨hne, ?_, ?_⟩
    · intro hadj
      have := (circulant_adj_iff_val.mp hadj).2
      omega
    · intro hadj
      have hneg_eq : (x - y).val = 3 * r + 1 - (y - x).val := by
        rw [show x - y = -(y - x) by ring, hval_neg (y - x) hsub_ne]
      have := (circulant_adj_iff_val.mp hadj).2
      omega

/-- Every `circulantGraph r` (`r ≥ 1`) is `C₃`-free, `I₃ = 0`, saturated, `r`-regular (in both
out- and in-degree), and has directed diameter `≤ 3`. -/
theorem circulant_isSaturated_and_diamLeThree (r : ℕ) (hr : 1 ≤ r) :
    IsC3Free (circulantGraph r) ∧
    IsI3Zero (circulantGraph r) ∧
    IsSaturated (circulantGraph r) ∧
    HasDiamLeThree (circulantGraph r) ∧
    (∀ v : ZMod (3 * r + 1), (outN1 (circulantGraph r) v).card = r) ∧
    (∀ v : ZMod (3 * r + 1), (inN1 (circulantGraph r) v).card = r) := by
  classical
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  have hC3 : IsC3Free (circulantGraph r) := by
    intro x y z hxy hyz hzx
    rcases hxy with ⟨k1, h1a, h1b, hy⟩
    rcases hyz with ⟨k2, h2a, h2b, hz⟩
    rcases hzx with ⟨k3, h3a, h3b, hx⟩
    have hsum : ((k1 + k2 + k3 : ℕ) : ZMod (3 * r + 1)) = 0 := by
      push_cast
      have hloop : x = x + (k1 : ZMod (3 * r + 1)) + (k2 : ZMod (3 * r + 1)) +
          (k3 : ZMod (3 * r + 1)) := by
        rw [← hy, ← hz]; exact hx
      have := congrArg (fun t => t - x) hloop
      simpa [add_assoc] using this.symm
    have hdvd : (3 * r + 1) ∣ (k1 + k2 + k3) :=
      (ZMod.natCast_eq_zero_iff (k1 + k2 + k3) (3 * r + 1)).mp hsum
    have hle : 3 * r + 1 ≤ k1 + k2 + k3 := Nat.le_of_dvd (by omega) hdvd
    omega
  have hI3 : IsI3Zero (circulantGraph r) := by
    intro x y z hxy hyz hxz
    have ⟨h1a, h1b⟩ := circulant_nonEdge_iff_val.mp hxy
    have ⟨h2a, h2b⟩ := circulant_nonEdge_iff_val.mp hyz
    have ⟨h3a, h3b⟩ := circulant_nonEdge_iff_val.mp hxz
    have hadd : z - x = (y - x) + (z - y) := by ring
    have hval_eq : (z - x).val = ((y - x).val + (z - y).val) % (3 * r + 1) := by
      rw [hadd, ZMod.val_add]
    by_cases hle : (y - x).val + (z - y).val < 3 * r + 1
    · rw [Nat.mod_eq_of_lt hle] at hval_eq
      omega
    · have hsub : ((y - x).val + (z - y).val) % (3 * r + 1) =
          (y - x).val + (z - y).val - (3 * r + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hval_eq
      omega
  have hSat : IsSaturated (circulantGraph r) := by
    intro x y hxy
    have ⟨h1, h2⟩ := circulant_nonEdge_iff_val.mp hxy
    let d : ℕ := (y - x).val
    refine ⟨x + (r : ZMod (3 * r + 1)), ⟨r, hr, le_rfl, rfl⟩,
      ⟨d - r, by omega, by omega, ?_⟩⟩
    have hcast : ((r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1))) = y - x := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      exact ZMod.natCast_zmod_val (y - x)
    calc y = x + (y - x) := by ring
      _ = x + ((r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1))) := by rw [hcast]
      _ = x + (r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1)) := by ring
  have hDiam : HasDiamLeThree (circulantGraph r) := by
    intro x y hne
    let d : ℕ := (y - x).val
    have hd_lt : d < 3 * r + 1 := ZMod.val_lt (y - x)
    have hd_pos : 1 ≤ d := by
      have : d ≠ 0 := fun h => hne (sub_eq_zero.mp ((ZMod.val_eq_zero (y - x)).mp h)).symm
      omega
    by_cases h1 : d ≤ r
    · exact Or.inl (circulant_adj_iff_val.mpr ⟨hd_pos, h1⟩)
    · by_cases h2 : d ≤ 2 * r
      · refine Or.inr (Or.inl ⟨x + (r : ZMod (3 * r + 1)), ⟨r, hr, le_rfl, rfl⟩,
          ⟨d - r, by omega, by omega, ?_⟩⟩)
        have hcast : ((r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1))) = y - x := by
          rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
          exact ZMod.natCast_zmod_val (y - x)
        calc y = x + (y - x) := by ring
          _ = x + ((r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1))) := by rw [hcast]
          _ = x + (r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1)) := by ring
      · refine Or.inr (Or.inr ⟨x + (r : ZMod (3 * r + 1)),
          x + (r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)),
          ⟨r, hr, le_rfl, rfl⟩, ⟨r, hr, le_rfl, rfl⟩,
          ⟨d - 2 * r, by omega, by omega, ?_⟩⟩)
        have hcast : ((r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)) +
            ((d - 2 * r : ℕ) : ZMod (3 * r + 1))) = y - x := by
          have : r + r + (d - 2 * r) = d := by omega
          rw [← Nat.cast_add, ← Nat.cast_add, this]
          exact ZMod.natCast_zmod_val (y - x)
        calc y = x + (y - x) := by ring
          _ = x + ((r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)) +
              ((d - 2 * r : ℕ) : ZMod (3 * r + 1))) := by rw [hcast]
          _ = x + (r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)) +
              ((d - 2 * r : ℕ) : ZMod (3 * r + 1)) := by ring
  have hout_reg : ∀ v : ZMod (3 * r + 1), (outN1 (circulantGraph r) v).card = r := by
    intro v
    have hcard : (outN1 (circulantGraph r) v).card = (Finset.Icc 1 r).card := by
      refine Finset.card_bij (fun w _ => (w - v).val) ?_ ?_ ?_
      · intro w hw
        have hadj : (circulantGraph r).adj v w := (Finset.mem_filter.mp hw).2
        exact Finset.mem_Icc.mpr (circulant_adj_iff_val.mp hadj)
      · intro a _ b _ hab
        have hsub : a - v = b - v := by
          rw [← ZMod.natCast_zmod_val (a - v), ← ZMod.natCast_zmod_val (b - v), hab]
        exact sub_left_inj.mp hsub
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkr⟩
        refine ⟨v + (k : ZMod (3 * r + 1)), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hk1, hkr, rfl⟩⟩
        · rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]
    simpa using hcard
  have hin_reg : ∀ v : ZMod (3 * r + 1), (inN1 (circulantGraph r) v).card = r := by
    intro v
    have hcard : (inN1 (circulantGraph r) v).card = (Finset.Icc 1 r).card := by
      refine Finset.card_bij (fun w _ => (v - w).val) ?_ ?_ ?_
      · intro w hw
        have hadj : (circulantGraph r).adj w v := (Finset.mem_filter.mp hw).2
        exact Finset.mem_Icc.mpr (circulant_adj_iff_val.mp hadj)
      · intro a _ b _ hab
        have hsub : v - a = v - b := by
          rw [← ZMod.natCast_zmod_val (v - a), ← ZMod.natCast_zmod_val (v - b), hab]
        exact sub_right_inj.mp hsub
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk1, hkr⟩
        refine ⟨v - (k : ZMod (3 * r + 1)), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, hk1, hkr, by ring⟩⟩
        · rw [sub_sub_cancel, ZMod.val_natCast_of_lt (by omega)]
    simpa using hcard
  exact ⟨hC3, hI3, hSat, hDiam, hout_reg, hin_reg⟩

end CirculantRigidity

/-! ## Section 5: Corollaries (`H¹(C₃(G)) = ℚ`, Weighted `SNC₃`/`CH(3)`, Twins, & Sharpness) -/

section Cohomology

/-- The type of directed arcs of an oriented graph `G`. -/
abbrev Edge {V : Type*} (G : OrientedGraph V) : Type _ :=
  { e : V × V // G.adj e.1 e.2 }

/-- The `ℚ`-submodule of 1-cocycles `Z¹(C₃(G); ℚ)`: 1-cochains on directed arcs vanishing on
every transitive triangle `u → v, v → w, u → w`. -/
def Cocycle {V : Type*} (G : OrientedGraph V) : Submodule ℚ (Edge G → ℚ) where
  carrier := { ϕ | ∀ (u v w : V) (huv : G.adj u v) (hvw : G.adj v w) (huw : G.adj u w),
    ϕ ⟨(u, v), huv⟩ + ϕ ⟨(v, w), hvw⟩ = ϕ ⟨(u, w), huw⟩ }
  add_mem' ha hb u v w huv hvw huw := by
    simp only [Pi.add_apply]
    linarith [ha u v w huv hvw huw, hb u v w huv hvw huw]
  zero_mem' u v w _ _ _ := by simp
  smul_mem' c _ ha u v w huv hvw huw := by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, ha u v w huv hvw huw]

/-- The coboundary linear map `d⁰ : (V → ℚ) →ₗ[ℚ] Cocycle G` sending `g` to `(u, v) ↦ g v - g u`. -/
def coboundaryMap {V : Type*} (G : OrientedGraph V) : (V → ℚ) →ₗ[ℚ] Cocycle G where
  toFun g := ⟨fun e => g e.1.2 - g e.1.1, fun u v w _ _ _ => by ring⟩
  map_add' g1 g2 := by
    ext e
    simp only [Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c g := by
    ext e
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The `ℚ`-submodule of 1-coboundaries `B¹(C₃(G); ℚ)` inside `Cocycle G`. -/
def Coboundary {V : Type*} (G : OrientedGraph V) : Submodule ℚ (Cocycle G) :=
  LinearMap.range (coboundaryMap G)

/-- First rational triangle cohomology `H¹(C₃(G); ℚ) = Z¹(C₃(G)) ⧸ B¹(C₃(G))`. -/
abbrev H1 {V : Type*} (G : OrientedGraph V) : Type _ :=
  Cocycle G ⧸ Coboundary G

/-- The unit-step arc `(i, i + 1)` in `circulantGraph r` (`r ≥ 1`). -/
def stepEdge (r : ℕ) (hr : 1 ≤ r) (i : ZMod (3 * r + 1)) : Edge (circulantGraph r) :=
  ⟨(i, i + 1), ⟨1, le_rfl, hr, by simp⟩⟩

/-- The winding-number linear functional `Cocycle (circulantGraph r) →ₗ[ℚ] ℚ`, summing a cocycle
around the Hamilton cycle `i ↦ i + 1`. -/
def windingMap (r : ℕ) (hr : 1 ≤ r) : Cocycle (circulantGraph r) →ₗ[ℚ] ℚ where
  toFun ϕ := ∑ i : ZMod (3 * r + 1), ϕ.1 (stepEdge r hr i)
  map_add' ϕ ψ := by
    simp only [Submodule.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c ϕ := by
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]

private lemma circulant_cocycle_eq_sum_steps {r : ℕ} (hr : 1 ≤ r)
    (ϕ : Cocycle (circulantGraph r)) (i : ZMod (3 * r + 1)) (k : ℕ)
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (hadj : (circulantGraph r).adj i (i + (k : ZMod (3 * r + 1)))) :
    ϕ.1 ⟨(i, i + (k : ZMod (3 * r + 1))), hadj⟩ =
      ∑ t ∈ Finset.range k, ϕ.1 (stepEdge r hr (i + (t : ZMod (3 * r + 1)))) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp [stepEdge]
    · have hk1' : 1 ≤ k := by omega
      have hkr' : k ≤ r := by omega
      have h1 : (circulantGraph r).adj i (i + (k : ZMod (3 * r + 1))) :=
        ⟨k, hk1', hkr', rfl⟩
      have h2 : (circulantGraph r).adj (i + (k : ZMod (3 * r + 1)))
          (i + ((k + 1 : ℕ) : ZMod (3 * r + 1))) :=
        ⟨1, le_rfl, hr, by push_cast; ring⟩
      have htri := ϕ.2 i (i + (k : ZMod (3 * r + 1)))
        (i + ((k + 1 : ℕ) : ZMod (3 * r + 1))) h1 h2 hadj
      rw [← htri, ih hk1' hkr' h1, Finset.sum_range_succ]
      congr 1
      have hstep_eq : (⟨(i + (k : ZMod (3 * r + 1)),
          i + ((k + 1 : ℕ) : ZMod (3 * r + 1))), h2⟩ : Edge (circulantGraph r)) =
          stepEdge r hr (i + (k : ZMod (3 * r + 1))) := by
        apply Subtype.ext
        simp only [stepEdge, Prod.mk.injEq, true_and]
        push_cast
        ring
      rw [hstep_eq]

private lemma windingMap_surjective (r : ℕ) (hr : 1 ≤ r) :
    Function.Surjective (windingMap r hr) := by
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  intro q
  let c : ℚ := q / ((3 * r + 1 : ℕ) : ℚ)
  let ϕ : Cocycle (circulantGraph r) :=
    ⟨fun e => ((e.1.2 - e.1.1).val : ℚ) * c, by
      intro u v w huv hvw huw
      have ⟨_, h1b⟩ := circulant_adj_iff_val.mp huv
      have ⟨_, h2b⟩ := circulant_adj_iff_val.mp hvw
      have hadd : w - u = (v - u) + (w - v) := by ring
      have hval : (w - u).val = (v - u).val + (w - v).val := by
        rw [hadd, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
      dsimp only
      rw [hval, Nat.cast_add, add_mul]⟩
  refine ⟨ϕ, ?_⟩
  have hstep_val : ∀ i : ZMod (3 * r + 1), ϕ.1 (stepEdge r hr i) = c := by
    intro i
    change ((((i + 1) - i).val : ℚ)) * c = c
    have hsub : (i + 1) - i = (1 : ZMod (3 * r + 1)) := by ring
    rw [hsub]
    have h1 : (1 : ZMod (3 * r + 1)).val = 1 := by
      simpa using ZMod.val_natCast_of_lt (n := 3 * r + 1) (a := 1) (by omega)
    rw [h1]
    simp
  change ∑ i : ZMod (3 * r + 1), ϕ.1 (stepEdge r hr i) = q
  simp only [hstep_val, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, c]
  have hne : ((3 * r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  exact mul_div_cancel₀ q hne

private lemma ker_windingMap_eq_coboundary (r : ℕ) (hr : 1 ≤ r) :
    LinearMap.ker (windingMap r hr) = Coboundary (circulantGraph r) := by
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  apply le_antisymm
  · intro ϕ hϕ
    rw [LinearMap.mem_ker] at hϕ
    let g : ZMod (3 * r + 1) → ℚ := fun x =>
      ∑ t ∈ Finset.range x.val, ϕ.1 (stepEdge r hr (t : ZMod (3 * r + 1)))
    have hsum_all : ∑ t ∈ Finset.range (3 * r + 1),
        ϕ.1 (stepEdge r hr (t : ZMod (3 * r + 1))) = 0 := by
      have hbij : ∑ t ∈ Finset.range (3 * r + 1),
          ϕ.1 (stepEdge r hr (t : ZMod (3 * r + 1))) =
          ∑ x : ZMod (3 * r + 1), ϕ.1 (stepEdge r hr x) := by
        refine Finset.sum_bij (fun t _ => (t : ZMod (3 * r + 1))) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : a < 3 * r + 1 := Finset.mem_range.mp ha
          have hb' : b < 3 * r + 1 := Finset.mem_range.mp hb
          have := congrArg ZMod.val hab
          rwa [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
        · intro x _
          exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
        · intro _ _; rfl
      rw [hbij]
      exact hϕ
    have hg_step : ∀ i : ZMod (3 * r + 1), g (i + 1) - g i = ϕ.1 (stepEdge r hr i) := by
      intro i
      have hilt : i.val < 3 * r + 1 := ZMod.val_lt i
      by_cases hlast : i.val + 1 < 3 * r + 1
      · have hval1 : (i + 1).val = i.val + 1 := by
          have : i + 1 = ((i.val + 1 : ℕ) : ZMod (3 * r + 1)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [this, ZMod.val_natCast_of_lt hlast]
        simp only [g, hval1, Finset.sum_range_succ, ZMod.natCast_zmod_val]
        ring
      · have hval_eq : i.val + 1 = 3 * r + 1 := by omega
        have hval0 : (i + 1).val = 0 := by
          have hi1 : i + 1 = 0 := by
            calc i + 1 = ((i.val : ℕ) : ZMod (3 * r + 1)) + 1 := by rw [ZMod.natCast_zmod_val]
              _ = ((i.val + 1 : ℕ) : ZMod (3 * r + 1)) := by push_cast; rfl
              _ = ((3 * r + 1 : ℕ) : ZMod (3 * r + 1)) := by rw [hval_eq]
              _ = 0 := ZMod.natCast_self (3 * r + 1)
          rw [hi1, ZMod.val_zero]
        have hsplit : g i + ϕ.1 (stepEdge r hr i) = 0 := by
          have hrng : Finset.range (3 * r + 1) = Finset.range (i.val + 1) := by rw [hval_eq]
          have h1 := hsum_all
          rw [hrng, Finset.sum_range_succ, ZMod.natCast_zmod_val] at h1
          exact h1
        simp only [g, hval0, Finset.range_zero, Finset.sum_empty]
        linarith
    have hedge : ∀ (u v : ZMod (3 * r + 1)) (huv : (circulantGraph r).adj u v),
        g v - g u = ϕ.1 ⟨(u, v), huv⟩ := by
      intro u v huv
      rcases huv with ⟨k, hk1, hkr, rfl⟩
      have huv' : (circulantGraph r).adj u (u + (k : ZMod (3 * r + 1))) := ⟨k, hk1, hkr, rfl⟩
      rw [circulant_cocycle_eq_sum_steps hr ϕ u k hk1 hkr huv']
      have htele := Finset.sum_range_sub (fun t : ℕ => g (u + (t : ZMod (3 * r + 1)))) k
      have hcongr : ∀ t ∈ Finset.range k,
          ϕ.1 (stepEdge r hr (u + (t : ZMod (3 * r + 1)))) =
            g (u + ((t + 1 : ℕ) : ZMod (3 * r + 1))) - g (u + (t : ZMod (3 * r + 1))) := by
        intro t _
        rw [← hg_step (u + (t : ZMod (3 * r + 1)))]
        congr 2
        push_cast
        ring
      rw [Finset.sum_congr rfl hcongr, htele]
      simp
    refine ⟨g, ?_⟩
    ext ⟨⟨u, v⟩, huv⟩
    exact hedge u v huv
  · rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ i : ZMod (3 * r + 1), (g (i + 1) - g i) = 0
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ i : ZMod (3 * r + 1), g (i + 1) = ∑ i : ZMod (3 * r + 1), g i :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod (3 * r + 1))) g
    rw [hshift, sub_self]

/-- **Cohomology Dimension Theorem on `circulantGraph r`:**
For every `r ≥ 1`, `Module.finrank ℚ (H1 (circulantGraph r)) = 1`. -/
theorem circulant_h1_finrank_eq_one (r : ℕ) (hr : 1 ≤ r) :
    Module.finrank ℚ (H1 (circulantGraph r)) = 1 := by
  have hker := ker_windingMap_eq_coboundary r hr
  have hsurj := windingMap_surjective r hr
  let e1 : H1 (circulantGraph r) ≃ₗ[ℚ]
      Cocycle (circulantGraph r) ⧸ LinearMap.ker (windingMap r hr) :=
    Submodule.quotEquivOfEq _ _ hker.symm
  let e2 : (Cocycle (circulantGraph r) ⧸ LinearMap.ker (windingMap r hr)) ≃ₗ[ℚ] ℚ :=
    (windingMap r hr).quotKerEquivOfSurjective hsurj
  rw [(e1.trans e2).finrank_eq, Module.finrank_self]

/-- Transport of first rational triangle cohomology `H¹(C₃(G); ℚ)` across an `OrientedIso`. -/
def h1EquivOfIso {V W : Type*} {G : OrientedGraph V} {H : OrientedGraph W}
    (iso : OrientedIso G H) : H1 G ≃ₗ[ℚ] H1 H := by
  let mapEdge : Edge G ≃ Edge H :=
    { toFun := fun e => ⟨(iso.toEquiv e.1.1, iso.toEquiv e.1.2), iso.map_rel_iff'.mpr e.2⟩
      invFun := fun e => ⟨(iso.toEquiv.symm e.1.1, iso.toEquiv.symm e.1.2), by
        rw [← iso.map_rel_iff', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact e.2⟩
      left_inv := fun ⟨⟨u, v⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨u, v⟩, _⟩ => by ext <;> simp }
  let eCocycle : Cocycle G ≃ₗ[ℚ] Cocycle H :=
    { toFun := fun ϕ => ⟨fun e => ϕ.1 (mapEdge.symm e), by
        intro u v w huv hvw huw
        exact ϕ.2 (iso.toEquiv.symm u) (iso.toEquiv.symm v) (iso.toEquiv.symm w)
          (mapEdge.symm ⟨(u, v), huv⟩).2 (mapEdge.symm ⟨(v, w), hvw⟩).2
          (mapEdge.symm ⟨(u, w), huw⟩).2⟩
      invFun := fun ψ => ⟨fun e => ψ.1 (mapEdge e), by
        intro u v w huv hvw huw
        exact ψ.2 (iso.toEquiv u) (iso.toEquiv v) (iso.toEquiv w)
          (mapEdge ⟨(u, v), huv⟩).2 (mapEdge ⟨(v, w), hvw⟩).2 (mapEdge ⟨(u, w), huw⟩).2⟩
      map_add' := fun _ _ => by ext e; rfl
      map_smul' := fun _ _ => by ext e; rfl
      left_inv := fun ϕ => by ext e; simp
      right_inv := fun ψ => by ext e; simp }
  have hmapCob : (Coboundary G).map (eCocycle : Cocycle G →ₗ[ℚ] Cocycle H) = Coboundary H := by
    ext ψ
    simp only [Submodule.mem_map, Coboundary, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨fun w => g (iso.toEquiv.symm w), ?_⟩
      ext ⟨⟨u, v⟩, huv⟩
      rfl
    · rintro ⟨h, rfl⟩
      refine ⟨coboundaryMap G (fun v => h (iso.toEquiv v)), ⟨_, rfl⟩, ?_⟩
      ext ⟨⟨u, v⟩, huv⟩
      change h (iso.toEquiv (iso.toEquiv.symm v)) - h (iso.toEquiv (iso.toEquiv.symm u)) =
        h v - h u
      simp
  exact Submodule.Quotient.equiv (Coboundary G) (Coboundary H) eCocycle hmapCob

/-- **Corollary (`H¹ = ℚ`):** Every finite `C₃`-free, `I₃ = 0`, `C₄`-covered oriented graph with
an arc satisfies `Module.finrank ℚ (H1 G) = 1`. -/
theorem i3Zero_c4Covered_h1_finrank_eq_one {V : Type*} [Finite V] {G : OrientedGraph V}
    (hEdge : ∃ u v : V, G.adj u v) (hC3 : IsC3Free G) (hI3 : IsI3Zero G)
    (hC4 : IsC4Covered G) :
    Module.finrank ℚ (H1 G) = 1 := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨r, hr, _, ⟨iso⟩⟩ := i3Zero_c4Covered_iso_circulant hEdge hC3 hI3 hC4
  rw [(h1EquivOfIso iso).finrank_eq]
  exact circulant_h1_finrank_eq_one r hr

end Cohomology

section WeightedSNC3AndCH3

/-- Distance-2 out-neighborhood `N₂(v)` as a `Finset`. -/
noncomputable def outN2 {V : Type*} [Fintype V] (G : OrientedGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x ≠ v ∧ ¬ G.adj v x ∧ ∃ y : V, G.adj v y ∧ G.adj y x)

/-- Distance-3 out-neighborhood `N₃(v)` as a `Finset`. -/
noncomputable def outN3 {V : Type*} [Fintype V] (G : OrientedGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x =>
    x ≠ v ∧ ¬ G.adj v x ∧ ¬ (∃ y : V, G.adj v y ∧ G.adj y x) ∧
    ∃ p q : V, G.adj v p ∧ G.adj p q ∧ G.adj q x)

/-- Total real weight of a finite vertex subset `S`. -/
def setWeight {V : Type*} (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, w x

private lemma circulant_mem_outN1_iff {r : ℕ} {v x : ZMod (3 * r + 1)} :
    x ∈ outN1 (circulantGraph r) v ↔ 1 ≤ (x - v).val ∧ (x - v).val ≤ r := by
  classical
  simp only [outN1, Finset.mem_filter, Finset.mem_univ, true_and]
  exact circulant_adj_iff_val

private lemma circulant_mem_outN2_iff {r : ℕ} (hr : 1 ≤ r) {v x : ZMod (3 * r + 1)} :
    x ∈ outN2 (circulantGraph r) v ↔ r + 1 ≤ (x - v).val ∧ (x - v).val ≤ 2 * r := by
  classical
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  simp only [outN2, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hnadj, ⟨y, hvy, hyx⟩⟩
    have ⟨h1a, h1b⟩ := circulant_adj_iff_val.mp hvy
    have ⟨h2a, h2b⟩ := circulant_adj_iff_val.mp hyx
    have hadd : x - v = (y - v) + (x - y) := by ring
    have hval : (x - v).val = (y - v).val + (x - y).val := by
      rw [hadd, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    have hnot : ¬ (x - v).val ≤ r := fun hle =>
      hnadj (circulant_adj_iff_val.mpr ⟨by omega, hle⟩)
    omega
  · rintro ⟨h1, h2⟩
    have hne : x ≠ v := by
      rintro rfl
      simp at h1
    have hnadj : ¬ (circulantGraph r).adj v x := fun h => by
      have := (circulant_adj_iff_val.mp h).2
      omega
    let d : ℕ := (x - v).val
    refine ⟨hne, hnadj, v + (r : ZMod (3 * r + 1)), ⟨r, hr, le_rfl, rfl⟩,
      ⟨d - r, by omega, by omega, ?_⟩⟩
    have hcast : ((r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1))) = x - v := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' (by omega)]
      exact ZMod.natCast_zmod_val (x - v)
    calc x = v + (x - v) := by ring
      _ = v + ((r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1))) := by rw [hcast]
      _ = v + (r : ZMod (3 * r + 1)) + ((d - r : ℕ) : ZMod (3 * r + 1)) := by ring

private lemma circulant_mem_outN3_iff {r : ℕ} (hr : 1 ≤ r) {v x : ZMod (3 * r + 1)} :
    x ∈ outN3 (circulantGraph r) v ↔ 2 * r + 1 ≤ (x - v).val ∧ (x - v).val ≤ 3 * r := by
  classical
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  have hlt : (x - v).val < 3 * r + 1 := ZMod.val_lt (x - v)
  simp only [outN3, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hnadj, hn2, _⟩
    have hpos : 1 ≤ (x - v).val := by
      have : (x - v).val ≠ 0 := fun h => hne (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h))
      omega
    have hgt1 : r + 1 ≤ (x - v).val := by
      by_contra hle
      exact hnadj (circulant_adj_iff_val.mpr ⟨hpos, by omega⟩)
    have hgt2 : 2 * r + 1 ≤ (x - v).val := by
      by_contra hle
      have hmem2 : x ∈ outN2 (circulantGraph r) v :=
        (circulant_mem_outN2_iff hr).mpr ⟨hgt1, by omega⟩
      simp only [outN2, Finset.mem_filter, Finset.mem_univ, true_and] at hmem2
      exact hn2 hmem2.2.2
    omega
  · rintro ⟨h1, h2⟩
    have hne : x ≠ v := by
      rintro rfl
      simp at h1
    have hnadj : ¬ (circulantGraph r).adj v x := fun h => by
      have := (circulant_adj_iff_val.mp h).2
      omega
    have hn2 : ¬ ∃ y : ZMod (3 * r + 1),
        (circulantGraph r).adj v y ∧ (circulantGraph r).adj y x := by
      rintro ⟨y, hvy, hyx⟩
      have ⟨_, h1b⟩ := circulant_adj_iff_val.mp hvy
      have ⟨_, h2b⟩ := circulant_adj_iff_val.mp hyx
      have hadd : x - v = (y - v) + (x - y) := by ring
      have hval : (x - v).val = (y - v).val + (x - y).val := by
        rw [hadd, ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
      omega
    let d : ℕ := (x - v).val
    refine ⟨hne, hnadj, hn2,
      v + (r : ZMod (3 * r + 1)),
      v + (r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)),
      ⟨r, hr, le_rfl, rfl⟩, ⟨r, hr, le_rfl, rfl⟩,
      ⟨d - 2 * r, by omega, by omega, ?_⟩⟩
    have hcast : ((r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)) +
        ((d - 2 * r : ℕ) : ZMod (3 * r + 1))) = x - v := by
      have : r + r + (d - 2 * r) = d := by omega
      rw [← Nat.cast_add, ← Nat.cast_add, this]
      exact ZMod.natCast_zmod_val (x - v)
    calc x = v + (x - v) := by ring
      _ = v + ((r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)) +
          ((d - 2 * r : ℕ) : ZMod (3 * r + 1))) := by rw [hcast]
      _ = v + (r : ZMod (3 * r + 1)) + (r : ZMod (3 * r + 1)) +
          ((d - 2 * r : ℕ) : ZMod (3 * r + 1)) := by ring

private lemma circulant_sum_shell_weight {r : ℕ} (a b : ℕ) (hab : b < 3 * r + 1)
    (S : ZMod (3 * r + 1) → Finset (ZMod (3 * r + 1)))
    (hS : ∀ v x : ZMod (3 * r + 1), x ∈ S v ↔ a ≤ (x - v).val ∧ (x - v).val ≤ b)
    (w : ZMod (3 * r + 1) → ℝ) :
    ∑ v : ZMod (3 * r + 1), setWeight w (S v) =
      (((Finset.Icc a b).card : ℕ) : ℝ) * ∑ x : ZMod (3 * r + 1), w x := by
  classical
  have : NeZero (3 * r + 1) := ⟨by omega⟩
  calc ∑ v : ZMod (3 * r + 1), setWeight w (S v)
      = ∑ v : ZMod (3 * r + 1), ∑ x : ZMod (3 * r + 1), if x ∈ S v then w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [setWeight, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ x : ZMod (3 * r + 1), ∑ v : ZMod (3 * r + 1), if x ∈ S v then w x else 0 :=
          Finset.sum_comm
    _ = ∑ x : ZMod (3 * r + 1),
          ((Finset.univ.filter (fun v : ZMod (3 * r + 1) => x ∈ S v)).card : ℝ) * w x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x : ZMod (3 * r + 1), (((Finset.Icc a b).card : ℕ) : ℝ) * w x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          congr 2
          refine Finset.card_bij (fun v _ => (x - v).val) ?_ ?_ ?_
          · intro v hv
            exact Finset.mem_Icc.mpr ((hS v x).mp (Finset.mem_filter.mp hv).2)
          · intro v1 _ v2 _ hEq
            have hsub : x - v1 = x - v2 := by
              rw [← ZMod.natCast_zmod_val (x - v1), ← ZMod.natCast_zmod_val (x - v2), hEq]
            exact sub_right_inj.mp hsub
          · intro k hk
            rcases Finset.mem_Icc.mp hk with ⟨hka, hkb⟩
            refine ⟨x - (k : ZMod (3 * r + 1)), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hS _ x).mpr ?_⟩
              rw [sub_sub_cancel, ZMod.val_natCast_of_lt (by omega)]
              exact ⟨hka, hkb⟩
            · rw [sub_sub_cancel, ZMod.val_natCast_of_lt (by omega)]
    _ = (((Finset.Icc a b).card : ℕ) : ℝ) * ∑ x : ZMod (3 * r + 1), w x := by
          rw [Finset.mul_sum]

/-- **Exact Column-Sum Zero Identity on `circulantGraph r`:**
For every `r ≥ 1` and every real weight vector `w : ZMod (3 * r + 1) → ℝ`,
`∑ v, (w(N₂(v)) + w(N₃(v)) - 2 * w(N₁(v))) = 0`. -/
theorem circulant_m3_sum_eq_zero (r : ℕ) (hr : 1 ≤ r) (w : ZMod (3 * r + 1) → ℝ) :
    ∑ v : ZMod (3 * r + 1),
      (setWeight w (outN2 (circulantGraph r) v) +
        setWeight w (outN3 (circulantGraph r) v) -
        2 * setWeight w (outN1 (circulantGraph r) v)) = 0 := by
  have h1 := circulant_sum_shell_weight (r := r) 1 r (by omega)
    (outN1 (circulantGraph r)) (fun _ _ => circulant_mem_outN1_iff) w
  have h2 := circulant_sum_shell_weight (r := r) (r + 1) (2 * r) (by omega)
    (outN2 (circulantGraph r)) (fun _ _ => circulant_mem_outN2_iff hr) w
  have h3 := circulant_sum_shell_weight (r := r) (2 * r + 1) (3 * r) (by omega)
    (outN3 (circulantGraph r)) (fun _ _ => circulant_mem_outN3_iff hr) w
  have hc1 : (Finset.Icc 1 r).card = r := by simp
  have hc2 : (Finset.Icc (r + 1) (2 * r)).card = r := by
    rw [Nat.card_Icc]; omega
  have hc3 : (Finset.Icc (2 * r + 1) (3 * r)).card = r := by
    rw [Nat.card_Icc]; omega
  rw [hc1] at h1
  rw [hc2] at h2
  rw [hc3] at h3
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

private lemma setWeight_outN1_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : OrientedGraph V} {H : OrientedGraph W} (iso : OrientedIso G H)
    (w : V → ℝ) (v : V) :
    setWeight w (outN1 G v) = setWeight (fun y => w (iso.toEquiv.symm y))
      (outN1 H (iso.toEquiv v)) := by
  classical
  refine Finset.sum_bij (fun x _ => iso.toEquiv x) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      iso.map_rel_iff'.mpr (Finset.mem_filter.mp hx).2⟩
  · intro _ _ _ _ h; exact iso.toEquiv.injective h
  · intro y hy
    refine ⟨iso.toEquiv.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Equiv.apply_symm_apply _ _⟩
    rw [← iso.map_rel_iff', Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp hy).2
  · intro x _; simp

private lemma setWeight_outN2_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : OrientedGraph V} {H : OrientedGraph W} (iso : OrientedIso G H)
    (w : V → ℝ) (v : V) :
    setWeight w (outN2 G v) = setWeight (fun y => w (iso.toEquiv.symm y))
      (outN2 H (iso.toEquiv v)) := by
  classical
  have hmem : ∀ x : V, x ∈ outN2 G v ↔ iso.toEquiv x ∈ outN2 H (iso.toEquiv v) := by
    intro x
    simp only [outN2, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Equiv.apply_eq_iff_eq, iso.map_rel_iff']
    constructor
    · rintro ⟨hne, hnadj, ⟨y, hvy, hyx⟩⟩
      exact ⟨hne, hnadj, iso.toEquiv y, iso.map_rel_iff'.mpr hvy, iso.map_rel_iff'.mpr hyx⟩
    · rintro ⟨hne, hnadj, ⟨y, hvy, hyx⟩⟩
      refine ⟨hne, hnadj, iso.toEquiv.symm y, ?_, ?_⟩
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply]; exact hvy
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply]; exact hyx
  refine Finset.sum_bij (fun x _ => iso.toEquiv x) ?_ ?_ ?_ ?_
  · intro x hx; exact (hmem x).mp hx
  · intro _ _ _ _ h; exact iso.toEquiv.injective h
  · intro y hy
    refine ⟨iso.toEquiv.symm y, (hmem _).mpr ?_, Equiv.apply_symm_apply _ _⟩
    simpa using hy
  · intro x _; simp

private lemma setWeight_outN3_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : OrientedGraph V} {H : OrientedGraph W} (iso : OrientedIso G H)
    (w : V → ℝ) (v : V) :
    setWeight w (outN3 G v) = setWeight (fun y => w (iso.toEquiv.symm y))
      (outN3 H (iso.toEquiv v)) := by
  classical
  have hex2 : ∀ x : V,
      (∃ y : V, G.adj v y ∧ G.adj y x) ↔
      (∃ y : W, H.adj (iso.toEquiv v) y ∧ H.adj y (iso.toEquiv x)) := by
    intro x
    constructor
    · rintro ⟨y, h1, h2⟩
      exact ⟨iso.toEquiv y, iso.map_rel_iff'.mpr h1, iso.map_rel_iff'.mpr h2⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨iso.toEquiv.symm y, ?_, ?_⟩
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply]; exact h1
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply]; exact h2
  have hex3 : ∀ x : V,
      (∃ p q : V, G.adj v p ∧ G.adj p q ∧ G.adj q x) ↔
      (∃ p q : W, H.adj (iso.toEquiv v) p ∧ H.adj p q ∧ H.adj q (iso.toEquiv x)) := by
    intro x
    constructor
    · rintro ⟨p, q, h1, h2, h3⟩
      exact ⟨iso.toEquiv p, iso.toEquiv q,
        iso.map_rel_iff'.mpr h1, iso.map_rel_iff'.mpr h2, iso.map_rel_iff'.mpr h3⟩
    · rintro ⟨p, q, h1, h2, h3⟩
      refine ⟨iso.toEquiv.symm p, iso.toEquiv.symm q, ?_, ?_, ?_⟩
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply]; exact h1
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h2
      · rw [← iso.map_rel_iff', Equiv.apply_symm_apply]; exact h3
  have hmem : ∀ x : V, x ∈ outN3 G v ↔ iso.toEquiv x ∈ outN3 H (iso.toEquiv v) := by
    intro x
    simp only [outN3, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Equiv.apply_eq_iff_eq, iso.map_rel_iff', hex2, hex3]
  refine Finset.sum_bij (fun x _ => iso.toEquiv x) ?_ ?_ ?_ ?_
  · intro x hx; exact (hmem x).mp hx
  · intro _ _ _ _ h; exact iso.toEquiv.injective h
  · intro y hy
    refine ⟨iso.toEquiv.symm y, (hmem _).mpr ?_, Equiv.apply_symm_apply _ _⟩
    simpa using hy
  · intro x _; simp

/-- **Unconditional Weighted `SNC₃` and Weighted `CH(3)` Corollary:**
For every finite `C₃`-free, `I₃ = 0`, `C₄`-covered oriented graph `G` with an arc and every
nonnegative real weight vector `w : V → ℝ` (`∀ v, 0 ≤ w v`):
1. The exact column-sum identity `∑ v, (w(N₂(v)) + w(N₃(v)) - 2 * w(N₁(v))) = 0` holds;
2. Weighted `SNC₃` holds: `∃ v, 2 * w(N₁(v)) ≤ w(N₂(v)) + w(N₃(v))`;
3. Sharp Weighted `CH(3)` holds: `∃ v, (3 * r + 1) * w(N₁(v)) ≤ r * ∑ x, w x` and in particular
   `3 * w(N₁(v)) ≤ ∑ x, w x`. -/
theorem i3Zero_c4Covered_weighted_snc3_and_ch3 {V : Type*} [Fintype V] {G : OrientedGraph V}
    (hEdge : ∃ u v : V, G.adj u v) (hC3 : IsC3Free G) (hI3 : IsI3Zero G)
    (hC4 : IsC4Covered G) (w : V → ℝ) (hw : ∀ v : V, 0 ≤ w v) :
    (∑ v : V, (setWeight w (outN2 G v) + setWeight w (outN3 G v) -
        2 * setWeight w (outN1 G v)) = 0) ∧
    (∃ v : V, 2 * setWeight w (outN1 G v) ≤
        setWeight w (outN2 G v) + setWeight w (outN3 G v)) ∧
    (∃ r : ℕ, 1 ≤ r ∧ Fintype.card V = 3 * r + 1 ∧
      ∃ v : V, ((3 * r + 1 : ℕ) : ℝ) * setWeight w (outN1 G v) ≤ (r : ℝ) * ∑ x : V, w x ∧
        3 * setWeight w (outN1 G v) ≤ ∑ x : V, w x) := by
  obtain ⟨r, hr, hn_eq, ⟨iso⟩⟩ := i3Zero_c4Covered_iso_circulant hEdge hC3 hI3 hC4
  let w' : ZMod (3 * r + 1) → ℝ := fun y => w (iso.toEquiv.symm y)
  have hsum_zero : ∑ v : V, (setWeight w (outN2 G v) + setWeight w (outN3 G v) -
      2 * setWeight w (outN1 G v)) = 0 := by
    have htr : ∑ v : V, (setWeight w (outN2 G v) + setWeight w (outN3 G v) -
        2 * setWeight w (outN1 G v)) =
        ∑ y : ZMod (3 * r + 1), (setWeight w' (outN2 (circulantGraph r) y) +
          setWeight w' (outN3 (circulantGraph r) y) -
          2 * setWeight w' (outN1 (circulantGraph r) y)) := by
      have hcongr : ∀ v : V,
          setWeight w (outN2 G v) + setWeight w (outN3 G v) - 2 * setWeight w (outN1 G v) =
          setWeight w' (outN2 (circulantGraph r) (iso.toEquiv v)) +
            setWeight w' (outN3 (circulantGraph r) (iso.toEquiv v)) -
            2 * setWeight w' (outN1 (circulantGraph r) (iso.toEquiv v)) := fun v => by
        rw [setWeight_outN1_iso iso w v, setWeight_outN2_iso iso w v, setWeight_outN3_iso iso w v]
      simp_rw [hcongr]
      exact Equiv.sum_comp iso.toEquiv (fun y =>
        setWeight w' (outN2 (circulantGraph r) y) +
          setWeight w' (outN3 (circulantGraph r) y) -
          2 * setWeight w' (outN1 (circulantGraph r) y))
    rw [htr]
    exact circulant_m3_sum_eq_zero r hr w'
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
  have hsnc3 : ∃ v : V, 2 * setWeight w (outN1 G v) ≤
      setWeight w (outN2 G v) + setWeight w (outN3 G v) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ v : V, (setWeight w (outN2 G v) + setWeight w (outN3 G v) -
        2 * setWeight w (outN1 G v)) < 0 := by
      refine Finset.sum_neg (fun v _ => ?_) hne
      linarith [hall v]
    linarith
  have hsum_n1 : ∑ v : V, setWeight w (outN1 G v) = (r : ℝ) * ∑ x : V, w x := by
    have htr1 : ∑ v : V, setWeight w (outN1 G v) =
        ∑ y : ZMod (3 * r + 1), setWeight w' (outN1 (circulantGraph r) y) := by
      simp_rw [setWeight_outN1_iso iso w]
      exact Equiv.sum_comp iso.toEquiv (fun y => setWeight w' (outN1 (circulantGraph r) y))
    have htrw : ∑ y : ZMod (3 * r + 1), w' y = ∑ x : V, w x :=
      Equiv.sum_comp iso.toEquiv.symm w
    have hc1 := circulant_sum_shell_weight (r := r) 1 r (by omega)
      (outN1 (circulantGraph r)) (fun _ _ => circulant_mem_outN1_iff) w'
    have hcard : (Finset.Icc 1 r).card = r := by simp
    rw [hcard] at hc1
    rw [htr1, hc1, htrw]
  have hch3_ex : ∃ v : V,
      ((3 * r + 1 : ℕ) : ℝ) * setWeight w (outN1 G v) ≤ (r : ℝ) * ∑ x : V, w x := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _v : V, ((r : ℝ) * ∑ x : V, w x) <
        ∑ v : V, (((3 * r + 1 : ℕ) : ℝ) * setWeight w (outN1 G v)) :=
      Finset.sum_lt_sum_of_nonempty hne (fun v _ => hall v)
    rw [Finset.sum_const, Finset.card_univ, hn_eq, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_n1] at hlt
    linarith
  obtain ⟨v0, hv0⟩ := hch3_ex
  have hW_nn : 0 ≤ ∑ x : V, w x := Finset.sum_nonneg (fun x _ => hw x)
  have hN1_nn : 0 ≤ setWeight w (outN1 G v0) := Finset.sum_nonneg (fun x _ => hw x)
  have hch3_3 : 3 * setWeight w (outN1 G v0) ≤ ∑ x : V, w x := by
    have hcast : ((3 * r + 1 : ℕ) : ℝ) = 3 * (r : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hv0
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    nlinarith
  exact ⟨hsum_zero, hsnc3, ⟨r, hr, hn_eq, v0, hv0, hch3_3⟩⟩

end WeightedSNC3AndCH3

section ExternalTwinsAndSharpness

/-- **External-Twin Diameter Lower Bound (`diam_ge_four_of_extTwins`):**
In any `C₃`-free oriented graph, if `u → v` are external twins, then `G` cannot have diameter
`≤ 3` (in particular, no nontrivial transitive-tournament blowup has diameter `≤ 3`). -/
theorem diam_ge_four_of_extTwins {V : Type*} {G : OrientedGraph V}
    (hC3 : IsC3Free G) {u v : V} (huv : G.adj u v)
    (htwin : ∀ x : V, x ≠ u → x ≠ v → (G.adj u x ↔ G.adj v x) ∧ (G.adj x u ↔ G.adj x v)) :
    ¬ HasDiamLeThree G := by
  intro hDiam
  have hvu_ne : v ≠ u := fun h => G.irrefl v (h ▸ huv)
  rcases hDiam v u hvu_ne with h1 | ⟨w, hvw, hwu⟩ | ⟨p, q, hvp, hpq, hqu⟩
  · exact G.asymm u v huv h1
  · exact hC3 u v w huv hvw hwu
  · have hpv : p ≠ v := fun h => G.irrefl v (h ▸ hvp)
    have hpu : p ≠ u := fun h => G.asymm u v huv (h ▸ hvp)
    have hup : G.adj u p := (htwin p hpu hpv).1.mpr hvp
    exact hC3 u p q hup hpq hqu

private lemma stronglyConnected_of_hasDiamLeFour {V : Type*} {G : OrientedGraph V}
    (hDiam4 : HasDiamLeFour G) : StronglyConnected G := by
  have h2 : ∀ {a b : V}, HasWalkLeTwo G a b → Relation.ReflTransGen G.adj a b := by
    rintro a b (rfl | hab | ⟨w, haw, hwb⟩)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hab
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single haw) hwb
  intro x y
  rcases hDiam4 x y with ⟨m, hxm, hmy⟩
  exact (h2 hxm).trans (h2 hmy)

/-! ### Certified Diameter-4 Sharpness Witness `S2_n7_diam4_h1_1` (`Fin 7`) -/

/-- Boolean adjacency matrix of the certified 7-vertex sharpness witness `S2_n7_diam4_h1_1`. -/
def sharpN7Adj (u v : Fin 7) : Bool :=
  match u.val with
  | 0 => v.val == 2
  | 1 => v.val == 3 || v.val == 5 || v.val == 6
  | 2 => v.val == 1 || v.val == 6
  | 3 => v.val == 0 || v.val == 4
  | 4 => v.val == 0 || v.val == 2 || v.val == 6
  | 5 => v.val == 0 || v.val == 3
  | _ => v.val == 5

/-- The certified 7-vertex sharpness witness `S2_n7_diam4_h1_1` as an `OrientedGraph (Fin 7)`. -/
def sharpN7Graph : OrientedGraph (Fin 7) where
  adj u v := sharpN7Adj u v = true
  irrefl := by decide
  asymm := by decide

private instance : DecidableRel sharpN7Graph.adj := fun u v =>
  inferInstanceAs (Decidable (sharpN7Adj u v = true))

private def sharpN7Walk2 (u v : Fin 7) : Bool :=
  u == v || sharpN7Adj u v || (List.finRange 7).any (fun w => sharpN7Adj u w && sharpN7Adj w v)

private lemma sharpN7Walk2_sound :
    ∀ u v : Fin 7, sharpN7Walk2 u v = true → HasWalkLeTwo sharpN7Graph u v := by
  dsimp only [HasWalkLeTwo]
  decide

/-- **Sharpness Witness on `Fin 7` (`S2_n7_diam4_h1_1`):**
Dropping `diam ≤ 3` to `diam = 4` breaks the local-tournament and circulant conclusions
immediately, even with strong connectivity, saturation, and twin-freeness all imposed. -/
theorem sharp_n7_diam4_counterexample :
    IsC3Free sharpN7Graph ∧
    IsI3Zero sharpN7Graph ∧
    IsSaturated sharpN7Graph ∧
    IsTwinFree sharpN7Graph ∧
    StronglyConnected sharpN7Graph ∧
    HasDiamLeFour sharpN7Graph ∧
    ¬ HasDiamLeThree sharpN7Graph ∧
    ¬ IsLocalTournament sharpN7Graph := by
  have hC3 : IsC3Free sharpN7Graph := by dsimp only [IsC3Free]; decide
  have hI3 : IsI3Zero sharpN7Graph := by dsimp only [IsI3Zero, NonEdge]; decide
  have hSat : IsSaturated sharpN7Graph := by dsimp only [IsSaturated, NonEdge]; decide
  have hTF : IsTwinFree sharpN7Graph := by dsimp only [IsTwinFree]; decide
  have hDiam4Bool : ∀ x y : Fin 7, ∃ m : Fin 7,
      sharpN7Walk2 x m = true ∧ sharpN7Walk2 m y = true := by decide
  have hDiam4 : HasDiamLeFour sharpN7Graph := fun x y => by
    rcases hDiam4Bool x y with ⟨m, hm1, hm2⟩
    exact ⟨m, sharpN7Walk2_sound x m hm1, sharpN7Walk2_sound m y hm2⟩
  have hSC : StronglyConnected sharpN7Graph := stronglyConnected_of_hasDiamLeFour hDiam4
  have hNotDiam3 : ¬ HasDiamLeThree sharpN7Graph := by
    intro h
    have h04 : ¬ (sharpN7Graph.adj 0 4 ∨
        (∃ w : Fin 7, sharpN7Graph.adj 0 w ∧ sharpN7Graph.adj w 4) ∨
        (∃ p q : Fin 7, sharpN7Graph.adj 0 p ∧ sharpN7Graph.adj p q ∧ sharpN7Graph.adj q 4)) := by
      decide
    exact h04 (h 0 4 (by decide))
  have hNotLT : ¬ IsLocalTournament sharpN7Graph := by
    intro h
    have hcherry : ¬ (sharpN7Graph.adj 3 6 ∨ sharpN7Graph.adj 6 3) := by decide
    exact hcherry (h.1 1 3 6 (by decide) (by decide) (by decide))
  exact ⟨hC3, hI3, hSat, hTF, hSC, hDiam4, hNotDiam3, hNotLT⟩

/-! ### Certified Diameter-4, `H¹ = 0` Sharpness Witness `S4_n9_diam4_h1_0` (`Fin 9`) -/

/-- Boolean adjacency matrix of the certified 9-vertex sharpness witness `S4_n9_diam4_h1_0`. -/
def sharpN9Adj (u v : Fin 9) : Bool :=
  match u.val with
  | 0 => v.val == 2 || v.val == 4 || v.val == 5 || v.val == 7
  | 1 => v.val == 3 || v.val == 5
  | 2 => v.val == 1 || v.val == 5
  | 3 => v.val == 0 || v.val == 4 || v.val == 5
  | 4 => v.val == 6 || v.val == 7
  | 5 => v.val == 4
  | 6 => v.val == 1 || v.val == 2 || v.val == 8
  | 7 => v.val == 1 || v.val == 2 || v.val == 6
  | _ => v.val == 0 || v.val == 1 || v.val == 2 || v.val == 3 || v.val == 5

/-- The certified 9-vertex sharpness witness `S4_n9_diam4_h1_0` as an `OrientedGraph (Fin 9)`. -/
def sharpN9Graph : OrientedGraph (Fin 9) where
  adj u v := sharpN9Adj u v = true
  irrefl := by decide
  asymm := by decide

private instance : DecidableRel sharpN9Graph.adj := fun u v =>
  inferInstanceAs (Decidable (sharpN9Adj u v = true))

private def sharpN9Walk2 (u v : Fin 9) : Bool :=
  u == v || sharpN9Adj u v || (List.finRange 9).any (fun w => sharpN9Adj u w && sharpN9Adj w v)

private lemma sharpN9Walk2_sound :
    ∀ u v : Fin 9, sharpN9Walk2 u v = true → HasWalkLeTwo sharpN9Graph u v := by
  dsimp only [HasWalkLeTwo]
  decide

private lemma sharpN9_all_cocycles_coboundary (ϕ : Cocycle sharpN9Graph) :
    ϕ ∈ Coboundary sharpN9Graph := by
  have h80 : sharpN9Graph.adj 8 0 := by decide
  have h81 : sharpN9Graph.adj 8 1 := by decide
  have h82 : sharpN9Graph.adj 8 2 := by decide
  have h83 : sharpN9Graph.adj 8 3 := by decide
  have h85 : sharpN9Graph.adj 8 5 := by decide
  have h68 : sharpN9Graph.adj 6 8 := by decide
  have h46 : sharpN9Graph.adj 4 6 := by decide
  have h47 : sharpN9Graph.adj 4 7 := by decide
  have h76 : sharpN9Graph.adj 7 6 := by decide
  have h61 : sharpN9Graph.adj 6 1 := by decide
  have h62 : sharpN9Graph.adj 6 2 := by decide
  have h71 : sharpN9Graph.adj 7 1 := by decide
  have h72 : sharpN9Graph.adj 7 2 := by decide
  have h02 : sharpN9Graph.adj 0 2 := by decide
  have h05 : sharpN9Graph.adj 0 5 := by decide
  have h13 : sharpN9Graph.adj 1 3 := by decide
  have h15 : sharpN9Graph.adj 1 5 := by decide
  have h21 : sharpN9Graph.adj 2 1 := by decide
  have h25 : sharpN9Graph.adj 2 5 := by decide
  have h30 : sharpN9Graph.adj 3 0 := by decide
  have h35 : sharpN9Graph.adj 3 5 := by decide
  have h07 : sharpN9Graph.adj 0 7 := by decide
  have h04 : sharpN9Graph.adj 0 4 := by decide
  have h54 : sharpN9Graph.adj 5 4 := by decide
  have h34 : sharpN9Graph.adj 3 4 := by decide
  let g : Fin 9 → ℚ := fun x =>
    match x with
    | 0 => ϕ.1 ⟨(8, 0), h80⟩
    | 1 => ϕ.1 ⟨(8, 1), h81⟩
    | 2 => ϕ.1 ⟨(8, 2), h82⟩
    | 3 => ϕ.1 ⟨(8, 3), h83⟩
    | 4 => -ϕ.1 ⟨(6, 8), h68⟩ - ϕ.1 ⟨(4, 6), h46⟩
    | 5 => ϕ.1 ⟨(8, 5), h85⟩
    | 6 => -ϕ.1 ⟨(6, 8), h68⟩
    | 7 => -ϕ.1 ⟨(6, 8), h68⟩ - ϕ.1 ⟨(4, 6), h46⟩ + ϕ.1 ⟨(4, 7), h47⟩
    | 8 => 0
  have eq80 : g 0 - g 8 = ϕ.1 ⟨(8, 0), h80⟩ := by dsimp [g]; ring
  have eq81 : g 1 - g 8 = ϕ.1 ⟨(8, 1), h81⟩ := by dsimp [g]; ring
  have eq82 : g 2 - g 8 = ϕ.1 ⟨(8, 2), h82⟩ := by dsimp [g]; ring
  have eq83 : g 3 - g 8 = ϕ.1 ⟨(8, 3), h83⟩ := by dsimp [g]; ring
  have eq85 : g 5 - g 8 = ϕ.1 ⟨(8, 5), h85⟩ := by dsimp [g]; ring
  have eq68 : g 8 - g 6 = ϕ.1 ⟨(6, 8), h68⟩ := by dsimp [g]; ring
  have eq46 : g 6 - g 4 = ϕ.1 ⟨(4, 6), h46⟩ := by dsimp [g]; ring
  have eq47 : g 7 - g 4 = ϕ.1 ⟨(4, 7), h47⟩ := by dsimp [g]; ring
  have eq76 : g 6 - g 7 = ϕ.1 ⟨(7, 6), h76⟩ := by
    have t := ϕ.2 4 7 6 h47 h76 h46; dsimp [g] at *; linarith
  have eq61 : g 1 - g 6 = ϕ.1 ⟨(6, 1), h61⟩ := by
    have t := ϕ.2 6 8 1 h68 h81 h61; dsimp [g] at *; linarith
  have eq62 : g 2 - g 6 = ϕ.1 ⟨(6, 2), h62⟩ := by
    have t := ϕ.2 6 8 2 h68 h82 h62; dsimp [g] at *; linarith
  have eq71 : g 1 - g 7 = ϕ.1 ⟨(7, 1), h71⟩ := by
    have t := ϕ.2 7 6 1 h76 h61 h71; linarith [eq76, eq61]
  have eq72 : g 2 - g 7 = ϕ.1 ⟨(7, 2), h72⟩ := by
    have t := ϕ.2 7 6 2 h76 h62 h72; linarith [eq76, eq62]
  have eq02 : g 2 - g 0 = ϕ.1 ⟨(0, 2), h02⟩ := by
    have t := ϕ.2 8 0 2 h80 h02 h82; dsimp [g] at *; linarith
  have eq05 : g 5 - g 0 = ϕ.1 ⟨(0, 5), h05⟩ := by
    have t := ϕ.2 8 0 5 h80 h05 h85; dsimp [g] at *; linarith
  have eq13 : g 3 - g 1 = ϕ.1 ⟨(1, 3), h13⟩ := by
    have t := ϕ.2 8 1 3 h81 h13 h83; dsimp [g] at *; linarith
  have eq15 : g 5 - g 1 = ϕ.1 ⟨(1, 5), h15⟩ := by
    have t := ϕ.2 8 1 5 h81 h15 h85; dsimp [g] at *; linarith
  have eq21 : g 1 - g 2 = ϕ.1 ⟨(2, 1), h21⟩ := by
    have t := ϕ.2 8 2 1 h82 h21 h81; dsimp [g] at *; linarith
  have eq25 : g 5 - g 2 = ϕ.1 ⟨(2, 5), h25⟩ := by
    have t := ϕ.2 8 2 5 h82 h25 h85; dsimp [g] at *; linarith
  have eq30 : g 0 - g 3 = ϕ.1 ⟨(3, 0), h30⟩ := by
    have t := ϕ.2 8 3 0 h83 h30 h80; dsimp [g] at *; linarith
  have eq35 : g 5 - g 3 = ϕ.1 ⟨(3, 5), h35⟩ := by
    have t := ϕ.2 8 3 5 h83 h35 h85; dsimp [g] at *; linarith
  have eq07 : g 7 - g 0 = ϕ.1 ⟨(0, 7), h07⟩ := by
    have t := ϕ.2 0 7 2 h07 h72 h02; linarith [eq72, eq02]
  have eq04 : g 4 - g 0 = ϕ.1 ⟨(0, 4), h04⟩ := by
    have t := ϕ.2 0 4 7 h04 h47 h07; linarith [eq47, eq07]
  have eq54 : g 4 - g 5 = ϕ.1 ⟨(5, 4), h54⟩ := by
    have t := ϕ.2 0 5 4 h05 h54 h04; linarith [eq05, eq04]
  have eq34 : g 4 - g 3 = ϕ.1 ⟨(3, 4), h34⟩ := by
    have t := ϕ.2 3 0 4 h30 h04 h34; linarith [eq30, eq04]
  have hedge : ∀ (u v : Fin 9) (huv : sharpN9Graph.adj u v),
      g v - g u = ϕ.1 ⟨(u, v), huv⟩ := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd huv (by decide)
      | exact eq80 | exact eq81 | exact eq82 | exact eq83 | exact eq85
      | exact eq68 | exact eq46 | exact eq47 | exact eq76 | exact eq61
      | exact eq62 | exact eq71 | exact eq72 | exact eq02 | exact eq05
      | exact eq13 | exact eq15 | exact eq21 | exact eq25 | exact eq30
      | exact eq35 | exact eq07 | exact eq04 | exact eq54 | exact eq34
  refine ⟨g, ?_⟩
  ext ⟨⟨u, v⟩, huv⟩
  exact hedge u v huv

/-- **Exact Diameter-4 Refutation of Both Substitution and `dim H¹ = 1` (`S4_n9_diam4_h1_0`):**
On `Fin 9`, `sharpN9Graph` is `C₃`-free, `I₃ = 0`, saturated, twin-free, strongly connected, of
exact diameter `4`, fails to be a local tournament, and satisfies
`Module.finrank ℚ (H1 sharpN9Graph) = 0`. -/
theorem sharp_n9_diam4_h1_zero :
    IsC3Free sharpN9Graph ∧
    IsI3Zero sharpN9Graph ∧
    IsSaturated sharpN9Graph ∧
    IsTwinFree sharpN9Graph ∧
    StronglyConnected sharpN9Graph ∧
    HasDiamLeFour sharpN9Graph ∧
    ¬ HasDiamLeThree sharpN9Graph ∧
    ¬ IsLocalTournament sharpN9Graph ∧
    Module.finrank ℚ (H1 sharpN9Graph) = 0 := by
  have hC3 : IsC3Free sharpN9Graph := by dsimp only [IsC3Free]; decide
  have hI3 : IsI3Zero sharpN9Graph := by dsimp only [IsI3Zero, NonEdge]; decide
  have hSat : IsSaturated sharpN9Graph := by dsimp only [IsSaturated, NonEdge]; decide
  have hTF : IsTwinFree sharpN9Graph := by dsimp only [IsTwinFree]; decide
  have hDiam4Bool : ∀ x y : Fin 9, ∃ m : Fin 9,
      sharpN9Walk2 x m = true ∧ sharpN9Walk2 m y = true := by decide
  have hDiam4 : HasDiamLeFour sharpN9Graph := fun x y => by
    rcases hDiam4Bool x y with ⟨m, hm1, hm2⟩
    exact ⟨m, sharpN9Walk2_sound x m hm1, sharpN9Walk2_sound m y hm2⟩
  have hSC : StronglyConnected sharpN9Graph := stronglyConnected_of_hasDiamLeFour hDiam4
  have hNotDiam3 : ¬ HasDiamLeThree sharpN9Graph := by
    intro h
    have h18 : ¬ (sharpN9Graph.adj 1 8 ∨
        (∃ w : Fin 9, sharpN9Graph.adj 1 w ∧ sharpN9Graph.adj w 8) ∨
        (∃ p q : Fin 9, sharpN9Graph.adj 1 p ∧ sharpN9Graph.adj p q ∧ sharpN9Graph.adj q 8)) := by
      decide
    exact h18 (h 1 8 (by decide))
  have hNotLT : ¬ IsLocalTournament sharpN9Graph := by
    intro h
    have hcherry : ¬ (sharpN9Graph.adj 2 4 ∨ sharpN9Graph.adj 4 2) := by decide
    exact hcherry (h.1 0 2 4 (by decide) (by decide) (by decide))
  have hH1 : Module.finrank ℚ (H1 sharpN9Graph) = 0 := by
    have : Subsingleton (H1 sharpN9Graph) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with
      | _ ϕ =>
        induction y using Submodule.Quotient.induction_on with
        | _ ψ =>
          rw [Submodule.Quotient.eq]
          exact Submodule.sub_mem _ (sharpN9_all_cocycles_coboundary ϕ)
            (sharpN9_all_cocycles_coboundary ψ)
    exact Module.finrank_zero_of_subsingleton
  exact ⟨hC3, hI3, hSat, hTF, hSC, hDiam4, hNotDiam3, hNotLT, hH1⟩

end ExternalTwinsAndSharpness

/-! ## Axiom Verification Guards for All Public Theorems -/

/-- info: 'I3ZeroRigidity.helper_c4_diagonals' does not depend on any axioms -/
#guard_msgs in
#print axioms helper_c4_diagonals

/-- info: 'I3ZeroRigidity.helper_i3_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms helper_i3_trichotomy

/-- info: 'I3ZeroRigidity.isC4Covered_of_diamLeThree' does not depend on any axioms -/
#guard_msgs in
#print axioms isC4Covered_of_diamLeThree

/-- info: 'I3ZeroRigidity.hasEdge_of_diamLeThree_nontrivial' does not depend on any axioms -/
#guard_msgs in
#print axioms hasEdge_of_diamLeThree_nontrivial

/-- info: 'I3ZeroRigidity.outNbhd_isTournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outNbhd_isTournament

/-- info: 'I3ZeroRigidity.inNbhd_isTournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inNbhd_isTournament

/-- info: 'I3ZeroRigidity.isLocalTournament_of_c3Free_i3Zero_c4Covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isLocalTournament_of_c3Free_i3Zero_c4Covered

/-- info: 'I3ZeroRigidity.stronglyConnected_of_c4Covered_i3Zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stronglyConnected_of_c4Covered_i3Zero

/-- info: 'I3ZeroRigidity.existsUnique_source_of_c3Free_tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_source_of_c3Free_tournament

/-- info: 'I3ZeroRigidity.existsUnique_sink_of_c3Free_tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_sink_of_c3Free_tournament

/-- info: 'I3ZeroRigidity.succ_single_orbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms succ_single_orbit

/-- info: 'I3ZeroRigidity.exists_roundLift_of_c3Free_localTournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_roundLift_of_c3Free_localTournament

/-- info: 'I3ZeroRigidity.lift_iter3_le_of_c3Free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_iter3_le_of_c3Free

/-- info: 'I3ZeroRigidity.lift_iter3_ge_of_c4Covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_iter3_ge_of_c4Covered

/-- info: 'I3ZeroRigidity.lift_eq_add_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lift_eq_add_const

/-- info: 'I3ZeroRigidity.i3Zero_c4Covered_iso_circulant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i3Zero_c4Covered_iso_circulant

/-- info: 'I3ZeroRigidity.i3Zero_diamLeThree_iso_circulant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i3Zero_diamLeThree_iso_circulant

/-- info: 'I3ZeroRigidity.circulant_isSaturated_and_diamLeThree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circulant_isSaturated_and_diamLeThree

/-- info: 'I3ZeroRigidity.circulant_h1_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circulant_h1_finrank_eq_one

/-- info: 'I3ZeroRigidity.i3Zero_c4Covered_h1_finrank_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i3Zero_c4Covered_h1_finrank_eq_one

/-- info: 'I3ZeroRigidity.circulant_m3_sum_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circulant_m3_sum_eq_zero

/-- info: 'I3ZeroRigidity.i3Zero_c4Covered_weighted_snc3_and_ch3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i3Zero_c4Covered_weighted_snc3_and_ch3

/-- info: 'I3ZeroRigidity.diam_ge_four_of_extTwins' does not depend on any axioms -/
#guard_msgs in
#print axioms diam_ge_four_of_extTwins

/-- info: 'I3ZeroRigidity.sharp_n7_diam4_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp_n7_diam4_counterexample

/-- info: 'I3ZeroRigidity.sharp_n9_diam4_h1_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp_n9_diam4_h1_zero

end I3ZeroRigidity

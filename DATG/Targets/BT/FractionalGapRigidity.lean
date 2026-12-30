/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.CyclePacking
import DATG.Core.DirectedConnectivity
import DATG.Core.LovaszTheta
import DATG.Targets.BT
import Mathlib.Tactic

/-!
# DATG.Targets.BT.FractionalGapRigidity — Fractional Gap Above `2p* = d + 1`, Unique Binary Dual, Exact Integral Rounding, SDP Equality, & 2-Vertex-Strong Rigidity

Formalizes **Astra #131 Front 3 Section B4**:

1. **Section 1 — Minimal Full Sets, Out-Boundary Submodularity, Tight Closure, & Fan Linkages:**
   - Full sets `IsFullSet D r Q` (`∀ Y ≠ ∅, |∂^+ Y| + |Y ∩ Q| ≥ r`), tight sets `IsTightSet`,
     submodularity of `outBoundary`, tight intersection/union closure, exact cardinality `|Q| = r`
     of minimal full sets under `z(V) < r + 2`, and Menger fan linkages `exists_fan_of_fullSet`.
2. **Section 2 — Exact Missed-Mass Identity, Walk Costs, Row Estimate, & Target-Swap Stability:**
   - Exact missed-mass + closed-walk slack identity summing to `λ = r * z(V) - r * (r + 1)`.
   - Simplicity of paired fan walks (`λ < 2`), minimum tail/inclusive walk costs `minTailCost` /
     `minInclCost`, two-way distance bounds `2 ≤ D(p, q) + D(q, p) ≤ 2 + λ`, exact row estimate,
     and target-swap stability `|L(p, q) - L(p, y)| ≤ λ`.
3. **Section 3 — Two-Large-Prices Lemma (`two_large_prices`):**
   - Individual vertex cap `z_v ≤ 1 + ε`, minimal tight set replacement & fan confinement,
     `t ≥ 2` case and `t = 1` auxiliary DAG sink analysis yielding two distinct vertices of price
     `≥ 1 - 9 * λ`.
4. **Section 4 — Inductive Peeling to Final DAG, Three-Way Gap Equivalence, & Unique Binary Dual:**
   - Explicit threshold `gapEta d = 1 / (10 * d^2 * (1 + 18 * d)^((d + 1) / 2))`.
   - Parity-aware peeling deleting 2 vertices at even `r` and 1 at odd `r` (never visiting `r = 1`),
     earliest common exterior descendant `x ∈ F`, Menger linkage to `{u, v}` inside `F`,
     **Main Three-Way Equivalence** (`bt_fractional_gap_rigidity_equiv`), and
     **Unique Binary Optimal Price** (`unique_binary_optimal_price`).
5. **Section 5 — Simultaneous Disjoint Root Paths, Exact Integral Rounding, SDP Equality, &
   `s`-Vertex-Strong Rigidity:**
   - Pairwise disjoint exterior root paths `exists_disjoint_root_paths`.
   - Exact integral rounding `vcycNum D = (d + 1) / 2` and `fvsNum D = d`
     (`exact_integral_rounding_at_floor`), closing integral Bermond–Thomassen at `d = 2k - 1` on
     the entire fractional band `2 * nuCycStar D ≤ 2k + gapEta (2k - 1)`.
   - Exact SDP equality `ϑ' = ϑ = p* = (d + 1) / 2` via `L(K_{d+1})` for `d ≥ 3` (and `= 1` for
     `d = 2`).
   - `s`-vertex-strong lower bound `|W| ≥ d + s` for proper double-hitting sets and 2-vertex-strong
     complete bidirected rigidity (`twoVertexStrong_equality_is_completeBidir`).
-/

namespace DATG.Targets.BT.FractionalGapRigidity

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.CyclePacking
open DATG.Core.DirectedConnectivity
open DATG.Core.LovaszTheta
open DATG.Targets.BT

/-! ## Section 1: Minimal Full Sets, Submodularity of Out-Boundary, Tight Closure, & Fan Linkages -/

section FullSetsAndFans

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vertex subset `Q` is `r`-full in `D` if every nonempty `Y ⊆ V` satisfies
`|∂^+ Y| + |Y ∩ Q| ≥ r`. -/
def IsFullSet (D : Digraph V) (r : ℕ) (Q : Finset V) : Prop :=
  ∀ Y : Finset V, Y.Nonempty → r ≤ (outBoundary D Y).card + (Y ∩ Q).card

/-- A vertex subset `Y` is tight for `(D, r, Q)` if `Y` is nonempty and achieves equality
`|∂^+ Y| + |Y ∩ Q| = r`. -/
def IsTightSet (D : Digraph V) (r : ℕ) (Q Y : Finset V) : Prop :=
  Y.Nonempty ∧ (outBoundary D Y).card + (Y ∩ Q).card = r

/-- Out-boundary submodularity on finite digraphs. -/
theorem outBoundary_submodular_card (D : Digraph V) (X Y : Finset V) :
    (outBoundary D (X ∩ Y)).card + (outBoundary D (X ∪ Y)).card ≤
      (outBoundary D X).card + (outBoundary D Y).card := by
  have h := outBoundary_submodular D X Y
  omega

/-- The full vertex set `Finset.univ` is `r`-full whenever `δ^+(D) ≥ r`. -/
lemma isFullSet_univ {D : Digraph V} {r : ℕ} (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) :
    IsFullSet D r Finset.univ := by
  intro Y ⟨y, hyY⟩
  let N : Finset V := Finset.univ.filter fun w => D.adj y w
  have hsub : insert y N ⊆ Y ∪ outBoundary D Y := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwN
    · exact Finset.mem_union_left _ hyY
    · by_cases hwY : w ∈ Y
      · exact Finset.mem_union_left _ hwY
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hwY⟩)
        rw [Digraph.mem_outN]
        exact ⟨y, hyY, (Finset.mem_filter.mp hwN).2⟩
  have hy_notN : y ∉ N := by simp [N, D.loopless y]
  have hle := Finset.card_le_card hsub
  have hdisj : Disjoint Y (outBoundary D Y) := Finset.disjoint_sdiff
  rw [Finset.card_insert_of_notMem hy_notN, Finset.card_union_of_disjoint hdisj] at hle
  have hr : r ≤ N.card := hdeg y
  rw [Finset.inter_univ]
  omega

/-- Any `r`-full set in a nonempty digraph has cardinality at least `r`. -/
lemma card_ge_of_isFullSet [Nonempty V] {D : Digraph V} {r : ℕ} {Q : Finset V}
    (hfull : IsFullSet D r Q) : r ≤ Q.card := by
  have h := hfull Finset.univ Finset.univ_nonempty
  have hb : outBoundary D Finset.univ = ∅ := by
    ext x; simp [outBoundary]
  rw [hb, Finset.card_empty, zero_add, Finset.univ_inter] at h
  exact h

/-- Intersecting tight sets have tight union and tight intersection. -/
lemma isTightSet_union_and_inter {D : Digraph V} {r : ℕ} {Q X Y : Finset V}
    (hfull : IsFullSet D r Q) (hX : IsTightSet D r Q X) (hY : IsTightSet D r Q Y)
    (hinter : (X ∩ Y).Nonempty) :
    IsTightSet D r Q (X ∪ Y) ∧ IsTightSet D r Q (X ∩ Y) := by
  have hsub := outBoundary_submodular_card D X Y
  have hmod : ((X ∪ Y) ∩ Q).card + ((X ∩ Y) ∩ Q).card = (X ∩ Q).card + (Y ∩ Q).card := by
    rw [Finset.union_inter_distrib_right]
    have heq : (X ∩ Y) ∩ Q = (X ∩ Q) ∩ (Y ∩ Q) := by ext v; simp [and_left_comm]
    rw [heq]
    exact Finset.card_union_add_card_inter (X ∩ Q) (Y ∩ Q)
  have hu_ne : (X ∪ Y).Nonempty := hX.1.mono Finset.subset_union_left
  have hu_ge := hfull (X ∪ Y) hu_ne
  have hi_ge := hfull (X ∩ Y) hinter
  have hXt := hX.2
  have hYt := hY.2
  exact ⟨⟨hu_ne, by omega⟩, ⟨hinter, by omega⟩⟩

/-- Every element of an inclusion-minimal `r`-full set belongs to a tight set. -/
lemma exists_tight_mem_of_minimal_full {D : Digraph V} {r : ℕ} {Q : Finset V}
    (hfull : IsFullSet D r Q) (hmin : ∀ x ∈ Q, ¬ IsFullSet D r (Q.erase x))
    {x : V} (hxQ : x ∈ Q) :
    ∃ Y : Finset V, IsTightSet D r Q Y ∧ x ∈ Y := by
  have hnot := hmin x hxQ
  unfold IsFullSet at hnot
  push Not at hnot
  obtain ⟨Y, hYne, hYlt⟩ := hnot
  have hYge := hfull Y hYne
  have hxY : x ∈ Y := by
    by_contra hnx
    have heq : Y ∩ Q.erase x = Y ∩ Q := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hy, _, hyQ⟩ => ⟨hy, hyQ⟩, fun ⟨hy, hyQ⟩ => ⟨hy, fun h => hnx (h ▸ hy), hyQ⟩⟩
    rw [heq] at hYlt
    omega
  have hcard_er : (Y ∩ Q.erase x).card + 1 = (Y ∩ Q).card := by
    have heq : Y ∩ Q.erase x = (Y ∩ Q).erase x := by
      ext y; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
    rw [heq]
    exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hxY, hxQ⟩)
  exact ⟨Y, ⟨hYne, by omega⟩, hxY⟩

/-- Every inclusion-minimal `r`-full set has exact cardinality `r` whenever `r ≥ 1`, `δ^+(D) ≥ r`,
and `D` has a feasible cycle price of total mass `< r + 2`. -/
theorem minimal_fullSet_card_eq [Nonempty V] {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) (hsum : ∑ v : V, z v < (r : ℝ) + 2)
    {Q : Finset V} (hfull : IsFullSet D r Q) (hmin : ∀ x ∈ Q, ¬ IsFullSet D r (Q.erase x)) :
    Q.card = r := by
  have hQge : r ≤ Q.card := card_ge_of_isFullSet hfull
  by_contra hne
  have hQgt : r < Q.card := lt_of_le_of_ne hQge (Ne.symm hne)
  let tightOf : V → Finset (Finset V) := fun x =>
    Finset.univ.filter fun Y => IsTightSet D r Q Y ∧ x ∈ Y
  let M : V → Finset V := fun x => (tightOf x).biUnion id
  have hM_tight : ∀ x ∈ Q, IsTightSet D r Q (M x) ∧ x ∈ M x := by
    intro x hxQ
    obtain ⟨Y₀, hY₀t, hxY₀⟩ := exists_tight_mem_of_minimal_full hfull hmin hxQ
    have hne_fam : (tightOf x).Nonempty :=
      ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ Y₀, hY₀t, hxY₀⟩⟩
    have hbi : ∀ F : Finset (Finset V), F.Nonempty →
        (∀ Y ∈ F, IsTightSet D r Q Y ∧ x ∈ Y) →
        IsTightSet D r Q (F.biUnion id) ∧ x ∈ F.biUnion id := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro h; exact (Finset.not_nonempty_empty h).elim
      | @insert Y s hYs ihs =>
        intro _ hall
        have hYt := hall Y (Finset.mem_insert_self Y s)
        by_cases hs : s = ∅
        · subst hs; simpa using hYt
        · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
          have hst := ihs hsne (fun Y' hY' => hall Y' (Finset.mem_insert_of_mem hY'))
          rw [Finset.biUnion_insert, id_eq]
          exact ⟨(isTightSet_union_and_inter hfull hYt.1 hst.1
            ⟨x, Finset.mem_inter.mpr ⟨hYt.2, hst.2⟩⟩).1, Finset.mem_union_left _ hYt.2⟩
    exact hbi (tightOf x) hne_fam (fun Y hY => (Finset.mem_filter.mp hY).2)
  have hM_max : ∀ x ∈ Q, ∀ Y : Finset V, IsTightSet D r Q Y → x ∈ Y → Y ⊆ M x := by
    intro x _ Y hYt hxY
    exact Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hYt, hxY⟩)
  let fam : Finset (Finset V) := Q.image M
  have hfam_disj : Set.PairwiseDisjoint (fam : Set (Finset V)) id := by
    intro A hA B hB hneAB
    change Disjoint A B
    by_contra hnot
    rw [Finset.not_disjoint_iff] at hnot
    obtain ⟨w, hwA, hwB⟩ := hnot
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
    obtain ⟨y, hyQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
    have hUt := (isTightSet_union_and_inter hfull (hM_tight x hxQ).1 (hM_tight y hyQ).1
      ⟨w, Finset.mem_inter.mpr ⟨hwA, hwB⟩⟩).1
    have h1 := hM_max x hxQ _ hUt (Finset.mem_union_left _ (hM_tight x hxQ).2)
    have h2 := hM_max y hyQ _ hUt (Finset.mem_union_right _ (hM_tight y hyQ).2)
    exact hneAB (Finset.Subset.antisymm (Finset.subset_union_left.trans h2)
      (Finset.subset_union_right.trans h1))
  have hfam_each : ∀ Y ∈ fam, (((Y ∩ Q).card : ℝ) + 1) ≤ ∑ v ∈ Y, z v := by
    intro Y hY
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hY
    have hYt := (hM_tight x hxQ).1
    have hxM := (hM_tight x hxQ).2
    let rY : ℕ := (M x ∩ Q).card
    have hrY_pos : 1 ≤ rY := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxM, hxQ⟩⟩
    have hdegY : ∀ u ∈ M x, rY ≤ ((M x).filter fun w => D.adj u w).card := by
      intro u huM
      have hsub : (Finset.univ.filter fun w => D.adj u w) ⊆
          ((M x).filter fun w => D.adj u w) ∪ outBoundary D (M x) := by
        intro w hw
        have huw : D.adj u w := (Finset.mem_filter.mp hw).2
        by_cases hwM : w ∈ M x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwM, huw⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨(D.mem_outN).mpr ⟨u, huM, huw⟩, hwM⟩)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hdu := hdeg u
      have hteq := hYt.2
      change r ≤ (Finset.univ.filter fun w => D.adj u w).card at hdu
      dsimp only [rY]
      omega
    exact ai_yi_cycle_price_on D hz (M x) rY hYt.1 hrY_pos hdegY
  have hsum_Q : ∑ Y ∈ fam, (Y ∩ Q).card = Q.card := by
    have hdisjQ : Set.PairwiseDisjoint (fam : Set (Finset V)) (fun Y => Y ∩ Q) := by
      intro A hA B hB hneAB
      exact (hfam_disj hA hB hneAB).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisjQ]
    congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, _, hxQ⟩; exact hxQ
    · intro hxQ
      exact ⟨M x, Finset.mem_image.mpr ⟨x, hxQ, rfl⟩, (hM_tight x hxQ).2, hxQ⟩
  have hfam_pos : 1 ≤ fam.card :=
    Finset.card_pos.mpr (Finset.Nonempty.image (Finset.card_pos.mp (by omega)) M)
  have hsum_z : ∑ Y ∈ fam, ∑ v ∈ Y, z v ≤ ∑ v : V, z v := by
    have hbi_eq : ∑ v ∈ fam.biUnion id, z v = ∑ Y ∈ fam, ∑ v ∈ Y, z v :=
      Finset.sum_biUnion hfam_disj
    rw [← hbi_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hz.1 v)
  have hbound : ∑ Y ∈ fam, (((Y ∩ Q).card : ℝ) + 1) ≤ ∑ Y ∈ fam, ∑ v ∈ Y, z v :=
    Finset.sum_le_sum hfam_each
  have hbound_eval : ∑ Y ∈ fam, (((Y ∩ Q).card : ℝ) + 1) = (Q.card : ℝ) + (fam.card : ℝ) := by
    rw [Finset.sum_add_distrib, ← Nat.cast_sum, hsum_Q, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hnat : r + 2 ≤ Q.card + fam.card := by omega
  have hreal : (r : ℝ) + 2 ≤ (Q.card : ℝ) + (fam.card : ℝ) := by exact_mod_cast hnat
  linarith

/-- Existence of a minimum-cardinality (hence inclusion-minimal) `r`-full set. -/
lemma exists_minimal_fullSet {D : Digraph V} {r : ℕ}
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v) :
    ∃ Q : Finset V, IsFullSet D r Q ∧ ∀ x ∈ Q, ¬ IsFullSet D r (Q.erase x) := by
  let fulls : Finset (Finset V) := Finset.univ.filter (IsFullSet D r)
  have hne : fulls.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isFullSet_univ hdeg⟩⟩
  obtain ⟨Q, hQmem, hQmin⟩ := fulls.exists_min_image Finset.card hne
  refine ⟨Q, (Finset.mem_filter.mp hQmem).2, fun x hxQ hf => ?_⟩
  have hle := hQmin (Q.erase x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
  have hlt := Finset.card_erase_lt_of_mem hxQ
  omega

omit [Fintype V] [DecidableEq V] in
/-- Helper: simple `(A, B)`-path extraction from a directed `(A, B)`-walk via `DirectedConnectivity`. -/
lemma exists_abPath_of_walk {D : Digraph V} {A B : Finset V} {w : List V}
    (hne : w ≠ []) (hw : IsWalk D w) (hhead : w.head hne ∈ A) (hlast : w.getLast hne ∈ B) :
    ∃ p : List V, IsABPath D A B p ∧ ∀ v ∈ p, v ∈ w := by
  have hw' : IsDirWalk D w := (isDirWalk_iff_cyclePacking_isWalk D w).mpr hw
  obtain ⟨p, ⟨hpne, hpnd, hpw, hph, hpl⟩, hpsub⟩ := walk_to_simple_path hne hw'
  exact ⟨p, ⟨hpne, hpnd, (isDirWalk_iff_cyclePacking_isWalk D p).mp hpw,
    hph.symm ▸ hhead, hpl.symm ▸ hlast⟩, hpsub⟩

/-- **Menger Fan Linkage for Full `r`-Sets:**
For every `r`-full set `Q` of cardinality `r` in a digraph with `δ^+(D) ≥ r`, there is a family
of fan paths `F : V → V → List V` indexed by `p, q ∈ Q` such that:
- `F p q` is a nonempty simple directed path starting at an out-neighbor of `p` and ending at `q`,
- for each fixed `p ∈ Q`, the paths `F p q` (`q ∈ Q`) are pairwise vertex-disjoint, and
- the interior `(F p q).dropLast` of every fan path lies strictly outside `Q`. -/
theorem exists_fan_of_fullSet {D : Digraph V} {r : ℕ}
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {Q : Finset V} (hfull : IsFullSet D r Q) (hcard : Q.card = r) :
    ∃ F : V → V → List V,
      (∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
        (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q) ∧
      (∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂) ∧
      (∀ p ∈ Q, ∀ q ∈ Q, ∀ v ∈ (F p q).dropLast, v ∉ Q) := by
  have hlinkage : ∀ A : Finset V, A.card = r → ∃ L : Fin r → List V, IsLinkage D A Q r L := by
    intro A hAcard
    apply directed_menger D A Q r
    intro W hWsep
    by_contra hWlt
    push Not at hWlt
    have hAW_ne : (A \ W).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter A W
      have hinter : (A ∩ W).card ≤ W.card := Finset.card_le_card Finset.inter_subset_right
      omega
    let Dminus : Digraph V :=
      { adj := fun x y => D.adj x y ∧ x ∉ W ∧ y ∉ W
        loopless := fun x h => D.loopless x h.1 }
    let Y : Finset V := Finset.univ.filter fun v =>
      v ∉ W ∧ ∃ a ∈ A \ W, Relation.ReflTransGen Dminus.adj a v
    have hYne : Y.Nonempty := by
      obtain ⟨a, ha⟩ := hAW_ne
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp ha).2,
        a, ha, Relation.ReflTransGen.refl⟩⟩
    have hY_walk : ∀ a v : V, a ∈ A \ W → Relation.ReflTransGen Dminus.adj a v →
        ∃ w : List V, ∃ hne : w ≠ [], IsWalk D w ∧ w.head hne = a ∧ w.getLast hne = v ∧
          ∀ x ∈ w, x ∉ W := by
      intro a v ha hrt
      induction hrt with
      | refl =>
        exact ⟨[a], List.cons_ne_nil _ _, trivial, rfl, rfl, fun x hx => by
          rw [List.mem_singleton.mp hx]; exact (Finset.mem_sdiff.mp ha).2⟩
      | @tail b c _ hbc ih =>
        obtain ⟨w, hne, hw, hh, hl, hnoW⟩ := ih
        have hwD : IsDirWalk D w := (isDirWalk_iff_cyclePacking_isWalk D w).mpr hw
        have hw2 : IsDirWalk D (w ++ [c]) :=
          isDirWalk_append_arc hne (List.cons_ne_nil _ _) hwD trivial (by simpa [hl] using hbc.1)
        refine ⟨w ++ [c], List.append_ne_nil_of_left_ne_nil hne _,
          (isDirWalk_iff_cyclePacking_isWalk D _).mp hw2,
          by rw [List.head_append_of_ne_nil hne, hh], by simp, fun x hx => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxw | rfl
        · exact hnoW x hxw
        · exact hbc.2.2
    have hYQ : Y ∩ Q = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvY, hvQ⟩
      rcases (Finset.mem_filter.mp hvY).2.2 with ⟨a, ha, hrt⟩
      obtain ⟨w, hne, hw, hh, hl, hnoW⟩ := hY_walk a v ha hrt
      obtain ⟨p, hp, hpsub⟩ := exists_abPath_of_walk hne hw
        (hh.symm ▸ (Finset.mem_sdiff.mp ha).1) (hl.symm ▸ hvQ)
      obtain ⟨x, hxp, hxW⟩ := hWsep p hp
      exact hnoW x (hpsub x hxp) hxW
    have hbY : outBoundary D Y ⊆ W := by
      intro v hv
      rcases Finset.mem_sdiff.mp hv with ⟨hvOut, hvNotY⟩
      rcases (D.mem_outN).mp hvOut with ⟨u, huY, huv⟩
      by_contra hvW
      have hu_filt := Finset.mem_filter.mp huY
      rcases hu_filt.2.2 with ⟨a, ha, hrt⟩
      have hrt' : Relation.ReflTransGen Dminus.adj a v :=
        Relation.ReflTransGen.tail hrt ⟨huv, hu_filt.2.1, hvW⟩
      exact hvNotY (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvW, a, ha, hrt'⟩)
    have hfullY := hfull Y hYne
    have hble : (outBoundary D Y).card ≤ W.card := Finset.card_le_card hbY
    rw [hYQ, Finset.card_empty, add_zero] at hfullY
    omega
  have hper_p : ∀ p ∈ Q, ∃ P : V → List V,
      (∀ q ∈ Q, ∃ hne : P q ≠ [], (P q).Nodup ∧ IsWalk D (P q) ∧
        D.adj p ((P q).head hne) ∧ (P q).getLast hne = q) ∧
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ P q₁ → v ∉ P q₂) := by
    intro p _
    obtain ⟨Ap, hAp_sub, hAp_card⟩ := Finset.exists_subset_card_eq (hdeg p)
    obtain ⟨L, hLp, hLd⟩ := hlinkage Ap hAp_card
    let endL : Fin r → {q : V // q ∈ Q} := fun i =>
      ⟨(L i).getLast (hLp i).choose, (hLp i).choose_spec.2.2.2⟩
    have hend_inj : Function.Injective endL := by
      intro i j hij
      by_contra hne
      have hval : (L i).getLast (hLp i).choose = (L j).getLast (hLp j).choose :=
        congrArg Subtype.val hij
      exact hLd i j hne _ (List.getLast_mem _) (by rw [hval]; exact List.getLast_mem _)
    have hend_bij : Function.Bijective endL :=
      (Fintype.bijective_iff_injective_and_card endL).mpr
        ⟨hend_inj, by rw [Fintype.card_fin, Fintype.card_coe, hcard]⟩
    let eQ : {q : V // q ∈ Q} ≃ Fin r := (Equiv.ofBijective endL hend_bij).symm
    let P : V → List V := fun q => if hq : q ∈ Q then L (eQ ⟨q, hq⟩) else []
    refine ⟨P, fun q hqQ => ?_, fun q₁ hq₁ q₂ hq₂ hne v hv₁ hv₂ => ?_⟩
    · dsimp only [P]
      simp only [hqQ, ↓reduceDIte]
      let i := eQ ⟨q, hqQ⟩
      have hne := (hLp i).choose
      have hs := (hLp i).choose_spec
      have hlast : (L i).getLast hne = q :=
        congrArg Subtype.val ((Equiv.ofBijective endL hend_bij).apply_symm_apply ⟨q, hqQ⟩)
      have hadj : D.adj p ((L i).head hne) := (Finset.mem_filter.mp (hAp_sub hs.2.2.1)).2
      exact ⟨hne, hs.1, hs.2.1, hadj, hlast⟩
    · dsimp only [P] at hv₁ hv₂
      simp only [hq₁, hq₂, ↓reduceDIte] at hv₁ hv₂
      have hieq : eQ ⟨q₁, hq₁⟩ ≠ eQ ⟨q₂, hq₂⟩ := fun h =>
        hne (congrArg Subtype.val (eQ.injective h))
      exact hLd _ _ hieq v hv₁ hv₂
  choose P hP_spec hP_disj using hper_p
  let F : V → V → List V := fun p q => if hp : p ∈ Q then P p hp q else []
  have hF_spec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q := by
    intro p hpQ q hqQ
    simpa [F, hpQ] using hP_spec p hpQ q hqQ
  have hF_disj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂ := by
    intro p hpQ q₁ hq₁ q₂ hq₂ hne v hv₁ hv₂
    simp only [F, hpQ, ↓reduceDIte] at hv₁ hv₂
    exact hP_disj p hpQ q₁ hq₁ q₂ hq₂ hne v hv₁ hv₂
  refine ⟨F, hF_spec, hF_disj, fun p hpQ q hqQ v hv hvQ => ?_⟩
  obtain ⟨hne, hnd, _, _, hlast⟩ := hF_spec p hpQ q hqQ
  by_cases hvq : v = q
  · subst hvq
    have hsplit := List.dropLast_append_getLast hne
    rw [hlast] at hsplit
    rw [← hsplit, List.nodup_append] at hnd
    exact hnd.2.2 v hv v (List.mem_singleton_self v) rfl
  · have hv_mem : v ∈ F p q := List.dropLast_subset _ hv
    obtain ⟨hnev, _, _, _, hlastv⟩ := hF_spec p hpQ v hvQ
    have hv_self : v ∈ F p v := by
      have h := List.getLast_mem hnev
      rwa [hlastv] at h
    exact hF_disj p hpQ q hqQ v hvQ (Ne.symm hvq) v hv_mem hv_self

end FullSetsAndFans

/-! ## Section 2: Exact Missed-Mass Identity, Walk Costs, Row Estimate, & Target-Swap Stability -/

section MissedMassAndCosts

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices missed by the fan from `p ∈ Q`. -/
noncomputable def fanMissed (Q : Finset V) (F : V → V → List V) (p : V) : Finset V :=
  Finset.univ \ Q.biUnion fun q => (F p q).toFinset

/-- All vertices missed by a fan lie strictly outside `Q`. -/
lemma fanMissed_disjoint_Q {D : Digraph V} {Q : Finset V} {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    {p : V} (hpQ : p ∈ Q) :
    Disjoint (fanMissed Q F p) Q := by
  rw [Finset.disjoint_left]
  intro v hvM hvQ
  have hnot := (Finset.mem_sdiff.mp hvM).2
  apply hnot
  obtain ⟨hne, _, _, _, hlast⟩ := hspec p hpQ v hvQ
  have hv_self : v ∈ F p v := by
    have h := List.getLast_mem hne
    rwa [hlast] at h
  exact Finset.mem_biUnion.mpr ⟨v, hvQ, List.mem_toFinset.mpr hv_self⟩

/-- Per-row sum decomposition: `∑_{q ∈ Q} price(p, q) + z(missed_p) = z(V)`. -/
lemma fan_row_sum_add_missed {D : Digraph V} {Q : Finset V} {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    (z : V → ℝ) {p : V} (hpQ : p ∈ Q) :
    (∑ q ∈ Q, ((F p q).map z).sum) + (∑ v ∈ fanMissed Q F p, z v) = ∑ v : V, z v := by
  have hterm : ∀ q ∈ Q, ((F p q).map z).sum = ∑ v ∈ (F p q).toFinset, z v := by
    intro q hqQ
    obtain ⟨_, hnd, _, _, _⟩ := hspec p hpQ q hqQ
    exact (List.sum_toFinset z hnd).symm
  rw [Finset.sum_congr rfl hterm]
  have hpw : Set.PairwiseDisjoint (Q : Set V) (fun q => (F p q).toFinset) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    exact hdisj p hpQ q₁ hq₁ q₂ hq₂ hne v (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂)
  rw [← Finset.sum_biUnion hpw]
  have hpart := Finset.sum_sdiff (f := z) (Finset.subset_univ (Q.biUnion fun q => (F p q).toFinset))
  unfold fanMissed
  linarith

omit [Fintype V] in
/-- Self-return closed walk `F p p` has price at least `2`. -/
lemma fan_diag_price_ge_two {D : Digraph V} {Q : Finset V} {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) {p : V} (hpQ : p ∈ Q) :
    (2 : ℝ) ≤ ((F p p).map z).sum := by
  obtain ⟨hne, _, hw, hadj, hlast⟩ := hspec p hpQ p hpQ
  exact closedWalk_price_ge_two hz hne hw (by rw [hlast]; exact hadj)

omit [Fintype V] in
/-- Paired closed walk `F p q ++ F q p` has price at least `2`. -/
lemma fan_pair_price_ge_two {D : Digraph V} {Q : Finset V} {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) :
    (2 : ℝ) ≤ ((F p q).map z).sum + ((F q p).map z).sum := by
  obtain ⟨hne1, _, hw1, hadj1, hlast1⟩ := hspec p hpQ q hqQ
  obtain ⟨hne2, _, hw2, hadj2, hlast2⟩ := hspec q hqQ p hpQ
  have hcat_ne := List.append_ne_nil_of_left_ne_nil hne1 (F q p)
  have hcat_w : IsWalk D (F p q ++ F q p) := (isDirWalk_iff_cyclePacking_isWalk D _).mp
    (isDirWalk_append_arc hne1 hne2 ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hw1)
      ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hw2) (by rw [hlast1]; exact hadj2))
  have hcat_cl : D.adj ((F p q ++ F q p).getLast hcat_ne) ((F p q ++ F q p).head hcat_ne) := by
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hlast2]
    exact hadj1
  have hge := closedWalk_price_ge_two hz hcat_ne hcat_w hcat_cl
  simpa [List.map_append, List.sum_append] using hge

/-- **Exact Missed-Mass Identity:**
`∑_{p ∈ Q} z(missed_p) + ∑_{p ∈ Q} (price(p, p) - 2) + (1/2) * ∑_{p ≠ q ∈ Q} (price(p, q) + price(q, p) - 2)`
`= r * z(V) - r * (r + 1)`. -/
theorem fan_exact_missed_mass_identity {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    {Q : Finset V} (hcard : Q.card = r) {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    (z : V → ℝ) :
    (∑ p ∈ Q, ∑ v ∈ fanMissed Q F p, z v) +
    (∑ p ∈ Q, (((F p p).map z).sum - 2)) +
    (1 / 2 : ℝ) * ∑ p ∈ Q, ∑ q ∈ Q.erase p,
      (((F p q).map z).sum + ((F q p).map z).sum - 2) =
    (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) := by
  let price : V → V → ℝ := fun p q => ((F p q).map z).sum
  have hsum_rows : (∑ p ∈ Q, ∑ q ∈ Q, price p q) + (∑ p ∈ Q, ∑ v ∈ fanMissed Q F p, z v) =
      (r : ℝ) * ∑ v : V, z v := by
    rw [← Finset.sum_add_distrib]
    calc ∑ p ∈ Q, ((∑ q ∈ Q, price p q) + ∑ v ∈ fanMissed Q F p, z v)
        = ∑ _p ∈ Q, ∑ v : V, z v :=
            Finset.sum_congr rfl fun p hp => fan_row_sum_add_missed hspec hdisj z hp
      _ = (r : ℝ) * ∑ v : V, z v := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hsplit : ∑ p ∈ Q, ∑ q ∈ Q, price p q =
      (∑ p ∈ Q, price p p) + ∑ p ∈ Q, ∑ q ∈ Q.erase p, price p q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => (Finset.add_sum_erase Q (price p) hp).symm
  have hsymm : ∑ p ∈ Q, ∑ q ∈ Q.erase p, price p q = ∑ p ∈ Q, ∑ q ∈ Q.erase p, price q p := by
    have h1 : ∀ f : V → V → ℝ,
        ∑ p ∈ Q, ∑ q ∈ Q.erase p, f p q = ∑ p ∈ Q, ∑ q ∈ Q, if q = p then 0 else f p q := by
      intro f
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.add_sum_erase Q (fun q => if q = p then 0 else f p q) hp]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [Finset.ne_of_mem_erase hq]
    rw [h1 price, h1 (fun p q => price q p), Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p = q
    · subst h; simp
    · simp [h, Ne.symm h]
  have hpair_sum : ∑ p ∈ Q, ∑ q ∈ Q.erase p, (price p q + price q p - 2) =
      2 * (∑ p ∈ Q, ∑ q ∈ Q.erase p, price p q) - 2 * (r : ℝ) * ((r : ℝ) - 1) := by
    have hinner : ∀ p ∈ Q,
        ∑ q ∈ Q.erase p, (price p q + price q p - 2) =
          (∑ q ∈ Q.erase p, price p q) + (∑ q ∈ Q.erase p, price q p) -
            ((r - 1 : ℕ) : ℝ) * 2 := by
      intro p hp
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem hp, hcard, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, hcard, nsmul_eq_mul, ← hsymm]
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using (Nat.cast_sub hr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
    rw [hcast]
    ring
  have hdiag_sum : ∑ p ∈ Q, (price p p - 2) = (∑ p ∈ Q, price p p) - 2 * (r : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    ring
  change (∑ p ∈ Q, ∑ v ∈ fanMissed Q F p, z v) +
      (∑ p ∈ Q, (price p p - 2)) +
      (1 / 2 : ℝ) * ∑ p ∈ Q, ∑ q ∈ Q.erase p, (price p q + price q p - 2) = _
  rw [hdiag_sum, hpair_sum]
  linarith

/-- Any single row's missed mass, self-return slack, and incident paired-walk slacks are bounded
above by `λ = r * z(V) - r * (r + 1)`. -/
lemma fan_row_slack_le_lambda {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    {Q : Finset V} (hcard : Q.card = r) {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) {p : V} (hpQ : p ∈ Q) :
    (∑ v ∈ fanMissed Q F p, z v) + (((F p p).map z).sum - 2) +
    ∑ q ∈ Q.erase p, (((F p q).map z).sum + ((F q p).map z).sum - 2) ≤
    (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) := by
  let S_miss := ∑ p' ∈ Q, ∑ v ∈ fanMissed Q F p', z v
  let S_diag := ∑ p' ∈ Q, (((F p' p').map z).sum - 2)
  let pairSlack : V → V → ℝ := fun a b => ((F a b).map z).sum + ((F b a).map z).sum - 2
  have hident := fan_exact_missed_mass_identity hr hcard hspec hdisj z
  have hmiss_le : ∑ v ∈ fanMissed Q F p, z v ≤ S_miss :=
    Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun v _ => hz.1 v) hpQ
  have hdiag_le : ((F p p).map z).sum - 2 ≤ S_diag :=
    Finset.single_le_sum (fun p' hp' => sub_nonneg.mpr (fan_diag_price_ge_two hspec hz hp')) hpQ
  have hpair_nn : ∀ a ∈ Q, ∀ b ∈ Q.erase a, 0 ≤ pairSlack a b := fun a ha b hb =>
    sub_nonneg.mpr (fan_pair_price_ge_two hspec hz ha (Finset.mem_of_mem_erase hb))
  -- Split `∑_{a ∈ Q} ∑_{b ∈ Q.erase a} pairSlack a b` into `a = p`, `b = p`, and remaining terms.
  have hpair_le : 2 * ∑ q ∈ Q.erase p, pairSlack p q ≤
      ∑ a ∈ Q, ∑ b ∈ Q.erase a, pairSlack a b := by
    rw [← Finset.add_sum_erase Q (fun a => ∑ b ∈ Q.erase a, pairSlack a b) hpQ]
    have hrest : ∑ q ∈ Q.erase p, pairSlack p q ≤
        ∑ a ∈ Q.erase p, ∑ b ∈ Q.erase a, pairSlack a b := by
      refine Finset.sum_le_sum fun a ha => ?_
      have haQ : a ∈ Q := Finset.mem_of_mem_erase ha
      have hpa : p ∈ Q.erase a := Finset.mem_erase.mpr ⟨Ne.symm (Finset.ne_of_mem_erase ha), hpQ⟩
      have hsym : pairSlack p a = pairSlack a p := by dsimp only [pairSlack]; ring
      rw [hsym]
      exact Finset.single_le_sum (fun b hb => hpair_nn a haQ b hb) hpa
    linarith
  linarith

/-- Any single paired-walk slack is bounded by `λ`. -/
lemma fan_pair_slack_le_lambda {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    {Q : Finset V} (hcard : Q.card = r) {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q)
    (hpq : p ≠ q) :
    ((F p q).map z).sum + ((F q p).map z).sum - 2 ≤
      (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) := by
  have hrow := fan_row_slack_le_lambda hr hcard hspec hdisj hz hpQ
  have h1 : 0 ≤ ∑ v ∈ fanMissed Q F p, z v := Finset.sum_nonneg fun v _ => hz.1 v
  have h2 : 0 ≤ ((F p p).map z).sum - 2 := sub_nonneg.mpr (fan_diag_price_ge_two hspec hz hpQ)
  have h3 : ((F p q).map z).sum + ((F q p).map z).sum - 2 ≤
      ∑ q' ∈ Q.erase p, (((F p q').map z).sum + ((F q' p).map z).sum - 2) :=
    Finset.single_le_sum (fun q' hq' =>
      sub_nonneg.mpr (fan_pair_price_ge_two hspec hz hpQ (Finset.mem_of_mem_erase hq')))
      (Finset.mem_erase.mpr ⟨Ne.symm hpq, hqQ⟩)
  linarith

omit [Fintype V] in
/-- Splitting a non-duplicate-free closed walk yields two closed walks whose prices sum to the
original walk's price, hence at least `4`. -/
lemma closedWalk_price_ge_four_of_not_nodup {D : Digraph V} {z : V → ℝ}
    (hz : IsFeasibleCyclePrice D z) {w : List V} (hne : w ≠ []) (hnotnd : ¬ w.Nodup)
    (hw : IsWalk D w) (hclose : D.adj (w.getLast hne) (w.head hne)) :
    (4 : ℝ) ≤ (w.map z).sum := by
  obtain ⟨l₁, a, l₂, l₃, rfl⟩ := exists_dup_split_list hnotnd
  have hwD : IsDirWalk D (l₁ ++ a :: l₂ ++ a :: l₃) :=
    (isDirWalk_iff_cyclePacking_isWalk D _).mpr hw
  let c₁ : List V := a :: l₂
  have hc₁_ne : c₁ ≠ [] := List.cons_ne_nil _ _
  have hc₁_full : IsDirWalk D (c₁ ++ [a]) := by
    have hsp : l₁ ++ a :: l₂ ++ a :: l₃ = l₁ ++ ((c₁ ++ [a]) ++ l₃) := by simp [c₁]
    rw [hsp] at hwD
    exact isDirWalk_of_append_left (isDirWalk_of_append_right hwD)
  have hc₁_w : IsWalk D c₁ := (isDirWalk_iff_cyclePacking_isWalk D _).mp (isDirWalk_of_append_left hc₁_full)
  have hc₁_cl : D.adj (c₁.getLast hc₁_ne) (c₁.head hc₁_ne) := by
    have hstep : ∀ {p : List V} (hp : p ≠ []) {x : V},
        IsDirWalk D (p ++ [x]) → D.adj (p.getLast hp) x := by
      intro p
      induction p with
      | nil => intro hp; exact (hp rfl).elim
      | cons u t ihp =>
        intro _ x hwx
        cases t with
        | nil => exact hwx.1
        | cons v rest =>
          simpa [List.getLast_cons (List.cons_ne_nil v rest)] using
            ihp (List.cons_ne_nil v rest) hwx.2
    simpa [c₁] using hstep hc₁_ne hc₁_full
  let c₂ : List V := l₁ ++ a :: l₃
  have hc₂_ne : c₂ ≠ [] := by simp [c₂]
  have hc₂_w : IsWalk D c₂ := by
    have h1 : IsDirWalk D (l₁ ++ [a]) := by
      have hsp : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ [a]) ++ (l₂ ++ a :: l₃) := by simp
      rw [hsp] at hwD
      exact isDirWalk_of_append_left hwD
    have h2 : IsDirWalk D (a :: l₃) := by
      have hsp : l₁ ++ a :: l₂ ++ a :: l₃ = (l₁ ++ a :: l₂) ++ (a :: l₃) := by simp
      rw [hsp] at hwD
      exact isDirWalk_of_append_right hwD
    have hdrop := isDirWalk_dropLast_append (p := l₁ ++ [a]) (q := a :: l₃)
      (by simp) (List.cons_ne_nil _ _) h1 h2 (by simp)
    exact (isDirWalk_iff_cyclePacking_isWalk D _).mp (by simpa [c₂, List.dropLast_concat] using hdrop)
  have hc₂_head : c₂.head hc₂_ne = (l₁ ++ a :: l₂ ++ a :: l₃).head hne := by
    cases l₁ <;> simp [c₂]
  have hc₂_last : c₂.getLast hc₂_ne = (l₁ ++ a :: l₂ ++ a :: l₃).getLast hne := by
    have h1 : (l₁ ++ a :: l₂ ++ a :: l₃).getLast hne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
    have h2 : c₂.getLast hc₂_ne = (a :: l₃).getLast (List.cons_ne_nil _ _) :=
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
    rw [h2, ← h1]
  have hc₂_cl : D.adj (c₂.getLast hc₂_ne) (c₂.head hc₂_ne) := by
    rw [hc₂_last, hc₂_head]; exact hclose
  have hge1 := closedWalk_price_ge_two hz hc₁_ne hc₁_w hc₁_cl
  have hge2 := closedWalk_price_ge_two hz hc₂_ne hc₂_w hc₂_cl
  have hsum_eq : ((l₁ ++ a :: l₂ ++ a :: l₃).map z).sum = (c₁.map z).sum + (c₂.map z).sum := by
    simp only [c₁, c₂, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  linarith

/-- When `λ < 2`, every paired fan walk `F p q ++ F q p` (`p ≠ q`) is duplicate-free, so
`F p q` and `F q p` are vertex-disjoint. -/
lemma fan_paired_walk_nodup {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    {Q : Finset V} (hcard : Q.card = r) {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    (hlam : (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) < 2)
    {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) (hpq : p ≠ q) :
    (F p q ++ F q p).Nodup := by
  by_contra hnotnd
  obtain ⟨hne1, _, hw1, hadj1, hlast1⟩ := hspec p hpQ q hqQ
  obtain ⟨hne2, _, hw2, hadj2, hlast2⟩ := hspec q hqQ p hpQ
  have hcat_ne := List.append_ne_nil_of_left_ne_nil hne1 (F q p)
  have hcat_w : IsWalk D (F p q ++ F q p) := (isDirWalk_iff_cyclePacking_isWalk D _).mp
    (isDirWalk_append_arc hne1 hne2 ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hw1)
      ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hw2) (by rw [hlast1]; exact hadj2))
  have hcat_cl : D.adj ((F p q ++ F q p).getLast hcat_ne) ((F p q ++ F q p).head hcat_ne) := by
    rw [List.getLast_append_of_ne_nil _ hne2, List.head_append_of_ne_nil hne1, hlast2]
    exact hadj1
  have h4 := closedWalk_price_ge_four_of_not_nodup hz hcat_ne hnotnd hcat_w hcat_cl
  have hsum : ((F p q ++ F q p).map z).sum = ((F p q).map z).sum + ((F q p).map z).sum := by
    simp [List.map_append, List.sum_append]
  have hslack := fan_pair_slack_le_lambda hr hcard hspec hdisj hz hpQ hqQ hpq
  linarith

/-! ### Minimum Walk Tail Cost `D(a, b)` and Inclusive Cost `L(a, b)` -/

/-- Nonempty directed walk from `a` to `b` in `D`. -/
def IsWalkFromTo (D : Digraph V) (a b : V) (w : List V) : Prop :=
  ∃ hne : w ≠ [], IsWalk D w ∧ w.head hne = a ∧ w.getLast hne = b

/-- Tail cost of a walk: sum of vertex prices excluding the final vertex. -/
def tailCost (z : V → ℝ) (w : List V) : ℝ :=
  (w.dropLast.map z).sum

/-- Inclusive cost of a walk: sum of all vertex prices along the walk. -/
def inclCost (z : V → ℝ) (w : List V) : ℝ :=
  (w.map z).sum

omit [Fintype V] [DecidableEq V] in
lemma tailCost_nonneg {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (w : List V) : 0 ≤ tailCost z w :=
  List.sum_nonneg (by intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; exact hz v)

omit [Fintype V] [DecidableEq V] in
lemma inclCost_nonneg {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) (w : List V) : 0 ≤ inclCost z w :=
  List.sum_nonneg (by intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; exact hz v)

omit [Fintype V] [DecidableEq V] in
lemma inclCost_eq_tailCost_add {z : V → ℝ} {w : List V} (hne : w ≠ []) :
    inclCost z w = tailCost z w + z (w.getLast hne) := by
  unfold inclCost tailCost
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  simp [List.map_append, List.sum_append]

/-- Minimum walk tail cost `D(a, b)` from `a` to `b` (excluding final vertex `b`). -/
noncomputable def minTailCost (D : Digraph V) (z : V → ℝ) (a b : V) : ℝ :=
  sInf { c : ℝ | ∃ w : List V, IsWalkFromTo D a b w ∧ c = tailCost z w }

/-- Minimum inclusive walk cost `L(a, b) = D(a, b) + z b`. -/
noncomputable def minInclCost (D : Digraph V) (z : V → ℝ) (a b : V) : ℝ :=
  minTailCost D z a b + z b

omit [Fintype V] [DecidableEq V] in
lemma minTailCost_le_tailCost {D : Digraph V} {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    {a b : V} {w : List V} (hw : IsWalkFromTo D a b w) :
    minTailCost D z a b ≤ tailCost z w := by
  refine csInf_le ⟨0, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', _, rfl⟩
  exact tailCost_nonneg hz w'

omit [Fintype V] [DecidableEq V] in
lemma minInclCost_le_inclCost {D : Digraph V} {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    {a b : V} {w : List V} (hw : IsWalkFromTo D a b w) :
    minInclCost D z a b ≤ inclCost z w := by
  rcases hw with ⟨hne, hwalk, hhead, hlast⟩
  unfold minInclCost
  rw [inclCost_eq_tailCost_add hne, hlast]
  linarith [minTailCost_le_tailCost hz ⟨hne, hwalk, hhead, hlast⟩]

omit [Fintype V] [DecidableEq V] in
/-- Loop-erasure preserves endpoints and does not increase `tailCost` under nonnegative `z`. -/
lemma exists_nodup_walk_tailCost_le {D : Digraph V} {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    {a b : V} {w : List V} (hw : IsWalkFromTo D a b w) :
    ∃ p : List V, IsWalkFromTo D a b p ∧ p.Nodup ∧ tailCost z p ≤ tailCost z w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases hw with ⟨hne, hwalk, hhead, hlast⟩
    by_cases hnd : w.Nodup
    · exact ⟨w, ⟨hne, hwalk, hhead, hlast⟩, hnd, le_rfl⟩
    · obtain ⟨l₁, x, l₂, l₃, rfl⟩ := exists_dup_split_list hnd
      let w' : List V := l₁ ++ x :: l₃
      have hw'_ne : w' ≠ [] := by simp [w']
      have hw'_len : w'.length < n := by
        rw [← hn]; simp only [w', List.length_append, List.length_cons]; omega
      have hwD : IsDirWalk D (l₁ ++ x :: l₂ ++ x :: l₃) :=
        (isDirWalk_iff_cyclePacking_isWalk D _).mpr hwalk
      have hw'_walk : IsWalk D w' := by
        have h1 : IsDirWalk D (l₁ ++ [x]) := by
          have hsp : l₁ ++ x :: l₂ ++ x :: l₃ = (l₁ ++ [x]) ++ (l₂ ++ x :: l₃) := by simp
          rw [hsp] at hwD; exact isDirWalk_of_append_left hwD
        have h2 : IsDirWalk D (x :: l₃) := by
          have hsp : l₁ ++ x :: l₂ ++ x :: l₃ = (l₁ ++ x :: l₂) ++ (x :: l₃) := by simp
          rw [hsp] at hwD; exact isDirWalk_of_append_right hwD
        have hdrop := isDirWalk_dropLast_append (p := l₁ ++ [x]) (q := x :: l₃)
          (by simp) (List.cons_ne_nil _ _) h1 h2 (by simp)
        exact (isDirWalk_iff_cyclePacking_isWalk D _).mp (by simpa [w', List.dropLast_concat] using hdrop)
      have hw'_head : w'.head hw'_ne = a := by cases l₁ <;> simpa [w'] using hhead
      have hw'_last : w'.getLast hw'_ne = b := by
        have h1 : (l₁ ++ x :: l₂ ++ x :: l₃).getLast hne = (x :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        have h2 : w'.getLast hw'_ne = (x :: l₃).getLast (List.cons_ne_nil _ _) :=
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)
        rw [h2, ← h1]; exact hlast
      have hcost_le : tailCost z w' ≤ tailCost z (l₁ ++ x :: l₂ ++ x :: l₃) := by
        have hnn : ∀ l : List V, 0 ≤ (l.map z).sum := fun l =>
          List.sum_nonneg (by intro r hr; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr; exact hz v)
        cases l₃ with
        | nil =>
          have hd1 : w'.dropLast = l₁ := by simp [w']
          have hd2 : (l₁ ++ x :: l₂ ++ [x]).dropLast = l₁ ++ x :: l₂ := by
            have hsp : l₁ ++ x :: l₂ ++ [x] = (l₁ ++ x :: l₂) ++ [x] := by simp
            rw [hsp, List.dropLast_concat]
          unfold tailCost
          rw [hd1, hd2]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          linarith [hz x, hnn l₂]
        | cons y r =>
          have hne_yr : y :: r ≠ [] := List.cons_ne_nil _ _
          have hd1 : w'.dropLast = l₁ ++ x :: (y :: r).dropLast := by
            simp only [w', List.dropLast_append_of_ne_nil (List.cons_ne_nil x (y :: r)),
              List.dropLast_cons_of_ne_nil hne_yr]
          have hd2 : (l₁ ++ x :: l₂ ++ x :: y :: r).dropLast =
              l₁ ++ x :: l₂ ++ x :: (y :: r).dropLast := by
            have hsp : l₁ ++ x :: l₂ ++ x :: y :: r = (l₁ ++ x :: l₂) ++ (x :: y :: r) := by simp
            rw [hsp, List.dropLast_append_of_ne_nil (List.cons_ne_nil x (y :: r)),
              List.dropLast_cons_of_ne_nil hne_yr]
          unfold tailCost
          rw [hd1, hd2]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          linarith [hz x, hnn l₂]
      obtain ⟨p, hp, hpnd, hple⟩ := ih w'.length hw'_len ⟨hw'_ne, hw'_walk, hw'_head, hw'_last⟩ rfl
      exact ⟨p, hp, hpnd, hple.trans hcost_le⟩

omit [DecidableEq V] in
/-- Finiteness of lists of bounded length over a finite type. -/
private lemma finite_lists_length_le (k : ℕ) :
    Set.Finite { l : List V | l.length ≤ k } := by
  induction k with
  | zero =>
    refine (Set.finite_singleton ([] : List V)).subset ?_
    intro l hl
    simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff] at hl
    exact hl
  | succ k ih =>
    let f : V × List V → List V := fun p => p.1 :: p.2
    refine ((Set.finite_singleton ([] : List V)).union
      ((Set.finite_univ.prod ih).image f)).subset ?_
    intro l hl
    cases l with
    | nil => exact Or.inl rfl
    | cons a t =>
      right
      refine ⟨(a, t), ⟨Set.mem_univ a, ?_⟩, rfl⟩
      simp only [Set.mem_ofPred_eq, List.length_cons] at hl ⊢
      omega

/-- Whenever `a` reaches `b` in `D`, `minTailCost D z a b` is attained by a simple directed path. -/
lemma exists_minTailCost_path {D : Digraph V} {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    {a b : V} (hreach : D.Reaches a b) :
    ∃ p : List V, IsWalkFromTo D a b p ∧ p.Nodup ∧ tailCost z p = minTailCost D z a b := by
  obtain ⟨p₀, hp₀ne, hp₀nd, hp₀w, hp₀h, hp₀l⟩ := reaches_iff_exists_dirPath.mp hreach
  let Pset : Set (List V) := { p : List V | IsWalkFromTo D a b p ∧ p.Nodup }
  have hP_fin : Pset.Finite := by
    refine (finite_lists_length_le (V := V) (Fintype.card V)).subset ?_
    intro p ⟨_, hpnd⟩
    simp only [Set.mem_ofPred_eq]
    rw [← List.toFinset_card_of_nodup hpnd]
    exact Finset.card_le_univ p.toFinset
  let Cset : Set ℝ := (tailCost z) '' Pset
  have hC_fin : Cset.Finite := hP_fin.image (tailCost z)
  have hC_ne : Cset.Nonempty :=
    ⟨tailCost z p₀, p₀, ⟨⟨hp₀ne, (isDirWalk_iff_cyclePacking_isWalk D p₀).mp hp₀w, hp₀h, hp₀l⟩,
      hp₀nd⟩, rfl⟩
  obtain ⟨cmin, hcmin_mem, hcmin_le⟩ := hC_fin.exists_minimalFor id Cset hC_ne
  rcases hcmin_mem with ⟨p, ⟨hpw, hpnd⟩, rfl⟩
  refine ⟨p, hpw, hpnd, le_antisymm ?_ (minTailCost_le_tailCost hz hpw)⟩
  refine le_csInf ⟨tailCost z p, p, hpw, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨q, hqw, hqnd, hqle⟩ := exists_nodup_walk_tailCost_le hz hw
  have hq_mem : tailCost z q ∈ Cset := ⟨q, ⟨hqw, hqnd⟩, rfl⟩
  have hle_cmin : tailCost z p ≤ tailCost z q := by
    by_contra hlt
    have hlt' : tailCost z q < tailCost z p := lt_of_not_ge hlt
    exact not_lt_of_ge (hcmin_le hq_mem (le_of_lt hlt')) hlt'
  exact hle_cmin.trans hqle

/-- Triangle inequality for `minTailCost`. -/
lemma minTailCost_triangle {D : Digraph V} {z : V → ℝ} (hz : ∀ v, 0 ≤ z v)
    {a b c : V} (hab : D.Reaches a b) (hbc : D.Reaches b c) :
    minTailCost D z a c ≤ minTailCost D z a b + minTailCost D z b c := by
  obtain ⟨p₁, ⟨h1ne, h1w, h1h, h1l⟩, _, h1c⟩ := exists_minTailCost_path hz hab
  obtain ⟨p₂, ⟨h2ne, h2w, h2h, h2l⟩, _, h2c⟩ := exists_minTailCost_path hz hbc
  let w : List V := p₁.dropLast ++ p₂
  have hw_ne : w ≠ [] := List.append_ne_nil_of_right_ne_nil _ h2ne
  have hw_walk : IsWalk D w := (isDirWalk_iff_cyclePacking_isWalk D w).mp
    (isDirWalk_dropLast_append h1ne h2ne ((isDirWalk_iff_cyclePacking_isWalk D p₁).mpr h1w)
      ((isDirWalk_iff_cyclePacking_isWalk D p₂).mpr h2w) (h1l.trans h2h.symm))
  have hw_head : w.head hw_ne = a := by
    cases p₁ with
    | nil => exact (h1ne rfl).elim
    | cons x t =>
      cases t with
      | nil =>
        simp only [List.getLast_singleton] at h1l
        simp only [List.head_cons] at h1h
        simp only [w, List.dropLast_singleton, List.nil_append, h2h, ← h1l, h1h]
      | cons y r =>
        simpa [w, List.dropLast_cons_of_ne_nil (List.cons_ne_nil y r)] using h1h
  have hw_last : w.getLast hw_ne = c := by
    simpa [w, List.getLast_append_of_ne_nil _ h2ne] using h2l
  have hcost : tailCost z w = tailCost z p₁ + tailCost z p₂ := by
    unfold tailCost
    simp [w, List.dropLast_append_of_ne_nil h2ne, List.map_append, List.sum_append]
  rw [← h1c, ← h2c, ← hcost]
  exact minTailCost_le_tailCost hz ⟨hw_ne, hw_walk, hw_head, hw_last⟩

/-- Concatenating two minimum-cost walks between distinct mutually reachable vertices `a ≠ b`
forms a closed walk, giving `2 ≤ D(a, b) + D(b, a)`. -/
lemma two_le_minTailCost_add_symm {D : Digraph V} {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {a b : V} (hab_ne : a ≠ b) (hab : D.Reaches a b) (hba : D.Reaches b a) :
    (2 : ℝ) ≤ minTailCost D z a b + minTailCost D z b a := by
  obtain ⟨p₁, ⟨h1ne, h1w, h1h, h1l⟩, _, h1c⟩ := exists_minTailCost_path hz.1 hab
  obtain ⟨p₂, ⟨h2ne, h2w, h2h, h2l⟩, _, h2c⟩ := exists_minTailCost_path hz.1 hba
  have hdrop_ne : ∀ {p : List V} (hp : p ≠ []) {x y : V},
      p.head hp = x → p.getLast hp = y → x ≠ y →
      ∃ hdp : p.dropLast ≠ [], (p.dropLast).head hdp = x := by
    intro p hp x y hh hl hxy
    cases p with
    | nil => exact (hp rfl).elim
    | cons u t =>
      cases t with
      | nil =>
        simp only [List.head_cons] at hh
        simp only [List.getLast_singleton] at hl
        exact (hxy (hh.symm.trans hl)).elim
      | cons v r =>
        refine ⟨by simp [List.dropLast_cons_of_ne_nil], ?_⟩
        simpa [List.dropLast_cons_of_ne_nil] using hh
  have hdrop_last_adj : ∀ {p : List V} (hp : p ≠ []) (hdp : p.dropLast ≠ []),
      IsWalk D p → D.adj ((p.dropLast).getLast hdp) (p.getLast hp) := by
    intro p hp hdp hw
    have hsplit : p.dropLast ++ [p.getLast hp] = p := List.dropLast_append_getLast hp
    have hw' : IsDirWalk D (p.dropLast ++ [p.getLast hp]) := by
      rw [hsplit]; exact (isDirWalk_iff_cyclePacking_isWalk D p).mpr hw
    generalize hlastv : p.getLast hp = lst at hw' ⊢
    generalize hq : p.dropLast = q at hdp hw'
    clear hlastv hq hsplit hw hp
    induction q with
    | nil => exact (hdp rfl).elim
    | cons u t ih =>
      cases t with
      | nil => exact hw'.1
      | cons v r =>
        simpa [List.getLast_cons (List.cons_ne_nil v r)] using ih (List.cons_ne_nil v r) hw'.2
  have hdrop_walk : ∀ {p : List V}, IsWalk D p → IsWalk D p.dropLast := by
    intro p hw
    by_cases hp : p = []
    · subst hp; trivial
    · have hsp : p.dropLast ++ [p.getLast hp] = p := List.dropLast_append_getLast hp
      have hw' : IsDirWalk D (p.dropLast ++ [p.getLast hp]) := by
        rw [hsp]; exact (isDirWalk_iff_cyclePacking_isWalk D p).mpr hw
      exact (isDirWalk_iff_cyclePacking_isWalk D _).mp (isDirWalk_of_append_left hw')
  obtain ⟨h1d_ne, h1d_head⟩ := hdrop_ne h1ne h1h h1l hab_ne
  obtain ⟨h2d_ne, h2d_head⟩ := hdrop_ne h2ne h2h h2l hab_ne.symm
  have h1d_adj : D.adj (p₁.dropLast.getLast h1d_ne) b := h1l ▸ hdrop_last_adj h1ne h1d_ne h1w
  have h2d_adj : D.adj (p₂.dropLast.getLast h2d_ne) a := h2l ▸ hdrop_last_adj h2ne h2d_ne h2w
  let c : List V := p₁.dropLast ++ p₂.dropLast
  have hc_ne : c ≠ [] := List.append_ne_nil_of_left_ne_nil h1d_ne _
  have hc_w : IsWalk D c := (isDirWalk_iff_cyclePacking_isWalk D c).mp
    (isDirWalk_append_arc h1d_ne h2d_ne
      ((isDirWalk_iff_cyclePacking_isWalk D _).mpr (hdrop_walk h1w))
      ((isDirWalk_iff_cyclePacking_isWalk D _).mpr (hdrop_walk h2w))
      (by rw [h2d_head]; exact h1d_adj))
  have hc_cl : D.adj (c.getLast hc_ne) (c.head hc_ne) := by
    rw [List.getLast_append_of_ne_nil _ h2d_ne, List.head_append_of_ne_nil h1d_ne, h1d_head]
    exact h2d_adj
  have hge := closedWalk_price_ge_two hz hc_ne hc_w hc_cl
  have hsum : (c.map z).sum = tailCost z p₁ + tailCost z p₂ := by
    simp [c, tailCost, List.map_append, List.sum_append]
  linarith

omit [Fintype V] [DecidableEq V] in
/-- Any fan path `F p q` gives a walk `p :: F p q` from `p` to `q` whose inclusive cost is
`z p + ((F p q).map z).sum` and whose tail cost is `z p + ((F p q).map z).sum - z q`. -/
lemma fan_walk_from_to {D : Digraph V} {Q : Finset V} {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) :
    IsWalkFromTo D p q (p :: F p q) := by
  obtain ⟨hne, _, hw, hadj, hlast⟩ := hspec p hpQ q hqQ
  refine ⟨List.cons_ne_nil _ _, ?_, rfl, by simpa [List.getLast_cons hne] using hlast⟩
  cases hF : F p q with
  | nil => exact (hne hF).elim
  | cons x t =>
    rw [hF] at hw
    simp only [hF, List.head_cons] at hadj
    exact ⟨hadj, hw⟩

omit [Fintype V] [DecidableEq V] in
/-- Reachability between any two elements of a full `r`-set `Q` having a fan. -/
lemma fan_reaches {D : Digraph V} {Q : Finset V} {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) :
    D.Reaches p q := by
  obtain ⟨hne, hw, hhead, hlast⟩ := fan_walk_from_to hspec hpQ hqQ
  have hr := isDirWalk_reaches_of_mem hne ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hw) _
    (List.getLast_mem hne)
  rwa [hhead, hlast] at hr

/-- Two-way distance bounds `2 ≤ D(p, q) + D(q, p) ≤ 2 + λ` and individual path excess bound
`0 ≤ (z p + price p q) - L(p, q) ≤ λ` for distinct `p, q ∈ Q`. -/
lemma fan_distance_and_excess_bounds {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    {Q : Finset V} (hcard : Q.card = r) {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {p q : V} (hpQ : p ∈ Q) (hqQ : q ∈ Q) (hpq : p ≠ q) :
    let lam := (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1)
    (2 : ℝ) ≤ minTailCost D z p q + minTailCost D z q p ∧
    minTailCost D z p q + minTailCost D z q p ≤ 2 + lam ∧
    minInclCost D z p q ≤ z p + ((F p q).map z).sum ∧
    z p + ((F p q).map z).sum - minInclCost D z p q ≤
      ((F p q).map z).sum + ((F q p).map z).sum - 2 := by
  intro lam
  have hge := two_le_minTailCost_add_symm hz hpq (fan_reaches hspec hpQ hqQ) (fan_reaches hspec hqQ hpQ)
  have h1 : minInclCost D z p q ≤ z p + ((F p q).map z).sum := by
    have := minInclCost_le_inclCost hz.1 (fan_walk_from_to hspec hpQ hqQ)
    simpa [inclCost] using this
  have h2 : minInclCost D z q p ≤ z q + ((F q p).map z).sum := by
    have := minInclCost_le_inclCost hz.1 (fan_walk_from_to hspec hqQ hpQ)
    simpa [inclCost] using this
  have hslack := fan_pair_slack_le_lambda hr hcard hspec hdisj hz hpQ hqQ hpq
  dsimp only [minInclCost] at h1 h2 ⊢
  exact ⟨hge, by linarith, h1, by linarith⟩

/-- **Row Estimate:**
`0 ≤ (r - 1) * z_p + z(V) - (2 + ∑_{q ∈ Q \ {p}} L(p, q)) ≤ λ`. -/
theorem fan_row_estimate {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    {Q : Finset V} (hcard : Q.card = r) {F : V → V → List V}
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) {p : V} (hpQ : p ∈ Q) :
    let lam := (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1)
    let diff := ((r : ℝ) - 1) * z p + (∑ v : V, z v) -
      (2 + ∑ q ∈ Q.erase p, minInclCost D z p q)
    0 ≤ diff ∧ diff ≤ lam := by
  intro lam diff
  have hrow_eq := fan_row_sum_add_missed hspec hdisj z hpQ
  have hsplit : ∑ q ∈ Q, ((F p q).map z).sum =
      ((F p p).map z).sum + ∑ q ∈ Q.erase p, ((F p q).map z).sum :=
    (Finset.add_sum_erase Q (fun q => ((F p q).map z).sum) hpQ).symm
  have hzp_sum : ((r : ℝ) - 1) * z p = ∑ _q ∈ Q.erase p, z p := by
    rw [Finset.sum_const, Finset.card_erase_of_mem hpQ, hcard, nsmul_eq_mul]
    have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using (Nat.cast_sub hr : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
    rw [hcast]
  have hdiff_eq : diff = (∑ v ∈ fanMissed Q F p, z v) + (((F p p).map z).sum - 2) +
      ∑ q ∈ Q.erase p, (z p + ((F p q).map z).sum - minInclCost D z p q) := by
    dsimp only [diff]
    rw [hzp_sum, ← hrow_eq, hsplit]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hdiff_eq]
  have hmiss_nn : 0 ≤ ∑ v ∈ fanMissed Q F p, z v := Finset.sum_nonneg fun v _ => hz.1 v
  have hdiag_nn : 0 ≤ ((F p p).map z).sum - 2 := sub_nonneg.mpr (fan_diag_price_ge_two hspec hz hpQ)
  have hex_bounds : ∀ q ∈ Q.erase p,
      0 ≤ z p + ((F p q).map z).sum - minInclCost D z p q ∧
      z p + ((F p q).map z).sum - minInclCost D z p q ≤
        ((F p q).map z).sum + ((F q p).map z).sum - 2 := by
    intro q hq
    have h := fan_distance_and_excess_bounds hr hcard hspec hdisj hz hpQ
      (Finset.mem_of_mem_erase hq) (Ne.symm (Finset.ne_of_mem_erase hq))
    exact ⟨by linarith [h.2.2.1], h.2.2.2⟩
  refine ⟨?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ q ∈ Q.erase p, (z p + ((F p q).map z).sum - minInclCost D z p q) :=
      Finset.sum_nonneg fun q hq => (hex_bounds q hq).1
    linarith
  · have hsum_le : ∑ q ∈ Q.erase p, (z p + ((F p q).map z).sum - minInclCost D z p q) ≤
        ∑ q ∈ Q.erase p, (((F p q).map z).sum + ((F q p).map z).sum - 2) :=
      Finset.sum_le_sum fun q hq => (hex_bounds q hq).2
    have hrow_sl := fan_row_slack_le_lambda hr hcard hspec hdisj hz hpQ
    linarith

/-- **Target-Swap Stability:**
If replacing `q ∈ Q` by `y ∉ Q` in an `r`-full set `Q` (`|Q| = r`) preserves fullness, then for
every retained root `p ∈ Q \ {q}`, `|L(p, q) - L(p, y)| ≤ λ`. -/
theorem target_swap_stability {D : Digraph V} {r : ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {Q : Finset V} (hfull : IsFullSet D r Q) (hcard : Q.card = r)
    {q y : V} (hqQ : q ∈ Q) (hyQ : y ∉ Q)
    (hfull' : IsFullSet D r (insert y (Q.erase q)))
    {p : V} (hpQ : p ∈ Q) (hpq : p ≠ q) :
    |minInclCost D z p q - minInclCost D z p y| ≤
      (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) := by
  let Q' : Finset V := insert y (Q.erase q)
  have hy_not_er : y ∉ Q.erase q := fun h => hyQ (Finset.mem_of_mem_erase h)
  have hcard' : Q'.card = r := by
    rw [Finset.card_insert_of_notMem hy_not_er, Finset.card_erase_of_mem hqQ, hcard]
    omega
  have hpQ' : p ∈ Q' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpq, hpQ⟩)
  obtain ⟨F, hFspec, hFdisj, _⟩ := exists_fan_of_fullSet hdeg hfull hcard
  obtain ⟨F', hF'spec, hF'disj, _⟩ := exists_fan_of_fullSet hdeg hfull' hcard'
  have h1 := fan_row_estimate hr hcard hFspec hFdisj hz hpQ
  have h2 := fan_row_estimate hr hcard' hF'spec hF'disj hz hpQ'
  have hpy : p ≠ y := fun h => hyQ (h ▸ hpQ)
  have hq_er : q ∈ Q.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, hqQ⟩
  have hy_er : y ∈ Q'.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpy, Finset.mem_insert_self y _⟩
  have hcommon : (Q.erase p).erase q = (Q'.erase p).erase y := by
    ext v
    simp only [Q', Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hvq, hvp, hvQ⟩
      exact ⟨fun h => hyQ (h ▸ hvQ), hvp, Or.inr ⟨hvq, hvQ⟩⟩
    · rintro ⟨hvy, hvp, rfl | ⟨hvq, hvQ⟩⟩
      · exact (hvy rfl).elim
      · exact ⟨hvq, hvp, hvQ⟩
  have hsum1 : ∑ u ∈ Q.erase p, minInclCost D z p u =
      minInclCost D z p q + ∑ u ∈ (Q.erase p).erase q, minInclCost D z p u :=
    (Finset.add_sum_erase (Q.erase p) (minInclCost D z p) hq_er).symm
  have hsum2 : ∑ u ∈ Q'.erase p, minInclCost D z p u =
      minInclCost D z p y + ∑ u ∈ (Q.erase p).erase q, minInclCost D z p u := by
    rw [hcommon]
    exact (Finset.add_sum_erase (Q'.erase p) (minInclCost D z p) hy_er).symm
  dsimp only at h1 h2
  rw [hsum1] at h1
  rw [hsum2] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end MissedMassAndCosts

/-! ## Section 3: Two-Large-Prices Lemma -/

section TwoLargePrices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Individual Vertex Price Cap:**
For `r ≥ 2`, `δ^+(D) ≥ r`, and any feasible cycle price `z`, every vertex `v` satisfies
`z v ≤ z(V) - r` (equivalently `z v ≤ 1 + ε` when `z(V) = r + 1 + ε`). -/
theorem vertex_price_le_total_sub_deg {D : Digraph V} {r : ℕ} (hr : 2 ≤ r)
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) (v : V) :
    z v ≤ (∑ w : V, z w) - (r : ℝ) := by
  let U : Finset V := Finset.univ.erase v
  have hUne : U.Nonempty := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega : 0 < r) (hdeg v))
    have hvw : D.adj v w := (Finset.mem_filter.mp hw).2
    have hwv : w ≠ v := fun h => D.loopless v (h ▸ hvw)
    exact ⟨w, Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩⟩
  have hdegU : ∀ u ∈ U, r - 1 ≤ (U.filter fun w => D.adj u w).card := by
    intro u _
    have hsub : (Finset.univ.filter fun w => D.adj u w) ⊆ (U.filter fun w => D.adj u w) ∪ {v} := by
      intro w hw
      have huw : D.adj u w := (Finset.mem_filter.mp hw).2
      by_cases hwv : w = v
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hwv)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ w⟩, huw⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hle
    have hdu : r ≤ (Finset.univ.filter fun w => D.adj u w).card := hdeg u
    omega
  have hbound := ai_yi_cycle_price_on D hz U (r - 1) hUne (by omega) hdegU
  have hcast : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by
    have h1 : 1 ≤ r := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  have hsplit := Finset.add_sum_erase Finset.univ z (Finset.mem_univ v)
  linarith

/-- **Replacement Lemma in a Minimal Tight Set:**
If `X` is a minimum-cardinality tight set meeting a full set `Q`, then any `q ∈ Q ∩ X` can be
replaced by any `y ∈ X \ Q` while preserving `r`-fullness. -/
lemma minimal_tight_replacement {D : Digraph V} {r : ℕ} {Q X : Finset V}
    (hfull : IsFullSet D r Q) (hXt : IsTightSet D r Q X)
    (hXmin : ∀ Y : Finset V, IsTightSet D r Q Y → (Y ∩ Q).Nonempty → X.card ≤ Y.card)
    {q y : V} (hqQ : q ∈ Q) (hqX : q ∈ X) (hyX : y ∈ X) (hyQ : y ∉ Q) :
    IsFullSet D r (insert y (Q.erase q)) := by
  let Q' : Finset V := insert y (Q.erase q)
  intro Y hYne
  by_cases hqY : q ∈ Y
  · by_cases hyY : y ∈ Y
    · have heq : (Y ∩ Q').card = (Y ∩ Q).card := by
        have h1 : Y ∩ Q' = insert y ((Y ∩ Q).erase q) := by
          ext v; simp only [Q', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hvY, rfl | ⟨hvq, hvQ⟩⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvq, hvY, hvQ⟩
          · rintro (rfl | ⟨hvq, hvY, hvQ⟩)
            · exact ⟨hyY, Or.inl rfl⟩
            · exact ⟨hvY, Or.inr ⟨hvq, hvQ⟩⟩
        rw [h1, Finset.card_insert_of_notMem (fun h => hyQ (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2),
          Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hqY, hqQ⟩)]
      rw [heq]; exact hfull Y hYne
    · have hcard_er : (Y ∩ Q').card + 1 = (Y ∩ Q).card := by
        have h1 : Y ∩ Q' = (Y ∩ Q).erase q := by
          ext v; simp only [Q', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hvY, rfl | ⟨hvq, hvQ⟩⟩
            · exact (hyY hvY).elim
            · exact ⟨hvq, hvY, hvQ⟩
          · rintro ⟨hvq, hvY, hvQ⟩
            exact ⟨hvY, Or.inr ⟨hvq, hvQ⟩⟩
        rw [h1]
        exact Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hqY, hqQ⟩)
      have hYge := hfull Y hYne
      rcases lt_or_eq_of_le hYge with hYgt | hYeq
      · dsimp only [Q'] at hcard_er; omega
      · have hYt : IsTightSet D r Q Y := ⟨hYne, hYeq.symm⟩
        have hYX_ne : (Y ∩ X).Nonempty := ⟨q, Finset.mem_inter.mpr ⟨hqY, hqX⟩⟩
        have hYXt : IsTightSet D r Q (Y ∩ X) := (isTightSet_union_and_inter hfull hYt hXt hYX_ne).2
        have hYXQ : ((Y ∩ X) ∩ Q).Nonempty :=
          ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hqY, hqX⟩, hqQ⟩⟩
        have hle := hXmin (Y ∩ X) hYXt hYXQ
        have hXeq : Y ∩ X = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
        have hyYX : y ∈ Y ∩ X := hXeq.symm ▸ hyX
        exact (hyY (Finset.mem_inter.mp hyYX).1).elim
  · have hsub : Y ∩ Q ⊆ Y ∩ Q' := by
      intro v hv
      rcases Finset.mem_inter.mp hv with ⟨hvY, hvQ⟩
      have hvq : v ≠ q := fun h => hqY (h ▸ hvY)
      exact Finset.mem_inter.mpr ⟨hvY, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvq, hvQ⟩)⟩
    have h1 := hfull Y hYne
    have h2 := Finset.card_le_card hsub
    dsimp only [Q'] at h2
    omega

/-- Any walk starting from an out-neighbor of `p ∈ X` that leaves `X` must visit `outBoundary D X`. -/
lemma walk_leaving_hits_outBoundary {D : Digraph V} {X : Finset V} :
    ∀ {w : List V} (hne : w ≠ []), IsWalk D w →
      ∀ {p : V}, p ∈ X → D.adj p (w.head hne) →
      (∃ v ∈ w, v ∉ X) → ∃ b ∈ w, b ∈ outBoundary D X
  | [], hne, _, _, _, _, _ => (hne rfl).elim
  | a :: t, _, hw, p, hpX, hpa, hex => by
    by_cases haX : a ∈ X
    · have hex_t : ∃ v ∈ t, v ∉ X := by
        rcases hex with ⟨v, hv, hvX⟩
        rcases List.mem_cons.mp hv with rfl | hvt
        · exact (hvX haX).elim
        · exact ⟨v, hvt, hvX⟩
      cases t with
      | nil => rcases hex_t with ⟨v, hv, _⟩; simp at hv
      | cons b r =>
        obtain ⟨u, hut, huB⟩ := walk_leaving_hits_outBoundary (List.cons_ne_nil b r) hw.2 haX hw.1 hex_t
        exact ⟨u, List.mem_cons_of_mem a hut, huB⟩
    · refine ⟨a, List.mem_cons_self, Finset.mem_sdiff.mpr ⟨?_, haX⟩⟩
      exact (D.mem_outN).mpr ⟨p, hpX, by simpa using hpa⟩

/-- **Fan Confinement Inside a Tight Set:**
For a tight set `X` of a full `r`-set `Q` (`|Q| = r`) and any `p ∈ Q ∩ X`, every fan path `F p q`
to `q ∈ Q ∩ X` stays entirely inside `X`. In particular, `2 ≤ ∑ v ∈ X, z v`. -/
lemma fan_confined_in_tight {D : Digraph V} {r : ℕ} {Q X : Finset V} {F : V → V → List V}
    (hcard : Q.card = r) (hXt : IsTightSet D r Q X)
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {p : V} (hpQ : p ∈ Q) (hpX : p ∈ X) :
    ∀ q ∈ Q, q ∈ X → ∀ v ∈ F p q, v ∈ X := by
  let Qout : Finset V := Q \ X
  let B : Finset V := outBoundary D X
  have hQout_card : Qout.card = B.card := by
    have h1 := Finset.card_sdiff_add_card_inter Q X
    have h2 : X ∩ Q = Q ∩ X := Finset.inter_comm X Q
    have h3 := hXt.2
    rw [h2] at h3
    dsimp only [Qout, B]; omega
  have hhit_out : ∀ q : {q : V // q ∈ Qout}, ∃ b : {b : V // b ∈ B}, b.1 ∈ F p q.1 := by
    intro ⟨q, hq⟩
    have hqQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
    have hqX : q ∉ X := (Finset.mem_sdiff.mp hq).2
    obtain ⟨hne, _, hw, hadj, hlast⟩ := hspec p hpQ q hqQ
    have hex : ∃ v ∈ F p q, v ∉ X := ⟨q, by have h := List.getLast_mem hne; rwa [hlast] at h, hqX⟩
    obtain ⟨b, hbF, hbB⟩ := walk_leaving_hits_outBoundary hne hw hpX hadj hex
    exact ⟨⟨b, hbB⟩, hbF⟩
  choose φ hφ using hhit_out
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ heq
    by_contra hne
    have hqne : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
    have hmem1 : (φ q₁).1 ∈ F p q₁.1 := hφ q₁
    have hmem2 : (φ q₁).1 ∈ F p q₂.1 := by rw [heq]; exact hφ q₂
    exact hdisj p hpQ q₁.1 (Finset.mem_sdiff.mp q₁.2).1 q₂.1 (Finset.mem_sdiff.mp q₂.2).1 hqne _ hmem1 hmem2
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_coe, Fintype.card_coe, hQout_card]⟩
  intro q hqQ hqX v hvF
  by_contra hvX
  obtain ⟨hne, _, hw, hadj, _⟩ := hspec p hpQ q hqQ
  obtain ⟨b, hbF, hbB⟩ := walk_leaving_hits_outBoundary hne hw hpX hadj ⟨v, hvF, hvX⟩
  obtain ⟨q', hq'eq⟩ := hφ_bij.2 ⟨b, hbB⟩
  have hbF' : b ∈ F p q'.1 := by
    have := hφ q'
    rwa [hq'eq] at this
  have hqne : q ≠ q'.1 := fun h => (Finset.mem_sdiff.mp q'.2).2 (h ▸ hqX)
  exact hdisj p hpQ q hqQ q'.1 (Finset.mem_sdiff.mp q'.2).1 hqne b hbF hbF'

/-- Tight set meeting `Q` has total price at least `2` (via the confined self-return `F p p ⊆ X`). -/
lemma tight_set_price_ge_two {D : Digraph V} {r : ℕ} {Q X : Finset V} {F : V → V → List V}
    (hcard : Q.card = r) (hXt : IsTightSet D r Q X)
    (hspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) {p : V} (hpQ : p ∈ Q) (hpX : p ∈ X) :
    (2 : ℝ) ≤ ∑ v ∈ X, z v := by
  have hsub : (F p p).toFinset ⊆ X := fun v hv =>
    fan_confined_in_tight hcard hXt hspec hdisj hpQ hpX p hpQ hpX v (List.mem_toFinset.mp hv)
  obtain ⟨_, hnd, _, _, _⟩ := hspec p hpQ p hpQ
  have hge := fan_diag_price_ge_two hspec hz hpQ
  rw [← List.sum_toFinset z hnd] at hge
  exact hge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hz.1 v)

omit [Fintype V] [DecidableEq V] in
/-- Split any nonempty walk `w` at an interior/endpoint member `y ∈ w` into prefix `u` (`head → y`)
and suffix `v` (`y → last`) preserving exact tail and inclusive costs. -/
lemma walk_split_at_mem {D : Digraph V} (z : V → ℝ) {w : List V} (hne : w ≠ [])
    (hw : IsWalk D w) {y : V} (hy : y ∈ w) :
    ∃ (u v : List V) (hu : u ≠ []) (hv : v ≠ []),
      w = u.dropLast ++ v ∧ w = u ++ v.tail ∧
      IsWalk D u ∧ IsWalk D v ∧
      u.head hu = w.head hne ∧ u.getLast hu = y ∧
      v.head hv = y ∧ v.getLast hv = w.getLast hne ∧
      tailCost z w = tailCost z u + tailCost z v ∧
      inclCost z w = inclCost z u + (v.tail.map z).sum := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hy
  let u : List V := l₁ ++ [y]
  let v : List V := y :: l₂
  have hu : u ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hv : v ≠ [] := List.cons_ne_nil _ _
  have hw1 : l₁ ++ y :: l₂ = u.dropLast ++ v := by simp [u, v]
  have hw2 : l₁ ++ y :: l₂ = u ++ v.tail := by simp [u, v]
  have hwD : IsDirWalk D (l₁ ++ y :: l₂) := (isDirWalk_iff_cyclePacking_isWalk D _).mpr hw
  have huw : IsWalk D u := (isDirWalk_iff_cyclePacking_isWalk D u).mp
    (isDirWalk_of_append_left (by simpa [u, v] using hwD : IsDirWalk D (u ++ l₂)))
  have hvw : IsWalk D v := (isDirWalk_iff_cyclePacking_isWalk D v).mp
    (isDirWalk_of_append_right hwD)
  have hu_head : u.head hu = (l₁ ++ y :: l₂).head hne := by cases l₁ <;> simp [u]
  have hu_last : u.getLast hu = y := by simp [u]
  have hv_head : v.head hv = y := rfl
  have hv_last : v.getLast hv = (l₁ ++ y :: l₂).getLast hne :=
    (List.getLast_append_of_ne_nil _ hv).symm
  have htc : tailCost z (l₁ ++ y :: l₂) = tailCost z u + tailCost z v := by
    unfold tailCost
    conv_lhs => rw [hw1]
    rw [List.dropLast_append_of_ne_nil hv, List.map_append, List.sum_append]
  have hic : inclCost z (l₁ ++ y :: l₂) = inclCost z u + (v.tail.map z).sum := by
    unfold inclCost
    conv_lhs => rw [hw2]
    rw [List.map_append, List.sum_append]
  exact ⟨u, v, hu, hv, hw1, hw2, huw, hvw, hu_head, hu_last, hv_head, hv_last, htc, hic⟩

omit [Fintype V] in
/-- First-and-last visit decomposition of a duplicate-free list intersecting a finset `X`. -/
lemma list_first_last_in_finset (X : Finset V) :
    ∀ {P : List V}, P.Nodup → (∃ y ∈ P, y ∈ X) →
      ∃ (y₁ y₂ : V) (l₁ mid l₂ : List V),
        y₁ ∈ X ∧ y₂ ∈ X ∧
        P = l₁ ++ y₁ :: mid ++ l₂ ∧
        (∀ v ∈ l₁, v ∉ X) ∧ (∀ v ∈ l₂, v ∉ X) ∧
        (y₁ :: mid).getLast (List.cons_ne_nil _ _) = y₂
  | [], _, ⟨_, h, _⟩ => by simp at h
  | x :: t, hnd, hex => by
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    by_cases hxX : x ∈ X
    · by_cases hext : ∃ y ∈ t, y ∈ X
      · obtain ⟨y₁, y₂, l₁, mid, l₂, _, hy₂X, ht, _, hl₂, hlast⟩ :=
          list_first_last_in_finset X hnd_t hext
        refine ⟨x, y₂, [], l₁ ++ y₁ :: mid, l₂, hxX, hy₂X, ?_, by simp, hl₂, ?_⟩
        · simp [ht]
        · have hne_m : l₁ ++ y₁ :: mid ≠ [] := by simp
          rw [List.getLast_cons hne_m, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          exact hlast
      · push Not at hext
        exact ⟨x, x, [], [], t, hxX, hxX, by simp, by simp, hext, rfl⟩
    · have hext : ∃ y ∈ t, y ∈ X := by
        rcases hex with ⟨y, hy, hyX⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact (hxX hyX).elim
        · exact ⟨y, hyt, hyX⟩
      obtain ⟨y₁, y₂, l₁, mid, l₂, hy₁X, hy₂X, ht, hl₁, hl₂, hlast⟩ :=
        list_first_last_in_finset X hnd_t hext
      refine ⟨y₁, y₂, x :: l₁, mid, l₂, hy₁X, hy₂X, by simp [ht], ?_, hl₂, hlast⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hvl
      · exact hxX
      · exact hl₁ v hvl

/-- Helper for Case 1 (`|Q ∩ X| ≥ 2`) of Two-Large-Prices. -/
private lemma two_large_prices_case_ge_two {D : Digraph V} {r : ℕ} (hr : 2 ≤ r)
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {eps lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_lt2 : lam < 2) (heps_le_lam : eps ≤ lam)
    (hlam_eq : (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) = lam)
    (hcap : ∀ v : V, z v ≤ 1 + eps)
    {Q X : Finset V} (hQfull : IsFullSet D r Q) (hQcard : Q.card = r)
    (hXt : IsTightSet D r Q X)
    (hXmin : ∀ Y : Finset V, IsTightSet D r Q Y → (Y ∩ Q).Nonempty → X.card ≤ Y.card)
    {F : V → V → List V}
    (hFspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hFdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    (hFint : ∀ p ∈ Q, ∀ q ∈ Q, ∀ v ∈ (F p q).dropLast, v ∉ Q)
    (ht2 : 2 ≤ (Q ∩ X).card) :
    ∃ u v : V, u ≠ v ∧ 1 - 9 * lam ≤ z u ∧ 1 - 9 * lam ≤ z v := by
  obtain ⟨p, hpQX, q, hqQX, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q ∩ X).card)
  have hpQ : p ∈ Q := (Finset.mem_inter.mp hpQX).1
  have hpX : p ∈ X := (Finset.mem_inter.mp hpQX).2
  have hqQ : q ∈ Q := (Finset.mem_inter.mp hqQX).1
  have hqX : q ∈ X := (Finset.mem_inter.mp hqQX).2
  have htail_bound : ∀ a b : V, a ∈ Q → a ∈ X → b ∈ Q → b ∈ X → a ≠ b →
      ∀ hne : F a b ≠ [], ((F a b).tail.map z).sum ≤ 2 * lam := by
    intro a b haQ haX hbQ hbX hab hne
    cases hF : F a b with
    | nil => exact (hne hF).elim
    | cons y rest =>
      cases rest with
      | nil => simp [hlam_nn]
      | cons w rest' =>
        obtain ⟨_, _, _, hadj', _⟩ := hFspec a haQ b hbQ
        have hy_mem : y ∈ F a b := by simp [hF]
        have hyX : y ∈ X := fan_confined_in_tight hQcard hXt hFspec hFdisj haQ haX b hbQ hbX y hy_mem
        have hy_drop : y ∈ (F a b).dropLast := by
          rw [hF, List.dropLast_cons_of_ne_nil (List.cons_ne_nil w rest')]
          exact List.mem_cons_self
        have hyQ : y ∉ Q := hFint a haQ b hbQ y hy_drop
        have hfull' : IsFullSet D r (insert y (Q.erase b)) :=
          minimal_tight_replacement hQfull hXt hXmin hbQ hbX hyX hyQ
        have hswap := target_swap_stability (by omega) hdeg hz hQfull hQcard hbQ hyQ hfull' haQ hab
        rw [hlam_eq] at hswap
        have hL_close : minInclCost D z a b - lam ≤ minInclCost D z a y := by
          linarith only [(abs_le.mp hswap).2]
        have hay : D.adj a y := by
          simp only [hF, List.head_cons] at hadj'
          exact hadj'
        have hL_ay : minInclCost D z a y ≤ z a + z y := by
          have hwalk_ay : IsWalkFromTo D a y [a, y] :=
            ⟨List.cons_ne_nil _ _, ⟨hay, trivial⟩, rfl, rfl⟩
          simpa [inclCost] using minInclCost_le_inclCost hz.1 hwalk_ay
        have hdist := fan_distance_and_excess_bounds (by omega) hQcard hFspec hFdisj hz haQ hbQ hab
        have hslack := fan_pair_slack_le_lambda (by omega) hQcard hFspec hFdisj hz haQ hbQ hab
        rw [hlam_eq] at hslack
        have hprice_eq : ((F a b).map z).sum = z y + ((w :: rest').map z).sum := by simp [hF]
        have hex_p := hdist.2.2.2
        simp only [List.tail_cons]
        linarith only [hL_close, hL_ay, hex_p, hslack, hprice_eq]
  obtain ⟨hne1, _, _, _, _⟩ := hFspec p hpQ q hqQ
  obtain ⟨hne2, _, _, _, _⟩ := hFspec q hqQ p hpQ
  let y₁ : V := (F p q).head hne1
  let y₂ : V := (F q p).head hne2
  have hy1_ne_y2 : y₁ ≠ y₂ := by
    have hnd := fan_paired_walk_nodup (by omega) hQcard hFspec hFdisj hz (hlam_eq ▸ hlam_lt2)
      hpQ hqQ hpq
    rw [List.nodup_append] at hnd
    exact fun heq => hnd.2.2 y₁ (List.head_mem hne1) y₂ (List.head_mem hne2) heq
  have h1 : ((F p q).map z).sum = z y₁ + ((F p q).tail.map z).sum := by
    cases hF : F p q with
    | nil => exact (hne1 hF).elim
    | cons u t => simp [y₁, hF]
  have h2 : ((F q p).map z).sum = z y₂ + ((F q p).tail.map z).sum := by
    cases hF : F q p with
    | nil => exact (hne2 hF).elim
    | cons u t => simp [y₂, hF]
  have ht1 := htail_bound p q hpQ hpX hqQ hqX hpq hne1
  have ht2 := htail_bound q p hqQ hqX hpQ hpX hpq.symm hne2
  have hpair := fan_pair_price_ge_two hFspec hz hpQ hqQ
  have hcap1 := hcap y₁
  have hcap2 := hcap y₂
  exact ⟨y₁, y₂, hy1_ne_y2,
    by linarith only [h1, h2, ht1, ht2, hpair, hcap2, heps_le_lam, hlam_nn],
    by linarith only [h1, h2, ht1, ht2, hpair, hcap1, heps_le_lam, hlam_nn]⟩

/-- Helper: any digraph `H` on `{a // a ∈ Q₀}` whose arcs obey reversed potential slack
`D(b, a) ≤ pot a - pot b + 3 * lam` with `3 * r * lam < 2` is acyclic. -/
private lemma aux_dag_acyclic_of_potential {D : Digraph V} {r : ℕ} {Q Q₀ : Finset V}
    {z pot : V → ℝ} (hz : IsFeasibleCyclePrice D z) {lam : ℝ} (hlam_nn : 0 ≤ lam)
    (h3r : (r : ℝ) * (3 * lam) < 2) (hQ₀_sub : Q₀ ⊆ Q) (hQ₀_le : Q₀.card ≤ r)
    (hreach : ∀ a ∈ Q, ∀ b ∈ Q, D.Reaches a b)
    (H : Digraph {a : V // a ∈ Q₀})
    (hH_dist : ∀ a b : {a : V // a ∈ Q₀}, H.adj a b →
      minTailCost D z b.1 a.1 ≤ pot a.1 - pot b.1 + 3 * lam) :
    ∀ c : List {a : V // a ∈ Q₀}, ¬ IsDirCycle H c := by
  intro c ⟨hcne, hcnd, hcw, hccl⟩
  have hchain : ∀ (l : List {a : V // a ∈ Q₀}) (hlne : l ≠ []), IsDirWalk H l →
      minTailCost D z (l.getLast hlne).1 (l.head hlne).1 ≤
        pot (l.head hlne).1 - pot (l.getLast hlne).1 + ((l.length - 1 : ℕ) : ℝ) * (3 * lam) := by
    intro l
    induction l with
    | nil => intro h; exact (h rfl).elim
    | cons x t ih =>
      intro _ hw
      cases t with
      | nil =>
        simp only [List.getLast_singleton, List.head_cons, List.length_singleton, Nat.sub_self,
          Nat.cast_zero, zero_mul, sub_self, add_zero]
        have hwalk0 : IsWalkFromTo D x.1 x.1 [x.1] := ⟨List.cons_ne_nil _ _, trivial, rfl, rfl⟩
        simpa [tailCost] using minTailCost_le_tailCost hz.1 hwalk0
      | cons y rest =>
        have hne_yr : y :: rest ≠ [] := List.cons_ne_nil _ _
        have hih := ih hne_yr hw.2
        have hxy := hH_dist x y hw.1
        have htri := minTailCost_triangle hz.1
          (hreach _ (hQ₀_sub ((y :: rest).getLast hne_yr).2) _ (hQ₀_sub y.2))
          (hreach _ (hQ₀_sub y.2) _ (hQ₀_sub x.2))
        simp only [List.getLast_cons hne_yr, List.head_cons, List.length_cons,
          Nat.add_sub_cancel] at hih ⊢
        have hcast : ((rest.length + 1 : ℕ) : ℝ) = (rest.length : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith only [htri, hih, hxy]
  cases c with
  | nil => exact (hcne rfl).elim
  | cons a₀ t =>
    cases t with
    | nil =>
      simp only [List.getLast_singleton, List.head_cons] at hccl
      exact H.loopless a₀ hccl
    | cons a₁ rest =>
      have hne_1 : a₁ :: rest ≠ [] := List.cons_ne_nil _ _
      have hchain1 := hchain (a₁ :: rest) hne_1 hcw.2
      have hcl_dist := hH_dist ((a₁ :: rest).getLast hne_1) a₀
        (by simpa [List.getLast_cons hne_1] using hccl)
      have hfirst_dist := hH_dist a₀ a₁ hcw.1
      have htri := minTailCost_triangle hz.1
        (hreach _ (hQ₀_sub a₀.2) _ (hQ₀_sub ((a₁ :: rest).getLast hne_1).2))
        (hreach _ (hQ₀_sub ((a₁ :: rest).getLast hne_1).2) _ (hQ₀_sub a₁.2))
      have hne01 : a₀.1 ≠ a₁.1 := fun h => H.loopless a₀ (by
        have heq : a₀ = a₁ := Subtype.ext h
        rw [heq] at hcw; exact heq ▸ hcw.1)
      have htwo := two_le_minTailCost_add_symm hz hne01
        (hreach _ (hQ₀_sub a₀.2) _ (hQ₀_sub a₁.2))
        (hreach _ (hQ₀_sub a₁.2) _ (hQ₀_sub a₀.2))
      have hlen_le : (a₀ :: a₁ :: rest).length ≤ r := by
        have h1 : (a₀ :: a₁ :: rest).toFinset.card ≤ Fintype.card {a : V // a ∈ Q₀} :=
          Finset.card_le_univ _
        rw [List.toFinset_card_of_nodup hcnd, Fintype.card_coe] at h1
        exact h1.trans hQ₀_le
      have hlen_real : ((rest.length : ℝ) + 2) ≤ (r : ℝ) := by
        have hnat : rest.length + 2 ≤ r := by
          simp only [List.length_cons] at hlen_le
          omega
        have hcast : ((rest.length + 2 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        exact hcast
      have hcast1 : ((a₁ :: rest).length - 1 : ℕ) = rest.length := by simp
      rw [hcast1] at hchain1
      simp only [List.head_cons] at hchain1
      have hbound_sum : (2 : ℝ) ≤ ((rest.length : ℝ) + 2) * (3 * lam) := by
        linarith only [htwo, htri, hchain1, hcl_dist, hfirst_dist]
      have hmul : ((rest.length : ℝ) + 2) * (3 * lam) ≤ (r : ℝ) * (3 * lam) :=
        mul_le_mul_of_nonneg_right hlen_real (by linarith only [hlam_nn])
      linarith only [hbound_sum, hmul, h3r]

omit [Fintype V] in
/-- Helper: on a fan path `F a q` meeting `X`, if every prefix ending in `X` has inclusive cost in
`[L(a, y), L(a, y) + lam]` and all `L(a, y)` lie within `lam` of `L(a, p)`, then all visits to `X`
after the first cost at most `3 * lam`. -/
private lemma sink_path_X_visits_bound {D : Digraph V} {Q X : Finset V} {F : V → V → List V}
    {z : V → ℝ} (hz : ∀ v, 0 ≤ z v) {lam : ℝ} {a p q : V}
    (haQ : a ∈ Q) (hqQ : q ∈ Q)
    (hFspec : ∀ u ∈ Q, ∀ w ∈ Q, ∃ hne : F u w ≠ [],
      (F u w).Nodup ∧ IsWalk D (F u w) ∧ D.adj u ((F u w).head hne) ∧ (F u w).getLast hne = w)
    (hswap : ∀ y ∈ X, |minInclCost D z a p - minInclCost D z a y| ≤ lam)
    (hpref : ∀ {u v : List V} (hu : u ≠ []) (hv : v ≠ []),
      a :: F a q = u ++ v.tail → IsWalk D u → IsWalk D v →
      u.head hu = a → ∀ {y : V}, u.getLast hu = y → v.head hv = y → v.getLast hv = q →
      y ∈ X →
      minInclCost D z a y ≤ inclCost z u ∧ inclCost z u ≤ minInclCost D z a y + lam)
    (hexX : ∃ y ∈ F a q, y ∈ X) :
    ∃ x₀ ∈ F a q, x₀ ∈ X ∧ ∑ v ∈ (F a q).toFinset ∩ X, z v ≤ z x₀ + 3 * lam := by
  obtain ⟨hneP, hndP, _, _, hlastP⟩ := hFspec a haQ q hqQ
  obtain ⟨y₁, y₂, l₁, mid, l₂, hy₁X, hy₂X, hPeq, hl₁, hl₂, hlast_mid⟩ :=
    list_first_last_in_finset X hndP hexX
  have hy₁P : y₁ ∈ F a q := by rw [hPeq]; simp
  have hwalk_aq : IsWalk D (a :: F a q) := (fan_walk_from_to hFspec haQ hqQ).choose_spec.1
  have hwalk_eq : a :: F a q = (a :: l₁ ++ [y₁]) ++ (mid ++ l₂) := by rw [hPeq]; simp
  have hwalk_eq2 : a :: F a q = (a :: l₁ ++ y₁ :: mid) ++ l₂ := by rw [hPeq]; simp
  let u₁ : List V := a :: l₁ ++ [y₁]
  let v₁ : List V := y₁ :: (mid ++ l₂)
  let u₂ : List V := a :: l₁ ++ y₁ :: mid
  let v₂ : List V := y₂ :: l₂
  have hu₁_ne : u₁ ≠ [] := List.cons_ne_nil _ _
  have hv₁_ne : v₁ ≠ [] := List.cons_ne_nil _ _
  have hu₂_ne : u₂ ≠ [] := List.cons_ne_nil _ _
  have hv₂_ne : v₂ ≠ [] := List.cons_ne_nil _ _
  have hwalk_aqD : IsDirWalk D (a :: F a q) := (isDirWalk_iff_cyclePacking_isWalk D _).mpr hwalk_aq
  have hu₁_w : IsWalk D u₁ := (isDirWalk_iff_cyclePacking_isWalk D _).mp
    (isDirWalk_of_append_left (hwalk_eq ▸ hwalk_aqD))
  have hv₁_w : IsWalk D v₁ := (isDirWalk_iff_cyclePacking_isWalk D _).mp
    (isDirWalk_of_append_right (by
      have hrew : a :: F a q = (a :: l₁) ++ v₁ := by rw [hPeq]; simp [v₁]
      exact hrew ▸ hwalk_aqD))
  have hu₂_w : IsWalk D u₂ := (isDirWalk_iff_cyclePacking_isWalk D _).mp
    (isDirWalk_of_append_left (hwalk_eq2 ▸ hwalk_aqD))
  have hsp : y₁ :: mid = (y₁ :: mid).dropLast ++ [y₂] := by
    conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil y₁ mid)]
    rw [hlast_mid]
  have hv₂_w : IsWalk D v₂ := (isDirWalk_iff_cyclePacking_isWalk D _).mp
    (isDirWalk_of_append_right (by
      have hrew : a :: F a q = (a :: l₁ ++ (y₁ :: mid).dropLast) ++ v₂ := by
        rw [hPeq, List.cons_append, List.cons_append]
        conv_lhs => rw [hsp]
        simp [v₂]
      exact hrew ▸ hwalk_aqD))
  have hv₁_last : v₁.getLast hv₁_ne = q := by
    have h1 : (F a q).getLast hneP = v₁.getLast hv₁_ne := by
      have hrew : F a q = l₁ ++ v₁ := by rw [hPeq]; simp [v₁]
      simp_rw [hrew]
      exact List.getLast_append_of_ne_nil _ hv₁_ne
    exact h1.symm.trans hlastP
  have hv₂_last : v₂.getLast hv₂_ne = q := by
    have h1 : (F a q).getLast hneP = v₂.getLast hv₂_ne := by
      have hrew : F a q = (l₁ ++ (y₁ :: mid).dropLast) ++ v₂ := by
        rw [hPeq, List.append_assoc]
        conv_lhs => rw [hsp]
        simp [v₂]
      simp_rw [hrew]
      exact List.getLast_append_of_ne_nil _ hv₂_ne
    exact h1.symm.trans hlastP
  have hu₁_last : u₁.getLast hu₁_ne = y₁ := by simp [u₁]
  have hu₂_last : u₂.getLast hu₂_ne = y₂ := by
    have h1 : u₂ = (a :: l₁) ++ (y₁ :: mid) := by simp [u₂]
    simp_rw [h1]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    exact hlast_mid
  have hb1 := hpref hu₁_ne hv₁_ne hwalk_eq hu₁_w hv₁_w rfl hu₁_last rfl hv₁_last hy₁X
  have hb2 := hpref hu₂_ne hv₂_ne hwalk_eq2 hu₂_w hv₂_w rfl hu₂_last rfl hv₂_last hy₂X
  have hsw1 := abs_le.mp (hswap y₁ hy₁X)
  have hsw2 := abs_le.mp (hswap y₂ hy₂X)
  have hdiff_u : inclCost z u₂ - inclCost z u₁ = (mid.map z).sum := by
    have hu21 : u₂ = u₁ ++ mid := by simp [u₁, u₂]
    unfold inclCost
    rw [hu21, List.map_append, List.sum_append]
    ring
  have hmid_le : (mid.map z).sum ≤ 3 * lam := by
    linarith only [hb1.1, hb2.2, hsw1.2, hsw2.1, hdiff_u]
  have hmid_nd : mid.Nodup := by
    rw [hPeq] at hndP
    have h1 := (List.nodup_append.mp hndP).1
    have h2 := (List.nodup_append.mp h1).2.1
    exact (List.nodup_cons.mp h2).2
  have hsub_er : ((F a q).toFinset ∩ X).erase y₁ ⊆ mid.toFinset := by
    intro v hv
    rcases Finset.mem_erase.mp hv with ⟨hvy₁, hvIX⟩
    rcases Finset.mem_inter.mp hvIX with ⟨hvP, hvX⟩
    have hvP' : v ∈ l₁ ++ y₁ :: mid ++ l₂ := hPeq ▸ List.mem_toFinset.mp hvP
    simp only [List.mem_append, List.mem_cons] at hvP'
    rcases hvP' with (hvl₁ | rfl | hvmid) | hvl₂
    · exact (hl₁ v hvl₁ hvX).elim
    · exact (hvy₁ rfl).elim
    · exact List.mem_toFinset.mpr hvmid
    · exact (hl₂ v hvl₂ hvX).elim
  have hsum_er : ∑ v ∈ ((F a q).toFinset ∩ X).erase y₁, z v ≤ (mid.map z).sum := by
    rw [← List.sum_toFinset z hmid_nd]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_er fun v _ _ => hz v
  have hsplit_er := Finset.add_sum_erase ((F a q).toFinset ∩ X) z
    (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hy₁P, hy₁X⟩)
  exact ⟨y₁, hy₁P, hy₁X, by linarith only [hmid_le, hsum_er, hsplit_er]⟩

/-- Helper for Case 2 (`|Q ∩ X| = 1`) of Two-Large-Prices. -/
private lemma two_large_prices_case_eq_one {D : Digraph V} {r : ℕ} (hr : 2 ≤ r)
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {eps lam : ℝ} (hlam_nn : 0 ≤ lam) (hlam_le_20 : lam ≤ 1 / 20)
    (heps_le_lam : eps ≤ lam) (h3r : (r : ℝ) * (3 * lam) < 2)
    (hlam_eq : (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) = lam)
    (hcap : ∀ v : V, z v ≤ 1 + eps)
    {Q X : Finset V} (hQfull : IsFullSet D r Q) (hQcard : Q.card = r)
    (hXt : IsTightSet D r Q X)
    (hXmin : ∀ Y : Finset V, IsTightSet D r Q Y → (Y ∩ Q).Nonempty → X.card ≤ Y.card)
    {F : V → V → List V}
    (hFspec : ∀ p ∈ Q, ∀ q ∈ Q, ∃ hne : F p q ≠ [],
      (F p q).Nodup ∧ IsWalk D (F p q) ∧ D.adj p ((F p q).head hne) ∧ (F p q).getLast hne = q)
    (hFdisj : ∀ p ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ v : V, v ∈ F p q₁ → v ∉ F p q₂)
    (ht1 : (Q ∩ X).card = 1) :
    ∃ u v : V, u ≠ v ∧ 1 - 9 * lam ≤ z u ∧ 1 - 9 * lam ≤ z v := by
  obtain ⟨p, hQX_eq⟩ := Finset.card_eq_one.mp ht1
  have hpQX : p ∈ Q ∩ X := hQX_eq.symm ▸ Finset.mem_singleton_self p
  have hpQ : p ∈ Q := (Finset.mem_inter.mp hpQX).1
  have hpX : p ∈ X := (Finset.mem_inter.mp hpQX).2
  let Q₀ : Finset V := Q.erase p
  have hQ₀_card : Q₀.card = r - 1 := by rw [Finset.card_erase_of_mem hpQ, hQcard]
  have hQ₀_ne : Q₀.Nonempty := Finset.card_pos.mp (by omega)
  have hQ₀_disj_X : ∀ a ∈ Q₀, a ∉ X := by
    intro a ha haX
    have haQX : a ∈ Q ∩ X := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase ha, haX⟩
    rw [hQX_eq, Finset.mem_singleton] at haQX
    exact (Finset.ne_of_mem_erase ha) haQX
  have hQy_full : ∀ y ∈ X, IsFullSet D r (insert y Q₀) ∧ (insert y Q₀).card = r := by
    intro y hyX
    by_cases hyp : y = p
    · subst hyp
      have heq : insert y Q₀ = Q := Finset.insert_erase hpQ
      rw [heq]; exact ⟨hQfull, hQcard⟩
    · have hyQ : y ∉ Q := fun hyQ' => by
        have : y ∈ Q ∩ X := Finset.mem_inter.mpr ⟨hyQ', hyX⟩
        rw [hQX_eq, Finset.mem_singleton] at this
        exact hyp this
      have hfull' := minimal_tight_replacement hQfull hXt hXmin hpQ hpX hyX hyQ
      have hy_not : y ∉ Q₀ := fun h => hyQ (Finset.mem_of_mem_erase h)
      refine ⟨hfull', ?_⟩
      rw [Finset.card_insert_of_notMem hy_not, hQ₀_card]; omega
  let pot : V → ℝ := fun a => 2 - minInclCost D z a p
  have hswap_L : ∀ a ∈ Q₀, ∀ y ∈ X,
      |minInclCost D z a p - minInclCost D z a y| ≤ lam := by
    intro a haQ₀ y hyX
    have haQ : a ∈ Q := Finset.mem_of_mem_erase haQ₀
    have hap : a ≠ p := Finset.ne_of_mem_erase haQ₀
    by_cases hyp : y = p
    · subst hyp; simp [hlam_nn]
    · have hyQ : y ∉ Q := fun hyQ' => by
        have : y ∈ Q ∩ X := Finset.mem_inter.mpr ⟨hyQ', hyX⟩
        rw [hQX_eq, Finset.mem_singleton] at this
        exact hyp this
      have hst := target_swap_stability (by omega) hdeg hz hQfull hQcard hpQ hyQ
        (hQy_full y hyX).1 haQ hap
      rwa [hlam_eq] at hst
  have hD_bounds : ∀ a ∈ Q₀, ∀ y ∈ X,
      D.Reaches a y ∧ D.Reaches y a ∧
      2 - z y - pot a - lam ≤ minTailCost D z a y ∧
      z y + pot a - lam ≤ minTailCost D z y a := by
    intro a haQ₀ y hyX
    have hay_ne : a ≠ y := fun h => hQ₀_disj_X a haQ₀ (h ▸ hyX)
    obtain ⟨hfull_y, hcard_y⟩ := hQy_full y hyX
    obtain ⟨Fy, hFy_spec, _, _⟩ := exists_fan_of_fullSet hdeg hfull_y hcard_y
    have haQy : a ∈ insert y Q₀ := Finset.mem_insert_of_mem haQ₀
    have hyQy : y ∈ insert y Q₀ := Finset.mem_insert_self y Q₀
    have hray : D.Reaches a y := fan_reaches hFy_spec haQy hyQy
    have hrya : D.Reaches y a := fan_reaches hFy_spec hyQy haQy
    have htwo := two_le_minTailCost_add_symm hz hay_ne hray hrya
    have hsw := abs_le.mp (hswap_L a haQ₀ y hyX)
    dsimp only [minInclCost, pot] at hsw ⊢
    exact ⟨hray, hrya, by linarith only [hsw.2], by linarith only [htwo, hsw.1]⟩
  let H : Digraph {a : V // a ∈ Q₀} :=
    { adj := fun a b => a ≠ b ∧ ∃ y ∈ X, y ∈ F a.1 b.1
      loopless := fun _ h => h.1 rfl }
  have hH_dist : ∀ a b : {a : V // a ∈ Q₀}, H.adj a b →
      minTailCost D z b.1 a.1 ≤ pot a.1 - pot b.1 + 3 * lam := by
    intro a b ⟨hab_sub, y, hyX, hyF⟩
    have hab : a.1 ≠ b.1 := fun h => hab_sub (Subtype.ext h)
    have haQ : a.1 ∈ Q := Finset.mem_of_mem_erase a.2
    have hbQ : b.1 ∈ Q := Finset.mem_of_mem_erase b.2
    obtain ⟨hne_w, hw, hhead_w, hlast_w⟩ := fan_walk_from_to hFspec haQ hbQ
    have hy_w : y ∈ a.1 :: F a.1 b.1 := List.mem_cons_of_mem _ hyF
    obtain ⟨u, v, hu, hv, _, _, huw, hvw, huh, hul, hvh, hvl, htc, _⟩ :=
      walk_split_at_mem z hne_w hw hy_w
    have h1 : minTailCost D z a.1 y ≤ tailCost z u :=
      minTailCost_le_tailCost hz.1 ⟨hu, huw, huh.trans hhead_w, hul⟩
    have h2 : minTailCost D z y b.1 ≤ tailCost z v :=
      minTailCost_le_tailCost hz.1 ⟨hv, hvw, hvh, hvl.trans hlast_w⟩
    have hb1 := (hD_bounds a.1 a.2 y hyX).2.2.1
    have hb2 := (hD_bounds b.1 b.2 y hyX).2.2.2
    have htc_ab : tailCost z (a.1 :: F a.1 b.1) = z a.1 + ((F a.1 b.1).map z).sum - z b.1 := by
      have hinc := inclCost_eq_tailCost_add (z := z) hne_w
      rw [hlast_w] at hinc
      simp only [inclCost, List.map_cons, List.sum_cons] at hinc
      linarith only [hinc]
    have hba_le : minTailCost D z b.1 a.1 ≤ z b.1 + ((F b.1 a.1).map z).sum - z a.1 := by
      have hdist := (fan_distance_and_excess_bounds (by omega) hQcard hFspec hFdisj hz hbQ haQ hab.symm).2.2.1
      dsimp only [minInclCost] at hdist
      linarith only [hdist]
    have hslack := fan_pair_slack_le_lambda (by omega) hQcard hFspec hFdisj hz haQ hbQ hab
    rw [hlam_eq] at hslack
    linarith only [htc, h1, h2, hb1, hb2, htc_ab, hba_le, hslack]
  have hH_acyc : ∀ c : List {a : V // a ∈ Q₀}, ¬ IsDirCycle H c :=
    aux_dag_acyclic_of_potential hz hlam_nn h3r (Finset.erase_subset p Q)
      (by dsimp only [Q₀] at hQ₀_card; omega)
      (fun a ha b hb => fan_reaches hFspec ha hb) H hH_dist
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic Q₀.card H (Fintype.card_coe Q₀) hH_acyc
  have hQ₀_pos : 0 < Q₀.card := Finset.card_pos.mpr hQ₀_ne
  let aSub : {a : V // a ∈ Q₀} := ord.symm ⟨Q₀.card - 1, by omega⟩
  let a : V := aSub.1
  have haQ₀ : a ∈ Q₀ := aSub.2
  have haQ : a ∈ Q := Finset.mem_of_mem_erase haQ₀
  have hap : a ≠ p := Finset.ne_of_mem_erase haQ₀
  have haX : a ∉ X := hQ₀_disj_X a haQ₀
  have ha_sink : ∀ b ∈ Q₀, b ≠ a → ∀ y ∈ X, y ∉ F a b := by
    intro b hbQ₀ hba y hyX hyF
    have hadj : H.adj aSub ⟨b, hbQ₀⟩ := ⟨fun h => hba (congrArg Subtype.val h).symm, y, hyX, hyF⟩
    have hlt := hord aSub ⟨b, hbQ₀⟩ hadj
    simp only [aSub, Equiv.apply_symm_apply] at hlt
    have hb_lt := (ord ⟨b, hbQ₀⟩).isLt
    omega
  -- Prefix inclusive cost bounds on `a :: F a p` and `a :: F a a`:
  have hpref_ap : ∀ {u v : List V} (hu : u ≠ []) (hv : v ≠ []),
      a :: F a p = u ++ v.tail → IsWalk D u → IsWalk D v →
      u.head hu = a → ∀ {y : V}, u.getLast hu = y → v.head hv = y → v.getLast hv = p →
      y ∈ X →
      minInclCost D z a y ≤ inclCost z u ∧ inclCost z u ≤ minInclCost D z a y + lam := by
    intro u v hu hv hsplit huw hvw huh y hul hvh hvl hyX
    have hlo : minInclCost D z a y ≤ inclCost z u :=
      minInclCost_le_inclCost hz.1 ⟨hu, huw, huh, hul⟩
    obtain ⟨uStar, ⟨hus_ne, hus_w, hus_h, hus_l⟩, _, hus_c⟩ :=
      exists_minTailCost_path hz.1 (hD_bounds a haQ₀ y hyX).1
    let w' : List V := uStar.dropLast ++ v
    have hw'_ne : w' ≠ [] := List.append_ne_nil_of_right_ne_nil _ hv
    have hw'_w : IsWalk D w' := (isDirWalk_iff_cyclePacking_isWalk D w').mp
      (isDirWalk_dropLast_append hus_ne hv
        ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hus_w)
        ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hvw) (hus_l.trans hvh.symm))
    have hw'_h : w'.head hw'_ne = a := by
      cases uStar with
      | nil => exact (hus_ne rfl).elim
      | cons x t =>
        cases t with
        | nil =>
          simp only [List.head_cons] at hus_h
          simp only [List.getLast_singleton] at hus_l
          simp only [w', List.dropLast_singleton, List.nil_append, hvh, ← hus_l, hus_h]
        | cons b r => simpa [w', List.dropLast_cons_of_ne_nil (List.cons_ne_nil b r)] using hus_h
    have hw'_l : w'.getLast hw'_ne = p := by
      simpa [w', List.getLast_append_of_ne_nil _ hv] using hvl
    have hLp_le : minInclCost D z a p ≤ inclCost z w' :=
      minInclCost_le_inclCost hz.1 ⟨hw'_ne, hw'_w, hw'_h, hw'_l⟩
    have hw'_cost : inclCost z w' = minInclCost D z a y + (v.tail.map z).sum := by
      have hv_eq : v = y :: v.tail := by
        cases v with
        | nil => exact (hv rfl).elim
        | cons h t => simp only [List.head_cons] at hvh; simp [hvh]
      unfold inclCost minInclCost
      rw [← hus_c]
      unfold tailCost
      dsimp only [w']
      rw [List.map_append, List.sum_append]
      conv_lhs => rw [hv_eq]
      simp only [List.map_cons, List.sum_cons]
      ring
    have hfull_cost : z a + ((F a p).map z).sum = inclCost z u + (v.tail.map z).sum := by
      have := congrArg (fun l => (l.map z).sum) hsplit
      simpa [inclCost, List.map_append, List.sum_append] using this
    have hdist := fan_distance_and_excess_bounds (by omega) hQcard hFspec hFdisj hz haQ hpQ hap
    have hslack := fan_pair_slack_le_lambda (by omega) hQcard hFspec hFdisj hz haQ hpQ hap
    rw [hlam_eq] at hslack
    have hex_p := hdist.2.2.2
    exact ⟨hlo, by linarith only [hLp_le, hw'_cost, hfull_cost, hex_p, hslack]⟩
  have hpref_aa : ∀ {u v : List V} (hu : u ≠ []) (hv : v ≠ []),
      a :: F a a = u ++ v.tail → IsWalk D u → IsWalk D v →
      u.head hu = a → ∀ {y : V}, u.getLast hu = y → v.head hv = y → v.getLast hv = a →
      y ∈ X →
      minInclCost D z a y ≤ inclCost z u ∧ inclCost z u ≤ minInclCost D z a y + lam := by
    intro u v hu hv hsplit huw hvw huh y hul hvh hvl hyX
    have hlo : minInclCost D z a y ≤ inclCost z u :=
      minInclCost_le_inclCost hz.1 ⟨hu, huw, huh, hul⟩
    have hay_ne : a ≠ y := fun h => haX (h ▸ hyX)
    have h2_le : (2 : ℝ) ≤ minTailCost D z a y + tailCost z v := by
      have htwo := two_le_minTailCost_add_symm hz hay_ne (hD_bounds a haQ₀ y hyX).1
        (hD_bounds a haQ₀ y hyX).2.1
      have hv_ge : minTailCost D z y a ≤ tailCost z v :=
        minTailCost_le_tailCost hz.1 ⟨hv, hvw, hvh, hvl⟩
      linarith only [htwo, hv_ge]
    have hv_cost : tailCost z v + z a = z y + (v.tail.map z).sum := by
      have h1 := inclCost_eq_tailCost_add (z := z) hv
      rw [hvl] at h1
      have hv_eq : v = y :: v.tail := by
        cases v with
        | nil => exact (hv rfl).elim
        | cons h t => simp only [List.head_cons] at hvh; simp [hvh]
      unfold inclCost at h1
      conv_lhs at h1 => rw [hv_eq]
      simp only [List.map_cons, List.sum_cons] at h1
      linarith only [h1]
    have hfull_cost : z a + ((F a a).map z).sum = inclCost z u + (v.tail.map z).sum := by
      have := congrArg (fun l => (l.map z).sum) hsplit
      simpa [inclCost, List.map_append, List.sum_append] using this
    have hrow_sl := fan_row_slack_le_lambda (by omega) hQcard hFspec hFdisj hz haQ
    rw [hlam_eq] at hrow_sl
    have hmiss_nn : 0 ≤ ∑ w ∈ fanMissed Q F a, z w := Finset.sum_nonneg fun w _ => hz.1 w
    have hpair_nn : 0 ≤ ∑ q' ∈ Q.erase a, (((F a q').map z).sum + ((F q' a).map z).sum - 2) :=
      Finset.sum_nonneg fun q' hq' =>
        sub_nonneg.mpr (fan_pair_price_ge_two hFspec hz haQ (Finset.mem_of_mem_erase hq'))
    have hdiag_sl : ((F a a).map z).sum - 2 ≤ lam := by linarith only [hrow_sl, hmiss_nn, hpair_nn]
    dsimp only [minInclCost]
    exact ⟨hlo, by linarith only [h2_le, hv_cost, hfull_cost, hdiag_sl]⟩
  have hex_ap : ∃ y ∈ F a p, y ∈ X := by
    obtain ⟨hne, _, _, _, hlast⟩ := hFspec a haQ p hpQ
    exact ⟨p, by have h := List.getLast_mem hne; rwa [hlast] at h, hpX⟩
  obtain ⟨x₁, hx₁_ap, _, hsum_ap⟩ :=
    sink_path_X_visits_bound hz.1 haQ hpQ hFspec (hswap_L a haQ₀) hpref_ap hex_ap
  have hX_cover : X ⊆ fanMissed Q F a ∪ ((F a p).toFinset ∩ X) ∪ ((F a a).toFinset ∩ X) := by
    intro y hyX
    by_cases hyM : y ∈ fanMissed Q F a
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hyM)
    · have hyU : y ∈ Q.biUnion fun q => (F a q).toFinset := by
        by_contra hnot
        exact hyM (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩)
      obtain ⟨q, hqQ, hyFq⟩ := Finset.mem_biUnion.mp hyU
      by_cases hqp : q = p
      · subst hqp
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyFq, hyX⟩))
      · by_cases hqa : q = a
        · subst hqa
          exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hyFq, hyX⟩)
        · exfalso
          exact ha_sink q (Finset.mem_erase.mpr ⟨hqp, hqQ⟩) hqa y hyX (List.mem_toFinset.mp hyFq)
  have hX_ge2 : (2 : ℝ) ≤ ∑ v ∈ X, z v := tight_set_price_ge_two hQcard hXt hFspec hFdisj hz hpQ hpX
  have hmiss_le : ∑ v ∈ fanMissed Q F a, z v ≤ lam := by
    have hrow_sl := fan_row_slack_le_lambda (by omega) hQcard hFspec hFdisj hz haQ
    rw [hlam_eq] at hrow_sl
    have h1 : 0 ≤ ((F a a).map z).sum - 2 := sub_nonneg.mpr (fan_diag_price_ge_two hFspec hz haQ)
    have h2 : 0 ≤ ∑ q' ∈ Q.erase a, (((F a q').map z).sum + ((F q' a).map z).sum - 2) :=
      Finset.sum_nonneg fun q' hq' =>
        sub_nonneg.mpr (fan_pair_price_ge_two hFspec hz haQ (Finset.mem_of_mem_erase hq'))
    linarith only [hrow_sl, h1, h2]
  have hsum_X_le : ∑ v ∈ X, z v ≤
      (∑ v ∈ fanMissed Q F a, z v) +
      (∑ v ∈ (F a p).toFinset ∩ X, z v) +
      (∑ v ∈ (F a a).toFinset ∩ X, z v) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hX_cover (fun v _ _ => hz.1 v)
    have h2 := Finset.sum_union_inter (f := z) (s₁ := fanMissed Q F a ∪ ((F a p).toFinset ∩ X))
      (s₂ := (F a a).toFinset ∩ X)
    have h2nn : 0 ≤ ∑ v ∈ (fanMissed Q F a ∪ ((F a p).toFinset ∩ X)) ∩ ((F a a).toFinset ∩ X), z v :=
      Finset.sum_nonneg fun v _ => hz.1 v
    have h3 := Finset.sum_union_inter (f := z) (s₁ := fanMissed Q F a)
      (s₂ := (F a p).toFinset ∩ X)
    have h3nn : 0 ≤ ∑ v ∈ fanMissed Q F a ∩ ((F a p).toFinset ∩ X), z v :=
      Finset.sum_nonneg fun v _ => hz.1 v
    linarith only [h1, h2, h2nn, h3, h3nn]
  have hex_aa : ∃ y ∈ F a a, y ∈ X := by
    by_contra hno
    push Not at hno
    have hemp : (F a a).toFinset ∩ X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      rcases Finset.mem_inter.mp hy with ⟨hyF, hyX⟩
      exact hno y (List.mem_toFinset.mp hyF) hyX
    rw [hemp, Finset.sum_empty] at hsum_X_le
    have hcap1 := hcap x₁
    linarith only [hX_ge2, hsum_X_le, hmiss_le, hsum_ap, hcap1, heps_le_lam, hlam_le_20]
  obtain ⟨x₂, hx₂_aa, _, hsum_aa⟩ :=
    sink_path_X_visits_bound hz.1 haQ haQ hFspec (hswap_L a haQ₀) hpref_aa hex_aa
  have hx1_ne_x2 : x₁ ≠ x₂ := fun heq =>
    hFdisj a haQ p hpQ a haQ hap.symm x₁ hx₁_ap (heq ▸ hx₂_aa)
  have hcap1 := hcap x₁
  have hcap2 := hcap x₂
  exact ⟨x₁, x₂, hx1_ne_x2,
    by linarith only [hX_ge2, hsum_X_le, hmiss_le, hsum_ap, hsum_aa, hcap2, heps_le_lam, hlam_nn],
    by linarith only [hX_ge2, hsum_X_le, hmiss_le, hsum_ap, hsum_aa, hcap1, heps_le_lam, hlam_nn]⟩

omit [DecidableEq V] in
/-- **Two-Large-Prices Lemma:**
Let `r ≥ 2`, `δ^+(D) ≥ r`, `z` a feasible cycle price with `z(V) = r + 1 + ε` where
`0 ≤ ε ≤ 1 / (10 * r^2)`, and `λ = r * ε`. Then two distinct vertices have price at least
`1 - 9 * λ`. -/
theorem two_large_prices [Nonempty V] {D : Digraph V} {r : ℕ} (hr : 2 ≤ r)
    (hdeg : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {eps : ℝ} (heps0 : 0 ≤ eps) (heps_le : eps ≤ 1 / (10 * (r : ℝ) ^ 2))
    (hsum : ∑ v : V, z v = (r : ℝ) + 1 + eps) :
    ∃ u v : V, u ≠ v ∧ 1 - 9 * ((r : ℝ) * eps) ≤ z u ∧ 1 - 9 * ((r : ℝ) * eps) ≤ z v := by
  set lam : ℝ := (r : ℝ) * eps
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlam_eq : (r : ℝ) * (∑ v : V, z v) - (r : ℝ) * ((r : ℝ) + 1) = lam := by
    rw [hsum]; dsimp only [lam]; ring
  have hlam_nn : 0 ≤ lam := mul_nonneg (le_of_lt hr_pos) heps0
  have heps_lt1 : eps < 1 := by
    have h1 : (40 : ℝ) ≤ 10 * (r : ℝ) ^ 2 := by nlinarith
    have h2 : 1 / (10 * (r : ℝ) ^ 2) ≤ 1 / 40 := one_div_le_one_div_of_le (by norm_num) h1
    linarith only [heps_le, h2]
  have hlam_le : lam ≤ 1 / (10 * (r : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left heps_le (le_of_lt hr_pos)
    have h2 : (r : ℝ) * (1 / (10 * (r : ℝ) ^ 2)) = 1 / (10 * (r : ℝ)) := by
      field_simp [ne_of_gt hr_pos]
    linarith only [h1, h2]
  have hlam_le_20 : lam ≤ 1 / 20 := by
    have h1 : (20 : ℝ) ≤ 10 * (r : ℝ) := by linarith only [hr_ge2]
    exact hlam_le.trans (one_div_le_one_div_of_le (by norm_num) h1)
  have hlam_lt2 : lam < 2 := by linarith only [hlam_le_20]
  have heps_le_lam : eps ≤ lam := by nlinarith
  have h3r : (r : ℝ) * (3 * lam) < 2 := by
    have h1 := mul_le_mul_of_nonneg_left hlam_le (le_of_lt hr_pos)
    have h2 : (r : ℝ) * (1 / (10 * (r : ℝ))) = 1 / 10 := by field_simp [ne_of_gt hr_pos]
    linarith only [h1, h2]
  have hcap : ∀ v : V, z v ≤ 1 + eps := fun v => by
    have := vertex_price_le_total_sub_deg hr hdeg hz v
    linarith only [this, hsum]
  obtain ⟨Q, hQfull, hQmin⟩ := exists_minimal_fullSet hdeg
  have hQcard : Q.card = r :=
    minimal_fullSet_card_eq (by omega) hdeg hz (by linarith only [hsum, heps_lt1]) hQfull hQmin
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  let tightMeetQ : Finset (Finset V) :=
    Finset.univ.filter fun Y => IsTightSet D r Q Y ∧ (Y ∩ Q).Nonempty
  have htMQ_ne : tightMeetQ.Nonempty := by
    obtain ⟨q₀, hq₀Q⟩ := hQne
    obtain ⟨Y₀, hY₀t, hq₀Y₀⟩ := exists_tight_mem_of_minimal_full hQfull hQmin hq₀Q
    exact ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY₀t, q₀, Finset.mem_inter.mpr ⟨hq₀Y₀, hq₀Q⟩⟩⟩
  obtain ⟨X, hXmem, hXmin'⟩ := tightMeetQ.exists_min_image Finset.card htMQ_ne
  have hXt : IsTightSet D r Q X := (Finset.mem_filter.mp hXmem).2.1
  have hXQ_ne : (X ∩ Q).Nonempty := (Finset.mem_filter.mp hXmem).2.2
  have hXmin : ∀ Y : Finset V, IsTightSet D r Q Y → (Y ∩ Q).Nonempty → X.card ≤ Y.card :=
    fun Y hYt hYQ => hXmin' Y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYt, hYQ⟩)
  obtain ⟨F, hFspec, hFdisj, hFint⟩ := exists_fan_of_fullSet hdeg hQfull hQcard
  have ht_pos : 1 ≤ (Q ∩ X).card := by
    rw [Finset.inter_comm]; exact Finset.card_pos.mpr hXQ_ne
  by_cases ht2 : 2 ≤ (Q ∩ X).card
  · exact two_large_prices_case_ge_two hr hdeg hz hlam_nn hlam_lt2 heps_le_lam hlam_eq hcap
      hQfull hQcard hXt hXmin hFspec hFdisj hFint ht2
  · exact two_large_prices_case_eq_one hr hdeg hz hlam_nn hlam_le_20 heps_le_lam h3r hlam_eq hcap
      hQfull hQcard hXt hXmin hFspec hFdisj (by omega)

end TwoLargePrices

/-! ## Section 4: Inductive Peeling to Final Acyclic `F`, Gap Equivalence, & Unique Binary Dual -/

section GapEquivalenceAndUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Residual mass ceiling `ρ_d = 1 / (10 * d^2)` after peeling `d` large-price vertices. -/
noncomputable def gapRho (d : ℕ) : ℝ :=
  1 / (10 * (d : ℝ) ^ 2)

/-- Degree-only fractional gap threshold `η_d = 1 / (10 * d^2 * (1 + 18 * d)^((d + 1) / 2))`. -/
noncomputable def gapEta (d : ℕ) : ℝ :=
  1 / (10 * (d : ℝ) ^ 2 * (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2))

lemma gapRho_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gapRho d := by
  unfold gapRho
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  positivity

lemma gapEta_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gapEta d := by
  unfold gapEta
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  positivity

lemma gapEta_mul_pow {d : ℕ} (hd : 2 ≤ d) :
    gapEta d * (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2) = gapRho d := by
  unfold gapEta gapRho
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hb_pos : (0 : ℝ) < (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2) := by positivity
  field_simp [ne_of_gt hd_pos, ne_of_gt hb_pos]

lemma gapRho_le_inv40 {d : ℕ} (hd : 2 ≤ d) : gapRho d ≤ 1 / 40 := by
  unfold gapRho
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

lemma gapEta_le_inv1480 {d : ℕ} (hd : 2 ≤ d) : gapEta d ≤ 1 / 1480 := by
  unfold gapEta
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (40 : ℝ) ≤ 10 * (d : ℝ) ^ 2 := by nlinarith
  have hbase : (37 : ℝ) ≤ 1 + 18 * (d : ℝ) := by linarith only [hd2]
  have hexp : 1 ≤ (d + 1) / 2 := by omega
  have hpow : (37 : ℝ) ≤ (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2) := by
    calc (37 : ℝ) = 37 ^ 1 := by ring
      _ ≤ (1 + 18 * (d : ℝ)) ^ 1 := by simpa using hbase
      _ ≤ (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2) :=
            pow_le_pow_right₀ (by linarith only [hbase]) hexp
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

omit [Fintype V] [DecidableEq V] in
/-- A feasible cycle price on `D` restricts to a feasible cycle price on any induced subdigraph
`D.induce S`. -/
lemma isFeasibleCyclePrice_induce {D : Digraph V} {z : V → ℝ}
    (hz : IsFeasibleCyclePrice D z) (S : Finset V) :
    IsFeasibleCyclePrice (D.induce S) (fun x => z x.1) := by
  refine ⟨fun x => hz.1 x.1, fun c ⟨hne, hnd, hw, hcl⟩ => ?_⟩
  have hwalk : ∀ l : List {v : V // v ∈ S}, IsWalk (D.induce S) l → IsWalk D (l.map Subtype.val) := by
    intro l
    induction l with
    | nil => intro _; trivial
    | cons a t ih =>
      cases t with
      | nil => intro _; trivial
      | cons b r => intro h; exact ⟨h.1, ih h.2⟩
  have hcD : IsDirectedCycle D (c.map Subtype.val) :=
    ⟨by intro h; exact hne (List.map_eq_nil_iff.mp h), hnd.map Subtype.val_injective,
      hwalk c hw, by rw [List.getLast_map, List.head_map]; exact hcl⟩
  have hge := hz.2 (c.map Subtype.val) hcD
  simpa [List.map_map] using hge

omit [Fintype V] [DecidableEq V] in
/-- Out-degree in `D.induce S` equals the number of out-neighbors inside `S`. -/
lemma outDeg_induce_eq {D : Digraph V} {S : Finset V} (u : {v : V // v ∈ S}) :
    DATG.Core.CyclePacking.outDeg (D.induce S) u = (S.filter fun w => D.adj u.1 w).card := by
  unfold DATG.Core.CyclePacking.outDeg
  refine Finset.card_bij (fun x _ => x.1)
    (fun x hx => Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun w hw => ?_)
  rcases Finset.mem_filter.mp hw with ⟨hwS, huw⟩
  exact ⟨⟨w, hwS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, rfl⟩

/-- **Parity-Aware Large-Price Peeling Induction:**
Iteratively deletes `2` large-price vertices at even `r` and `1` at odd `r` (never visiting `r = 1`)
until `r = 0`, producing a nonempty complement `F ⊆ S` with `|S \ F| = r`, residual mass at most
`1 + eps * (1 + 18 * d)^((r + 1)/2)`, and exact unit weights on `S \ F` whenever `eps = 0`. -/
lemma inductive_large_price_peeling {D : Digraph V} {d : ℕ} (hd : 2 ≤ d)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) :
    ∀ (r : ℕ) (S : Finset V) (eps : ℝ),
      S.Nonempty → (r = 0 ∨ 2 ≤ r) → r ≤ d →
      (∀ u ∈ S, r ≤ (S.filter fun w => D.adj u w).card) →
      0 ≤ eps → ∑ v ∈ S, z v ≤ (r : ℝ) + 1 + eps →
      eps * (1 + 18 * (d : ℝ)) ^ ((r + 1) / 2) ≤ gapRho d →
      ∃ F : Finset V, F ⊆ S ∧ F.Nonempty ∧ (S \ F).card = r ∧
        ∑ v ∈ F, z v ≤ 1 + eps * (1 + 18 * (d : ℝ)) ^ ((r + 1) / 2) ∧
        (eps = 0 → ∀ t ∈ S \ F, z t = 1) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro S eps hSne hr_par hr_le hdegS heps0 hsumS hpow_le
    rcases hr_par with rfl | hr2
    · refine ⟨S, Finset.Subset.refl S, hSne, by simp, ?_, by simp⟩
      simpa using hsumS
    · have : Nonempty {v : V // v ∈ S} := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
      have hdegDS : ∀ u : {v : V // v ∈ S}, r ≤ DATG.Core.CyclePacking.outDeg (D.induce S) u := by
        intro u; rw [outDeg_induce_eq]; exact hdegS u.1 u.2
      have hzS : IsFeasibleCyclePrice (D.induce S) (fun x => z x.1) :=
        isFeasibleCyclePrice_induce hz S
      have hsum_coe : ∑ x : {v : V // v ∈ S}, z x.1 = ∑ v ∈ S, z v := Finset.sum_coe_sort S z
      set eps_cur : ℝ := (∑ x : {v : V // v ∈ S}, z x.1) - ((r : ℝ) + 1)
      have heps_cur0 : 0 ≤ eps_cur := by
        have hlb := ai_yi_cycle_price_on D hz S r hSne (by omega) hdegS
        dsimp only [eps_cur]; linarith only [hsum_coe, hlb]
      have heps_cur_le_eps : eps_cur ≤ eps := by
        dsimp only [eps_cur]; linarith only [hsum_coe, hsumS]
      have h18_ge1 : (1 : ℝ) ≤ 1 + 18 * (d : ℝ) := by
        have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith only [this]
      have hpow_ge1 : (1 : ℝ) ≤ (1 + 18 * (d : ℝ)) ^ ((r + 1) / 2) := one_le_pow₀ h18_ge1
      have heps_le_rho : eps ≤ gapRho d := by
        have := mul_le_mul_of_nonneg_left hpow_ge1 heps0
        linarith only [this, hpow_le]
      have hr_le_d_real : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr_le
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have heps_cur_le : eps_cur ≤ 1 / (10 * (r : ℝ) ^ 2) := by
        have hrho_le : gapRho d ≤ 1 / (10 * (r : ℝ) ^ 2) := by
          unfold gapRho
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith only [heps_cur_le_eps, heps_le_rho, hrho_le]
      have hsum_eq : ∑ x : {v : V // v ∈ S}, z x.1 = (r : ℝ) + 1 + eps_cur := by
        dsimp only [eps_cur]; ring
      obtain ⟨u, v, huv_sub, hzu, hzv⟩ :=
        two_large_prices hr2 hdegDS hzS heps_cur0 heps_cur_le hsum_eq
      have huv : u.1 ≠ v.1 := fun h => huv_sub (Subtype.ext h)
      have hcap_u : z u.1 ≤ 1 + eps_cur := by
        have := vertex_price_le_total_sub_deg hr2 hdegDS hzS u
        linarith only [this, hsum_eq]
      have hcap_v : z v.1 ≤ 1 + eps_cur := by
        have := vertex_price_le_total_sub_deg hr2 hdegDS hzS v
        linarith only [this, hsum_eq]
      have hScard_ge : r + 1 ≤ S.card := by
        have hsub : insert u.1 (S.filter fun w => D.adj u.1 w) ⊆ S := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwf
          · exact u.2
          · exact (Finset.mem_filter.mp hwf).1
        have hnot : u.1 ∉ S.filter fun w => D.adj u.1 w := by simp [D.loopless]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot] at hle
        have hdu := hdegS u.1 u.2
        omega
      let eps' : ℝ := (1 + 18 * (d : ℝ)) * eps
      have heps'0 : 0 ≤ eps' := mul_nonneg (by linarith only [h18_ge1]) heps0
      by_cases heven : r % 2 = 0
      · -- Even `r ≥ 2`: delete both `u` and `v`, drop to `r' = r - 2`.
        let K : Finset V := {u.1, v.1}
        let S' : Finset V := S \ K
        have hKsub : K ⊆ S := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
          · exact u.2
          · rw [Finset.mem_singleton.mp h]; exact v.2
        have hKcard : K.card = 2 := Finset.card_pair huv
        have hS'card : S'.card = S.card - 2 := by
          rw [Finset.card_sdiff_of_subset hKsub, hKcard]
        have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hdegS' : ∀ w ∈ S', r - 2 ≤ (S'.filter fun y => D.adj w y).card := by
          intro w hwS'
          have hwS : w ∈ S := (Finset.mem_sdiff.mp hwS').1
          have hsub : (S.filter fun y => D.adj w y) ⊆ (S'.filter fun y => D.adj w y) ∪ K := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyS, hwy⟩
            by_cases hyK : y ∈ K
            · exact Finset.mem_union_right _ hyK
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyS, hyK⟩, hwy⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hdw := hdegS w hwS
          omega
        have hsum_split : (∑ w ∈ S', z w) + (z u.1 + z v.1) = ∑ w ∈ S, z w := by
          have hpart := Finset.sum_sdiff (f := z) hKsub
          have hKsum : ∑ w ∈ K, z w = z u.1 + z v.1 := Finset.sum_pair huv
          linarith only [hpart, hKsum]
        have hsumS' : ∑ w ∈ S', z w ≤ ((r - 2 : ℕ) : ℝ) + 1 + eps' := by
          have hcast : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
            simpa using (Nat.cast_sub hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - (2 : ℕ))
          rw [hcast]
          have h1 : (r : ℝ) * eps_cur ≤ (d : ℝ) * eps := by nlinarith
          dsimp only [eps']
          linarith only [hsum_split, hsum_coe, hsum_eq, hzu, hzv, heps_cur_le_eps, h1]
        have hexp_eq : (r - 2 + 1) / 2 + 1 = (r + 1) / 2 := by omega
        have hpow_eq : eps' * (1 + 18 * (d : ℝ)) ^ ((r - 2 + 1) / 2) =
            eps * (1 + 18 * (d : ℝ)) ^ ((r + 1) / 2) := by
          dsimp only [eps']
          rw [← hexp_eq, pow_succ]
          ring
        obtain ⟨F, hFS', hFne, hFcard, hFsum, hFzero⟩ :=
          ih (r - 2) (by omega) S' eps' hS'ne (by omega) (by omega) hdegS' heps'0 hsumS'
            (hpow_eq.symm ▸ hpow_le)
        have hFS : F ⊆ S := hFS'.trans Finset.sdiff_subset
        have hSF_eq : S \ F = (S' \ F) ∪ K := by
          ext w
          simp only [S', Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hwS, hwF⟩
            by_cases hwK : w ∈ K
            · exact Or.inr hwK
            · exact Or.inl ⟨⟨hwS, hwK⟩, hwF⟩
          · rintro (⟨⟨hwS, _⟩, hwF⟩ | hwK)
            · exact ⟨hwS, hwF⟩
            · exact ⟨hKsub hwK, fun hwF => (Finset.mem_sdiff.mp (hFS' hwF)).2 hwK⟩
        have hdisj_SF : Disjoint (S' \ F) K := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw1).1).2 hw2
        have hSF_card : (S \ F).card = r := by
          rw [hSF_eq, Finset.card_union_of_disjoint hdisj_SF, hFcard, hKcard]; omega
        refine ⟨F, hFS, hFne, hSF_card, hpow_eq ▸ hFsum, fun heps_eq t ht => ?_⟩
        have heps_cur0' : eps_cur = 0 := by linarith only [heps_cur0, heps_cur_le_eps, heps_eq]
        have heps'0' : eps' = 0 := by simp [eps', heps_eq]
        rw [hSF_eq, Finset.mem_union] at ht
        rcases ht with ht' | htK
        · exact hFzero heps'0' t ht'
        · rcases Finset.mem_insert.mp htK with rfl | htK'
          · rw [heps_cur0'] at hzu hcap_u
            linarith only [hzu, hcap_u]
          · rw [Finset.mem_singleton.mp htK']
            rw [heps_cur0'] at hzv hcap_v
            linarith only [hzv, hcap_v]
      · -- Odd `r ≥ 3`: delete `u`, drop to `r' = r - 1` (which is even `≥ 2`).
        let S' : Finset V := S.erase u.1
        have hS'card : S'.card = S.card - 1 := Finset.card_erase_of_mem u.2
        have hS'ne : S'.Nonempty := Finset.card_pos.mp (by omega)
        have hdegS' : ∀ w ∈ S', r - 1 ≤ (S'.filter fun y => D.adj w y).card := by
          intro w hwS'
          have hwS : w ∈ S := Finset.mem_of_mem_erase hwS'
          have hsub : (S.filter fun y => D.adj w y) ⊆ (S'.filter fun y => D.adj w y) ∪ {u.1} := by
            intro y hy
            rcases Finset.mem_filter.mp hy with ⟨hyS, hwy⟩
            by_cases hyu : y = u.1
            · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hyu)
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyu, hyS⟩, hwy⟩)
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_singleton] at hle
          have hdw := hdegS w hwS
          omega
        have hsum_split : (∑ w ∈ S', z w) + z u.1 = ∑ w ∈ S, z w := by
          have := Finset.add_sum_erase S z u.2
          linarith only [this]
        have hsumS' : ∑ w ∈ S', z w ≤ ((r - 1 : ℕ) : ℝ) + 1 + eps' := by
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            simpa using (Nat.cast_sub (show 1 ≤ r by omega) : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - (1 : ℕ))
          rw [hcast]
          have h1 : (r : ℝ) * eps_cur ≤ (d : ℝ) * eps := by nlinarith
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) * eps := by positivity
          dsimp only [eps']
          linarith only [hsum_split, hsum_coe, hsum_eq, hzu, heps_cur_le_eps, h1, hd_nn]
        have hexp_eq : (r - 1 + 1) / 2 + 1 = (r + 1) / 2 := by omega
        have hpow_eq : eps' * (1 + 18 * (d : ℝ)) ^ ((r - 1 + 1) / 2) =
            eps * (1 + 18 * (d : ℝ)) ^ ((r + 1) / 2) := by
          dsimp only [eps']
          rw [← hexp_eq, pow_succ]
          ring
        obtain ⟨F, hFS', hFne, hFcard, hFsum, hFzero⟩ :=
          ih (r - 1) (by omega) S' eps' hS'ne (by omega) (by omega) hdegS' heps'0 hsumS'
            (hpow_eq.symm ▸ hpow_le)
        have hFS : F ⊆ S := hFS'.trans (Finset.erase_subset u.1 S)
        have hSF_eq : S \ F = insert u.1 (S' \ F) := by
          ext w
          simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hwS, hwF⟩
            by_cases hwu : w = u.1
            · exact Or.inl hwu
            · exact Or.inr ⟨⟨hwu, hwS⟩, hwF⟩
          · rintro (rfl | ⟨⟨_, hwS⟩, hwF⟩)
            · exact ⟨u.2, fun huF => (Finset.mem_erase.mp (hFS' huF)).1 rfl⟩
            · exact ⟨hwS, hwF⟩
        have hu_not : u.1 ∉ S' \ F := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
        have hSF_card : (S \ F).card = r := by
          rw [hSF_eq, Finset.card_insert_of_notMem hu_not, hFcard]; omega
        refine ⟨F, hFS, hFne, hSF_card, hpow_eq ▸ hFsum, fun heps_eq t ht => ?_⟩
        have heps_cur0' : eps_cur = 0 := by linarith only [heps_cur0, heps_cur_le_eps, heps_eq]
        have heps'0' : eps' = 0 := by simp [eps', heps_eq]
        rw [hSF_eq, Finset.mem_insert] at ht
        rcases ht with rfl | ht'
        · rw [heps_cur0'] at hzu hcap_u
          linarith only [hzu, hcap_u]
        · exact hFzero heps'0' t ht'

omit [Fintype V] [DecidableEq V] in
/-- Helper: along any directed walk `p` whose vertices lie in an acyclic set `F` with topological
order `ord`, every element `a ∈ p` satisfies `ord a ≤ ord (p.getLast)`, with strict inequality
whenever `a ≠ p.getLast`. -/
lemma topological_order_walk_le {D : Digraph V} {F : Finset V}
    (ord : {v : V // v ∈ F} ≃ Fin F.card)
    (hord : ∀ a b : {v : V // v ∈ F}, D.adj a.1 b.1 → (ord a).1 < (ord b).1) :
    ∀ {p : List V} (hp : p ≠ []), IsDirWalk D p → (hF : ∀ v ∈ p, v ∈ F) →
      ∀ {a : V} (ha : a ∈ p),
        (ord ⟨a, hF a ha⟩).1 ≤ (ord ⟨p.getLast hp, hF _ (List.getLast_mem hp)⟩).1 ∧
        (a ≠ p.getLast hp →
          (ord ⟨a, hF a ha⟩).1 < (ord ⟨p.getLast hp, hF _ (List.getLast_mem hp)⟩).1)
  | [], hp, _, _, _, _ => (hp rfl).elim
  | [x], _, _, hF, a, ha => by
    have hax : a = x := List.mem_singleton.mp ha
    subst hax
    exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | x :: y :: rest, _, hw, hF, a, ha => by
    have hne_yr : y :: rest ≠ [] := List.cons_ne_nil _ _
    have hF_yr : ∀ v ∈ y :: rest, v ∈ F := fun v hv => hF v (List.mem_cons_of_mem x hv)
    have hxy : (ord ⟨x, hF x List.mem_cons_self⟩).1 < (ord ⟨y, hF_yr y List.mem_cons_self⟩).1 :=
      hord ⟨x, hF x List.mem_cons_self⟩ ⟨y, hF_yr y List.mem_cons_self⟩ hw.1
    have hy_le := (topological_order_walk_le ord hord hne_yr hw.2 hF_yr (List.mem_cons_self)).1
    rcases List.mem_cons.mp ha with rfl | ha_yr
    · simp only [List.getLast_cons hne_yr]
      exact ⟨by omega, fun _ => by omega⟩
    · have ih := topological_order_walk_le ord hord hne_yr hw.2 hF_yr ha_yr
      simpa only [List.getLast_cons hne_yr] using ih

omit [Fintype V] [DecidableEq V] in
/-- Helper: similarly, `ord (p.head) ≤ ord a`, with strict inequality when `a ≠ p.head`. -/
lemma topological_order_walk_head_le {D : Digraph V} {F : Finset V}
    (ord : {v : V // v ∈ F} ≃ Fin F.card)
    (hord : ∀ a b : {v : V // v ∈ F}, D.adj a.1 b.1 → (ord a).1 < (ord b).1) :
    ∀ {p : List V} (hp : p ≠ []), IsDirWalk D p → (hF : ∀ v ∈ p, v ∈ F) →
      ∀ {a : V} (ha : a ∈ p),
        (ord ⟨p.head hp, hF _ (List.head_mem hp)⟩).1 ≤ (ord ⟨a, hF a ha⟩).1 ∧
        (a ≠ p.head hp →
          (ord ⟨p.head hp, hF _ (List.head_mem hp)⟩).1 < (ord ⟨a, hF a ha⟩).1)
  | [], hp, _, _, _, _ => (hp rfl).elim
  | [x], _, _, hF, a, ha => by
    have hax : a = x := List.mem_singleton.mp ha
    subst hax
    exact ⟨le_rfl, fun h => (h rfl).elim⟩
  | x :: y :: rest, _, hw, hF, a, ha => by
    have hne_yr : y :: rest ≠ [] := List.cons_ne_nil _ _
    have hF_yr : ∀ v ∈ y :: rest, v ∈ F := fun v hv => hF v (List.mem_cons_of_mem x hv)
    have hxy : (ord ⟨x, hF x List.mem_cons_self⟩).1 < (ord ⟨y, hF_yr y List.mem_cons_self⟩).1 :=
      hord ⟨x, hF x List.mem_cons_self⟩ ⟨y, hF_yr y List.mem_cons_self⟩ hw.1
    rcases List.mem_cons.mp ha with rfl | ha_yr
    · simp only [List.head_cons]
      exact ⟨le_rfl, fun h => (h rfl).elim⟩
    · have ih := (topological_order_walk_head_le ord hord hne_yr hw.2 hF_yr ha_yr).1
      simp only [List.head_cons] at ih ⊢
      exact ⟨by omega, fun _ => by omega⟩

/-- **Final DAG Linkage & Double-Hitting Set Extraction:**
From any feasible cycle price `z` of total mass `d + 1 + ε₀` (`0 ≤ ε₀ ≤ gapEta d`, `d ≥ 2`),
extracts a `(d + 1)`-element vertex set `W` hitting every directed cycle at least twice;
and when `ε₀ = 0`, proves `z` is identically the binary indicator `1_W`. -/
theorem exists_double_hitting_set_of_small_excess [Nonempty V] {D : Digraph V} {d : ℕ}
    (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z)
    {eps₀ : ℝ} (heps0 : 0 ≤ eps₀) (heps_le : eps₀ ≤ gapEta d)
    (hsum : ∑ v : V, z v = (d : ℝ) + 1 + eps₀) :
    ∃ W : Finset V, W.card = d + 1 ∧
      (∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) ∧
      (eps₀ = 0 → ∀ v : V, z v = if v ∈ W then 1 else 0) := by
  have hpow_le : eps₀ * (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2) ≤ gapRho d := by
    have h1 := mul_le_mul_of_nonneg_right heps_le (show (0 : ℝ) ≤ (1 + 18 * (d : ℝ)) ^ ((d + 1) / 2) by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; positivity)
    rw [gapEta_mul_pow hd] at h1
    exact h1
  obtain ⟨F, _, hFne, hTcard, hFsum_pow, hT_one⟩ :=
    inductive_large_price_peeling hd hz d Finset.univ eps₀ Finset.univ_nonempty (Or.inr hd) le_rfl
      (fun u _ => hdeg u) heps0 (by linarith only [hsum]) hpow_le
  let T : Finset V := Finset.univ \ F
  have hFsum : ∑ v ∈ F, z v ≤ 1 + gapRho d := by linarith only [hFsum_pow, hpow_le]
  have hrho_le : gapRho d ≤ 1 / 40 := gapRho_le_inv40 hd
  have heta_le : gapEta d ≤ 1 / 1480 := gapEta_le_inv1480 hd
  have hcap : ∀ v : V, z v ≤ 1 + eps₀ := fun v => by
    have := vertex_price_le_total_sub_deg hd hdeg hz v
    linarith only [this, hsum]
  -- `F` is acyclic because `z(F) ≤ 1 + ρ_d < 2`.
  have hF_acyc : ∀ c : List {v : V // v ∈ F}, ¬ IsDirCycle (D.induce F) c := by
    intro c ⟨hcne, hcnd, hcw, hccl⟩
    have hwalk : ∀ l : List {v : V // v ∈ F}, IsDirWalk (D.induce F) l → IsDirWalk D (l.map Subtype.val) := by
      intro l; induction l with
      | nil => intro _; trivial
      | cons a t ih => cases t with
        | nil => intro _; trivial
        | cons b r => intro h; exact ⟨h.1, ih h.2⟩
    have hcD : IsDirectedCycle D (c.map Subtype.val) :=
      (isDirCycle_iff_cyclePacking D _).mp
        ⟨by intro h; exact hcne (List.map_eq_nil_iff.mp h), hcnd.map Subtype.val_injective,
          hwalk c hcw, by rw [List.getLast_map, List.head_map]; exact hccl⟩
    have h2 := hz.2 (c.map Subtype.val) hcD
    have hnd_m : (c.map Subtype.val).Nodup := hcnd.map Subtype.val_injective
    rw [← List.sum_toFinset z hnd_m] at h2
    have hsub : (c.map Subtype.val).toFinset ⊆ F := by
      intro v hv
      rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨y, _, rfl⟩
      exact y.2
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hz.1 v)
    linarith only [h2, hle, hFsum, hrho_le]
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic F.card (D.induce F) (Fintype.card_coe F) hF_acyc
  -- Exterior descendants of `w ∈ T` via paths with tail in `F`.
  let extDesc : V → Finset V := fun w =>
    F.filter fun y => ∃ p : List V, IsDirPath D w y p ∧ ∀ a ∈ p.tail, a ∈ F
  have hextDesc_mass : ∀ w ∈ T, 1 - eps₀ ≤ ∑ y ∈ extDesc w, z y := by
    intro w hwT
    -- `w` has at least one out-neighbor in `F`.
    have hw_outF : ∃ y₀ ∈ F, D.adj w y₀ := by
      by_contra hno
      push Not at hno
      have hsub : (Finset.univ.filter fun y => D.adj w y) ⊆ T.erase w := by
        intro y hy
        have hwy : D.adj w y := (Finset.mem_filter.mp hy).2
        have hyF : y ∉ F := fun hyF => hno y hyF hwy
        exact Finset.mem_erase.mpr ⟨fun h => D.loopless w (h ▸ hwy), Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyF⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hwT] at hle
      have hdw : d ≤ (Finset.univ.filter fun y => D.adj w y).card := hdeg w
      dsimp only [T] at hle
      omega
    obtain ⟨y₀, hy₀F, hwy₀⟩ := hw_outF
    have hwy₀_ne : w ≠ y₀ := fun h => D.loopless w (h ▸ hwy₀)
    have hne_ext : (extDesc w).Nonempty := by
      refine ⟨y₀, Finset.mem_filter.mpr ⟨hy₀F, [w, y₀],
        ⟨List.cons_ne_nil _ _, by simp [hwy₀_ne], ⟨hwy₀, trivial⟩, rfl, rfl⟩,
        by simp [hy₀F]⟩⟩
    -- Pick `s ∈ extDesc w` maximizing `ord s`.
    let score : V → ℕ := fun y => if hy : y ∈ F then (ord ⟨y, hy⟩).1 else 0
    obtain ⟨s, hs_ext, hs_max⟩ := (extDesc w).exists_max_image score hne_ext
    have hsF : s ∈ F := (Finset.mem_filter.mp hs_ext).1
    obtain ⟨p, ⟨hpne, hpnd, hpw, hph, hpl⟩, hptailF⟩ := (Finset.mem_filter.mp hs_ext).2
    -- `s` has no out-neighbor in `F`.
    have hs_no_F : ∀ y ∈ F, ¬ D.adj s y := by
      intro y hyF hsy
      have hy_not_p : y ∉ p := by
        intro hyp
        cases hp : p with
        | nil => exact hpne hp
        | cons h t =>
          rw [hp] at hyp
          rcases List.mem_cons.mp hyp with rfl | hyt
          · simp only [hp, List.head_cons] at hph
            exact (Finset.mem_sdiff.mp (hph ▸ hwT)).2 hyF
          · have ht_ne : t ≠ [] := List.ne_nil_of_mem hyt
            have ht_w : IsDirWalk D t := by
              rw [hp] at hpw
              cases t with
              | nil => exact (ht_ne rfl).elim
              | cons b r => exact hpw.2
            have ht_F : ∀ a ∈ t, a ∈ F := fun a ha => hptailF a (by rw [hp]; exact ha)
            have ht_last : t.getLast ht_ne = s := by
              simpa only [hp, List.getLast_cons ht_ne] using hpl
            have hle_ord := (topological_order_walk_le ord hord ht_ne ht_w ht_F hyt).1
            have hlt_ord := hord ⟨s, hsF⟩ ⟨y, hyF⟩ hsy
            simp only [ht_last] at hle_ord
            omega
      have hp'_ne : p ++ [y] ≠ [] := List.append_ne_nil_of_left_ne_nil hpne _
      have hp'_nd : (p ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hpnd, List.nodup_singleton y, fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab; exact hy_not_p (hab ▸ ha)⟩
      have hp'_w : IsDirWalk D (p ++ [y]) :=
        isDirWalk_append_arc hpne (List.cons_ne_nil _ _) hpw trivial (by simpa [hpl] using hsy)
      have hp'_tail : ∀ a ∈ (p ++ [y]).tail, a ∈ F := by
        cases p with
        | nil => exact (hpne rfl).elim
        | cons h t =>
          intro a ha
          simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with hat | rfl
          · exact hptailF a hat
          · exact hyF
      have hy_ext : y ∈ extDesc w := Finset.mem_filter.mpr
        ⟨hyF, p ++ [y], ⟨hp'_ne, hp'_nd, hp'_w, by rw [List.head_append_of_ne_nil hpne, hph], by simp⟩,
          hp'_tail⟩
      have hle_sc := hs_max y hy_ext
      simp only [score, hsF, hyF, ↓reduceDIte] at hle_sc
      have hlt_ord := hord ⟨s, hsF⟩ ⟨y, hyF⟩ hsy
      omega
    -- Hence all `≥ d` out-neighbors of `s` lie in `T` (`T.card = d`), forcing `D.adj s w`.
    have hsw : D.adj s w := by
      have hsub : (Finset.univ.filter fun y => D.adj s y) ⊆ T := by
        intro y hy
        have hsy : D.adj s y := (Finset.mem_filter.mp hy).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyF => hs_no_F y hyF hsy⟩
      have heq : (Finset.univ.filter fun y => D.adj s y) = T :=
        Finset.eq_of_subset_of_card_le hsub (by dsimp only [T]; rw [hTcard]; exact hdeg s)
      have hw_mem : w ∈ Finset.univ.filter fun y => D.adj s y := heq.symm ▸ hwT
      exact (Finset.mem_filter.mp hw_mem).2
    -- Every vertex of `p.tail` lies in `extDesc w`.
    have hptail_sub : p.tail.toFinset ⊆ extDesc w := by
      intro a ha
      have ha_t : a ∈ p.tail := List.mem_toFinset.mp ha
      have haF : a ∈ F := hptailF a ha_t
      cases hp : p with
      | nil => exact (hpne hp).elim
      | cons h t =>
        rw [hp, List.tail_cons] at ha_t
        obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem ha_t
        let q : List V := h :: l₁ ++ [a]
        have hq_ne : q ≠ [] := List.cons_ne_nil _ _
        have hp_sp : p = q ++ l₂ := by rw [hp, ht_eq]; simp [q]
        have hq_nd : q.Nodup := (List.nodup_append.mp (hp_sp ▸ hpnd)).1
        have hq_w : IsDirWalk D q := isDirWalk_of_append_left (hp_sp ▸ hpw)
        have hq_h : q.head hq_ne = w := by simpa [q, hp] using hph
        have hq_l : q.getLast hq_ne = a := by simp [q]
        have hq_tail : ∀ b ∈ q.tail, b ∈ F := fun b hb => by
          apply hptailF b
          rw [hp, ht_eq, List.tail_cons]
          have hqt : q.tail = l₁ ++ [a] := by simp [q]
          rw [hqt, List.mem_append, List.mem_singleton] at hb
          rcases hb with h1 | rfl
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ List.mem_cons_self
        exact Finset.mem_filter.mpr ⟨haF, q, ⟨hq_ne, hq_nd, hq_w, hq_h, hq_l⟩, hq_tail⟩
    have hcyc : IsDirectedCycle D p :=
      (isDirCycle_iff_cyclePacking D p).mp ⟨hpne, hpnd, hpw, by rw [hpl, hph]; exact hsw⟩
    have h2 := hz.2 p hcyc
    have hp_sum : (p.map z).sum = z w + ∑ y ∈ p.tail.toFinset, z y := by
      cases hp : p with
      | nil => exact (hpne hp).elim
      | cons h t =>
        simp only [hp, List.head_cons] at hph
        rw [hp] at hpnd
        have htnd : t.Nodup := (List.nodup_cons.mp hpnd).2
        simp only [List.map_cons, List.sum_cons, List.tail_cons, hph, List.sum_toFinset z htnd]
    have hle_ext := Finset.sum_le_sum_of_subset_of_nonneg hptail_sub (fun y _ _ => hz.1 y)
    have hcw := hcap w
    linarith only [h2, hp_sum, hle_ext, hcw]
  -- Pick two distinct roots `u, v ∈ T` (`T.card = d ≥ 2`).
  obtain ⟨u, huT, v, hvT, huv⟩ := Finset.one_lt_card.mp (by dsimp only [T]; omega : 1 < T.card)
  have hinter_ne : (extDesc u ∩ extDesc v).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (extDesc u) (extDesc v) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hsub : extDesc u ∪ extDesc v ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
    have h1 := hextDesc_mass u huT
    have h2 := hextDesc_mass v hvT
    have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hz.1 y)
    rw [Finset.sum_union hdisj] at h3
    linarith only [h1, h2, h3, hFsum, hrho_le, heps_le, heta_le]
  -- Choose `x ∈ extDesc u ∩ extDesc v` minimizing `ord x`.
  let score : V → ℕ := fun y => if hy : y ∈ F then (ord ⟨y, hy⟩).1 else 0
  obtain ⟨x, hx_inter, hx_min⟩ := (extDesc u ∩ extDesc v).exists_min_image score hinter_ne
  have hxu_ext : x ∈ extDesc u := (Finset.mem_inter.mp hx_inter).1
  have hxv_ext : x ∈ extDesc v := (Finset.mem_inter.mp hx_inter).2
  have hxF : x ∈ F := (Finset.mem_filter.mp hxu_ext).1
  obtain ⟨pu, ⟨hpune, hpund, hpuw, hpuh, hpul⟩, hputailF⟩ := (Finset.mem_filter.mp hxu_ext).2
  obtain ⟨pv, ⟨hpvne, hpvnd, hpvw, hpvh, hpvl⟩, hpvtailF⟩ := (Finset.mem_filter.mp hxv_ext).2
  -- Helper: any `a ∈ pu.tail` with `a ≠ x` has `ord a < ord x`, and similarly for `pv.tail`;
  -- and `pu.tail.dropLast` is disjoint from `pv.tail.dropLast`.
  have hprefix_ord : ∀ {w : V} (hwT : w ∈ T) {p : List V} (hpne : p ≠ []),
      p.Nodup → IsDirWalk D p → p.head hpne = w → p.getLast hpne = x →
      (∀ a ∈ p.tail, a ∈ F) →
      ∀ a ∈ p.tail, a ≠ x →
        (∃ h : a ∈ F, (ord ⟨a, h⟩).1 < (ord ⟨x, hxF⟩).1) ∧ a ∈ extDesc w := by
    intro w hwT p hpne hpnd hpw hph hpl hptF a hat hax
    cases hp : p with
    | nil => exact (hpne hp).elim
    | cons h t =>
      rw [hp, List.tail_cons] at hat
      have ht_ne : t ≠ [] := List.ne_nil_of_mem hat
      have ht_w : IsDirWalk D t := by
        rw [hp] at hpw
        cases t with
        | nil => exact (ht_ne rfl).elim
        | cons b r => exact hpw.2
      have ht_F : ∀ b ∈ t, b ∈ F := fun b hb => hptF b (by rw [hp]; exact hb)
      have ht_last : t.getLast ht_ne = x := by simpa only [hp, List.getLast_cons ht_ne] using hpl
      have hlt := (topological_order_walk_le ord hord ht_ne ht_w ht_F hat).2 (by rwa [ht_last])
      simp only [ht_last] at hlt
      obtain ⟨l₁, l₂, ht_eq⟩ := List.append_of_mem hat
      let q : List V := h :: l₁ ++ [a]
      have hq_ne : q ≠ [] := List.cons_ne_nil _ _
      have hp_sp : p = q ++ l₂ := by rw [hp, ht_eq]; simp [q]
      have hq_nd : q.Nodup := (List.nodup_append.mp (hp_sp ▸ hpnd)).1
      have hq_w : IsDirWalk D q := isDirWalk_of_append_left (hp_sp ▸ hpw)
      have hq_h : q.head hq_ne = w := by simpa [q, hp] using hph
      have hq_l : q.getLast hq_ne = a := by simp [q]
      have hq_tail : ∀ b ∈ q.tail, b ∈ F := fun b hb => by
        apply hptF b
        rw [hp, ht_eq, List.tail_cons]
        have hqt : q.tail = l₁ ++ [a] := by simp [q]
        rw [hqt, List.mem_append, List.mem_singleton] at hb
        rcases hb with h1 | rfl
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ List.mem_cons_self
      exact ⟨⟨ht_F a hat, hlt⟩, Finset.mem_filter.mpr ⟨ht_F a hat, q, ⟨hq_ne, hq_nd, hq_w, hq_h, hq_l⟩, hq_tail⟩⟩
  have hpu_pv_disj : ∀ a : V, a ∈ pu.tail → a ∈ pv.tail → a = x := by
    intro a hau hav
    by_contra hax
    obtain ⟨⟨haF, hlt⟩, hau_ext⟩ := hprefix_ord huT hpune hpund hpuw hpuh hpul hputailF a hau hax
    obtain ⟨_, hav_ext⟩ := hprefix_ord hvT hpvne hpvnd hpvw hpvh hpvl hpvtailF a hav hax
    have hle := hx_min a (Finset.mem_inter.mpr ⟨hau_ext, hav_ext⟩)
    simp only [score, hxF, haF, ↓reduceDIte] at hle
    omega
  -- Directed Menger from `x` to `{u, v}` inside `F ∪ {u, v}` with outgoing arcs of `u, v` suppressed.
  let B : Finset V := {u, v}
  let D' : Digraph V :=
    { adj := fun a b => a ∈ F ∧ b ∈ F ∪ B ∧ D.adj a b
      loopless := fun a h => D.loopless a h.2.2 }
  have hF_deg2 : ∀ a ∈ F, 2 ≤ ((F ∪ B).filter fun b => D.adj a b).card := by
    intro a haF
    have hsub : (Finset.univ.filter fun b => D.adj a b) ⊆
        ((F ∪ B).filter fun b => D.adj a b) ∪ (T \ B) := by
      intro b hb
      have hab : D.adj a b := (Finset.mem_filter.mp hb).2
      by_cases hbFB : b ∈ F ∪ B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbFB, hab⟩)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩, ?_⟩)
        · exact fun hbF => hbFB (Finset.mem_union_left _ hbF)
        · exact fun hbB => hbFB (Finset.mem_union_right _ hbB)
    have hBsubT : B ⊆ T := by
      intro b hb; rcases Finset.mem_insert.mp hb with rfl | h
      · exact huT
      · rw [Finset.mem_singleton.mp h]; exact hvT
    have hTB : (T \ B).card = d - 2 := by
      rw [Finset.card_sdiff_of_subset hBsubT, Finset.card_pair huv]
      dsimp only [T]; exact congrArg (· - 2) hTcard
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hda : d ≤ (Finset.univ.filter fun b => D.adj a b).card := hdeg a
    omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (hF_deg2 x hxF)
  have hMenger : ∃ L : Fin 2 → List V, IsLinkage D' A B 2 L := by
    apply directed_menger D' A B 2
    intro S hSsep
    by_contra hSlt
    have hSle1 : S.card ≤ 1 := by omega
    have hAS_ne : (A \ S).Nonempty := by
      apply Finset.card_pos.mp
      have := Finset.card_sdiff_add_card_inter A S
      have hinter : (A ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨a₀, ha₀AS⟩ := hAS_ne
    have ha₀A : a₀ ∈ A := (Finset.mem_sdiff.mp ha₀AS).1
    have ha₀S : a₀ ∉ S := (Finset.mem_sdiff.mp ha₀AS).2
    have ha₀FB : a₀ ∈ F ∪ B := (Finset.mem_filter.mp (hAsub ha₀A)).1
    by_cases ha₀B : a₀ ∈ B
    · obtain ⟨w, hw, hwS⟩ := hSsep [a₀] ⟨List.cons_ne_nil _ _, List.nodup_singleton _, trivial, ha₀A, ha₀B⟩
      exact ha₀S (List.mem_singleton.mp hw ▸ hwS)
    · have ha₀F : a₀ ∈ F := (Finset.mem_union.mp ha₀FB).resolve_right ha₀B
      let R : Finset V := (F \ S).filter fun y =>
        ∃ q : List V, IsDirPath D' a₀ y q ∧ (∀ b ∈ q, b ∈ F) ∧ ∀ b ∈ q, b ∉ S
      have ha₀R : a₀ ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ha₀F, ha₀S⟩, [a₀],
          ⟨List.cons_ne_nil _ _, List.nodup_singleton _, trivial, rfl, rfl⟩,
          fun b hb => List.mem_singleton.mp hb ▸ ha₀F,
          fun b hb => List.mem_singleton.mp hb ▸ ha₀S⟩
      obtain ⟨s, hsR, hs_max⟩ := R.exists_max_image score ⟨a₀, ha₀R⟩
      have hsF : s ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hsR).1).1
      obtain ⟨q, ⟨hqne, hqnd, hqw, hqh, hql⟩, hqF, hqnoS⟩ := (Finset.mem_filter.mp hsR).2
      have hs_no_FS : ∀ y ∈ F \ S, ¬ D.adj s y := by
        intro y hyFS hsy
        have hyF : y ∈ F := (Finset.mem_sdiff.mp hyFS).1
        have hyS : y ∉ S := (Finset.mem_sdiff.mp hyFS).2
        have hqwD : IsDirWalk D q := isDirWalk_mono (D₁ := D') (D₂ := D) (fun _ _ h => h.2.2) hqw
        have hy_not_q : y ∉ q := by
          intro hyq
          have hle := (topological_order_walk_le ord hord hqne hqwD hqF hyq).1
          have hlt := hord ⟨s, hsF⟩ ⟨y, hyF⟩ hsy
          simp only [hql] at hle
          omega
        have hq'_w : IsDirWalk D' (q ++ [y]) :=
          isDirWalk_append_arc hqne (List.cons_ne_nil _ _) hqw trivial
            (by rw [hql]; exact ⟨hsF, Finset.mem_union_left _ hyF, hsy⟩)
        have hq'_nd : (q ++ [y]).Nodup := by
          rw [List.nodup_append]
          exact ⟨hqnd, List.nodup_singleton y, fun a ha b hb hab => by
            rw [List.mem_singleton.mp hb] at hab; exact hy_not_q (hab ▸ ha)⟩
        have hyR : y ∈ R := Finset.mem_filter.mpr
          ⟨hyFS, q ++ [y],
            ⟨List.append_ne_nil_of_left_ne_nil hqne _, hq'_nd, hq'_w,
              by rw [List.head_append_of_ne_nil hqne, hqh], by simp⟩,
            fun b hb => by
              rcases List.mem_append.mp hb with hb1 | hb2
              · exact hqF b hb1
              · rw [List.mem_singleton.mp hb2]; exact hyF,
            fun b hb => by
              rcases List.mem_append.mp hb with hb1 | hb2
              · exact hqnoS b hb1
              · rw [List.mem_singleton.mp hb2]; exact hyS⟩
        have hle_sc := hs_max y hyR
        simp only [score, hsF, hyF, ↓reduceDIte] at hle_sc
        have hlt := hord ⟨s, hsF⟩ ⟨y, hyF⟩ hsy
        omega
      -- Some out-neighbor `b₀` of `s` in `F ∪ B` must lie in `B \ S`!
      have hb₀_ex : ∃ b₀ ∈ B, b₀ ∉ S ∧ D.adj s b₀ := by
        by_contra hno
        push Not at hno
        have hsub : ((F ∪ B).filter fun b => D.adj s b) ⊆ S := by
          intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbFB, hsb⟩
          by_contra hbS
          rcases Finset.mem_union.mp hbFB with hbF | hbB
          · exact hs_no_FS b (Finset.mem_sdiff.mpr ⟨hbF, hbS⟩) hsb
          · exact hno b hbB hbS hsb
        have hle := Finset.card_le_card hsub
        have hs2 := hF_deg2 s hsF
        omega
      obtain ⟨b₀, hb₀B, hb₀S, hsb₀⟩ := hb₀_ex
      have hqb_ne : q ++ [b₀] ≠ [] := List.append_ne_nil_of_left_ne_nil hqne _
      have hqb_w : IsWalk D' (q ++ [b₀]) := (isDirWalk_iff_cyclePacking_isWalk D' _).mp
        (isDirWalk_append_arc hqne (List.cons_ne_nil _ _) hqw trivial
          (by rw [hql]; exact ⟨hsF, Finset.mem_union_right _ hb₀B, hsb₀⟩))
      obtain ⟨r', hr', hr'sub⟩ := exists_abPath_of_walk (A := A) (B := B) hqb_ne hqb_w
        (by rw [List.head_append_of_ne_nil hqne, hqh]; exact ha₀A)
        (by rw [List.getLast_concat]; exact hb₀B)
      obtain ⟨w, hwr', hwS⟩ := hSsep r' hr'
      rcases List.mem_append.mp (hr'sub w hwr') with hwq | hwb
      · exact hqnoS w hwq hwS
      · exact hb₀S (List.mem_singleton.mp hwb ▸ hwS)
  obtain ⟨L, hLp, hLd⟩ := hMenger
  -- Identify which path ends at `u` and which ends at `v`.
  have hL0_last := (hLp 0).choose_spec.2.2.2
  have hL1_last := (hLp 1).choose_spec.2.2.2
  have hL0_ne_L1 : (L 0).getLast (hLp 0).choose ≠ (L 1).getLast (hLp 1).choose := fun heq =>
    hLd 0 1 (by decide) _ (List.getLast_mem _) (by rw [heq]; exact List.getLast_mem _)
  have hex_qu_qv : ∃ (qu qv : List V) (hqu : qu ≠ []) (hqv : qv ≠ []),
      qu.Nodup ∧ qv.Nodup ∧ IsDirWalk D' qu ∧ IsDirWalk D' qv ∧
      qu.head hqu ∈ A ∧ qv.head hqv ∈ A ∧ qu.getLast hqu = u ∧ qv.getLast hqv = v ∧
      ∀ a : V, a ∈ qu → a ∉ qv := by
    rcases Finset.mem_insert.mp hL0_last with h0u | h0v'
    · have h1v : (L 1).getLast (hLp 1).choose = v := by
        rcases Finset.mem_insert.mp hL1_last with h1u | h1v'
        · exact (hL0_ne_L1 (h0u.trans h1u.symm)).elim
        · exact Finset.mem_singleton.mp h1v'
      exact ⟨L 0, L 1, (hLp 0).choose, (hLp 1).choose, (hLp 0).choose_spec.1, (hLp 1).choose_spec.1,
        (isDirWalk_iff_cyclePacking_isWalk D' _).mpr (hLp 0).choose_spec.2.1,
        (isDirWalk_iff_cyclePacking_isWalk D' _).mpr (hLp 1).choose_spec.2.1,
        (hLp 0).choose_spec.2.2.1, (hLp 1).choose_spec.2.2.1, h0u, h1v,
        fun a ha0 ha1 => hLd 0 1 (by decide) a ha0 ha1⟩
    · have h0v : (L 0).getLast (hLp 0).choose = v := Finset.mem_singleton.mp h0v'
      have h1u : (L 1).getLast (hLp 1).choose = u := by
        rcases Finset.mem_insert.mp hL1_last with h1u' | h1v'
        · exact h1u'
        · exact (hL0_ne_L1 (h0v.trans (Finset.mem_singleton.mp h1v').symm)).elim
      exact ⟨L 1, L 0, (hLp 1).choose, (hLp 0).choose, (hLp 1).choose_spec.1, (hLp 0).choose_spec.1,
        (isDirWalk_iff_cyclePacking_isWalk D' _).mpr (hLp 1).choose_spec.2.1,
        (isDirWalk_iff_cyclePacking_isWalk D' _).mpr (hLp 0).choose_spec.2.1,
        (hLp 1).choose_spec.2.2.1, (hLp 0).choose_spec.2.2.1, h1u, h0v,
        fun a ha1 ha0 => hLd 1 0 (by decide) a ha1 ha0⟩
  obtain ⟨qu, qv, hqu, hqv, hqund, hqvnd, hquw, hqvw, hquh, hqvh, hqul, hqvl, hquv_disj⟩ := hex_qu_qv
  -- Helper: for `q` (`qu` or `qv`), every vertex of `q.dropLast` lies in `F` and has `ord x < ord a`.
  have hq_drop_props : ∀ {q : List V} (hq : q ≠ []), IsDirWalk D' q → q.head hq ∈ A →
      ∀ a ∈ q.dropLast, ∃ h : a ∈ F, (ord ⟨x, hxF⟩).1 < (ord ⟨a, h⟩).1 := by
    intro q hq hqw hqh
    have hdropF : ∀ a ∈ q.dropLast, a ∈ F := by
      clear hqh
      induction q with
      | nil => exact (hq rfl).elim
      | cons c t ih =>
        cases t with
        | nil => intro a ha; simp at ha
        | cons e r =>
          intro a ha
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil e r), List.mem_cons] at ha
          rcases ha with rfl | ha'
          · exact hqw.1.1
          · exact ih (List.cons_ne_nil e r) hqw.2 a ha'
    have hdropW : IsDirWalk D q.dropLast := by
      have hsp : q.dropLast ++ [q.getLast hq] = q := List.dropLast_append_getLast hq
      exact isDirWalk_mono (D₁ := D') (D₂ := D) (fun _ _ h => h.2.2) (isDirWalk_of_append_left (hsp.symm ▸ hqw))
    intro a ha
    have haF : a ∈ F := hdropF a ha
    have hne_d : q.dropLast ≠ [] := List.ne_nil_of_mem ha
    have hhead_d : q.dropLast.head hne_d = q.head hq := by
      cases q with
      | nil => exact (hq rfl).elim
      | cons c t =>
        cases t with
        | nil => simp at hne_d
        | cons e r => simp [List.dropLast_cons_of_ne_nil]
    have hxh : D.adj x (q.dropLast.head hne_d) := by
      rw [hhead_d]; exact (Finset.mem_filter.mp (hAsub hqh)).2
    have h1 := hord ⟨x, hxF⟩ ⟨q.dropLast.head hne_d, hdropF _ (List.head_mem hne_d)⟩ hxh
    have h2 := (topological_order_walk_head_le ord hord hne_d hdropW hdropF ha).1
    exact ⟨haF, by omega⟩
  -- Helper: build simple directed cycle `p ++ q.dropLast` from `w ∈ T` (`pu`/`qu` or `pv`/`qv`).
  have hbuild_cyc : ∀ {w : V} (hwT : w ∈ T) {p q : List V} (hp : p ≠ []) (hq : q ≠ []),
      p.Nodup → q.Nodup → IsDirWalk D p → IsDirWalk D' q →
      p.head hp = w → p.getLast hp = x → (∀ a ∈ p.tail, a ∈ F) →
      q.head hq ∈ A → q.getLast hq = w →
      IsDirectedCycle D (p ++ q.dropLast) ∧
      (p ++ q.dropLast).toFinset.erase w ⊆ F ∧
      x ∈ (p ++ q.dropLast).toFinset.erase w ∧
      ∀ a ∈ (p ++ q.dropLast).toFinset.erase w, a ∈ p.tail ∨ a ∈ q.dropLast := by
    intro w hwT p q hp hq hpnd hqnd hpw hqw hph hpl hptF hqh hql
    have hw_not_F : w ∉ F := (Finset.mem_sdiff.mp hwT).2
    have hwx : w ≠ x := fun h => hw_not_F (h ▸ hxF)
    have hdisj_pq : ∀ a ∈ p, a ∉ q.dropLast := by
      intro a hap haqd
      obtain ⟨haF, hlt_xa⟩ := hq_drop_props hq hqw hqh a haqd
      cases hpeq : p with
      | nil => exact hp hpeq
      | cons h t =>
        rw [hpeq] at hap
        rcases List.mem_cons.mp hap with rfl | hat
        · simp only [hpeq, List.head_cons] at hph
          exact hw_not_F (hph ▸ haF)
        · by_cases hax : a = x
          · subst hax; omega
          · obtain ⟨⟨haF', hlt_ax⟩, _⟩ := hprefix_ord hwT hp hpnd hpw hph hpl hptF a (by rw [hpeq]; exact hat) hax
            omega
    have hnd_cat : (p ++ q.dropLast).Nodup := by
      rw [List.nodup_append]
      exact ⟨hpnd, hqnd.sublist (List.dropLast_sublist q), fun a ha b hb hab => hdisj_pq a ha (hab ▸ hb)⟩
    have hcat_ne : p ++ q.dropLast ≠ [] := List.append_ne_nil_of_left_ne_nil hp _
    have hcat_cyc : IsDirectedCycle D (p ++ q.dropLast) := by
      rw [← isDirCycle_iff_cyclePacking]
      cases hqd : q.dropLast with
      | nil =>
        have hq_sing : q = [w] := by
          have hsp := List.dropLast_append_getLast hq
          rw [hqd, hql] at hsp
          simpa using hsp.symm
        have hxw : D.adj x w := by
          have hmemA := hAsub hqh
          simp only [hq_sing, List.head_cons] at hmemA
          exact (Finset.mem_filter.mp hmemA).2
        rw [List.append_nil]
        exact ⟨hp, hpnd, hpw, by rw [hpl, hph]; exact hxw⟩
      | cons d₀ dr =>
        have hqd_ne : d₀ :: dr ≠ [] := List.cons_ne_nil _ _
        have hsp : (d₀ :: dr) ++ [w] = q := by
          have := List.dropLast_append_getLast hq
          rwa [hqd, hql] at this
        have hqwD : IsDirWalk D ((d₀ :: dr) ++ [w]) :=
          isDirWalk_mono (D₁ := D') (D₂ := D) (fun _ _ h => h.2.2) (hsp.symm ▸ hqw)
        have hqd_w : IsDirWalk D (d₀ :: dr) := isDirWalk_of_append_left hqwD
        have hd₀_eq : d₀ = q.head hq := by
          have h1 : ((d₀ :: dr) ++ [w]).head (List.cons_ne_nil _ _) = q.head hq := by
            simp_rw [hsp]
          simpa using h1
        have hxd₀ : D.adj x d₀ := hd₀_eq ▸ (Finset.mem_filter.mp (hAsub hqh)).2
        have hlast_adj : D.adj ((d₀ :: dr).getLast hqd_ne) w := by
          clear hsp hqd hqd_w hxd₀ hd₀_eq hqw hnd_cat hcat_ne hdisj_pq hq hqnd hqh hql
          generalize hL : (d₀ :: dr) = L at hqd_ne hqwD
          clear hL
          induction L with
          | nil => exact (hqd_ne rfl).elim
          | cons a t ih =>
            cases t with
            | nil => exact hqwD.1
            | cons b r =>
              simpa [List.getLast_cons (List.cons_ne_nil b r)] using ih (List.cons_ne_nil b r) hqwD.2
        refine ⟨List.append_ne_nil_of_left_ne_nil hp _, hqd ▸ hnd_cat,
          isDirWalk_append_arc hp hqd_ne hpw hqd_w (by simpa [hpl] using hxd₀), ?_⟩
        rw [List.getLast_append_of_ne_nil _ hqd_ne, List.head_append_of_ne_nil hp, hph]
        exact hlast_adj
    have hmem_er : ∀ a ∈ (p ++ q.dropLast).toFinset.erase w, a ∈ p.tail ∨ a ∈ q.dropLast := by
      intro a ha
      rcases Finset.mem_erase.mp ha with ⟨haw, ham⟩
      rcases List.mem_append.mp (List.mem_toFinset.mp ham) with hap | haqd
      · left
        cases hpeq : p with
        | nil => exact (hp hpeq).elim
        | cons h t =>
          rw [hpeq] at hap
          rcases List.mem_cons.mp hap with rfl | hat
          · simp only [hpeq, List.head_cons] at hph
            exact (haw hph).elim
          · exact hat
      · exact Or.inr haqd
    have hsubF : (p ++ q.dropLast).toFinset.erase w ⊆ F := fun a ha => by
      rcases hmem_er a ha with hat | haqd
      · exact hptF a hat
      · exact (hq_drop_props hq hqw hqh a haqd).1
    have hx_in : x ∈ (p ++ q.dropLast).toFinset.erase w :=
      Finset.mem_erase.mpr ⟨hwx.symm, List.mem_toFinset.mpr
        (List.mem_append_left _ (hpl ▸ List.getLast_mem hp))⟩
    exact ⟨hcat_cyc, hsubF, hx_in, hmem_er⟩
  obtain ⟨hCu_cyc, hCu_subF, hx_Cu, hCu_er⟩ :=
    hbuild_cyc huT hpune hqu hpund hqund hpuw hquw hpuh hpul hputailF hquh hqul
  obtain ⟨hCv_cyc, hCv_subF, hx_Cv, hCv_er⟩ :=
    hbuild_cyc hvT hpvne hqv hpvnd hqvnd hpvw hqvw hpvh hpvl hpvtailF hqvh hqvl
  let Su : Finset V := (pu ++ qu.dropLast).toFinset.erase u
  let Sv : Finset V := (pv ++ qv.dropLast).toFinset.erase v
  have hSu_inter_Sv : Su ∩ Sv = {x} := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hau, hav⟩
      rcases hCu_er a hau with hapu | haqu
      · rcases hCv_er a hav with hapv | haqv
        · exact hpu_pv_disj a hapu hapv
        · exfalso
          obtain ⟨haF, hlt_xa⟩ := hq_drop_props hqv hqvw hqvh a haqv
          by_cases hax : a = x
          · subst hax; omega
          · obtain ⟨⟨haF', hlt_ax⟩, _⟩ := hprefix_ord huT hpune hpund hpuw hpuh hpul hputailF a hapu hax
            omega
      · rcases hCv_er a hav with hapv | haqv
        · exfalso
          obtain ⟨haF, hlt_xa⟩ := hq_drop_props hqu hquw hquh a haqu
          by_cases hax : a = x
          · subst hax; omega
          · obtain ⟨⟨haF', hlt_ax⟩, _⟩ := hprefix_ord hvT hpvne hpvnd hpvw hpvh hpvl hpvtailF a hapv hax
            omega
        · exact (hquv_disj a (List.dropLast_subset _ haqu) (List.dropLast_subset _ haqv)).elim
    · rintro rfl; exact ⟨hx_Cu, hx_Cv⟩
  have h2u : (2 : ℝ) ≤ z u + ∑ y ∈ Su, z y := by
    have hge := hz.2 (pu ++ qu.dropLast) hCu_cyc
    have hnd : (pu ++ qu.dropLast).Nodup := hCu_cyc.choose_spec.1
    rw [← List.sum_toFinset z hnd] at hge
    have hu_in : u ∈ (pu ++ qu.dropLast).toFinset :=
      List.mem_toFinset.mpr (List.mem_append_left _ (hpuh ▸ List.head_mem hpune))
    have hsp := Finset.add_sum_erase (pu ++ qu.dropLast).toFinset z hu_in
    dsimp only [Su]; linarith only [hge, hsp]
  have h2v : (2 : ℝ) ≤ z v + ∑ y ∈ Sv, z y := by
    have hge := hz.2 (pv ++ qv.dropLast) hCv_cyc
    have hnd : (pv ++ qv.dropLast).Nodup := hCv_cyc.choose_spec.1
    rw [← List.sum_toFinset z hnd] at hge
    have hv_in : v ∈ (pv ++ qv.dropLast).toFinset :=
      List.mem_toFinset.mpr (List.mem_append_left _ (hpvh ▸ List.head_mem hpvne))
    have hsp := Finset.add_sum_erase (pv ++ qv.dropLast).toFinset z hv_in
    dsimp only [Sv]; linarith only [hge, hsp]
  have hSuv_le : (∑ y ∈ Su, z y) + (∑ y ∈ Sv, z y) ≤ (∑ y ∈ F, z y) + z x := by
    have h1 := Finset.sum_union_inter (f := z) (s₁ := Su) (s₂ := Sv)
    rw [hSu_inter_Sv, Finset.sum_singleton] at h1
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hCu_subF hCv_subF)
      (fun y _ _ => hz.1 y)
    linarith only [h1, h2]
  have hcap_u := hcap u
  have hcap_v := hcap v
  have hFx_key : 2 * (1 - eps₀) ≤ (∑ y ∈ F, z y) + z x := by
    linarith only [h2u, h2v, hSuv_le, hcap_u, hcap_v]
  have hF_split : z x + ∑ y ∈ F.erase x, z y = ∑ y ∈ F, z y := Finset.add_sum_erase F z hxF
  have hFer_le : ∑ y ∈ F.erase x, z y ≤ 2 * gapRho d + 2 * eps₀ := by
    linarith only [hFx_key, hF_split, hFsum]
  -- Define `W := insert x T`.
  let W : Finset V := insert x T
  have hx_not_T : x ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hxF
  have hWcard : W.card = d + 1 := by
    rw [Finset.card_insert_of_notMem hx_not_T]
    dsimp only [T]; omega
  have hWhit : ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card := by
    intro c hc
    by_contra hlt
    have hle1 : (c.toFinset ∩ W).card ≤ 1 := by omega
    have hge2 := hz.2 c hc
    have hnd := hc.choose_spec.1
    rw [← List.sum_toFinset z hnd] at hge2
    have hsub : c.toFinset ⊆ (c.toFinset ∩ W) ∪ F.erase x := by
      intro a ha
      by_cases haW : a ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha, haW⟩)
      · refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun h => haW (h ▸ Finset.mem_insert_self x T), ?_⟩)
        by_contra haF
        exact haW (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haF⟩))
    have hsum_c : ∑ a ∈ c.toFinset, z a ≤
        (∑ a ∈ c.toFinset ∩ W, z a) + ∑ a ∈ F.erase x, z a := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hz.1 a)
      have h2 := Finset.sum_union_inter (f := z) (s₁ := c.toFinset ∩ W) (s₂ := F.erase x)
      have hnn : 0 ≤ ∑ a ∈ (c.toFinset ∩ W) ∩ F.erase x, z a := Finset.sum_nonneg fun a _ => hz.1 a
      linarith only [h1, h2, hnn]
    have hsum_W : ∑ a ∈ c.toFinset ∩ W, z a ≤ 1 + eps₀ := by
      have h1 : ∑ a ∈ c.toFinset ∩ W, z a ≤ ∑ _a ∈ c.toFinset ∩ W, (1 + eps₀) :=
        Finset.sum_le_sum fun a _ => hcap a
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_r : ((c.toFinset ∩ W).card : ℝ) ≤ 1 := by exact_mod_cast hle1
      nlinarith
    linarith only [hge2, hsum_c, hsum_W, hFer_le, hrho_le, heps_le, heta_le]
  refine ⟨W, hWcard, hWhit, fun heps_eq w => ?_⟩
  have hT_all1 : ∀ t ∈ T, z t = 1 := hT_one heps_eq
  have hT_sum : ∑ t ∈ T, z t = (d : ℝ) := by
    calc ∑ t ∈ T, z t = ∑ _t ∈ T, (1 : ℝ) := Finset.sum_congr rfl hT_all1
      _ = (d : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; dsimp only [T]; rw [hTcard]
  have hpart_FT : (∑ t ∈ T, z t) + ∑ y ∈ F, z y = ∑ y : V, z y :=
    Finset.sum_sdiff (f := z) (Finset.subset_univ F)
  have hFsum1 : ∑ y ∈ F, z y = 1 := by linarith only [hpart_FT, hT_sum, hsum, heps_eq]
  have hzx1 : z x = 1 := by
    have hle : z x ≤ 1 := by linarith only [hcap x, heps_eq]
    linarith only [hFx_key, hFsum1, heps_eq, hle]
  have hFer0 : ∑ y ∈ F.erase x, z y = 0 := by linarith only [hF_split, hFsum1, hzx1]
  by_cases hwW : w ∈ W
  · simp only [hwW, ↓reduceIte]
    rcases Finset.mem_insert.mp hwW with rfl | hwT
    · exact hzx1
    · exact hT_all1 w hwT
  · simp only [hwW, ↓reduceIte]
    have hwFer : w ∈ F.erase x := by
      refine Finset.mem_erase.mpr ⟨fun h => hwW (h ▸ Finset.mem_insert_self x T), ?_⟩
      by_contra hwF
      exact hwW (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwF⟩))
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hz.1 y).mp hFer0 w hwFer

/-- Attainment of an optimal feasible cycle price achieving `∑ v, z v = 2 * nuCycStar D`. -/
lemma exists_optimal_cyclePrice [Nonempty V] {D : Digraph V} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) :
    ∃ z : V → ℝ, IsFeasibleCyclePrice D z ∧ ∑ v : V, z v = 2 * nuCycStar D := by
  obtain ⟨c₀, hc₀⟩ := exists_directedCycle_of_minOutDeg_pos D (fun v => hd.trans (hdeg v))
  have : Nonempty (CycleSet D) := ⟨⟨c₀.toFinset, c₀, hc₀, rfl⟩⟩
  have hrow_pos : ∀ C : CycleSet D, 0 < ∑ v : V, cycleIncidence D C v := by
    intro C
    rcases C with ⟨S, c, ⟨hne, hnd, hw, hl⟩, rfl⟩
    have hsum : ∑ v : V, cycleIncidence D ⟨c.toFinset, c, ⟨hne, hnd, hw, hl⟩, rfl⟩ v =
        (c.toFinset.card : ℝ) := by
      simp only [cycleIncidence, Finset.sum_boole, Nat.cast_inj]
      congr 1; ext x; simp
    rw [hsum]
    exact_mod_cast Finset.card_pos.mpr ⟨c.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  have hv_pos : 0 < DATG.Core.DPCG.vPrimal (cycleIncidence D) :=
    DATG.Core.DPCG.vPrimal_pos_of_row_pos hrow_pos
  obtain ⟨x₀, hx₀⟩ := DATG.Core.DPCG.exists_rowMin_eq_vPrimal (cycleIncidence D)
  let x : V → ℝ := fun v => (DATG.Core.DPCG.vPrimal (cycleIncidence D))⁻¹ * x₀ v
  let z : V → ℝ := fun v => 2 * x v
  have hduality : nuCycStar D = tauFvsStar D :=
    (ai_yi_fractional_cycle_packing_ge D d hd hdeg).1
  have htau : tauFvsStar D = (DATG.Core.DPCG.vPrimal (cycleIncidence D))⁻¹ :=
    DATG.Core.DPCG.tauStar_eq_inv_vPrimal hrow_pos
  have hz : IsFeasibleCyclePrice D z := by
    refine ⟨fun v => mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.mpr (le_of_lt hv_pos)) (x₀.nonneg v)),
      fun c hc => ?_⟩
    let C : CycleSet D := ⟨c.toFinset, c, hc, rfl⟩
    have hrow : DATG.Core.DPCG.vPrimal (cycleIncidence D) ≤ DATG.Core.DPCG.matVec (cycleIncidence D) x₀ C := by
      rw [← hx₀]; exact DATG.Core.DPCG.rowMin_le (cycleIncidence D) x₀ C
    have h1 : (1 : ℝ) ≤ DATG.Core.DPCG.matVec (cycleIncidence D) x C := by
      rw [show x = fun v => (DATG.Core.DPCG.vPrimal (cycleIncidence D))⁻¹ * x₀ v from rfl,
        DATG.Core.DPCG.matVec_smul]
      calc (1 : ℝ) = (DATG.Core.DPCG.vPrimal (cycleIncidence D))⁻¹ *
              DATG.Core.DPCG.vPrimal (cycleIncidence D) := (inv_mul_cancel₀ (ne_of_gt hv_pos)).symm
        _ ≤ (DATG.Core.DPCG.vPrimal (cycleIncidence D))⁻¹ *
              DATG.Core.DPCG.matVec (cycleIncidence D) x₀ C :=
            mul_le_mul_of_nonneg_left hrow (inv_nonneg.mpr (le_of_lt hv_pos))
    have hmat : DATG.Core.DPCG.matVec (cycleIncidence D) x C = ∑ v ∈ c.toFinset, x v := by
      simp only [DATG.Core.DPCG.matVec, cycleIncidence, C, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hnd := hc.choose_spec.1
    rw [← List.sum_toFinset z hnd]
    have h2 : ∑ v ∈ c.toFinset, z v = 2 * ∑ v ∈ c.toFinset, x v := by
      simp only [z, Finset.mul_sum]
    linarith only [h1, hmat, h2]
  have hsum_z : ∑ v : V, z v = 2 * nuCycStar D := by
    rw [hduality, htau]
    simp only [z, x, ← Finset.mul_sum, x₀.sum_eq_one, mul_one]
  exact ⟨z, hz, hsum_z⟩

/-- **Main Three-Way Equivalence Theorem (Astra #131 §B4):**
For every nonempty finite loopless digraph `D` with minimum out-degree `δ^+(D) ≥ d ≥ 2`, the
following three conditions are equivalent:
1. `2 * p*(D) ≤ d + 1 + η_d`
2. `2 * p*(D) = d + 1`
3. `∃ W : Finset V, W.card = d + 1 ∧ ∀ C, |C ∩ W| ≥ 2`. -/
theorem bt_fractional_gap_rigidity_equiv [Nonempty V] (D : Digraph V) (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v) :
    (2 * nuCycStar D ≤ (d : ℝ) + 1 + gapEta d ↔ 2 * nuCycStar D = (d : ℝ) + 1) ∧
    (2 * nuCycStar D = (d : ℝ) + 1 ↔
      ∃ W : Finset V, W.card = d + 1 ∧
        ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) := by
  have hpack := ai_yi_fractional_cycle_packing_ge D d (by omega) hdeg
  have hfloor : (d : ℝ) + 1 ≤ 2 * nuCycStar D := by linarith only [hpack.2.1]
  have h1_to_3 : 2 * nuCycStar D ≤ (d : ℝ) + 1 + gapEta d →
      ∃ W : Finset V, W.card = d + 1 ∧
        ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card := by
    intro hle
    obtain ⟨z, hz, hsum⟩ := exists_optimal_cyclePrice (by omega : 1 ≤ d) hdeg
    obtain ⟨W, hWcard, hWhit, _⟩ :=
      exists_double_hitting_set_of_small_excess (eps₀ := 2 * nuCycStar D - ((d : ℝ) + 1)) hd hdeg hz
        (by linarith only [hfloor])
        (by linarith only [hle])
        (by linarith only [hsum])
    exact ⟨W, hWcard, hWhit⟩
  have h3_to_2 : (∃ W : Finset V, W.card = d + 1 ∧
        ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) →
      2 * nuCycStar D = (d : ℝ) + 1 := by
    rintro ⟨W, hWcard, hWhit⟩
    let x : V → ℝ := fun v => if v ∈ W then (1 / 2 : ℝ) else 0
    have hxCov : DATG.Core.DPCG.IsCover (cycleIncidence D) x := by
      refine ⟨fun v => by dsimp only [x]; split_ifs <;> norm_num, fun C => ?_⟩
      rcases C.2 with ⟨c, hc, hS⟩
      have hmat : DATG.Core.DPCG.matVec (cycleIncidence D) x C =
          ((c.toFinset ∩ W).card : ℝ) * (1 / 2 : ℝ) := by
        simp only [DATG.Core.DPCG.matVec, cycleIncidence, x]
        have hrew : ∀ v : V, (if v ∈ C.1 then (1 : ℝ) else 0) * (if v ∈ W then (1 / 2 : ℝ) else 0) =
            if v ∈ c.toFinset ∩ W then (1 / 2 : ℝ) else 0 := fun v => by
          have hmem : v ∈ C.1 ↔ v ∈ c.toFinset := by rw [← hS]
          by_cases h1 : v ∈ c.toFinset <;> by_cases h2 : v ∈ W <;> simp [hmem, h1, h2]
        simp_rw [hrew]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      have h2 : (2 : ℝ) ≤ ((c.toFinset ∩ W).card : ℝ) := by exact_mod_cast hWhit c hc
      linarith only [hmat, h2]
    have hsum_x : ∑ v : V, x v = ((d : ℝ) + 1) / 2 := by
      dsimp only [x]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, hWcard, nsmul_eq_mul]
      push_cast; ring
    have htau_le : tauFvsStar D ≤ ((d : ℝ) + 1) / 2 := by
      unfold tauFvsStar DATG.Core.DPCG.tauStar
      refine csInf_le ⟨0, ?_⟩ ⟨x, hxCov, hsum_x.symm⟩
      rintro _ ⟨x', hx', rfl⟩
      exact Finset.sum_nonneg fun v _ => hx'.1 v
    linarith only [hpack.1, hfloor, htau_le]
  have h2_to_1 : 2 * nuCycStar D = (d : ℝ) + 1 → 2 * nuCycStar D ≤ (d : ℝ) + 1 + gapEta d := by
    intro heq
    have hpos := gapEta_pos hd
    linarith only [heq, hpos]
  exact ⟨⟨fun h => h3_to_2 (h1_to_3 h), h2_to_1⟩, ⟨fun h => h1_to_3 (h2_to_1 h), h3_to_2⟩⟩

/-- **Uniqueness of Binary Optimal Cycle Price:**
Under the equality condition `|W| = d + 1` with `|C ∩ W| ≥ 2` on all directed cycles, every
optimal threshold-2 cycle price vector `z` (`∑ z = d + 1`) is identically the binary indicator `1_W`. -/
theorem unique_binary_optimal_price [Nonempty V] {D : Digraph V} {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    {W : Finset V} (hWcard : W.card = d + 1)
    (hWhit : ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card)
    {z : V → ℝ} (hz : IsFeasibleCyclePrice D z) (hsum : ∑ v : V, z v = (d : ℝ) + 1) :
    ∀ v : V, z v = if v ∈ W then 1 else 0 := by
  have heta_nn : 0 ≤ gapEta d := le_of_lt (gapEta_pos hd)
  obtain ⟨W₁, _, _, hbin1⟩ :=
    exists_double_hitting_set_of_small_excess hd hdeg hz le_rfl heta_nn (by linarith only [hsum])
  have hz1 : ∀ v : V, z v = if v ∈ W₁ then 1 else 0 := hbin1 rfl
  let zW : V → ℝ := fun v => if v ∈ W then 1 else 0
  have hzW : IsFeasibleCyclePrice D zW := by
    refine ⟨fun v => by dsimp only [zW]; split_ifs <;> norm_num, fun c hc => ?_⟩
    have hnd := hc.choose_spec.1
    rw [← List.sum_toFinset zW hnd]
    have hsum_c : ∑ v ∈ c.toFinset, zW v = ((c.toFinset ∩ W).card : ℝ) := by
      dsimp only [zW]
      rw [← Finset.sum_filter]
      have hfilt : c.toFinset.filter (fun v => v ∈ W) = c.toFinset ∩ W := by ext v; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_c]
    exact_mod_cast hWhit c hc
  have hsum_zW : ∑ v : V, zW v = (d : ℝ) + 1 := by
    dsimp only [zW]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, hWcard, nsmul_eq_mul, mul_one]
    push_cast; ring
  let zAvg : V → ℝ := fun v => (z v + zW v) / 2
  have hzAvg : IsFeasibleCyclePrice D zAvg := by
    refine ⟨fun v => by dsimp only [zAvg]; linarith only [hz.1 v, hzW.1 v], fun c hc => ?_⟩
    have h1 := hz.2 c hc
    have h2 := hzW.2 c hc
    have hsum_avg : (c.map zAvg).sum = ((c.map z).sum + (c.map zW).sum) / 2 := by
      clear h1 h2 hc
      induction c with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, zAvg]; linarith only [ih]
    linarith only [h1, h2, hsum_avg]
  have hsum_avg : ∑ v : V, zAvg v = (d : ℝ) + 1 := by
    have hrew : ∑ v : V, zAvg v = ((∑ v : V, z v) + ∑ v : V, zW v) / 2 := by
      simp only [zAvg, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [hrew, hsum, hsum_zW]
  obtain ⟨W₂, _, _, hbin2⟩ :=
    exists_double_hitting_set_of_small_excess hd hdeg hzAvg le_rfl heta_nn (by linarith only [hsum_avg])
  have hz2 : ∀ v : V, zAvg v = if v ∈ W₂ then 1 else 0 := hbin2 rfl
  intro v
  have h1 := hz1 v
  have h2 := hz2 v
  dsimp only [zAvg, zW] at h2
  by_cases hv1 : v ∈ W₁ <;> by_cases hvW : v ∈ W <;> by_cases hv2 : v ∈ W₂ <;>
    simp only [hv1, hvW, hv2, ↓reduceIte] at h1 h2 ⊢ <;> linarith only [h1, h2]

end GapEquivalenceAndUniqueness

/-! ## Section 5: Disjoint Root Paths, Exact Integral Rounding, SDP Equality, & `s`-Vertex-Strong Rigidity -/

section RoundingSDPAndStrongRigidity

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feedback vertex set: hits every simple directed cycle of `D`. -/
def IsFVS (D : Digraph V) (S : Finset V) : Prop :=
  ∀ c : List V, IsDirectedCycle D c → ∃ v ∈ c, v ∈ S

/-- Feedback vertex set number `h(D) = τ_fvs(D)`: minimum cardinality of a feedback vertex set. -/
noncomputable def fvsNum (D : Digraph V) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, IsFVS D S ∧ S.card = k }

omit [DecidableEq V] in
lemma isFVS_univ (D : Digraph V) : IsFVS D Finset.univ := fun c ⟨hne, _, _, _⟩ =>
  ⟨c.head hne, List.head_mem hne, Finset.mem_univ _⟩

omit [DecidableEq V] in
lemma exists_isFVS_card_eq_fvsNum (D : Digraph V) :
    ∃ S : Finset V, IsFVS D S ∧ S.card = fvsNum D :=
  Nat.sInf_mem (s := { k : ℕ | ∃ S : Finset V, IsFVS D S ∧ S.card = k })
    ⟨Fintype.card V, Finset.univ, isFVS_univ D, Finset.card_univ⟩

omit [Fintype V] [DecidableEq V] in
lemma fvsNum_le_of_isFVS {D : Digraph V} {S : Finset V} (hS : IsFVS D S) :
    fvsNum D ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

omit [DecidableEq V] in
lemma le_fvsNum_of_forall {D : Digraph V} {k : ℕ}
    (h : ∀ S : Finset V, IsFVS D S → k ≤ S.card) :
    k ≤ fvsNum D := by
  obtain ⟨S, hS, hcard⟩ := exists_isFVS_card_eq_fvsNum D
  exact hcard ▸ h S hS

/-- **Simultaneous Disjoint Exterior Root Paths:**
If `δ^+(D) ≥ d` and `W` (`|W| = d + 1`) hits every directed cycle at least twice, then there exist
pairwise vertex-disjoint simple directed paths `P w` (`w ∈ W`) starting at `w`, with all other
vertices outside `W`, whose terminal vertices send arcs to **all `d` other roots** in `W \ {w}`. -/
theorem exists_disjoint_root_paths {D : Digraph V} {d : ℕ}
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    {W : Finset V} (hWcard : W.card = d + 1)
    (hWhit : ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) :
    ∃ P : V → List V,
      (∀ w ∈ W, ∃ hne : P w ≠ [], (P w).Nodup ∧ IsDirWalk D (P w) ∧
        (P w).head hne = w ∧ (∀ a ∈ (P w).tail, a ∉ W) ∧
        ∀ u ∈ W, D.adj ((P w).getLast hne) u ↔ u ≠ w) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ a : V, a ∈ P w₁ → a ∉ P w₂) := by
  let Ext : Finset V := Finset.univ \ W
  have hsingle_acyc : ∀ w ∈ W, ∀ c : List {v : V // v ∈ insert w Ext},
      ¬ IsDirCycle (D.induce (insert w Ext)) c := by
    intro w _ c ⟨hcne, hcnd, hcw, hccl⟩
    have hwalk : ∀ l : List {v : V // v ∈ insert w Ext},
        IsDirWalk (D.induce (insert w Ext)) l → IsDirWalk D (l.map Subtype.val) := by
      intro l; induction l with
      | nil => intro _; trivial
      | cons a t ih => cases t with
        | nil => intro _; trivial
        | cons b r => intro h; exact ⟨h.1, ih h.2⟩
    have hcD : IsDirectedCycle D (c.map Subtype.val) :=
      (isDirCycle_iff_cyclePacking D _).mp
        ⟨by intro h; exact hcne (List.map_eq_nil_iff.mp h), hcnd.map Subtype.val_injective,
          hwalk c hcw, by rw [List.getLast_map, List.head_map]; exact hccl⟩
    have hsub : (c.map Subtype.val).toFinset ∩ W ⊆ {w} := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haC, haW⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp haC) with ⟨y, _, rfl⟩
      rcases Finset.mem_insert.mp y.2 with hyw | hyE
      · exact Finset.mem_singleton.mpr hyw
      · exact ((Finset.mem_sdiff.mp hyE).2 haW).elim
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have h2 := hWhit (c.map Subtype.val) hcD
    omega
  -- Construct the path `P w` for each `w ∈ W` by maximizing topological order in `insert w Ext`.
  have hper_w : ∀ w ∈ W, ∃ p : List V, ∃ hne : p ≠ [],
      p.Nodup ∧ IsDirWalk D p ∧ p.head hne = w ∧ (∀ a ∈ p.tail, a ∉ W) ∧
      ∀ u ∈ W, D.adj (p.getLast hne) u ↔ u ≠ w := by
    intro w hwW
    let Sw : Finset V := insert w Ext
    obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic Sw.card (D.induce Sw)
      (Fintype.card_coe Sw) (hsingle_acyc w hwW)
    let Rw : Finset V := Sw.filter fun y =>
      ∃ p : List V, IsDirPath D w y p ∧ ∀ a ∈ p.tail, a ∉ W
    have hw_Rw : w ∈ Rw := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_self w Ext, [w],
        ⟨List.cons_ne_nil _ _, List.nodup_singleton _, trivial, rfl, rfl⟩, by simp⟩
    let score : V → ℕ := fun y => if hy : y ∈ Sw then (ord ⟨y, hy⟩).1 else 0
    obtain ⟨e, he_Rw, he_max⟩ := Rw.exists_max_image score ⟨w, hw_Rw⟩
    have heSw : e ∈ Sw := (Finset.mem_filter.mp he_Rw).1
    obtain ⟨p, ⟨hpne, hpnd, hpw, hph, hpl⟩, hptail⟩ := (Finset.mem_filter.mp he_Rw).2
    have hpSw : ∀ a ∈ p, a ∈ Sw := by
      cases hp : p with
      | nil => exact (hpne hp).elim
      | cons h t =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hat
        · simp only [hp, List.head_cons] at hph
          exact hph ▸ Finset.mem_insert_self w Ext
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a,
            hptail a (by rw [hp]; exact hat)⟩)
    -- `e` has no out-neighbor outside `W`.
    have he_no_Ext : ∀ y : V, y ∉ W → ¬ D.adj e y := by
      intro y hyW hey
      have hySw : y ∈ Sw := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyW⟩)
      have hy_not_p : y ∉ p := by
        intro hyp
        have hle := (topological_order_walk_le ord hord hpne hpw hpSw hyp).1
        have hlt := hord ⟨e, heSw⟩ ⟨y, hySw⟩ hey
        simp only [hpl] at hle
        omega
      have hp'_ne : p ++ [y] ≠ [] := List.append_ne_nil_of_left_ne_nil hpne _
      have hp'_nd : (p ++ [y]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hpnd, List.nodup_singleton y, fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab; exact hy_not_p (hab ▸ ha)⟩
      have hp'_w : IsDirWalk D (p ++ [y]) :=
        isDirWalk_append_arc hpne (List.cons_ne_nil _ _) hpw trivial (by rw [hpl]; exact hey)
      have hp'_tail : ∀ a ∈ (p ++ [y]).tail, a ∉ W := by
        cases hp : p with
        | nil => exact (hpne hp).elim
        | cons h t =>
          intro a ha
          simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at ha
          rcases ha with hat | rfl
          · exact hptail a (by rw [hp]; exact hat)
          · exact hyW
      have hy_Rw : y ∈ Rw := Finset.mem_filter.mpr
        ⟨hySw, p ++ [y], ⟨hp'_ne, hp'_nd, hp'_w, by rw [List.head_append_of_ne_nil hpne, hph], by simp⟩,
          hp'_tail⟩
      have hle_sc := he_max y hy_Rw
      simp only [score, heSw, hySw, ↓reduceDIte] at hle_sc
      have hlt := hord ⟨e, heSw⟩ ⟨y, hySw⟩ hey
      omega
    -- `e` has no arc back to `w`.
    have he_not_w : ¬ D.adj e w := by
      intro hew
      have hcyc : IsDirectedCycle D p :=
        (isDirCycle_iff_cyclePacking D p).mp ⟨hpne, hpnd, hpw, by rw [hpl, hph]; exact hew⟩
      have hsub : p.toFinset ∩ W ⊆ {w} := by
        intro a ha
        rcases Finset.mem_inter.mp ha with ⟨hap, haW⟩
        cases hp : p with
        | nil => exact (hpne hp).elim
        | cons h t =>
          have hap' := List.mem_toFinset.mp hap
          rw [hp] at hap'
          rcases List.mem_cons.mp hap' with rfl | hat
          · simp only [hp, List.head_cons] at hph; exact Finset.mem_singleton.mpr hph
          · exact (hptail a (by rw [hp]; exact hat) haW).elim
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      have h2 := hWhit p hcyc
      omega
    -- Hence `N^+(e) = W.erase w`!
    have hsub_W : (Finset.univ.filter fun u => D.adj e u) ⊆ W.erase w := by
      intro u hu
      have heu : D.adj e u := (Finset.mem_filter.mp hu).2
      have huW : u ∈ W := by by_contra h; exact he_no_Ext u h heu
      exact Finset.mem_erase.mpr ⟨fun h => he_not_w (h ▸ heu), huW⟩
    have heq_W : (Finset.univ.filter fun u => D.adj e u) = W.erase w :=
      Finset.eq_of_subset_of_card_le hsub_W (by
        rw [Finset.card_erase_of_mem hwW, hWcard]; exact (by omega : d + 1 - 1 ≤ d).trans (hdeg e))
    refine ⟨p, hpne, hpnd, hpw, hph, hptail, fun u huW => ?_⟩
    rw [hpl]
    have hiff : u ∈ Finset.univ.filter (fun x => D.adj e x) ↔ u ∈ W.erase w := by rw [heq_W]
    simpa [huW] using hiff
  choose P_raw hP_raw using hper_w
  let P : V → List V := fun w => if hw : w ∈ W then P_raw w hw else []
  have hP_spec : ∀ w ∈ W, ∃ hne : P w ≠ [], (P w).Nodup ∧ IsDirWalk D (P w) ∧
      (P w).head hne = w ∧ (∀ a ∈ (P w).tail, a ∉ W) ∧
      ∀ u ∈ W, D.adj ((P w).getLast hne) u ↔ u ≠ w := by
    intro w hwW; simpa [P, hwW] using hP_raw w hwW
  refine ⟨P, hP_spec, fun w₁ hw₁ w₂ hw₂ hne12 a ha1 ha2 => ?_⟩
  obtain ⟨h1ne, _, h1w, h1h, h1tail, _⟩ := hP_spec w₁ hw₁
  obtain ⟨h2ne, h2nd, h2w, h2h, h2tail, h2end⟩ := hP_spec w₂ hw₂
  have ha_not_W : a ∉ W := by
    intro haW
    have ha_eq1 : a = w₁ := by
      cases hp1 : P w₁ with
      | nil => exact (h1ne hp1).elim
      | cons h t =>
        rw [hp1] at ha1
        rcases List.mem_cons.mp ha1 with rfl | hat
        · simpa [hp1] using h1h
        · exact (h1tail a (by rw [hp1]; exact hat) haW).elim
    have ha_eq2 : a = w₂ := by
      cases hp2 : P w₂ with
      | nil => exact (h2ne hp2).elim
      | cons h t =>
        rw [hp2] at ha2
        rcases List.mem_cons.mp ha2 with rfl | hat
        · simpa [hp2] using h2h
        · exact (h2tail a (by rw [hp2]; exact hat) haW).elim
    exact hne12 (ha_eq1.symm.trans ha_eq2)
  -- Glue prefix of `P w₁` up to `a` with suffix of `P w₂` from `a` to `(P w₂).getLast`.
  obtain ⟨u₁, _, hu₁, _, _, hu₁_eq, hu₁w, _, hu₁h, hu₁l, _, _, _, _⟩ :=
    walk_split_at_mem (fun _ => 0) h1ne ((isDirWalk_iff_cyclePacking_isWalk D _).mp h1w) ha1
  obtain ⟨u₂, v₂, _, hv₂, hv₂_eq, _, _, hv₂w, _, _, hv₂h, hv₂l, _, _⟩ :=
    walk_split_at_mem (fun _ => 0) h2ne ((isDirWalk_iff_cyclePacking_isWalk D _).mp h2w) ha2
  let w_cat : List V := u₁.dropLast ++ v₂
  have hwcat_ne : w_cat ≠ [] := List.append_ne_nil_of_right_ne_nil _ hv₂
  have hwcat_w : IsDirWalk D w_cat :=
    isDirWalk_dropLast_append hu₁ hv₂
      ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hu₁w)
      ((isDirWalk_iff_cyclePacking_isWalk D _).mpr hv₂w) (hu₁l.trans hv₂h.symm)
  have hwcat_h : w_cat.head hwcat_ne = w₁ := by
    cases u₁ with
    | nil => exact (hu₁ rfl).elim
    | cons x t =>
      cases t with
      | nil =>
        simp only [List.head_cons] at hu₁h
        simp only [List.getLast_singleton] at hu₁l
        have : w₁ = a := h1h.symm.trans (hu₁h.symm.trans hu₁l)
        exact (ha_not_W (this ▸ hw₁)).elim
      | cons y r =>
        simp only [w_cat, List.dropLast_cons_of_ne_nil (List.cons_ne_nil y r), List.cons_append,
          List.head_cons]
        simp only [List.head_cons] at hu₁h
        exact hu₁h.trans h1h
  have hwcat_l : w_cat.getLast hwcat_ne = (P w₂).getLast h2ne := by
    simpa [w_cat, List.getLast_append_of_ne_nil _ hv₂] using hv₂l
  obtain ⟨q, ⟨hqne, hqnd, hqw, hqh, hql⟩, hqsub⟩ := walk_to_simple_path hwcat_ne hwcat_w
  rw [hwcat_h] at hqh
  rw [hwcat_l] at hql
  have hclose : D.adj (q.getLast hqne) (q.head hqne) := by
    rw [hql, hqh]
    exact (h2end w₁ hw₁).mpr hne12
  have hcyc : IsDirectedCycle D q :=
    (isDirCycle_iff_cyclePacking D q).mp ⟨hqne, hqnd, hqw, hclose⟩
  have hsubW : q.toFinset ∩ W ⊆ {w₁} := by
    intro b hb
    rcases Finset.mem_inter.mp hb with ⟨hbq, hbW⟩
    have hbwcat := hqsub b (List.mem_toFinset.mp hbq)
    rcases List.mem_append.mp hbwcat with hbu | hbv
    · have hbu1 : b ∈ P w₁ := by
        rw [hu₁_eq]; exact List.mem_append_left _ (List.dropLast_subset _ hbu)
      cases hp1 : P w₁ with
      | nil => exact (h1ne hp1).elim
      | cons h t =>
        rw [hp1] at hbu1
        rcases List.mem_cons.mp hbu1 with rfl | hbt
        · simp only [hp1, List.head_cons] at h1h; exact Finset.mem_singleton.mpr h1h
        · exact (h1tail b (by rw [hp1]; exact hbt) hbW).elim
    · have hbv2 : b ∈ P w₂ := by rw [hv₂_eq]; exact List.mem_append_right _ hbv
      cases hp2 : P w₂ with
      | nil => exact (h2ne hp2).elim
      | cons h t =>
        rw [hp2] at hbv2
        rcases List.mem_cons.mp hbv2 with rfl | hbt
        · exfalso
          -- `w₂` cannot appear in `v₂` since `a ≠ w₂` (`a ∉ W`) and `P w₂` is `Nodup`!
          have hw2_eq : b = w₂ := by simpa [hp2] using h2h
          rw [hv₂_eq] at h2nd
          have hne_ba : w₂ ≠ a := fun h => ha_not_W (h ▸ hw₂)
          have hsp := List.nodup_append.mp h2nd
          have hb_not_pre : w₂ ∉ u₂.dropLast :=
            fun h => hsp.2.2 w₂ h w₂ (hw2_eq ▸ hbv) rfl
          cases hu2d : u₂.dropLast with
          | nil =>
            rw [hu2d, List.nil_append] at hv₂_eq
            have hvh2 : v₂.head hv₂ = (P w₂).head h2ne := by simp_rw [hv₂_eq]
            exact hne_ba (h2h.symm.trans (hvh2.symm.trans hv₂h))
          | cons x xs =>
            rw [hu2d] at hv₂_eq
            have hxh : x = w₂ := by
              have h1 : ((x :: xs) ++ v₂).head (List.cons_ne_nil _ _) = (P w₂).head h2ne := by
                simp_rw [hv₂_eq]
              simpa [h2h] using h1
            exact hb_not_pre (by rw [hu2d, hxh]; exact List.mem_cons_self)
        · exact (h2tail b (by rw [hp2]; exact hbt) hbW).elim
  have hle := Finset.card_le_card hsubW
  rw [Finset.card_singleton] at hle
  have h2 := hWhit q hcyc
  omega

omit [Fintype V] [DecidableEq V] in
/-- Helper: concatenating two disjoint root paths `P u ++ P v` forms a simple directed cycle. -/
lemma pair_root_cycle {D : Digraph V} {W : Finset V} {P : V → List V}
    (hPspec : ∀ w ∈ W, ∃ hne : P w ≠ [], (P w).Nodup ∧ IsDirWalk D (P w) ∧
      (P w).head hne = w ∧ (∀ a ∈ (P w).tail, a ∉ W) ∧
      ∀ u ∈ W, D.adj ((P w).getLast hne) u ↔ u ≠ w)
    (hPdisj : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ a : V, a ∈ P w₁ → a ∉ P w₂)
    {u v : V} (huW : u ∈ W) (hvW : v ∈ W) (huv : u ≠ v) :
    BT.IsDirCycle D (P u ++ P v) := by
  obtain ⟨hune, hund, huw, huh, _, huend⟩ := hPspec u huW
  obtain ⟨hvne, hvnd, hvw, hvh, _, hvend⟩ := hPspec v hvW
  have hne := List.append_ne_nil_of_left_ne_nil hune (P v)
  have hnd : (P u ++ P v).Nodup := by
    rw [List.nodup_append]
    exact ⟨hund, hvnd, fun a ha b hb hab => hPdisj u huW v hvW huv a ha (hab ▸ hb)⟩
  have hw : IsDirWalk D (P u ++ P v) :=
    isDirWalk_append_arc hune hvne huw hvw (by rw [hvh]; exact (huend v hvW).mpr huv.symm)
  have hcl : D.adj ((P u ++ P v).getLast hne) ((P u ++ P v).head hne) := by
    rw [List.getLast_append_of_ne_nil _ hvne, List.head_append_of_ne_nil hune, huh]
    exact (hvend u huW).mpr huv
  exact ⟨hne, hnd, hw, hcl⟩

/-- **Exact Integral Rounding at the Sharp Fractional Floor (Astra #131 §B4):**
Whenever `δ^+(D) ≥ d` and `W` (`|W| = d + 1`) hits every directed cycle at least twice
(equivalently `2 * nuCycStar D ≤ d + 1 + gapEta d` for `d ≥ 2`), both integral invariants round
exactly: `vcycNum D = (d + 1) / 2` and `fvsNum D = d`. -/
theorem exact_integral_rounding_of_double_hitting {D : Digraph V} {d : ℕ}
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    {W : Finset V} (hWcard : W.card = d + 1)
    (hWhit : ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) :
    vcycNum D = (d + 1) / 2 ∧ fvsNum D = d := by
  obtain ⟨P, hPspec, hPdisj⟩ := exists_disjoint_root_paths hdeg hWcard hWhit
  -- Part 1: `vcycNum D = (d + 1) / 2`.
  have hvcyc : vcycNum D = (d + 1) / 2 := by
    apply vcycNum_eq_of_le_of_not_succ
    · -- Construct `(d + 1) / 2` pairwise disjoint cycles by pairing roots of `W`.
      let e : Fin (d + 1) ≃ {w : V // w ∈ W} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hWcard])).symm
      let u : Fin ((d + 1) / 2) → V := fun i => (e ⟨2 * i.1, by omega⟩).1
      let v : Fin ((d + 1) / 2) → V := fun i => (e ⟨2 * i.1 + 1, by omega⟩).1
      refine ⟨fun i => P (u i) ++ P (v i), fun i => ?_, fun i j hij a hai haj => ?_⟩
      · have huv : u i ≠ v i := fun h => by
          have := e.injective (Subtype.ext h); simp at this
        exact pair_root_cycle hPspec hPdisj (e _).2 (e _).2 huv
      · have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
        have hne_uu : u i ≠ u j := fun h => by
          have := e.injective (Subtype.ext h); simp at this; omega
        have hne_uv : u i ≠ v j := fun h => by
          have := e.injective (Subtype.ext h); simp at this; omega
        have hne_vu : v i ≠ u j := fun h => by
          have := e.injective (Subtype.ext h); simp at this; omega
        have hne_vv : v i ≠ v j := fun h => by
          have := e.injective (Subtype.ext h); simp at this; omega
        rcases List.mem_append.mp hai with hau | hav <;>
        rcases List.mem_append.mp haj with hbu | hbv
        · exact hPdisj _ (e _).2 _ (e _).2 hne_uu a hau hbu
        · exact hPdisj _ (e _).2 _ (e _).2 hne_uv a hau hbv
        · exact hPdisj _ (e _).2 _ (e _).2 hne_vu a hav hbu
        · exact hPdisj _ (e _).2 _ (e _).2 hne_vv a hav hbv
    · -- Upper bound: any `k` disjoint cycles need `≥ 2 * k` vertices of `W`.
      rintro ⟨C, hC, hCdisj⟩
      let S : Fin ((d + 1) / 2 + 1) → Finset V := fun i => (C i).toFinset ∩ W
      have hpw : Pairwise (fun i j => Disjoint (S i) (S j)) := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro a hai haj
        exact hCdisj i j hij a (List.mem_toFinset.mp (Finset.mem_inter.mp hai).1)
          (List.mem_toFinset.mp (Finset.mem_inter.mp haj).1)
      have hcard_each : ∀ i, 2 ≤ (S i).card := fun i =>
        hWhit (C i) ((isDirCycle_iff_cyclePacking D (C i)).mp (hC i))
      have hbi : Finset.univ.biUnion S ⊆ W := by
        intro a ha
        obtain ⟨i, _, hai⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_inter.mp hai).2
      have hle : 2 * ((d + 1) / 2 + 1) ≤ W.card := by
        calc 2 * ((d + 1) / 2 + 1) = ∑ _i : Fin ((d + 1) / 2 + 1), 2 := by simp [mul_comm]
          _ ≤ ∑ i : Fin ((d + 1) / 2 + 1), (S i).card := Finset.sum_le_sum fun i _ => hcard_each i
          _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion fun i _ j _ hij => hpw hij).symm
          _ ≤ W.card := Finset.card_le_card hbi
      omega
  -- Part 2: `fvsNum D = d`.
  have hfvs : fvsNum D = d := by
    apply le_antisymm
    · -- Upper bound: deleting any `d` elements of `W` (`W.erase w₀`) hits every cycle.
      obtain ⟨w₀, hw₀W⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      have hS_fvs : IsFVS D (W.erase w₀) := by
        intro c hc
        have h2 := hWhit c hc
        by_contra hno
        push Not at hno
        have hsub : c.toFinset ∩ W ⊆ {w₀} := by
          intro a ha
          rcases Finset.mem_inter.mp ha with ⟨hac, haW⟩
          by_contra haw
          exact hno a (List.mem_toFinset.mp hac)
            (Finset.mem_erase.mpr ⟨fun h => haw (Finset.mem_singleton.mpr h), haW⟩)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        omega
      calc fvsNum D ≤ (W.erase w₀).card := fvsNum_le_of_isFVS hS_fvs
        _ = d := by rw [Finset.card_erase_of_mem hw₀W, hWcard]; omega
    · -- Lower bound: any FVS `S` must hit at least `d` of the `d + 1` disjoint paths `P w`.
      refine le_fvsNum_of_forall fun S hS => ?_
      by_contra hlt
      let Hit : Finset V := W.filter fun w => ∃ a ∈ P w, a ∈ S
      have hHit_le : Hit.card ≤ S.card := by
        have hex : ∀ w : {w : V // w ∈ Hit}, ∃ a : {a : V // a ∈ S}, a.1 ∈ P w.1 := by
          intro ⟨w, hw⟩
          obtain ⟨a, haP, haS⟩ := (Finset.mem_filter.mp hw).2
          exact ⟨⟨a, haS⟩, haP⟩
        choose φ hφ using hex
        have hφ_inj : Function.Injective φ := by
          intro w₁ w₂ heq
          by_contra hne
          have hwne : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
          have h1 : (φ w₁).1 ∈ P w₁.1 := hφ w₁
          have h2 : (φ w₁).1 ∈ P w₂.1 := by rw [heq]; exact hφ w₂
          exact hPdisj w₁.1 (Finset.mem_filter.mp w₁.2).1 w₂.1 (Finset.mem_filter.mp w₂.2).1 hwne _ h1 h2
        have hc := Fintype.card_le_of_injective φ hφ_inj
        simpa only [Fintype.card_coe] using hc
      have hmiss_card : 2 ≤ (W \ Hit).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ W)]
        dsimp only [Hit] at hHit_le
        omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (W \ Hit).card)
      have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
      have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
      have huHit : u ∉ Hit := (Finset.mem_sdiff.mp hu).2
      have hvHit : v ∉ Hit := (Finset.mem_sdiff.mp hv).2
      have hcyc : IsDirectedCycle D (P u ++ P v) :=
        (isDirCycle_iff_cyclePacking D _).mp (pair_root_cycle hPspec hPdisj huW hvW huv)
      obtain ⟨a, haC, haS⟩ := hS (P u ++ P v) hcyc
      rcases List.mem_append.mp haC with hau | hav
      · exact huHit (Finset.mem_filter.mpr ⟨huW, a, hau, haS⟩)
      · exact hvHit (Finset.mem_filter.mpr ⟨hvW, a, hav, haS⟩)
  exact ⟨hvcyc, hfvs⟩

/-- **Exact Integral Rounding on the Entire Near-Equality Fractional Gap Band:**
For `d ≥ 2`, `δ^+(D) ≥ d`, and `2 * nuCycStar D ≤ d + 1 + gapEta d`, we have
`vcycNum D = (d + 1) / 2` and `fvsNum D = d`. -/
theorem exact_integral_rounding_at_floor [Nonempty V] (D : Digraph V) (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    (hgap : 2 * nuCycStar D ≤ (d : ℝ) + 1 + gapEta d) :
    vcycNum D = (d + 1) / 2 ∧ fvsNum D = d := by
  have heq := (bt_fractional_gap_rigidity_equiv D d hd hdeg).1.mp hgap
  obtain ⟨W, hWcard, hWhit⟩ := (bt_fractional_gap_rigidity_equiv D d hd hdeg).2.mp heq
  exact exact_integral_rounding_of_double_hitting hdeg hWcard hWhit

/-- **Bermond–Thomassen Closure at `d = 2 * k - 1` on the Fractional Gap Band:**
For all `k ≥ 2`, every nonempty finite loopless digraph with `δ^+(D) ≥ 2 * k - 1` and
`2 * p*(D) ≤ 2 * k + η_{2k-1}` has `k` pairwise vertex-disjoint directed cycles
(`vcycNum D = k`, `HasKDisjointDirCycles D k`, `fvsNum D = 2 * k - 1`). -/
theorem bermond_thomassen_odd_degree_gap_band [Nonempty V] (D : Digraph V) (k : ℕ) (hk : 2 ≤ k)
    (hdeg : ∀ v : V, 2 * k - 1 ≤ DATG.Core.CyclePacking.outDeg D v)
    (hgap : 2 * nuCycStar D ≤ (2 * k : ℝ) + gapEta (2 * k - 1)) :
    vcycNum D = k ∧ HasKDisjointDirCycles D k ∧ fvsNum D = 2 * k - 1 := by
  have hcast : ((2 * k - 1 : ℕ) : ℝ) + 1 = (2 * k : ℝ) := by
    have h1 : 1 ≤ 2 * k := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  have hgap' : 2 * nuCycStar D ≤ ((2 * k - 1 : ℕ) : ℝ) + 1 + gapEta (2 * k - 1) := by
    linarith only [hgap, hcast]
  obtain ⟨hv, hf⟩ := exact_integral_rounding_at_floor D (2 * k - 1) (by omega) hdeg hgap'
  have hdiv : (2 * k - 1 + 1) / 2 = k := by omega
  rw [hdiv] at hv
  exact ⟨hv, (hasKDisjointDirCycles_iff_le_vcycNum D k).mpr hv.ge, hf⟩

/-! ### SDP Equality on the Cycle Conflict Graph (`L(K_{d+1})`) -/

/-- Cycle conflict graph on `CycleSet D`: distinct cycle vertex-sets are adjacent iff they intersect. -/
def cycleConflictGraph (D : Digraph V) : SimpleGraph (CycleSet D) :=
  conflictGraph (fun C : CycleSet D => C.1)

/-- Helper: exact sum-of-squares PSD certificate for the Kneser / complement-of-`L(K_n)` matrix
`K e f = (n - 3) δ_{e,f} + 1_{Disjoint e f}` on 2-subsets of an `n`-set (`n ≥ 4`). -/
private lemma lineGraphComplete_kernel_posSemidef {W : Finset V} {n : ℕ} (hn : 4 ≤ n)
    (hWcard : W.card = n) :
    let PairW := { e : Finset V // e ⊆ W ∧ e.card = 2 }
    let K : Matrix PairW PairW ℝ := Matrix.of fun e f =>
      if e = f then ((n : ℝ) - 3) else if Disjoint e.1 f.1 then 1 else 0
    K.PosSemidef := by
  intro PairW K
  rw [posSemidef_iff_dotProduct_mulVec_nonneg]
  refine ⟨?_, fun x => ?_⟩
  · ext e f
    simp only [K, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    by_cases hef : e = f
    · subst hef; simp
    · simp only [hef, Ne.symm hef, ↓reduceIte, disjoint_comm]
  · -- Elementary counting identities on `PairW`.
    have hPairW_card : Fintype.card PairW = n.choose 2 := by
      have heq : (Finset.univ : Finset PairW).card = (W.powersetCard 2).card := by
        refine Finset.card_bij (fun e _ => e.1)
          (fun e _ => Finset.mem_powersetCard.mpr e.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun s hs => ⟨⟨s, Finset.mem_powersetCard.mp hs⟩, Finset.mem_univ _, rfl⟩)
      rw [Finset.card_univ, Finset.card_powersetCard, hWcard] at heq
      exact heq
    have hM_eq : (2 : ℝ) * (Fintype.card PairW : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [hPairW_card]
      have hnat : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hcast : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at hcast
      push_cast at hcast
      exact hcast
    have hdeg_w : ∀ w : {w : V // w ∈ W},
        (Finset.univ.filter fun e : PairW => w.1 ∈ e.1).card = n - 1 := by
      intro w
      have hbij : (Finset.univ.filter fun e : PairW => w.1 ∈ e.1).card = (W.erase w.1).card := by
        refine Finset.card_bij
          (fun e he => Classical.choose (Finset.card_eq_one.mp (show (e.1.erase w.1).card = 1 by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, e.2.2])))
          (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun u hu => ?_)
        · have h1 := Classical.choose_spec (Finset.card_eq_one.mp (show (e.1.erase w.1).card = 1 by
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, e.2.2]))
          have hmem : Classical.choose (Finset.card_eq_one.mp (show (e.1.erase w.1).card = 1 by
              rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, e.2.2])) ∈ e.1.erase w.1 :=
            (Finset.ext_iff.mp h1 _).mpr (Finset.mem_singleton_self _)
          rcases Finset.mem_erase.mp hmem with ⟨hne, hme⟩
          exact Finset.mem_erase.mpr ⟨hne, e.2.1 hme⟩
        · have hw1 := (Finset.mem_filter.mp he₁).2
          have hw2 := (Finset.mem_filter.mp he₂).2
          have h1 := Classical.choose_spec (Finset.card_eq_one.mp (show (e₁.1.erase w.1).card = 1 by
            rw [Finset.card_erase_of_mem hw1, e₁.2.2]))
          have h2 := Classical.choose_spec (Finset.card_eq_one.mp (show (e₂.1.erase w.1).card = 1 by
            rw [Finset.card_erase_of_mem hw2, e₂.2.2]))
          apply Subtype.ext
          rw [← Finset.insert_erase hw1, ← Finset.insert_erase hw2, h1, h2, h]
        · rcases Finset.mem_erase.mp hu with ⟨huw, huW⟩
          let e₀ : PairW := ⟨{w.1, u}, by
            refine ⟨fun a ha => ?_, Finset.card_pair huw.symm⟩
            rcases Finset.mem_insert.mp ha with rfl | h
            · exact w.2
            · rw [Finset.mem_singleton.mp h]; exact huW⟩
          refine ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
          have hspec := Classical.choose_spec (Finset.card_eq_one.mp (show (e₀.1.erase w.1).card = 1 by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_self _ _), e₀.2.2]))
          have her : e₀.1.erase w.1 = {u} := by
            ext a; simp only [e₀, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨haw, rfl | rfl⟩; exact (haw rfl).elim; rfl
            · rintro rfl; exact ⟨huw, Or.inr rfl⟩
          exact Finset.singleton_injective (hspec.symm.trans her)
      rw [hbij, Finset.card_erase_of_mem w.2, hWcard]
    have hpair_two : ∀ w₁ w₂ : {w : V // w ∈ W}, w₁ ≠ w₂ →
        (Finset.univ.filter fun e : PairW => w₁.1 ∈ e.1 ∧ w₂.1 ∈ e.1).card = 1 := by
      intro w₁ w₂ hne
      have hne1 : w₁.1 ≠ w₂.1 := fun h => hne (Subtype.ext h)
      let e₀ : PairW := ⟨{w₁.1, w₂.1}, by
        refine ⟨fun a ha => ?_, Finset.card_pair hne1⟩
        rcases Finset.mem_insert.mp ha with rfl | h
        · exact w₁.2
        · rw [Finset.mem_singleton.mp h]; exact w₂.2⟩
      have hfilt : (Finset.univ.filter fun e : PairW => w₁.1 ∈ e.1 ∧ w₂.1 ∈ e.1) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          apply Subtype.ext
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro a ha; rcases Finset.mem_insert.mp ha with rfl | h
            · exact h1
            · rw [Finset.mem_singleton.mp h]; exact h2
          · rw [e.2.2, Finset.card_pair hne1]
        · rintro rfl; exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      rw [hfilt, Finset.card_singleton]
    -- Define `s`, `y`, `By` and establish the 5 exact algebraic identities.
    let s : ℝ := ∑ e : PairW, x e
    let y : {w : V // w ∈ W} → ℝ := fun w => ∑ e : PairW, if w.1 ∈ e.1 then x e else 0
    let By : PairW → ℝ := fun e => ∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 then y w else 0
    have hsum_y : ∑ w : {w : V // w ∈ W}, y w = 2 * s := by
      dsimp only [y, s]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter fun w : {w : V // w ∈ W} => w.1 ∈ e.1).card = 2 := by
        have hbij : (Finset.univ.filter fun w : {w : V // w ∈ W} => w.1 ∈ e.1).card = e.1.card :=
          Finset.card_bij (fun w _ => w.1) (fun w hw => (Finset.mem_filter.mp hw).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, e.2.1 ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
        rw [hbij, e.2.2]
      rw [hc]; norm_num
    have hsum_By : ∑ e : PairW, By e = ((n : ℝ) - 1) * (2 * s) := by
      rw [← hsum_y]
      dsimp only [By]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, hdeg_w w, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; rfl
    have hxBy : ∑ e : PairW, x e * By e = ∑ w : {w : V // w ∈ W}, (y w) ^ 2 := by
      have h1 : ∑ e : PairW, x e * By e =
          ∑ e : PairW, ∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 then x e * y w else 0 := by
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [By, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [sq]
      dsimp only [y]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    have hBy_sq : ∑ e : PairW, (By e) ^ 2 =
        ((n : ℝ) - 2) * (∑ w : {w : V // w ∈ W}, (y w) ^ 2) + 4 * s ^ 2 := by
      have h1 : ∑ e : PairW, (By e) ^ 2 =
          ∑ w₁ : {w : V // w ∈ W}, ∑ w₂ : {w : V // w ∈ W},
            ((Finset.univ.filter fun e : PairW => w₁.1 ∈ e.1 ∧ w₂.1 ∈ e.1).card : ℝ) *
              (y w₁ * y w₂) := by
        have hexp : ∀ e : PairW, (By e) ^ 2 =
            ∑ w₁ : {w : V // w ∈ W}, ∑ w₂ : {w : V // w ∈ W},
              if w₁.1 ∈ e.1 ∧ w₂.1 ∈ e.1 then y w₁ * y w₂ else 0 := by
          intro e
          rw [sq]; dsimp only [By]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w₂ _ => by
            by_cases h1 : w₁.1 ∈ e.1 <;> by_cases h2 : w₂.1 ∈ e.1 <;> simp [h1, h2]
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [h1]
      have hterm : ∀ w₁ w₂ : {w : V // w ∈ W},
          ((Finset.univ.filter fun e : PairW => w₁.1 ∈ e.1 ∧ w₂.1 ∈ e.1).card : ℝ) * (y w₁ * y w₂) =
            (if w₁ = w₂ then ((n : ℝ) - 2) * (y w₁) ^ 2 else 0) + y w₁ * y w₂ := by
        intro w₁ w₂
        by_cases hw : w₁ = w₂
        · subst hw
          have hf : (Finset.univ.filter fun e : PairW => w₁.1 ∈ e.1 ∧ w₁.1 ∈ e.1) =
              Finset.univ.filter fun e : PairW => w₁.1 ∈ e.1 := by ext e; simp
          rw [hf, hdeg_w w₁, Nat.cast_sub (by omega : 1 ≤ n)]
          simp only [↓reduceIte]; push_cast; ring
        · rw [hpair_two w₁ w₂ hw]
          simp only [hw, ↓reduceIte, Nat.cast_one, one_mul, zero_add]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdiag : ∑ w₁ : {w : V // w ∈ W}, ∑ w₂ : {w : V // w ∈ W},
          (if w₁ = w₂ then ((n : ℝ) - 2) * (y w₁) ^ 2 else 0) =
          ((n : ℝ) - 2) * ∑ w : {w : V // w ∈ W}, (y w) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₁ _ => by simp
      have hprod : ∑ w₁ : {w : V // w ∈ W}, ∑ w₂ : {w : V // w ∈ W}, y w₁ * y w₂ = 4 * s ^ 2 := by
        calc ∑ w₁ : {w : V // w ∈ W}, ∑ w₂ : {w : V // w ∈ W}, y w₁ * y w₂
            = (∑ w₁ : {w : V // w ∈ W}, y w₁) * (∑ w₂ : {w : V // w ∈ W}, y w₂) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w₁ _ => (Finset.mul_sum _ _ _).symm
          _ = (2 * s) * (2 * s) := by rw [hsum_y]
          _ = 4 * s ^ 2 := by ring
      rw [hdiag, hprod]
    -- Express the quadratic form `x ⬝ᵥ K.mulVec x` using `∑ x_e^2`, `s^2`, `∑ y_w^2`.
    have hquad : x ⬝ᵥ (K.mulVec x) =
        ((n : ℝ) - 2) * (∑ e : PairW, (x e) ^ 2) + s ^ 2 - ∑ w : {w : V // w ∈ W}, (y w) ^ 2 := by
      have hentry : ∀ e f : PairW, K e f =
          (if e = f then ((n : ℝ) - 2) else 0) + 1 -
          ∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then (1 : ℝ) else 0 := by
        intro e f
        have hsum_inter : (∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then (1 : ℝ) else 0) =
            ((e.1 ∩ f.1).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          refine Finset.card_bij (fun w _ => w.1)
            (fun w hw => Finset.mem_inter.mpr (Finset.mem_filter.mp hw).2)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun a ha => ⟨⟨a, e.2.1 (Finset.mem_inter.mp ha).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_inter.mp ha⟩, rfl⟩)
        rw [hsum_inter]
        simp only [K, Matrix.of_apply]
        by_cases hef : e = f
        · subst hef
          rw [Finset.inter_self, e.2.2]
          simp only [↓reduceIte, Nat.cast_ofNat]; ring
        · simp only [hef, ↓reduceIte]
          by_cases hdisj : Disjoint e.1 f.1
          · rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
            simp [hdisj]
          · simp only [hdisj, ↓reduceIte]
            have hle2 : (e.1 ∩ f.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans e.2.2.le
            have hne2 : (e.1 ∩ f.1).card ≠ 2 := fun h2 => by
              have h1 : e.1 ∩ f.1 = e.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h2, e.2.2])
              have h3 : e.1 ∩ f.1 = f.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, f.2.2])
              exact hef (Subtype.ext (h1.symm.trans h3))
            have hpos : 0 < (e.1 ∩ f.1).card := Finset.card_pos.mpr (Finset.not_disjoint_iff.mp hdisj |>.elim
              fun a ⟨ha1, ha2⟩ => ⟨a, Finset.mem_inter.mpr ⟨ha1, ha2⟩⟩)
            have heq1 : (e.1 ∩ f.1).card = 1 := by omega
            rw [heq1]; norm_num
      have hLHS : x ⬝ᵥ (K.mulVec x) = ∑ e : PairW, ∑ f : PairW, x e * (K e f * x f) := by
        simp only [dotProduct, Matrix.mulVec]
        exact Finset.sum_congr rfl fun e _ => Finset.mul_sum _ _ _
      rw [hLHS]
      have hterm : ∀ e f : PairW, x e * (K e f * x f) =
          (if e = f then ((n : ℝ) - 2) * (x e) ^ 2 else 0) + (x e * x f) -
            ∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then x e * x f else 0 := by
        intro e f
        rw [hentry e f]
        have hmul : x e * ((∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then (1 : ℝ) else 0) * x f) =
            ∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then x e * x f else 0 := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
        have hite : x e * ((if e = f then ((n : ℝ) - 2) else 0) * x f) =
            if e = f then ((n : ℝ) - 2) * (x e) ^ 2 else 0 := by
          by_cases h : e = f
          · subst h; simp only [↓reduceIte]; ring
          · simp [h]
        linarith only [hmul, hite, show x e * (((if e = f then ((n : ℝ) - 2) else 0) + 1 -
          ∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then (1 : ℝ) else 0) * x f) =
          x e * ((if e = f then ((n : ℝ) - 2) else 0) * x f) + x e * x f -
          x e * ((∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then (1 : ℝ) else 0) * x f) by ring]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ e : PairW, ∑ f : PairW, (if e = f then ((n : ℝ) - 2) * (x e) ^ 2 else 0) =
          ((n : ℝ) - 2) * ∑ e : PairW, (x e) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.sum_filter, show (Finset.univ.filter fun f : PairW => e = f) = {e} by
          ext f; simp [eq_comm], Finset.sum_singleton]
      have h2 : ∑ e : PairW, ∑ f : PairW, x e * x f = s ^ 2 := by
        rw [sq]; dsimp only [s]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
      have h3 : ∑ e : PairW, ∑ f : PairW,
          (∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then x e * x f else 0) =
          ∑ w : {w : V // w ∈ W}, (y w) ^ 2 := by
        calc ∑ e : PairW, ∑ f : PairW,
              (∑ w : {w : V // w ∈ W}, if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then x e * x f else 0)
            = ∑ e : PairW, ∑ w : {w : V // w ∈ W}, ∑ f : PairW,
                (if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then x e * x f else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ w : {w : V // w ∈ W}, ∑ e : PairW, ∑ f : PairW,
                (if w.1 ∈ e.1 ∧ w.1 ∈ f.1 then x e * x f else 0) := Finset.sum_comm
          _ = ∑ w : {w : V // w ∈ W}, (y w) ^ 2 := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [sq]; dsimp only [y]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => by
                by_cases h1 : w.1 ∈ e.1 <;> by_cases h2 : w.1 ∈ f.1 <;> simp [h1, h2]
      rw [h1, h2, h3]
    -- Explicit 1-line sum-of-squares certificate!
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hn4]
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hn4]
    let c : ℝ := 2 / ((n : ℝ) - 1)
    have hsos : ((n : ℝ) - 2) * (x ⬝ᵥ (K.mulVec x)) =
        (∑ e : PairW, (((n : ℝ) - 2) * x e - By e + c * s) ^ 2) +
        (((n : ℝ) - 2) * ((n : ℝ) - 3) / ((n : ℝ) - 1)) * s ^ 2 := by
      have hexp : ∑ e : PairW, (((n : ℝ) - 2) * x e - By e + c * s) ^ 2 =
          ((n : ℝ) - 2) ^ 2 * (∑ e : PairW, (x e) ^ 2) +
          (∑ e : PairW, (By e) ^ 2) +
          (Fintype.card PairW : ℝ) * (c * s) ^ 2 -
          2 * ((n : ℝ) - 2) * (∑ e : PairW, x e * By e) +
          2 * ((n : ℝ) - 2) * (c * s) * s -
          2 * (c * s) * (∑ e : PairW, By e) := by
        have hp : ∀ e : PairW, (((n : ℝ) - 2) * x e - By e + c * s) ^ 2 =
            ((n : ℝ) - 2) ^ 2 * (x e) ^ 2 + (By e) ^ 2 + (c * s) ^ 2 -
            2 * ((n : ℝ) - 2) * (x e * By e) + 2 * ((n : ℝ) - 2) * (c * s) * x e -
            2 * (c * s) * By e := fun e => by ring
        simp only [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [s]
      rw [hquad, hexp, hBy_sq, hxBy, hsum_By]
      have hM_div : (Fintype.card PairW : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith only [hM_eq]
      rw [hM_div]
      dsimp only [c]
      field_simp [ne_of_gt hn1_pos]
      ring
    have hnn1 : 0 ≤ ∑ e : PairW, (((n : ℝ) - 2) * x e - By e + c * s) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ (((n : ℝ) - 2) * ((n : ℝ) - 3) / ((n : ℝ) - 1)) * s ^ 2 := by
      have h3 : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith only [hn4]
      positivity
    nlinarith only [hsos, hnn1, hnn2, hn2_pos]

/-- **SDP Equality on `L(K_{d+1})` (`d ≥ 3`):**
For `d ≥ 3`, `δ^+(D) ≥ d`, and `2 * p*(D) ≤ d + 1 + η_d`, the cycle conflict graph contains an
induced `L(K_{d+1})`, forcing exact SDP–LP collapse
`ϑ'(cycleConflictGraph D) = ϑ(cycleConflictGraph D) = p*(D) = (d + 1) / 2`. -/
theorem sdp_equality_on_line_graph_complete [Nonempty V] (D : Digraph V) (d : ℕ) (hd : 3 ≤ d)
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    (hgap : 2 * nuCycStar D ≤ (d : ℝ) + 1 + gapEta d) :
    schrijverTheta (cycleConflictGraph D) = ((d : ℝ) + 1) / 2 ∧
    lovaszTheta (cycleConflictGraph D) = ((d : ℝ) + 1) / 2 ∧
    nuCycStar D = ((d : ℝ) + 1) / 2 := by
  have heq := (bt_fractional_gap_rigidity_equiv D d (by omega) hdeg).1.mp hgap
  obtain ⟨W, hWcard, hWhit⟩ := (bt_fractional_gap_rigidity_equiv D d (by omega) hdeg).2.mp heq
  obtain ⟨P, hPspec, hPdisj⟩ := exists_disjoint_root_paths hdeg hWcard hWhit
  have hnu : nuCycStar D = ((d : ℝ) + 1) / 2 := by linarith only [heq]
  have hrow_ne : ∀ C : CycleSet D, C.1.Nonempty := by
    rintro ⟨S, c, ⟨hne, _, _, _⟩, rfl⟩
    exact ⟨c.head hne, List.mem_toFinset.mpr (List.head_mem hne)⟩
  have htheta_le : lovaszTheta (cycleConflictGraph D) ≤ nuCycStar D :=
    (hypergraph_nu_le_lovaszTheta_le_nuStar (fun C : CycleSet D => C.1) hrow_ne).2
  have hsch_le : schrijverTheta (cycleConflictGraph D) ≤ lovaszTheta (cycleConflictGraph D) :=
    schrijverTheta_le_lovaszTheta (cycleConflictGraph D)
  -- Construct the explicit entrywise-nonnegative PSD matrix on the `L(K_{d+1})` embedding!
  let n : ℕ := d + 1
  have hn4 : 4 ≤ n := by omega
  let PairW := { e : Finset V // e ⊆ W ∧ e.card = 2 }
  have hpair_ex : ∀ e : PairW, ∃ u v : V, u ∈ W ∧ v ∈ W ∧ u ≠ v ∧ e.1 = {u, v} := by
    intro e
    obtain ⟨u, v, huv, heq2⟩ := Finset.card_eq_two.mp e.2.2
    exact ⟨u, v, e.2.1 (heq2.symm ▸ Finset.mem_insert_self _ _),
      e.2.1 (heq2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), huv, heq2⟩
  choose pu pv hpuW hpvW hpuv hpeq using hpair_ex
  let cycOf : PairW → CycleSet D := fun e =>
    ⟨(P (pu e) ++ P (pv e)).toFinset, P (pu e) ++ P (pv e),
      (isDirCycle_iff_cyclePacking D _).mp (pair_root_cycle hPspec hPdisj (hpuW e) (hpvW e) (hpuv e)), rfl⟩
  have hcycOf_mem : ∀ (e : PairW) (a : V), a ∈ (cycOf e).1 ↔ ∃ w ∈ e.1, a ∈ P w := by
    intro e a
    simp only [cycOf, List.mem_toFinset, List.mem_append, hpeq e, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact ⟨pu e, Or.inl rfl, h⟩
      · exact ⟨pv e, Or.inr rfl, h⟩
    · rintro ⟨w, rfl | rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
  have hcycOf_inter_W : ∀ e : PairW, (cycOf e).1 ∩ W = e.1 := by
    intro e
    ext a
    simp only [Finset.mem_inter, hcycOf_mem]
    constructor
    · rintro ⟨⟨w, hw, haP⟩, haW⟩
      have hwW : w ∈ W := e.2.1 hw
      obtain ⟨hne, _, _, hh, htail, _⟩ := hPspec w hwW
      cases hp : P w with
      | nil => exact (hne hp).elim
      | cons h t =>
        rw [hp] at haP
        rcases List.mem_cons.mp haP with rfl | hat
        · simp only [hp, List.head_cons] at hh; exact hh ▸ hw
        · exact (htail a (by rw [hp]; exact hat) haW).elim
    · intro ha
      have haW : a ∈ W := e.2.1 ha
      obtain ⟨hne, _, _, hh, _, _⟩ := hPspec a haW
      have haP : a ∈ P a := by have h := List.head_mem hne; rwa [hh] at h
      exact ⟨⟨a, ha, haP⟩, haW⟩
  have hcycOf_inj : Function.Injective cycOf := by
    intro e₁ e₂ heq
    apply Subtype.ext
    rw [← hcycOf_inter_W e₁, ← hcycOf_inter_W e₂, heq]
  have hcycOf_disj : ∀ e₁ e₂ : PairW, Disjoint (cycOf e₁).1 (cycOf e₂).1 ↔ Disjoint e₁.1 e₂.1 := by
    intro e₁ e₂
    simp only [Finset.disjoint_left, hcycOf_mem]
    constructor
    · intro h a ha1 ha2
      obtain ⟨hne, _, _, hh, _, _⟩ := hPspec a (e₁.2.1 ha1)
      have haP : a ∈ P a := by have h0 := List.head_mem hne; rwa [hh] at h0
      exact h ⟨a, ha1, haP⟩ ⟨a, ha2, haP⟩
    · rintro h a ⟨w₁, hw₁, ha₁⟩ ⟨w₂, hw₂, ha₂⟩
      have hne : w₁ ≠ w₂ := fun heq => h hw₁ (heq ▸ hw₂)
      exact hPdisj w₁ (e₁.2.1 hw₁) w₂ (e₂.2.1 hw₂) hne a ha₁ ha₂
  let M : ℕ := Fintype.card PairW
  have hM_card : M = n.choose 2 := by
    have heq : (Finset.univ : Finset PairW).card = (W.powersetCard 2).card :=
      Finset.card_bij (fun e _ => e.1) (fun e _ => Finset.mem_powersetCard.mpr e.2)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun s hs => ⟨⟨s, Finset.mem_powersetCard.mp hs⟩, Finset.mem_univ _, rfl⟩)
    rw [Finset.card_univ, Finset.card_powersetCard, hWcard] at heq
    exact heq
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have h1 : 0 < n.choose 2 := by
      rw [Nat.choose_two_right]
      have : 4 * 3 ≤ n * (n - 1) := by
        have h3 : 3 ≤ n - 1 := by omega
        exact Nat.mul_le_mul hn4 h3
      omega
    exact_mod_cast (hM_card.symm ▸ h1)
  have hn3_pos : (0 : ℝ) < ((n : ℝ) - 3) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith only [this]
  let K : Matrix PairW PairW ℝ := Matrix.of fun e f =>
    if e = f then ((n : ℝ) - 3) else if Disjoint e.1 f.1 then 1 else 0
  have hK_psd : K.PosSemidef := lineGraphComplete_kernel_posSemidef hn4 hWcard
  let scale : ℝ := ((M : ℝ) * ((n : ℝ) - 3))⁻¹
  have hscale_pos : 0 < scale := inv_pos.mpr (mul_pos hM_pos hn3_pos)
  let B : Matrix (CycleSet D) (CycleSet D) ℝ := Matrix.of fun C₁ C₂ =>
    if h1 : ∃ e₁ : PairW, cycOf e₁ = C₁ then
      if h2 : ∃ e₂ : PairW, cycOf e₂ = C₂ then
        scale * K h1.choose h2.choose
      else 0
    else 0
  have hB_on : ∀ e₁ e₂ : PairW, B (cycOf e₁) (cycOf e₂) = scale * K e₁ e₂ := by
    intro e₁ e₂
    have h1 : ∃ e : PairW, cycOf e = cycOf e₁ := ⟨e₁, rfl⟩
    have h2 : ∃ e : PairW, cycOf e = cycOf e₂ := ⟨e₂, rfl⟩
    simp only [B, Matrix.of_apply, h1, h2, ↓reduceDIte]
    rw [hcycOf_inj h1.choose_spec, hcycOf_inj h2.choose_spec]
  have hB_psd : B.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec_nonneg]
    refine ⟨?_, fun z => ?_⟩
    · ext C₁ C₂
      simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
      by_cases h1 : ∃ e₁ : PairW, cycOf e₁ = C₁ <;> by_cases h2 : ∃ e₂ : PairW, cycOf e₂ = C₂
      · simp only [h1, h2, ↓reduceDIte]
        have hsym := isHermitian_symm hK_psd.isHermitian h1.choose h2.choose
        rw [hsym]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · let x : PairW → ℝ := fun e => z (cycOf e)
      have hquad : z ⬝ᵥ (B.mulVec z) = scale * (x ⬝ᵥ (K.mulVec x)) := by
        let img : Finset (CycleSet D) := Finset.univ.image cycOf
        have hsum_img : ∀ f : CycleSet D → ℝ, (∀ C ∉ img, f C = 0) →
            ∑ C : CycleSet D, f C = ∑ e : PairW, f (cycOf e) := by
          intro f hf
          rw [← Finset.sum_subset (Finset.subset_univ img) (fun C _ hC => hf C hC)]
          exact Finset.sum_image fun e₁ _ e₂ _ h => hcycOf_inj h
        have hLHS : z ⬝ᵥ (B.mulVec z) = ∑ C₁ : CycleSet D, ∑ C₂ : CycleSet D, z C₁ * (B C₁ C₂ * z C₂) := by
          simp only [dotProduct, Matrix.mulVec]
          exact Finset.sum_congr rfl fun C₁ _ => Finset.mul_sum _ _ _
        rw [hLHS, hsum_img (fun C₁ => ∑ C₂, z C₁ * (B C₁ C₂ * z C₂)) (fun C₁ hC₁ => by
          refine Finset.sum_eq_zero fun C₂ _ => ?_
          have hno : ¬ ∃ e₁ : PairW, cycOf e₁ = C₁ := fun ⟨e₁, he₁⟩ =>
            hC₁ (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, he₁⟩)
          simp [B, hno])]
        have hinner : ∀ e₁ : PairW, ∑ C₂ : CycleSet D, z (cycOf e₁) * (B (cycOf e₁) C₂ * z C₂) =
            ∑ e₂ : PairW, z (cycOf e₁) * (B (cycOf e₁) (cycOf e₂) * z (cycOf e₂)) := fun e₁ =>
          hsum_img _ (fun C₂ hC₂ => by
            have hno : ¬ ∃ e₂ : PairW, cycOf e₂ = C₂ := fun ⟨e₂, he₂⟩ =>
              hC₂ (Finset.mem_image.mpr ⟨e₂, Finset.mem_univ _, he₂⟩)
            simp [B, hno])
        simp_rw [hinner, hB_on]
        simp only [dotProduct, Matrix.mulVec, x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => by ring
      rw [hquad]
      exact mul_nonneg (le_of_lt hscale_pos)
        (((posSemidef_iff_dotProduct_mulVec_nonneg K).mp hK_psd).2 x)
  have hB_feas : IsSchrijverFeasible (cycleConflictGraph D) B := by
    let img : Finset (CycleSet D) := Finset.univ.image cycOf
    refine ⟨⟨hB_psd, ?_, ?_⟩, ?_⟩
    · -- Trace = 1
      have htr : B.trace = ∑ e : PairW, B (cycOf e) (cycOf e) := by
        change ∑ C : CycleSet D, B C C = _
        rw [← Finset.sum_subset (Finset.subset_univ img) (fun C _ hC => by
          have hno : ¬ ∃ e : PairW, cycOf e = C := fun ⟨e, he⟩ =>
            hC (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, he⟩)
          simp [B, hno])]
        exact Finset.sum_image fun e₁ _ e₂ _ h => hcycOf_inj h
      rw [htr]
      simp_rw [hB_on]
      simp only [K, Matrix.of_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        scale]
      change (M : ℝ) * (((M : ℝ) * ((n : ℝ) - 3))⁻¹ * ((n : ℝ) - 3)) = 1
      field_simp [ne_of_gt hM_pos, ne_of_gt hn3_pos]
    · -- Zero on edges of `cycleConflictGraph D`
      intro C₁ C₂ ⟨hne, hndisj⟩
      simp only [B, Matrix.of_apply]
      split_ifs with h1 h2
      · have he12 : h1.choose ≠ h2.choose := fun h => hne (h1.choose_spec.symm.trans (h ▸ h2.choose_spec))
        have hnd : ¬ Disjoint h1.choose.1 h2.choose.1 := fun hd =>
          hndisj (h1.choose_spec ▸ h2.choose_spec ▸ (hcycOf_disj h1.choose h2.choose).mpr hd)
        simp [K, he12, hnd]
      · rfl
      · rfl
    · -- Entrywise nonnegative
      intro C₁ C₂
      simp only [B, Matrix.of_apply]
      split_ifs with h1 h2
      · refine mul_nonneg (le_of_lt hscale_pos) ?_
        simp only [K, Matrix.of_apply]
        split_ifs
        · exact le_of_lt hn3_pos
        · exact zero_le_one
        · exact le_rfl
      · exact le_rfl
      · exact le_rfl
  -- Total entry sum equals `n / 2 = (d + 1) / 2`.
  have hB_sum : ∑ C₁ : CycleSet D, ∑ C₂ : CycleSet D, B C₁ C₂ = ((d : ℝ) + 1) / 2 := by
    let img : Finset (CycleSet D) := Finset.univ.image cycOf
    have hsum_img : ∀ f : CycleSet D → ℝ, (∀ C ∉ img, f C = 0) →
        ∑ C : CycleSet D, f C = ∑ e : PairW, f (cycOf e) := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ img) (fun C _ hC => hf C hC)]
      exact Finset.sum_image fun e₁ _ e₂ _ h => hcycOf_inj h
    rw [hsum_img (fun C₁ => ∑ C₂, B C₁ C₂) (fun C₁ hC₁ => Finset.sum_eq_zero fun C₂ _ => by
      have hno : ¬ ∃ e₁ : PairW, cycOf e₁ = C₁ := fun ⟨e₁, he₁⟩ =>
        hC₁ (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ _, he₁⟩)
      simp [B, hno])]
    have hinner : ∀ e₁ : PairW, ∑ C₂ : CycleSet D, B (cycOf e₁) C₂ =
        ∑ e₂ : PairW, scale * K e₁ e₂ := fun e₁ => by
      rw [hsum_img (fun C₂ => B (cycOf e₁) C₂) (fun C₂ hC₂ => by
        have hno : ¬ ∃ e₂ : PairW, cycOf e₂ = C₂ := fun ⟨e₂, he₂⟩ =>
          hC₂ (Finset.mem_image.mpr ⟨e₂, Finset.mem_univ _, he₂⟩)
        simp [B, hno])]
      exact Finset.sum_congr rfl fun e₂ _ => hB_on e₁ e₂
    simp_rw [hinner]
    have hrow : ∀ e₁ : PairW, ∑ e₂ : PairW, K e₁ e₂ = ((n : ℝ) - 3) * ((n : ℝ) / 2) := by
      intro e₁
      rw [← Finset.add_sum_erase Finset.univ (K e₁) (Finset.mem_univ e₁)]
      have hdiag : K e₁ e₁ = (n : ℝ) - 3 := by simp [K]
      have hoff : ∑ e₂ ∈ Finset.univ.erase e₁, K e₁ e₂ = (((n - 2).choose 2 : ℕ) : ℝ) := by
        have hterm : ∀ e₂ ∈ Finset.univ.erase e₁, K e₁ e₂ = if Disjoint e₁.1 e₂.1 then (1 : ℝ) else 0 := by
          intro e₂ he₂
          simp [K, Ne.symm (Finset.ne_of_mem_erase he₂)]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        have hbij : ((Finset.univ.erase e₁).filter fun e₂ : PairW => Disjoint e₁.1 e₂.1).card =
            ((W \ e₁.1).powersetCard 2).card := by
          refine Finset.card_bij (fun e₂ _ => e₂.1)
            (fun e₂ he₂ => Finset.mem_powersetCard.mpr ⟨fun a ha =>
              Finset.mem_sdiff.mpr ⟨e₂.2.1 ha,
                Finset.disjoint_right.mp (Finset.mem_filter.mp he₂).2 ha⟩, e₂.2.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun s hs => ?_)
          rcases Finset.mem_powersetCard.mp hs with ⟨hsSub, hsCard⟩
          let e₂ : PairW := ⟨s, hsSub.trans Finset.sdiff_subset, hsCard⟩
          have hdisj : Disjoint e₁.1 e₂.1 := by
            rw [Finset.disjoint_right]
            exact fun a ha => (Finset.mem_sdiff.mp (hsSub ha)).2
          have hne : e₂ ≠ e₁ := fun heq => by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < e₁.1.card)
            exact Finset.disjoint_left.mp hdisj ha (heq ▸ ha)
          exact ⟨e₂, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hdisj⟩, rfl⟩
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset e₁.2.1, hWcard, e₁.2.2]
      have hch : (2 : ℝ) * (((n - 2).choose 2 : ℕ) : ℝ) = ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
        have hnat : 2 * (n - 2).choose 2 = (n - 2) * (n - 3) := by
          rw [Nat.choose_two_right]
          have hsub : n - 2 - 1 = n - 3 := by omega
          rw [hsub]
          have hev : Even ((n - 2) * (n - 3)) := by
            have := Nat.even_mul_pred_self (n - 2)
            rwa [hsub] at this
          exact Nat.mul_div_cancel' hev.two_dvd
        have hcast : ((2 * (n - 2).choose 2 : ℕ) : ℝ) = (((n - 2) * (n - 3) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n),
          Nat.cast_sub (by omega : 3 ≤ n)] at hcast
        push_cast at hcast
        exact hcast
      rw [hdiag, hoff]
      linarith only [hch]
    have hsum_eval : ∑ e₁ : PairW, ∑ e₂ : PairW, scale * K e₁ e₂ = (n : ℝ) / 2 := by
      simp_rw [← Finset.mul_sum, hrow]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hM_ne : ((Fintype.card PairW : ℕ) : ℝ) ≠ 0 := ne_of_gt hM_pos
      dsimp only [scale, M]
      field_simp [hM_ne, ne_of_gt hn3_pos]
    rw [hsum_eval]
    dsimp only [n]; push_cast; ring
  have hsch_ge : ((d : ℝ) + 1) / 2 ≤ schrijverTheta (cycleConflictGraph D) :=
    le_csSup (schrijverTheta_bddAbove (cycleConflictGraph D)) ⟨B, hB_feas, hB_sum.symm⟩
  exact ⟨by linarith only [hsch_ge, hsch_le, htheta_le, hnu],
    by linarith only [hsch_ge, hsch_le, htheta_le, hnu], hnu⟩

/-- **Degree-2 SDP Case (`d = 2`):**
At `d = 2` under `2 * p*(D) ≤ 3 + gapEta 2`, every directed cycle hits at least `2` of `3` roots,
so every two cycles intersect, making `cycleConflictGraph D` complete and `ϑ' = ϑ = 1`. -/
theorem sdp_equality_d_eq_two [Nonempty V] (D : Digraph V)
    (hdeg : ∀ v : V, 2 ≤ DATG.Core.CyclePacking.outDeg D v)
    (hgap : 2 * nuCycStar D ≤ (3 : ℝ) + gapEta 2) :
    schrijverTheta (cycleConflictGraph D) = 1 ∧ lovaszTheta (cycleConflictGraph D) = 1 := by
  have heq := (bt_fractional_gap_rigidity_equiv D 2 le_rfl hdeg).1.mp (by norm_num; exact hgap)
  obtain ⟨W, hWcard, hWhit⟩ := (bt_fractional_gap_rigidity_equiv D 2 le_rfl hdeg).2.mp heq
  obtain ⟨c₀, hc₀⟩ := exists_directedCycle_of_minOutDeg_pos D (fun v => le_trans (by omega) (hdeg v))
  have : Nonempty (CycleSet D) := ⟨⟨c₀.toFinset, c₀, hc₀, rfl⟩⟩
  have h1_le : (1 : ℝ) ≤ schrijverTheta (cycleConflictGraph D) :=
    one_le_schrijverTheta (cycleConflictGraph D)
  have hsch_le := schrijverTheta_le_lovaszTheta (cycleConflictGraph D)
  have hcl : IsCliqueFinset (cycleConflictGraph D) Finset.univ := by
    intro C₁ _ C₂ _ hne
    refine ⟨hne, ?_⟩
    rcases C₁.2 with ⟨c₁, hc₁, hS₁⟩
    rcases C₂.2 with ⟨c₂, hc₂, hS₂⟩
    have h1 := hWhit c₁ hc₁
    have h2 := hWhit c₂ hc₂
    rw [hS₁] at h1
    rw [hS₂] at h2
    rw [Finset.not_disjoint_iff]
    by_contra hdisj
    push Not at hdisj
    have hdW : Disjoint (C₁.1 ∩ W) (C₂.1 ∩ W) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hdisj v (Finset.mem_inter.mp hv1).1 (Finset.mem_inter.mp hv2).1
    have hsub : (C₁.1 ∩ W) ∪ (C₂.1 ∩ W) ⊆ W :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdW, hWcard] at hle
    omega
  have hcov_le1 : cliqueCover (cycleConflictGraph D) ≤ 1 :=
    Nat.sInf_le ⟨fun _ : Fin 1 => Finset.univ, fun _ => hcl, fun C => ⟨0, Finset.mem_univ C⟩⟩
  have hth_le1 : lovaszTheta (cycleConflictGraph D) ≤ 1 :=
    (lovaszTheta_le_cliqueCover (cycleConflictGraph D)).trans (by exact_mod_cast hcov_le1)
  exact ⟨by linarith only [h1_le, hsch_le, hth_le1], by linarith only [h1_le, hsch_le, hth_le1]⟩

/-! ### `s`-Vertex-Strong Lower Bound & 2-Vertex-Strong Complete Bidirected Rigidity -/

/-- **`s`-Vertex-Strong Rigidity Theorem (Astra #131 §B4):**
If `D` is `s`-vertex-strong (deleting any `< s` vertices leaves `D` strongly connected),
`δ^+(D) ≥ d ≥ 1`, and a **proper** subset `W ⊊ V` hits every directed cycle at least twice, then
`d + s ≤ |W|`. -/
theorem sVertexStrong_double_hitting_lower_bound {D : Digraph V} {d s : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    (hstrong : ∀ S : Finset V, S.card < s → (D.induce Sᶜ).IsStronglyConnected)
    {W : Finset V} (hprop : W ≠ Finset.univ)
    (hWhit : ∀ c : List V, IsDirectedCycle D c → 2 ≤ (c.toFinset ∩ W).card) :
    d + s ≤ W.card := by
  let Ext : Finset V := Finset.univ \ W
  have hExt_ne : Ext.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hprop (Finset.Subset.antisymm (Finset.subset_univ W) hemp)
  have hExt_acyc : ∀ c : List {v : V // v ∈ Ext}, ¬ IsDirCycle (D.induce Ext) c := by
    intro c ⟨hcne, hcnd, hcw, hccl⟩
    have hwalk : ∀ l : List {v : V // v ∈ Ext}, IsDirWalk (D.induce Ext) l → IsDirWalk D (l.map Subtype.val) := by
      intro l; induction l with
      | nil => intro _; trivial
      | cons a t ih => cases t with
        | nil => intro _; trivial
        | cons b r => intro h; exact ⟨h.1, ih h.2⟩
    have hcD : IsDirectedCycle D (c.map Subtype.val) :=
      (isDirCycle_iff_cyclePacking D _).mp
        ⟨by intro h; exact hcne (List.map_eq_nil_iff.mp h), hcnd.map Subtype.val_injective,
          hwalk c hcw, by rw [List.getLast_map, List.head_map]; exact hccl⟩
    have hemp : (c.map Subtype.val).toFinset ∩ W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haC, haW⟩
      rcases List.mem_map.mp (List.mem_toFinset.mp haC) with ⟨y, _, rfl⟩
      exact (Finset.mem_sdiff.mp y.2).2 haW
    have h2 := hWhit (c.map Subtype.val) hcD
    rw [hemp, Finset.card_empty] at h2
    omega
  obtain ⟨ord, hord⟩ := exists_topological_order_of_acyclic Ext.card (D.induce Ext)
    (Fintype.card_coe Ext) hExt_acyc
  have hExt_pos : 0 < Ext.card := Finset.card_pos.mpr hExt_ne
  let tSub : {v : V // v ∈ Ext} := ord.symm ⟨Ext.card - 1, by omega⟩
  let t : V := tSub.1
  have htExt : t ∈ Ext := tSub.2
  have htW : t ∉ W := (Finset.mem_sdiff.mp htExt).2
  have ht_sink : ∀ y ∈ Ext, ¬ D.adj t y := by
    intro y hyExt hty
    have hlt := hord tSub ⟨y, hyExt⟩ hty
    simp only [tSub, Equiv.apply_symm_apply] at hlt
    have hy_lt := (ord ⟨y, hyExt⟩).isLt
    omega
  -- Origins `O ⊆ W`: roots that can reach `t` via a path with tail in `Ext`.
  let O : Finset V := W.filter fun w =>
    ∃ p : List V, IsDirPath D w t p ∧ ∀ a ∈ p.tail, a ∈ Ext
  have ht_no_O : ∀ w ∈ O, ¬ D.adj t w := by
    intro w hwO htw
    have hwW : w ∈ W := (Finset.mem_filter.mp hwO).1
    obtain ⟨p, ⟨hpne, hpnd, hpw, hph, hpl⟩, hptail⟩ := (Finset.mem_filter.mp hwO).2
    have hcyc : IsDirectedCycle D p :=
      (isDirCycle_iff_cyclePacking D p).mp ⟨hpne, hpnd, hpw, by rw [hpl, hph]; exact htw⟩
    have hsub : p.toFinset ∩ W ⊆ {w} := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨hap, haW⟩
      cases hp : p with
      | nil => exact (hpne hp).elim
      | cons h r =>
        have hap' := List.mem_toFinset.mp hap
        rw [hp] at hap'
        rcases List.mem_cons.mp hap' with rfl | har
        · simp only [hp, List.head_cons] at hph; exact Finset.mem_singleton.mpr hph
        · exact ((Finset.mem_sdiff.mp (hptail a (by rw [hp]; exact har))).2 haW).elim
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    have h2 := hWhit p hcyc
    omega
  -- All out-neighbors of `t` lie in `W \ O`.
  have ht_sub : (Finset.univ.filter fun u => D.adj t u) ⊆ W \ O := by
    intro u hu
    have htu : D.adj t u := (Finset.mem_filter.mp hu).2
    have huW : u ∈ W := by
      by_contra h
      exact ht_sink u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩) htu
    exact Finset.mem_sdiff.mpr ⟨huW, fun huO => ht_no_O u huO htu⟩
  have hd_le_WO : d ≤ (W \ O).card := (hdeg t).trans (Finset.card_le_card ht_sub)
  have hWO_card : (W \ O).card + O.card = W.card := by
    have h := Finset.card_sdiff_add_card_inter W O
    rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ W)] at h
  -- Deleting `O` blocks every surviving root `u ∈ W \ O` from reaching `t`, so `s ≤ O.card`!
  have hs_le_O : s ≤ O.card := by
    by_contra hlt
    have hsc := hstrong O (by omega)
    obtain ⟨u, huWO⟩ := Finset.card_pos.mp (by omega : 0 < (W \ O).card)
    have huW : u ∈ W := (Finset.mem_sdiff.mp huWO).1
    have huO : u ∉ O := (Finset.mem_sdiff.mp huWO).2
    have htO : t ∉ O := fun htO => htW (Finset.mem_filter.mp htO).1
    have hreach : (D.induce Oᶜ).Reaches ⟨u, Finset.mem_compl.mpr huO⟩ ⟨t, Finset.mem_compl.mpr htO⟩ :=
      hsc ⟨u, Finset.mem_compl.mpr huO⟩ ⟨t, Finset.mem_compl.mpr htO⟩
    obtain ⟨q, ⟨hqne, hqnd, hqw, hqh, hql⟩⟩ := reaches_iff_exists_dirPath.mp hreach
    let qV : List V := q.map Subtype.val
    have hqV_ne : qV ≠ [] := by intro h; exact hqne (List.map_eq_nil_iff.mp h)
    have hqV_nd : qV.Nodup := hqnd.map Subtype.val_injective
    have hqV_w : IsDirWalk D qV := by
      have hlift : ∀ l : List {v : V // v ∈ Oᶜ}, IsDirWalk (D.induce Oᶜ) l →
          IsDirWalk D (l.map Subtype.val) := by
        intro l; induction l with
        | nil => intro _; trivial
        | cons a r ih => cases r with
          | nil => intro _; trivial
          | cons b rs => intro hw; exact ⟨hw.1, ih hw.2⟩
      exact hlift q hqw
    have hqV_h : qV.head hqV_ne = u := by
      rw [List.head_map]; exact congrArg Subtype.val hqh
    have hqV_l : qV.getLast hqV_ne = t := by
      rw [List.getLast_map]; exact congrArg Subtype.val hql
    have hqV_noO : ∀ a ∈ qV, a ∉ O := fun a ha => by
      rcases List.mem_map.mp ha with ⟨y, _, rfl⟩
      exact Finset.mem_compl.mp y.2
    -- Take the last hit of `W` along `qV`: its suffix goes from some `w ∈ W \ O` to `t` with tail in `Ext`!
    have hexW : ∃ a ∈ qV, a ∈ W := ⟨u, hqV_h ▸ List.head_mem hqV_ne, huW⟩
    obtain ⟨w_first, w_last, l₁, mid, l₂, _, hwW, hqeq, _, hl₂, hlast_mid⟩ :=
      list_first_last_in_finset W hqV_nd hexW
    let suf : List V := w_last :: l₂
    have hsuf_ne : suf ≠ [] := List.cons_ne_nil _ _
    have hsp : ∃ pre : List V, qV = pre ++ suf := by
      have h1 : w_first :: mid = (w_first :: mid).dropLast ++ [w_last] := by
        conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil _ mid)]
        rw [hlast_mid]
      refine ⟨l₁ ++ (w_first :: mid).dropLast, ?_⟩
      rw [hqeq, List.append_assoc]
      conv_lhs => rw [h1]
      simp [suf]
    rcases hsp with ⟨pre, hqV_sp⟩
    have hsuf_nd : suf.Nodup := (List.nodup_append.mp (hqV_sp ▸ hqV_nd)).2.1
    have hsuf_w : IsDirWalk D suf := isDirWalk_of_append_right (hqV_sp ▸ hqV_w)
    have hsuf_l : suf.getLast hsuf_ne = t := by
      have h1 : qV.getLast hqV_ne = suf.getLast hsuf_ne := by
        simp_rw [hqV_sp]; exact List.getLast_append_of_ne_nil _ hsuf_ne
      exact h1.symm.trans hqV_l
    have hsuf_tail : ∀ a ∈ suf.tail, a ∈ Ext := fun a ha =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, hl₂ a ha⟩
    have hw_in_O : w_last ∈ O :=
      Finset.mem_filter.mpr ⟨hwW, suf, ⟨hsuf_ne, hsuf_nd, hsuf_w, rfl, hsuf_l⟩, hsuf_tail⟩
    have hw_in_qV : w_last ∈ qV := by rw [hqV_sp]; exact List.mem_append_right _ List.mem_cons_self
    exact hqV_noO w_last hw_in_qV hw_in_O
  omega

/-- **2-Vertex-Strong Equality Rigidity (Complete Bidirected `K_{d+1}`):**
Every 2-vertex-strong finite loopless digraph with `δ^+(D) ≥ d ≥ 2` in the near-equality
fractional band `2 * p*(D) ≤ d + 1 + η_d` must be the complete bidirected graph on `d + 1`
vertices (`|V| = d + 1` and `∀ u v, D.adj u v ↔ u ≠ v`). -/
theorem twoVertexStrong_equality_is_completeBidir [Nonempty V] (D : Digraph V) (d : ℕ)
    (hd : 2 ≤ d) (hdeg : ∀ v : V, d ≤ DATG.Core.CyclePacking.outDeg D v)
    (h2strong : IsKVertexConnected D 2)
    (hgap : 2 * nuCycStar D ≤ (d : ℝ) + 1 + gapEta d) :
    Fintype.card V = d + 1 ∧ ∀ u v : V, D.adj u v ↔ u ≠ v := by
  have heq := (bt_fractional_gap_rigidity_equiv D d hd hdeg).1.mp hgap
  obtain ⟨W, hWcard, hWhit⟩ := (bt_fractional_gap_rigidity_equiv D d hd hdeg).2.mp heq
  have hW_univ : W = Finset.univ := by
    by_contra hprop
    have hge := sVertexStrong_double_hitting_lower_bound (by omega) hdeg h2strong.2 hprop hWhit
    omega
  have hVcard : Fintype.card V = d + 1 := by
    rw [← Finset.card_univ, ← hW_univ, hWcard]
  refine ⟨hVcard, fun u v => ?_⟩
  have hsub : (Finset.univ.filter fun w => D.adj u w) ⊆ Finset.univ.erase u := fun w hw =>
    Finset.mem_erase.mpr ⟨fun h => D.loopless u (h ▸ (Finset.mem_filter.mp hw).2), Finset.mem_univ w⟩
  have heq_out : (Finset.univ.filter fun w => D.adj u w) = Finset.univ.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hVcard]
      exact (by omega : d + 1 - 1 ≤ d).trans (hdeg u))
  have hiff : v ∈ Finset.univ.filter (fun w => D.adj u w) ↔ v ∈ Finset.univ.erase u := by
    rw [heq_out]
  simpa [ne_comm] using hiff

end RoundingSDPAndStrongRigidity

end DATG.Targets.BT.FractionalGapRigidity

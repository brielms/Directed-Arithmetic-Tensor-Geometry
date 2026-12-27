/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation

/-!
# DATG.Targets.NL — Neumann-Lara Planar & Sparse Dichromatic Target Pillar

Target pillar built on `DATG.Core.HoleRotation`:

- Minimal 3-dichromatic (vertex-3-dicritical) oriented graphs (`IsMinimal3Dicritical`)
- Hole-Mobility Digraph `M(D)` & Universal Mobile-Cycle Obstruction
- Transitive-Triangle `(2⁺, 2⁺, 2⁻)` Exclusion & Acyclic-Cut Reducibility
- Chordless Mobile-Cycle Rigidity & `(2,2)`-Directed-Cactus Structure Theorem
- Unconditional `1`-Apex Degree-`≤ 4` Dichromatic `vec_chi ≤ 2` Closure
-/

namespace DATG.Core.HoleRotation.Digraph

open scoped BigOperators Classical

variable {V : Type*}

/-! ## Section 4: Hole-Mobility Digraph `M(D)` & `(2,2)`-Directed-Cactus Structure (`Neon #7`) -/

/-- Minimal 3-dichromatic (vertex-3-dicritical) oriented graph: oriented, not acyclically
2-colorable, yet every vertex-deleted subdigraph is acyclically 2-colorable. -/
def IsMinimal3Dicritical [Fintype V] (D : Digraph V) : Prop :=
  D.IsOriented ∧
  (¬ ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c) ∧
  (∀ v : V, ∃ c : V → Fin 2, D.IsAcyclicColoringOn (Finset.univ.erase v) 2 c)

lemma isMinimal3Dicritical_rev [Fintype V] {D : Digraph V} (hD : D.IsMinimal3Dicritical) :
    D.rev.IsMinimal3Dicritical := by
  refine ⟨D.rev_isOriented hD.1, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    exact hD.2.1 ⟨c, (D.isAcyclicColoringOn_rev_iff _ 2 c).mp hc⟩
  · intro v
    obtain ⟨c, hc⟩ := hD.2.2 v
    exact ⟨c, (D.isAcyclicColoringOn_rev_iff _ 2 c).mpr hc⟩

lemma isMinimal3Dicritical_deg_ge_two [Fintype V] {D : Digraph V} (hD : D.IsMinimal3Dicritical)
    (v : V) : 2 ≤ D.outDeg v ∧ 2 ≤ D.inDeg v := by
  obtain ⟨c, hc⟩ := hD.2.2 v
  constructor
  · have hsurj := D.hole_coloring_out_surj hD.2.1 (Finset.mem_univ v) hc
    have himg : (D.outNbrs v).image c = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hsurj a
    calc 2 = (Finset.univ : Finset (Fin 2)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = ((D.outNbrs v).image c).card := by rw [himg]
      _ ≤ (D.outNbrs v).card := Finset.card_image_le
  · have hsurj := D.hole_coloring_in_surj hD.2.1 (Finset.mem_univ v) hc
    have himg : (D.inNbrs v).image c = Finset.univ := by
      ext a; simp only [Finset.mem_image, Finset.mem_univ, iff_true]; exact hsurj a
    calc 2 = (Finset.univ : Finset (Fin 2)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = ((D.inNbrs v).image c).card := by rw [himg]
      _ ≤ (D.inNbrs v).card := Finset.card_image_le

/-- The Hole-Mobility Digraph `M(D)` arc relation `u ⇝ v`: either `u → v` with `d⁺(u) = 2`,
or `v → u` with `d⁻(u) = 2`. -/
def mobileStep [Fintype V] (D : Digraph V) (u v : V) : Prop :=
  D.IsHoleStepOn Finset.univ 2 u v

/-- The active 2-element neighborhood of a mobile step `u ⇝ v` in an oriented graph. -/
noncomputable def activeSet [Fintype V] (D : Digraph V) (u v : V) : Finset V :=
  if D.adj u v then D.outNbrs u else D.inNbrs u

/-- A simple undirected cycle `C : Fin ℓ → V` (`ℓ ≥ 3`) inside `S : Finset V`. -/
def IsSimpleCycleOn (D : Digraph V) (S : Finset V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  Function.Injective C ∧ (∀ i, C i ∈ S) ∧
    ∀ i, D.undirAdj (C i) (C (cycNext (by omega) i))

/-- A mobile cycle in `M(D)`: a simple cycle whose cyclic steps all belong to `M(D)`. -/
def IsMobileCycle [Fintype V] (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  Function.Injective C ∧ ∀ i, D.mobileStep (C i) (C (cycNext (by omega) i))

/-- Type A (externally pinned) vertex `C i` on a mobile cycle `C`: its active 2-set is not
contained in `range C`. -/
def IsTypeA [Fintype V] (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) (i : Fin ℓ) : Prop :=
  ∃ x ∈ D.activeSet (C i) (C (cycNext (by omega) i)), x ∉ Set.range C

/-- Type B (internally forced) vertex `C j` on a mobile cycle `C`: `C j` has a 2-element out-
or in-neighborhood contained in `range C`. -/
def IsTypeB [Fintype V] (D : Digraph V) {ℓ : ℕ} (C : Fin ℓ → V) (j : Fin ℓ) : Prop :=
  (D.outDeg (C j) = 2 ∧ ∀ x ∈ D.outNbrs (C j), x ∈ Set.range C) ∨
  (D.inDeg (C j) = 2 ∧ ∀ x ∈ D.inNbrs (C j), x ∈ Set.range C)

/-- A chordless cycle: the only undirected edges among vertices of `C` are cycle edges. -/
def IsChordlessCycle (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  ∀ i j : Fin ℓ, D.undirAdj (C i) (C j) →
    j = cycNext (by omega) i ∨ i = cycNext (by omega) j

/-- A directed cycle: all edges along `C` point forward, or all point backward. -/
def IsDirectedCycle (D : Digraph V) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V) : Prop :=
  (∀ i, D.adj (C i) (C (cycNext (by omega) i))) ∨
  (∀ i, D.adj (C (cycNext (by omega) i)) (C i))

/-- The set `V_{(2,2)}` of doubly-free vertices (`d⁺ = d⁻ = 2`). -/
noncomputable def V22 [Fintype V] (D : Digraph V) : Finset V :=
  Finset.univ.filter (fun v => D.outDeg v = 2 ∧ D.inDeg v = 2)

/-- **Theorem 1.1 (`Neon #7`) — Universal Mobile-Cycle Obstruction**:
In any minimal 3-dichromatic oriented graph `D`, no mobile cycle `C` in `M(D)` can contain
both a Type A (externally pinned) vertex and a Type B (internally forced) vertex. -/
theorem universal_mobile_cycle_obstruction [Fintype V] (D : Digraph V)
    (hD : D.IsMinimal3Dicritical) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V}
    (hC : D.IsMobileCycle hℓ C) :
    ¬ ((∃ i, D.IsTypeA hℓ C i) ∧ (∃ j, D.IsTypeB C j)) := by
  rintro ⟨⟨i, x, hx_act, hx_out⟩, ⟨j, hjB⟩⟩
  let hℓ0 : 0 < ℓ := by omega
  let m : ℕ := ℓ - 1
  let hm : 0 < m := by omega
  obtain ⟨c₀, hc₀⟩ := hD.2.2 (C ⟨0, hℓ0⟩)
  -- At vertex `C i`, its active 2-set `N_i` meets `range C` ONLY at `C (cycNext i)`.
  have hstep_i := hC.2 i
  let N_i : Finset V := D.activeSet (C i) (C (cycNext hℓ0 i))
  have hNi_props : (N_i = D.outNbrs (C i) ∨ N_i = D.inNbrs (C i)) ∧
      N_i.card = 2 ∧ C (cycNext hℓ0 i) ∈ N_i := by
    rcases hstep_i with ⟨hadj, hdeg⟩ | ⟨hadj, hdeg⟩
    · have hEq : N_i = D.outNbrs (C i) := by simp [N_i, activeSet, hadj]
      exact ⟨Or.inl hEq, by rw [hEq]; exact hdeg,
        by rw [hEq]; exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩⟩
    · have hnot : ¬ D.adj (C i) (C (cycNext hℓ0 i)) := fun h => hD.1 _ _ hadj h
      have hEq : N_i = D.inNbrs (C i) := by simp [N_i, activeSet, hnot]
      exact ⟨Or.inr hEq, by rw [hEq]; exact hdeg,
        by rw [hEq]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hadj⟩⟩
  have hx_ne_next : x ≠ C (cycNext hℓ0 i) := fun h => hx_out ⟨cycNext hℓ0 i, h.symm⟩
  have hNi_eq : N_i = {C (cycNext hℓ0 i), x} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hNi_props.2.2
      · rw [Finset.mem_singleton.mp hu]; exact hx_act
    · rw [Finset.card_pair hx_ne_next.symm, hNi_props.2.1]
  have hNi_inter : ∀ u ∈ N_i, u ∈ Set.range C → u = C (cycNext hℓ0 i) := by
    intro u hu huC
    rw [hNi_eq] at hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · rfl
    · rw [Finset.mem_singleton.mp hu] at huC
      exact False.elim (hx_out huC)
  -- Rule (R1) forces the circular word `w` on `C` to be constant!
  have hconst := D.lapWalk_single_pinned_const hℓ hC.1 hD.2.1 (fun _ => Finset.mem_univ _)
    hC.2 hc₀ (cycNext_ne_self (by omega) i) hNi_props.1 hNi_props.2.1 hNi_props.2.2 hNi_inter
  -- Now move the hole to the Type B vertex `C j` at step `t = j.val`.
  have hcol_j : D.IsAcyclicColoringOn (Finset.univ.erase (C j)) 2 (lapWalk hℓ0 C c₀ j.val) := by
    have hc := D.lapWalk_isColoring hℓ0 hD.2.1 (fun _ => Finset.mem_univ _) hC.2 hc₀ j.val
    have hj_eq : (⟨j.val % ℓ, Nat.mod_lt j.val hℓ0⟩ : Fin ℓ) = j :=
      Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rwa [hj_eq] at hc
  -- Every `C r` (`r ≠ j`) carries the SAME color `c₀ (C 1)` at step `j.val`!
  have hall_same : ∀ r : Fin ℓ, r ≠ j →
      lapWalk hℓ0 C c₀ j.val (C r) = c₀ (C ⟨1, by omega⟩) := by
    intro r hrj
    have hrne : r.val ≠ j.val % ℓ := by
      rw [Nat.mod_eq_of_lt j.isLt]; exact fun h => hrj (Fin.ext h)
    rw [lapWalk_on_cycle hℓ hC.1 c₀ j.val r hrne]
    split_ifs
    · exact hconst ⟨(j.val / ℓ + r.val) % m, Nat.mod_lt _ hm⟩ ⟨0, hm⟩
    · exact hconst ⟨(j.val / ℓ + r.val - 1) % m, Nat.mod_lt _ hm⟩ ⟨0, hm⟩
  -- Contradict injectivity of `lapWalk j.val` on the Type B 2-set `T_j ⊆ range C`.
  rcases hjB with ⟨hdeg, hsub⟩ | ⟨hdeg, hsub⟩
  · have hcard2 : (D.outNbrs (C j)).card = 2 := hdeg
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.outNbrs (C j)).card)
    obtain ⟨ru, rfl⟩ := hsub u hu
    obtain ⟨rv, rfl⟩ := hsub v hv
    have hru_ne : ru ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_outNbrsOn.mp hu).2)
    have hrv_ne : rv ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_outNbrsOn.mp hv).2)
    have heq_col := (hall_same ru hru_ne).trans (hall_same rv hrv_ne).symm
    exact huv (D.hole_coloring_out_inj hD.2.1 (Finset.mem_univ (C j)) hcol_j hdeg hu hv heq_col)
  · have hcard2 : (D.inNbrs (C j)).card = 2 := hdeg
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (D.inNbrs (C j)).card)
    obtain ⟨ru, rfl⟩ := hsub u hu
    obtain ⟨rv, rfl⟩ := hsub v hv
    have hru_ne : ru ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_inNbrsOn.mp hu).2)
    have hrv_ne : rv ≠ j := fun h => D.loopless (C j) (h ▸ (D.mem_inNbrsOn.mp hv).2)
    have heq_col := (hall_same ru hru_ne).trans (hall_same rv hrv_ne).symm
    exact huv (D.hole_coloring_in_inj hD.2.1 (Finset.mem_univ (C j)) hcol_j hdeg hu hv heq_col)

/-- **Corollary 1.1a (`Neon #7`) — Transitive-Triangle `(2⁺, 2⁺, 2⁻)` Exclusion**:
No minimal 3-dichromatic oriented graph contains a transitive triangle `a → b → c, a → c`
with `(d⁺(a), d⁺(b), d⁻(c)) = (2, 2, 2)` or `(d⁺(a), d⁻(b), d⁻(c)) = (2, 2, 2)`.
In particular, `d⁺(a) = 2 ∧ d⁻(c) = 2` forces `d⁺(b) ≥ 3, d⁻(b) ≥ 3, d(b) ≥ 6`. -/
theorem transitive_triangle_exclusion [Fintype V] (D : Digraph V)
    (hD : D.IsMinimal3Dicritical) {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hac : D.adj a c) :
    ¬ (D.outDeg a = 2 ∧ D.outDeg b = 2 ∧ D.inDeg c = 2) ∧
    ¬ (D.outDeg a = 2 ∧ D.inDeg b = 2 ∧ D.inDeg c = 2) ∧
    (D.outDeg a = 2 → D.inDeg c = 2 → 3 ≤ D.outDeg b ∧ 3 ≤ D.inDeg b ∧ 6 ≤ D.totDeg b) := by
  have h1 : ∀ (G : Digraph V), G.IsMinimal3Dicritical →
      ∀ {x y z : V}, G.adj x y → G.adj y z → G.adj x z →
      ¬ (G.outDeg x = 2 ∧ G.outDeg y = 2 ∧ G.inDeg z = 2) := by
    intro G hG x y z hxy hyz hxz ⟨hdx, hdy, hdz⟩
    have hxy_ne : x ≠ y := fun h => G.loopless x (h ▸ hxy)
    have hyz_ne : y ≠ z := fun h => G.loopless y (h ▸ hyz)
    have hxz_ne : x ≠ z := fun h => G.loopless x (h ▸ hxz)
    let C : Fin 3 → V := ![x, y, z]
    have hC_inj : Function.Injective C := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [C] at hij ⊢
      · exact False.elim (hxy_ne hij)
      · exact False.elim (hxz_ne hij)
      · exact False.elim (hxy_ne hij.symm)
      · exact False.elim (hyz_ne hij)
      · exact False.elim (hxz_ne hij.symm)
      · exact False.elim (hyz_ne hij.symm)
    have hC_mob : G.IsMobileCycle (le_refl 3) C := by
      refine ⟨hC_inj, fun i => ?_⟩
      fin_cases i
      · exact Or.inl ⟨hxy, hdx⟩
      · exact Or.inl ⟨hyz, hdy⟩
      · exact Or.inr ⟨hxz, hdz⟩
    have hA : G.IsTypeA (le_refl 3) C 1 := by
      have hact : G.activeSet (C 1) (C (cycNext (by omega) 1)) = G.outNbrs y := by
        have hnx : cycNext (by omega : 0 < 3) 1 = 2 := Fin.ext (by simp [cycNext])
        simp [activeSet, hnx, C, hyz]
      rw [IsTypeA, hact]
      have hdy' : (G.outNbrs y).card = 2 := hdy
      obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (G.outNbrs y).card) z
      refine ⟨w, hw, ?_⟩
      rintro ⟨i, hi⟩
      have hwy : G.adj y w := (G.mem_outNbrsOn.mp hw).2
      fin_cases i
      · have hxw : x = w := hi
        exact hG.1 x y hxy (hxw ▸ hwy)
      · have hyw : y = w := hi
        exact G.loopless y (hyw ▸ hwy)
      · have hzw : z = w := hi
        exact hne hzw.symm
    have hB : G.IsTypeB C 0 := by
      refine Or.inl ⟨hdx, fun w hw => ?_⟩
      have hdx' : (G.outNbrs x).card = 2 := hdx
      have hsub : ({y, z} : Finset V) ⊆ G.outNbrs x := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact G.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxy⟩
        · rw [Finset.mem_singleton.mp hu]; exact G.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxz⟩
      have heq : ({y, z} : Finset V) = G.outNbrs x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hyz_ne, hdx'])
      have hwx : w ∈ G.outNbrs x := hw
      rw [← heq] at hwx
      rcases Finset.mem_insert.mp hwx with rfl | hwx
      · exact ⟨1, rfl⟩
      · rw [Finset.mem_singleton.mp hwx]; exact ⟨2, rfl⟩
    exact G.universal_mobile_cycle_obstruction hG (le_refl 3) hC_mob ⟨⟨1, hA⟩, ⟨0, hB⟩⟩
  have hclause1 := h1 D hD hab hbc hac
  have hclause2 : ¬ (D.outDeg a = 2 ∧ D.inDeg b = 2 ∧ D.inDeg c = 2) := by
    rintro ⟨ha, hb, hc⟩
    exact h1 D.rev (D.isMinimal3Dicritical_rev hD) hbc hab hac ⟨hc, hb, ha⟩
  refine ⟨hclause1, hclause2, fun ha hc => ?_⟩
  have hge := D.isMinimal3Dicritical_deg_ge_two hD b
  have hbo : 3 ≤ D.outDeg b := by
    by_contra hlt; exact hclause1 ⟨ha, by omega, hc⟩
  have hbi : 3 ≤ D.inDeg b := by
    by_contra hlt; exact hclause2 ⟨ha, by omega, hc⟩
  have htot := D.totDegOn_eq_add_of_oriented hD.1 Finset.univ b
  exact ⟨hbo, hbi, by unfold totDeg outDeg inDeg at *; omega⟩

/-- **Lemma 1.2A (`Neon #7`) — Acyclic-Cut Reducibility**:
No minimal 3-dichromatic oriented graph contains a nonempty disjoint pair `A ⊔ B` of
acyclic sets with `O(A) ⊆ A ∪ B` and `I(B) ⊆ A ∪ B`. -/
lemma acyclic_cut_reducibility [Fintype V] (D : Digraph V) (hD : D.IsMinimal3Dicritical)
    {A B : Finset V} (hne : (A ∪ B).Nonempty) (hdisj : Disjoint A B)
    (hA : D.IsAcyclic A) (hB : D.IsAcyclic B)
    (hOA : ∀ a ∈ A, ∀ y, D.adj a y → y ∈ A ∨ y ∈ B)
    (hIB : ∀ b ∈ B, ∀ x, D.adj x b → x ∈ A ∨ x ∈ B) : False := by
  rcases hne with ⟨v₀, hv₀⟩
  obtain ⟨c₀, hc₀⟩ := hD.2.2 v₀
  have hrem : D.IsAcyclicColoringOn (Finset.univ \ (A ∪ B)) 2 c₀ := by
    refine D.isAcyclicColoringOn_mono ?_ hc₀
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hv₀), Finset.mem_univ x⟩
  let c : V → Fin 2 := fun v =>
    if v ∈ A then 0 else if v ∈ B then 1 else c₀ v
  apply hD.2.1
  refine ⟨c, fun i => ?_⟩
  fin_cases i
  · -- Color 0: every arc from `A` inside color 0 stays in `A`!
    let S0 := Finset.univ.filter (fun v => c v = 0)
    have hclosedA : ∀ u v, D.stepIn S0 u v → u ∈ A → v ∈ A := by
      intro u v huv huA
      rcases hOA u huA v huv.2.2 with hvA | hvB
      · exact hvA
      · exfalso
        have hv0 : c v = 0 := (Finset.mem_filter.mp huv.2.1).2
        have hvNotA : v ∉ A := Finset.disjoint_right.mp hdisj hvB
        simp only [c, hvNotA, hvB, ↓reduceIte] at hv0
        exact absurd hv0 (by decide)
    have hreachA : ∀ u v, Relation.TransGen (D.stepIn S0) u v → u ∈ A →
        Relation.TransGen (D.stepIn A) u v := by
      intro u v h
      induction h with
      | single huv =>
        intro huA
        exact Relation.TransGen.single ⟨huA, hclosedA _ _ huv huA, huv.2.2⟩
      | @tail y z huy hyz ih =>
        intro huA
        have htr := ih huA
        have hyA : y ∈ A := by
          cases htr with
          | single h => exact h.2.1
          | tail _ h => exact h.2.1
        exact Relation.TransGen.tail htr ⟨hyA, hclosedA _ _ hyz hyA, hyz.2.2⟩
    intro v hv
    by_cases hvA : v ∈ A
    · exact hA v (hreachA v v hv hvA)
    · -- No vertex on the cycle can lie in `A` (else returning to `v` would force `v ∈ A`),
      -- and no vertex lies in `B` (since `B` is colored 1).
      have hlift : ∀ x y, Relation.TransGen (D.stepIn S0) x y →
          (∀ w, (w = x ∨ Relation.TransGen (D.stepIn S0) x w) →
            (w = y ∨ Relation.TransGen (D.stepIn S0) w y) → w ∉ A) →
          Relation.TransGen (D.stepIn ((Finset.univ \ (A ∪ B)).filter (fun z => c₀ z = 0))) x y := by
        intro x y h
        induction h with
        | @single y hxy =>
          intro hnoA
          have hxNotA : x ∉ A := hnoA x (Or.inl rfl) (Or.inr (Relation.TransGen.single hxy))
          have hyNotA : y ∉ A := hnoA y (Or.inr (Relation.TransGen.single hxy)) (Or.inl rfl)
          have hxNotB : x ∉ B := by
            intro hxB; have := (Finset.mem_filter.mp hxy.1).2
            simp only [c, hxNotA, hxB, ↓reduceIte] at this; exact absurd this (by decide)
          have hyNotB : y ∉ B := by
            intro hyB; have := (Finset.mem_filter.mp hxy.2.1).2
            simp only [c, hyNotA, hyB, ↓reduceIte] at this; exact absurd this (by decide)
          have hx0 : c₀ x = 0 := by
            have := (Finset.mem_filter.mp hxy.1).2; simpa [c, hxNotA, hxNotB] using this
          have hy0 : c₀ y = 0 := by
            have := (Finset.mem_filter.mp hxy.2.1).2; simpa [c, hyNotA, hyNotB] using this
          exact Relation.TransGen.single
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                by simp [hxNotA, hxNotB]⟩, hx0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy0⟩, hxy.2.2⟩
        | @tail y z hxy hyz ih =>
          intro hnoA
          have h1 := ih (fun w hxw hwy => hnoA w hxw (Or.inr (by
            rcases hwy with rfl | hwy
            · exact Relation.TransGen.single hyz
            · exact hwy.tail hyz)))
          have hyNotA : y ∉ A := hnoA y (Or.inr hxy) (Or.inr (Relation.TransGen.single hyz))
          have hzNotA : z ∉ A := hnoA z (Or.inr (hxy.tail hyz)) (Or.inl rfl)
          have hyNotB : y ∉ B := by
            intro hyB; have := (Finset.mem_filter.mp hyz.1).2
            simp only [c, hyNotA, hyB, ↓reduceIte] at this; exact absurd this (by decide)
          have hzNotB : z ∉ B := by
            intro hzB; have := (Finset.mem_filter.mp hyz.2.1).2
            simp only [c, hzNotA, hzB, ↓reduceIte] at this; exact absurd this (by decide)
          have hy0 : c₀ y = 0 := by
            have := (Finset.mem_filter.mp hyz.1).2; simpa [c, hyNotA, hyNotB] using this
          have hz0 : c₀ z = 0 := by
            have := (Finset.mem_filter.mp hyz.2.1).2; simpa [c, hzNotA, hzNotB] using this
          exact Relation.TransGen.tail h1
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy0⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
                by simp [hzNotA, hzNotB]⟩, hz0⟩, hyz.2.2⟩
      exact hrem 0 v (hlift v v hv fun w _ hwv hwA => by
        rcases hwv with rfl | hwv
        · exact hvA hwA
        · have htr := hreachA w v hwv hwA
          have : v ∈ A := by
            cases htr with
            | single h => exact h.2.1
            | tail _ h => exact h.2.1
          exact hvA this)
  · -- Color 1: dual argument (every arc into `B` inside color 1 comes from `B`).
    let S1 := Finset.univ.filter (fun v => c v = 1)
    have hclosedB : ∀ u v, D.stepIn S1 u v → v ∈ B → u ∈ B := by
      intro u v huv hvB
      rcases hIB v hvB u huv.2.2 with huA | huB
      · exfalso
        have hu1 : c u = 1 := (Finset.mem_filter.mp huv.1).2
        simp only [c, huA, ↓reduceIte] at hu1
        exact absurd hu1 (by decide)
      · exact huB
    have hreachB : ∀ u v, Relation.TransGen (D.stepIn S1) u v → v ∈ B →
        Relation.TransGen (D.stepIn B) u v := by
      intro u v h
      induction h with
      | single huv =>
        intro hvB
        exact Relation.TransGen.single ⟨hclosedB _ _ huv hvB, hvB, huv.2.2⟩
      | @tail y z huy hyz ih =>
        intro hzB
        have hyB : y ∈ B := hclosedB _ _ hyz hzB
        exact Relation.TransGen.tail (ih hyB) ⟨hyB, hzB, hyz.2.2⟩
    intro v hv
    by_cases hvB : v ∈ B
    · exact hB v (hreachB v v hv hvB)
    · have hlift : ∀ x y, Relation.TransGen (D.stepIn S1) x y →
          (∀ w, (w = x ∨ Relation.TransGen (D.stepIn S1) x w) →
            (w = y ∨ Relation.TransGen (D.stepIn S1) w y) → w ∉ B) →
          Relation.TransGen (D.stepIn ((Finset.univ \ (A ∪ B)).filter (fun z => c₀ z = 1))) x y := by
        intro x y h
        induction h with
        | @single y hxy =>
          intro hnoB
          have hxNotB : x ∉ B := hnoB x (Or.inl rfl) (Or.inr (Relation.TransGen.single hxy))
          have hyNotB : y ∉ B := hnoB y (Or.inr (Relation.TransGen.single hxy)) (Or.inl rfl)
          have hxNotA : x ∉ A := by
            intro hxA; have := (Finset.mem_filter.mp hxy.1).2
            simp only [c, hxA, ↓reduceIte] at this; exact absurd this (by decide)
          have hyNotA : y ∉ A := by
            intro hyA; have := (Finset.mem_filter.mp hxy.2.1).2
            simp only [c, hyA, ↓reduceIte] at this; exact absurd this (by decide)
          have hx1 : c₀ x = 1 := by
            have := (Finset.mem_filter.mp hxy.1).2; simpa [c, hxNotA, hxNotB] using this
          have hy1 : c₀ y = 1 := by
            have := (Finset.mem_filter.mp hxy.2.1).2; simpa [c, hyNotA, hyNotB] using this
          exact Relation.TransGen.single
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
                by simp [hxNotA, hxNotB]⟩, hx1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy1⟩, hxy.2.2⟩
        | @tail y z hxy hyz ih =>
          intro hnoB
          have h1 := ih (fun w hxw hwy => hnoB w hxw (Or.inr (by
            rcases hwy with rfl | hwy
            · exact Relation.TransGen.single hyz
            · exact hwy.tail hyz)))
          have hyNotB : y ∉ B := hnoB y (Or.inr hxy) (Or.inr (Relation.TransGen.single hyz))
          have hzNotB : z ∉ B := hnoB z (Or.inr (hxy.tail hyz)) (Or.inl rfl)
          have hyNotA : y ∉ A := by
            intro hyA; have := (Finset.mem_filter.mp hyz.1).2
            simp only [c, hyA, ↓reduceIte] at this; exact absurd this (by decide)
          have hzNotA : z ∉ A := by
            intro hzA; have := (Finset.mem_filter.mp hyz.2.1).2
            simp only [c, hzA, ↓reduceIte] at this; exact absurd this (by decide)
          have hy1 : c₀ y = 1 := by
            have := (Finset.mem_filter.mp hyz.1).2; simpa [c, hyNotA, hyNotB] using this
          have hz1 : c₀ z = 1 := by
            have := (Finset.mem_filter.mp hyz.2.1).2; simpa [c, hzNotA, hzNotB] using this
          exact Relation.TransGen.tail h1
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y,
                by simp [hyNotA, hyNotB]⟩, hy1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
                by simp [hzNotA, hzNotB]⟩, hz1⟩, hyz.2.2⟩
      exact hrem 1 v (hlift v v hv fun w hvw _ hwB => by
        rcases hvw with rfl | hvw
        · exact hvB hwB
        · have htr := hreachB v w hvw hwB
          obtain ⟨_, hstep⟩ := transGen_first_step htr
          exact hvB hstep.1)

/-- **Theorem 1.2 (`Neon #7`) — Universal Chordless Mobile-Cycle Rigidity**:
In any minimal 3-dichromatic oriented graph `D`, every chordless mobile cycle in `M(D)` is
a directed cycle in `D`. -/
theorem chordless_mobile_cycle_rigidity [Fintype V] (D : Digraph V)
    (hD : D.IsMinimal3Dicritical) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {C : Fin ℓ → V}
    (hC : D.IsMobileCycle hℓ C) (hchord : D.IsChordlessCycle hℓ C) :
    D.IsDirectedCycle hℓ C := by
  let hℓ0 : 0 < ℓ := by omega
  by_contra hnot
  unfold IsDirectedCycle at hnot
  push Not at hnot
  rcases hnot with ⟨⟨j0, hj0⟩, ⟨i0, hi0⟩⟩
  have hstep_dir : ∀ i : Fin ℓ,
      D.adj (C i) (C (cycNext hℓ0 i)) ∨ D.adj (C (cycNext hℓ0 i)) (C i) := fun i =>
    (hC.2 i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hfwd_i : D.adj (C i0) (C (cycNext hℓ0 i0)) := (hstep_dir i0).resolve_right hi0
  have hbwd_j : D.adj (C (cycNext hℓ0 j0)) (C j0) := (hstep_dir j0).resolve_left hj0
  -- Find a transition index `s` where `prev s ← s → next s` (a cycle-source).
  have hex_s : ∃ s : Fin ℓ,
      D.adj (C s) (C (cycPrev hℓ0 s)) ∧ D.adj (C s) (C (cycNext hℓ0 s)) := by
    let P (t : ℕ) : Prop := D.adj (C ⟨(j0.val + t) % ℓ, Nat.mod_lt _ hℓ0⟩)
      (C (cycNext hℓ0 ⟨(j0.val + t) % ℓ, Nat.mod_lt _ hℓ0⟩))
    have hex_t : ∃ t, P t := by
      refine ⟨ℓ + i0.val - j0.val, ?_⟩
      dsimp only [P]
      have hmod : (j0.val + (ℓ + i0.val - j0.val)) % ℓ = i0.val := by
        have heq : j0.val + (ℓ + i0.val - j0.val) = i0.val + ℓ := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
      have hfin : (⟨(j0.val + (ℓ + i0.val - j0.val)) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = i0 :=
        Fin.ext hmod
      simpa [hfin] using hfwd_i
    let t := Nat.find hex_t
    have ht_spec : P t := Nat.find_spec hex_t
    have ht_pos : 0 < t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      rw [ht0] at ht_spec
      dsimp only [P] at ht_spec
      have hfin : (⟨(j0.val + 0) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) = j0 :=
        Fin.ext (by simp [Nat.mod_eq_of_lt j0.isLt])
      rw [hfin] at ht_spec
      exact hj0 ht_spec
    have hprev_not : ¬ P (t - 1) := Nat.find_min hex_t (by omega)
    let s : Fin ℓ := ⟨(j0.val + t) % ℓ, Nat.mod_lt _ hℓ0⟩
    let sp : Fin ℓ := ⟨(j0.val + (t - 1)) % ℓ, Nat.mod_lt _ hℓ0⟩
    have hsp_next : cycNext hℓ0 sp = s := by
      apply Fin.ext
      simp only [cycNext, sp, s]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    have hsp_eq : sp = cycPrev hℓ0 s := by
      rw [← hsp_next, cycPrev_cycNext]
    have hbwd_sp : D.adj (C s) (C sp) := by
      rw [← hsp_next]
      exact (hstep_dir sp).resolve_left hprev_not
    exact ⟨s, hsp_eq ▸ hbwd_sp, ht_spec⟩
  rcases hex_s with ⟨s, hs_prev, hs_next⟩
  -- `C s` is Type B (`outDeg (C s) = 2` and `outNbrs (C s) = {C (prev s), C (next s)} ⊆ range C`).
  have hs_deg : D.outDeg (C s) = 2 := by
    rcases hC.2 s with ⟨_, hd⟩ | ⟨hbwd, _⟩
    · exact hd
    · exact False.elim (hD.1 _ _ hs_next hbwd)
  have hs_B : D.IsTypeB C s := by
    refine Or.inl ⟨hs_deg, fun x hx => ?_⟩
    have hsub : ({C (cycPrev hℓ0 s), C (cycNext hℓ0 s)} : Finset V) ⊆ D.outNbrs (C s) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hs_prev⟩
      · rw [Finset.mem_singleton.mp hu]
        exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hs_next⟩
    have hne : C (cycPrev hℓ0 s) ≠ C (cycNext hℓ0 s) :=
      fun h => cycPrev_ne_cycNext hℓ s (hC.1 h)
    have hs_deg' : (D.outNbrs (C s)).card = 2 := hs_deg
    have heq : ({C (cycPrev hℓ0 s), C (cycNext hℓ0 s)} : Finset V) = D.outNbrs (C s) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hs_deg'])
    rw [← heq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨cycPrev hℓ0 s, rfl⟩
    · rw [Finset.mem_singleton.mp hx]; exact ⟨cycNext hℓ0 s, rfl⟩
  -- By Theorem 1.1, NO vertex `C i` is Type A!
  have hno_A : ∀ i : Fin ℓ, ∀ x ∈ D.activeSet (C i) (C (cycNext hℓ0 i)), x ∈ Set.range C := by
    intro i x hx
    by_contra hxout
    exact D.universal_mobile_cycle_obstruction hD hℓ hC ⟨⟨i, x, hx, hxout⟩, ⟨s, hs_B⟩⟩
  -- Chordlessness forces every forward vertex to have `O(C i) = {C (prev i), C (next i)}`
  -- and every backward vertex to have `I(C i) = {C (prev i), C (next i)}`.
  have hfwd_out : ∀ i : Fin ℓ, D.adj (C i) (C (cycNext hℓ0 i)) →
      ∀ y, D.adj (C i) y → y = C (cycPrev hℓ0 i) ∨ y = C (cycNext hℓ0 i) := by
    intro i hfi y hy
    have hy_act : y ∈ D.activeSet (C i) (C (cycNext hℓ0 i)) := by
      simp only [activeSet, hfi, ↓reduceIte]
      exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hy⟩
    obtain ⟨q, rfl⟩ := hno_A i y hy_act
    rcases hchord i q (Or.inl hy) with hq | hq
    · exact Or.inr (congrArg C hq)
    · exact Or.inl (congrArg C (by rw [hq, cycPrev_cycNext]))
  have hbwd_in : ∀ i : Fin ℓ, D.adj (C (cycNext hℓ0 i)) (C i) →
      ∀ x, D.adj x (C i) → x = C (cycPrev hℓ0 i) ∨ x = C (cycNext hℓ0 i) := by
    intro i hbi x hx
    have hnot : ¬ D.adj (C i) (C (cycNext hℓ0 i)) := fun h => hD.1 _ _ hbi h
    have hx_act : x ∈ D.activeSet (C i) (C (cycNext hℓ0 i)) := by
      simp only [activeSet, hnot, ↓reduceIte]
      exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨q, rfl⟩ := hno_A i x hx_act
    rcases hchord i q (Or.inr hx) with hq | hq
    · exact Or.inr (congrArg C hq)
    · exact Or.inl (congrArg C (by rw [hq, cycPrev_cycNext]))
  -- Also every forward vertex actually sends arcs to BOTH `C (prev i)` and `C (next i)`.
  have hfwd_both : ∀ i : Fin ℓ, D.adj (C i) (C (cycNext hℓ0 i)) →
      D.adj (C i) (C (cycPrev hℓ0 i)) := by
    intro i hfi
    have hdeg : D.outDeg (C i) = 2 := by
      rcases hC.2 i with ⟨_, hd⟩ | ⟨hb, _⟩
      · exact hd
      · exact False.elim (hD.1 _ _ hfi hb)
    have hdeg' : (D.outNbrs (C i)).card = 2 := hdeg
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (D.outNbrs (C i)).card)
      (C (cycNext hℓ0 i))
    have hwi := (D.mem_outNbrsOn.mp hw).2
    rcases hfwd_out i hfi w hwi with rfl | rfl
    · exact hwi
    · exact False.elim (hne rfl)
  have hbwd_both : ∀ i : Fin ℓ, D.adj (C (cycNext hℓ0 i)) (C i) →
      D.adj (C (cycPrev hℓ0 i)) (C i) := by
    intro i hbi
    have hdeg : D.inDeg (C i) = 2 := by
      rcases hC.2 i with ⟨hf, _⟩ | ⟨_, hd⟩
      · exact False.elim (hD.1 _ _ hbi hf)
      · exact hd
    have hdeg' : (D.inNbrs (C i)).card = 2 := hdeg
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (D.inNbrs (C i)).card)
      (C (cycNext hℓ0 i))
    have hwi := (D.mem_inNbrsOn.mp hw).2
    rcases hbwd_in i hbi w hwi with rfl | rfl
    · exact hwi
    · exact False.elim (hne rfl)
  -- Partition `range C` into sources `A` and sinks `B` and contradict Lemma 1.2A!
  let A := (Finset.univ.filter (fun i : Fin ℓ => D.adj (C i) (C (cycNext hℓ0 i)))).image C
  let B := (Finset.univ.filter (fun i : Fin ℓ => D.adj (C (cycNext hℓ0 i)) (C i))).image C
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    rcases Finset.mem_image.mp hvA with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hvB with ⟨j, hj, hij⟩
    have := hC.1 hij
    subst this
    exact hD.1 _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hOA : ∀ a ∈ A, ∀ y, D.adj a y → y ∈ B := by
    intro a ha y hay
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hfi := (Finset.mem_filter.mp hi).2
    rcases hfwd_out i hfi y hay with rfl | rfl
    · refine Finset.mem_image.mpr ⟨cycPrev hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [cycNext_cycPrev]
      exact hfwd_both i hfi
    · refine Finset.mem_image.mpr ⟨cycNext hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hstep_dir (cycNext hℓ0 i)).resolve_left fun hf_nx =>
        hD.1 _ _ hfi (by simpa [cycPrev_cycNext] using hfwd_both (cycNext hℓ0 i) hf_nx)
  have hIB : ∀ b ∈ B, ∀ x, D.adj x b → x ∈ A := by
    intro b hb x hxb
    rcases Finset.mem_image.mp hb with ⟨i, hi, rfl⟩
    have hbi := (Finset.mem_filter.mp hi).2
    rcases hbwd_in i hbi x hxb with rfl | rfl
    · refine Finset.mem_image.mpr ⟨cycPrev hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [cycNext_cycPrev]
      exact hbwd_both i hbi
    · refine Finset.mem_image.mpr ⟨cycNext hℓ0 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      exact (hstep_dir (cycNext hℓ0 i)).resolve_right fun hb_nx =>
        hD.1 _ _ hbi (by simpa [cycPrev_cycNext] using hbwd_both (cycNext hℓ0 i) hb_nx)
  have hA_ind : D.IsIndep A := fun a ha y hy hay =>
    Finset.disjoint_left.mp hdisj hy (hOA a ha y hay)
  have hB_ind : D.IsIndep B := fun x hx b hb hxb =>
    Finset.disjoint_right.mp hdisj hx (hIB b hb x hxb)
  have hne : (A ∪ B).Nonempty := ⟨C s, Finset.mem_union_left B
    (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_next⟩, rfl⟩)⟩
  exact D.acyclic_cut_reducibility hD hne hdisj (D.isAcyclic_of_isIndep hA_ind)
    (D.isAcyclic_of_isIndep hB_ind)
    (fun a ha y hay => Or.inr (hOA a ha y hay))
    (fun b hb x hxb => Or.inl (hIB b hb x hxb))

/-- **Theorem 1.3 (`Neon #7`) — The `(2,2)`-Directed-Cactus Structure Theorem**:
In EVERY minimal 3-dichromatic oriented graph `D`, the induced subdigraph `D[V_{(2,2)}]`
contains zero non-directed cycles. -/
theorem two_two_directed_cactus [Fintype V] (D : Digraph V) (hD : D.IsMinimal3Dicritical) :
    ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      D.IsSimpleCycleOn D.V22 hℓ C → D.IsDirectedCycle hℓ C := by
  by_contra hnot
  push Not at hnot
  have hex' : ∃ ℓ, ∃ (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      D.IsSimpleCycleOn D.V22 hℓ C ∧ ¬ D.IsDirectedCycle hℓ C := by
    rcases hnot with ⟨ℓ, hℓ, C, hcyc, hnd⟩; exact ⟨ℓ, hℓ, C, hcyc, hnd⟩
  let ℓ := Nat.find hex'
  rcases Nat.find_spec hex' with ⟨hℓ, C, ⟨hC_inj, hC_V22, hC_adj⟩, hC_nd⟩
  let hℓ0 : 0 < ℓ := by omega
  have hmin : ∀ m < ℓ, ∀ (hm : 3 ≤ m) (C' : Fin m → V),
      D.IsSimpleCycleOn D.V22 hm C' → D.IsDirectedCycle hm C' := by
    intro m hmlt hm C' hC'
    by_contra hnd'
    exact Nat.find_min hex' hmlt ⟨hm, C', hC', hnd'⟩
  have hmob_V22 : ∀ {m : ℕ} (hm : 3 ≤ m) (C' : Fin m → V),
      D.IsSimpleCycleOn D.V22 hm C' → D.IsMobileCycle hm C' := by
    intro m hm C' ⟨hinj, hV22, hadj⟩
    refine ⟨hinj, fun i => ?_⟩
    have hdeg := (Finset.mem_filter.mp (hV22 i)).2
    rcases hadj i with h | h
    · exact Or.inl ⟨h, hdeg.1⟩
    · exact Or.inr ⟨h, hdeg.2⟩
  -- If `C` were chordless, Theorem 1.2 gives an immediate contradiction!
  by_cases hchord : D.IsChordlessCycle hℓ C
  · exact hC_nd (D.chordless_mobile_cycle_rigidity hD hℓ (hmob_V22 hℓ C ⟨hC_inj, hC_V22, hC_adj⟩) hchord)
  -- Otherwise `C` has a chord `C p → C q` (not adjacent along `C`).
  unfold IsChordlessCycle at hchord
  push Not at hchord
  rcases hchord with ⟨p0, q0, hadj_pq, hq_ne_next, hp_ne_next⟩
  -- Orient the chord as `x → y` (`C p → C q`).
  have hex_chord : ∃ p q : Fin ℓ, D.adj (C p) (C q) ∧
      q ≠ cycNext hℓ0 p ∧ p ≠ cycNext hℓ0 q := by
    rcases hadj_pq with h | h
    · exact ⟨p0, q0, h, hq_ne_next, hp_ne_next⟩
    · exact ⟨q0, p0, h, hp_ne_next, hq_ne_next⟩
  rcases hex_chord with ⟨p, q, hchord_adj, hq_ne_next, hp_ne_next⟩
  have hpq_ne : p ≠ q := fun h => D.loopless _ (h ▸ hchord_adj)
  -- Cyclically reindex `C` so that `C' 0 = C q` (`y`) and `C' (r + 1) = C p` (`x`).
  let rot : Fin ℓ → V := fun i => C ⟨(q.val + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩
  have hrot_inj : Function.Injective rot := by
    intro i j hij
    have hval := congrArg Fin.val (hC_inj hij)
    simp only at hval
    have h1 : (q.val + i.val) % ℓ = (q.val + j.val) % ℓ := hval
    apply Fin.ext
    have hq_lt := q.isLt
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    by_cases hqi : q.val + i.val < ℓ <;> by_cases hqj : q.val + j.val < ℓ
    · rw [Nat.mod_eq_of_lt hqi, Nat.mod_eq_of_lt hqj] at h1; omega
    · rw [Nat.mod_eq_of_lt hqi,
        show q.val + j.val = (q.val + j.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [Nat.mod_eq_of_lt hqj,
        show q.val + i.val = (q.val + i.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
    · rw [show q.val + i.val = (q.val + i.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show q.val + j.val = (q.val + j.val - ℓ) + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h1; omega
  have hrot_V22 : ∀ i, rot i ∈ D.V22 := fun i => hC_V22 _
  have hrot_adj : ∀ i, D.undirAdj (rot i) (rot (cycNext hℓ0 i)) := by
    intro i
    dsimp only [rot]
    have hnext : (⟨(q.val + (cycNext hℓ0 i).val) % ℓ, Nat.mod_lt _ hℓ0⟩ : Fin ℓ) =
        cycNext hℓ0 ⟨(q.val + i.val) % ℓ, Nat.mod_lt _ hℓ0⟩ := by
      apply Fin.ext
      simp only [cycNext]
      rw [Nat.add_mod q.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod _ 1, Nat.mod_mod,
        ← Nat.add_mod, add_assoc]
    rw [hnext]
    exact hC_adj _
  let d : ℕ := (p.val + ℓ - q.val) % ℓ
  have hd_lt : d < ℓ := Nat.mod_lt _ hℓ0
  have hd_eq : rot ⟨d, hd_lt⟩ = C p := by
    dsimp only [rot, d]
    congr 1; apply Fin.ext
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : q.val + (p.val + ℓ - q.val) = p.val + ℓ := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have h01 : d = 0 ∨ d = 1 := by omega
    rcases h01 with h0 | h1
    · have : C p = C q := by
        rw [← hd_eq]; dsimp only [rot]; congr 1
        exact Fin.ext (by simp [h0, Nat.mod_eq_of_lt q.isLt])
      exact hpq_ne (hC_inj this)
    · have : C p = C (cycNext hℓ0 q) := by
        rw [← hd_eq]; dsimp only [rot]; congr 1
        exact Fin.ext (by simp [h1, cycNext, ℓ])
      exact hp_ne_next (hC_inj this)
  have hd_le : d ≤ ℓ - 2 := by
    by_contra hgt
    have hdlast : d = ℓ - 1 := by omega
    have : C q = C (cycNext hℓ0 p) := by
      have hp_eq : C p = rot ⟨ℓ - 1, by omega⟩ := by
        rw [← hd_eq]; congr 1; exact Fin.ext hdlast
      have hq_rot : C q = rot ⟨0, hℓ0⟩ := by simp [rot, Nat.mod_eq_of_lt q.isLt]
      have hval : (q.val + (ℓ - 1)) % ℓ = p.val := congrArg Fin.val (hC_inj hp_eq.symm)
      have : (p.val + 1) % ℓ = q.val := by
        rw [← hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : q.val + (ℓ - 1) + 1 = q.val + ℓ := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
      exact congrArg C (Fin.ext this.symm)
    exact hq_ne_next (hC_inj this)
  -- `r := d - 1 ≥ 1`, `s := ℓ - d - 1 ≥ 1`, chord `rot d → rot 0`.
  have hchord_rot : D.adj (rot ⟨d, hd_lt⟩) (rot ⟨0, hℓ0⟩) := by
    rw [hd_eq]; simpa [rot, Nat.mod_eq_of_lt q.isLt] using hchord_adj
  -- Subcycle `C₁` on `rot 0, rot 1, ..., rot d` (length `d + 1`, `3 ≤ d + 1 < ℓ`).
  let C1 : Fin (d + 1) → V := fun i => rot ⟨i.val, by omega⟩
  have hC1_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ d + 1) C1 := by
    refine ⟨fun i j h => Fin.ext (by have := congrArg Fin.val (hrot_inj h); exact this),
      fun i => hrot_V22 _, fun i => ?_⟩
    by_cases hil : i.val + 1 < d + 1
    · have hnx : cycNext (by omega : 0 < d + 1) i = ⟨i.val + 1, hil⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt hil
      rw [hnx]; dsimp only [C1]
      have hnx' : (⟨i.val + 1, by omega⟩ : Fin ℓ) = cycNext hℓ0 ⟨i.val, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact (Nat.mod_eq_of_lt (by omega)).symm
      rw [hnx']; exact hrot_adj _
    · have hi_d : i = ⟨d, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hnx0 : cycNext (by omega : 0 < d + 1) i = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [cycNext, show i.val + 1 = d + 1 by omega]
      rw [hnx0]
      have hC1i : C1 i = rot ⟨d, hd_lt⟩ := by rw [hi_d]
      rw [hC1i]
      exact Or.inl hchord_rot
  have hC1_dir : D.IsDirectedCycle (by omega : 3 ≤ d + 1) C1 := hmin (d + 1) (by omega) _ C1 hC1_cyc
  have hC1_fwd : ∀ i : Fin d, D.adj (rot ⟨i.val, by omega⟩) (rot ⟨i.val + 1, by omega⟩) := by
    rcases hC1_dir with hfwd | hbwd
    · intro i
      have hstep := hfwd ⟨i.val, by omega⟩
      have hnx : cycNext (by omega : 0 < d + 1) ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at hstep; exact hstep
    · exfalso
      have hstep := hbwd ⟨d, by omega⟩
      have hnx : cycNext (by omega : 0 < d + 1) ⟨d, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [cycNext]
      rw [hnx] at hstep
      exact hD.1 _ _ hchord_rot hstep
  -- Subcycle `C₂` on `rot 0, rot (ℓ-1), ..., rot d` (length `ℓ - d + 1`, `3 ≤ ℓ - d + 1 < ℓ`).
  let m2 : ℕ := ℓ - d + 1
  let bIdx (j : ℕ) : Fin ℓ := ⟨(ℓ - j) % ℓ, Nat.mod_lt _ hℓ0⟩
  let C2 : Fin m2 → V := fun j => rot (bIdx j.val)
  have hbIdx0 : bIdx 0 = ⟨0, hℓ0⟩ := Fin.ext (by simp [bIdx])
  have hbIdx_pos : ∀ j, 1 ≤ j → j ≤ ℓ - d → (bIdx j).val = ℓ - j := by
    intro j hj1 hj2; simp only [bIdx]; exact Nat.mod_eq_of_lt (by omega)
  have hbIdx_last : bIdx (ℓ - d) = ⟨d, hd_lt⟩ := Fin.ext (by
    dsimp only; rw [hbIdx_pos _ (by omega) le_rfl]; omega)
  have hC2_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ m2) C2 := by
    refine ⟨?_, fun j => hrot_V22 _, fun j => ?_⟩
    · intro i j hij
      have heq := congrArg Fin.val (hrot_inj hij)
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (hi0.trans hj0.symm)
      · rw [hi0, hbIdx0, hbIdx_pos j.val (by omega) (by omega)] at heq
        simp only at heq; omega
      · rw [hj0, hbIdx0, hbIdx_pos i.val (by omega) (by omega)] at heq
        simp only at heq; omega
      · rw [hbIdx_pos i.val (by omega) (by omega), hbIdx_pos j.val (by omega) (by omega)] at heq
        exact Fin.ext (by omega)
    · by_cases hjl : j.val + 1 < m2
      · have hnx : (cycNext (by omega : 0 < m2) j).val = j.val + 1 := Nat.mod_eq_of_lt hjl
        dsimp only [C2]; rw [hnx]
        have hstep_b : cycNext hℓ0 (bIdx (j.val + 1)) = bIdx j.val := by
          apply Fin.ext
          simp only [cycNext]
          rw [hbIdx_pos (j.val + 1) (by omega) (by omega)]
          by_cases hj0 : j.val = 0
          · rw [hj0, hbIdx0]; simp [show ℓ - 1 + 1 = ℓ by omega]
          · rw [hbIdx_pos j.val (by omega) (by omega), show ℓ - (j.val + 1) + 1 = ℓ - j.val by omega,
              Nat.mod_eq_of_lt (by omega)]
        rw [← hstep_b]
        exact (hrot_adj (bIdx (j.val + 1))).symm
      · have hj_last : j.val = ℓ - d := by omega
        have hnx0 : (cycNext (by omega : 0 < m2) j).val = 0 := by
          simp [cycNext, show j.val + 1 = m2 by omega]
        dsimp only [C2]; rw [hj_last, hnx0, hbIdx_last, hbIdx0]
        exact Or.inl hchord_rot
  have hC2_dir : D.IsDirectedCycle (by omega : 3 ≤ m2) C2 := hmin m2 (by omega) _ C2 hC2_cyc
  have hC2_fwd : ∀ j : Fin (ℓ - d), D.adj (rot (bIdx j.val)) (rot (bIdx (j.val + 1))) := by
    rcases hC2_dir with hfwd | hbwd
    · intro j
      have hstep := hfwd ⟨j.val, by omega⟩
      have hnx : cycNext (by omega : 0 < m2) ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at hstep; exact hstep
    · exfalso
      have hstep := hbwd ⟨ℓ - d, by omega⟩
      have hnx : cycNext (by omega : 0 < m2) ⟨ℓ - d, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext; simp [cycNext, show ℓ - d + 1 = m2 by omega]
      rw [hnx] at hstep
      dsimp only [C2] at hstep
      rw [hbIdx_last, hbIdx0] at hstep
      exact hD.1 _ _ hchord_rot hstep
  -- Key claim: `rot 1` has NO out-neighbor in `range rot` other than `rot 2`!
  have hrot1_no_chord : ∀ z : Fin ℓ, D.adj (rot ⟨1, by omega⟩) (rot z) → z.val = 2 := by
    intro z hadj
    by_cases hz0 : z.val = 0
    · rw [(Fin.ext hz0 : z = ⟨0, hℓ0⟩)] at hadj
      exact False.elim (hD.1 _ _ (hC1_fwd ⟨0, by omega⟩) hadj)
    · by_cases hz1 : z.val = 1
      · rw [(Fin.ext hz1 : z = ⟨1, by omega⟩)] at hadj
        exact False.elim (D.loopless _ hadj)
      · by_cases hz2 : z.val = 2
        · exact hz2
        · by_cases hzd : z.val ≤ d
          · -- Short non-directed cycle `(rot 1, rot 2, ..., rot z)` of length `z.val` (`3 ≤ z ≤ d < ℓ`).
            exfalso
            let K : Fin z.val → V := fun i => rot ⟨i.val + 1, by omega⟩
            have hK_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ z.val) K := by
              refine ⟨fun i j h => Fin.ext (by
                  have heq : i.val + 1 = j.val + 1 := congrArg Fin.val (hrot_inj h); omega),
                fun i => hrot_V22 _, fun i => ?_⟩
              by_cases hil : i.val + 1 < z.val
              · have hnx : cycNext (by omega : 0 < z.val) i = ⟨i.val + 1, hil⟩ := by
                  apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt hil
                rw [hnx]; dsimp only [K]
                exact Or.inl (hC1_fwd ⟨i.val + 1, by omega⟩)
              · have hi_last : i = ⟨z.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                have hnx0 : cycNext (by omega : 0 < z.val) i = ⟨0, by omega⟩ := by
                  apply Fin.ext; simp [cycNext, show i.val + 1 = z.val by omega]
                rw [hnx0]
                have hKi : K i = rot z := by
                  rw [hi_last]; dsimp only [K]; congr 1; exact Fin.ext (by dsimp only; omega)
                rw [hKi]
                exact Or.inr hadj
            rcases hmin z.val (by omega) (by omega) K hK_cyc with hfwd | hbwd
            · have hlast := hfwd ⟨z.val - 1, by omega⟩
              have hnx : cycNext (by omega : 0 < z.val) ⟨z.val - 1, by omega⟩ = ⟨0, by omega⟩ := by
                apply Fin.ext; simp [cycNext, show z.val - 1 + 1 = z.val by omega]
              rw [hnx] at hlast; dsimp only [K] at hlast
              have hz_eq : (⟨z.val - 1 + 1, by omega⟩ : Fin ℓ) = z := Fin.ext (by dsimp only; omega)
              rw [hz_eq] at hlast
              exact hD.1 _ _ hadj hlast
            · have hfirst := hbwd ⟨0, by omega⟩
              have hnx : cycNext (by omega : 0 < z.val) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                apply Fin.ext; simp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
              rw [hnx] at hfirst; dsimp only [K] at hfirst
              exact hD.1 _ _ (hC1_fwd ⟨1, by omega⟩) hfirst
          · -- `d < z.val < ℓ`, so `z = bIdx j` with `j = ℓ - z.val` (`1 ≤ j ≤ ℓ - d - 1`).
            -- Short non-directed cycle `(rot 0, rot 1, b_j, b_{j-1}, ..., b_1)` of length `j + 2 < ℓ`!
            exfalso
            let jj : ℕ := ℓ - z.val
            have hjj1 : 1 ≤ jj := by omega
            have hjj_le : jj ≤ ℓ - d - 1 := by omega
            have hbj_eq : bIdx jj = z := Fin.ext (by rw [hbIdx_pos jj hjj1 (by omega)]; omega)
            let K : Fin (jj + 2) → V := fun i =>
              if i.val = 0 then rot ⟨0, hℓ0⟩
              else if i.val = 1 then rot ⟨1, by omega⟩
              else rot (bIdx (jj + 2 - i.val))
            have hK_cyc : D.IsSimpleCycleOn D.V22 (by omega : 3 ≤ jj + 2) K := by
              refine ⟨?_, ?_, ?_⟩
              · intro i1 i2 h12
                dsimp only [K] at h12
                by_cases h10 : i1.val = 0 <;> by_cases h20 : i2.val = 0
                · exact Fin.ext (h10.trans h20.symm)
                · by_cases h21 : i2.val = 1
                  · simp only [h10, h21, ↓reduceIte] at h12
                    have : (0 : ℕ) = 1 := congrArg Fin.val (hrot_inj h12); omega
                  · simp only [h10, h20, h21, ↓reduceIte] at h12
                    have hval : (0 : ℕ) = (bIdx (jj + 2 - i2.val)).val :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i2.val) (by omega) (by omega)] at hval; omega
                · by_cases h11 : i1.val = 1
                  · simp only [h20, h11, ↓reduceIte] at h12
                    have : (1 : ℕ) = 0 := congrArg Fin.val (hrot_inj h12); omega
                  · simp only [h10, h20, h11, ↓reduceIte] at h12
                    have hval : (bIdx (jj + 2 - i1.val)).val = 0 :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i1.val) (by omega) (by omega)] at hval; omega
                · by_cases h11 : i1.val = 1 <;> by_cases h21 : i2.val = 1
                  · exact Fin.ext (h11.trans h21.symm)
                  · simp only [h20, h11, h21, ↓reduceIte] at h12
                    have hval : (1 : ℕ) = (bIdx (jj + 2 - i2.val)).val :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i2.val) (by omega) (by omega)] at hval; omega
                  · simp only [h10, h11, h21, ↓reduceIte] at h12
                    have hval : (bIdx (jj + 2 - i1.val)).val = 1 :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i1.val) (by omega) (by omega)] at hval; omega
                  · simp only [h10, h20, h11, h21, ↓reduceIte] at h12
                    have hval : (bIdx (jj + 2 - i1.val)).val = (bIdx (jj + 2 - i2.val)).val :=
                      congrArg Fin.val (hrot_inj h12)
                    rw [hbIdx_pos (jj + 2 - i1.val) (by omega) (by omega),
                      hbIdx_pos (jj + 2 - i2.val) (by omega) (by omega)] at hval
                    exact Fin.ext (by omega)
              · intro i; dsimp only [K]; split_ifs <;> exact hrot_V22 _
              · intro i
                by_cases hi0 : i.val = 0
                · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨1, by omega⟩ := by
                    apply Fin.ext; simp only [cycNext, hi0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
                  rw [hnx]; simp only [K, hi0, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega]
                  exact Or.inl (hC1_fwd ⟨0, by omega⟩)
                · by_cases hi1 : i.val = 1
                  · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨2, by omega⟩ := by
                      apply Fin.ext; simp only [cycNext, hi1]; exact Nat.mod_eq_of_lt (by omega)
                    rw [hnx]; simp only [K, hi1, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
                      show (2 : ℕ) ≠ 1 by omega, show jj + 2 - 2 = jj by omega, hbj_eq]
                    exact Or.inl hadj
                  · by_cases hilast : i.val + 1 = jj + 2
                    · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨0, by omega⟩ := by
                        apply Fin.ext; simp only [cycNext, hilast, Nat.mod_self]
                      rw [hnx]; simp only [K, hi0, hi1, ↓reduceIte, show jj + 2 - i.val = 1 by omega]
                      have h01 := hC2_fwd ⟨0, by omega⟩
                      rw [hbIdx0] at h01
                      exact Or.inr h01
                    · have hnx : cycNext (by omega : 0 < jj + 2) i = ⟨i.val + 1, by omega⟩ := by
                        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
                      rw [hnx]; simp only [K, hi0, hi1, ↓reduceIte, show i.val + 1 ≠ 0 by omega,
                        show i.val + 1 ≠ 1 by omega]
                      have hstep := hC2_fwd ⟨jj + 2 - (i.val + 1), by omega⟩
                      have hidx : jj + 2 - (i.val + 1) + 1 = jj + 2 - i.val := by omega
                      rw [hidx] at hstep
                      exact Or.inr hstep
            rcases hmin (jj + 2) (by omega) (by omega) K hK_cyc with hfwd | hbwd
            · have hlast := hfwd ⟨jj + 1, by omega⟩
              have hnx : cycNext (by omega : 0 < jj + 2) ⟨jj + 1, by omega⟩ = ⟨0, by omega⟩ := by
                apply Fin.ext; simp only [cycNext, show jj + 1 + 1 = jj + 2 by omega, Nat.mod_self]
              rw [hnx] at hlast
              simp only [K, show jj + 1 ≠ 0 by omega, show jj + 1 ≠ 1 by omega,
                show jj + 2 - (jj + 1) = 1 by omega, ↓reduceIte] at hlast
              have h01 := hC2_fwd ⟨0, by omega⟩
              rw [hbIdx0] at h01
              exact hD.1 _ _ h01 hlast
            · have hfirst := hbwd ⟨0, by omega⟩
              have hnx : cycNext (by omega : 0 < jj + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
                apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
              rw [hnx] at hfirst
              simp only [K, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hfirst
              exact hD.1 _ _ (hC1_fwd ⟨0, by omega⟩) hfirst
  -- Finally, on the mobile cycle `rot`: `rot 0` is Type B and `rot 1` is Type A!
  have hrot_mob : D.IsMobileCycle hℓ rot := hmob_V22 hℓ rot ⟨hrot_inj, hrot_V22, hrot_adj⟩
  have hrot0_B : D.IsTypeB rot ⟨0, hℓ0⟩ := by
    have hdeg := (Finset.mem_filter.mp (hrot_V22 ⟨0, hℓ0⟩)).2.1
    have hdeg' : (D.outNbrs (rot ⟨0, hℓ0⟩)).card = 2 := hdeg
    have h01 : D.adj (rot ⟨0, hℓ0⟩) (rot ⟨1, by omega⟩) := hC1_fwd ⟨0, by omega⟩
    have h0b1 : D.adj (rot ⟨0, hℓ0⟩) (rot ⟨ℓ - 1, by omega⟩) := by
      have h := hC2_fwd ⟨0, by omega⟩
      rw [hbIdx0] at h
      have hb1 : bIdx 1 = ⟨ℓ - 1, by omega⟩ := Fin.ext (hbIdx_pos 1 le_rfl (by omega))
      rwa [hb1] at h
    have hne : rot ⟨1, by omega⟩ ≠ rot ⟨ℓ - 1, by omega⟩ := by
      intro heq; have : (1 : ℕ) = ℓ - 1 := congrArg Fin.val (hrot_inj heq); omega
    refine Or.inl ⟨hdeg, fun x hx => ?_⟩
    have hsub : ({rot ⟨1, by omega⟩, rot ⟨ℓ - 1, by omega⟩} : Finset V) ⊆
        D.outNbrs (rot ⟨0, hℓ0⟩) := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, h01⟩
      · rw [Finset.mem_singleton.mp hu]; exact D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, h0b1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hdeg'])
    rw [← heq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · rw [Finset.mem_singleton.mp hx]; exact ⟨⟨ℓ - 1, by omega⟩, rfl⟩
  have hrot1_A : D.IsTypeA hℓ rot ⟨1, by omega⟩ := by
    have h12 : D.adj (rot ⟨1, by omega⟩) (rot ⟨2, by omega⟩) := hC1_fwd ⟨1, by omega⟩
    have hnx : cycNext hℓ0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
    have hact : D.activeSet (rot ⟨1, by omega⟩) (rot (cycNext hℓ0 ⟨1, by omega⟩)) =
        D.outNbrs (rot ⟨1, by omega⟩) := by
      rw [hnx]; simp [activeSet, h12]
    rw [IsTypeA, hact]
    have hdeg := (Finset.mem_filter.mp (hrot_V22 ⟨1, by omega⟩)).2.1
    have hdeg' : (D.outNbrs (rot ⟨1, by omega⟩)).card = 2 := hdeg
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne
      (by omega : 1 < (D.outNbrs (rot ⟨1, by omega⟩)).card) (rot ⟨2, by omega⟩)
    refine ⟨w, hw, ?_⟩
    rintro ⟨z, rfl⟩
    have hz2 := hrot1_no_chord z (D.mem_outNbrsOn.mp hw).2
    exact hne (congrArg rot (Fin.ext hz2))
  exact D.universal_mobile_cycle_obstruction hD hℓ hrot_mob ⟨⟨⟨1, by omega⟩, hrot1_A⟩, ⟨⟨0, hℓ0⟩, hrot0_B⟩⟩

/-- **Cactus Minimum-Degree Lemma (10-line theta-graph proof)**:
Every nonempty oriented graph on `K : Finset V` containing zero non-directed cycles has a
vertex of internal undirected degree `≤ 2`. -/
lemma exists_deg_le_two_of_no_nondirected_cycle {D : Digraph V} (hD : D.IsOriented)
    {K : Finset V} (hK : K.Nonempty)
    (hno : ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → V),
      D.IsSimpleCycleOn K hℓ C → D.IsDirectedCycle hℓ C) :
    ∃ u ∈ K, D.totDegOn K u ≤ 2 := by
  by_contra hall
  push Not at hall
  -- Choose a longest simple undirected path `P` in `K`.
  have hex_len : ∃ n, ∀ L : List V, D.IsUndirPath K L → L.length ≤ n := by
    refine ⟨K.card, fun L ⟨hnodup, hLK, _⟩ => ?_⟩
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card (fun x hx => hLK x (List.mem_toFinset.mp hx))
  have hex_path : ∃ L : List V, D.IsUndirPath K L ∧ L ≠ [] := by
    rcases hK with ⟨u, hu⟩
    exact ⟨[u], ⟨List.nodup_singleton u, by simp [hu], fun i hi => by simp at hi⟩,
      List.cons_ne_nil _ _⟩
  -- Pick maximum path length `N` via `Nat.find` on upper bounds.
  let N := Nat.find hex_len
  have hN_ub : ∀ L : List V, D.IsUndirPath K L → L.length ≤ N := Nat.find_spec hex_len
  have hN_pos : 1 ≤ N := by
    rcases hex_path with ⟨L, hLp, hLne⟩
    exact (List.length_pos_of_ne_nil hLne).trans_le (hN_ub L hLp)
  have hN_att : ∃ L : List V, D.IsUndirPath K L ∧ L.length = N := by
    by_contra hnone
    push Not at hnone
    exact Nat.find_min hex_len (show N - 1 < N by omega) fun L hLp => by
      have := hN_ub L hLp; have := hnone L hLp; omega
  rcases hN_att with ⟨P, ⟨hP_nodup, hPK, hPadj⟩, hPlen⟩
  let m : ℕ := N - 1
  have hm_lt : m < P.length := by omega
  let vm : V := P[m]'hm_lt
  have hvm_K : vm ∈ K := hPK vm (List.getElem_mem hm_lt)
  -- Every neighbor `w ∈ K` of `vm` must lie in `P` (otherwise `P ++ [w]` is a longer path!).
  have hnbr_in_P : ∀ w ∈ D.undirNbrsOn K vm, ∃ i : Fin N, P[i.val]'(by omega) = w := by
    intro w hw
    have hwK : w ∈ K := (D.mem_undirNbrsOn.mp hw).1
    have hwadj : D.undirAdj vm w := (D.mem_undirNbrsOn.mp hw).2
    have hwP : w ∈ P := by
      by_contra hwNotP
      let P' := P ++ [w]
      have hP'_path : D.IsUndirPath K P' := by
        refine ⟨by rw [List.nodup_append]; exact ⟨hP_nodup, List.nodup_singleton w,
          fun a ha b hb hab => by rw [List.mem_singleton.mp hb] at hab; exact hwNotP (hab ▸ ha)⟩,
          fun x hx => by
            rcases List.mem_append.mp hx with h | h
            · exact hPK x h
            · rw [List.mem_singleton.mp h]; exact hwK,
          fun i hi => ?_⟩
        simp only [P', List.length_append, List.length_singleton] at hi
        by_cases hilt : i + 1 < P.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
          exact hPadj i hilt
        · have hi_eq : i = m := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [show i + 1 - P.length = 0 by omega, List.getElem_singleton]
          simpa [hi_eq, vm] using hwadj
      have hle := hN_ub P' hP'_path
      simp only [P', List.length_append, List.length_singleton, hPlen] at hle
      omega
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hwP
    exact ⟨⟨i, by omega⟩, heq⟩
  -- Map `undirNbrsOn K vm` injectively into `{0, ..., m - 1}`; since degree ≥ 3, pick `i < j < m - 1`.
  let idxSet : Finset (Fin N) := Finset.univ.filter (fun i => P[i.val]'(by omega) ∈ D.undirNbrsOn K vm)
  have hidx_card : 3 ≤ idxSet.card := by
    have himg : idxSet.image (fun i : Fin N => P[i.val]'(by omega)) = D.undirNbrsOn K vm := by
      ext w
      simp only [Finset.mem_image, idxSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw; obtain ⟨i, hi⟩ := hnbr_in_P w hw; exact ⟨i, hi.symm ▸ hw, hi⟩
    have hle : (D.undirNbrsOn K vm).card ≤ idxSet.card := by
      rw [← himg]; exact Finset.card_image_le
    have h3 : 3 ≤ D.totDegOn K vm := by have := hall vm hvm_K; omega
    exact h3.trans hle
  have hm_ge3 : 3 ≤ m := by
    have hsub : idxSet ⊆ Finset.univ.erase ⟨m, by omega⟩ := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨fun heq => ?_, Finset.mem_univ i⟩
      have hmem := (Finset.mem_filter.mp hi).2
      have hEqP : P[i.val]'(by omega) = vm := by simp [heq, vm]
      rw [hEqP] at hmem
      exact D.undirAdj_irrefl vm (D.mem_undirNbrsOn.mp hmem).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hcard_er : 2 ≤ (idxSet.erase ⟨m - 1, by omega⟩).card := by
    have := Finset.card_erase_le (s := idxSet) (a := ⟨m - 1, by omega⟩)
    have hge := Finset.pred_card_le_card_erase (s := idxSet) (a := ⟨m - 1, by omega⟩)
    omega
  obtain ⟨i1, hi1, j1, hj1, hij1⟩ := Finset.one_lt_card.mp (by omega : 1 < (idxSet.erase ⟨m - 1, by omega⟩).card)
  have hi_ne_m : i1.val ≠ m := by
    intro h; have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2
    exact D.undirAdj_irrefl vm (by simpa [h, vm] using (D.mem_undirNbrsOn.mp hmem).2)
  have hj_ne_m : j1.val ≠ m := by
    intro h; have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2
    exact D.undirAdj_irrefl vm (by simpa [h, vm] using (D.mem_undirNbrsOn.mp hmem).2)
  have hi_ne_m1 : i1.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hi1).1 (Fin.ext h)
  have hj_ne_m1 : j1.val ≠ m - 1 := fun h => (Finset.mem_erase.mp hj1).1 (Fin.ext h)
  let i : ℕ := min i1.val j1.val
  let j : ℕ := max i1.val j1.val
  have hij_lt : i < j := by
    have : i1.val ≠ j1.val := fun h => hij1 (Fin.ext h)
    dsimp only [i, j]; omega
  have hj_lt_m1 : j < m - 1 := by
    have := i1.isLt; have := j1.isLt; dsimp only [j]; omega
  have hi_adj : D.undirAdj vm (P[i]'(by omega)) := by
    dsimp only [i]
    rcases min_cases i1.val j1.val with ⟨h, _⟩ | ⟨h, _⟩
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2).2
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2).2
  have hj_adj : D.undirAdj vm (P[j]'(by omega)) := by
    dsimp only [j]
    rcases max_cases i1.val j1.val with ⟨h, _⟩ | ⟨h, _⟩
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi1).2).2).2
    · simp only [h]; exact (D.mem_undirNbrsOn.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hj1).2).2).2
  have hP_inj := List.nodup_iff_injective_getElem.mp hP_nodup
  have hP_get : ∀ {a b : ℕ} (ha : a < P.length) (hb : b < P.length),
      a = b → P[a]'ha = P[b]'hb := fun _ _ h => by subst h; rfl
  -- Build the three theta cycles `C₁`, `C₂`, `C₃`.
  -- `C₃`: `[P[i], ..., P[m]]` (length `m - i + 1 ≥ 4`).
  let C3 : Fin (m - i + 1) → V := fun t => P[i + t.val]'(by omega)
  have hC3_dir : D.IsDirectedCycle (by omega : 3 ≤ m - i + 1) C3 := by
    refine hno (m - i + 1) (by omega) C3 ⟨?_, fun t => hPK _ (List.getElem_mem _), fun t => ?_⟩
    · intro a b hab
      have heq : i + a.val = i + b.val :=
        congrArg Fin.val (@hP_inj ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ hab)
      exact Fin.ext (by omega)
    · by_cases htl : t.val + 1 < m - i + 1
      · have hnx : (cycNext (by omega : 0 < m - i + 1) t).val = t.val + 1 := Nat.mod_eq_of_lt htl
        dsimp only [C3]
        rw [hP_get (by omega) (by omega) (show i + (cycNext _ t).val = (i + t.val) + 1 by omega)]
        exact hPadj (i + t.val) (by omega)
      · have ht_eq : i + t.val = m := by omega
        have hnx0 : (cycNext (by omega : 0 < m - i + 1) t).val = 0 := by
          simp [cycNext, show t.val + 1 = m - i + 1 by omega]
        dsimp only [C3]
        rw [hP_get (by omega) hm_lt ht_eq,
          hP_get (by omega) (by omega) (show i + (cycNext _ t).val = i by omega)]
        exact hi_adj
  -- `C₂`: `[P[j], ..., P[m]]` (length `m - j + 1 ≥ 3`).
  let C2 : Fin (m - j + 1) → V := fun t => P[j + t.val]'(by omega)
  have hC2_dir : D.IsDirectedCycle (by omega : 3 ≤ m - j + 1) C2 := by
    refine hno (m - j + 1) (by omega) C2 ⟨?_, fun t => hPK _ (List.getElem_mem _), fun t => ?_⟩
    · intro a b hab
      have heq : j + a.val = j + b.val :=
        congrArg Fin.val (@hP_inj ⟨j + a.val, by omega⟩ ⟨j + b.val, by omega⟩ hab)
      exact Fin.ext (by omega)
    · by_cases htl : t.val + 1 < m - j + 1
      · have hnx : (cycNext (by omega : 0 < m - j + 1) t).val = t.val + 1 := Nat.mod_eq_of_lt htl
        dsimp only [C2]
        rw [hP_get (by omega) (by omega) (show j + (cycNext _ t).val = (j + t.val) + 1 by omega)]
        exact hPadj (j + t.val) (by omega)
      · have ht_eq : j + t.val = m := by omega
        have hnx0 : (cycNext (by omega : 0 < m - j + 1) t).val = 0 := by
          simp [cycNext, show t.val + 1 = m - j + 1 by omega]
        dsimp only [C2]
        rw [hP_get (by omega) hm_lt ht_eq,
          hP_get (by omega) (by omega) (show j + (cycNext _ t).val = j by omega)]
        exact hj_adj
  -- `C₁`: `[P[i], ..., P[j], P[m]]` (length `j - i + 2 ≥ 3`).
  let C1 : Fin (j - i + 2) → V := fun t =>
    if t.val ≤ j - i then P[i + t.val]'(by omega) else vm
  have hC1_dir : D.IsDirectedCycle (by omega : 3 ≤ j - i + 2) C1 := by
    refine hno (j - i + 2) (by omega) C1 ⟨?_, ?_, ?_⟩
    · intro a b hab
      dsimp only [C1] at hab
      by_cases ha : a.val ≤ j - i <;> by_cases hb : b.val ≤ j - i
      · simp only [ha, hb, ↓reduceIte] at hab
        have heq : i + a.val = i + b.val :=
          congrArg Fin.val (@hP_inj ⟨i + a.val, by omega⟩ ⟨i + b.val, by omega⟩ hab)
        exact Fin.ext (by omega)
      · simp only [ha, hb, ↓reduceIte] at hab
        have heq : i + a.val = m :=
          congrArg Fin.val (@hP_inj ⟨i + a.val, by omega⟩ ⟨m, hm_lt⟩ hab)
        omega
      · simp only [ha, hb, ↓reduceIte] at hab
        have heq : m = i + b.val :=
          congrArg Fin.val (@hP_inj ⟨m, hm_lt⟩ ⟨i + b.val, by omega⟩ hab)
        omega
      · exact Fin.ext (by omega)
    · intro t; dsimp only [C1]; split_ifs
      · exact hPK _ (List.getElem_mem _)
      · exact hvm_K
    · intro t
      by_cases htl : t.val < j - i
      · have hnx : cycNext (by omega : 0 < j - i + 2) t = ⟨t.val + 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx]
        simp only [C1, show t.val ≤ j - i by omega, show t.val + 1 ≤ j - i by omega, ↓reduceIte]
        rw [hP_get (by omega) (by omega) (show i + (t.val + 1) = (i + t.val) + 1 by omega)]
        exact hPadj (i + t.val) (by omega)
      · by_cases hteq : t.val = j - i
        · have hnx : cycNext (by omega : 0 < j - i + 2) t = ⟨j - i + 1, by omega⟩ := by
            apply Fin.ext; simp only [cycNext, hteq]; exact Nat.mod_eq_of_lt (by omega)
          rw [hnx]
          simp only [C1, show t.val ≤ j - i by omega, show ¬ (j - i + 1 ≤ j - i) by omega,
            ↓reduceIte]
          rw [hP_get (by omega) (by omega) (show i + t.val = j by omega)]
          exact hj_adj.symm
        · have hnx : cycNext (by omega : 0 < j - i + 2) t = ⟨0, by omega⟩ := by
            apply Fin.ext; simp only [cycNext, show t.val + 1 = j - i + 2 by omega, Nat.mod_self]
          rw [hnx]
          simp only [C1, show ¬ (t.val ≤ j - i) by omega, Nat.zero_le, ↓reduceIte, Nat.add_zero]
          exact hi_adj
  -- Compare orientations of `C₁`, `C₂`, `C₃`: `C₁` and `C₂` force opposite orientations on `(P[j], vm)`!
  rcases hC3_dir with h3f | h3b
  · have hi_fwd : D.adj (P[i]'(by omega)) (P[i + 1]'(by omega)) := by
      have h := h3f ⟨0, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h; simpa [C3] using h
    have hj_fwd : D.adj (P[j]'(by omega)) (P[j + 1]'(by omega)) := by
      have h := h3f ⟨j - i, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h
      simpa [C3, show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega] using h
    have h1_j_to_m : D.adj (P[j]'(by omega)) vm := by
      rcases hC1_dir with h1f | h1b
      · have h := h1f ⟨j - i, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        simpa [C1, show i + (j - i) = j by omega] using h
      · exfalso
        have h := h1b ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hi_fwd (by simpa [C1, show 1 ≤ j - i by omega] using h)
    have h2_m_to_j : D.adj vm (P[j]'(by omega)) := by
      rcases hC2_dir with h2f | h2b
      · have h := h2f ⟨m - j, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨m - j, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.mod_self]
        rw [hnx] at h
        simpa [C2, show j + (m - j) = m by omega, vm] using h
      · exfalso
        have h := h2b ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hj_fwd (by simpa [C2] using h)
    exact hD _ _ h1_j_to_m h2_m_to_j
  · have hi_bwd : D.adj (P[i + 1]'(by omega)) (P[i]'(by omega)) := by
      have h := h3b ⟨0, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h; simpa [C3] using h
    have hj_bwd : D.adj (P[j + 1]'(by omega)) (P[j]'(by omega)) := by
      have h := h3b ⟨j - i, by omega⟩
      have hnx : cycNext (by omega : 0 < m - i + 1) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
        apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
      rw [hnx] at h
      simpa [C3, show i + (j - i) = j by omega, show i + (j - i + 1) = j + 1 by omega] using h
    have h1_m_to_j : D.adj vm (P[j]'(by omega)) := by
      rcases hC1_dir with h1f | h1b
      · exfalso
        have h := h1f ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hi_bwd (by simpa [C1, show 1 ≤ j - i by omega] using h)
      · have h := h1b ⟨j - i, by omega⟩
        have hnx : cycNext (by omega : 0 < j - i + 2) ⟨j - i, by omega⟩ = ⟨j - i + 1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        simpa [C1, show i + (j - i) = j by omega] using h
    have h2_j_to_m : D.adj (P[j]'(by omega)) vm := by
      rcases hC2_dir with h2f | h2b
      · exfalso
        have h := h2f ⟨0, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hnx] at h
        exact hD _ _ hj_bwd (by simpa [C2] using h)
      · have h := h2b ⟨m - j, by omega⟩
        have hnx : cycNext (by omega : 0 < m - j + 1) ⟨m - j, by omega⟩ = ⟨0, by omega⟩ := by
          apply Fin.ext; simp only [cycNext, Nat.mod_self]
        rw [hnx] at h
        simpa [C2, show j + (m - j) = m by omega, vm] using h
    exact hD _ _ h1_m_to_j h2_j_to_m

/-- **Corollary 1.3a (`Neon #7`) — Unconditional `1`-Apex Degree-`≤ 4` Closure**:
Every finite oriented graph `D` having at most one vertex of undirected degree `≥ 5`
satisfies `vec_chi(D) ≤ 2` (with arbitrarily many directed triangles, planar or non-planar). -/
theorem one_apex_deg_le_four_dichromatic_le_two [Fintype V] (D : Digraph V)
    (hD : D.IsOriented) (hapex : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → D.totDeg v ≤ 4) :
    ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c := by
  by_contra hfail
  have hex : ∃ n, ∃ S : Finset V, S.card = n ∧ ¬ ∃ c : V → Fin 2, D.IsAcyclicColoringOn S 2 c :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, hfail⟩
  let n := Nat.find hex
  rcases Nat.find_spec hex with ⟨S, hScard, hno⟩
  have hmin : ∀ S' : Finset V, S' ⊂ S → ∃ c : V → Fin 2, D.IsAcyclicColoringOn S' 2 c := by
    intro S' hssub
    by_contra hnot
    exact Nat.find_min hex (by rw [← hScard]; exact Finset.card_lt_card hssub) ⟨S', rfl, hnot⟩
  -- Transfer to the induced digraph `G := D.induce (· ∈ S)` which is `IsMinimal3Dicritical`.
  let G : Digraph {v // v ∈ S} := D.induce (· ∈ S)
  have hlift_acyc : ∀ (T : Finset {v // v ∈ S}),
      G.IsAcyclic T ↔ D.IsAcyclic (T.image Subtype.val) := by
    intro T
    constructor <;> intro hA
    · intro v hv
      obtain ⟨w, hwT, rfl⟩ : ∃ w ∈ T, w.1 = v := by
        obtain ⟨_, hstep⟩ := transGen_first_step hv
        rcases Finset.mem_image.mp hstep.1 with ⟨w, hwT, rfl⟩
        exact ⟨w, hwT, rfl⟩
      apply hA w
      have lift_tr : ∀ a b, Relation.TransGen (D.stepIn (T.image Subtype.val)) a b →
          ∀ (x y : {v // v ∈ S}), x.1 = a → y.1 = b → Relation.TransGen (G.stepIn T) x y := by
        intro a b h
        induction h with
        | single hab =>
          intro x y hx hy
          have hxT : x ∈ T := by
            rcases Finset.mem_image.mp hab.1 with ⟨x', hx', hxx'⟩
            rwa [Subtype.ext (hx.trans hxx'.symm)]
          have hyT : y ∈ T := by
            rcases Finset.mem_image.mp hab.2.1 with ⟨y', hy', hyy'⟩
            rwa [Subtype.ext (hy.trans hyy'.symm)]
          exact Relation.TransGen.single ⟨hxT, hyT, by simpa [G, induce, hx, hy] using hab.2.2⟩
        | @tail y z _ hyz ih =>
          intro x w' hx hw'
          rcases Finset.mem_image.mp hyz.1 with ⟨ym, hymT, hym_eq⟩
          have hzT : w' ∈ T := by
            rcases Finset.mem_image.mp hyz.2.1 with ⟨z', hz', hzz'⟩
            rwa [Subtype.ext (hw'.trans hzz'.symm)]
          exact Relation.TransGen.tail (ih x ym hx hym_eq)
            ⟨hymT, hzT, by simpa [G, induce, hym_eq, hw'] using hyz.2.2⟩
      exact lift_tr w.1 w.1 hv w w rfl rfl
    · intro x hx
      apply hA x.1
      have lift_tr : ∀ a b, Relation.TransGen (G.stepIn T) a b →
          Relation.TransGen (D.stepIn (T.image Subtype.val)) a.1 b.1 := by
        intro a b h
        induction h with
        | single hab =>
          exact Relation.TransGen.single ⟨Finset.mem_image_of_mem _ hab.1,
            Finset.mem_image_of_mem _ hab.2.1, hab.2.2⟩
        | tail _ hbc ih =>
          exact Relation.TransGen.tail ih ⟨Finset.mem_image_of_mem _ hbc.1,
            Finset.mem_image_of_mem _ hbc.2.1, hbc.2.2⟩
      exact lift_tr x x hx
  have hG_min3 : G.IsMinimal3Dicritical := by
    refine ⟨fun u v h1 h2 => hD u.1 v.1 h1 h2, ?_, ?_⟩
    · rintro ⟨c, hc⟩
      apply hno
      refine ⟨fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0, fun i => ?_⟩
      have hfilt : S.filter (fun v => (if hv : v ∈ S then c ⟨v, hv⟩ else 0) = i) =
          (Finset.univ.filter (fun u : {v // v ∈ S} => c u = i)).image Subtype.val := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, hcv⟩; simp only [hv, ↓reduceDIte] at hcv; exact ⟨⟨v, hv⟩, hcv, rfl⟩
        · rintro ⟨⟨v, hv⟩, hcv, rfl⟩; exact ⟨hv, by simp [hv, hcv]⟩
      rw [hfilt, ← hlift_acyc]
      exact hc i
    · intro u
      obtain ⟨c, hc⟩ := hmin (S.erase u.1) (Finset.erase_ssubset u.2)
      refine ⟨fun x => c x.1, fun i => ?_⟩
      rw [hlift_acyc]
      refine (hc i).mono ?_
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_filter.mp hx
      have hne : x.1 ≠ u.1 := fun h => by
        have hxu : x ≠ u := by simpa [Finset.mem_erase] using hx'.1
        exact hxu (Subtype.ext h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, x.2⟩, hx'.2⟩
  -- Degree in `G` is at most ambient degree in `D`.
  have hG_deg_le : ∀ u : {v // v ∈ S}, G.totDeg u ≤ D.totDeg u.1 := by
    intro u
    unfold totDeg totDegOn undirNbrsOn
    have hsub : (Finset.univ.filter (fun w : {v // v ∈ S} => G.undirAdj u w)).image Subtype.val ⊆
        Finset.univ.filter (fun w => D.undirAdj u.1 w) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    calc (Finset.univ.filter (fun w : {v // v ∈ S} => G.undirAdj u w)).card
        = ((Finset.univ.filter (fun w : {v // v ∈ S} => G.undirAdj u w)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (Finset.univ.filter (fun w => D.undirAdj u.1 w)).card := Finset.card_le_card hsub
  rcases hapex with ⟨v₀, hv₀_deg⟩
  let K : Finset {v // v ∈ S} := Finset.univ.filter (fun u => u.1 ≠ v₀)
  have hK_sub_V22 : K ⊆ G.V22 := by
    intro u hu
    have hne : u.1 ≠ v₀ := (Finset.mem_filter.mp hu).2
    have hge := G.isMinimal3Dicritical_deg_ge_two hG_min3 u
    have hle : G.totDeg u ≤ 4 := (hG_deg_le u).trans (hv₀_deg u.1 hne)
    have htot := G.totDegOn_eq_add_of_oriented hG_min3.1 Finset.univ u
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, by unfold totDeg outDeg inDeg at *; omega⟩
  have hK_ne : K.Nonempty := by
    have hS_ne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      exact hno ⟨fun _ => 0, fun _ => by simpa using D.isAcyclic_empty⟩
    rcases hS_ne with ⟨u0, hu0⟩
    have hge := G.isMinimal3Dicritical_deg_ge_two hG_min3 ⟨u0, hu0⟩
    have hcard_out : 2 ≤ (G.outNbrs ⟨u0, hu0⟩).card := hge.1
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne
      (by omega : 1 < (G.outNbrs ⟨u0, hu0⟩).card) ⟨u0, hu0⟩
    by_cases hw0 : w.1 = v₀
    · obtain ⟨w2, hw2, hne2⟩ := Finset.exists_mem_ne
        (by omega : 1 < (G.outNbrs ⟨u0, hu0⟩).card) w
      refine ⟨w2, Finset.mem_filter.mpr ⟨Finset.mem_univ w2, fun h => hne2 (Subtype.ext (h.trans hw0.symm))⟩⟩
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw0⟩⟩
  have hK_no_nd : ∀ (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (C : Fin ℓ → {v // v ∈ S}),
      G.IsSimpleCycleOn K hℓ C → G.IsDirectedCycle hℓ C :=
    fun ℓ hℓ C ⟨hinj, hmem, hadj⟩ =>
      G.two_two_directed_cactus hG_min3 ℓ hℓ C ⟨hinj, fun i => hK_sub_V22 (hmem i), hadj⟩
  obtain ⟨u, huK, hu_deg2⟩ := G.exists_deg_le_two_of_no_nondirected_cycle hG_min3.1 hK_ne hK_no_nd
  -- At most one vertex (`v₀`) lies outside `K`, so `G.totDeg u ≤ G.totDegOn K u + 1 ≤ 3 < 4`!
  have hcard_out : (Finset.univ \ K).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    have ha' : a.1 = v₀ := by
      have := (Finset.mem_sdiff.mp ha).2
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact this
    have hb' : b.1 = v₀ := by
      have := (Finset.mem_sdiff.mp hb).2
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact this
    exact Subtype.ext (ha'.trans hb'.symm)
  have hG_u_le3 : G.totDeg u ≤ 3 := by
    have hsplit : G.undirNbrs u ⊆ G.undirNbrsOn K u ∪ (Finset.univ \ K) := by
      intro w hw
      by_cases hwK : w ∈ K
      · exact Finset.mem_union_left _ (G.mem_undirNbrsOn.mpr ⟨hwK, (G.mem_undirNbrsOn.mp hw).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwK⟩)
    calc G.totDeg u = (G.undirNbrs u).card := rfl
      _ ≤ (G.undirNbrsOn K u ∪ (Finset.univ \ K)).card := Finset.card_le_card hsplit
      _ ≤ (G.undirNbrsOn K u).card + (Finset.univ \ K).card := Finset.card_union_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add hu_deg2 hcard_out
      _ = 3 := rfl
  have hge := G.isMinimal3Dicritical_deg_ge_two hG_min3 u
  have htot := G.totDegOn_eq_add_of_oriented hG_min3.1 Finset.univ u
  unfold totDeg at hG_u_le3
  unfold outDeg inDeg at hge
  omega


end DATG.Core.HoleRotation.Digraph

namespace DATG.Targets.NL

open DATG.Core.HoleRotation

/-- Re-export: Minimal 3-dichromatic oriented graph predicate. -/
abbrev IsMinimal3Dicritical {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  D.IsMinimal3Dicritical

/-- Re-export: Unconditional `1`-Apex Degree-`≤ 4` Dichromatic `vec_chi ≤ 2` Closure. -/
theorem one_apex_deg_le_four_dichromatic_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hOr : D.IsOriented)
    (hapex : ∃ v₀ : V, ∀ v : V, v ≠ v₀ → D.totDeg v ≤ 4) :
    ∃ c : V → Fin 2, D.IsAcyclicColoring 2 c :=
  D.one_apex_deg_le_four_dichromatic_le_two hOr hapex

/-- Target pillar readiness sentinel for `DATG.Targets.NL`. -/
theorem nl_skeleton_ready : True := trivial

end DATG.Targets.NL

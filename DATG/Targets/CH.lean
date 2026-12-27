/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.GaloisResidual
import DATG.Core.AdditiveStructure
import DATG.Core.CyclePacking
import Mathlib.Tactic

/-!
# DATG.Targets.CH — All-`q` Caccetta–Häggkvist Target Pillar

Target pillar for the all-`q` Caccetta–Häggkvist Conjecture (`CH(q)`), combining:

1. **Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning (`QFree(q)`):**
   Exact final-shell degree-loss cancellation `≥ d - |E(x_a)| - |E(x_b)|`
   on `DATG.Core.Coverage.Digraph` (`absorbing_tube_degree_loss`) and partial twin-cloning lift (`target_shell_cloning_lift`,
   `target_shell_cloning_threshold`) doubling the linear-in-`d` Freiman regime toward `d / 2`.
2. **All-`q` `QFree(q)` Galois-Residual & Seacrest Shell-Contraction Exports:**
   Direct `QFree(q)` instantiations from `DATG.Core.GaloisResidual` (`ch_galois_residual_endomorphism`,
   `ch_allQ_weighted_shell_contraction`).
3. **All-`q` Hamidoune Vertex-Transitive, Cayley, & `κ_1`-Connected `CH(q)` Exports:**
   Direct `CH(q)` instantiations from `DATG.Core.AdditiveStructure` (`ch_vertexTransitive_allQ`,
   `ch_cayley_allQ`, `ch_k_connected_allQ`).
4. **All-`q` Ai–Yi (Dec 2026) Quantitative Price-Variance & Conditional `κ = 1/2` `CH(q)` Exports:**
   Direct `CH(q)` instantiations from `DATG.Core.CyclePacking` (`ch_allQ_ai_yi_quantitative_bound`,
   `ch_allQ_of_kappa_half_price_inequality`).
-/

namespace DATG.Targets.CH

open Finset
open scoped BigOperators Classical

/-! ## Section 6: Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning (`Neon #2 Thm 1.1` & `Neon #10 Thm 1.1`) -/

section DirectedFreimanCloning

open DATG.Core.Coverage

/-- Directed walk of exact length `k` from `u` to `w` in `D`. -/
inductive Walk (D : Digraph V) : ℕ → V → V → Prop
  | nil (v : V) : Walk D 0 v v
  | cons {k : ℕ} {u v w : V} : D.adj u v → Walk D k v w → Walk D (k + 1) u w

/-- Directed walk of exact length `k` staying entirely inside `S : Finset V`. -/
inductive WalkIn (D : Digraph V) (S : Finset V) : ℕ → V → V → Prop
  | nil {v : V} : v ∈ S → WalkIn D S 0 v v
  | cons {k : ℕ} {u v w : V} : u ∈ S → D.adj u v → WalkIn D S k v w → WalkIn D S (k + 1) u w

/-- `QFree(q)`: no directed closed walk of length in `{1, ..., q}`. -/
def QFree (D : Digraph V) (q : ℕ) : Prop :=
  ∀ v : V, ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ Walk D k v v

/-- Acyclicity of the induced subdigraph `D[S]`: no positive-length closed walk inside `S`. -/
def IsAcyclicOn (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ k : ℕ, 1 ≤ k → ¬ WalkIn D S k v v

lemma walkIn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) {k : ℕ} {u w : V}
    (hw : WalkIn D S₁ k u w) : WalkIn D S₂ k u w := by
  induction hw with
  | nil hv => exact WalkIn.nil (h hv)
  | cons hu hadj _ ih => exact WalkIn.cons (h hu) hadj ih

lemma isAcyclicOn_subset {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hAc : IsAcyclicOn D S₂) : IsAcyclicOn D S₁ :=
  fun v hv k hk hw => hAc v (h hv) k hk (walkIn_mono h hw)

lemma walk_trans {D : Digraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : Walk D k₁ u v) (h2 : Walk D k₂ v w) : Walk D (k₁ + k₂) u w := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hadj _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hadj (ih h2)

/-- Every finite nonempty acyclic subset `S` contains a sink `y ∈ S` (`∀ z ∈ S, ¬ y → z`). -/
lemma exists_sink_of_acyclicOn {D : Digraph V} {S : Finset V}
    (hne : S.Nonempty) (hAc : IsAcyclicOn D S) :
    ∃ y ∈ S, ∀ z ∈ S, ¬ D.adj y z := by
  classical
  by_contra hno
  push Not at hno
  -- Every `v : ↥S` has an out-neighbor `f v : ↥S`.
  have hex : ∀ v : ↥S, ∃ w : ↥S, D.adj v.1 w.1 := by
    intro v
    obtain ⟨w, hwS, hadj⟩ := hno v.1 v.2
    exact ⟨⟨w, hwS⟩, hadj⟩
  choose f hf using hex
  obtain ⟨v0, hv0⟩ := hne
  let orbit : ℕ → ↥S := fun k => f^[k] ⟨v0, hv0⟩
  have horbit_walk : ∀ m k : ℕ, WalkIn D S m (orbit k).1 (orbit (k + m)).1 := by
    intro m
    induction m with
    | zero => intro k; exact WalkIn.nil (orbit k).2
    | succ m ih =>
      intro k
      have hstep : orbit (k + 1) = f (orbit k) := by
        dsimp only [orbit]; rw [Function.iterate_succ_apply']
      have hadj : D.adj (orbit k).1 (orbit (k + 1)).1 := by
        rw [hstep]; exact hf (orbit k)
      have hrest : WalkIn D S m (orbit (k + 1)).1 (orbit (k + (m + 1))).1 := by
        rw [show k + (m + 1) = (k + 1) + m by omega]
        exact ih (k + 1)
      exact WalkIn.cons (orbit k).2 hadj hrest
  have hcard : Fintype.card ↥S < Fintype.card (Fin (S.card + 1)) := by
    simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (S.card + 1) => orbit k.val) hcard
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact Or.inl h
    · exact False.elim (hij (Fin.ext h))
    · exact Or.inr h
  rcases hlt_or with hlt | hlt
  · have hw := horbit_walk (j.val - i.val) i.val
    rw [Nat.add_sub_cancel' (le_of_lt hlt), ← heq] at hw
    exact hAc (orbit i.val).1 (orbit i.val).2 (j.val - i.val) (by omega) hw
  · have hw := horbit_walk (i.val - j.val) j.val
    rw [Nat.add_sub_cancel' (le_of_lt hlt), heq] at hw
    exact hAc (orbit j.val).1 (orbit j.val).2 (i.val - j.val) (by omega) hw

section FiniteOps

variable [Fintype V] [DecidableEq V]

/-- Open out-neighborhood `O_D(x)`, reusing `DATG.Core.Coverage.Digraph.outN`. -/
noncomputable def outN (D : Digraph V) (x : V) : Finset V :=
  D.outN {x}

/-- Out-degree `d_D^+(x) = |O_D(x)|`. -/
noncomputable def outDeg (D : Digraph V) (x : V) : ℕ :=
  (outN D x).card

/-- Internal out-neighborhood `O_{D[U]}(x) = O_D(x) ∩ U`. -/
noncomputable def outNIn (D : Digraph V) (U : Finset V) (x : V) : Finset V :=
  outN D x ∩ U

/-- Internal out-degree `d_{D[U]}^+(x) = |O_D(x) ∩ U|`. -/
noncomputable def outDegIn (D : Digraph V) (U : Finset V) (x : V) : ℕ :=
  (outNIn D U x).card

/-- Open `k`-step reach ball `H_k^D(x) = {y | ∃ 1 ≤ m ≤ k, Walk m x y}`. -/
noncomputable def reachBall (D : Digraph V) (k : ℕ) (x : V) : Finset V :=
  by classical exact Finset.univ.filter fun y => ∃ m, 1 ≤ m ∧ m ≤ k ∧ Walk D m x y

/-- 2-step excess set `E(x, fx) = H_2(x) \ (O_x ∪ O_{fx})` relative to a sink `fx ∈ O_x`. -/
noncomputable def excessSet (D : Digraph V) (x fx : V) : Finset V :=
  reachBall D 2 x \ (outN D x ∪ outN D fx)

omit [DecidableEq V] in
lemma mem_outN {D : Digraph V} {x y : V} : y ∈ outN D x ↔ D.adj x y := by
  classical simp [outN, DATG.Core.Coverage.Digraph.mem_outN]

omit [DecidableEq V] in
lemma mem_reachBall {D : Digraph V} {k : ℕ} {x y : V} :
    y ∈ reachBall D k x ↔ ∃ m, 1 ≤ m ∧ m ≤ k ∧ Walk D m x y := by
  classical simp [reachBall]

omit [DecidableEq V] in
lemma outN_subset_reachBall_two (D : Digraph V) (x : V) :
    outN D x ⊆ reachBall D 2 x := by
  intro y hy
  rw [mem_reachBall]
  exact ⟨1, le_rfl, by decide, Walk.cons (mem_outN.mp hy) (Walk.nil y)⟩

omit [DecidableEq V] in
lemma outN_next_subset_reachBall_two {D : Digraph V} {x u : V} (hu : u ∈ outN D x) :
    outN D u ⊆ reachBall D 2 x := by
  intro z hz
  rw [mem_reachBall]
  exact ⟨2, by decide, le_rfl,
    Walk.cons (mem_outN.mp hu) (Walk.cons (mem_outN.mp hz) (Walk.nil z))⟩

lemma outN_subset_partition {D : Digraph V} {x fx u : V} (hu : u ∈ outN D x) :
    outN D u ⊆ outN D x ∪ outN D fx ∪ excessSet D x fx := by
  intro z hz
  have hz2 : z ∈ reachBall D 2 x := outN_next_subset_reachBall_two hu hz
  by_cases h1 : z ∈ outN D x ∪ outN D fx
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, h1⟩)

lemma card_reachBall_two_eq {D : Digraph V} {x fx : V}
    (hfx : fx ∈ outN D x) (hsink : ∀ z ∈ outN D x, ¬ D.adj fx z) :
    (reachBall D 2 x).card = (outN D x).card + (outN D fx).card + (excessSet D x fx).card := by
  have hsub : outN D x ∪ outN D fx ⊆ reachBall D 2 x :=
    Finset.union_subset (outN_subset_reachBall_two D x) (outN_next_subset_reachBall_two hfx)
  have hdisj : Disjoint (outN D x) (outN D fx) := by
    rw [Finset.disjoint_left]
    intro z hzx hzfx
    exact hsink z hzx (mem_outN.mp hzfx)
  have hunion : (outN D x ∪ outN D fx) ∪ excessSet D x fx = reachBall D 2 x :=
    Finset.union_sdiff_of_subset hsub
  have hdisj2 : Disjoint (outN D x ∪ outN D fx) (excessSet D x fx) := Finset.disjoint_sdiff
  rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj]

/-- **Absorbing-Tube Exact Cancellation Theorem (`Neon #2 Thm 1.1(1)`):**
    Along a minimal collision gap `r = b - a` of an acyclic-first-layer sink-chain orbit
    `x_0 → x_1 → ... → x_L → x_{L+1}` (`1 ≤ L ≤ q - 1`) in a `d`-out-regular `QFree(q)` digraph,
    the sink-chain tube `U = ⋃_{s=a}^b O(x_s)` satisfies:
    1. `2 ≤ r ∧ r ≤ L`;
    2. `x_a ∉ U`;
    3. `|U| = (r + 1) d - |O(x_a) ∩ O(x_b)| ≤ (r + 1) d - 1`;
    4. Every interior vertex `u ∈ O(x_s)` (`a ≤ s < b`) keeps internal outdegree
       `d_{D[U]}^+(u) ≥ d - |E(x_s, x_{s+1})|`;
    5. Every final-shell vertex `u ∈ O(x_b)` keeps internal outdegree
       `d_{D[U]}^+(u) ≥ d - |E(x_a, x_{a+1})| - |E(x_b, x_{b+1})|` (exact cancellation!). -/
theorem absorbing_tube_degree_loss {q d L a b : ℕ} (D : Digraph V)
    (hQ : QFree D q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, outDeg D v = d)
    (x : ℕ → V)
    (hAc : ∀ s ≤ L, IsAcyclicOn D (outN D (x s)))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ outN D (x s))
    (hsink : ∀ s ≤ L, ∀ z ∈ outN D (x s), ¬ D.adj (x (s + 1)) z)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (outN D (x a) ∩ outN D (x b)).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (outN D (x a') ∩ outN D (x b')).Nonempty → b - a ≤ b' - a') :
    let r := b - a
    let U := (Finset.Icc a b).biUnion fun s => outN D (x s)
    2 ≤ r ∧ r ≤ L ∧ x a ∉ U ∧
    U.card = (r + 1) * d - (outN D (x a) ∩ outN D (x b)).card ∧
    U.card ≤ (r + 1) * d - 1 ∧
    (∀ s, a ≤ s → s < b → ∀ u ∈ outN D (x s),
      d ≤ outDegIn D U u + (excessSet D (x s) (x (s + 1))).card) ∧
    (∀ u ∈ outN D (x b),
      d ≤ outDegIn D U u + (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card) := by
  intro r U
  -- 1. `2 ≤ r` because consecutive shells are disjoint (`x_{s+1}` is a sink of `O_{x_s}`).
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have heq : b = a + 1 := by omega
    subst heq
    obtain ⟨w, hw⟩ := hcoll
    rw [Finset.mem_inter] at hw
    exact hsink a (by omega) w hw.1 (mem_outN.mp hw.2)
  have hrL : r ≤ L := by omega
  -- 2. `x a ∉ U` by `QFree(q)`: every `u ∈ O(x_s)` (`a ≤ s ≤ b`) is reached from `x a` in `s - a + 1 ≤ q` steps.
  have hwalk_orbit : ∀ m : ℕ, ∀ s : ℕ, s + m ≤ L + 1 → Walk D m (x s) (x (s + m)) := by
    intro m
    induction m with
    | zero => intro s _; exact Walk.nil (x s)
    | succ m ih =>
      intro s hs
      have h1 : D.adj (x s) (x (s + 1)) := mem_outN.mp (hstep s (by omega))
      have h2 : Walk D m (x (s + 1)) (x (s + (m + 1))) := by
        rw [show s + (m + 1) = (s + 1) + m by omega]
        exact ih (s + 1) (by omega)
      exact Walk.cons h1 h2
  have hxa_not : x a ∉ U := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨s, hsIcc, hxs⟩
    rw [Finset.mem_Icc] at hsIcc
    have hw1 : Walk D (s - a) (x a) (x s) := by
      have := hwalk_orbit (s - a) a (by omega)
      rwa [Nat.add_sub_cancel' hsIcc.1] at this
    have hw2 : Walk D 1 (x s) (x a) := Walk.cons (mem_outN.mp hxs) (Walk.nil (x a))
    have hw := walk_trans hw1 hw2
    exact hQ (x a) (s - a + 1) (by omega) (by omega) hw
  -- 3. Exact cardinality of `U`: shells `a, ..., b-1` are pairwise disjoint, and `O(x_b)` meets them ONLY in `O(x_a) ∩ O(x_b)`.
  have hdisj_lt : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b → ¬ (s₁ = a ∧ s₂ = b) →
      Disjoint (outN D (x s₁)) (outN D (x s₂)) := by
    intro s₁ s₂ hs1 h12 hs2 hnot
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hge := hmin s₁ s₂ h12 (by omega) (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  let Uprev : Finset V := (Finset.Ico a b).biUnion fun s => outN D (x s)
  have hU_eq : U = Uprev ∪ outN D (x b) := by
    ext v
    simp only [U, Uprev, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨s, ⟨hsa, hsb⟩, hv⟩
      by_cases h : s = b
      · subst h; exact Or.inr hv
      · exact Or.inl ⟨s, ⟨hsa, by omega⟩, hv⟩
    · rintro (⟨s, ⟨hsa, hsb⟩, hv⟩ | hv)
      · exact ⟨s, ⟨hsa, by omega⟩, hv⟩
      · exact ⟨b, ⟨by omega, le_rfl⟩, hv⟩
  have hUprev_card : Uprev.card = r * d := by
    have hpw : Set.PairwiseDisjoint (Finset.Ico a b : Set ℕ) (fun s => outN D (x s)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt s₁ s₂ hs₁.1 hlt (by omega) (by omega)
      · exact (hdisj_lt s₂ s₁ hs₂.1 hgt (by omega) (by omega)).symm
    rw [Finset.card_biUnion hpw]
    have hconst : ∀ s ∈ Finset.Ico a b, (outN D (x s)).card = d := fun s _ => hreg (x s)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hinter_eq : Uprev ∩ outN D (x b) = outN D (x a) ∩ outN D (x b) := by
    ext v
    simp only [Uprev, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨s, ⟨hsa, hsb⟩, hvs⟩, hvb⟩
      by_cases h : s = a
      · subst h; exact ⟨hvs, hvb⟩
      · exfalso
        have hdisj := hdisj_lt s b hsa hsb le_rfl (fun hc => h hc.1)
        exact Finset.disjoint_left.mp hdisj hvs hvb
    · rintro ⟨hva, hvb⟩
      exact ⟨⟨a, ⟨le_rfl, hab⟩, hva⟩, hvb⟩
  have hU_card : U.card = (r + 1) * d - (outN D (x a) ∩ outN D (x b)).card := by
    have h1 := Finset.card_union_add_card_inter Uprev (outN D (x b))
    rw [← hU_eq, hinter_eq, hUprev_card, show (outN D (x b)).card = d from hreg (x b)] at h1
    have hadd : r * d + d = (r + 1) * d := by ring
    omega
  have hW_pos : 1 ≤ (outN D (x a) ∩ outN D (x b)).card := Finset.card_pos.mpr hcoll
  have hU_card_le : U.card ≤ (r + 1) * d - 1 := by omega
  -- 4. Interior shells (`a ≤ s < b`): `O(u) \ U ⊆ E(x_s, x_{s+1})`.
  have hint_deg : ∀ s, a ≤ s → s < b → ∀ u ∈ outN D (x s),
      d ≤ outDegIn D U u + (excessSet D (x s) (x (s + 1))).card := by
    intro s hsa hsb u hu
    have hsub : outN D u \ U ⊆ excessSet D (x s) (x (s + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_partition (fx := x (s + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzs | hzs1) | hze
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hsa, by omega⟩, hzs⟩)
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzs1⟩)
      · exact hze
    have hpart_card := Finset.card_sdiff_add_card_inter (outN D u) U
    have hle := Finset.card_le_card hsub
    have hdeg_u : (outN D u).card = d := hreg u
    change d ≤ (outN D u ∩ U).card + (excessSet D (x s) (x (s + 1))).card
    omega
  -- 5. Final shell (`O(x_b)`): EXACT SET-PARTITION CANCELLATION (`Neon #2 Thm 1.1(1)`)!
  have hfinal_deg : ∀ u ∈ outN D (x b),
      d ≤ outDegIn D U u + (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card := by
    let W := outN D (x a) ∩ outN D (x b)
    let Z := (outN D (x (b + 1)) ∪ excessSet D (x b) (x (b + 1))) \ U
    have hW_ac : IsAcyclicOn D W := isAcyclicOn_subset Finset.inter_subset_left (hAc a (by omega))
    obtain ⟨y, hyW, hysink⟩ := exists_sink_of_acyclicOn hcoll hW_ac
    have hya : y ∈ outN D (x a) := (Finset.mem_inter.mp hyW).1
    have hyb : y ∈ outN D (x b) := (Finset.mem_inter.mp hyW).2
    let Aset := outN D y ∩ outN D (x (b + 1)) ∩ U
    let Cin := outN D y ∩ excessSet D (x b) (x (b + 1)) ∩ U
    have hAC_disj : Disjoint Aset Cin := by
      rw [Finset.disjoint_left]
      intro z hzA hzC
      have h1 : z ∈ outN D (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzA).1).2
      have h2 : z ∈ excessSet D (x b) (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzC).1).2
      rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at h2
      exact h2.2 (Or.inr h1)
    -- Every `z ∈ O_y \ (Aset ∪ Cin)` lies in `E(x_a, x_{a+1})`!
    have hy_sub : outN D y \ (Aset ∪ Cin) ⊆ excessSet D (x a) (x (a + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hz
      have hpa := outN_subset_partition (fx := x (a + 1)) hya hz.1
      have hpb := outN_subset_partition (fx := x (b + 1)) hyb hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpa hpb
      by_cases hzb : z ∈ outN D (x b)
      · rcases hpa with (hza | hza1) | hzea
        · exfalso; exact hysink z (Finset.mem_inter.mpr ⟨hza, hzb⟩) (mem_outN.mp hz.1)
        · exfalso
          have hdisj := hdisj_lt (a + 1) b (by omega) (by omega) le_rfl (by omega)
          exact Finset.disjoint_left.mp hdisj hza1 hzb
        · exact hzea
      · have hnotU : z ∉ U := by
          intro hzU
          rcases hpb with (hzb' | hzb1) | hzeb
          · exact hzb hzb'
          · exact hz.2.1 (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzb1⟩, hzU⟩)
          · exact hz.2.2 (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hz.1, hzeb⟩, hzU⟩)
        rcases hpa with (hza | hza1) | hzea
        · exfalso; exact hnotU (Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hza⟩)
        · exfalso; exact hnotU (Finset.mem_biUnion.mpr ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hza1⟩)
        · exact hzea
    have hy_card : d ≤ Aset.card + Cin.card + (excessSet D (x a) (x (a + 1))).card := by
      have h1 : (outN D y).card ≤ (outN D y \ (Aset ∪ Cin)).card + (Aset ∪ Cin).card := by
        have := Finset.card_sdiff_add_card_inter (outN D y) (Aset ∪ Cin)
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := outN D y) (s₂ := Aset ∪ Cin))
        omega
      have h2 := Finset.card_le_card hy_sub
      have h3 := Finset.card_union_of_disjoint hAC_disj
      have hdy : (outN D y).card = d := hreg y
      omega
    -- Exact cancellation bounding `Z.card ≤ |E(x_a)| + |E(x_b)|`!
    have hZ_card : Z.card ≤ (excessSet D (x a) (x (a + 1))).card +
        (excessSet D (x b) (x (b + 1))).card := by
      have hOE_disj : Disjoint (outN D (x (b + 1))) (excessSet D (x b) (x (b + 1))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at hz2
        exact hz2.2 (Or.inr hz1)
      have hZ_split : Z = (outN D (x (b + 1)) \ U) ∪ (excessSet D (x b) (x (b + 1)) \ U) :=
        Finset.union_sdiff_distrib _ _ _
      have hZ_disj : Disjoint (outN D (x (b + 1)) \ U) (excessSet D (x b) (x (b + 1)) \ U) :=
        hOE_disj.mono Finset.sdiff_subset Finset.sdiff_subset
      have h1 := Finset.card_sdiff_add_card_inter (outN D (x (b + 1))) U
      have h2 := Finset.card_sdiff_add_card_inter (excessSet D (x b) (x (b + 1))) U
      have hA_le : Aset.card ≤ (outN D (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hC_le : Cin.card ≤ (excessSet D (x b) (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hdb1 : (outN D (x (b + 1))).card = d := hreg (x (b + 1))
      rw [hZ_split, Finset.card_union_of_disjoint hZ_disj]
      omega
    intro u hu
    have hu_sub : outN D u \ U ⊆ Z := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_partition (fx := x (b + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzb | hzb1) | hzeb
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hzb⟩)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzb1, hz.2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hzeb, hz.2⟩
    have hpart_card := Finset.card_sdiff_add_card_inter (outN D u) U
    have hle := Finset.card_le_card hu_sub
    have hdu : (outN D u).card = d := hreg u
    change d ≤ (outN D u ∩ U).card + (excessSet D (x a) (x (a + 1))).card +
      (excessSet D (x b) (x (b + 1))).card
    omega
  exact ⟨hr2, hrL, hxa_not, hU_card, hU_card_le, hint_deg, hfinal_deg⟩

/-! ### Target-Shell Cloning (`Neon #10 Thm 1.1`) -/

/-- Vertex type of the partial twin blow-up replacing each vertex in `S` by `c + 1` independent
    twins and each vertex outside `S` by a singleton. -/
abbrev CloneVert (V : Type*) [DecidableEq V] (S : Finset V) (c : ℕ) :=
  Σ v : V, Fin (if v ∈ S then c + 1 else 1)

/-- Partial twin blow-up `G^(c)` on `S`: complete joins `I_u ⇒ I_v` iff `u →_G v`, edgeless fibers. -/
def partialClone (G : Digraph V) (S : Finset V) (c : ℕ) :
    Digraph (CloneVert V S c) where
  adj x y := G.adj x.1 y.1
  loopless x := G.loopless x.1

lemma partialClone_card (S : Finset V) (c : ℕ) :
    Fintype.card (CloneVert V S c) = Fintype.card V + c * S.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h1 : ∀ v : V, (if v ∈ S then c + 1 else 1) = 1 + (if v ∈ S then c else 0) := by
    intro v; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : Finset.univ.filter (· ∈ S) = S := by ext v; simp
  rw [hfilt, mul_comm]

omit [Fintype V] in
lemma partialClone_qFree {G : Digraph V} {S : Finset V} {c q : ℕ} (hQ : QFree G q) :
    QFree (partialClone G S c) q := by
  have hproj : ∀ {k : ℕ} {x y : CloneVert V S c},
      Walk (partialClone G S c) k x y → Walk G k x.1 y.1 := by
    intro k x y hw
    induction hw with
    | nil v => exact Walk.nil v.1
    | cons hadj _ ih => exact Walk.cons hadj ih
  intro x k hk1 hkq hw
  exact hQ x.1 k hk1 hkq (hproj hw)

lemma partialClone_acyclic_first_layers {G : Digraph V} {S : Finset V} {c : ℕ}
    (hAc : ∀ v : V, IsAcyclicOn G (outN G v)) :
    ∀ x : CloneVert V S c,
      IsAcyclicOn (partialClone G S c) (outN (partialClone G S c) x) := by
  intro x
  have hmem : ∀ {y : CloneVert V S c}, y ∈ outN (partialClone G S c) x → y.1 ∈ outN G x.1 :=
    fun hy => mem_outN.mpr ((mem_outN (D := partialClone G S c)).mp hy)
  have hproj : ∀ {k : ℕ} {u w : CloneVert V S c},
      WalkIn (partialClone G S c) (outN (partialClone G S c) x) k u w →
      WalkIn G (outN G x.1) k u.1 w.1 := by
    intro k u w hw
    induction hw with
    | nil hv => exact WalkIn.nil (hmem hv)
    | cons hu hadj _ ih => exact WalkIn.cons (hmem hu) hadj ih
  intro y hy k hk hw
  exact hAc x.1 y.1 (hmem hy) k hk (hproj hw)

lemma partialClone_outDeg (G : Digraph V) (S : Finset V) (c : ℕ) (x : CloneVert V S c) :
    outDeg (partialClone G S c) x = outDeg G x.1 + c * (outN G x.1 ∩ S).card := by
  unfold outDeg
  have hcard : (outN (partialClone G S c) x).card =
      ∑ v ∈ outN G x.1, (if v ∈ S then c + 1 else 1) := by
    have heq : outN (partialClone G S c) x =
        (outN G x.1).sigma (fun v => (Finset.univ : Finset (Fin (if v ∈ S then c + 1 else 1)))) := by
      ext y
      simp only [mem_outN, Finset.mem_sigma, Finset.mem_univ, and_true]
      rfl
    rw [heq, Finset.card_sigma]
    simp
  rw [hcard]
  have h1 : ∀ v : V, (if v ∈ S then c + 1 else 1) = 1 + (if v ∈ S then c else 0) := by
    intro v; split_ifs <;> omega
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hfilt : (outN G x.1).filter (· ∈ S) = outN G x.1 ∩ S := by ext v; simp
  rw [hfilt, mul_comm]

/-- **Target-Shell Cloning Theorem (`Neon #10 Thm 1.1(1)`):**
    Cloning every vertex of `S = H_2(x_b) ∩ U` inside the absorbing tube `G = D[U]` into `c + 1`
    independent twins yields a `QFree(q)` acyclic-first-layer digraph `G^(c)` of exact order
    `|U| + c |S| ≤ (r + 1 + 2 c) d + c t - 1` lifting minimum outdegree from `d - 2 t` all the way
    to `min(d - t, (c + 1)(d - 2 t))`! -/
theorem target_shell_cloning_lift {q d t L a b c : ℕ} (D : Digraph V)
    (hQ : QFree D q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, outDeg D v = d)
    (x : ℕ → V)
    (hAc_all : ∀ v : V, IsAcyclicOn D (outN D v))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ outN D (x s))
    (hsink : ∀ s ≤ L, ∀ z ∈ outN D (x s), ¬ D.adj (x (s + 1)) z)
    (hexcess : ∀ s ≤ L, (excessSet D (x s) (x (s + 1))).card ≤ t)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (outN D (x a) ∩ outN D (x b)).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (outN D (x a') ∩ outN D (x b')).Nonempty → b - a ≤ b' - a') :
    let U : Finset V := (Finset.Icc a b).biUnion fun s => outN D (x s)
    let G : Digraph ↥U := D.induce U
    let S : Finset ↥U := Finset.univ.filter fun u : ↥U => u.1 ∈ reachBall D 2 (x b)
    let Gc : Digraph (CloneVert ↥U S c) := partialClone G S c
    QFree Gc q ∧
    (∀ v : CloneVert ↥U S c, IsAcyclicOn Gc (outN Gc v)) ∧
    Fintype.card (CloneVert ↥U S c) = U.card + c * S.card ∧
    Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 ∧
    (∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ outDeg Gc v) := by
  intro U G S Gc
  have htube := absorbing_tube_degree_loss D hQ hL hreg x (fun s _ => hAc_all (x s))
    hstep hsink hab hbL hcoll hmin
  rcases htube with ⟨hr2, hrL, hxa_not, hU_card, hU_card_le, hint_deg, hfinal_deg⟩
  -- 1. `G` is `QFree(q)` with acyclic first layers.
  have hG_qFree : QFree G q := by
    have hproj : ∀ {k : ℕ} {u w : ↥U}, Walk G k u w → Walk D k u.1 w.1 := by
      intro k u w hw
      induction hw with
      | nil v => exact Walk.nil v.1
      | cons hadj _ ih => exact Walk.cons hadj ih
    intro u k hk1 hkq hw
    exact hQ u.1 k hk1 hkq (hproj hw)
  have hG_ac : ∀ u : ↥U, IsAcyclicOn G (outN G u) := by
    intro u
    have hmem : ∀ {v : ↥U}, v ∈ outN G u → v.1 ∈ outN D u.1 :=
      fun hv => mem_outN.mpr ((mem_outN (D := G)).mp hv)
    have hproj : ∀ {k : ℕ} {v w : ↥U}, WalkIn G (outN G u) k v w →
        WalkIn D (outN D u.1) k v.1 w.1 := by
      intro k v w hw
      induction hw with
      | nil hv => exact WalkIn.nil (hmem hv)
      | cons hv hadj _ ih => exact WalkIn.cons (hmem hv) hadj ih
    intro v hv k hk hw
    exact hAc_all u.1 v.1 (hmem hv) k hk (hproj hw)
  -- 2. Relate `outDeg G u` to `outDegIn D U u.1`.
  have hG_outDeg : ∀ u : ↥U, outDeg G u = outDegIn D U u.1 := by
    intro u
    unfold outDeg outDegIn outNIn
    refine Finset.card_nbij Subtype.val ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, mem_outN] at hw ⊢
      exact ⟨hw, w.2⟩
    · intro w₁ _ w₂ _ h; exact Subtype.ext h
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_inter, mem_outN] at hw
      exact ⟨⟨w, hw.2⟩, by simp only [Finset.mem_coe, mem_outN]; exact hw.1, rfl⟩
  -- 3. Bound `S.card ≤ 2 * d + t`.
  have hS_le : S.card ≤ 2 * d + t := by
    have h1 : S.card ≤ (reachBall D 2 (x b)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
    have h2 := card_reachBall_two_eq (hstep b hbL) (hsink b hbL)
    have hdb : (outN D (x b)).card = d := hreg (x b)
    have hdb1 : (outN D (x (b + 1))).card = d := hreg (x (b + 1))
    have heb : (excessSet D (x b) (x (b + 1))).card ≤ t := hexcess b hbL
    omega
  -- 4. Cardinality of `Gc`.
  have hGc_card : Fintype.card (CloneVert ↥U S c) = U.card + c * S.card := by
    rw [partialClone_card, Fintype.card_coe]
  have hGc_card_le : Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 := by
    rw [hGc_card]
    have hmul : c * S.card ≤ c * (2 * d + t) := Nat.mul_le_mul_left c hS_le
    have hU_le : U.card ≤ (b - a + 1) * d - 1 := hU_card_le
    have hstep1 : U.card + c * S.card ≤ ((b - a + 1) * d - 1) + c * (2 * d + t) :=
      Nat.add_le_add hU_le hmul
    have hpos : 1 ≤ (b - a + 1) * d := by
      have hUpos : 1 ≤ ((Finset.Icc a b).biUnion fun s => outN D (x s)).card := by
        obtain ⟨w, hw⟩ := hcoll
        exact Finset.card_pos.mpr ⟨w, Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          (Finset.mem_inter.mp hw).1⟩⟩
      omega
    have heq : (b - a + 1) * d + c * (2 * d + t) = (b - a + 1 + 2 * c) * d + c * t := by ring
    omega
  -- 5. Minimum outdegree lift!
  have hGc_deg : ∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ outDeg Gc v := by
    intro v
    rw [partialClone_outDeg, hG_outDeg]
    have hvU : v.1.1 ∈ U := v.1.2
    rw [Finset.mem_biUnion] at hvU
    rcases hvU with ⟨s, hsIcc, hvs⟩
    rw [Finset.mem_Icc] at hsIcc
    by_cases hsb : s < b
    · -- Interior shell `O(x_s)`: outdegree `≥ d - t` already without cloning!
      have hdeg : d ≤ outDegIn D U v.1.1 + (excessSet D (x s) (x (s + 1))).card :=
        hint_deg s hsIcc.1 hsb v.1.1 hvs
      have hes : (excessSet D (x s) (x (s + 1))).card ≤ t := hexcess s (by omega)
      have h1 : d - t ≤ outDegIn D U v.1.1 := by omega
      exact (min_le_left _ _).trans (h1.trans (Nat.le_add_right _ _))
    · -- Final shell `O(x_b)`: EVERY out-neighbor of `v.1` in `G` lands inside `S = H_2(x_b) ∩ U`,
      -- multiplying its outdegree by `c + 1`!
      have heq : s = b := by omega
      subst s
      have hsubS : outN G v.1 ⊆ S := by
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        exact outN_next_subset_reachBall_two hvs (mem_outN.mpr ((mem_outN (D := G)).mp hw))
      have hinter : (outN G v.1 ∩ S).card = outDegIn D U v.1.1 := by
        rw [Finset.inter_eq_left.mpr hsubS]
        exact hG_outDeg v.1
      rw [hinter]
      have hdeg : d ≤ outDegIn D U v.1.1 +
          (excessSet D (x a) (x (a + 1))).card + (excessSet D (x b) (x (b + 1))).card :=
        hfinal_deg v.1.1 hvs
      have hea : (excessSet D (x a) (x (a + 1))).card ≤ t := hexcess a (by omega)
      have heb : (excessSet D (x b) (x (b + 1))).card ≤ t := hexcess b hbL
      have h1 : d - 2 * t ≤ outDegIn D U v.1.1 := by omega
      have hmul : (c + 1) * (d - 2 * t) ≤ outDegIn D U v.1.1 + c * outDegIn D U v.1.1 := by
        have : outDegIn D U v.1.1 + c * outDegIn D U v.1.1 = (c + 1) * outDegIn D U v.1.1 := by ring
        rw [this]
        exact Nat.mul_le_mul_left (c + 1) h1
      exact (min_le_right _ _).trans hmul
  exact ⟨partialClone_qFree hG_qFree, partialClone_acyclic_first_layers hG_ac,
    hGc_card, hGc_card_le, hGc_deg⟩

/-- **Target-Shell Cloning Threshold Corollary (`Neon #10 Thm 1.1(2)`):**
    Given any order constant `aq > 0` satisfying `|V(H)| ≥ aq * q * δ^+(H) + 1` on `QFree(q)`
    acyclic-first-layer digraphs (e.g. `aq = 1 - O(q^{-1/2})`), whenever `c : ℕ` satisfies
    `t ≤ (c / (2c + 1)) d` and `t ≤ ((aq q - ⌈q/2⌉ - 2c) / (aq q + c)) d`, no minimal collision
    gap `r ≤ ⌈q/2⌉ - 1` can occur — doubling the linear-in-`d` Freiman regime toward `d / 2`. -/
theorem target_shell_cloning_threshold {q d t c r n_Gc : ℕ} {aq : ℝ}
    (hd : 2 * t < d)
    (haq_pos : 0 < aq * (q : ℝ) + (c : ℝ))
    (ht1 : (t : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) * (d : ℝ))
    (ht2 : (t : ℝ) ≤ (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ))
    (hcard_le : n_Gc ≤ (r + 1 + 2 * c) * d + c * t - 1)
    (horder : aq * (q : ℝ) * (min (d - t) ((c + 1) * (d - 2 * t)) : ℕ) + 1 ≤ (n_Gc : ℝ)) :
    (q + 1) / 2 ≤ r := by
  have h2c1 : (0 : ℝ) < 2 * (c : ℝ) + 1 := by positivity
  -- From `ht1`: `(d - t) ≤ (c + 1) * (d - 2 * t)` in `ℕ`, so `min = d - t`!
  have hmin_eq : min (d - t) ((c + 1) * (d - 2 * t)) = d - t := by
    apply min_eq_left
    have hreal : ((d : ℝ) - (t : ℝ)) ≤ ((c : ℝ) + 1) * ((d : ℝ) - 2 * (t : ℝ)) := by
      have h1 : (t : ℝ) * (2 * (c : ℝ) + 1) ≤ (c : ℝ) * (d : ℝ) := by
        have := (le_div_iff₀ h2c1).mp (by
          calc (t : ℝ) / (d : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) := by
                have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
                rw [div_le_iff₀ hdpos]; exact ht1)
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        rw [div_mul_eq_mul_div, div_le_iff₀ hdpos] at this
        linarith
      linarith
    have hcast1 : (((d - t : ℕ) : ℝ)) = (d : ℝ) - (t : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have hcast2 : ((((c + 1) * (d - 2 * t) : ℕ) : ℝ)) = ((c : ℝ) + 1) * ((d : ℝ) - 2 * (t : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    exact_mod_cast (by linarith only [hreal, hcast1, hcast2] :
      ((d - t : ℕ) : ℝ) ≤ (((c + 1) * (d - 2 * t) : ℕ) : ℝ))
  rw [hmin_eq] at horder
  have hcast_dt : ((d - t : ℕ) : ℝ) = (d : ℝ) - (t : ℝ) := by rw [Nat.cast_sub (by omega)]
  rw [hcast_dt] at horder
  have hpos_rhs : 1 ≤ (r + 1 + 2 * c) * d + c * t := by
    have : 1 ≤ d := by omega
    nlinarith
  have hcard_real : (n_Gc : ℝ) ≤ (((r : ℝ) + 1 + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) - 1 := by
    have hle : (n_Gc : ℝ) ≤ (((r + 1 + 2 * c) * d + c * t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_sub hpos_rhs] at hle
    push_cast at hle
    linarith
  -- By contradiction, if `r + 1 ≤ (q + 1) / 2`, we beat `ht2` by `+2 > 0`!
  by_contra hlt
  push Not at hlt
  have hr1_le : (r : ℝ) + 1 ≤ (((q + 1) / 2 : ℕ) : ℝ) := by
    have : r + 1 ≤ (q + 1) / 2 := by omega
    exact_mod_cast this
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  have hbound : (((r : ℝ) + 1 + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) ≤
      (((((q + 1) / 2 : ℕ) : ℝ) + 2 * (c : ℝ)) * (d : ℝ) + (c : ℝ) * (t : ℝ)) := by
    nlinarith
  have hht2_mul : (t : ℝ) * (aq * (q : ℝ) + (c : ℝ)) ≤
      (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) * (d : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right ht2 (le_of_lt haq_pos)
    have hsimp : (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ) * (aq * (q : ℝ) + (c : ℝ)) =
        (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) * (d : ℝ) := by
      field_simp [ne_of_gt haq_pos]
    linarith only [hmul, hsimp]
  linarith only [horder, hcard_real, hbound, hht2_mul]

end FiniteOps


end DirectedFreimanCloning

/-! ## All-`q` `QFree(q)` Exports from `DATG.Core.GaloisResidual` -/

/-- Universal all-`q` (`q ≥ 2`) `Ext_q(G)` endomorphism `H ↦ (G \ H)^+` preserving `QFree(q)`. -/
theorem ch_galois_residual_endomorphism {V : Type*} [Fintype V] [DecidableEq V]
    {G H : DATG.Core.Coverage.Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hsub : DATG.Core.GaloisResidual.Subdigraph G H)
    (hH : DATG.Core.GaloisResidual.QFree H q) :
    DATG.Core.GaloisResidual.Subdigraph G (DATG.Core.GaloisResidual.galoisResidualExpand G H) ∧
      DATG.Core.GaloisResidual.QFree (DATG.Core.GaloisResidual.galoisResidualExpand G H) q :=
  DATG.Core.GaloisResidual.galoisResidual_expand_mem_extQ hq hsub hH

/-- Universal all-`q` (`q ≥ 2`) weighted Seacrest–DATG shell-contraction reduction for `QFree(q)`. -/
theorem ch_allQ_weighted_shell_contraction {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : DATG.Core.Coverage.Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hGq : DATG.Core.GaloisResidual.QFree G q)
    {w : V → ℕ} (hbad : DATG.Core.GaloisResidual.WeightedQCounterexample G q w) :
    ∃ (n : ℕ) (_ : 0 < n) (G' : DATG.Core.Coverage.Digraph (Fin n)) (w' : Fin n → ℕ),
      DATG.Core.GaloisResidual.QFree G' q ∧ (∀ v : Fin n, ∃ u : Fin n, G'.adj u v) ∧
      ∀ X : Finset (Fin n), X.Nonempty → X ≠ Finset.univ →
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G' q X \ DATG.Core.GaloisResidual.closedOut G' X, w' y <
          (q - 1) * DATG.Core.GaloisResidual.weightedExpansion G' w' X :=
  DATG.Core.GaloisResidual.allQ_weighted_shell_contraction hq hGq hbad

/-- Exact equivalence between `DATG.Targets.CH.QFree` and `DATG.Core.GaloisResidual.QFree`. -/
theorem qFree_iff_galoisResidual_qFree {V : Type*} (D : DATG.Core.Coverage.Digraph V) (q : ℕ) :
    QFree D q ↔ DATG.Core.GaloisResidual.QFree D q := by
  have hwalk_iff : ∀ (k : ℕ) (u v : V), Walk D k u v ↔ DATG.Core.GaloisResidual.ReachIn D k u v := by
    intro k
    induction k with
    | zero =>
      intro u v
      constructor
      · intro h; cases h; rfl
      · intro h; subst h; exact Walk.nil u
    | succ k ih =>
      intro u v
      constructor
      · intro h; cases h with | cons hadj hrest => exact ⟨_, hadj, (ih _ _).1 hrest⟩
      · rintro ⟨w, huw, hwv⟩; exact Walk.cons huw ((ih w v).2 hwv)
  constructor
  · intro hQ m hm1 hmq ⟨v, hcyc⟩
    exact hQ v m hm1 hmq ((hwalk_iff m v v).2 hcyc)
  · intro hQ v m hm1 hmq hcyc
    exact hQ m hm1 hmq ⟨v, (hwalk_iff m v v).1 hcyc⟩

/-! ## All-`q` Hamidoune Vertex-Transitive, Cayley, & `κ_1`-Connected `CH(q)` Exports -/

/-- **Hamidoune's Vertex-Transitive `CH(q)` Theorem (1981):**
Every finite nonempty vertex-transitive `QFree(q)` digraph (`q ≥ 2`, uniform out-degree `d ≥ 1`)
satisfies `q * d + 1 ≤ |V|`. -/
theorem ch_vertexTransitive_allQ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : DATG.Core.Coverage.Digraph V} {q d : ℕ}
    (hvt : DATG.Core.AdditiveStructure.IsVertexTransitive G) (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hreg : ∀ v : V, (G.outN {v}).card = d) (hQ : DATG.Core.GaloisResidual.QFree G q) :
    q * d + 1 ≤ Fintype.card V :=
  DATG.Core.AdditiveStructure.vertexTransitive_girth_outDeg_bound hvt hq hd hreg hQ

/-- **Hamidoune's Cayley `CH(q)` Theorem (Arbitrary Finite Groups — Non-Abelian Included!):**
Every finite Cayley `QFree(q)` digraph (`q ≥ 2`, `1 ∉ S`, `S.Nonempty`) on an arbitrary finite
group `Γ` satisfies `q * |S| + 1 ≤ |Γ|`. -/
theorem ch_cayley_allQ {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) {q : ℕ} (hq : 2 ≤ q) (h1 : (1 : Γ) ∉ S) (hSne : S.Nonempty)
    (hQ : DATG.Core.GaloisResidual.QFree (DATG.Core.AdditiveStructure.cayleyDigraph Γ S) q) :
    q * S.card + 1 ≤ Fintype.card Γ :=
  DATG.Core.AdditiveStructure.cayley_girth_outDeg_bound (Fintype.card Γ) rfl S hq h1 hSne hQ

/-- **Hamidoune's `κ_1`-Connected `CH(q)` Theorem:**
Every finite nonempty `QFree(q)` digraph (`q ≥ 2`, `d ≥ 1`) with `δ^+(G) ≥ d`, `δ^-(G) ≥ d`,
and `κ_1(G) ≥ d` satisfies `q * d + 1 ≤ |V|`. -/
theorem ch_k_connected_allQ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : DATG.Core.Coverage.Digraph V} {q d : ℕ}
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hQ : DATG.Core.GaloisResidual.QFree G q)
    (hout : ∀ v : V, d ≤ (G.outN {v}).card) (hin : ∀ v : V, d ≤ (G.inN {v}).card)
    (hkap : d ≤ DATG.Core.AdditiveStructure.isoperimetricKappa G 1) :
    q * d + 1 ≤ Fintype.card V :=
  DATG.Core.AdditiveStructure.k_connected_girth_outDeg_bound hq hd hQ hout hin hkap

/-! ## All-`q` Ai–Yi (Dec 2026) Quantitative Price-Variance `CH(q)` Exports -/

private lemma walk_of_isWalk_append_arc {V : Type*} {D : DATG.Core.Coverage.Digraph V} :
    ∀ {p : List V} (hp : p ≠ []) {x : V},
      DATG.Core.CyclePacking.IsWalk D p → D.adj (p.getLast hp) x →
      Walk D p.length (p.head hp) x
  | [], hp, _, _, _ => (hp rfl).elim
  | [_], _, x, _, hadj => Walk.cons hadj (Walk.nil x)
  | _ :: b :: t, _, x, hw, hadj =>
      Walk.cons hw.1 (walk_of_isWalk_append_arc (List.cons_ne_nil b t) hw.2
        (by simpa [List.getLast_cons (List.cons_ne_nil b t)] using hadj))

private lemma girth_ge_succ_of_qFree {V : Type*} {D : DATG.Core.Coverage.Digraph V} {q : ℕ}
    (hQ : QFree D q) :
    ∀ c : List V, DATG.Core.CyclePacking.IsDirectedCycle D c → q + 1 ≤ c.length := by
  intro c ⟨hne, _, hw, hclose⟩
  have hclosed : Walk D c.length (c.head hne) (c.head hne) :=
    walk_of_isWalk_append_arc hne hw hclose
  have hpos : 1 ≤ c.length := List.length_pos_iff.mpr hne
  by_contra hlt
  exact hQ (c.head hne) c.length hpos (by omega) hclosed

/-- **All-`q` Ai–Yi Quantitative `CH(q)` Bound (Corollary of `DATG.Core.CyclePacking` Lemma 4.1):**
Every nonempty finite loopless `QFree(q)` digraph (`q ≥ 2`, `δ^+(D) ≥ r ≥ 1`) satisfies
`r ≤ (2 / (q + 1) - (q - 1) / (1000 * (q + 1)^2)) * |V|`. -/
theorem ch_allQ_ai_yi_quantitative_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hq : 2 ≤ q) (hr : 1 ≤ r)
    (hQ : QFree D q)
    (hdeg : ∀ v : V, r ≤ outDeg D v) :
    (r : ℝ) ≤ (2 / ((q : ℝ) + 1) - ((q : ℝ) - 1) / (1000 * ((q : ℝ) + 1) ^ 2)) *
      (Fintype.card V : ℝ) := by
  have hdeg' : ∀ v : V, r ≤ DATG.Core.CyclePacking.outDeg D v := by
    intro v
    have heq : outDeg D v = DATG.Core.CyclePacking.outDeg D v := by
      unfold outDeg outN DATG.Core.CyclePacking.outDeg
      congr 1
      ext w
      simp [DATG.Core.Coverage.Digraph.mem_outN]
    exact heq ▸ hdeg v
  exact DATG.Core.CyclePacking.girth_outDeg_ai_yi_quantitative_bound D r q hr hq hdeg'
    (girth_ge_succ_of_qFree hQ)

/-- **Conditional `κ = 1/2` All-`q` `CH(q)` Bound:**
If a nonempty finite loopless `QFree(q)` digraph (`q ≥ 2`) satisfies the `κ = 1/2` price-variance
inequality `(1 / 2) * Λ_z ≤ |z| - r` for `[0, 1]`-valued feasible cycle prices `z`, then
`r ≤ ((q + 3) / (q + 1)^2) * |V|`. -/
theorem ch_allQ_of_kappa_half_price_inequality {V : Type*} [Fintype V] [Nonempty V]
    {D : DATG.Core.Coverage.Digraph V} {q r : ℕ}
    (hq : 2 ≤ q)
    (hQ : QFree D q)
    (hkappa : ∀ z : V → ℝ,
      DATG.Core.CyclePacking.IsFeasibleCyclePrice D z → (∀ v : V, z v ≤ 1) →
      (1 / 2 : ℝ) * (∑ i : V, z i * (1 - z i)) ≤ (∑ i : V, z i) - (r : ℝ)) :
    (r : ℝ) ≤ (((q : ℝ) + 3) / ((q : ℝ) + 1) ^ 2) * (Fintype.card V : ℝ) :=
  DATG.Core.CyclePacking.girth_outDeg_of_kappa_half_price_inequality D r q hq
    (girth_ge_succ_of_qFree hQ) hkappa

/-- Target pillar readiness sentinel for `DATG.Targets.CH`. -/
theorem ch_skeleton_ready : True := trivial

end DATG.Targets.CH

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.GaloisResidual
import Mathlib.Tactic

/-!
# DATG.Targets.CH — All-`q` Caccetta–Häggkvist Target Pillar

Target pillar for the all-`q` Caccetta–Häggkvist Conjecture (`CH(q)`), combining:

1. **Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning (`QFree(q)`):**
   Exact final-shell degree-loss cancellation `≥ d - |E(x_a)| - |E(x_b)|`
   (`absorbing_tube_degree_loss`) and partial twin-cloning lift (`target_shell_cloning_lift`,
   `target_shell_cloning_threshold`) doubling the linear-in-`d` Freiman regime toward `d / 2`.
2. **All-`q` `QFree(q)` Galois-Residual & Seacrest Shell-Contraction Exports:**
   Direct `QFree(q)` instantiations from `DATG.Core.GaloisResidual` (`ch_galois_residual_endomorphism`,
   `ch_allQ_weighted_shell_contraction`).
-/

namespace DATG.Targets.CH

open Finset
open scoped BigOperators Classical

/-! ## Section 6: Group-Free Directed Freiman Absorbing-Tube & Target-Shell Cloning (`Neon #2 Thm 1.1` & `Neon #10 Thm 1.1`) -/

section DirectedFreimanCloning

/-- A finite simple loopless directed graph on vertex type `V`. -/
structure Digraph (V : Type*) where
  /-- Directed arc relation `u → v`. -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v : V, ¬ adj v v

namespace Digraph

variable {V : Type*}

/-- Induced subdigraph on a finite vertex subset `U : Finset V`. -/
def induce (D : Digraph V) (U : Finset V) : Digraph ↥U where
  adj u v := D.adj u.1 v.1
  loopless v := D.loopless v.1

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
  ∀ v : V, ∀ k : ℕ, 1 ≤ k → k ≤ q → ¬ D.Walk k v v

/-- Acyclicity of the induced subdigraph `D[S]`: no positive-length closed walk inside `S`. -/
def IsAcyclicOn (D : Digraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ k : ℕ, 1 ≤ k → ¬ D.WalkIn S k v v

lemma walkIn_mono {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) {k : ℕ} {u w : V}
    (hw : D.WalkIn S₁ k u w) : D.WalkIn S₂ k u w := by
  induction hw with
  | nil hv => exact WalkIn.nil (h hv)
  | cons hu hadj _ ih => exact WalkIn.cons (h hu) hadj ih

lemma isAcyclicOn_subset {D : Digraph V} {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂)
    (hAc : D.IsAcyclicOn S₂) : D.IsAcyclicOn S₁ :=
  fun v hv k hk hw => hAc v (h hv) k hk (walkIn_mono h hw)

lemma walk_trans {D : Digraph V} {k₁ k₂ : ℕ} {u v w : V}
    (h1 : D.Walk k₁ u v) (h2 : D.Walk k₂ v w) : D.Walk (k₁ + k₂) u w := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hadj _ ih =>
    rw [Nat.succ_add]
    exact Walk.cons hadj (ih h2)

/-- Every finite nonempty acyclic subset `S` contains a sink `y ∈ S` (`∀ z ∈ S, ¬ y → z`). -/
lemma exists_sink_of_acyclicOn {D : Digraph V} {S : Finset V}
    (hne : S.Nonempty) (hAc : D.IsAcyclicOn S) :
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
  have horbit_walk : ∀ m k : ℕ, D.WalkIn S m (orbit k).1 (orbit (k + m)).1 := by
    intro m
    induction m with
    | zero => intro k; exact WalkIn.nil (orbit k).2
    | succ m ih =>
      intro k
      have hstep : orbit (k + 1) = f (orbit k) := by
        dsimp only [orbit]; rw [Function.iterate_succ_apply']
      have hadj : D.adj (orbit k).1 (orbit (k + 1)).1 := by
        rw [hstep]; exact hf (orbit k)
      have hrest : D.WalkIn S m (orbit (k + 1)).1 (orbit (k + (m + 1))).1 := by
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

/-- Open out-neighborhood `O_D(x)`. -/
noncomputable def outN (D : Digraph V) (x : V) : Finset V :=
  by classical exact Finset.univ.filter fun y => D.adj x y

/-- Out-degree `d_D^+(x) = |O_D(x)|`. -/
noncomputable def outDeg (D : Digraph V) (x : V) : ℕ :=
  (D.outN x).card

/-- Internal out-neighborhood `O_{D[U]}(x) = O_D(x) ∩ U`. -/
noncomputable def outNIn (D : Digraph V) (U : Finset V) (x : V) : Finset V :=
  D.outN x ∩ U

/-- Internal out-degree `d_{D[U]}^+(x) = |O_D(x) ∩ U|`. -/
noncomputable def outDegIn (D : Digraph V) (U : Finset V) (x : V) : ℕ :=
  (D.outNIn U x).card

/-- Open `k`-step reach ball `H_k^D(x) = {y | ∃ 1 ≤ m ≤ k, Walk m x y}`. -/
noncomputable def reachBall (D : Digraph V) (k : ℕ) (x : V) : Finset V :=
  by classical exact Finset.univ.filter fun y => ∃ m, 1 ≤ m ∧ m ≤ k ∧ D.Walk m x y

/-- 2-step excess set `E(x, fx) = H_2(x) \ (O_x ∪ O_{fx})` relative to a sink `fx ∈ O_x`. -/
noncomputable def excessSet (D : Digraph V) (x fx : V) : Finset V :=
  D.reachBall 2 x \ (D.outN x ∪ D.outN fx)

omit [DecidableEq V] in
lemma mem_outN {D : Digraph V} {x y : V} : y ∈ D.outN x ↔ D.adj x y := by
  classical simp [outN]

omit [DecidableEq V] in
lemma mem_reachBall {D : Digraph V} {k : ℕ} {x y : V} :
    y ∈ D.reachBall k x ↔ ∃ m, 1 ≤ m ∧ m ≤ k ∧ D.Walk m x y := by
  classical simp [reachBall]

omit [DecidableEq V] in
lemma outN_subset_reachBall_two (D : Digraph V) (x : V) :
    D.outN x ⊆ D.reachBall 2 x := by
  intro y hy
  rw [mem_reachBall]
  exact ⟨1, le_rfl, by decide, Walk.cons (mem_outN.mp hy) (Walk.nil y)⟩

omit [DecidableEq V] in
lemma outN_next_subset_reachBall_two {D : Digraph V} {x u : V} (hu : u ∈ D.outN x) :
    D.outN u ⊆ D.reachBall 2 x := by
  intro z hz
  rw [mem_reachBall]
  exact ⟨2, by decide, le_rfl,
    Walk.cons (mem_outN.mp hu) (Walk.cons (mem_outN.mp hz) (Walk.nil z))⟩

lemma outN_subset_partition {D : Digraph V} {x fx u : V} (hu : u ∈ D.outN x) :
    D.outN u ⊆ D.outN x ∪ D.outN fx ∪ D.excessSet x fx := by
  intro z hz
  have hz2 : z ∈ D.reachBall 2 x := outN_next_subset_reachBall_two hu hz
  by_cases h1 : z ∈ D.outN x ∪ D.outN fx
  · exact Finset.mem_union_left _ h1
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, h1⟩)

lemma card_reachBall_two_eq {D : Digraph V} {x fx : V}
    (hfx : fx ∈ D.outN x) (hsink : ∀ z ∈ D.outN x, ¬ D.adj fx z) :
    (D.reachBall 2 x).card = (D.outN x).card + (D.outN fx).card + (D.excessSet x fx).card := by
  have hsub : D.outN x ∪ D.outN fx ⊆ D.reachBall 2 x :=
    Finset.union_subset (outN_subset_reachBall_two D x) (outN_next_subset_reachBall_two hfx)
  have hdisj : Disjoint (D.outN x) (D.outN fx) := by
    rw [Finset.disjoint_left]
    intro z hzx hzfx
    exact hsink z hzx (mem_outN.mp hzfx)
  have hunion : (D.outN x ∪ D.outN fx) ∪ D.excessSet x fx = D.reachBall 2 x :=
    Finset.union_sdiff_of_subset hsub
  have hdisj2 : Disjoint (D.outN x ∪ D.outN fx) (D.excessSet x fx) := Finset.disjoint_sdiff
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
    (hQ : D.QFree q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, D.outDeg v = d)
    (x : ℕ → V)
    (hAc : ∀ s ≤ L, D.IsAcyclicOn (D.outN (x s)))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ D.outN (x s))
    (hsink : ∀ s ≤ L, ∀ z ∈ D.outN (x s), ¬ D.adj (x (s + 1)) z)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (D.outN (x a) ∩ D.outN (x b)).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (D.outN (x a') ∩ D.outN (x b')).Nonempty → b - a ≤ b' - a') :
    let r := b - a
    let U := (Finset.Icc a b).biUnion fun s => D.outN (x s)
    2 ≤ r ∧ r ≤ L ∧ x a ∉ U ∧
    U.card = (r + 1) * d - (D.outN (x a) ∩ D.outN (x b)).card ∧
    U.card ≤ (r + 1) * d - 1 ∧
    (∀ s, a ≤ s → s < b → ∀ u ∈ D.outN (x s),
      d ≤ D.outDegIn U u + (D.excessSet (x s) (x (s + 1))).card) ∧
    (∀ u ∈ D.outN (x b),
      d ≤ D.outDegIn U u + (D.excessSet (x a) (x (a + 1))).card +
        (D.excessSet (x b) (x (b + 1))).card) := by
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
  have hwalk_orbit : ∀ m : ℕ, ∀ s : ℕ, s + m ≤ L + 1 → D.Walk m (x s) (x (s + m)) := by
    intro m
    induction m with
    | zero => intro s _; exact Walk.nil (x s)
    | succ m ih =>
      intro s hs
      have h1 : D.adj (x s) (x (s + 1)) := mem_outN.mp (hstep s (by omega))
      have h2 : D.Walk m (x (s + 1)) (x (s + (m + 1))) := by
        rw [show s + (m + 1) = (s + 1) + m by omega]
        exact ih (s + 1) (by omega)
      exact Walk.cons h1 h2
  have hxa_not : x a ∉ U := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨s, hsIcc, hxs⟩
    rw [Finset.mem_Icc] at hsIcc
    have hw1 : D.Walk (s - a) (x a) (x s) := by
      have := hwalk_orbit (s - a) a (by omega)
      rwa [Nat.add_sub_cancel' hsIcc.1] at this
    have hw2 : D.Walk 1 (x s) (x a) := Walk.cons (mem_outN.mp hxs) (Walk.nil (x a))
    have hw := walk_trans hw1 hw2
    exact hQ (x a) (s - a + 1) (by omega) (by omega) hw
  -- 3. Exact cardinality of `U`: shells `a, ..., b-1` are pairwise disjoint, and `O(x_b)` meets them ONLY in `O(x_a) ∩ O(x_b)`.
  have hdisj_lt : ∀ s₁ s₂, a ≤ s₁ → s₁ < s₂ → s₂ ≤ b → ¬ (s₁ = a ∧ s₂ = b) →
      Disjoint (D.outN (x s₁)) (D.outN (x s₂)) := by
    intro s₁ s₂ hs1 h12 hs2 hnot
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hge := hmin s₁ s₂ h12 (by omega) (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  let Uprev : Finset V := (Finset.Ico a b).biUnion fun s => D.outN (x s)
  have hU_eq : U = Uprev ∪ D.outN (x b) := by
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
    have hpw : Set.PairwiseDisjoint (Finset.Ico a b : Set ℕ) (fun s => D.outN (x s)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      simp only [Finset.mem_coe, Finset.mem_Ico] at hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hdisj_lt s₁ s₂ hs₁.1 hlt (by omega) (by omega)
      · exact (hdisj_lt s₂ s₁ hs₂.1 hgt (by omega) (by omega)).symm
    rw [Finset.card_biUnion hpw]
    have hconst : ∀ s ∈ Finset.Ico a b, (D.outN (x s)).card = d := fun s _ => hreg (x s)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  have hinter_eq : Uprev ∩ D.outN (x b) = D.outN (x a) ∩ D.outN (x b) := by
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
  have hU_card : U.card = (r + 1) * d - (D.outN (x a) ∩ D.outN (x b)).card := by
    have h1 := Finset.card_union_add_card_inter Uprev (D.outN (x b))
    rw [← hU_eq, hinter_eq, hUprev_card, show (D.outN (x b)).card = d from hreg (x b)] at h1
    have hadd : r * d + d = (r + 1) * d := by ring
    omega
  have hW_pos : 1 ≤ (D.outN (x a) ∩ D.outN (x b)).card := Finset.card_pos.mpr hcoll
  have hU_card_le : U.card ≤ (r + 1) * d - 1 := by omega
  -- 4. Interior shells (`a ≤ s < b`): `O(u) \ U ⊆ E(x_s, x_{s+1})`.
  have hint_deg : ∀ s, a ≤ s → s < b → ∀ u ∈ D.outN (x s),
      d ≤ D.outDegIn U u + (D.excessSet (x s) (x (s + 1))).card := by
    intro s hsa hsb u hu
    have hsub : D.outN u \ U ⊆ D.excessSet (x s) (x (s + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_partition (fx := x (s + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzs | hzs1) | hze
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s, Finset.mem_Icc.mpr ⟨hsa, by omega⟩, hzs⟩)
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hzs1⟩)
      · exact hze
    have hpart_card := Finset.card_sdiff_add_card_inter (D.outN u) U
    have hle := Finset.card_le_card hsub
    have hdeg_u : (D.outN u).card = d := hreg u
    change d ≤ (D.outN u ∩ U).card + (D.excessSet (x s) (x (s + 1))).card
    omega
  -- 5. Final shell (`O(x_b)`): EXACT SET-PARTITION CANCELLATION (`Neon #2 Thm 1.1(1)`)!
  have hfinal_deg : ∀ u ∈ D.outN (x b),
      d ≤ D.outDegIn U u + (D.excessSet (x a) (x (a + 1))).card +
        (D.excessSet (x b) (x (b + 1))).card := by
    let W := D.outN (x a) ∩ D.outN (x b)
    let Z := (D.outN (x (b + 1)) ∪ D.excessSet (x b) (x (b + 1))) \ U
    have hW_ac : D.IsAcyclicOn W := isAcyclicOn_subset Finset.inter_subset_left (hAc a (by omega))
    obtain ⟨y, hyW, hysink⟩ := exists_sink_of_acyclicOn hcoll hW_ac
    have hya : y ∈ D.outN (x a) := (Finset.mem_inter.mp hyW).1
    have hyb : y ∈ D.outN (x b) := (Finset.mem_inter.mp hyW).2
    let Aset := D.outN y ∩ D.outN (x (b + 1)) ∩ U
    let Cin := D.outN y ∩ D.excessSet (x b) (x (b + 1)) ∩ U
    have hAC_disj : Disjoint Aset Cin := by
      rw [Finset.disjoint_left]
      intro z hzA hzC
      have h1 : z ∈ D.outN (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzA).1).2
      have h2 : z ∈ D.excessSet (x b) (x (b + 1)) := (Finset.mem_inter.mp (Finset.mem_inter.mp hzC).1).2
      rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at h2
      exact h2.2 (Or.inr h1)
    -- Every `z ∈ O_y \ (Aset ∪ Cin)` lies in `E(x_a, x_{a+1})`!
    have hy_sub : D.outN y \ (Aset ∪ Cin) ⊆ D.excessSet (x a) (x (a + 1)) := by
      intro z hz
      rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hz
      have hpa := outN_subset_partition (fx := x (a + 1)) hya hz.1
      have hpb := outN_subset_partition (fx := x (b + 1)) hyb hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpa hpb
      by_cases hzb : z ∈ D.outN (x b)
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
    have hy_card : d ≤ Aset.card + Cin.card + (D.excessSet (x a) (x (a + 1))).card := by
      have h1 : (D.outN y).card ≤ (D.outN y \ (Aset ∪ Cin)).card + (Aset ∪ Cin).card := by
        have := Finset.card_sdiff_add_card_inter (D.outN y) (Aset ∪ Cin)
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := D.outN y) (s₂ := Aset ∪ Cin))
        omega
      have h2 := Finset.card_le_card hy_sub
      have h3 := Finset.card_union_of_disjoint hAC_disj
      have hdy : (D.outN y).card = d := hreg y
      omega
    -- Exact cancellation bounding `Z.card ≤ |E(x_a)| + |E(x_b)|`!
    have hZ_card : Z.card ≤ (D.excessSet (x a) (x (a + 1))).card +
        (D.excessSet (x b) (x (b + 1))).card := by
      have hOE_disj : Disjoint (D.outN (x (b + 1))) (D.excessSet (x b) (x (b + 1))) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [excessSet, Finset.mem_sdiff, Finset.mem_union] at hz2
        exact hz2.2 (Or.inr hz1)
      have hZ_split : Z = (D.outN (x (b + 1)) \ U) ∪ (D.excessSet (x b) (x (b + 1)) \ U) :=
        Finset.union_sdiff_distrib _ _ _
      have hZ_disj : Disjoint (D.outN (x (b + 1)) \ U) (D.excessSet (x b) (x (b + 1)) \ U) :=
        hOE_disj.mono Finset.sdiff_subset Finset.sdiff_subset
      have h1 := Finset.card_sdiff_add_card_inter (D.outN (x (b + 1))) U
      have h2 := Finset.card_sdiff_add_card_inter (D.excessSet (x b) (x (b + 1))) U
      have hA_le : Aset.card ≤ (D.outN (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hC_le : Cin.card ≤ (D.excessSet (x b) (x (b + 1)) ∩ U).card :=
        Finset.card_le_card (fun z hz => by
          rw [Finset.mem_inter] at hz ⊢
          exact ⟨(Finset.mem_inter.mp hz.1).2, hz.2⟩)
      have hdb1 : (D.outN (x (b + 1))).card = d := hreg (x (b + 1))
      rw [hZ_split, Finset.card_union_of_disjoint hZ_disj]
      omega
    intro u hu
    have hu_sub : D.outN u \ U ⊆ Z := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      have hpart := outN_subset_partition (fx := x (b + 1)) hu hz.1
      rw [Finset.mem_union, Finset.mem_union] at hpart
      rcases hpart with (hzb | hzb1) | hzeb
      · exfalso; exact hz.2 (Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hzb⟩)
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzb1, hz.2⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hzeb, hz.2⟩
    have hpart_card := Finset.card_sdiff_add_card_inter (D.outN u) U
    have hle := Finset.card_le_card hu_sub
    have hdu : (D.outN u).card = d := hreg u
    change d ≤ (D.outN u ∩ U).card + (D.excessSet (x a) (x (a + 1))).card +
      (D.excessSet (x b) (x (b + 1))).card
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
lemma partialClone_qFree {G : Digraph V} {S : Finset V} {c q : ℕ} (hQ : G.QFree q) :
    (partialClone G S c).QFree q := by
  have hproj : ∀ {k : ℕ} {x y : CloneVert V S c},
      (partialClone G S c).Walk k x y → G.Walk k x.1 y.1 := by
    intro k x y hw
    induction hw with
    | nil v => exact Walk.nil v.1
    | cons hadj _ ih => exact Walk.cons hadj ih
  intro x k hk1 hkq hw
  exact hQ x.1 k hk1 hkq (hproj hw)

lemma partialClone_acyclic_first_layers {G : Digraph V} {S : Finset V} {c : ℕ}
    (hAc : ∀ v : V, G.IsAcyclicOn (G.outN v)) :
    ∀ x : CloneVert V S c,
      (partialClone G S c).IsAcyclicOn ((partialClone G S c).outN x) := by
  intro x
  have hmem : ∀ {y : CloneVert V S c}, y ∈ (partialClone G S c).outN x → y.1 ∈ G.outN x.1 :=
    fun hy => mem_outN.mpr ((mem_outN (D := partialClone G S c)).mp hy)
  have hproj : ∀ {k : ℕ} {u w : CloneVert V S c},
      (partialClone G S c).WalkIn ((partialClone G S c).outN x) k u w →
      G.WalkIn (G.outN x.1) k u.1 w.1 := by
    intro k u w hw
    induction hw with
    | nil hv => exact WalkIn.nil (hmem hv)
    | cons hu hadj _ ih => exact WalkIn.cons (hmem hu) hadj ih
  intro y hy k hk hw
  exact hAc x.1 y.1 (hmem hy) k hk (hproj hw)

lemma partialClone_outDeg (G : Digraph V) (S : Finset V) (c : ℕ) (x : CloneVert V S c) :
    (partialClone G S c).outDeg x = G.outDeg x.1 + c * (G.outN x.1 ∩ S).card := by
  unfold outDeg
  have hcard : ((partialClone G S c).outN x).card =
      ∑ v ∈ G.outN x.1, (if v ∈ S then c + 1 else 1) := by
    have heq : (partialClone G S c).outN x =
        (G.outN x.1).sigma (fun v => (Finset.univ : Finset (Fin (if v ∈ S then c + 1 else 1)))) := by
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
  have hfilt : (G.outN x.1).filter (· ∈ S) = G.outN x.1 ∩ S := by ext v; simp
  rw [hfilt, mul_comm]

/-- **Target-Shell Cloning Theorem (`Neon #10 Thm 1.1(1)`):**
    Cloning every vertex of `S = H_2(x_b) ∩ U` inside the absorbing tube `G = D[U]` into `c + 1`
    independent twins yields a `QFree(q)` acyclic-first-layer digraph `G^(c)` of exact order
    `|U| + c |S| ≤ (r + 1 + 2 c) d + c t - 1` lifting minimum outdegree from `d - 2 t` all the way
    to `min(d - t, (c + 1)(d - 2 t))`! -/
theorem target_shell_cloning_lift {q d t L a b c : ℕ} (D : Digraph V)
    (hQ : D.QFree q) (hL : L ≤ q - 1)
    (hreg : ∀ v : V, D.outDeg v = d)
    (x : ℕ → V)
    (hAc_all : ∀ v : V, D.IsAcyclicOn (D.outN v))
    (hstep : ∀ s ≤ L, x (s + 1) ∈ D.outN (x s))
    (hsink : ∀ s ≤ L, ∀ z ∈ D.outN (x s), ¬ D.adj (x (s + 1)) z)
    (hexcess : ∀ s ≤ L, (D.excessSet (x s) (x (s + 1))).card ≤ t)
    (hab : a < b) (hbL : b ≤ L)
    (hcoll : (D.outN (x a) ∩ D.outN (x b)).Nonempty)
    (hmin : ∀ a' b', a' < b' → b' ≤ L → (D.outN (x a') ∩ D.outN (x b')).Nonempty → b - a ≤ b' - a') :
    let U : Finset V := (Finset.Icc a b).biUnion fun s => D.outN (x s)
    let G : Digraph ↥U := D.induce U
    let S : Finset ↥U := Finset.univ.filter fun u : ↥U => u.1 ∈ D.reachBall 2 (x b)
    let Gc : Digraph (CloneVert ↥U S c) := partialClone G S c
    Gc.QFree q ∧
    (∀ v : CloneVert ↥U S c, Gc.IsAcyclicOn (Gc.outN v)) ∧
    Fintype.card (CloneVert ↥U S c) = U.card + c * S.card ∧
    Fintype.card (CloneVert ↥U S c) ≤ (b - a + 1 + 2 * c) * d + c * t - 1 ∧
    (∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ Gc.outDeg v) := by
  intro U G S Gc
  have htube := absorbing_tube_degree_loss D hQ hL hreg x (fun s _ => hAc_all (x s))
    hstep hsink hab hbL hcoll hmin
  rcases htube with ⟨hr2, hrL, hxa_not, hU_card, hU_card_le, hint_deg, hfinal_deg⟩
  -- 1. `G` is `QFree(q)` with acyclic first layers.
  have hG_qFree : G.QFree q := by
    have hproj : ∀ {k : ℕ} {u w : ↥U}, G.Walk k u w → D.Walk k u.1 w.1 := by
      intro k u w hw
      induction hw with
      | nil v => exact Walk.nil v.1
      | cons hadj _ ih => exact Walk.cons hadj ih
    intro u k hk1 hkq hw
    exact hQ u.1 k hk1 hkq (hproj hw)
  have hG_ac : ∀ u : ↥U, G.IsAcyclicOn (G.outN u) := by
    intro u
    have hmem : ∀ {v : ↥U}, v ∈ G.outN u → v.1 ∈ D.outN u.1 :=
      fun hv => mem_outN.mpr ((mem_outN (D := G)).mp hv)
    have hproj : ∀ {k : ℕ} {v w : ↥U}, G.WalkIn (G.outN u) k v w →
        D.WalkIn (D.outN u.1) k v.1 w.1 := by
      intro k v w hw
      induction hw with
      | nil hv => exact WalkIn.nil (hmem hv)
      | cons hv hadj _ ih => exact WalkIn.cons (hmem hv) hadj ih
    intro v hv k hk hw
    exact hAc_all u.1 v.1 (hmem hv) k hk (hproj hw)
  -- 2. Relate `G.outDeg u` to `D.outDegIn U u.1`.
  have hG_outDeg : ∀ u : ↥U, G.outDeg u = D.outDegIn U u.1 := by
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
    have h1 : S.card ≤ (D.reachBall 2 (x b)).card := by
      refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact Subtype.ext h
    have h2 := card_reachBall_two_eq (hstep b hbL) (hsink b hbL)
    have hdb : (D.outN (x b)).card = d := hreg (x b)
    have hdb1 : (D.outN (x (b + 1))).card = d := hreg (x (b + 1))
    have heb : (D.excessSet (x b) (x (b + 1))).card ≤ t := hexcess b hbL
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
      have hUpos : 1 ≤ ((Finset.Icc a b).biUnion fun s => D.outN (x s)).card := by
        obtain ⟨w, hw⟩ := hcoll
        exact Finset.card_pos.mpr ⟨w, Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
          (Finset.mem_inter.mp hw).1⟩⟩
      omega
    have heq : (b - a + 1) * d + c * (2 * d + t) = (b - a + 1 + 2 * c) * d + c * t := by ring
    omega
  -- 5. Minimum outdegree lift!
  have hGc_deg : ∀ v : CloneVert ↥U S c, min (d - t) ((c + 1) * (d - 2 * t)) ≤ Gc.outDeg v := by
    intro v
    rw [partialClone_outDeg, hG_outDeg]
    have hvU : v.1.1 ∈ U := v.1.2
    rw [Finset.mem_biUnion] at hvU
    rcases hvU with ⟨s, hsIcc, hvs⟩
    rw [Finset.mem_Icc] at hsIcc
    by_cases hsb : s < b
    · -- Interior shell `O(x_s)`: outdegree `≥ d - t` already without cloning!
      have hdeg : d ≤ D.outDegIn U v.1.1 + (D.excessSet (x s) (x (s + 1))).card :=
        hint_deg s hsIcc.1 hsb v.1.1 hvs
      have hes : (D.excessSet (x s) (x (s + 1))).card ≤ t := hexcess s (by omega)
      have h1 : d - t ≤ D.outDegIn U v.1.1 := by omega
      exact (min_le_left _ _).trans (h1.trans (Nat.le_add_right _ _))
    · -- Final shell `O(x_b)`: EVERY out-neighbor of `v.1` in `G` lands inside `S = H_2(x_b) ∩ U`,
      -- multiplying its outdegree by `c + 1`!
      have heq : s = b := by omega
      subst s
      have hsubS : G.outN v.1 ⊆ S := by
        intro w hw
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ w, ?_⟩
        exact outN_next_subset_reachBall_two hvs (mem_outN.mpr ((mem_outN (D := G)).mp hw))
      have hinter : (G.outN v.1 ∩ S).card = D.outDegIn U v.1.1 := by
        rw [Finset.inter_eq_left.mpr hsubS]
        exact hG_outDeg v.1
      rw [hinter]
      have hdeg : d ≤ D.outDegIn U v.1.1 +
          (D.excessSet (x a) (x (a + 1))).card + (D.excessSet (x b) (x (b + 1))).card :=
        hfinal_deg v.1.1 hvs
      have hea : (D.excessSet (x a) (x (a + 1))).card ≤ t := hexcess a (by omega)
      have heb : (D.excessSet (x b) (x (b + 1))).card ≤ t := hexcess b hbL
      have h1 : d - 2 * t ≤ D.outDegIn U v.1.1 := by omega
      have hmul : (c + 1) * (d - 2 * t) ≤ D.outDegIn U v.1.1 + c * D.outDegIn U v.1.1 := by
        have : D.outDegIn U v.1.1 + c * D.outDegIn U v.1.1 = (c + 1) * D.outDegIn U v.1.1 := by ring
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

end Digraph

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

/-- Target pillar readiness sentinel for `DATG.Targets.CH`. -/
theorem ch_skeleton_ready : True := trivial

end DATG.Targets.CH

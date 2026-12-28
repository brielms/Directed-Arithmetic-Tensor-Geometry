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

private lemma walk_iff_reachIn {V : Type*} {D : Digraph V} {k : ℕ} {u v : V} :
    Walk D k u v ↔ DATG.Core.GaloisResidual.ReachIn D k u v := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact Walk.nil u
  | succ k ih =>
    constructor
    · intro h; cases h with | cons hadj hrest => exact ⟨_, hadj, ih.1 hrest⟩
    · rintro ⟨w, huw, hwv⟩; exact Walk.cons huw (ih.2 hwv)

private lemma walkIn_iff_reachInOn {V : Type*} {D : Digraph V} {S : Finset V} {k : ℕ} {u v : V} :
    WalkIn D S k u v ↔ DATG.Core.GaloisResidual.ReachInOn D S k u v := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h; cases h with | nil hu => exact ⟨hu, rfl⟩
    · rintro ⟨hu, rfl⟩; exact WalkIn.nil hu
  | succ k ih =>
    constructor
    · intro h; cases h with | cons hu hadj hrest => exact ⟨hu, _, hadj, ih.1 hrest⟩
    · rintro ⟨hu, w, huw, hwv⟩; exact WalkIn.cons hu huw (ih.2 hwv)

private lemma qFree_iff_core {V : Type*} {D : Digraph V} {q : ℕ} :
    QFree D q ↔ DATG.Core.GaloisResidual.QFree D q := by
  constructor
  · intro hQ m hm1 hmq ⟨v, hcyc⟩
    exact hQ v m hm1 hmq (walk_iff_reachIn.2 hcyc)
  · intro hQ v m hm1 hmq hcyc
    exact hQ m hm1 hmq ⟨v, walk_iff_reachIn.1 hcyc⟩

private lemma isAcyclicOn_iff_core {V : Type*} {D : Digraph V} {S : Finset V} :
    IsAcyclicOn D S ↔ DATG.Core.GaloisResidual.IsAcyclicOn D S := by
  constructor
  · intro hAc v hv k hk hw; exact hAc v hv k hk (walkIn_iff_reachInOn.2 hw)
  · intro hAc v hv k hk hw; exact hAc v hv k hk (walkIn_iff_reachInOn.1 hw)

/-- Every finite nonempty acyclic subset `S` contains a sink `y ∈ S` (`∀ z ∈ S, ¬ y → z`).
Delegates to `DATG.Core.GaloisResidual.exists_sink_of_acyclicOn`. -/
lemma exists_sink_of_acyclicOn {D : Digraph V} {S : Finset V}
    (hne : S.Nonempty) (hAc : IsAcyclicOn D S) :
    ∃ y ∈ S, ∀ z ∈ S, ¬ D.adj y z :=
  DATG.Core.GaloisResidual.exists_sink_of_acyclicOn hne (isAcyclicOn_iff_core.1 hAc)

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

omit [DecidableEq V] in
private lemma reachBall_eq_posReachImage (D : Digraph V) (k : ℕ) (x : V) :
    reachBall D k x = DATG.Core.GaloisResidual.posReachImage D k {x} := by
  ext y
  rw [mem_reachBall, DATG.Core.GaloisResidual.mem_posReachImage]
  constructor
  · rintro ⟨m, hm1, hmk, hw⟩
    exact ⟨x, Finset.mem_singleton_self x, m, hm1, hmk, walk_iff_reachIn.1 hw⟩
  · rintro ⟨u, hu, m, hm1, hmk, hw⟩
    rw [Finset.mem_singleton.1 hu] at hw
    exact ⟨m, hm1, hmk, walk_iff_reachIn.2 hw⟩

private lemma excessSet_eq_core (D : Digraph V) (x fx : V) :
    excessSet D x fx = DATG.Core.AdditiveStructure.excessSet D x fx := by
  unfold excessSet DATG.Core.AdditiveStructure.excessSet outN
  rw [reachBall_eq_posReachImage]

/-- **Absorbing-Tube Exact Cancellation Theorem (`Neon #2 Thm 1.1(1)`):**
    Delegates to `DATG.Core.AdditiveStructure.absorbing_tube_degree_loss`. -/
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
  simpa only [excessSet_eq_core, outDegIn, outNIn, outN] using
    DATG.Core.AdditiveStructure.absorbing_tube_degree_loss D (qFree_iff_core.1 hQ) hL hreg x
      (fun s hs => isAcyclicOn_iff_core.1 (hAc s hs)) hstep hsink hab hbL hcoll hmin

/-! ### Target-Shell Cloning (`Neon #10 Thm 1.1`) -/

/-- Vertex type of the partial twin blow-up replacing each vertex in `S` by `c + 1` independent
    twins and each vertex outside `S` by a singleton. -/
abbrev CloneVert (V : Type*) [DecidableEq V] (S : Finset V) (c : ℕ) :=
  DATG.Core.GaloisResidual.CloneVert V S c

/-- Partial twin blow-up `G^(c)` on `S`: complete joins `I_u ⇒ I_v` iff `u →_G v`, edgeless fibers. -/
abbrev partialClone {V : Type*} [DecidableEq V] (G : Digraph V) (S : Finset V) (c : ℕ) :
    Digraph (CloneVert V S c) :=
  DATG.Core.GaloisResidual.partialClone G S c

lemma partialClone_card (S : Finset V) (c : ℕ) :
    Fintype.card (CloneVert V S c) = Fintype.card V + c * S.card :=
  DATG.Core.GaloisResidual.partialClone_card S c

omit [Fintype V] in
lemma partialClone_qFree {G : Digraph V} {S : Finset V} {c q : ℕ} (hQ : QFree G q) :
    QFree (partialClone G S c) q :=
  qFree_iff_core.2 (DATG.Core.GaloisResidual.partialClone_qFree (qFree_iff_core.1 hQ))

lemma partialClone_acyclic_first_layers {G : Digraph V} {S : Finset V} {c : ℕ}
    (hAc : ∀ v : V, IsAcyclicOn G (outN G v)) :
    ∀ x : CloneVert V S c,
      IsAcyclicOn (partialClone G S c) (outN (partialClone G S c) x) := fun x =>
  isAcyclicOn_iff_core.2
    (DATG.Core.GaloisResidual.partialClone_acyclic_first_layers
      (fun v => isAcyclicOn_iff_core.1 (hAc v)) x)

lemma partialClone_outDeg (G : Digraph V) (S : Finset V) (c : ℕ) (x : CloneVert V S c) :
    outDeg (partialClone G S c) x = outDeg G x.1 + c * (outN G x.1 ∩ S).card :=
  DATG.Core.GaloisResidual.partialClone_outDeg G S c x

/-- **Target-Shell Cloning Theorem (`Neon #10 Thm 1.1(1)`):**
    Delegates to `DATG.Core.AdditiveStructure.absorbing_tube_cloning_lift`. -/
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
  have hS_eq : S = Finset.univ.filter fun u : ↥U => u.1 ∈ DATG.Core.GaloisResidual.posReachImage D 2 {x b} := by
    simp only [S, reachBall_eq_posReachImage]
  have hcore := DATG.Core.AdditiveStructure.absorbing_tube_cloning_lift (c := c) D
    (qFree_iff_core.1 hQ) hL hreg x (fun v => isAcyclicOn_iff_core.1 (hAc_all v))
    hstep hsink (fun s hs => by simpa only [← excessSet_eq_core] using hexcess s hs)
    hab hbL hcoll hmin
  rcases hcore with ⟨h1, h2, h3, h4, h5⟩
  dsimp only [U, G, Gc]
  rw [hS_eq]
  exact ⟨qFree_iff_core.2 h1, fun v => isAcyclicOn_iff_core.2 (h2 v), h3, h4, h5⟩

/-- **Target-Shell Cloning Threshold Corollary (`Neon #10 Thm 1.1(2)`):**
    Delegates to `DATG.Core.GaloisResidual.target_shell_cloning_threshold`. -/
theorem target_shell_cloning_threshold {q d t c r n_Gc : ℕ} {aq : ℝ}
    (hd : 2 * t < d)
    (haq_pos : 0 < aq * (q : ℝ) + (c : ℝ))
    (ht1 : (t : ℝ) ≤ (c : ℝ) / (2 * (c : ℝ) + 1) * (d : ℝ))
    (ht2 : (t : ℝ) ≤ (aq * (q : ℝ) - (((q + 1) / 2 : ℕ) : ℝ) - 2 * (c : ℝ)) /
        (aq * (q : ℝ) + (c : ℝ)) * (d : ℝ))
    (hcard_le : n_Gc ≤ (r + 1 + 2 * c) * d + c * t - 1)
    (horder : aq * (q : ℝ) * (min (d - t) ((c + 1) * (d - 2 * t)) : ℕ) + 1 ≤ (n_Gc : ℝ)) :
    (q + 1) / 2 ≤ r :=
  DATG.Core.GaloisResidual.target_shell_cloning_threshold hd haq_pos ht1 ht2 hcard_le horder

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

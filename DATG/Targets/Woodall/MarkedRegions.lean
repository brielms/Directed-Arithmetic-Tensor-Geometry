/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.FluxSplitting
import DATG.Core.SignedTransshipment
import DATG.Core.RootedSectors
import DATG.Targets.Woodall.TwoFaces
import Mathlib.Tactic

/-!
# DATG.Targets.Woodall.MarkedRegions — Multi-Defect, Transshipment & Rooted-Sector Woodall `k = 3` Exports

Public Woodall-target exports built directly on Sovereign Core Engines #38–#40
(`DATG.Core.FluxSplitting`, `DATG.Core.SignedTransshipment`, `DATG.Core.RootedSectors`) and
`DATG.Targets.Woodall.TwoFaces`:

1. **Theorem 3 — `≤ 8` Defects Anywhere (Primal & Cut-Side Dual):**
   - `planar_le_eight_defects_exact_orders_and_woodall_k3`: exact 2-of-3 linear orders,
     `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual dijoins,
     `HasThreeStrongFlips M.dualMultiDigraph`, and 3-dijoin packing for ANY connected planar
     loopless digon-free oriented map with `≤ 8` defective faces anywhere.
   - `planar_le_eight_imbalanced_vertices_woodall_k3`: cut-side dual theorem yielding
     `HasThreeStrongFlips` AND a 3-dijoin packing for ANY connected loopless plane multidigraph
     with minimum dicut `≥ 3` and `≤ 8` vertices of nonzero `mod 3` net-degree imbalance.
2. **Theorem 1 — Ordered Gaps & Unboundedly Many Unbalanced Groups:**
   - `planar_ordered_gaps_woodall_k3`,
   - `planar_neutral_clusters_unbounded_unbalanced_woodall_k3`,
   - `planar_cluster_tree_unbounded_unbalanced_woodall_k3`:
     exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs / dual dijoins,
     `HasThreeStrongFlips`, 3-dijoin packing, AND universal simultaneous 2-dicoloring.
3. **Theorem 2 — Three Separated Marks in 5-Connected Sphere Triangulations:**
   - `planar_sharp_three_separated_marks_woodall_k3` (sharper no-bad-pentagon form),
   - `planar_fiveConn_three_separated_marks_woodall_k3` (5-connected sphere triangulation form).
4. **Theorems 5, 6, 7 — Rooted Marked Triangle & 3-Mark Path / Fork Exports:**
   - `planar_rooted_triangle_exact_orders_and_woodall_k3` (every exact rooted 3-order profile on
     a marked triangle extends + full Woodall `k = 3` / strong flips),
   - `planar_directed_three_path_woodall_k3`,
   - `planar_fork_no_opposite_two_step_woodall_k3`,
   - `planar_fork_le_one_common_woodall_k3`.
-/

namespace DATG.Targets.Woodall.MarkedRegions

open scoped BigOperators Classical
open DATG.Core.CutFlow
open DATG.Core.DirectedConnectivity
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal
open DATG.Core.OrientationBalance
open DATG.Core.MapPeriods
open DATG.Core.MapSectors
open DATG.Core.FluxSplitting
open DATG.Core.SignedTransshipment
open DATG.Core.RootedSectors
open DATG.Targets.Woodall.ExactK3
open DATG.Targets.Woodall.Rank4And5
open DATG.Targets.Woodall.TwoFaces

section Helpers

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Internal helper upgrading an exact 3-order + 3-way flip witness on a connected planar map `M`
to the full 6-part Woodall `k = 3` package. -/
private lemma woodall_package_of_exact_orders
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (col : M.FwdDarts → Fin 3)
    (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex))
    (hdir : ∀ (i : Fin 3) (e : M.FwdDarts),
      if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
      else (ord i (M.src e)).1 < (ord i (M.tgt e)).1)
    (hvote : ∀ e : M.FwdDarts,
      (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) :
    (∃ ord' : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord' i (M.src e)).1 < (ord' i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 := by
  have h3fas : HasThreeDisjointFAS (orientedToMultiDigraph M hloop) :=
    hasThreeDisjointFAS_of_three_orders (orientedToMultiDigraph M hloop)
      (fun i v => ((ord i v).1 : ℝ))
      (fun i e h => hloop e ((ord i).injective (Fin.ext (Nat.cast_injective h))))
      (fun e => by
        rw [← hvote e]
        exact le_of_eq (congrArg Finset.card
          (by ext i; simp [orientedToMultiDigraph, Nat.cast_lt])))
  obtain ⟨hprimal, hdual⟩ := planar_three_disjoint_fas_and_dual_woodall_k3_of_multi M hconn hP hloop h3fas
  have hsf : HasThreeStrongFlips M.dualMultiDigraph :=
    hasThreeStrongFlips_dualMultiDigraph_of_exact_orders M hconn col ord hdir
  exact ⟨⟨ord, hvote⟩, h3fas, hprimal, hdual, hsf, hasDijoinPacking_three_of_strongFlips _ hsf⟩

/-- Transport `HasThreeStrongFlips` across a `MultiDigraph` isomorphism `(eV, eA)`. -/
private lemma hasThreeStrongFlips_of_equiv {V₁ A₁ V₂ A₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype A₁] [DecidableEq A₁]
    [Fintype V₂] [DecidableEq V₂] [Fintype A₂] [DecidableEq A₂]
    (D₁ : MultiDigraph V₁ A₁) (D₂ : MultiDigraph V₂ A₂)
    (eV : V₁ ≃ V₂) (eA : A₁ ≃ A₂)
    (hsrc : ∀ a : A₁, D₂.src (eA a) = eV (D₁.src a))
    (htgt : ∀ a : A₁, D₂.tgt (eA a) = eV (D₁.tgt a))
    (h2 : HasThreeStrongFlips D₂) :
    HasThreeStrongFlips D₁ := by
  obtain ⟨F₀, F₁, F₂, hd01, hd02, hd12, hcov, hs0, hs1, hs2⟩ := h2
  let pull : Finset A₂ → Finset A₁ := fun F => Finset.univ.filter fun a => eA a ∈ F
  have hpull_disj : ∀ X Y : Finset A₂, Disjoint X Y → Disjoint (pull X) (pull Y) := fun X Y hd =>
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => Finset.disjoint_left.mp hd h1 h2
  have hpull_strong : ∀ F : Finset A₂,
      IsStrongReorientation D₂ (fun a => decide (a ∈ F)) →
      IsStrongReorientation D₁ (fun a => decide (a ∈ pull F)) := by
    intro F hF U hUne hUnu
    let U₂ : Finset V₂ := U.image eV
    have hU₂ne : U₂.Nonempty := hUne.image eV
    have hU₂nu : U₂ ≠ Finset.univ := fun h => by
      obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (show eV v ∈ U₂ from h ▸ Finset.mem_univ (eV v))
      exact hv (eV.injective hweq ▸ hw)
    obtain ⟨a₂, ha₂⟩ := hF U₂ hU₂ne hU₂nu
    rw [mem_outArcs] at ha₂
    let a₁ := eA.symm a₂
    have ha₂_eq : a₂ = eA a₁ := (eA.apply_symm_apply a₂).symm
    have hmem_iff : ∀ v : V₁, eV v ∈ U₂ ↔ v ∈ U := fun v => by
      simp only [U₂, Finset.mem_image]
      exact ⟨fun ⟨w, hw, h⟩ => eV.injective h ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
    refine ⟨a₁, mem_outArcs.mpr ?_⟩
    by_cases hmem : a₂ ∈ F
    · have h1 : decide (a₂ ∈ F) = true := decide_eq_true hmem
      have h2 : decide (a₁ ∈ pull F) = true := by simp [pull, ← ha₂_eq, hmem]
      simp only [reorient, h1, ↓reduceIte] at ha₂
      simp only [reorient, h2, ↓reduceIte]
      rw [ha₂_eq, htgt a₁, hsrc a₁, hmem_iff, hmem_iff] at ha₂
      exact ha₂
    · have h1 : decide (a₂ ∈ F) = false := decide_eq_false hmem
      have h2 : decide (a₁ ∈ pull F) = false := by simp [pull, ← ha₂_eq, hmem]
      simp only [reorient, h1, Bool.false_eq_true, ↓reduceIte] at ha₂
      simp only [reorient, h2, Bool.false_eq_true, ↓reduceIte]
      rw [ha₂_eq, hsrc a₁, htgt a₁, hmem_iff, hmem_iff] at ha₂
      exact ha₂
  refine ⟨pull F₀, pull F₁, pull F₂, hpull_disj _ _ hd01, hpull_disj _ _ hd02, hpull_disj _ _ hd12,
    ?_, hpull_strong F₀ hs0, hpull_strong F₁ hs1, hpull_strong F₂ hs2⟩
  ext a
  simp only [pull, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  have hm : eA a ∈ F₀ ∪ F₁ ∪ F₂ := hcov ▸ Finset.mem_univ (eA a)
  simpa only [Finset.mem_union] using hm

end Helpers

/-! ## Section 1: Theorem 3 — `≤ 8` Defects Anywhere (Primal & Cut-Side Dual) -/

section TheoremThreeEightDefects

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 3 Primal Export (`planar_le_eight_defects_exact_orders_and_woodall_k3`):**
For ANY connected planar loopless digon-free oriented map `M` (parallel same-direction arcs allowed)
having at most `8` defective faces (`¬ (3 ∣ faceLoad M f)`) anywhere:
produces exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual
dijoins, `HasThreeStrongFlips M.dualMultiDigraph`, and a 3-dijoin packing! -/
theorem planar_le_eight_defects_exact_orders_and_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (hdef : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 8) :
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 := by
  obtain ⟨col, ord, _, hdir, hvote⟩ :=
    planar_le_eight_defects_exact_three_orders M hconn hP hloop hnd hdef
  exact woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote

/-- **Theorem 3 Cut-Side Dual Export (`planar_le_eight_imbalanced_vertices_woodall_k3`):**
For ANY connected loopless plane multidigraph `G : OrientedCombMap D` (parallel arcs allowed) whose
every dicut has size at least `3` and in which at most `8` vertices have nonzero `mod 3` net-degree
imbalance `outDeg(v) - inDeg(v)`:
`orientedToMultiDigraph G hG_loop` possesses **three pairwise arc-disjoint strong flips**
(`HasThreeStrongFlips`) AND an unweighted **3-dijoin packing** (`HasDijoinPacking _ (fun _ => 1) 3`)! -/
theorem planar_le_eight_imbalanced_vertices_woodall_k3
    (G : OrientedCombMap D) (hconn : G.numComps = 1) (hP : G.IsPlanarMap)
    (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e)
    (hmin_dicut : ∀ U : Finset G.Vertex,
      IsDicutShore (orientedToMultiDigraph G hG_loop) U →
      3 ≤ (outArcs (orientedToMultiDigraph G hG_loop) U).card)
    (himb : (Finset.univ.filter fun v : G.Vertex =>
      ¬ ((3 : ℤ) ∣
        ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
        ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ))).card ≤ 8) :
    HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) ∧
    HasDijoinPacking (orientedToMultiDigraph G hG_loop) (fun _ => 1) 3 := by
  let M : OrientedCombMap D :=
    { toCombMap := G.toCombMap.dualMap
      dir := fun d => !G.dir d
      dir_α := fun d => by
        change (!G.dir (G.α d)) = !(!G.dir d)
        rw [G.dir_α] }
  have hM_conn : M.numComps = 1 := (G.toCombMap.dualMap_numComps_eq).trans hconn
  have hM_P : M.IsPlanarMap := (G.toCombMap.dualMap_isPlanar_iff).mpr hP
  have hφ_α : ∀ d : D, M.φ (G.α d) = G.α (G.σ d) := fun d => by
    change G.toCombMap.dualMap.φ (G.α d) = G.α (G.σ d)
    rw [G.toCombMap.dualMap_φ]
    simp [Equiv.Perm.mul_apply, G.α_invol]
  have hsc_iff : ∀ x y : D, M.φ.SameCycle (G.α x) (G.α y) ↔ G.σ.SameCycle x y := by
    intro x y
    have hpow : ∀ (k : ℕ) (z : D), (M.φ ^ k) (G.α z) = G.α ((G.σ ^ k) z) := by
      intro k z; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hφ_α]
    rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    constructor <;> rintro ⟨k, hk⟩
    · exact ⟨k, G.α.injective (by rw [← hpow k x, hk])⟩
    · exact ⟨k, by rw [hpow k x, hk]⟩
  let eV : G.Vertex ≃ M.Face :=
    { toFun := Quotient.lift (fun d => M.faceOf (G.α d)) fun x y h =>
        orbitOf_eq_iff.mpr ((hsc_iff x y).mpr h)
      invFun := Quotient.lift (fun d => G.vertOf (G.α d)) fun x y h =>
        orbitOf_eq_iff.mpr ((hsc_iff (G.α x) (G.α y)).mp
          (by have h' : M.φ.SameCycle x y := h; simpa [G.α_invol] using h'))
      left_inv := fun v => Quotient.inductionOn v fun d => by
        change G.vertOf (G.α (G.α d)) = G.vertOf d; rw [G.α_invol]
      right_inv := fun f => Quotient.inductionOn f fun d => by
        change M.faceOf (G.α (G.α d)) = M.faceOf d; rw [G.α_invol] }
  let eA : G.FwdDarts ≃ M.FwdDarts :=
    { toFun := fun e => ⟨G.α e.1, by simp [M, G.dir_α, e.2]⟩
      invFun := fun e' => ⟨G.α e'.1, by
        have h := e'.2; simp only [M, Bool.not_eq_true'] at h
        rw [G.dir_α, h]; rfl⟩
      left_inv := fun e => Subtype.ext (G.α_invol e.1)
      right_inv := fun e' => Subtype.ext (G.α_invol e'.1) }
  have hface_src : ∀ e : G.FwdDarts, M.faceOf (eA e).1 = eV (G.src e) := fun _ => rfl
  have hface_tgt : ∀ e : G.FwdDarts, M.faceOf (M.α (eA e).1) = eV (G.tgt e) := fun _ => rfl
  have hM_nb : ∀ e' : M.FwdDarts, M.faceOf e'.1 ≠ M.faceOf (M.α e'.1) := fun e' => by
    have heq : e' = eA (eA.symm e') := (eA.apply_symm_apply e').symm
    rw [heq, hface_src, hface_tgt]
    intro h; exact hG_loop (eA.symm e') (eV.injective h)
  let eA_nb : G.FwdDarts ≃ M.NonBridgeDarts :=
    { toFun := fun e => ⟨eA e, hM_nb (eA e)⟩
      invFun := fun e' => eA.symm e'.1
      left_inv := fun e => eA.symm_apply_apply e
      right_inv := fun e' => Subtype.ext (eA.apply_symm_apply e'.1) }
  have hdual_dicut_ge3 : ∀ U : Finset M.Face, M.IsDualDicutShore U → 3 ≤ (M.dualOutDarts U).card := by
    intro U hU
    let U_G : Finset G.Vertex := Finset.univ.filter fun v => eV v ∈ U
    have hUG_ne : U_G.Nonempty := by
      obtain ⟨f, hf⟩ := hU.1
      exact ⟨eV.symm f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hf⟩⟩
    have hUG_nu : U_G ≠ Finset.univ := fun h => by
      obtain ⟨f, hf⟩ := exists_not_mem_of_ne_univ hU.2.1
      have hm : eV.symm f ∈ U_G := h ▸ Finset.mem_univ _
      exact hf (by simpa [U_G] using (Finset.mem_filter.mp hm).2)
    have hUG_in : inArcs (orientedToMultiDigraph G hG_loop) U_G = ∅ := by
      ext e
      simp only [mem_inArcs, orientedToMultiDigraph, U_G, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      have hm : eA e ∈ M.dualInDarts U := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hface_src]; exact h1, by rw [hface_tgt]; exact h2⟩
      rw [hU.2.2] at hm
      exact Finset.notMem_empty _ hm
    have hcard_eq : (outArcs (orientedToMultiDigraph G hG_loop) U_G).card = (M.dualOutDarts U).card :=
      Finset.card_bij (fun e _ => eA e)
        (fun e he => by
          rcases mem_outArcs.mp he with ⟨h1, h2⟩
          simp only [orientedToMultiDigraph, U_G, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hface_src]; exact h1, by rw [hface_tgt]; exact h2⟩)
        (fun _ _ _ _ h => eA.injective h)
        (fun e' he' => by
          rcases Finset.mem_filter.mp he' with ⟨_, h1, h2⟩
          refine ⟨eA.symm e', mem_outArcs.mpr ?_, eA.apply_symm_apply e'⟩
          have hs := hface_src (eA.symm e'); rw [eA.apply_symm_apply] at hs
          have ht := hface_tgt (eA.symm e'); rw [eA.apply_symm_apply] at ht
          simp only [orientedToMultiDigraph, U_G, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hs ▸ h1, ht ▸ h2⟩)
    rw [← hcard_eq]
    exact hmin_dicut U_G ⟨hUG_ne, hUG_nu, hUG_in⟩
  have hM_loop : ∀ e' : M.FwdDarts, M.src e' ≠ M.tgt e' := by
    intro e' heq
    have hsimp : M.IsSimpleDicycle ({e'} : Finset M.FwdDarts) := by
      refine ⟨⟨Finset.singleton_nonempty e', fun v => ?_⟩, fun v => ?_, fun C' hsub hC' => ?_⟩
      · unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
        by_cases hv : M.src e' = v
        · have ht : M.tgt e' = v := heq.symm.trans hv
          simp [Finset.filter_singleton, hv, ht]
        · have ht : M.tgt e' ≠ v := fun h => hv (heq.trans h)
          simp [Finset.filter_singleton, hv, ht]
      · unfold OrientedCombMap.outDegC
        calc (({e'} : Finset M.FwdDarts).filter (fun x => M.src x = v)).card
            ≤ ({e'} : Finset M.FwdDarts).card := Finset.card_filter_le _ _
          _ = 1 := Finset.card_singleton e'
      · obtain ⟨x, hx⟩ := hC'.1
        have hxe : x = e' := Finset.mem_singleton.mp (hsub hx)
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hxe ▸ hx))
    obtain ⟨U, hU, hUout⟩ := M.exists_dual_dicut_of_simple_dicycle hM_conn hM_P hsimp
    have h3 := hdual_dicut_ge3 U hU
    rw [hUout, Finset.card_singleton] at h3
    omega
  have hM_nd : ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂) := by
    rintro e₁ e₂ ⟨h1, h2⟩
    have hne12 : e₁ ≠ e₂ := fun h => hM_loop e₁ (h ▸ h1)
    have hsimp : M.IsSimpleDicycle ({e₁, e₂} : Finset M.FwdDarts) := by
      have hout : ∀ v : M.Vertex, M.outDegC ({e₁, e₂} : Finset M.FwdDarts) v =
          (if M.src e₁ = v then 1 else 0) + (if M.src e₂ = v then 1 else 0) := fun v => by
        unfold OrientedCombMap.outDegC
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases ha : M.src e₁ = v <;> by_cases hb : M.src e₂ = v <;>
          simp [ha, hb, Finset.card_pair hne12]
      have hin : ∀ v : M.Vertex, M.inDegC ({e₁, e₂} : Finset M.FwdDarts) v =
          (if M.tgt e₁ = v then 1 else 0) + (if M.tgt e₂ = v then 1 else 0) := fun v => by
        unfold OrientedCombMap.inDegC
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases ha : M.tgt e₁ = v <;> by_cases hb : M.tgt e₂ = v <;>
          simp [ha, hb, Finset.card_pair hne12]
      have hne_sv : M.src e₁ ≠ M.src e₂ := fun h => hM_loop e₂ (h.symm.trans h1)
      refine ⟨⟨⟨e₁, Finset.mem_insert_self ..⟩, fun v => by rw [hout, hin, h1, h2]; omega⟩,
        fun v => by rw [hout]; by_cases ha : M.src e₁ = v <;> by_cases hb : M.src e₂ = v
                    · exact (hne_sv (ha.trans hb.symm)).elim
                    · simp [ha, hb]
                    · simp [ha, hb]
                    · simp [ha, hb],
        fun C' hsub hC' => ?_⟩
      have hcard_ge2 : 2 ≤ C'.card := by
        obtain ⟨x, hx⟩ := hC'.1
        have hin_p : 0 < M.inDegC C' (M.tgt x) :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
        have hout_p : 0 < M.outDegC C' (M.tgt x) := by rw [hC'.2]; exact hin_p
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hout_p
        rcases Finset.mem_filter.mp hy with ⟨hyC, hysrc⟩
        have hxy : x ≠ y := fun h => hM_loop x (h ▸ hysrc)
        calc 2 = ({x, y} : Finset M.FwdDarts).card := (Finset.card_pair hxy).symm
          _ ≤ C'.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hyC⟩)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12]; exact hcard_ge2)
    obtain ⟨U, hU, hUout⟩ := M.exists_dual_dicut_of_simple_dicycle hM_conn hM_P hsimp
    have h3 := hdual_dicut_ge3 U hU
    rw [hUout, Finset.card_pair hne12] at h3
    omega
  have hload_eq : ∀ v : G.Vertex,
      faceLoad M (eV v) =
        (Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card +
        2 * (Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card := by
    intro v
    unfold faceLoad
    congr 1
    · refine Finset.card_bij (fun e' _ => eA.symm e')
        (fun e' he' => by
          have hs := hface_src (eA.symm e'); rw [eA.apply_symm_apply] at hs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective (hs.symm.trans (Finset.mem_filter.mp he').2)⟩)
        (fun _ _ _ _ h => eA.symm.injective h)
        (fun e he => ⟨eA e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hface_src e).trans (congrArg eV (Finset.mem_filter.mp he).2)⟩, eA.symm_apply_apply e⟩)
    · congr 1
      refine Finset.card_bij (fun e' _ => eA.symm e')
        (fun e' he' => by
          have ht := hface_tgt (eA.symm e'); rw [eA.apply_symm_apply] at ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective (ht.symm.trans (Finset.mem_filter.mp he').2)⟩)
        (fun _ _ _ _ h => eA.symm.injective h)
        (fun e he => ⟨eA e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hface_tgt e).trans (congrArg eV (Finset.mem_filter.mp he).2)⟩, eA.symm_apply_apply e⟩)
  have hdvd_iff : ∀ v : G.Vertex,
      (3 ∣ faceLoad M (eV v)) ↔
        ((3 : ℤ) ∣
          ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
          ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ)) := by
    intro v
    rw [hload_eq v]
    set a := (Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card
    set b := (Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨(q : ℤ) - (b : ℤ), ?_⟩
      have hqZ : (a : ℤ) + 2 * (b : ℤ) = 3 * (q : ℤ) := by exact_mod_cast hq
      omega
    · rintro ⟨k, hk⟩
      have hnn : 0 ≤ k + (b : ℤ) := by omega
      exact ⟨(k + (b : ℤ)).toNat, by omega⟩
  have hM_def_le8 : (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card ≤ 8 := by
    have hcard :
        (Finset.univ.filter fun f : M.Face => ¬ (3 ∣ faceLoad M f)).card =
        (Finset.univ.filter fun v : G.Vertex =>
          ¬ ((3 : ℤ) ∣
            ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
            ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ))).card := by
      refine Finset.card_bij (fun f _ => eV.symm f)
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnd : ¬ (3 ∣ faceLoad M f) := (Finset.mem_filter.mp hf).2
          rw [← hdvd_iff (eV.symm f), eV.apply_symm_apply]
          exact hnd⟩)
        (fun _ _ _ _ h => eV.symm.injective h)
        (fun v hv => ⟨eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [hdvd_iff v]; exact (Finset.mem_filter.mp hv).2⟩, eV.symm_apply_apply v⟩)
    omega
  obtain ⟨col, ord, _, hdir, _⟩ :=
    planar_le_eight_defects_exact_three_orders M hM_conn hM_P hM_loop hM_nd hM_def_le8
  have hsfM : HasThreeStrongFlips M.dualMultiDigraph :=
    hasThreeStrongFlips_dualMultiDigraph_of_exact_orders M hM_conn col ord hdir
  have hsfG : HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) :=
    hasThreeStrongFlips_of_equiv (orientedToMultiDigraph G hG_loop) M.dualMultiDigraph
      eV eA_nb hface_src hface_tgt hsfM
  exact ⟨hsfG, hasDijoinPacking_three_of_strongFlips _ hsfG⟩

end TheoremThreeEightDefects

/-! ## Section 2: Theorem 1 — Ordered Gaps & Unboundedly Many Unbalanced Groups -/

section TheoremOneTransshipment

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 1 Ordered-Gaps Woodall Export (`planar_ordered_gaps_woodall_k3`):**
On any connected planar loopless oriented map `M` with independent marks `S`, prescribed valid even
errors `e`, and admissible positions/gaps `(pos, gap)` satisfying `(4)` and `(6)`:
produces exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual
dijoins, `HasThreeStrongFlips M.dualMultiDigraph`, a 3-dijoin packing, AND a fixed ordinary coloring
extending to every precoloring of `S`! -/
theorem planar_ordered_gaps_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (h4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        3 - walkK w ≤ ∑ U ∈ X, e U ∧ ∑ U ∈ X, e U ≤ 2 * walkK w - 6)
    (pos gap : M.Vertex → ℕ) (hadm : IsAdmissibleGap M S pos gap)
    (h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (gapReservedSet M S gap) X + ∑ U ∈ X, e U) :
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  obtain ⟨⟨col, ord, _, _, hdir, hvote⟩, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    ordered_gaps_exact_orders_and_simultaneous_dicoloring
      M hconn hP hloop S hind he h4 pos gap hadm h6
  obtain ⟨hord, h3fas, hprimal, hdual, hsf, hpack⟩ :=
    woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote
  exact ⟨hord, h3fas, hprimal, hdual, hsf, hpack, ⟨p, fun q hqp => (hq q hqp).1⟩⟩

/-- **Theorem 1 Neutral-Cluster Unbounded Unbalanced Groups Woodall Export
(`planar_neutral_clusters_unbounded_unbalanced_woodall_k3`):**
Handles arbitrarily many neutral clusters of unbalanced mark groups under a two-gap partition `P`. -/
theorem planar_neutral_clusters_unbounded_unbalanced_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (S P : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hPG : IsTwoGapSet M S P)
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (Cs : Finset (Finset (FaceGroup M S)))
    (hdisj : (Cs : Set (Finset (FaceGroup M S))).PairwiseDisjoint id)
    (hcov : Cs.biUnion id = Finset.univ)
    (hneut : ∀ C ∈ Cs, ∑ U ∈ C, e U = 0)
    (h9 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        0 < splitClusterBound e Cs X →
        splitClusterBound e Cs X < walkK w ∧
        splitClusterBound e Cs X ≤ walkQF M S (twoGapReservedSet M S P) w) :
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  obtain ⟨⟨col, ord, _, _, hdir, hvote⟩, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    neutral_cluster_partition_orders_and_dicoloring
      M hconn hP hloop hnd S P hind hPG he Cs hdisj hcov hneut h9
  obtain ⟨hord, h3fas, hprimal, hdual, hsf, hpack⟩ :=
    woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote
  exact ⟨hord, h3fas, hprimal, hdual, hsf, hpack, ⟨p, fun q hqp => (hq q hqp).1⟩⟩

/-- **Theorem 1 Hierarchical Cluster-Tree Unbounded Unbalanced Groups Woodall Export
(`planar_cluster_tree_unbounded_unbalanced_woodall_k3`):**
Combines `cluster_tree_routed_transshipment` with `ordered_gaps_exact_orders_and_simultaneous_dicoloring`
to certify exact 2-of-3 linear orders, `HasThreeDisjointFAS`, `HasThreeStrongFlips`, a 3-dijoin
packing, and universal simultaneous 2-dicoloring for ANY `ClusterTree`-routed family of unboundedly
many unbalanced mark groups! -/
theorem planar_cluster_tree_unbounded_unbalanced_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (S P : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hPG : IsTwoGapSet M S P)
    {e : FaceGroup M S → ℤ} (he : IsValidErrorVector M S e)
    (h4 : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ S) →
      ∀ X : Finset (FaceGroup M S),
        (∀ ed : M.FwdDarts, (ed, false) ∈ w ↔
          M.faceOf ed.1 ∈ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∉ liftGroupShore M S X) →
        (∀ ed : M.FwdDarts, (ed, true) ∈ w ↔
          M.faceOf ed.1 ∉ liftGroupShore M S X ∧ M.faceOf (M.α ed.1) ∈ liftGroupShore M S X) →
        3 - walkK w ≤ ∑ U ∈ X, e U ∧ ∑ U ∈ X, e U ≤ 2 * walkK w - 6)
    (T : ClusterTree (FaceGroup M S)) (hT : T.IsPartition)
    (rep : Finset (FaceGroup M S) → FaceGroup M S)
    (hrep_sing : ∀ U : FaceGroup M S, rep {U} = U)
    (route : Finset (FaceGroup M S) × Finset (FaceGroup M S) → DualArc M S → ℤ)
    (hroute_div : ∀ ep ∈ clusterTreeEdges T, ∀ U : FaceGroup M S,
      DATG.Core.CutFlow.div (dualTransDigraph M S) (route ep) U =
        (if U = rep ep.1 then -(∑ x ∈ ep.1, e x) else 0) +
        (if U = rep ep.2 then (∑ x ∈ ep.1, e x) else 0))
    (hcap_cancel : ∀ a : DualArc M S,
      ((clusterTreeEdges T).map fun ep => route ep a).sum -
      ((clusterTreeEdges T).map fun ep => route ep (dualArcRev a)).sum ≤
        (dualArcCap M S P a : ℤ)) :
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  have h6 : ∀ X : Finset (FaceGroup M S),
      0 ≤ shoreQF M S (twoGapReservedSet M S P) X + ∑ U ∈ X, e U :=
    (cluster_tree_routed_transshipment M hconn hPG he.2.2 T hT rep hrep_sing route hroute_div hcap_cancel).2
  exact planar_ordered_gaps_woodall_k3 M hconn hP hloop S hind he h4
    (twoGapPos M) (twoGapAssign M P) (isAdmissibleGap_of_twoGap M hPG) h6

end TheoremOneTransshipment

/-! ## Section 3: Theorem 2 — 5-Connected Sphere Triangulations with Three Separated Marks -/

section TheoremTwoFiveConnected

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 2 Sharper Pentagon Woodall Export (`planar_sharp_three_separated_marks_woodall_k3`):**
On any connected simple planar triangulation with minimum degree `≥ 5`, `4 ≤ |V|`, no separating
short cycle, `≤ 3` marks at pairwise distance `≥ 5` covering all defective faces, and no bad
chordless pentagon in `M` or its full arc reversal: yields exact 2-of-3 linear orders,
`HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual dijoins, `HasThreeStrongFlips`,
a 3-dijoin packing, AND universal simultaneous 2-dicoloring! -/
theorem planar_sharp_three_separated_marks_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (hmin5 : ∀ u : M.Vertex, 5 ≤ M.vertexDeg u)
    (hV4 : 4 ≤ M.numVertices) (hno4 : NoSeparatingShortCycle M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hnoBadPent : ¬ HasBadChordlessPentagon M S)
    (hnoBadPentRev : ¬ HasBadChordlessPentagon (reorientMap M (fun _ => true)) S) :
    let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := (simple_hloop_hnd hS).1
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  intro hloop
  obtain ⟨⟨col, ord, _, _, hdir, hvote⟩, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    planar_sharp_three_separated_marks_exact_orders_and_dicoloring
      M hconn hP hS htri hmin5 hV4 hno4 S hScard hdist5 hcov hnoBadPent hnoBadPentRev
  obtain ⟨hord, h3fas, hprimal, hdual, hsf, hpack⟩ :=
    woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote
  exact ⟨hord, h3fas, hprimal, hdual, hsf, hpack, ⟨p, fun q hqp => (hq q hqp).1⟩⟩

/-- **Theorem 2 Five-Connected Woodall Export (`planar_fiveConn_three_separated_marks_woodall_k3`):**
On ANY connected simple `5`-connected planar sphere triangulation with at most `3` marks at pairwise
distance `≥ 5` covering all defective faces and satisfying `EveryChordlessMarkPentagonHasOneInteriorSide`:
yields exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual
dijoins, `HasThreeStrongFlips M.dualMultiDigraph`, a 3-dijoin packing, AND universal simultaneous
2-dicoloring! -/
theorem planar_fiveConn_three_separated_marks_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (htri : IsTriangulation M.toCombMap)
    (h5 : IsFiveConnected M.toCombMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 3)
    (hdist5 : PairwiseDistGe M.toCombMap S 5)
    (hcov : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ m ∈ S, FaceIncident M.toCombMap m f)
    (hone : EveryChordlessMarkPentagonHasOneInteriorSide M.toCombMap S) :
    let hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := (simple_hloop_hnd hS).1
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ ed : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src ed)).1 < (ord i (M.tgt ed)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  intro hloop
  obtain ⟨⟨col, ord, _, _, hdir, hvote⟩, ⟨p, _, _, _, _, _, _, hq⟩⟩ :=
    planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring
      M hconn hP hS htri h5 S hScard hdist5 hcov hone
  obtain ⟨hord, h3fas, hprimal, hdual, hsf, hpack⟩ :=
    woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote
  exact ⟨hord, h3fas, hprimal, hdual, hsf, hpack, ⟨p, fun q hqp => (hq q hqp).1⟩⟩

end TheoremTwoFiveConnected

/-! ## Section 4: Theorems 5, 6, 7 — Rooted Marked Triangle & 3-Mark Path / Fork Woodall Exports -/

section TheoremsFiveSixSeven

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem 6 Rooted Marked Triangle Woodall Export
(`planar_rooted_triangle_exact_orders_and_woodall_k3`):**
In ANY connected simple planar oriented map `M` whose defective faces all meet a triangle `{a, b, c}`
(unbounded number of defects!): EVERY exact rooted 3-order profile `rootOrd` on `{a, b, c}` extends
to exact 2-of-3 linear orders of the ENTIRE map `M`, AND yields `HasThreeDisjointFAS`, 3 disjoint
primal FASs, 3 disjoint dual dijoins, `HasThreeStrongFlips M.dualMultiDigraph`, and a 3-dijoin packing! -/
theorem planar_rooted_triangle_exact_orders_and_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a b c : M.Vertex} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h_ab : (M.toDigraph hS).undirAdj a b)
    (h_bc : (M.toDigraph hS).undirAdj b c)
    (h_ca : (M.toDigraph hS).undirAdj c a)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, b, c} : Finset M.Vertex), FaceIncident M.toCombMap v f)
    (rootOrd : Fin 3 → Fin 3 ≃ Fin 3)
    (hex : IsExactTripleOn (fun p q : Fin 3 => (M.toDigraph hS).adj (![a, b, c] p) (![a, b, c] q)) rootOrd) :
    let hloop := isSimpleMap_loopless M hS
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      (∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 => (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
      (∀ (i p q : Fin 3),
        (ord i (![a, b, c] p)).1 < (ord i (![a, b, c] q)).1 ↔ (rootOrd i p).1 < (rootOrd i q).1)) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 := by
  intro hloop
  obtain ⟨col, ord, _, hdir, hvote, hmatch⟩ :=
    planar_rooted_triangle_exact_three_orders_extension
      M hconn hP hS hab hbc hca h_ab h_bc h_ca hdef rootOrd hex
  obtain ⟨_, h3fas, hprimal, hdual, hsf, hpack⟩ :=
    woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote
  exact ⟨⟨ord, hvote, hmatch⟩, h3fas, hprimal, hdual, hsf, hpack⟩

/-- **Theorem 7A Directed 3-Mark Path Woodall Export (`planar_directed_three_path_woodall_k3`):**
In ANY connected simple planar oriented map `M` whose defective faces all meet a directed 3-vertex
path `a → c → b` (with `¬ adj a b`), yields exact 2-of-3 linear orders, `HasThreeDisjointFAS`,
3 disjoint primal FASs, 3 disjoint dual dijoins, `HasThreeStrongFlips`, and a 3-dijoin packing! -/
theorem planar_directed_three_path_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hac : (M.toDigraph hS).adj a c) (hcb : (M.toDigraph hS).adj c b)
    (hno_ab : ¬ (M.toDigraph hS).adj a b)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f) :
    let hloop := isSimpleMap_loopless M hS
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 := by
  intro hloop
  obtain ⟨col, ord, _, hdir, hvote⟩ :=
    planar_directed_three_path_exact_three_orders M hconn hP hS hac_ne hcb_ne hab_ne hac hcb hno_ab hdef
  exact woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote

/-- **Theorem 7B Fork No-Opposite-Two-Step Woodall Export
(`planar_fork_no_opposite_two_step_woodall_k3`):** -/
theorem planar_fork_no_opposite_two_step_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hfork : ((M.toDigraph hS).adj a c ∧ (M.toDigraph hS).adj b c) ∨
             ((M.toDigraph hS).adj c a ∧ (M.toDigraph hS).adj c b))
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f)
    (hno_opp : ∀ labO : M.Vertex → ZMod 3,
      IsCyclicLabeling M.src M.tgt {v | v ∉ ({a, c, b} : Finset M.Vertex)} labO →
      ∀ (j : ZMod 3) (x y : M.Vertex),
        x ∉ ({a, c, b} : Finset M.Vertex) → y ∉ ({a, c, b} : Finset M.Vertex) →
        labO x = j → labO y = j →
        (M.toDigraph hS).adj a x → (M.toDigraph hS).adj x b →
        (M.toDigraph hS).adj b y → (M.toDigraph hS).adj y a → False) :
    let hloop := isSimpleMap_loopless M hS
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 := by
  intro hloop
  obtain ⟨col, ord, _, hdir, hvote⟩ :=
    planar_fork_no_opposite_two_step_exact_three_orders
      M hconn hP hS hac_ne hcb_ne hab_ne hfork hno_ab hdef hno_opp
  exact woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote

/-- **Theorem 7C Fork `≤ 1` Common Neighbor Woodall Export (`planar_fork_le_one_common_woodall_k3`):**
In ANY connected simple planar oriented map `M` whose defective faces all meet a fork (`a → c ← b`
or `a ← c → b` with `¬ undirAdj a b`) where `a` and `b` share at most one ordinary common neighbor,
yields exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual
dijoins, `HasThreeStrongFlips`, and a 3-dijoin packing! -/
theorem planar_fork_le_one_common_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    {a c b : M.Vertex} (hac_ne : a ≠ c) (hcb_ne : c ≠ b) (hab_ne : a ≠ b)
    (hfork : ((M.toDigraph hS).adj a c ∧ (M.toDigraph hS).adj b c) ∨
             ((M.toDigraph hS).adj c a ∧ (M.toDigraph hS).adj c b))
    (hno_ab : ¬ (M.toDigraph hS).undirAdj a b)
    (hle1 : ∀ x₁ x₂ : M.Vertex,
      x₁ ∉ ({a, c, b} : Finset M.Vertex) → x₂ ∉ ({a, c, b} : Finset M.Vertex) →
      (M.toDigraph hS).undirAdj a x₁ → (M.toDigraph hS).undirAdj b x₁ →
      (M.toDigraph hS).undirAdj a x₂ → (M.toDigraph hS).undirAdj b x₂ → x₁ = x₂)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      ∃ v ∈ ({a, c, b} : Finset M.Vertex), FaceIncident M.toCombMap v f) :
    let hloop := isSimpleMap_loopless M hS
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    (∃ F : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧ (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (∃ J : Fin 3 → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧ (∀ i j, i ≠ j → Disjoint (J i) (J j))) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 := by
  intro hloop
  obtain ⟨col, ord, _, hdir, hvote⟩ :=
    planar_fork_le_one_common_exact_three_orders
      M hconn hP hS hac_ne hcb_ne hab_ne hfork hno_ab hle1 hdef
  exact woodall_package_of_exact_orders M hconn hP hloop col ord hdir hvote

end TheoremsFiveSixSeven

end DATG.Targets.Woodall.MarkedRegions

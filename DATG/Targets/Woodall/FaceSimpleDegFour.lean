/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MultidigraphFasd
import DATG.Core.PlanarDuality
import DATG.Targets.Woodall.ExactK3
import DATG.Targets.Woodall.Rank4And5
import DATG.Targets.Woodall.TwoFaces

/-!
# DATG.Targets.Woodall.FaceSimpleDegFour — Unconditional Planar Woodall `k = 3` for Face-Simple-Degree `≤ 4`

Fuses Sovereign Core Engine `#74` (`DATG.Core.MultidigraphFasd`) with exact `90°`-CW planar
cut–cycle duality (`DATG.Core.PlanarDuality`) and the strong-flips / dijoin-packing bridges in
`DATG.Targets.Woodall` to prove **Unconditional Planar Woodall `k = 3`** for every connected
loopless plane multidigraph with `τ_dc ≥ 3` whose faces each border at most `4` distinct
neighboring faces (covering all plane sub-quadrangulations, with arbitrary parallel-arc
multiplicities, unbounded dicut rank `ρ`, and unbounded imbalanced vertices):

1. **Neighboring Faces & Sub-Quadrangulation Domination (`Section 1`):**
   - `neighborFaces`, `faceSimpleDeg`, and `faceSimpleDeg_le_faceDeg`.
2. **Primal Exact 3-Orders & Full 6-Part Woodall `k = 3` Package (`Section 2`):**
   - `planar_simpleMaxDeg_le_four_woodall_package`: for any connected planar loopless digon-free
     `OrientedCombMap` of underlying simple max total degree `≤ 4`, proves exact 2-of-3 linear
     orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint dual dijoins,
     `HasThreeStrongFlips M.dualMultiDigraph`, `HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3`,
     and `HasDicut → 3 ≤ nuDJ`.
3. **Cut-Side Unconditional Planar Woodall `k = 3` (`Section 3`):**
   - `invDualOrientedMap`: exact inverse plane dual (`dir' d = !G.dir d`) matching `G`'s arc
     directions without reversal.
   - `planar_woodall_k3_of_faceSimpleDeg_le_four`: for every connected loopless plane multidigraph
     `G` with minimum dicut `≥ 3` and `∀ f : G.Face, faceSimpleDeg G.toCombMap f ≤ 4`, proves
     `HasThreeStrongFlips`, `HasDijoinPacking _ (fun _ => 1) 3`, 3 pairwise arc-disjoint feedback
     arc sets on the inverse dual, `HasDicut → 3 ≤ nuDJ`, and `tauDC = 3 → nuDJ = 3`.
   - `planar_subquadrangulation_woodall_k3`: immediate corollary for all plane sub-quadrangulations
     (`∀ f : G.Face, G.faceDeg f ≤ 4`).
-/

namespace DATG.Targets.Woodall.FaceSimpleDegFour

open scoped BigOperators Classical
open DATG.Core.CutFlow
open DATG.Core.LucchesiYounger
open DATG.Core.DirectedConnectivity
open DATG.Core.PlanarDuality
open DATG.Core.BoundedDegreeFasd
open DATG.Core.MultidigraphFasd
open DATG.Targets.Woodall.ExactK3
open DATG.Targets.Woodall.Rank4And5
open DATG.Targets.Woodall.TwoFaces

/-! ## Section 1: Distinct Neighboring Faces & Sub-Quadrangulation Bound -/

section NeighborFaces

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Distinct neighboring faces of a face `f` in a combinatorial map `G`: all faces `f' ≠ f`
sharing at least one edge (dart pair `{d, α d}`) with `f`. -/
noncomputable def neighborFaces (G : CombMap D) (f : G.Face) : Finset G.Face :=
  Finset.univ.filter fun f' => f' ≠ f ∧ ∃ d : D, G.faceOf d = f ∧ G.faceOf (G.α d) = f'

theorem mem_neighborFaces {G : CombMap D} {f f' : G.Face} :
    f' ∈ neighborFaces G f ↔ f' ≠ f ∧ ∃ d : D, G.faceOf d = f ∧ G.faceOf (G.α d) = f' := by
  simp [neighborFaces]

/-- Face-simple degree of a face `f`: the number of distinct neighboring faces bordering `f`. -/
noncomputable def faceSimpleDeg (G : CombMap D) (f : G.Face) : ℕ :=
  (neighborFaces G f).card

/-- Every face borders at most as many distinct neighboring faces as its face degree (length). -/
theorem faceSimpleDeg_le_faceDeg (G : CombMap D) (f : G.Face) :
    faceSimpleDeg G f ≤ G.faceDeg f := by
  unfold faceSimpleDeg neighborFaces CombMap.faceDeg orbitSize
  let dartsOf : Finset D := Finset.univ.filter fun d => G.faceOf d = f
  have hsub : (Finset.univ.filter fun f' : G.Face =>
      f' ≠ f ∧ ∃ d : D, G.faceOf d = f ∧ G.faceOf (G.α d) = f') ⊆
      dartsOf.image (fun d => G.faceOf (G.α d)) := by
    intro f' hf'
    rcases (Finset.mem_filter.mp hf').2 with ⟨_, d, hd1, hd2⟩
    exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd1⟩, hd2⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The inverse plane dual of an oriented combinatorial map `G`: underlying dual combinatorial map
`G.toCombMap.dualMap` with reversed dart direction `!G.dir d`, so that the dual of `invDualOrientedMap G`
matches `G` with zero arc reversal. -/
def invDualOrientedMap (G : OrientedCombMap D) : OrientedCombMap D where
  toCombMap := G.toCombMap.dualMap
  dir := fun d => !G.dir d
  dir_α := fun d => by
    change (!G.dir (G.α d)) = !(!G.dir d)
    rw [G.dir_α]

end NeighborFaces

/-! ## Section 2: Primal Degree-4 Woodall `k = 3` Package -/

section PrimalPackage

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Upgrade an exact 3-order + 3-way partition witness on a connected planar map `M` to the full
Woodall `k = 3` package (exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs,
3 disjoint dual dijoins, `HasThreeStrongFlips`, `HasDijoinPacking`, and `HasDicut → 3 ≤ nuDJ`). -/
private lemma woodall_package_of_exact_orders_local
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
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (HasDicut M.dualMultiDigraph → 3 ≤ nuDJ M.dualMultiDigraph (fun _ => 1)) := by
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
  have hpack : HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 :=
    hasDijoinPacking_three_of_strongFlips _ hsf
  exact ⟨⟨ord, hvote⟩, h3fas, hprimal, hdual, hsf, hpack, fun hD => (le_nuDJ_iff hD).mpr hpack⟩

/-- Transport `HasThreeStrongFlips` across a `MultiDigraph` isomorphism `(eV, eA)`. -/
private lemma hasThreeStrongFlips_of_iso {V₁ A₁ V₂ A₂ : Type*}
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

/-- **Primal Planar Degree-4 Woodall `k = 3` Package (`planar_simpleMaxDeg_le_four_woodall_package`):**
For ANY connected planar loopless digon-free `OrientedCombMap M` (allowing arbitrary parallel
same-direction arcs!) whose underlying simple digraph has maximum total degree `≤ 4`:
produces exact 2-of-3 linear orders, `HasThreeDisjointFAS`, 3 disjoint primal FASs, 3 disjoint
dual dijoins, `HasThreeStrongFlips M.dualMultiDigraph`, a 3-dijoin packing, and `3 ≤ nuDJ`
whenever `M.dualMultiDigraph` has a dicut. -/
theorem planar_simpleMaxDeg_le_four_woodall_package
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (hΔ : maxTotalDegLe (underlyingSimpleDigraph (orientedToMultiDigraph M hloop)) 4) :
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
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (HasDicut M.dualMultiDigraph → 3 ≤ nuDJ M.dualMultiDigraph (fun _ => 1)) := by
  obtain ⟨col, ord, hdir, hvote⟩ :=
    orientedCombMap_exact_three_orders_of_simpleMaxDeg_le_four M hloop hnd hΔ
  exact woodall_package_of_exact_orders_local M hconn hP hloop col ord hdir hvote

end PrimalPackage

/-! ## Section 3: Cut-Side Unconditional Planar Woodall `k = 3` (Face-Simple-Degree `≤ 4`) -/

section CutSideClosure

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Unconditional Planar Woodall `k = 3` for Face-Simple-Degree `≤ 4`
(`planar_woodall_k3_of_faceSimpleDeg_le_four`):**
For EVERY connected loopless plane multidigraph `G : OrientedCombMap D` (allowing arbitrary
parallel arcs, unbounded dicut rank `ρ`, and unbounded imbalanced vertices!) such that:
1. every dicut of `orientedToMultiDigraph G hG_loop` has cardinality at least `3` (`τ_dc ≥ 3`), and
2. every face `f : G.Face` borders at most `4` distinct neighboring faces (`faceSimpleDeg G f ≤ 4`),

we obtain:
- `HasThreeStrongFlips (orientedToMultiDigraph G hG_loop)` (3 pairwise arc-disjoint strong flips),
- `HasDijoinPacking (orientedToMultiDigraph G hG_loop) (fun _ => 1) 3` (3 pairwise arc-disjoint dijoins),
- `HasThreeDisjointFAS` on the inverse dual `invDualOrientedMap G` (3 pairwise arc-disjoint dual FASs),
- `HasDicut (orientedToMultiDigraph G hG_loop) → 3 ≤ nuDJ (orientedToMultiDigraph G hG_loop) (fun _ => 1)`, and
- exact Woodall equality `nuDJ = 3` whenever `tauDC = 3`! -/
theorem planar_woodall_k3_of_faceSimpleDeg_le_four
    (G : OrientedCombMap D) (hconn : G.numComps = 1) (hP : G.IsPlanarMap)
    (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e)
    (hmin_dicut : ∀ U : Finset G.Vertex,
      IsDicutShore (orientedToMultiDigraph G hG_loop) U →
      3 ≤ (outArcs (orientedToMultiDigraph G hG_loop) U).card)
    (hface : ∀ f : G.Face, faceSimpleDeg G.toCombMap f ≤ 4) :
    HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) ∧
    HasDijoinPacking (orientedToMultiDigraph G hG_loop) (fun _ => 1) 3 ∧
    (∃ F : Fin 3 → Finset (invDualOrientedMap G).FwdDarts,
      (∀ i, (invDualOrientedMap G).IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (HasDicut (orientedToMultiDigraph G hG_loop) →
      3 ≤ nuDJ (orientedToMultiDigraph G hG_loop) (fun _ => 1)) ∧
    (HasDicut (orientedToMultiDigraph G hG_loop) →
      tauDC (orientedToMultiDigraph G hG_loop) (fun _ => 1) = 3 →
      nuDJ (orientedToMultiDigraph G hG_loop) (fun _ => 1) = 3) := by
  let M : OrientedCombMap D := invDualOrientedMap G
  have hM_conn : M.numComps = 1 := (G.toCombMap.dualMap_numComps_eq).trans hconn
  have hM_P : M.IsPlanarMap := (G.toCombMap.dualMap_isPlanar_iff).mpr hP
  -- Exact intertwining of `G.σ` and `M.φ` by `G.α`.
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
  -- Canonical vertex-to-dual-face bijection `eV : G.Vertex ≃ M.Face`.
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
  -- Canonical arc bijection `eA : G.FwdDarts ≃ M.FwdDarts`.
  let eA : G.FwdDarts ≃ M.FwdDarts :=
    { toFun := fun e => ⟨G.α e.1, by simp [M, invDualOrientedMap, G.dir_α, e.2]⟩
      invFun := fun e' => ⟨G.α e'.1, by
        have h := e'.2; simp only [M, invDualOrientedMap, Bool.not_eq_true'] at h
        rw [G.dir_α, h]; rfl⟩
      left_inv := fun e => Subtype.ext (G.α_invol e.1)
      right_inv := fun e' => Subtype.ext (G.α_invol e'.1) }
  have hface_src : ∀ e : G.FwdDarts, M.faceOf (eA e).1 = eV (G.src e) := fun _ => rfl
  have hface_tgt : ∀ e : G.FwdDarts, M.faceOf (M.α (eA e).1) = eV (G.tgt e) := fun _ => rfl
  -- Non-bridge bijection `eA_nb : G.FwdDarts ≃ M.NonBridgeDarts`.
  have hM_nb : ∀ e' : M.FwdDarts, M.faceOf e'.1 ≠ M.faceOf (M.α e'.1) := fun e' => by
    have heq : e' = eA (eA.symm e') := (eA.apply_symm_apply e').symm
    rw [heq, hface_src, hface_tgt]
    intro h; exact hG_loop (eA.symm e') (eV.injective h)
  let eA_nb : G.FwdDarts ≃ M.NonBridgeDarts :=
    { toFun := fun e => ⟨eA e, hM_nb (eA e)⟩
      invFun := fun e' => eA.symm e'.1
      left_inv := fun e => eA.symm_apply_apply e
      right_inv := fun e' => Subtype.ext (eA.apply_symm_apply e'.1) }
  -- Every dual dicut of `M` pulls back to a dicut of `G` of the exact same size `≥ 3`.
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
  -- Deduce `M` is loopless and digon-free from `τ_dc(G) ≥ 3` via `exists_dual_dicut_of_simple_dicycle`.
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
  have hM_nd : NoDigons (orientedToMultiDigraph M hM_loop) := by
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
      have h1' : M.src e₁ = M.tgt e₂ := h1
      have h2' : M.tgt e₁ = M.src e₂ := h2
      have hne_sv : M.src e₁ ≠ M.src e₂ := fun h => hM_loop e₂ (h.symm.trans h1')
      refine ⟨⟨⟨e₁, Finset.mem_insert_self ..⟩, fun v => by rw [hout, hin, h1', h2']; omega⟩,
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
          _ ≤ C'.card := Finset.card_le_card
              (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hyC⟩)
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne12]; exact hcard_ge2)
    obtain ⟨U, hU, hUout⟩ := M.exists_dual_dicut_of_simple_dicycle hM_conn hM_P hsimp
    have h3 := hdual_dicut_ge3 U hU
    rw [hUout, Finset.card_pair hne12] at h3
    omega
  -- Check `maxTotalDegLe (underlyingSimpleDigraph (orientedToMultiDigraph M hM_loop)) 4`!
  -- Note `M.Vertex` is definitionally `G.Face` (`G.toCombMap.dualMap.Vertex = Orbit G.φ = G.Face`)!
  have hM_Δ4 : maxTotalDegLe (underlyingSimpleDigraph (orientedToMultiDigraph M hM_loop)) 4 := by
    intro f
    let DM := underlyingSimpleDigraph (orientedToMultiDigraph M hM_loop)
    have hDM_O : DM.IsOriented := underlyingSimpleDigraph_isOriented hM_nd
    have hdisj : Disjoint (Finset.univ.filter fun u => DM.adj f u)
        (Finset.univ.filter fun u => DM.adj u f) :=
      Finset.disjoint_filter.mpr fun u _ h1 h2 => hDM_O f u h1 h2
    have hsub : (Finset.univ.filter fun u => DM.adj f u) ∪
        (Finset.univ.filter fun u => DM.adj u f) ⊆ neighborFaces G.toCombMap f := by
      intro f' hf'
      rw [Finset.mem_union] at hf'
      refine mem_neighborFaces.mpr ?_
      rcases hf' with hf1 | hf2
      · obtain ⟨e', hs, ht⟩ := (Finset.mem_filter.mp hf1).2
        refine ⟨fun heq => hM_loop e' (hs.trans (heq.symm.trans ht.symm)),
          e'.1, hs, ht⟩
      · obtain ⟨e', hs, ht⟩ := (Finset.mem_filter.mp hf2).2
        refine ⟨fun heq => hM_loop e' (hs.trans (heq.trans ht.symm)),
          G.α e'.1, ht, ?_⟩
        rw [G.α_invol]
        exact hs
    have htot_le : totalDeg DM f ≤ faceSimpleDeg G.toCombMap f := by
      change (Finset.univ.filter fun u => DM.adj f u).card +
        (Finset.univ.filter fun u => DM.adj u f).card ≤ (neighborFaces G.toCombMap f).card
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hsub
    exact htot_le.trans (hface f)
  -- Invoke `planar_simpleMaxDeg_le_four_woodall_package` on `M` and transport `HasThreeStrongFlips` to `G`!
  obtain ⟨_, _, hprimal_fas, _, hsfM, _, _⟩ :=
    planar_simpleMaxDeg_le_four_woodall_package M hM_conn hM_P hM_loop hM_nd hM_Δ4
  have hsfG : HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) :=
    hasThreeStrongFlips_of_iso (orientedToMultiDigraph G hG_loop) M.dualMultiDigraph
      eV eA_nb hface_src hface_tgt hsfM
  have hpackG : HasDijoinPacking (orientedToMultiDigraph G hG_loop) (fun _ => 1) 3 :=
    hasDijoinPacking_three_of_strongFlips _ hsfG
  refine ⟨hsfG, hpackG, hprimal_fas, fun hD => (le_nuDJ_iff hD).mpr hpackG, fun hD htau => ?_⟩
  exact le_antisymm (htau ▸ weak_duality (fun _ => 1) hD) ((le_nuDJ_iff hD).mpr hpackG)

/-- **Corollary — Unconditional Planar Woodall `k = 3` for All Plane Sub-Quadrangulations
(`planar_subquadrangulation_woodall_k3`):**
Every connected loopless plane multidigraph `G` with `τ_dc ≥ 3` whose faces all have length `≤ 4`
(allowing arbitrary parallel arcs, unbounded dicut rank `ρ`, and unbounded imbalanced vertices)
satisfies `HasThreeStrongFlips`, admits 3 pairwise arc-disjoint dijoins (`HasDijoinPacking _ 1 3`),
and satisfies `3 ≤ nuDJ` (with exact equality `nuDJ = 3` when `tauDC = 3`). -/
theorem planar_subquadrangulation_woodall_k3
    (G : OrientedCombMap D) (hconn : G.numComps = 1) (hP : G.IsPlanarMap)
    (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e)
    (hmin_dicut : ∀ U : Finset G.Vertex,
      IsDicutShore (orientedToMultiDigraph G hG_loop) U →
      3 ≤ (outArcs (orientedToMultiDigraph G hG_loop) U).card)
    (hquad : ∀ f : G.Face, G.faceDeg f ≤ 4) :
    HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) ∧
    HasDijoinPacking (orientedToMultiDigraph G hG_loop) (fun _ => 1) 3 ∧
    (∃ F : Fin 3 → Finset (invDualOrientedMap G).FwdDarts,
      (∀ i, (invDualOrientedMap G).IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ∧
    (HasDicut (orientedToMultiDigraph G hG_loop) →
      3 ≤ nuDJ (orientedToMultiDigraph G hG_loop) (fun _ => 1)) ∧
    (HasDicut (orientedToMultiDigraph G hG_loop) →
      tauDC (orientedToMultiDigraph G hG_loop) (fun _ => 1) = 3 →
      nuDJ (orientedToMultiDigraph G hG_loop) (fun _ => 1) = 3) :=
  planar_woodall_k3_of_faceSimpleDeg_le_four G hconn hP hG_loop hmin_dicut
    (fun f => (faceSimpleDeg_le_faceDeg G.toCombMap f).trans (hquad f))

end CutSideClosure

end DATG.Targets.Woodall.FaceSimpleDegFour

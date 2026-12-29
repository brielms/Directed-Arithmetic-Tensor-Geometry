/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MapPeriods
import DATG.Targets.Woodall.ExactK3
import DATG.Targets.Woodall.Rank4And5
import Mathlib.Tactic

/-!
# DATG.Targets.Woodall.TwoFaces — Two-Mark & Two-Face Exact Woodall `k = 3`, Strong Flips & Separated-Mark Exports

Public Woodall-target exports built directly on `DATG.Core.MapPeriods`,
`DATG.Core.SignedTraversal`, `DATG.Core.OrientationBalance`, `DATG.Targets.Woodall.ExactK3`, and
`DATG.Targets.Woodall.Rank4And5`:

1. **`hasThreeStrongFlips_dualMultiDigraph_of_exact_orders`:**
   Any 3-way arc partition of a connected oriented combinatorial map whose 3 single-class reversals
   are linearly ordered induces `HasThreeStrongFlips M.dualMultiDigraph` (and hence a 3-dijoin
   packing via `hasDijoinPacking_three_of_strongFlips`).
2. **`planar_two_mark_exact_three_orders_and_fas` (Theorem I(1)):**
   On any connected planar loopless digon-free oriented map (allowing parallel same-direction arcs)
   whose defective faces (`¬ (3 ∣ faceLoad M f)`) are all incident with a set `S` of `≤ 2`
   vertices: produces exact 2-of-3 majority linear orders, `HasThreeDisjointFAS`, 3 disjoint primal
   FASs, 3 disjoint dual dijoins, `HasThreeStrongFlips M.dualMultiDigraph`, and a 3-dijoin packing.
3. **`planar_two_faces_three_strong_flips_and_woodall_k3` (Theorem I(3) — Cut-Side Dual Theorem):**
   For ANY connected loopless plane multidigraph `G` whose every dicut has size `≥ 3` and whose
   nonzero `mod 3` net-degree imbalance vertices lie on the union of **two arbitrary faces**,
   proves `HasThreeStrongFlips` AND a 3-dijoin packing (`HasDijoinPacking _ (fun _ => 1) 3`),
   using the exact inverse plane dual (`dir' d = !G.dir d`) with zero arc reversal.
4. **`planar_separated_marks_exact_three_orders_and_strong_flips` & `planar_dist_three_marks_woodall_k3`
   (Theorem II Woodall Exports):**
   Full Woodall exports (exact 2-of-3 linear orders, `HasThreeDisjointFAS`, `HasThreeStrongFlips`,
   3 disjoint dijoins, and simultaneous 2-dicoloring) for separated mark sets (`K ≥ 3 t` and
   pairwise graph distance `≥ 3`).
-/

namespace DATG.Targets.Woodall.TwoFaces

open scoped BigOperators Classical
open DATG.Core.CutFlow
open DATG.Core.LucchesiYounger
open DATG.Core.DirectedConnectivity
open DATG.Core.PlanarDuality
open DATG.Core.SignedTraversal
open DATG.Core.MapPeriods
open DATG.Targets.Woodall.ExactK3
open DATG.Targets.Woodall.Rank4And5

section StrongFlipsBridge

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Dual Strong-Flips Bridge:**
Given a 3-way partition `col : M.FwdDarts → Fin 3` of a connected oriented map `M` together with
three linear orders reversing exactly class `i` in order `i`, `M.dualMultiDigraph` possesses three
pairwise arc-disjoint strong flips (`HasThreeStrongFlips M.dualMultiDigraph`). -/
theorem hasThreeStrongFlips_dualMultiDigraph_of_exact_orders
    (M : OrientedCombMap D) (hconn : M.numComps = 1)
    (col : M.FwdDarts → Fin 3)
    (ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex))
    (hdir : ∀ (i : Fin 3) (e : M.FwdDarts),
      if col e = i then (ord i (M.tgt e)).1 < (ord i (M.src e)).1
      else (ord i (M.src e)).1 < (ord i (M.tgt e)).1) :
    HasThreeStrongFlips M.dualMultiDigraph := by
  let F : Fin 3 → Finset M.NonBridgeDarts := fun i =>
    Finset.univ.filter fun e => col e.1 = i
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (F i) (F j) := fun i j hij =>
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hij (h1.symm.trans h2)
  have hcov : F 0 ∪ F 1 ∪ F 2 = Finset.univ := by
    ext e
    simp only [F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hcases : col e.1 = 0 ∨ col e.1 = 1 ∨ col e.1 = 2 := by
      generalize col e.1 = x; fin_cases x <;> simp
    tauto
  have hstrong : ∀ i : Fin 3,
      IsStrongReorientation M.dualMultiDigraph (fun e => decide (e ∈ F i)) := by
    intro i U hUne hUnu
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let flipI : M.FwdDarts → Bool := fun e => decide (col e = i)
    let Mi : OrientedCombMap D := reorientMap M flipI
    let W : Finset M.Face := Uᶜ
    have hWne : W.Nonempty := by
      obtain ⟨f, hf⟩ := exists_not_mem_of_ne_univ hUnu
      exact ⟨f, Finset.mem_compl.mpr hf⟩
    have hWnu : W ≠ Finset.univ := fun h => by
      obtain ⟨f, hf⟩ := hUne
      exact Finset.mem_compl.mp (show f ∈ W from h ▸ Finset.mem_univ f) hf
    have hWin : Mi.dualInDarts W = ∅ := by
      ext e'
      simp only [OrientedCombMap.dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      change M.faceOf e'.1 ∉ Uᶜ at h1
      change M.faceOf (M.α e'.1) ∈ Uᶜ at h2
      simp only [Finset.mem_compl, not_not] at h1 h2
      let e := (reorientFwdEquiv M flipI).symm e'
      have heq : e' = reorientFwdEquiv M flipI e := ((reorientFwdEquiv M flipI).apply_symm_apply e').symm
      rw [heq, reorientFwdEquiv_faceOf] at h1
      rw [heq, reorientFwdEquiv_faceOf_α] at h2
      have hnb : M.faceOf e.1 ≠ M.faceOf (M.α e.1) := by
        by_cases hc : col e = i
        · have hf : flipI e = true := decide_eq_true hc
          simp only [hf, ↓reduceIte] at h1 h2
          intro hfeq; exact h2 (hfeq ▸ h1)
        · have hf : flipI e = false := decide_eq_false hc
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1 h2
          intro hfeq; exact h2 (hfeq ▸ h1)
      let enb : M.NonBridgeDarts := ⟨e, hnb⟩
      have hmem_out : enb ∈ outArcs (reorient M.dualMultiDigraph (fun x => decide (x ∈ F i))) U := by
        rw [mem_outArcs]
        by_cases hc : col e = i
        · have hmemF : decide (enb ∈ F i) = true := by simp [F, enb, hc]
          have hf : flipI e = true := decide_eq_true hc
          simp only [hf, ↓reduceIte] at h1 h2
          simp only [reorient, hmemF, ↓reduceIte, OrientedCombMap.dualMultiDigraph]
          exact ⟨h1, h2⟩
        · have hmemF : decide (enb ∈ F i) = false := by simp [F, enb, hc]
          have hf : flipI e = false := decide_eq_false hc
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h1 h2
          simp only [reorient, hmemF, Bool.false_eq_true, ↓reduceIte, OrientedCombMap.dualMultiDigraph]
          exact ⟨h1, h2⟩
      rw [hemp] at hmem_out
      exact Finset.notMem_empty _ hmem_out
    have hCdc : Mi.IsDicycle (Mi.dualOutDarts W) := Mi.dual_dicut_is_dicycle hconn ⟨hWne, hWnu, hWin⟩
    let C := Mi.dualOutDarts W
    have hlt_all : ∀ e' ∈ C, (ord i (Mi.src e')).1 < (ord i (Mi.tgt e')).1 := by
      intro e' _
      let e := (reorientFwdEquiv M flipI).symm e'
      have heq : e' = reorientFwdEquiv M flipI e := ((reorientFwdEquiv M flipI).apply_symm_apply e').symm
      rw [heq, reorientFwdEquiv_src, reorientFwdEquiv_tgt]
      have hd := hdir i e
      by_cases hc : col e = i
      · have hf : flipI e = true := decide_eq_true hc
        simp only [hc, hf, ↓reduceIte] at hd ⊢; exact hd
      · have hf : flipI e = false := decide_eq_false hc
        simp only [hc, hf, Bool.false_eq_true, ↓reduceIte] at hd ⊢; exact hd
    let S_tgt : Finset M.Vertex := C.image Mi.tgt
    have hSne : S_tgt.Nonempty := hCdc.1.image Mi.tgt
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S_tgt (fun x => (ord i x).1) hSne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp hvS
    have hin_pos : 0 < Mi.inDegC C (Mi.tgt a₀) :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, rfl⟩⟩
    have hout_pos : 0 < Mi.outDegC C (Mi.tgt a₀) := by rw [hCdc.2]; exact hin_pos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hout_pos
    rcases Finset.mem_filter.mp hb with ⟨hbC, hbsrc⟩
    have hle : (ord i (Mi.tgt b)).1 ≤ (ord i (Mi.tgt a₀)).1 :=
      hvmax (Mi.tgt b) (Finset.mem_image.mpr ⟨b, hbC, rfl⟩)
    have hlt := hlt_all b hbC
    rw [hbsrc] at hlt
    omega
  exact ⟨F 0, F 1, F 2, hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 1 2 (by decide),
    hcov, hstrong 0, hstrong 1, hstrong 2⟩

/-- Helper: transport `HasThreeStrongFlips` across a `MultiDigraph` isomorphism `(eV, eA)`. -/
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
    Finset.disjoint_filter.mpr fun a _ h1 h2 => Finset.disjoint_left.mp hd h1 h2
  have hpull_strong : ∀ F : Finset A₂,
      IsStrongReorientation D₂ (fun a => decide (a ∈ F)) →
      IsStrongReorientation D₁ (fun a => decide (a ∈ pull F)) := by
    intro F hF U hUne hUnu
    let U₂ : Finset V₂ := U.image eV
    have hU₂ne : U₂.Nonempty := hUne.image eV
    have hU₂nu : U₂ ≠ Finset.univ := fun h => by
      obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUnu
      have hm : eV v ∈ U₂ := h ▸ Finset.mem_univ (eV v)
      obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hm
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

end StrongFlipsBridge

/-! ## Section 1: Theorem I(1) — Two-Mark Exact 3-Orders, 3-FAS & Dual Woodall `k = 3` -/

section TheoremIPrimal

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem I(1) (`planar_two_mark_exact_three_orders_and_fas`):**
On any connected planar loopless digon-free oriented map (allowing parallel same-direction arcs)
whose defective faces (`¬ (3 ∣ faceLoad M f)`) are all incident with a vertex set `S` of size `≤ 2`:
1. there exist 3 linear orders giving every arc **exactly 2** forward votes,
2. `HasThreeDisjointFAS (orientedToMultiDigraph M hloop)`,
3. 3 pairwise edge-disjoint primal FASs and 3 pairwise edge-disjoint dual dijoins,
4. `HasThreeStrongFlips M.dualMultiDigraph` and `HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3`. -/
theorem planar_two_mark_exact_three_orders_and_fas
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (S : Finset M.Vertex) (hS : S.card ≤ 2)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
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
    planar_two_mark_exact_three_dag_flips M hconn hP hloop hnd S hS hdef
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

end TheoremIPrimal

/-! ## Section 2: Theorem I(3) — Cut-Side Two-Face Strong Flips & Woodall `k = 3` -/

section TheoremICutSide

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem I(3) (`planar_two_faces_three_strong_flips_and_woodall_k3`):**
For ANY connected loopless plane multidigraph `G : OrientedCombMap D` (allowing parallel arcs) such
that:
1. every dicut of `G` has cardinality at least `3`, and
2. every vertex `v` whose net-degree imbalance `outDeg(v) - inDeg(v)` is nonzero modulo `3` is
   incident with at least one of two arbitrary faces `f₁, f₂ : G.Face`,

`orientedToMultiDigraph G hG_loop` possesses **three pairwise arc-disjoint strong flips**
(`HasThreeStrongFlips`) AND an unweighted **3-dijoin packing** (`HasDijoinPacking _ (fun _ => 1) 3`)! -/
theorem planar_two_faces_three_strong_flips_and_woodall_k3
    (G : OrientedCombMap D) (hconn : G.numComps = 1) (hP : G.IsPlanarMap)
    (hG_loop : ∀ e : G.FwdDarts, G.src e ≠ G.tgt e)
    (hmin_dicut : ∀ U : Finset G.Vertex,
      IsDicutShore (orientedToMultiDigraph G hG_loop) U →
      3 ≤ (outArcs (orientedToMultiDigraph G hG_loop) U).card)
    (f₁ f₂ : G.Face)
    (hdef : ∀ v : G.Vertex,
      ¬ ((3 : ℤ) ∣
        ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
        ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ)) →
      FaceIncident G.toCombMap v f₁ ∨ FaceIncident G.toCombMap v f₂) :
    HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) ∧
    HasDijoinPacking (orientedToMultiDigraph G hG_loop) (fun _ => 1) 3 := by
  -- Inverse plane dual `M`: `toCombMap := G.dualMap`, `dir d := !G.dir d` (exact orientation match!).
  let M : OrientedCombMap D :=
    { toCombMap := G.toCombMap.dualMap
      dir := fun d => !G.dir d
      dir_α := fun d => by
        change (!G.dir (G.α d)) = !(!G.dir d)
        rw [G.dir_α] }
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
  -- Canonical edge bijection `eA : G.FwdDarts ≃ M.FwdDarts`.
  let eA : G.FwdDarts ≃ M.FwdDarts :=
    { toFun := fun e => ⟨G.α e.1, by simp [M, G.dir_α, e.2]⟩
      invFun := fun e' => ⟨G.α e'.1, by
        have h := e'.2; simp only [M, Bool.not_eq_true'] at h
        rw [G.dir_α, h]; rfl⟩
      left_inv := fun e => Subtype.ext (G.α_invol e.1)
      right_inv := fun e' => Subtype.ext (G.α_invol e'.1) }
  have hface_src : ∀ e : G.FwdDarts, M.faceOf (eA e).1 = eV (G.src e) := fun _ => rfl
  have hface_tgt : ∀ e : G.FwdDarts, M.faceOf (M.α (eA e).1) = eV (G.tgt e) := fun e => by
    change M.faceOf (G.α (G.α e.1)) = M.faceOf (G.α (G.α e.1))
    rfl
  -- Exact non-bridge bijection `eA_nb : G.FwdDarts ≃ M.NonBridgeDarts`.
  have hM_nb : ∀ e' : M.FwdDarts, M.faceOf e'.1 ≠ M.faceOf (M.α e'.1) := fun e' => by
    have heq : e' = eA (eA.symm e') := (eA.apply_symm_apply e').symm
    rw [heq, hface_src, hface_tgt]
    intro h; exact hG_loop (eA.symm e') (eV.injective h)
  let eA_nb : G.FwdDarts ≃ M.NonBridgeDarts :=
    { toFun := fun e => ⟨eA e, hM_nb (eA e)⟩
      invFun := fun e' => eA.symm e'.1
      left_inv := fun e => eA.symm_apply_apply e
      right_inv := fun e' => Subtype.ext (eA.apply_symm_apply e'.1) }
  have hnb_src : ∀ e : G.FwdDarts, M.dualMultiDigraph.src (eA_nb e) = eV (G.src e) := hface_src
  have hnb_tgt : ∀ e : G.FwdDarts, M.dualMultiDigraph.tgt (eA_nb e) = eV (G.tgt e) := hface_tgt
  -- Helper: any dual dicut shore `U : Finset M.Face` of `M` pulls back to a dicut of `G` of exact same size!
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
  -- Deduce `M` is loopless and digon-free from `hdual_dicut_ge3` + `exists_dual_dicut_of_simple_dicycle`!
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
        by_cases ha : M.src e₁ = v <;> by_cases hb : M.src e₂ = v
        · simp [ha, hb, Finset.card_pair hne12]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      have hin : ∀ v : M.Vertex, M.inDegC ({e₁, e₂} : Finset M.FwdDarts) v =
          (if M.tgt e₁ = v then 1 else 0) + (if M.tgt e₂ = v then 1 else 0) := fun v => by
        unfold OrientedCombMap.inDegC
        rw [Finset.filter_insert, Finset.filter_singleton]
        by_cases ha : M.tgt e₁ = v <;> by_cases hb : M.tgt e₂ = v
        · simp [ha, hb, Finset.card_pair hne12]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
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
  -- Check `faceLoad M (eV v) = outDeg_G v + 2 * inDeg_G v`!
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
  -- Check `FaceIncident G.toCombMap v f → FaceIncident M.toCombMap f (eV v)` (note `M.Vertex = G.Face`!).
  have hinc_dual : ∀ (v : G.Vertex) (f : G.Face),
      FaceIncident G.toCombMap v f → FaceIncident M.toCombMap (f : M.Vertex) (eV v) := by
    rintro v f ⟨x, hvx, hfx⟩
    refine ⟨G.α (G.σ x), ?_, ?_⟩
    · change G.faceOf (G.α (G.σ x)) = f
      exact (G.faceOf_α_σ x).trans hfx
    · have h1 : eV v = M.faceOf (G.α x) := by rw [← hvx]; rfl
      rw [h1]
      exact orbitOf_eq_iff.mpr ((hsc_iff (G.σ x) x).mpr (sameCycle_apply G.σ x).symm)
  -- Apply Master Core Theorem I to `M` with `S := {f₁, f₂}`!
  let S : Finset M.Vertex := {(f₁ : M.Vertex), (f₂ : M.Vertex)}
  have hS_card : S.card ≤ 2 := Finset.card_le_two
  have hM_def : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ u ∈ S, FaceIncident M.toCombMap u f := by
    intro f hndvd
    let v := eV.symm f
    have hfv : f = eV v := (eV.apply_symm_apply f).symm
    rw [hfv] at hndvd ⊢
    have hndvdZ : ¬ ((3 : ℤ) ∣
        ((Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card : ℤ) -
        ((Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card : ℤ)) := by
      rintro ⟨k, hk⟩
      apply hndvd
      rw [hload_eq v]
      let a := (Finset.univ.filter fun e : G.FwdDarts => G.src e = v).card
      let b := (Finset.univ.filter fun e : G.FwdDarts => G.tgt e = v).card
      have hz : ((a + 2 * b : ℕ) : ℤ) = 3 * (k + (b : ℤ)) := by push_cast; omega
      have hnn : 0 ≤ k + (b : ℤ) := by omega
      exact ⟨(k + (b : ℤ)).toNat, by omega⟩
    rcases hdef v hndvdZ with h1 | h2
    · exact ⟨f₁, Finset.mem_insert_self .., hinc_dual v f₁ h1⟩
    · exact ⟨f₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hinc_dual v f₂ h2⟩
  obtain ⟨col, ord, _, hdir, _⟩ :=
    planar_two_mark_exact_three_dag_flips M hM_conn hM_P hM_loop hM_nd S hS_card hM_def
  have hsfM : HasThreeStrongFlips M.dualMultiDigraph :=
    hasThreeStrongFlips_dualMultiDigraph_of_exact_orders M hM_conn col ord hdir
  have hsfG : HasThreeStrongFlips (orientedToMultiDigraph G hG_loop) :=
    hasThreeStrongFlips_of_equiv (orientedToMultiDigraph G hG_loop) M.dualMultiDigraph
      eV eA_nb hnb_src hnb_tgt hsfM
  exact ⟨hsfG, hasDijoinPacking_three_of_strongFlips _ hsfG⟩

end TheoremICutSide

/-! ## Section 3: Theorem II Woodall Exports (Separated Marks & Distance-`≥ 3` Corollary) -/

section TheoremIIWoodall

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Theorem II Woodall Export (`planar_separated_marks_exact_three_orders_and_strong_flips`):**
Full Woodall + simultaneous-dicoloring export for any connected planar loopless digon-free oriented
map with separated independent marks `S` satisfying `3 * t(w) ≤ walkK w` on every simple circuit
and at most two groups nonzero mod 3. -/
theorem planar_separated_marks_exact_three_orders_and_strong_flips
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f)
    (hK_ge : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      3 * (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkK w) :
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  obtain ⟨⟨col, ord, _, hdir, hvote⟩, ⟨p, _, _, _, _, _, _, hsim⟩⟩ :=
    planar_separated_marks_exact_orders_and_simultaneous_dicoloring
      M hconn hP hloop hnd S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  have h3fas : HasThreeDisjointFAS (orientedToMultiDigraph M hloop) :=
    hasThreeDisjointFAS_of_three_orders (orientedToMultiDigraph M hloop)
      (fun i v => ((ord i v).1 : ℝ))
      (fun i e h => hloop e ((ord i).injective (Fin.ext (Nat.cast_injective h))))
      (fun e => by
        rw [← hvote e]
        exact le_of_eq (congrArg Finset.card
          (by ext i; simp [orientedToMultiDigraph, Nat.cast_lt])))
  have hsf : HasThreeStrongFlips M.dualMultiDigraph :=
    hasThreeStrongFlips_dualMultiDigraph_of_exact_orders M hconn col ord hdir
  exact ⟨⟨ord, hvote⟩, h3fas, hsf, hasDijoinPacking_three_of_strongFlips _ hsf, ⟨p, hsim⟩⟩

/-- **Theorem II Graph-Distance `≥ 3` Woodall Export (`planar_dist_three_marks_woodall_k3`):**
For any connected planar loopless digon-free oriented map with marks at pairwise undirected graph
distance `≥ 3` (non-adjacent and sharing no common neighbor) and at most two groups nonzero mod 3:
simultaneously yields exact 2-of-3 linear orders, `HasThreeDisjointFAS`, `HasThreeStrongFlips`,
a 3-dijoin packing, AND a fixed ordinary coloring extending to every precoloring of `S`. -/
theorem planar_dist_three_marks_woodall_k3
    (M : OrientedCombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    (hnd : NoDigons (orientedToMultiDigraph M hloop))
    (S : Finset M.Vertex)
    (hno_adj : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hno_common : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
      m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
      ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
      ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f) :
    (∃ ord : Fin 3 → M.Vertex ≃ Fin (Fintype.card M.Vertex),
      ∀ e : M.FwdDarts,
        (Finset.univ.filter fun i : Fin 3 =>
          (ord i (M.src e)).1 < (ord i (M.tgt e)).1).card = 2) ∧
    HasThreeDisjointFAS (orientedToMultiDigraph M hloop) ∧
    HasThreeStrongFlips M.dualMultiDigraph ∧
    HasDijoinPacking M.dualMultiDigraph (fun _ => 1) 3 ∧
    (∃ p : M.Vertex → Bool,
      ∀ q : M.Vertex → Bool, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        ∀ (b : Bool) (cyc : List M.Vertex),
          IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) cyc →
          ¬ (∀ v ∈ cyc, q v = b)) := by
  obtain ⟨⟨col, ord, _, hdir, hvote⟩, ⟨p, _, _, _, _, _, _, hsim⟩⟩ :=
    planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring
      M hconn hP hloop hnd S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
  have h3fas : HasThreeDisjointFAS (orientedToMultiDigraph M hloop) :=
    hasThreeDisjointFAS_of_three_orders (orientedToMultiDigraph M hloop)
      (fun i v => ((ord i v).1 : ℝ))
      (fun i e h => hloop e ((ord i).injective (Fin.ext (Nat.cast_injective h))))
      (fun e => by
        rw [← hvote e]
        exact le_of_eq (congrArg Finset.card
          (by ext i; simp [orientedToMultiDigraph, Nat.cast_lt])))
  have hsf : HasThreeStrongFlips M.dualMultiDigraph :=
    hasThreeStrongFlips_dualMultiDigraph_of_exact_orders M hconn col ord hdir
  exact ⟨⟨ord, hvote⟩, h3fas, hsf, hasDijoinPacking_three_of_strongFlips _ hsf, ⟨p, hsim⟩⟩

end TheoremIIWoodall

end DATG.Targets.Woodall.TwoFaces

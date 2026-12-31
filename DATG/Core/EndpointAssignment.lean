/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.DirectedConnectivity
import DATG.Core.InCyclePacking
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

/-!
# DATG.Core.EndpointAssignment — Strict Excess-One Endpoint Assignment & Monotone Deletion Closure

Pure combinatorial engine for endpoint-sharing assignment of pair requests on `5`-target servers
and monotone arc-deletion closure characterizing exact `4`-exit arc-dominated prunings:

1. **Section 1 — Abstract Strict Excess-One Endpoint Assignment:**
   - `strict_excess_one_assignment`: given `m ≥ 2` servers with `5`-element target sets and
     `2 * m + 1` distinct unordered target pairs satisfying the strict Hall bound
     `|{r : elig r ⊆ Y}| ≤ 2 |Y| - 1` on every nonempty proper server subset `Y`, either all
     requests can be assigned to eligible servers so that every server's assigned endpoint union
     has size at most `4`, OR every server sees exactly the three edges of a triangle `T ⊆ tgt x`
     together with its private complementary pair `tgt x \ T`.
2. **Section 2 — Monotone Arc-Deletion Closure Operator:**
   - `deletionStep`, `IsDeletionClosed`, `prunedDigraph`, and `least_closed_deletions`: least
     fixed-point closure under forced loss of undominated arcs.
   - `isArcDominated_prunedDigraph_iff_isDeletionClosed` and
     `exists_four_outRegular_arcDominated_pruning_iff`: exact equivalence between `4`-exit
     arc-dominated prunings and deletion-closed sets removing `outDeg D v - 4` arcs per row.
   - `minimal_arcDominated_high_targets_covered`: in any arc-dominated digraph with `δ⁺ ≥ 4`
     minimal under single-arc deletions preserving domination and the degree floor, every high
     vertex's out-neighborhood is covered by its private requests.
-/

namespace DATG.Core.EndpointAssignment

open Finset
open scoped BigOperators Classical

open DATG.Core.Coverage
open DATG.Core.DirectedConnectivity
open DATG.Core.SPaths
open DATG.Core.InCyclePacking

/-! ## Section 1: Abstract Strict Excess-One Endpoint Assignment -/

section StrictExcessOne

variable {S P : Type*} [Fintype S] [DecidableEq S] [Fintype P] [DecidableEq P]

/-- Helper: Hall assignment with prescribed per-server slot capacities `cap : S → ℕ` when the
total number of requests equals `∑ x, cap x`. -/
private lemma exists_exact_cap_assignment
    (Req : Finset (Finset P)) (elig : Finset P → Finset S) (cap : S → ℕ)
    (htot : Req.card = ∑ x : S, cap x)
    (hhall : ∀ Y : Finset S, (Req.filter fun r => elig r ⊆ Y).card ≤ ∑ x ∈ Y, cap x) :
    ∃ f : {r : Finset P // r ∈ Req} → S,
      (∀ r, f r ∈ elig r.1) ∧
      ∀ x : S, (Finset.univ.filter fun r => f r = x).card = cap x := by
  let Slot := Σ x : S, Fin (cap x)
  let nbr : {r : Finset P // r ∈ Req} → Finset Slot := fun r =>
    Finset.univ.filter fun s => s.1 ∈ elig r.1
  have hhall_nbr : ∀ A : Finset {r : Finset P // r ∈ Req}, A.card ≤ (A.biUnion nbr).card := by
    intro A
    let Y : Finset S := A.biUnion fun r => elig r.1
    have hA_sub : A.image Subtype.val ⊆ Req.filter fun r => elig r ⊆ Y := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨r', hr'A, rfl⟩
      exact Finset.mem_filter.mpr ⟨r'.2, fun x hx => Finset.mem_biUnion.mpr ⟨r', hr'A, hx⟩⟩
    have hbi_eq : A.biUnion nbr = Finset.univ.filter fun s : Slot => s.1 ∈ Y := by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, nbr, Y]
    have hslot_card : (Finset.univ.filter fun s : Slot => s.1 ∈ Y).card = ∑ x ∈ Y, cap x := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun s : Slot => s.1 ∈ Y) (f := Sigma.fst) (t := Y)
        (fun s hs => (Finset.mem_filter.mp hs).2)
      rw [hfib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [← Fintype.card_fin (cap x), ← Finset.card_univ]
      refine Finset.card_bij (fun (s : Slot) hs =>
        (Fin.cast (congrArg cap (Finset.mem_filter.mp hs).2) s.2))
        (fun _ _ => Finset.mem_univ _)
        (fun s₁ hs₁ s₂ hs₂ h => ?_)
        (fun j _ => ⟨(⟨x, j⟩ : Slot), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨x, j⟩ : Slot), hx⟩, rfl⟩, rfl⟩)
      have h1 : s₁.1 = x := (Finset.mem_filter.mp hs₁).2
      have h2 : s₂.1 = x := (Finset.mem_filter.mp hs₂).2
      cases s₁ with | mk x₁ j₁ =>
      cases s₂ with | mk x₂ j₂ =>
      dsimp only at h1 h2 h
      subst h1; subst h2
      simpa using h
    calc A.card = (A.image Subtype.val).card := (Finset.card_image_of_injective A Subtype.val_injective).symm
      _ ≤ (Req.filter fun r => elig r ⊆ Y).card := Finset.card_le_card hA_sub
      _ ≤ ∑ x ∈ Y, cap x := hhall Y
      _ = (Finset.univ.filter fun s : Slot => s.1 ∈ Y).card := hslot_card.symm
      _ = (A.biUnion nbr).card := by rw [hbi_eq]
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall_nbr
  let f : {r : Finset P // r ∈ Req} → S := fun r => (φ r).1
  have hle : ∀ x : S, (Finset.univ.filter fun r => f r = x).card ≤ cap x := by
    intro x
    have hinj_on : Set.InjOn (fun r => φ r) ((Finset.univ.filter fun r => f r = x) : Set _) :=
      fun _ _ _ _ h => hφ_inj h
    have hsub_img : (Finset.univ.filter fun r => f r = x).image φ ⊆
        Finset.univ.filter fun s : Slot => s.1 = x := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    have hcard_fib : (Finset.univ.filter fun s : Slot => s.1 = x).card = cap x := by
      rw [← Fintype.card_fin (cap x), ← Finset.card_univ]
      refine Finset.card_bij (fun (s : Slot) hs => Fin.cast (congrArg cap (Finset.mem_filter.mp hs).2) s.2)
        (fun _ _ => Finset.mem_univ _)
        (fun (s₁ : Slot) hs₁ (s₂ : Slot) hs₂ h => ?_)
        (fun j _ => ⟨(⟨x, j⟩ : Slot), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      have h1 : s₁.1 = x := (Finset.mem_filter.mp hs₁).2
      have h2 : s₂.1 = x := (Finset.mem_filter.mp hs₂).2
      cases s₁ with | mk x₁ j₁ =>
      cases s₂ with | mk x₂ j₂ =>
      dsimp only at h1 h2 h; subst h1; subst h2
      simp only [Fin.cast_refl, id_eq] at h
      subst h; rfl
    calc (Finset.univ.filter fun r => f r = x).card
        = ((Finset.univ.filter fun r => f r = x).image φ).card :=
          (Finset.card_image_of_injOn hinj_on).symm
      _ ≤ (Finset.univ.filter fun s : Slot => s.1 = x).card := Finset.card_le_card hsub_img
      _ = cap x := hcard_fib
  have hsum_eq : ∑ x : S, (Finset.univ.filter fun r => f r = x).card = ∑ x : S, cap x := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _),
      Finset.card_univ, Fintype.card_coe, htot]
  refine ⟨f, fun r => (Finset.mem_filter.mp (hφ_mem r)).2, fun x => ?_⟩
  exact (Finset.sum_eq_sum_iff_of_le (fun y _ => hle y)).mp hsum_eq x (Finset.mem_univ x)

omit [Fintype P] in
/-- Cycle-switching lemma: given two valid assignments `f, g` with identical per-server load counts,
if `f c = x` and `g c ≠ x`, there exists a valid assignment `f'` with the exact same per-server
load counts agreeing with `f` on every other request assigned to `x`, yet moving `c` off `x`
(`f' c = g c ≠ x`). -/
private lemma cycle_switch_move_request
    {Req : Finset (Finset P)} {elig : Finset P → Finset S}
    {f g : {r : Finset P // r ∈ Req} → S}
    (hf : ∀ r, f r ∈ elig r.1) (hg : ∀ r, g r ∈ elig r.1)
    (hbal : ∀ v : S, (Finset.univ.filter fun r => f r = v).card =
      (Finset.univ.filter fun r => g r = v).card)
    {x : S} {c : {r : Finset P // r ∈ Req}}
    (hfc : f c = x) (hgc : g c ≠ x) :
    ∃ f' : {r : Finset P // r ∈ Req} → S,
      (∀ r, f' r ∈ elig r.1) ∧
      (∀ v : S, (Finset.univ.filter fun r => f' r = v).card =
        (Finset.univ.filter fun r => f r = v).card) ∧
      f' c ≠ x ∧
      ∀ r : {r : Finset P // r ∈ Req}, f r = x → r ≠ c → f' r = x := by
  let H : Digraph S :=
    { adj := fun u v => u ≠ v ∧ ∃ r : {r : Finset P // r ∈ Req}, f r = u ∧ g r = v
      loopless := fun _ h => h.1 rfl }
  -- Step 1: `g c` reaches `x` in `H` by cut-balance across the reachable set `U`.
  have hreach : H.Reaches (g c) x := by
    by_contra hno
    let U : Finset S := Finset.univ.filter fun v => H.Reaches (g c) v
    have hgc_U : g c ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hx_notU : x ∉ U := fun hx => hno (Finset.mem_filter.mp hx).2
    have hsum_bal :
        (Finset.univ.filter fun r => f r ∈ U).card = (Finset.univ.filter fun r => g r ∈ U).card := by
      have hf_fib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun r => f r ∈ U) (f := f) (t := U)
        (fun _ hr => (Finset.mem_filter.mp hr).2)
      have hg_fib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun r => g r ∈ U) (f := g) (t := U)
        (fun _ hr => (Finset.mem_filter.mp hr).2)
      rw [hf_fib, hg_fib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have h1 : (Finset.univ.filter fun r => f r ∈ U).filter (fun r => f r = v) =
          Finset.univ.filter (fun r => f r = v) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl; exact hv
      have h2 : (Finset.univ.filter fun r => g r ∈ U).filter (fun r => g r = v) =
          Finset.univ.filter (fun r => g r = v) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl; exact hv
      rw [h1, h2, hbal v]
    -- Every `r` with `f r ∈ U` also has `g r ∈ U` (since `U` is out-closed in `H`).
    have hsub_fg : (Finset.univ.filter fun r => f r ∈ U) ⊆ Finset.univ.filter fun r => g r ∈ U := by
      intro r hr
      have hfrU : f r ∈ U := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases heq : f r = g r
      · exact heq ▸ hfrU
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hfrU).2.tail ⟨heq, r, rfl, rfl⟩⟩
    have hc_in : c ∈ (Finset.univ.filter fun r => g r ∈ U) \ (Finset.univ.filter fun r => f r ∈ U) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgc_U⟩,
        fun h => hx_notU (hfc ▸ (Finset.mem_filter.mp h).2)⟩
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub_fg, fun heq => by rw [heq, Finset.sdiff_self] at hc_in; simp at hc_in⟩)
    omega
  -- Step 2: Extract a simple path `p` from `g c` to `x` in `H` and pick one witness request per arc.
  obtain ⟨p, hpne, hpnd, hpwalk, hphead, hplast⟩ := reaches_iff_exists_dirPath.mp hreach
  have hlen2 : 2 ≤ p.length := by
    cases p with
    | nil => exact (hpne rfl).elim
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head_cons, List.getLast_singleton] at hphead hplast
        exact (hgc (hphead.symm.trans hplast)).elim
      | cons _ _ => simp
  have hex_step : ∀ k : Fin (p.length - 1), ∃ r : {r : Finset P // r ∈ Req},
      f r = p[k.1]'(by omega) ∧ g r = p[k.1 + 1]'(by omega) := fun k =>
    (isDirWalk_adj_getElem hpwalk k.1 (by omega)).2
  choose stepReq hstep_f hstep_g using hex_step
  let M : Finset {r : Finset P // r ∈ Req} :=
    insert c (Finset.univ.image stepReq)
  have hstep_ne_c : ∀ k : Fin (p.length - 1), stepReq k ≠ c := by
    intro k heq
    have h1 : p[k.1]'(by omega) = x := (hstep_f k).symm.trans (heq ▸ hfc)
    rw [← hplast, List.getLast_eq_getElem hpne] at h1
    have hfin := List.nodup_iff_injective_getElem.mp hpnd
      (a₁ := ⟨k.1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) h1
    simp only [Fin.mk.injEq] at hfin
    omega
  have hstep_inj : Function.Injective stepReq := by
    intro k₁ k₂ heq
    have h1 : p[k₁.1]'(by omega) = p[k₂.1]'(by omega) :=
      (hstep_f k₁).symm.trans (heq ▸ hstep_f k₂)
    have hfin := List.nodup_iff_injective_getElem.mp hpnd
      (a₁ := ⟨k₁.1, by omega⟩) (a₂ := ⟨k₂.1, by omega⟩) h1
    exact Fin.ext (Fin.mk.inj hfin)
  -- Both `f` and `g` injectively map `M` onto `p.toFinset`!
  have hf_inj_M : Set.InjOn f (M : Set _) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [M, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr₁ hr₂
    rcases hr₁ with rfl | ⟨k₁, rfl⟩ <;> rcases hr₂ with rfl | ⟨k₂, rfl⟩
    · rfl
    · exact ((hstep_ne_c k₂) (by
        exfalso
        have h1 : p[k₂.1]'(by omega) = x := (hstep_f k₂).symm.trans (heq.symm.trans hfc)
        rw [← hplast, List.getLast_eq_getElem hpne] at h1
        have hfin := List.nodup_iff_injective_getElem.mp hpnd
          (a₁ := ⟨k₂.1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) h1
        simp only [Fin.mk.injEq] at hfin; omega)).elim
    · exfalso
      have h1 : p[k₁.1]'(by omega) = x := (hstep_f k₁).symm.trans (heq.trans hfc)
      rw [← hplast, List.getLast_eq_getElem hpne] at h1
      have hfin := List.nodup_iff_injective_getElem.mp hpnd
        (a₁ := ⟨k₁.1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) h1
      simp only [Fin.mk.injEq] at hfin; omega
    · rw [hstep_f k₁, hstep_f k₂] at heq
      have hfin := List.nodup_iff_injective_getElem.mp hpnd
        (a₁ := ⟨k₁.1, by omega⟩) (a₂ := ⟨k₂.1, by omega⟩) heq
      exact congrArg stepReq (Fin.ext (Fin.mk.inj hfin))
  have hg_inj_M : Set.InjOn g (M : Set _) := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [M, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hr₁ hr₂
    rcases hr₁ with rfl | ⟨k₁, rfl⟩ <;> rcases hr₂ with rfl | ⟨k₂, rfl⟩
    · rfl
    · exfalso
      have h1 : p[k₂.1 + 1]'(by omega) = p[0]'(by omega) := by
        rw [← hstep_g k₂, ← heq, ← hphead, List.head_eq_getElem_zero hpne]
      have hfin := List.nodup_iff_injective_getElem.mp hpnd
        (a₁ := ⟨k₂.1 + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) h1
      simp at hfin
    · exfalso
      have h1 : p[k₁.1 + 1]'(by omega) = p[0]'(by omega) := by
        rw [← hstep_g k₁, heq, ← hphead, List.head_eq_getElem_zero hpne]
      have hfin := List.nodup_iff_injective_getElem.mp hpnd
        (a₁ := ⟨k₁.1 + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) h1
      simp at hfin
    · rw [hstep_g k₁, hstep_g k₂] at heq
      have hfin := List.nodup_iff_injective_getElem.mp hpnd
        (a₁ := ⟨k₁.1 + 1, by omega⟩) (a₂ := ⟨k₂.1 + 1, by omega⟩) heq
      simp only [Fin.mk.injEq] at hfin
      exact congrArg stepReq (Fin.ext (by omega))
  have hf_img_M : M.image f = p.toFinset := by
    ext v
    simp only [Finset.mem_image, M, Finset.mem_insert, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨r, rfl | ⟨k, rfl⟩, rfl⟩
      · rw [hfc, ← hplast]; exact List.getLast_mem hpne
      · rw [hstep_f k]; exact List.getElem_mem _
    · intro hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      by_cases hlast_j : j = p.length - 1
      · refine ⟨c, Or.inl rfl, ?_⟩
        rw [hfc, ← hplast, List.getLast_eq_getElem hpne]; congr 1; exact hlast_j.symm
      · exact ⟨stepReq ⟨j, by omega⟩, Or.inr ⟨⟨j, by omega⟩, rfl⟩, hstep_f ⟨j, by omega⟩⟩
  have hg_img_M : M.image g = p.toFinset := by
    ext v
    simp only [Finset.mem_image, M, Finset.mem_insert, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨r, rfl | ⟨k, rfl⟩, rfl⟩
      · rw [← hphead]; exact List.head_mem hpne
      · rw [hstep_g k]; exact List.getElem_mem _
    · intro hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      cases j with
      | zero =>
        exact ⟨c, Or.inl rfl, by rw [← hphead, List.head_eq_getElem_zero hpne]⟩
      | succ j' =>
        exact ⟨stepReq ⟨j', by omega⟩, Or.inr ⟨⟨j', by omega⟩, rfl⟩, hstep_g ⟨j', by omega⟩⟩
  let f' : {r : Finset P // r ∈ Req} → S := fun r => if r ∈ M then g r else f r
  refine ⟨f', fun r => by dsimp only [f']; split_ifs; exact hg r; exact hf r, ?_, ?_, ?_⟩
  · intro v
    have hsplit : ∀ (h : {r : Finset P // r ∈ Req} → S),
        (Finset.univ.filter fun r => h r = v).card =
        (M.filter fun r => h r = v).card + ((Finset.univ \ M).filter fun r => h r = v).card := by
      intro h
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hr : r ∈ M <;> tauto
    rw [hsplit f', hsplit f]
    have hrest_eq : (Finset.univ \ M).filter (fun r => f' r = v) =
        (Finset.univ \ M).filter (fun r => f r = v) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, f']
      by_cases hr : r ∈ M <;> simp [hr]
    have hM_f' : M.filter (fun r => f' r = v) = M.filter (fun r => g r = v) := by
      ext r; simp only [Finset.mem_filter, f']
      by_cases hr : r ∈ M <;> simp [hr]
    have hM_card : ∀ (h : {r : Finset P // r ∈ Req} → S),
        Set.InjOn h (M : Set _) → M.image h = p.toFinset →
        (M.filter fun r => h r = v).card = if v ∈ p.toFinset then 1 else 0 := by
      intro h hinj himg
      by_cases hv : v ∈ p.toFinset
      · simp only [hv, ↓reduceIte]
        rw [← himg] at hv
        obtain ⟨r₀, hr₀M, hr₀v⟩ := Finset.mem_image.mp hv
        have heq : M.filter (fun r => h r = v) = {r₀} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨hrM, hrv⟩ => hinj hrM hr₀M (hrv.trans hr₀v.symm), fun h' => h' ▸ ⟨hr₀M, hr₀v⟩⟩
        rw [heq, Finset.card_singleton]
      · simp only [hv, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr
        exact hv (himg ▸ Finset.mem_image.mpr ⟨r, (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2⟩)
    rw [hrest_eq, hM_f', hM_card g hg_inj_M hg_img_M, hM_card f hf_inj_M hf_img_M]
  · simp [f', M, hgc]
  · intro r hfr hrc
    have hr_notM : r ∉ M := by
      intro hrM
      have heq : r = c := hf_inj_M hrM (Finset.mem_insert_self c _) (hfr.trans hfc.symm)
      exact hrc heq
    simp [f', hr_notM, hfr]

/-- **Abstract Strict Excess-One Endpoint Assignment Theorem:**
Take `m ≥ 2` servers with `5`-element target sets and `2 * m + 1` distinct `2`-element target
requests, each with a nonempty set of eligible servers containing both endpoints. If every
nonempty proper server subset `Y` confines at most `2 * |Y| - 1` requests, then EITHER all
requests can be served using at most `4` targets per server, OR every server sees exactly the
three pairs of a `3`-set `T ⊆ tgt x` together with its private complementary pair `tgt x \ T`. -/
theorem strict_excess_one_assignment
    (hm : 2 ≤ Fintype.card S)
    (tgt : S → Finset P) (htgt : ∀ x : S, (tgt x).card = 5)
    (Req : Finset (Finset P)) (hreq2 : ∀ r ∈ Req, r.card = 2)
    (elig : Finset P → Finset S)
    (helig_ne : ∀ r ∈ Req, (elig r).Nonempty)
    (helig_sub : ∀ r ∈ Req, ∀ x ∈ elig r, r ⊆ tgt x)
    (hcard : Req.card = 2 * Fintype.card S + 1)
    (hslack : ∀ Y : Finset S, Y.Nonempty → Y ≠ Finset.univ →
      (Req.filter fun r => elig r ⊆ Y).card ≤ 2 * Y.card - 1) :
    (∃ assign : {r : Finset P // r ∈ Req} → S,
      (∀ r, assign r ∈ elig r.1) ∧
      ∀ x : S, ((Finset.univ.filter fun r => assign r = x).biUnion fun r => r.1).card ≤ 4) ∨
    (∀ x : S, ∃ T : Finset P, T ⊆ tgt x ∧ T.card = 3 ∧
      let c := tgt x \ T
      c ∈ Req ∧ elig c = {x} ∧
      Req.filter (fun r => x ∈ elig r) = insert c (T.powersetCard 2)) := by
  by_cases hsol : ∃ assign : {r : Finset P // r ∈ Req} → S,
      (∀ r, assign r ∈ elig r.1) ∧
      ∀ x : S, ((Finset.univ.filter fun r => assign r = x).biUnion fun r => r.1).card ≤ 4
  · exact Or.inl hsol
  right
  -- Helper: any `(3 at x, 2 elsewhere)` assignment must cover all `5` targets at `x`!
  have hmust5 : ∀ (x : S) (f : {r : Finset P // r ∈ Req} → S),
      (∀ r, f r ∈ elig r.1) →
      (Finset.univ.filter fun r => f r = x).card = 3 →
      (∀ y : S, y ≠ x → (Finset.univ.filter fun r => f r = y).card = 2) →
      ((Finset.univ.filter fun r => f r = x).biUnion fun r => r.1).card = 5 := by
    intro x f hf _ hfy
    have hle5 : ((Finset.univ.filter fun r => f r = x).biUnion fun r => r.1).card ≤ 5 := by
      rw [← htgt x]
      refine Finset.card_le_card fun p hp => ?_
      rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
      exact helig_sub r.1 r.2 x ((Finset.mem_filter.mp hr).2 ▸ hf r) hpr
    by_contra hne5
    apply hsol
    refine ⟨f, hf, fun y => ?_⟩
    by_cases hyx : y = x
    · subst hyx; omega
    · calc ((Finset.univ.filter fun r => f r = y).biUnion fun r => r.1).card
          ≤ ∑ r ∈ Finset.univ.filter (fun r => f r = y), r.1.card := Finset.card_biUnion_le
        _ = ∑ _r ∈ Finset.univ.filter (fun r => f r = y), 2 :=
            Finset.sum_congr rfl fun r _ => hreq2 r.1 r.2
        _ = 2 * (Finset.univ.filter fun r => f r = y).card := by simp [mul_comm]
        _ = 4 := by rw [hfy y hyx]
  -- Helper: prescribe any two distinct incident requests `r₁, r₂` at `x` in a `(3 at x, 2 elsewhere)` matching.
  have hprescribe2 : ∀ (x : S) (r₁ r₂ : {r : Finset P // r ∈ Req}),
      r₁ ≠ r₂ → x ∈ elig r₁.1 → x ∈ elig r₂.1 →
      ∃ f : {r : Finset P // r ∈ Req} → S,
        (∀ r, f r ∈ elig r.1) ∧ f r₁ = x ∧ f r₂ = x ∧
        (Finset.univ.filter fun r => f r = x).card = 3 ∧
        ∀ y : S, y ≠ x → (Finset.univ.filter fun r => f r = y).card = 2 := by
    intro x r₁ r₂ hne hr₁ hr₂
    let Req' : Finset (Finset P) := (Req.erase r₁.1).erase r₂.1
    have hr₁_ne : r₁.1 ≠ r₂.1 := fun h => hne (Subtype.ext h)
    have hr₂_mem : r₂.1 ∈ Req.erase r₁.1 := Finset.mem_erase.mpr ⟨hr₁_ne.symm, r₂.2⟩
    have hReq'_card : Req'.card = 2 * Fintype.card S - 1 := by
      rw [Finset.card_erase_of_mem hr₂_mem, Finset.card_erase_of_mem r₁.2, hcard]; omega
    let cap : S → ℕ := fun y => if y = x then 1 else 2
    have hcap_sum : ∀ Y : Finset S, ∑ y ∈ Y, cap y = if x ∈ Y then 2 * Y.card - 1 else 2 * Y.card := by
      intro Y
      by_cases hxY : x ∈ Y
      · simp only [hxY, ↓reduceIte]
        rw [← Finset.add_sum_erase Y cap hxY]
        have hrest : ∑ y ∈ Y.erase x, cap y = ∑ _y ∈ Y.erase x, 2 :=
          Finset.sum_congr rfl fun y hy => by simp [cap, (Finset.mem_erase.mp hy).1]
        rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hxY]
        have hpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨x, hxY⟩
        simp only [cap, ↓reduceIte]; omega
      · simp only [hxY, ↓reduceIte]
        have hall : ∑ y ∈ Y, cap y = ∑ _y ∈ Y, 2 :=
          Finset.sum_congr rfl fun y hy => by
            have hyx : y ≠ x := fun h => hxY (h ▸ hy)
            simp [cap, hyx]
        rw [hall, Finset.sum_const, smul_eq_mul, mul_comm]
    have htot' : Req'.card = ∑ y : S, cap y := by
      rw [hReq'_card, hcap_sum Finset.univ]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
    have hhall' : ∀ Y : Finset S, (Req'.filter fun r => elig r ⊆ Y).card ≤ ∑ y ∈ Y, cap y := by
      intro Y
      rw [hcap_sum Y]
      by_cases hYemp : Y = ∅
      · subst hYemp
        have h0 : (Req'.filter fun r => elig r ⊆ ∅).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro r hr
          have hrR : r ∈ Req := Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.mem_filter.mp hr).1)
          obtain ⟨y, hy⟩ := helig_ne r hrR
          exact Finset.notMem_empty y ((Finset.mem_filter.mp hr).2 hy)
        rw [h0]; exact Nat.zero_le _
      · by_cases hYuniv : Y = Finset.univ
        · subst hYuniv
          simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ, ← hReq'_card]
          exact Finset.card_filter_le _ _
        · have hsub : Req'.filter (fun r => elig r ⊆ Y) ⊆ Req.filter (fun r => elig r ⊆ Y) :=
            Finset.filter_subset_filter _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
          have hle := (Finset.card_le_card hsub).trans (hslack Y (Finset.nonempty_iff_ne_empty.mpr hYemp) hYuniv)
          split_ifs <;> omega
    obtain ⟨f', hf'_elig, hf'_cap⟩ := exists_exact_cap_assignment Req' elig cap htot' hhall'
    let f : {r : Finset P // r ∈ Req} → S := fun r =>
      if h : r.1 ∈ Req' then f' ⟨r.1, h⟩ else x
    have hf_r1 : f r₁ = x := by
      have hn : r₁.1 ∉ Req' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      simp [f, hn]
    have hf_r2 : f r₂ = x := by
      have hn : r₂.1 ∉ Req' := fun h => (Finset.mem_erase.mp h).1 rfl
      simp [f, hn]
    have hf_elig : ∀ r, f r ∈ elig r.1 := by
      intro r; dsimp only [f]
      split_ifs with h
      · exact hf'_elig ⟨r.1, h⟩
      · have hor : r.1 = r₁.1 ∨ r.1 = r₂.1 := by
          by_contra hneither; push Not at hneither
          exact h (Finset.mem_erase.mpr ⟨hneither.2, Finset.mem_erase.mpr ⟨hneither.1, r.2⟩⟩)
        rcases hor with h1 | h2
        · exact h1 ▸ hr₁
        · exact h2 ▸ hr₂
    have hcard_y : ∀ y : S, (Finset.univ.filter fun r => f r = y).card =
        cap y + if y = x then 2 else 0 := by
      intro y
      have h1 : ((Finset.univ.filter fun r : {r : Finset P // r ∈ Req} => r.1 ∈ Req' ∧ f r = y)).card =
          cap y := by
        rw [← hf'_cap y]
        refine Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2.1⟩)
          (fun r hr => by
            have h := (Finset.mem_filter.mp hr).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [f, h.1] using h.2)
          (fun r₁ _ r₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun r' hr' => ⟨⟨r'.1, Finset.erase_subset _ _ (Finset.erase_subset _ _ r'.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r'.2, by
              simpa [f, r'.2] using (Finset.mem_filter.mp hr').2⟩, rfl⟩)
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, ← h1]
        have heq : (Finset.univ.filter fun r => f r = y) =
            (Finset.univ.filter fun r => r.1 ∈ Req' ∧ f r = y) ∪ {r₁, r₂} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hfr
            by_cases hr' : r.1 ∈ Req'
            · exact Or.inl ⟨hr', hfr⟩
            · right
              by_contra hneither; push Not at hneither
              exact hr' (Finset.mem_erase.mpr ⟨fun h => hneither.2 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨fun h => hneither.1 (Subtype.ext h), r.2⟩⟩)
          · rintro (⟨_, hfr⟩ | rfl | rfl)
            · exact hfr
            · exact hf_r1
            · exact hf_r2
        have hdisj : Disjoint (Finset.univ.filter fun r => r.1 ∈ Req' ∧ f r = y) {r₁, r₂} := by
          rw [Finset.disjoint_left]; intro r hr1 hr2
          have hr' := (Finset.mem_filter.mp hr1).2.1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr2
          rcases hr2 with rfl | rfl
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hr').2).1 rfl
          · exact (Finset.mem_erase.mp hr').1 rfl
        rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_pair hne]
      · simp only [hyx, ↓reduceIte, add_zero, ← h1]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hfr => ⟨by
            by_contra hr'
            have : f r = x := by simp [f, hr']
            exact hyx (hfr.symm.trans this), hfr⟩, fun h => h.2⟩
    refine ⟨f, hf_elig, hf_r1, hf_r2, ?_, fun y hy => ?_⟩
    · have h := hcard_y x; simp only [cap, ↓reduceIte] at h; omega
    · have h := hcard_y y; simp only [cap, hy, ↓reduceIte] at h; omega
  -- Helper: prescribe `c` at `y ≠ x` in a `(3 at x, 2 elsewhere)` matching.
  have hprescribe_other : ∀ (x y : S) (c : {r : Finset P // r ∈ Req}),
      y ≠ x → y ∈ elig c.1 →
      ∃ g : {r : Finset P // r ∈ Req} → S,
        (∀ r, g r ∈ elig r.1) ∧ g c = y ∧
        (Finset.univ.filter fun r => g r = x).card = 3 ∧
        ∀ z : S, z ≠ x → (Finset.univ.filter fun r => g r = z).card = 2 := by
    intro x y c hyx hcy
    let Req' : Finset (Finset P) := Req.erase c.1
    have hReq'_card : Req'.card = 2 * Fintype.card S := by
      rw [Finset.card_erase_of_mem c.2, hcard]; omega
    let cap : S → ℕ := fun z => if z = x then 3 else if z = y then 1 else 2
    have hcap_sum : ∀ Y : Finset S, ∑ z ∈ Y, cap z + (if y ∈ Y then 1 else 0) =
        2 * Y.card + (if x ∈ Y then 1 else 0) := by
      intro Y
      have hpt : ∀ z ∈ Y, cap z + (if z = y then 1 else 0) = 2 + (if z = x then 1 else 0) := by
        intro z _
        dsimp only [cap]
        by_cases hzx : z = x
        · subst hzx; simp [hyx.symm]
        · by_cases hzy : z = y
          · subst hzy; simp [hyx]
          · simp [hzx, hzy]
      have hsum := Finset.sum_congr (s₁ := Y) rfl hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        Finset.sum_ite_eq', Finset.sum_ite_eq'] at hsum
      omega
    have htot' : Req'.card = ∑ z : S, cap z := by
      have h := hcap_sum Finset.univ
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ] at h
      omega
    have hhall' : ∀ Y : Finset S, (Req'.filter fun r => elig r ⊆ Y).card ≤ ∑ z ∈ Y, cap z := by
      intro Y
      have hcs := hcap_sum Y
      by_cases hYemp : Y = ∅
      · subst hYemp
        have h0 : (Req'.filter fun r => elig r ⊆ ∅).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro r hr
          obtain ⟨z, hz⟩ := helig_ne r (Finset.erase_subset _ _ (Finset.mem_filter.mp hr).1)
          exact Finset.notMem_empty z ((Finset.mem_filter.mp hr).2 hz)
        rw [h0]; exact Nat.zero_le _
      · by_cases hYuniv : Y = Finset.univ
        · subst hYuniv
          rw [← htot']; exact Finset.card_filter_le _ _
        · have hsub : Req'.filter (fun r => elig r ⊆ Y) ⊆ Req.filter (fun r => elig r ⊆ Y) :=
            Finset.filter_subset_filter _ (Finset.erase_subset _ _)
          have hle := (Finset.card_le_card hsub).trans (hslack Y (Finset.nonempty_iff_ne_empty.mpr hYemp) hYuniv)
          split_ifs at hcs <;> omega
    obtain ⟨g', hg'_elig, hg'_cap⟩ := exists_exact_cap_assignment Req' elig cap htot' hhall'
    let g : {r : Finset P // r ∈ Req} → S := fun r =>
      if h : r.1 ∈ Req' then g' ⟨r.1, h⟩ else y
    have hgc : g c = y := by
      have hn : c.1 ∉ Req' := Finset.notMem_erase c.1 Req
      simp [g, hn]
    have hg_elig : ∀ r, g r ∈ elig r.1 := by
      intro r; dsimp only [g]
      split_ifs with h
      · exact hg'_elig ⟨r.1, h⟩
      · have heq : r.1 = c.1 := by
          by_contra hne; exact h (Finset.mem_erase.mpr ⟨hne, r.2⟩)
        exact heq ▸ hcy
    have hcard_z : ∀ z : S, (Finset.univ.filter fun r => g r = z).card =
        cap z + if z = y then 1 else 0 := by
      intro z
      have h1 : ((Finset.univ.filter fun r : {r : Finset P // r ∈ Req} => r.1 ∈ Req' ∧ g r = z)).card =
          cap z := by
        rw [← hg'_cap z]
        refine Finset.card_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2.1⟩)
          (fun r hr => by
            have h := (Finset.mem_filter.mp hr).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [g, h.1] using h.2)
          (fun r₁ _ r₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun r' hr' => ⟨⟨r'.1, Finset.erase_subset _ _ r'.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, r'.2, by
              simpa [g, r'.2] using (Finset.mem_filter.mp hr').2⟩, rfl⟩)
      by_cases hzy : z = y
      · subst hzy
        simp only [↓reduceIte, ← h1]
        have heq : (Finset.univ.filter fun r => g r = z) =
            insert c (Finset.univ.filter fun r => r.1 ∈ Req' ∧ g r = z) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hgr
            by_cases hr' : r.1 ∈ Req'
            · exact Or.inr ⟨hr', hgr⟩
            · left; apply Subtype.ext; by_contra hne; exact hr' (Finset.mem_erase.mpr ⟨hne, r.2⟩)
          · rintro (rfl | ⟨_, hgr⟩); exact hgc; exact hgr
        have hc_not : c ∉ Finset.univ.filter (fun r => r.1 ∈ Req' ∧ g r = z) := fun h =>
          Finset.notMem_erase c.1 Req (Finset.mem_filter.mp h).2.1
        rw [heq, Finset.card_insert_of_notMem hc_not]
      · simp only [hzy, ↓reduceIte, add_zero, ← h1]
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hgr => ⟨by
            by_contra hr'
            have : g r = y := by simp [g, hr']
            exact hzy (hgr.symm.trans this), hgr⟩, fun h => h.2⟩
    refine ⟨g, hg_elig, hgc, ?_, fun z hz => ?_⟩
    · have h := hcard_z x; simp only [cap, hyx.symm, ↓reduceIte] at h; omega
    · have h := hcard_z z
      by_cases hzy : z = y
      · subst hzy; simp only [cap, hyx, ↓reduceIte] at h; omega
      · simp only [cap, hz, hzy, ↓reduceIte] at h; omega
  -- Main analysis for each server `x : S`.
  intro x
  let Inc : Finset (Finset P) := Req.filter fun r => x ∈ elig r
  -- Step 1: `4 ≤ Inc.card`.
  have hInc_ge4 : 4 ≤ Inc.card := by
    let Y : Finset S := Finset.univ.erase x
    have hYne : Y.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
    have hYprop : Y ≠ Finset.univ := fun h => by
      have hxY : x ∈ Y := by rw [h]; exact Finset.mem_univ x
      exact Finset.notMem_erase x Finset.univ hxY
    have hcov : Req ⊆ (Req.filter fun r => elig r ⊆ Y) ∪ Inc := by
      intro r hr
      by_cases hxr : x ∈ elig r
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, hxr⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, fun y hy => ?_⟩)
        exact Finset.mem_erase.mpr ⟨fun h => hxr (h ▸ hy), Finset.mem_univ y⟩
    have hle := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hsl := hslack Y hYne hYprop
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hsl
    omega
  -- Step 2: Among `≥ 4` pairs on `5` points, two distinct pairs `r₁, r₂ ∈ Inc` share a point.
  have hex_overlap : ∃ r₁ ∈ Inc, ∃ r₂ ∈ Inc, r₁ ≠ r₂ ∧ (r₁ ∩ r₂).Nonempty := by
    by_contra hno; push Not at hno
    have hpw : (Inc : Set (Finset P)).PairwiseDisjoint id := fun r₁ hr₁ r₂ hr₂ hne =>
      Finset.disjoint_iff_inter_eq_empty.mpr (hno r₁ hr₁ r₂ hr₂ hne)
    have hsub_t : Inc.biUnion id ⊆ tgt x := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
      exact helig_sub r (Finset.mem_filter.mp hr).1 x (Finset.mem_filter.mp hr).2 hpr
    have hle := Finset.card_le_card hsub_t
    rw [Finset.card_biUnion hpw, htgt x] at hle
    have hsum : ∑ r ∈ Inc, r.card = 2 * Inc.card := by
      rw [Finset.sum_congr rfl fun r hr => hreq2 r (Finset.mem_filter.mp hr).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    simp only [id_eq] at hle
    omega
  obtain ⟨r₁, hr₁I, r₂, hr₂I, hr₁₂_ne, h12_inter⟩ := hex_overlap
  have h12_card3 : (r₁ ∪ r₂).card = 3 := by
    have h1 := hreq2 r₁ (Finset.mem_filter.mp hr₁I).1
    have h2 := hreq2 r₂ (Finset.mem_filter.mp hr₂I).1
    have hi_ge1 : 1 ≤ (r₁ ∩ r₂).card := Finset.card_pos.mpr h12_inter
    have hi_le1 : (r₁ ∩ r₂).card ≤ 1 := by
      by_contra hge2
      have heq1 : r₁ ∩ r₂ = r₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have heq2 : r₁ ∩ r₂ = r₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hr₁₂_ne (heq1.symm.trans heq2)
    have hu := Finset.card_union_add_card_inter r₁ r₂
    omega
  let c : Finset P := tgt x \ (r₁ ∪ r₂)
  have h12_sub : r₁ ∪ r₂ ⊆ tgt x := Finset.union_subset
    (helig_sub r₁ (Finset.mem_filter.mp hr₁I).1 x (Finset.mem_filter.mp hr₁I).2)
    (helig_sub r₂ (Finset.mem_filter.mp hr₂I).1 x (Finset.mem_filter.mp hr₂I).2)
  have hc_card2 : c.card = 2 := by
    rw [Finset.card_sdiff_of_subset h12_sub, htgt x, h12_card3]
  -- Helper: any `(3 at x, 2 elsewhere)` matching assigning `r₁, r₂` to `x` MUST assign `c` as the 3rd!
  have hthird_eq_c : ∀ (f : {r : Finset P // r ∈ Req} → S),
      (∀ r, f r ∈ elig r.1) →
      f ⟨r₁, (Finset.mem_filter.mp hr₁I).1⟩ = x →
      f ⟨r₂, (Finset.mem_filter.mp hr₂I).1⟩ = x →
      (Finset.univ.filter fun r => f r = x).card = 3 →
      (∀ y : S, y ≠ x → (Finset.univ.filter fun r => f r = y).card = 2) →
      ∃ hcR : c ∈ Req, f ⟨c, hcR⟩ = x := by
    intro f hf hf1 hf2 hfx hfy
    let Fx := Finset.univ.filter fun r => f r = x
    let r₁' : {r : Finset P // r ∈ Req} := ⟨r₁, (Finset.mem_filter.mp hr₁I).1⟩
    let r₂' : {r : Finset P // r ∈ Req} := ⟨r₂, (Finset.mem_filter.mp hr₂I).1⟩
    have hr12' : r₁' ≠ r₂' := fun h => hr₁₂_ne (congrArg Subtype.val h)
    have h1Fx : r₁' ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf1⟩
    have h2Fx : r₂' ∈ Fx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf2⟩
    have hrest_card : ((Fx.erase r₁').erase r₂').card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr12'.symm, h2Fx⟩),
        Finset.card_erase_of_mem h1Fx, hfx]
    obtain ⟨r₃', hr₃_eq⟩ := Finset.card_eq_one.mp hrest_card
    have hr₃_in : r₃' ∈ (Fx.erase r₁').erase r₂' := hr₃_eq ▸ Finset.mem_singleton_self r₃'
    have hr₃_Fx : r₃' ∈ Fx := Finset.erase_subset _ _ (Finset.erase_subset _ _ hr₃_in)
    have hFx_eq : Fx = {r₁', r₂', r₃'} := by
      ext r; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hr
        by_cases h1 : r = r₁'
        · exact Or.inl h1
        · by_cases h2 : r = r₂'
          · exact Or.inr (Or.inl h2)
          · right; right
            exact Finset.mem_singleton.mp (hr₃_eq ▸ Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hr⟩⟩)
      · rintro (rfl | rfl | rfl); exact h1Fx; exact h2Fx; exact hr₃_Fx
    have hunion5 : (Fx.biUnion fun r => r.1).card = 5 := hmust5 x f hf hfx hfy
    have hbi_eq : (Fx.biUnion fun r => r.1) = (r₁ ∪ r₂) ∪ r₃'.1 := by
      rw [hFx_eq]; ext p; simp [r₁', r₂']
    rw [hbi_eq] at hunion5
    have hdisj_3 : Disjoint (r₁ ∪ r₂) r₃'.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      have h3card := hreq2 r₃'.1 r₃'.2
      have hu := Finset.card_union_add_card_inter (r₁ ∪ r₂) r₃'.1
      omega
    have hr₃_sub_c : r₃'.1 ⊆ c := by
      intro p hp
      refine Finset.mem_sdiff.mpr ⟨helig_sub r₃'.1 r₃'.2 x ((Finset.mem_filter.mp hr₃_Fx).2 ▸ hf r₃') hp, ?_⟩
      exact Finset.disjoint_right.mp hdisj_3 hp
    have hr₃_eq_c : r₃'.1 = c :=
      Finset.eq_of_subset_of_card_le hr₃_sub_c (by rw [hc_card2, hreq2 r₃'.1 r₃'.2])
    refine ⟨hr₃_eq_c ▸ r₃'.2, ?_⟩
    have hsub_eq : (⟨c, hr₃_eq_c ▸ r₃'.2⟩ : {r : Finset P // r ∈ Req}) = r₃' := Subtype.ext hr₃_eq_c.symm
    rw [hsub_eq]
    exact (Finset.mem_filter.mp hr₃_Fx).2
  -- Step 3: Get a matching prescribing `r₁, r₂` at `x` -> proves `c ∈ Req`, `x ∈ elig c`, and `elig c = {x}`!
  let r₁' : {r : Finset P // r ∈ Req} := ⟨r₁, (Finset.mem_filter.mp hr₁I).1⟩
  let r₂' : {r : Finset P // r ∈ Req} := ⟨r₂, (Finset.mem_filter.mp hr₂I).1⟩
  obtain ⟨f₀, hf₀, hf₀1, hf₀2, hf₀x, hf₀y⟩ :=
    hprescribe2 x r₁' r₂' (fun h => hr₁₂_ne (congrArg Subtype.val h))
      (Finset.mem_filter.mp hr₁I).2 (Finset.mem_filter.mp hr₂I).2
  obtain ⟨hcR, hf₀c⟩ := hthird_eq_c f₀ hf₀ hf₀1 hf₀2 hf₀x hf₀y
  let c' : {r : Finset P // r ∈ Req} := ⟨c, hcR⟩
  have hxc : x ∈ elig c := hf₀c ▸ hf₀ c'
  have hc_priv : elig c = {x} := by
    ext y
    simp only [Finset.mem_singleton]
    constructor
    · intro hyc
      by_contra hyx
      obtain ⟨g, hg, hgc, hgx, hgy⟩ := hprescribe_other x y c' hyx hyc
      have hbal : ∀ v : S, (Finset.univ.filter fun r => f₀ r = v).card =
          (Finset.univ.filter fun r => g r = v).card := fun v => by
        by_cases hvx : v = x
        · subst hvx; rw [hf₀x, hgx]
        · rw [hf₀y v hvx, hgy v hvx]
      obtain ⟨f', hf', hf'_bal, hf'c_ne, hf'_keep⟩ :=
        cycle_switch_move_request hf₀ hg hbal hf₀c (hgc.symm ▸ hyx)
      have hr1_nec : r₁' ≠ c' := fun h => by
        have h1 : r₁ ⊆ r₁ ∪ r₂ := Finset.subset_union_left
        have h2 : r₁ = c := congrArg Subtype.val h
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hreq2 r₁ r₁'.2]; omega : 0 < r₁.card)
        exact (Finset.mem_sdiff.mp (h2 ▸ hp)).2 (h1 hp)
      have hr2_nec : r₂' ≠ c' := fun h => by
        have h1 : r₂ ⊆ r₁ ∪ r₂ := Finset.subset_union_right
        have h2 : r₂ = c := congrArg Subtype.val h
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hreq2 r₂ r₂'.2]; omega : 0 < r₂.card)
        exact (Finset.mem_sdiff.mp (h2 ▸ hp)).2 (h1 hp)
      obtain ⟨_, hf'c_eq⟩ := hthird_eq_c f' hf' (hf'_keep r₁' hf₀1 hr1_nec)
        (hf'_keep r₂' hf₀2 hr2_nec) (by rw [hf'_bal x, hf₀x]) (fun z hz => by rw [hf'_bal z, hf₀y z hz])
      exact hf'c_ne hf'c_eq
    · rintro rfl; exact hxc
  -- Step 4: Set `T := tgt x \ c` (`|T| = 3`); every two distinct pairs in `Inc.erase c` cover `T`.
  let T : Finset P := tgt x \ c
  have hT_sub : T ⊆ tgt x := Finset.sdiff_subset
  have hc_sub_tgt : c ⊆ tgt x := Finset.sdiff_subset
  have hT_card3 : T.card = 3 := by
    rw [Finset.card_sdiff_of_subset hc_sub_tgt, htgt x, hc_card2]
  have hTc_eq : tgt x \ T = c := Finset.sdiff_sdiff_eq_self hc_sub_tgt
  have hpair_cover : ∀ a ∈ Inc.erase c, ∀ b ∈ Inc.erase c, a ≠ b → T ⊆ a ∪ b := by
    intro a ha b hb hab
    obtain ⟨hac, haI⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbc, hbI⟩ := Finset.mem_erase.mp hb
    let a' : {r : Finset P // r ∈ Req} := ⟨a, (Finset.mem_filter.mp haI).1⟩
    let b' : {r : Finset P // r ∈ Req} := ⟨b, (Finset.mem_filter.mp hbI).1⟩
    obtain ⟨h, hh, hha, hhb, hhx, hhy⟩ :=
      hprescribe2 x a' b' (fun heq => hab (congrArg Subtype.val heq))
        (Finset.mem_filter.mp haI).2 (Finset.mem_filter.mp hbI).2
    have hhc : h c' = x := Finset.mem_singleton.mp (hc_priv ▸ hh c')
    have hFx_eq : (Finset.univ.filter fun r => h r = x) = {a', b', c'} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hr with rfl | rfl | rfl; exact hha; exact hhb; exact hhc
      · rw [hhx, Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun heq => hab (congrArg Subtype.val heq), fun heq => hac (congrArg Subtype.val heq)⟩),
          Finset.card_pair (fun heq => hbc (congrArg Subtype.val heq))]
    have h5 := hmust5 x h hh hhx hhy
    have hbi_eq : ((Finset.univ.filter fun r => h r = x).biUnion fun r => r.1) = a ∪ b ∪ c := by
      rw [hFx_eq]; ext p; simp [a', b', c']
    have hsub_tgt : a ∪ b ∪ c ⊆ tgt x :=
      Finset.union_subset
        (Finset.union_subset (helig_sub a a'.2 x (Finset.mem_filter.mp haI).2)
          (helig_sub b b'.2 x (Finset.mem_filter.mp hbI).2))
        hc_sub_tgt
    have heq_tgt : a ∪ b ∪ c = tgt x :=
      Finset.eq_of_subset_of_card_le hsub_tgt (by rw [htgt x, ← hbi_eq]; exact h5.ge)
    intro p hpT
    obtain ⟨hp_tgt, hp_notc⟩ := Finset.mem_sdiff.mp hpT
    rw [← heq_tgt] at hp_tgt
    exact (Finset.mem_union.mp hp_tgt).resolve_right hp_notc
  -- Step 5: For every `a ∈ Inc.erase c`, `T \ a` is nonempty and pairwise disjoint across `Inc.erase c`.
  let R3 : Finset (Finset P) := Inc.erase c
  have hR3_ge3 : 3 ≤ R3.card := by
    have hcI : c ∈ Inc := Finset.mem_filter.mpr ⟨hcR, hxc⟩
    rw [Finset.card_erase_of_mem hcI]; omega
  have homit_ne : ∀ a ∈ R3, 1 ≤ (T \ a).card := by
    intro a ha
    have haR : a ∈ Req := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1
    have h1 := Finset.card_sdiff_add_card_inter T a
    have h2 : (T ∩ a).card ≤ a.card := Finset.card_le_card Finset.inter_subset_right
    rw [hT_card3] at h1
    rw [hreq2 a haR] at h2
    omega
  have homit_disj : (R3 : Set (Finset P)).PairwiseDisjoint (fun a => T \ a) := by
    intro a ha b hb hab
    change Disjoint (T \ a) (T \ b)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨hpT, hp_na⟩ := Finset.mem_sdiff.mp hpa
    obtain ⟨_, hp_nb⟩ := Finset.mem_sdiff.mp hpb
    rcases Finset.mem_union.mp (hpair_cover a ha b hb hab hpT) with h1 | h2
    · exact hp_na h1
    · exact hp_nb h2
  have hsum_omit : ∑ a ∈ R3, (T \ a).card ≤ 3 := by
    rw [← Finset.card_biUnion homit_disj]
    exact (Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.sdiff_subset)).trans hT_card3.le
  have hR3_le3 : R3.card ≤ 3 := by
    calc R3.card = ∑ _a ∈ R3, 1 := by simp
      _ ≤ ∑ a ∈ R3, (T \ a).card := Finset.sum_le_sum homit_ne
      _ ≤ 3 := hsum_omit
  have hR3_eq3 : R3.card = 3 := by omega
  have homit_eq1 : ∀ a ∈ R3, (T \ a).card = 1 := by
    have hsum_eq : ∑ a ∈ R3, (T \ a).card = ∑ _a ∈ R3, 1 := by
      have hge : ∑ _a ∈ R3, 1 ≤ ∑ a ∈ R3, (T \ a).card := Finset.sum_le_sum homit_ne
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hR3_eq3] at hge ⊢
      omega
    intro a ha
    exact ((Finset.sum_eq_sum_iff_of_le homit_ne).mp hsum_eq.symm a ha).symm
  have hR3_sub_pow : R3 ⊆ T.powersetCard 2 := by
    intro a ha
    have haR : a ∈ Req := (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1
    have ha2 : a.card = 2 := hreq2 a haR
    have h1 := Finset.card_sdiff_add_card_inter T a
    rw [hT_card3, homit_eq1 a ha] at h1
    have hinter_eq : T ∩ a = a :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact Finset.mem_powersetCard.mpr ⟨hinter_eq ▸ Finset.inter_subset_left, ha2⟩
  have hR3_eq_pow : R3 = T.powersetCard 2 :=
    Finset.eq_of_subset_of_card_le hR3_sub_pow (by rw [Finset.card_powersetCard, hT_card3, hR3_eq3]; decide)
  refine ⟨T, hT_sub, hT_card3, ?_, ?_, ?_⟩
  · simpa [hTc_eq] using hcR
  · simpa [hTc_eq] using hc_priv
  · have hcI : c ∈ Inc := Finset.mem_filter.mpr ⟨hcR, hxc⟩
    change Inc = insert (tgt x \ T) (T.powersetCard 2)
    rw [hTc_eq, ← hR3_eq_pow, Finset.insert_erase hcI]

end StrictExcessOne

/-! ## Section 2: Monotone Deletion-Closure Operator & Pruning Characterization -/

section DeletionClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of the monotone forced-deletion operator: appends every arc `(u, v)` of `D` all of
whose common predecessors `p ∈ I(u) ∩ I(v)` already lose `(p, u)` or `(p, v)` in `L`. -/
noncomputable def deletionStep (D : Digraph V) (L : Finset (V × V)) : Finset (V × V) :=
  L ∪ (arcFinset D).filter fun e =>
    ∀ p ∈ inNeighbors D e.1 ∩ inNeighbors D e.2, (p, e.1) ∈ L ∨ (p, e.2) ∈ L

/-- A deletion set `L` is closed when every surviving arc retains at least one surviving common
predecessor. -/
def IsDeletionClosed (D : Digraph V) (L : Finset (V × V)) : Prop :=
  deletionStep D L = L

/-- Spanning subdigraph of `D` obtained by deleting every arc in `L`. -/
def prunedDigraph (D : Digraph V) (L : Finset (V × V)) : Digraph V where
  adj u v := D.adj u v ∧ (u, v) ∉ L
  loopless v h := D.loopless v h.1

/-- Least deletion-closed superset of `seed` under `deletionStep D`. -/
noncomputable def least_closed_deletions (D : Digraph V) (seed : Finset (V × V)) : Finset (V × V) :=
  (deletionStep D)^[(arcFinset D).card] seed

lemma subset_deletionStep (D : Digraph V) (L : Finset (V × V)) : L ⊆ deletionStep D L :=
  Finset.subset_union_left

lemma deletionStep_mono (D : Digraph V) {L₁ L₂ : Finset (V × V)} (h : L₁ ⊆ L₂) :
    deletionStep D L₁ ⊆ deletionStep D L₂ := by
  intro e he
  rcases Finset.mem_union.mp he with hL | hF
  · exact Finset.mem_union_left _ (h hL)
  · rcases Finset.mem_filter.mp hF with ⟨harc, hkill⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨harc, fun p hp => (hkill p hp).imp (fun h1 => h h1) (fun h2 => h h2)⟩)

lemma deletionStep_iterate_subset (D : Digraph V) (seed : Finset (V × V)) {m n : ℕ} (h : m ≤ n) :
    (deletionStep D)^[m] seed ⊆ (deletionStep D)^[n] seed := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_deletionStep D _)

lemma deletionStep_iterate_sub_union (D : Digraph V) (seed : Finset (V × V)) (n : ℕ) :
    (deletionStep D)^[n] seed ⊆ seed ∪ arcFinset D := by
  induction n with
  | zero => exact Finset.subset_union_left
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.union_subset ih ((Finset.filter_subset _ _).trans Finset.subset_union_right)

/-- `seed` is contained in `least_closed_deletions D seed`. -/
theorem subset_least_closed_deletions (D : Digraph V) (seed : Finset (V × V)) :
    seed ⊆ least_closed_deletions D seed :=
  deletionStep_iterate_subset D seed (Nat.zero_le _)

/-- `least_closed_deletions D seed` is a fixed point of `deletionStep D`. -/
theorem isDeletionClosed_least_closed_deletions (D : Digraph V) (seed : Finset (V × V)) :
    IsDeletionClosed D (least_closed_deletions D seed) := by
  let f := deletionStep D
  have hstab : ∃ m ≤ (arcFinset D).card, f (f^[m] seed) = f^[m] seed := by
    by_contra hnone
    push Not at hnone
    have hgrow : ∀ m ≤ (arcFinset D).card + 1, seed.card + m ≤ (f^[m] seed).card := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hsub : f^[m] seed ⊆ f (f^[m] seed) := subset_deletionStep D _
        have hne : f^[m] seed ≠ f (f^[m] seed) := fun heq => hnone m (by omega) heq.symm
        have hlt : (f^[m] seed).card < (f (f^[m] seed)).card :=
          Finset.card_lt_card ⟨hsub, fun h => hne (Finset.Subset.antisymm hsub h)⟩
        rw [Function.iterate_succ_apply']
        have := ih (by omega)
        omega
    have h1 := hgrow ((arcFinset D).card + 1) le_rfl
    have h2 : (f^[(arcFinset D).card + 1] seed).card ≤ seed.card + (arcFinset D).card :=
      (Finset.card_le_card (deletionStep_iterate_sub_union D seed _)).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, hfix⟩ := hstab
  have hconst : ∀ k : ℕ, f^[m + k] seed = f^[m] seed := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, hfix]
  have heq : least_closed_deletions D seed = f^[m] seed := by
    unfold least_closed_deletions
    have hsub : (arcFinset D).card = m + ((arcFinset D).card - m) := by omega
    rw [hsub]
    exact hconst ((arcFinset D).card - m)
  unfold IsDeletionClosed
  rw [heq]
  exact hfix

/-- `least_closed_deletions D seed` is contained in every deletion-closed superset of `seed`. -/
theorem least_closed_deletions_min (D : Digraph V) {seed C : Finset (V × V)}
    (hsub : seed ⊆ C) (hclosed : IsDeletionClosed D C) :
    least_closed_deletions D seed ⊆ C := by
  suffices h : ∀ n : ℕ, (deletionStep D)^[n] seed ⊆ C from h (arcFinset D).card
  intro n
  induction n with
  | zero => exact hsub
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (deletionStep_mono D ih).trans (by rw [hclosed])

/-- Exact equivalence: deleting `L` leaves an arc-dominated digraph iff `L` is deletion-closed. -/
theorem isArcDominated_prunedDigraph_iff_isDeletionClosed (D : Digraph V) (L : Finset (V × V)) :
    IsArcDominated (prunedDigraph D L) ↔ IsDeletionClosed D L := by
  constructor
  · intro hdom
    apply Finset.Subset.antisymm _ (subset_deletionStep D L)
    intro e he
    rcases Finset.mem_union.mp he with hL | hF
    · exact hL
    · rcases Finset.mem_filter.mp hF with ⟨harc, hkill⟩
      by_contra he_notL
      have hadj : (prunedDigraph D L).adj e.1 e.2 := ⟨(Finset.mem_filter.mp harc).2, he_notL⟩
      obtain ⟨p, ⟨hpu, hpuL⟩, ⟨hpv, hpvL⟩⟩ := hdom e.1 e.2 hadj
      rcases hkill p (Finset.mem_inter.mpr ⟨mem_inNeighbors_iff.mpr hpu, mem_inNeighbors_iff.mpr hpv⟩) with h1 | h2
      · exact hpuL h1
      · exact hpvL h2
  · intro hclosed u v ⟨huv, huvL⟩
    by_contra hno
    push Not at hno
    have hmem : (u, v) ∈ deletionStep D L := by
      refine Finset.mem_union_right L (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, fun p hp => ?_⟩)
      rcases Finset.mem_inter.mp hp with ⟨hpu, hpv⟩
      by_contra hboth
      push Not at hboth
      exact hno p ⟨mem_inNeighbors_iff.mp hpu, hboth.1⟩ ⟨mem_inNeighbors_iff.mp hpv, hboth.2⟩
    rw [hclosed] at hmem
    exact huvL hmem

/-- Exact equivalence: a digraph with `δ⁺ ≥ 4` has a `4`-out-regular arc-dominated spanning
subdigraph iff there exists a deletion-closed subset `L ⊆ arcFinset D` deleting exactly
`outDeg D v - 4` arcs from every row `v`. -/
theorem exists_four_outRegular_arcDominated_pruning_iff
    {D : Digraph V} (hdeg : ∀ v : V, 4 ≤ outDeg D v) :
    (∃ D' : Digraph V,
      (∀ u v : V, D'.adj u v → D.adj u v) ∧ IsArcDominated D' ∧ ∀ v : V, outDeg D' v = 4) ↔
    (∃ L : Finset (V × V), L ⊆ arcFinset D ∧ IsDeletionClosed D L ∧
      ∀ v : V, (L.filter fun e => e.1 = v).card = outDeg D v - 4) := by
  constructor
  · rintro ⟨D', hsub, hdom', hreg'⟩
    let L : Finset (V × V) := arcFinset D \ arcFinset D'
    have hpruned_eq : prunedDigraph D L = D' := by
      ext u v
      simp only [prunedDigraph, L, Finset.mem_sdiff, arcFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_not]
      exact ⟨fun ⟨h1, h2⟩ => h2 h1, fun h => ⟨hsub u v h, fun _ => h⟩⟩
    refine ⟨L, Finset.sdiff_subset,
      (isArcDominated_prunedDigraph_iff_isDeletionClosed D L).mp (hpruned_eq.symm ▸ hdom'), ?_⟩
    intro v
    have hsplit : (outNeighbors D v).card =
        (outNeighbors D' v).card + (L.filter fun e => e.1 = v).card := by
      have hbij : (L.filter fun e => e.1 = v).card = (outNeighbors D v \ outNeighbors D' v).card := by
        refine Finset.card_bij (fun e _ => e.2)
          (fun e he => by
            rcases Finset.mem_filter.mp he with ⟨heL, hv1⟩
            rcases Finset.mem_sdiff.mp heL with ⟨hD, hnotD'⟩
            refine Finset.mem_sdiff.mpr ⟨mem_outNeighbors_iff.mpr (hv1 ▸ (Finset.mem_filter.mp hD).2), ?_⟩
            intro h'
            exact hnotD' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1.symm ▸ mem_outNeighbors_iff.mp h'⟩))
          (fun e₁ he₁ e₂ he₂ h => Prod.ext
            ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h)
          (fun w hw => by
            rcases Finset.mem_sdiff.mp hw with ⟨hwD, hwnD'⟩
            exact ⟨(v, w), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_outNeighbors_iff.mp hwD⟩,
               fun h => hwnD' (mem_outNeighbors_iff.mpr (Finset.mem_filter.mp h).2)⟩, rfl⟩, rfl⟩)
      rw [hbij]
      have hsubO : outNeighbors D' v ⊆ outNeighbors D v := fun w hw =>
        mem_outNeighbors_iff.mpr (hsub v w (mem_outNeighbors_iff.mp hw))
      rw [Finset.card_sdiff_of_subset hsubO]
      have hle := Finset.card_le_card hsubO
      omega
    rw [card_outNeighbors, card_outNeighbors, hreg' v] at hsplit
    have := hdeg v
    omega
  · rintro ⟨L, hLsub, hclosed, hrow⟩
    refine ⟨prunedDigraph D L, fun _ _ h => h.1,
      (isArcDominated_prunedDigraph_iff_isDeletionClosed D L).mpr hclosed, ?_⟩
    intro v
    have hbij : (L.filter fun e => e.1 = v).card =
        (outNeighbors D v \ outNeighbors (prunedDigraph D L) v).card := by
      refine Finset.card_bij (fun e _ => e.2)
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨heL, hv1⟩
          refine Finset.mem_sdiff.mpr
            ⟨mem_outNeighbors_iff.mpr (hv1 ▸ (Finset.mem_filter.mp (hLsub heL)).2), fun h => ?_⟩
          exact (mem_outNeighbors_iff.mp h).2 (hv1 ▸ heL))
        (fun e₁ he₁ e₂ he₂ h => Prod.ext
          ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h)
        (fun w hw => by
          rcases Finset.mem_sdiff.mp hw with ⟨hwD, hwnP⟩
          have hwL : (v, w) ∈ L := by
            by_contra hnotL
            exact hwnP (mem_outNeighbors_iff.mpr ⟨mem_outNeighbors_iff.mp hwD, hnotL⟩)
          exact ⟨(v, w), Finset.mem_filter.mpr ⟨hwL, rfl⟩, rfl⟩)
    have hsubO : outNeighbors (prunedDigraph D L) v ⊆ outNeighbors D v := fun w hw =>
      mem_outNeighbors_iff.mpr (mem_outNeighbors_iff.mp hw).1
    have hsd := Finset.card_sdiff_of_subset hsubO
    have hle := Finset.card_le_card hsubO
    rw [card_outNeighbors, card_outNeighbors] at hsd hle
    have hrv := hrow v
    have hdv := hdeg v
    omega

/-- In an arc-dominated digraph with `δ⁺ ≥ 4` that is minimal under single-arc deletions preserving
arc-domination and `δ⁺ ≥ 4`, every out-neighbor `w` of a high vertex `x` (`4 < outDeg D x`) is an
endpoint of some arc whose unique common predecessor is `x`. -/
theorem minimal_arcDominated_high_targets_covered
    {D : Digraph V} (hdom : IsArcDominated D) (hdeg : ∀ v : V, 4 ≤ outDeg D v)
    (hmin : ∀ u v : V, D.adj u v →
      ¬ (IsArcDominated (deleteArc D u v) ∧ ∀ z : V, 4 ≤ outDeg (deleteArc D u v) z))
    {x : V} (hx : 4 < outDeg D x) {w : V} (hxw : D.adj x w) :
    ∃ u v : V, D.adj u v ∧ (u = w ∨ v = w) ∧ inNeighbors D u ∩ inNeighbors D v = {x} := by
  have hdeg_del : ∀ z : V, 4 ≤ outDeg (deleteArc D x w) z := by
    intro z
    by_cases hzx : z = x
    · subst hzx
      have heq : outNeighbors (deleteArc D z w) z = (outNeighbors D z).erase w := by
        ext y; simp [outNeighbors, deleteArc, and_comm]
      rw [← card_outNeighbors, heq, Finset.card_erase_of_mem (mem_outNeighbors_iff.mpr hxw),
        card_outNeighbors]
      omega
    · have heq : outNeighbors (deleteArc D x w) z = outNeighbors D z := by
        ext y; simp [outNeighbors, deleteArc, hzx]
      rw [← card_outNeighbors, heq, card_outNeighbors]
      exact hdeg z
  have hnot_dom : ¬ IsArcDominated (deleteArc D x w) := fun hd => hmin x w hxw ⟨hd, hdeg_del⟩
  unfold IsArcDominated at hnot_dom
  push Not at hnot_dom
  obtain ⟨u, v, huv_del, hno_p⟩ := hnot_dom
  have huv : D.adj u v := huv_del.1
  obtain ⟨p₀, hp₀u, hp₀v⟩ := hdom u v huv
  have hpar_eq : ∀ p : V, D.adj p u → D.adj p v → p = x ∧ (u = w ∨ v = w) := by
    intro p hpu hpv
    have hkill := hno_p p
    by_contra hbad
    apply hkill
    · refine ⟨hpu, fun ⟨hpx, huw⟩ => hbad ⟨hpx, Or.inl huw⟩⟩
    · refine ⟨hpv, fun ⟨hpx, hvw⟩ => hbad ⟨hpx, Or.inr hvw⟩⟩
  refine ⟨u, v, huv, (hpar_eq p₀ hp₀u hp₀v).2, ?_⟩
  ext p
  simp only [Finset.mem_inter, mem_inNeighbors_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hpu, hpv⟩ => (hpar_eq p hpu hpv).1, fun h => h ▸ (hpar_eq p₀ hp₀u hp₀v).1 ▸ ⟨hp₀u, hp₀v⟩⟩

end DeletionClosure

end DATG.Core.EndpointAssignment

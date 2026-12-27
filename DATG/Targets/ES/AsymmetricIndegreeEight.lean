/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.DPCG
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Targets.ES
import DATG.Targets.ES.IndegreeFive

/-!
# DATG.Targets.ES.AsymmetricIndegreeEight — Sharpened Minimum-QK Pruning, Exact `q₂ ≤ ⌊n/2⌋` for `Δ⁻ ≤ 8, Δ⁻_asym ≤ 5`, Uniform Half-Credit at `Δ⁻ ≤ 2`, Fractional Coverage & Weighted Tournaments

Lean 4.35 formalization of the exact theorems of Helium B5 and Helium B4 atop
`DATG.Targets.ES.IndegreeFive` and `DATG.Core.Coverage` (digons allowed and out-degree `Δ⁺`
unbounded throughout):

1. **Helium B5 Theorem 1 — Sharpened Minimum-QK Pruning Lemma (all `d ≥ 2`):**
   - Dual disabled-set cap `|Dis(R')| ≤ min(δ + u', d * u')`, zero-removal collapse
     (`u' = 0 → Dis(R') = ∅ ∧ s' = 0 ∧ J_S(R') = ∅ ∧ E = 0 ∧ σ = 0`), monotone full-degree
     `A`-swap `S(R')`, and the unweakened bounds
     `d * E + (d - 1) * τ + σ ≤ (d - 1) * y + δ` and
     `(d + 1) * E + d * τ + σ + u' ≤ d * y + s'`
     (`sharpened_pruning_from_decomp`, `min_qk_sharpened_pruning_engine`,
     `sharpened_pruning_no_swap`).
2. **Helium B5 Theorem 2 — Exact `q₂(D) ≤ ⌊n/2⌋` for `Δ⁻(D) ≤ 8` with `Δ⁻_asym(D) ≤ 5`:**
   - Main theorem `deltaIn_le_eight_asym_le_five_q2_le_half` (for all `5 ≤ d ≤ 8`, in fact
     all `1 ≤ d ≤ 8`), plus explicit corollaries
     `deltaIn_le_six_asym_le_five_noAsymC3_q2_le_half`,
     `deltaIn_le_seven_asym_le_five_noAsymC3_q2_le_half`,
     `deltaIn_le_eight_asym_le_five_noAsymC3C4_q2_le_half`, and Corollary 2.1
     (`deltaIn_le_six_asym_le_five_delta_ge_five`).
3. **Helium B5 Uniform Half-Credit at `Δ⁻ ≤ 2`:**
   - `deltaIn_le_two_halfCredit`: every finite loopless digraph `G` (sinks and digons allowed)
     with `Δ⁻(G) ≤ 2` has a quasi-kernel `R₀` satisfying `|V(G)| ≤ |R₀| + 2 * |I_G(R₀)|`.
4. **Helium B4 Exact Fractional Coverage & Weighted Tournament Theorems:**
   - `strong_reduction_gammaCov`, `privateSource_necessity_vQK_gammaCov`,
     `privateSource_sinkFree_implies_gammaCov`.
   - `deltaIn_le_two_gammaCov_ge_half`.
   - `weighted_anchor_identity`, `tournament_weighted_absorbing_king`,
     `tournament_gammaCov_gt_half`.
   - `deltaIn_le_four_extraPredecessor_theorem` and
     `deltaIn_le_four_no_pred_wQ_le_two_thirds`.
-/

namespace DATG.Targets.ES.AsymmetricIndegreeEight

open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.IndegreeFive
open scoped BigOperators Classical

/-! ## Shared Helpers -/

section SharedHelpers

variable {V : Type*}

/-- Asymmetric arc subgraph of a `Coverage.Digraph`. -/
def asymCov (D : Coverage.Digraph V) : Coverage.Digraph V where
  adj u v := D.adj u v ∧ ¬ D.adj v u
  loopless v h := D.loopless v h.1

/-- In-degree of a vertex in a `Coverage.Digraph`. -/
noncomputable def inDegCov [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (v : V) : ℕ :=
  (D.inN {v}).card

/-- `covToHR` preserves vertex in-degrees. -/
lemma covToHR_inDeg_eq [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (v : V) :
    (covToHR D).inDeg v = (D.inN {v}).card := by
  have heq : (covToHR D).inNbrsOn Finset.univ v = D.inN {v} := by
    ext u
    simp [HoleRotation.Digraph.mem_inNbrsOn, Coverage.Digraph.mem_inN, covToHR]
  dsimp only [HoleRotation.Digraph.inDeg, HoleRotation.Digraph.inDegOn]
  rw [heq]

/-- `covToHR` commutes with `asym`. -/
lemma covToHR_asym_eq (D : Coverage.Digraph V) :
    covToHR (asymCov D) = (covToHR D).asym := rfl

/-- `covToHR` preserves `inNbrsSet` / `inN`. -/
lemma covToHR_inNbrsSet_eq [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (S : Finset V) :
    (covToHR D).inNbrsSet S = D.inN S := by
  ext u
  rw [Coverage.Digraph.mem_inN]
  change u ∈ Finset.univ.filter (fun u => ∃ x ∈ S, D.adj u x) ↔ ∃ x ∈ S, D.adj u x
  simp

/-- `covToHR` preserves `closedIn`. -/
lemma covToHR_closedIn_eq [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (S : Finset V) :
    (covToHR D).closedIn S = D.closedIn S := by
  ext u
  simp [HoleRotation.Digraph.mem_closedIn, Coverage.Digraph.mem_closedIn, covToHR]

/-- `covToHR` preserves `closedInOn`. -/
lemma covToHR_closedInOn_eq [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (F S : Finset V) :
    (covToHR D).closedInOn F S = D.closedInOn F S := by
  ext u
  simp [HoleRotation.Digraph.mem_closedInOn, Coverage.Digraph.mem_closedInOn, covToHR, and_comm]

/-- `covToHR` preserves `IsQuasiKernel` at distance 2. -/
lemma covToHR_isQuasiKernel_iff [Fintype V] [DecidableEq V] (D : Coverage.Digraph V) (Q : Finset V) :
    (covToHR D).IsQuasiKernel 2 Q ↔ D.IsQuasiKernel Q :=
  (hrToCov_isQuasiKernel_iff (covToHR D) Q).symm

/-- `covToHR` preserves `IsQuasiKernelOn` at distance 2. -/
lemma covToHR_isQuasiKernelOn_iff [Fintype V] [DecidableEq V] (D : Coverage.Digraph V)
    (F Q : Finset V) :
    (covToHR D).IsQuasiKernelOn F 2 Q ↔ D.IsQuasiKernelOn F Q := by
  simp only [HoleRotation.Digraph.IsQuasiKernelOn, Coverage.Digraph.IsQuasiKernelOn]
  have h2_eq : ∀ hQF : Q ⊆ F, (covToHR D).iterClosedInOn F 2 Q = D.closedInOn F (D.closedInOn F Q) := by
    intro hQF
    rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn,
      HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
      covToHR_closedInOn_eq, covToHR_closedInOn_eq]
    congr 2
    ext u; simp only [Finset.mem_inter]; exact ⟨fun h => h.2, fun h => ⟨hQF h, h⟩⟩
  exact ⟨fun ⟨hQF, hInd, hAbs⟩ => ⟨hQF, hInd, h2_eq hQF ▸ hAbs⟩,
    fun ⟨hQF, hInd, hAbs⟩ => ⟨hQF, hInd, (h2_eq hQF).symm ▸ hAbs⟩⟩

/-- Every element under a finite permutation has a positive period. -/
private lemma perm_exists_period {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]
    exact heq

/-- Finite permutation reachability is symmetric and backward-reachable. -/
private lemma perm_iter_symm {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p := by
    calc k ≤ k + 1 := Nat.le_succ k
      _ = (k + 1) * 1 := (mul_one _).symm
      _ ≤ (k + 1) * p := Nat.mul_le_mul_left (k + 1) hp
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := by
    intro n x
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by
    apply σ.injective.iterate m
    rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

/-- `TransGen` followed by `ReflTransGen` stays `TransGen`. -/
private lemma transGen_of_trans_reflTrans {β : Type*} {r : β → β → Prop} {a b c : β}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

/-- Union of two `H`-acyclic sets with zero arcs from the second into the first is `H`-acyclic. -/
private lemma isAcyclic_union_of_no_back_arcs (H : HoleRotation.Digraph V) {A B : Finset V}
    (hA : H.IsAcyclic A) (hB : H.IsAcyclic B)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) : H.IsAcyclic (A ∪ B) := by
  intro v hv
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
  by_cases hhasB : ∃ i < k, f i ∈ B
  · rcases hhasB with ⟨i₀, hi₀, hfi₀B⟩
    have hstay : ∀ t : ℕ, f ((i₀ + t) % k) ∈ B := by
      intro t
      induction t with
      | zero => simpa [Nat.mod_eq_of_lt hi₀] using hfi₀B
      | succ t ih =>
        have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
        have hs := hstep ((i₀ + t) % k) hlt
        have hnext_mem : f ((i₀ + (t + 1)) % k) ∈ A ∪ B ∧
            H.adj (f ((i₀ + t) % k)) (f ((i₀ + (t + 1)) % k)) := by
          by_cases hlast : (i₀ + t) % k + 1 < k
          · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
              rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
              conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            rw [hmod]; exact ⟨hs.2.1, hs.2.2⟩
          · have hlt' := Nat.mod_lt (i₀ + t) hk
            have hlast' : (i₀ + t) % k + 1 = k := by omega
            have hmod : (i₀ + (t + 1)) % k = 0 := by
              have hdm := Nat.div_add_mod (i₀ + t) k
              have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            rw [hlast', hfk, ← hf0] at hs
            rw [hmod]; exact ⟨hs.2.1, hs.2.2⟩
        rcases Finset.mem_union.mp hnext_mem.1 with hA' | hB'
        · exact False.elim (hno _ ih _ hA' hnext_mem.2)
        · exact hB'
    have hallB : ∀ i < k, f i ∈ B := fun i hi => by
      let t := (i + k - i₀) % k
      have hmod : (i₀ + t) % k = i := by
        have h1 : (i₀ + (i + k - i₀) % k) % k = (i₀ + (i + k - i₀)) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show i₀ + (i + k - i₀) = i + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [← hmod]; exact hstay t
    apply hB v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallB i hi, ?_, (hstep i hi).2.2⟩⟩
    by_cases hlt : i + 1 < k
    · exact hallB (i + 1) hlt
    · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallB 0 hk
  · push Not at hhasB
    have hallA : ∀ i < k, f i ∈ A := fun i hi =>
      (Finset.mem_union.mp (hstep i hi).1).resolve_right (hhasB i hi)
    apply hA v
    rw [HoleRotation.Digraph.transGen_iff_exists_walk]
    refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallA i hi, ?_, (hstep i hi).2.2⟩⟩
    by_cases hlt : i + 1 < k
    · exact hallA (i + 1) hlt
    · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallA 0 hk

/-- Lexicographic maximizer of `(f, g)` on a nonempty finset. -/
private lemma exists_lex_max {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (g : α → ℕ) :
    ∃ x ∈ s, ∀ y ∈ s, f y < f x ∨ (f y = f x ∧ g y ≤ g x) := by
  obtain ⟨x₀, hx₀, hfmax⟩ := s.exists_max_image f hs
  let t : Finset α := s.filter fun y => f y = f x₀
  have ht : t.Nonempty := ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
  obtain ⟨x, hx, hgmax⟩ := t.exists_max_image g ht
  have hx_mem : x ∈ s := (Finset.mem_filter.1 hx).1
  have hfx : f x = f x₀ := (Finset.mem_filter.1 hx).2
  refine ⟨x, hx_mem, fun y hy => ?_⟩
  have hle : f y ≤ f x := by rw [hfx]; exact hfmax y hy
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hgmax y (Finset.mem_filter.2 ⟨hy, heq.trans hfx⟩)⟩

/-- Core two-color partition for any subset `T` with `d⁻(H[T]) ≤ 2` (loops absent, digons allowed):
`T = R ∪ B` disjoint with both `R, B` acyclic in `H.asym` and `R` cardinality-maximal. -/
lemma subset_inDeg_le_two_asym_two_color [Fintype V] (H : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, H.inDegOn T v ≤ 2) :
    ∃ R B : Finset V,
      R ⊆ T ∧ B ⊆ T ∧ Disjoint R B ∧ R ∪ B = T ∧
      H.asym.IsAcyclic R ∧ H.asym.IsAcyclic B ∧
      (∀ R' : Finset V, R' ⊆ T → H.asym.IsAcyclic R' → R'.card ≤ R.card) := by
  let α := {v : V // v ∈ T}
  let Gb : HoleRotation.Digraph α :=
    { adj := fun u v => H.asym.adj u.1 v.1
      loopless := fun u => H.asym.loopless u.1 }
  let G : LoopDigraph α := ⟨Gb.adj⟩
  have hGb_ori : Gb.IsOriented := fun u v huv hvu => H.asym_isOriented u.1 v.1 huv hvu
  have hG_Δ : ∀ v : α, G.inDeg v ≤ 2 := by
    intro v
    have hsub : (G.inNbrsOn Finset.univ v).image Subtype.val ⊆ H.inNbrsOn T v.1 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
      exact H.mem_inNbrsOn.mpr ⟨x.2, (G.mem_inNbrsOn.mp hx).2.1⟩
    calc G.inDeg v
        = ((G.inNbrsOn Finset.univ v).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ H.inDegOn T v.1 := Finset.card_le_card hsub
      _ ≤ 2 := hΔ v.1 v.2
  have hG_loops : G.loops.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    exact Gb.loopless v (G.mem_loops.mp hv)
  obtain ⟨Rα, Bα, hdisjα, hRα_acyc, hBα_acyc, hRα_max, h2h⟩ :=
    two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => h) hG_Δ
  rw [hG_loops] at h2h
  have hRBα_univ : Rα ∪ Bα = Finset.univ := by
    have h2h' : 2 * (Finset.univ \ (Rα ∪ Bα)).card ≤ 0 := by
      refine le_trans (le_of_eq (congrArg (2 * ·) (congrArg Finset.card ?_))) h2h
      ext x; simp
    have h0 : (Finset.univ \ (Rα ∪ Bα)).card = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left (by simpa using h2h') (by decide : 0 < 2))
    have hemp : Finset.univ \ (Rα ∪ Bα) = ∅ := Finset.card_eq_zero.mp h0
    ext x
    constructor
    · intro _; exact Finset.mem_univ x
    · intro hx
      by_contra hnot
      have : x ∈ Finset.univ \ (Rα ∪ Bα) := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub : R ⊆ T := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub : B ⊆ T := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hdisj : Disjoint R B := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, hu₂, heq⟩
    have : u₂ = u₁ := Subtype.ext heq
    exact Finset.disjoint_left.mp hdisjα hu₁ (this ▸ hu₂)
  have hunion : R ∪ B = T := by
    ext v
    constructor
    · intro hv
      rcases Finset.mem_union.mp hv with h | h
      · exact hR_sub h
      · exact hB_sub h
    · intro hvT
      have hmem : (⟨v, hvT⟩ : α) ∈ Rα ∪ Bα := by rw [hRBα_univ]; exact Finset.mem_univ _
      rcases Finset.mem_union.mp hmem with hR | hB
      · exact Finset.mem_union_left B (Finset.mem_image.mpr ⟨⟨v, hvT⟩, hR, rfl⟩)
      · exact Finset.mem_union_right R (Finset.mem_image.mpr ⟨⟨v, hvT⟩, hB, rfl⟩)
  have hlift_acyc : ∀ (Sα : Finset α), Gb.IsAcyclic Sα → H.asym.IsAcyclic (Sα.image Subtype.val) := by
    intro Sα hSα v hv
    have hvS : v ∈ Sα.image Subtype.val := by
      cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hvT : v ∈ T := by rcases Finset.mem_image.mp hvS with ⟨u, _, rfl⟩; exact u.2
    have hmem : ∀ {a : V} (ha : a ∈ T), a ∈ Sα.image Subtype.val → (⟨a, ha⟩ : α) ∈ Sα := by
      intro a ha himg
      rcases Finset.mem_image.mp himg with ⟨u, hu, heq⟩
      have : u = ⟨a, ha⟩ := Subtype.ext heq
      exact this ▸ hu
    have hwalk : ∀ {a b : V}, Relation.TransGen (H.asym.stepIn (Sα.image Subtype.val)) a b →
        ∀ (ha : a ∈ T) (hb : b ∈ T), Relation.TransGen (Gb.stepIn Sα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single hxy =>
        intro ha hb
        exact Relation.TransGen.single ⟨hmem ha hxy.1, hmem hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb
        have hyT : y ∈ T := by rcases Finset.mem_image.mp hyz.1 with ⟨u, _, rfl⟩; exact u.2
        exact Relation.TransGen.tail (ih ha hyT) ⟨hmem hyT hyz.1, hmem hb hyz.2.1, hyz.2.2⟩
    exact hSα ⟨v, hvT⟩ (hwalk hv hvT hvT)
  have hR_max : ∀ R' : Finset V, R' ⊆ T → H.asym.IsAcyclic R' → R'.card ≤ R.card := by
    intro R' hR'T hR'_acyc
    let R'α : Finset α := Finset.univ.filter fun u => u.1 ∈ R'
    have hR'α_acyc : G.IsAcyclic R'α := by
      intro u hu
      have hwalk : ∀ {a b : α}, Relation.TransGen (G.stepIn R'α) a b →
          Relation.TransGen (H.asym.stepIn R') a.1 b.1 := by
        intro a b hab
        induction hab with
        | single hxy =>
          exact Relation.TransGen.single
            ⟨(Finset.mem_filter.mp hxy.1).2, (Finset.mem_filter.mp hxy.2.1).2, hxy.2.2⟩
        | tail _ hyz ih =>
          exact Relation.TransGen.tail ih
            ⟨(Finset.mem_filter.mp hyz.1).2, (Finset.mem_filter.mp hyz.2.1).2, hyz.2.2⟩
      exact hR'_acyc u.1 (hwalk hu)
    have hcard_eq : R'α.card = R'.card := by
      have himg : R'α.image Subtype.val = R' := by
        ext v
        simp only [R'α, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hv => ⟨⟨v, hR'T hv⟩, hv, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    calc R'.card = R'α.card := hcard_eq.symm
      _ ≤ Rα.card := hRα_max R'α hR'α_acyc
      _ = R.card := (Finset.card_image_of_injective Rα Subtype.val_injective).symm
  exact ⟨R, B, hR_sub, hB_sub, hdisj, hunion, hlift_acyc Rα hRα_acyc, hlift_acyc Bα hBα_acyc, hR_max⟩

end SharedHelpers

/-! ## Block 1: Helium B5 Theorem 1 — Sharpened Minimum-QK Pruning Lemma (all `d ≥ 2`) -/

section SharpenedPruning

variable {V : Type*} [Fintype V]

/-- Parametric sharpened pruning lemma over any subset `S_cap ⊆ S₀`: setting `S_cap = S₀` yields
the full-degree `A`-swap `S(R')` of Helium B5 Theorem 1, and setting `S_cap = ∅` yields the
unweakened zero-swap inequality `(d + 1) * E + d * τ + σ + u ≤ d * y`. -/
private lemma pruning_sharpened_core (D : HoleRotation.Digraph V) {d : ℕ} (hd : 1 ≤ d)
    (hΔ : ∀ v : V, D.inDeg v ≤ d)
    {Q P : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hPQ : P ⊆ Q) (hPA : D.inNbrsSet P = D.inNbrsSet Q)
    {priv : V → V} (hpriv_inj : Set.InjOn priv P)
    (hpriv_spec : ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p)
    {ex : V → V}
    (hex : ∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ Finset.univ \ D.closedIn Q)
    {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn (Finset.univ \ D.closedIn Q) 2 R₀)
    (S_cap : Finset V)
    (hS_cap :
      let A := D.inNbrsSet Q
      let F := Finset.univ \ D.closedIn Q
      let X := Q \ P
      let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
      let T := F.filter (fun v => 0 < w v)
      let D₀ := T ∩ D.closedInOn F R₀
      let U₀ := P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
      let Dis₀ := A.filter (fun a => ∀ p ∈ P \ U₀, ¬ D.adj a p)
      S_cap ⊆ Dis₀.filter (fun a =>
        D.inDegOn F a = d ∧
        (∀ r ∈ R₀, ¬ D.adj a r) ∧
        (∀ r ∈ R₀, ¬ D.adj r a) ∧
        (∀ x ∈ X, ex x ∉ D₀ → ¬ D.adj a x))) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    let X := Q \ P
    let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
    let T := F.filter (fun v => 0 < w v)
    let Z := F \ T
    let δ := A.card - P.card
    let y := Z.card + δ
    let D₀ := T ∩ D.closedInOn F R₀
    let E := ∑ v ∈ D₀, (w v - 1)
    let τ := (T ∩ D.inNbrsOnSet F R₀).card
    let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
    ∃ R' : Finset V,
      let U := P.filter (fun p => ∃ r ∈ R', D.adj p r)
      let Dis := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
      let S := S_cap ∩ Dis
      let J := F.filter (fun v => ∀ a ∈ (A \ Dis) ∪ S_cap, ¬ D.adj v a)
      let u := U.card
      let s := S.card
      R' ⊆ R₀ ∧
      R₀ ∩ T ⊆ R' ∧
      D₀ ⊆ D.closedInOn F R' ∧
      J ⊆ D.iterClosedInOn F 2 R' ∧
      Dis.card ≤ min (δ + u) (d * u) ∧
      (u = 0 → Dis = ∅ ∧ s = 0 ∧ J = ∅ ∧ E = 0 ∧ σ = 0) ∧
      (0 < E → 1 ≤ u) ∧
      E + τ + u ≤ (R' ∩ Z).card + s ∧
      (R' ∩ Z).card + s ≤ Z.card + s ∧
      (R' ∩ Z).card ≤ (τ - σ) + d * (Dis.card - s) ∧
      E + σ + (d - 1) * s + u ≤ d * Dis.card ∧
      E + σ + (d - 1) * s ≤ min (d * δ + (d - 1) * u) ((d * d - 1) * u) ∧
      d * E + (d - 1) * τ + σ ≤ (d - 1) * y + δ ∧
      (d + 1) * E + d * τ + σ + u ≤ d * y + s := by
  intro A F X w T Z δ y D₀ E τ σ
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  change D.inNbrsSet P = A at hPA
  have hdisj_QA : Disjoint Q A := Finset.disjoint_left.mpr fun q hqQ hqA => by
    rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩
    exact hQ.2.1 q hqQ q' hq'Q hqq'
  have hdisj_FQ : Disjoint F Q := Finset.disjoint_left.mpr fun v hvF hvQ =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inl hvQ))
  have hdisj_FA : Disjoint F A := Finset.disjoint_left.mpr fun v hvF hvA => by
    rcases (Finset.mem_filter.mp hvA).2 with ⟨q, hqQ, hvq⟩
    exact (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_no_Q : ∀ v ∈ F, ∀ q ∈ Q, ¬ D.adj v q := fun v hvF q hqQ hvq =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_exit_A : ∀ v ∈ F, ∃ a ∈ A, D.adj v a := by
    intro v hvF
    have hvNotB : v ∉ D.closedIn Q := (Finset.mem_sdiff.mp hvF).2
    have hv2 : v ∈ D.iterClosedIn 2 Q := hQ.2.2 (Finset.mem_univ v)
    rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
    rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
    · exact False.elim (hvNotB hv1)
    · rcases D.mem_closedIn.mp hu1 with huQ | ⟨q, hqQ, huq⟩
      · exact False.elim (hF_no_Q v hvF u huQ hvu)
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩, hvu⟩
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hpP, rfl⟩; exact (hpriv_spec p hpP).1
    rw [← Finset.card_image_of_injOn hpriv_inj]
    exact Finset.card_le_card hsub
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  have hD₀_split : D₀ = (R₀ ∩ T) ∪ I_R₀ := by
    ext v
    simp only [D₀, I_R₀, Finset.mem_inter, Finset.mem_union, D.mem_closedInOn,
      HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
    constructor
    · rintro ⟨hvT, hvF, hvR | hexR⟩
      · exact Or.inl ⟨hvR, hvT⟩
      · exact Or.inr ⟨hvT, hvF, hexR⟩
    · rintro (⟨hvR, hvT⟩ | ⟨hvT, hvF, hexR⟩)
      · exact ⟨hvT, hR₀_F hvR, Or.inl hvR⟩
      · exact ⟨hvT, hvF, Or.inr hexR⟩
  have hdisj_R₀T_I : Disjoint (R₀ ∩ T) I_R₀ := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hv2).2).2 with ⟨r, hrR₀, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp hv1).1 r hrR₀ hvr
  have hsum_w_D₀ : ∑ v ∈ D₀, w v = E + τ + (R₀ ∩ T).card := by
    have h1 : ∑ v ∈ D₀, (w v - 1) + D₀.card = ∑ v ∈ D₀, w v := by
      have hsum1 : ∑ v ∈ D₀, (w v - 1) + ∑ _v ∈ D₀, 1 = ∑ v ∈ D₀, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
        omega
      simpa using hsum1
    have hD₀_card : D₀.card = (R₀ ∩ T).card + τ := by
      rw [hD₀_split, Finset.card_union_of_disjoint hdisj_R₀T_I]
    dsimp only [E, τ] at h1 hD₀_card ⊢
    omega
  have hI_sub : I_R₀T ⊆ I_R₀ := fun u hu => by
    rcases Finset.mem_inter.mp hu with ⟨huT, huIn⟩
    rcases (Finset.mem_filter.mp huIn).2 with ⟨r, hr, hur⟩
    exact Finset.mem_inter.mpr ⟨huT, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp huIn).1, r, (Finset.mem_inter.mp hr).1, hur⟩⟩
  have hσ_le_τ : σ ≤ τ := Finset.card_le_card hI_sub
  let U (R : Finset V) : Finset V := P.filter (fun p => ∃ r ∈ R, D.adj p r)
  let Dis (R : Finset V) : Finset V := A.filter (fun a => ∀ p ∈ P \ U R, ¬ D.adj a p)
  let S (R : Finset V) : Finset V := S_cap ∩ Dis R
  let J (R : Finset V) : Finset V := F.filter (fun v => ∀ a ∈ (A \ Dis R) ∪ S_cap, ¬ D.adj v a)
  have hS_cap_A : S_cap ⊆ A := fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_cap ha)).1).1
  have hDis_dual_cap : ∀ R : Finset V, (Dis R).card ≤ min (δ + (U R).card) (d * (U R).card) := by
    intro R
    refine le_min ?_ ?_
    · have hsub : (P \ U R).image priv ⊆ A \ Dis R := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
        refine Finset.mem_sdiff.mpr ⟨(hpriv_spec p hpP).1, fun hdis => ?_⟩
        exact (Finset.mem_filter.mp hdis).2 p hp (hpriv_spec p hpP).2
      have h1 : (P \ U R).card ≤ (A \ Dis R).card := by
        rw [← Finset.card_image_of_injOn (hpriv_inj.mono Finset.sdiff_subset)]
        exact Finset.card_le_card hsub
      have h2 : (P \ U R).card = P.card - (U R).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset (fun p => ∃ r ∈ R, D.adj p r) P)
      have h3 : (A \ Dis R).card = A.card - (Dis R).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset (fun a => ∀ p ∈ P \ U R, ¬ D.adj a p) A)
      have h4 : (U R).card ≤ P.card :=
        Finset.card_le_card (Finset.filter_subset (fun p => ∃ r ∈ R, D.adj p r) P)
      have h5 : (Dis R).card ≤ A.card :=
        Finset.card_le_card (Finset.filter_subset (fun a => ∀ p ∈ P \ U R, ¬ D.adj a p) A)
      dsimp only [δ]; omega
    · have hsub : Dis R ⊆ (U R).biUnion (fun p => D.inNbrs p) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haA, hno⟩
        rw [← hPA] at haA
        rcases (Finset.mem_filter.mp haA).2 with ⟨p, hpP, hap⟩
        have hpU : p ∈ U R := by
          by_contra hnot
          exact hno p (Finset.mem_sdiff.mpr ⟨hpP, hnot⟩) hap
        exact Finset.mem_biUnion.mpr ⟨p, hpU, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ a, hap⟩⟩
      calc (Dis R).card
          ≤ ((U R).biUnion (fun p => D.inNbrs p)).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ U R, (D.inNbrs p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ U R, d := Finset.sum_le_sum fun p _ => hΔ p
        _ = d * (U R).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hJ_card : ∀ R : Finset V, (J R).card ≤ d * ((Dis R).card - (S R).card) := by
    intro R
    have hsub : J R ⊆ (Dis R \ S R).biUnion (fun a => D.inNbrs a) := by
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hno⟩
      obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
      have haDis : a ∈ Dis R := by
        by_contra hnot
        exact hno a (Finset.mem_union_left S_cap (Finset.mem_sdiff.mpr ⟨haA, hnot⟩)) hva
      have haNotS : a ∉ S R := fun hS =>
        hno a (Finset.mem_union_right _ (Finset.mem_inter.mp hS).1) hva
      exact Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_sdiff.mpr ⟨haDis, haNotS⟩, D.mem_inNbrsOn.mpr ⟨Finset.mem_univ v, hva⟩⟩
    calc (J R).card
        ≤ ((Dis R \ S R).biUnion (fun a => D.inNbrs a)).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ Dis R \ S R, (D.inNbrs a).card := Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ Dis R \ S R, d := Finset.sum_le_sum fun a _ => hΔ a
      _ = d * (Dis R \ S R).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = d * ((Dis R).card - (S R).card) := by rw [Finset.card_sdiff_of_subset Finset.inter_subset_right]
  have hJ_mono : ∀ {R₁ R₂ : Finset V}, R₁ ⊆ R₂ → J R₁ ⊆ J R₂ := by
    intro R₁ R₂ h12 v hv
    rcases Finset.mem_filter.mp hv with ⟨hvF, hno⟩
    refine Finset.mem_filter.mpr ⟨hvF, fun a ha => hno a ?_⟩
    rcases Finset.mem_union.mp ha with ha1 | haS
    · rcases Finset.mem_sdiff.mp ha1 with ⟨haA, haNotDis2⟩
      refine Finset.mem_union_left S_cap (Finset.mem_sdiff.mpr ⟨haA, fun haDis1 => haNotDis2 ?_⟩)
      refine Finset.mem_filter.mpr ⟨haA, fun p hp2 => ?_⟩
      apply (Finset.mem_filter.mp haDis1).2 p
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp2).1, fun hpU1 => (Finset.mem_sdiff.mp hp2).2 ?_⟩
      rcases Finset.mem_filter.mp hpU1 with ⟨hpP, r, hr1, hpr⟩
      exact Finset.mem_filter.mpr ⟨hpP, r, h12 hr1, hpr⟩
    · exact Finset.mem_union_right _ haS
  have hS_in_F : ∀ a ∈ S_cap, ∀ z : V, D.adj z a → z ∈ F := by
    intro a ha z hza
    have hdeg_eq : (D.inNbrsOn F a).card = d := (Finset.mem_filter.mp (hS_cap ha)).2.1
    have hsub : D.inNbrsOn F a ⊆ D.inNbrs a := Finset.filter_subset_filter _ (Finset.subset_univ F)
    have hcard_ge : (D.inNbrs a).card ≤ (D.inNbrsOn F a).card := by
      have hle : (D.inNbrs a).card ≤ d := hΔ a
      omega
    have heq : D.inNbrsOn F a = D.inNbrs a := Finset.eq_of_subset_of_card_le hsub hcard_ge
    have hz_in : z ∈ D.inNbrsOn F a := by
      rw [heq]; exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ z, hza⟩
    exact (D.mem_inNbrsOn.mp hz_in).1
  have hExchange : ∀ R : Finset V, R ⊆ R₀ → D₀ ⊆ D.closedInOn F R →
      J R ⊆ D.iterClosedInOn F 2 R → ∑ v ∈ D₀, w v + (U R).card ≤ R.card + (S R).card := by
    intro R hRR₀ hD₀_R hJ_R
    have hRF : R ⊆ F := hRR₀.trans hR₀_F
    have hR_ind : D.IsIndep R := fun a ha b hb => hR₀_ind a (hRR₀ ha) b (hRR₀ hb)
    let Qnew : Finset V := (P \ U R) ∪ (X \ D.iterClosedIn 2 R) ∪ R ∪ S R
    have hQnew_ind : D.IsIndep Qnew := by
      have hpartQ : ∀ z, z ∈ (P \ U R) ∪ (X \ D.iterClosedIn 2 R) → z ∈ Q := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact hPQ (Finset.mem_sdiff.mp h1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
      intro a ha b hb hadj
      rcases Finset.mem_union.mp ha with ha1 | haS <;> rcases Finset.mem_union.mp hb with hb1 | hbS
      · rcases Finset.mem_union.mp ha1 with haQ | haR <;> rcases Finset.mem_union.mp hb1 with hbQ | hbR
        · exact hQ.2.1 a (hpartQ a haQ) b (hpartQ b hbQ) hadj
        · rcases Finset.mem_union.mp haQ with haP | haX
          · exact (Finset.mem_sdiff.mp haP).2
              (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp haP).1, b, hbR, hadj⟩)
          · apply (Finset.mem_sdiff.mp haX).2
            have ha1' : a ∈ D.iterClosedIn 1 R := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨b, hbR, hadj⟩
            exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R ha1'
        · exact hF_no_Q a (hRF haR) b (hpartQ b hbQ) hadj
        · exact hR_ind a haR b hbR hadj
      · have hbCap : b ∈ S_cap := (Finset.mem_inter.mp hbS).1
        have haF : a ∈ F := hS_in_F b hbCap a hadj
        rcases Finset.mem_union.mp ha1 with haQ | haR
        · exact Finset.disjoint_left.mp hdisj_FQ haF (hpartQ a haQ)
        · exact (Finset.mem_filter.mp (hS_cap hbCap)).2.2.2.1 a (hRR₀ haR) hadj
      · have haCap : a ∈ S_cap := (Finset.mem_inter.mp haS).1
        have haDis : a ∈ Dis R := (Finset.mem_inter.mp haS).2
        rcases Finset.mem_union.mp hb1 with hbQ | hbR
        · rcases Finset.mem_union.mp hbQ with hbP | hbX
          · exact (Finset.mem_filter.mp haDis).2 b hbP hadj
          · have hbNotD₀ : ex b ∉ D₀ := fun hexD₀ => by
              apply (Finset.mem_sdiff.mp hbX).2
              have hv1 : ex b ∈ D.iterClosedIn 1 R := by
                rw [D.iterClosedIn_one]
                exact D.closedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl (hD₀_R hexD₀)
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨ex b, hv1, (hex b (Finset.mem_sdiff.mp hbX).1).1⟩
            exact (Finset.mem_filter.mp (hS_cap haCap)).2.2.2.2 b (Finset.mem_sdiff.mp hbX).1 hbNotD₀ hadj
        · exact (Finset.mem_filter.mp (hS_cap haCap)).2.2.1 b (hRR₀ hbR) hadj
      · have haCap : a ∈ S_cap := (Finset.mem_inter.mp haS).1
        have hbCap : b ∈ S_cap := (Finset.mem_inter.mp hbS).1
        exact Finset.disjoint_left.mp hdisj_FA (hS_in_F b hbCap a hadj) (hS_cap_A haCap)
    have hQnew_qk : D.IsQuasiKernel 2 Qnew := by
      refine ⟨Finset.subset_univ _, hQnew_ind, fun v _ => ?_⟩
      change v ∈ D.iterClosedIn 2 Qnew
      have hP_sub : P \ U R ⊆ Qnew :=
        Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hX_sub : X \ D.iterClosedIn 2 R ⊆ Qnew :=
        Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      have hR_sub : R ⊆ Qnew := Finset.subset_union_right.trans Finset.subset_union_left
      have hS_sub : S R ⊆ Qnew := Finset.subset_union_right
      by_cases hvP : v ∈ P
      · by_cases hvU : v ∈ U R
        · rcases (Finset.mem_filter.mp hvU).2 with ⟨r, hrR, hvr⟩
          have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨r, hR_sub hrR, hvr⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Qnew
            (by rw [D.iterClosedIn_zero]; exact hP_sub (Finset.mem_sdiff.mpr ⟨hvP, hvU⟩))
      · by_cases hvX : v ∈ X
        · by_cases hvB2 : v ∈ D.iterClosedIn 2 R
          · exact D.iterClosedIn_mono hR_sub 2 hvB2
          · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Qnew
              (by rw [D.iterClosedIn_zero]; exact hX_sub (Finset.mem_sdiff.mpr ⟨hvX, hvB2⟩))
        · by_cases hvA : v ∈ A
          · rw [← hPA] at hvA
            rcases (Finset.mem_filter.mp hvA).2 with ⟨p, hpP, hvp⟩
            by_cases hpU : p ∈ U R
            · rcases (Finset.mem_filter.mp hpU).2 with ⟨r, hrR, hpr⟩
              have hp1 : p ∈ D.iterClosedIn 1 Qnew := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨r, hR_sub hrR, hpr⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨p, hp1, hvp⟩
            · have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨p, hP_sub (Finset.mem_sdiff.mpr ⟨hpP, hpU⟩), hvp⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
          · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
              rcases D.mem_closedIn.mp hvB with hvQ | ⟨q, hqQ, hvq⟩
              · exact hvX (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩)
              · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hqQ, hvq⟩⟩)⟩
            by_cases hvJ : v ∈ J R
            · exact D.iterClosedInOn_mono (Finset.subset_univ F) hR_sub 2 (hJ_R hvJ)
            · have hex_a : ∃ a ∈ (A \ Dis R) ∪ S_cap, D.adj v a := by
                by_contra hnone; push Not at hnone
                exact hvJ (Finset.mem_filter.mpr ⟨hvF, hnone⟩)
              rcases hex_a with ⟨a, ha, hva⟩
              by_cases haDis : a ∈ Dis R
              · have haCap : a ∈ S_cap := by
                  rcases Finset.mem_union.mp ha with h1 | h2
                  · exact False.elim ((Finset.mem_sdiff.mp h1).2 haDis)
                  · exact h2
                have hv1 : v ∈ D.iterClosedIn 1 Qnew := by
                  rw [D.iterClosedIn_one, D.mem_closedIn]
                  exact Or.inr ⟨a, hS_sub (Finset.mem_inter.mpr ⟨haCap, haDis⟩), hva⟩
                exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qnew hv1
              · have haA : a ∈ A := by
                  rcases Finset.mem_union.mp ha with h1 | h2
                  · exact (Finset.mem_sdiff.mp h1).1
                  · exact hS_cap_A h2
                have hex_p : ∃ p ∈ P \ U R, D.adj a p := by
                  by_contra hnone; push Not at hnone
                  exact haDis (Finset.mem_filter.mpr ⟨haA, hnone⟩)
                rcases hex_p with ⟨p, hp, hap⟩
                have ha1 : a ∈ D.iterClosedIn 1 Qnew := by
                  rw [D.iterClosedIn_one, D.mem_closedIn]
                  exact Or.inr ⟨p, hP_sub hp, hap⟩
                rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
                exact Or.inr ⟨a, ha1, hva⟩
    have hmin_le : Q.card ≤ Qnew.card := hQ_min Qnew hQnew_qk
    have hQnew_card : Qnew.card ≤ (P \ U R).card + (X \ D.iterClosedIn 2 R).card + R.card + (S R).card :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    have hXrem_ge : ∑ v ∈ D₀, w v ≤ (X ∩ D.iterClosedIn 2 R).card := by
      have hdisj_fib : Set.PairwiseDisjoint (↑D₀ : Set V) (fun v => X.filter (fun x => ex x = v)) := by
        intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.mpr fun x h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub_fib : D₀.biUnion (fun v => X.filter (fun x => ex x = v)) ⊆ X ∩ D.iterClosedIn 2 R := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨v, hvD₀, hxv⟩
        rcases Finset.mem_filter.mp hxv with ⟨hxX, rfl⟩
        refine Finset.mem_inter.mpr ⟨hxX, ?_⟩
        have hv1 : ex x ∈ D.iterClosedIn 1 R := by
          rw [D.iterClosedIn_one]
          exact D.closedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl (hD₀_R hvD₀)
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨ex x, hv1, (hex x hxX).1⟩
      dsimp only [w]
      rw [← Finset.card_biUnion hdisj_fib]
      exact Finset.card_le_card hsub_fib
    have hP_sub : (P \ U R).card = P.card - (U R).card := Finset.card_sdiff_of_subset (Finset.filter_subset _ P)
    have hX_split := Finset.card_sdiff_add_card_inter X (D.iterClosedIn 2 R)
    have hQ_split : Q.card = P.card + X.card := by
      have h1 := Finset.card_sdiff_of_subset hPQ
      have h2 := Finset.card_le_card hPQ
      dsimp only [X]; omega
    have hU_le_P : (U R).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
    omega
  let Qual (R : Finset V) : Prop :=
    R₀ ∩ T ⊆ R ∧ D₀ ⊆ D.closedInOn F R ∧ J R ⊆ D.iterClosedInOn F 2 R
  let cands : Finset (Finset V) := R₀.powerset.filter Qual
  have hR₀_qual : R₀ ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl,
      Finset.inter_subset_left, Finset.inter_subset_right,
      (Finset.filter_subset _ F).trans hR₀_abs⟩
  obtain ⟨R', hR'_mem, hR'_min⟩ := Finset.exists_min_image cands Finset.card ⟨R₀, hR₀_qual⟩
  have hR'R₀ : R' ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hR'_mem).1
  rcases (Finset.mem_filter.mp hR'_mem).2 with ⟨hR₀T_sub, hD₀_R', hJ_R'⟩
  have hR'F : R' ⊆ F := hR'R₀.trans hR₀_F
  let S₁ : Finset V := I_R₀ \ I_R₀T
  have hS₁_card : S₁.card = τ - σ := Finset.card_sdiff_of_subset hI_sub
  have hex_z1 : ∀ v ∈ S₁, ∃ r ∈ R' ∩ Z, D.adj v r := by
    intro v hvS₁
    rcases Finset.mem_sdiff.mp hvS₁ with ⟨hvI, hvNotIT⟩
    have hvD₀ : v ∈ D₀ := by rw [hD₀_split]; exact Finset.mem_union_right _ hvI
    rcases (D.mem_closedInOn.mp (hD₀_R' hvD₀)).2 with hvR' | ⟨r, hrR', hvr⟩
    · exfalso
      exact Finset.disjoint_left.mp hdisj_R₀T_I
        (Finset.mem_inter.mpr ⟨hR'R₀ hvR', (Finset.mem_inter.mp hvI).1⟩) hvI
    · have hrNotT : r ∉ T := fun hrT => hvNotIT
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvI).1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).1,
            ⟨r, Finset.mem_inter.mpr ⟨hR'R₀ hrR', hrT⟩, hvr⟩⟩⟩)
      exact ⟨r, Finset.mem_inter.mpr ⟨hrR', Finset.mem_sdiff.mpr ⟨hR'F hrR', hrNotT⟩⟩, hvr⟩
  let f₁ : V → V := fun v => if hv : v ∈ S₁ then (hex_z1 v hv).choose else v
  let Z₁ : Finset V := S₁.image f₁
  have hZ₁_sub : Z₁ ⊆ R' ∩ Z := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hvS₁, rfl⟩
    simp only [f₁, hvS₁, ↓reduceDIte]
    exact (hex_z1 v hvS₁).choose_spec.1
  have hex_w2 : ∀ j ∈ J R', ∃ r ∈ R', j ∈ D.iterClosedInOn F 2 {r} := by
    intro j hj
    have hj2 := hJ_R' hj
    have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
    rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hj2
    rcases hj2.2 with hj1 | ⟨w', hw1, hjw⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hj1
      rcases hj1.2 with hj0 | ⟨r, hr0, hjr⟩
      · refine ⟨j, (Finset.mem_inter.mp hj0).2, ?_⟩
        exact D.iterClosedInOn_mono_step F (Nat.zero_le 2) {j}
          (Finset.mem_inter.mpr ⟨hjF, Finset.mem_singleton_self j⟩)
      · have hrR' : r ∈ R' := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR', D.iterClosedInOn_mono_step F (by omega : 1 ≤ 2) {r} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hjF, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR'F hrR', Finset.mem_singleton_self r⟩, hjr⟩⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hw1
      rcases hw1.2 with hw0 | ⟨r, hr0, hwr⟩
      · have hwR' : w' ∈ R' := (Finset.mem_inter.mp hw0).2
        refine ⟨w', hwR', D.iterClosedInOn_mono_step F (by omega : 1 ≤ 2) {w'} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hjF, Or.inr ⟨w', Finset.mem_inter.mpr ⟨hR'F hwR', Finset.mem_singleton_self w'⟩, hjw⟩⟩
      · have hrR' : r ∈ R' := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR', ?_⟩
        have hw1' : w' ∈ D.iterClosedInOn F 1 {r} := by
          rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
          exact ⟨hw1.1, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR'F hrR', Finset.mem_singleton_self r⟩, hwr⟩⟩
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hjF, Or.inr ⟨w', hw1', hjw⟩⟩
  let f₂ : V → V := fun j => if hj : j ∈ J R' then (hex_w2 j hj).choose else j
  let W₂ : Finset V := (J R').image f₂
  have hW₂_sub : W₂ ⊆ R' := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    simp only [f₂, hj, ↓reduceDIte]
    exact (hex_w2 j hj).choose_spec.1
  let R'' : Finset V := (R₀ ∩ T) ∪ Z₁ ∪ W₂
  have hR''_sub_R' : R'' ⊆ R' :=
    Finset.union_subset (Finset.union_subset hR₀T_sub (hZ₁_sub.trans Finset.inter_subset_left)) hW₂_sub
  have hR''_qual : R'' ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hR''_sub_R'.trans hR'R₀),
      Finset.subset_union_left.trans Finset.subset_union_left, ?_, ?_⟩
    · intro v hvD₀
      rw [hD₀_split] at hvD₀
      rcases Finset.mem_union.mp hvD₀ with hvRT | hvI
      · exact D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp hvRT).1,
          Or.inl (Finset.mem_union_left W₂ (Finset.mem_union_left Z₁ hvRT))⟩
      · by_cases hvIT : v ∈ I_R₀T
        · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvIT).2).2 with ⟨r, hrRT, hvr⟩
          exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
            Or.inr ⟨r, Finset.mem_union_left W₂ (Finset.mem_union_left Z₁ hrRT), hvr⟩⟩
        · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr ⟨hvI, hvIT⟩
          have hadj : D.adj v (f₁ v) := by
            simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_z1 v hvS₁).choose_spec.2
          exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
            Or.inr ⟨f₁ v, Finset.mem_union_left W₂ (Finset.mem_union_right _
              (Finset.mem_image_of_mem f₁ hvS₁)), hadj⟩⟩
    · intro j hj'
      have hj : j ∈ J R' := hJ_mono hR''_sub_R' hj'
      have hspec : j ∈ D.iterClosedInOn F 2 {f₂ j} := by
        simp only [f₂, hj, ↓reduceDIte]; exact (hex_w2 j hj).choose_spec.2
      exact D.iterClosedInOn_mono Finset.Subset.rfl
        (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem f₂ hj)))
        2 hspec
  have hR''_eq : R'' = R' := Finset.eq_of_subset_of_card_le hR''_sub_R' (hR'_min R'' hR''_qual)
  have hRZ_le_cap : (R' ∩ Z).card ≤ (τ - σ) + d * ((Dis R').card - (S R').card) := by
    have hsub : R' ∩ Z ⊆ Z₁ ∪ W₂ := by
      intro r hr
      rcases Finset.mem_inter.mp hr with ⟨hrR', hrZ⟩
      rw [← hR''_eq] at hrR'
      rcases Finset.mem_union.mp hrR' with h1 | h2
      · rcases Finset.mem_union.mp h1 with hRT | hZ₁
        · exact False.elim ((Finset.mem_sdiff.mp hrZ).2 (Finset.mem_inter.mp hRT).2)
        · exact Finset.mem_union_left W₂ hZ₁
      · exact Finset.mem_union_right Z₁ h2
    calc (R' ∩ Z).card
        ≤ (Z₁ ∪ W₂).card := Finset.card_le_card hsub
      _ ≤ Z₁.card + W₂.card := Finset.card_union_le Z₁ W₂
      _ ≤ S₁.card + (J R').card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ (τ - σ) + d * ((Dis R').card - (S R').card) := by
          rw [hS₁_card]; exact Nat.add_le_add_left (hJ_card R') _
  have hR'_split : R'.card = (R₀ ∩ T).card + (R' ∩ Z).card := by
    have hRT_eq : R' ∩ T = R₀ ∩ T := Finset.Subset.antisymm
      (Finset.inter_subset_inter_right hR'R₀) (Finset.subset_inter hR₀T_sub Finset.inter_subset_right)
    have hunion : R' = (R' ∩ T) ∪ (R' ∩ Z) := by
      ext v
      simp only [Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · intro hvR'
        by_cases hvT : v ∈ T
        · exact Or.inl ⟨hvR', hvT⟩
        · exact Or.inr ⟨hvR', hR'F hvR', hvT⟩
      · rintro (⟨hvR', _⟩ | ⟨hvR', _⟩) <;> exact hvR'
    have hdisj : Disjoint (R' ∩ T) (R' ∩ Z) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj, hRT_eq]
  have hExch : E + τ + (U R').card ≤ (R' ∩ Z).card + (S R').card := by
    have h := hExchange R' hR'R₀ hD₀_R' hJ_R'
    omega
  have hRZ_le_Z : (R' ∩ Z).card + (S R').card ≤ Z.card + (S R').card :=
    Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) _
  have hs_le_Dis : (S R').card ≤ (Dis R').card := Finset.card_le_card Finset.inter_subset_right
  have hDual := hDis_dual_cap R'
  have hDis_le_du : (Dis R').card ≤ d * (U R').card := hDual.trans (min_le_right _ _)
  have hDis_le_deltau : (Dis R').card ≤ δ + (U R').card := hDual.trans (min_le_left _ _)
  have hZero : (U R').card = 0 → Dis R' = ∅ ∧ (S R').card = 0 ∧ J R' = ∅ ∧ E = 0 ∧ σ = 0 := by
    intro hu0
    have hDis0 : (Dis R').card = 0 := by rw [hu0, mul_zero] at hDis_le_du; omega
    have hDis_emp : Dis R' = ∅ := Finset.card_eq_zero.mp hDis0
    have hS0 : (S R').card = 0 := by rw [hDis0] at hs_le_Dis; omega
    have hJ_emp : J R' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      rcases Finset.mem_filter.mp hv with ⟨hvF, hno⟩
      obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
      exact hno a (Finset.mem_union_left S_cap (by rw [hDis_emp, Finset.sdiff_empty]; exact haA)) hva
    have hRZ_le : (R' ∩ Z).card ≤ τ - σ := by rw [hDis0, hS0] at hRZ_le_cap; simpa using hRZ_le_cap
    have hE_le : E + τ ≤ (R' ∩ Z).card := by rw [hu0, hS0] at hExch; omega
    exact ⟨hDis_emp, hS0, hJ_emp, by omega, by omega⟩
  have hEpos : 0 < E → 1 ≤ (U R').card := by
    intro hE
    by_contra hlt
    have hu0 : (U R').card = 0 := by omega
    have := (hZero hu0).2.2.2.1; omega
  have hStep_Dis : E + σ + (d - 1) * (S R').card + (U R').card ≤ d * (Dis R').card := by
    have hmul_sub : d * ((Dis R').card - (S R').card) + d * (S R').card = d * (Dis R').card := by
      rw [← mul_add, Nat.sub_add_cancel hs_le_Dis]
    have hds : (d - 1) * (S R').card + (S R').card = d * (S R').card := by
      calc (d - 1) * (S R').card + (S R').card
          = (d - 1) * (S R').card + 1 * (S R').card := by rw [one_mul]
        _ = (d - 1 + 1) * (S R').card := (add_mul _ _ _).symm
        _ = d * (S R').card := by rw [Nat.sub_add_cancel hd]
    omega
  have hStep_min : E + σ + (d - 1) * (S R').card ≤
      min (d * δ + (d - 1) * (U R').card) ((d * d - 1) * (U R').card) := by
    refine le_min ?_ ?_
    · have h1 : d * (Dis R').card ≤ d * (δ + (U R').card) := Nat.mul_le_mul_left d hDis_le_deltau
      have h2 : d * (δ + (U R').card) = d * δ + d * (U R').card := mul_add _ _ _
      have h3 : (d - 1) * (U R').card + (U R').card = d * (U R').card := by
        calc (d - 1) * (U R').card + (U R').card
            = (d - 1 + 1) * (U R').card := by rw [add_mul, one_mul]
          _ = d * (U R').card := by rw [Nat.sub_add_cancel hd]
      omega
    · have h1 : d * (Dis R').card ≤ d * (d * (U R').card) := Nat.mul_le_mul_left d hDis_le_du
      have h2 : d * (d * (U R').card) = d * d * (U R').card := (mul_assoc _ _ _).symm
      have hdd : 1 ≤ d * d := Nat.mul_le_mul hd hd
      have h3 : (d * d - 1) * (U R').card + (U R').card = d * d * (U R').card := by
        calc (d * d - 1) * (U R').card + (U R').card
            = (d * d - 1 + 1) * (U R').card := by rw [add_mul, one_mul]
          _ = d * d * (U R').card := by rw [Nat.sub_add_cancel hdd]
      omega
  have hUnweak1 : d * E + (d - 1) * τ + σ ≤ (d - 1) * y + δ := by
    have hmul_exch : (d - 1) * (E + τ + (U R').card) ≤ (d - 1) * (Z.card + (S R').card) :=
      Nat.mul_le_mul_left (d - 1) (hExch.trans hRZ_le_Z)
    have hmin1 : E + σ + (d - 1) * (S R').card ≤ d * δ + (d - 1) * (U R').card :=
      hStep_min.trans (min_le_left _ _)
    have hd_split : (d - 1) * E + E = d * E := by
      calc (d - 1) * E + E = (d - 1 + 1) * E := by rw [add_mul, one_mul]
        _ = d * E := by rw [Nat.sub_add_cancel hd]
    have hd_delta : (d - 1) * δ + δ = d * δ := by
      calc (d - 1) * δ + δ = (d - 1 + 1) * δ := by rw [add_mul, one_mul]
        _ = d * δ := by rw [Nat.sub_add_cancel hd]
    have hmul_y : (d - 1) * y = (d - 1) * Z.card + (d - 1) * δ := mul_add (d - 1) Z.card δ
    nlinarith
  have hUnweak2 : (d + 1) * E + d * τ + σ + (U R').card ≤ d * y + (S R').card := by
    have hmul_exch : d * (E + τ + (U R').card) ≤ d * (Z.card + (S R').card) :=
      Nat.mul_le_mul_left d (hExch.trans hRZ_le_Z)
    have hmin1 : E + σ + (d - 1) * (S R').card + (U R').card ≤ d * δ + d * (U R').card :=
      hStep_Dis.trans (by rw [← mul_add]; exact Nat.mul_le_mul_left d hDis_le_deltau)
    have hds : (d - 1) * (S R').card + (S R').card = d * (S R').card := by
      calc (d - 1) * (S R').card + (S R').card
          = (d - 1 + 1) * (S R').card := by rw [add_mul, one_mul]
        _ = d * (S R').card := by rw [Nat.sub_add_cancel hd]
    have hmul_y : d * y = d * Z.card + d * δ := mul_add d Z.card δ
    nlinarith
  exact ⟨R', hR'R₀, hR₀T_sub, hD₀_R', hJ_R', hDual, hZero, hEpos, hExch, hRZ_le_Z, hRZ_le_cap,
    hStep_Dis, hStep_min, hUnweak1, hUnweak2⟩

/-- **Helium B5 Theorem 1 — Sharpened Minimum-QK Pruning Engine (all `d ≥ 2`):**
Produces the minimum-QK decomposition with BOTH the full in-degree and asymmetric in-degree
extra-predecessor bounds, plus for every 2-QK `R₀` of `D[F]`:
1. The monotone full-degree `A`-swap pruning bounds (`S₀` active), including dual disabled-set cap,
   zero-removal collapse, and both unweakened linear combinations; and
2. The zero-swap unweakened bound `(d + 1) * E + d * τ + σ + u ≤ d * y` (`S_cap = ∅`). -/
theorem min_qk_sharpened_pruning_engine (D : HoleRotation.Digraph V) {d : ℕ} (hd : 2 ≤ d)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    ∃ (P : Finset V) (ex : V → V),
      P ⊆ Q ∧
      P.card ≤ A.card ∧
      (∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ F) ∧
      (let X := Q \ P
       let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
       let T := F.filter (fun v => 0 < w v)
       let Z := F \ T
       let δ := A.card - P.card
       let y := Z.card + δ
       let L := ∑ v ∈ T, (w v - 1)
       Fintype.card V + L = 2 * Q.card + y ∧
       (∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ d) ∧
       (∀ v ∈ F, 2 ≤ w v → D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v) ∧
       (∀ R₀ : Finset V, D.IsQuasiKernelOn F 2 R₀ →
         let D₀ := T ∩ D.closedInOn F R₀
         let E := ∑ v ∈ D₀, (w v - 1)
         let τ := (T ∩ D.inNbrsOnSet F R₀).card
         let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
         let U₀ := P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
         let Dis₀ := A.filter (fun a => ∀ p ∈ P \ U₀, ¬ D.adj a p)
         let S₀ := Dis₀.filter (fun a =>
           D.inDegOn F a = d ∧
           (∀ r ∈ R₀, ¬ D.adj a r) ∧
           (∀ r ∈ R₀, ¬ D.adj r a) ∧
           (∀ x ∈ X, ex x ∉ D₀ → ¬ D.adj a x))
         (∃ R' : Finset V,
           let U := P.filter (fun p => ∃ r ∈ R', D.adj p r)
           let Dis := A.filter (fun a => ∀ p ∈ P \ U, ¬ D.adj a p)
           let S := S₀ ∩ Dis
           let J := F.filter (fun v => ∀ a ∈ (A \ Dis) ∪ S₀, ¬ D.adj v a)
           let u := U.card
           let s := S.card
           R' ⊆ R₀ ∧
           R₀ ∩ T ⊆ R' ∧
           D₀ ⊆ D.closedInOn F R' ∧
           J ⊆ D.iterClosedInOn F 2 R' ∧
           Dis.card ≤ min (δ + u) (d * u) ∧
           (u = 0 → Dis = ∅ ∧ s = 0 ∧ J = ∅ ∧ E = 0 ∧ σ = 0) ∧
           (0 < E → 1 ≤ u) ∧
           E + τ + u ≤ (R' ∩ Z).card + s ∧
           (R' ∩ Z).card + s ≤ Z.card + s ∧
           (R' ∩ Z).card ≤ (τ - σ) + d * (Dis.card - s) ∧
           E + σ + (d - 1) * s + u ≤ d * Dis.card ∧
           E + σ + (d - 1) * s ≤ min (d * δ + (d - 1) * u) ((d * d - 1) * u) ∧
           d * E + (d - 1) * τ + σ ≤ (d - 1) * y + δ ∧
           (d + 1) * E + d * τ + σ + u ≤ d * y + s) ∧
         (∃ u : ℕ, (0 < E → 1 ≤ u) ∧ E + τ + u ≤ Z.card ∧
           (d + 1) * E + d * τ + σ + u ≤ d * y))) := by
  intro A F
  obtain ⟨P, hPQ, hPA, priv, hpriv_inj, hpriv_spec⟩ := exists_minimal_inCover D Q
  change D.inNbrsSet P = A at hPA
  let X : Finset V := Q \ P
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hpP, rfl⟩; exact (hpriv_spec p hpP).1
    rw [← Finset.card_image_of_injOn hpriv_inj]
    exact Finset.card_le_card hsub
  have hdisj_QA : Disjoint Q A := Finset.disjoint_left.mpr fun q hqQ hqA => by
    rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩
    exact hQ.2.1 q hqQ q' hq'Q hqq'
  have hF_no_Q : ∀ v ∈ F, ∀ q ∈ Q, ¬ D.adj v q := fun v hvF q hqQ hvq =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_exit_A : ∀ v ∈ F, ∃ a ∈ A, D.adj v a := by
    intro v hvF
    have hvNotB : v ∉ D.closedIn Q := (Finset.mem_sdiff.mp hvF).2
    have hv2 : v ∈ D.iterClosedIn 2 Q := hQ.2.2 (Finset.mem_univ v)
    rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
    rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
    · exact False.elim (hvNotB hv1)
    · rcases D.mem_closedIn.mp hu1 with huQ | ⟨q, hqQ, huq⟩
      · exact False.elim (hF_no_Q v hvF u huQ hvu)
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩, hvu⟩
  have hX_exit_F : ∀ x ∈ X, ∀ u : V, D.adj x u → u ∈ F := by
    intro x hxX u hxu
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxX).1
    have hxNotP : x ∉ P := (Finset.mem_sdiff.mp hxX).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => ?_⟩
    rcases D.mem_closedIn.mp huB with huQ | ⟨q, hqQ, huq⟩
    · exact hQ.2.1 x hxQ u huQ hxu
    · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩
      rw [← hPA] at huA
      rcases (Finset.mem_filter.mp huA).2 with ⟨p, hpP, hup⟩
      let Q' : Finset V := Q.erase x
      have hPQ' : P ⊆ Q' := fun z hzP =>
        Finset.mem_erase.mpr ⟨fun h => hxNotP (h ▸ hzP), hPQ hzP⟩
      have hQ'_qk : D.IsQuasiKernel 2 Q' := by
        refine ⟨Finset.subset_univ _, fun a ha b hb =>
          hQ.2.1 a (Finset.erase_subset x Q ha) b (Finset.erase_subset x Q hb), fun v _ => ?_⟩
        change v ∈ D.iterClosedIn 2 Q'
        by_cases hvQ' : v ∈ Q'
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' (by rwa [D.iterClosedIn_zero])
        · by_cases hvx : v = x
          · subst hvx
            have hu1 : u ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hup⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨u, hu1, hxu⟩
          · by_cases hvA : v ∈ A
            · rw [← hPA] at hvA
              rcases (Finset.mem_filter.mp hvA).2 with ⟨p', hp'P, hvp'⟩
              have hv1 : v ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p', hPQ' hp'P, hvp'⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
                rcases D.mem_closedIn.mp hvB with hvQ | ⟨q', hq'Q, hvq'⟩
                · exact hvQ' (Finset.mem_erase.mpr ⟨hvx, hvQ⟩)
                · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q', hq'Q, hvq'⟩⟩)⟩
              obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
              rw [← hPA] at haA
              rcases (Finset.mem_filter.mp haA).2 with ⟨p', hp'P, hap'⟩
              have ha1 : a ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p', hPQ' hp'P, hap'⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
      have hle := hQ_min Q' hQ'_qk
      have hlt : Q'.card < Q.card := Finset.card_erase_lt_of_mem hxQ
      omega
  choose ex hex using hsf
  have hex_F : ∀ x ∈ X, ex x ∈ F := fun x hxX => hX_exit_F x hxX (ex x) (hex x)
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  have hsum_w_T : ∑ v ∈ T, w v = X.card := by
    have hpart : T.biUnion (fun v => X.filter (fun x => ex x = v)) = X := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, T]
      constructor
      · rintro ⟨_, _, hxX, _⟩; exact hxX
      · intro hxX
        exact ⟨ex x, ⟨hex_F x hxX, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, rfl⟩⟩⟩,
          hxX, rfl⟩
    have hdisj : Set.PairwiseDisjoint (↑T : Set V) (fun v => X.filter (fun x => ex x = v)) := by
      intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [w]
    rw [← Finset.card_biUnion hdisj, hpart]
  have hEq1 : Fintype.card V + L = 2 * Q.card + y := by
    have hX_split : L + T.card = X.card := by
      have h1 : ∑ v ∈ T, (w v - 1) + ∑ _v ∈ T, 1 = ∑ v ∈ T, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hvT => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp hvT).2
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_w_T] at h1
      exact h1
    have hQ_split : Q.card = P.card + X.card := by
      have h1 := Finset.card_sdiff_of_subset hPQ
      have h2 := Finset.card_le_card hPQ
      dsimp only [X]; omega
    have hF_split : F.card = T.card + Z.card := by
      have hTF : T ⊆ F := Finset.filter_subset _ F
      have h1 := Finset.card_sdiff_of_subset hTF
      have h2 := Finset.card_le_card hTF
      dsimp only [Z]; omega
    have hB_card : (D.closedIn Q).card = Q.card + A.card := by
      have hcl : D.closedIn Q = Q ∪ A := by
        ext u; simp [HoleRotation.Digraph.closedIn, HoleRotation.Digraph.closedInOn,
          HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, A]
      rw [hcl, Finset.card_union_of_disjoint hdisj_QA]
    have hV_split : Fintype.card V = Q.card + A.card + F.card := by
      have h1 : F.card = Fintype.card V - (D.closedIn Q).card := by
        dsimp only [F]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      have h2 : (D.closedIn Q).card ≤ Fintype.card V := by
        rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
      omega
    dsimp only [y, δ]; omega
  have hExtraPred : ∀ v ∈ F, 2 ≤ w v → ∃ p ∈ P, D.adj p v := by
    intro v hvF hw2
    by_contra hnoP
    push Not at hnoP
    let Q' : Finset V := insert v (Q.filter (fun q => ¬ D.adj q v))
    have hPQ' : P ⊆ Q' := fun p hpP =>
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hPQ hpP, hnoP p hpP⟩)
    have hQ'_ind : D.IsIndep Q' := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact D.loopless _ hadj
      · exact hF_no_Q a hvF b (Finset.mem_filter.mp hbF).1 hadj
      · exact (Finset.mem_filter.mp haF).2 hadj
      · exact hQ.2.1 a (Finset.mem_filter.mp haF).1 b (Finset.mem_filter.mp hbF).1 hadj
    have hQ'_qk : D.IsQuasiKernel 2 Q' := by
      refine ⟨Finset.subset_univ _, hQ'_ind, fun u _ => ?_⟩
      change u ∈ D.iterClosedIn 2 Q'
      by_cases huQ : u ∈ Q
      · by_cases huv : D.adj u v
        · have hu1 : u ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨v, Finset.mem_insert_self v _, huv⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q'
            (by rw [D.iterClosedIn_zero]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huQ, huv⟩))
      · by_cases huA : u ∈ A
        · rw [← hPA] at huA
          rcases (Finset.mem_filter.mp huA).2 with ⟨p, hpP, hup⟩
          have hu1 : u ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hup⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
        · have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => by
            rcases D.mem_closedIn.mp huB with h1 | ⟨q, hqQ, huq⟩
            · exact huQ h1
            · exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩)⟩
          obtain ⟨a, haA, hua⟩ := hF_exit_A u huF
          rw [← hPA] at haA
          rcases (Finset.mem_filter.mp haA).2 with ⟨p, hpP, hap⟩
          have ha1 : a ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hap⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨a, ha1, hua⟩
    have hrem_ge : 2 ≤ (Q.filter (fun q => D.adj q v)).card := by
      have hsub : X.filter (fun x => ex x = v) ⊆ Q.filter (fun q => D.adj q v) := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hxX, hxv⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hxv ▸ hex x⟩
      exact hw2.trans (Finset.card_le_card hsub)
    have hQ_part : (Q.filter (fun q => ¬ D.adj q v)).card + (Q.filter (fun q => D.adj q v)).card =
        Q.card := by
      have hd' : Disjoint (Q.filter (fun q => ¬ D.adj q v)) (Q.filter (fun q => D.adj q v)) :=
        Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd']
      congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hQ'_card : Q'.card ≤ (Q.filter (fun q => ¬ D.adj q v)).card + 1 := Finset.card_insert_le _ _
    have hle := hQ_min Q' hQ'_qk
    omega
  have hDegBound : ∀ v ∈ F, 2 ≤ w v → D.inDegOn F v + w v + 1 ≤ d := by
    intro v hvF hw2
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvF hw2
    let Xv : Finset V := X.filter (fun x => ex x = v)
    have hsub : D.inNbrsOn F v ∪ insert p Xv ⊆ D.inNbrs v := by
      intro u hu
      rcases Finset.mem_union.mp hu with huF | huQ
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huF).2⟩
      · rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ hex u⟩
    have hdisj : Disjoint (D.inNbrsOn F v) (insert p Xv) := Finset.disjoint_left.mpr fun u huF huQ => by
      have huNotQ : u ∉ Q := fun hq =>
        (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp huF).1).2 (D.mem_closedIn.mpr (Or.inl hq))
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    have hΔv : (D.inNbrs v).card ≤ d := hΔ v
    unfold HoleRotation.Digraph.inDegOn
    dsimp only [w, Xv] at hcard ⊢
    omega
  have hAsymDegBound : ∀ v ∈ F, 2 ≤ w v → D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := by
    intro v hvF hw2
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvF hw2
    let Xv : Finset V := X.filter (fun x => ex x = v)
    have hsub : D.asym.inNbrsOn F v ∪ insert p Xv ⊆ D.asym.inNbrs v := by
      intro u hu
      rcases Finset.mem_union.mp hu with huF | huQ
      · exact D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp huF).2⟩
      · rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, hpv, hF_no_Q v hvF u (hPQ hpP)⟩
        · have hxX : u ∈ X := (Finset.mem_filter.mp huX).1
          exact D.asym.mem_inNbrsOn.mpr
            ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ hex u,
              hF_no_Q v hvF u (Finset.mem_sdiff.mp hxX).1⟩
    have hdisj : Disjoint (D.asym.inNbrsOn F v) (insert p Xv) :=
      Finset.disjoint_left.mpr fun u huF huQ => by
        have huNotQ : u ∉ Q := fun hq =>
          (Finset.mem_sdiff.mp (D.asym.mem_inNbrsOn.mp huF).1).2 (D.mem_closedIn.mpr (Or.inl hq))
        rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact huNotQ (hPQ hpP)
        · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    change (D.asym.inNbrsOn F v).card + w v + 1 ≤ (D.asym.inNbrs v).card
    dsimp only [w, Xv] at hcard ⊢
    omega
  refine ⟨P, ex, hPQ, hP_le_A, fun x hx => ⟨hex x, hex_F x hx⟩, hEq1, hDegBound, hAsymDegBound, ?_⟩
  intro R₀ hR₀
  have hSwap := pruning_sharpened_core D (by omega : 1 ≤ d) hΔ hQ hQ_min hPQ hPA hpriv_inj
    (fun p hp => ⟨(hpriv_spec p hp).1, (hpriv_spec p hp).2.1⟩)
    (fun x hx => ⟨hex x, hex_F x hx⟩) hR₀ _ Finset.Subset.rfl
  have hPlain := pruning_sharpened_core D (by omega : 1 ≤ d) hΔ hQ hQ_min hPQ hPA hpriv_inj
    (fun p hp => ⟨(hpriv_spec p hp).1, (hpriv_spec p hp).2.1⟩)
    (fun x hx => ⟨hex x, hex_F x hx⟩) hR₀ ∅ (Finset.empty_subset _)
  refine ⟨hSwap, ?_⟩
  obtain ⟨R_p, _, _, _, _, _, _, hEpos_p, hExch_p, hRZ_p, _, _, _, _, hUnweak2_p⟩ := hPlain
  refine ⟨(P.filter (fun p => ∃ r ∈ R_p, D.adj p r)).card, hEpos_p, ?_, ?_⟩
  · simpa using le_trans hExch_p hRZ_p
  · simpa using hUnweak2_p

end SharpenedPruning

/-! ## Block 2: Helium B5 Theorem 2 — Exact `q₂(D) ≤ ⌊n/2⌋` for `Δ⁻(D) ≤ 8` with `Δ⁻_asym(D) ≤ 5` -/

section AsymmetricIndegreeEightTheorem

variable {V : Type*} [Fintype V]

/-- `D` has no directed cycle of length `ℓ` (`1 ≤ ℓ` and `2 * ℓ < d + 1`) in `D.asym`
all of whose vertices satisfy `d⁻_asym(v) = 5`. -/
def NoShortAsymCycleFive [DecidableEq V] (D : Coverage.Digraph V) (d : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ < d + 1 →
    ∀ f : Fin ℓ → V, Function.Injective f →
      (∀ i : Fin ℓ, ((asymCov D).inN {f i}).card = 5) →
      ¬ (∀ i : Fin ℓ, (asymCov D).adj (f i)
        (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩))

/-- `D` has no directed 3-cycle in `D.asym` on vertices of asymmetric in-degree `5`. -/
def NoAsymC3Five [DecidableEq V] (D : Coverage.Digraph V) : Prop :=
  ∀ a b c : V,
    a ≠ b → b ≠ c → a ≠ c →
    ((asymCov D).inN {a}).card = 5 →
    ((asymCov D).inN {b}).card = 5 →
    ((asymCov D).inN {c}).card = 5 →
    ¬ ((asymCov D).adj a b ∧ (asymCov D).adj b c ∧ (asymCov D).adj c a)

/-- `D` has no directed 4-cycle in `D.asym` on vertices of asymmetric in-degree `5`. -/
def NoAsymC4Five [DecidableEq V] (D : Coverage.Digraph V) : Prop :=
  ∀ a b c e : V,
    a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
    ((asymCov D).inN {a}).card = 5 →
    ((asymCov D).inN {b}).card = 5 →
    ((asymCov D).inN {c}).card = 5 →
    ((asymCov D).inN {e}).card = 5 →
    ¬ ((asymCov D).adj a b ∧ (asymCov D).adj b c ∧ (asymCov D).adj c e ∧ (asymCov D).adj e a)

private lemma noShortAsymCycleFive_of_noC3 [DecidableEq V] (D : Coverage.Digraph V)
    {d : ℕ} (hd : d ≤ 7) (hC3 : NoAsymC3Five D) : NoShortAsymCycleFive D d := by
  intro ℓ hℓ1 hℓ2 f hinj hdeg hcyc
  have hℓ_cases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  rcases hℓ_cases with rfl | rfl | rfl
  · exact (asymCov D).loopless (f ⟨0, by omega⟩) (by simpa using hcyc ⟨0, by omega⟩)
  · have h01 : (asymCov D).adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hcyc ⟨0, by omega⟩
    have h10 : (asymCov D).adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hcyc ⟨1, by omega⟩
    exact h01.2 h10.1
  · let a := f ⟨0, by omega⟩
    let b := f ⟨1, by omega⟩
    let c := f ⟨2, by omega⟩
    have hab : a ≠ b := fun h => by have := hinj h; simp at this
    have hbc : b ≠ c := fun h => by have := hinj h; simp at this
    have hac : a ≠ c := fun h => by have := hinj h; simp at this
    exact hC3 a b c hab hbc hac (hdeg ⟨0, by omega⟩) (hdeg ⟨1, by omega⟩) (hdeg ⟨2, by omega⟩)
      ⟨by simpa [a, b] using hcyc ⟨0, by omega⟩, by simpa [b, c] using hcyc ⟨1, by omega⟩,
        by simpa [c, a] using hcyc ⟨2, by omega⟩⟩

private lemma noShortAsymCycleFive_eight_of_noC3C4 [DecidableEq V] (D : Coverage.Digraph V)
    (hC3 : NoAsymC3Five D) (hC4 : NoAsymC4Five D) : NoShortAsymCycleFive D 8 := by
  intro ℓ hℓ1 hℓ2 f hinj hdeg hcyc
  have hℓ_cases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 := by omega
  rcases hℓ_cases with rfl | rfl | rfl | rfl
  · exact (asymCov D).loopless (f ⟨0, by omega⟩) (by simpa using hcyc ⟨0, by omega⟩)
  · have h01 : (asymCov D).adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hcyc ⟨0, by omega⟩
    have h10 : (asymCov D).adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hcyc ⟨1, by omega⟩
    exact h01.2 h10.1
  · exact noShortAsymCycleFive_of_noC3 D (by omega : 6 ≤ 7) hC3 3 (by omega) (by omega) f hinj hdeg hcyc
  · let a := f ⟨0, by omega⟩
    let b := f ⟨1, by omega⟩
    let c := f ⟨2, by omega⟩
    let e := f ⟨3, by omega⟩
    have hne : ∀ i j : Fin 4, i ≠ j → f i ≠ f j := fun i j hij h => hij (hinj h)
    exact hC4 a b c e
      (hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨0, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide))
      (hne ⟨1, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hne ⟨2, by omega⟩ ⟨3, by omega⟩ (by decide))
      (hdeg ⟨0, by omega⟩) (hdeg ⟨1, by omega⟩) (hdeg ⟨2, by omega⟩) (hdeg ⟨3, by omega⟩)
      ⟨by simpa [a, b] using hcyc ⟨0, by omega⟩, by simpa [b, c] using hcyc ⟨1, by omega⟩,
        by simpa [c, e] using hcyc ⟨2, by omega⟩, by simpa [e, a] using hcyc ⟨3, by omega⟩⟩

omit [Fintype V] in
/-- Contraction of `W` onto `V₂` + two-color hole rotation giving the maximum-cardinality
`H`-acyclic target `K' = R ∪ W ∪ V₄ ⊆ H' = V₂ ∪ W ∪ V₄` and blue set `B ⊆ V₂` with
`4 * |V₂ \ (R ∪ B)| ≤ |W|`. -/
private lemma heavy_two_color_target_aux (H : HoleRotation.Digraph V) (hH_ori : H.IsOriented)
    (Hv V₂ W V₄ : Finset V)
    (hV₂_sub : V₂ ⊆ Hv) (hW_sub : W ⊆ Hv) (hV₄_sub : V₄ ⊆ Hv)
    (hdisj_V₂W : Disjoint V₂ W) (hdisj_V₂V₄ : Disjoint V₂ V₄) (hdisj_WV₄ : Disjoint W V₄)
    (hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2)
    (hW_in : ∀ v ∈ W, H.inDegOn Hv v ≤ 1)
    (hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0)
    (hW_acyc : H.IsAcyclic W) :
    ∃ R B : Finset V,
      R ⊆ V₂ ∧ B ⊆ V₂ ∧
      H.IsAcyclic B ∧
      H.IsAcyclic (R ∪ W ∪ V₄) ∧
      (∀ S : Finset V, S ⊆ V₂ ∪ W ∪ V₄ → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₄).card) ∧
      4 * (V₂ \ (R ∪ B)).card ≤ W.card := by
  let H' : Finset V := V₂ ∪ W ∪ V₄
  have hH'_sub_Hv : H' ⊆ Hv := Finset.union_subset (Finset.union_subset hV₂_sub hW_sub) hV₄_sub
  have hW_unique_in : ∀ w' ∈ W, ∀ u₁ ∈ H', ∀ u₂ ∈ H', H.adj u₁ w' → H.adj u₂ w' → u₁ = u₂ := by
    intro w' hw u₁ hu₁ u₂ hu₂ h1 h2
    by_contra hne
    have hcard : 2 ≤ H.inDegOn Hv w' := by
      have hsub : ({u₁, u₂} : Finset V) ⊆ H.inNbrsOn Hv w' := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₁, h1⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨hH'_sub_Hv hu₂, h2⟩
      calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv w' := Finset.card_le_card hsub
    have := hW_in w' hw; omega
  let WReachFrom (u x : V) : Prop :=
    u ∈ V₂ ∧ x ∈ W ∧ ∃ x₀ ∈ W, H.adj u x₀ ∧ Relation.ReflTransGen (H.stepIn W) x₀ x
  have hWReach_uniq : ∀ {x u₁ u₂ : V}, WReachFrom u₁ x → WReachFrom u₂ x → u₁ = u₂ := by
    have haux : ∀ {x₁ x₂ u₁ u₂ : V}, u₁ ∈ V₂ → u₂ ∈ V₂ → x₁ ∈ W → x₂ ∈ W →
        H.adj u₁ x₁ → H.adj u₂ x₂ →
        ∀ {x : V}, Relation.ReflTransGen (H.stepIn W) x₁ x →
        Relation.ReflTransGen (H.stepIn W) x₂ x → u₁ = u₂ := by
      intro x₁ x₂ u₁ u₂ hu₁ hu₂ hx₁ hx₂ h1 h2 x hr1
      induction hr1 with
      | refl =>
        intro hr2
        cases hr2 with
        | refl =>
          exact hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₁))
            u₂ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₂)) h1 h2
        | @tail c _ _ hcb =>
          have hEq := hW_unique_in x₁ hx₁ u₁ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₁))
            c (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hcb.1)) h1 hcb.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₁ (hEq ▸ hcb.1))
      | @tail a b _ hab ih =>
        intro hr2
        cases hr2 with
        | refl =>
          have hEq := hW_unique_in x₂ hab.2.1 u₂ (Finset.mem_union_left V₄ (Finset.mem_union_left W hu₂))
            a (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hab.1)) h2 hab.2.2
          exact False.elim (Finset.disjoint_left.mp hdisj_V₂W hu₂ (hEq ▸ hab.1))
        | @tail c _ hrc hcb =>
          have hac : a = c := hW_unique_in b hab.2.1
            a (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hab.1))
            c (Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hcb.1))
            hab.2.2 hcb.2.2
          exact ih (hac ▸ hrc)
    rintro x u₁ u₂ ⟨hu₁, _, x₁, hx₁, h1, hr1⟩ ⟨hu₂, _, x₂, hx₂, h2, hr2⟩
    exact haux hu₁ hu₂ hx₁ hx₂ h1 h2 hr1 hr2
  let α := {v : V // v ∈ V₂}
  let G : LoopDigraph α :=
    { adj := fun u v => H.adj u.1 v.1 ∨ ∃ x ∈ W, H.adj x v.1 ∧ WReachFrom u.1 x }
  let Gb : HoleRotation.Digraph α :=
    { adj := fun u v => H.adj u.1 v.1
      loopless := fun u => H.loopless u.1 }
  have hGb_ori : Gb.IsOriented := fun u v huv hvu => hH_ori u.1 v.1 huv hvu
  have hG_inDeg : ∀ v : α, G.inDeg v ≤ 2 := by
    intro v
    let psi (x : V) : Option α :=
      if hx2 : x ∈ V₂ then some ⟨x, hx2⟩
      else if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose
      else none
    have hsub : (G.inNbrsOn Finset.univ v).image (some : α → Option α) ⊆
        (H.inNbrsOn H' v.1).image psi := by
      intro o ho
      rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
      rcases (G.mem_inNbrsOn.mp hu).2 with hdir | ⟨x, hxW, hxv, hreach⟩
      · refine Finset.mem_image.mpr ⟨u.1, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_left W u.2), hdir⟩, by simp [psi, u.2]⟩
      · refine Finset.mem_image.mpr ⟨x, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hxW), hxv⟩, ?_⟩
        have hxNot2 : x ∉ V₂ := Finset.disjoint_right.mp hdisj_V₂W hxW
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [psi, hxNot2, ↓reduceDIte, hex]
        exact congrArg some (Subtype.ext (hWReach_uniq hex.choose_spec hreach))
    calc G.inDeg v
        = ((G.inNbrsOn Finset.univ v).image (some : α → Option α)).card :=
          (Finset.card_image_of_injective _ (Option.some_injective α)).symm
      _ ≤ ((H.inNbrsOn H' v.1).image psi).card := Finset.card_le_card hsub
      _ ≤ (H.inNbrsOn H' v.1).card := Finset.card_image_le
      _ ≤ H.inDegOn Hv v.1 := Finset.card_le_card (Finset.filter_subset_filter _ hH'_sub_Hv)
      _ ≤ 2 := hV₂_in v.1 v.2
  have hG_loops_le : 2 * G.loops.card ≤ W.card := by
    let fib (v : α) : Finset V := W.filter (fun x => WReachFrom v.1 x)
    have hdisj : Set.PairwiseDisjoint (↑G.loops : Set α) fib := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hne (Subtype.ext (hWReach_uniq (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2))
    have hge2 : ∀ v ∈ G.loops, 2 ≤ (fib v).card := by
      intro v hv
      rcases G.mem_loops.mp hv with hself | ⟨x₁, hx₁W, hx₁v, hreach⟩
      · exact False.elim (H.loopless v.1 hself)
      · rcases hreach with ⟨hv2, _, x₀, hx₀W, hvx₀, hpath⟩
        have hne01 : x₀ ≠ x₁ := by rintro rfl; exact hH_ori v.1 x₀ hvx₀ hx₁v
        have hsub : ({x₀, x₁} : Finset V) ⊆ fib v := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_filter.mpr ⟨hx₀W, hv2, hx₀W, z, hx₀W, hvx₀, Relation.ReflTransGen.refl⟩
          · rw [Finset.mem_singleton.mp hz1]
            exact Finset.mem_filter.mpr ⟨hx₁W, hv2, hx₁W, x₀, hx₀W, hvx₀, hpath⟩
        calc 2 = ({x₀, x₁} : Finset V).card := (Finset.card_pair hne01).symm
          _ ≤ (fib v).card := Finset.card_le_card hsub
    calc 2 * G.loops.card
        = ∑ _v ∈ G.loops, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ G.loops, (fib v).card := Finset.sum_le_sum hge2
      _ = (G.loops.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W)
  obtain ⟨Rα, Bα, _, hRα_acyc, hBα_acyc, hRα_max, h2h_le⟩ :=
    two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => Or.inl h) hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hR_card : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective
  have hmem_Rα : ∀ {a : V} (ha : a ∈ V₂), a ∈ R → (⟨a, ha⟩ : α) ∈ Rα := fun ha haR => by
    rcases Finset.mem_image.mp haR with ⟨u, hu, heq⟩
    have : u = ⟨_, ha⟩ := Subtype.ext heq; exact this ▸ hu
  have hmem_Bα : ∀ {a : V} (ha : a ∈ V₂), a ∈ B → (⟨a, ha⟩ : α) ∈ Bα := fun ha haB => by
    rcases Finset.mem_image.mp haB with ⟨u, hu, heq⟩
    have : u = ⟨_, ha⟩ := Subtype.ext heq; exact this ▸ hu
  have hB_acyc : H.IsAcyclic B := by
    intro v hv
    have hvB : v ∈ B := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn B) a b →
        ∀ (ha : a ∈ V₂) (hb : b ∈ V₂), Relation.TransGen (Gb.stepIn Bα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single hxy =>
        intro ha hb; exact Relation.TransGen.single ⟨hmem_Bα ha hxy.1, hmem_Bα hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb
        have hy2 : y ∈ V₂ := hB_sub_V₂ hyz.1
        exact Relation.TransGen.tail (ih ha hy2) ⟨hmem_Bα hy2 hyz.1, hmem_Bα hb hyz.2.1, hyz.2.2⟩
    exact hBα_acyc ⟨v, hB_sub_V₂ hvB⟩ (hlift hv (hB_sub_V₂ hvB) (hB_sub_V₂ hvB))
  let K' : Finset V := R ∪ W ∪ V₄
  have hK'_acyc : H.IsAcyclic K' := by
    have hRW_acyc : H.IsAcyclic (R ∪ W) := by
      intro v hv
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
      have hex_R : ∃ i < k, f i ∈ R := by
        by_contra hnone; push Not at hnone
        apply hW_acyc v
        rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ?_⟩
        have h1 := (Finset.mem_union.mp (hstep i hi).1).resolve_left (hnone i hi)
        have h2 := (Finset.mem_union.mp (hstep i hi).2.1).resolve_left (by
          by_cases hlt : i + 1 < k
          · exact hnone (i + 1) hlt
          · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hnone 0 hk)
        exact ⟨h1, h2, (hstep i hi).2.2⟩
      rcases hex_R with ⟨i₀, hi₀, hfi₀⟩
      let fp : ℕ → V := fun t => f ((i₀ + t) % k)
      have hfp_step : ∀ t, H.stepIn (R ∪ W) (fp t) (fp (t + 1)) := by
        intro t
        have hs := hstep ((i₀ + t) % k) (Nat.mod_lt _ hk)
        by_cases hlast : (i₀ + t) % k + 1 < k
        · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
            rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
            conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
            rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
          simpa only [fp, hmod] using hs
        · have hlt := Nat.mod_lt (i₀ + t) hk
          have hlast' : (i₀ + t) % k + 1 = k := by omega
          have hmod : (i₀ + (t + 1)) % k = 0 := by
            have hdm := Nat.div_add_mod (i₀ + t) k
            have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
            rw [hmul, Nat.mul_mod_right]
          rw [hlast', hfk, ← hf0] at hs
          simpa only [fp, hmod] using hs
      have hfp0 : fp 0 ∈ R := by simpa [fp, Nat.mod_eq_of_lt hi₀] using hfi₀
      have hfpk : fp k = fp 0 := by simp [fp, Nat.add_mod_right]
      have hproj : ∀ (d a : ℕ), 0 < d → fp a ∈ R → fp (a + d) ∈ R →
          ∀ (ha : fp a ∈ V₂) (hb : fp (a + d) ∈ V₂),
            Relation.TransGen (G.stepIn Rα) ⟨fp a, ha⟩ ⟨fp (a + d), hb⟩ := by
        intro d
        induction d using Nat.strong_induction_on with
        | h d ih =>
          intro a hd hfa hfb ha hb
          by_cases hmid : ∃ m, 0 < m ∧ m < d ∧ fp (a + m) ∈ R
          · rcases hmid with ⟨m, hm0, hmd, hfm⟩
            have h1 := ih m hmd a hm0 hfa hfm ha (hR_sub_V₂ hfm)
            have heq_idx : a + m + (d - m) = a + d := by omega
            have h2 := ih (d - m) (by omega) (a + m) (by omega) hfm
              (heq_idx ▸ hfb) (hR_sub_V₂ hfm) (heq_idx ▸ hb)
            have h2_eq : (⟨fp (a + m + (d - m)), heq_idx ▸ hb⟩ : α) = ⟨fp (a + d), hb⟩ :=
              Subtype.ext (congrArg fp heq_idx)
            exact h1.trans (h2_eq ▸ h2)
          · push Not at hmid
            refine Relation.TransGen.single ⟨hmem_Rα ha hfa, hmem_Rα hb hfb, ?_⟩
            by_cases hd1 : d = 1
            · subst hd1; exact Or.inl (hfp_step a).2.2
            · right
              have hW_int : ∀ m, 0 < m → m < d → fp (a + m) ∈ W := fun m hm0 hmd =>
                (Finset.mem_union.mp (hfp_step (a + m)).1).resolve_left (hmid m hm0 hmd)
              have hpath : ∀ m, 1 ≤ m → m < d →
                  Relation.ReflTransGen (H.stepIn W) (fp (a + 1)) (fp (a + m)) := by
                intro m hm1 hmd
                induction m with
                | zero => omega
                | succ m ihm =>
                  by_cases hm0 : m = 0
                  · subst hm0; exact Relation.ReflTransGen.refl
                  · exact Relation.ReflTransGen.tail (ihm (by omega) (by omega))
                      ⟨hW_int m (by omega) (by omega), hW_int (m + 1) (by omega) hmd,
                        by simpa [Nat.add_assoc] using (hfp_step (a + m)).2.2⟩
              refine ⟨fp (a + (d - 1)), hW_int (d - 1) (by omega) (by omega),
                by simpa [show a + (d - 1) + 1 = a + d by omega] using (hfp_step (a + (d - 1))).2.2,
                ha, hW_int (d - 1) (by omega) (by omega), fp (a + 1), hW_int 1 (by omega) (by omega),
                (hfp_step a).2.2, hpath (d - 1) (by omega) (by omega)⟩
      have hfpk_R : fp (0 + k) ∈ R := by simpa [hfpk] using hfp0
      have hcyc_Rα := hproj k 0 hk hfp0 hfpk_R (hR_sub_V₂ hfp0) (hR_sub_V₂ hfpk_R)
      have hsub_eq : (⟨fp (0 + k), hR_sub_V₂ hfpk_R⟩ : α) = ⟨fp 0, hR_sub_V₂ hfp0⟩ :=
        Subtype.ext (by simpa using hfpk)
      exact hRα_acyc ⟨fp 0, hR_sub_V₂ hfp0⟩ (hsub_eq ▸ hcyc_Rα)
    have hV₄_acyc : H.IsAcyclic V₄ := H.isAcyclic_of_isIndep fun u hu v hv hadj => by
      have h0 := hV₄_in v hv
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₄_sub hu, hadj⟩⟩
      omega
    rw [show K' = V₄ ∪ (R ∪ W) from Finset.union_comm _ _]
    refine isAcyclic_union_of_no_back_arcs H hV₄_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := by
      rcases Finset.mem_union.mp hb with hbR | hbW
      · exact hV₂_sub (hR_sub_V₂ hbR)
      · exact hW_sub hbW
    have h0 := hV₄_in a ha
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ K'.card := by
    intro S hSH' hS_acyc
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : V → Option α := fun x =>
        if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose else none
      have hsub : Del.image (some : α → Option α) ⊆ Wmiss.image f := fun o ho => by
        rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
        rcases (Finset.mem_filter.mp hu).2 with ⟨x, hxW, hreach⟩
        refine Finset.mem_image.mpr ⟨x, hxW, ?_⟩
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [f, hex, ↓reduceDIte]
        exact congrArg some (Subtype.ext (hWReach_uniq hex.choose_spec hreach))
      rw [← Finset.card_image_of_injective Del (Option.some_injective α)]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hlift_step : ∀ {a b : α}, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        have haS : a.1 ∈ S := (Finset.mem_filter.mp hab.1).2.1
        have haNotDel : a ∉ Del := (Finset.mem_filter.mp hab.1).2.2
        have hbS : b.1 ∈ S := (Finset.mem_filter.mp hab.2.1).2.1
        rcases hab.2.2 with hdir | ⟨x, hxW, hxb, hreach⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · rcases hreach with ⟨ha2, _, x₀, hx₀W, hax₀, hpath⟩
          have hinS : ∀ z ∈ W, Relation.ReflTransGen (H.stepIn W) x₀ z → z ∈ S := by
            intro z hzW hrz
            by_contra hzNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, z,
              Finset.mem_sdiff.mpr ⟨hzW, hzNotS⟩, ha2, hzW, x₀, hx₀W, hax₀, hrz⟩)
          have hlift_path : ∀ z, Relation.ReflTransGen (H.stepIn W) x₀ z →
              Relation.ReflTransGen (H.stepIn S) x₀ z := by
            intro z hrz
            induction hrz with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih
                ⟨hinS p hpq.1 hrp, hinS q hpq.2.1 (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          have h1 : Relation.TransGen (H.stepIn S) a.1 x₀ :=
            Relation.TransGen.single ⟨haS, hinS x₀ hx₀W Relation.ReflTransGen.refl, hax₀⟩
          exact Relation.TransGen.tail (transGen_of_trans_reflTrans h1 (hlift_path x hpath))
            ⟨hinS x hxW hpath, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b →
          Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        induction hab with
        | single h => exact hlift_step h
        | tail _ hbc ih => exact ih.trans (hlift_step hbc)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ Rα.card := hRα_max RS hRS_acyc
    have hK'_card : K'.card = Rα.card + W.card + V₄.card := by
      have hdisj_RW : Disjoint R W := hdisj_V₂W.mono_left hR_sub_V₂
      have hdisj_RW_V₄ : Disjoint (R ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left hR_sub_V₂, hdisj_WV₄⟩
      rw [Finset.card_union_of_disjoint hdisj_RW_V₄, Finset.card_union_of_disjoint hdisj_RW, hR_card]
    have hS_V₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := fun z hz => by
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (Finset.card_union_le RS Del)
    have hS_split : S.card = (S ∩ V₂).card + (S ∩ W).card + (S ∩ V₄).card := by
      have hEq : S = (S ∩ V₂) ∪ (S ∩ W) ∪ (S ∩ V₄) := by
        ext z
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hzS
          rcases Finset.mem_union.mp (hSH' hzS) with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨hzS, h2⟩)
            · exact Or.inl (Or.inr ⟨hzS, hW⟩)
          · exact Or.inr ⟨hzS, h4⟩
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hd1 : Disjoint (S ∩ V₂) (S ∩ W) :=
        hdisj_V₂W.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd2 : Disjoint ((S ∩ V₂) ∪ (S ∩ W)) (S ∩ V₄) := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono Finset.inter_subset_right Finset.inter_subset_right,
          hdisj_WV₄.mono Finset.inter_subset_right Finset.inter_subset_right⟩
      conv_lhs => rw [hEq]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hW_split : (S ∩ W).card + Wmiss.card = W.card := by
      have h := Finset.card_sdiff_add_card_inter W S
      rw [Finset.inter_comm] at h; dsimp only [Wmiss]; omega
    have hSV₄_le : (S ∩ V₄).card ≤ V₄.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hholes_card : (V₂ \ (R ∪ B)).card ≤ (Finset.univ \ (Rα ∪ Bα)).card := by
    have hsub : V₂ \ (R ∪ B) ⊆ (Finset.univ \ (Rα ∪ Bα)).image Subtype.val := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hv2, hvNotRB⟩
      refine Finset.mem_image.mpr ⟨⟨v, hv2⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvα => ?_⟩, rfl⟩
      rcases Finset.mem_union.mp hvα with hR | hB
      · exact hvNotRB (Finset.mem_union_left B (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hR, rfl⟩))
      · exact hvNotRB (Finset.mem_union_right R (Finset.mem_image.mpr ⟨⟨v, hv2⟩, hB, rfl⟩))
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2h_le' : 2 * (Finset.univ \ (Rα ∪ Bα)).card ≤ G.loops.card := by convert h2h_le
  have h4h : 4 * (V₂ \ (R ∪ B)).card ≤ W.card := calc
    4 * (V₂ \ (R ∪ B)).card ≤ 4 * (Finset.univ \ (Rα ∪ Bα)).card := Nat.mul_le_mul_left 4 hholes_card
    _ = 2 * (2 * (Finset.univ \ (Rα ∪ Bα)).card) := by ring
    _ ≤ 2 * G.loops.card := Nat.mul_le_mul_left 2 h2h_le'
    _ ≤ W.card := hG_loops_le
  exact ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4h⟩

/-- Core credit bound shared by Helium B5 Theorem 2 and Corollary 2.1: given any minimum-QK `Q`
of a sink-free `D` with `Δ⁻(D) ≤ d` (`2 ≤ d ≤ 8`) and `Δ⁻_asym(D) ≤ 5`, there exists a 2-QK `R₀`
of `D[F]` achieving `d * L ≤ (d + 1) * E + d * τ + σ` provided every pure `V₃`-cycle on
`d⁻_asym = 5` vertices has length `2 * ℓ ≥ d + 1` (or unconditionally at `d = 6` for `5 * L ≤ 6 * E + 5 * τ + σ`!). -/
private lemma asym_five_credit_bound (D : HoleRotation.Digraph V) {d c : ℕ}
    (hd2 : 2 ≤ d) (hc1 : 1 ≤ c) (hc8 : c ≤ 8)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ d) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 5)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hcyc_len : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ < c + 1 →
      ∀ f : Fin ℓ → V, Function.Injective f →
        (∀ i : Fin ℓ, D.asym.inDeg (f i) = 5) →
        ¬ (∀ i : Fin ℓ, D.asym.adj (f i)
          (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩))) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    ∃ (P : Finset V) (ex : V → V),
      P ⊆ Q ∧ P.card ≤ A.card ∧
      (let X := Q \ P
       let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
       let T := F.filter (fun v => 0 < w v)
       let Z := F \ T
       let δ := A.card - P.card
       let y := Z.card + δ
       let L := ∑ v ∈ T, (w v - 1)
       Fintype.card V + L = 2 * Q.card + y ∧
       ∃ R₀ : Finset V, D.IsQuasiKernelOn F 2 R₀ ∧
         (let D₀ := T ∩ D.closedInOn F R₀
          let E := ∑ v ∈ D₀, (w v - 1)
          let τ := (T ∩ D.inNbrsOnSet F R₀).card
          let σ := (T ∩ D.inNbrsOnSet F (R₀ ∩ T)).card
          c * L ≤ (c + 1) * E + c * τ + σ ∧
          (c = d → (d + 1) * E + d * τ + σ ≤ d * y) ∧
          (d = 6 → c = 5 → 6 * E + 5 * τ + σ ≤ 5 * y + δ))) := by
  intro A F
  obtain ⟨P, ex, hPQ, hP_le_A, _, hEq1, _, hAsymDegBound, hPrune⟩ :=
    min_qk_sharpened_pruning_engine D hd2 hsf hΔ hQ hQ_min
  let X : Finset V := Q \ P
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  let H : HoleRotation.Digraph V := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let Hv : Finset V := F.filter (fun v => 2 ≤ w v)
  let V₂ : Finset V := F.filter (fun v => w v = 2)
  let V₃ : Finset V := F.filter (fun v => w v = 3)
  let V₄ : Finset V := F.filter (fun v => w v = 4)
  have hHv_part : Hv = V₂ ∪ V₃ ∪ V₄ := by
    ext v
    simp only [Hv, V₂, V₃, V₄, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hvF, hw2⟩
      have hdeg : D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := hAsymDegBound v hvF hw2
      have h5 : D.asym.inDeg v ≤ 5 := hΔa v
      have hcases : w v = 2 ∨ w v = 3 ∨ w v = 4 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hvF, h⟩)
      · exact Or.inl (Or.inr ⟨hvF, h⟩)
      · exact Or.inr ⟨hvF, h⟩
    · rintro ((⟨hvF, h⟩ | ⟨hvF, h⟩) | ⟨hvF, h⟩) <;> exact ⟨hvF, by omega⟩
  have hHin_le : ∀ v ∈ Hv, H.inDegOn Hv v + w v ≤ 4 := by
    intro v hv
    have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
    have hw2 : 2 ≤ w v := (Finset.mem_filter.mp hv).2
    have h1 : D.asym.inDegOn Hv v ≤ D.asym.inDegOn F v :=
      D.asym.inDegOn_mono (Finset.filter_subset _ F) v
    have h2 : D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v := hAsymDegBound v hvF hw2
    have h5 : D.asym.inDeg v ≤ 5 := hΔa v
    change D.asym.inDegOn Hv v + w v ≤ 4
    omega
  have hV₂_in : ∀ v ∈ V₂, H.inDegOn Hv v ≤ 2 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv))
    have := (Finset.mem_filter.mp hv).2; omega
  have hV₃_in : ∀ v ∈ V₃, H.inDegOn Hv v ≤ 1 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hv))
    have := (Finset.mem_filter.mp hv).2; omega
  have hV₄_in : ∀ v ∈ V₄, H.inDegOn Hv v = 0 := fun v hv => by
    have := hHin_le v (by rw [hHv_part]; exact Finset.mem_union_right _ hv)
    have := (Finset.mem_filter.mp hv).2; omega
  let Cyc : Finset V := V₃.filter (fun v => Relation.TransGen (H.stepIn V₃) v v)
  let W : Finset V := V₃ \ Cyc
  let H' : Finset V := V₂ ∪ W ∪ V₄
  have hCyc_sub_V₃ : Cyc ⊆ V₃ := Finset.filter_subset _ V₃
  have hCyc_sub_Hv : Cyc ⊆ Hv := fun v hv => by
    rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (hCyc_sub_V₃ hv))
  have hH'_sub_Hv : H' ⊆ Hv := fun v hv => by
    rw [hHv_part]
    rcases Finset.mem_union.mp hv with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ h2)
      · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hW).1)
    · exact Finset.mem_union_right _ h4
  have hCyc_unique_in : ∀ v ∈ Cyc, ∃! u : V, u ∈ Hv ∧ H.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV₃, hcyc⟩
    have hex_u : ∃ u ∈ V₃, H.adj u v := by
      cases hcyc with
      | single h => exact ⟨v, hvV₃, h.2.2⟩
      | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huV₃, huv⟩
    have huHv : u ∈ Hv := by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ huV₃)
    refine ⟨u, ⟨huHv, huv⟩, fun u' ⟨hu'Hv, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn Hv v := by
      have hsub : ({u', u} : Finset V) ⊆ H.inNbrsOn Hv v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hu'Hv, hu'v⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨huHv, huv⟩
      calc 2 = ({u', u} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn Hv v := Finset.card_le_card hsub
    have := hV₃_in v hvV₃; omega
  have hCyc_deg5 : ∀ v ∈ Cyc, H.inDeg v = 5 := by
    intro v hv
    have hvV₃ : v ∈ V₃ := hCyc_sub_V₃ hv
    have hvF : v ∈ F := (Finset.mem_filter.mp hvV₃).1
    have hwv : w v = 3 := (Finset.mem_filter.mp hvV₃).2
    obtain ⟨u, ⟨huHv, huv⟩, _⟩ := hCyc_unique_in v hv
    have h1 : 1 ≤ D.asym.inDegOn F v := Finset.card_pos.mpr
      ⟨u, D.asym.mem_inNbrsOn.mpr ⟨(Finset.mem_filter.mp huHv).1, huv⟩⟩
    have h2 : D.asym.inDegOn F v + w v + 1 ≤ D.asym.inDeg v :=
      hAsymDegBound v hvF (show 2 ≤ w v by rw [hwv]; decide)
    have h5 : D.asym.inDeg v ≤ 5 := hΔa v
    change D.asym.inDeg v = 5
    omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ Hv, H.adj u v → u ∈ Cyc := by
    intro v hv u huHv huv
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_unique_in v hv).choose_spec
    have hex_in_cyc : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv =>
        exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in_cyc with ⟨w', hwCyc, hwv⟩
    exact ((huniq.2 u ⟨huHv, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_Hv hwCyc, hwv⟩).symm) ▸ hwCyc
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_unique_in v.1 v.2).choose,
      hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_unique_in v.1 v.2).choose_spec.1.1
        (hCyc_unique_in v.1 v.2).choose_spec.1.2⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_unique_in v.1 v.2).choose_spec.1.2
  have hpred_surj : Function.Surjective predCyc := by
    intro u
    have hcyc := (Finset.mem_filter.mp u.2).2
    have hex_out : ∃ v ∈ Cyc, H.adj u.1 v := by
      obtain ⟨k, f, hk, hf0, hfk, hfstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hcyc
      have h1 : H.stepIn V₃ u.1 (f 1) := by rw [← hf0]; exact hfstep 0 hk
      have hf1_cyc : Relation.TransGen (H.stepIn V₃) (f 1) (f 1) := by
        by_cases hk1 : k = 1
        · subst hk1; rw [hfk] at h1; exact False.elim (H.loopless _ h1.2.2)
        · have hback : Relation.TransGen (H.stepIn V₃) (f 1) u.1 := by
            rw [HoleRotation.Digraph.transGen_iff_exists_walk]
            refine ⟨k - 1, fun i => f (i + 1), by omega, rfl, ?_, fun i hi => hfstep (i + 1) (by omega)⟩
            dsimp only; rw [show k - 1 + 1 = k by omega, hfk]
          exact Relation.TransGen.tail hback h1
      exact ⟨f 1, Finset.mem_filter.mpr ⟨h1.2.1, hf1_cyc⟩, h1.2.2⟩
    rcases hex_out with ⟨v, hvCyc, huv⟩
    exact ⟨⟨v, hvCyc⟩, Subtype.ext (((hCyc_unique_in v hvCyc).choose_spec.2 u.1 ⟨hCyc_sub_Hv u.2, huv⟩).symm)⟩
  let predEquiv : Equiv.Perm {v // v ∈ Cyc} :=
    Equiv.ofBijective predCyc ⟨Finite.injective_iff_surjective.mpr hpred_surj, hpred_surj⟩
  let succCyc : Equiv.Perm {v // v ∈ Cyc} := predEquiv.symm
  have hsucc_adj : ∀ u : {v // v ∈ Cyc}, H.adj u.1 (succCyc u).1 := fun u => by
    have h := hpred_adj (succCyc u)
    have hinv : predCyc (succCyc u) = u := predEquiv.apply_symm_apply u
    rwa [hinv] at h
  let orb (v : {v // v ∈ Cyc}) : Finset V :=
    Cyc.filter (fun w' => ∃ hw : w' ∈ Cyc, ∃ k : ℕ, (succCyc^[k]) v = ⟨w', hw⟩)
  have horb_self : ∀ v : {v // v ∈ Cyc}, v.1 ∈ orb v := fun v => Finset.mem_filter.mpr ⟨v.2, v.2, 0, rfl⟩
  have horb_sub_Cyc : ∀ v, orb v ⊆ Cyc := fun v => Finset.filter_subset _ Cyc
  have horb_closed_succ : ∀ (v u : {v // v ∈ Cyc}), u.1 ∈ orb v → (succCyc u).1 ∈ orb v := fun v u hu => by
    rcases (Finset.mem_filter.mp hu).2 with ⟨_, k, hk⟩
    exact Finset.mem_filter.mpr ⟨(succCyc u).2, (succCyc u).2, k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := by
    intro v₁ v₂
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left; rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv,
      fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v; let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h =>
      hH_ori v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]
          exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  have horbits_len_ge : ∀ O ∈ orbits, c + 1 ≤ 2 * O.card := by
    intro O hO
    by_contra hlt; push Not at hlt
    rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
    have hex_per : ∃ p : ℕ, 0 < p ∧ (succCyc^[p]) v₀ = v₀ := perm_exists_period succCyc v₀
    let p : ℕ := Nat.find hex_per
    have hp_pos : 0 < p := (Nat.find_spec hex_per).1
    have hp_eq : (succCyc^[p]) v₀ = v₀ := (Nat.find_spec hex_per).2
    have hmin_per : ∀ q : ℕ, 0 < q → q < p → (succCyc^[q]) v₀ ≠ v₀ := fun q hq0 hqp hqeq =>
      Nat.find_min hex_per hqp ⟨hq0, hqeq⟩
    let f : Fin p → V := fun i => ((succCyc^[i.val]) v₀).1
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hsub_eq : (succCyc^[i.val]) v₀ = (succCyc^[j.val]) v₀ := Subtype.ext hij
      by_contra hne
      have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt' | hgt'
      · exact hmin_per (j.val - i.val) (by omega) (by omega) (by
          apply succCyc.injective.iterate i.val
          rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
          exact hsub_eq.symm)
      · exact hmin_per (i.val - j.val) (by omega) (by omega) (by
          apply succCyc.injective.iterate j.val
          rw [← Function.iterate_add_apply, show j.val + (i.val - j.val) = i.val by omega]
          exact hsub_eq)
    have hp_eq_card : p = (orb v₀).card := by
      have himg : (Finset.univ : Finset (Fin p)).image f = orb v₀ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, orb, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨((succCyc^[i.val]) v₀).2, ((succCyc^[i.val]) v₀).2, i.val, rfl⟩
        · rintro ⟨_, _, k, hk⟩
          have hmod_eq : ∀ n : ℕ, (succCyc^[n]) v₀ = (succCyc^[n % p]) v₀ := fun n => by
            have hmul : ∀ q : ℕ, (succCyc^[q * p]) v₀ = v₀ := fun q => by
              induction q with
              | zero => simp
              | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hp_eq, ih]
            conv_lhs => rw [← Nat.div_add_mod n p]
            rw [add_comm, Function.iterate_add_apply, mul_comm, hmul (n / p)]
          exact ⟨⟨k % p, Nat.mod_lt k hp_pos⟩, by dsimp only [f]; rw [← hmod_eq k, hk]⟩
      rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    have hf_deg : ∀ i : Fin p, D.asym.inDeg (f i) = 5 := fun i => hCyc_deg5 _ ((succCyc^[i.val]) v₀).2
    have hf_cyc : ∀ i : Fin p, D.asym.adj (f i)
        (f ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩) := by
      intro i; dsimp only [f]
      by_cases hlast : i.val + 1 < p
      · rw [Nat.mod_eq_of_lt hlast, Function.iterate_succ_apply']; exact hsucc_adj _
      · have hlast' : i.val + 1 = p := by omega
        rw [hlast', Nat.mod_self, Function.iterate_zero_apply]
        have hstep : succCyc ((succCyc^[i.val]) v₀) = v₀ := by
          calc succCyc ((succCyc^[i.val]) v₀)
              = (succCyc^[i.val + 1]) v₀ := (Function.iterate_succ_apply' succCyc i.val v₀).symm
            _ = (succCyc^[p]) v₀ := by rw [hlast']
            _ = v₀ := hp_eq
        conv_rhs => rw [← hstep]
        exact hsucc_adj ((succCyc^[i.val]) v₀)
    exact hcyc_len p hp_pos (by omega) f hf_inj hf_deg hf_cyc
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  have hReps_inter : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := fun O hO => by
    ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
        subst h; by_cases hEq : O' = O
        · subst hEq; rfl
        · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
      fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
  have hW_acyc : H.IsAcyclic W := by
    intro v hv
    have hvW : v ∈ W := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn W) a b → Relation.TransGen (H.stepIn V₃) a b := by
      intro a b h
      induction h with
      | single hxy =>
        exact Relation.TransGen.single ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1, hxy.2.2⟩
      | tail _ hbc ih =>
        exact Relation.TransGen.tail ih ⟨(Finset.mem_sdiff.mp hbc.1).1, (Finset.mem_sdiff.mp hbc.2.1).1, hbc.2.2⟩
    exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hlift hv⟩)
  have hdisj_V₂W : Disjoint V₂ W := Finset.disjoint_left.mpr fun z h2 hW => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
  have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hdisj_WV₄ : Disjoint W V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
  obtain ⟨R, B, hR_sub_V₂, _, hB_acyc, hK'_acyc, hK'_max, h4h_le_W⟩ :=
    heavy_two_color_target_aux H hH_ori Hv V₂ W V₄
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_left V₃ hv))
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ (Finset.mem_sdiff.mp hv).1))
      (fun v hv => by rw [hHv_part]; exact Finset.mem_union_right _ hv)
      hdisj_V₂W hdisj_V₂V₄ hdisj_WV₄ hV₂_in (fun v hv => hV₃_in v (Finset.mem_sdiff.mp hv).1) hV₄_in hW_acyc
  let h : ℕ := (V₂ \ (R ∪ B)).card
  let K' : Finset V := R ∪ W ∪ V₄
  let K : Finset V := K' ∪ (Cyc \ Reps)
  have hK_sub_F : K ⊆ F := fun v hv => by
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact (Finset.mem_filter.mp (hH'_sub_Hv (by
        rcases Finset.mem_union.mp hv1 with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4))).1
    · exact (Finset.mem_filter.mp (hCyc_sub_Hv (Finset.mem_sdiff.mp hv2).1)).1
  have hK_acyc : H.IsAcyclic K := by
    have hCyc_no_reps_acyc : H.IsAcyclic (Cyc \ Reps) := by
      intro v hv
      have hvC : v ∈ Cyc :=
        (Finset.mem_sdiff.mp (by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1)).1
      have hpred_closed : ∀ (x : {z // z ∈ Cyc}),
          Relation.TransGen (H.stepIn (Cyc \ Reps)) x.1 x.1 →
          Relation.TransGen (H.stepIn (Cyc \ Reps)) (predEquiv x).1 (predEquiv x).1 := by
        intro x hx; cases hx with
        | single h => exact False.elim (H.loopless _ h.2.2)
        | @tail y _ hxy hyx =>
          have hy_eq : y = (predEquiv x).1 :=
            (hCyc_unique_in x.1 x.2).choose_spec.2 y ⟨hCyc_sub_Hv (Finset.mem_sdiff.mp hyx.1).1, hyx.2.2⟩
          exact hy_eq ▸ Relation.TransGen.head hyx hxy
      have hback : ∀ n : ℕ, ((predEquiv^[n]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := by
        have hcyc_n : ∀ n : ℕ, Relation.TransGen (H.stepIn (Cyc \ Reps))
            ((predEquiv^[n]) ⟨v, hvC⟩).1 ((predEquiv^[n]) ⟨v, hvC⟩).1 := fun n => by
          induction n with
          | zero => exact hv
          | succ n ih => rw [Function.iterate_succ_apply']; exact hpred_closed _ ih
        intro n; cases hcyc_n n with | single h => exact h.1 | tail _ h => exact h.2.1
      have horb_mem : orb ⟨v, hvC⟩ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
      rcases (Finset.mem_filter.mp (hrep_mem (orb ⟨v, hvC⟩) horb_mem)).2 with ⟨_, k, hk⟩
      obtain ⟨m, _, hbwd⟩ := perm_iter_symm succCyc ⟨v, hvC⟩ k
      have hnotRep : ((predEquiv^[m]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := hback m
      rw [Equiv.symm_symm predEquiv, hk] at hbwd; rw [hbwd] at hnotRep
      exact (Finset.mem_sdiff.mp hnotRep).2
        (Finset.mem_image.mpr ⟨⟨orb ⟨v, hvC⟩, horb_mem⟩, Finset.mem_attach _ _, rfl⟩)
    dsimp only [K]; rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs H hCyc_no_reps_acyc hK'_acyc fun b hb a ha hadj => ?_
    have hbH' : b ∈ H' := by
      rcases Finset.mem_union.mp hb with h1 | h4
      · rcases Finset.mem_union.mp h1 with hR | hW
        · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
        · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
      · exact Finset.mem_union_right _ h4
    have hbCyc : b ∈ Cyc := hCyc_pred_in_Cyc a (Finset.mem_sdiff.mp ha).1 b (hH'_sub_Hv hbH') hadj
    rcases Finset.mem_union.mp hbH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hbCyc
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
  obtain ⟨R₀, hR₀, hK_cov⟩ := target_lemma_on_asym_acyclic D F K hK_sub_F hK_acyc
  let D₀ : Finset V := T ∩ D.closedInOn F R₀
  let E : ℕ := ∑ v ∈ D₀, (w v - 1)
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  let τ : ℕ := I_R₀.card
  let σ : ℕ := I_R₀T.card
  let M : Finset V := H' \ D.closedInOn F R₀
  have hK'_cov : K' ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hK_cov
  have hM_sub_V₂ : M ⊆ V₂ := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvH', hvNotB⟩
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact h2
      · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))))
    · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_right _ h4)))
  have hEq9 : M.card ≤ (K' ∩ I_R₀).card + h := by
    let U_test : Finset V := (K' ∩ R₀) ∪ (M ∩ B)
    have hU_sub_H' : U_test ⊆ H' := Finset.union_subset
      (Finset.inter_subset_left.trans fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4)
      (Finset.inter_subset_left.trans Finset.sdiff_subset)
    have hU_acyc : H.IsAcyclic U_test :=
      isAcyclic_union_of_no_back_arcs H
        (H.isAcyclic_of_isIndep fun a ha b hb hadj =>
          hR₀.2.1 a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hadj.1)
        (hB_acyc.mono Finset.inter_subset_right)
        (fun b hb a ha hadj => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
          (D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (hM_sub_V₂ (Finset.mem_inter.mp hb).1)).1,
            Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩⟩))
    have hU_disj : Disjoint (K' ∩ R₀) (M ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedInOn.mpr ⟨hR₀.1 (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hU_le : (K' ∩ R₀).card + (M ∩ B).card ≤ K'.card := by
      rw [← Finset.card_union_of_disjoint hU_disj]; exact hK'_max U_test hU_sub_H' hU_acyc
    have hK'_T : K' ⊆ T := fun v hv => by
      have hvHv : v ∈ Hv := hH'_sub_Hv (by
        rcases Finset.mem_union.mp hv with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4)
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
    have hK'_split : K'.card = (K' ∩ R₀).card + (K' ∩ I_R₀).card := by
      have hunion : K' = (K' ∩ R₀) ∪ (K' ∩ I_R₀) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, I_R₀, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        exact ⟨fun hvK' => by
            rcases (D.mem_closedInOn.mp (hK'_cov hvK')).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
            · exact Or.inl ⟨hvK', hvR₀⟩
            · exact Or.inr ⟨hvK', hK'_T hvK', (Finset.mem_filter.mp (hK'_T hvK')).1, r, hrR₀, hvr⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (K' ∩ R₀) (K' ∩ I_R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).2).2 with ⟨r, hr, hvr⟩
        exact hR₀.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hM_sdiff_le : (M \ B).card ≤ h := Finset.card_le_card fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvNotB⟩
      refine Finset.mem_sdiff.mpr ⟨hM_sub_V₂ hvM, fun hvRB => ?_⟩
      rcases Finset.mem_union.mp hvRB with hvR | hvB
      · exact (Finset.mem_sdiff.mp hvM).2 (hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_left W hvR)))
      · exact hvNotB hvB
    have hM_split := Finset.card_sdiff_add_card_inter M B
    omega
  have hH'_disj_Cyc : Disjoint H' Cyc := Finset.disjoint_left.mpr fun v hvH' hvC => by
    rcases Finset.mem_union.mp hvH' with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2
        have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hvC
    · have := (Finset.mem_filter.mp h4).2
      have := (Finset.mem_filter.mp (hCyc_sub_V₃ hvC)).2; omega
  have horbit_credit : ∀ O ∈ orbits,
      c * (2 * O.card) ≤
        (c + 1) * (∑ v ∈ O ∩ D₀, (w v - 1)) + c * (O ∩ I_R₀).card + (O ∩ I_R₀T).card := by
    intro O hO
    have hO_Cyc : O ⊆ Cyc := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
    have hO_T : O ⊆ T := fun v hv => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (hO_V₃ hv)).1, by have := (Finset.mem_filter.mp (hO_V₃ hv)).2; omega⟩
    have hEO : ∑ v ∈ O ∩ D₀, (w v - 1) = 2 * (O ∩ D₀).card := by
      have hterm : ∀ v ∈ O ∩ D₀, w v - 1 = 2 := fun v hv => by
        have hwv : w v = 3 := (Finset.mem_filter.mp (hO_V₃ (Finset.mem_inter.mp hv).1)).2
        change (X.filter (fun x => ex x = v)).card = 3 at hwv
        change (X.filter (fun x => ex x = v)).card - 1 = 2
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hO_card3 : 3 ≤ O.card := horbits_card3 O hO
    have hO_len : c + 1 ≤ 2 * O.card := horbits_len_ge O hO
    by_cases hfull : O ⊆ D₀
    · rw [Finset.inter_eq_left.mpr hfull] at hEO ⊢; rw [hEO]; nlinarith
    · let x₀ := rep O hO
      have hx₀_O : x₀ ∈ O := hrep_mem O hO
      have hrest_D₀ : O.erase x₀ ⊆ D₀ := fun v hv => by
        have hvO : v ∈ O := (Finset.mem_erase.mp hv).2
        have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
          (Finset.mem_singleton.mp (by rw [← hReps_inter O hO]; exact Finset.mem_inter.mpr ⟨hvO, hr⟩))
        exact Finset.mem_inter.mpr
          ⟨hO_T hvO, hK_cov (Finset.mem_union_right K' (Finset.mem_sdiff.mpr ⟨hO_Cyc hvO, hvNotRep⟩))⟩
      have hx₀_notD₀ : x₀ ∉ D₀ := fun hx₀D₀ => hfull fun v hv => by
        by_cases hvx : v = x₀; · exact hvx ▸ hx₀D₀
        · exact hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hv⟩)
      have hOD₀_card : (O ∩ D₀).card = O.card - 1 := by
        have hEq : O ∩ D₀ = O.erase x₀ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hvO, hvD₀⟩ => ⟨fun h => hx₀_notD₀ (h ▸ hvD₀), hvO⟩,
            fun ⟨hvx, hvO⟩ => ⟨hvO, hrest_D₀ (Finset.mem_erase.mpr ⟨hvx, hvO⟩)⟩⟩
        rw [hEq, Finset.card_erase_of_mem hx₀_O]
      let x₀' : {z // z ∈ Cyc} := ⟨x₀, hO_Cyc hx₀_O⟩
      let x₁' := succCyc x₀'; let x₂' := succCyc x₁'
      have hx₁_O : x₁'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₀' hx₀_O
      have hx₂_O : x₂'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₁' hx₁_O
      have h01 : x₀ ≠ x₁'.1 := fun h => H.loopless x₀ (by have := hsucc_adj x₀'; rwa [← h] at this)
      have h12 : x₁'.1 ≠ x₂'.1 := fun h => H.loopless x₁'.1 (by have := hsucc_adj x₁'; rwa [← h] at this)
      have h02 : x₀ ≠ x₂'.1 := fun h => hH_ori x₀ x₁'.1 (hsucc_adj x₀') (by have := hsucc_adj x₁'; rwa [← h] at this)
      have hx₁_D₀ : x₁'.1 ∈ D₀ := hrest_D₀ (Finset.mem_erase.mpr ⟨h01.symm, hx₁_O⟩)
      have hx₂_D₀ : x₂'.1 ∈ D₀ := hrest_D₀ (Finset.mem_erase.mpr ⟨h02.symm, hx₂_O⟩)
      have hx₁_notR₀ : x₁'.1 ∉ R₀ := fun hx₁R₀ =>
        hx₀_notD₀ (Finset.mem_inter.mpr ⟨hO_T hx₀_O,
          D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₀_O)).1, Or.inr ⟨x₁'.1, hx₁R₀, (hsucc_adj x₀').1⟩⟩⟩)
      have hx₁_IR₀ : x₁'.1 ∈ O ∩ I_R₀ := by
        rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₁_D₀).2).2 with h | ⟨r, hr, hxr⟩
        · exact False.elim (hx₁_notR₀ h)
        · exact Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr ⟨hO_T hx₁_O,
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1, r, hr, hxr⟩⟩⟩
      have hmul : 2 * (O.card - 1) + 2 = 2 * O.card := by omega
      by_cases hx₂R₀ : x₂'.1 ∈ R₀
      · have hx₁_IR₀T : x₁'.1 ∈ O ∩ I_R₀T := Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_inter.mpr
          ⟨hO_T hx₁_O, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₁_O)).1,
            x₂'.1, Finset.mem_inter.mpr ⟨hx₂R₀, hO_T hx₂_O⟩, (hsucc_adj x₁').1⟩⟩⟩
        have hτ1 : 1 ≤ (O ∩ I_R₀).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀⟩
        have hσ1 : 1 ≤ (O ∩ I_R₀T).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR₀T⟩
        rw [hEO, hOD₀_card]; nlinarith
      · have hx₂_IR₀ : x₂'.1 ∈ O ∩ I_R₀ := by
          rcases (D.mem_closedInOn.mp (Finset.mem_inter.mp hx₂_D₀).2).2 with h | ⟨r, hr, hxr⟩
          · exact False.elim (hx₂R₀ h)
          · exact Finset.mem_inter.mpr ⟨hx₂_O, Finset.mem_inter.mpr ⟨hO_T hx₂_O,
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hO_V₃ hx₂_O)).1, r, hr, hxr⟩⟩⟩
        have hτ2 : 2 ≤ (O ∩ I_R₀).card := by
          have hsub : ({x₁'.1, x₂'.1} : Finset V) ⊆ O ∩ I_R₀ := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact hx₁_IR₀
            · rw [Finset.mem_singleton.mp hz1]; exact hx₂_IR₀
          exact (Finset.card_pair h12).symm ▸ Finset.card_le_card hsub
        rw [hEO, hOD₀_card]; nlinarith
  have hH'_credit : c * (∑ v ∈ H', (w v - 1)) ≤
      (c + 1) * (∑ v ∈ H' ∩ D₀, (w v - 1)) + c * (H' ∩ I_R₀).card := by
    have hw2_sub : ∀ v ∈ V₂, w v - 1 = 1 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hwW_sub : ∀ v ∈ W, w v - 1 = 2 := fun v hv => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega
    have hw4_sub : ∀ v ∈ V₄, w v - 1 = 3 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hL_H' : ∑ v ∈ H', (w v - 1) = V₂.card + 2 * W.card + 3 * V₄.card := by
      have hd2' : Disjoint (V₂ ∪ W) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄, hdisj_WV₄⟩
      rw [Finset.sum_union hd2', Finset.sum_union hdisj_V₂W,
        Finset.sum_congr rfl hw2_sub, Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [mul_comm]
    have hE_H' : ∑ v ∈ H' ∩ D₀, (w v - 1) = (V₂.card - M.card) + 2 * W.card + 3 * V₄.card := by
      have hH'_T : H' ⊆ T := fun v hv => by
        have hvHv := hH'_sub_Hv hv
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvHv).1, by have := (Finset.mem_filter.mp hvHv).2; omega⟩
      have hEq : H' ∩ D₀ = (V₂ \ M) ∪ W ∪ V₄ := by
        ext v; simp only [D₀, M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hvH', _, hvB⟩
          rcases Finset.mem_union.mp hvH' with h1 | h4
          · rcases Finset.mem_union.mp h1 with h2 | hW
            · exact Or.inl (Or.inl ⟨h2, fun h => h.2 hvB⟩)
            · exact Or.inl (Or.inr hW)
          · exact Or.inr h4
        · rintro ((⟨h2, hNotM⟩ | hW) | h4)
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_left W h2)
            exact ⟨hvH', hH'_T hvH', by by_contra hnb; exact hNotM ⟨hvH', hnb⟩⟩
          · have hvH' : v ∈ H' := Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R hW))⟩
          · have hvH' : v ∈ H' := Finset.mem_union_right _ h4
            exact ⟨hvH', hH'_T hvH', hK'_cov (Finset.mem_union_right _ h4)⟩
      have hd1 : Disjoint (V₂ \ M) W := hdisj_V₂W.mono_left Finset.sdiff_subset
      have hd2' : Disjoint ((V₂ \ M) ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left Finset.sdiff_subset, hdisj_WV₄⟩
      rw [hEq, Finset.sum_union hd2', Finset.sum_union hd1,
        Finset.sum_congr rfl (fun v hv => hw2_sub v (Finset.mem_sdiff.mp hv).1),
        Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
      simp [Finset.card_sdiff_of_subset hM_sub_V₂, mul_comm]
    have hτ_H' : (K' ∩ I_R₀).card ≤ (H' ∩ I_R₀).card :=
      Finset.card_le_card (Finset.inter_subset_inter_right fun v hv => by
        rcases Finset.mem_union.mp hv with h1 | h4
        · rcases Finset.mem_union.mp h1 with hR | hW
          · exact Finset.mem_union_left V₄ (Finset.mem_union_left W (hR_sub_V₂ hR))
          · exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
        · exact Finset.mem_union_right _ h4)
    have hM_le_V₂ : M.card ≤ V₂.card := Finset.card_le_card hM_sub_V₂
    have hM_split : (V₂.card - M.card) + M.card = V₂.card := Nat.sub_add_cancel hM_le_V₂
    have hch : c * h ≤ 2 * W.card := by nlinarith
    rw [hL_H', hE_H']
    nlinarith
  have hHv_eq : Hv = H' ∪ Cyc := by
    ext v; simp only [hHv_part, H', W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h2 | h3) | h4)
      · exact Or.inl (Or.inl (Or.inl h2))
      · by_cases hc : v ∈ Cyc
        · exact Or.inr hc
        · exact Or.inl (Or.inl (Or.inr ⟨h3, hc⟩))
      · exact Or.inl (Or.inr h4)
    · rintro (((h2 | ⟨h3, _⟩) | h4) | hc)
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4
      · exact Or.inl (Or.inr (hCyc_sub_V₃ hc))
  have hL_eq : L = (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, 2 * O.card := by
    have hL_Hv : L = ∑ v ∈ Hv, (w v - 1) := by
      symm
      refine Finset.sum_subset (fun v hv => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩)
        (fun v hvT hvNotHv => ?_)
      have hlt2 : ¬ 2 ≤ w v := fun h2 => hvNotHv (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvT).1, h2⟩)
      have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2; omega
    rw [hL_Hv, hHv_eq, Finset.sum_union hH'_disj_Cyc]
    congr 1; rw [← horbits_biUnion, Finset.sum_biUnion horbits_disj]
    refine Finset.sum_congr rfl fun O hO => ?_
    have hO_V₃ : O ⊆ V₃ := (by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v : O ⊆ Cyc).trans hCyc_sub_V₃
    have hterm : ∀ v ∈ O, w v - 1 = 2 := fun v hv => by
      have hwv : w v = 3 := (Finset.mem_filter.mp (hO_V₃ hv)).2
      change (X.filter (fun x => ex x = v)).card = 3 at hwv
      change (X.filter (fun x => ex x = v)).card - 1 = 2
      omega
    simp only [id_eq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hE_ge : (∑ v ∈ H' ∩ D₀, (w v - 1)) + ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1) ≤ E := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ D₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ D₀) (orbits.biUnion (fun O => O ∩ D₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.sum_biUnion hdisj_O, ← Finset.sum_union hdisj_HC]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hτ_ge : (H' ∩ I_R₀).card + ∑ O ∈ orbits, (O ∩ I_R₀).card ≤ τ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisj_HC : Disjoint (H' ∩ I_R₀) (orbits.biUnion (fun O => O ∩ I_R₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hH'_disj_Cyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.card_biUnion hdisj_O, ← Finset.card_union_of_disjoint hdisj_HC]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hσ_ge : ∑ O ∈ orbits, (O ∩ I_R₀T).card ≤ σ := by
    have hdisj_O : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ I_R₀T) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdisj_O]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  let EO := ∑ O ∈ orbits, ∑ v ∈ O ∩ D₀, (w v - 1)
  let τO := ∑ O ∈ orbits, (O ∩ I_R₀).card
  let σO := ∑ O ∈ orbits, (O ∩ I_R₀T).card
  have horbits_sum : ∑ O ∈ orbits, c * (2 * O.card) ≤ (c + 1) * EO + c * τO + σO := by
    calc ∑ O ∈ orbits, c * (2 * O.card)
        ≤ ∑ O ∈ orbits, ((c + 1) * (∑ v ∈ O ∩ D₀, (w v - 1)) + c * (O ∩ I_R₀).card + (O ∩ I_R₀T).card) :=
          Finset.sum_le_sum horbit_credit
      _ = (c + 1) * EO + c * τO + σO := by
            simp only [EO, τO, σO, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcL_le : c * L ≤ (c + 1) * E + c * τ + σ := by
    have hcL_eq : c * L = c * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, c * (2 * O.card) := by
      rw [hL_eq, mul_add]
      congr 1; exact Finset.mul_sum _ _ _
    have h1 : (c + 1) * ((∑ v ∈ H' ∩ D₀, (w v - 1)) + EO) ≤ (c + 1) * E :=
      Nat.mul_le_mul_left (c + 1) hE_ge
    have h2 : c * ((H' ∩ I_R₀).card + τO) ≤ c * τ := Nat.mul_le_mul_left c hτ_ge
    rw [mul_add] at h1 h2
    calc c * L
        = c * (∑ v ∈ H', (w v - 1)) + ∑ O ∈ orbits, c * (2 * O.card) := hcL_eq
      _ ≤ ((c + 1) * (∑ v ∈ H' ∩ D₀, (w v - 1)) + c * (H' ∩ I_R₀).card) +
          ((c + 1) * EO + c * τO + σO) := Nat.add_le_add hH'_credit horbits_sum
      _ = ((c + 1) * (∑ v ∈ H' ∩ D₀, (w v - 1)) + (c + 1) * EO) +
          (c * (H' ∩ I_R₀).card + c * τO) + σO := by ring
      _ ≤ (c + 1) * E + c * τ + σ := Nat.add_le_add (Nat.add_le_add h1 h2) hσ_ge
  obtain ⟨⟨R', _, _, _, _, _, _, _, _, _, _, _, _, hUnweak1, _⟩, u_p, _, _, hUnweak2⟩ := hPrune R₀ hR₀
  refine ⟨P, ex, hPQ, hP_le_A, hEq1, R₀, hR₀, hcL_le, ?_, ?_⟩
  · intro hcd; subst hcd
    exact le_trans (Nat.le_add_right _ u_p) hUnweak2
  · intro hd6 hc5; subst hd6; subst hc5
    exact hUnweak1

/-- **Helium B5 Theorem 2 (Flagship Breakthrough, `Coverage.Digraph` form):**
For every `d` with `5 ≤ d ≤ 8` (in fact all `2 ≤ d ≤ 8`) and every finite loopless sink-free
digraph `D` (digons allowed, out-degree `Δ⁺` unbounded) with:
- `Δ⁻(D) ≤ d`,
- `Δ⁻_asym(D) ≤ 5`, and
- no directed cycle of length `ℓ` with `2 * ℓ < d + 1` in `D.asym` on vertices of `d⁻_asym = 5`,
there exists a quasi-kernel `Q` of `D` with `2 * Q.card ≤ Fintype.card V`. -/
theorem deltaIn_le_eight_asym_le_five_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    {d : ℕ} (hd5 : 5 ≤ d) (hd8 : d ≤ 8)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ d)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hcyc : NoShortAsymCycleFive D d) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V := by
  let Dh := covToHR D
  obtain ⟨Q, hQ, hQ_min⟩ := exists_min_qk Dh
  have hΔ_hr : ∀ v : V, Dh.inDeg v ≤ d := fun v => by rw [covToHR_inDeg_eq]; exact hΔ v
  have hΔa_hr : ∀ v : V, Dh.asym.inDeg v ≤ 5 := fun v => by
    rw [← covToHR_asym_eq, covToHR_inDeg_eq]; exact hΔa v
  have hcyc_hr : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ < d + 1 →
      ∀ f : Fin ℓ → V, Function.Injective f →
        (∀ i : Fin ℓ, Dh.asym.inDeg (f i) = 5) →
        ¬ (∀ i : Fin ℓ, Dh.asym.adj (f i)
          (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩)) := by
    intro ℓ h1 h2 f hinj hdeg hadj
    exact hcyc ℓ h1 h2 f hinj
      (fun i => by have := hdeg i; rwa [← covToHR_asym_eq, covToHR_inDeg_eq] at this) hadj
  obtain ⟨P, ex, _, _, hEq1, R₀, _, hdL_le, hdL_dy, _⟩ :=
    asym_five_credit_bound Dh (by omega) (by omega) hd8 hsf hΔ_hr hΔa_hr hQ hQ_min hcyc_hr
  have hLy := Nat.le_of_mul_le_mul_left (hdL_le.trans (hdL_dy rfl)) (by omega : 0 < d)
  exact ⟨Q, (covToHR_isQuasiKernel_iff D Q).mp hQ, by omega⟩

/-- **Explicit Corollary (`d = 6`):** Every finite loopless sink-free digraph with `Δ⁻ ≤ 6`,
`Δ⁻_asym ≤ 5`, and no pure asymmetric `C₃` on `d⁻_asym = 5` vertices has a quasi-kernel of size
at most `⌊n / 2⌋`. -/
theorem deltaIn_le_six_asym_le_five_noAsymC3_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hC3 : NoAsymC3Five D) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V :=
  deltaIn_le_eight_asym_le_five_q2_le_half D (by omega) (by omega) hsf hΔ hΔa
    (noShortAsymCycleFive_of_noC3 D (by omega) hC3)

/-- **Explicit Corollary (`d = 7`):** Every finite loopless sink-free digraph with `Δ⁻ ≤ 7`,
`Δ⁻_asym ≤ 5`, and no pure asymmetric `C₃` on `d⁻_asym = 5` vertices has a quasi-kernel of size
at most `⌊n / 2⌋`. -/
theorem deltaIn_le_seven_asym_le_five_noAsymC3_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 7)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hC3 : NoAsymC3Five D) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V :=
  deltaIn_le_eight_asym_le_five_q2_le_half D (by omega) (by omega) hsf hΔ hΔa
    (noShortAsymCycleFive_of_noC3 D (by omega) hC3)

/-- **Explicit Corollary (`d = 8`):** Every finite loopless sink-free digraph with `Δ⁻ ≤ 8`,
`Δ⁻_asym ≤ 5`, and no pure asymmetric `C₃` or `C₄` on `d⁻_asym = 5` vertices has a quasi-kernel
of size at most `⌊n / 2⌋`. -/
theorem deltaIn_le_eight_asym_le_five_noAsymC3C4_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree)
    (hΔ : ∀ v : V, (D.inN {v}).card ≤ 8)
    (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5)
    (hC3 : NoAsymC3Five D) (hC4 : NoAsymC4Five D) :
    ∃ Q : Finset V, D.IsQuasiKernel Q ∧ 2 * Q.card ≤ Fintype.card V :=
  deltaIn_le_eight_asym_le_five_q2_le_half D (by omega) (by omega) hsf hΔ hΔa
    (noShortAsymCycleFive_eight_of_noC3C4 D hC3 hC4)

/-- **Helium B5 Corollary 2.1 (first half):** For any finite loopless sink-free `D` with
`Δ⁻(D) ≤ 6` and `Δ⁻_asym(D) ≤ 5` (with NO cycle restriction), any minimum-QK counterexample
`Fintype.card V < 2 * Q.card` satisfies `5 ≤ A.card - P.card` (i.e. `δ ≥ 5`). -/
theorem deltaIn_le_six_asym_le_five_delta_ge_five (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 5)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hce : Fintype.card V < 2 * Q.card) :
    ∃ P : Finset V, P ⊆ Q ∧ P.card ≤ (D.inNbrsSet Q).card ∧
      5 ≤ (D.inNbrsSet Q).card - P.card := by
  have hno2 : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * ℓ < 5 + 1 →
      ∀ f : Fin ℓ → V, Function.Injective f →
        (∀ i : Fin ℓ, D.asym.inDeg (f i) = 5) →
        ¬ (∀ i : Fin ℓ, D.asym.adj (f i)
          (f ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩)) := by
    intro ℓ h1 h2 f _ _ hcyc
    have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hcases with rfl | rfl
    · exact D.asym.loopless _ (by simpa using hcyc ⟨0, by omega⟩)
    · have h01 : D.asym.adj (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by simpa using hcyc ⟨0, by omega⟩
      have h10 : D.asym.adj (f ⟨1, by omega⟩) (f ⟨0, by omega⟩) := by simpa using hcyc ⟨1, by omega⟩
      exact h01.2 h10.1
  obtain ⟨P, _, hPQ, hP_le_A, hEq1, R₀, _, h5L_le, _, hUnweak⟩ :=
    asym_five_credit_bound D (d := 6) (c := 5) (by omega) (by omega) (by omega)
      hsf hΔ hΔa hQ hQ_min hno2
  have h5_bound := h5L_le.trans (hUnweak rfl rfl)
  exact ⟨P, hPQ, hP_le_A, by omega⟩

end AsymmetricIndegreeEightTheorem

/-! ## Block 3: Helium B5 Uniform Half-Credit at `Δ⁻ ≤ 2` (sinks and digons allowed) -/

section UniformHalfCredit

variable {V : Type*} [Fintype V]

/-- **Helium B5 Uniform Half-Credit Theorem (`Δ⁻(G) ≤ 2`, sinks and digons allowed):**
Every finite loopless digraph `G` with `Δ⁻(G) ≤ 2` has a quasi-kernel `R₀` satisfying
`|V(G)| ≤ |R₀| + 2 * |I_G(R₀)|`. -/
theorem deltaIn_le_two_halfCredit [DecidableEq V] (G : Coverage.Digraph V)
    (hΔ : ∀ v : V, (G.inN {v}).card ≤ 2) :
    ∃ R₀ : Finset V, G.IsQuasiKernel R₀ ∧
      Fintype.card V ≤ R₀.card + 2 * (G.inN R₀).card := by
  let H := covToHR G
  have hΔ_hr : ∀ v ∈ (Finset.univ : Finset V), H.inDegOn Finset.univ v ≤ 2 := fun v _ => by
    change H.inDeg v ≤ 2; rw [covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨R, B, _, _, _, hRB_univ, hR_acyc, hB_acyc, hR_max⟩ :=
    subset_inDeg_le_two_asym_two_color H Finset.univ hΔ_hr
  obtain ⟨R₀, hR₀_on, hR_cov⟩ :=
    target_lemma_on_asym_acyclic H Finset.univ R (Finset.subset_univ R) hR_acyc
  let M : Finset V := Finset.univ \ H.closedIn R₀
  have hM_sub_B : M ⊆ B := fun v hv => by
    have hvNotCl : v ∉ H.closedIn R₀ := (Finset.mem_sdiff.mp hv).2
    have hvRB : v ∈ R ∪ B := by
      have h := Finset.mem_univ v
      rw [← hRB_univ] at h
      simpa using h
    rcases Finset.mem_union.mp hvRB with hvR | hvB
    · exact False.elim (hvNotCl (by simpa [HoleRotation.Digraph.closedIn] using hR_cov hvR))
    · exact hvB
  have hU_acyc : H.asym.IsAcyclic ((R ∩ R₀) ∪ M) := by
    have hU := isAcyclic_union_of_no_back_arcs H.asym
      (HoleRotation.Digraph.isAcyclic_of_isIndep (D := H.asym) (S := R ∩ R₀) (fun a ha b hb hadj =>
        hR₀_on.2.1 a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hadj.1))
      (hB_acyc.mono hM_sub_B)
      (fun b hb a ha hadj =>
        (Finset.mem_sdiff.mp hb).2 (H.mem_closedIn.mpr (Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩)))
    exact hU.mono (fun v hv => by simpa using hv)
  have hU_disj : Disjoint (R ∩ R₀) M := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (H.mem_closedIn.mpr (Or.inl (Finset.mem_inter.mp h1).2))
  have hU_le : (R ∩ R₀).card + M.card ≤ R.card := by
    rw [← Finset.card_union_of_disjoint hU_disj]
    exact hR_max ((R ∩ R₀) ∪ M) (Finset.subset_univ _) hU_acyc
  have hR_split : R.card = (R ∩ R₀).card + (R ∩ H.inNbrsSet R₀).card := by
    have hEq : R = (R ∩ R₀) ∪ (R ∩ H.inNbrsSet R₀) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsSet,
        HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hvR
        rcases (H.mem_closedInOn.mp (hR_cov hvR)).2 with h1 | h2
        · exact Or.inl ⟨hvR, h1⟩
        · exact Or.inr ⟨hvR, h2⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (R ∩ R₀) (R ∩ H.inNbrsSet R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
      exact hR₀_on.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
    conv_lhs => rw [hEq]
    exact Finset.card_union_of_disjoint hdisj
  have hM_le_I : M.card ≤ (H.inNbrsSet R₀).card := by
    have h1 : (R ∩ H.inNbrsSet R₀).card ≤ (H.inNbrsSet R₀).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hcl_card : (H.closedIn R₀).card = R₀.card + (H.inNbrsSet R₀).card := by
    have hEq : H.closedIn R₀ = R₀ ∪ H.inNbrsSet R₀ := by
      ext u; simp [HoleRotation.Digraph.closedIn, HoleRotation.Digraph.closedInOn,
        HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet]
    have hdisj : Disjoint R₀ (H.inNbrsSet R₀) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      rcases (Finset.mem_filter.mp hu2).2 with ⟨r, hr, hur⟩
      exact hR₀_on.2.1 u hu1 r hr hur
    rw [hEq, Finset.card_union_of_disjoint hdisj]
  have hV_split : Fintype.card V = (H.closedIn R₀).card + M.card := by
    have h1 : M.card = Fintype.card V - (H.closedIn R₀).card := by
      dsimp only [M]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h2 : (H.closedIn R₀).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have hR₀_qk : G.IsQuasiKernel R₀ :=
    (covToHR_isQuasiKernel_iff G R₀).mp ⟨Finset.subset_univ _, hR₀_on.2.1, hR₀_on.2.2⟩
  refine ⟨R₀, hR₀_qk, ?_⟩
  have hI_eq : (H.inNbrsSet R₀).card = (G.inN R₀).card := congrArg Finset.card (covToHR_inNbrsSet_eq G R₀)
  omega

end UniformHalfCredit

/-! ## Block 4: Helium B4 Exact Fractional Coverage & Weighted Tournament Theorems -/

section FractionalCoverageAndTournaments

universe u

/-- **Helium B4 Theorem 1(1) — Strong Reduction for `γ_cov`:**
For every `d : ℕ` and `c ≤ 1`, `γ_cov(H) ≥ c` holds for all nonempty finite loopless digraphs `H`
with `Δ⁻(H) ≤ d` (sinks and digons allowed) if and only if it holds for all strongly connected ones. -/
theorem strong_reduction_gammaCov (d : ℕ) {c : ℝ} (hc : c ≤ 1) :
    (∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W] (H : Coverage.Digraph W),
      (∀ v : W, (H.inN {v}).card ≤ d) → c ≤ H.gammaCov) ↔
    (∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W] (H : Coverage.Digraph W),
      H.IsStronglyConnected → (∀ v : W, (H.inN {v}).card ≤ d) → c ≤ H.gammaCov) := by
  constructor
  · intro hall W _ _ _ H _ hΔ
    exact hall W H hΔ
  · intro hstrong
    have haux : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W]
        (H : Coverage.Digraph W), Fintype.card W = n →
        (∀ v : W, (H.inN {v}).card ≤ d) → c ≤ H.gammaCov := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro W _ _ _ H hcard hΔ
        by_cases hsc : H.IsStronglyConnected
        · exact hstrong W H hsc hΔ
        · obtain ⟨C, hC_out, hC_ne, hC_lt⟩ := H.exists_proper_nonempty_outClosed_of_not_strong hsc
          have hsub_inDeg : ∀ (X : Finset W) (v : {x : W // x ∈ X}),
              ((H.induce X).inN {v}).card ≤ d := by
            intro X v
            have hsub : ((H.induce X).inN {v}).image Subtype.val ⊆ H.inN {v.1} := fun u hu => by
              rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
              rcases (Coverage.Digraph.mem_inN _).mp hx with ⟨y, hy, hadj⟩
              rw [Finset.mem_singleton.mp hy] at hadj
              exact (Coverage.Digraph.mem_inN _).mpr ⟨v.1, Finset.mem_singleton_self _, hadj⟩
            calc ((H.induce X).inN {v}).card
                = (((H.induce X).inN {v}).image Subtype.val).card :=
                  (Finset.card_image_of_injective _ Subtype.val_injective).symm
              _ ≤ (H.inN {v.1}).card := Finset.card_le_card hsub
              _ ≤ d := hΔ v.1
          have hC_cov : (H.induce C).HasCovGe c := by
            have : Nonempty {x : W // x ∈ C} := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
            have hcardC : Fintype.card {x : W // x ∈ C} = C.card := Fintype.card_coe C
            exact ((H.induce C).hasCovGe_iff_le_gammaCov c).mpr
              (ih C.card (hcard ▸ hC_lt) {x : W // x ∈ C} (H.induce C) hcardC (hsub_inDeg C))
          have hR_cov : ∀ X : Finset W, X ⊆ Finset.univ \ C → (H.induce X).HasCovGe c := by
            intro X hX
            by_cases hXne : X.Nonempty
            · have : Nonempty {x : W // x ∈ X} := ⟨⟨hXne.choose, hXne.choose_spec⟩⟩
              have hcardX : Fintype.card {x : W // x ∈ X} = X.card := Fintype.card_coe X
              have hX_lt : X.card < n := by
                have hle : X.card ≤ (Finset.univ \ C).card := Finset.card_le_card hX
                have hsd : (Finset.univ \ C).card = Fintype.card W - C.card := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
                have hpos : 0 < C.card := hC_ne.card_pos
                omega
              exact ((H.induce X).hasCovGe_iff_le_gammaCov c).mpr
                (ih X.card hX_lt {x : W // x ∈ X} (H.induce X) hcardX (hsub_inDeg X))
            · intro f hf
              rw [Finset.not_nonempty_iff_eq_empty] at hXne
              refine ⟨∅, ⟨(H.induce X).isIndep_empty, ?_⟩, ?_⟩
              · ext x; exact False.elim (by rw [hXne] at x; exact Finset.notMem_empty x.1 x.2)
              · have h0 : ∑ x : {x : W // x ∈ X}, f x = 0 :=
                  Finset.sum_eq_zero fun x _ => False.elim (by rw [hXne] at x; exact Finset.notMem_empty x.1 x.2)
                rw [h0, mul_zero]; exact Finset.sum_nonneg fun _ _ => hf _
          exact (H.hasCovGe_iff_le_gammaCov c).mp (H.outClosed_condensation_cov hC_out hc hC_cov hR_cov)
    intro W _ _ _ H hΔ
    exact haux (Fintype.card W) W H rfl hΔ

/-- Private-source extension `PS(H)` on `V ⊕ V`: `inl` copies `H`, each `inr v` is a source
with unique out-neighbor `inl v`. -/
def privateSourceDigraph {V : Type*} (H : Coverage.Digraph V) : Coverage.Digraph (V ⊕ V) where
  adj
    | Sum.inl u, Sum.inl v => H.adj u v
    | Sum.inr u, Sum.inl v => u = v
    | _, Sum.inr _ => False
  loopless
    | Sum.inl u => H.loopless u
    | Sum.inr _ => id

lemma privateSourceDigraph_sinkFree {V : Type*} [Fintype V] [DecidableEq V]
    (H : Coverage.Digraph V) (hsf : H.SinkFree) : (privateSourceDigraph H).SinkFree := by
  rintro (u | u)
  · obtain ⟨v, huv⟩ := hsf u
    exact ⟨Sum.inl v, huv⟩
  · exact ⟨Sum.inl u, rfl⟩

lemma privateSourceDigraph_inDeg_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : Coverage.Digraph V) {d : ℕ} (hΔ : ∀ v : V, (H.inN {v}).card ≤ d) :
    ∀ x : V ⊕ V, ((privateSourceDigraph H).inN {x}).card ≤ d + 1 := by
  rintro (v | v)
  · have hsub : (privateSourceDigraph H).inN {Sum.inl v} ⊆
        insert (Sum.inr v) ((H.inN {v}).image Sum.inl) := by
      rintro (u | u) hu
      · rcases (Coverage.Digraph.mem_inN _).mp hu with ⟨y, hy, hadj⟩
        rw [Finset.mem_singleton.mp hy] at hadj
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨u, (Coverage.Digraph.mem_inN _).mpr ⟨v, Finset.mem_singleton_self v, hadj⟩, rfl⟩)
      · rcases (Coverage.Digraph.mem_inN _).mp hu with ⟨y, hy, hadj⟩
        rw [Finset.mem_singleton.mp hy] at hadj
        subst hadj
        exact Finset.mem_insert_self _ _
    calc ((privateSourceDigraph H).inN {Sum.inl v}).card
        ≤ (insert (Sum.inr v) ((H.inN {v}).image Sum.inl)).card := Finset.card_le_card hsub
      _ ≤ ((H.inN {v}).image Sum.inl).card + 1 := Finset.card_insert_le _ _
      _ ≤ (H.inN {v}).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ d + 1 := Nat.add_le_add_right (hΔ v) 1
  · have hemp : (privateSourceDigraph H).inN {Sum.inr v} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro (u | u) hu
      · rcases (Coverage.Digraph.mem_inN _).mp hu with ⟨y, hy, hadj⟩
        rw [Finset.mem_singleton.mp hy] at hadj; exact hadj
      · rcases (Coverage.Digraph.mem_inN _).mp hu with ⟨y, hy, hadj⟩
        rw [Finset.mem_singleton.mp hy] at hadj; exact hadj
    rw [hemp, Finset.card_empty]; omega

/-- Restriction of a QK of `PS(H)` to `H`, and mandatory source inclusion outside `B_H(Q_H)`. -/
private lemma privateSource_qk_props {V : Type*} [Fintype V] [DecidableEq V]
    (H : Coverage.Digraph V) {Q : Finset (V ⊕ V)} (hQ : (privateSourceDigraph H).IsQuasiKernel Q) :
    let Q_H : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ Q)
    H.IsQuasiKernel Q_H ∧
    ∀ v : V, v ∉ H.closedIn Q_H → Sum.inr v ∈ Q := by
  intro Q_H
  have hQ_H_ind : H.IsIndep Q_H := fun u hu v hv hadj =>
    hQ.1 (Sum.inl u) (Finset.mem_filter.mp hu).2 (Sum.inl v) (Finset.mem_filter.mp hv).2 hadj
  have hinl_cl : ∀ v : V, Sum.inl v ∈ (privateSourceDigraph H).closedIn Q → v ∈ H.closedIn Q_H := by
    intro v hv
    rcases (Coverage.Digraph.mem_closedIn _).mp hv with hvQ | ⟨y, hyQ, hvy⟩
    · exact (Coverage.Digraph.mem_closedIn _).mpr
        (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvQ⟩))
    · cases y with
      | inl w =>
        exact (Coverage.Digraph.mem_closedIn _).mpr
          (Or.inr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hyQ⟩, hvy⟩)
      | inr w => exact False.elim hvy
  have hQ_H_abs : H.closedIn (H.closedIn Q_H) = Finset.univ := by
    ext v
    refine ⟨fun _ => Finset.mem_univ v, fun _ => ?_⟩
    have hv2 : Sum.inl v ∈ (privateSourceDigraph H).closedIn ((privateSourceDigraph H).closedIn Q) := by
      rw [hQ.2]; exact Finset.mem_univ _
    rcases (Coverage.Digraph.mem_closedIn _).mp hv2 with hv1 | ⟨y, hy1, hvy⟩
    · exact H.subset_closedIn _ (hinl_cl v hv1)
    · cases y with
      | inl w => exact (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨w, hinl_cl w hy1, hvy⟩)
      | inr w => exact False.elim hvy
  refine ⟨⟨hQ_H_ind, hQ_H_abs⟩, fun v hvNot => ?_⟩
  have hv2 : Sum.inr v ∈ (privateSourceDigraph H).closedIn ((privateSourceDigraph H).closedIn Q) := by
    rw [hQ.2]; exact Finset.mem_univ _
  rcases (Coverage.Digraph.mem_closedIn _).mp hv2 with hv1 | ⟨y, hy1, hvy⟩
  · rcases (Coverage.Digraph.mem_closedIn _).mp hv1 with hvQ | ⟨y, hyQ, hvy⟩
    · exact hvQ
    · cases y with
      | inl w =>
        have hvw : v = w := hvy
        subst hvw
        exact False.elim (hvNot ((Coverage.Digraph.mem_closedIn _).mpr
          (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hyQ⟩))))
      | inr w => exact False.elim hvy
  · cases y with
    | inl w =>
      have hvw : v = w := hvy
      subst hvw
      exact False.elim (hvNot (hinl_cl v hy1))
    | inr w => exact False.elim hvy

/-- **Helium B4 Theorem 1(2) — Private-Source Necessity (`v_QK(PS(H)) ≥ 1 - γ_cov(H)`):**
For every nonempty finite loopless digraph `H` with `Δ⁻(H) ≤ d`, its private-source extension
`PS(H) = privateSourceDigraph H` has `Δ⁻(PS(H)) ≤ d + 1` (and is sink-free whenever `H` is),
achieves the exact weighted identity
`min_{Q ∈ QK(PS(H))} f_ext(Q) = f(V) - max_{Q_H ∈ QK(H)} f(B_H(Q_H))`,
and satisfies `1 - H.gammaCov ≤ DPCG.vQK (covToDPCG (PS H)) 2`. -/
theorem privateSource_necessity_vQK_gammaCov {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Coverage.Digraph V) {d : ℕ} (hΔ : ∀ v : V, (H.inN {v}).card ≤ d)
    [Fintype (DPCG.QKSet (covToDPCG (privateSourceDigraph H)) 2)]
    [Nonempty (DPCG.QKSet (covToDPCG (privateSourceDigraph H)) 2)] :
    let PS := privateSourceDigraph H
    (∀ x : V ⊕ V, (PS.inN {x}).card ≤ d + 1) ∧
    (∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      let f_ext : V ⊕ V → ℝ := Sum.elim (fun _ => 0) f
      ∃ Q_H : Finset V, H.IsQuasiKernel Q_H ∧
        (∀ Q : Finset (V ⊕ V), PS.IsQuasiKernel Q →
          (∑ v : V, f v) - (∑ v ∈ H.closedIn Q_H, f v) ≤ ∑ x ∈ Q, f_ext x) ∧
        (∃ Q : Finset (V ⊕ V), PS.IsQuasiKernel Q ∧
          ∑ x ∈ Q, f_ext x = (∑ v : V, f v) - ∑ v ∈ H.closedIn Q_H, f v)) ∧
    1 - H.gammaCov ≤ DPCG.vQK (covToDPCG PS) 2 := by
  intro PS
  have hPS_Δ := privateSourceDigraph_inDeg_le H hΔ
  have hExact : ∀ f : V → ℝ, (∀ v : V, 0 ≤ f v) →
      let f_ext : V ⊕ V → ℝ := Sum.elim (fun _ => 0) f
      ∃ Q_H : Finset V, H.IsQuasiKernel Q_H ∧
        (∀ Q : Finset (V ⊕ V), PS.IsQuasiKernel Q →
          (∑ v : V, f v) - (∑ v ∈ H.closedIn Q_H, f v) ≤ ∑ x ∈ Q, f_ext x) ∧
        (∃ Q : Finset (V ⊕ V), PS.IsQuasiKernel Q ∧
          ∑ x ∈ Q, f_ext x = (∑ v : V, f v) - ∑ v ∈ H.closedIn Q_H, f v) := by
    intro f hf f_ext
    let qks : Finset (Finset V) := Finset.univ.filter H.IsQuasiKernel
    obtain ⟨Q₀, hQ₀⟩ := H.chvatal_lovasz_exists_qk
    obtain ⟨Q_H, hQH_mem, hQH_max⟩ :=
      qks.exists_max_image (fun R => ∑ v ∈ H.closedIn R, f v)
        ⟨Q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ Q₀, hQ₀⟩⟩
    have hQH : H.IsQuasiKernel Q_H := (Finset.mem_filter.mp hQH_mem).2
    refine ⟨Q_H, hQH, ?_, ?_⟩
    · intro Q hQ
      obtain ⟨hR, hsrc⟩ := privateSource_qk_props H hQ
      let R : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ Q)
      have hle_max : ∑ v ∈ H.closedIn R, f v ≤ ∑ v ∈ H.closedIn Q_H, f v :=
        hQH_max R (Finset.mem_filter.mpr ⟨Finset.mem_univ R, hR⟩)
      have hsub : (Finset.univ \ H.closedIn R).image Sum.inr ⊆ Q := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        exact hsrc v (Finset.mem_sdiff.mp hv).2
      have hsum_ge : ∑ v ∈ Finset.univ \ H.closedIn R, f v ≤ ∑ x ∈ Q, f_ext x := by
        have h1 : ∑ x ∈ (Finset.univ \ H.closedIn R).image Sum.inr, f_ext x =
            ∑ v ∈ Finset.univ \ H.closedIn R, f v := by
          rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
          rfl
        rw [← h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by
          cases x with | inl _ => exact le_rfl | inr v => exact hf v
      have hsplit : ∑ v ∈ Finset.univ \ H.closedIn R, f v + ∑ v ∈ H.closedIn R, f v = ∑ v : V, f v :=
        Finset.sum_sdiff (Finset.subset_univ _)
      linarith
    · let Q : Finset (V ⊕ V) :=
        Q_H.image Sum.inl ∪ (Finset.univ \ H.closedIn Q_H).image Sum.inr
      have hQ_ind : PS.IsIndep Q := by
        intro x hx y hy hadj
        rcases Finset.mem_union.mp hx with hx1 | hx2 <;> rcases Finset.mem_union.mp hy with hy1 | hy2
        · rcases Finset.mem_image.mp hx1 with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hy1 with ⟨v, hv, rfl⟩
          exact hQH.1 u hu v hv hadj
        · rcases Finset.mem_image.mp hy2 with ⟨v, _, rfl⟩
          dsimp only [PS, privateSourceDigraph] at hadj
          cases x <;> exact hadj
        · rcases Finset.mem_image.mp hx2 with ⟨u, hu, rfl⟩
          rcases Finset.mem_image.mp hy1 with ⟨v, hv, rfl⟩
          have huv : u = v := hadj; subst huv
          exact (Finset.mem_sdiff.mp hu).2 ((Coverage.Digraph.mem_closedIn _).mpr (Or.inl hv))
        · rcases Finset.mem_image.mp hy2 with ⟨v, _, rfl⟩
          dsimp only [PS, privateSourceDigraph] at hadj
          cases x <;> exact hadj
      have hQ_abs : PS.closedIn (PS.closedIn Q) = Finset.univ := by
        ext x
        refine ⟨fun _ => Finset.mem_univ x, fun _ => ?_⟩
        cases x with
        | inl v =>
          have hv2 : v ∈ H.closedIn (H.closedIn Q_H) := by rw [hQH.2]; exact Finset.mem_univ v
          rcases (Coverage.Digraph.mem_closedIn _).mp hv2 with hv1 | ⟨w, hw1, hvw⟩
          · rcases (Coverage.Digraph.mem_closedIn _).mp hv1 with hvQ | ⟨w, hwQ, hvw⟩
            · exact PS.subset_closedIn _ (PS.subset_closedIn _
                (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvQ)))
            · exact PS.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr
                (Or.inr ⟨Sum.inl w, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hwQ), hvw⟩))
          · have hw1' : Sum.inl w ∈ PS.closedIn Q := by
              rcases (Coverage.Digraph.mem_closedIn _).mp hw1 with hwQ | ⟨z, hzQ, hwz⟩
              · exact PS.subset_closedIn _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hwQ))
              · exact (Coverage.Digraph.mem_closedIn _).mpr
                  (Or.inr ⟨Sum.inl z, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hzQ), hwz⟩)
            exact (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨Sum.inl w, hw1', hvw⟩)
        | inr v =>
          by_cases hvB : v ∈ H.closedIn Q_H
          · have hv1' : Sum.inl v ∈ PS.closedIn Q := by
              rcases (Coverage.Digraph.mem_closedIn _).mp hvB with hvQ | ⟨w, hwQ, hvw⟩
              · exact PS.subset_closedIn _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hvQ))
              · exact (Coverage.Digraph.mem_closedIn _).mpr
                  (Or.inr ⟨Sum.inl w, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hwQ), hvw⟩)
            exact (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨Sum.inl v, hv1', rfl⟩)
          · exact PS.subset_closedIn _ (PS.subset_closedIn _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩))))
      refine ⟨Q, ⟨hQ_ind, hQ_abs⟩, ?_⟩
      have hdisj : Disjoint (Q_H.image Sum.inl) ((Finset.univ \ H.closedIn Q_H).image Sum.inr) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩; cases h
      rw [Finset.sum_union hdisj]
      have hsumL : ∑ x ∈ Q_H.image Sum.inl, f_ext x = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]; simp [f_ext]
      have hsumR : ∑ x ∈ (Finset.univ \ H.closedIn Q_H).image Sum.inr, f_ext x =
          ∑ v ∈ Finset.univ \ H.closedIn Q_H, f v := by
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]; rfl
      have hsplit : ∑ v ∈ Finset.univ \ H.closedIn Q_H, f v + ∑ v ∈ H.closedIn Q_H, f v = ∑ v : V, f v :=
        Finset.sum_sdiff (Finset.subset_univ _)
      rw [hsumL, hsumR]; linarith
  refine ⟨hPS_Δ, hExact, ?_⟩
  have hCov : H.HasCovGe (1 - DPCG.vQK (covToDPCG PS) 2) := by
    intro f hf
    obtain ⟨Q_H, hQH, hmin, _⟩ := hExact f hf
    refine ⟨Q_H, hQH, ?_⟩
    have hsum_nonneg : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
    · rw [← hzero, mul_zero]; exact Finset.sum_nonneg fun v _ => hf v
    · let S : ℝ := ∑ v : V, f v
      let g : V → ℝ := fun v => f v / S
      have hle_vQK : 1 - (∑ v ∈ H.closedIn Q_H, f v) / S ≤ DPCG.vQK (covToDPCG PS) 2 := by
        unfold DPCG.vQK DPCG.vDual
        refine le_csInf ⟨_, ⟨DPCG.Simplex.uniform, rfl⟩⟩ ?_
        rintro _ ⟨y, rfl⟩
        let f_ext : V ⊕ V → ℝ := Sum.elim (fun _ => 0) f
        have hLHS : 1 - (∑ v ∈ H.closedIn Q_H, f v) / S ≤
            ∑ Q : DPCG.QKSet (covToDPCG PS) 2, y Q * (∑ x ∈ Q.1, Sum.elim (fun _ => (0 : ℝ)) g x) := by
          have hterm : ∀ Q : DPCG.QKSet (covToDPCG PS) 2,
              1 - (∑ v ∈ H.closedIn Q_H, f v) / S ≤ ∑ x ∈ Q.1, Sum.elim (fun _ => (0 : ℝ)) g x := by
            intro Q
            have hQ_cov : PS.IsQuasiKernel Q.1 := (dpcgToCov_isQuasiKernel_iff (covToDPCG PS) Q.1).mpr Q.2
            have h1 := hmin Q.1 hQ_cov
            have h2 : ∑ x ∈ Q.1, Sum.elim (fun _ => (0 : ℝ)) g x = (∑ x ∈ Q.1, f_ext x) / S := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun x _ => ?_
              cases x with
              | inl _ => simp [f_ext]
              | inr v => simp [f_ext, g]
            have hfrac : 1 - (∑ v ∈ H.closedIn Q_H, f v) / S = (S - ∑ v ∈ H.closedIn Q_H, f v) / S := by
              rw [sub_div, div_self (ne_of_gt hpos)]
            rw [h2, hfrac]
            exact div_le_div_of_nonneg_right h1 (le_of_lt hpos)
          calc 1 - (∑ v ∈ H.closedIn Q_H, f v) / S
              = ∑ Q : DPCG.QKSet (covToDPCG PS) 2, y Q * (1 - (∑ v ∈ H.closedIn Q_H, f v) / S) := by
                rw [← Finset.sum_mul, y.sum_eq_one, one_mul]
            _ ≤ ∑ Q : DPCG.QKSet (covToDPCG PS) 2, y Q * (∑ x ∈ Q.1, Sum.elim (fun _ => (0 : ℝ)) g x) :=
                Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (hterm Q) (y.nonneg Q)
        have hRHS : ∑ Q : DPCG.QKSet (covToDPCG PS) 2, y Q * (∑ x ∈ Q.1, Sum.elim (fun _ => (0 : ℝ)) g x) ≤
            DPCG.colMax (DPCG.qkMemMatrix (covToDPCG PS) 2) y := by
          have hswap : ∑ Q : DPCG.QKSet (covToDPCG PS) 2, y Q * (∑ x ∈ Q.1, Sum.elim (fun _ => (0 : ℝ)) g x) =
              ∑ x : V ⊕ V, Sum.elim (fun _ => (0 : ℝ)) g x *
                DPCG.matTVec (DPCG.qkMemMatrix (covToDPCG PS) 2) y x := by
            simp_rw [Finset.mul_sum]
            have hinner : ∀ Q : DPCG.QKSet (covToDPCG PS) 2,
                ∑ x ∈ Q.1, y Q * Sum.elim (fun _ => (0 : ℝ)) g x =
                  ∑ x : V ⊕ V, (if x ∈ Q.1 then y Q * Sum.elim (fun _ => (0 : ℝ)) g x else 0) := by
              intro Q; simp [Finset.sum_ite_mem]
            rw [Finset.sum_congr rfl (fun Q _ => hinner Q), Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            unfold DPCG.matTVec DPCG.qkMemMatrix
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Q _ => ?_
            split_ifs <;> ring
          have hsum_g : ∑ x : V ⊕ V, Sum.elim (fun _ => (0 : ℝ)) g x = 1 := by
            rw [Fintype.sum_sum_type]
            have hL : ∑ _v : V, (0 : ℝ) = 0 := by simp
            have hR : ∑ v : V, g v = 1 := by
              dsimp only [g]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hpos)
            change (∑ _v : V, (0 : ℝ)) + (∑ v : V, g v) = 1
            rw [hL, hR, zero_add]
          have hg_nn : ∀ x : V ⊕ V, 0 ≤ Sum.elim (fun _ => (0 : ℝ)) g x := by
            rintro (v | v)
            · exact le_rfl
            · exact div_nonneg (hf v) (le_of_lt hpos)
          rw [hswap]
          calc ∑ x : V ⊕ V, Sum.elim (fun _ => (0 : ℝ)) g x *
                DPCG.matTVec (DPCG.qkMemMatrix (covToDPCG PS) 2) y x
              ≤ ∑ x : V ⊕ V, Sum.elim (fun _ => (0 : ℝ)) g x *
                DPCG.colMax (DPCG.qkMemMatrix (covToDPCG PS) 2) y :=
                Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (DPCG.le_colMax _ y x) (hg_nn x)
            _ = DPCG.colMax (DPCG.qkMemMatrix (covToDPCG PS) 2) y := by
                rw [← Finset.sum_mul, hsum_g, one_mul]
        exact hLHS.trans hRHS
      have hmul := mul_le_mul_of_nonneg_right hle_vQK (le_of_lt hpos)
      have hsimp : (1 - (∑ v ∈ H.closedIn Q_H, f v) / S) * S = S - ∑ v ∈ H.closedIn Q_H, f v := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
      rw [hsimp] at hmul
      linarith
  have hle_γ : 1 - DPCG.vQK (covToDPCG PS) 2 ≤ H.gammaCov := (H.hasCovGe_iff_le_gammaCov _).mp hCov
  linarith

/-- **Helium B4 Theorem 1(2) Corollary (Necessity with sinks allowed):**
If every nonempty sink-free loopless digraph with `Δ⁻ ≤ d + 1` satisfies `v_QK(D) ≤ 1 - c`
(with `0 ≤ c ≤ 1`), then EVERY nonempty loopless digraph `H` with `Δ⁻(H) ≤ d` (sinks and digons
allowed) satisfies `c ≤ H.gammaCov`! -/
theorem privateSource_sinkFree_implies_gammaCov (d : ℕ) {c : ℝ} (hc : c ≤ 1)
    (hv : ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W] (D : Coverage.Digraph W),
      D.SinkFree → (∀ x : W, (D.inN {x}).card ≤ d + 1) →
      ∀ f : W → ℝ, (∀ x : W, 0 ≤ f x) →
        ∃ Q : Finset W, D.IsQuasiKernel Q ∧ ∑ x ∈ Q, f x ≤ (1 - c) * ∑ x : W, f x) :
    ∀ (W : Type u) [Fintype W] [DecidableEq W] [Nonempty W] (H : Coverage.Digraph W),
      (∀ v : W, (H.inN {v}).card ≤ d) → c ≤ H.gammaCov := by
  rw [strong_reduction_gammaCov d hc]
  intro W _ _ _ H hsc hΔ
  by_cases h1 : Fintype.card W = 1
  · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp h1.le
    refine (H.hasCovGe_iff_le_gammaCov c).mp fun f hf => ?_
    obtain ⟨v₀⟩ := ‹Nonempty W›
    have hcl : H.closedIn {v₀} = Finset.univ := by
      ext v; simp [Subsingleton.elim v v₀]
    refine ⟨{v₀}, ⟨H.isIndep_singleton v₀, by rw [hcl]; ext v; simp [Subsingleton.elim v v₀]⟩, ?_⟩
    rw [hcl]
    have hsum : 0 ≤ ∑ v : W, f v := Finset.sum_nonneg fun v _ => hf v
    nlinarith
  · have hsf : H.SinkFree := by
      intro u
      have hcard_ge2 : 2 ≤ Fintype.card W := by have := Fintype.card_pos (α := W); omega
      obtain ⟨v, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) u
      have hreach : Relation.ReflTransGen H.adj u v := hsc u v
      cases hreach using Relation.ReflTransGen.head_induction_on with
      | refl => exact False.elim (huv rfl)
      | head hadj _ => exact ⟨_, hadj⟩
    refine (H.hasCovGe_iff_le_gammaCov c).mp fun f hf => ?_
    let PS := privateSourceDigraph H
    let f_ext : W ⊕ W → ℝ := Sum.elim (fun _ => 0) f
    have hf_ext_nn : ∀ x : W ⊕ W, 0 ≤ f_ext x := fun x => by
      cases x with | inl _ => exact le_rfl | inr v => exact hf v
    obtain ⟨Q, hQ, hQ_le⟩ := hv (W ⊕ W) PS (privateSourceDigraph_sinkFree H hsf)
      (privateSourceDigraph_inDeg_le H hΔ) f_ext hf_ext_nn
    obtain ⟨hQH, hsrc⟩ := privateSource_qk_props H hQ
    let Q_H : Finset W := Finset.univ.filter (fun v => Sum.inl v ∈ Q)
    refine ⟨Q_H, hQH, ?_⟩
    have hsub : (Finset.univ \ H.closedIn Q_H).image Sum.inr ⊆ Q := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact hsrc v (Finset.mem_sdiff.mp hv).2
    have hsum_ge : ∑ v ∈ Finset.univ \ H.closedIn Q_H, f v ≤ ∑ x ∈ Q, f_ext x := by
      have h1' : ∑ x ∈ (Finset.univ \ H.closedIn Q_H).image Sum.inr, f_ext x =
          ∑ v ∈ Finset.univ \ H.closedIn Q_H, f v := by
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]; rfl
      rw [← h1']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hf_ext_nn x
    have hsum_ext : ∑ x : W ⊕ W, f_ext x = ∑ v : W, f v := by
      rw [Fintype.sum_sum_type]; simp [f_ext]
    have hsplit : ∑ v ∈ Finset.univ \ H.closedIn Q_H, f v + ∑ v ∈ H.closedIn Q_H, f v = ∑ v : W, f v :=
      Finset.sum_sdiff (Finset.subset_univ _)
    rw [hsum_ext] at hQ_le
    linarith

/-- **Helium B4 Theorem 1(3) — Exact Base Case `Δ⁻(H) ≤ 2 ⇒ γ_cov(H) ≥ 1/2` (sinks & digons allowed):**
Every nonempty finite loopless digraph `H` with `Δ⁻(H) ≤ 2` satisfies `H.HasCovGe (1 / 2)`
and `(1 / 2 : ℝ) ≤ H.gammaCov`. -/
theorem deltaIn_le_two_gammaCov_ge_half {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (H : Coverage.Digraph V) (hΔ : ∀ v : V, (H.inN {v}).card ≤ 2) :
    H.HasCovGe (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ H.gammaCov := by
  have hcov : H.HasCovGe (1 / 2 : ℝ) := by
    let Hh := covToHR H
    have hΔ_hr : ∀ v ∈ (Finset.univ : Finset V), Hh.inDegOn Finset.univ v ≤ 2 := fun v _ => by
      change Hh.inDeg v ≤ 2; rw [covToHR_inDeg_eq]; exact hΔ v
    obtain ⟨R, B, _, _, hdisj, hRB_univ, hR_acyc, hB_acyc, _⟩ :=
      subset_inDeg_le_two_asym_two_color Hh Finset.univ hΔ_hr
    obtain ⟨Q₁, hQ₁_on, hR_cov⟩ :=
      target_lemma_on_asym_acyclic Hh Finset.univ R (Finset.subset_univ R) hR_acyc
    obtain ⟨Q₂, hQ₂_on, hB_cov⟩ :=
      target_lemma_on_asym_acyclic Hh Finset.univ B (Finset.subset_univ B) hB_acyc
    have hQ₁ : H.IsQuasiKernel Q₁ :=
      (covToHR_isQuasiKernel_iff H Q₁).mp ⟨Finset.subset_univ _, hQ₁_on.2.1, hQ₁_on.2.2⟩
    have hQ₂ : H.IsQuasiKernel Q₂ :=
      (covToHR_isQuasiKernel_iff H Q₂).mp ⟨Finset.subset_univ _, hQ₂_on.2.1, hQ₂_on.2.2⟩
    have hR_sub : R ⊆ H.closedIn Q₁ := fun v hv => by
      rw [← covToHR_closedIn_eq H Q₁]
      simpa [HoleRotation.Digraph.closedIn] using hR_cov hv
    have hB_sub : B ⊆ H.closedIn Q₂ := fun v hv => by
      rw [← covToHR_closedIn_eq H Q₂]
      simpa [HoleRotation.Digraph.closedIn] using hB_cov hv
    intro f hf
    have hsum : ∑ v : V, f v = (∑ v ∈ R, f v) + ∑ v ∈ B, f v := by
      rw [← Finset.sum_union hdisj]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp only [Finset.mem_univ, true_iff]
      have h := Finset.mem_univ v; rw [← hRB_univ] at h; simpa using h
    have h1 : ∑ v ∈ R, f v ≤ ∑ v ∈ H.closedIn Q₁, f v :=
      Finset.sum_le_sum_of_subset_of_nonneg hR_sub fun v _ _ => hf v
    have h2 : ∑ v ∈ B, f v ≤ ∑ v ∈ H.closedIn Q₂, f v :=
      Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun v _ _ => hf v
    by_cases hle : ∑ v ∈ H.closedIn Q₁, f v ≤ ∑ v ∈ H.closedIn Q₂, f v
    · exact ⟨Q₂, hQ₂, by linarith⟩
    · exact ⟨Q₁, hQ₁, by linarith⟩
  exact ⟨hcov, (H.hasCovGe_iff_le_gammaCov (1 / 2 : ℝ)).mp hcov⟩

/-- **Helium B4 Theorem 3(1) — Weighted Anchor-`v` Identity (exact, all loopless digraphs):**
`∑ v, f(v) * (f(B_H(v)) - f(O_H(v) \ B_H(v))) = ∑ v, f(v)^2 + ∑ v, ∑ u, 1[u ↔ v] * f(v) * f(u)`.
(Note that the ordered double sum equals `2 * ∑_{{u, v} : u ↔ v} f(u) * f(v)`.) -/
theorem weighted_anchor_identity {V : Type*} [Fintype V] [DecidableEq V]
    (H : Coverage.Digraph V) (f : V → ℝ) :
    ∑ v : V, f v * ((∑ u ∈ H.closedIn {v}, f u) - ∑ u ∈ H.outN {v} \ H.closedIn {v}, f u) =
      (∑ v : V, (f v) ^ 2) +
      ∑ v : V, ∑ u : V, if H.adj u v ∧ H.adj v u then f v * f u else 0 := by
  have hbase := H.sum_mul_deltaFull_eq_sq_add_digons Finset.univ f
  have hterm : ∀ v : V,
      2 * (f v * H.deltaFull Finset.univ f v) =
        f v * ((∑ u ∈ H.closedIn {v}, f u) - ∑ u ∈ H.outN {v} \ H.closedIn {v}, f u) := by
    intro v
    have hcl : H.closedIn {v} = H.closedInPtOn Finset.univ v := by
      ext u
      simp [Coverage.Digraph.mem_closedIn, Coverage.Digraph.closedInPtOn]
    have hout : H.outN {v} \ H.closedIn {v} = H.asymOutOn Finset.univ v := by
      ext u
      simp only [Finset.mem_sdiff, Coverage.Digraph.mem_outN, Coverage.Digraph.mem_closedIn,
        Finset.mem_singleton, exists_eq_left, Coverage.Digraph.asymOutOn, Finset.mem_filter,
        Finset.mem_univ, true_and, not_or]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun h => H.loopless v (h ▸ h1), h2⟩⟩
    rw [hout, hcl]
    have hcl_sum := H.closedInPtOn_sum_eq Finset.univ f (Finset.mem_univ v)
    rw [hcl_sum]
    dsimp only [Coverage.Digraph.deltaFull, Coverage.Digraph.inOn]
    ring
  calc ∑ v : V, f v * ((∑ u ∈ H.closedIn {v}, f u) - ∑ u ∈ H.outN {v} \ H.closedIn {v}, f u)
      = ∑ v : V, 2 * (f v * H.deltaFull Finset.univ f v) :=
        Finset.sum_congr rfl fun v _ => (hterm v).symm
    _ = 2 * ∑ v : V, f v * H.deltaFull Finset.univ f v := (Finset.mul_sum _ _ _).symm
    _ = (∑ v : V, (f v) ^ 2) +
        ∑ v : V, ∑ u : V, if H.adj u v ∧ H.adj v u then f v * f u else 0 := by
        rw [hbase]; ring

/-- **Helium B4 Theorem 3(2) — 3-Line Weighted Tournament Absorbing King Theorem:**
For every finite nonempty tournament `T` and every probability distribution `f` on `V`,
there exists an absorbing king `q` (`{q} ∈ QK(T)`) satisfying
`(1 / 2) + (1 / 2) * ∑ v, (f v)^2 ≤ ∑ u ∈ T.closedIn {q}, f u` (and strictly `> 1 / 2`). -/
theorem tournament_weighted_absorbing_king {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : Coverage.Digraph V) (hT : T.IsTournament)
    (f : V → ℝ) (hf_nn : ∀ v : V, 0 ≤ f v) (hf_sum : ∑ v : V, f v = 1) :
    ∃ q : V,
      T.IsKing q ∧
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∑ v : V, (f v) ^ 2) ≤ ∑ u ∈ T.closedIn {q}, f u ∧
      (1 / 2 : ℝ) < ∑ u ∈ T.closedIn {q}, f u := by
  obtain ⟨q, _, hq_max⟩ := exists_lex_max Finset.univ Finset.univ_nonempty
    (fun v => ∑ u ∈ T.closedIn {v}, f u) (fun v => (T.inN {v}).card)
  have hking : T.IsKing q := by
    refine ⟨T.isIndep_singleton q, ?_⟩
    ext y
    refine ⟨fun _ => Finset.mem_univ y, fun _ => ?_⟩
    by_contra hy_not
    have hy_not_cl : y ∉ T.closedIn {q} := fun h => hy_not (T.subset_closedIn _ h)
    have hy_ne_q : y ≠ q := fun h => hy_not_cl (by simp [h])
    have hnot_yq : ¬ T.adj y q := fun h =>
      hy_not_cl ((Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨q, Finset.mem_singleton_self q, h⟩))
    have hqy : T.adj q y := (hT y q hy_ne_q).elim (fun h => False.elim (hnot_yq h.1)) (fun h => h.1)
    have hsub_in : T.inN {q} ⊆ T.inN {y} := by
      intro x hx
      rcases (Coverage.Digraph.mem_inN _).mp hx with ⟨z, hz, hxz⟩
      rw [Finset.mem_singleton.mp hz] at hxz
      have hxy_ne : x ≠ y := fun h => hy_not_cl (h ▸ (Coverage.Digraph.mem_closedIn _).mpr
        (Or.inr ⟨q, Finset.mem_singleton_self q, hxz⟩))
      have hnot_yx : ¬ T.adj y x := fun hyx => hy_not ((Coverage.Digraph.mem_closedIn _).mpr
        (Or.inr ⟨x, (Coverage.Digraph.mem_closedIn _).mpr
          (Or.inr ⟨q, Finset.mem_singleton_self q, hxz⟩), hyx⟩))
      exact (Coverage.Digraph.mem_inN _).mpr
        ⟨y, Finset.mem_singleton_self y,
          (hT y x hxy_ne.symm).elim (fun h => False.elim (hnot_yx h.1)) (fun h => h.1)⟩
    have hq_in_y : q ∈ T.inN {y} := (Coverage.Digraph.mem_inN _).mpr ⟨y, Finset.mem_singleton_self y, hqy⟩
    have hq_not_in_q : q ∉ T.inN {q} := by simp [T.loopless q]
    have hdeg_lt : (T.inN {q}).card < (T.inN {y}).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub_in, fun h => hq_not_in_q (h ▸ hq_in_y)⟩)
    have hcl_sub : T.closedIn {q} ⊆ T.closedIn {y} := fun x hx => by
      rcases (Coverage.Digraph.mem_closedIn _).mp hx with hx_eq | ⟨z, hz, hxz⟩
      · rw [Finset.mem_singleton.mp hx_eq]
        exact (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨y, Finset.mem_singleton_self y, hqy⟩)
      · rw [Finset.mem_singleton.mp hz] at hxz
        exact T.inN_subset_closedIn {y}
          (hsub_in ((Coverage.Digraph.mem_inN _).mpr ⟨q, Finset.mem_singleton_self q, hxz⟩))
    have hf_le : ∑ u ∈ T.closedIn {q}, f u ≤ ∑ u ∈ T.closedIn {y}, f u :=
      Finset.sum_le_sum_of_subset_of_nonneg hcl_sub fun u _ _ => hf_nn u
    rcases hq_max y (Finset.mem_univ y) with hlt | ⟨_, hgle⟩
    · linarith
    · omega
  have hpart : ∀ v : V,
      ∑ u ∈ T.outN {v} \ T.closedIn {v}, f u = 1 - ∑ u ∈ T.closedIn {v}, f u := by
    intro v
    have hunion : T.closedIn {v} ∪ (T.outN {v} \ T.closedIn {v}) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, iff_true]
      by_cases hu : u ∈ T.closedIn {v}
      · exact Or.inl hu
      · right
        refine ⟨?_, hu⟩
        have huv : u ≠ v := fun h => hu (by simp [h])
        have hnot : ¬ T.adj u v := fun h =>
          hu ((Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨v, Finset.mem_singleton_self v, h⟩))
        exact (Coverage.Digraph.mem_outN _).mpr
          ⟨v, Finset.mem_singleton_self v,
            (hT u v huv).elim (fun h => False.elim (hnot h.1)) (fun h => h.1)⟩
    have hdisj_co : Disjoint (T.closedIn {v}) (T.outN {v} \ T.closedIn {v}) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have hsum := Finset.sum_union hdisj_co (f := f)
    rw [hunion, hf_sum] at hsum
    linarith
  have hid := weighted_anchor_identity T f
  have hdig0 : ∑ v : V, ∑ u : V, (if T.adj u v ∧ T.adj v u then f v * f u else 0) = 0 :=
    Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => by
      have : ¬ (T.adj u v ∧ T.adj v u) := fun ⟨h1, h2⟩ =>
        (hT u v (fun h => T.loopless u (h ▸ h1))).elim (fun h => h.2 h2) (fun h => h.2 h1)
      simp [this]
  rw [hdig0, add_zero] at hid
  have hbound : ∑ v : V, (f v) ^ 2 ≤ 2 * (∑ u ∈ T.closedIn {q}, f u) - 1 := by
    have hstep : ∀ v : V,
        f v * ((∑ u ∈ T.closedIn {v}, f u) - ∑ u ∈ T.outN {v} \ T.closedIn {v}, f u) ≤
          f v * (2 * (∑ u ∈ T.closedIn {q}, f u) - 1) := by
      intro v
      rw [hpart v]
      have hmax_v : ∑ u ∈ T.closedIn {v}, f u ≤ ∑ u ∈ T.closedIn {q}, f u := by
        rcases hq_max v (Finset.mem_univ v) with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq
      exact mul_le_mul_of_nonneg_left (by linarith) (hf_nn v)
    calc ∑ v : V, (f v) ^ 2
        = ∑ v : V, f v * ((∑ u ∈ T.closedIn {v}, f u) - ∑ u ∈ T.outN {v} \ T.closedIn {v}, f u) := hid.symm
      _ ≤ ∑ v : V, f v * (2 * (∑ u ∈ T.closedIn {q}, f u) - 1) :=
          Finset.sum_le_sum fun v _ => hstep v
      _ = (∑ v : V, f v) * (2 * (∑ u ∈ T.closedIn {q}, f u) - 1) := (Finset.sum_mul _ _ _).symm
      _ = 2 * (∑ u ∈ T.closedIn {q}, f u) - 1 := by rw [hf_sum, one_mul]
  have hsq_pos : 0 < ∑ v : V, (f v) ^ 2 := by
    have hex_pos : ∃ v : V, 0 < f v := by
      by_contra hnone; push Not at hnone
      have h0 : ∑ v : V, f v = 0 := Finset.sum_eq_zero fun v _ => le_antisymm (hnone v) (hf_nn v)
      linarith
    rcases hex_pos with ⟨v₀, hv₀⟩
    exact Finset.sum_pos' (fun v _ => sq_nonneg (f v)) ⟨v₀, Finset.mem_univ v₀, by positivity⟩
  exact ⟨q, hking, by linarith, by linarith⟩

/-- Corollary: every nonempty finite tournament satisfies `(1 / 2 : ℝ) < T.gammaCov`. -/
theorem tournament_gammaCov_gt_half {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (T : Coverage.Digraph V) (hT : T.IsTournament) :
    (1 / 2 : ℝ) < T.gammaCov := by
  have hcov : T.HasCovGe ((1 / 2 : ℝ) + 1 / (2 * (Fintype.card V : ℝ))) := by
    intro f hf
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hsum_nn : 0 ≤ ∑ v : V, f v := Finset.sum_nonneg fun v _ => hf v
    rcases eq_or_lt_of_le hsum_nn with hzero | hpos
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      obtain ⟨q, hking, _, _⟩ := tournament_weighted_absorbing_king T hT
        (fun _ => 1 / (Fintype.card V : ℝ)) (fun _ => by positivity)
        (by simp [ne_of_gt hcard_pos])
      exact ⟨{q}, hking, by rw [← hzero, mul_zero]; exact Finset.sum_nonneg fun _ _ => hf _⟩
    · let S : ℝ := ∑ v : V, f v
      obtain ⟨q, hking, hge, _⟩ := tournament_weighted_absorbing_king T hT
        (fun v => f v / S) (fun v => div_nonneg (hf v) (le_of_lt hpos))
        (by rw [← Finset.sum_div]; exact div_self (ne_of_gt hpos))
      have hcs : (1 : ℝ) ≤ (Fintype.card V : ℝ) * ∑ v : V, (f v / S) ^ 2 := by
        have hnn : (0 : ℝ) ≤ ∑ i : V, ∑ j : V, (f i / S - f j / S) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum1 : ∑ i : V, f i / S = 1 := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hpos)
        have hexp : ∑ i : V, ∑ j : V, (f i / S - f j / S) ^ 2 =
            2 * (Fintype.card V : ℝ) * (∑ i : V, (f i / S) ^ 2) - 2 * (∑ i : V, f i / S) ^ 2 := by
          have h1 : ∀ i : V, ∑ j : V, (f i / S - f j / S) ^ 2 =
              (Fintype.card V : ℝ) * (f i / S) ^ 2 - 2 * (f i / S) * (∑ j : V, f j / S) +
                ∑ j : V, (f j / S) ^ 2 := fun i => by
            have : ∀ j : V, (f i / S - f j / S) ^ 2 =
                (f i / S) ^ 2 - 2 * (f i / S) * (f j / S) + (f j / S) ^ 2 := fun _ => by ring
            rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          have h2 : ∑ i : V, 2 * (f i / S) = 2 * ∑ i : V, f i / S := by rw [← Finset.mul_sum]
          rw [h2]; ring
        rw [hsum1] at hexp; linarith
      have hsq_ge : 1 / (Fintype.card V : ℝ) ≤ ∑ v : V, (f v / S) ^ 2 := by
        rw [div_le_iff₀ hcard_pos]; linarith
      refine ⟨{q}, hking, ?_⟩
      have hcl_eq : ∑ u ∈ T.closedIn {q}, f u / S = (∑ u ∈ T.closedIn {q}, f u) / S :=
        (Finset.sum_div _ _ _).symm
      rw [hcl_eq] at hge
      have hhalf_eq : (1 / 2 : ℝ) * (1 / (Fintype.card V : ℝ)) = 1 / (2 * (Fintype.card V : ℝ)) := by
        ring
      have hcomb : (1 / 2 : ℝ) + 1 / (2 * (Fintype.card V : ℝ)) ≤ (∑ u ∈ T.closedIn {q}, f u) / S := by
        linarith
      exact (le_div_iff₀ hpos).mp hcomb
  have hle := (T.hasCovGe_iff_le_gammaCov _).mp hcov
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  linarith [show (0 : ℝ) < 1 / (2 * (Fintype.card V : ℝ)) by positivity]

/-- Existence of a minimal direct-cover subset `P ⊆ Q` with `I_D(P) = I_D(Q)` for `Coverage.Digraph`. -/
private lemma exists_minimal_inCover_cov {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (Q : Finset V) :
    ∃ P : Finset V, P ⊆ Q ∧ D.inN P = D.inN Q ∧
      ∀ p ∈ P, ∃ a ∈ D.inN Q, D.adj a p ∧ a ∉ D.inN (P.erase p) := by
  obtain ⟨P, hPQ, hPA, priv, _, hpriv⟩ := exists_minimal_inCover (covToHR D) Q
  refine ⟨P, hPQ, ?_, fun p hp => ?_⟩
  · rw [← covToHR_inNbrsSet_eq D P, ← covToHR_inNbrsSet_eq D Q]
    exact hPA
  · obtain ⟨h1, h2, h3⟩ := hpriv p hp
    refine ⟨priv p, ?_, h2, ?_⟩
    · rwa [← covToHR_inNbrsSet_eq D Q]
    · intro hmem
      rcases (Coverage.Digraph.mem_inN _).mp hmem with ⟨x, hx, hadj⟩
      exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, by simpa using hx, hadj⟩)

/-- **Helium B4 Theorem 2 — Weighted Minimum-QK Extra-Predecessor Theorem at `Δ⁻ ≤ 4`
(Brooks-free, `QR₇`-free):**
For any finite loopless sink-free digraph `D` with `Δ⁻(D) ≤ 4`, any nonempty independent set `S`,
any nonnegative weight `w` supported on `S` with `W = ∑ v ∈ S, w v > 0`, and any minimum-weight
quasi-kernel `Q` of `D`, writing `A = I(Q)`, `F = V \ B(Q)`, `P ⊆ Q` with `I(P) = A`,
`X = Q \ P`, `P_S = P ∩ S`, `X_S = {x ∈ X | 0 < w x}`, `S_F = S ∩ F`, and choosing one exit
`ex x ∈ O(x) ⊆ F` for each `x ∈ X_S`, with `T = ex(X_S)` and `m(v) = ∑_{x ∈ X_S, ex x = v} w x`:
1. Every `v ∈ T` has `w v = 0`, an extra predecessor in `P`, and `d⁻_F(v) + k(v) + 1 ≤ 4` (hence `d⁻_F(v) ≤ 2`).
2. For every QK `R` of `D[F]`:
   `w(P_S ∩ I(R)) + w(X_S ∩ B²(R)) ≤ w(R ∩ S_F)` and `w(P_S ∩ I(R)) + m(T ∩ B_F(R)) ≤ w(R ∩ S_F)`.
3. There exists a disjoint partition `T = K₁ ∪ K₂` into two `D.asym`-acyclic sets yielding
   `w(X_S) ≤ 2 * w(S_F)`, hence:
   - `w(S_F) = 0 → w(X_S) = 0`;
   - `w(P_S) = 0 → w(Q) ≤ (2 / 3) * W`;
   - if `w(P_S) = 0` and each `D[F \ B_F(Kᵢ)]` has a QK `Mᵢ` with `w(Mᵢ) ≤ (1 / 2) * w(S_F)`,
     then `w(Q) ≤ (1 / 2) * W`. -/
theorem deltaIn_le_four_extraPredecessor_theorem {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 4)
    (S : Finset V) (hS_ind : D.IsIndep S)
    (w : V → ℝ) (hw_nn : ∀ v : V, 0 ≤ w v) (hw_supp : ∀ v : V, v ∉ S → w v = 0)
    (Q : Finset V) (hQ : D.IsQuasiKernel Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel Q' → ∑ v ∈ Q, w v ≤ ∑ v ∈ Q', w v) :
    let W := ∑ v ∈ S, w v
    let A := D.inN Q
    let F := Finset.univ \ D.closedIn Q
    ∃ (P : Finset V) (ex : V → V),
      P ⊆ Q ∧ D.inN P = A ∧
      (∀ p ∈ P, ∃ a ∈ A, D.adj a p ∧ a ∉ D.inN (P.erase p)) ∧
      let X := Q \ P
      let P_S := P ∩ S
      let X_S := X.filter (fun x => 0 < w x)
      let S_F := S ∩ F
      let T := X_S.image ex
      let m : V → ℝ := fun v => ∑ x ∈ X_S.filter (fun x => ex x = v), w x
      (∀ x ∈ X_S, D.adj x (ex x) ∧ ex x ∈ F) ∧
      (∀ v ∈ T, w v = 0 ∧ (∃ p ∈ P, D.adj p v) ∧
        (D.inN {v} ∩ F).card + (X_S.filter (fun x => ex x = v)).card + 1 ≤ 4 ∧
        (D.inN {v} ∩ F).card ≤ 2) ∧
      (∀ R : Finset V, D.IsQuasiKernelOn F R →
        (∑ v ∈ P_S ∩ D.inN R, w v) + (∑ v ∈ X_S ∩ D.closedIn (D.closedIn R), w v) ≤
          ∑ v ∈ R ∩ S_F, w v ∧
        (∑ v ∈ P_S ∩ D.inN R, w v) + (∑ v ∈ T ∩ D.closedInOn F R, m v) ≤
          ∑ v ∈ R ∩ S_F, w v) ∧
      (∃ K₁ K₂ : Finset V,
        K₁ ⊆ T ∧ K₂ ⊆ T ∧ Disjoint K₁ K₂ ∧ K₁ ∪ K₂ = T ∧
        (covToHR D).asym.IsAcyclic K₁ ∧ (covToHR D).asym.IsAcyclic K₂ ∧
        ∑ v ∈ X_S, w v ≤ 2 * ∑ v ∈ S_F, w v ∧
        (∑ v ∈ S_F, w v = 0 → ∑ v ∈ X_S, w v = 0) ∧
        (∑ v ∈ P_S, w v = 0 → ∑ v ∈ Q, w v ≤ (2 / 3 : ℝ) * W) ∧
        (∑ v ∈ P_S, w v = 0 →
          (∃ M₁ : Finset V, D.IsQuasiKernelOn (F \ D.closedInOn F K₁) M₁ ∧
            ∑ v ∈ M₁, w v ≤ (1 / 2 : ℝ) * ∑ v ∈ S_F, w v) →
          (∃ M₂ : Finset V, D.IsQuasiKernelOn (F \ D.closedInOn F K₂) M₂ ∧
            ∑ v ∈ M₂, w v ≤ (1 / 2 : ℝ) * ∑ v ∈ S_F, w v) →
          ∑ v ∈ Q, w v ≤ (1 / 2 : ℝ) * W)) := by
  intro W A F
  obtain ⟨P, hPQ, hPA, hP_min⟩ := exists_minimal_inCover_cov D Q
  change D.inN P = A at hPA
  let X : Finset V := Q \ P
  let P_S : Finset V := P ∩ S
  let X_S : Finset V := X.filter (fun x => 0 < w x)
  let S_F : Finset V := S ∩ F
  have hX_S_sub_S : X_S ⊆ S := fun x hx => by
    by_contra hnot
    have := hw_supp x hnot
    have := (Finset.mem_filter.mp hx).2
    linarith
  have hF_no_Q : ∀ v ∈ F, ∀ q ∈ Q, ¬ D.adj v q := fun v hvF q hqQ hvq =>
    (Finset.mem_sdiff.mp hvF).2 ((Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hF_exit_A : ∀ v ∈ F, ∃ a ∈ A, D.adj v a := by
    intro v hvF
    have hv2 : v ∈ D.closedIn (D.closedIn Q) := by rw [hQ.2]; exact Finset.mem_univ v
    rcases (Coverage.Digraph.mem_closedIn _).mp hv2 with hv1 | ⟨a, ha1, hva⟩
    · exact False.elim ((Finset.mem_sdiff.mp hvF).2 hv1)
    · rcases (Coverage.Digraph.mem_closedIn _).mp ha1 with haQ | ⟨q, hqQ, haq⟩
      · exact False.elim (hF_no_Q v hvF a haQ hva)
      · exact ⟨a, (Coverage.Digraph.mem_inN _).mpr ⟨q, hqQ, haq⟩, hva⟩
  have hX_S_exit_F : ∀ x ∈ X_S, ∀ u : V, D.adj x u → u ∈ F := by
    intro x hx u hxu
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).1
    have hwx : 0 < w x := (Finset.mem_filter.mp hx).2
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxX).1
    have hxNotP : x ∉ P := (Finset.mem_sdiff.mp hxX).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => ?_⟩
    rcases (Coverage.Digraph.mem_closedIn _).mp huB with huQ | ⟨q, hqQ, huq⟩
    · exact hQ.1 x hxQ u huQ hxu
    · have huA : u ∈ A := (Coverage.Digraph.mem_inN _).mpr ⟨q, hqQ, huq⟩
      rw [← hPA] at huA
      rcases (Coverage.Digraph.mem_inN _).mp huA with ⟨p, hpP, hup⟩
      let Q' : Finset V := Q.erase x
      have hPQ' : P ⊆ Q' := fun z hzP =>
        Finset.mem_erase.mpr ⟨fun h => hxNotP (h ▸ hzP), hPQ hzP⟩
      have hQ'_qk : D.IsQuasiKernel Q' := by
        refine ⟨D.isIndep_subset hQ.1 (Finset.erase_subset x Q), ?_⟩
        ext v; refine ⟨fun _ => Finset.mem_univ v, fun _ => ?_⟩
        by_cases hvQ' : v ∈ Q'
        · exact D.subset_closedIn _ (D.subset_closedIn _ hvQ')
        · by_cases hvx : v = x
          · subst hvx
            exact (Coverage.Digraph.mem_closedIn _).mpr
              (Or.inr ⟨u, (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨p, hPQ' hpP, hup⟩), hxu⟩)
          · by_cases hvA : v ∈ A
            · rw [← hPA] at hvA
              rcases (Coverage.Digraph.mem_inN _).mp hvA with ⟨p', hp'P, hvp'⟩
              exact D.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨p', hPQ' hp'P, hvp'⟩))
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
                rcases (Coverage.Digraph.mem_closedIn _).mp hvB with hvQ | ⟨q', hq'Q, hvq'⟩
                · exact hvQ' (Finset.mem_erase.mpr ⟨hvx, hvQ⟩)
                · exact hvA ((Coverage.Digraph.mem_inN _).mpr ⟨q', hq'Q, hvq'⟩)⟩
              obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
              rw [← hPA] at haA
              rcases (Coverage.Digraph.mem_inN _).mp haA with ⟨p', hp'P, hap'⟩
              exact (Coverage.Digraph.mem_closedIn _).mpr
                (Or.inr ⟨a, (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨p', hPQ' hp'P, hap'⟩), hva⟩)
      have hmin := hQ_min Q' hQ'_qk
      have hsum_Q' : ∑ v ∈ Q', w v + w x = ∑ v ∈ Q, w v := Finset.sum_erase_add Q w hxQ
      linarith
  choose ex hex using hsf
  have hex_spec : ∀ x ∈ X_S, D.adj x (ex x) ∧ ex x ∈ F := fun x hx =>
    ⟨hex x, hX_S_exit_F x hx (ex x) (hex x)⟩
  let T : Finset V := X_S.image ex
  let m : V → ℝ := fun v => ∑ x ∈ X_S.filter (fun x => ex x = v), w x
  have hT_sub_F : T ⊆ F := fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact (hex_spec x hx).2
  have hT_w_zero : ∀ v ∈ T, w v = 0 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    by_contra hne
    have hvS : ex x ∈ S := by by_contra hnot; exact hne (hw_supp (ex x) hnot)
    exact hS_ind x (hX_S_sub_S hx) (ex x) hvS (hex x)
  have hExtraPred : ∀ v ∈ T, ∃ p ∈ P, D.adj p v := by
    intro v hvT
    have hvF : v ∈ F := hT_sub_F hvT
    have hwv0 : w v = 0 := hT_w_zero v hvT
    by_contra hnoP; push Not at hnoP
    let Q' : Finset V := insert v (Q.filter (fun q => ¬ D.adj q v))
    have hPQ' : P ⊆ Q' := fun p hpP =>
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hPQ hpP, hnoP p hpP⟩)
    have hQ'_ind : D.IsIndep Q' := by
      intro a ha b hb hadj
      rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp hb with rfl | hbF
      · exact D.loopless _ hadj
      · exact hF_no_Q a hvF b (Finset.mem_filter.mp hbF).1 hadj
      · exact (Finset.mem_filter.mp haF).2 hadj
      · exact hQ.1 a (Finset.mem_filter.mp haF).1 b (Finset.mem_filter.mp hbF).1 hadj
    have hQ'_qk : D.IsQuasiKernel Q' := by
      refine ⟨hQ'_ind, ?_⟩
      ext u; refine ⟨fun _ => Finset.mem_univ u, fun _ => ?_⟩
      by_cases huQ : u ∈ Q
      · by_cases huv : D.adj u v
        · exact D.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr
            (Or.inr ⟨v, Finset.mem_insert_self v _, huv⟩))
        · exact D.subset_closedIn _ (D.subset_closedIn _
            (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huQ, huv⟩)))
      · by_cases huA : u ∈ A
        · rw [← hPA] at huA
          rcases (Coverage.Digraph.mem_inN _).mp huA with ⟨p, hpP, hup⟩
          exact D.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨p, hPQ' hpP, hup⟩))
        · have huF : u ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => by
            rcases (Coverage.Digraph.mem_closedIn _).mp huB with h1 | ⟨q, hqQ, huq⟩
            · exact huQ h1
            · exact huA ((Coverage.Digraph.mem_inN _).mpr ⟨q, hqQ, huq⟩)⟩
          obtain ⟨a, haA, hua⟩ := hF_exit_A u huF
          rw [← hPA] at haA
          rcases (Coverage.Digraph.mem_inN _).mp haA with ⟨p, hpP, hap⟩
          exact (Coverage.Digraph.mem_closedIn _).mpr
            (Or.inr ⟨a, (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨p, hPQ' hpP, hap⟩), hua⟩)
    have hmv_pos : 0 < m v := by
      rcases Finset.mem_image.mp hvT with ⟨x, hx, rfl⟩
      exact Finset.sum_pos' (fun y _ => hw_nn y)
        ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, (Finset.mem_filter.mp hx).2⟩
    have hsub_rem : X_S.filter (fun x => ex x = v) ⊆ Q.filter (fun q => D.adj q v) := fun x hx =>
      Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1,
          (Finset.mem_filter.mp hx).2 ▸ hex x⟩
    have hmv_le : m v ≤ ∑ q ∈ Q.filter (fun q => D.adj q v), w q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_rem fun q _ _ => hw_nn q
    have hQ_part : ∑ q ∈ Q.filter (fun q => ¬ D.adj q v), w q +
        ∑ q ∈ Q.filter (fun q => D.adj q v), w q = ∑ q ∈ Q, w q := by
      have hd : Disjoint (Q.filter (fun q => ¬ D.adj q v)) (Q.filter (fun q => D.adj q v)) :=
        Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.sum_union hd]
      congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hQ'_sum : ∑ q ∈ Q', w q ≤ ∑ q ∈ Q.filter (fun q => ¬ D.adj q v), w q + w v := by
      dsimp only [Q']
      by_cases hmem : v ∈ Q.filter (fun q => ¬ D.adj q v)
      · rw [Finset.insert_eq_of_mem hmem]; linarith
      · rw [Finset.sum_insert hmem]; linarith
    have hmin := hQ_min Q' hQ'_qk
    linarith
  have hDeg_bound : ∀ v ∈ T,
      (D.inN {v} ∩ F).card + (X_S.filter (fun x => ex x = v)).card + 1 ≤ 4 := by
    intro v hvT
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvT
    let Xv : Finset V := X_S.filter (fun x => ex x = v)
    have hsub : (D.inN {v} ∩ F) ∪ insert p Xv ⊆ D.inN {v} := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · rcases Finset.mem_insert.mp h2 with rfl | huX
        · exact (Coverage.Digraph.mem_inN _).mpr ⟨v, Finset.mem_singleton_self v, hpv⟩
        · exact (Coverage.Digraph.mem_inN _).mpr
            ⟨v, Finset.mem_singleton_self v, (Finset.mem_filter.mp huX).2 ▸ hex u⟩
    have hdisj : Disjoint (D.inN {v} ∩ F) (insert p Xv) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
      have huNotQ : u ∉ Q := fun hq =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu1).2).2 ((Coverage.Digraph.mem_closedIn _).mpr (Or.inl hq))
      rcases Finset.mem_insert.mp hu2 with rfl | huX
      · exact huNotQ (hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp huX).1).1).1
    have hp_not_Xv : p ∉ Xv := fun h =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    have h4 : (D.inN {v}).card ≤ 4 := by convert hΔ v
    have hcard' : (D.inN {v} ∩ F).card + (X_S.filter (fun x => ex x = v)).card + 1 ≤
        (D.inN {v}).card := by
      have : Xv = X_S.filter (fun x => ex x = v) := rfl
      omega
    omega
  have hT_props : ∀ v ∈ T, w v = 0 ∧ (∃ p ∈ P, D.adj p v) ∧
      (D.inN {v} ∩ F).card + (X_S.filter (fun x => ex x = v)).card + 1 ≤ 4 ∧
      (D.inN {v} ∩ F).card ≤ 2 := fun v hvT => by
    have hdeg := hDeg_bound v hvT
    have hk_pos : 1 ≤ (X_S.filter (fun x => ex x = v)).card := by
      rcases Finset.mem_image.mp hvT with ⟨x, hx, rfl⟩
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    exact ⟨hT_w_zero v hvT, hExtraPred v hvT, hdeg, by omega⟩
  have hReplace : ∀ R : Finset V, D.IsQuasiKernelOn F R →
      (∑ v ∈ P_S ∩ D.inN R, w v) + (∑ v ∈ X_S ∩ D.closedIn (D.closedIn R), w v) ≤
        ∑ v ∈ R ∩ S_F, w v ∧
      (∑ v ∈ P_S ∩ D.inN R, w v) + (∑ v ∈ T ∩ D.closedInOn F R, m v) ≤
        ∑ v ∈ R ∩ S_F, w v := by
    intro R ⟨hRF, hR_ind, hR_abs⟩
    let U : Finset V := P ∩ D.inN R
    let X₂ : Finset V := X ∩ D.closedIn (D.closedIn R)
    let Qnew : Finset V := (P \ U) ∪ (X \ X₂) ∪ R
    have hQnew_ind : D.IsIndep Qnew := by
      have hpartQ : ∀ z, z ∈ (P \ U) ∪ (X \ X₂) → z ∈ Q := fun z hz => by
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact hPQ (Finset.mem_sdiff.mp h1).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1
      intro a ha b hb hadj
      rcases Finset.mem_union.mp ha with haQ | haR <;> rcases Finset.mem_union.mp hb with hbQ | hbR
      · exact hQ.1 a (hpartQ a haQ) b (hpartQ b hbQ) hadj
      · rcases Finset.mem_union.mp haQ with haP | haX
        · exact (Finset.mem_sdiff.mp haP).2 (Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp haP).1, (Coverage.Digraph.mem_inN _).mpr ⟨b, hbR, hadj⟩⟩)
        · exact (Finset.mem_sdiff.mp haX).2 (Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp haX).1, D.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr
              (Or.inr ⟨b, hbR, hadj⟩))⟩)
      · exact hF_no_Q a (hRF haR) b (hpartQ b hbQ) hadj
      · exact hR_ind a haR b hbR hadj
    have hQnew_qk : D.IsQuasiKernel Qnew := by
      refine ⟨hQnew_ind, ?_⟩
      ext v; refine ⟨fun _ => Finset.mem_univ v, fun _ => ?_⟩
      have hP_sub : P \ U ⊆ Qnew := Finset.subset_union_left.trans Finset.subset_union_left
      have hX_sub : X \ X₂ ⊆ Qnew := Finset.subset_union_right.trans Finset.subset_union_left
      have hR_sub : R ⊆ Qnew := Finset.subset_union_right
      by_cases hvP : v ∈ P
      · by_cases hvU : v ∈ U
        · rcases (Coverage.Digraph.mem_inN _).mp (Finset.mem_inter.mp hvU).2 with ⟨r, hrR, hvr⟩
          exact D.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨r, hR_sub hrR, hvr⟩))
        · exact D.subset_closedIn _ (D.subset_closedIn _ (hP_sub (Finset.mem_sdiff.mpr ⟨hvP, hvU⟩)))
      · by_cases hvX : v ∈ X
        · by_cases hvX₂ : v ∈ X₂
          · exact D.closedIn_mono (D.closedIn_mono hR_sub) (Finset.mem_inter.mp hvX₂).2
          · exact D.subset_closedIn _ (D.subset_closedIn _ (hX_sub (Finset.mem_sdiff.mpr ⟨hvX, hvX₂⟩)))
        · by_cases hvA : v ∈ A
          · rw [← hPA] at hvA
            rcases (Coverage.Digraph.mem_inN _).mp hvA with ⟨p, hpP, hvp⟩
            by_cases hpU : p ∈ U
            · rcases (Coverage.Digraph.mem_inN _).mp (Finset.mem_inter.mp hpU).2 with ⟨r, hrR, hpr⟩
              exact (Coverage.Digraph.mem_closedIn _).mpr
                (Or.inr ⟨p, (Coverage.Digraph.mem_closedIn _).mpr (Or.inr ⟨r, hR_sub hrR, hpr⟩), hvp⟩)
            · exact D.subset_closedIn _ ((Coverage.Digraph.mem_closedIn _).mpr
                (Or.inr ⟨p, hP_sub (Finset.mem_sdiff.mpr ⟨hpP, hpU⟩), hvp⟩))
          · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
              rcases (Coverage.Digraph.mem_closedIn _).mp hvB with hvQ | ⟨q, hqQ, hvq⟩
              · exact hvX (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩)
              · exact hvA ((Coverage.Digraph.mem_inN _).mpr ⟨q, hqQ, hvq⟩)⟩
            have hv2 : v ∈ D.closedIn (D.closedIn R) := by
              have h := hR_abs hvF
              exact D.closedIn_mono (Finset.inter_subset_left) (Finset.mem_inter.mp h).1
            exact D.closedIn_mono (D.closedIn_mono hR_sub) hv2
    have hmin := hQ_min Qnew hQnew_qk
    have hd_PX : Disjoint (P \ U) (X \ X₂) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
    have hd_PXR : Disjoint ((P \ U) ∪ (X \ X₂)) R := Finset.disjoint_left.mpr fun v h1 h2 => by
      have hvQ : v ∈ Q := by
        rcases Finset.mem_union.mp h1 with hP | hX
        · exact hPQ (Finset.mem_sdiff.mp hP).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hX).1).1
      exact (Finset.mem_sdiff.mp (hRF h2)).2 ((Coverage.Digraph.mem_closedIn _).mpr (Or.inl hvQ))
    have hsum_Qnew : ∑ v ∈ Qnew, w v =
        (∑ v ∈ P \ U, w v) + (∑ v ∈ X \ X₂, w v) + ∑ v ∈ R, w v := by
      dsimp only [Qnew]
      rw [Finset.sum_union hd_PXR, Finset.sum_union hd_PX]
    have hsum_P : ∑ v ∈ P \ U, w v + ∑ v ∈ U, w v = ∑ v ∈ P, w v :=
      Finset.sum_sdiff Finset.inter_subset_left
    have hsum_X : ∑ v ∈ X \ X₂, w v + ∑ v ∈ X₂, w v = ∑ v ∈ X, w v :=
      Finset.sum_sdiff Finset.inter_subset_left
    have hsum_Q : ∑ v ∈ P, w v + ∑ v ∈ X, w v = ∑ v ∈ Q, w v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPQ]
    have hsum_U : ∑ v ∈ U, w v = ∑ v ∈ P_S ∩ D.inN R, w v := by
      symm
      refine Finset.sum_subset (fun v hv => Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1, (Finset.mem_inter.mp hv).2⟩) ?_
      intro v hvU hvNot
      apply hw_supp v
      intro hvS
      exact hvNot (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvU).1, hvS⟩, (Finset.mem_inter.mp hvU).2⟩)
    have hsum_X₂ : ∑ v ∈ X₂, w v = ∑ v ∈ X_S ∩ D.closedIn (D.closedIn R), w v := by
      symm
      refine Finset.sum_subset (fun v hv => Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1, (Finset.mem_inter.mp hv).2⟩) ?_
      intro v hvX₂ hvNot
      have hle0 : ¬ 0 < w v := fun hpos =>
        hvNot (Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hvX₂).1, hpos⟩, (Finset.mem_inter.mp hvX₂).2⟩)
      exact le_antisymm (not_lt.mp hle0) (hw_nn v)
    have hsum_R : ∑ v ∈ R, w v = ∑ v ∈ R ∩ S_F, w v := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun v hvR hvNot => ?_
      apply hw_supp v
      intro hvS
      exact hvNot (Finset.mem_inter.mpr ⟨hvR, Finset.mem_inter.mpr ⟨hvS, hRF hvR⟩⟩)
    have hfirst : (∑ v ∈ P_S ∩ D.inN R, w v) + (∑ v ∈ X_S ∩ D.closedIn (D.closedIn R), w v) ≤
        ∑ v ∈ R ∩ S_F, w v := by
      linarith
    have hm_le : ∑ v ∈ T ∩ D.closedInOn F R, m v ≤ ∑ v ∈ X_S ∩ D.closedIn (D.closedIn R), w v := by
      have hdisj : Set.PairwiseDisjoint (↑(T ∩ D.closedInOn F R) : Set V)
          (fun v => X_S.filter (fun x => ex x = v)) := fun v₁ _ v₂ _ hne =>
        Finset.disjoint_left.mpr fun x h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub : (T ∩ D.closedInOn F R).biUnion (fun v => X_S.filter (fun x => ex x = v)) ⊆
          X_S ∩ D.closedIn (D.closedIn R) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨v, hvTD, hxv⟩
        rcases Finset.mem_filter.mp hxv with ⟨hxXS, rfl⟩
        refine Finset.mem_inter.mpr ⟨hxXS, ?_⟩
        exact (Coverage.Digraph.mem_closedIn _).mpr
          (Or.inr ⟨ex x, (Finset.mem_inter.mp (Finset.mem_inter.mp hvTD).2).1, hex x⟩)
      dsimp only [m]
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw_nn x
    exact ⟨hfirst, by linarith⟩
  have hT_inDeg : ∀ v ∈ T, (covToHR D).inDegOn T v ≤ 2 := fun v hvT => by
    have hsub : (covToHR D).inNbrsOn T v ⊆ D.inN {v} ∩ F := fun u hu => by
      rcases (covToHR D).mem_inNbrsOn.mp hu with ⟨huT, huv⟩
      exact Finset.mem_inter.mpr
        ⟨(Coverage.Digraph.mem_inN _).mpr ⟨v, Finset.mem_singleton_self v, huv⟩, hT_sub_F huT⟩
    exact (Finset.card_le_card hsub).trans (hT_props v hvT).2.2.2
  obtain ⟨K₁, K₂, hK₁_T, hK₂_T, hK_disj, hK_union, hK₁_acyc, hK₂_acyc, _⟩ :=
    subset_inDeg_le_two_asym_two_color (covToHR D) T hT_inDeg
  obtain ⟨R₁, hR₁_on, hK₁_cov⟩ :=
    target_lemma_on_asym_acyclic (covToHR D) F K₁ (hK₁_T.trans hT_sub_F) hK₁_acyc
  obtain ⟨R₂, hR₂_on, hK₂_cov⟩ :=
    target_lemma_on_asym_acyclic (covToHR D) F K₂ (hK₂_T.trans hT_sub_F) hK₂_acyc
  have hK₁_in_D₀ : K₁ ⊆ T ∩ D.closedInOn F R₁ := fun v hv =>
    Finset.mem_inter.mpr ⟨hK₁_T hv, by rw [← covToHR_closedInOn_eq D F R₁]; exact hK₁_cov hv⟩
  have hK₂_in_D₀ : K₂ ⊆ T ∩ D.closedInOn F R₂ := fun v hv =>
    Finset.mem_inter.mpr ⟨hK₂_T hv, by rw [← covToHR_closedInOn_eq D F R₂]; exact hK₂_cov hv⟩
  have hsum_m_T : ∑ v ∈ T, m v = ∑ x ∈ X_S, w x := by
    have hdisj : Set.PairwiseDisjoint (↑T : Set V) (fun v => X_S.filter (fun x => ex x = v)) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpart : T.biUnion (fun v => X_S.filter (fun x => ex x = v)) = X_S := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, T, Finset.mem_image]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨ex x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    dsimp only [m]
    rw [← Finset.sum_biUnion hdisj, hpart]
  have hm_nn : ∀ v : V, 0 ≤ m v := fun _ => Finset.sum_nonneg fun _ _ => hw_nn _
  have hR_SF_le : ∀ R : Finset V, ∑ v ∈ R ∩ S_F, w v ≤ ∑ v ∈ S_F, w v := fun R =>
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hw_nn _
  have hPS_nn : ∀ R : Finset V, 0 ≤ ∑ v ∈ P_S ∩ D.inN R, w v := fun _ =>
    Finset.sum_nonneg fun _ _ => hw_nn _
  have hXS_le_2SF : ∑ v ∈ X_S, w v ≤ 2 * ∑ v ∈ S_F, w v := by
    have h1 := (hReplace R₁ ((covToHR_isQuasiKernelOn_iff D F R₁).mp hR₁_on)).2
    have h2 := (hReplace R₂ ((covToHR_isQuasiKernelOn_iff D F R₂).mp hR₂_on)).2
    have hK1 : ∑ v ∈ K₁, m v ≤ ∑ v ∈ T ∩ D.closedInOn F R₁, m v :=
      Finset.sum_le_sum_of_subset_of_nonneg hK₁_in_D₀ fun v _ _ => hm_nn v
    have hK2 : ∑ v ∈ K₂, m v ≤ ∑ v ∈ T ∩ D.closedInOn F R₂, m v :=
      Finset.sum_le_sum_of_subset_of_nonneg hK₂_in_D₀ fun v _ _ => hm_nn v
    have hsplit : ∑ v ∈ K₁, m v + ∑ v ∈ K₂, m v = ∑ v ∈ T, m v := by
      rw [← Finset.sum_union hK_disj]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v
      have h := congrArg (v ∈ ·) hK_union
      simpa using h
    linarith [hR_SF_le R₁, hR_SF_le R₂, hPS_nn R₁, hPS_nn R₂]
  have hQ_split_S : ∑ v ∈ Q, w v = ∑ v ∈ P_S, w v + ∑ v ∈ X_S, w v := by
    have hPQ_sum : ∑ v ∈ P, w v + ∑ v ∈ X, w v = ∑ v ∈ Q, w v := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hPQ]
    have hP_eq : ∑ v ∈ P, w v = ∑ v ∈ P_S, w v := by
      symm
      exact Finset.sum_subset Finset.inter_subset_left fun v hvP hvNot =>
        hw_supp v fun hvS => hvNot (Finset.mem_inter.mpr ⟨hvP, hvS⟩)
    have hX_eq : ∑ v ∈ X, w v = ∑ v ∈ X_S, w v := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ X) fun v hvX hvNot =>
        le_antisymm (not_lt.mp fun hpos => hvNot (Finset.mem_filter.mpr ⟨hvX, hpos⟩)) (hw_nn v)
    linarith
  have hQ_add_SF_le_W : ∑ v ∈ Q, w v + ∑ v ∈ S_F, w v ≤ W := by
    have hQS_eq : ∑ v ∈ Q, w v = ∑ v ∈ Q ∩ S, w v := by
      symm
      exact Finset.sum_subset Finset.inter_subset_left fun v hvQ hvNot =>
        hw_supp v fun hvS => hvNot (Finset.mem_inter.mpr ⟨hvQ, hvS⟩)
    have hdisj : Disjoint (Q ∩ S) S_F := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
        ((Coverage.Digraph.mem_closedIn _).mpr (Or.inl (Finset.mem_inter.mp h1).1))
    rw [hQS_eq, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_left) fun _ _ _ => hw_nn _
  have hlift_M : ∀ (K M : Finset V), K ⊆ T → (covToHR D).asym.IsAcyclic K →
      D.IsQuasiKernelOn (F \ D.closedInOn F K) M →
      ∑ v ∈ M, w v ≤ (1 / 2 : ℝ) * ∑ v ∈ S_F, w v →
      ∑ v ∈ K, m v ≤ (1 / 2 : ℝ) * ∑ v ∈ S_F, w v := by
    intro K M hKT hK_acyc ⟨hM_sub, hM_ind, hM_abs⟩ hM_w
    let K' : Finset V := K \ (covToHR D).inNbrsOnSet F M
    obtain ⟨L, hL_sub, hL_ind, hL_abs⟩ :=
      (covToHR D).exists_kernelOn_of_asym_isAcyclic K' (hK_acyc.mono Finset.sdiff_subset)
    have hL_K : L ⊆ K := hL_sub.trans Finset.sdiff_subset
    have hM_F : M ⊆ F := hM_sub.trans Finset.sdiff_subset
    let R : Finset V := M ∪ L
    have hR_ind : D.IsIndep R := by
      intro u hu v hv hadj
      rcases Finset.mem_union.mp hu with huM | huL <;> rcases Finset.mem_union.mp hv with hvM | hvL
      · exact hM_ind u huM v hvM hadj
      · exact (Finset.mem_sdiff.mp (hM_sub huM)).2
          ((Coverage.Digraph.mem_closedInOn _).mpr
            ⟨Or.inr ⟨v, hL_K hvL, hadj⟩, hM_F huM⟩)
      · exact (Finset.mem_sdiff.mp (hL_sub huL)).2
          (Finset.mem_filter.mpr ⟨hT_sub_F (hKT (hL_K huL)), ⟨v, hvM, hadj⟩⟩)
      · exact hL_ind u huL v hvL hadj
    have hK_cov : K ⊆ D.closedInOn F R := by
      intro k hkK
      by_cases hkI : k ∈ (covToHR D).inNbrsOnSet F M
      · rcases (Finset.mem_filter.mp hkI).2 with ⟨m', hm'M, hkm⟩
        exact (Coverage.Digraph.mem_closedInOn _).mpr
          ⟨Or.inr ⟨m', Finset.mem_union_left L hm'M, hkm⟩, hT_sub_F (hKT hkK)⟩
      · have hk_cl := hL_abs (Finset.mem_sdiff.mpr ⟨hkK, hkI⟩)
        rw [covToHR_closedInOn_eq] at hk_cl
        exact (Coverage.Digraph.mem_closedInOn _).mpr
          ⟨match (Coverage.Digraph.mem_closedInOn _).mp hk_cl |>.1 with
            | Or.inl h => Or.inl (Finset.mem_union_right M h)
            | Or.inr ⟨l, hl, hkl⟩ => Or.inr ⟨l, Finset.mem_union_right M hl, hkl⟩,
            hT_sub_F (hKT hkK)⟩
    have hR_qk : D.IsQuasiKernelOn F R := by
      refine ⟨Finset.union_subset hM_F (hL_K.trans (hKT.trans hT_sub_F)), hR_ind, fun v hvF => ?_⟩
      by_cases hvB : v ∈ D.closedInOn F K
      · rcases (Coverage.Digraph.mem_closedInOn _).mp hvB with ⟨hvK | ⟨k, hkK, hvk⟩, _⟩
        · exact (Coverage.Digraph.mem_closedInOn _).mpr
            ⟨Or.inl (hK_cov hvK), hvF⟩
        · exact (Coverage.Digraph.mem_closedInOn _).mpr
            ⟨Or.inr ⟨k, hK_cov hkK, hvk⟩, hvF⟩
      · have hvRem := hM_abs (Finset.mem_sdiff.mpr ⟨hvF, hvB⟩)
        have hsub : D.closedInOn (F \ D.closedInOn F K) M ⊆ D.closedInOn F R := fun u hu => by
          rcases (Coverage.Digraph.mem_closedInOn _).mp hu with ⟨h1 | ⟨m', hm', hum⟩, huRem⟩
          · exact (Coverage.Digraph.mem_closedInOn _).mpr
              ⟨Or.inl (Finset.mem_union_left L h1), (Finset.mem_sdiff.mp huRem).1⟩
          · exact (Coverage.Digraph.mem_closedInOn _).mpr
              ⟨Or.inr ⟨m', Finset.mem_union_left L hm', hum⟩, (Finset.mem_sdiff.mp huRem).1⟩
        rcases (Coverage.Digraph.mem_closedInOn _).mp hvRem with ⟨h1 | ⟨y, hy, hvy⟩, _⟩
        · exact (Coverage.Digraph.mem_closedInOn _).mpr ⟨Or.inl (hsub h1), hvF⟩
        · exact (Coverage.Digraph.mem_closedInOn _).mpr ⟨Or.inr ⟨y, hsub hy, hvy⟩, hvF⟩
    have hK_D₀ : K ⊆ T ∩ D.closedInOn F R := fun v hv =>
      Finset.mem_inter.mpr ⟨hKT hv, hK_cov hv⟩
    have hRep := (hReplace R hR_qk).2
    have hK_m_le : ∑ v ∈ K, m v ≤ ∑ v ∈ T ∩ D.closedInOn F R, m v :=
      Finset.sum_le_sum_of_subset_of_nonneg hK_D₀ fun v _ _ => hm_nn v
    have hL_w0 : ∑ v ∈ L, w v = 0 :=
      Finset.sum_eq_zero fun v hv => hT_w_zero v (hKT (hL_K hv))
    have hR_w : ∑ v ∈ R ∩ S_F, w v ≤ ∑ v ∈ M, w v := by
      have h1 : ∑ v ∈ R ∩ S_F, w v ≤ ∑ v ∈ R, w v :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun _ _ _ => hw_nn _
      have h2 : ∑ v ∈ R, w v ≤ ∑ v ∈ M, w v + ∑ v ∈ L, w v := by
        dsimp only [R]
        have hui := Finset.sum_union_inter (s₁ := M) (s₂ := L) (f := w)
        have hnn : 0 ≤ ∑ v ∈ M ∩ L, w v := Finset.sum_nonneg fun _ _ => hw_nn _
        linarith
      linarith
    linarith [hPS_nn R]
  have hK_union' : K₁ ∪ K₂ = T := by
    ext v; have h := congrArg (v ∈ ·) hK_union; simpa using h
  refine ⟨P, ex, hPQ, hPA, hP_min, hex_spec, hT_props, hReplace, K₁, K₂, hK₁_T, hK₂_T, hK_disj, hK_union',
    hK₁_acyc, hK₂_acyc, hXS_le_2SF,
    fun hSF0 => by
      have hnn : 0 ≤ ∑ v ∈ X_S, w v := Finset.sum_nonneg fun _ _ => hw_nn _
      linarith,
    fun hPS0 => by linarith,
    fun hPS0 ⟨M₁, hM₁, hw₁⟩ ⟨M₂, hM₂, hw₂⟩ => by
      have h1 := hlift_M K₁ M₁ hK₁_T hK₁_acyc hM₁ hw₁
      have h2 := hlift_M K₂ M₂ hK₂_T hK₂_acyc hM₂ hw₂
      have hsplit : ∑ v ∈ K₁, m v + ∑ v ∈ K₂, m v = ∑ v ∈ T, m v := by
        rw [← Finset.sum_union hK_disj]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; have h := congrArg (v ∈ ·) hK_union; simpa using h
      linarith⟩

/-- **Helium B4 Theorem 2 Direct Corollary (`QR₇`-free `2/3` bound for source-supported weights):**
If `D` is finite loopless sink-free with `Δ⁻(D) ≤ 4`, `w ≥ 0` is supported on a set `S` of sources
(`d⁻(s) = 0`, automatically independent!), and `Q` is a minimum-weight quasi-kernel of `D`, then
`∑ v ∈ Q, w v ≤ (2 / 3) * ∑ v ∈ S, w v`. -/
theorem deltaIn_le_four_no_pred_wQ_le_two_thirds {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 4)
    (S : Finset V) (w : V → ℝ) (hw_nn : ∀ v : V, 0 ≤ w v) (hw_supp : ∀ v : V, v ∉ S → w v = 0)
    (hsrc : ∀ s ∈ S, ∀ u : V, ¬ D.adj u s)
    (Q : Finset V) (hQ : D.IsQuasiKernel Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel Q' → ∑ v ∈ Q, w v ≤ ∑ v ∈ Q', w v) :
    ∑ v ∈ Q, w v ≤ (2 / 3 : ℝ) * ∑ v ∈ S, w v := by
  have hS_ind : D.IsIndep S := fun u _ v hv hadj => hsrc v hv u hadj
  obtain ⟨P, _, _, _, hP_min, _, _, _, _, _, _, _, _, _, _, _, _, _, h23, _⟩ :=
    deltaIn_le_four_extraPredecessor_theorem D hsf hΔ S hS_ind w hw_nn hw_supp Q hQ hQ_min
  have hPS_empty : P ∩ S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpP, hpS⟩
    obtain ⟨a, _, hap, _⟩ := hP_min p hpP
    exact hsrc p hpS a hap
  apply h23
  rw [hPS_empty, Finset.sum_empty]

end FractionalCoverageAndTournaments

end DATG.Targets.ES.AsymmetricIndegreeEight

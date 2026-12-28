/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.CH.FlagSOSCertData
import DATG.Targets.CH.BallGrowthAndSpectral
import DATG.Targets.CH.SignedInverseAndStability
import DATG.Targets.CH.V2Strike
import DATG.Targets.CH
import DATG.Core.FlagSOS
import DATG.Core.EntropicLLL
import DATG.Core.MatroidIntersection
import DATG.Core.LayeredGirth
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# DATG.Targets.CH.FlagSOSCerts — Paper 4 Flag-SOS Breakthroughs, Helium B1 Vacuity, Neon #36 Circulant LP Closed Forms, Layered-Power Flag-SOS Bounds, & `Fin 25` `SNC(3)` Obstruction

Formalizes all Flag-SOS, Shearer-vacuity, circulant-LP, layered-power inheritance, and finite
`SNC(3)` obstruction theorems with pure-kernel `decide +kernel` verification (zero proof holes,
zero native evaluation, strictly standard axioms `[propext, Classical.choice, Quot.sound]`):

1. **`ch_q3_69_200` & `cert_ch3_m5` (`200 * r ≤ 69 * |V|` at `q = 3`, Paper 4 / Helium B2):**
   Exact-rational `DATG.Core.FlagSOS.FlagSOSCert ℚ 5` (`6` integer Gram blocks `[27,24,22,21,22,20]`
   and `S₃`-symmetrized degree-4 multipliers over all `317` canonical `C₃`-free `5`-digraphs) +
   lexicographic blow-up error elimination proving unconditional `200 * r ≤ 69 * |V|` (`0.345`,
   beating HKN 2017 `0.3465`).

2. **`cert_mix_43_infeasible` & `cert_mix_128_infeasible` (Two-Radius Nested-Ball `M = 4` Engine):**
   Self-contained exact-integer two-relation Flag-SOS engine with lexicographic blow-up elimination
   proving infeasibility of `(337/1000, 364/1000)` (`CERT_MIX_43`) and `(301/1000, 369/1000)`
   (`CERT_MIX_128`) on all valid nested-ball pairs `(R₁, R₂)`.

3. **`ch_allQ_three_fourths_universal` (Zero-Gap All-`q` `3 * q * r ≤ 4 * |V|` for ALL `q ≥ 2`):**
   Unconditional `3 * q * r ≤ 4 * |V|` for EVERY `q ≥ 2` and EVERY nonempty finite `QFree D q`
   digraph (combining `q = 2..17` 2-ball, `q = 18..120` via `CERT_CH3_M5` + `CERT_MIX_43` +
   exact 2-ball `minN43`, and `q ≥ 121` via `exp(-80/183)` + `CERT_CH3_M5`).

4. **`ch_allQ_32_25_high_q` (`25 * q * r ≤ 32 * |V|` for ALL `q ≥ 5800`):**
   Shatters the `4 / (3 q)` (`κ = 1/3`) wall for all `q ≥ 5800` via `CERT_MIX_128` at radii
   `k₁ = ⌊7q/25⌋`, `k₂ = ⌊(q - k₁)/2⌋` (`1.28 / q`, effective `κ = 9/25 = 0.360 > 1/3`).

5. **`shearer_polymatroid_hcontract_vacuous`, `shearer_polymatroid_hcontract_vacuous_real`,
   `shearer_polymatroid_subset_dominance_real`, & `hcontract_real_infeasible_iff_exists_columnwise_dual`
   (Helium B1 Theorem 1 & Real-Weight Positive-Slack / Columnwise Minimax Extensions):**
   Universal vacuity and exact positive-slack dominance identity of the naive polymatroid–Shearer
   `hcontract` inequality for both integer weights (unit gap `b_w(S) ≥ 1`) and arbitrary nonnegative
   real weights (strict positive slack `b_w(S) > 0`, plus `Fin 3` unit-gap separation witness),
   hypothesis-free subset dominance (dropping unused `hTne`/`hTprop`), and the exact columnwise
   von Neumann minimax / Farkas alternative.

6. **`circulant_replacement_lp_closed_form` (Neon #36 Theorem 2A):**
   Exact shore replacement-LP closed forms on `I(qd + 1, d)` for all `q ≥ 3, d ≥ 1` (forward-ball
   deletion, forward-ball retention, cooperative shortest `(q + 1)`-cycle shore with double
   receivers, and equality-shore rigidity on exact weighted `CH(q)` extremizers).

7. **`layered_power_flagSOS_three_fourths`, `layered_power_flagSOS_sixtyNine_twoHundredths`,
   & `layered_power_flagSOS_twentyFive_thirtyTwo` (Layered-Power Inherited Flag-SOS Bounds):**
   Bridges `DATG.Core.LayeredGirth.digraphPower` directly to the Flag-SOS density engine to inherit
   simultaneous upper bounds on punctured `t`-step out-balls `r_t = min_v |B_t^+(v) \ {v}|` across
   all radii (`3 * s * r_t ≤ 4 * |V|`, `200 * r_t ≤ 69 * |V|` for `3 * t ≤ q`, `25 * s * r_t ≤ 32 * |V|`
   for `5800 ≤ s`, plus two-radius nested-ball and oriented average-ball bounds).

8. **`obstr25SNC3` & `obstr25SNC3_witness` (`Fin 25` `δ⁺ = 4` `SNC(3)` Obstruction Witness):**
   Explicit strongly connected, oriented, `QFree(3)` digraph on `Fin 25` with minimum out-degree
   `δ⁺ = 4` attained at `0` and exact distance shells `|N¹(0)| = 4`, `|N²(0)| = 4`, `|N³(0)| = 3`
   (`|B_3^+(0) \ B_1^+(0)| = 7 < 8 = 2 * d⁺(0)`), establishing the sharp `δ⁺ ≤ 3` vs `δ⁺ = 4`
   local threshold for unweighted `SNC(3)`.
-/

namespace DATG.Targets.CH.FlagSOSCerts

open Finset Matrix
open scoped BigOperators Classical

/-! ## Section 1: Pure-`Nat` Gram Unpacking & `CERT_CH3_M5` (`200 * r ≤ 69 * |V|`) -/

section CertCH3M5

open DATG.Core.Coverage
open DATG.Core.FlagSOS
open DATG.Core.GaloisResidual (IsOriented isOriented_of_qFree)
open DATG.Targets.CH.BallGrowthAndSpectral
open DATG.Targets.CH.FlagSOSCertData

private lemma sumNat_eq_fin_sum :
    ∀ (n : ℕ) (l : List ℕ), l.length = n → sumNat l = ∑ k : Fin n, l.getD k.val 0
  | 0, [], _ => rfl
  | _ + 1, [], h => by simp at h
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: tl, h => by
    have htl : tl.length = n := by simpa using h
    rw [Fin.sum_univ_succ]
    simp only [sumNat, List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
    rw [sumNat_eq_fin_sum n tl htl]

private lemma dotNat_eq_fin_sum :
    ∀ (n : ℕ) (l₁ l₂ : List ℕ), l₁.length = n → l₂.length = n →
      dotNat l₁ l₂ = ∑ k : Fin n, l₁.getD k.val 0 * l₂.getD k.val 0
  | 0, [], [], _, _ => rfl
  | 0, _ :: _, _, h, _ => by simp at h
  | 0, _, _ :: _, _, h => by simp at h
  | _ + 1, [], _, h, _ => by simp at h
  | _ + 1, _, [], _, h => by simp at h
  | n + 1, a :: t₁, b :: t₂, h₁, h₂ => by
    have ht₁ : t₁.length = n := by simpa using h₁
    have ht₂ : t₂.length = n := by simpa using h₂
    rw [Fin.sum_univ_succ]
    simp only [dotNat, List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
    rw [dotNat_eq_fin_sum n t₁ t₂ ht₁ ht₂]

private lemma getD_mem_of_lt {α : Type*} :
    ∀ (l : List α) (d : α) {i : ℕ}, i < l.length → l.getD i d ∈ l
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => by simp
  | _ :: tl, d, i + 1, h => List.mem_cons_of_mem _ (getD_mem_of_lt tl d (by simpa using h))

private lemma list_sum_eq_fin_sum {α : Type*} [AddCommMonoid α] :
    ∀ (L : List α), L.sum = ∑ i : Fin L.length, L[i.val]
  | [] => by simp
  | a :: tl => by
      change a + tl.sum = ∑ i : Fin (tl.length + 1), (a :: tl)[i.val]
      rw [Fin.sum_univ_succ, list_sum_eq_fin_sum tl]
      rfl

private lemma list_foldl_congr {α β : Type*} (l : List α) {f g : β → α → β} (init : β)
    (hfg : ∀ b a, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih => simp only [List.foldl_cons, hfg, ih]

private lemma list_sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ]
    (l : List α) (f : α → List β) (g : β → γ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Generic pure-`Nat` Gram unpacking for any `27 × 27` block certified by `checkNatGram27`. -/
private lemma checkNatGram27_spec {rt B QB : ℕ} {rCols : List (List ℕ)}
    {qFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hchk : checkNatGram27 rt B QB rCols qFn = true) :
    (∀ i j : Fin 27,
      (qFn (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
           (j.val / 9) ((j.val / 3) % 3) (j.val % 3) : ℤ) - (QB : ℤ) =
        ∑ k : Fin rt,
          (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
          (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ))) ∧
    (∀ a0 a1 a2 b0 b1 b2 : ℕ, a0 < 3 → a1 < 3 → a2 < 3 → b0 < 3 → b1 < 3 → b2 < 3 →
      qFn a0 a1 a2 b0 b1 b2 = qFn b0 b1 b2 a0 a1 a2) := by
  unfold checkNatGram27 at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨hlen27, hcolLens⟩, hrows⟩
  have hlen_i : ∀ i : ℕ, i < 27 → (rCols.getD i []).length = rt := fun i hi => by
    have hmem : rCols.getD i [] ∈ rCols := getD_mem_of_lt rCols [] (by omega)
    exact Nat.beq_eq.mp (List.all_eq_true.mp hcolLens _ hmem)
  have hle_pair : ∀ i j : ℕ, i < 27 → j < 27 → i ≤ j →
      dotNat (rCols.getD i []) (rCols.getD j []) + rt * B * B + QB =
        qFn (i / 9) ((i / 3) % 3) (i % 3) (j / 9) ((j / 3) % 3) (j % 3) +
          B * (sumNat (rCols.getD i []) + sumNat (rCols.getD j [])) ∧
      qFn (i / 9) ((i / 3) % 3) (i % 3) (j / 9) ((j / 3) % 3) (j % 3) =
        qFn (j / 9) ((j / 3) % 3) (j % 3) (i / 9) ((i / 3) % 3) (i % 3) := by
    intro i j hi hj hij
    have hr := List.all_eq_true.mp hrows i (List.mem_range.mpr hi)
    have hdj := List.all_eq_true.mp hr (j - i) (List.mem_range.mpr (by omega))
    have hadd : i + (j - i) = j := by omega
    simp only [hadd, Bool.and_eq_true, Nat.beq_eq] at hdj
    exact hdj
  have hsym : ∀ i j : ℕ, i < 27 → j < 27 →
      qFn (i / 9) ((i / 3) % 3) (i % 3) (j / 9) ((j / 3) % 3) (j % 3) =
        qFn (j / 9) ((j / 3) % 3) (j % 3) (i / 9) ((i / 3) % 3) (i % 3) := by
    intro i j hi hj
    rcases le_total i j with hij | hji
    · exact (hle_pair i j hi hj hij).2
    · exact (hle_pair j i hj hi hji).2.symm
  have hgram_le : ∀ i j : Fin 27, i.val ≤ j.val →
      (qFn (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
           (j.val / 9) ((j.val / 3) % 3) (j.val % 3) : ℤ) - (QB : ℤ) =
        ∑ k : Fin rt,
          (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
          (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ)) := by
    intro i j hij
    have heq := (hle_pair i.val j.val i.isLt j.isLt hij).1
    have hci := hlen_i i.val i.isLt
    have hcj := hlen_i j.val j.isLt
    have hdot := dotNat_eq_fin_sum rt (rCols.getD i.val []) (rCols.getD j.val []) hci hcj
    have hsi := sumNat_eq_fin_sum rt (rCols.getD i.val []) hci
    have hsj := sumNat_eq_fin_sum rt (rCols.getD j.val []) hcj
    rw [hdot, hsi, hsj] at heq
    have hcast : (∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ) *
        ((rCols.getD j.val []).getD k.val 0 : ℤ)) + (rt : ℤ) * (B : ℤ) * (B : ℤ) + (QB : ℤ) =
        (qFn (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
             (j.val / 9) ((j.val / 3) % 3) (j.val % 3) : ℤ) +
        (B : ℤ) * ((∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ)) +
                   (∑ k : Fin rt, ((rCols.getD j.val []).getD k.val 0 : ℤ))) := by
      exact_mod_cast heq
    have hexp : ∑ k : Fin rt,
        (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
        (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ)) =
        (∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ) *
          ((rCols.getD j.val []).getD k.val 0 : ℤ)) -
        (B : ℤ) * (∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ)) -
        (B : ℤ) * (∑ k : Fin rt, ((rCols.getD j.val []).getD k.val 0 : ℤ)) +
        (rt : ℤ) * (B : ℤ) * (B : ℤ) := by
      have hterm : ∀ k : Fin rt,
          (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
          (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ)) =
          ((rCols.getD i.val []).getD k.val 0 : ℤ) * ((rCols.getD j.val []).getD k.val 0 : ℤ) -
          (B : ℤ) * ((rCols.getD i.val []).getD k.val 0 : ℤ) -
          (B : ℤ) * ((rCols.getD j.val []).getD k.val 0 : ℤ) + (B : ℤ) * (B : ℤ) :=
        fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith only [hcast, hexp]
  refine ⟨fun i j => ?_, fun a0 a1 a2 b0 b1 b2 ha0 ha1 ha2 hb0 hb1 hb2 => ?_⟩
  · rcases le_total i.val j.val with hij | hji
    · exact hgram_le i j hij
    · rw [hsym i.val j.val i.isLt j.isLt, hgram_le j i hji]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · let i := 9 * a0 + 3 * a1 + a2
    let j := 9 * b0 + 3 * b1 + b2
    have h := hsym i j (by omega) (by omega)
    have ha : i / 9 = a0 ∧ (i / 3) % 3 = a1 ∧ i % 3 = a2 := ⟨by omega, by omega, by omega⟩
    have hb : j / 9 = b0 ∧ (j / 3) % 3 = b1 ∧ j % 3 = b2 := ⟨by omega, by omega, by omega⟩
    simpa [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2] using h

private def edgeSt {m : ℕ} (H : FinDigraph m) (i j : Fin m) : ℕ :=
  if H.adj i j then 1 else if H.adj j i then 2 else 0

private lemma edgeSt_lt_three {m : ℕ} (H : FinDigraph m) (i j : Fin m) : edgeSt H i j < 3 := by
  unfold edgeSt; split_ifs <;> omega

private lemma edgeSt_flip {m : ℕ} {H : FinDigraph m} (hOr : IsOriented H.toDigraph) (i j : Fin m) :
    edgeSt H j i = flip3 (edgeSt H i j) := by
  have hnot : ¬ (H.adj i j = true ∧ H.adj j i = true) := fun ⟨h1, h2⟩ => hOr i j h1 h2
  cases h1 : H.adj i j <;> cases h2 : H.adj j i <;> simp_all [edgeSt, flip3]

private def mkFin3T (t01 t02 t12 : ℕ) : FinDigraph 3 where
  adj i j :=
    match i.val, j.val with
    | 0, 1 => t01 == 1 | 1, 0 => t01 == 2
    | 0, 2 => t02 == 1 | 2, 0 => t02 == 2
    | 1, 2 => t12 == 1 | 2, 1 => t12 == 2
    | _, _ => false
  loopless i := by fin_cases i <;> rfl

private def mkFin4F (t01 t02 t12 r0 r1 r2 : ℕ) : FinDigraph 4 where
  adj i j :=
    match i.val, j.val with
    | 0, 1 => t01 == 1 | 1, 0 => t01 == 2
    | 0, 2 => t02 == 1 | 2, 0 => t02 == 2
    | 1, 2 => t12 == 1 | 2, 1 => t12 == 2
    | 0, 3 => r0 == 1 | 3, 0 => r0 == 2
    | 1, 3 => r1 == 1 | 3, 1 => r1 == 2
    | 2, 3 => r2 == 1 | 3, 2 => r2 == 2
    | _, _ => false
  loopless i := by fin_cases i <;> rfl

private def m5Flag (t01 t02 t12 : ℕ) (i : Fin 27) : Flag (by decide : 3 ≤ 4) (mkFin3T t01 t02 t12) where
  graph := mkFin4F t01 t02 t12 (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
  extends_type a b := by fin_cases a <;> fin_cases b <;> rfl

/-- Parameterized `FlagBlock ℚ 5` for `CERT_CH3_M5` (`k = 3, m = 4`, padded to `27` flags,
pure integer Gram factor `R` with uniform weight `1 / 64`). -/
def m5Block (t01 t02 t12 rt : ℕ) (rCols : List (List ℕ)) : FlagBlock ℚ 5 where
  k := 3
  m := 4
  r := 27
  s := rt
  hk := by decide
  hM := by decide
  typeGraph := mkFin3T t01 t02 t12
  basis := m5Flag t01 t02 t12
  factor := Matrix.of fun k i => ((((rCols.getD i.val []).getD k.val 0 : ℤ) - (m5B : ℤ)) : ℚ)
  weights := fun _ => (1 : ℚ) / 64
  weights_nonneg _ := by positivity

private lemma gramMat_ldlt_entry {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℚ) (w : Fin s → ℚ)
    (i j : Fin r) :
    (Mᵀ * Matrix.diagonal w * M) i j = ∑ k : Fin s, w k * M k i * M k j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun a _ hak => by simp [hak]) (fun h => (h (Finset.mem_univ k)).elim)]
  simp only [ite_true]; ring

private lemma m5Block_gramMat {t01 t02 t12 rt : ℕ} {rCols : List (List ℕ)}
    {qFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hchk : checkNatGram27 rt m5B m5QB rCols qFn = true) (i j : Fin 27) :
    (m5Block t01 t02 t12 rt rCols).gramMat i j =
      ((qFn (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
            (j.val / 9) ((j.val / 3) % 3) (j.val % 3) : ℚ) - (m5QB : ℚ)) / 64 := by
  have hspec := (checkNatGram27_spec hchk).1 i j
  rw [FlagBlock.gramMat]
  change ((Matrix.of fun (k : Fin rt) (i : Fin 27) =>
      ((((rCols.getD i.val []).getD k.val 0 : ℤ) - (m5B : ℤ)) : ℚ))ᵀ *
    Matrix.diagonal (fun _ : Fin rt => (1 : ℚ) / 64) *
    (Matrix.of fun (k : Fin rt) (i : Fin 27) =>
      ((((rCols.getD i.val []).getD k.val 0 : ℤ) - (m5B : ℤ)) : ℚ))) i j = _
  rw [gramMat_ldlt_entry]
  dsimp only [Matrix.of_apply]
  have hcast : ((qFn (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
      (j.val / 9) ((j.val / 3) % 3) (j.val % 3) : ℚ) - (m5QB : ℚ)) =
      ∑ k : Fin rt,
        ((((rCols.getD i.val []).getD k.val 0 : ℤ) - (m5B : ℤ)) : ℚ) *
        ((((rCols.getD j.val []).getD k.val 0 : ℤ) - (m5B : ℤ)) : ℚ) := by
    have hq := congr_arg (Int.cast (R := ℚ)) hspec
    push_cast at hq
    exact hq
  rw [hcast, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma m5_emb_iff_edgeSt {H : FinDigraph 5} (hOr : IsOriented H.toDigraph)
    (t01 t02 t12 r0 r1 r2 : ℕ)
    (ht01 : t01 < 3) (ht02 : t02 < 3) (ht12 : t12 < 3)
    (hr0 : r0 < 3) (hr1 : r1 < 3) (hr2 : r2 < 3)
    (a b c d : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsInducedEmb (mkFin4F t01 t02 t12 r0 r1 r2).toDigraph H.toDigraph ![a, b, c, d] ↔
      edgeSt H a b = t01 ∧ edgeSt H a c = t02 ∧ edgeSt H b c = t12 ∧
      edgeSt H a d = r0 ∧ edgeSt H b d = r1 ∧ edgeSt H c d = r2 := by
  have hst : ∀ (x y : Fin 5) (r : ℕ) (_ : r < 3),
      (H.adj x y = (r == 1) ∧ H.adj y x = (r == 2)) ↔ edgeSt H x y = r := by
    intro x y r hr
    have hnot : ¬ (H.adj x y = true ∧ H.adj y x = true) := fun ⟨h1, h2⟩ => hOr x y h1 h2
    cases hxy : H.adj x y <;> cases hyx : H.adj y x <;> interval_cases r <;>
      simp_all [edgeSt]
  constructor
  · rintro ⟨_, h⟩
    have hpair : ∀ u v : Fin 4,
        (mkFin4F t01 t02 t12 r0 r1 r2).adj u v = H.adj (![a, b, c, d] u) (![a, b, c, d] v) :=
      fun u v => Bool.eq_iff_iff.mpr (h u v)
    refine ⟨(hst a b t01 ht01).mp ⟨(hpair 0 1).symm, (hpair 1 0).symm⟩,
      (hst a c t02 ht02).mp ⟨(hpair 0 2).symm, (hpair 2 0).symm⟩,
      (hst b c t12 ht12).mp ⟨(hpair 1 2).symm, (hpair 2 1).symm⟩,
      (hst a d r0 hr0).mp ⟨(hpair 0 3).symm, (hpair 3 0).symm⟩,
      (hst b d r1 hr1).mp ⟨(hpair 1 3).symm, (hpair 3 1).symm⟩,
      (hst c d r2 hr2).mp ⟨(hpair 2 3).symm, (hpair 3 2).symm⟩⟩
  · rintro ⟨e01, e02, e12, e03, e13, e23⟩
    have ⟨h01, h10⟩ := (hst a b t01 ht01).mpr e01
    have ⟨h02, h20⟩ := (hst a c t02 ht02).mpr e02
    have ⟨h12, h21⟩ := (hst b c t12 ht12).mpr e12
    have ⟨h03, h30⟩ := (hst a d r0 hr0).mpr e03
    have ⟨h13, h31⟩ := (hst b d r1 hr1).mpr e13
    have ⟨h23, h32⟩ := (hst c d r2 hr2).mpr e23
    refine ⟨by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [mkFin4F, FinDigraph.toDigraph, H.loopless,
        h01, h10, h02, h20, h12, h21, h03, h30, h13, h31, h23, h32]

private lemma m5Block_coeff_eq {t01 t02 t12 rt : ℕ} {rCols : List (List ℕ)}
    {qFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (ht01 : t01 < 3) (ht02 : t02 < 3) (ht12 : t12 < 3)
    (hchk : checkNatGram27 rt m5B m5QB rCols qFn = true)
    {H : FinDigraph 5} (hOr : IsOriented H.toDigraph) :
    (m5Block t01 t02 t12 rt rCols).blockCoeff H = (120 * 64 : ℚ)⁻¹ *
      ∑ f : Fin 5 ↪ Fin 5,
        if edgeSt H (f 0) (f 1) = t01 ∧ edgeSt H (f 0) (f 2) = t02 ∧ edgeSt H (f 1) (f 2) = t12 then
          ((qFn (edgeSt H (f 0) (f 3)) (edgeSt H (f 1) (f 3)) (edgeSt H (f 2) (f 3))
                (edgeSt H (f 0) (f 4)) (edgeSt H (f 1) (f 4)) (edgeSt H (f 2) (f 4)) : ℚ) -
            (m5QB : ℚ))
        else 0 := by
  let B := m5Block t01 t02 t12 rt rCols
  change B.blockCoeff H = _
  rw [B.blockCoeff_eq_perm_sum (by decide : 4 + (4 - 3) = 5) H]
  rw [show Nat.factorial 5 = 120 by norm_num]
  rw [show ((120 * 64 : ℚ)⁻¹) = (120 : ℚ)⁻¹ * (64 : ℚ)⁻¹ by norm_num, mul_assoc]
  congr 1
  trans ∑ i : Fin B.r, ∑ j : Fin B.r, (64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5,
      if edgeSt H (f 0) (f 1) = t01 ∧ edgeSt H (f 0) (f 2) = t02 ∧ edgeSt H (f 1) (f 2) = t12 ∧
         9 * edgeSt H (f 0) (f 3) + 3 * edgeSt H (f 1) (f 3) + edgeSt H (f 2) (f 3) = i.val ∧
         9 * edgeSt H (f 0) (f 4) + 3 * edgeSt H (f 1) (f 4) + edgeSt H (f 2) (f 4) = j.val
      then ((qFn (i.val / 9) ((i.val / 3) % 3) (i.val % 3)
                 (j.val / 9) ((j.val / 3) % 3) (j.val % 3) : ℚ) - (m5QB : ℚ)) else 0
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hgm := m5Block_gramMat (t01 := t01) (t02 := t02) (t12 := t12) hchk i j
    change B.gramMat i j = _ at hgm
    rw [hgm, div_eq_inv_mul, mul_assoc]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2; congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hf1 : (fun a : Fin B.m => f ⟨(jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) a).val,
        (jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) a).isLt⟩) = ![f 0, f 1, f 2, f 3] :=
      funext fun a => by fin_cases a <;> rfl
    have hf2 : (fun a : Fin B.m => f ⟨(jointIncl₂ (k := B.k) (m₁ := B.m) (m₂ := B.m) B.hk a).val,
        (jointIncl₂ (k := B.k) (m₁ := B.m) (m₂ := B.m) B.hk a).isLt⟩) = ![f 0, f 1, f 2, f 4] :=
      funext fun a => by fin_cases a <;> rfl
    rw [hf1, hf2]
    change (IsInducedEmb (mkFin4F t01 t02 t12 (i.val / 9) ((i.val / 3) % 3) (i.val % 3)).toDigraph H.toDigraph
        ![f 0, f 1, f 2, f 3] ∧
      IsInducedEmb (mkFin4F t01 t02 t12 (j.val / 9) ((j.val / 3) % 3) (j.val % 3)).toDigraph H.toDigraph
        ![f 0, f 1, f 2, f 4]) ↔ _
    have hi27 : i.val < 27 := i.isLt; have hj27 : j.val < 27 := j.isLt
    rw [m5_emb_iff_edgeSt hOr t01 t02 t12 _ _ _ ht01 ht02 ht12 (by omega) (by omega) (by omega)
        _ _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide)),
      m5_emb_iff_edgeSt hOr t01 t02 t12 _ _ _ ht01 ht02 ht12 (by omega) (by omega) (by omega)
        _ _ _ _ (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))]
    have h1 := edgeSt_lt_three H (f 0) (f 3); have h2 := edgeSt_lt_three H (f 1) (f 3)
    have h3 := edgeSt_lt_three H (f 2) (f 3); have h4 := edgeSt_lt_three H (f 0) (f 4)
    have h5 := edgeSt_lt_three H (f 1) (f 4); have h6 := edgeSt_lt_three H (f 2) (f 4)
    constructor
    · rintro ⟨⟨a1, a2, a3, b1, b2, b3⟩, ⟨_, _, _, c1, c2, c3⟩⟩
      exact ⟨a1, a2, a3, by omega, by omega⟩
    · rintro ⟨a1, a2, a3, b, c⟩
      exact ⟨⟨a1, a2, a3, by omega, by omega, by omega⟩, ⟨a1, a2, a3, by omega, by omega, by omega⟩⟩
  · simp_rw [← Finset.mul_sum]
    congr 1
    change (∑ i : Fin 27, ∑ j : Fin 27, ∑ f : Fin 5 ↪ Fin 5, _) = _
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases ht : edgeSt H (f 0) (f 1) = t01 ∧ edgeSt H (f 0) (f 2) = t02 ∧ edgeSt H (f 1) (f 2) = t12
    · simp only [ht.1, ht.2.1, ht.2.2, true_and, ite_true]
      have h1 := edgeSt_lt_three H (f 0) (f 3); have h2 := edgeSt_lt_three H (f 1) (f 3)
      have h3 := edgeSt_lt_three H (f 2) (f 3); have h4 := edgeSt_lt_three H (f 0) (f 4)
      have h5 := edgeSt_lt_three H (f 1) (f 4); have h6 := edgeSt_lt_three H (f 2) (f 4)
      let i0 : Fin 27 := ⟨9 * edgeSt H (f 0) (f 3) + 3 * edgeSt H (f 1) (f 3) + edgeSt H (f 2) (f 3), by omega⟩
      let j0 : Fin 27 := ⟨9 * edgeSt H (f 0) (f 4) + 3 * edgeSt H (f 1) (f 4) + edgeSt H (f 2) (f 4), by omega⟩
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · have hi0 : i0.val / 9 = edgeSt H (f 0) (f 3) ∧ (i0.val / 3) % 3 = edgeSt H (f 1) (f 3) ∧
              i0.val % 3 = edgeSt H (f 2) (f 3) :=
            ⟨by dsimp only [i0]; omega, by dsimp only [i0]; omega, by dsimp only [i0]; omega⟩
          have hj0 : j0.val / 9 = edgeSt H (f 0) (f 4) ∧ (j0.val / 3) % 3 = edgeSt H (f 1) (f 4) ∧
              j0.val % 3 = edgeSt H (f 2) (f 4) :=
            ⟨by dsimp only [j0]; omega, by dsimp only [j0]; omega, by dsimp only [j0]; omega⟩
          simp [i0, j0, hi0.1, hi0.2.1, hi0.2.2, hj0.1, hj0.2.1, hj0.2.2]
        · intro j _ hj; simp only [ite_eq_right_iff]; rintro ⟨_, h⟩; exact (hj (Fin.ext h.symm)).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [ite_eq_right_iff]; rintro ⟨h, _⟩; exact (hi (Fin.ext h.symm)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hnot : ∀ i j : Fin 27,
          ¬ (edgeSt H (f 0) (f 1) = t01 ∧ edgeSt H (f 0) (f 2) = t02 ∧ edgeSt H (f 1) (f 2) = t12 ∧
             9 * edgeSt H (f 0) (f 3) + 3 * edgeSt H (f 1) (f 3) + edgeSt H (f 2) (f 3) = i.val ∧
             9 * edgeSt H (f 0) (f 4) + 3 * edgeSt H (f 1) (f 4) + edgeSt H (f 2) (f 4) = j.val) :=
        fun _ _ h => ht ⟨h.1, h.2.1, h.2.2.1⟩
      simp [ht, hnot]

/-- Target density function for `CERT_CH3_M5` (`200 * r ≤ 69 * |V|`), using the `S₃`-symmetrized
degree-4 multipliers `m5LamSym`. -/
noncomputable def m5TargetFn (H : FinDigraph 5) : ℚ :=
  ((120 * 200 * 64 * 6 : ℚ)⁻¹) * ∑ f : Fin 5 ↪ Fin 5,
    (m5LamSym (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 0) (f 3))
              (edgeSt H (f 1) (f 2)) (edgeSt H (f 1) (f 3)) (edgeSt H (f 2) (f 3)) : ℚ) *
      (if H.adj (f 0) (f 4) then -131 else 69)

-- Pure-kernel list-of-permutations bijection helpers for `Fin 5 ↪ Fin 5`.
private def isPerm5Tuple (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, b, c, d, e) := p
  a < 5 && b < 5 && c < 5 && d < 5 && e < 5 &&
  a != b && a != c && a != d && a != e &&
  b != c && b != d && b != e && c != d && c != e && d != e

private def m5PermsFromTriples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  m5Triples60.flatMap fun (a, b, c, d, e) => [(a, b, c, d, e), (a, b, c, e, d)]

private def m5PermsFromPairs : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  m5Pairs20.flatMap fun (a, b, c, d, e) =>
    [(a, b, c, d, e), (a, b, d, c, e), (a, c, b, d, e),
     (a, c, d, b, e), (a, d, b, c, e), (a, d, c, b, e)]

private lemma m5PermsFromTriples_ok :
    m5PermsFromTriples.length = 120 ∧ m5PermsFromTriples.Nodup ∧
      m5PermsFromTriples.all isPerm5Tuple = true := by decide +kernel

private lemma m5PermsFromPairs_ok :
    m5PermsFromPairs.length = 120 ∧ m5PermsFromPairs.Nodup ∧
      m5PermsFromPairs.all isPerm5Tuple = true := by decide +kernel

private lemma m5PermsNonId_valid :
    m5PermsNonId.all isPerm5Tuple = true := by decide +kernel

private lemma m5Pairs20_lt5 :
    m5Pairs20.all (fun (a, b, c, d, e) => a < 5 && b < 5 && c < 5 && d < 5 && e < 5) = true := by decide +kernel

private theorem isPerm5Tuple_unpack (p : ℕ × ℕ × ℕ × ℕ × ℕ) (hp : isPerm5Tuple p = true) :
    p.1 < 5 ∧ p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2.1 < 5 ∧ p.2.2.2.2 < 5 ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2.1 ∧ p.1 ≠ p.2.2.2.2 ∧
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2.1 ∧ p.2.1 ≠ p.2.2.2.2 ∧
    p.2.2.1 ≠ p.2.2.2.1 ∧ p.2.2.1 ≠ p.2.2.2.2 ∧ p.2.2.2.1 ≠ p.2.2.2.2 := by
  rcases p with ⟨a, b, c, d, e⟩
  simp only [isPerm5Tuple, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
  exact ⟨hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

private theorem perm5Fn_inj (p : ℕ × ℕ × ℕ × ℕ × ℕ) (hp : isPerm5Tuple p = true) :
    Function.Injective (fun i : Fin 5 => match i.val with
      | 0 => (⟨p.1, (isPerm5Tuple_unpack p hp).1⟩ : Fin 5)
      | 1 => ⟨p.2.1, (isPerm5Tuple_unpack p hp).2.1⟩
      | 2 => ⟨p.2.2.1, (isPerm5Tuple_unpack p hp).2.2.1⟩
      | 3 => ⟨p.2.2.2.1, (isPerm5Tuple_unpack p hp).2.2.2.1⟩
      | _ => ⟨p.2.2.2.2, (isPerm5Tuple_unpack p hp).2.2.2.2.1⟩) := by
  have h := isPerm5Tuple_unpack p hp
  rcases h with ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  intro i j hij
  have hv := congr_arg Fin.val hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (show p.1 = p.2.1 from hv) h1
  · exact absurd (show p.1 = p.2.2.1 from hv) h2
  · exact absurd (show p.1 = p.2.2.2.1 from hv) h3
  · exact absurd (show p.1 = p.2.2.2.2 from hv) h4
  · exact absurd (show p.2.1 = p.1 from hv) h1.symm
  · rfl
  · exact absurd (show p.2.1 = p.2.2.1 from hv) h5
  · exact absurd (show p.2.1 = p.2.2.2.1 from hv) h6
  · exact absurd (show p.2.1 = p.2.2.2.2 from hv) h7
  · exact absurd (show p.2.2.1 = p.1 from hv) h2.symm
  · exact absurd (show p.2.2.1 = p.2.1 from hv) h5.symm
  · rfl
  · exact absurd (show p.2.2.1 = p.2.2.2.1 from hv) h8
  · exact absurd (show p.2.2.1 = p.2.2.2.2 from hv) h9
  · exact absurd (show p.2.2.2.1 = p.1 from hv) h3.symm
  · exact absurd (show p.2.2.2.1 = p.2.1 from hv) h6.symm
  · exact absurd (show p.2.2.2.1 = p.2.2.1 from hv) h8.symm
  · rfl
  · exact absurd (show p.2.2.2.1 = p.2.2.2.2 from hv) h10
  · exact absurd (show p.2.2.2.2 = p.1 from hv) h4.symm
  · exact absurd (show p.2.2.2.2 = p.2.1 from hv) h7.symm
  · exact absurd (show p.2.2.2.2 = p.2.2.1 from hv) h9.symm
  · exact absurd (show p.2.2.2.2 = p.2.2.2.1 from hv) h10.symm
  · rfl

private def perm5OfTuple (p : ℕ × ℕ × ℕ × ℕ × ℕ) (hp : isPerm5Tuple p = true) : Fin 5 ↪ Fin 5 :=
  ⟨fun i => match i.val with
    | 0 => ⟨p.1, (isPerm5Tuple_unpack p hp).1⟩
    | 1 => ⟨p.2.1, (isPerm5Tuple_unpack p hp).2.1⟩
    | 2 => ⟨p.2.2.1, (isPerm5Tuple_unpack p hp).2.2.1⟩
    | 3 => ⟨p.2.2.2.1, (isPerm5Tuple_unpack p hp).2.2.2.1⟩
    | _ => ⟨p.2.2.2.2, (isPerm5Tuple_unpack p hp).2.2.2.2.1⟩,
   perm5Fn_inj p hp⟩

private lemma list_perm5_sum_eq {α : Type*} [AddCommMonoid α]
    (L : List (ℕ × ℕ × ℕ × ℕ × ℕ))
    (hlen : L.length = 120) (hnd : L.Nodup) (hall : L.all isPerm5Tuple = true)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    (L.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).sum =
      ∑ f : Fin 5 ↪ Fin 5, g (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val := by
  let fn : Fin L.length → (Fin 5 ↪ Fin 5) := fun i =>
    perm5OfTuple (L.get i) (List.all_eq_true.mp hall _ (List.get_mem L i))
  have hinj : Function.Injective fn := by
    intro i j hij
    have h0 : (L.get i).1 = (L.get j).1 := congr_arg Fin.val (DFunLike.congr_fun hij 0)
    have h1 : (L.get i).2.1 = (L.get j).2.1 := congr_arg Fin.val (DFunLike.congr_fun hij 1)
    have h2 : (L.get i).2.2.1 = (L.get j).2.2.1 := congr_arg Fin.val (DFunLike.congr_fun hij 2)
    have h3 : (L.get i).2.2.2.1 = (L.get j).2.2.2.1 := congr_arg Fin.val (DFunLike.congr_fun hij 3)
    have h4 : (L.get i).2.2.2.2 = (L.get j).2.2.2.2 := congr_arg Fin.val (DFunLike.congr_fun hij 4)
    exact (List.nodup_iff_injective_get.mp hnd) (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))))
  have hbij : Function.Bijective fn :=
    (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by
      rw [Fintype.card_fin, card_fin_embedding, Fintype.card_fin, hlen]; norm_num⟩
  let eqv : Fin L.length ≃ (Fin 5 ↪ Fin 5) := Equiv.ofBijective fn hbij
  rw [← Fintype.sum_equiv eqv
    (fun i => g (eqv i 0).val (eqv i 1).val (eqv i 2).val (eqv i 3).val (eqv i 4).val) _ (fun _ => rfl)]
  rw [list_sum_eq_fin_sum (L.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)]
  have hlenM : (L.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).length = L.length := List.length_map _
  refine Fintype.sum_equiv (finCongr hlenM) _ _ fun i => ?_
  rw [List.getElem_map]
  rfl

private lemma m5LamSym_swap12 {ab ac ad bc bd cd : ℕ}
    (h1 : ab < 3) (h2 : ac < 3) (h3 : ad < 3) (h4 : bc < 3) (h5 : bd < 3) (h6 : cd < 3) :
    m5LamSym ab ac ad bc bd cd = m5LamSym ac ab ad (flip3 bc) cd bd := by
  have hall3 : ∀ {f : ℕ → Bool}, all3 f = true → ∀ x < 3, f x = true := by
    intro f hf x hx; simp only [all3, Bool.and_eq_true] at hf
    interval_cases x; exact hf.1.1; exact hf.1.2; exact hf.2
  have h := hall3 (hall3 (hall3 (hall3 (hall3 (hall3 m5LamSym_swap12_eq ab h1) ac h2) ad h3) bc h4) bd h5) cd h6
  exact Nat.beq_eq.mp h

private lemma m5LamSym_swap23 {ab ac ad bc bd cd : ℕ}
    (h1 : ab < 3) (h2 : ac < 3) (h3 : ad < 3) (h4 : bc < 3) (h5 : bd < 3) (h6 : cd < 3) :
    m5LamSym ab ac ad bc bd cd = m5LamSym ab ad ac bd bc (flip3 cd) := by
  have hall3 : ∀ {f : ℕ → Bool}, all3 f = true → ∀ x < 3, f x = true := by
    intro f hf x hx; simp only [all3, Bool.and_eq_true] at hf
    interval_cases x; exact hf.1.1; exact hf.1.2; exact hf.2
  have h := hall3 (hall3 (hall3 (hall3 (hall3 (hall3 m5LamSym_swap23_eq ab h1) ac h2) ad h3) bc h4) bd h5) cd h6
  exact Nat.beq_eq.mp h

private lemma flip3_lt {s : ℕ} (hs : s < 3) : flip3 s < 3 := by
  interval_cases s <;> decide

private lemma m5PairSt_lt_three {s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 : ℕ}
    (h01 : s01 < 3) (h02 : s02 < 3) (h03 : s03 < 3) (h04 : s04 < 3)
    (h12 : s12 < 3) (h13 : s13 < 3) (h14 : s14 < 3) (h23 : s23 < 3) (h24 : s24 < 3) (h34 : s34 < 3)
    (x y : ℕ) : m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 x y < 3 := by
  dsimp only [m5PairSt]
  cases x with
  | zero => cases y with | zero => exact Nat.zero_lt_succ 2 | succ y => cases y with | zero => exact h01 | succ y => cases y with | zero => exact h02 | succ y => cases y with | zero => exact h03 | succ y => cases y with | zero => exact h04 | succ _ => exact Nat.zero_lt_succ 2
  | succ x => cases x with
    | zero => cases y with | zero => exact flip3_lt h01 | succ y => cases y with | zero => exact Nat.zero_lt_succ 2 | succ y => cases y with | zero => exact h12 | succ y => cases y with | zero => exact h13 | succ y => cases y with | zero => exact h14 | succ _ => exact Nat.zero_lt_succ 2
    | succ x => cases x with
      | zero => cases y with | zero => exact flip3_lt h02 | succ y => cases y with | zero => exact flip3_lt h12 | succ y => cases y with | zero => exact Nat.zero_lt_succ 2 | succ y => cases y with | zero => exact h23 | succ y => cases y with | zero => exact h24 | succ _ => exact Nat.zero_lt_succ 2
      | succ x => cases x with
        | zero => cases y with | zero => exact flip3_lt h03 | succ y => cases y with | zero => exact flip3_lt h13 | succ y => cases y with | zero => exact flip3_lt h23 | succ y => cases y with | zero => exact Nat.zero_lt_succ 2 | succ y => cases y with | zero => exact h34 | succ _ => exact Nat.zero_lt_succ 2
        | succ x => cases x with
          | zero => cases y with | zero => exact flip3_lt h04 | succ y => cases y with | zero => exact flip3_lt h14 | succ y => cases y with | zero => exact flip3_lt h24 | succ y => cases y with | zero => exact flip3_lt h34 | succ _ => exact Nat.zero_lt_succ 2
          | succ _ => exact Nat.zero_lt_succ 2

private lemma m5CheckBranch_spec {s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 : ℕ}
    (h01 : s01 < 2) (h02 : s01 ≤ s02) (h03 : s02 ≤ s03) (h04 : s03 ≤ s04) (h04_lt : s04 < 3)
    (h12 : s12 < 3) (h13 : s13 < 3) (h14 : s14 < 3) (h23 : s23 < 3) (h24 : s24 < 3) (h34 : s34 < 3)
    (hc1 : noC3 s01 s02 s12 = true) (hc2 : noC3 s01 s03 s13 = true) (hc3 : noC3 s01 s04 s14 = true)
    (hc4 : noC3 s02 s03 s23 = true) (hc5 : noC3 s12 s13 s23 = true)
    (hc6 : noC3 s02 s04 s24 = true) (hc7 : noC3 s12 s14 s24 = true)
    (hc8 : noC3 s03 s04 s34 = true) (hc9 : noC3 s13 s14 s34 = true) (hc10 : noC3 s23 s24 s34 = true)
    (hcan : m5IsCanon s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 = true) :
    m5Eval10Ok s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 = true := by
  have hall3 : ∀ {f : ℕ → Bool}, all3 f = true → ∀ x < 3, f x = true := by
    intro f hf x hx; simp only [all3, Bool.and_eq_true] at hf
    interval_cases x; exact hf.1.1; exact hf.1.2; exact hf.2
  have hbr : m5CheckBranch s01 s02 s03 s04 = true := by
    have h02_lt : s02 < 3 := by omega
    have h03_lt : s03 < 3 := by omega
    interval_cases s01 <;> interval_cases s02 <;> interval_cases s03 <;> interval_cases s04
    · exact m5Branch0_eq
    · exact m5Branch1_eq
    · exact m5Branch2_eq
    · exact m5Branch3_eq
    · exact m5Branch4_eq
    · exact m5Branch5_eq
    · exact m5Branch6_eq
    · exact m5Branch7_eq
    · exact m5Branch8_eq
    · exact m5Branch9_eq
    · exact m5Branch10_eq
    · exact m5Branch11_eq
    · exact m5Branch12_eq
    · exact m5Branch13_eq
  unfold m5CheckBranch at hbr
  have h := hall3 hbr s12 h12; simp only [hc1, Bool.not_true, Bool.false_or] at h
  have h := hall3 h s13 h13; simp only [hc2, Bool.not_true, Bool.false_or] at h
  have h := hall3 h s14 h14; simp only [hc3, Bool.not_true, Bool.false_or] at h
  have h := hall3 h s23 h23; simp only [hc4, hc5, Bool.and_self, Bool.not_true, Bool.false_or] at h
  have h := hall3 h s24 h24; simp only [hc6, hc7, Bool.and_self, Bool.not_true, Bool.false_or] at h
  have h := hall3 h s34 h34; simp only [hc8, hc9, hc10, Bool.and_self, Bool.not_true, Bool.false_or] at h
  simp only [hcan, Bool.not_true, Bool.false_or] at h
  exact h

private def m5Base3 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℕ) : ℕ :=
  ((((((((a0 * 3 + a1) * 3 + a2) * 3 + a3) * 3 + a4) * 3 + a5) * 3 + a6) * 3 + a7) * 3 + a8) * 3 + a9

private lemma m5LeLex_of_base3_le {s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 : ℕ}
    {st : ℕ → ℕ → ℕ} {p0 p1 p2 p3 p4 : ℕ}
    (_hs01 : s01 < 3) (hs02 : s02 < 3) (hs03 : s03 < 3) (hs04 : s04 < 3)
    (hs12 : s12 < 3) (hs13 : s13 < 3) (hs14 : s14 < 3) (hs23 : s23 < 3) (hs24 : s24 < 3) (hs34 : s34 < 3)
    (_ha01 : st p0 p1 < 3) (ha02 : st p0 p2 < 3) (ha03 : st p0 p3 < 3) (ha04 : st p0 p4 < 3)
    (ha12 : st p1 p2 < 3) (ha13 : st p1 p3 < 3) (ha14 : st p1 p4 < 3)
    (ha23 : st p2 p3 < 3) (ha24 : st p2 p4 < 3) (ha34 : st p3 p4 < 3)
    (hle : m5Base3 s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 ≤
      m5Base3 (st p0 p1) (st p0 p2) (st p0 p3) (st p0 p4)
              (st p1 p2) (st p1 p3) (st p1 p4) (st p2 p3) (st p2 p4) (st p3 p4)) :
    m5LeLex s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 st p0 p1 p2 p3 p4 = true := by
  unfold m5Base3 at hle
  unfold m5LeLex
  dsimp only
  split_ifs <;> simp_all [Nat.beq_eq, Nat.ble_eq] <;> omega

private def relabelFinDigraph {m : ℕ} (H : FinDigraph m) (σ : Equiv.Perm (Fin m)) : FinDigraph m where
  adj i j := H.adj (σ i) (σ j)
  loopless i := H.loopless (σ i)

private lemma edgeSt_relabel {m : ℕ} (H : FinDigraph m) (σ : Equiv.Perm (Fin m)) (i j : Fin m) :
    edgeSt (relabelFinDigraph H σ) i j = edgeSt H (σ i) (σ j) := rfl

private lemma qFree_relabel {m q : ℕ} {H : FinDigraph m} (hQ : DATG.Targets.CH.QFree H.toDigraph q)
    (σ : Equiv.Perm (Fin m)) : DATG.Targets.CH.QFree (relabelFinDigraph H σ).toDigraph q := by
  have hproj : ∀ {k : ℕ} {u v : Fin m},
      DATG.Targets.CH.Walk (relabelFinDigraph H σ).toDigraph k u v →
      DATG.Targets.CH.Walk H.toDigraph k (σ u) (σ v) := by
    intro k u v hw
    induction hw with
    | nil x => exact DATG.Targets.CH.Walk.nil (σ x)
    | cons hadj _ ih => exact DATG.Targets.CH.Walk.cons hadj ih
  intro x k hk1 hkq hw
  exact hQ (σ x) k hk1 hkq (hproj hw)

private lemma noC3_of_qFree3 {H : FinDigraph 5} (hQ : DATG.Targets.CH.QFree H.toDigraph 3)
    (a b c : Fin 5) : noC3 (edgeSt H a b) (edgeSt H a c) (edgeSt H b c) = true := by
  by_contra hne
  have hfalse : noC3 (edgeSt H a b) (edgeSt H a c) (edgeSt H b c) = false := Bool.eq_false_iff.mpr hne
  simp only [noC3, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hfalse
  have h1 : ∀ x y : Fin 5, edgeSt H x y = 1 → H.adj x y = true := fun x y h => by
    unfold edgeSt at h; split_ifs at h <;> simp_all
  have h2 : ∀ x y : Fin 5, edgeSt H x y = 2 → H.adj y x = true := fun x y h => by
    unfold edgeSt at h; split_ifs at h <;> simp_all
  rcases hfalse with ⟨⟨hab, hca⟩, hbc⟩ | ⟨⟨hba, hac⟩, hcb⟩
  · exact hQ a 3 (by decide) (by decide)
      (DATG.Targets.CH.Walk.cons (h1 a b hab) (DATG.Targets.CH.Walk.cons (h1 b c hbc)
        (DATG.Targets.CH.Walk.cons (h2 a c hca) (DATG.Targets.CH.Walk.nil a))))
  · exact hQ a 3 (by decide) (by decide)
      (DATG.Targets.CH.Walk.cons (h1 a c hac) (DATG.Targets.CH.Walk.cons (h2 b c hcb)
        (DATG.Targets.CH.Walk.cons (h2 a b hba) (DATG.Targets.CH.Walk.nil a))))

private def m5Code (H : FinDigraph 5) : ℕ :=
  m5Base3 (edgeSt H 0 1) (edgeSt H 0 2) (edgeSt H 0 3) (edgeSt H 0 4)
          (edgeSt H 1 2) (edgeSt H 1 3) (edgeSt H 1 4) (edgeSt H 2 3) (edgeSt H 2 4) (edgeSt H 3 4)

/-- **Exact-Rational `CERT_CH3_M5` (`FlagSOSCert ℚ 5`, Paper 4 / Helium B2):**
Certifies `δ⁺(G) ≤ (69 / 200) |V|` (`0.345`, beating HKN 2017 `0.3465`) via 6 pure-integer Gram
blocks `[27, 24, 22, 21, 22, 20]` (padded to `27`) and `S₃`-symmetrized degree-4 multipliers,
pure-kernel verified across all `317` canonical `C₃`-free `5`-digraphs. -/
noncomputable def cert_ch3_m5 : FlagSOSCert ℚ 5 where
  theory H := DATG.Targets.CH.QFree H.toDigraph 3
  target := m5TargetFn
  gamma := 1
  blocks :=
    [ m5Block 0 0 0 27 m5RCols0
    , m5Block 0 0 1 24 m5RCols1
    , m5Block 0 1 1 22 m5RCols2
    , m5Block 0 1 2 21 m5RCols3
    , m5Block 0 2 2 22 m5RCols4
    , m5Block 1 1 1 20 m5RCols5 ]
  cert_ge H hH := by
    -- Pick a canonical relabeling `H' = relabelFinDigraph H σ₀` minimizing `m5Code`.
    obtain ⟨σ₀, _, hσ₀_min⟩ :=
      (Finset.univ : Finset (Equiv.Perm (Fin 5))).exists_min_image
        (fun σ => m5Code (relabelFinDigraph H σ)) ⟨1, Finset.mem_univ _⟩
    let H' := relabelFinDigraph H σ₀
    have hH' : DATG.Targets.CH.QFree H'.toDigraph 3 := qFree_relabel hH σ₀
    have hOr : IsOriented H.toDigraph :=
      isOriented_of_qFree (by decide : 2 ≤ 3) ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree _ _).mp hH)
    have hOr' : IsOriented H'.toDigraph :=
      isOriented_of_qFree (by decide : 2 ≤ 3) ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree _ _).mp hH')
    -- Relabeling invariance of all 6 block coefficients and target!
    let reidxEmb : (Fin 5 ↪ Fin 5) ≃ (Fin 5 ↪ Fin 5) :=
      { toFun := fun f => f.trans σ₀.toEmbedding
        invFun := fun f => f.trans σ₀.symm.toEmbedding
        left_inv := fun f => by ext i; simp
        right_inv := fun f => by ext i; simp }
    have hlist6 : ∀ (f : FlagBlock ℚ 5 → ℚ) (a0 a1 a2 a3 a4 a5 : FlagBlock ℚ 5),
        ([a0, a1, a2, a3, a4, a5].map f).sum = f a0 + (f a1 + (f a2 + (f a3 + (f a4 + f a5)))) := by
      intro f a0 a1 a2 a3 a4 a5
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hblk_to_H' : ∀ (t01 t02 t12 rt : ℕ) (rCols : List (List ℕ)) (qFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ),
        t01 < 3 → t02 < 3 → t12 < 3 → checkNatGram27 rt m5B m5QB rCols qFn = true →
        (m5Block t01 t02 t12 rt rCols).blockCoeff H = (120 * 64 : ℚ)⁻¹ *
          ∑ f : Fin 5 ↪ Fin 5,
            if edgeSt H' (f 0) (f 1) = t01 ∧ edgeSt H' (f 0) (f 2) = t02 ∧ edgeSt H' (f 1) (f 2) = t12 then
              ((qFn (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3))
                    (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) -
                (m5QB : ℚ))
            else 0 := by
      intro t01 t02 t12 rt rCols qFn ht1 ht2 ht3 hchk
      rw [m5Block_coeff_eq ht1 ht2 ht3 hchk hOr]
      congr 1
      exact (Fintype.sum_equiv reidxEmb _ _ fun _ => rfl).symm
    have htgt_inv : m5TargetFn H = m5TargetFn H' := by
      unfold m5TargetFn
      congr 1
      exact (Fintype.sum_equiv reidxEmb _ _ fun _ => rfl).symm
    have hblocks_eq :
        (([ m5Block 0 0 0 27 m5RCols0
          , m5Block 0 0 1 24 m5RCols1
          , m5Block 0 1 1 22 m5RCols2
          , m5Block 0 1 2 21 m5RCols3
          , m5Block 0 2 2 22 m5RCols4
          , m5Block 1 1 1 20 m5RCols5 ] : List (FlagBlock ℚ 5)).map (fun B => B.blockCoeff H)).sum =
        ((120 * 64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 0 ∧ edgeSt H' (f 1) (f 2) = 0 then (m5QOff0 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        (((120 * 64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 0 ∧ edgeSt H' (f 1) (f 2) = 1 then (m5QOff1 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        (((120 * 64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 1 ∧ edgeSt H' (f 1) (f 2) = 1 then (m5QOff2 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        (((120 * 64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 1 ∧ edgeSt H' (f 1) (f 2) = 2 then (m5QOff3 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        (((120 * 64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 2 ∧ edgeSt H' (f 1) (f 2) = 2 then (m5QOff4 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        ((120 * 64 : ℚ)⁻¹ * ∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 1 ∧ edgeSt H' (f 0) (f 2) = 1 ∧ edgeSt H' (f 1) (f 2) = 1 then (m5QOff5 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0))))) := by
      rw [hlist6]
      exact congrArg₂ (· + ·) (hblk_to_H' 0 0 0 27 m5RCols0 m5QOff0 (by decide) (by decide) (by decide) m5GramCheck0_eq)
        (congrArg₂ (· + ·) (hblk_to_H' 0 0 1 24 m5RCols1 m5QOff1 (by decide) (by decide) (by decide) m5GramCheck1_eq)
        (congrArg₂ (· + ·) (hblk_to_H' 0 1 1 22 m5RCols2 m5QOff2 (by decide) (by decide) (by decide) m5GramCheck2_eq)
        (congrArg₂ (· + ·) (hblk_to_H' 0 1 2 21 m5RCols3 m5QOff3 (by decide) (by decide) (by decide) m5GramCheck3_eq)
        (congrArg₂ (· + ·) (hblk_to_H' 0 2 2 22 m5RCols4 m5QOff4 (by decide) (by decide) (by decide) m5GramCheck4_eq)
                           (hblk_to_H' 1 1 1 20 m5RCols5 m5QOff5 (by decide) (by decide) (by decide) m5GramCheck5_eq)))))
    rw [hblocks_eq, htgt_inv]
    -- Now verify that `H'` satisfies all canonical-min hypotheses of `m5CheckBranch_spec`!
    let s01 := edgeSt H' 0 1; let s02 := edgeSt H' 0 2; let s03 := edgeSt H' 0 3; let s04 := edgeSt H' 0 4
    let s12 := edgeSt H' 1 2; let s13 := edgeSt H' 1 3; let s14 := edgeSt H' 1 4
    let s23 := edgeSt H' 2 3; let s24 := edgeSt H' 2 4; let s34 := edgeSt H' 3 4
    have hmin_τ : ∀ τ : Equiv.Perm (Fin 5), m5Code H' ≤ m5Code (relabelFinDigraph H' τ) := by
      intro τ
      have heq : relabelFinDigraph H' τ = relabelFinDigraph H (τ.trans σ₀) := rfl
      rw [heq]
      exact hσ₀_min (τ.trans σ₀) (Finset.mem_univ _)
    have hst_eq : ∀ a b : Fin 5, edgeSt H' a b = m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 a.val b.val := by
      have hdiag : ∀ a : Fin 5, edgeSt H' a a = 0 := fun a => by simp [edgeSt, H'.loopless a]
      have h10 := edgeSt_flip hOr' 0 1; have h20 := edgeSt_flip hOr' 0 2
      have h30 := edgeSt_flip hOr' 0 3; have h40 := edgeSt_flip hOr' 0 4
      have h21 := edgeSt_flip hOr' 1 2; have h31 := edgeSt_flip hOr' 1 3; have h41 := edgeSt_flip hOr' 1 4
      have h32 := edgeSt_flip hOr' 2 3; have h42 := edgeSt_flip hOr' 2 4; have h43 := edgeSt_flip hOr' 3 4
      intro a b
      fin_cases a <;> fin_cases b <;>
        dsimp only [m5PairSt, s01, s02, s03, s04, s12, s13, s14, s23, s24, s34] <;>
        first | rfl | exact hdiag _ | exact h10 | exact h20 | exact h30 | exact h40
              | exact h21 | exact h31 | exact h41 | exact h32 | exact h42 | exact h43
    have hlt01 : s01 < 3 := edgeSt_lt_three H' 0 1; have hlt02 : s02 < 3 := edgeSt_lt_three H' 0 2
    have hlt03 : s03 < 3 := edgeSt_lt_three H' 0 3; have hlt04 : s04 < 3 := edgeSt_lt_three H' 0 4
    have hlt12 : s12 < 3 := edgeSt_lt_three H' 1 2; have hlt13 : s13 < 3 := edgeSt_lt_three H' 1 3
    have hlt14 : s14 < 3 := edgeSt_lt_three H' 1 4; have hlt23 : s23 < 3 := edgeSt_lt_three H' 2 3
    have hlt24 : s24 < 3 := edgeSt_lt_three H' 2 4; have hlt34 : s34 < 3 := edgeSt_lt_three H' 3 4
    have hs01_lt2 : s01 < 2 := by
      have hsw := hmin_τ (Equiv.swap (0 : Fin 5) 1)
      have h10 : edgeSt (relabelFinDigraph H' (Equiv.swap 0 1)) 0 1 = flip3 s01 := by
        simp only [edgeSt_relabel, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact edgeSt_flip hOr' 0 1
      simp only [m5Code, m5Base3, h10] at hsw
      have h0 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 0 2
      have h1 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 0 3
      have h2 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 0 4
      have h3 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 1 2
      have h4 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 1 3
      have h5 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 1 4
      have h6 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 2 3
      have h7 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 2 4
      have h8 := edgeSt_lt_three (relabelFinDigraph H' (Equiv.swap 0 1)) 3 4
      by_contra hge
      have hs2 : s01 = 2 := by omega
      have hfl : flip3 s01 = 1 := by simp [hs2, flip3]
      change ((((((((s01 * 3 + s02) * 3 + s03) * 3 + s04) * 3 + s12) * 3 + s13) * 3 + s14) * 3 + s23) * 3 + s24) * 3 + s34 ≤ _ at hsw
      rw [hfl, hs2] at hsw; omega
    have hs01_le_02 : s01 ≤ s02 := by
      have hsw := hmin_τ (Equiv.swap (1 : Fin 5) 2)
      simp only [m5Code, m5Base3, edgeSt_relabel, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 5) ≠ 1) (by decide : (3 : Fin 5) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 5) ≠ 1) (by decide : (4 : Fin 5) ≠ 2)] at hsw
      have h21 := edgeSt_lt_three H' 2 1
      change ((((((((s01 * 3 + s02) * 3 + s03) * 3 + s04) * 3 + s12) * 3 + s13) * 3 + s14) * 3 + s23) * 3 + s24) * 3 + s34 ≤
        ((((((((s02 * 3 + s01) * 3 + s03) * 3 + s04) * 3 + edgeSt H' 2 1) * 3 + s23) * 3 + s24) * 3 + s13) * 3 + s14) * 3 + s34 at hsw
      omega
    have hs02_le_03 : s02 ≤ s03 := by
      have hsw := hmin_τ (Equiv.swap (2 : Fin 5) 3)
      simp only [m5Code, m5Base3, edgeSt_relabel, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 2) (by decide : (0 : Fin 5) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 2) (by decide : (1 : Fin 5) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (4 : Fin 5) ≠ 2) (by decide : (4 : Fin 5) ≠ 3)] at hsw
      have h32 := edgeSt_lt_three H' 3 2
      change ((((((((s01 * 3 + s02) * 3 + s03) * 3 + s04) * 3 + s12) * 3 + s13) * 3 + s14) * 3 + s23) * 3 + s24) * 3 + s34 ≤
        ((((((((s01 * 3 + s03) * 3 + s02) * 3 + s04) * 3 + s13) * 3 + s12) * 3 + s14) * 3 + edgeSt H' 3 2) * 3 + s34) * 3 + s24 at hsw
      omega
    have hs03_le_04 : s03 ≤ s04 := by
      have hsw := hmin_τ (Equiv.swap (3 : Fin 5) 4)
      simp only [m5Code, m5Base3, edgeSt_relabel, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4),
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 4),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)] at hsw
      have h43 := edgeSt_lt_three H' 4 3
      change ((((((((s01 * 3 + s02) * 3 + s03) * 3 + s04) * 3 + s12) * 3 + s13) * 3 + s14) * 3 + s23) * 3 + s24) * 3 + s34 ≤
        ((((((((s01 * 3 + s02) * 3 + s04) * 3 + s03) * 3 + s12) * 3 + s14) * 3 + s13) * 3 + s24) * 3 + s23) * 3 + edgeSt H' 4 3 at hsw
      omega
    have hcan : m5IsCanon s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 = true := by
      rw [m5IsCanon, List.all_eq_true]
      rintro ⟨p0, p1, p2, p3, p4⟩ hmem
      have hp : isPerm5Tuple (p0, p1, p2, p3, p4) = true :=
        List.all_eq_true.mp m5PermsNonId_valid _ hmem
      let emb := perm5OfTuple (p0, p1, p2, p3, p4) hp
      let τ : Equiv.Perm (Fin 5) :=
        Equiv.ofBijective emb ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, rfl⟩)
      have hτ_val : (τ 0).val = p0 ∧ (τ 1).val = p1 ∧ (τ 2).val = p2 ∧ (τ 3).val = p3 ∧ (τ 4).val = p4 :=
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hle := hmin_τ τ
      have hst_p : ∀ i j : Fin 5,
          m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 (τ i).val (τ j).val = edgeSt H' (τ i) (τ j) :=
        fun i j => (hst_eq (τ i) (τ j)).symm
      rw [← hτ_val.1, ← hτ_val.2.1, ← hτ_val.2.2.1, ← hτ_val.2.2.2.1, ← hτ_val.2.2.2.2]
      refine m5LeLex_of_base3_le hlt01 hlt02 hlt03 hlt04 hlt12 hlt13 hlt14 hlt23 hlt24 hlt34
        (by rw [hst_p]; exact edgeSt_lt_three H' _ _) (by rw [hst_p]; exact edgeSt_lt_three H' _ _)
        (by rw [hst_p]; exact edgeSt_lt_three H' _ _) (by rw [hst_p]; exact edgeSt_lt_three H' _ _)
        (by rw [hst_p]; exact edgeSt_lt_three H' _ _) (by rw [hst_p]; exact edgeSt_lt_three H' _ _)
        (by rw [hst_p]; exact edgeSt_lt_three H' _ _) (by rw [hst_p]; exact edgeSt_lt_three H' _ _)
        (by rw [hst_p]; exact edgeSt_lt_three H' _ _) (by rw [hst_p]; exact edgeSt_lt_three H' _ _) ?_
      simpa only [hst_p, m5Code, edgeSt_relabel] using hle
    have heval_ok : m5Eval10Ok s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 = true :=
      m5CheckBranch_spec hs01_lt2 hs01_le_02 hs02_le_03 hs03_le_04 hlt04
        hlt12 hlt13 hlt14 hlt23 hlt24 hlt34
        (noC3_of_qFree3 hH' 0 1 2) (noC3_of_qFree3 hH' 0 1 3) (noC3_of_qFree3 hH' 0 1 4)
        (noC3_of_qFree3 hH' 0 2 3) (noC3_of_qFree3 hH' 1 2 3)
        (noC3_of_qFree3 hH' 0 2 4) (noC3_of_qFree3 hH' 1 2 4)
        (noC3_of_qFree3 hH' 0 3 4) (noC3_of_qFree3 hH' 1 3 4) (noC3_of_qFree3 hH' 2 3 4) hcan
    -- Unpack `m5Eval10Ok = true` into the rational certificate inequality on `H'`!
    let st := m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34
    let qTermNat : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, c, d, e) =>
      match st a b, st a c, st b c with
      | 0, 0, 0 => m5QOff0 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e)
      | 0, 0, 1 => m5QOff1 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e)
      | 0, 1, 1 => m5QOff2 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e)
      | 0, 1, 2 => m5QOff3 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e)
      | 0, 2, 2 => m5QOff4 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e)
      | 1, 1, 1 => m5QOff5 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e)
      | _, _, _ => 0
    let qCntNat : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, c, _, _) =>
      match st a b, st a c, st b c with
      | 0, 0, 0 => 1 | 0, 0, 1 => 1 | 0, 1, 1 => 1
      | 0, 1, 2 => 1 | 0, 2, 2 => 1 | 1, 1, 1 => 1 | _, _, _ => 0
    let dPosNat : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, c, d, e) =>
      match st a e with
      | 1 => 200 * m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d)
      | _ => 0
    let dNegNat : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, c, d, _) =>
      69 * m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d)
    have hfold_pair : ∀ (l : List (ℕ × ℕ × ℕ × ℕ × ℕ))
        (f₁ f₂ : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ) (p q : ℕ),
        l.foldl (fun (x : ℕ × ℕ) z => (x.1 + f₁ z, x.2 + f₂ z)) (p, q) =
          (p + (l.map f₁).sum, q + (l.map f₂).sum) := by
      intro l f₁ f₂
      induction l with
      | nil => intro p q; simp
      | cons a tl ih =>
        intro p q; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]
    have hnat_ineq : 400 * (m5Triples60.map qTermNat).sum + (m5Pairs20.map dPosNat).sum + 1536000 ≤
        400 * m5QB * (m5Triples60.map qCntNat).sum + (m5Pairs20.map dNegNat).sum := by
      unfold m5Eval10Ok at heval_ok
      dsimp -iota -proj +zetaHave only at heval_ok
      rw [list_foldl_congr m5Triples60
          (g := fun (x : ℕ × ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) => (x.1 + qTermNat p, x.2 + qCntNat p))
          (0, 0)] at heval_ok
      swap
      · rintro ⟨qpos, qcnt⟩ ⟨a, b, c, d, e⟩
        dsimp only [qTermNat, qCntNat, st]
        cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 a b with
        | zero => cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 a c with
          | zero => cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 b c with | zero => rfl | succ n => cases n with | zero => rfl | succ _ => simp only [add_zero]
          | succ n => cases n with
            | zero => cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 b c with | zero => simp only [add_zero] | succ m => cases m with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => simp only [add_zero]
            | succ m => cases m with
              | zero => cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 b c with | zero => simp only [add_zero] | succ k => cases k with | zero => simp only [add_zero] | succ r => cases r with | zero => rfl | succ _ => simp only [add_zero]
              | succ _ => simp only [add_zero]
        | succ n => cases n with
          | zero => cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 a c with
            | zero => simp only [add_zero]
            | succ m => cases m with
              | zero => cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 b c with | zero => simp only [add_zero] | succ k => cases k with | zero => rfl | succ _ => simp only [add_zero]
              | succ _ => simp only [add_zero]
          | succ _ => simp only [add_zero]
      rw [list_foldl_congr m5Pairs20
          (g := fun (x : ℕ × ℕ) (p : ℕ × ℕ × ℕ × ℕ × ℕ) => (x.1 + dPosNat p, x.2 + dNegNat p))
          (0, 0)] at heval_ok
      swap
      · rintro ⟨dpos, dneg⟩ ⟨a, b, c, d, e⟩
        dsimp only [dPosNat, dNegNat, st]
        cases m5PairSt s01 s02 s03 s04 s12 s13 s14 s23 s24 s34 a e with
        | zero => rfl
        | succ n => cases n with | zero => rfl | succ _ => rfl
      rw [hfold_pair m5Triples60 qTermNat qCntNat 0 0,
        hfold_pair m5Pairs20 dPosNat dNegNat 0 0] at heval_ok
      dsimp only at heval_ok
      simp only [zero_add] at heval_ok
      exact Nat.ble_eq.mp heval_ok
    have hq_ineq : (400 : ℚ) * (((m5Triples60.map qTermNat).sum : ℚ) -
        (m5QB : ℚ) * ((m5Triples60.map qCntNat).sum : ℚ)) +
        (((m5Pairs20.map dPosNat).sum : ℚ) - ((m5Pairs20.map dNegNat).sum : ℚ)) ≤ -1536000 := by
      have hcast : (400 : ℚ) * ((m5Triples60.map qTermNat).sum : ℚ) +
          ((m5Pairs20.map dPosNat).sum : ℚ) + 1536000 ≤
          400 * (m5QB : ℚ) * ((m5Triples60.map qCntNat).sum : ℚ) +
          ((m5Pairs20.map dNegNat).sum : ℚ) := by exact_mod_cast hnat_ineq
      linarith only [hcast]
    -- Relate `qTermNat - m5QB * qCntNat` sum over `m5Triples60` to `2⁻¹ * ∑_{f : Fin 5 ↪ Fin 5}`!
    let qRat : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ := fun a b c d e =>
      (if st a b = 0 ∧ st a c = 0 ∧ st b c = 0 then (m5QOff0 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e) : ℚ) - (m5QB : ℚ) else 0) +
      (if st a b = 0 ∧ st a c = 0 ∧ st b c = 1 then (m5QOff1 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e) : ℚ) - (m5QB : ℚ) else 0) +
      (if st a b = 0 ∧ st a c = 1 ∧ st b c = 1 then (m5QOff2 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e) : ℚ) - (m5QB : ℚ) else 0) +
      (if st a b = 0 ∧ st a c = 1 ∧ st b c = 2 then (m5QOff3 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e) : ℚ) - (m5QB : ℚ) else 0) +
      (if st a b = 0 ∧ st a c = 2 ∧ st b c = 2 then (m5QOff4 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e) : ℚ) - (m5QB : ℚ) else 0) +
      (if st a b = 1 ∧ st a c = 1 ∧ st b c = 1 then (m5QOff5 (st a d) (st b d) (st c d) (st a e) (st b e) (st c e) : ℚ) - (m5QB : ℚ) else 0)
    have hst_lt : ∀ x y : ℕ, st x y < 3 :=
      m5PairSt_lt_three hlt01 hlt02 hlt03 hlt04 hlt12 hlt13 hlt14 hlt23 hlt24 hlt34
    have hq_triples_eq : 2 * (((m5Triples60.map qTermNat).sum : ℚ) -
        (m5QB : ℚ) * ((m5Triples60.map qCntNat).sum : ℚ)) =
        ∑ f : Fin 5 ↪ Fin 5, qRat (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val := by
      have hok := m5PermsFromTriples_ok
      rw [← list_perm5_sum_eq m5PermsFromTriples hok.1 hok.2.1 hok.2.2 qRat]
      have hsym0 := (checkNatGram27_spec m5GramCheck0_eq).2
      have hsym1 := (checkNatGram27_spec m5GramCheck1_eq).2
      have hsym2 := (checkNatGram27_spec m5GramCheck2_eq).2
      have hsym3 := (checkNatGram27_spec m5GramCheck3_eq).2
      have hsym4 := (checkNatGram27_spec m5GramCheck4_eq).2
      have hsym5 := (checkNatGram27_spec m5GramCheck5_eq).2
      have hflat : (m5PermsFromTriples.map fun p => qRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).sum =
          (m5Triples60.map fun p => qRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 +
            qRat p.1 p.2.1 p.2.2.1 p.2.2.2.2 p.2.2.2.1).sum := by
        unfold m5PermsFromTriples
        rw [list_sum_map_flatMap]
        congr 1; apply List.map_congr_left
        rintro ⟨a, b, c, d, e⟩ _; simp
      rw [hflat, Nat.cast_list_sum, Nat.cast_list_sum]
      have hcomb : ∀ l : List (ℕ × ℕ × ℕ × ℕ × ℕ),
          2 * ((l.map fun p => (qTermNat p : ℚ)).sum - (m5QB : ℚ) * (l.map fun p => (qCntNat p : ℚ)).sum) =
            (l.map fun p => qRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 +
              qRat p.1 p.2.1 p.2.2.1 p.2.2.2.2 p.2.2.2.1).sum := by
        intro l; induction l with
        | nil => simp
        | cons p ps ih =>
          rcases p with ⟨a, b, c, d, e⟩
          simp only [List.map_cons, List.sum_cons]
          have hpair_eq : 2 * ((qTermNat (a, b, c, d, e) : ℚ) - (m5QB : ℚ) * (qCntNat (a, b, c, d, e) : ℚ)) =
              qRat a b c d e + qRat a b c e d := by
            have hd0 := hst_lt a d; have hd1 := hst_lt b d; have hd2 := hst_lt c d
            have he0 := hst_lt a e; have he1 := hst_lt b e; have he2 := hst_lt c e
            have hab := hst_lt a b; have hac := hst_lt a c; have hbc := hst_lt b c
            have hs0 := hsym0 _ _ _ _ _ _ hd0 hd1 hd2 he0 he1 he2
            have hs1 := hsym1 _ _ _ _ _ _ hd0 hd1 hd2 he0 he1 he2
            have hs2 := hsym2 _ _ _ _ _ _ hd0 hd1 hd2 he0 he1 he2
            have hs3 := hsym3 _ _ _ _ _ _ hd0 hd1 hd2 he0 he1 he2
            have hs4 := hsym4 _ _ _ _ _ _ hd0 hd1 hd2 he0 he1 he2
            have hs5 := hsym5 _ _ _ _ _ _ hd0 hd1 hd2 he0 he1 he2
            dsimp only [qTermNat, qCntNat, qRat]
            interval_cases st a b <;> interval_cases st a c <;> interval_cases st b c <;>
              simp only [Nat.reduceEqDiff, and_self, and_false, false_and, ite_true, ite_false,
                Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, add_zero, zero_add,
                hs0, hs1, hs2, hs3, hs4, hs5] <;> ring
          linarith only [ih, hpair_eq]
      rw [← hcomb m5Triples60, List.map_map, List.map_map]
      rfl
    -- Relate `dPosNat - dNegNat` sum over `m5Pairs20` to `6⁻¹ * ∑_{f : Fin 5 ↪ Fin 5}`!
    let dRat : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ := fun a b c d e =>
      (m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d) : ℚ) *
        (if st a e = 1 then 131 else -69)
    have hd_pairs_eq : 6 * (((m5Pairs20.map dPosNat).sum : ℚ) - ((m5Pairs20.map dNegNat).sum : ℚ)) =
        ∑ f : Fin 5 ↪ Fin 5, dRat (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val := by
      have hok := m5PermsFromPairs_ok
      rw [← list_perm5_sum_eq m5PermsFromPairs hok.1 hok.2.1 hok.2.2 dRat]
      have hst_fl : ∀ x y : ℕ, x < 5 → y < 5 → st y x = flip3 (st x y) := fun x y hx hy => by
        have h1 := hst_eq ⟨y, hy⟩ ⟨x, hx⟩
        have h2 := hst_eq ⟨x, hx⟩ ⟨y, hy⟩
        dsimp only at h1 h2; dsimp only [st]
        rw [← h1, ← h2]
        exact edgeSt_flip hOr' ⟨x, hx⟩ ⟨y, hy⟩
      have hflat : (m5PermsFromPairs.map fun p => dRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2).sum =
          (m5Pairs20.map fun p =>
            dRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 + dRat p.1 p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2 +
            dRat p.1 p.2.2.1 p.2.1 p.2.2.2.1 p.2.2.2.2 + dRat p.1 p.2.2.1 p.2.2.2.1 p.2.1 p.2.2.2.2 +
            dRat p.1 p.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2 + dRat p.1 p.2.2.2.1 p.2.2.1 p.2.1 p.2.2.2.2).sum := by
        unfold m5PermsFromPairs
        rw [list_sum_map_flatMap]
        congr 1; apply List.map_congr_left
        rintro ⟨a, b, c, d, e⟩ _; simp [add_assoc]
      have hlt_pairs : ∀ p ∈ m5Pairs20, p.1 < 5 ∧ p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2.1 < 5 ∧ p.2.2.2.2 < 5 := by
        rintro ⟨a, b, c, d, e⟩ hmem
        have h := List.all_eq_true.mp m5Pairs20_lt5 _ hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
      rw [hflat, Nat.cast_list_sum, Nat.cast_list_sum]
      have hcomb : ∀ l : List (ℕ × ℕ × ℕ × ℕ × ℕ),
          (∀ p ∈ l, p.1 < 5 ∧ p.2.1 < 5 ∧ p.2.2.1 < 5 ∧ p.2.2.2.1 < 5 ∧ p.2.2.2.2 < 5) →
          6 * ((l.map fun p => (dPosNat p : ℚ)).sum - (l.map fun p => (dNegNat p : ℚ)).sum) =
            (l.map fun p =>
              dRat p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 + dRat p.1 p.2.1 p.2.2.2.1 p.2.2.1 p.2.2.2.2 +
              dRat p.1 p.2.2.1 p.2.1 p.2.2.2.1 p.2.2.2.2 + dRat p.1 p.2.2.1 p.2.2.2.1 p.2.1 p.2.2.2.2 +
              dRat p.1 p.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.2 + dRat p.1 p.2.2.2.1 p.2.2.1 p.2.1 p.2.2.2.2).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons p ps ih =>
          rcases p with ⟨a, b, c, d, e⟩
          have hp5 := hl _ List.mem_cons_self
          have hps := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
          simp only [List.map_cons, List.sum_cons]
          have h1 := hst_lt a b; have h2 := hst_lt a c; have h3 := hst_lt a d
          have h4 := hst_lt b c; have h5 := hst_lt b d; have h6 := hst_lt c d
          have hcb := hst_fl b c hp5.2.1 hp5.2.2.1
          have hdb := hst_fl b d hp5.2.1 hp5.2.2.2.1
          have hdc := hst_fl c d hp5.2.2.1 hp5.2.2.2.1
          -- All 6 permutations of `(b, c, d)` give the identical `m5LamSym`!
          have heq_bdc : m5LamSym (st a b) (st a d) (st a c) (st b d) (st b c) (st d c) =
              m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d) := by
            rw [hdc]; exact (m5LamSym_swap23 h1 h2 h3 h4 h5 h6).symm
          have heq_cbd : m5LamSym (st a c) (st a b) (st a d) (st c b) (st c d) (st b d) =
              m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d) := by
            rw [hcb]; exact (m5LamSym_swap12 h1 h2 h3 h4 h5 h6).symm
          have heq_cdb : m5LamSym (st a c) (st a d) (st a b) (st c d) (st c b) (st d b) =
              m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d) := by
            rw [hdb, ← heq_cbd]
            exact (m5LamSym_swap23 h2 h1 h3 (hst_lt c b) h6 h5).symm
          have heq_dbc : m5LamSym (st a d) (st a b) (st a c) (st d b) (st d c) (st b c) =
              m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d) := by
            rw [hdb, ← heq_bdc]
            exact (m5LamSym_swap12 h1 h3 h2 h5 h4 (hst_lt d c)).symm
          have heq_dcb : m5LamSym (st a d) (st a c) (st a b) (st d c) (st d b) (st c b) =
              m5LamSym (st a b) (st a c) (st a d) (st b c) (st b d) (st c d) := by
            rw [hcb, ← heq_dbc]
            exact (m5LamSym_swap23 h3 h1 h2 (hst_lt d b) (hst_lt d c) h4).symm
          have h6eq : 6 * ((dPosNat (a, b, c, d, e) : ℚ) - (dNegNat (a, b, c, d, e) : ℚ)) =
              dRat a b c d e + dRat a b d c e + dRat a c b d e +
              dRat a c d b e + dRat a d b c e + dRat a d c b e := by
            dsimp only [dPosNat, dNegNat, dRat]
            rw [heq_bdc, heq_cbd, heq_cdb, heq_dbc, heq_dcb]
            have hae := hst_lt a e
            interval_cases h0 : st a e <;> simp <;> ring
          linarith only [hps, h6eq]
      rw [← hcomb m5Pairs20 hlt_pairs, List.map_map, List.map_map]
      rfl
    -- Final combination!
    have hq_sum_eq : ∑ f : Fin 5 ↪ Fin 5, qRat (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val =
        (∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 0 ∧ edgeSt H' (f 1) (f 2) = 0 then (m5QOff0 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        ((∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 0 ∧ edgeSt H' (f 1) (f 2) = 1 then (m5QOff1 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        ((∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 1 ∧ edgeSt H' (f 1) (f 2) = 1 then (m5QOff2 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        ((∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 1 ∧ edgeSt H' (f 1) (f 2) = 2 then (m5QOff3 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        ((∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 0 ∧ edgeSt H' (f 0) (f 2) = 2 ∧ edgeSt H' (f 1) (f 2) = 2 then (m5QOff4 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0) +
        (∑ f : Fin 5 ↪ Fin 5, if edgeSt H' (f 0) (f 1) = 1 ∧ edgeSt H' (f 0) (f 2) = 1 ∧ edgeSt H' (f 1) (f 2) = 1 then (m5QOff5 (edgeSt H' (f 0) (f 3)) (edgeSt H' (f 1) (f 3)) (edgeSt H' (f 2) (f 3)) (edgeSt H' (f 0) (f 4)) (edgeSt H' (f 1) (f 4)) (edgeSt H' (f 2) (f 4)) : ℚ) - (m5QB : ℚ) else 0))))) := by
      simp_rw [qRat, Finset.sum_add_distrib]
      dsimp only [st]; simp_rw [← hst_eq, add_assoc]
    have hd_sum_eq : ∑ f : Fin 5 ↪ Fin 5, dRat (f 0).val (f 1).val (f 2).val (f 3).val (f 4).val =
        -(120 * 200 * 64 * 6 : ℚ) * m5TargetFn H' := by
      unfold m5TargetFn
      rw [← mul_assoc, show -(120 * 200 * 64 * 6 : ℚ) * (120 * 200 * 64 * 6 : ℚ)⁻¹ = -1 by norm_num,
        neg_one_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only [dRat, st]; simp_rw [← hst_eq]
      have hadj : (edgeSt H' (f 0) (f 4) = 1) ↔ H'.adj (f 0) (f 4) = true := by
        unfold edgeSt; cases H'.adj (f 0) (f 4) <;> cases H'.adj (f 4) (f 0) <;> simp
      by_cases ha : H'.adj (f 0) (f 4) = true
      · simp [hadj.mpr ha, ha]
      · have hne : edgeSt H' (f 0) (f 4) ≠ 1 := fun h => ha (hadj.mp h)
        simp [hne, ha]
    rw [← mul_add, ← mul_add, ← mul_add, ← mul_add, ← mul_add, ← hq_sum_eq, ← hq_triples_eq]
    have hfin : ∀ (x y z w : ℚ),
        400 * x + y ≤ -1536000 → 6 * y = z → z = -(120 * 200 * 64 * 6 : ℚ) * w →
        1 + (120 * 64 : ℚ)⁻¹ * (2 * x) ≤ w := by
      intro x y z w h1 h2 h3; linarith only [h1, h2, h3]
    exact hfin _ _ _ _ hq_ineq hd_pairs_eq hd_sum_eq

/-- **Paper 4 / Helium B2 Theorem (`200 * r ≤ 69 * |V|` at `q = 3`, Zero Error):**
Every nonempty finite `QFree 3` digraph with `δ⁺(D) ≥ r` obeys `200 * r ≤ 69 * |V|` (`0.345`,
strictly beating HKN 2017 `0.3465`) with zero `O(1 / n)` error (via `cert_ch3_m5` + `lexBlowup`). -/
theorem ch_q3_69_200 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {r : ℕ}
    (hQ : DATG.Targets.CH.QFree D 3)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    200 * r ≤ 69 * Fintype.card V := by
  by_contra hgt
  push Not at hgt
  set n := Fintype.card V
  refine ch_flagSOS_error_free_of_blowup cert_ch3_m5 (by norm_num : (0 : ℚ) < 1) D ?_ ?_
  · intro t _ f
    have hQ' := lexBlowup_qfree (t := t) hQ
    intro x k hk1 hkq hw
    have hproj : ∀ {m : ℕ} {u v : Fin 5},
        DATG.Targets.CH.Walk (toFinDigraph (pullbackDigraph (lexBlowup D t) f)).toDigraph m u v →
        DATG.Targets.CH.Walk (lexBlowup D t) m (f u) (f v) := by
      intro m u v h
      induction h with
      | nil z => exact DATG.Targets.CH.Walk.nil (f z)
      | cons hadj _ ih =>
        exact DATG.Targets.CH.Walk.cons ((toFinDigraph_adj _ _ _).mp hadj) ih
    exact hQ' (f x) k hk1 hkq (hproj hw)
  · refine ⟨max 5 324, by omega, fun t ht => ?_⟩
    let G := lexBlowup D t
    have hN_ge5 : 5 ≤ Fintype.card (V × Fin t) := by
      rw [lexBlowup_card]
      calc 5 ≤ t := (le_max_left _ _).trans ht
        _ = t * 1 := (mul_one t).symm
        _ ≤ t * n := Nat.mul_le_mul_left t Fintype.card_pos
    have hcoeff_nn : (0 : ℚ) ≤ (120 * 200 * 64 * 6 * ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ))⁻¹ := by
      have : (0 : ℚ) < ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ) := by
        exact_mod_cast descFactorial_pos_of_le hN_ge5
      positivity
    let termOfG : (Fin 5 ↪ V × Fin t) → ℚ := fun h =>
      let H := toFinDigraph (pullbackDigraph G h)
      (m5LamSym (edgeSt H 0 1) (edgeSt H 0 2) (edgeSt H 0 3)
                (edgeSt H 1 2) (edgeSt H 1 3) (edgeSt H 2 3) : ℚ) *
        (if H.adj 0 4 then -131 else 69)
    have hrew : ∑ H : FinDigraph 5, cert_ch3_m5.target H * indDensity H.toDigraph G =
        (120 * 200 * 64 * 6 * ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ))⁻¹ *
          ∑ f : Fin 5 ↪ Fin 5, ∑ h : Fin 5 ↪ V × Fin t, termOfG h := by
      let wt : FinDigraph 5 → (Fin 5 ↪ Fin 5) → ℚ := fun H f =>
        (m5LamSym (edgeSt H (f 0) (f 1)) (edgeSt H (f 0) (f 2)) (edgeSt H (f 0) (f 3))
                  (edgeSt H (f 1) (f 2)) (edgeSt H (f 1) (f 3)) (edgeSt H (f 2) (f 3)) : ℚ) *
          (if H.adj (f 0) (f 4) then -131 else 69)
      have h1 : ∀ H : FinDigraph 5,
          cert_ch3_m5.target H * indDensity H.toDigraph G =
            (120 * 200 * 64 * 6 * ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ))⁻¹ *
              ∑ f : Fin 5 ↪ Fin 5, ∑ g : Fin 5 ↪ V × Fin t,
                if toFinDigraph (pullbackDigraph G g) = H then wt H f else 0 := by
        intro H
        change m5TargetFn H * indDensity H.toDigraph G = _
        unfold m5TargetFn indDensity embCount indEmbs
        have hcnt : ((Finset.univ.filter fun g : Fin 5 ↪ V × Fin t =>
            IsInducedEmb H.toDigraph G g).card : ℚ) =
            ∑ g : Fin 5 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInducedEmb_finDigraph_iff, eq_comm]
        rw [hcnt, div_eq_mul_inv]
        change (120 * 200 * 64 * 6 : ℚ)⁻¹ * (∑ f : Fin 5 ↪ Fin 5, wt H f) *
            ((∑ g : Fin 5 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0) *
              ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ)⁻¹) = _
        have hfac : (120 * 200 * 64 * 6 : ℚ)⁻¹ * (∑ f : Fin 5 ↪ Fin 5, wt H f) *
            ((∑ g : Fin 5 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0) *
              ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ)⁻¹) =
            (120 * 200 * 64 * 6 * ((Fintype.card (V × Fin t)).descFactorial 5 : ℚ))⁻¹ *
              ((∑ f : Fin 5 ↪ Fin 5, wt H f) *
                (∑ g : Fin 5 ↪ V × Fin t, if toFinDigraph (pullbackDigraph G g) = H then (1 : ℚ) else 0)) := by
          rw [mul_inv (120 * 200 * 64 * 6 : ℚ)]; ring
        rw [hfac]; congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun H _ => h1 H, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      have hreidx : ∑ g : Fin 5 ↪ V × Fin t, ∑ H : FinDigraph 5,
          (if toFinDigraph (pullbackDigraph G g) = H then wt H f else 0) =
          ∑ g : Fin 5 ↪ V × Fin t, termOfG (f.trans g) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (toFinDigraph (pullbackDigraph G g))]
        · simp only [ite_true, wt, termOfG]
          have hedge : ∀ a b : Fin 5,
              edgeSt (toFinDigraph (pullbackDigraph G g)) (f a) (f b) =
                edgeSt (toFinDigraph (pullbackDigraph G (f.trans g))) a b := by
            intro a b
            simp only [edgeSt, toFinDigraph, pullbackDigraph, Function.Embedding.trans_apply]
            by_cases hp : G.adj (g (f a)) (g (f b)) <;>
              by_cases hq : G.adj (g (f b)) (g (f a)) <;> simp [hp, hq]
          have hadj : (toFinDigraph (pullbackDigraph G g)).adj (f 0) (f 4) =
              (toFinDigraph (pullbackDigraph G (f.trans g))).adj 0 4 := by
            simp only [toFinDigraph, pullbackDigraph]; rfl
          rw [hedge 0 1, hedge 0 2, hedge 0 3, hedge 1 2, hedge 1 3, hedge 2 3, hadj]
        · intro H _ hne; simp [hne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hreidx]
      let feq : Equiv.Perm (Fin 5) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
      exact Fintype.sum_equiv
        { toFun := fun g => feq.toEmbedding.trans g
          invFun := fun h => feq.symm.toEmbedding.trans h
          left_inv := fun g => by apply Function.Embedding.ext; intro i; simp [feq]
          right_inv := fun h => by apply Function.Embedding.ext; intro i; simp [feq] }
        _ termOfG (fun _ => rfl)
    rw [hrew]
    refine mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (Finset.sum_nonpos fun _ _ => ?_)
    let extend4 : (φ : Fin 4 ↪ V × Fin t) → {v : V × Fin t // v ∉ Set.range φ} → (Fin 5 ↪ V × Fin t) :=
      fun φ x =>
        { toFun := fun i => if h : i.val < 4 then φ ⟨i.val, h⟩ else x.1
          inj' := fun i j hij => by
            by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4 <;>
              simp only [hi, hj, dite_true, dite_false] at hij
            · exact Fin.ext (congr_arg (Fin.val : Fin 4 → ℕ) (φ.injective hij))
            · exact (x.2 ⟨⟨i.val, hi⟩, hij⟩).elim
            · exact (x.2 ⟨⟨j.val, hj⟩, hij.symm⟩).elim
            · exact Fin.ext (by omega) }
    have hsplit : ∑ h : Fin 5 ↪ V × Fin t, termOfG h =
        ∑ φ : Fin 4 ↪ V × Fin t,
          ∑ x : {v : V × Fin t // v ∉ Set.range φ}, termOfG (extend4 φ x) := by
      have hsig_eq : ∀ (ψ₁ ψ₂ : Fin 4 ↪ V × Fin t) (_ : ψ₁ = ψ₂)
          (a : {v : V × Fin t // v ∉ Set.range ψ₁}) (b : {v : V × Fin t // v ∉ Set.range ψ₂}),
          a.1 = b.1 → (⟨ψ₁, a⟩ : Σ ψ : Fin 4 ↪ V × Fin t, {v : V × Fin t // v ∉ Set.range ψ}) = ⟨ψ₂, b⟩ := by
        rintro ψ₁ _ rfl a b hab; exact congrArg (Sigma.mk ψ₁) (Subtype.ext hab)
      let e5 : (Σ φ : Fin 4 ↪ V × Fin t, {v : V × Fin t // v ∉ Set.range φ}) ≃ (Fin 5 ↪ V × Fin t) :=
        { toFun := fun ⟨φ, x⟩ => extend4 φ x
          invFun := fun h =>
            let φ : Fin 4 ↪ V × Fin t := (Fin.castLEEmb (by decide : 4 ≤ 5)).trans h
            ⟨φ, ⟨h 4, by
              rintro ⟨i, hi⟩
              have := congr_arg Fin.val (h.injective hi)
              change i.val = 4 at this; omega⟩⟩
          left_inv := fun ⟨φ, x⟩ => by
            have hφ : (Fin.castLEEmb (by decide : 4 ≤ 5)).trans (extend4 φ x) = φ := by
              apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
            exact hsig_eq _ _ hφ _ _ rfl
          right_inv := fun h => by
            apply Function.Embedding.ext; intro i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e5 (fun p => termOfG (e5 p)) termOfG (fun _ => rfl), Fintype.sum_sigma]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    rw [hsplit]
    refine Finset.sum_nonpos fun φ _ => ?_
    let Hφ := toFinDigraph (pullbackDigraph G φ)
    let lamVal := m5LamSym (edgeSt Hφ 0 1) (edgeSt Hφ 0 2) (edgeSt Hφ 0 3)
      (edgeSt Hφ 1 2) (edgeSt Hφ 1 3) (edgeSt Hφ 2 3)
    have hinner : ∑ x : {v : V × Fin t // v ∉ Set.range φ}, termOfG (extend4 φ x) =
        (lamVal : ℚ) * ∑ x : {v : V × Fin t // v ∉ Set.range φ},
          (if G.adj (φ 0) x.1 then (-131 : ℚ) else 69) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [termOfG]
      have he : ∀ (a b : Fin 4),
          edgeSt (toFinDigraph (pullbackDigraph G (extend4 φ x)))
            (a.castLE (by decide)) (b.castLE (by decide)) = edgeSt Hφ a b := by
        intro a b
        have ha : extend4 φ x (a.castLE (by decide)) = φ a := by fin_cases a <;> rfl
        have hb : extend4 φ x (b.castLE (by decide)) = φ b := by fin_cases b <;> rfl
        simp only [edgeSt, Hφ, toFinDigraph, pullbackDigraph, ha, hb]
        by_cases hp : G.adj (φ a) (φ b) <;> by_cases hq : G.adj (φ b) (φ a) <;> simp [hp, hq]
      rw [show (0 : Fin 5) = (0 : Fin 4).castLE (by decide) from rfl,
        show (1 : Fin 5) = (1 : Fin 4).castLE (by decide) from rfl,
        show (2 : Fin 5) = (2 : Fin 4).castLE (by decide) from rfl,
        show (3 : Fin 5) = (3 : Fin 4).castLE (by decide) from rfl,
        he 0 1, he 0 2, he 0 3, he 1 2, he 1 3, he 2 3]
      have hadj : (toFinDigraph (pullbackDigraph G (extend4 φ x))).adj 0 4 = true ↔ G.adj (φ 0) x.1 := by
        rw [toFinDigraph_adj]; rfl
      by_cases hg : G.adj (φ 0) x.1
      · simp [hadj.mpr hg, hg, lamVal]
      · have hbf : (toFinDigraph (pullbackDigraph G (extend4 φ x))).adj 0 4 = false :=
          Bool.eq_false_iff.mpr fun ht => hg (hadj.mp ht)
        simp [hbf, hg, lamVal]
    rw [hinner]
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    set N := Fintype.card (V × Fin t)
    let rem : Finset (V × Fin t) := Finset.univ.filter fun v => v ∉ Set.range φ
    let good : Finset (V × Fin t) := rem.filter fun v => G.adj (φ 0) v
    have hrem_card : rem.card = N - 4 := by
      have hsub : Finset.univ.filter (fun v : V × Fin t => v ∈ Set.range φ) = Finset.univ.image φ := by
        ext v; simp [Set.mem_range]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V × Fin t))) (p := fun v => v ∈ Set.range φ)
      rw [hsub, Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin] at hpart
      change 4 + rem.card = N at hpart; omega
    have hgood_ge : t * r - 3 ≤ good.card := by
      have hdeg_G : t * r ≤ DATG.Targets.CH.outDeg G (φ 0) := by
        rw [lexBlowup_outDeg]; exact Nat.mul_le_mul_left t (hdeg (φ 0).1)
      have hout_sub : DATG.Targets.CH.outN G (φ 0) ⊆ good ∪ {φ 1, φ 2, φ 3} := by
        intro v hv
        by_cases hmem : v ∈ Set.range φ
        · rcases hmem with ⟨i, rfl⟩
          fin_cases i
          · exact (G.loopless _ (DATG.Targets.CH.mem_outN.mp hv)).elim
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem⟩, DATG.Targets.CH.mem_outN.mp hv⟩)
      have hle : DATG.Targets.CH.outDeg G (φ 0) ≤ good.card + 3 := by
        calc (DATG.Targets.CH.outN G (φ 0)).card
            ≤ (good ∪ {φ 1, φ 2, φ 3}).card := Finset.card_le_card hout_sub
          _ ≤ good.card + ({φ 1, φ 2, φ 3} : Finset (V × Fin t)).card := Finset.card_union_le _ _
          _ ≤ good.card + 3 := by
                have h3 : ({φ 1, φ 2, φ 3} : Finset (V × Fin t)).card ≤ 3 :=
                  (Finset.card_insert_le _ _).trans (by have := Finset.card_le_two (a := φ 2) (b := φ 3); omega)
                omega
      omega
    have hsum_rem : ∑ x : {v : V × Fin t // v ∉ Set.range φ},
        (if G.adj (φ 0) x.1 then (-131 : ℚ) else 69) =
        69 * (rem.card : ℚ) - 200 * (good.card : ℚ) := by
      rw [← Finset.sum_subtype rem (p := fun v => v ∉ Set.range φ) (fun v => by simp [rem])
        (fun v => if G.adj (φ 0) v then (-131 : ℚ) else 69)]
      have h2 : ∀ v : V × Fin t, (if G.adj (φ 0) v then (-131 : ℚ) else 69) =
          69 - 200 * (if G.adj (φ 0) v then (1 : ℚ) else 0) := fun v => by split_ifs <;> norm_num
      simp_rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hsum_rem, hrem_card]
    have hN_eq : N = t * n := lexBlowup_card t
    have htr_ge3 : 3 ≤ t * r := by
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => by subst h0; omega
      have ht3 : 3 ≤ t := by omega
      nlinarith
    have hcast_rem : ((N - 4 : ℕ) : ℚ) = (t : ℚ) * (n : ℚ) - 4 := by
      rw [Nat.cast_sub (by omega : 4 ≤ N), hN_eq, Nat.cast_mul]; norm_num
    have hcast_good : (t : ℚ) * (r : ℚ) - 3 ≤ (good.card : ℚ) := by
      have h1 : ((t * r - 3 : ℕ) : ℚ) ≤ (good.card : ℚ) := by exact_mod_cast hgood_ge
      rw [Nat.cast_sub htr_ge3, Nat.cast_mul, Nat.cast_ofNat] at h1; exact h1
    rw [hcast_rem]
    have ht_ge : (324 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ((le_max_right _ _).trans ht)
    have hgap : (1 : ℚ) ≤ 200 * (r : ℚ) - 69 * (n : ℚ) := by
      have hcast : (69 : ℚ) * (n : ℚ) + 1 ≤ 200 * (r : ℚ) := by exact_mod_cast (show 69 * n + 1 ≤ 200 * r by omega)
      linarith only [hcast]
    nlinarith only [hcast_good, ht_ge, hgap]

end CertCH3M5

/-! ## Section 2: Two-Radius Nested-Ball `M = 4` Flag-SOS Engine (`CERT_MIX_43` & `CERT_MIX_128`) -/

section MixedFlagSOS

open DATG.Core.Coverage
open DATG.Core.FlagSOS
open DATG.Core.GaloisResidual (IsOriented)
open DATG.Targets.CH.BallGrowthAndSpectral
open DATG.Targets.CH.FlagSOSCertData

/-- Valid two-radius nested-ball digraph pair `(R₁, R₂)`:
`R₁ ⊆ R₂`, `R₂` is oriented (loopless, no digons), and no directed 3-cycle in `R₂` contains an `R₁` arc. -/
def IsValidMixedPair {V : Type*} (R₁ R₂ : Digraph V) : Prop :=
  (∀ u v : V, R₁.adj u v → R₂.adj u v) ∧
  IsOriented R₂ ∧
  (∀ a b c : V, R₁.adj a b → R₂.adj b c → ¬ R₂.adj c a)

lemma lexBlowup_validMixedPair {V : Type*} {R₁ R₂ : Digraph V}
    (h : IsValidMixedPair R₁ R₂) (t : ℕ) :
    IsValidMixedPair (lexBlowup R₁ t) (lexBlowup R₂ t) :=
  ⟨fun u v huv => h.1 u.1 v.1 huv,
   fun u v huv hvu => h.2.1 u.1 v.1 huv hvu,
   fun a b c hab hbc hca => h.2.2 a.1 b.1 c.1 hab hbc hca⟩

private noncomputable def mixSt {V : Type*} (R₁ R₂ : Digraph V) (u v : V) : ℕ :=
  if R₁.adj u v then 1 else if R₁.adj v u then 2 else if R₂.adj u v then 3 else if R₂.adj v u then 4 else 0

private lemma mixSt_lt_five {V : Type*} (R₁ R₂ : Digraph V) (u v : V) : mixSt R₁ R₂ u v < 5 := by
  unfold mixSt; split_ifs <;> omega

private lemma mixSt_self {V : Type*} (R₁ R₂ : Digraph V) (u : V) : mixSt R₁ R₂ u u = 0 := by
  simp [mixSt, R₁.loopless u, R₂.loopless u]

private lemma mixSt_flip {V : Type*} {R₁ R₂ : Digraph V} (hv : IsValidMixedPair R₁ R₂) (u v : V) :
    mixSt R₁ R₂ v u = flipMix (mixSt R₁ R₂ u v) := by
  unfold mixSt flipMix
  by_cases h1 : R₁.adj u v
  · have h2 : ¬ R₁.adj v u := fun h => hv.2.1 u v (hv.1 u v h1) (hv.1 v u h)
    simp [h1, h2]
  · by_cases h2 : R₁.adj v u
    · simp [h1, h2]
    · by_cases h3 : R₂.adj u v
      · have h4 : ¬ R₂.adj v u := hv.2.1 u v h3
        simp [h1, h2, h3, h4]
      · by_cases h4 : R₂.adj v u
        · simp [h1, h2, h3, h4]
        · simp [h1, h2, h3, h4]

private lemma mixSt_eq_one_iff {V : Type*} (R₁ R₂ : Digraph V) (u v : V) :
    mixSt R₁ R₂ u v = 1 ↔ R₁.adj u v := by
  unfold mixSt; split_ifs <;> simp_all

private lemma mixSt_eq_one_or_three_iff {V : Type*} {R₁ R₂ : Digraph V}
    (hv : IsValidMixedPair R₁ R₂) (u v : V) :
    (mixSt R₁ R₂ u v = 1 ∨ mixSt R₁ R₂ u v = 3) ↔ R₂.adj u v := by
  unfold mixSt
  by_cases h1 : R₁.adj u v
  · simp [h1, hv.1 u v h1]
  · by_cases h2 : R₁.adj v u
    · have hnr2 : ¬ R₂.adj u v := fun h => hv.2.1 v u (hv.1 v u h2) h
      simp [h1, h2, hnr2]
    · by_cases h3 : R₂.adj u v
      · simp [h1, h2, h3]
      · by_cases h4 : R₂.adj v u <;> simp [h1, h2, h3, h4]

private lemma validMix3_of_validMixedPair {V : Type*} {R₁ R₂ : Digraph V}
    (hv : IsValidMixedPair R₁ R₂) (a b c : V) :
    validMix3 (mixSt R₁ R₂ a b) (mixSt R₁ R₂ a c) (mixSt R₁ R₂ b c) = true := by
  by_contra hne
  have hfalse : validMix3 (mixSt R₁ R₂ a b) (mixSt R₁ R₂ a c) (mixSt R₁ R₂ b c) = false :=
    Bool.eq_false_iff.mpr hne
  simp only [validMix3, Bool.not_eq_false', Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hfalse
  have h1 : ∀ u v, mixSt R₁ R₂ u v = 1 → R₁.adj u v := fun u v h => (mixSt_eq_one_iff R₁ R₂ u v).mp h
  have h2 : ∀ u v, mixSt R₁ R₂ u v = 2 → R₁.adj v u := fun u v h => by
    rw [← mixSt_eq_one_iff R₁ R₂, mixSt_flip hv u v, h]; rfl
  have h13 : ∀ u v, (mixSt R₁ R₂ u v = 1 ∨ mixSt R₁ R₂ u v = 3) → R₂.adj u v :=
    fun u v h => (mixSt_eq_one_or_three_iff hv u v).mp h
  have h24 : ∀ u v, (mixSt R₁ R₂ u v = 2 ∨ mixSt R₁ R₂ u v = 4) → R₂.adj v u := fun u v h => by
    rw [← mixSt_eq_one_or_three_iff hv, mixSt_flip hv u v]
    rcases h with h | h <;> simp [h, flipMix]
  rcases hfalse with ⟨⟨⟨hab, hbc⟩, hca⟩, hhas1⟩ | ⟨⟨⟨hac, hcb⟩, hba⟩, hhas1⟩
  · have eab : R₂.adj a b := h13 a b hab
    have ebc : R₂.adj b c := h13 b c hbc
    have eca : R₂.adj c a := h24 a c hca
    rcases hhas1 with (h | h) | h
    · exact hv.2.2 a b c (h1 a b h) ebc eca
    · exact hv.2.2 b c a (h1 b c h) eca eab
    · exact hv.2.2 c a b (h2 a c h) eab ebc
  · have eac : R₂.adj a c := h13 a c hac
    have ecb : R₂.adj c b := h24 b c hcb
    have eba : R₂.adj b a := h24 a b hba
    rcases hhas1 with (h | h) | h
    · exact hv.2.2 a c b (h1 a c h) ecb eba
    · exact hv.2.2 c b a (h2 b c h) eba eac
    · exact hv.2.2 b a c (h2 a b h) eac ecb

private lemma checkNatGram25_spec {rt B QB : ℕ} {rCols : List (List ℕ)}
    {qFn : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hchk : checkNatGram25 rt B QB rCols qFn = true) :
    (∀ i j : Fin 25,
      (qFn (i.val / 5) (i.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ) =
        ∑ k : Fin rt,
          (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
          (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ))) ∧
    (∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 →
      qFn a0 a1 b0 b1 = qFn b0 b1 a0 a1) := by
  unfold checkNatGram25 at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  rcases hchk with ⟨⟨hlen25, hcolLens⟩, hrows⟩
  have hlen_i : ∀ i : ℕ, i < 25 → (rCols.getD i []).length = rt := fun i hi => by
    have hmem : rCols.getD i [] ∈ rCols := getD_mem_of_lt rCols [] (by omega)
    exact Nat.beq_eq.mp (List.all_eq_true.mp hcolLens _ hmem)
  have hle_pair : ∀ i j : ℕ, i < 25 → j < 25 → i ≤ j →
      dotNat (rCols.getD i []) (rCols.getD j []) + rt * B * B + QB =
        qFn (i / 5) (i % 5) (j / 5) (j % 5) +
          B * (sumNat (rCols.getD i []) + sumNat (rCols.getD j [])) ∧
      qFn (i / 5) (i % 5) (j / 5) (j % 5) = qFn (j / 5) (j % 5) (i / 5) (i % 5) := by
    intro i j hi hj hij
    have hr := List.all_eq_true.mp hrows i (List.mem_range.mpr hi)
    have hdj := List.all_eq_true.mp hr (j - i) (List.mem_range.mpr (by omega))
    have hadd : i + (j - i) = j := by omega
    simp only [hadd, Bool.and_eq_true, Nat.beq_eq] at hdj
    exact hdj
  have hsym : ∀ i j : ℕ, i < 25 → j < 25 →
      qFn (i / 5) (i % 5) (j / 5) (j % 5) = qFn (j / 5) (j % 5) (i / 5) (i % 5) := fun i j hi hj => by
    rcases le_total i j with hij | hji
    · exact (hle_pair i j hi hj hij).2
    · exact (hle_pair j i hj hi hji).2.symm
  have hgram_le : ∀ i j : Fin 25, i.val ≤ j.val →
      (qFn (i.val / 5) (i.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ) =
        ∑ k : Fin rt,
          (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
          (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ)) := by
    intro i j hij
    have heq := (hle_pair i.val j.val i.isLt j.isLt hij).1
    have hci := hlen_i i.val i.isLt; have hcj := hlen_i j.val j.isLt
    rw [dotNat_eq_fin_sum rt _ _ hci hcj, sumNat_eq_fin_sum rt _ hci, sumNat_eq_fin_sum rt _ hcj] at heq
    have hcast : (∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ) *
        ((rCols.getD j.val []).getD k.val 0 : ℤ)) + (rt : ℤ) * (B : ℤ) * (B : ℤ) + (QB : ℤ) =
        (qFn (i.val / 5) (i.val % 5) (j.val / 5) (j.val % 5) : ℤ) +
        (B : ℤ) * ((∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ)) +
                   (∑ k : Fin rt, ((rCols.getD j.val []).getD k.val 0 : ℤ))) := by exact_mod_cast heq
    have hexp : ∑ k : Fin rt,
        (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
        (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ)) =
        (∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ) *
          ((rCols.getD j.val []).getD k.val 0 : ℤ)) -
        (B : ℤ) * (∑ k : Fin rt, ((rCols.getD i.val []).getD k.val 0 : ℤ)) -
        (B : ℤ) * (∑ k : Fin rt, ((rCols.getD j.val []).getD k.val 0 : ℤ)) +
        (rt : ℤ) * (B : ℤ) * (B : ℤ) := by
      have hterm : ∀ k : Fin rt,
          (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
          (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ)) =
          ((rCols.getD i.val []).getD k.val 0 : ℤ) * ((rCols.getD j.val []).getD k.val 0 : ℤ) -
          (B : ℤ) * ((rCols.getD i.val []).getD k.val 0 : ℤ) -
          (B : ℤ) * ((rCols.getD j.val []).getD k.val 0 : ℤ) + (B : ℤ) * (B : ℤ) :=
        fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith only [hcast, hexp]
  refine ⟨fun i j => ?_, fun a0 a1 b0 b1 ha0 ha1 hb0 hb1 => ?_⟩
  · rcases le_total i.val j.val with hij | hji
    · exact hgram_le i j hij
    · rw [hsym i.val j.val i.isLt j.isLt, hgram_le j i hji]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · let i := 5 * a0 + a1; let j := 5 * b0 + b1
    have h := hsym i j (by omega) (by omega)
    have ha : i / 5 = a0 ∧ i % 5 = a1 := ⟨by omega, by omega⟩
    have hb : j / 5 = b0 ∧ j % 5 = b1 := ⟨by omega, by omega⟩
    simpa [ha.1, ha.2, hb.1, hb.2] using h

private def isPerm4Tuple (p : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a, b, c, d) := p
  a < 4 && b < 4 && c < 4 && d < 4 &&
  a != b && a != c && a != d && b != c && b != d && c != d

private def mixPermsFromPairs : List (ℕ × ℕ × ℕ × ℕ) :=
  mixPairs12.flatMap fun (a, b, c, d) => [(a, b, c, d), (a, b, d, c)]

private lemma mixPermsFromPairs_ok :
    mixPermsFromPairs.length = 24 ∧ mixPermsFromPairs.Nodup ∧
      mixPermsFromPairs.all isPerm4Tuple = true := by decide +kernel

private lemma mixPermsNonId_valid : mixPermsNonId.all isPerm4Tuple = true := by decide +kernel

private lemma mixPairs12_lt4 :
    mixPairs12.all (fun (a, b, c, d) => a < 4 && b < 4 && c < 4 && d < 4) = true := by decide +kernel

private theorem isPerm4Tuple_unpack (p : ℕ × ℕ × ℕ × ℕ) (hp : isPerm4Tuple p = true) :
    p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4 ∧
    p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
  rcases p with ⟨a, b, c, d⟩
  simp only [isPerm4Tuple, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hp
  exact ⟨hp.1.1.1.1.1.1.1.1.1, hp.1.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.1.2, hp.1.1.1.1.1.1.2,
    hp.1.1.1.1.1.2, hp.1.1.1.1.2, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

private theorem perm4Fn_inj (p : ℕ × ℕ × ℕ × ℕ) (hp : isPerm4Tuple p = true) :
    Function.Injective (fun i : Fin 4 => match i.val with
      | 0 => (⟨p.1, (isPerm4Tuple_unpack p hp).1⟩ : Fin 4)
      | 1 => ⟨p.2.1, (isPerm4Tuple_unpack p hp).2.1⟩
      | 2 => ⟨p.2.2.1, (isPerm4Tuple_unpack p hp).2.2.1⟩
      | _ => ⟨p.2.2.2, (isPerm4Tuple_unpack p hp).2.2.2.1⟩) := by
  have h := isPerm4Tuple_unpack p hp
  rcases h with ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩
  intro i j hij
  have hv := congr_arg Fin.val hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (show p.1 = p.2.1 from hv) h1
  · exact absurd (show p.1 = p.2.2.1 from hv) h2
  · exact absurd (show p.1 = p.2.2.2 from hv) h3
  · exact absurd (show p.2.1 = p.1 from hv) h1.symm
  · rfl
  · exact absurd (show p.2.1 = p.2.2.1 from hv) h4
  · exact absurd (show p.2.1 = p.2.2.2 from hv) h5
  · exact absurd (show p.2.2.1 = p.1 from hv) h2.symm
  · exact absurd (show p.2.2.1 = p.2.1 from hv) h4.symm
  · rfl
  · exact absurd (show p.2.2.1 = p.2.2.2 from hv) h6
  · exact absurd (show p.2.2.2 = p.1 from hv) h3.symm
  · exact absurd (show p.2.2.2 = p.2.1 from hv) h5.symm
  · exact absurd (show p.2.2.2 = p.2.2.1 from hv) h6.symm
  · rfl

private def perm4OfTuple (p : ℕ × ℕ × ℕ × ℕ) (hp : isPerm4Tuple p = true) : Fin 4 ↪ Fin 4 :=
  ⟨fun i => match i.val with
    | 0 => ⟨p.1, (isPerm4Tuple_unpack p hp).1⟩
    | 1 => ⟨p.2.1, (isPerm4Tuple_unpack p hp).2.1⟩
    | 2 => ⟨p.2.2.1, (isPerm4Tuple_unpack p hp).2.2.1⟩
    | _ => ⟨p.2.2.2, (isPerm4Tuple_unpack p hp).2.2.2.1⟩,
   perm4Fn_inj p hp⟩

private lemma list_perm4_sum_eq {α : Type*} [AddCommMonoid α]
    (L : List (ℕ × ℕ × ℕ × ℕ))
    (hlen : L.length = 24) (hnd : L.Nodup) (hall : L.all isPerm4Tuple = true)
    (g : ℕ → ℕ → ℕ → ℕ → α) :
    (L.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2).sum =
      ∑ f : Fin 4 ↪ Fin 4, g (f 0).val (f 1).val (f 2).val (f 3).val := by
  let fn : Fin L.length → (Fin 4 ↪ Fin 4) := fun i =>
    perm4OfTuple (L.get i) (List.all_eq_true.mp hall _ (List.get_mem L i))
  have hinj : Function.Injective fn := by
    intro i j hij
    have h0 : (L.get i).1 = (L.get j).1 := congr_arg Fin.val (DFunLike.congr_fun hij 0)
    have h1 : (L.get i).2.1 = (L.get j).2.1 := congr_arg Fin.val (DFunLike.congr_fun hij 1)
    have h2 : (L.get i).2.2.1 = (L.get j).2.2.1 := congr_arg Fin.val (DFunLike.congr_fun hij 2)
    have h3 : (L.get i).2.2.2 = (L.get j).2.2.2 := congr_arg Fin.val (DFunLike.congr_fun hij 3)
    exact (List.nodup_iff_injective_get.mp hnd) (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))
  have hbij : Function.Bijective fn :=
    (Fintype.bijective_iff_injective_and_card fn).mpr ⟨hinj, by
      rw [Fintype.card_fin, card_fin_embedding, Fintype.card_fin, hlen]; norm_num⟩
  let eqv : Fin L.length ≃ (Fin 4 ↪ Fin 4) := Equiv.ofBijective fn hbij
  rw [← Fintype.sum_equiv eqv
    (fun i => g (eqv i 0).val (eqv i 1).val (eqv i 2).val (eqv i 3).val) _ (fun _ => rfl)]
  rw [list_sum_eq_fin_sum (L.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2)]
  have hlenM : (L.map fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2).length = L.length := List.length_map _
  refine Fintype.sum_equiv (finCongr hlenM) _ _ fun i => ?_
  rw [List.getElem_map]
  rfl

private def mixBase5 (a0 a1 a2 a3 a4 a5 : ℕ) : ℕ :=
  ((((a0 * 5 + a1) * 5 + a2) * 5 + a3) * 5 + a4) * 5 + a5

private lemma mixLeLex_of_base5_le {s01 s02 s03 s12 s13 s23 : ℕ}
    {st : ℕ → ℕ → ℕ} {p0 p1 p2 p3 : ℕ}
    (_hs01 : s01 < 5) (hs02 : s02 < 5) (hs03 : s03 < 5) (hs12 : s12 < 5) (hs13 : s13 < 5) (hs23 : s23 < 5)
    (_ha01 : st p0 p1 < 5) (ha02 : st p0 p2 < 5) (ha03 : st p0 p3 < 5)
    (ha12 : st p1 p2 < 5) (ha13 : st p1 p3 < 5) (ha23 : st p2 p3 < 5)
    (hle : mixBase5 s01 s02 s03 s12 s13 s23 ≤
      mixBase5 (st p0 p1) (st p0 p2) (st p0 p3) (st p1 p2) (st p1 p3) (st p2 p3)) :
    mixLeLex s01 s02 s03 s12 s13 s23 st p0 p1 p2 p3 = true := by
  unfold mixBase5 at hle
  unfold mixLeLex; dsimp only
  split_ifs <;> simp_all [Nat.beq_eq, Nat.ble_eq] <;> omega

private lemma flipMix_lt {s : ℕ} (hs : s < 5) : flipMix s < 5 := by
  interval_cases s <;> decide

private lemma mixPairSt_lt_five {s01 s02 s03 s12 s13 s23 : ℕ}
    (h01 : s01 < 5) (h02 : s02 < 5) (h03 : s03 < 5) (h12 : s12 < 5) (h13 : s13 < 5) (h23 : s23 < 5)
    (x y : ℕ) : mixPairSt s01 s02 s03 s12 s13 s23 x y < 5 := by
  dsimp only [mixPairSt]
  cases x with
  | zero => cases y with | zero => exact Nat.zero_lt_succ 4 | succ y => cases y with | zero => exact h01 | succ y => cases y with | zero => exact h02 | succ y => cases y with | zero => exact h03 | succ _ => exact Nat.zero_lt_succ 4
  | succ x => cases x with
    | zero => cases y with | zero => exact flipMix_lt h01 | succ y => cases y with | zero => exact Nat.zero_lt_succ 4 | succ y => cases y with | zero => exact h12 | succ y => cases y with | zero => exact h13 | succ _ => exact Nat.zero_lt_succ 4
    | succ x => cases x with
      | zero => cases y with | zero => exact flipMix_lt h02 | succ y => cases y with | zero => exact flipMix_lt h12 | succ y => cases y with | zero => exact Nat.zero_lt_succ 4 | succ y => cases y with | zero => exact h23 | succ _ => exact Nat.zero_lt_succ 4
      | succ x => cases x with
        | zero => cases y with | zero => exact flipMix_lt h03 | succ y => cases y with | zero => exact flipMix_lt h13 | succ y => cases y with | zero => exact flipMix_lt h23 | succ _ => exact Nat.zero_lt_succ 4
        | succ _ => exact Nat.zero_lt_succ 4

private lemma mixCheckBoth_spec {s01 s02 s03 s12 s13 s23 : ℕ}
    (h01 : s01 = 0 ∨ s01 = 1 ∨ s01 = 3)
    (h02 : s01 ≤ s02) (h03 : s02 ≤ s03) (h03_lt : s03 < 5)
    (h12 : s12 < 5) (h13 : s13 < 5) (h23 : s23 < 5)
    (hv1 : validMix3 s01 s02 s12 = true) (hv2 : validMix3 s01 s03 s13 = true)
    (hv3 : validMix3 s02 s03 s23 = true) (hv4 : validMix3 s12 s13 s23 = true)
    (hcan : mixIsCanon s01 s02 s03 s12 s13 s23 = true) :
    mix43Eval6Ok s01 s02 s03 s12 s13 s23 = true ∧ mix128Eval6Ok s01 s02 s03 s12 s13 s23 = true := by
  have hall5 : ∀ {f : ℕ → Bool}, all5 f = true → ∀ x < 5, f x = true := by
    intro f hf x hx; simp only [all5, Bool.and_eq_true] at hf
    interval_cases x; exact hf.1.1.1.1; exact hf.1.1.1.2; exact hf.1.1.2; exact hf.1.2; exact hf.2
  have hall5F : ∀ {lo : ℕ} {f : ℕ → Bool}, all5From lo f = true → ∀ x, lo ≤ x → x < 5 → f x = true := by
    intro lo f hf x hlo hx
    have hlo5 : lo < 5 := by omega
    interval_cases lo <;> simp only [all5From, Bool.and_eq_true] at hf <;> interval_cases x <;> tauto
  have hbr : mixCheckBothBranch s01 s02 = true := by
    have h02_lt : s02 < 5 := by omega
    rcases h01 with rfl | rfl | rfl <;> interval_cases s02
    · exact mixBothBranch0_eq
    · exact mixBothBranch1_eq
    · exact mixBothBranch2_eq
    · exact mixBothBranch3_eq
    · exact mixBothBranch4_eq
    · exact mixBothBranch5_eq
    · exact mixBothBranch6_eq
    · exact mixBothBranch7_eq
    · exact mixBothBranch8_eq
    · exact mixBothBranch9_eq
    · exact mixBothBranch10_eq
  unfold mixCheckBothBranch at hbr
  have h := hall5F hbr s03 h03 h03_lt
  have h := hall5 h s12 h12; simp only [hv1, Bool.not_true, Bool.false_or] at h
  have h := hall5 h s13 h13; simp only [hv2, Bool.not_true, Bool.false_or] at h
  have h := hall5 h s23 h23; simp only [hv3, hv4, Bool.and_self, Bool.not_true, Bool.false_or] at h
  simp only [hcan, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h

private noncomputable def mixQTerm {W : Type*} (QB : ℕ) (q0 q1 q2 : ℕ → ℕ → ℕ → ℕ → ℕ)
    (G₁ G₂ : Digraph W) (h : Fin 4 ↪ W) : ℤ :=
  match mixSt G₁ G₂ (h 0) (h 1) with
  | 0 => (q0 (mixSt G₁ G₂ (h 0) (h 2)) (mixSt G₁ G₂ (h 1) (h 2))
             (mixSt G₁ G₂ (h 0) (h 3)) (mixSt G₁ G₂ (h 1) (h 3)) : ℤ) - (QB : ℤ)
  | 1 => (q1 (mixSt G₁ G₂ (h 0) (h 2)) (mixSt G₁ G₂ (h 1) (h 2))
             (mixSt G₁ G₂ (h 0) (h 3)) (mixSt G₁ G₂ (h 1) (h 3)) : ℤ) - (QB : ℤ)
  | 3 => (q2 (mixSt G₁ G₂ (h 0) (h 2)) (mixSt G₁ G₂ (h 1) (h 2))
             (mixSt G₁ G₂ (h 0) (h 3)) (mixSt G₁ G₂ (h 1) (h 3)) : ℤ) - (QB : ℤ)
  | _ => 0

private noncomputable def mixDTerm {W : Type*} (b1n b2n : ℕ) (lam1 lam2 : ℕ → ℕ → ℕ → ℕ)
    (G₁ G₂ : Digraph W) (h : Fin 4 ↪ W) : ℤ :=
  let l1 : ℤ := (lam1 (mixSt G₁ G₂ (h 0) (h 2)) (mixSt G₁ G₂ (h 0) (h 3)) (mixSt G₁ G₂ (h 2) (h 3)) : ℤ)
  let l2 : ℤ := (lam2 (mixSt G₁ G₂ (h 0) (h 2)) (mixSt G₁ G₂ (h 0) (h 3)) (mixSt G₁ G₂ (h 2) (h 3)) : ℤ)
  (match mixSt G₁ G₂ (h 0) (h 1) with
   | 1 => 1000 * l1 + 1000 * l2
   | 3 => 1000 * l2
   | _ => 0) - ((b1n : ℤ) * l1 + (b2n : ℤ) * l2)

private lemma mixed_flagSOS_eval_from_nat
    {b1n b2n QB req : ℕ}
    {q0 q1 q2 : ℕ → ℕ → ℕ → ℕ → ℕ}
    {lam1 lam2 : ℕ → ℕ → ℕ → ℕ}
    (hq0_sym : ∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 → q0 a0 a1 b0 b1 = q0 b0 b1 a0 a1)
    (hq1_sym : ∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 → q1 a0 a1 b0 b1 = q1 b0 b1 a0 a1)
    (hq2_sym : ∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 → q2 a0 a1 b0 b1 = q2 b0 b1 a0 a1)
    (hl1_sym : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → lam1 a b c = lam1 b a (flipMix c))
    (hl2_sym : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → lam2 a b c = lam2 b a (flipMix c))
    {W : Type*} {G₁ G₂ : Digraph W} (hvG : IsValidMixedPair G₁ G₂) (h' : Fin 4 ↪ W)
    {s01 s02 s03 s12 s13 s23 : ℕ}
    (hlt01 : s01 < 5) (hlt02 : s02 < 5) (hlt03 : s03 < 5)
    (hlt12 : s12 < 5) (hlt13 : s13 < 5) (hlt23 : s23 < 5)
    (hst_eq : ∀ a b : Fin 4, mixSt G₁ G₂ (h' a) (h' b) = mixPairSt s01 s02 s03 s12 s13 s23 a.val b.val)
    (heval_ok : mixEval6Ok b1n b2n QB req q0 q1 q2 lam1 lam2 s01 s02 s03 s12 s13 s23 = true) :
    ∑ f : Fin 4 ↪ Fin 4,
      (2000 * mixQTerm QB q0 q1 q2 G₁ G₂ (f.trans h') +
        mixDTerm b1n b2n lam1 lam2 G₁ G₂ (f.trans h')) ≤ -2 * (req : ℤ) := by
  let st := mixPairSt s01 s02 s03 s12 s13 s23
  let fQ : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, c, d) =>
    match st a b with
    | 0 => q0 (st a c) (st b c) (st a d) (st b d)
    | 1 => q1 (st a c) (st b c) (st a d) (st b d)
    | 3 => q2 (st a c) (st b c) (st a d) (st b d)
    | _ => 0
  let fC : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, _, _) =>
    match st a b with | 0 => 1 | 1 => 1 | 3 => 1 | _ => 0
  let fDP : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, b, c, d) =>
    let l1 := lam1 (st a c) (st a d) (st c d)
    let l2 := lam2 (st a c) (st a d) (st c d)
    match st a b with | 1 => 1000 * l1 + 1000 * l2 | 3 => 1000 * l2 | _ => 0
  let fDN : (ℕ × ℕ × ℕ × ℕ) → ℕ := fun (a, _, c, d) =>
    b1n * lam1 (st a c) (st a d) (st c d) + b2n * lam2 (st a c) (st a d) (st c d)
  have hfold4 : ∀ (l : List (ℕ × ℕ × ℕ × ℕ)) (p1 p2 p3 p4 : ℕ),
      l.foldl (fun (a1, a2, a3, a4) x => (a1 + fQ x, a2 + fC x, a3 + fDP x, a4 + fDN x)) (p1, p2, p3, p4) =
        (p1 + (l.map fQ).sum, p2 + (l.map fC).sum, p3 + (l.map fDP).sum, p4 + (l.map fDN).sum) := by
    intro l; induction l with
    | nil => intro _ _ _ _; simp
    | cons x xs ih => intro _ _ _ _; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]
  have hnat_le : 2000 * (mixPairs12.map fQ).sum + (mixPairs12.map fDP).sum + req ≤
      2000 * QB * (mixPairs12.map fC).sum + (mixPairs12.map fDN).sum := by
    unfold mixEval6Ok at heval_ok
    dsimp -iota -proj +zetaHave only at heval_ok
    rw [list_foldl_congr mixPairs12
        (g := fun (a1, a2, a3, a4) x => (a1 + fQ x, a2 + fC x, a3 + fDP x, a4 + fDN x))
        (0, 0, 0, 0)] at heval_ok
    swap
    · rintro ⟨a1, a2, a3, a4⟩ ⟨a, b, c, d⟩
      dsimp only [fQ, fC, fDP, fDN, st]
      cases mixPairSt s01 s02 s03 s12 s13 s23 a b with
      | zero => simp only [add_zero, Nat.add_assoc]
      | succ n => cases n with
        | zero => simp only [Nat.add_assoc]
        | succ n => cases n with
          | zero => simp only [add_zero, Nat.add_assoc]
          | succ n => cases n with | zero => simp only [Nat.add_assoc] | succ _ => simp only [add_zero, Nat.add_assoc]
    rw [hfold4 mixPairs12 0 0 0 0] at heval_ok
    dsimp only at heval_ok
    simp only [zero_add] at heval_ok
    exact Nat.ble_eq.mp heval_ok
  have hint_le : 2000 * (((mixPairs12.map fQ).sum : ℤ) - (QB : ℤ) * ((mixPairs12.map fC).sum : ℤ)) +
      (((mixPairs12.map fDP).sum : ℤ) - ((mixPairs12.map fDN).sum : ℤ)) ≤ -(req : ℤ) := by
    have hcast : (2000 : ℤ) * ((mixPairs12.map fQ).sum : ℤ) + ((mixPairs12.map fDP).sum : ℤ) + (req : ℤ) ≤
        2000 * (QB : ℤ) * ((mixPairs12.map fC).sum : ℤ) + ((mixPairs12.map fDN).sum : ℤ) := by
      exact_mod_cast hnat_le
    linarith only [hcast]
  let qInt : ℕ → ℕ → ℕ → ℕ → ℤ := fun a b c d =>
    match st a b with
    | 0 => (q0 (st a c) (st b c) (st a d) (st b d) : ℤ) - (QB : ℤ)
    | 1 => (q1 (st a c) (st b c) (st a d) (st b d) : ℤ) - (QB : ℤ)
    | 3 => (q2 (st a c) (st b c) (st a d) (st b d) : ℤ) - (QB : ℤ)
    | _ => 0
  let dInt : ℕ → ℕ → ℕ → ℕ → ℤ := fun a b c d =>
    let l1 : ℤ := (lam1 (st a c) (st a d) (st c d) : ℤ)
    let l2 : ℤ := (lam2 (st a c) (st a d) (st c d) : ℤ)
    (match st a b with | 1 => 1000 * l1 + 1000 * l2 | 3 => 1000 * l2 | _ => 0) -
      ((b1n : ℤ) * l1 + (b2n : ℤ) * l2)
  have hst_lt : ∀ x y : ℕ, st x y < 5 := mixPairSt_lt_five hlt01 hlt02 hlt03 hlt12 hlt13 hlt23
  have hst_fl : ∀ x y : ℕ, x < 4 → y < 4 → st y x = flipMix (st x y) := fun x y hx hy => by
    have h1 := hst_eq ⟨y, hy⟩ ⟨x, hx⟩
    have h2 := hst_eq ⟨x, hx⟩ ⟨y, hy⟩
    dsimp only at h1 h2; dsimp only [st]
    rw [← h1, ← h2]
    exact mixSt_flip hvG (h' ⟨x, hx⟩) (h' ⟨y, hy⟩)
  have hok := mixPermsFromPairs_ok
  have hlt_pairs : ∀ p ∈ mixPairs12, p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4 := by
    rintro ⟨a, b, c, d⟩ hmem
    have h := List.all_eq_true.mp mixPairs12_lt4 _ hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hq_pairs_eq : 2 * (((mixPairs12.map fQ).sum : ℤ) - (QB : ℤ) * ((mixPairs12.map fC).sum : ℤ)) =
      ∑ f : Fin 4 ↪ Fin 4, qInt (f 0).val (f 1).val (f 2).val (f 3).val := by
    rw [← list_perm4_sum_eq mixPermsFromPairs hok.1 hok.2.1 hok.2.2 qInt]
    have hflat : (mixPermsFromPairs.map fun p => qInt p.1 p.2.1 p.2.2.1 p.2.2.2).sum =
        (mixPairs12.map fun p => qInt p.1 p.2.1 p.2.2.1 p.2.2.2 + qInt p.1 p.2.1 p.2.2.2 p.2.2.1).sum := by
      unfold mixPermsFromPairs
      rw [list_sum_map_flatMap]
      congr 1; apply List.map_congr_left
      rintro ⟨a, b, c, d⟩ _; simp
    rw [hflat, Nat.cast_list_sum, Nat.cast_list_sum]
    have hcomb : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
        2 * ((l.map fun p => (fQ p : ℤ)).sum - (QB : ℤ) * (l.map fun p => (fC p : ℤ)).sum) =
          (l.map fun p => qInt p.1 p.2.1 p.2.2.1 p.2.2.2 + qInt p.1 p.2.1 p.2.2.2 p.2.2.1).sum := by
      intro l; induction l with
      | nil => simp
      | cons p ps ih =>
        rcases p with ⟨a, b, c, d⟩
        simp only [List.map_cons, List.sum_cons]
        have hpair : 2 * ((fQ (a, b, c, d) : ℤ) - (QB : ℤ) * (fC (a, b, c, d) : ℤ)) =
            qInt a b c d + qInt a b d c := by
          have hab := hst_lt a b
          have hac := hst_lt a c; have hbc := hst_lt b c; have had := hst_lt a d; have hbd := hst_lt b d
          have hs0 := hq0_sym _ _ _ _ hac hbc had hbd
          have hs1 := hq1_sym _ _ _ _ hac hbc had hbd
          have hs2 := hq2_sym _ _ _ _ hac hbc had hbd
          dsimp only [fQ, fC, qInt]
          interval_cases st a b <;>
            simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, add_zero,
              hs0, hs1, hs2] <;> ring
        linarith only [ih, hpair]
    rw [← hcomb mixPairs12, List.map_map, List.map_map]
    simp only [Function.comp_def]
  have hd_pairs_eq : 2 * (((mixPairs12.map fDP).sum : ℤ) - ((mixPairs12.map fDN).sum : ℤ)) =
      ∑ f : Fin 4 ↪ Fin 4, dInt (f 0).val (f 1).val (f 2).val (f 3).val := by
    rw [← list_perm4_sum_eq mixPermsFromPairs hok.1 hok.2.1 hok.2.2 dInt]
    have hflat : (mixPermsFromPairs.map fun p => dInt p.1 p.2.1 p.2.2.1 p.2.2.2).sum =
        (mixPairs12.map fun p => dInt p.1 p.2.1 p.2.2.1 p.2.2.2 + dInt p.1 p.2.1 p.2.2.2 p.2.2.1).sum := by
      unfold mixPermsFromPairs
      rw [list_sum_map_flatMap]
      congr 1; apply List.map_congr_left
      rintro ⟨a, b, c, d⟩ _; simp
    rw [hflat, Nat.cast_list_sum, Nat.cast_list_sum]
    have hcomb : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
        (∀ p ∈ l, p.1 < 4 ∧ p.2.1 < 4 ∧ p.2.2.1 < 4 ∧ p.2.2.2 < 4) →
        2 * ((l.map fun p => (fDP p : ℤ)).sum - (l.map fun p => (fDN p : ℤ)).sum) =
          (l.map fun p => dInt p.1 p.2.1 p.2.2.1 p.2.2.2 + dInt p.1 p.2.1 p.2.2.2 p.2.2.1).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons p ps ih =>
        rcases p with ⟨a, b, c, d⟩
        have hp4 := hl _ List.mem_cons_self
        have hps := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        simp only [List.map_cons, List.sum_cons]
        have hpair : 2 * ((fDP (a, b, c, d) : ℤ) - (fDN (a, b, c, d) : ℤ)) =
            dInt a b c d + dInt a b d c := by
          have hab := hst_lt a b; have hac := hst_lt a c; have had := hst_lt a d; have hcd := hst_lt c d
          have hdc := hst_fl c d hp4.2.2.1 hp4.2.2.2
          have heq1 : lam1 (st a d) (st a c) (st d c) = lam1 (st a c) (st a d) (st c d) := by
            rw [hdc]; exact (hl1_sym _ _ _ hac had hcd).symm
          have heq2 : lam2 (st a d) (st a c) (st d c) = lam2 (st a c) (st a d) (st c d) := by
            rw [hdc]; exact (hl2_sym _ _ _ hac had hcd).symm
          dsimp only [fDP, fDN, dInt]
          rw [heq1, heq2]
          interval_cases st a b <;> push_cast <;> ring
        linarith only [hps, hpair]
    rw [← hcomb mixPairs12 hlt_pairs, List.map_map, List.map_map]
    simp only [Function.comp_def]
  have hsum_match : ∑ f : Fin 4 ↪ Fin 4,
      (2000 * mixQTerm QB q0 q1 q2 G₁ G₂ (f.trans h') +
        mixDTerm b1n b2n lam1 lam2 G₁ G₂ (f.trans h')) =
      2000 * (∑ f : Fin 4 ↪ Fin 4, qInt (f 0).val (f 1).val (f 2).val (f 3).val) +
        (∑ f : Fin 4 ↪ Fin 4, dInt (f 0).val (f 1).val (f 2).val (f 3).val) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg (2000 * ·) (Finset.sum_congr rfl fun f _ => ?_))
      (Finset.sum_congr rfl fun f _ => ?_)
    · dsimp only [mixQTerm, qInt, st]
      simp only [Function.Embedding.trans_apply, hst_eq]
    · dsimp only [mixDTerm, dInt, st]
      simp only [Function.Embedding.trans_apply, hst_eq]
  have hfin : ∀ (x y qS dS tot : ℤ),
      2000 * x + y ≤ -(req : ℤ) → 2 * x = qS → 2 * y = dS → tot = 2000 * qS + dS →
      tot ≤ -2 * (req : ℤ) := by
    intro x y qS dS tot h1 h2 h3 h4; linarith only [h1, h2, h3, h4]
  exact hfin _ _ _ _ _ hint_le hq_pairs_eq hd_pairs_eq hsum_match

private lemma mixed_flagSOS_pt_ub
    {b1n b2n QB req : ℕ}
    {q0 q1 q2 : ℕ → ℕ → ℕ → ℕ → ℕ}
    {lam1 lam2 : ℕ → ℕ → ℕ → ℕ}
    (hq0_sym : ∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 → q0 a0 a1 b0 b1 = q0 b0 b1 a0 a1)
    (hq1_sym : ∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 → q1 a0 a1 b0 b1 = q1 b0 b1 a0 a1)
    (hq2_sym : ∀ a0 a1 b0 b1 : ℕ, a0 < 5 → a1 < 5 → b0 < 5 → b1 < 5 → q2 a0 a1 b0 b1 = q2 b0 b1 a0 a1)
    (hl1_sym : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → lam1 a b c = lam1 b a (flipMix c))
    (hl2_sym : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → lam2 a b c = lam2 b a (flipMix c))
    (hcert : ∀ s01 s02 s03 s12 s13 s23 : ℕ,
      (s01 = 0 ∨ s01 = 1 ∨ s01 = 3) → s01 ≤ s02 → s02 ≤ s03 → s03 < 5 →
      s12 < 5 → s13 < 5 → s23 < 5 →
      validMix3 s01 s02 s12 = true → validMix3 s01 s03 s13 = true →
      validMix3 s02 s03 s23 = true → validMix3 s12 s13 s23 = true →
      mixIsCanon s01 s02 s03 s12 s13 s23 = true →
      mixEval6Ok b1n b2n QB req q0 q1 q2 lam1 lam2 s01 s02 s03 s12 s13 s23 = true)
    {W : Type*} {G₁ G₂ : Digraph W} (hvG : IsValidMixedPair G₁ G₂) (h : Fin 4 ↪ W) :
    ∑ f : Fin 4 ↪ Fin 4,
      (2000 * mixQTerm QB q0 q1 q2 G₁ G₂ (f.trans h) +
        mixDTerm b1n b2n lam1 lam2 G₁ G₂ (f.trans h)) ≤ -2 * (req : ℤ) := by
  let codeOf : Equiv.Perm (Fin 4) → ℕ := fun σ =>
    mixBase5 (mixSt G₁ G₂ (h (σ 0)) (h (σ 1))) (mixSt G₁ G₂ (h (σ 0)) (h (σ 2)))
             (mixSt G₁ G₂ (h (σ 0)) (h (σ 3))) (mixSt G₁ G₂ (h (σ 1)) (h (σ 2)))
             (mixSt G₁ G₂ (h (σ 1)) (h (σ 3))) (mixSt G₁ G₂ (h (σ 2)) (h (σ 3)))
  obtain ⟨σ₀, _, hσ₀_min⟩ :=
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).exists_min_image codeOf ⟨1, Finset.mem_univ _⟩
  let h' : Fin 4 ↪ W := σ₀.toEmbedding.trans h
  have hsum_eq_h' : ∑ f : Fin 4 ↪ Fin 4,
      (2000 * mixQTerm QB q0 q1 q2 G₁ G₂ (f.trans h) +
        mixDTerm b1n b2n lam1 lam2 G₁ G₂ (f.trans h)) =
      ∑ f : Fin 4 ↪ Fin 4,
      (2000 * mixQTerm QB q0 q1 q2 G₁ G₂ (f.trans h') +
        mixDTerm b1n b2n lam1 lam2 G₁ G₂ (f.trans h')) := by
    let eqv : (Fin 4 ↪ Fin 4) ≃ (Fin 4 ↪ Fin 4) :=
      { toFun := fun f => f.trans σ₀.toEmbedding
        invFun := fun f => f.trans σ₀.symm.toEmbedding
        left_inv := fun f => by ext i; simp
        right_inv := fun f => by ext i; simp }
    exact (Fintype.sum_equiv eqv _ _ fun f => by
      have hassoc : f.trans h' = (eqv f).trans h := Function.Embedding.ext fun _ => rfl
      rw [hassoc]).symm
  rw [hsum_eq_h']
  let s01 := mixSt G₁ G₂ (h' 0) (h' 1); let s02 := mixSt G₁ G₂ (h' 0) (h' 2)
  let s03 := mixSt G₁ G₂ (h' 0) (h' 3); let s12 := mixSt G₁ G₂ (h' 1) (h' 2)
  let s13 := mixSt G₁ G₂ (h' 1) (h' 3); let s23 := mixSt G₁ G₂ (h' 2) (h' 3)
  have hlt01 : s01 < 5 := mixSt_lt_five _ _ _ _; have hlt02 : s02 < 5 := mixSt_lt_five _ _ _ _
  have hlt03 : s03 < 5 := mixSt_lt_five _ _ _ _; have hlt12 : s12 < 5 := mixSt_lt_five _ _ _ _
  have hlt13 : s13 < 5 := mixSt_lt_five _ _ _ _; have hlt23 : s23 < 5 := mixSt_lt_five _ _ _ _
  have hmin_τ : ∀ τ : Equiv.Perm (Fin 4),
      mixBase5 s01 s02 s03 s12 s13 s23 ≤
        mixBase5 (mixSt G₁ G₂ (h' (τ 0)) (h' (τ 1))) (mixSt G₁ G₂ (h' (τ 0)) (h' (τ 2)))
                 (mixSt G₁ G₂ (h' (τ 0)) (h' (τ 3))) (mixSt G₁ G₂ (h' (τ 1)) (h' (τ 2)))
                 (mixSt G₁ G₂ (h' (τ 1)) (h' (τ 3))) (mixSt G₁ G₂ (h' (τ 2)) (h' (τ 3))) :=
    fun τ => hσ₀_min (τ.trans σ₀) (Finset.mem_univ _)
  have hst_eq : ∀ a b : Fin 4, mixSt G₁ G₂ (h' a) (h' b) = mixPairSt s01 s02 s03 s12 s13 s23 a.val b.val := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact mixSt_self G₁ G₂ (h' 0)
    · rfl
    · rfl
    · rfl
    · exact mixSt_flip hvG (h' 0) (h' 1)
    · exact mixSt_self G₁ G₂ (h' 1)
    · rfl
    · rfl
    · exact mixSt_flip hvG (h' 0) (h' 2)
    · exact mixSt_flip hvG (h' 1) (h' 2)
    · exact mixSt_self G₁ G₂ (h' 2)
    · rfl
    · exact mixSt_flip hvG (h' 0) (h' 3)
    · exact mixSt_flip hvG (h' 1) (h' 3)
    · exact mixSt_flip hvG (h' 2) (h' 3)
    · exact mixSt_self G₁ G₂ (h' 3)
  have hs01_ok : s01 = 0 ∨ s01 = 1 ∨ s01 = 3 := by
    have hsw := hmin_τ (Equiv.swap (0 : Fin 4) 1)
    simp only [mixBase5, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 1),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 1)] at hsw
    have h10 : mixSt G₁ G₂ (h' 1) (h' 0) = flipMix s01 := mixSt_flip hvG (h' 0) (h' 1)
    change ((((s01 * 5 + s02) * 5 + s03) * 5 + s12) * 5 + s13) * 5 + s23 ≤
      ((((mixSt G₁ G₂ (h' 1) (h' 0) * 5 + s12) * 5 + s13) * 5 + s02) * 5 + s03) * 5 + s23 at hsw
    rw [h10] at hsw
    interval_cases hs : s01
    · left; rfl
    · right; left; rfl
    · exfalso; have hfl : flipMix 2 = 1 := rfl; rw [hfl] at hsw; omega
    · right; right; rfl
    · exfalso; have hfl : flipMix 4 = 3 := rfl; rw [hfl] at hsw; omega
  have hs01_le_02 : s01 ≤ s02 := by
    have hsw := hmin_τ (Equiv.swap (1 : Fin 4) 2)
    simp only [mixBase5, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)] at hsw
    have h21 := mixSt_lt_five G₁ G₂ (h' 2) (h' 1)
    change ((((s01 * 5 + s02) * 5 + s03) * 5 + s12) * 5 + s13) * 5 + s23 ≤
      ((((s02 * 5 + s01) * 5 + s03) * 5 + mixSt G₁ G₂ (h' 2) (h' 1)) * 5 + s23) * 5 + s13 at hsw
    omega
  have hs02_le_03 : s02 ≤ s03 := by
    have hsw := hmin_τ (Equiv.swap (2 : Fin 4) 3)
    simp only [mixBase5, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 3)] at hsw
    have h32 := mixSt_lt_five G₁ G₂ (h' 3) (h' 2)
    change ((((s01 * 5 + s02) * 5 + s03) * 5 + s12) * 5 + s13) * 5 + s23 ≤
      ((((s01 * 5 + s03) * 5 + s02) * 5 + s13) * 5 + s12) * 5 + mixSt G₁ G₂ (h' 3) (h' 2) at hsw
    omega
  have hcan : mixIsCanon s01 s02 s03 s12 s13 s23 = true := by
    rw [mixIsCanon, List.all_eq_true]
    rintro ⟨p0, p1, p2, p3⟩ hmem
    have hp : isPerm4Tuple (p0, p1, p2, p3) = true := List.all_eq_true.mp mixPermsNonId_valid _ hmem
    let emb := perm4OfTuple (p0, p1, p2, p3) hp
    let τ : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective emb ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, rfl⟩)
    have hτ_val : (τ 0).val = p0 ∧ (τ 1).val = p1 ∧ (τ 2).val = p2 ∧ (τ 3).val = p3 :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hst_p : ∀ i j : Fin 4,
        mixPairSt s01 s02 s03 s12 s13 s23 (τ i).val (τ j).val = mixSt G₁ G₂ (h' (τ i)) (h' (τ j)) :=
      fun i j => (hst_eq (τ i) (τ j)).symm
    rw [← hτ_val.1, ← hτ_val.2.1, ← hτ_val.2.2.1, ← hτ_val.2.2.2]
    refine mixLeLex_of_base5_le hlt01 hlt02 hlt03 hlt12 hlt13 hlt23
      (by rw [hst_p]; exact mixSt_lt_five _ _ _ _) (by rw [hst_p]; exact mixSt_lt_five _ _ _ _)
      (by rw [hst_p]; exact mixSt_lt_five _ _ _ _) (by rw [hst_p]; exact mixSt_lt_five _ _ _ _)
      (by rw [hst_p]; exact mixSt_lt_five _ _ _ _) (by rw [hst_p]; exact mixSt_lt_five _ _ _ _) ?_
    simpa only [hst_p] using hmin_τ τ
  have heval_ok := hcert s01 s02 s03 s12 s13 s23 hs01_ok hs01_le_02 hs02_le_03 hlt03 hlt12 hlt13 hlt23
    (validMix3_of_validMixedPair hvG (h' 0) (h' 1) (h' 2))
    (validMix3_of_validMixedPair hvG (h' 0) (h' 1) (h' 3))
    (validMix3_of_validMixedPair hvG (h' 0) (h' 2) (h' 3))
    (validMix3_of_validMixedPair hvG (h' 1) (h' 2) (h' 3)) hcan
  exact mixed_flagSOS_eval_from_nat hq0_sym hq1_sym hq2_sym hl1_sym hl2_sym hvG h'
    hlt01 hlt02 hlt03 hlt12 hlt13 hlt23 hst_eq heval_ok

/-- **Generic Exact-Integer Two-Radius `M = 4` Flag-SOS Infeasibility Theorem (Paper 4):**
Any Gram-factored two-radius `M = 4` certificate with `0 < req`, `b_den = 1000`, symmetric
`S₂`-invariant multipliers, and pointwise certified `mixEval6Ok = true` on all canonical valid
mixed `4`-graphs eliminates EVERY finite nonempty valid mixed pair `(R₁, R₂)` with
`1000 * δ⁺(R₁) > b1n * |V|` and `1000 * δ⁺(R₂) > b2n * |V|` — with ZERO `O(1 / n)` error via
lexicographic blow-up! -/
theorem mixed_flagSOS_infeasible
    {b1n b2n B QB req : ℕ} (hreq : 0 < req)
    {rCols0 rCols1 rCols2 : List (List ℕ)}
    {q0 q1 q2 : ℕ → ℕ → ℕ → ℕ → ℕ}
    {lam1 lam2 : ℕ → ℕ → ℕ → ℕ}
    (hg0 : checkNatGram25 25 B QB rCols0 q0 = true)
    (hg1 : checkNatGram25 21 B QB rCols1 q1 = true)
    (hg2 : checkNatGram25 22 B QB rCols2 q2 = true)
    (hl1_sym : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → lam1 a b c = lam1 b a (flipMix c))
    (hl2_sym : ∀ a b c : ℕ, a < 5 → b < 5 → c < 5 → lam2 a b c = lam2 b a (flipMix c))
    (hcert : ∀ s01 s02 s03 s12 s13 s23 : ℕ,
      (s01 = 0 ∨ s01 = 1 ∨ s01 = 3) → s01 ≤ s02 → s02 ≤ s03 → s03 < 5 →
      s12 < 5 → s13 < 5 → s23 < 5 →
      validMix3 s01 s02 s12 = true → validMix3 s01 s03 s13 = true →
      validMix3 s02 s03 s23 = true → validMix3 s12 s13 s23 = true →
      mixIsCanon s01 s02 s03 s12 s13 s23 = true →
      mixEval6Ok b1n b2n QB req q0 q1 q2 lam1 lam2 s01 s02 s03 s12 s13 s23 = true)
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {R₁ R₂ : Digraph V} {r₁ r₂ : ℕ}
    (hvalid : IsValidMixedPair R₁ R₂)
    (hdeg1 : ∀ v : V, r₁ ≤ DATG.Targets.CH.outDeg R₁ v)
    (hdeg2 : ∀ v : V, r₂ ≤ DATG.Targets.CH.outDeg R₂ v)
    (hr1 : b1n * Fintype.card V < 1000 * r₁)
    (hr2 : b2n * Fintype.card V < 1000 * r₂) :
    False := by
  have hQ0 := checkNatGram25_spec hg0
  have hQ1 := checkNatGram25_spec hg1
  have hQ2 := checkNatGram25_spec hg2
  -- Extract upper bound `M_diag` on all diagonal entries `Q_b(i, i)` across all 3 blocks!
  obtain ⟨Mdiag, hMdiag_def⟩ : ∃ M : ℤ, M = (25 : ℤ) * ((q0 0 0 0 0 : ℤ) + 1) +
      ∑ i : Fin 25, (|((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
                     |((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
                     |((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))|) := ⟨_, rfl⟩
  have hMdiag_nn : 0 ≤ Mdiag := by
    rw [hMdiag_def]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  -- Choose blow-up factor `t` large enough to beat both degree-error (`2000`) and overlap-error!
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = max 2000 (24000 * Mdiag.toNat + 5) := ⟨_, rfl⟩
  have ht_ge2000 : 2000 ≤ t := by rw [ht_def]; exact le_max_left _ _
  have ht_big : 24000 * Mdiag.toNat + 5 ≤ t := by rw [ht_def]; exact le_max_right _ _
  let G₁ := lexBlowup R₁ t
  let G₂ := lexBlowup R₂ t
  have hvG : IsValidMixedPair G₁ G₂ := lexBlowup_validMixedPair hvalid t
  set n := Fintype.card V
  set N := Fintype.card (V × Fin t)
  have hN_eq : N = t * n := lexBlowup_card t
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hN_ge5 : 5 ≤ N := by rw [hN_eq]; nlinarith
  let qTerm : (Fin 4 ↪ V × Fin t) → ℤ := mixQTerm QB q0 q1 q2 G₁ G₂
  let dTerm : (Fin 4 ↪ V × Fin t) → ℤ := mixDTerm b1n b2n lam1 lam2 G₁ G₂
  -- STEP 1: Direct SOS lower bound `-(N*(N-1)*(N-2)) * Mdiag ≤ ∑ h, qTerm h`!
  have hQ_lb : -((N * (N - 1) * (N - 2) : ℕ) : ℤ) * Mdiag ≤ ∑ h : Fin 4 ↪ V × Fin t, qTerm h := by
    let extend2 : (φ : Fin 2 ↪ V × Fin t) →
        (w : Fin 2 ↪ {v : V × Fin t // v ∉ Set.range φ}) → (Fin 4 ↪ V × Fin t) :=
      fun φ w =>
        { toFun := fun i => if h : i.val < 2 then φ ⟨i.val, h⟩ else (w ⟨i.val - 2, by omega⟩).1
          inj' := fun i j hij => by
            by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
              simp only [hi, hj, dite_true, dite_false] at hij
            · exact Fin.ext (congr_arg (Fin.val : Fin 2 → ℕ) (φ.injective hij))
            · exact ((w ⟨j.val - 2, by omega⟩).2 ⟨⟨i.val, hi⟩, hij⟩).elim
            · exact ((w ⟨i.val - 2, by omega⟩).2 ⟨⟨j.val, hj⟩, hij.symm⟩).elim
            · have hsub := congr_arg (Fin.val : Fin 2 → ℕ) (w.injective (Subtype.ext hij))
              dsimp only at hsub; exact Fin.ext (by omega) }
    have hsplit2 : ∑ h : Fin 4 ↪ V × Fin t, qTerm h =
        ∑ φ : Fin 2 ↪ V × Fin t,
          ∑ w : Fin 2 ↪ {v : V × Fin t // v ∉ Set.range φ}, qTerm (extend2 φ w) := by
      have hsig_eq : ∀ (ψ₁ ψ₂ : Fin 2 ↪ V × Fin t) (_ : ψ₁ = ψ₂)
          (a : Fin 2 ↪ {v : V × Fin t // v ∉ Set.range ψ₁})
          (b : Fin 2 ↪ {v : V × Fin t // v ∉ Set.range ψ₂}),
          (∀ k : Fin 2, (a k).1 = (b k).1) →
          (⟨ψ₁, a⟩ : Σ ψ : Fin 2 ↪ V × Fin t, Fin 2 ↪ {v : V × Fin t // v ∉ Set.range ψ}) = ⟨ψ₂, b⟩ := by
        rintro ψ₁ _ rfl a b hab
        exact congrArg (Sigma.mk ψ₁) (Function.Embedding.ext fun k => Subtype.ext (hab k))
      let e22 : (Σ φ : Fin 2 ↪ V × Fin t, Fin 2 ↪ {v : V × Fin t // v ∉ Set.range φ}) ≃
          (Fin 4 ↪ V × Fin t) :=
        { toFun := fun ⟨φ, w⟩ => extend2 φ w
          invFun := fun h =>
            let φ : Fin 2 ↪ V × Fin t := (Fin.castLEEmb (by decide : 2 ≤ 4)).trans h
            ⟨φ, { toFun := fun j => ⟨h ⟨j.val + 2, by omega⟩, by
                    rintro ⟨i, hi⟩
                    have := congr_arg Fin.val (h.injective hi)
                    change i.val = j.val + 2 at this; omega⟩
                  inj' := fun j₁ j₂ hj => by
                    have := congr_arg Fin.val (h.injective (congr_arg Subtype.val hj))
                    dsimp only at this; exact Fin.ext (by omega) }⟩
          left_inv := fun ⟨φ, w⟩ => by
            have hφ : (Fin.castLEEmb (by decide : 2 ≤ 4)).trans (extend2 φ w) = φ := by
              apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
            exact hsig_eq _ _ hφ _ _ (fun k => by fin_cases k <;> rfl)
          right_inv := fun h => by
            apply Function.Embedding.ext; intro i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e22 (fun p => qTerm (e22 p)) qTerm (fun _ => rfl), Fintype.sum_sigma]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    rw [hsplit2]
    have hcard_φ : Fintype.card (Fin 2 ↪ V × Fin t) = N * (N - 1) := by
      rw [card_fin_embedding]
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
      ring
    have hfib_lb : ∀ φ : Fin 2 ↪ V × Fin t,
        -((N - 2 : ℕ) : ℤ) * Mdiag ≤
          ∑ w : Fin 2 ↪ {v : V × Fin t // v ∉ Set.range φ}, qTerm (extend2 φ w) := by
      intro φ
      let S := {v : V × Fin t // v ∉ Set.range φ}
      have hScard : Fintype.card S = N - 2 := by
        have hsub : Finset.univ.filter (fun v : V × Fin t => v ∈ Set.range φ) = Finset.univ.image φ := by
          ext v; simp [Set.mem_range]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype, hsub,
          Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
      let idxOf : S → Fin 25 := fun x =>
        ⟨5 * mixSt G₁ G₂ (φ 0) x.1 + mixSt G₁ G₂ (φ 1) x.1, by
          have := mixSt_lt_five G₁ G₂ (φ 0) x.1; have := mixSt_lt_five G₁ G₂ (φ 1) x.1; omega⟩
      -- Generic block SOS helper for any `25 × 25` Gram matrix `Q = Rᵀ R`!
      have hblock_sos : ∀ {rt : ℕ} {rCols : List (List ℕ)} {qFn : ℕ → ℕ → ℕ → ℕ → ℕ},
          (∀ i j : Fin 25,
            (qFn (i.val / 5) (i.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ) =
              ∑ k : Fin rt,
                (((rCols.getD i.val []).getD k.val 0 : ℤ) - (B : ℤ)) *
                (((rCols.getD j.val []).getD k.val 0 : ℤ) - (B : ℤ))) →
          (∀ i : Fin 25, (qFn (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤ Mdiag) →
          -((N - 2 : ℕ) : ℤ) * Mdiag ≤
            ∑ w : Fin 2 ↪ S,
              ((qFn (mixSt G₁ G₂ (φ 0) (w 0).1) (mixSt G₁ G₂ (φ 1) (w 0).1)
                    (mixSt G₁ G₂ (φ 0) (w 1).1) (mixSt G₁ G₂ (φ 1) (w 1).1) : ℤ) - (QB : ℤ)) := by
        intro rt rCols qFn hgram hdiag_le
        let Qf : S → S → ℤ := fun x y =>
          (qFn (mixSt G₁ G₂ (φ 0) x.1) (mixSt G₁ G₂ (φ 1) x.1)
               (mixSt G₁ G₂ (φ 0) y.1) (mixSt G₁ G₂ (φ 1) y.1) : ℤ) - (QB : ℤ)
        have hQf_eq : ∀ x y : S, Qf x y =
            ∑ k : Fin rt,
              (((rCols.getD (idxOf x).val []).getD k.val 0 : ℤ) - (B : ℤ)) *
              (((rCols.getD (idxOf y).val []).getD k.val 0 : ℤ) - (B : ℤ)) := by
          intro x y
          have h1 := mixSt_lt_five G₁ G₂ (φ 0) x.1; have h2 := mixSt_lt_five G₁ G₂ (φ 1) x.1
          have h3 := mixSt_lt_five G₁ G₂ (φ 0) y.1; have h4 := mixSt_lt_five G₁ G₂ (φ 1) y.1
          have hx : (idxOf x).val / 5 = mixSt G₁ G₂ (φ 0) x.1 ∧ (idxOf x).val % 5 = mixSt G₁ G₂ (φ 1) x.1 :=
            ⟨by dsimp [idxOf]; omega, by dsimp [idxOf]; omega⟩
          have hy : (idxOf y).val / 5 = mixSt G₁ G₂ (φ 0) y.1 ∧ (idxOf y).val % 5 = mixSt G₁ G₂ (φ 1) y.1 :=
            ⟨by dsimp [idxOf]; omega, by dsimp [idxOf]; omega⟩
          simpa [Qf, hx.1, hx.2, hy.1, hy.2] using hgram (idxOf x) (idxOf y)
        have htot_nn : 0 ≤ ∑ x : S, ∑ y : S, Qf x y := by
          have hexp : ∑ x : S, ∑ y : S, Qf x y =
              ∑ k : Fin rt, (∑ x : S, (((rCols.getD (idxOf x).val []).getD k.val 0 : ℤ) - (B : ℤ))) ^ 2 := by
            simp_rw [hQf_eq]
            trans ∑ k : Fin rt, ∑ x : S, ∑ y : S,
                (((rCols.getD (idxOf x).val []).getD k.val 0 : ℤ) - (B : ℤ)) *
                (((rCols.getD (idxOf y).val []).getD k.val 0 : ℤ) - (B : ℤ))
            · trans ∑ x : S, ∑ k : Fin rt, ∑ y : S,
                  (((rCols.getD (idxOf x).val []).getD k.val 0 : ℤ) - (B : ℤ)) *
                  (((rCols.getD (idxOf y).val []).getD k.val 0 : ℤ) - (B : ℤ))
              · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          rw [hexp]
          exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsplit_xy : ∑ x : S, ∑ y : S, Qf x y =
            (∑ x : S, Qf x x) + ∑ w : Fin 2 ↪ S, Qf (w 0) (w 1) := by
          have hpair : ∑ x : S, ∑ y : S, Qf x y = ∑ p : S × S, Qf p.1 p.2 :=
            (Fintype.sum_prod_type (fun p : S × S => Qf p.1 p.2)).symm
          rw [hpair]
          have hpart : (Finset.univ : Finset (S × S)) =
              (Finset.univ.filter fun p : S × S => p.1 = p.2) ∪
              (Finset.univ.filter fun p : S × S => p.1 ≠ p.2) := by
            ext p; simp [em]
          have hdisj : Disjoint (Finset.univ.filter fun p : S × S => p.1 = p.2)
              (Finset.univ.filter fun p : S × S => p.1 ≠ p.2) := by
            rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
          rw [hpart, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
              (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
              (fun x _ => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
              (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
          · refine Finset.sum_bij (fun p hp =>
                { toFun := fun i => if i.val = 0 then p.1 else p.2
                  inj' := fun i j hij => by
                    have hne := (Finset.mem_filter.mp hp).2
                    fin_cases i <;> fin_cases j <;> dsimp only at hij <;>
                      first | rfl | exact (hne hij).elim | exact (hne hij.symm).elim })
              (fun _ _ => Finset.mem_univ _)
              (fun p₁ _ p₂ _ h => Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1))
              (fun w _ => ⟨(w 0, w 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.injective.ne (by decide)⟩,
                Function.Embedding.ext fun i => by fin_cases i <;> rfl⟩)
              (fun _ _ => rfl)
        have hdiag_sum : ∑ x : S, Qf x x ≤ ((N - 2 : ℕ) : ℤ) * Mdiag := by
          calc ∑ x : S, Qf x x ≤ ∑ _x : S, Mdiag := Finset.sum_le_sum fun x _ => by
                have h1 := mixSt_lt_five G₁ G₂ (φ 0) x.1; have h2 := mixSt_lt_five G₁ G₂ (φ 1) x.1
                have hx : (idxOf x).val / 5 = mixSt G₁ G₂ (φ 0) x.1 ∧ (idxOf x).val % 5 = mixSt G₁ G₂ (φ 1) x.1 :=
                  ⟨by dsimp [idxOf]; omega, by dsimp [idxOf]; omega⟩
                simpa [Qf, hx.1, hx.2] using hdiag_le (idxOf x)
            _ = ((N - 2 : ℕ) : ℤ) * Mdiag := by rw [Finset.sum_const, Finset.card_univ, hScard, nsmul_eq_mul]
        linarith only [htot_nn, hsplit_xy, hdiag_sum]
      have hd0 : ∀ i : Fin 25, (q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤ Mdiag := fun i => by
        have h1 : (q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤
            |((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
            |((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
            |((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| := by
          have := le_abs_self ((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))
          linarith [abs_nonneg ((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ)),
            abs_nonneg ((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))]
        have h2 := Finset.single_le_sum (f := fun j : Fin 25 =>
            |((q0 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))| +
            |((q1 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))| +
            |((q2 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))|)
          (fun _ _ => by positivity) (Finset.mem_univ i)
        rw [hMdiag_def]; linarith [show (0 : ℤ) ≤ (25 : ℤ) * ((q0 0 0 0 0 : ℤ) + 1) by positivity]
      have hd1 : ∀ i : Fin 25, (q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤ Mdiag := fun i => by
        have h1 : (q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤
            |((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
            |((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
            |((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| := by
          have := le_abs_self ((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))
          linarith [abs_nonneg ((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ)),
            abs_nonneg ((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))]
        have h2 := Finset.single_le_sum (f := fun j : Fin 25 =>
            |((q0 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))| +
            |((q1 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))| +
            |((q2 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))|)
          (fun _ _ => by positivity) (Finset.mem_univ i)
        rw [hMdiag_def]; linarith [show (0 : ℤ) ≤ (25 : ℤ) * ((q0 0 0 0 0 : ℤ) + 1) by positivity]
      have hd2 : ∀ i : Fin 25, (q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤ Mdiag := fun i => by
        have h1 : (q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ) ≤
            |((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
            |((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| +
            |((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))| := by
          have := le_abs_self ((q2 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))
          linarith [abs_nonneg ((q0 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ)),
            abs_nonneg ((q1 (i.val / 5) (i.val % 5) (i.val / 5) (i.val % 5) : ℤ) - (QB : ℤ))]
        have h2 := Finset.single_le_sum (f := fun j : Fin 25 =>
            |((q0 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))| +
            |((q1 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))| +
            |((q2 (j.val / 5) (j.val % 5) (j.val / 5) (j.val % 5) : ℤ) - (QB : ℤ))|)
          (fun _ _ => by positivity) (Finset.mem_univ i)
        rw [hMdiag_def]; linarith [show (0 : ℤ) ≤ (25 : ℤ) * ((q0 0 0 0 0 : ℤ) + 1) by positivity]
      have hst_lt := mixSt_lt_five G₁ G₂ (φ 0) (φ 1)
      have hext0 : ∀ w : Fin 2 ↪ S, extend2 φ w 0 = φ 0 := fun _ => rfl
      have hext1 : ∀ w : Fin 2 ↪ S, extend2 φ w 1 = φ 1 := fun _ => rfl
      have hext2 : ∀ w : Fin 2 ↪ S, extend2 φ w 2 = (w 0).1 := fun _ => rfl
      have hext3 : ∀ w : Fin 2 ↪ S, extend2 φ w 3 = (w 1).1 := fun _ => rfl
      interval_cases hφ : mixSt G₁ G₂ (φ 0) (φ 1)
      · have heq : ∑ w : Fin 2 ↪ S, qTerm (extend2 φ w) =
            ∑ w : Fin 2 ↪ S, ((q0 (mixSt G₁ G₂ (φ 0) (w 0).1) (mixSt G₁ G₂ (φ 1) (w 0).1)
              (mixSt G₁ G₂ (φ 0) (w 1).1) (mixSt G₁ G₂ (φ 1) (w 1).1) : ℤ) - (QB : ℤ)) :=
          Finset.sum_congr rfl fun w _ => by simp only [qTerm, mixQTerm, hext0, hext1, hext2, hext3, hφ]
        rw [heq]; exact hblock_sos hQ0.1 hd0
      · have heq : ∑ w : Fin 2 ↪ S, qTerm (extend2 φ w) =
            ∑ w : Fin 2 ↪ S, ((q1 (mixSt G₁ G₂ (φ 0) (w 0).1) (mixSt G₁ G₂ (φ 1) (w 0).1)
              (mixSt G₁ G₂ (φ 0) (w 1).1) (mixSt G₁ G₂ (φ 1) (w 1).1) : ℤ) - (QB : ℤ)) :=
          Finset.sum_congr rfl fun w _ => by simp only [qTerm, mixQTerm, hext0, hext1, hext2, hext3, hφ]
        rw [heq]; exact hblock_sos hQ1.1 hd1
      · have heq : ∑ w : Fin 2 ↪ S, qTerm (extend2 φ w) = 0 :=
          Finset.sum_eq_zero fun w _ => by simp only [qTerm, mixQTerm, hext0, hext1, hφ]
        rw [heq]; nlinarith [hMdiag_nn]
      · have heq : ∑ w : Fin 2 ↪ S, qTerm (extend2 φ w) =
            ∑ w : Fin 2 ↪ S, ((q2 (mixSt G₁ G₂ (φ 0) (w 0).1) (mixSt G₁ G₂ (φ 1) (w 0).1)
              (mixSt G₁ G₂ (φ 0) (w 1).1) (mixSt G₁ G₂ (φ 1) (w 1).1) : ℤ) - (QB : ℤ)) :=
          Finset.sum_congr rfl fun w _ => by simp only [qTerm, mixQTerm, hext0, hext1, hext2, hext3, hφ]
        rw [heq]; exact hblock_sos hQ2.1 hd2
      · have heq : ∑ w : Fin 2 ↪ S, qTerm (extend2 φ w) = 0 :=
          Finset.sum_eq_zero fun w _ => by simp only [qTerm, mixQTerm, hext0, hext1, hφ]
        rw [heq]; nlinarith [hMdiag_nn]
    calc -((N * (N - 1) * (N - 2) : ℕ) : ℤ) * Mdiag
        = ∑ _φ : Fin 2 ↪ V × Fin t, -((N - 2 : ℕ) : ℤ) * Mdiag := by
            rw [Finset.sum_const, Finset.card_univ, hcard_φ, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ φ : Fin 2 ↪ V × Fin t, ∑ w : Fin 2 ↪ {v : V × Fin t // v ∉ Set.range φ}, qTerm (extend2 φ w) :=
            Finset.sum_le_sum fun φ _ => hfib_lb φ
  -- STEP 2: Degree-multiplier sum is `≥ 0` for `t ≥ 2000`!
  have hD_lb : 0 ≤ ∑ h : Fin 4 ↪ V × Fin t, dTerm h := by
    let extend3' : (ψ : Fin 3 ↪ V × Fin t) → {v : V × Fin t // v ∉ Set.range ψ} → (Fin 4 ↪ V × Fin t) :=
      fun ψ x =>
        { toFun := fun i => match i.val with | 0 => ψ 0 | 1 => x.1 | 2 => ψ 1 | _ => ψ 2
          inj' := fun i j hij => by
            fin_cases i <;> fin_cases j <;> dsimp at hij
            · rfl
            · exact (x.2 ⟨0, hij⟩).elim
            · have := ψ.injective hij; simp at this
            · have := ψ.injective hij; simp at this
            · exact (x.2 ⟨0, hij.symm⟩).elim
            · rfl
            · exact (x.2 ⟨1, hij.symm⟩).elim
            · exact (x.2 ⟨2, hij.symm⟩).elim
            · have := ψ.injective hij; simp at this
            · exact (x.2 ⟨1, hij⟩).elim
            · rfl
            · have := ψ.injective hij; simp at this
            · have := ψ.injective hij; simp at this
            · exact (x.2 ⟨2, hij⟩).elim
            · have := ψ.injective hij; simp at this
            · rfl }
    have hsplit3 : ∑ h : Fin 4 ↪ V × Fin t, dTerm h =
        ∑ ψ : Fin 3 ↪ V × Fin t,
          ∑ x : {v : V × Fin t // v ∉ Set.range ψ}, dTerm (extend3' ψ x) := by
      have hsig_eq : ∀ (ψ₁ ψ₂ : Fin 3 ↪ V × Fin t) (_ : ψ₁ = ψ₂)
          (a : {v : V × Fin t // v ∉ Set.range ψ₁}) (b : {v : V × Fin t // v ∉ Set.range ψ₂}),
          a.1 = b.1 → (⟨ψ₁, a⟩ : Σ ψ : Fin 3 ↪ V × Fin t, {v : V × Fin t // v ∉ Set.range ψ}) = ⟨ψ₂, b⟩ := by
        rintro ψ₁ _ rfl a b hab; exact congrArg (Sigma.mk ψ₁) (Subtype.ext hab)
      let proj3 : (Fin 4 ↪ V × Fin t) → (Fin 3 ↪ V × Fin t) := fun h =>
        ⟨fun i => match i.val with | 0 => h 0 | 1 => h 2 | _ => h 3, fun i j hij => by
          fin_cases i <;> fin_cases j <;> dsimp at hij <;>
          first | rfl | (have := h.injective hij; simp at this)⟩
      let e31 : (Σ ψ : Fin 3 ↪ V × Fin t, {v : V × Fin t // v ∉ Set.range ψ}) ≃ (Fin 4 ↪ V × Fin t) :=
        { toFun := fun ⟨ψ, x⟩ => extend3' ψ x
          invFun := fun h =>
            ⟨proj3 h, ⟨h 1, by
              rintro ⟨i, hi⟩
              fin_cases i
              · have := h.injective (show h 0 = h 1 from hi); simp at this
              · have := h.injective (show h 2 = h 1 from hi); simp at this
              · have := h.injective (show h 3 = h 1 from hi); simp at this⟩⟩
          left_inv := fun ⟨ψ, x⟩ => by
            have hψ : proj3 (extend3' ψ x) = ψ := by
              apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
            exact hsig_eq _ _ hψ _ _ rfl
          right_inv := fun h => by
            apply Function.Embedding.ext; intro i; fin_cases i <;> rfl }
      rw [← Fintype.sum_equiv e31 (fun p => dTerm (e31 p)) dTerm (fun _ => rfl), Fintype.sum_sigma]
      exact Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    rw [hsplit3]
    refine Finset.sum_nonneg fun ψ _ => ?_
    let l1 : ℤ := (lam1 (mixSt G₁ G₂ (ψ 0) (ψ 1)) (mixSt G₁ G₂ (ψ 0) (ψ 2)) (mixSt G₁ G₂ (ψ 1) (ψ 2)) : ℤ)
    let l2 : ℤ := (lam2 (mixSt G₁ G₂ (ψ 0) (ψ 1)) (mixSt G₁ G₂ (ψ 0) (ψ 2)) (mixSt G₁ G₂ (ψ 1) (ψ 2)) : ℤ)
    let rem : Finset (V × Fin t) := Finset.univ.filter fun v => v ∉ Set.range ψ
    let g1 : Finset (V × Fin t) := rem.filter fun v => G₁.adj (ψ 0) v
    let g2 : Finset (V × Fin t) := rem.filter fun v => G₂.adj (ψ 0) v
    have hrem_card : rem.card = N - 3 := by
      have hsub : Finset.univ.filter (fun v : V × Fin t => v ∈ Set.range ψ) = Finset.univ.image ψ := by
        ext v; simp [Set.mem_range]
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (V × Fin t))) (p := fun v => v ∈ Set.range ψ)
      rw [hsub, Finset.card_image_of_injective _ ψ.injective, Finset.card_univ, Fintype.card_fin] at hpart
      change 3 + rem.card = N at hpart; omega
    have hgood_bound : ∀ (R : Digraph V) (r : ℕ), (∀ v, r ≤ DATG.Targets.CH.outDeg R v) →
        t * r - 2 ≤ (rem.filter fun v => (lexBlowup R t).adj (ψ 0) v).card := by
      intro R r hdegR
      have hdegG : t * r ≤ DATG.Targets.CH.outDeg (lexBlowup R t) (ψ 0) := by
        rw [lexBlowup_outDeg]; exact Nat.mul_le_mul_left t (hdegR (ψ 0).1)
      have hsub : DATG.Targets.CH.outN (lexBlowup R t) (ψ 0) ⊆
          (rem.filter fun v => (lexBlowup R t).adj (ψ 0) v) ∪ {ψ 1, ψ 2} := by
        intro v hv
        by_cases hmem : v ∈ Set.range ψ
        · rcases hmem with ⟨i, rfl⟩
          fin_cases i
          · exact ((lexBlowup R t).loopless _ (DATG.Targets.CH.mem_outN.mp hv)).elim
          · exact Finset.mem_union_right _ (by simp)
          · exact Finset.mem_union_right _ (by simp)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hmem⟩, DATG.Targets.CH.mem_outN.mp hv⟩)
      have hle : DATG.Targets.CH.outDeg (lexBlowup R t) (ψ 0) ≤
          (rem.filter fun v => (lexBlowup R t).adj (ψ 0) v).card + 2 := by
        calc (DATG.Targets.CH.outN (lexBlowup R t) (ψ 0)).card
            ≤ ((rem.filter fun v => (lexBlowup R t).adj (ψ 0) v) ∪ {ψ 1, ψ 2}).card := Finset.card_le_card hsub
          _ ≤ (rem.filter fun v => (lexBlowup R t).adj (ψ 0) v).card + ({ψ 1, ψ 2} : Finset (V × Fin t)).card :=
                Finset.card_union_le _ _
          _ ≤ _ := by have := Finset.card_le_two (a := ψ 1) (b := ψ 2); omega
      omega
    have hg1_ge : t * r₁ - 2 ≤ g1.card := hgood_bound R₁ r₁ hdeg1
    have hg2_ge : t * r₂ - 2 ≤ g2.card := hgood_bound R₂ r₂ hdeg2
    have hinner : ∑ x : {v : V × Fin t // v ∉ Set.range ψ}, dTerm (extend3' ψ x) =
        l1 * (1000 * (g1.card : ℤ) - (b1n : ℤ) * (rem.card : ℤ)) +
        l2 * (1000 * (g2.card : ℤ) - (b2n : ℤ) * (rem.card : ℤ)) := by
      let g : V × Fin t → ℤ := fun v =>
        l1 * ((if G₁.adj (ψ 0) v then (1000 : ℤ) else 0) - (b1n : ℤ)) +
        l2 * ((if G₂.adj (ψ 0) v then (1000 : ℤ) else 0) - (b2n : ℤ))
      have he0 : ∀ x, extend3' ψ x 0 = ψ 0 := fun _ => rfl
      have he1 : ∀ x, extend3' ψ x 1 = x.1 := fun _ => rfl
      have he2 : ∀ x, extend3' ψ x 2 = ψ 1 := fun _ => rfl
      have he3 : ∀ x, extend3' ψ x 3 = ψ 2 := fun _ => rfl
      have hpt : ∀ x : {v : V × Fin t // v ∉ Set.range ψ}, dTerm (extend3' ψ x) = g x.1 := by
        intro x
        dsimp only [dTerm, mixDTerm, g, l1, l2]
        rw [he0, he1, he2, he3]
        have h1 := mixSt_eq_one_iff G₁ G₂ (ψ 0) x.1
        have h2 := mixSt_eq_one_or_three_iff hvG (ψ 0) x.1
        have hlt := mixSt_lt_five G₁ G₂ (ψ 0) x.1
        interval_cases hm : mixSt G₁ G₂ (ψ 0) x.1
        · have h1f : ¬ G₁.adj (ψ 0) x.1 := by rw [← h1]; decide
          have h2f : ¬ G₂.adj (ψ 0) x.1 := by rw [← h2]; decide
          simp [h1f, h2f]; ring
        · have h1t : G₁.adj (ψ 0) x.1 := h1.mp rfl
          have h2t : G₂.adj (ψ 0) x.1 := h2.mp (Or.inl rfl)
          simp [h1t, h2t]; ring
        · have h1f : ¬ G₁.adj (ψ 0) x.1 := by rw [← h1]; decide
          have h2f : ¬ G₂.adj (ψ 0) x.1 := by rw [← h2]; decide
          simp [h1f, h2f]; ring
        · have h1f : ¬ G₁.adj (ψ 0) x.1 := by rw [← h1]; decide
          have h2t : G₂.adj (ψ 0) x.1 := h2.mp (Or.inr rfl)
          simp [h1f, h2t]; ring
        · have h1f : ¬ G₁.adj (ψ 0) x.1 := by rw [← h1]; decide
          have h2f : ¬ G₂.adj (ψ 0) x.1 := by rw [← h2]; decide
          simp [h1f, h2f]; ring
      rw [Finset.sum_congr rfl (fun x _ => hpt x),
        ← Finset.sum_subtype rem (p := fun v => v ∉ Set.range ψ) (fun v => by simp [rem]) g]
      dsimp only [g]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1
      · congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]; ring
      · congr 1; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul]; ring
    rw [hinner]
    have hc1 : 0 ≤ 1000 * (g1.card : ℤ) - (b1n : ℤ) * (rem.card : ℤ) := by
      have htr : (t : ℤ) * (r₁ : ℤ) - 2 ≤ (g1.card : ℤ) := by omega
      have hrm : (rem.card : ℤ) = (t : ℤ) * (n : ℤ) - 3 := by omega
      have hgap : (1 : ℤ) ≤ 1000 * (r₁ : ℤ) - (b1n : ℤ) * (n : ℤ) := by omega
      have htZ : (2000 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_ge2000
      have hb1 : (0 : ℤ) ≤ (b1n : ℤ) := Nat.cast_nonneg _
      nlinarith only [htr, hrm, hgap, htZ, hb1]
    have hc2 : 0 ≤ 1000 * (g2.card : ℤ) - (b2n : ℤ) * (rem.card : ℤ) := by
      have htr : (t : ℤ) * (r₂ : ℤ) - 2 ≤ (g2.card : ℤ) := by omega
      have hrm : (rem.card : ℤ) = (t : ℤ) * (n : ℤ) - 3 := by omega
      have hgap : (1 : ℤ) ≤ 1000 * (r₂ : ℤ) - (b2n : ℤ) * (n : ℤ) := by omega
      have htZ : (2000 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_ge2000
      have hb2 : (0 : ℤ) ≤ (b2n : ℤ) := Nat.cast_nonneg _
      nlinarith only [htr, hrm, hgap, htZ, hb2]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hc1) (mul_nonneg (Nat.cast_nonneg _) hc2)
  -- STEP 3: Pointwise certificate upper bound on EVERY `h : Fin 4 ↪ V × Fin t`!
  have hpt_ub : ∀ h : Fin 4 ↪ V × Fin t,
      ∑ f : Fin 4 ↪ Fin 4, (2000 * qTerm (f.trans h) + dTerm (f.trans h)) ≤ -2 * (req : ℤ) :=
    fun h => mixed_flagSOS_pt_ub hQ0.2 hQ1.2 hQ2.2 hl1_sym hl2_sym hcert hvG h
  -- STEP 4: Sum `hpt_ub` over all `h : Fin 4 ↪ V × Fin t` and contradict `t ≥ 24000 * Mdiag.toNat + 5`!
  let T : ℤ := ∑ h : Fin 4 ↪ V × Fin t, (2000 * qTerm h + dTerm h)
  have hT_lb : -2000 * ((N * (N - 1) * (N - 2) : ℕ) : ℤ) * Mdiag ≤ T := by
    have hsplitT : T = 2000 * (∑ h : Fin 4 ↪ V × Fin t, qTerm h) + ∑ h : Fin 4 ↪ V × Fin t, dTerm h := by
      dsimp only [T]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hsplitT, hQ_lb, hD_lb]
  have h24T_eq : 24 * T = ∑ h : Fin 4 ↪ V × Fin t,
      ∑ f : Fin 4 ↪ Fin 4, (2000 * qTerm (f.trans h) + dTerm (f.trans h)) := by
    rw [Finset.sum_comm]
    have hinner_eq : ∀ f : Fin 4 ↪ Fin 4,
        ∑ h : Fin 4 ↪ V × Fin t, (2000 * qTerm (f.trans h) + dTerm (f.trans h)) = T := by
      intro f
      let feq : Equiv.Perm (Fin 4) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
      exact Fintype.sum_equiv
        { toFun := fun h => feq.toEmbedding.trans h
          invFun := fun h => feq.symm.toEmbedding.trans h
          left_inv := fun h => by apply Function.Embedding.ext; intro i; simp [feq]
          right_inv := fun h => by apply Function.Embedding.ext; intro i; simp [feq] }
        _ _ (fun h => by
          have heq : f.trans h = feq.toEmbedding.trans h := Function.Embedding.ext fun _ => rfl
          rw [heq]; rfl)
    simp_rw [hinner_eq, Finset.sum_const, Finset.card_univ, card_fin_embedding, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have h24T_ub : 24 * T ≤ ((N.descFactorial 4 : ℕ) : ℤ) * (-2 * (req : ℤ)) := by
    rw [h24T_eq]
    calc ∑ h : Fin 4 ↪ V × Fin t, ∑ f : Fin 4 ↪ Fin 4, (2000 * qTerm (f.trans h) + dTerm (f.trans h))
        ≤ ∑ _h : Fin 4 ↪ V × Fin t, (-2 * (req : ℤ)) := Finset.sum_le_sum fun h _ => hpt_ub h
      _ = ((N.descFactorial 4 : ℕ) : ℤ) * (-2 * (req : ℤ)) := by
            rw [Finset.sum_const, Finset.card_univ, card_fin_embedding, nsmul_eq_mul]
  have hdesc4 : N.descFactorial 4 = N * (N - 1) * (N - 2) * (N - 3) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]; ring
  have hcomb_Z : 2 * ((N * (N - 1) * (N - 2) : ℕ) : ℤ) * ((req : ℤ) * ((N - 3 : ℕ) : ℤ)) ≤
      2 * ((N * (N - 1) * (N - 2) : ℕ) : ℤ) * (24000 * Mdiag) := by
    have hdescZ : ((N.descFactorial 4 : ℕ) : ℤ) =
        ((N * (N - 1) * (N - 2) : ℕ) : ℤ) * ((N - 3 : ℕ) : ℤ) := by
      rw [hdesc4, Nat.cast_mul]
    rw [hdescZ] at h24T_ub
    nlinarith only [hT_lb, h24T_ub]
  have hprod_pos : (0 : ℤ) < 2 * ((N * (N - 1) * (N - 2) : ℕ) : ℤ) := by
    have : 0 < N * (N - 1) * (N - 2) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hcancel : (req : ℤ) * ((N - 3 : ℕ) : ℤ) ≤ 24000 * Mdiag :=
    le_of_mul_le_mul_left hcomb_Z hprod_pos
  have hN_ge_t : t ≤ N := by rw [hN_eq]; exact Nat.le_mul_of_pos_right t hn_pos
  have hM_le : Mdiag ≤ (Mdiag.toNat : ℤ) := by omega
  have hreq1 : (1 : ℤ) ≤ (req : ℤ) := by exact_mod_cast hreq
  have hN3_ge : (24000 * (Mdiag.toNat : ℤ) + 2 : ℤ) ≤ ((N - 3 : ℕ) : ℤ) := by omega
  nlinarith only [hcancel, hM_le, hreq1, hN3_ge]

private lemma all5_elim {f : ℕ → Bool} (hf : all5 f = true) (x : ℕ) (hx : x < 5) : f x = true := by
  simp only [all5, Bool.and_eq_true] at hf
  interval_cases x; exact hf.1.1.1.1; exact hf.1.1.1.2; exact hf.1.1.2; exact hf.1.2; exact hf.2

/-- **Paper 4 `CERT_MIX_43` Infeasibility Theorem (Zero Error):**
No finite nonempty valid two-radius pair `(R₁, R₂)` can simultaneously satisfy
`1000 * δ⁺(R₁) > 337 * |V|` and `1000 * δ⁺(R₂) > 364 * |V|`. -/
theorem cert_mix_43_infeasible {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {R₁ R₂ : Digraph V} {r₁ r₂ : ℕ}
    (hvalid : IsValidMixedPair R₁ R₂)
    (hdeg1 : ∀ v : V, r₁ ≤ DATG.Targets.CH.outDeg R₁ v)
    (hdeg2 : ∀ v : V, r₂ ≤ DATG.Targets.CH.outDeg R₂ v)
    (hr1 : 337 * Fintype.card V < 1000 * r₁)
    (hr2 : 364 * Fintype.card V < 1000 * r₂) :
    False :=
  mixed_flagSOS_infeasible (by decide : 0 < 384000)
    mix43GramCheck0_eq mix43GramCheck1_eq mix43GramCheck2_eq
    (fun a b c ha hb hc => Nat.beq_eq.mp (all5_elim (all5_elim (all5_elim mix43Lam1Sym_swap_eq a ha) b hb) c hc))
    (fun a b c ha hb hc => Nat.beq_eq.mp (all5_elim (all5_elim (all5_elim mix43Lam2Sym_swap_eq a ha) b hb) c hc))
    (fun s01 s02 s03 s12 s13 s23 h01 h02 h03 h03lt h12 h13 h23 hv1 hv2 hv3 hv4 hcan =>
      (mixCheckBoth_spec h01 h02 h03 h03lt h12 h13 h23 hv1 hv2 hv3 hv4 hcan).1)
    hvalid hdeg1 hdeg2 hr1 hr2

/-- **Paper 4 `CERT_MIX_128` Infeasibility Theorem (Zero Error):**
No finite nonempty valid two-radius pair `(R₁, R₂)` can simultaneously satisfy
`1000 * δ⁺(R₁) > 301 * |V|` and `1000 * δ⁺(R₂) > 369 * |V|`. -/
theorem cert_mix_128_infeasible {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {R₁ R₂ : Digraph V} {r₁ r₂ : ℕ}
    (hvalid : IsValidMixedPair R₁ R₂)
    (hdeg1 : ∀ v : V, r₁ ≤ DATG.Targets.CH.outDeg R₁ v)
    (hdeg2 : ∀ v : V, r₂ ≤ DATG.Targets.CH.outDeg R₂ v)
    (hr1 : 301 * Fintype.card V < 1000 * r₁)
    (hr2 : 369 * Fintype.card V < 1000 * r₂) :
    False :=
  mixed_flagSOS_infeasible (by decide : 0 < 1536000)
    mix128GramCheck0_eq mix128GramCheck1_eq mix128GramCheck2_eq
    (fun a b c ha hb hc => Nat.beq_eq.mp (all5_elim (all5_elim (all5_elim mix128Lam1Sym_swap_eq a ha) b hb) c hc))
    (fun a b c ha hb hc => Nat.beq_eq.mp (all5_elim (all5_elim (all5_elim mix128Lam2Sym_swap_eq a ha) b hb) c hc))
    (fun s01 s02 s03 s12 s13 s23 h01 h02 h03 h03lt h12 h13 h23 hv1 hv2 hv3 hv4 hcan =>
      (mixCheckBoth_spec h01 h02 h03 h03lt h12 h13 h23 hv1 hv2 hv3 hv4 hcan).2)
    hvalid hdeg1 hdeg2 hr1 hr2

end MixedFlagSOS

/-! ## Section 3: Zero-Gap All-`q` `3 * q * r ≤ 4 * |V|` & High-`q` `25 * q * r ≤ 32 * |V|` (`q ≥ 5800`) -/

section AllQBreakthroughs

open DATG.Core.Coverage
open DATG.Core.GaloisResidual (ReachLe ReachIn reachIn_trans)
open DATG.Targets.CH.BallGrowthAndSpectral
open DATG.Targets.CH.FlagSOSCertData

private def reachPower {V : Type*} (D : Digraph V) (k : ℕ) : Digraph V where
  adj u v := u ≠ v ∧ ReachLe D k u v
  loopless _ h := h.1 rfl

private lemma reachPower_outN {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (v : V) :
    DATG.Targets.CH.outN (reachPower D k) v =
      (DATG.Core.GaloisResidual.reachBall D k {v}).erase v := by
  ext w
  simp [DATG.Targets.CH.mem_outN, reachPower, DATG.Core.GaloisResidual.mem_reachBall,
    Finset.mem_erase, ne_comm]

private lemma reachPower_qFree3 {V : Type*} {D : Digraph V} {q k : ℕ}
    (hk : 3 * k ≤ q) (hQ : DATG.Targets.CH.QFree D q) :
    DATG.Targets.CH.QFree (reachPower D k) 3 := by
  have hQ_gr := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree D q).mp hQ
  refine (DATG.Targets.CH.qFree_iff_galoisResidual_qFree _ 3).mpr fun m hm1 hm3 ⟨v, hcyc⟩ => ?_
  have hlift : ∀ (l : ℕ) (a b : V), ReachIn (reachPower D k) l a b →
      ∃ s : ℕ, l ≤ s ∧ s ≤ l * k ∧ ReachIn D s a b := by
    intro l; induction l with
    | zero => intro a b h; exact ⟨0, le_rfl, by simp, h⟩
    | succ l ih =>
      intro a b ⟨w, haw, hwb⟩
      obtain ⟨s₂, hs2l, hs2u, hw2⟩ := ih w b hwb
      rcases haw.2 with ⟨s₁, hs1k, hw1⟩
      have hs1_pos : 1 ≤ s₁ := Nat.pos_of_ne_zero fun h0 => by subst h0; exact haw.1 hw1
      refine ⟨s₁ + s₂, by omega, by nlinarith only [hs1k, hs2u], reachIn_trans hw1 hw2⟩
  obtain ⟨s, hs1, hs2, hwalk⟩ := hlift m v v hcyc
  exact hQ_gr s (by omega) (by nlinarith only [hs2, hm3, hk]) ⟨v, hwalk⟩

private lemma reachPower_validMixedPair {V : Type*} {D : Digraph V} {q k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (hk12 : k₁ ≤ k₂) (hsum : k₁ + 2 * k₂ ≤ q)
    (hQ : DATG.Targets.CH.QFree D q) :
    IsValidMixedPair (reachPower D k₁) (reachPower D k₂) := by
  have hQ_gr := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree D q).mp hQ
  refine ⟨fun u v ⟨hne, s, hs, hw⟩ => ⟨hne, s, hs.trans hk12, hw⟩,
    fun u v ⟨huv, s₁, hs1, hw1⟩ ⟨_, s₂, hs2, hw2⟩ => ?_,
    fun a b c ⟨hab, s₁, hs1, hw1⟩ ⟨hbc, s₂, hs2, hw2⟩ ⟨hca, s₃, hs3, hw3⟩ => ?_⟩
  · have hs1p : 1 ≤ s₁ := Nat.pos_of_ne_zero fun h0 => by subst h0; exact huv hw1
    exact hQ_gr (s₁ + s₂) (by omega) (by omega) ⟨u, reachIn_trans hw1 hw2⟩
  · have hs1p : 1 ≤ s₁ := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hab hw1
    exact hQ_gr (s₁ + s₂ + s₃) (by omega) (by omega) ⟨a, reachIn_trans (reachIn_trans hw1 hw2) hw3⟩

private lemma card_ge_q_succ_of_qFree_pos_deg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, 1 ≤ DATG.Targets.CH.outDeg D v) :
    q + 1 ≤ Fintype.card V := by
  let v₀ : V := Classical.arbitrary V
  have hchain : ∀ m : ℕ, ∃ f : ℕ → V, ∀ i < m, D.adj (f i) (f (i + 1)) := by
    intro m; induction m with
    | zero => exact ⟨fun _ => v₀, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ m ih =>
      obtain ⟨f, hf⟩ := ih
      have hpos : 0 < (DATG.Targets.CH.outN D (f m)).card := by
        have := hdeg (f m); unfold DATG.Targets.CH.outDeg at this; omega
      obtain ⟨nxt, hnxt⟩ := Finset.card_pos.mp hpos
      refine ⟨fun i => if i = m + 1 then nxt else f i, fun i hi => ?_⟩
      by_cases him : i = m
      · subst him; simp [DATG.Targets.CH.mem_outN.mp hnxt]
      · have h1 : i ≠ m + 1 := by omega
        have h2 : i + 1 ≠ m + 1 := by omega
        dsimp only; rw [ite_eq_right h1, ite_eq_right h2]; exact hf i (by omega)
  obtain ⟨f, hf⟩ := hchain q
  have hwalk : ∀ a b : ℕ, a ≤ b → b ≤ q → DATG.Targets.CH.Walk D (b - a) (f a) (f b) := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => exact DATG.Targets.CH.Walk.nil _
    | succ d ih =>
      have h1' := ih (by omega) (by omega)
      have h2' := DATG.Targets.CH.Walk.cons (hf (a + d) (by omega)) (DATG.Targets.CH.Walk.nil _)
      simpa [Nat.add_assoc] using DATG.Targets.CH.walk_trans h1' h2'
  have hinj : Function.Injective (fun i : Fin (q + 1) => f i.val) := by
    intro i j hij; dsimp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · have hw := hwalk i.val j.val hlt.le (by omega); rw [hij] at hw
      exact hQ (f j.val) (j.val - i.val) (by omega) (by omega) hw
    · have hw := hwalk j.val i.val hgt.le (by omega); rw [hij] at hw
      exact hQ (f j.val) (i.val - j.val) (by omega) (by omega) hw
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_fin] using hcard

private lemma exists_min_outDeg {n : ℕ} (hn : 1 ≤ n) (D : Digraph (Fin n)) :
    ∃ (r : ℕ) (v₀ : Fin n), DATG.Targets.CH.outDeg D v₀ = r ∧
      ∀ v : Fin n, r ≤ DATG.Targets.CH.outDeg D v := by
  let S := Finset.univ.image (fun v : Fin n => DATG.Targets.CH.outDeg D v)
  have hSne : S.Nonempty := ⟨DATG.Targets.CH.outDeg D ⟨0, hn⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨r, hr_mem, hr_le⟩ := S.exists_min_image id hSne
  obtain ⟨v₀, _, hv₀⟩ := Finset.mem_image.mp hr_mem
  exact ⟨r, v₀, hv₀, fun v => hr_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩

private lemma exp_neg_80_183_lt : Real.exp (-(80 / 183 : ℝ)) < (65 / 100 : ℝ) := by
  have hx : |-(80 / 183 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 6) (by decide)
  rw [abs_le] at hb
  have hsum : (∑ m ∈ Finset.range 6, (-(80 / 183 : ℝ)) ^ m / (Nat.factorial m : ℝ)) +
      |-(80 / 183 : ℝ)| ^ 6 * ((6 + 1 : ℕ) / ((Nat.factorial 6 : ℝ) * 6)) < 65 / 100 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith only [hb.2, hsum]

private lemma exp_neg_6492_18125_lt : Real.exp (-(6492 / 18125 : ℝ)) < (69895 / 100000 : ℝ) := by
  have hx : |-(6492 / 18125 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 8) (by decide)
  rw [abs_le] at hb
  have hsum : (∑ m ∈ Finset.range 8, (-(6492 / 18125 : ℝ)) ^ m / (Nat.factorial m : ℝ)) +
      |-(6492 / 18125 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((Nat.factorial 8 : ℝ) * 8)) < 69895 / 100000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith only [hb.2, hsum]

private lemma exp_neg_334_725_lt : Real.exp (-(334 / 725 : ℝ)) < (6309 / 10000 : ℝ) := by
  have hx : |-(334 / 725 : ℝ)| ≤ 1 := by norm_num
  have hb := Real.exp_bound hx (n := 8) (by decide)
  rw [abs_le] at hb
  have hsum : (∑ m ∈ Finset.range 8, (-(334 / 725 : ℝ)) ^ m / (Nat.factorial m : ℝ)) +
      |-(334 / 725 : ℝ)| ^ 8 * ((8 + 1 : ℕ) / ((Nat.factorial 8 : ℝ) * 8)) < 6309 / 10000 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  linarith only [hb.2, hsum]

/-- **Paper 4 / Helium B2 Theorem (Zero-Gap Universal All-`q` `3 * q * r ≤ 4 * |V|`):**
For EVERY `q ≥ 2` and EVERY nonempty finite `QFree q` digraph `D` with `δ⁺(D) ≥ r`:
**`3 * q * r ≤ 4 * Fintype.card V`** — zero gap, zero finite-`n` exception, pure-kernel verified! -/
theorem ch_allQ_three_fourths_universal {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q r : ℕ} (hq : 2 ≤ q)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    3 * q * r ≤ 4 * Fintype.card V := by
  by_cases hq17 : q ≤ 17
  · exact ch_twoball_beats_four_thirds_smallQ hq hq17 hQ hdeg
  have hq18 : 18 ≤ q := by omega
  by_contra hgt; push Not at hgt
  set ρ₀ : ℝ := 4 / (3 * (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ₀_lt1 : ρ₀ < 1 := by
    dsimp only [ρ₀]; rw [div_lt_one (by positivity)]
    have : (18 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq18
    linarith
  have hgt_real : ∀ v : V, ρ₀ * (Fintype.card V : ℝ) < (DATG.Targets.CH.outDeg D v : ℝ) := by
    intro v
    have h1 : (4 : ℝ) * (Fintype.card V : ℝ) < 3 * (q : ℝ) * (r : ℝ) := by exact_mod_cast hgt
    have h2 : (r : ℝ) ≤ (DATG.Targets.CH.outDeg D v : ℝ) := by exact_mod_cast hdeg v
    have h3 : ρ₀ * (Fintype.card V : ℝ) < (r : ℝ) := by
      dsimp only [ρ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith only [h1]
    linarith only [h2, h3]
  obtain ⟨n, hn1, D', _, hQ', hgt', hmin'⟩ := exists_min_counterexample hQ hgt_real
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨r', v₀, hv₀, hdeg'⟩ := exists_min_outDeg hn1 D'
  have hr'_gt : ρ₀ * (n : ℝ) < (r' : ℝ) := by rw [← hv₀]; exact hgt' v₀
  have h4n_lt : 4 * n < 3 * q * r' := by
    have h1 : 4 * (n : ℝ) < 3 * (q : ℝ) * (r' : ℝ) := by
      dsimp only [ρ₀] at hr'_gt
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hr'_gt
      linarith only [hr'_gt]
    exact_mod_cast h1
  have hr'_pos : 1 ≤ r' := by
    have : (0 : ℝ) < (r' : ℝ) := lt_trans (mul_pos hρ₀_pos (by exact_mod_cast hn1)) hr'_gt
    have : 0 < r' := by exact_mod_cast this
    omega
  have hn_ge_q1 : q + 1 ≤ n := by
    have := card_ge_q_succ_of_qFree_pos_deg hQ' (fun v => hr'_pos.trans (hdeg' v))
    simpa [Fintype.card_fin] using this
  have hr'_ge2 : 2 ≤ r' := by
    by_contra hlt; have : r' = 1 := by omega
    subst this; omega
  have hbg := min_counterexample_ball_growth hn1 (by omega : 1 ≤ q) hρ₀_pos hρ₀_lt1 hQ' hgt' hmin'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  set k : ℕ := q / 3
  have hk_ge6 : 6 ≤ k := by omega
  by_cases hq121 : 121 ≤ q
  · -- Tail `q ≥ 121`: `k = q / 3 ≥ 40`, `(121/122) * (1 - exp(-80/183)) > 69/200`, closed by `ch_q3_69_200`!
    have hDk_q3 := reachPower_qFree3 (k := k) (by omega : 3 * k ≤ q) hQ'
    obtain ⟨rk, vk, hvk, hdeg_k⟩ := exists_min_outDeg hn1 (reachPower D' k)
    have hch3 : 200 * rk ≤ 69 * n := by
      simpa [Fintype.card_fin] using ch_q3_69_200 hDk_q3 hdeg_k
    have hrk_gt : ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k) < (rk : ℝ) := by
      rw [← hvk]; unfold DATG.Targets.CH.outDeg; rw [reachPower_outN]
      exact hbg vk k (by omega) (by omega)
    have hpow_le : (1 - ρ₀) ^ k ≤ Real.exp (-(80 / 183 : ℝ)) := by
      have h1 : 1 - ρ₀ ≤ Real.exp (-ρ₀) := by linarith [Real.add_one_le_exp (-ρ₀)]
      have h2 : (1 - ρ₀) ^ k ≤ Real.exp (-(k : ℝ) * ρ₀) := by
        calc (1 - ρ₀) ^ k ≤ (Real.exp (-ρ₀)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
          _ = Real.exp ((k : ℝ) * -ρ₀) := (Real.exp_nat_mul (-ρ₀) k).symm
          _ = Real.exp (-(k : ℝ) * ρ₀) := by congr 1; ring
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have h61k : (20 : ℝ) * (q : ℝ) ≤ 61 * (k : ℝ) := by exact_mod_cast (show 20 * q ≤ 61 * k by omega)
      dsimp only [ρ₀]
      have hle : (80 / 183 : ℝ) ≤ (k : ℝ) * (4 / (3 * (q : ℝ))) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [h61k]
      linarith only [hle]
    have hexp := exp_neg_80_183_lt
    have hn_ge122 : (122 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 122 ≤ n by omega)
    have hch3R : (200 : ℝ) * (rk : ℝ) ≤ 69 * (n : ℝ) := by exact_mod_cast hch3
    have hstep : (69 / 200 : ℝ) * (n : ℝ) < ((n : ℝ) - 1) * (1 - (65 / 100 : ℝ)) := by nlinarith only [hn_ge122]
    have hmono : ((n : ℝ) - 1) * (1 - (65 / 100 : ℝ)) < ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k) :=
      mul_lt_mul_of_pos_left (by linarith only [hpow_le, hexp]) (by linarith only [hn_ge122])
    linarith only [hstep, hmono, hrk_gt, hch3R]
  · -- Finite `18 ≤ q ≤ 120`: first prove `minN43 q ≤ n`, then unpack `allQ18To120CertCheck_eq`!
    have hq120 : q ≤ 120 := by omega
    have hn_ge_minN : minN43 q ≤ n := by
      by_cases hsp : q ∈ ([19, 20, 22, 23, 26, 44] : List ℕ)
      · by_contra hlt_minN; push Not at hlt_minN
        have hchk := List.all_eq_true.mp special6TwoballCheck_eq q hsp
        have hchkn := List.all_eq_true.mp hchk n (List.mem_range.mpr hlt_minN)
        simp only [Bool.or_eq_true, Nat.ble_eq] at hchkn
        have hnot1 : ¬ n ≤ q := by omega
        set r₀ : ℕ := (4 * n) / (3 * q) + 1
        have hr0_le_r' : r₀ ≤ r' := by
          dsimp only [r₀]
          have : 3 * q * ((4 * n) / (3 * q)) ≤ 4 * n := Nat.mul_div_le (4 * n) (3 * q)
          have hlt : 3 * q * ((4 * n) / (3 * q)) < 3 * q * r' := lt_of_le_of_lt this h4n_lt
          have hlt' : (4 * n) / (3 * q) < r' := Nat.lt_of_mul_lt_mul_left hlt
          omega
        have hr'_lt_n : r' < n := by
          have hsub : DATG.Targets.CH.outN D' v₀ ⊆ Finset.univ.erase v₀ := fun u hu =>
            Finset.mem_erase.mpr ⟨fun heq => by subst heq; exact D'.loopless _ (DATG.Targets.CH.mem_outN.mp hu),
              Finset.mem_univ u⟩
          have hle : DATG.Targets.CH.outDeg D' v₀ ≤ n - 1 := by
            calc (DATG.Targets.CH.outN D' v₀).card ≤ (Finset.univ.erase v₀).card := Finset.card_le_card hsub
              _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
          omega
        have hnot2 : ¬ n ≤ r₀ := by omega
        have hineq_nat : (n - r₀) ^ (q / 2) * n ^ ((q + 1) / 2 - q / 2) + (n - r₀) ^ ((q + 1) / 2) + 1 ≤
            n ^ ((q + 1) / 2) := by
          rcases hchkn with h1 | h2 | h3
          · exact (hnot1 h1).elim
          · exact (hnot2 h2).elim
          · exact h3
        have h2b := ch_allQ_twoball_disjoint_bound (by omega : 2 ≤ q) hQ' hdeg'
        rw [Fintype.card_fin] at h2b
        have h1m_le : 1 - (r' : ℝ) / (n : ℝ) ≤ ((n - r₀ : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub (by omega : r₀ ≤ n), sub_div, div_self hn_pos.ne']
          have : (r₀ : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr0_le_r'
          exact sub_le_sub_left (div_le_div_of_nonneg_right this hn_pos.le) 1
        have hbase_nn : 0 ≤ 1 - (r' : ℝ) / (n : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hr'_lt_n.le
        have hp1 := pow_le_pow_left₀ hbase_nn h1m_le (q / 2)
        have hp2 := pow_le_pow_left₀ hbase_nn h1m_le ((q + 1) / 2)
        have hsum_ge1 : (1 : ℝ) ≤ (((n - r₀ : ℕ) : ℝ) / (n : ℝ)) ^ (q / 2) +
            (((n - r₀ : ℕ) : ℝ) / (n : ℝ)) ^ ((q + 1) / 2) := by linarith only [h2b, hp1, hp2]
        have hnl_pos : (0 : ℝ) < (n : ℝ) ^ ((q + 1) / 2) := pow_pos hn_pos _
        have hmul := mul_le_mul_of_nonneg_right hsum_ge1 hnl_pos.le
        have hlhs_eq : ((((n - r₀ : ℕ) : ℝ) / (n : ℝ)) ^ (q / 2) +
            (((n - r₀ : ℕ) : ℝ) / (n : ℝ)) ^ ((q + 1) / 2)) * (n : ℝ) ^ ((q + 1) / 2) =
            ((n - r₀ : ℕ) : ℝ) ^ (q / 2) * (n : ℝ) ^ ((q + 1) / 2 - q / 2) +
            ((n - r₀ : ℕ) : ℝ) ^ ((q + 1) / 2) := by
          rw [add_mul, div_pow, div_pow]
          have hn_split : (n : ℝ) ^ ((q + 1) / 2) = (n : ℝ) ^ (q / 2) * (n : ℝ) ^ ((q + 1) / 2 - q / 2) := by
            rw [← pow_add, show q / 2 + ((q + 1) / 2 - q / 2) = (q + 1) / 2 by omega]
          have hc1 : ((n - r₀ : ℕ) : ℝ) ^ (q / 2) / (n : ℝ) ^ (q / 2) * (n : ℝ) ^ ((q + 1) / 2) =
              ((n - r₀ : ℕ) : ℝ) ^ (q / 2) * (n : ℝ) ^ ((q + 1) / 2 - q / 2) := by
            rw [hn_split]; field_simp [pow_ne_zero _ hn_pos.ne']
          have hc2 : ((n - r₀ : ℕ) : ℝ) ^ ((q + 1) / 2) / (n : ℝ) ^ ((q + 1) / 2) * (n : ℝ) ^ ((q + 1) / 2) =
              ((n - r₀ : ℕ) : ℝ) ^ ((q + 1) / 2) := by
            field_simp [pow_ne_zero _ hn_pos.ne']
          rw [hc1, hc2]
        have hcast : ((n - r₀ : ℕ) : ℝ) ^ (q / 2) * (n : ℝ) ^ ((q + 1) / 2 - q / 2) +
            ((n - r₀ : ℕ) : ℝ) ^ ((q + 1) / 2) + 1 ≤ (n : ℝ) ^ ((q + 1) / 2) := by
          exact_mod_cast hineq_nat
        linarith only [hmul, hlhs_eq, hcast]
      · have hdef : minN43 q = (20000 * q + 13862) / 13863 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hsp
          rcases hsp with ⟨h19, h20, h22, h23, h26, h44⟩
          unfold minN43; split <;> first | rfl | omega
        have h2b := ch_allQ_twoball_13863_bound (by omega : 2 ≤ q) hQ' hdeg'
        rw [Fintype.card_fin] at h2b
        have h20k : 20000 * q ≤ 13863 * n := by nlinarith only [h2b, hr'_ge2]
        rw [hdef]; omega
    -- Now unpack `allQ18To120CertCheck_eq` at `dq = q - 18`!
    have hdq_lt : q - 18 < 103 := by omega
    have hcert := List.all_eq_true.mp allQ18To120CertCheck_eq (q - 18) (List.mem_range.mpr hdq_lt)
    have hq_add : 18 + (q - 18) = q := by omega
    dsimp only at hcert
    rw [hq_add] at hcert
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hcert
    set N : ℕ := minN43 q
    have hN_pos : 1 ≤ N := by
      unfold N minN43; split <;> omega
    rcases hcert with hM5 | ⟨⟨hmod2, hmix1⟩, hmix2⟩
    · -- Branch A: closed directly by `ch_q3_69_200` on `reachPower D' k`!
      obtain ⟨rk, vk, hvk, hdeg_k⟩ := exists_min_outDeg hn1 (reachPower D' k)
      have hch3 : 200 * rk ≤ 69 * n := by
        simpa [Fintype.card_fin] using ch_q3_69_200 (reachPower_qFree3 (by omega : 3 * k ≤ q) hQ') hdeg_k
      -- Wait: `hball_step` gave `∃ v`, we actually want it at `vk` (minimum out-degree)!
      -- Notice `hbg vk k` holds at EVERY vertex including `vk`! Let's prove `69 * n < 200 * rk` directly!
      have hpow_le : (3 * q - 4) ^ k ≤ (3 * q) ^ k := Nat.pow_le_pow_left (by omega) k
      have hratio_N : (N - 1) * n ≤ N * (n - 1) := by
        have h1 : (N - 1) * n + n = N * n := by
          have : (N - 1) + 1 = N := by omega
          calc (N - 1) * n + n = ((N - 1) + 1) * n := by ring
            _ = N * n := by rw [this]
        have h2 : N * (n - 1) + N = N * n := by
          have : (n - 1) + 1 = n := by omega
          calc N * (n - 1) + N = N * ((n - 1) + 1) := by ring
            _ = N * n := by rw [this]
        omega
      have hmul_n : 69 * n * (3 * q) ^ k ≤ 200 * (n - 1) * ((3 * q) ^ k - (3 * q - 4) ^ k) := by
        have h1 : N * (69 * n * (3 * q) ^ k) ≤ N * (200 * (n - 1) * ((3 * q) ^ k - (3 * q - 4) ^ k)) := by
          calc N * (69 * n * (3 * q) ^ k) = n * (69 * N * (3 * q) ^ k) := by ring
            _ ≤ n * (200 * (N - 1) * ((3 * q) ^ k - (3 * q - 4) ^ k)) := Nat.mul_le_mul_left n hM5
            _ = 200 * ((N - 1) * n) * ((3 * q) ^ k - (3 * q - 4) ^ k) := by ring
            _ ≤ 200 * (N * (n - 1)) * ((3 * q) ^ k - (3 * q - 4) ^ k) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200 hratio_N)
            _ = N * (200 * (n - 1) * ((3 * q) ^ k - (3 * q - 4) ^ k)) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      have hgt_k : ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k) < (rk : ℝ) := by
        rw [← hvk]; unfold DATG.Targets.CH.outDeg; rw [reachPower_outN]
        exact hbg vk k (by omega) (by omega)
      have hcast : (69 : ℝ) * (n : ℝ) * (3 * (q : ℝ)) ^ k ≤
          (200 : ℝ) * ((n : ℝ) - 1) * ((3 * (q : ℝ)) ^ k - (3 * (q : ℝ) - 4) ^ k) := by
        have h0 : ((69 * n * (3 * q) ^ k : ℕ) : ℝ) ≤
            ((200 * (n - 1) * ((3 * q) ^ k - (3 * q - 4) ^ k) : ℕ) : ℝ) := by exact_mod_cast hmul_n
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub hn1, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_sub (by omega : 4 ≤ 3 * q), Nat.cast_mul] at h0
        simpa using h0
      have h3q_pos : (0 : ℝ) < (3 * (q : ℝ)) ^ k := pow_pos (by positivity) k
      have h1m_eq : 1 - (1 - ρ₀) ^ k = ((3 * (q : ℝ)) ^ k - (3 * (q : ℝ) - 4) ^ k) / (3 * (q : ℝ)) ^ k := by
        have hbase : 1 - ρ₀ = (3 * (q : ℝ) - 4) / (3 * (q : ℝ)) := by dsimp only [ρ₀]; field_simp [hq_pos.ne']
        rw [hbase, div_pow, sub_div, div_self h3q_pos.ne']
      have hle_R : (69 : ℝ) * (n : ℝ) ≤ (200 : ℝ) * (((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k)) := by
        rw [h1m_eq]
        have : (200 : ℝ) * (((n : ℝ) - 1) * (((3 * (q : ℝ)) ^ k - (3 * (q : ℝ) - 4) ^ k) / (3 * (q : ℝ)) ^ k)) =
            ((200 : ℝ) * ((n : ℝ) - 1) * ((3 * (q : ℝ)) ^ k - (3 * (q : ℝ) - 4) ^ k)) / (3 * (q : ℝ)) ^ k := by ring
        rw [this, le_div_iff₀ h3q_pos]; exact hcast
      have hch3R : (200 : ℝ) * (rk : ℝ) ≤ (69 : ℝ) * (n : ℝ) := by exact_mod_cast hch3
      linarith only [hle_R, hgt_k, hch3R]
    · -- Branch B (`q % 3 = 2`): closed by `cert_mix_43_infeasible` on `(reachPower D' k, reachPower D' (k + 1))`!
      have hvalid := reachPower_validMixedPair (k₁ := k) (k₂ := k + 1) (by omega) (by omega) (by omega) hQ'
      obtain ⟨r₁, v₁, hv₁, hdeg₁⟩ := exists_min_outDeg hn1 (reachPower D' k)
      obtain ⟨r₂, v₂, hv₂, hdeg₂⟩ := exists_min_outDeg hn1 (reachPower D' (k + 1))
      have hbound_min : ∀ (t bn : ℕ) (v : Fin n) (rt : ℕ), 1 ≤ t → t ≤ q →
          DATG.Targets.CH.outDeg (reachPower D' t) v = rt →
          bn * N * (3 * q) ^ t ≤ 1000 * (N - 1) * ((3 * q) ^ t - (3 * q - 4) ^ t) →
          bn * n < 1000 * rt := by
        intro t bn v rt ht1 htq hvt hnat
        have hpow_le : (3 * q - 4) ^ t ≤ (3 * q) ^ t := Nat.pow_le_pow_left (by omega) t
        have hratio_N : (N - 1) * n ≤ N * (n - 1) := by
          have h1 : (N - 1) * n + n = N * n := by
            have : (N - 1) + 1 = N := by omega
            calc (N - 1) * n + n = ((N - 1) + 1) * n := by ring
              _ = N * n := by rw [this]
          have h2 : N * (n - 1) + N = N * n := by
            have : (n - 1) + 1 = n := by omega
            calc N * (n - 1) + N = N * ((n - 1) + 1) := by ring
              _ = N * n := by rw [this]
          omega
        have hmul_n : bn * n * (3 * q) ^ t ≤ 1000 * (n - 1) * ((3 * q) ^ t - (3 * q - 4) ^ t) := by
          have h1 : N * (bn * n * (3 * q) ^ t) ≤ N * (1000 * (n - 1) * ((3 * q) ^ t - (3 * q - 4) ^ t)) := by
            calc N * (bn * n * (3 * q) ^ t) = n * (bn * N * (3 * q) ^ t) := by ring
              _ ≤ n * (1000 * (N - 1) * ((3 * q) ^ t - (3 * q - 4) ^ t)) := Nat.mul_le_mul_left n hnat
              _ = 1000 * ((N - 1) * n) * ((3 * q) ^ t - (3 * q - 4) ^ t) := by ring
              _ ≤ 1000 * (N * (n - 1)) * ((3 * q) ^ t - (3 * q - 4) ^ t) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1000 hratio_N)
              _ = N * (1000 * (n - 1) * ((3 * q) ^ t - (3 * q - 4) ^ t)) := by ring
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        have hgt_t : ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ t) < (rt : ℝ) := by
          rw [← hvt]; unfold DATG.Targets.CH.outDeg; rw [reachPower_outN]
          exact hbg v t ht1 htq
        have hcast : (bn : ℝ) * (n : ℝ) * (3 * (q : ℝ)) ^ t ≤
            (1000 : ℝ) * ((n : ℝ) - 1) * ((3 * (q : ℝ)) ^ t - (3 * (q : ℝ) - 4) ^ t) := by
          have h0 : ((bn * n * (3 * q) ^ t : ℕ) : ℝ) ≤
              ((1000 * (n - 1) * ((3 * q) ^ t - (3 * q - 4) ^ t) : ℕ) : ℝ) := by exact_mod_cast hmul_n
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            Nat.cast_sub hn1, Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow,
            Nat.cast_sub (by omega : 4 ≤ 3 * q), Nat.cast_mul] at h0
          simpa using h0
        have h3q_pos : (0 : ℝ) < (3 * (q : ℝ)) ^ t := pow_pos (by positivity) t
        have h1m_eq : 1 - (1 - ρ₀) ^ t = ((3 * (q : ℝ)) ^ t - (3 * (q : ℝ) - 4) ^ t) / (3 * (q : ℝ)) ^ t := by
          have hbase : 1 - ρ₀ = (3 * (q : ℝ) - 4) / (3 * (q : ℝ)) := by dsimp only [ρ₀]; field_simp [hq_pos.ne']
          rw [hbase, div_pow, sub_div, div_self h3q_pos.ne']
        have hle_R : (bn : ℝ) * (n : ℝ) ≤ (1000 : ℝ) * (((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ t)) := by
          rw [h1m_eq]
          have : (1000 : ℝ) * (((n : ℝ) - 1) * (((3 * (q : ℝ)) ^ t - (3 * (q : ℝ) - 4) ^ t) / (3 * (q : ℝ)) ^ t)) =
              ((1000 : ℝ) * ((n : ℝ) - 1) * ((3 * (q : ℝ)) ^ t - (3 * (q : ℝ) - 4) ^ t)) / (3 * (q : ℝ)) ^ t := by ring
          rw [this, le_div_iff₀ h3q_pos]; exact hcast
        have hlt_R : (bn : ℝ) * (n : ℝ) < (1000 : ℝ) * (rt : ℝ) := by linarith only [hle_R, hgt_t]
        exact_mod_cast hlt_R
      have hr1_lt : 337 * Fintype.card (Fin n) < 1000 * r₁ := by
        simpa [Fintype.card_fin] using hbound_min k 337 v₁ r₁ (by omega) (by omega) hv₁ hmix1
      have hr2_lt : 364 * Fintype.card (Fin n) < 1000 * r₂ := by
        simpa [Fintype.card_fin] using hbound_min (k + 1) 364 v₂ r₂ (by omega) (by omega) hv₂ hmix2
      exact cert_mix_43_infeasible hvalid hdeg₁ hdeg₂ hr1_lt hr2_lt

/-- **Paper 4 / Helium B2 Theorem (`25 * q * r ≤ 32 * |V|` for ALL `q ≥ 5800`):**
Shatters the `4 / (3 q)` (`κ = 1 / 3`) wall across all `q ≥ 5800` via the single `M = 4`
two-radius nested-ball certificate `CERT_MIX_128` at radii `k₁ = ⌊7q/25⌋`, `k₂ = ⌊(q - k₁)/2⌋`
(yielding `1.28 / q`, effective `κ = 9 / 25 = 0.360 > 1 / 3`, zero finite-`n` error). -/
theorem ch_allQ_32_25_high_q {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q r : ℕ} (hq : 5800 ≤ q)
    (hQ : DATG.Targets.CH.QFree D q)
    (hdeg : ∀ v : V, r ≤ DATG.Targets.CH.outDeg D v) :
    25 * q * r ≤ 32 * Fintype.card V := by
  by_contra hgt; push Not at hgt
  set ρ₀ : ℝ := 32 / (25 * (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hρ₀_pos : 0 < ρ₀ := by positivity
  have hρ₀_lt1 : ρ₀ < 1 := by
    dsimp only [ρ₀]; rw [div_lt_one (by positivity)]
    have : (5800 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hgt_real : ∀ v : V, ρ₀ * (Fintype.card V : ℝ) < (DATG.Targets.CH.outDeg D v : ℝ) := by
    intro v
    have h1 : (32 : ℝ) * (Fintype.card V : ℝ) < 25 * (q : ℝ) * (r : ℝ) := by exact_mod_cast hgt
    have h2 : (r : ℝ) ≤ (DATG.Targets.CH.outDeg D v : ℝ) := by exact_mod_cast hdeg v
    have h3 : ρ₀ * (Fintype.card V : ℝ) < (r : ℝ) := by
      dsimp only [ρ₀]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith only [h1]
    linarith only [h2, h3]
  obtain ⟨n, hn1, D', _, hQ', hgt', hmin'⟩ := exists_min_counterexample hQ hgt_real
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  obtain ⟨r', v₀, hv₀, hdeg'⟩ := exists_min_outDeg hn1 D'
  have hr'_gt : ρ₀ * (n : ℝ) < (r' : ℝ) := by rw [← hv₀]; exact hgt' v₀
  have h32n_lt : 32 * n < 25 * q * r' := by
    have h1 : 32 * (n : ℝ) < 25 * (q : ℝ) * (r' : ℝ) := by
      dsimp only [ρ₀] at hr'_gt
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hr'_gt
      linarith only [hr'_gt]
    exact_mod_cast h1
  have hr'_pos : 1 ≤ r' := by
    have : (0 : ℝ) < (r' : ℝ) := lt_trans (mul_pos hρ₀_pos (by exact_mod_cast hn1)) hr'_gt
    have : 0 < r' := by exact_mod_cast this
    omega
  have hn_ge_q1 : q + 1 ≤ n := by
    have := card_ge_q_succ_of_qFree_pos_deg hQ' (fun v => hr'_pos.trans (hdeg' v))
    simpa [Fintype.card_fin] using this
  have hr'_ge2 : 2 ≤ r' := by
    by_contra hlt; have : r' = 1 := by omega
    subst this; omega
  have hn_ge_8367 : 8367 ≤ n := by
    have h2b := ch_allQ_twoball_13863_bound (by omega : 2 ≤ q) hQ' hdeg'
    rw [Fintype.card_fin] at h2b
    have h20k : 20000 * q ≤ 13863 * n := by nlinarith only [h2b, hr'_ge2]
    omega
  have hn_ge8367_R : (8367 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_8367
  have hbg := min_counterexample_ball_growth hn1 (by omega : 1 ≤ q) hρ₀_pos hρ₀_lt1 hQ' hgt' hmin'
  set k₁ : ℕ := (7 * q) / 25
  set k₂ : ℕ := (q - k₁) / 2
  have hvalid := reachPower_validMixedPair (k₁ := k₁) (k₂ := k₂) (by omega) (by omega) (by omega) hQ'
  obtain ⟨r₁, v₁, hv₁, hdeg₁⟩ := exists_min_outDeg hn1 (reachPower D' k₁)
  obtain ⟨r₂, v₂, hv₂, hdeg₂⟩ := exists_min_outDeg hn1 (reachPower D' k₂)
  have hr1_gt : ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k₁) < (r₁ : ℝ) := by
    rw [← hv₁]; unfold DATG.Targets.CH.outDeg; rw [reachPower_outN]
    exact hbg v₁ k₁ (by omega) (by omega)
  have hr2_gt : ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k₂) < (r₂ : ℝ) := by
    rw [← hv₂]; unfold DATG.Targets.CH.outDeg; rw [reachPower_outN]
    exact hbg v₂ k₂ (by omega) (by omega)
  have hpow1_le : (1 - ρ₀) ^ k₁ ≤ Real.exp (-(6492 / 18125 : ℝ)) := by
    have h1 : 1 - ρ₀ ≤ Real.exp (-ρ₀) := by linarith [Real.add_one_le_exp (-ρ₀)]
    have h2 : (1 - ρ₀) ^ k₁ ≤ Real.exp (-(k₁ : ℝ) * ρ₀) := by
      calc (1 - ρ₀) ^ k₁ ≤ (Real.exp (-ρ₀)) ^ k₁ := pow_le_pow_left₀ (by linarith) h1 k₁
        _ = Real.exp ((k₁ : ℝ) * -ρ₀) := (Real.exp_nat_mul (-ρ₀) k₁).symm
        _ = Real.exp (-(k₁ : ℝ) * ρ₀) := by congr 1; ring
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hk1_nat : 1623 * q ≤ 5800 * k₁ := by omega
    have hk1_R : (1623 : ℝ) * (q : ℝ) ≤ 5800 * (k₁ : ℝ) := by exact_mod_cast hk1_nat
    dsimp only [ρ₀]
    have hle : (6492 / 18125 : ℝ) ≤ (k₁ : ℝ) * (32 / (25 * (q : ℝ))) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hk1_R]
    linarith only [hle]
  have hpow2_le : (1 - ρ₀) ^ k₂ ≤ Real.exp (-(334 / 725 : ℝ)) := by
    have h1 : 1 - ρ₀ ≤ Real.exp (-ρ₀) := by linarith [Real.add_one_le_exp (-ρ₀)]
    have h2 : (1 - ρ₀) ^ k₂ ≤ Real.exp (-(k₂ : ℝ) * ρ₀) := by
      calc (1 - ρ₀) ^ k₂ ≤ (Real.exp (-ρ₀)) ^ k₂ := pow_le_pow_left₀ (by linarith) h1 k₂
        _ = Real.exp ((k₂ : ℝ) * -ρ₀) := (Real.exp_nat_mul (-ρ₀) k₂).symm
        _ = Real.exp (-(k₂ : ℝ) * ρ₀) := by congr 1; ring
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hk2_nat : 167 * q ≤ 464 * k₂ := by omega
    have hk2_R : (167 : ℝ) * (q : ℝ) ≤ 464 * (k₂ : ℝ) := by exact_mod_cast hk2_nat
    dsimp only [ρ₀]
    have hle : (334 / 725 : ℝ) ≤ (k₂ : ℝ) * (32 / (25 * (q : ℝ))) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hk2_R]
    linarith only [hle]
  have hr1_lt : 301 * Fintype.card (Fin n) < 1000 * r₁ := by
    rw [Fintype.card_fin]
    have hstep : (301 / 1000 : ℝ) * (n : ℝ) < ((n : ℝ) - 1) * (1 - (69895 / 100000 : ℝ)) := by
      nlinarith only [hn_ge8367_R]
    have hmono : ((n : ℝ) - 1) * (1 - (69895 / 100000 : ℝ)) < ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k₁) :=
      mul_lt_mul_of_pos_left (by linarith only [hpow1_le, exp_neg_6492_18125_lt]) (by linarith only [hn_ge8367_R])
    have hR : (301 : ℝ) * (n : ℝ) < 1000 * (r₁ : ℝ) := by linarith only [hstep, hmono, hr1_gt]
    exact_mod_cast hR
  have hr2_lt : 369 * Fintype.card (Fin n) < 1000 * r₂ := by
    rw [Fintype.card_fin]
    have hstep : (369 / 1000 : ℝ) * (n : ℝ) < ((n : ℝ) - 1) * (1 - (6309 / 10000 : ℝ)) := by
      nlinarith only [hn_ge8367_R]
    have hmono : ((n : ℝ) - 1) * (1 - (6309 / 10000 : ℝ)) < ((n : ℝ) - 1) * (1 - (1 - ρ₀) ^ k₂) :=
      mul_lt_mul_of_pos_left (by linarith only [hpow2_le, exp_neg_334_725_lt]) (by linarith only [hn_ge8367_R])
    have hR : (369 : ℝ) * (n : ℝ) < 1000 * (r₂ : ℝ) := by linarith only [hstep, hmono, hr2_gt]
    exact_mod_cast hR
  exact cert_mix_128_infeasible hvalid hdeg₁ hdeg₂ hr1_lt hr2_lt

end AllQBreakthroughs

/-! ## Section 4: Helium B1 Theorem 1 — Universal Vacuity & Dominance of Naive Polymatroid–Shearer `hcontract` -/

section HeliumB1Vacuity

open DATG.Core.Coverage
open DATG.Core.GaloisResidual (closedOut outBoundary weightedExpansion
  sum_closedOut_eq_add_weightedExpansion mem_reachBall reachLe_refl mem_outBoundary
  reachBall_one_eq_closedOut)

/-- **Helium B1 Theorem 1 (Parts 1 & 2 — Universal Vacuity & Exact Positive-Slack Dominance):**
For ANY finite digraph `G`, ANY `q ≥ 2`, ANY weight `w : V → ℕ` obeying `hcontract` (NO `QFree`
or degree hypothesis!), and ANY fractional `k`-cover `(ℱ, α)` of `V` by nonempty proper sets:
1. Every `S ∈ ℱ` automatically satisfies `1 ≤ weightedExpansion G w S`.
2. **Exact algebraic slack identity:**
   `q * ∑ α S * w(S⁺) - (q - 1) * ∑ α S * w(S) - k * w(V) = ∑ v, (c_v - k) * w(v) + q * ∑ α S * b_w(S)`.
3. **Strict universal slack lower bound:**
   `0 < q * ∑ α S ≤ q * ∑ α S * w(S⁺) - (q - 1) * ∑ α S * w(S) - k * w(V)`,
   proving `ch_polymatroid_shearer_sncQ_obstruction` can NEVER be refuted by ANY fractional cover.
4. **Unweakened `reachBallPolymatroid` Shearer vacuity:**
   `k * w(V) ≤ ∑ S ∈ ℱ, α S * (reachBallPolymatroid G q w).rank S` holds unconditionally for EVERY
   digraph and fractional cover. -/
theorem shearer_polymatroid_hcontract_vacuous {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (w : V → ℕ)
    (hcontract : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q X \ closedOut G X, w y < (q - 1) * weightedExpansion G w X)
    (ℱ : Finset (Finset V)) (α : Finset V → ℝ) (k : ℝ)
    (hproper : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ)
    (hα_nn : ∀ S ∈ ℱ, 0 ≤ α S)
    (hα_pos : ∃ S₀ ∈ ℱ, 0 < α S₀)
    (hcov : ∀ v : V, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) :
    let c : V → ℝ := fun v => ∑ S ∈ ℱ, if v ∈ S then α S else 0
    (∀ S ∈ ℱ, 1 ≤ weightedExpansion G w S) ∧
    ((q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y : ℝ)) -
      ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) -
      k * (∑ v : V, w v : ℝ) =
      (∑ v : V, (c v - k) * (w v : ℝ)) +
        (q : ℝ) * (∑ S ∈ ℱ, α S * (weightedExpansion G w S : ℝ))) ∧
    (0 < (q : ℝ) * (∑ S ∈ ℱ, α S) ∧
      (q : ℝ) * (∑ S ∈ ℱ, α S) ≤
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y : ℝ)) -
          ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) -
          k * (∑ v : V, w v : ℝ)) ∧
    (k * (∑ v : V, w v : ℝ) ≤
      ∑ S ∈ ℱ, α S * ((DATG.Core.MatroidIntersection.reachBallPolymatroid G q w).rank S : ℝ)) := by
  dsimp only
  let c : V → ℝ := fun v => ∑ S ∈ ℱ, if v ∈ S then α S else 0
  have hb_ge1 : ∀ S ∈ ℱ, 1 ≤ weightedExpansion G w S := by
    intro S hS
    rcases hproper S hS with ⟨hSne, hSprop⟩
    have hlt := hcontract S hSne hSprop
    by_contra h0
    have hze : weightedExpansion G w S = 0 := by omega
    rw [hze, mul_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  have hswap_cov : ∑ S ∈ ℱ, α S * (∑ y ∈ S, (w y : ℝ)) = ∑ v : V, c v * (w v : ℝ) := by
    have h1 : ∀ S ∈ ℱ, α S * (∑ y ∈ S, (w y : ℝ)) = ∑ v : V, (if v ∈ S then α S else 0) * (w v : ℝ) := by
      intro S _
      rw [Finset.mul_sum]
      calc ∑ y ∈ S, α S * (w y : ℝ)
          = ∑ v ∈ Finset.univ.filter (fun v => v ∈ S), α S * (w v : ℝ) := by
              congr 1; ext v; simp
        _ = ∑ v : V, if v ∈ S then α S * (w v : ℝ) else 0 := Finset.sum_filter _ _
        _ = ∑ v : V, (if v ∈ S then α S else 0) * (w v : ℝ) :=
              Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
  have hcl_cast : ∀ S : Finset V,
      ((∑ y ∈ closedOut G S, w y : ℕ) : ℝ) =
        ((∑ y ∈ S, w y : ℕ) : ℝ) + (weightedExpansion G w S : ℝ) := fun S => by
    exact_mod_cast sum_closedOut_eq_add_weightedExpansion G w S
  have hslack_eq : (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y : ℝ)) -
      ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) -
      k * (∑ v : V, w v : ℝ) =
      (∑ v : V, (c v - k) * (w v : ℝ)) +
        (q : ℝ) * (∑ S ∈ ℱ, α S * (weightedExpansion G w S : ℝ)) := by
    have hsum_cl : ∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y : ℝ) =
        (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ)) +
          ∑ S ∈ ℱ, α S * (weightedExpansion G w S : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hS := hcl_cast S
      push_cast at hS
      rw [hS, mul_add]
    have hsub_cov : ∑ v : V, (c v - k) * (w v : ℝ) =
        (∑ v : V, c v * (w v : ℝ)) - k * (∑ v : V, (w v : ℝ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsumS_eq : ∑ S ∈ ℱ, α S * (∑ y ∈ S, w y : ℝ) = ∑ v : V, c v * (w v : ℝ) := by
      simpa only [Nat.cast_sum] using hswap_cov
    rw [hsum_cl, hsub_cov, ← hsumS_eq]
    ring
  have hα_sum_pos : 0 < ∑ S ∈ ℱ, α S := by
    obtain ⟨S₀, hS₀, hpos⟩ := hα_pos
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hα_nn hS₀)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcov_nn : 0 ≤ ∑ v : V, (c v - k) * (w v : ℝ) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (sub_nonneg.mpr (hcov v)) (Nat.cast_nonneg _)
  have hexp_ge : ∑ S ∈ ℱ, α S ≤ ∑ S ∈ ℱ, α S * (weightedExpansion G w S : ℝ) :=
    Finset.sum_le_sum fun S hS => by
      have hb : (1 : ℝ) ≤ (weightedExpansion G w S : ℝ) := by exact_mod_cast hb_ge1 S hS
      nlinarith only [hb, hα_nn S hS]
  have hunweak : k * (∑ v : V, w v : ℝ) ≤
      ∑ S ∈ ℱ, α S * ((DATG.Core.MatroidIntersection.reachBallPolymatroid G q w).rank S : ℝ) := by
    have h1 : k * (∑ v : V, (w v : ℝ)) ≤ ∑ v : V, c v * (w v : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcov v) (Nat.cast_nonneg _)
    have h2 : ∑ S ∈ ℱ, α S * (∑ y ∈ S, (w y : ℝ)) ≤
        ∑ S ∈ ℱ, α S * ((DATG.Core.MatroidIntersection.reachBallPolymatroid G q w).rank S : ℝ) := by
      refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hα_nn S hS)
      have hsub : S ⊆ DATG.Core.GaloisResidual.reachBall G q S := fun y hy =>
        DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨y, hy, DATG.Core.GaloisResidual.reachLe_refl G q y⟩
      have hle : ∑ y ∈ S, w y ≤ ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S, w y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      simpa only [DATG.Core.MatroidIntersection.reachBallPolymatroid, Nat.cast_sum] using
        (Nat.cast_le (α := ℝ)).mpr hle
    linarith only [h1, hswap_cov, h2]
  exact ⟨hb_ge1, hslack_eq, ⟨mul_pos hq_pos hα_sum_pos, by nlinarith only [hslack_eq, hcov_nn, hexp_ge, hq_pos]⟩,
    hunweak⟩

private lemma sum_closedOut_eq_add_outBoundary_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (w : V → ℝ) (X : Finset V) :
    ∑ y ∈ closedOut G X, w y = (∑ y ∈ X, w y) + ∑ y ∈ outBoundary G X, w y := by
  have hsub : X ⊆ closedOut G X := DATG.Core.GaloisResidual.subset_closedOut G X
  have hpart : X ∪ outBoundary G X = closedOut G X := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint X (outBoundary G X) := disjoint_sdiff_self_right
  rw [← hpart, Finset.sum_union hdisj]

/-- **Positive-Real-Slack Extension of Helium B1 Theorem 1 (Real Weights `w : V → ℝ`):**
For ANY finite digraph `G`, ANY `q ≥ 2`, ANY nonnegative real weight `w : V → ℝ` obeying strict
real contraction `hcontract` (NO `QFree` or degree hypothesis!), and ANY fractional `k`-cover
`(ℱ, α)` of `V` by nonempty proper sets:
1. Every `S ∈ ℱ` automatically satisfies **strictly positive** real boundary slack
   `0 < b_w(S) := ∑ y ∈ outBoundary G S, w y` (scale-free; unlike `ℕ`-weights, no unit gap `≥ 1`
   is implied without normalization).
2. **Exact algebraic slack identity:**
   `q * ∑ α S * w(S⁺) - (q - 1) * ∑ α S * w(S) - k * w(V) = ∑ v, (c_v - k) * w(v) + q * ∑ α S * b_w(S)`.
3. **Strict universal positive real slack & normalized boundary-threshold bound:**
   `0 < q * ∑ α S * b_w(S) ≤ slack`, and for ANY real lower bound `δ` with `∀ S ∈ ℱ, δ ≤ b_w(S)`
   (such as `min_{S ∈ ℱ} b_w(S) > 0`, or `δ = 1` for integer weights),
   `q * δ * ∑ α S ≤ slack`.
4. **Unweakened real `reachBall` Shearer vacuity:**
   `k * w(V) ≤ ∑ S ∈ ℱ, α S * w(S^{+q})`. -/
theorem shearer_polymatroid_hcontract_vacuous_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    (hcontract : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q X \ closedOut G X, w y <
        ((q : ℝ) - 1) * ∑ y ∈ outBoundary G X, w y)
    (ℱ : Finset (Finset V)) (α : Finset V → ℝ) (k : ℝ)
    (hproper : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ)
    (hα_nn : ∀ S ∈ ℱ, 0 ≤ α S)
    (hα_pos : ∃ S₀ ∈ ℱ, 0 < α S₀)
    (hcov : ∀ v : V, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) :
    let c : V → ℝ := fun v => ∑ S ∈ ℱ, if v ∈ S then α S else 0
    (∀ S ∈ ℱ, 0 < ∑ y ∈ outBoundary G S, w y) ∧
    ((q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y)) -
      ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) -
      k * (∑ v : V, w v) =
      (∑ v : V, (c v - k) * w v) +
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y))) ∧
    (0 < (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y)) ∧
      (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y)) ≤
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y)) -
          ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) -
          k * (∑ v : V, w v) ∧
      ∀ δ : ℝ, (∀ S ∈ ℱ, δ ≤ ∑ y ∈ outBoundary G S, w y) →
        (q : ℝ) * δ * (∑ S ∈ ℱ, α S) ≤
          (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y)) -
            ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) -
            k * (∑ v : V, w v)) ∧
    (k * (∑ v : V, w v) ≤
      ∑ S ∈ ℱ, α S * (∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S, w y)) := by
  dsimp only
  let c : V → ℝ := fun v => ∑ S ∈ ℱ, if v ∈ S then α S else 0
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hb_pos : ∀ S ∈ ℱ, 0 < ∑ y ∈ outBoundary G S, w y := by
    intro S hS
    rcases hproper S hS with ⟨hSne, hSprop⟩
    have hlt := hcontract S hSne hSprop
    have hnn : 0 ≤ ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y :=
      Finset.sum_nonneg fun y _ => hw y
    have hmul_pos : 0 < ((q : ℝ) - 1) * ∑ y ∈ outBoundary G S, w y := lt_of_le_of_lt hnn hlt
    nlinarith only [hmul_pos, hq1_pos]
  have hswap_cov : ∑ S ∈ ℱ, α S * (∑ y ∈ S, w y) = ∑ v : V, c v * w v := by
    have h1 : ∀ S ∈ ℱ, α S * (∑ y ∈ S, w y) = ∑ v : V, (if v ∈ S then α S else 0) * w v := by
      intro S _
      rw [Finset.mul_sum]
      calc ∑ y ∈ S, α S * w y
          = ∑ v ∈ Finset.univ.filter (fun v => v ∈ S), α S * w v := by
              congr 1; ext v; simp
        _ = ∑ v : V, if v ∈ S then α S * w v else 0 := Finset.sum_filter _ _
        _ = ∑ v : V, (if v ∈ S then α S else 0) * w v :=
              Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_mul]
  have hslack_eq : (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y)) -
      ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) -
      k * (∑ v : V, w v) =
      (∑ v : V, (c v - k) * w v) +
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y)) := by
    have hsum_cl : ∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y) =
        (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) +
          ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [sum_closedOut_eq_add_outBoundary_real G w S, mul_add]
    have hsub_cov : ∑ v : V, (c v - k) * w v =
        (∑ v : V, c v * w v) - k * (∑ v : V, w v) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum_cl, hsub_cov, ← hswap_cov]
    ring
  have hcov_nn : 0 ≤ ∑ v : V, (c v - k) * w v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (sub_nonneg.mpr (hcov v)) (hw v)
  have hterm_nn : ∀ S ∈ ℱ, 0 ≤ α S * (∑ y ∈ outBoundary G S, w y) := fun S hS =>
    mul_nonneg (hα_nn S hS) (le_of_lt (hb_pos S hS))
  have hsum_b_pos : 0 < ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y) := by
    obtain ⟨S₀, hS₀, hpos⟩ := hα_pos
    exact lt_of_lt_of_le (mul_pos hpos (hb_pos S₀ hS₀)) (Finset.single_le_sum hterm_nn hS₀)
  have hdelta_le : ∀ δ : ℝ, (∀ S ∈ ℱ, δ ≤ ∑ y ∈ outBoundary G S, w y) →
      (q : ℝ) * δ * (∑ S ∈ ℱ, α S) ≤
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ closedOut G S, w y)) -
          ((q : ℝ) - 1) * (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) -
          k * (∑ v : V, w v) := by
    intro δ hδ
    have hmul_sum : δ * (∑ S ∈ ℱ, α S) ≤ ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun S hS => by
        have h1 := mul_le_mul_of_nonneg_left (hδ S hS) (hα_nn S hS)
        linarith only [h1]
    have hq_mul : (q : ℝ) * (δ * (∑ S ∈ ℱ, α S)) ≤
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y)) :=
      mul_le_mul_of_nonneg_left hmul_sum hq_pos.le
    linarith only [hslack_eq, hcov_nn, hq_mul]
  have hunweak : k * (∑ v : V, w v) ≤
      ∑ S ∈ ℱ, α S * (∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S, w y) := by
    have h1 : k * (∑ v : V, w v) ≤ ∑ v : V, c v * w v := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcov v) (hw v)
    have h2 : ∑ S ∈ ℱ, α S * (∑ y ∈ S, w y) ≤
        ∑ S ∈ ℱ, α S * (∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S, w y) := by
      refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hα_nn S hS)
      have hsub : S ⊆ DATG.Core.GaloisResidual.reachBall G q S := fun y hy =>
        DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨y, hy, DATG.Core.GaloisResidual.reachLe_refl G q y⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hw y
    linarith only [h1, hswap_cov, h2]
  exact ⟨hb_pos, hslack_eq, ⟨mul_pos hq_pos hsum_b_pos, by linarith only [hslack_eq, hcov_nn], hdelta_le⟩,
    hunweak⟩

/-- **Real-Weight vs. Integer Unit-Gap Separation on the Directed Triangle (`C₃` at `q = 3`):**
Under real contraction alone (without `QFree`), the directed 3-cycle on `Fin 3` with constant
weight `w ≡ 1 / 4` satisfies strict real `hcontract` on every nonempty proper subset `X`, yet
every nonempty proper subset has boundary weight `b_w(X) = 1 / 4 < 1`. This certifies why real
weights yield strict positivity `0 < b_w(S)` rather than the integer discrete unit gap `1 ≤ b_w(S)`. -/
theorem real_hcontract_unit_gap_separation_c3 :
    let c3 : Digraph (Fin 3) :=
      { adj := fun u v => v.val = (u.val + 1) % 3
        loopless := fun u h => by fin_cases u <;> simp at h }
    let w : Fin 3 → ℝ := fun _ => (1 / 4 : ℝ)
    (∀ v : Fin 3, 0 ≤ w v) ∧
    (∀ X : Finset (Fin 3), X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ DATG.Core.GaloisResidual.reachBall c3 3 X \ closedOut c3 X, w y <
        ((3 : ℕ) - 1 : ℝ) * ∑ y ∈ outBoundary c3 X, w y) ∧
    (∀ X : Finset (Fin 3), X.Nonempty → X ≠ Finset.univ →
      ∑ y ∈ outBoundary c3 X, w y = (1 / 4 : ℝ) ∧ ∑ y ∈ outBoundary c3 X, w y < 1) := by
  let c3 : Digraph (Fin 3) :=
    { adj := fun u v => v.val = (u.val + 1) % 3
      loopless := fun u h => by fin_cases u <;> simp at h }
  let w : Fin 3 → ℝ := fun _ => (1 / 4 : ℝ)
  have hbd_card : ∀ X : Finset (Fin 3), X.Nonempty → X ≠ Finset.univ →
      (outBoundary c3 X).card = 1 := by
    intro X hne hprop
    have hexact : ∀ a b c : Bool,
        (a = true ↔ (0 : Fin 3) ∈ X) → (b = true ↔ (1 : Fin 3) ∈ X) → (c = true ↔ (2 : Fin 3) ∈ X) →
        (outBoundary c3 X).card = 1 := by
      intro a b c ha hb hc
      have hXeq : ∀ S : Finset (Fin 3),
          ((0 : Fin 3) ∈ S ↔ a = true) → ((1 : Fin 3) ∈ S ↔ b = true) → ((2 : Fin 3) ∈ S ↔ c = true) →
          X = S := fun S h0 h1 h2 => by
        ext v; fin_cases v
        · exact ha.symm.trans h0.symm
        · exact hb.symm.trans h1.symm
        · exact hc.symm.trans h2.symm
      cases a <;> cases b <;> cases c
      · exfalso; rcases hne with ⟨v, hv⟩
        fin_cases v
        · exact absurd (ha.mpr hv) (by decide)
        · exact absurd (hb.mpr hv) (by decide)
        · exact absurd (hc.mpr hv) (by decide)
      · have hX : X = {2} := hXeq {2} (by decide) (by decide) (by decide)
        subst hX
        have hbd : outBoundary c3 {2} = {0} := by
          ext v; simp only [mem_outBoundary, Finset.mem_singleton, exists_eq_left, c3]
          fin_cases v <;> decide
        rw [hbd, Finset.card_singleton]
      · have hX : X = {1} := hXeq {1} (by decide) (by decide) (by decide)
        subst hX
        have hbd : outBoundary c3 {1} = {2} := by
          ext v; simp only [mem_outBoundary, Finset.mem_singleton, exists_eq_left, c3]
          fin_cases v <;> decide
        rw [hbd, Finset.card_singleton]
      · have hX : X = {1, 2} := hXeq {1, 2} (by decide) (by decide) (by decide)
        subst hX
        have hbd : outBoundary c3 {1, 2} = {0} := by
          ext v; simp only [mem_outBoundary, Finset.mem_insert, Finset.mem_singleton, c3]
          fin_cases v <;> decide
        rw [hbd, Finset.card_singleton]
      · have hX : X = {0} := hXeq {0} (by decide) (by decide) (by decide)
        subst hX
        have hbd : outBoundary c3 {0} = {1} := by
          ext v; simp only [mem_outBoundary, Finset.mem_singleton, exists_eq_left, c3]
          fin_cases v <;> decide
        rw [hbd, Finset.card_singleton]
      · have hX : X = {0, 2} := hXeq {0, 2} (by decide) (by decide) (by decide)
        subst hX
        have hbd : outBoundary c3 {0, 2} = {1} := by
          ext v; simp only [mem_outBoundary, Finset.mem_insert, Finset.mem_singleton, c3]
          fin_cases v <;> decide
        rw [hbd, Finset.card_singleton]
      · have hX : X = {0, 1} := hXeq {0, 1} (by decide) (by decide) (by decide)
        subst hX
        have hbd : outBoundary c3 {0, 1} = {2} := by
          ext v; simp only [mem_outBoundary, Finset.mem_insert, Finset.mem_singleton, c3]
          fin_cases v <;> decide
        rw [hbd, Finset.card_singleton]
      · exfalso; apply hprop; ext v
        simp only [Finset.mem_univ, iff_true]
        fin_cases v
        · exact ha.mp rfl
        · exact hb.mp rfl
        · exact hc.mp rfl
    exact hexact (decide ((0 : Fin 3) ∈ X)) (decide ((1 : Fin 3) ∈ X)) (decide ((2 : Fin 3) ∈ X))
      (decide_eq_true_iff) (decide_eq_true_iff) (decide_eq_true_iff)
  have hrem_le : ∀ X : Finset (Fin 3), X.Nonempty → X ≠ Finset.univ →
      (DATG.Core.GaloisResidual.reachBall c3 3 X \ closedOut c3 X).card ≤ 1 := by
    intro X hne hprop
    have hcl_card : (closedOut c3 X).card = X.card + (outBoundary c3 X).card := by
      have hsub : X ⊆ closedOut c3 X := DATG.Core.GaloisResidual.subset_closedOut c3 X
      have hpart : X ∪ outBoundary c3 X = closedOut c3 X := Finset.union_sdiff_of_subset hsub
      rw [← hpart, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
    have hX_pos : 1 ≤ X.card := Finset.card_pos.mpr hne
    have hcl_ge2 : 2 ≤ (closedOut c3 X).card := by rw [hcl_card, hbd_card X hne hprop]; omega
    have hsub : DATG.Core.GaloisResidual.reachBall c3 3 X \ closedOut c3 X ⊆
        Finset.univ \ closedOut c3 X := Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  refine ⟨fun _ => by norm_num [w], fun X hne hprop => ?_, fun X hne hprop => ?_⟩
  · have h1 : ∑ y ∈ outBoundary c3 X, w y = (1 / 4 : ℝ) := by
      simp [w, hbd_card X hne hprop]
    have h2 : ∑ y ∈ DATG.Core.GaloisResidual.reachBall c3 3 X \ closedOut c3 X, w y ≤ (1 / 4 : ℝ) := by
      simp only [w, Finset.sum_const, nsmul_eq_mul]
      have hc : ((DATG.Core.GaloisResidual.reachBall c3 3 X \ closedOut c3 X).card : ℝ) ≤ 1 := by
        exact_mod_cast hrem_le X hne hprop
      linarith
    have h3 : ((3 : ℕ) - 1 : ℝ) * ∑ y ∈ outBoundary c3 X, w y = (1 / 2 : ℝ) := by
      rw [h1]; norm_num
    linarith only [h2, h3]
  · have h1 : ∑ y ∈ outBoundary c3 X, w y = (1 / 4 : ℝ) := by
      simp [w, hbd_card X hne hprop]
    exact ⟨h1, by rw [h1]; norm_num⟩

/-- **Hypothesis-Free Real-Weighted Subset Dominance (Drops `hTne`, `hTprop`, Allows `w : V → ℝ`):**
For ANY finite digraph `G`, ANY `q ≥ 1`, ANY nonnegative real weight `w : V → ℝ`, ANY subset
`T : Finset V` (NO nonemptiness or properness hypotheses needed!), and ANY fractional `k`-cover
`(ℱ, α)` of `T` by subsets `S ⊆ T` (`k > 0`), the single contraction inequality `hcontract_T`
strictly implies both boundary dominance and strict polymatroid dominance:
`k * w(∂⁺T) ≤ ∑_{S ∈ ℱ} α S * w(∂⁺S)` and
`k * w(T^{+q}) < ∑_{S ∈ ℱ} α S * (q * w(S⁺) - (q - 1) * w(S))`. -/
theorem shearer_polymatroid_subset_dominance_real {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 1 ≤ q) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v)
    {T : Finset V}
    (hcontract_T : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \ closedOut G T, w y <
      ((q : ℝ) - 1) * ∑ y ∈ outBoundary G T, w y)
    (ℱ : Finset (Finset V)) (α : Finset V → ℝ) {k : ℝ} (hk : 0 < k)
    (hsubT : ∀ S ∈ ℱ, S ⊆ T)
    (hα_nn : ∀ S ∈ ℱ, 0 ≤ α S)
    (hcov_T : ∀ v ∈ T, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) :
    k * (∑ y ∈ outBoundary G T, w y) ≤ ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y) ∧
    k * (∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T, w y) <
      ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ closedOut G S, w y) -
        ((q : ℝ) - 1) * (∑ y ∈ S, w y)) := by
  have hbd_dom : k * (∑ y ∈ outBoundary G T, w y) ≤ ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y) := by
    have hpt : ∀ y ∈ outBoundary G T, k ≤ ∑ S ∈ ℱ, if y ∈ outBoundary G S then α S else 0 := by
      intro y hy
      rcases mem_outBoundary.mp hy with ⟨hy_notT, u, huT, huy⟩
      refine (hcov_T u huT).trans (Finset.sum_le_sum fun S hS => ?_)
      by_cases huS : u ∈ S
      · have hyS : y ∈ outBoundary G S :=
          mem_outBoundary.mpr ⟨fun hy_in => hy_notT (hsubT S hS hy_in), u, huS, huy⟩
        simp [huS, hyS]
      · simp only [huS, ite_false]
        split_ifs
        · exact hα_nn S hS
        · exact le_rfl
    have h1 : k * (∑ y ∈ outBoundary G T, w y) ≤
        ∑ y ∈ outBoundary G T, (∑ S ∈ ℱ, if y ∈ outBoundary G S then α S else 0) * w y := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hpt y hy) (hw y)
    have h2 : ∑ y ∈ outBoundary G T, (∑ S ∈ ℱ, if y ∈ outBoundary G S then α S else 0) * w y =
        ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G T ∩ outBoundary G S, w y) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.mul_sum, show outBoundary G T ∩ outBoundary G S =
          (outBoundary G T).filter (fun y => y ∈ outBoundary G S) by ext y; simp,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have h3 : ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G T ∩ outBoundary G S, w y) ≤
        ∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y) := by
      refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (hα_nn S hS)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun y _ _ => hw y
    linarith only [h1, h2, h3]
  have hwT_dom : k * (∑ y ∈ T, w y) ≤ ∑ S ∈ ℱ, α S * (∑ y ∈ S, w y) := by
    have h1 : k * (∑ y ∈ T, w y) ≤
        ∑ y ∈ T, (∑ S ∈ ℱ, if y ∈ S then α S else 0) * w y := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_right (hcov_T y hy) (hw y)
    have h2 : ∑ y ∈ T, (∑ S ∈ ℱ, if y ∈ S then α S else 0) * w y =
        ∑ S ∈ ℱ, α S * (∑ y ∈ S, w y) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hfilt : T.filter (fun y => y ∈ S) = S := by
        ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hy => hsubT S hS hy
      calc ∑ y ∈ T, (if y ∈ S then α S else 0) * w y
          = ∑ y ∈ T, if y ∈ S then α S * w y else 0 :=
              Finset.sum_congr rfl fun y _ => by
                by_cases hy : y ∈ S <;> simp only [hy, ite_true, ite_false, zero_mul]
        _ = ∑ y ∈ T.filter (fun y => y ∈ S), α S * w y := (Finset.sum_filter _ _).symm
        _ = ∑ y ∈ S, α S * w y := by rw [hfilt]
        _ = α S * ∑ y ∈ S, w y := (Finset.mul_sum _ _ _).symm
    linarith only [h1, h2]
  have hT_lt : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T, w y <
      (∑ y ∈ T, w y) + (q : ℝ) * (∑ y ∈ outBoundary G T, w y) := by
    have hcl_sub : closedOut G T ⊆ DATG.Core.GaloisResidual.reachBall G q T := by
      rw [← DATG.Core.GaloisResidual.reachBall_one_eq_closedOut]
      intro y hy; rcases DATG.Core.GaloisResidual.mem_reachBall.mp hy with ⟨x, hx, m, hm, hwalk⟩
      exact DATG.Core.GaloisResidual.mem_reachBall.mpr ⟨x, hx, m, by omega, hwalk⟩
    have hsplit : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T, w y =
        (∑ y ∈ closedOut G T, w y) + ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \ closedOut G T, w y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hcl_sub]
    have hcl_eq := sum_closedOut_eq_add_outBoundary_real G w T
    linarith only [hsplit, hcl_eq, hcontract_T]
  have hrhs_eq : ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ closedOut G S, w y) -
      ((q : ℝ) - 1) * (∑ y ∈ S, w y)) =
      (∑ S ∈ ℱ, α S * (∑ y ∈ S, w y)) +
        (q : ℝ) * (∑ S ∈ ℱ, α S * (∑ y ∈ outBoundary G S, w y)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sum_closedOut_eq_add_outBoundary_real G w S]; ring
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  refine ⟨hbd_dom, ?_⟩
  rw [hrhs_eq]
  have hmul_lt := mul_lt_mul_of_pos_left hT_lt hk
  nlinarith only [hmul_lt, hwT_dom, hbd_dom, hq_nn]

/-- **Hypothesis-Free Integer Subset Dominance (Primary `ℕ`-Weighted Version, Drops `hTne`/`hTprop`):**
Clean primary version of `shearer_polymatroid_proper_subset_dominance` without the unused
`T.Nonempty` and `T ≠ Finset.univ` hypotheses (for all `q ≥ 1`). -/
theorem shearer_polymatroid_subset_dominance {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 1 ≤ q) (w : V → ℕ)
    {T : Finset V}
    (hcontract_T : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \ closedOut G T, w y <
      (q - 1) * weightedExpansion G w T)
    (ℱ : Finset (Finset V)) (α : Finset V → ℝ) {k : ℝ} (hk : 0 < k)
    (hsubT : ∀ S ∈ ℱ, S ⊆ T)
    (hα_nn : ∀ S ∈ ℱ, 0 ≤ α S)
    (hcov_T : ∀ v ∈ T, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) :
    k * (weightedExpansion G w T : ℝ) ≤ ∑ S ∈ ℱ, α S * (weightedExpansion G w S : ℝ) ∧
    k * ((DATG.Core.MatroidIntersection.reachBallPolymatroid G q w).rank T : ℝ) <
      ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ closedOut G S, w y : ℝ) -
        ((q : ℝ) - 1) * (∑ y ∈ S, w y : ℝ)) := by
  have hcontract_R : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \ closedOut G T, (w y : ℝ) <
      ((q : ℝ) - 1) * ∑ y ∈ outBoundary G T, (w y : ℝ) := by
    have h0 : ((∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \ closedOut G T, w y : ℕ) : ℝ) <
        (((q - 1) * weightedExpansion G w T : ℕ) : ℝ) := by exact_mod_cast hcontract_T
    rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one, weightedExpansion] at h0
    simpa only [Nat.cast_sum] using h0
  have hmain := shearer_polymatroid_subset_dominance_real hq (fun v => Nat.cast_nonneg (w v))
    hcontract_R ℱ α hk hsubT hα_nn hcov_T
  simpa only [weightedExpansion, DATG.Core.MatroidIntersection.reachBallPolymatroid, Nat.cast_sum] using hmain

/-- **Helium B1 Theorem 1 (Part 3 — Proper-Subset Dominance, Backward-Compatible Wrapper):**
Even when restricting `(ℱ, α)` to subsets `S ⊆ T` covering a single proper nonempty subset `T ⊂ V`
at multiplicity `k > 0`, `hcontract(T)` alone strictly implies
`k * w(T^{+q}) < ∑_{S ∈ ℱ} α S * (q * w(S⁺) - (q - 1) * w(S))`.
Delegates directly to the hypothesis-free primary theorem `shearer_polymatroid_subset_dominance`. -/
theorem shearer_polymatroid_proper_subset_dominance {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (w : V → ℕ)
    {T : Finset V} (_hTne : T.Nonempty) (_hTprop : T ≠ Finset.univ)
    (hcontract_T : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q T \ closedOut G T, w y < (q - 1) * weightedExpansion G w T)
    (ℱ : Finset (Finset V)) (α : Finset V → ℝ) {k : ℝ} (hk : 0 < k)
    (hsubT : ∀ S ∈ ℱ, S ⊆ T)
    (hα_nn : ∀ S ∈ ℱ, 0 ≤ α S)
    (hcov_T : ∀ v ∈ T, k ≤ ∑ S ∈ ℱ, if v ∈ S then α S else 0) :
    k * (weightedExpansion G w T : ℝ) ≤ ∑ S ∈ ℱ, α S * (weightedExpansion G w S : ℝ) ∧
    k * ((DATG.Core.MatroidIntersection.reachBallPolymatroid G q w).rank T : ℝ) <
      ∑ S ∈ ℱ, α S * ((q : ℝ) * (∑ y ∈ closedOut G S, w y : ℝ) -
        ((q : ℝ) - 1) * (∑ y ∈ S, w y : ℝ)) :=
  shearer_polymatroid_subset_dominance (by omega) w hcontract_T ℱ α hk hsubT hα_nn hcov_T

/-- **Columnwise Minimax / Farkas Alternative for Real `hcontract` (Paper 4 / Helium B1):**
On any finite digraph `G` with `|V| ≥ 2` and any `q : ℕ`, there is NO nonnegative real weight
`w : V → ℝ` satisfying strict real shell contraction `w(S^{+q} \ S⁺) < (q - 1) * w(S⁺ \ S)` on
every nonempty proper subset `S ⊂ V` **if and only if** there exists a probability distribution
`α` on nonempty proper subsets whose columnwise indicator sums satisfy
`(q - 1) * ∑_{S : y ∈ ∂⁺S} α S ≤ ∑_{S : y ∈ S^{+q} \ S⁺} α S` at every vertex `y : V`. -/
theorem hcontract_real_infeasible_iff_exists_columnwise_dual {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (q : ℕ) (hcard : 2 ≤ Fintype.card V) :
    let P : Finset (Finset V) := Finset.univ.filter fun S : Finset V => S.Nonempty ∧ S ≠ Finset.univ
    (¬ ∃ w : V → ℝ, (∀ v : V, 0 ≤ w v) ∧
      ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
        ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y <
          ((q : ℝ) - 1) * ∑ y ∈ outBoundary G S, w y) ↔
    (∃ α : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ α S) ∧
      (∑ S ∈ P, α S = 1) ∧
      ∀ y : V,
        ((q : ℝ) - 1) * (∑ S ∈ P, if y ∈ outBoundary G S then α S else 0) ≤
          ∑ S ∈ P, if y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S then α S else 0) := by
  dsimp only
  let P : Finset (Finset V) := Finset.univ.filter fun S : Finset V => S.Nonempty ∧ S ≠ Finset.univ
  have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let R := {S : Finset V // S.Nonempty ∧ S ≠ Finset.univ}
  have hRne : Nonempty R := by
    obtain ⟨v₀⟩ := hVne
    have hne_univ : ({v₀} : Finset V) ≠ Finset.univ := by
      intro h
      have hc := congr_arg Finset.card h
      rw [Finset.card_singleton, Finset.card_univ] at hc
      omega
    exact ⟨⟨{v₀}, Finset.singleton_nonempty v₀, hne_univ⟩⟩
  let M : R → V → ℝ := fun S y =>
    ((q : ℝ) - 1) * (if y ∈ outBoundary G S.1 then (1 : ℝ) else 0) -
      (if y ∈ DATG.Core.GaloisResidual.reachBall G q S.1 \ closedOut G S.1 then (1 : ℝ) else 0)
  have hmatVec : ∀ (w : V → ℝ) (S : R),
      DATG.Core.DPCG.matVec M w S =
        ((q : ℝ) - 1) * (∑ y ∈ outBoundary G S.1, w y) -
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S.1 \ closedOut G S.1, w y := by
    intro w S
    unfold DATG.Core.DPCG.matVec
    have h1 : ∀ y : V, M S y * w y =
        ((q : ℝ) - 1) * (if y ∈ outBoundary G S.1 then w y else 0) -
        (if y ∈ DATG.Core.GaloisResidual.reachBall G q S.1 \ closedOut G S.1 then w y else 0) :=
      fun y => by dsimp only [M]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    · congr 2; ext y; simp
    · congr 1; ext y; simp
  constructor
  · intro hno
    obtain ⟨x, y, hxy⟩ := DATG.Core.DPCG.exists_saddle_point M
    by_cases hpos : 0 < DATG.Core.DPCG.rowMin M x
    · exfalso
      apply hno
      refine ⟨x.toFun, x.nonneg, fun S hSne hSprop => ?_⟩
      have hle := DATG.Core.DPCG.rowMin_le M x ⟨S, hSne, hSprop⟩
      have hlt : 0 < DATG.Core.DPCG.matVec M x ⟨S, hSne, hSprop⟩ := lt_of_lt_of_le hpos hle
      rw [hmatVec x ⟨S, hSne, hSprop⟩] at hlt
      linarith
    · have hcol_le : DATG.Core.DPCG.colMax M y ≤ 0 := by linarith
      let α : Finset V → ℝ := fun S =>
        if h : S.Nonempty ∧ S ≠ Finset.univ then y ⟨S, h⟩ else 0
      have hα_nn : ∀ S : Finset V, 0 ≤ α S := fun S => by
        dsimp only [α]; split_ifs with h
        · exact y.nonneg ⟨S, h⟩
        · exact le_rfl
      have hsum1 : ∑ S ∈ P, α S = 1 := by
        have h1 : ∑ S ∈ P, α S = ∑ S : R, y S := by
          rw [Finset.sum_subtype P (p := fun S => S.Nonempty ∧ S ≠ Finset.univ)
            (fun S => by simp [P])]
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only [α]; rw [dite_eq_left S.2]
        rw [h1, y.sum_eq_one]
      refine ⟨α, hα_nn, hsum1, fun v => ?_⟩
      have hv_le : DATG.Core.DPCG.matTVec M y v ≤ 0 :=
        (DATG.Core.DPCG.le_colMax M y v).trans hcol_le
      unfold DATG.Core.DPCG.matTVec at hv_le
      dsimp only [M] at hv_le
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hv_le
      have hleft : ∑ S : R, (if v ∈ outBoundary G S.1 then (1 : ℝ) else 0) * y S =
          ∑ S ∈ P, if v ∈ outBoundary G S then α S else 0 := by
        rw [Finset.sum_subtype P (p := fun S => S.Nonempty ∧ S ≠ Finset.univ)
          (fun S => by simp [P])]
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp only [α]; rw [dite_eq_left S.2]; split_ifs <;> ring
      have hright : ∑ S : R, (if v ∈ DATG.Core.GaloisResidual.reachBall G q S.1 \ closedOut G S.1
          then (1 : ℝ) else 0) * y S =
          ∑ S ∈ P, if v ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S then α S else 0 := by
        rw [Finset.sum_subtype P (p := fun S => S.Nonempty ∧ S ≠ Finset.univ)
          (fun S => by simp [P])]
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp only [α]; rw [dite_eq_left S.2]; split_ifs <;> ring
      rw [hleft, hright] at hv_le
      linarith
  · rintro ⟨α, hα_nn, hα_sum, hcol⟩ ⟨w, hw_nn, hw_con⟩
    have hpos_sum : 0 < ∑ S ∈ P, α S *
        (((q : ℝ) - 1) * (∑ y ∈ outBoundary G S, w y) -
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y) := by
      have hterm_pos : ∀ S ∈ P, 0 < ((q : ℝ) - 1) * (∑ y ∈ outBoundary G S, w y) -
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y := by
        intro S hS
        have hSp : S.Nonempty ∧ S ≠ Finset.univ := (Finset.mem_filter.mp hS).2
        linarith only [hw_con S hSp.1 hSp.2]
      have hex : ∃ S₀ ∈ P, 0 < α S₀ := by
        by_contra hall; push Not at hall
        have hle : ∑ S ∈ P, α S ≤ 0 := Finset.sum_nonpos hall
        linarith only [hα_sum, hle]
      obtain ⟨S₀, hS₀, hα0⟩ := hex
      exact lt_of_lt_of_le (mul_pos hα0 (hterm_pos S₀ hS₀))
        (Finset.single_le_sum (fun S hS => mul_nonneg (hα_nn S) (le_of_lt (hterm_pos S hS))) hS₀)
    have hswap : ∑ S ∈ P, α S *
        (((q : ℝ) - 1) * (∑ y ∈ outBoundary G S, w y) -
          ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y) =
        ∑ y : V, w y *
          (((q : ℝ) - 1) * (∑ S ∈ P, if y ∈ outBoundary G S then α S else 0) -
            ∑ S ∈ P, if y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S then α S else 0) := by
      have h1 : ∀ S ∈ P, α S *
          (((q : ℝ) - 1) * (∑ y ∈ outBoundary G S, w y) -
            ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y) =
          ∑ y : V, w y *
            (((q : ℝ) - 1) * (if y ∈ outBoundary G S then α S else 0) -
              (if y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S then α S else 0)) := by
        intro S _
        have hs1 : ∑ y ∈ outBoundary G S, w y = ∑ y : V, if y ∈ outBoundary G S then w y else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext y; simp
        have hs2 : ∑ y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S, w y =
            ∑ y : V, if y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S then w y else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext y; simp
        rw [hs1, hs2, mul_sub, ← mul_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hnonpos : ∑ y : V, w y *
        (((q : ℝ) - 1) * (∑ S ∈ P, if y ∈ outBoundary G S then α S else 0) -
          ∑ S ∈ P, if y ∈ DATG.Core.GaloisResidual.reachBall G q S \ closedOut G S then α S else 0) ≤ 0 :=
      Finset.sum_nonpos fun y _ =>
        mul_nonpos_of_nonneg_of_nonpos (hw_nn y) (sub_nonpos.mpr (hcol y))
    linarith only [hpos_sum, hswap, hnonpos]

end HeliumB1Vacuity

/-! ## Section 5: Neon #36 Theorem 2A — Exact Replacement-LP Closed Forms on `I(qd + 1, d)` & Equality-Shore Rigidity -/

section Neon36Theorem2A

open DATG.Core.Coverage
open DATG.Core.SignedSupport
open DATG.Core.MeasuredStability
open DATG.Targets.CH.SignedInverseAndStability

private lemma minReplacementCost_eq_of_primal_dual {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {K : Finset V} {w z lam : V → ℝ} {v : ℝ}
    (hz : IsReplacement M K w z)
    (hlam : IsShoreDualPacking M K lam)
    (hz_val : ∑ i ∈ K, z i = v)
    (hlam_val : ∑ i ∈ K, lam i * (∑ j ∈ Kᶜ, M i j * w j) = v) :
    minReplacementCost M K w = v := by
  have hweak : ∀ z' : V → ℝ, IsReplacement M K w z' → v ≤ ∑ i ∈ K, z' i := by
    intro z' hz'
    rw [← hlam_val]
    calc ∑ i ∈ K, lam i * (∑ j ∈ Kᶜ, M i j * w j)
        ≤ ∑ i ∈ K, lam i * (∑ j ∈ K, M i j * z' j) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz'.2 i hi) (hlam.1 i hi)
      _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lam i) * z' j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ K, 1 * z' j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlam.2 j hj) (hz'.1 j hj)
      _ = ∑ j ∈ K, z' j := by simp
  let S : Set ℝ := {s : ℝ | ∃ z' : V → ℝ, IsReplacement M K w z' ∧ s = ∑ i ∈ K, z' i}
  have hSne : S.Nonempty := ⟨v, z, hz, hz_val.symm⟩
  have hSbdd : BddBelow S := ⟨v, by rintro _ ⟨z', hz', rfl⟩; exact hweak z' hz'⟩
  apply le_antisymm
  · exact csInf_le hSbdd ⟨z, hz, hz_val.symm⟩
  · refine le_csInf hSne ?_
    rintro _ ⟨z', hz', rfl⟩
    exact hweak z' hz'

private lemma cyclicIntervalDigraph_adj_iff {m d : ℕ} (i j : Fin m) :
    (cyclicIntervalDigraph m d).adj i j ↔
      (i.val < j.val ∧ j.val - i.val ≤ d) ∨ (j.val < i.val ∧ j.val + m - i.val ≤ d) := by
  change (1 ≤ cycDist m i j ∧ cycDist m i j ≤ d) ↔ _
  unfold cycDist
  have hi := i.isLt; have hj := j.isLt
  by_cases hlt : i.val < j.val
  · have hmod : (j.val + m - i.val) % m = j.val - i.val := by
      rw [show j.val + m - i.val = (j.val - i.val) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]; omega
  · by_cases heq : i.val = j.val
    · have hmod : (j.val + m - i.val) % m = 0 := by rw [show j.val + m - i.val = m by omega, Nat.mod_self]
      rw [hmod]; omega
    · have hji : j.val < i.val := by omega
      have hmod : (j.val + m - i.val) % m = j.val + m - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega

private lemma sum_chLoadMat_compl_ones {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (q : ℕ) {K : Finset V} {i : V} (hi : i ∈ K) :
    ∑ j ∈ Kᶜ, chLoadMat D q i j * (1 : ℝ) = (q : ℝ) * ((Kᶜ.filter fun j => D.adj i j).card : ℝ) := by
  have hterm : ∀ j ∈ Kᶜ, chLoadMat D q i j * (1 : ℝ) = if D.adj i j then (q : ℝ) else 0 := by
    intro j hj
    have hne : i ≠ j := fun h => by subst h; exact (Finset.mem_compl.mp hj) hi
    simp only [mul_one, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, hne, ite_false, zero_add]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma chLoadMat_apply_ne {V : Type*} [DecidableEq V]
    (D : Digraph V) (q : ℕ) {i j : V} (hne : i ≠ j) :
    chLoadMat D q i j = if D.adj i j then (q : ℝ) else 0 := by
  simp only [chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, hne, ite_false, zero_add]
  split_ifs <;> ring

private lemma cyclicIntervalDigraph_outDeg {m d : ℕ} (hd : d < m) (i : Fin m) :
    (Finset.univ.filter fun j : Fin m => (cyclicIntervalDigraph m d).adj i j).card = d := by
  have hset : (Finset.univ.filter fun j : Fin m => (cyclicIntervalDigraph m d).adj i j) =
      (Finset.Icc 1 d).image (cycShift i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc]
    change (1 ≤ cycDist m i j ∧ cycDist m i j ≤ d) ↔ _
    constructor
    · intro ⟨h1, h2⟩; exact ⟨cycDist m i j, ⟨h1, h2⟩, cycShift_cycDist i j⟩
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]; exact ⟨h1, h2⟩
  rw [hset, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro s hs t ht heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hs ht
    exact (cycShift_cycShift_eq_iff i (by omega) (by omega)).mp heq

/-- **Neon #36 Theorem 2A (Parts 1–3 — Exact Replacement-LP Closed Forms on `I(qd + 1, d)`):**
For all `q ≥ 3` and `d ≥ 1`, on `G = cyclicIntervalDigraph (q * d + 1) d` with load matrix
`M = chLoadMat G q` and uniform weight `w = fun _ => 1`:
1. **Forward-ball deletion (`F = B_k(0)`, `K = B_k(0)ᶜ`, `0 ≤ k ≤ q - 1`):**
   `minReplacementCost M B_kᶜ 1 = if k = 0 ∧ d = 1 then q else if k = 0 then 2 - 1 / q else q * d`,
   always `≥ |B_k| = k * d + 1`, with equality iff `k = q - 1 ∧ d = 1`.
2. **Forward-ball retention (`K = B_k(0)`, `F = B_k(0)ᶜ`, `0 ≤ k ≤ q - 1`):**
   `minReplacementCost M B_k 1 = q * d ≥ |B_kᶜ| = (q - k) * d`, with equality iff `k = 0`.
3. **Cooperative shortest `(q + 1)`-cycle shore (`C = {0, d, 2d, ..., qd}`):**
   `minReplacementCost M C 1 = q * (d - 1) = |Cᶜ|`, AND for every `d ≥ 2`, every vertex `x` with
   `1 ≤ x.val ≤ d - 1` lies in `Cᶜ` and is a **double receiver** receiving arcs from BOTH `0 ∈ C`
   and `qd ∈ C`. -/
theorem circulant_replacement_lp_closed_form {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) :
    let G := cyclicIntervalDigraph (q * d + 1) d
    let M := chLoadMat G q
    let ones : Fin (q * d + 1) → ℝ := fun _ => 1
    let v0 : Fin (q * d + 1) := ⟨0, by omega⟩
    let B : ℕ → Finset (Fin (q * d + 1)) := fun k => cycInterval (q * d + 1) v0 (k * d + 1)
    let C : Finset (Fin (q * d + 1)) :=
      Finset.univ.image fun t : Fin (q + 1) =>
        ⟨t.val * d, Nat.lt_succ_of_le (Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp t.isLt))⟩
    (∀ k : ℕ, k ≤ q - 1 →
      let expected : ℝ := if k = 0 ∧ d = 1 then (q : ℝ) else if k = 0 then 2 - 1 / (q : ℝ) else (q * d : ℝ)
      minReplacementCost M (B k)ᶜ ones = expected ∧
      ((B k).card : ℝ) ≤ expected ∧
      (expected = ((B k).card : ℝ) ↔ k = q - 1 ∧ d = 1)) ∧
    (∀ k : ℕ, k ≤ q - 1 →
      minReplacementCost M (B k) ones = (q * d : ℝ) ∧
      ((B k)ᶜ.card : ℝ) ≤ (q * d : ℝ) ∧
      ((q * d : ℝ) = ((B k)ᶜ.card : ℝ) ↔ k = 0)) ∧
    (minReplacementCost M C ones = ((q * (d - 1) : ℕ) : ℝ) ∧
      Cᶜ.card = q * (d - 1) ∧
      (2 ≤ d → ∀ x : Fin (q * d + 1), 1 ≤ x.val → x.val ≤ d - 1 →
        x ∈ Cᶜ ∧ G.adj v0 x ∧ G.adj ⟨q * d, by omega⟩ x ∧
        v0 ∈ C ∧ (⟨q * d, by omega⟩ : Fin (q * d + 1)) ∈ C)) := by
  dsimp only
  set m := q * d + 1 with hm
  set G := cyclicIntervalDigraph m d
  set M := chLoadMat G q
  have hM_diag : ∀ i, M i i = 1 := chLoadMat_diag G q
  have hM_ne : ∀ {i j}, i ≠ j → M i j = if G.adj i j then (q : ℝ) else 0 :=
    fun h => chLoadMat_apply_ne G q h
  let ones : Fin m → ℝ := fun _ => 1
  let v0 : Fin m := ⟨0, by omega⟩
  let B : ℕ → Finset (Fin m) := fun k => cycInterval m v0 (k * d + 1)
  let C : Finset (Fin m) :=
    Finset.univ.image fun t : Fin (q + 1) =>
      ⟨t.val * d, by rw [hm]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp t.isLt))⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hd_lt_m : d < m := by nlinarith [hm]
  have hmem_B : ∀ (k : ℕ), k ≤ q - 1 → ∀ x : Fin m, x ∈ B k ↔ x.val ≤ k * d := by
    intro k hk x
    have hk1 : k + 1 ≤ q := by omega
    have hlen : k * d + 1 ≤ m := by nlinarith [hm, hk1]
    rw [show x ∈ B k ↔ cycDist m v0 x < k * d + 1 from mem_cycInterval_iff v0 x hlen]
    have hdist : cycDist m v0 x = x.val := by
      unfold cycDist; simp [v0, Nat.mod_eq_of_lt x.isLt]
    rw [hdist]; omega
  have hcard_B : ∀ k : ℕ, k ≤ q - 1 → (B k).card = k * d + 1 := fun k hk =>
    card_cycInterval v0 (by have hk1 : k + 1 ≤ q := (by omega); nlinarith [hm, hk1])
  have hout_le_d : ∀ (S : Finset (Fin m)) (i : Fin m), (S.filter fun j => G.adj i j).card ≤ d := fun S i => by
    calc (S.filter fun j => G.adj i j).card
        ≤ (Finset.univ.filter fun j => G.adj i j).card := Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
      _ = d := cyclicIntervalDigraph_outDeg hd_lt_m i
  -- PART 1: Forward-ball deletion `K = (B k)ᶜ`
  have hpart1 : ∀ k : ℕ, k ≤ q - 1 →
      let expected : ℝ := if k = 0 ∧ d = 1 then (q : ℝ) else if k = 0 then 2 - 1 / (q : ℝ) else (q * d : ℝ)
      minReplacementCost M (B k)ᶜ ones = expected ∧
      ((B k).card : ℝ) ≤ expected ∧
      (expected = ((B k).card : ℝ) ↔ k = q - 1 ∧ d = 1) := by
    intro k hk
    dsimp only
    have hk1 : k + 1 ≤ q := by omega
    let last : Fin m := ⟨q * d, by omega⟩
    have hlast_in : last ∈ (B k)ᶜ := by
      rw [Finset.mem_compl, hmem_B k hk]; dsimp only [last]; nlinarith [hk1]
    have hcompl_compl : ((B k)ᶜ)ᶜ = B k := compl_compl _
    by_cases hcase : k = 0 ∧ 2 ≤ d
    · -- Case 1b: `k = 0, d ≥ 2`, cost `= 2 - 1 / q`.
      rcases hcase with ⟨rfl, hd2⟩
      have hd_ne1 : ¬ (d = 1) := by omega
      simp only [hd_ne1, and_false, ↓reduceIte]
      have hqd_ge : 3 * d ≤ q * d := by nlinarith
      let v1 : Fin m := ⟨1, by omega⟩
      let vcut : Fin m := ⟨q * d - d + 1, by omega⟩
      have hv1_in : v1 ∈ (B 0)ᶜ := by rw [Finset.mem_compl, hmem_B 0 hk]; dsimp [v1]; omega
      have hvcut_in : vcut ∈ (B 0)ᶜ := by rw [Finset.mem_compl, hmem_B 0 hk]; dsimp [vcut]; omega
      have hv1_ne_last : v1 ≠ last := by intro h; have := congr_arg Fin.val h; dsimp [v1, last] at this; omega
      have hvcut_ne_last : vcut ≠ last := by intro h; have := congr_arg Fin.val h; dsimp [vcut, last] at this; omega
      have hB0_eq : B 0 = {v0} := by
        ext x; rw [hmem_B 0 hk, Finset.mem_singleton, zero_mul, Nat.le_zero]
        exact ⟨fun hx => Fin.ext hx, fun hx => by rw [hx]⟩
      let z : Fin m → ℝ := fun u => if u = last then 1 else if u = v1 then 1 - 1 / (q : ℝ) else 0
      let lam : Fin m → ℝ := fun u =>
        if u = last then 1 / (q : ℝ) else if u = vcut then 1 / (q : ℝ) - 1 / ((q : ℝ) ^ 2) else 0
      have hz_feas : IsReplacement M (B 0)ᶜ ones z := by
        refine ⟨fun i _ => ?_, fun i hi => ?_⟩
        · dsimp only [z]; split_ifs
          · linarith
          · rw [sub_nonneg, div_le_one hq_pos]; linarith
          · exact le_rfl
        · conv_lhs => rw [hcompl_compl, hB0_eq, Finset.sum_singleton]
          have hi_ne0 : i ≠ v0 := fun h => by rw [h, Finset.mem_compl, hmem_B 0 hk] at hi; exact hi (by simp [v0])
          have hi_pos : 1 ≤ i.val := Nat.pos_of_ne_zero fun h0 => hi_ne0 (Fin.ext h0)
          have hsum_z : ∑ j ∈ (B 0)ᶜ, M i j * z j = M i last * 1 + M i v1 * (1 - 1 / (q : ℝ)) := by
            have h1 : ∀ j ∈ (B 0)ᶜ, M i j * z j =
                (if j = last then M i last * 1 else 0) +
                (if j = v1 then M i v1 * (1 - 1 / (q : ℝ)) else 0) := fun j _ => by
              dsimp only [z]; by_cases h1 : j = last
              · subst h1; simp [hv1_ne_last.symm]
              · by_cases h2 : j = v1
                · subst h2; simp [hv1_ne_last]
                · simp [h1, h2]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ last _, Finset.sum_ite_eq' _ v1 _]
            simp [hlast_in, hv1_in]
          rw [hsum_z, mul_one, hM_ne hi_ne0]
          by_cases hadj0 : G.adj i v0
          · simp only [hadj0, ite_true]
            have hi_ge : q * d - d + 1 ≤ i.val := by
              rw [cyclicIntervalDigraph_adj_iff] at hadj0
              dsimp only [v0] at hadj0; omega
            by_cases hil : i = last
            · subst hil
              have hadj1 : G.adj last v1 := by
                rw [cyclicIntervalDigraph_adj_iff]; right; dsimp only [last, v1]; omega
              rw [hM_diag, hM_ne hv1_ne_last.symm]; simp only [hadj1, ite_true]
              have heq : (q : ℝ) = 1 * 1 + (q : ℝ) * (1 - 1 / (q : ℝ)) := by
                field_simp [hq_pos.ne']; ring
              linarith only [heq]
            · have hi_lt : i.val < q * d := by have := i.isLt; have : i.val ≠ q * d := fun h => hil (Fin.ext h); omega
              have hadjl : G.adj i last := by
                rw [cyclicIntervalDigraph_adj_iff]; left; dsimp only [last]; omega
              rw [hM_ne hil]; simp only [hadjl, ite_true]
              have h2_nn : 0 ≤ M i v1 * (1 - 1 / (q : ℝ)) :=
                mul_nonneg (chLoadMat_nonneg G q i v1) (by rw [sub_nonneg, div_le_one hq_pos]; linarith)
              linarith
          · simp only [hadj0, ite_false]
            exact add_nonneg (mul_nonneg (chLoadMat_nonneg G q _ _) zero_le_one)
              (mul_nonneg (chLoadMat_nonneg G q _ _) (by rw [sub_nonneg, div_le_one hq_pos]; linarith))
      have hlam_feas : IsShoreDualPacking M (B 0)ᶜ lam := by
        refine ⟨fun i _ => ?_, fun j hj => ?_⟩
        · dsimp only [lam]; split_ifs
          · positivity
          · rw [sub_nonneg]; exact div_le_div_of_nonneg_left zero_le_one hq_pos (by nlinarith)
          · exact le_rfl
        · have hsum_l : ∑ i ∈ (B 0)ᶜ, M i j * lam i =
              M last j * (1 / (q : ℝ)) + M vcut j * (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) := by
            have h1 : ∀ i ∈ (B 0)ᶜ, M i j * lam i =
                (if i = last then M last j * (1 / (q : ℝ)) else 0) +
                (if i = vcut then M vcut j * (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) else 0) := fun i _ => by
              dsimp only [lam]; by_cases h1 : i = last
              · subst h1; simp [hvcut_ne_last.symm]
              · by_cases h2 : i = vcut
                · subst h2; simp [hvcut_ne_last]
                · simp [h1, h2]
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
              Finset.sum_ite_eq' _ last _, Finset.sum_ite_eq' _ vcut _]
            simp [hlast_in, hvcut_in]
          rw [hsum_l]
          have hj_pos : 1 ≤ j.val := by rw [Finset.mem_compl, hmem_B 0 hk] at hj; omega
          by_cases hjl : j = last
          · subst hjl
            have hcl : G.adj vcut last := by rw [cyclicIntervalDigraph_adj_iff]; left; dsimp [vcut, last]; omega
            rw [hM_diag, hM_ne hvcut_ne_last]; simp only [hcl, ite_true]
            have heq1 : (1 : ℝ) * (1 / (q : ℝ)) + (q : ℝ) * (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) = 1 := by
              field_simp [hq_pos.ne']; ring
            linarith only [heq1]
          · by_cases hjc : j = vcut
            · subst hjc
              have hnlc : ¬ G.adj last vcut := by
                rw [cyclicIntervalDigraph_adj_iff]; dsimp [last, vcut]; push Not; constructor <;> intro <;> omega
              rw [hM_ne hvcut_ne_last.symm, hM_diag]; simp only [hnlc, ite_false]
              have hq1 : 1 / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by linarith)
              have hq2 : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := by positivity
              linarith
            · rw [hM_ne (Ne.symm hjl), hM_ne (Ne.symm hjc)]
              by_cases hal : G.adj last j
              · have hnac : ¬ G.adj vcut j := by
                  rw [cyclicIntervalDigraph_adj_iff] at hal ⊢
                  dsimp [last, vcut] at hal ⊢
                  have hj_le : j.val ≤ d - 1 := by omega
                  push Not; constructor <;> intro <;> omega
                simp only [hal, hnac, ite_true, ite_false]; field_simp [hq_pos.ne']; linarith
              · simp only [hal, ite_false]; split_ifs
                · have h1 : (q : ℝ) * (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) = 1 - 1 / (q : ℝ) := by
                    field_simp [hq_pos.ne']
                  have h2 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
                  rw [zero_mul, zero_add, h1]; linarith only [h2]
                · norm_num
      have hz_val : ∑ i ∈ (B 0)ᶜ, z i = 2 - 1 / (q : ℝ) := by
        have h1 : ∀ i ∈ (B 0)ᶜ, z i = (if i = last then (1 : ℝ) else 0) +
            (if i = v1 then 1 - 1 / (q : ℝ) else 0) := fun i _ => by
          dsimp only [z]; by_cases h1 : i = last
          · subst h1; simp [hv1_ne_last.symm]
          · by_cases h2 : i = v1
            · subst h2; simp [hv1_ne_last]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
          Finset.sum_ite_eq' _ last _, Finset.sum_ite_eq' _ v1 _]
        simp only [hlast_in, hv1_in, ite_true]; ring
      have hlam_val : ∑ i ∈ (B 0)ᶜ, lam i * (∑ j ∈ ((B 0)ᶜ)ᶜ, M i j * ones j) = 2 - 1 / (q : ℝ) := by
        have h1 : ∀ i ∈ (B 0)ᶜ, lam i * (∑ j ∈ ((B 0)ᶜ)ᶜ, M i j * ones j) =
            (if i = last then (1 / (q : ℝ)) * (M last v0) else 0) +
            (if i = vcut then (1 / (q : ℝ) - 1 / (q : ℝ) ^ 2) * (M vcut v0) else 0) := fun i _ => by
          rw [hcompl_compl, hB0_eq, Finset.sum_singleton]; dsimp only [lam, ones]
          by_cases h1 : i = last
          · subst h1; simp [hvcut_ne_last.symm]
          · by_cases h2 : i = vcut
            · subst h2; simp [hvcut_ne_last]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
          Finset.sum_ite_eq' _ last _, Finset.sum_ite_eq' _ vcut _]
        simp only [hlast_in, hvcut_in, ite_true]
        have hl0 : G.adj last v0 := by rw [cyclicIntervalDigraph_adj_iff]; right; dsimp [last, v0]; omega
        have hc0 : G.adj vcut v0 := by rw [cyclicIntervalDigraph_adj_iff]; right; dsimp [vcut, v0]; omega
        have hne_l0 : last ≠ v0 := by intro h; have := congr_arg Fin.val h; dsimp [last, v0] at this; omega
        have hne_c0 : vcut ≠ v0 := by intro h; have := congr_arg Fin.val h; dsimp [vcut, v0] at this; omega
        rw [hM_ne hne_l0, hM_ne hne_c0]; simp only [hl0, hc0, ite_true]
        field_simp [hq_pos.ne']; ring
      have hcost := minReplacementCost_eq_of_primal_dual hz_feas hlam_feas hz_val hlam_val
      have hcard0 : ((B 0).card : ℝ) = 1 := by rw [hcard_B 0 hk]; norm_num
      have hlt : (1 : ℝ) < 2 - 1 / (q : ℝ) := by
        have : 1 / (q : ℝ) < 1 := by rw [div_lt_one hq_pos]; linarith
        linarith
      refine ⟨hcost, by rw [hcard0]; exact hlt.le, ?_⟩
      rw [hcard0]; constructor
      · intro heq; linarith
      · intro hf; exact hf.elim
    · -- Case 1a: `1 ≤ k` OR `k = 0 ∧ d = 1`, cost `= q * d`!
      have hexp_eq : (if k = 0 ∧ d = 1 then (q : ℝ) else if k = 0 then 2 - 1 / (q : ℝ) else (q * d : ℝ)) =
          (q : ℝ) * (d : ℝ) := by
        by_cases hk0 : k = 0
        · have hd1 : d = 1 := by omega
          simp [hk0, hd1]
        · simp [hk0]
      rw [hexp_eq]
      let z : Fin m → ℝ := fun u => if u = last then (q : ℝ) * (d : ℝ) else 0
      let lam : Fin m → ℝ := fun u => if u = last then 1 else 0
      have hlast_out : ((B k).filter fun j => G.adj last j).card = d := by
        have hsub : Finset.univ.filter (fun j : Fin m => G.adj last j) ⊆ B k := by
          intro j hj
          have hadj := (Finset.mem_filter.mp hj).2
          rw [cyclicIntervalDigraph_adj_iff] at hadj
          rw [hmem_B k hk]
          dsimp only [last] at hadj
          have hjlt := j.isLt
          rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
          · omega
          · by_cases hk0 : k = 0
            · have hd1 : d = 1 := by omega
              subst hk0; subst hd1; omega
            · have hdk : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
              omega
        have heq : (B k).filter (fun j => G.adj last j) = Finset.univ.filter (fun j => G.adj last j) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          exact fun h => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        rw [heq, cyclicIntervalDigraph_outDeg hd_lt_m last]
      have hz_feas : IsReplacement M (B k)ᶜ ones z := by
        refine ⟨fun i _ => by dsimp [z]; split_ifs <;> positivity, fun i hi => ?_⟩
        rw [sum_chLoadMat_compl_ones G q hi, hcompl_compl]
        have hsum_z : ∑ j ∈ (B k)ᶜ, M i j * z j = M i last * ((q : ℝ) * (d : ℝ)) := by
          have h1 : ∀ j ∈ (B k)ᶜ, M i j * z j = if j = last then M i last * ((q : ℝ) * (d : ℝ)) else 0 :=
            fun j _ => by dsimp [z]; split_ifs with h <;> simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ last _]; simp [hlast_in]
        rw [hsum_z]
        by_cases hil : i = last
        · subst hil; rw [hlast_out, hM_diag, one_mul]
        · rw [hM_ne hil]
          by_cases hadj : G.adj i last
          · simp only [hadj, ite_true]
            have hle_d : (((B k).filter fun j => G.adj i j).card : ℝ) ≤ (d : ℝ) := by
              exact_mod_cast hout_le_d (B k) i
            have h1 : (q : ℝ) * (((B k).filter fun j => G.adj i j).card : ℝ) ≤ (q : ℝ) * (d : ℝ) :=
              mul_le_mul_of_nonneg_left hle_d hq_pos.le
            have h2 : (q : ℝ) * (d : ℝ) ≤ (q : ℝ) * ((q : ℝ) * (d : ℝ)) := by
              have hqd_nn : (0 : ℝ) ≤ (q : ℝ) * (d : ℝ) := by positivity
              nlinarith only [hq_ge3, hqd_nn]
            linarith only [h1, h2]
          · simp only [hadj, ite_false, zero_mul]
            have hemp : (B k).filter (fun j => G.adj i j) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro j hj hadj_ij
              rw [hmem_B k hk] at hj
              have hi_gt : k * d < i.val := by rw [Finset.mem_compl, hmem_B k hk] at hi; omega
              have hi_lt : i.val < q * d := by
                have := i.isLt; have : i.val ≠ q * d := fun h => hil (Fin.ext h); omega
              have hnot_l : q * d - i.val > d := by
                rw [cyclicIntervalDigraph_adj_iff] at hadj; dsimp [last] at hadj; omega
              rw [cyclicIntervalDigraph_adj_iff] at hadj_ij
              rcases hadj_ij with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
            rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
      have hlam_feas : IsShoreDualPacking M (B k)ᶜ lam := by
        refine ⟨fun i _ => by dsimp [lam]; split_ifs <;> norm_num, fun j hj => ?_⟩
        have hsum_l : ∑ i ∈ (B k)ᶜ, M i j * lam i = M last j := by
          have h1 : ∀ i ∈ (B k)ᶜ, M i j * lam i = if i = last then M last j else 0 :=
            fun i _ => by dsimp [lam]; split_ifs with h <;> simp [h]
          rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ last _]; simp [hlast_in]
        rw [hsum_l]
        by_cases hjl : j = last
        · subst hjl; rw [hM_diag]
        · rw [hM_ne (Ne.symm hjl)]
          have hna : ¬ G.adj last j := by
            intro hadj
            have hj_gt : k * d < j.val := by rw [Finset.mem_compl, hmem_B k hk] at hj; omega
            rw [cyclicIntervalDigraph_adj_iff] at hadj; dsimp [last] at hadj
            have hj_lt := j.isLt
            rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩
            · omega
            · by_cases hk0 : k = 0
              · have hd1 : d = 1 := by omega
                subst hk0; subst hd1; omega
              · have hdk : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
                omega
          simp only [hna, ite_false]; norm_num
      have hz_val : ∑ i ∈ (B k)ᶜ, z i = (q : ℝ) * (d : ℝ) := by
        dsimp [z]; rw [Finset.sum_ite_eq' _ last _]; simp [hlast_in]
      have hlam_val : ∑ i ∈ (B k)ᶜ, lam i * (∑ j ∈ ((B k)ᶜ)ᶜ, M i j * ones j) = (q : ℝ) * (d : ℝ) := by
        have h1 : ∀ i ∈ (B k)ᶜ, lam i * (∑ j ∈ ((B k)ᶜ)ᶜ, M i j * ones j) =
            if i = last then ∑ j ∈ ((B k)ᶜ)ᶜ, M last j * ones j else 0 := fun i _ => by
          dsimp [lam]; split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ last _]
        simp only [hlast_in, ite_true]
        rw [sum_chLoadMat_compl_ones G q hlast_in, hcompl_compl, hlast_out]
      have hcost := minReplacementCost_eq_of_primal_dual hz_feas hlam_feas hz_val hlam_val
      have hcard_eq : ((B k).card : ℝ) = (k : ℝ) * (d : ℝ) + 1 := by
        rw [hcard_B k hk]; push_cast; rfl
      have hle_nat : k * d + 1 ≤ q * d := by nlinarith [hk1, hd]
      refine ⟨hcost, by rw [hcard_eq]; exact_mod_cast hle_nat, ?_⟩
      rw [hcard_eq]
      constructor
      · intro heq
        have heq_nat : q * d = k * d + 1 := by exact_mod_cast heq
        have hdiff : (q - k) * d = 1 := by
          have : (q - k) * d + k * d = q * d := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
          omega
        rcases mul_eq_one.mp hdiff with ⟨hqk, hd1⟩
        exact ⟨by omega, hd1⟩
      · rintro ⟨rfl, rfl⟩; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; ring
  -- PART 2: Forward-ball retention `K = B k`
  have hpart2 : ∀ k : ℕ, k ≤ q - 1 →
      minReplacementCost M (B k) ones = (q * d : ℝ) ∧
      ((B k)ᶜ.card : ℝ) ≤ (q * d : ℝ) ∧
      ((q * d : ℝ) = ((B k)ᶜ.card : ℝ) ↔ k = 0) := by
    intro k hk
    have hk1 : k + 1 ≤ q := by omega
    have hqd_ge : k * d + d ≤ q * d := by nlinarith [hk1, hd]
    let endK : Fin m := ⟨k * d, by omega⟩
    have hendK_in : endK ∈ B k := by rw [hmem_B k hk]
    let z : Fin m → ℝ := fun u => if u = endK then (q : ℝ) * (d : ℝ) else 0
    let lam : Fin m → ℝ := fun u => if u = endK then 1 else 0
    have hendK_out : ((B k)ᶜ.filter fun j => G.adj endK j).card = d := by
      have hsub : Finset.univ.filter (fun j : Fin m => G.adj endK j) ⊆ (B k)ᶜ := by
        intro j hj
        have hadj := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_compl, hmem_B k hk]
        rw [cyclicIntervalDigraph_adj_iff] at hadj; dsimp [endK] at hadj
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      have heq : (B k)ᶜ.filter (fun j => G.adj endK j) = Finset.univ.filter (fun j => G.adj endK j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact fun h => hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      rw [heq, cyclicIntervalDigraph_outDeg hd_lt_m endK]
    have hz_feas : IsReplacement M (B k) ones z := by
      refine ⟨fun i _ => by dsimp [z]; split_ifs <;> positivity, fun i hi => ?_⟩
      rw [sum_chLoadMat_compl_ones G q hi]
      have hsum_z : ∑ j ∈ B k, M i j * z j = M i endK * ((q : ℝ) * (d : ℝ)) := by
        have h1 : ∀ j ∈ B k, M i j * z j = if j = endK then M i endK * ((q : ℝ) * (d : ℝ)) else 0 :=
          fun j _ => by dsimp [z]; split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ endK _]; simp [hendK_in]
      rw [hsum_z]
      by_cases hie : i = endK
      · subst hie; rw [hendK_out, hM_diag, one_mul]
      · rw [hM_ne hie]
        by_cases hadj : G.adj i endK
        · simp only [hadj, ite_true]
          have hle_d : (((B k)ᶜ.filter fun j => G.adj i j).card : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast hout_le_d (B k)ᶜ i
          have h1 : (q : ℝ) * (((B k)ᶜ.filter fun j => G.adj i j).card : ℝ) ≤ (q : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hle_d hq_pos.le
          have h2 : (q : ℝ) * (d : ℝ) ≤ (q : ℝ) * ((q : ℝ) * (d : ℝ)) := by
            have hqd_nn : (0 : ℝ) ≤ (q : ℝ) * (d : ℝ) := by positivity
            nlinarith only [hq_ge3, hqd_nn]
          linarith only [h1, h2]
        · simp only [hadj, ite_false, zero_mul]
          have hemp : (B k)ᶜ.filter (fun j => G.adj i j) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro j hj hadj_ij
            have hj_gt : k * d < j.val := by rw [Finset.mem_compl, hmem_B k hk] at hj; omega
            have hi_le : i.val ≤ k * d := (hmem_B k hk i).mp hi
            have hi_lt : i.val < k * d := by
              have : i.val ≠ k * d := fun h => hie (Fin.ext h); omega
            have hnot_e : k * d - i.val > d := by
              rw [cyclicIntervalDigraph_adj_iff] at hadj; dsimp [endK] at hadj; omega
            rw [cyclicIntervalDigraph_adj_iff] at hadj_ij
            rcases hadj_ij with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
          rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hlam_feas : IsShoreDualPacking M (B k) lam := by
      refine ⟨fun i _ => by dsimp [lam]; split_ifs <;> norm_num, fun j hj => ?_⟩
      have hsum_l : ∑ i ∈ B k, M i j * lam i = M endK j := by
        have h1 : ∀ i ∈ B k, M i j * lam i = if i = endK then M endK j else 0 :=
          fun i _ => by dsimp [lam]; split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ endK _]; simp [hendK_in]
      rw [hsum_l]
      by_cases hje : j = endK
      · subst hje; rw [hM_diag]
      · rw [hM_ne (Ne.symm hje)]
        have hna : ¬ G.adj endK j := by
          intro hadj
          have hj_le : j.val ≤ k * d := (hmem_B k hk j).mp hj
          rw [cyclicIntervalDigraph_adj_iff] at hadj; dsimp [endK] at hadj
          rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
        simp only [hna, ite_false]; norm_num
    have hz_val : ∑ i ∈ B k, z i = (q : ℝ) * (d : ℝ) := by
      dsimp [z]; rw [Finset.sum_ite_eq' _ endK _]; simp [hendK_in]
    have hlam_val : ∑ i ∈ B k, lam i * (∑ j ∈ (B k)ᶜ, M i j * ones j) = (q : ℝ) * (d : ℝ) := by
      have h1 : ∀ i ∈ B k, lam i * (∑ j ∈ (B k)ᶜ, M i j * ones j) =
          if i = endK then ∑ j ∈ (B k)ᶜ, M endK j * ones j else 0 := fun i _ => by
        dsimp [lam]; split_ifs with h <;> simp [h]
      rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' _ endK _]
      simp only [hendK_in, ite_true]
      rw [sum_chLoadMat_compl_ones G q hendK_in, hendK_out]
    have hcost := minReplacementCost_eq_of_primal_dual hz_feas hlam_feas hz_val hlam_val
    have hcard_c : (B k)ᶜ.card = (q - k) * d := by
      rw [Finset.card_compl, Fintype.card_fin, hcard_B k hk]
      have : (q - k) * d + k * d = q * d := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hle_nat : (q - k) * d ≤ q * d := Nat.mul_le_mul_right d (Nat.sub_le q k)
    refine ⟨hcost, by rw [hcard_c]; exact_mod_cast hle_nat, ?_⟩
    rw [hcard_c]
    constructor
    · intro heq
      have hnat : q * d = (q - k) * d := by exact_mod_cast heq
      have hsub : q = q - k := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hnat
      omega
    · rintro rfl; simp
  -- PART 3: Cooperative shortest `(q + 1)`-cycle shore `C = {0, d, ..., qd}`
  have hpart3 : minReplacementCost M C ones = ((q * (d - 1) : ℕ) : ℝ) ∧
      Cᶜ.card = q * (d - 1) ∧
      (2 ≤ d → ∀ x : Fin m, 1 ≤ x.val → x.val ≤ d - 1 →
        x ∈ Cᶜ ∧ G.adj v0 x ∧ G.adj ⟨q * d, by omega⟩ x ∧
        v0 ∈ C ∧ (⟨q * d, by omega⟩ : Fin m) ∈ C) := by
    let cFn : Fin (q + 1) → Fin m := fun t =>
      ⟨t.val * d, by rw [hm]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right d (Nat.lt_succ_iff.mp t.isLt))⟩
    have hcFn_inj : Function.Injective cFn := fun a b hab => by
      have hv : a.val * d = b.val * d := congr_arg Fin.val hab
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) hv)
    have hC_card : C.card = q + 1 := by
      change (Finset.univ.image cFn).card = q + 1
      rw [Finset.card_image_of_injective _ hcFn_inj, Finset.card_univ, Fintype.card_fin]
    have hCc_card : Cᶜ.card = q * (d - 1) := by
      rw [Finset.card_compl, Fintype.card_fin, hC_card]
      have : q * (d - 1) + q = q * d := by
        have h : (d - 1) + 1 = d := by omega
        calc q * (d - 1) + q = q * ((d - 1) + 1) := by ring
          _ = q * d := by rw [h]
      omega
    let nxt : Fin (q + 1) → Fin (q + 1) := fun t => ⟨(t.val + 1) % (q + 1), Nat.mod_lt _ (by omega)⟩
    let prv : Fin (q + 1) → Fin (q + 1) := fun t => ⟨(t.val + q) % (q + 1), Nat.mod_lt _ (by omega)⟩
    have hnxt_adj : ∀ t s : Fin (q + 1), G.adj (cFn t) (cFn s) ↔ s = nxt t := by
      intro t s
      rw [cyclicIntervalDigraph_adj_iff]
      have ht := t.isLt; have hs := s.isLt
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · dsimp [cFn] at h1 h2
          have h2' : s.val * d ≤ t.val * d + d := by omega
          have hst : t.val < s.val := by nlinarith
          have hs_eq : s.val = t.val + 1 := by nlinarith
          apply Fin.ext; dsimp [nxt]; rw [Nat.mod_eq_of_lt (by omega)]; exact hs_eq
        · dsimp [cFn] at h1 h2
          have h2' : s.val * d + q * d + 1 ≤ t.val * d + d := by omega
          have htq : t.val = q := by nlinarith
          have hs0 : s.val = 0 := by nlinarith
          apply Fin.ext; dsimp [nxt]; rw [htq, Nat.mod_self, hs0]
      · rintro rfl
        by_cases htq : t.val = q
        · right; dsimp [cFn, nxt]; rw [htq, Nat.mod_self]; omega
        · left; dsimp [cFn, nxt]; rw [Nat.mod_eq_of_lt (by omega)]
          have hmul : (t.val + 1) * d = t.val * d + d := by ring
          omega
    have hprv_adj : ∀ t s : Fin (q + 1), G.adj (cFn t) (cFn s) ↔ t = prv s := by
      intro t s
      rw [hnxt_adj t s]
      have ht := t.isLt; have hs := s.isLt
      constructor
      · rintro rfl; apply Fin.ext; dsimp [nxt, prv]
        by_cases h : t.val = q
        · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
        · have h1 : (t.val + 1) % (q + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show t.val + 1 + q = t.val + (q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rintro rfl; apply Fin.ext; dsimp [nxt, prv]
        by_cases h : s.val = 0
        · have h1 : (0 + q) % (q + 1) = q := by rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h, h1, Nat.mod_self]
        · have h1 : (s.val + q) % (q + 1) = s.val - 1 := by
            rw [show s.val + q = (s.val - 1) + (q + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show s.val - 1 + 1 = s.val by omega, Nat.mod_eq_of_lt (by omega)]
    have hC_out_inC : ∀ t : Fin (q + 1), (C.filter fun j => G.adj (cFn t) j).card = 1 := by
      intro t
      have heq : C.filter (fun j => G.adj (cFn t) j) = {cFn (nxt t)} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hjC, hadj⟩
          change j ∈ Finset.univ.image cFn at hjC
          rcases Finset.mem_image.mp hjC with ⟨s, _, rfl⟩
          rw [(hnxt_adj t s).mp hadj]
        · rintro rfl
          exact ⟨Finset.mem_image_of_mem cFn (Finset.mem_univ _), (hnxt_adj t (nxt t)).mpr rfl⟩
      rw [heq, Finset.card_singleton]
    have hC_out_compl : ∀ i ∈ C, (Cᶜ.filter fun j => G.adj i j).card = d - 1 := by
      intro i hi
      change i ∈ Finset.univ.image cFn at hi
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
      have hdisj : Disjoint (C.filter fun j => G.adj (cFn t) j) (Cᶜ.filter fun j => G.adj (cFn t) j) :=
        Finset.disjoint_filter_filter disjoint_compl_right
      have hunion : (C.filter fun j => G.adj (cFn t) j) ∪ (Cᶜ.filter fun j => G.adj (cFn t) j) =
          Finset.univ.filter (fun j => G.adj (cFn t) j) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
        tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, cyclicIntervalDigraph_outDeg hd_lt_m (cFn t), hC_out_inC t] at hsum
      omega
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
    let z : Fin m → ℝ := fun _ => ((q : ℝ) * ((d - 1 : ℕ) : ℝ)) / ((q : ℝ) + 1)
    let lam : Fin m → ℝ := fun _ => 1 / ((q : ℝ) + 1)
    have hsum_M_row : ∀ i ∈ C, ∑ j ∈ C, M i j = (q : ℝ) + 1 := by
      intro i hi
      change i ∈ Finset.univ.image cFn at hi
      rcases Finset.mem_image.mp hi with ⟨t, _, rfl⟩
      have htC : cFn t ∈ C := hi
      have h1 : ∀ j ∈ C, M (cFn t) j =
          (if j = cFn t then (1 : ℝ) else 0) + (if G.adj (cFn t) j then (q : ℝ) else 0) := fun j _ => by
        by_cases hj : j = cFn t
        · subst hj; simp [hM_diag, G.loopless]
        · rw [hM_ne (Ne.symm hj)]; simp [hj]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' _ (cFn t) _]
      simp only [htC, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hC_out_inC t]
      ring
    have hsum_M_col : ∀ j ∈ C, ∑ i ∈ C, M i j = (q : ℝ) + 1 := by
      intro j hj
      change j ∈ Finset.univ.image cFn at hj
      rcases Finset.mem_image.mp hj with ⟨s, _, rfl⟩
      have hsC : cFn s ∈ C := hj
      have hinC : (C.filter fun i => G.adj i (cFn s)).card = 1 := by
        have heq : C.filter (fun i => G.adj i (cFn s)) = {cFn (prv s)} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hiC, hadj⟩
            change i ∈ Finset.univ.image cFn at hiC
            rcases Finset.mem_image.mp hiC with ⟨t, _, rfl⟩
            rw [(hprv_adj t s).mp hadj]
          · rintro rfl
            exact ⟨Finset.mem_image_of_mem cFn (Finset.mem_univ _), (hprv_adj (prv s) s).mpr rfl⟩
        rw [heq, Finset.card_singleton]
      have h1 : ∀ i ∈ C, M i (cFn s) =
          (if i = cFn s then (1 : ℝ) else 0) + (if G.adj i (cFn s) then (q : ℝ) else 0) := fun i _ => by
        by_cases hi : i = cFn s
        · subst hi; simp [hM_diag, G.loopless]
        · rw [hM_ne hi]; simp [hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' _ (cFn s) _]
      simp only [hsC, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hinC]
      ring
    have hz_feas : IsReplacement M C ones z := by
      refine ⟨fun _ _ => by dsimp [z]; positivity, fun i hi => ?_⟩
      rw [sum_chLoadMat_compl_ones G q hi, hC_out_compl i hi]
      dsimp only [z]; rw [← Finset.sum_mul, hsum_M_row i hi]
      have heq : ((q : ℝ) + 1) * ((q : ℝ) * ((d - 1 : ℕ) : ℝ) / ((q : ℝ) + 1)) =
          (q : ℝ) * ((d - 1 : ℕ) : ℝ) := by field_simp [hq1_pos.ne']
      linarith only [heq]
    have hlam_feas : IsShoreDualPacking M C lam := by
      refine ⟨fun _ _ => by dsimp [lam]; positivity, fun j hj => ?_⟩
      dsimp only [lam]; rw [← Finset.sum_mul, hsum_M_col j hj]
      have heq : ((q : ℝ) + 1) * (1 / ((q : ℝ) + 1)) = 1 := by field_simp [hq1_pos.ne']
      linarith only [heq]
    have hz_val : ∑ i ∈ C, z i = ((q * (d - 1) : ℕ) : ℝ) := by
      dsimp only [z]; rw [Finset.sum_const, hC_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      field_simp [hq1_pos.ne']
    have hlam_val : ∑ i ∈ C, lam i * (∑ j ∈ Cᶜ, M i j * ones j) = ((q * (d - 1) : ℕ) : ℝ) := by
      have h1 : ∀ i ∈ C, lam i * (∑ j ∈ Cᶜ, M i j * ones j) =
          (1 / ((q : ℝ) + 1)) * ((q : ℝ) * ((d - 1 : ℕ) : ℝ)) := fun i hi => by
        dsimp only [lam]; rw [sum_chLoadMat_compl_ones G q hi, hC_out_compl i hi]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hC_card, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      field_simp [hq1_pos.ne']
    have hcost := minReplacementCost_eq_of_primal_dual hz_feas hlam_feas hz_val hlam_val
    refine ⟨hcost, hCc_card, fun _ x hx1 hxd => ?_⟩
    have hx_notC : x ∈ Cᶜ := by
      rw [Finset.mem_compl]; intro hxC
      rcases Finset.mem_image.mp hxC with ⟨t, _, ht⟩
      have hv : t.val * d = x.val := congr_arg Fin.val ht
      rcases Nat.eq_zero_or_pos t.val with h0 | hpos
      · rw [h0, zero_mul] at hv; omega
      · have hle : d ≤ t.val * d := Nat.le_mul_of_pos_left d hpos
        omega
    have h0x : G.adj v0 x := by rw [cyclicIntervalDigraph_adj_iff]; left; dsimp [v0]; omega
    have hqx : G.adj ⟨q * d, by omega⟩ x := by
      rw [cyclicIntervalDigraph_adj_iff]; right; dsimp only; omega
    have hv0_C : v0 ∈ C := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [v0])⟩
    have hqd_C : (⟨q * d, by omega⟩ : Fin m) ∈ C :=
      Finset.mem_image.mpr ⟨⟨q, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact ⟨hx_notC, h0x, hqx, hv0_C, hqd_C⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Neon #36 Theorem 2A (Part 4 — Equality-Shore Rigidity on Exact Weighted `CH(q)` Extremizers):**
If `(D, w)` is any exact weighted `CH(q)` extremizer (`q ≥ 2`, `w > 0`, `chSignedMat D q *ᵥ w = 0`)
and `K ⊆ V` is a nonempty shore whose induced subdigraph `D.induce K` satisfies `WeightedCH · q`,
then:
1. `∑ j ∈ Kᶜ, w j ≤ minReplacementCost (chLoadMat D q) K w`;
2. At equality (`minReplacementCost (chLoadMat D q) K w = ∑ j ∈ Kᶜ, w j`), `D.induce K` itself
   admits a strictly positive exact-load witness `w' > 0` with `chSignedMat (D.induce K) q *ᵥ w' = 0`
   (which by `exact_load_mod_q_order` forces `K.card ≡ 1 [MOD q]`). -/
theorem exact_extremizer_equality_shore_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q)
    {w : V → ℝ} (hw : ∀ v : V, 0 < w v)
    (hexact : chSignedMat D q *ᵥ w = 0)
    {K : Finset V} (hKne : K.Nonempty)
    (hWCH_K : WeightedCH (D.induce K) q) :
    (∑ j ∈ Kᶜ, w j ≤ minReplacementCost (chLoadMat D q) K w) ∧
    (minReplacementCost (chLoadMat D q) K w = ∑ j ∈ Kᶜ, w j →
      ∃ w' : {v : V // v ∈ K} → ℝ, (∀ v, 0 < w' v) ∧
        chSignedMat (D.induce K) q *ᵥ w' = 0 ∧
        K.card ≡ 1 [MOD q]) := by
  let M := chLoadMat D q
  obtain ⟨⟨zStar, lamStar, hzStar, hlamStar, hval_eq⟩, _⟩ :=
    shore_replacement_lp_duality (M := M) (K := K) (w := w)
      (chLoadMat_nonneg D q) (fun i _ => by dsimp only [M]; rw [chLoadMat_diag]; exact zero_lt_one)
      (fun j _ => (hw j).le)
  have hcost_eq : minReplacementCost M K w = ∑ i ∈ K, zStar i :=
    minReplacementCost_eq_of_primal_dual hzStar hlamStar rfl hval_eq.symm
  have hrig : ∀ z : V → ℝ, IsReplacement M K w z → ∑ i ∈ K, z i ≤ ∑ j ∈ Kᶜ, w j →
      (∑ i ∈ K, z i = ∑ j ∈ Kᶜ, w j) ∧
      ∃ w' : {v : V // v ∈ K} → ℝ, (∀ v, 0 < w' v) ∧
        chSignedMat (D.induce K) q *ᵥ w' = 0 := by
    intro z hz hle
    let w' : {v : V // v ∈ K} → ℝ := fun v => w v.1 + z v.1
    have hw'_pos : ∀ v : {v : V // v ∈ K}, 0 < w' v := fun v =>
      add_pos_of_pos_of_nonneg (hw v.1) (hz.1 v.1 v.2)
    have hslack : ∀ v : {v : V // v ∈ K},
        (chSignedMat (D.induce K) q *ᵥ w') v =
          ((∑ j ∈ K, M v.1 j * z j) - ∑ j ∈ Kᶜ, M v.1 j * w j) +
          ((∑ j ∈ Kᶜ, w j) - ∑ j ∈ K, z j) := by
      intro v
      rw [← chSignedMat_principalSub, chSignedMat, principalSub_sub, principalSub_allOnes,
        sub_allOnes_mulVec]
      have hmv : (principalSub M K *ᵥ w') v =
          (∑ j ∈ K, M v.1 j * w j) + ∑ j ∈ K, M v.1 j * z j := by
        simp only [Matrix.mulVec, dotProduct, principalSub_apply, w']
        rw [Finset.univ_eq_attach, Finset.sum_attach K (fun j => M v.1 j * (w j + z j))]
        simp_rw [mul_add, Finset.sum_add_distrib]
      have hsum_w' : ∑ j : {j : V // j ∈ K}, w' j = (∑ j ∈ K, w j) + ∑ j ∈ K, z j := by
        dsimp only [w']
        rw [Finset.univ_eq_attach, Finset.sum_attach K (fun j => w j + z j), Finset.sum_add_distrib]
      have hex_v : (∑ j ∈ K, M v.1 j * w j) + (∑ j ∈ Kᶜ, M v.1 j * w j) =
          (∑ j ∈ K, w j) + ∑ j ∈ Kᶜ, w j := by
        have h0 := congrFun hexact v.1
        rw [chSignedMat, sub_allOnes_mulVec, Pi.zero_apply] at h0
        have hMsplit : (M *ᵥ w) v.1 = (∑ j ∈ K, M v.1 j * w j) + ∑ j ∈ Kᶜ, M v.1 j * w j := by
          simp only [Matrix.mulVec, dotProduct]
          exact (Finset.sum_add_sum_compl K (fun j => M v.1 j * w j)).symm
        have hwsplit : ∑ j : V, w j = (∑ j ∈ K, w j) + ∑ j ∈ Kᶜ, w j :=
          (Finset.sum_add_sum_compl K w).symm
        linarith only [h0, hMsplit, hwsplit]
      change (principalSub M K *ᵥ w') v - ∑ j : {j : V // j ∈ K}, w' j = _
      linarith only [hmv, hsum_w', hex_v]
    have hge : ∀ v : {v : V // v ∈ K}, 0 ≤ (chSignedMat (D.induce K) q *ᵥ w') v := fun v => by
      rw [hslack v]
      exact add_nonneg (sub_nonneg.mpr (hz.2 v.1 v.2)) (sub_nonneg.mpr hle)
    have hno_wit : ¬ HasStrictPosWitness (chSignedMat (D.induce K) q) :=
      (not_weightedCH_iff_hasStrictPosWitness (D.induce K) q).not.mp (not_not.mpr hWCH_K)
    have hzero : chSignedMat (D.induce K) q *ᵥ w' = 0 := by
      ext v
      by_contra hne
      have hpos : 0 < (chSignedMat (D.induce K) q *ᵥ w') v := lt_of_le_of_ne (hge v) (Ne.symm hne)
      exact hno_wit (zero_slack_strict_violation hq hw'_pos hge ⟨v, hpos⟩)
    obtain ⟨v₀, hv₀⟩ := hKne
    have h0 := congrFun hzero ⟨v₀, hv₀⟩
    rw [hslack ⟨v₀, hv₀⟩, Pi.zero_apply] at h0
    have hterm1 : 0 ≤ (∑ j ∈ K, M v₀ j * z j) - ∑ j ∈ Kᶜ, M v₀ j * w j :=
      sub_nonneg.mpr (hz.2 v₀ hv₀)
    have hterm2 : 0 ≤ (∑ j ∈ Kᶜ, w j) - ∑ j ∈ K, z j := sub_nonneg.mpr hle
    exact ⟨by linarith only [h0, hterm1, hterm2], w', hw'_pos, hzero⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    rw [hcost_eq] at hlt
    have heq := (hrig zStar hzStar hlt.le).1
    linarith only [hlt, heq]
  · intro heq
    rw [hcost_eq] at heq
    obtain ⟨_, w', hw'_pos, hzero⟩ := hrig zStar hzStar heq.le
    have hsum_pos : 0 < ∑ v : {v : V // v ∈ K}, w' v := by
      obtain ⟨v₀, hv₀⟩ := hKne
      exact Finset.sum_pos (fun v _ => hw'_pos v) ⟨⟨v₀, hv₀⟩, Finset.mem_univ _⟩
    have hMw' : chLoadMat (D.induce K) q *ᵥ w' = fun _ => ∑ v : {v : V // v ∈ K}, w' v := by
      ext v
      have hv := congrFun hzero v
      rw [chSignedMat, sub_allOnes_mulVec, Pi.zero_apply] at hv
      linarith only [hv]
    have hmod := ((exact_load_mod_q_order (D.induce K) hq).2.2 w' hsum_pos.ne' hMw').1
    rw [Fintype.card_coe] at hmod
    exact ⟨w', hw'_pos, hzero, hmod⟩

end Neon36Theorem2A

/-! ## Section 6: Layered-Power Inherited Flag-SOS Bounds (All Radii `t`, `s * t ≤ q`) -/

section LayeredPowerFlagSOS

open DATG.Core.Coverage
open DATG.Core.LayeredGirth

/-- Direct girth-inheritance bridge between `DATG.Core.LayeredGirth.digraphPower` and
`DATG.Targets.CH.QFree` (no `1 ≤ t` hypothesis required). -/
theorem digraphPower_qFree_ch {V : Type*} {G : Digraph V} {q s t : ℕ}
    (hQ : DATG.Targets.CH.QFree G q) (hst : s * t ≤ q) :
    DATG.Targets.CH.QFree (digraphPower G t) s :=
  (DATG.Targets.CH.qFree_iff_galoisResidual_qFree _ _).2
    (digraphPower_qFree_of_mul_le G ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ) hst)

/-- Out-degree of `digraphPower G t` in `DATG.Targets.CH` equals the punctured `t`-out-ball size
`|B_t^+(v) \ {v}|`. -/
lemma digraphPower_chOutDeg_eq {V : Type*} [Fintype V] (G : Digraph V) (t : ℕ) (v : V) :
    DATG.Targets.CH.outDeg (digraphPower G t) v = (outBall G v t \ {v}).card :=
  digraphPower_outDeg_eq G v t

/-- **Layered-Power Inherited Flag-SOS Bound I (`3 * s * r_t ≤ 4 * |V|` for all `2 ≤ s`, `s * t ≤ q`):**
In ANY nonempty finite `QFree(q)` digraph `G`, for ANY radius `t : ℕ` and `s ≥ 2` with `s * t ≤ q`,
any uniform lower bound `r` on punctured `t`-step out-balls `|B_t^+(v) \ {v}|` satisfies
`3 * s * r ≤ 4 * |V|`. -/
theorem layered_power_flagSOS_three_fourths {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q s t r : ℕ} (hs : 2 ≤ s) (hst : s * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q)
    (hball : ∀ v : V, r ≤ (outBall G v t \ {v}).card) :
    3 * s * r ≤ 4 * Fintype.card V :=
  layered_power_degree_inheritance G
    ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ) hst hball
    (P := fun s' r' n => 3 * s' * r' ≤ 4 * n)
    fun H hQH hdegH =>
      ch_allQ_three_fourths_universal hs
        ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree H s).2 hQH) hdegH

/-- Minimum-punctured-out-ball and existential-vertex form of `layered_power_flagSOS_three_fourths`. -/
theorem layered_power_flagSOS_three_fourths_minBall {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q s t : ℕ} (hs : 2 ≤ s) (hst : s * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    3 * s * minPuncturedOutBallCard G t ≤ 4 * Fintype.card V ∧
    ∃ v : V, 3 * s * (outBall G v t \ {v}).card ≤ 4 * Fintype.card V := by
  have hmin := layered_power_flagSOS_three_fourths hs hst hQ (minPuncturedOutBallCard_le G t)
  obtain ⟨v, hv⟩ := exists_eq_minPuncturedOutBallCard G t
  exact ⟨hmin, v, hv.symm ▸ hmin⟩

/-- Quotient-radius specialization (`s = q / t`) of `layered_power_flagSOS_three_fourths`. -/
theorem layered_power_flagSOS_three_fourths_div {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t : ℕ} (hs : 2 ≤ q / t)
    (hQ : DATG.Targets.CH.QFree G q) :
    3 * (q / t) * minPuncturedOutBallCard G t ≤ 4 * Fintype.card V :=
  layered_power_minBall_inheritance G
    ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ)
    (P := fun s' r' n => 3 * s' * r' ≤ 4 * n)
    fun H hQH hdegH =>
      ch_allQ_three_fourths_universal hs
        ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree H (q / t)).2 hQH) hdegH

/-- **Layered-Power Inherited Flag-SOS Bound II (`200 * r_t ≤ 69 * |V|` for `3 * t ≤ q`):**
In ANY nonempty finite `QFree(q)` digraph `G` with `3 * t ≤ q`, any uniform lower bound `r` on
punctured `t`-step out-balls `|B_t^+(v) \ {v}|` satisfies `200 * r ≤ 69 * |V|` (`r / |V| ≤ 0.345`). -/
theorem layered_power_flagSOS_sixtyNine_twoHundredths {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t r : ℕ} (h3t : 3 * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q)
    (hball : ∀ v : V, r ≤ (outBall G v t \ {v}).card) :
    200 * r ≤ 69 * Fintype.card V :=
  layered_power_degree_inheritance G
    ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ) h3t hball
    (P := fun _ r' n => 200 * r' ≤ 69 * n)
    fun H hQH hdegH =>
      ch_q3_69_200 ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree H 3).2 hQH) hdegH

/-- Minimum-punctured-out-ball form of `layered_power_flagSOS_sixtyNine_twoHundredths`. -/
theorem layered_power_flagSOS_sixtyNine_twoHundredths_minBall {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t : ℕ} (h3t : 3 * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    200 * minPuncturedOutBallCard G t ≤ 69 * Fintype.card V :=
  layered_power_flagSOS_sixtyNine_twoHundredths h3t hQ (minPuncturedOutBallCard_le G t)

/-- **Existential `t`-Step Out-Ball `0.345` Corollary (`3 * t ≤ q`):**
Every nonempty finite `QFree(q)` digraph with `3 * t ≤ q` has a vertex `v` whose punctured `t`-step
out-ball satisfies `200 * |B_t^+(v) \ {v}| ≤ 69 * |V|`. -/
theorem exists_vertex_tStep_outBall_sixtyNine_twoHundredths {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t : ℕ} (h3t : 3 * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    ∃ v : V, 200 * (outBall G v t \ {v}).card ≤ 69 * Fintype.card V := by
  obtain ⟨v, hv⟩ := exists_eq_minPuncturedOutBallCard G t
  exact ⟨v, hv.symm ▸ layered_power_flagSOS_sixtyNine_twoHundredths_minBall h3t hQ⟩

/-- **Clean `q = 3 * t` Corollary:**
Every nonempty finite `QFree(3 * t)` digraph has a vertex `v` whose punctured `t`-step out-ball
satisfies `200 * |B_t^+(v) \ {v}| ≤ 69 * |V|`. -/
theorem qFree_three_mul_exists_tStep_outBall_sixtyNine_twoHundredths {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {t : ℕ} (hQ : DATG.Targets.CH.QFree G (3 * t)) :
    ∃ v : V, 200 * (outBall G v t \ {v}).card ≤ 69 * Fintype.card V :=
  exists_vertex_tStep_outBall_sixtyNine_twoHundredths le_rfl hQ

/-- **Layered-Power Inherited Flag-SOS Bound III (`25 * s * r_t ≤ 32 * |V|` for `5800 ≤ s`, `s * t ≤ q`):**
In ANY nonempty finite `QFree(q)` digraph `G`, for ANY radius `t : ℕ` and `s ≥ 5800` with
`s * t ≤ q`, any uniform lower bound `r` on punctured `t`-step out-balls `|B_t^+(v) \ {v}|`
satisfies `25 * s * r ≤ 32 * |V|` (shattering the `4 / (3 s)` wall at every coarse radius `t`). -/
theorem layered_power_flagSOS_twentyFive_thirtyTwo {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q s t r : ℕ} (hs : 5800 ≤ s) (hst : s * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q)
    (hball : ∀ v : V, r ≤ (outBall G v t \ {v}).card) :
    25 * s * r ≤ 32 * Fintype.card V :=
  layered_power_degree_inheritance G
    ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ) hst hball
    (P := fun s' r' n => 25 * s' * r' ≤ 32 * n)
    fun H hQH hdegH =>
      ch_allQ_32_25_high_q hs
        ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree H s).2 hQH) hdegH

/-- Minimum-punctured-out-ball and existential-vertex form of `layered_power_flagSOS_twentyFive_thirtyTwo`. -/
theorem layered_power_flagSOS_twentyFive_thirtyTwo_minBall {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q s t : ℕ} (hs : 5800 ≤ s) (hst : s * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    25 * s * minPuncturedOutBallCard G t ≤ 32 * Fintype.card V ∧
    ∃ v : V, 25 * s * (outBall G v t \ {v}).card ≤ 32 * Fintype.card V := by
  have hmin := layered_power_flagSOS_twentyFive_thirtyTwo hs hst hQ (minPuncturedOutBallCard_le G t)
  obtain ⟨v, hv⟩ := exists_eq_minPuncturedOutBallCard G t
  exact ⟨hmin, v, hv.symm ▸ hmin⟩

/-- Quotient-radius specialization (`s = q / t ≥ 5800`) of `layered_power_flagSOS_twentyFive_thirtyTwo`. -/
theorem layered_power_flagSOS_twentyFive_thirtyTwo_div {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t : ℕ} (hs : 5800 ≤ q / t)
    (hQ : DATG.Targets.CH.QFree G q) :
    25 * (q / t) * minPuncturedOutBallCard G t ≤ 32 * Fintype.card V :=
  layered_power_minBall_inheritance G
    ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ)
    (P := fun s' r' n => 25 * s' * r' ≤ 32 * n)
    fun H hQH hdegH =>
      ch_allQ_32_25_high_q hs
        ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree H (q / t)).2 hQH) hdegH

/-- **Oriented Average Punctured-Out-Ball Bound (`2 * t ≤ q`):**
Via `layered_power_avgOutDeg_inheritance`, whenever `2 * t ≤ q`, `digraphPower G t` is oriented,
so `2 * ∑ u, |B_t^+(u) \ {u}| ≤ |V| * (|V| - 1)` (tight on transitive tournaments). -/
theorem layered_power_avgOutBall_half {V : Type*} [Fintype V]
    {G : Digraph V} {q t : ℕ} (h2t : 2 * t ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    2 * ∑ u : V, (outBall G u t \ {u}).card ≤ Fintype.card V * (Fintype.card V - 1) := by
  refine layered_power_avgOutDeg_inheritance G
    ((DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ) h2t
    (P := fun _ s n => 2 * s ≤ n * (n - 1)) fun H hQH => ?_
  have hOr : DATG.Core.GaloisResidual.IsOriented H :=
    (DATG.Core.GaloisResidual.qFree_two_iff_isOriented H).1 hQH
  let fwd : Finset (V × V) := Finset.univ.filter fun p => H.adj p.1 p.2
  let rev : Finset (V × V) := Finset.univ.filter fun p => H.adj p.2 p.1
  let offDiag : Finset (V × V) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hdisj : Disjoint fwd rev := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact hOr p.1 p.2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : fwd ∪ rev ⊆ offDiag := by
    intro p hp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ p, ?_⟩
    intro heq
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact H.loopless p.1 (heq ▸ (Finset.mem_filter.mp h1).2)
    · exact H.loopless p.1 (heq ▸ (Finset.mem_filter.mp h2).2)
  have hrev_card : rev.card = fwd.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [rev, fwd, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ h => Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
      (fun q hq => ⟨(q.2, q.1), by
        simp only [rev, fwd, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq, Prod.ext rfl rfl⟩)
  have hfwd_eq : fwd.card = ∑ u : V, DATG.Core.LayeredGirth.outDeg H u := by
    have hbij : fwd = Finset.univ.biUnion fun u : V => (H.outN {u}).image fun v => (u, v) := by
      ext ⟨u, v⟩
      simp [fwd, Digraph.mem_outN]
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.snd h)]
      rfl
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨v₂, _, heq⟩
      exact hne (congr_arg Prod.fst heq).symm
  have hoff_card : offDiag.card = Fintype.card V * (Fintype.card V - 1) := by
    have hdiag : (Finset.univ.filter fun p : V × V => p.1 = p.2).card = Fintype.card V := by
      have heq : (Finset.univ.filter fun p : V × V => p.1 = p.2) =
          Finset.univ.image fun u : V => (u, u) := by
        ext ⟨u, v⟩; simp [eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun a b h => congr_arg Prod.fst h), Finset.card_univ]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (V × V))) (p := fun p : V × V => p.1 = p.2)
    rw [hdiag, Finset.card_univ, Fintype.card_prod] at hpart
    change Fintype.card V + offDiag.card = Fintype.card V * Fintype.card V at hpart
    have hmul : Fintype.card V + Fintype.card V * (Fintype.card V - 1) =
        Fintype.card V * Fintype.card V := by
      cases hc : Fintype.card V with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    omega
  have hle : fwd.card + rev.card ≤ offDiag.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  omega

/-- **Nested Two-Radius `digraphPower` Validity Bridge:**
If `G` is `QFree(q)` and `t₁ ≤ t₂` with `t₁ + 2 * t₂ ≤ q`, then `(digraphPower G t₁, digraphPower G t₂)`
is a valid mixed pair (`R₁ ⊆ R₂`, `R₂` oriented, no `R₁`-`R₂`-`R₂` directed 3-cycle). -/
theorem digraphPower_isValidMixedPair {V : Type*} {G : Digraph V} {q t₁ t₂ : ℕ}
    (ht12 : t₁ ≤ t₂) (hsum : t₁ + 2 * t₂ ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    IsValidMixedPair (digraphPower G t₁) (digraphPower G t₂) := by
  have hQ_gr := (DATG.Targets.CH.qFree_iff_galoisResidual_qFree G q).1 hQ
  refine ⟨fun u v ⟨h1, hle⟩ => ⟨h1, le_trans hle (by exact_mod_cast ht12)⟩,
    digraphPower_isOriented_of_two_mul_le G hQ_gr (by omega), ?_⟩
  intro a b c hab hbc hca
  rcases (digraphPower_adj_iff G t₁ a b).1 hab with ⟨hab_ne, s₁, hs1_le, hw1⟩
  rcases (digraphPower_adj_iff G t₂ b c).1 hbc with ⟨_, s₂, hs2_le, hw2⟩
  rcases (digraphPower_adj_iff G t₂ c a).1 hca with ⟨_, s₃, hs3_le, hw3⟩
  have hs1_pos : 1 ≤ s₁ := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hab_ne hw1
  exact hQ_gr (s₁ + s₂ + s₃) (by omega) (by omega)
    ⟨a, DATG.Core.GaloisResidual.reachIn_trans
      (DATG.Core.GaloisResidual.reachIn_trans hw1 hw2) hw3⟩

/-- **Layered-Power Two-Radius `CERT_MIX_43` Bound:**
For ANY nonempty finite `QFree(q)` digraph and nested radii `t₁ ≤ t₂` with `t₁ + 2 * t₂ ≤ q`,
either `1000 * r_{t₁} ≤ 337 * |V|` or `1000 * r_{t₂} ≤ 364 * |V|`. -/
theorem layered_power_flagSOS_mix43 {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t₁ t₂ : ℕ} (ht12 : t₁ ≤ t₂) (hsum : t₁ + 2 * t₂ ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    1000 * minPuncturedOutBallCard G t₁ ≤ 337 * Fintype.card V ∨
    1000 * minPuncturedOutBallCard G t₂ ≤ 364 * Fintype.card V := by
  by_contra h
  push Not at h
  exact cert_mix_43_infeasible (digraphPower_isValidMixedPair ht12 hsum hQ)
    (fun v => minPuncturedOutBallCard_le_outDeg G t₁ v)
    (fun v => minPuncturedOutBallCard_le_outDeg G t₂ v) h.1 h.2

/-- **Layered-Power Two-Radius `CERT_MIX_128` Bound:**
For ANY nonempty finite `QFree(q)` digraph and nested radii `t₁ ≤ t₂` with `t₁ + 2 * t₂ ≤ q`,
either `1000 * r_{t₁} ≤ 301 * |V|` or `1000 * r_{t₂} ≤ 369 * |V|`. -/
theorem layered_power_flagSOS_mix128 {V : Type*} [Fintype V] [Nonempty V]
    {G : Digraph V} {q t₁ t₂ : ℕ} (ht12 : t₁ ≤ t₂) (hsum : t₁ + 2 * t₂ ≤ q)
    (hQ : DATG.Targets.CH.QFree G q) :
    1000 * minPuncturedOutBallCard G t₁ ≤ 301 * Fintype.card V ∨
    1000 * minPuncturedOutBallCard G t₂ ≤ 369 * Fintype.card V := by
  by_contra h
  push Not at h
  exact cert_mix_128_infeasible (digraphPower_isValidMixedPair ht12 hsum hQ)
    (fun v => minPuncturedOutBallCard_le_outDeg G t₁ v)
    (fun v => minPuncturedOutBallCard_le_outDeg G t₂ v) h.1 h.2

end LayeredPowerFlagSOS

/-! ## Section 7: `Fin 25` `δ⁺ = 4` Strongly Connected `QFree(3)` `SNC(3)` Obstruction Witness -/

section Obstr25SNC3

open DATG.Core.Coverage
open DATG.Core.LayeredGirth

/-- Explicit out-neighbor lists for the 25-vertex strongly connected `QFree(3)` `δ⁺ = 4`
local `SNC(3)` obstruction digraph (`Part A` = vertices `0..11` with `N¹(0) = {1,2,3,4}`,
`N²(0) = {5,6,7,8}`, `N³(0) = {9,10,11}`, and `N² → N¹` back-arc `8 → 1`; `Part B` = circulant
`I(13, 4) = C₁₃(1, 2, 3, 4)` on vertices `12..24` plus return arc `12 → 0`). -/
def obstr25OutList (u : ℕ) : List ℕ :=
  match u with
  | 0 => [1, 2, 3, 4]
  | 1 => [2, 3, 5, 6]
  | 2 => [4, 5, 6, 7]
  | 3 => [4, 5, 6, 7]
  | 4 => [5, 6, 7, 8]
  | 5 => [6, 7, 9, 10, 11]
  | 6 => [7, 9, 10, 11]
  | 7 => [8, 9, 10, 11]
  | 8 => [1, 9, 10, 11]
  | 9 => [12, 13, 14, 15]
  | 10 => [12, 13, 14, 15]
  | 11 => [12, 13, 14, 15]
  | _ =>
    if 12 ≤ u && u < 25 then
      let i := u - 12
      let base := [12 + (i + 1) % 13, 12 + (i + 2) % 13, 12 + (i + 3) % 13, 12 + (i + 4) % 13]
      if u == 12 then 0 :: base else base
    else []

private def listNodupNat : List ℕ → Bool
  | [] => true
  | a :: tl => !(tl.contains a) && listNodupNat tl

private lemma listNodupNat_spec : ∀ l : List ℕ, listNodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: tl, h => by
    simp only [listNodupNat, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, listNodupNat_spec tl h.2⟩
    intro hmem
    have hc : tl.contains a = true := List.contains_iff_mem.mpr hmem
    rw [hc] at h
    exact Bool.false_ne_true h.1.symm

private def obstr25CheckLoopless : Bool :=
  (List.range 25).all fun u => !(obstr25OutList u).contains u

private lemma obstr25CheckLoopless_eq : obstr25CheckLoopless = true := by decide +kernel

private def obstr25CheckQFree3 : Bool :=
  (List.range 25).all fun u =>
    (obstr25OutList u).all fun v =>
      v != u &&
      (obstr25OutList v).all fun w =>
        w != u && !(obstr25OutList w).contains u

private lemma obstr25CheckQFree3_eq : obstr25CheckQFree3 = true := by decide +kernel

private def obstr25CheckOutDeg : Bool :=
  (List.range 25).all fun u =>
    let l := obstr25OutList u
    Nat.ble 4 l.length && l.all (fun v => Nat.ble (v + 1) 25) && listNodupNat l

private lemma obstr25CheckOutDeg_eq : obstr25CheckOutDeg = true := by decide +kernel

private def obstr25CheckC13Cycle : Bool :=
  (List.range 13).all fun k => (obstr25OutList (12 + k)).contains (12 + (k + 1) % 13)

private lemma obstr25CheckC13Cycle_eq : obstr25CheckC13Cycle = true := by decide +kernel

/-- **The Explicit 25-Vertex `δ⁺ = 4` `SNC(3)` Obstruction Digraph (`Fin 25`):**
Strongly connected, oriented, `QFree(3)` digraph on `25` vertices with minimum out-degree `δ⁺ = 4`
attained at vertex `0` and shells `|N¹(0)| = 4`, `|N²(0)| = 4`, `|N³(0)| = 3`, violating the
local single-vertex `SNC(3)` inequality `2 * d⁺(0) ≤ |N²(0)| + |N³(0)|` (`7 < 8`). -/
def obstr25SNC3 : Digraph (Fin 25) where
  adj u v := (obstr25OutList u.val).contains v.val = true
  loopless u hu := by
    have h := List.all_eq_true.mp obstr25CheckLoopless_eq u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.not_eq_true'] at h
    exact Bool.false_ne_true (h.symm.trans hu)

/-- `obstr25SNC3` is `QFree(3)` in `DATG.Core.GaloisResidual` (pure-kernel verified). -/
theorem obstr25SNC3_qFree3_core : DATG.Core.GaloisResidual.QFree obstr25SNC3 3 := by
  intro m hm1 hm3 ⟨u, hcyc⟩
  have h1 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases h1 with rfl | rfl | rfl
  · rcases hcyc with ⟨v, huv, hvu⟩
    rw [show v = u from hvu] at huv
    exact obstr25SNC3.loopless u huv
  · rcases hcyc with ⟨v, huv, w, hvw, hwu⟩
    rw [show w = u from hwu] at hvw
    have hu_ok := List.all_eq_true.mp obstr25CheckQFree3_eq u.val (List.mem_range.mpr u.isLt)
    have hv_ok := List.all_eq_true.mp hu_ok v.val (List.contains_iff_mem.mp huv)
    simp only [Bool.and_eq_true] at hv_ok
    have hw_ok := List.all_eq_true.mp hv_ok.2 u.val (List.contains_iff_mem.mp hvw)
    simp only [Bool.and_eq_true, bne_iff_ne] at hw_ok
    exact hw_ok.1 rfl
  · rcases hcyc with ⟨v, huv, w, hvw, z, hwu, hzu⟩
    rw [show z = u from hzu] at hwu
    have hu_ok := List.all_eq_true.mp obstr25CheckQFree3_eq u.val (List.mem_range.mpr u.isLt)
    have hv_ok := List.all_eq_true.mp hu_ok v.val (List.contains_iff_mem.mp huv)
    simp only [Bool.and_eq_true] at hv_ok
    have hw_ok := List.all_eq_true.mp hv_ok.2 w.val (List.contains_iff_mem.mp hvw)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hw_ok
    exact Bool.false_ne_true (hw_ok.2.symm.trans hwu)

/-- `obstr25SNC3` is `QFree(3)` in `DATG.Targets.CH`. -/
theorem obstr25SNC3_qFree3 : DATG.Targets.CH.QFree obstr25SNC3 3 :=
  (DATG.Targets.CH.qFree_iff_galoisResidual_qFree obstr25SNC3 3).2 obstr25SNC3_qFree3_core

/-- `obstr25SNC3` is oriented (loopless with no digons). -/
theorem obstr25SNC3_isOriented : DATG.Core.GaloisResidual.IsOriented obstr25SNC3 :=
  DATG.Core.GaloisResidual.isOriented_of_qFree (by decide : 2 ≤ 3) obstr25SNC3_qFree3_core

/-- Exact out-degree formula `outDeg obstr25SNC3 u = (obstr25OutList u.val).length`, yielding
minimum out-degree `δ⁺ = 4` attained at `0`. -/
theorem obstr25SNC3_minOutDeg_four :
    (∀ v : Fin 25, 4 ≤ DATG.Targets.CH.outDeg obstr25SNC3 v) ∧
    DATG.Targets.CH.outDeg obstr25SNC3 0 = 4 := by
  have hcard : ∀ u : Fin 25, DATG.Targets.CH.outDeg obstr25SNC3 u = (obstr25OutList u.val).length := by
    intro u
    have hu_ok := List.all_eq_true.mp obstr25CheckOutDeg_eq u.val (List.mem_range.mpr u.isLt)
    simp only [Bool.and_eq_true] at hu_ok
    have hlt : ∀ x ∈ obstr25OutList u.val, x < 25 := fun x hx => by
      have hle := Nat.ble_eq.mp (List.all_eq_true.mp hu_ok.1.2 x hx)
      omega
    have hnd : (obstr25OutList u.val).Nodup := listNodupNat_spec _ hu_ok.2
    have himg : (DATG.Targets.CH.outN obstr25SNC3 u).image Fin.val = (obstr25OutList u.val).toFinset := by
      ext x
      simp only [Finset.mem_image, DATG.Targets.CH.mem_outN, List.mem_toFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact List.contains_iff_mem.mp hv
      · intro hx
        exact ⟨⟨x, hlt x hx⟩, List.contains_iff_mem.mpr hx, rfl⟩
    unfold DATG.Targets.CH.outDeg
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, List.toFinset_card_of_nodup hnd]
  refine ⟨fun v => ?_, by rw [hcard 0]; rfl⟩
  rw [hcard v]
  have hv_ok := List.all_eq_true.mp obstr25CheckOutDeg_eq v.val (List.mem_range.mpr v.isLt)
  simp only [Bool.and_eq_true, Nat.ble_eq] at hv_ok
  exact hv_ok.1.1

/-- `obstr25SNC3` is strongly connected (`∀ u v : Fin 25, StronglyReachable obstr25SNC3 u v`). -/
theorem obstr25SNC3_stronglyConnected :
    ∀ u v : Fin 25, DATG.Core.DirectedConnectivity.StronglyReachable obstr25SNC3 u v := by
  have hstep : ∀ {a b : Fin 25}, obstr25SNC3.adj a b → obstr25SNC3.Reaches a b := fun h =>
    Relation.ReflTransGen.single h
  have hc13_step : ∀ (k : ℕ) (hk : k < 13),
      obstr25SNC3.adj ⟨12 + k, by omega⟩ ⟨12 + (k + 1) % 13, by omega⟩ := fun k hk =>
    List.all_eq_true.mp obstr25CheckC13Cycle_eq k (List.mem_range.mpr hk)
  have h12_to_c13 : ∀ k : ℕ, (hk : k < 13) →
      obstr25SNC3.Reaches (12 : Fin 25) ⟨12 + k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have ha := hc13_step k (by omega)
      have hmod : (k + 1) % 13 = k + 1 := Nat.mod_eq_of_lt hk
      have hfin : (⟨12 + (k + 1) % 13, by omega⟩ : Fin 25) = ⟨12 + (k + 1), by omega⟩ :=
        Fin.ext (by simp [hmod])
      rw [hfin] at ha
      exact hprev.trans (hstep ha)
  have hc13_to_12 : ∀ d : ℕ, ∀ k : ℕ, (hk : k < 13) → k + d = 13 →
      obstr25SNC3.Reaches ⟨12 + k, by omega⟩ (12 : Fin 25) := by
    intro d
    induction d with
    | zero => intro k hk hkd; omega
    | succ d ih =>
      intro k hk hkd
      by_cases hd0 : d = 0
      · subst hd0
        have hk12 : k = 12 := by omega
        subst hk12
        exact hstep (by simpa using hc13_step 12 (by decide))
      · have hk1 : k + 1 < 13 := by omega
        have ha := hc13_step k hk
        have hmod : (k + 1) % 13 = k + 1 := Nat.mod_eq_of_lt hk1
        have hfin : (⟨12 + (k + 1) % 13, by omega⟩ : Fin 25) = ⟨12 + (k + 1), by omega⟩ :=
          Fin.ext (by simp [hmod])
        rw [hfin] at ha
        exact (hstep ha).trans (ih (k + 1) hk1 (by omega))
  have h0_to_4 : obstr25SNC3.Reaches (0 : Fin 25) 4 := hstep rfl
  have h4_to_5 : obstr25SNC3.Reaches (4 : Fin 25) 5 := hstep rfl
  have h5_to_9 : obstr25SNC3.Reaches (5 : Fin 25) 9 := hstep rfl
  have h9_to_12 : obstr25SNC3.Reaches (9 : Fin 25) 12 := hstep rfl
  have h12_to_0 : obstr25SNC3.Reaches (12 : Fin 25) 0 := hstep rfl
  have h0_to_all : ∀ v : Fin 25, obstr25SNC3.Reaches (0 : Fin 25) v := by
    intro v
    by_cases hv : v.val < 12
    · interval_cases hvv : v.val
      · exact (show v = 0 from Fin.ext hvv) ▸ Relation.ReflTransGen.refl
      · exact (show v = 1 from Fin.ext hvv) ▸ hstep rfl
      · exact (show v = 2 from Fin.ext hvv) ▸ hstep rfl
      · exact (show v = 3 from Fin.ext hvv) ▸ hstep rfl
      · exact (show v = 4 from Fin.ext hvv) ▸ h0_to_4
      · exact (show v = 5 from Fin.ext hvv) ▸ h0_to_4.trans h4_to_5
      · exact (show v = 6 from Fin.ext hvv) ▸ h0_to_4.trans (hstep rfl)
      · exact (show v = 7 from Fin.ext hvv) ▸ h0_to_4.trans (hstep rfl)
      · exact (show v = 8 from Fin.ext hvv) ▸ h0_to_4.trans (hstep rfl)
      · exact (show v = 9 from Fin.ext hvv) ▸ h0_to_4.trans (h4_to_5.trans h5_to_9)
      · exact (show v = 10 from Fin.ext hvv) ▸ h0_to_4.trans (h4_to_5.trans (hstep rfl))
      · exact (show v = 11 from Fin.ext hvv) ▸ h0_to_4.trans (h4_to_5.trans (hstep rfl))
    · have hk : v.val - 12 < 13 := by omega
      have hveq : v = ⟨12 + (v.val - 12), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hveq]
      exact h0_to_4.trans (h4_to_5.trans (h5_to_9.trans (h9_to_12.trans (h12_to_c13 (v.val - 12) hk))))
  have hall_to_0 : ∀ u : Fin 25, obstr25SNC3.Reaches u (0 : Fin 25) := by
    intro u
    by_cases hu : u.val < 12
    · interval_cases huv : u.val
      · exact (show u = 0 from Fin.ext huv) ▸ Relation.ReflTransGen.refl
      · exact (show u = 1 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 1 5)).trans (h5_to_9.trans (h9_to_12.trans h12_to_0))
      · exact (show u = 2 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 2 5)).trans (h5_to_9.trans (h9_to_12.trans h12_to_0))
      · exact (show u = 3 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 3 5)).trans (h5_to_9.trans (h9_to_12.trans h12_to_0))
      · exact (show u = 4 from Fin.ext huv) ▸ h4_to_5.trans (h5_to_9.trans (h9_to_12.trans h12_to_0))
      · exact (show u = 5 from Fin.ext huv) ▸ h5_to_9.trans (h9_to_12.trans h12_to_0)
      · exact (show u = 6 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 6 9)).trans (h9_to_12.trans h12_to_0)
      · exact (show u = 7 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 7 9)).trans (h9_to_12.trans h12_to_0)
      · exact (show u = 8 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 8 9)).trans (h9_to_12.trans h12_to_0)
      · exact (show u = 9 from Fin.ext huv) ▸ h9_to_12.trans h12_to_0
      · exact (show u = 10 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 10 12)).trans h12_to_0
      · exact (show u = 11 from Fin.ext huv) ▸ (hstep (rfl : obstr25SNC3.adj 11 12)).trans h12_to_0
    · have hk : u.val - 12 < 13 := by omega
      have hueq : u = ⟨12 + (u.val - 12), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hueq]
      exact (hc13_to_12 (13 - (u.val - 12)) (u.val - 12) hk (by omega)).trans h12_to_0
  intro u v
  exact ⟨(hall_to_0 u).trans (h0_to_all v), (hall_to_0 v).trans (h0_to_all u)⟩

/-- Exact distance shells of `obstr25SNC3` at the minimum-out-degree vertex `0`:
`N¹(0) = {1, 2, 3, 4}` (card `4`), `N²(0) = {5, 6, 7, 8}` (card `4`), `N³(0) = {9, 10, 11}` (card `3`). -/
theorem obstr25SNC3_shells_at_zero :
    outLayer obstr25SNC3 0 1 = ({1, 2, 3, 4} : Finset (Fin 25)) ∧
    outLayer obstr25SNC3 0 2 = ({5, 6, 7, 8} : Finset (Fin 25)) ∧
    outLayer obstr25SNC3 0 3 = ({9, 10, 11} : Finset (Fin 25)) ∧
    (outLayer obstr25SNC3 0 1).card = 4 ∧
    (outLayer obstr25SNC3 0 2).card = 4 ∧
    (outLayer obstr25SNC3 0 3).card = 3 := by
  have hL1 : outLayer obstr25SNC3 0 1 = ({1, 2, 3, 4} : Finset (Fin 25)) := by
    rw [outLayer_one]
    ext v
    simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
    simp only [Fin.ext_iff]
    change (obstr25OutList 0).contains v.val = true ↔ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4
    simp only [obstr25OutList, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
  have hB1 : outBall obstr25SNC3 0 1 = ({0, 1, 2, 3, 4} : Finset (Fin 25)) := by
    rw [outBall_succ_eq_union, outBall_zero, hL1]
    ext v; simp [Finset.mem_insert, Finset.mem_singleton]
  have hL2 : outLayer obstr25SNC3 0 2 = ({5, 6, 7, 8} : Finset (Fin 25)) := by
    rw [← outBoundary_outBall_eq_outLayer, hB1]
    ext v
    simp only [DATG.Core.GaloisResidual.mem_outBoundary, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    simp only [Fin.ext_iff]
    change (¬ (v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4)) ∧
      ((obstr25OutList 0).contains v.val = true ∨ (obstr25OutList 1).contains v.val = true ∨
       (obstr25OutList 2).contains v.val = true ∨ (obstr25OutList 3).contains v.val = true ∨
       (obstr25OutList 4).contains v.val = true) ↔
      v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8
    simp only [obstr25OutList, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hB2 : outBall obstr25SNC3 0 2 = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 25)) := by
    rw [outBall_succ_eq_union, hB1, hL2]
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hL3 : outLayer obstr25SNC3 0 3 = ({9, 10, 11} : Finset (Fin 25)) := by
    rw [← outBoundary_outBall_eq_outLayer, hB2]
    ext v
    simp only [DATG.Core.GaloisResidual.mem_outBoundary, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    simp only [Fin.ext_iff]
    change (¬ (v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨
               v.val = 5 ∨ v.val = 6 ∨ v.val = 7 ∨ v.val = 8)) ∧
      ((obstr25OutList 0).contains v.val = true ∨ (obstr25OutList 1).contains v.val = true ∨
       (obstr25OutList 2).contains v.val = true ∨ (obstr25OutList 3).contains v.val = true ∨
       (obstr25OutList 4).contains v.val = true ∨ (obstr25OutList 5).contains v.val = true ∨
       (obstr25OutList 6).contains v.val = true ∨ (obstr25OutList 7).contains v.val = true ∨
       (obstr25OutList 8).contains v.val = true) ↔
      v.val = 9 ∨ v.val = 10 ∨ v.val = 11
    simp only [obstr25OutList, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false]
    omega
  refine ⟨hL1, hL2, hL3, ?_, ?_, ?_⟩
  · rw [hL1]; decide
  · rw [hL2]; decide
  · rw [hL3]; decide

/-- `obstr25SNC3` strictly violates the local single-vertex `SNC(3)` inequality at its
minimum-out-degree vertex `0`: `|B_3^+(0) \ B_1^+(0)| = |N²(0)| + |N³(0)| = 7 < 8 = 2 * d⁺(0)`. -/
theorem obstr25SNC3_violates_local_snc3 :
    (DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0}).card = 7 ∧
    (DATG.Core.GaloisResidual.qOutShell obstr25SNC3 3 0).card = 7 ∧
    (DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0}).card <
      2 * DATG.Targets.CH.outDeg obstr25SNC3 0 := by
  obtain ⟨hL1, hL2, hL3, _, _, _⟩ := obstr25SNC3_shells_at_zero
  have hB1 : outBall obstr25SNC3 0 1 = ({0, 1, 2, 3, 4} : Finset (Fin 25)) := by
    rw [outBall_succ_eq_union, outBall_zero, hL1]
    ext v; simp [Finset.mem_insert, Finset.mem_singleton]
  have hB2 : outBall obstr25SNC3 0 2 = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 25)) := by
    rw [outBall_succ_eq_union, hB1, hL2]
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB3 : outBall obstr25SNC3 0 3 = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} : Finset (Fin 25)) := by
    rw [outBall_succ_eq_union, hB2, hL3]
    ext v; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hr3 : ∀ v : Fin 25, v ∈ DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} ↔
      v ∈ outBall obstr25SNC3 0 3 := fun v => by
    rw [DATG.Core.GaloisResidual.mem_reachBall, mem_outBall, dirDist_le_coe_iff]
    simp
  have hcl : ∀ v : Fin 25, v ∈ DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0} ↔
      v ∈ outBall obstr25SNC3 0 1 := fun v => by
    rw [DATG.Core.GaloisResidual.mem_closedOut, mem_outBall, dirDist_le_coe_iff,
      DATG.Core.GaloisResidual.reachLe_one_iff]
    simp [eq_comm]
  have hshell_eq : DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0} =
      ({5, 6, 7, 8, 9, 10, 11} : Finset (Fin 25)) := by
    ext v
    simp only [Finset.mem_sdiff, hr3, hcl, hB3, hB1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hqshell_eq : DATG.Core.GaloisResidual.qOutShell obstr25SNC3 3 0 =
      ({5, 6, 7, 8, 9, 10, 11} : Finset (Fin 25)) := by
    change DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0} = _
    exact hshell_eq
  have hcard7 : ({5, 6, 7, 8, 9, 10, 11} : Finset (Fin 25)).card = 7 := by decide
  have hd0 := obstr25SNC3_minOutDeg_four.2
  refine ⟨by rw [hshell_eq, hcard7], by rw [hqshell_eq, hcard7], ?_⟩
  rw [hshell_eq, hcard7, hd0]; decide

/-- **Bundled `Fin 25` `δ⁺ = 4` `SNC(3)` Obstruction Witness Theorem (Paper 4 / Helium B1):**
There exists a strongly connected, oriented, `QFree(3)` digraph on `Fin 25` (explicitly
`obstr25SNC3`) with minimum out-degree `δ⁺ = 4` attained at `0`, exact distance shells of sizes
`(4, 4, 3)` at `0`, and `|B_3^+(0) \ B_1^+(0)| = 7 < 8 = 2 * d⁺(0)`. -/
theorem obstr25SNC3_witness :
    Fintype.card (Fin 25) = 25 ∧
    DATG.Targets.CH.QFree obstr25SNC3 3 ∧
    DATG.Core.GaloisResidual.IsOriented obstr25SNC3 ∧
    (∀ u v : Fin 25, DATG.Core.DirectedConnectivity.StronglyReachable obstr25SNC3 u v) ∧
    (∀ v : Fin 25, 4 ≤ DATG.Targets.CH.outDeg obstr25SNC3 v) ∧
    DATG.Targets.CH.outDeg obstr25SNC3 0 = 4 ∧
    (outLayer obstr25SNC3 0 1).card = 4 ∧
    (outLayer obstr25SNC3 0 2).card = 4 ∧
    (outLayer obstr25SNC3 0 3).card = 3 ∧
    (DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0}).card = 7 ∧
    (DATG.Core.GaloisResidual.reachBall obstr25SNC3 3 {0} \
      DATG.Core.GaloisResidual.closedOut obstr25SNC3 {0}).card <
      2 * DATG.Targets.CH.outDeg obstr25SNC3 0 := by
  obtain ⟨_, _, _, hc1, hc2, hc3⟩ := obstr25SNC3_shells_at_zero
  obtain ⟨h7, _, hlt⟩ := obstr25SNC3_violates_local_snc3
  exact ⟨Fintype.card_fin 25, obstr25SNC3_qFree3, obstr25SNC3_isOriented,
    obstr25SNC3_stronglyConnected, obstr25SNC3_minOutDeg_four.1, obstr25SNC3_minOutDeg_four.2,
    hc1, hc2, hc3, h7, hlt⟩

end Obstr25SNC3

end DATG.Targets.CH.FlagSOSCerts

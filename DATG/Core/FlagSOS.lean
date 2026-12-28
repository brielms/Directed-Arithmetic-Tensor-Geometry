/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.TracialSOS
import DATG.Core.DPCG
import Mathlib.Data.Fintype.CardEmbedding

/-!
# DATG.Core.FlagSOS — Finite Flag-Density Algebra & Exact PSD Gram SOS Certificate Engine

Sovereign, maximum-generality finite flag-algebra and sum-of-squares (SOS) matrix certificate
engine built over `DATG.Core.Coverage.Digraph`, bridging directly to `DATG.Core.TracialSOS`
(trace–PSD pairings) and `DATG.Core.DPCG` (simplex weak duality):

1. **Exact Finite Induced-Subdigraph & Rooted Flag Densities (`Coverage.Digraph V`):**
   - Induced embeddings `IsInducedEmb H G f`, counts `embCount`, and falling-factorial
     normalized densities `indDensity : ℚ` / `indDensityR : ℝ` over `Nat.descFactorial |V| m`.
   - Canonical finite labeled digraph type `FinDigraph m` (`|FinDigraph m| = 2 ^ (m * (m - 1))`).
   - Rooted types `σ : FinDigraph k` and flags `Flag hk σ` on `Fin m` (`k ≤ m`), with exact
     counts `flagCount`, densities `flagDensity` / `flagDensityR`, and extension bijection
     `extEmbEquiv`.
   - Exact partition of unity (`sum_indDensity_eq_one`, `sum_flagDensity_eq_one`),
     exact density lifting / chain rule (`indDensity_lift_chain_rule`,
     `flagDensity_lift_chain_rule`), exact unlabeling averaging identity
     (`sum_flagDensity_mul_eq_embCount`, `avg_flagDensity_eq_indDensity`), and the exact finite
     flag-product overlap formula (`flagDensity_mul_eq_joint_add_overlap`,
     `abs_flagDensity_mul_sub_joint_le`, `abs_avg_flagDensity_mul_sub_joint_le`).

2. **Exact-Rational & Real PSD / Gram / LDLᵀ / Schur-Complement Matrix Engine:**
   - Quadratic forms `quadForm` and `IsPSDMatrix` over any ordered commutative ring `R` and
     ordered field `K` (simultaneously covering `ℚ` and `ℝ`).
   - Factored Gram, LDLᵀ, and congruence soundness (`gram_isPSD`, `ldl_isPSD`,
     `congruence_isPSD`), conic closure, block-diagonal characterization (`psd_blockDiag_iff`),
     and the Schur product theorem for Gram/LDLᵀ-factored matrices (`psd_hadamard_of_ldl`).
   - Exact symmetric diagonally dominant PSD (`symm_diagDom_isPSD`) via pairwise SOS.
   - Exact two-sided block Schur complement criterion (`schurComplement_isPSD_iff`,
     `schurComplement_isPSD`, `schurComplement_of_ldl_isPSD`).
   - Rational-to-real and rational-to-complex lifting and trace–PSD pairings bridging to
     `DATG.Core.TracialSOS` (`trace_mul_nonneg_of_isPSD_ldl`,
     `trace_re_mul_ldl_nonneg_complex`, `posSemidef_complex_of_ldl_rat`).

3. **Sovereign Finite Flag-SOS Certificate Verifier & `DPCG` Weak Duality:**
   - Factored multi-type certificates `FlagBlock` and `FlagSOSCert` parameterized by an
     arbitrary hereditary class predicate `theory : FinDigraph M → Prop`.
   - Zero-error quadratic-form nonnegativity (`flagBlock_eval_nonneg`, `flagSOS_quadForm_nonneg`).
   - Certified finite linear density lower bounds (`flagSOS_linear_lower_bound_sharp`,
     `flagSOS_linear_lower_bound`) with explicit closed-form `C / n` error constant.
   - Simplex representation `densitySimplex` and weak duality bridge (`dpcg_flagSOS_weak_duality`,
     `dpcg_flagSOS_row_lower_bound`) to `DATG.Core.DPCG`.
   - Balanced lexicographic blow-up `lexBlowup`, exact blow-up invariance of with-replacement
     induced densities (`homIndDensity`, `lexBlowup_homIndDensity_eq`), quantitative `O(1/t)`
     convergence (`abs_indDensity_lexBlowup_sub_homIndDensity_le`), zero-error asymptotic lower
     bound (`flagSOS_homIndDensity_ge_gamma`), and generic error-free blow-up elimination
     (`flagSOS_error_free_of_blowup`, `flagSOS_error_free_of_blowup_pred`).

4. **Canonical General Benchmark Applications:**
   - Exact finite **Goodman Identity** (`goodman_exact_identity`) and **Goodman's Theorem (1959)**
     (`goodman_triangle_density_bound`) proved directly via an explicit 1-type `FlagSOSCert ℚ 3`.
   - **Mantel's Triangle-Free Bound** (`mantel_exact_edge_bound`, `mantel_density_bound`) proved
     via the 1-type Flag-SOS Cauchy–Schwarz certificate.
   - **Directed Out-Cherry Cauchy–Schwarz Density Law** (`outCherry_density_ge_arc_sq`) and exact
     **Tournament Triple Identities & Variance Bounds** (`tournament_triple_partition`,
     `tournament_trans_eq_sum_choose_two`, `tournament_twoPath_eq_three_c3_add_trans`,
     `tournament_c3_variance_identity`, `tournament_c3_le_odd`, `tournament_c3_le_even`,
     `tournament_cyc3_density_le`).
-/

namespace DATG.Core.FlagSOS

open Finset Matrix
open scoped BigOperators
open DATG.Core.Coverage

/-! ## Section 1: Falling-Factorial & Embedding Helpers -/

section FallingFactorial

/-- Falling factorial additivity: `n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b`. -/
lemma descFactorial_add (n a b : ℕ) :
    n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : n - (a + b) = n - a - b := by omega
    rw [hsub]
    ring

/-- Splitting a falling factorial along `m ≤ M`. -/
lemma descFactorial_mul_split {m M n : ℕ} (hm : m ≤ M) :
    n.descFactorial M = n.descFactorial m * (n - m).descFactorial (M - m) := by
  have h : M = m + (M - m) := by omega
  conv_lhs => rw [h]
  exact descFactorial_add n m (M - m)

/-- Peeling off the leading factor of `n.descFactorial m` for `1 ≤ m`. -/
lemma descFactorial_eq_mul_pred {n m : ℕ} (hm : 1 ≤ m) :
    n.descFactorial m = n * (n - 1).descFactorial (m - 1) := by
  have h : m = 1 + (m - 1) := by omega
  conv_lhs => rw [h]
  rw [descFactorial_add, Nat.descFactorial_one]

/-- Monotonicity of `descFactorial` in the base argument. -/
lemma descFactorial_le_descFactorial_left {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (m : ℕ) :
    n₁.descFactorial m ≤ n₂.descFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (by omega) ih

/-- Submultiplicativity: `n.descFactorial (a + b) ≤ n.descFactorial a * n.descFactorial b`. -/
lemma descFactorial_add_le_mul (n a b : ℕ) :
    n.descFactorial (a + b) ≤ n.descFactorial a * n.descFactorial b := by
  rw [descFactorial_add]
  exact Nat.mul_le_mul_left _ (descFactorial_le_descFactorial_left (Nat.sub_le n a) b)

/-- Positivity of `n.descFactorial m` whenever `m ≤ n`. -/
lemma descFactorial_pos_of_le {m n : ℕ} (h : m ≤ n) : 0 < n.descFactorial m :=
  Nat.descFactorial_pos.mpr h

/-- Cardinality of embeddings `Fin m ↪ V` equals `(Fintype.card V).descFactorial m`. -/
lemma card_fin_embedding (m : ℕ) (V : Type*) [Fintype V] :
    Fintype.card (Fin m ↪ V) = (Fintype.card V).descFactorial m := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin]

/-- Bijection between embeddings `Fin l ↪ α` fixing `a ↦ v` and embeddings
`Fin (l - 1) ↪ {x : α // x ≠ v}`. -/
def fixCoordEmbEquiv {l : ℕ} {α : Type*} (a : Fin l) (v : α) :
    {ψ : Fin l ↪ α // ψ a = v} ≃ (Fin (l - 1) ↪ {x : α // x ≠ v}) where
  toFun ψ :=
    { toFun := fun j =>
        ⟨ψ.1 (if hj : j.val < a.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩), by
          intro heq
          have harg := ψ.1.injective (heq.trans ψ.2.symm)
          by_cases hj : j.val < a.val
          · simp only [hj, dite_true, Fin.ext_iff] at harg; omega
          · simp only [hj, dite_false, Fin.ext_iff] at harg; omega⟩
      inj' := by
        intro j₁ j₂ h
        have hv : ψ.1 (if hj : j₁.val < a.val then ⟨j₁.val, by omega⟩ else ⟨j₁.val + 1, by omega⟩) =
            ψ.1 (if hj : j₂.val < a.val then ⟨j₂.val, by omega⟩ else ⟨j₂.val + 1, by omega⟩) :=
          congr_arg Subtype.val h
        have harg := congr_arg Fin.val (ψ.1.injective hv)
        by_cases h1 : j₁.val < a.val <;> by_cases h2 : j₂.val < a.val <;>
          simp only [h1, h2, dite_true, dite_false] at harg <;>
          exact Fin.ext (by omega) }
  invFun η :=
    { val :=
        { toFun := fun i =>
            if hi : i.val = a.val then v
            else if hlt : i.val < a.val then (η ⟨i.val, by omega⟩).1
            else (η ⟨i.val - 1, by omega⟩).1
          inj' := by
            intro i₁ i₂ heq
            by_cases h1 : i₁.val = a.val <;> by_cases h2 : i₂.val = a.val
            · exact Fin.ext (by omega)
            · exfalso
              simp only [h1, h2, dite_true, dite_false] at heq
              by_cases l2 : i₂.val < a.val
              · simp only [l2, dite_true] at heq; exact (η ⟨i₂.val, by omega⟩).2 heq.symm
              · simp only [l2, dite_false] at heq; exact (η ⟨i₂.val - 1, by omega⟩).2 heq.symm
            · exfalso
              simp only [h1, h2, dite_true, dite_false] at heq
              by_cases l1 : i₁.val < a.val
              · simp only [l1, dite_true] at heq; exact (η ⟨i₁.val, by omega⟩).2 heq
              · simp only [l1, dite_false] at heq; exact (η ⟨i₁.val - 1, by omega⟩).2 heq
            · simp only [h1, h2, dite_false] at heq
              by_cases l1 : i₁.val < a.val <;> by_cases l2 : i₂.val < a.val <;>
                simp only [l1, l2, dite_true, dite_false] at heq
              · have harg := congr_arg Fin.val (η.injective (Subtype.ext heq))
                dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega)
              · have harg := congr_arg Fin.val (η.injective (Subtype.ext heq))
                dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega)
              · have harg := congr_arg Fin.val (η.injective (Subtype.ext heq))
                dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega)
              · have harg := congr_arg Fin.val (η.injective (Subtype.ext heq))
                dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega) }
      property := by simp }
  left_inv ψ := by
    apply Subtype.ext
    ext i
    change (if hi : i.val = a.val then v
      else if hlt : i.val < a.val then
        ψ.1 (if hj : i.val < a.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩)
      else
        ψ.1 (if hj : i.val - 1 < a.val then ⟨i.val - 1, by omega⟩ else ⟨i.val - 1 + 1, by omega⟩)) = ψ.1 i
    by_cases h1 : i.val = a.val
    · rw [dite_eq_left h1]
      have hi : i = a := Fin.ext h1
      subst hi; exact ψ.2.symm
    · rw [dite_eq_right h1]
      by_cases hlt : i.val < a.val
      · rw [dite_eq_left hlt, dite_eq_left hlt]
      · rw [dite_eq_right hlt, dite_eq_right (by omega : ¬ (i.val - 1 < a.val))]
        exact congr_arg ψ.1 (Fin.ext (by dsimp only; omega))
  right_inv η := by
    ext j
    show (if hi : (if hj : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val = a.val
        then v
        else if hlt : (if hj : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val < a.val
        then (η ⟨(if hj : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val, by omega⟩).1
        else (η ⟨(if hj : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val - 1, by omega⟩).1) = (η j).1
    by_cases hj : j.val < a.val
    · have hv : (if hj' : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val = j.val := by
        rw [dite_eq_left hj]
      rw [dite_eq_right (by omega : ¬ ((if hj' : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val = a.val)),
        dite_eq_left (by omega : (if hj' : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val < a.val)]
      exact congr_arg (fun x => (η x).1) (Fin.ext (by dsimp only [Fin.val_mk]; exact hv))
    · have hv : (if hj' : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val = j.val + 1 := by
        rw [dite_eq_right hj]
      rw [dite_eq_right (by omega : ¬ ((if hj' : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val = a.val)),
        dite_eq_right (by omega : ¬ ((if hj' : j.val < a.val then (⟨j.val, by omega⟩ : Fin l) else ⟨j.val + 1, by omega⟩).val < a.val))]
      exact congr_arg (fun x => (η x).1) (Fin.ext (by dsimp only [Fin.val_mk]; omega))

/-- Exact count of embeddings `Fin l ↪ α` sending a given coordinate `a` to a given `v`. -/
lemma card_fixCoordEmb {l : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (a : Fin l) (v : α) :
    (Finset.univ.filter fun ψ : Fin l ↪ α => ψ a = v).card =
      (Fintype.card α - 1).descFactorial (l - 1) := by
  have h1 : (Finset.univ.filter fun ψ : Fin l ↪ α => ψ a = v).card =
      Fintype.card {ψ : Fin l ↪ α // ψ a = v} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr (fixCoordEmbEquiv a v), card_fin_embedding]
  have hsub : Fintype.card {x : α // x ≠ v} = Fintype.card α - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hsub]

/-- Exact union bound on the number of overlapping pairs of embeddings
`(ψ₁ : Fin l₁ ↪ α, ψ₂ : Fin l₂ ↪ α)` sharing at least one image vertex. -/
lemma card_overlapping_emb_pairs_le {l₁ l₂ : ℕ} {α : Type*} [Fintype α] [DecidableEq α] :
    (Finset.univ.filter fun p : (Fin l₁ ↪ α) × (Fin l₂ ↪ α) =>
      ∃ a : Fin l₁, ∃ b : Fin l₂, p.1 a = p.2 b).card ≤
      l₁ * l₂ * Fintype.card α *
        (Fintype.card α - 1).descFactorial (l₁ - 1) *
        (Fintype.card α - 1).descFactorial (l₂ - 1) := by
  let S : (Fin l₁ × Fin l₂) × α → Finset ((Fin l₁ ↪ α) × (Fin l₂ ↪ α)) := fun x =>
    (Finset.univ.filter fun ψ₁ : Fin l₁ ↪ α => ψ₁ x.1.1 = x.2) ×ˢ
      (Finset.univ.filter fun ψ₂ : Fin l₂ ↪ α => ψ₂ x.1.2 = x.2)
  have hsub : (Finset.univ.filter fun p : (Fin l₁ ↪ α) × (Fin l₂ ↪ α) =>
      ∃ a : Fin l₁, ∃ b : Fin l₂, p.1 a = p.2 b) ⊆ Finset.univ.biUnion S := by
    intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨a, b, hab⟩
    exact Finset.mem_biUnion.mpr ⟨((a, b), p.1 a), Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩⟩⟩
  calc (Finset.univ.filter fun p : (Fin l₁ ↪ α) × (Fin l₂ ↪ α) =>
          ∃ a : Fin l₁, ∃ b : Fin l₂, p.1 a = p.2 b).card
      ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ x : (Fin l₁ × Fin l₂) × α, (S x).card := Finset.card_biUnion_le
    _ = ∑ _x : (Fin l₁ × Fin l₂) × α,
          (Fintype.card α - 1).descFactorial (l₁ - 1) *
          (Fintype.card α - 1).descFactorial (l₂ - 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [S, Finset.card_product, card_fixCoordEmb]
    _ = l₁ * l₂ * Fintype.card α *
          (Fintype.card α - 1).descFactorial (l₁ - 1) *
          (Fintype.card α - 1).descFactorial (l₂ - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          smul_eq_mul]
        ring

/-- Bijection between disjoint pairs of embeddings `(Fin l₁ ↪ α, Fin l₂ ↪ α)` and
embeddings `Fin (l₁ + l₂) ↪ α`. -/
def disjointEmbPairEquiv {l₁ l₂ : ℕ} {α : Type*} :
    {p : (Fin l₁ ↪ α) × (Fin l₂ ↪ α) // ∀ a : Fin l₁, ∀ b : Fin l₂, p.1 a ≠ p.2 b} ≃
      (Fin (l₁ + l₂) ↪ α) where
  toFun p :=
    { toFun := fun i =>
        if h : i.val < l₁ then p.1.1 ⟨i.val, h⟩
        else p.1.2 ⟨i.val - l₁, by omega⟩
      inj' := by
        intro i₁ i₂ heq
        by_cases h1 : i₁.val < l₁ <;> by_cases h2 : i₂.val < l₁ <;>
          simp only [h1, h2, dite_true, dite_false] at heq
        · have harg := congr_arg Fin.val (p.1.1.injective heq)
          dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega)
        · exact (p.2 ⟨i₁.val, h1⟩ ⟨i₂.val - l₁, by omega⟩ heq).elim
        · exact (p.2 ⟨i₂.val, h2⟩ ⟨i₁.val - l₁, by omega⟩ heq.symm).elim
        · have harg := congr_arg Fin.val (p.1.2.injective heq)
          dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega) }
  invFun η :=
    { val :=
        ( { toFun := fun a => η ⟨a.val, by omega⟩
            inj' := fun _ _ h => Fin.ext (by
              have harg := congr_arg Fin.val (η.injective h)
              dsimp only [Fin.val_mk] at harg; exact harg) },
          { toFun := fun b => η ⟨l₁ + b.val, by omega⟩
            inj' := fun _ _ h => Fin.ext (by
              have harg := congr_arg Fin.val (η.injective h)
              dsimp only [Fin.val_mk] at harg; omega) } )
      property := by
        intro a b heq
        have harg := congr_arg Fin.val (η.injective heq)
        dsimp only [Fin.val_mk] at harg
        omega }
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · ext a; change (if h : a.val < l₁ then p.1.1 ⟨a.val, h⟩ else p.1.2 ⟨a.val - l₁, by omega⟩) = p.1.1 a
      rw [dite_eq_left a.isLt]
    · ext b; change (if h : l₁ + b.val < l₁ then p.1.1 ⟨l₁ + b.val, h⟩ else p.1.2 ⟨l₁ + b.val - l₁, by omega⟩) = p.1.2 b
      rw [dite_eq_right (by omega : ¬ (l₁ + b.val < l₁))]
      exact congr_arg p.1.2 (Fin.ext (by dsimp only; omega))
  right_inv η := by
    ext i
    change (if h : i.val < l₁ then η ⟨i.val, by omega⟩
      else η ⟨l₁ + (i.val - l₁), by omega⟩) = η i
    by_cases h : i.val < l₁
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact congr_arg η (Fin.ext (by dsimp only; omega))

/-- Exact overlap difference identity for falling factorials:
`N.descFactorial l₁ * N.descFactorial l₂ - N.descFactorial (l₁ + l₂)` is at most
`l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) * (N - 1).descFactorial (l₂ - 1)`. -/
lemma descFactorial_mul_sub_add_le (N l₁ l₂ : ℕ) :
    N.descFactorial l₁ * N.descFactorial l₂ - N.descFactorial (l₁ + l₂) ≤
      l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) * (N - 1).descFactorial (l₂ - 1) := by
  classical
  let all : Finset ((Fin l₁ ↪ Fin N) × (Fin l₂ ↪ Fin N)) := Finset.univ
  let disj := all.filter fun p => ∀ a : Fin l₁, ∀ b : Fin l₂, p.1 a ≠ p.2 b
  let ovlp := all.filter fun p => ∃ a : Fin l₁, ∃ b : Fin l₂, p.1 a = p.2 b
  have hpart : disj.card + ovlp.card = all.card := by
    have hdisj : Disjoint disj ovlp := by
      rw [Finset.disjoint_filter]
      rintro p _ hd ⟨a, b, hab⟩
      exact hd a b hab
    have hunion : disj ∪ ovlp = all := by
      ext p
      simp only [disj, ovlp, Finset.mem_union, Finset.mem_filter, all, Finset.mem_univ, true_and,
        iff_true]
      by_cases h : ∃ a : Fin l₁, ∃ b : Fin l₂, p.1 a = p.2 b
      · exact Or.inr h
      · push Not at h; exact Or.inl h
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hall_card : all.card = N.descFactorial l₁ * N.descFactorial l₂ := by
    simp only [all, Finset.card_univ, Fintype.card_prod, card_fin_embedding, Fintype.card_fin]
  have hdisj_card : disj.card = N.descFactorial (l₁ + l₂) := by
    change (Finset.univ.filter fun p : (Fin l₁ ↪ Fin N) × (Fin l₂ ↪ Fin N) =>
      ∀ a : Fin l₁, ∀ b : Fin l₂, p.1 a ≠ p.2 b).card = N.descFactorial (l₁ + l₂)
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr disjointEmbPairEquiv, card_fin_embedding, Fintype.card_fin]
  have hdiff : N.descFactorial l₁ * N.descFactorial l₂ - N.descFactorial (l₁ + l₂) = ovlp.card := by
    omega
  rw [hdiff]
  simpa [Fintype.card_fin] using card_overlapping_emb_pairs_le (l₁ := l₁) (l₂ := l₂) (α := Fin N)

/-- Exact count of extensions `f : Fin m ↪ V` agreeing with `φ : Fin k ↪ V` on `Fin k`. -/
def extEmbEquiv {k m : ℕ} {V : Type*} (hk : k ≤ m) (φ : Fin k ↪ V) :
    {f : Fin m ↪ V // ∀ i : Fin k, f (i.castLE hk) = φ i} ≃
      (Fin (m - k) ↪ {v : V // v ∉ Set.range φ}) where
  toFun f :=
    { toFun := fun j =>
        ⟨f.1 ⟨k + j.val, by omega⟩, by
          rintro ⟨i, hi⟩
          have h := congr_arg Fin.val (f.1.injective ((f.2 i).trans hi))
          simp only [Fin.val_castLE] at h
          omega⟩
      inj' := fun j₁ j₂ h => by
        have harg := congr_arg Fin.val (f.1.injective (congr_arg Subtype.val h))
        dsimp only [Fin.val_mk] at harg
        exact Fin.ext (by omega) }
  invFun ψ :=
    { val :=
        { toFun := fun i =>
            if h : i.val < k then φ ⟨i.val, h⟩
            else (ψ ⟨i.val - k, by omega⟩).1
          inj' := by
            intro i₁ i₂ heq
            by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k <;>
              simp only [h1, h2, dite_true, dite_false] at heq
            · have := congr_arg Fin.val (φ.injective heq); exact Fin.ext this
            · exact ((ψ ⟨i₂.val - k, by omega⟩).2 ⟨⟨i₁.val, h1⟩, heq⟩).elim
            · exact ((ψ ⟨i₁.val - k, by omega⟩).2 ⟨⟨i₂.val, h2⟩, heq.symm⟩).elim
            · have harg := congr_arg Fin.val (ψ.injective (Subtype.ext heq))
              dsimp only [Fin.val_mk] at harg
              exact Fin.ext (by omega) }
      property := fun i => by
        change (if h : (i.castLE hk).val < k then φ ⟨(i.castLE hk).val, h⟩
          else (ψ ⟨(i.castLE hk).val - k, by omega⟩).1) = φ i
        rw [dite_eq_left (by simp [Fin.val_castLE])]
        exact congr_arg φ (Fin.ext rfl) }
  left_inv f := by
    apply Subtype.ext
    ext i
    change (if h : i.val < k then φ ⟨i.val, h⟩
      else f.1 ⟨k + (i.val - k), by omega⟩) = f.1 i
    by_cases h : i.val < k
    · rw [dite_eq_left h]
      rw [← f.2 ⟨i.val, h⟩]; rfl
    · rw [dite_eq_right h]
      exact congr_arg f.1 (Fin.ext (by dsimp only; omega))
  right_inv ψ := by
    ext j
    change (if h : k + j.val < k then φ ⟨k + j.val, h⟩
      else (ψ ⟨k + j.val - k, by omega⟩).1) = (ψ j).1
    rw [dite_eq_right (by omega : ¬ (k + j.val < k))]
    exact congr_arg (fun x => (ψ x).1) (Fin.ext (by dsimp only; omega))

/-- Exact count of extensions of `φ : Fin k ↪ V` to `Fin m ↪ V`. -/
lemma card_extEmb {k m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hk : k ≤ m) (φ : Fin k ↪ V) :
    (Finset.univ.filter fun f : Fin m ↪ V => ∀ i : Fin k, f (i.castLE hk) = φ i).card =
      (Fintype.card V - k).descFactorial (m - k) := by
  classical
  have h1 : (Finset.univ.filter fun f : Fin m ↪ V => ∀ i : Fin k, f (i.castLE hk) = φ i).card =
      Fintype.card {f : Fin m ↪ V // ∀ i : Fin k, f (i.castLE hk) = φ i} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr (extEmbEquiv hk φ), card_fin_embedding]
  have hcard : Fintype.card {v : V // v ∉ Set.range φ} = Fintype.card V - k := by
    have hrange : (Finset.univ.filter fun v : V => v ∈ Set.range φ) = Finset.univ.image φ := by
      ext v; simp [Set.mem_range]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype, hrange,
      Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

end FallingFactorial

/-! ## Section 2: Finite Induced-Subdigraph & Rooted Flag-Density Algebra -/

section FlagDensityAlgebra

/-- A labeled loopless digraph on `Fin m` with Boolean adjacency (digons allowed). -/
@[ext]
structure FinDigraph (m : ℕ) where
  /-- Boolean adjacency relation (`adj i j = true` means `i → j`). -/
  adj : Fin m → Fin m → Bool
  /-- No self-loops. -/
  loopless : ∀ i : Fin m, adj i i = false

/-- Equivalence between `FinDigraph m` and Boolean functions on ordered distinct pairs. -/
def finDigraphEquiv (m : ℕ) :
    FinDigraph m ≃ ({p : Fin m × Fin m // p.1 ≠ p.2} → Bool) where
  toFun H p := H.adj p.1.1 p.1.2
  invFun f :=
    { adj := fun i j => if h : i = j then false else f ⟨(i, j), h⟩
      loopless := fun i => by simp }
  left_inv H := by
    ext i j
    by_cases h : i = j
    · subst h; simp [H.loopless i]
    · simp [h]
  right_inv f := by
    funext ⟨⟨i, j⟩, h⟩
    simp [h]

instance (m : ℕ) : DecidableEq (FinDigraph m) :=
  (finDigraphEquiv m).decidableEq

instance (m : ℕ) : Fintype (FinDigraph m) :=
  Fintype.ofEquiv _ (finDigraphEquiv m).symm

/-- Exact count of labeled loopless digraphs on `Fin m`: `2 ^ (m * (m - 1))`. -/
theorem card_finDigraph (m : ℕ) :
    Fintype.card (FinDigraph m) = 2 ^ (m * (m - 1)) := by
  rw [Fintype.card_congr (finDigraphEquiv m), Fintype.card_fun, Fintype.card_bool]
  congr 1
  rw [Fintype.card_subtype_compl]
  have hdiag : Fintype.card {p : Fin m × Fin m // p.1 = p.2} = m := by
    have e : {p : Fin m × Fin m // p.1 = p.2} ≃ Fin m :=
      { toFun := fun p => p.1.1
        invFun := fun i => ⟨(i, i), rfl⟩
        left_inv := fun ⟨⟨i, j⟩, h⟩ => by
          dsimp only at h ⊢
          subst h; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [hdiag, Fintype.card_prod, Fintype.card_fin]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    exact this

/-- View a labeled Boolean `FinDigraph m` as a `DATG.Core.Coverage.Digraph (Fin m)`. -/
def FinDigraph.toDigraph {m : ℕ} (H : FinDigraph m) : Digraph (Fin m) where
  adj i j := H.adj i j = true
  loopless i := by simp [H.loopless i]

/-- Pull back a `Digraph V` along an embedding `f : W ↪ V`. -/
def pullbackDigraph {W V : Type*} (G : Digraph V) (f : W ↪ V) : Digraph W where
  adj u v := G.adj (f u) (f v)
  loopless v := G.loopless (f v)

/-- Convert any `Digraph (Fin m)` into its unique Boolean `FinDigraph m`. -/
noncomputable def toFinDigraph {m : ℕ} (H : Digraph (Fin m)) : FinDigraph m := by
  classical
  exact
    { adj := fun i j => decide (H.adj i j)
      loopless := fun i => decide_eq_false (H.loopless i) }

@[simp]
lemma toFinDigraph_adj {m : ℕ} (H : Digraph (Fin m)) (i j : Fin m) :
    (toFinDigraph H).adj i j = true ↔ H.adj i j := by
  classical
  simp [toFinDigraph]

@[simp]
lemma toFinDigraph_toDigraph {m : ℕ} (H : Digraph (Fin m)) :
    (toFinDigraph H).toDigraph = H := by
  ext i j
  exact toFinDigraph_adj H i j

@[simp]
lemma toFinDigraph_of_finDigraph {m : ℕ} (H : FinDigraph m) :
    toFinDigraph H.toDigraph = H := by
  ext i j
  exact Bool.eq_iff_iff.mpr (toFinDigraph_adj H.toDigraph i j)

/-- An induced embedding of digraph `H` into digraph `G`: injective and preserving/reflecting
all directed adjacencies. -/
def IsInducedEmb {W V : Type*} (H : Digraph W) (G : Digraph V) (f : W → V) : Prop :=
  Function.Injective f ∧ ∀ u v : W, H.adj u v ↔ G.adj (f u) (f v)

lemma IsInducedEmb.id {V : Type*} (G : Digraph V) : IsInducedEmb G G _root_.id :=
  ⟨Function.injective_id, fun _ _ => Iff.rfl⟩

lemma IsInducedEmb.comp {U W V : Type*} {F : Digraph U} {H : Digraph W} {G : Digraph V}
    {g : U → W} {f : W → V} (hg : IsInducedEmb F H g) (hf : IsInducedEmb H G f) :
    IsInducedEmb F G (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun u v => (hg.2 u v).trans (hf.2 (g u) (g v))⟩

lemma isInducedEmb_pullback_iff {W V : Type*} (H : Digraph W) (G : Digraph V) (f : W ↪ V) :
    IsInducedEmb H G f ↔ H = pullbackDigraph G f := by
  constructor
  · rintro ⟨_, h⟩
    ext u v
    exact h u v
  · rintro rfl
    exact ⟨f.injective, fun _ _ => Iff.rfl⟩

/-- Uniqueness and existence: every `f : Fin m ↪ V` induces a unique `H : FinDigraph m` in `G`. -/
lemma isInducedEmb_finDigraph_iff {m : ℕ} {V : Type*} (H : FinDigraph m) (G : Digraph V)
    (f : Fin m ↪ V) :
    IsInducedEmb H.toDigraph G f ↔ H = toFinDigraph (pullbackDigraph G f) := by
  constructor
  · rintro ⟨_, h⟩
    ext i j
    exact Bool.eq_iff_iff.mpr ((h i j).trans (toFinDigraph_adj (pullbackDigraph G f) i j).symm)
  · rintro rfl
    refine ⟨f.injective, fun i j => ?_⟩
    exact toFinDigraph_adj (pullbackDigraph G f) i j

/-- Transporting `IsInducedEmb` along an embedding `e : W₁ ↪ W₂` preserves inducedness of the
composed embedding. -/
lemma isInducedEmb_comp_iff {U W V : Type*} {H : Digraph W} {G : Digraph V}
    (g : U ↪ W) (f : W ↪ V) (hg : IsInducedEmb (pullbackDigraph H g) H g)
    (hf : IsInducedEmb H G f) :
    IsInducedEmb (pullbackDigraph H g) G (g.trans f) :=
  hg.comp hf

/-- Finite set of all induced embeddings of `H` into `G`. -/
noncomputable def indEmbs {W V : Type*} [Fintype W] [Fintype V]
    (H : Digraph W) (G : Digraph V) : Finset (W ↪ V) := by
  classical
  exact Finset.univ.filter fun f => IsInducedEmb H G f

lemma mem_indEmbs {W V : Type*} [Fintype W] [Fintype V]
    {H : Digraph W} {G : Digraph V} {f : W ↪ V} :
    f ∈ indEmbs H G ↔ IsInducedEmb H G f := by
  classical
  simp [indEmbs]

/-- Exact count of labeled induced embeddings of `H` into `G`. -/
noncomputable def embCount {W V : Type*} [Fintype W] [Fintype V]
    (H : Digraph W) (G : Digraph V) : ℕ :=
  (indEmbs H G).card

/-- Exact rational induced-subdigraph density normalized by `(|V|).descFactorial m`. -/
noncomputable def indDensity {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) : ℚ :=
  (embCount H G : ℚ) / ((Fintype.card V).descFactorial m : ℚ)

/-- Exact real induced-subdigraph density normalized by `(|V|).descFactorial m`. -/
noncomputable def indDensityR {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) : ℝ :=
  (indDensity H G : ℝ)

lemma indDensity_nonneg {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) :
    0 ≤ indDensity H G := by
  unfold indDensity
  positivity

lemma indDensityR_nonneg {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) :
    0 ≤ indDensityR H G := by
  unfold indDensityR
  exact_mod_cast indDensity_nonneg H G

lemma embCount_le_descFactorial {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) :
    embCount H G ≤ (Fintype.card V).descFactorial m := by
  rw [← card_fin_embedding m V]
  exact Finset.card_le_univ _

lemma indDensity_le_one {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) :
    indDensity H G ≤ 1 := by
  unfold indDensity
  by_cases h : (Fintype.card V).descFactorial m = 0
  · simp [h]
  · have hpos : (0 : ℚ) < ((Fintype.card V).descFactorial m : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_one hpos]
    exact_mod_cast embCount_le_descFactorial H G

/-- Invariance of `embCount` under digraph isomorphism of the target `G`. -/
theorem embCount_comap {W V₁ V₂ : Type*} [Fintype W] [Fintype V₁] [Fintype V₂]
    (H : Digraph W) (G : Digraph V₂) (e : V₁ ≃ V₂) :
    embCount H (G.comap e) = embCount H G := by
  classical
  unfold embCount
  refine Finset.card_bij (fun f _ => f.trans e.toEmbedding) ?_ ?_ ?_
  · intro f hf
    rw [mem_indEmbs] at hf ⊢
    exact ⟨e.injective.comp hf.1, fun u v => hf.2 u v⟩
  · intro f₁ _ f₂ _ h
    ext u
    exact e.injective (congr_fun (congr_arg DFunLike.coe h) u)
  · intro g hg
    refine ⟨g.trans e.symm.toEmbedding, ?_, ?_⟩
    · rw [mem_indEmbs] at hg ⊢
      refine ⟨e.symm.injective.comp hg.1, fun u v => ?_⟩
      simpa [Digraph.comap] using hg.2 u v
    · ext u; simp

/-- Invariance of `indDensity` under digraph isomorphism of the target `G`. -/
theorem indDensity_comap {m : ℕ} {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (H : Digraph (Fin m)) (G : Digraph V₂) (e : V₁ ≃ V₂) :
    indDensity H (G.comap e) = indDensity H G := by
  simp only [indDensity, embCount_comap, Fintype.card_congr e]

/-- Invariance of `embCount` under relabeling of the pattern digraph `H`. -/
theorem embCount_comap_left {W₁ W₂ V : Type*} [Fintype W₁] [Fintype W₂] [Fintype V]
    (H : Digraph W₂) (G : Digraph V) (e : W₁ ≃ W₂) :
    embCount (H.comap e) G = embCount H G := by
  classical
  unfold embCount
  refine Finset.card_bij (fun f _ => e.symm.toEmbedding.trans f) ?_ ?_ ?_
  · intro f hf
    rw [mem_indEmbs] at hf ⊢
    refine ⟨hf.1.comp e.symm.injective, fun u v => ?_⟩
    simpa [Digraph.comap] using hf.2 (e.symm u) (e.symm v)
  · intro f₁ _ f₂ _ h
    ext u
    have := congr_fun (congr_arg DFunLike.coe h) (e u)
    simpa using this
  · intro g hg
    refine ⟨e.toEmbedding.trans g, ?_, ?_⟩
    · rw [mem_indEmbs] at hg ⊢
      exact ⟨hg.1.comp e.injective, fun u v => hg.2 (e u) (e v)⟩
    · ext u; simp

/-- Exact sum of induced embedding counts over all labeled digraphs on `Fin m`. -/
theorem sum_embCount_eq_descFactorial (m : ℕ) {V : Type*} [Fintype V] (G : Digraph V) :
    ∑ H : FinDigraph m, embCount H.toDigraph G = (Fintype.card V).descFactorial m := by
  classical
  rw [← card_fin_embedding m V]
  have hsum : ∑ H : FinDigraph m, embCount H.toDigraph G =
      ∑ H : FinDigraph m,
        ((Finset.univ : Finset (Fin m ↪ V)).filter fun f =>
          toFinDigraph (pullbackDigraph G f) = H).card := by
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold embCount indEmbs
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isInducedEmb_finDigraph_iff, eq_comm]
  rw [hsum]
  simpa using (Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Fin m ↪ V)))
    (t := (Finset.univ : Finset (FinDigraph m)))
    (g := fun f => toFinDigraph (pullbackDigraph G f)))

/-- **Exact Partition of Unity for Induced-Subdigraph Densities (`ℚ`):**
for every finite digraph `G` with `m ≤ |V|`, the densities over all labeled digraphs on
`Fin m` sum identically to `1`. -/
theorem sum_indDensity_eq_one {m : ℕ} {V : Type*} [Fintype V] (G : Digraph V)
    (hm : m ≤ Fintype.card V) :
    ∑ H : FinDigraph m, indDensity H.toDigraph G = 1 := by
  unfold indDensity
  rw [← Finset.sum_div]
  have hpos : ((Fintype.card V).descFactorial m : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le hm).ne'
  rw [← Nat.cast_sum, sum_embCount_eq_descFactorial, div_self hpos]

/-- **Exact Partition of Unity for Induced-Subdigraph Densities (`ℝ`).** -/
theorem sum_indDensityR_eq_one {m : ℕ} {V : Type*} [Fintype V] (G : Digraph V)
    (hm : m ≤ Fintype.card V) :
    ∑ H : FinDigraph m, indDensityR H.toDigraph G = 1 := by
  unfold indDensityR
  exact_mod_cast sum_indDensity_eq_one G hm

/-- Counting pairs `(g : Fin m ↪ Fin M, f : Fin M ↪ V)` with a fixed composite `h = g.trans f`. -/
private lemma card_factorizations_eq {m M : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (h : Fin m ↪ V) :
    ((Finset.univ : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V))).filter
      fun p => p.1.trans p.2 = h).card =
      M.descFactorial m * (Fintype.card V - m).descFactorial (M - m) := by
  classical
  have hfib : ((Finset.univ : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V))).filter
      fun p => p.1.trans p.2 = h).card =
      ∑ g : Fin m ↪ Fin M,
        ((Finset.univ : Finset (Fin M ↪ V)).filter fun f => g.trans f = h).card := by
    have heq : ((Finset.univ : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V))).filter
        fun p => p.1.trans p.2 = h) =
        Finset.univ.biUnion fun g : Fin m ↪ Fin M =>
          ((Finset.univ : Finset (Fin M ↪ V)).filter fun f => g.trans f = h).image (fun f => (g, f)) := by
      ext ⟨g, f⟩
      simp [eq_comm]
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun g _ => ?_
      exact Finset.card_image_of_injective _ (fun _ _ hp => (Prod.mk.inj hp).2)
    · intro g₁ _ g₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm
  rw [hfib]
  have hconst : ∀ g : Fin m ↪ Fin M,
      ((Finset.univ : Finset (Fin M ↪ V)).filter fun f => g.trans f = h).card =
        (Fintype.card V - m).descFactorial (M - m) := by
    intro g
    by_cases hm : m ≤ M
    · let eM : Fin M ≃ Fin M := by
        let gExt : Fin m ↪ Fin M := g
        have hcomp_card : Fintype.card {x : Fin M // x ∉ Set.range gExt} = M - m := by
          have hr : (Finset.univ.filter fun x : Fin M => x ∈ Set.range gExt) =
              Finset.univ.image gExt := by ext x; simp [Set.mem_range]
          rw [Fintype.card_subtype_compl, Fintype.card_subtype, hr,
            Finset.card_image_of_injective _ gExt.injective, Finset.card_univ, Fintype.card_fin,
            Fintype.card_fin]
        let eRest : Fin (M - m) ≃ {x : Fin M // x ∉ Set.range gExt} :=
          Fintype.equivOfCardEq (by rw [Fintype.card_fin]; exact hcomp_card.symm)
        exact
          { toFun := fun i =>
              if hi : i.val < m then gExt ⟨i.val, hi⟩
              else (eRest ⟨i.val - m, by omega⟩).1
            invFun := fun x =>
              if hx : x ∈ Set.range gExt then
                ⟨(Classical.choose hx).val, by omega⟩
              else ⟨m + (eRest.symm ⟨x, hx⟩).val, by omega⟩
            left_inv := fun i => by
              by_cases hi : i.val < m
              · simp only [hi, dite_true]
                have hx : gExt ⟨i.val, hi⟩ ∈ Set.range gExt := ⟨⟨i.val, hi⟩, rfl⟩
                simp only [hx, dite_true]
                have hch := congr_arg Fin.val (gExt.injective (Classical.choose_spec hx))
                dsimp only [Fin.val_mk] at hch
                exact Fin.ext hch
              · simp only [hi, dite_false]
                have hx : (eRest ⟨i.val - m, by omega⟩).1 ∉ Set.range gExt :=
                  (eRest ⟨i.val - m, by omega⟩).2
                simp only [hx, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
                exact Fin.ext (by dsimp only [Fin.val_mk]; omega)
            right_inv := fun x => by
              by_cases hx : x ∈ Set.range gExt
              · simp only [hx, dite_true]
                have hi : (Classical.choose hx).val < m := (Classical.choose hx).isLt
                simp only [hi, dite_true, Fin.eta]
                exact Classical.choose_spec hx
              · simp only [hx, dite_false]
                have hi : ¬ (m + (eRest.symm ⟨x, hx⟩).val < m) := by omega
                simp only [hi, dite_false, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply] }
      have hreidx : ((Finset.univ : Finset (Fin M ↪ V)).filter fun f => g.trans f = h).card =
          ((Finset.univ : Finset (Fin M ↪ V)).filter
            fun f' => ∀ i : Fin m, f' (i.castLE hm) = h i).card := by
        refine Finset.card_bij (fun f _ => eM.toEmbedding.trans f) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf ⊢
          refine ⟨Finset.mem_univ _, fun i => ?_⟩
          have heMi : eM (i.castLE hm) = g i := by
            simp only [eM, Equiv.coe_fn_mk, Fin.val_castLE, i.isLt, dite_true, Fin.eta]
          change f (eM (i.castLE hm)) = h i
          rw [heMi]
          exact congr_fun (congr_arg DFunLike.coe hf.2) i
        · intro f₁ _ f₂ _ he
          ext x
          have := congr_fun (congr_arg DFunLike.coe he) (eM.symm x)
          simpa using this
        · intro f' hf'
          refine ⟨eM.symm.toEmbedding.trans f', ?_, ?_⟩
          · rw [Finset.mem_filter] at hf' ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            ext i
            have heMi : eM.symm (g i) = i.castLE hm := by
              have : eM (i.castLE hm) = g i := by
                simp only [eM, Equiv.coe_fn_mk, Fin.val_castLE, i.isLt, dite_true, Fin.eta]
              exact eM.symm_apply_eq.mpr this.symm
            change f' (eM.symm (g i)) = h i
            rw [heMi]
            exact hf'.2 i
          · ext x; simp
      rw [hreidx, card_extEmb hm h]
    · have : IsEmpty (Fin m ↪ Fin M) :=
        ⟨fun g => hm (by simpa using Fintype.card_le_of_injective g g.injective)⟩
      exact (this.false g).elim
  rw [Finset.sum_congr rfl fun g _ => hconst g]
  simp only [Finset.sum_const, Finset.card_univ, card_fin_embedding, Fintype.card_fin,
    smul_eq_mul]

/-- Exact counting form of the density lifting chain rule. -/
theorem sum_embCount_mul_embCount {m M : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) :
    ∑ K : FinDigraph M, embCount H K.toDigraph * embCount K.toDigraph G =
      M.descFactorial m * (Fintype.card V - m).descFactorial (M - m) * embCount H G := by
  classical
  let P : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V)) :=
    Finset.univ.filter fun p => IsInducedEmb H G (p.1.trans p.2)
  have hlhs : ∑ K : FinDigraph M, embCount H K.toDigraph * embCount K.toDigraph G = P.card := by
    have hsplit : P.card =
        ∑ K : FinDigraph M,
          (P.filter fun p => toFinDigraph (pullbackDigraph G p.2) = K).card := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter
        (s := P) (t := (Finset.univ : Finset (FinDigraph M)))
        (g := fun p => toFinDigraph (pullbackDigraph G p.2))).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun K _ => ?_
    have heq : (P.filter fun p => toFinDigraph (pullbackDigraph G p.2) = K) =
        indEmbs H K.toDigraph ×ˢ indEmbs K.toDigraph G := by
      ext ⟨g, f⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, mem_indEmbs]
      constructor
      · rintro ⟨hcomp, hK⟩
        have hK' : IsInducedEmb K.toDigraph G f := (isInducedEmb_finDigraph_iff K G f).mpr hK.symm
        refine ⟨⟨g.injective, fun u v => (hcomp.2 u v).trans (hK'.2 (g u) (g v)).symm⟩, hK'⟩
      · rintro ⟨hg, hK⟩
        exact ⟨hg.comp hK, ((isInducedEmb_finDigraph_iff K G f).mp hK).symm⟩
    rw [heq, Finset.card_product]
    rfl
  rw [hlhs]
  have hrhs : P.card =
      ∑ h ∈ indEmbs H G, (P.filter fun p => p.1.trans p.2 = h).card := by
    have hfib : ∑ h ∈ indEmbs H G, (P.filter fun p => p.1.trans p.2 = h).card =
        (P.filter fun p => p.1.trans p.2 ∈ indEmbs H G).card :=
      Finset.sum_card_fiberwise_eq_card_filter P (indEmbs H G) (fun p => p.1.trans p.2)
    have hfilt : (P.filter fun p => p.1.trans p.2 ∈ indEmbs H G) = P := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, mem_indEmbs]
      exact ⟨And.left, fun h => ⟨h, h⟩⟩
    rw [hfib, hfilt]
  rw [hrhs]
  have hterm : ∀ h ∈ indEmbs H G,
      (P.filter fun p => p.1.trans p.2 = h).card =
        M.descFactorial m * (Fintype.card V - m).descFactorial (M - m) := by
    intro h hh
    have hfilt : (P.filter fun p => p.1.trans p.2 = h) =
        Finset.univ.filter fun p : (Fin m ↪ Fin M) × (Fin M ↪ V) => p.1.trans p.2 = h := by
      ext p
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro heq; exact ⟨heq ▸ (mem_indEmbs.mp hh), heq⟩
    rw [hfilt, card_factorizations_eq h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rfl

/-- **Exact Density Lifting / Chain Rule (`ℚ`):**
for `m ≤ M ≤ |V|`, the density of `H` in `G` is the exact linear combination of densities of
`M`-vertex digraphs `K` weighted by `indDensity H K`. -/
theorem indDensity_lift_chain_rule {m M : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) (hmM : m ≤ M) (hMn : M ≤ Fintype.card V) :
    indDensity H G =
      ∑ K : FinDigraph M, indDensity H K.toDigraph * indDensity K.toDigraph G := by
  have hsum : ∑ K : FinDigraph M, indDensity H K.toDigraph * indDensity K.toDigraph G =
      (∑ K : FinDigraph M, (embCount H K.toDigraph * embCount K.toDigraph G : ℚ)) /
        ((M.descFactorial m : ℚ) * ((Fintype.card V).descFactorial M : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun K _ => ?_
    unfold indDensity
    rw [Fintype.card_fin]
    ring
  rw [hsum]
  have hcnt : (∑ K : FinDigraph M, (embCount H K.toDigraph * embCount K.toDigraph G : ℚ)) =
      (M.descFactorial m : ℚ) * ((Fintype.card V - m).descFactorial (M - m) : ℚ) *
        (embCount H G : ℚ) := by
    exact_mod_cast sum_embCount_mul_embCount (M := M) H G
  have hsplit : ((Fintype.card V).descFactorial M : ℚ) =
      ((Fintype.card V).descFactorial m : ℚ) *
        ((Fintype.card V - m).descFactorial (M - m) : ℚ) := by
    exact_mod_cast descFactorial_mul_split (n := Fintype.card V) hmM
  have hMpos : (M.descFactorial m : ℚ) ≠ 0 := by exact_mod_cast (descFactorial_pos_of_le hmM).ne'
  have hnpos : ((Fintype.card V).descFactorial m : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (hmM.trans hMn)).ne'
  have hrestpos : ((Fintype.card V - m).descFactorial (M - m) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right hMn m)).ne'
  rw [hcnt, hsplit]
  unfold indDensity
  field_simp [hMpos, hnpos, hrestpos]

/-- **Exact Density Lifting / Chain Rule (`ℝ`).** -/
theorem indDensityR_lift_chain_rule {m M : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) (hmM : m ≤ M) (hMn : M ≤ Fintype.card V) :
    indDensityR H G =
      ∑ K : FinDigraph M, indDensityR H K.toDigraph * indDensityR K.toDigraph G := by
  unfold indDensityR
  exact_mod_cast indDensity_lift_chain_rule H G hmM hMn

/-! ### Rooted Types, Flags, and Rooted Flag Densities -/

/-- A rooted flag on `Fin m` extending a root type `σ : FinDigraph k` on the first `k` vertices
(`hk : k ≤ m`). -/
@[ext]
structure Flag {k m : ℕ} (hk : k ≤ m) (σ : FinDigraph k) where
  /-- Underlying labeled digraph on `Fin m`. -/
  graph : FinDigraph m
  /-- Restriction to the first `k` vertices agrees with `σ`. -/
  extends_type : ∀ i j : Fin k, graph.adj (i.castLE hk) (j.castLE hk) = σ.adj i j

/-- Subtype equivalence giving `DecidableEq` and `Fintype` on `Flag hk σ`. -/
def flagEquiv {k m : ℕ} (hk : k ≤ m) (σ : FinDigraph k) :
    Flag hk σ ≃
      {G : FinDigraph m // ∀ i j : Fin k, G.adj (i.castLE hk) (j.castLE hk) = σ.adj i j} where
  toFun F := ⟨F.graph, F.extends_type⟩
  invFun G := ⟨G.1, G.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {k m : ℕ} (hk : k ≤ m) (σ : FinDigraph k) : DecidableEq (Flag hk σ) :=
  (flagEquiv hk σ).decidableEq

instance {k m : ℕ} (hk : k ≤ m) (σ : FinDigraph k) : Fintype (Flag hk σ) :=
  Fintype.ofEquiv _ (flagEquiv hk σ).symm

/-- Finite set of rooted flag embeddings of `F` into `G` extending `φ : Fin k ↪ V`. -/
noncomputable def flagEmbs {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    Finset (Fin m ↪ V) := by
  classical
  exact Finset.univ.filter fun f =>
    IsInducedEmb F.graph.toDigraph G f ∧ ∀ i : Fin k, f (i.castLE hk) = φ i

lemma mem_flagEmbs {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    {F : Flag hk σ} {V : Type*} [Fintype V] {G : Digraph V} {φ : Fin k ↪ V} {f : Fin m ↪ V} :
    f ∈ flagEmbs F G φ ↔
      IsInducedEmb F.graph.toDigraph G f ∧ ∀ i : Fin k, f (i.castLE hk) = φ i := by
  classical
  simp [flagEmbs]

/-- Exact count of rooted flag embeddings of `F` into `G` extending `φ`. -/
noncomputable def flagCount {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℕ :=
  (flagEmbs F G φ).card

/-- Exact rational rooted flag density normalized by `(|V| - k).descFactorial (m - k)`. -/
noncomputable def flagDensity {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℚ :=
  (flagCount F G φ : ℚ) / ((Fintype.card V - k).descFactorial (m - k) : ℚ)

/-- Exact real rooted flag density. -/
noncomputable def flagDensityR {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℝ :=
  (flagDensity F G φ : ℝ)

lemma flagDensity_nonneg {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    0 ≤ flagDensity F G φ := by
  unfold flagDensity; positivity

lemma flagCount_le_descFactorial {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    flagCount F G φ ≤ (Fintype.card V - k).descFactorial (m - k) := by
  classical
  rw [← card_extEmb hk φ]
  refine Finset.card_le_card fun f hf => ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_flagEmbs.mp hf).2⟩

lemma flagDensity_le_one {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    flagDensity F G φ ≤ 1 := by
  unfold flagDensity
  by_cases h : (Fintype.card V - k).descFactorial (m - k) = 0
  · simp [h]
  · have hpos : (0 : ℚ) < ((Fintype.card V - k).descFactorial (m - k) : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_one hpos]
    exact_mod_cast flagCount_le_descFactorial F G φ

private lemma flag_eq_of_graph_eq {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    {F₁ F₂ : Flag hk σ} (h : F₁.graph = F₂.graph) : F₁ = F₂ := by
  cases F₁; cases F₂; congr 1

/-- Every extension `f : Fin m ↪ V` of an induced embedding `φ` of `σ` defines a unique flag
`F : Flag hk σ`. -/
lemma flag_of_ext_unique {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    {V : Type*} {G : Digraph V} {f : Fin m ↪ V} (F : Flag hk σ) :
    IsInducedEmb F.graph.toDigraph G f ↔
      F.graph = toFinDigraph (pullbackDigraph G f) :=
  isInducedEmb_finDigraph_iff F.graph G f

/-- Exact sum of rooted flag counts over all flags `F : Flag hk σ` extending a root `φ`. -/
theorem sum_flagCount_eq_descFactorial {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    {V : Type*} [Fintype V] (G : Digraph V) {φ : Fin k ↪ V}
    (hφ : IsInducedEmb σ.toDigraph G φ) :
    ∑ F : Flag hk σ, flagCount F G φ = (Fintype.card V - k).descFactorial (m - k) := by
  classical
  let E : Finset (Fin m ↪ V) :=
    Finset.univ.filter fun f => ∀ i : Fin k, f (i.castLE hk) = φ i
  have hbi : E = Finset.univ.biUnion fun F : Flag hk σ => flagEmbs F G φ := by
    ext f
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_flagEmbs]
    constructor
    · intro hf
      refine ⟨{ graph := toFinDigraph (pullbackDigraph G f)
                extends_type := fun i j => by
                  apply Bool.eq_iff_iff.mpr
                  rw [toFinDigraph_adj]
                  change G.adj (f (i.castLE hk)) (f (j.castLE hk)) ↔ σ.adj i j = true
                  rw [hf i, hf j]
                  exact (hφ.2 i j).symm },
        (isInducedEmb_finDigraph_iff _ G f).mpr rfl, hf⟩
    · rintro ⟨_, _, hf⟩; exact hf
  have hcard : E.card = ∑ F : Flag hk σ, flagCount F G φ := by
    rw [hbi, Finset.card_biUnion]
    · rfl
    · intro F₁ _ F₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 := (isInducedEmb_finDigraph_iff F₁.graph G f).mp (mem_flagEmbs.mp hf₁).1
      have h2 := (isInducedEmb_finDigraph_iff F₂.graph G f).mp (mem_flagEmbs.mp hf₂).1
      exact hne (flag_eq_of_graph_eq (h1.trans h2.symm))
  rw [← hcard, card_extEmb hk φ]

/-- **Exact Partition of Unity for Rooted Flag Densities (`ℚ`):**
whenever `m ≤ |V|` and `φ` is an induced embedding of `σ` into `G`, summing `flagDensity F G φ`
over all extensions `F : Flag hk σ` equals `1`. -/
theorem sum_flagDensity_eq_one {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    {V : Type*} [Fintype V] (G : Digraph V) {φ : Fin k ↪ V}
    (hφ : IsInducedEmb σ.toDigraph G φ) (hm : m ≤ Fintype.card V) :
    ∑ F : Flag hk σ, flagDensity F G φ = 1 := by
  unfold flagDensity
  rw [← Finset.sum_div]
  have hpos : ((Fintype.card V - k).descFactorial (m - k) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right hm k)).ne'
  rw [← Nat.cast_sum, sum_flagCount_eq_descFactorial G hφ, div_self hpos]

/-- **Exact Partition of Unity for Rooted Flag Densities (`ℝ`).** -/
theorem sum_flagDensityR_eq_one {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    {V : Type*} [Fintype V] (G : Digraph V) {φ : Fin k ↪ V}
    (hφ : IsInducedEmb σ.toDigraph G φ) (hm : m ≤ Fintype.card V) :
    ∑ F : Flag hk σ, flagDensityR F G φ = 1 := by
  unfold flagDensityR
  exact_mod_cast sum_flagDensity_eq_one G hφ hm

/-- Exact unlabeling count identity: summing `flagCount F G φ` over all type embeddings
`φ ∈ indEmbs σ.toDigraph G` equals `embCount F.graph.toDigraph G`. -/
theorem sum_flagCount_over_type {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) :
    ∑ φ ∈ indEmbs σ.toDigraph G, flagCount F G φ = embCount F.graph.toDigraph G := by
  classical
  let restrict : (Fin m ↪ V) → (Fin k ↪ V) := fun f => (Fin.castLEEmb hk).trans f
  have hsum : ∑ φ ∈ indEmbs σ.toDigraph G, flagCount F G φ =
      ∑ φ ∈ indEmbs σ.toDigraph G,
        ((indEmbs F.graph.toDigraph G).filter fun f => restrict f = φ).card := by
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold flagCount flagEmbs
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_indEmbs, restrict]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hf; ext i; exact hf i
    · intro heq i; exact congr_fun (congr_arg DFunLike.coe heq) i
  rw [hsum, Finset.sum_card_fiberwise_eq_card_filter]
  unfold embCount
  congr 1; ext f
  simp only [Finset.mem_filter, mem_indEmbs, and_iff_left_iff_imp]
  intro hf
  refine ⟨hf.1.comp (Fin.castLEEmb hk).injective, fun i j => ?_⟩
  change σ.adj i j = true ↔ G.adj (f (i.castLE hk)) (f (j.castLE hk))
  rw [← F.extends_type i j]
  exact hf.2 (i.castLE hk) (j.castLE hk)

/-- **Division-Free Unlabeling Averaging Identity:**
`∑ φ ∈ indEmbs σ G, flagDensity F G φ * (|V| - k)_{m - k} = embCount F.graph G`. -/
theorem sum_flagDensity_mul_eq_embCount {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V) (hm : m ≤ Fintype.card V) :
    ∑ φ ∈ indEmbs σ.toDigraph G,
      flagDensity F G φ * ((Fintype.card V - k).descFactorial (m - k) : ℚ) =
      (embCount F.graph.toDigraph G : ℚ) := by
  have hpos : ((Fintype.card V - k).descFactorial (m - k) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right hm k)).ne'
  have hterm : ∀ φ ∈ indEmbs σ.toDigraph G,
      flagDensity F G φ * ((Fintype.card V - k).descFactorial (m - k) : ℚ) =
        (flagCount F G φ : ℚ) := fun φ _ => div_mul_cancel₀ _ hpos
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, sum_flagCount_over_type]

/-- **Unlabeled Normalization Identity:** dividing the sum of `flagDensity F G φ` over all
`φ ∈ indEmbs σ G` by `|V|.descFactorial k` equals `indDensity F.graph G` identically (even when
`embCount σ G = 0`). -/
theorem inv_descFactorial_mul_sum_flagDensity_eq_indDensity {k m : ℕ} {hk : k ≤ m}
    {σ : FinDigraph k} (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V)
    (hm : m ≤ Fintype.card V) :
    ((Fintype.card V).descFactorial k : ℚ)⁻¹ *
      (∑ φ ∈ indEmbs σ.toDigraph G, flagDensity F G φ) =
      indDensity F.graph.toDigraph G := by
  unfold flagDensity indDensity
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_flagCount_over_type]
  have hsplit : ((Fintype.card V).descFactorial m : ℚ) =
      ((Fintype.card V).descFactorial k : ℚ) *
        ((Fintype.card V - k).descFactorial (m - k) : ℚ) := by
    exact_mod_cast descFactorial_mul_split (n := Fintype.card V) hk
  rw [hsplit]
  have hkpos : ((Fintype.card V).descFactorial k : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (hk.trans hm)).ne'
  have hrest : ((Fintype.card V - k).descFactorial (m - k) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right hm k)).ne'
  field_simp [hkpos, hrest]

/-- **Exact Unlabeling Averaging Identity:** averaging `flagDensity F G φ` uniformly over all
embeddings `φ` of the root type `σ` into `G` equals `indDensity F.graph G / indDensity σ G`. -/
theorem avg_flagDensity_eq_indDensity {k m : ℕ} {hk : k ≤ m} {σ : FinDigraph k}
    (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V)
    (hm : m ≤ Fintype.card V) (hσ : 0 < embCount σ.toDigraph G) :
    (∑ φ ∈ indEmbs σ.toDigraph G, flagDensity F G φ) / (embCount σ.toDigraph G : ℚ) =
      indDensity F.graph.toDigraph G / indDensity σ.toDigraph G := by
  have hkpos : ((Fintype.card V).descFactorial k : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (hk.trans hm)).ne'
  have hσne : (embCount σ.toDigraph G : ℚ) ≠ 0 := by exact_mod_cast hσ.ne'
  have h1 := inv_descFactorial_mul_sum_flagDensity_eq_indDensity F G hm
  rw [← h1]
  unfold indDensity
  field_simp [hkpos, hσne]

/-- **Exact Finite Flag-Density Lifting / Chain Rule (`ℚ`):**
lifting a rooted flag density from size `m` to size `M` (`k ≤ m ≤ M ≤ |V|`). -/
theorem flagDensity_lift_chain_rule {k m M : ℕ} {hk : k ≤ m} {hmM : m ≤ M}
    {σ : FinDigraph k} (F : Flag hk σ) {V : Type*} [Fintype V] (G : Digraph V)
    {φ : Fin k ↪ V} (hφ : IsInducedEmb σ.toDigraph G φ) (hMn : M ≤ Fintype.card V) :
    flagDensity F G φ =
      ∑ K : Flag (hk.trans hmM) σ,
        (flagCount F K.graph.toDigraph (Fin.castLEEmb (hk.trans hmM)) : ℚ) /
          ((M - k).descFactorial (m - k) : ℚ) * flagDensity K G φ := by
  classical
  have hkM : k ≤ M := hk.trans hmM
  let idRoot : Fin k ↪ Fin M := Fin.castLEEmb hkM
  let P : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V)) :=
    Finset.univ.filter fun p =>
      IsInducedEmb F.graph.toDigraph G (p.1.trans p.2) ∧
      (∀ i : Fin k, p.1 (i.castLE hk) = i.castLE hkM) ∧
      (∀ i : Fin k, p.2 (i.castLE hkM) = φ i)
  have hcnt : ∑ K : Flag hkM σ,
      flagCount F K.graph.toDigraph idRoot * flagCount K G φ =
      (M - k).descFactorial (m - k) * (Fintype.card V - m).descFactorial (M - m) *
        flagCount F G φ := by
    have hlhs : ∑ K : Flag hkM σ,
        flagCount F K.graph.toDigraph idRoot * flagCount K G φ = P.card := by
      have hbi : P = Finset.univ.biUnion fun K : Flag hkM σ =>
          flagEmbs F K.graph.toDigraph idRoot ×ˢ flagEmbs K G φ := by
        ext ⟨f₁, f₂⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, mem_flagEmbs, idRoot]
        constructor
        · rintro ⟨hcomp, h1r, h2r⟩
          let K : Flag hkM σ :=
            { graph := toFinDigraph (pullbackDigraph G f₂)
              extends_type := fun i j => by
                apply Bool.eq_iff_iff.mpr
                rw [toFinDigraph_adj]
                change G.adj (f₂ (i.castLE hkM)) (f₂ (j.castLE hkM)) ↔ σ.adj i j = true
                rw [h2r i, h2r j]
                exact (hφ.2 i j).symm }
          have hKemb : IsInducedEmb K.graph.toDigraph G f₂ :=
            (isInducedEmb_finDigraph_iff K.graph G f₂).mpr rfl
          exact ⟨K, ⟨⟨f₁.injective, fun u v => (hcomp.2 u v).trans (hKemb.2 (f₁ u) (f₁ v)).symm⟩,
            h1r⟩, ⟨hKemb, h2r⟩⟩
        · rintro ⟨K, ⟨hf₁, h1r⟩, ⟨hf₂, h2r⟩⟩
          exact ⟨hf₁.comp hf₂, h1r, h2r⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun K _ => (Finset.card_product _ _).symm
      · intro K₁ _ K₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨f₁, f₂⟩ hp₁ hp₂
        have h1 := (isInducedEmb_finDigraph_iff K₁.graph G f₂).mp
          (mem_flagEmbs.mp (Finset.mem_product.mp hp₁).2).1
        have h2 := (isInducedEmb_finDigraph_iff K₂.graph G f₂).mp
          (mem_flagEmbs.mp (Finset.mem_product.mp hp₂).2).1
        exact hne (flag_eq_of_graph_eq (h1.trans h2.symm))
    rw [hlhs]
    have hrhs : P.card = ∑ h ∈ flagEmbs F G φ, (P.filter fun p => p.1.trans p.2 = h).card := by
      have hfib : ∑ h ∈ flagEmbs F G φ, (P.filter fun p => p.1.trans p.2 = h).card =
          (P.filter fun p => p.1.trans p.2 ∈ flagEmbs F G φ).card :=
        Finset.sum_card_fiberwise_eq_card_filter P (flagEmbs F G φ) (fun p => p.1.trans p.2)
      have hfilt : (P.filter fun p => p.1.trans p.2 ∈ flagEmbs F G φ) = P := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, mem_flagEmbs,
          and_iff_left_iff_imp]
        rintro ⟨hcomp, h1r, h2r⟩
        refine ⟨hcomp, fun i => ?_⟩
        change p.2 (p.1 (i.castLE hk)) = φ i
        rw [h1r i, h2r i]
      rw [hfib, hfilt]
    rw [hrhs]
    have hterm : ∀ h ∈ flagEmbs F G φ,
        (P.filter fun p => p.1.trans p.2 = h).card =
          (M - k).descFactorial (m - k) * (Fintype.card V - m).descFactorial (M - m) := by
      intro h hh
      rcases mem_flagEmbs.mp hh with ⟨hhEmb, hhRoot⟩
      let E₁ : Finset (Fin m ↪ Fin M) :=
        Finset.univ.filter fun f₁ => ∀ i : Fin k, f₁ (i.castLE hk) = i.castLE hkM
      have heq : (P.filter fun p => p.1.trans p.2 = h).card =
          ∑ f₁ ∈ E₁, ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => f₁.trans f₂ = h).card := by
        have hbi : (P.filter fun p => p.1.trans p.2 = h) =
            E₁.biUnion fun f₁ =>
              ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => f₁.trans f₂ = h).image
                (fun f₂ => (f₁, f₂)) := by
          ext ⟨f₁, f₂⟩
          simp only [P, E₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, h1r, _⟩, hcomp⟩
            exact ⟨f₁, h1r, f₂, hcomp, rfl, rfl⟩
          · rintro ⟨_, h1r, _, hcomp, rfl, rfl⟩
            refine ⟨⟨hcomp ▸ hhEmb, h1r, fun i => ?_⟩, hcomp⟩
            rw [← h1r i]
            exact (congr_fun (congr_arg DFunLike.coe hcomp) (i.castLE hk)).trans (hhRoot i)
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun f₁ _ =>
            Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)
        · intro a₁ _ a₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨_, _, he⟩
          exact hne (Prod.mk.inj he).1.symm
      rw [heq]
      have hinner : ∀ f₁ ∈ E₁,
          ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => f₁.trans f₂ = h).card =
            (Fintype.card V - m).descFactorial (M - m) := by
        intro f₁ _
        have htot := card_factorizations_eq (M := M) h
        have hconst : ∀ g : Fin m ↪ Fin M,
            ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => g.trans f₂ = h).card =
              ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => f₁.trans f₂ = h).card := by
          intro g
          have hcard_c : ∀ u : Fin m ↪ Fin M,
              Fintype.card {x : Fin M // x ∉ Set.range u} = M - m := by
            intro u
            have hr : (Finset.univ.filter fun x : Fin M => x ∈ Set.range u) =
                Finset.univ.image u := by ext x; simp [Set.mem_range]
            rw [Fintype.card_subtype_compl, Fintype.card_subtype, hr,
              Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin,
              Fintype.card_fin]
          let eC : {x : Fin M // x ∉ Set.range g} ≃ {x : Fin M // x ∉ Set.range f₁} :=
            Fintype.equivOfCardEq (by rw [hcard_c g, hcard_c f₁])
          let π : Fin M ≃ Fin M :=
            { toFun := fun x =>
                if hx : x ∈ Set.range g then f₁ (Classical.choose hx)
                else (eC ⟨x, hx⟩).1
              invFun := fun y =>
                if hy : y ∈ Set.range f₁ then g (Classical.choose hy)
                else (eC.symm ⟨y, hy⟩).1
              left_inv := fun x => by
                by_cases hx : x ∈ Set.range g
                · simp only [hx, dite_true]
                  have hy : f₁ (Classical.choose hx) ∈ Set.range f₁ := ⟨Classical.choose hx, rfl⟩
                  simp only [hy, dite_true]
                  have hch : Classical.choose hy = Classical.choose hx :=
                    f₁.injective (Classical.choose_spec hy)
                  rw [hch]; exact Classical.choose_spec hx
                · simp only [hx, dite_false]
                  have hy : (eC ⟨x, hx⟩).1 ∉ Set.range f₁ := (eC ⟨x, hx⟩).2
                  simp only [hy, dite_false, Subtype.coe_eta, Equiv.symm_apply_apply]
              right_inv := fun y => by
                by_cases hy : y ∈ Set.range f₁
                · simp only [hy, dite_true]
                  have hx : g (Classical.choose hy) ∈ Set.range g := ⟨Classical.choose hy, rfl⟩
                  simp only [hx, dite_true]
                  have hch : Classical.choose hx = Classical.choose hy :=
                    g.injective (Classical.choose_spec hx)
                  rw [hch]; exact Classical.choose_spec hy
                · simp only [hy, dite_false]
                  have hx : (eC.symm ⟨y, hy⟩).1 ∉ Set.range g := (eC.symm ⟨y, hy⟩).2
                  simp only [hx, dite_false, Subtype.coe_eta, Equiv.apply_symm_apply] }
          refine Finset.card_bij (fun f₂ _ => π.symm.toEmbedding.trans f₂) ?_ ?_ ?_
          · intro f₂ hf₂
            rw [Finset.mem_filter] at hf₂ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            ext i
            have hπ : π (g i) = f₁ i := by
              have hx : g i ∈ Set.range g := ⟨i, rfl⟩
              simp only [π, Equiv.coe_fn_mk, hx, dite_true]
              rw [g.injective (Classical.choose_spec hx)]
            have hπs : π.symm (f₁ i) = g i := π.symm_apply_eq.mpr hπ.symm
            change f₂ (π.symm (f₁ i)) = h i
            rw [hπs]
            exact congr_fun (congr_arg DFunLike.coe hf₂.2) i
          · intro a _ b _ he
            ext x
            have := congr_fun (congr_arg DFunLike.coe he) (π x)
            simpa using this
          · intro f₂' hf₂'
            refine ⟨π.toEmbedding.trans f₂', ?_, ?_⟩
            · rw [Finset.mem_filter] at hf₂' ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              ext i
              have hπ : π (g i) = f₁ i := by
                have hx : g i ∈ Set.range g := ⟨i, rfl⟩
                simp only [π, Equiv.coe_fn_mk, hx, dite_true]
                rw [g.injective (Classical.choose_spec hx)]
              change f₂' (π (g i)) = h i
              rw [hπ]
              exact congr_fun (congr_arg DFunLike.coe hf₂'.2) i
            · ext x; simp
        have hsum_tot : M.descFactorial m * (Fintype.card V - m).descFactorial (M - m) =
            M.descFactorial m *
              ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => f₁.trans f₂ = h).card := by
          rw [← htot]
          have hbi : ((Finset.univ : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V))).filter
              fun p => p.1.trans p.2 = h).card =
              ∑ g : Fin m ↪ Fin M,
                ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => g.trans f₂ = h).card := by
            have hb : ((Finset.univ : Finset ((Fin m ↪ Fin M) × (Fin M ↪ V))).filter
                fun p => p.1.trans p.2 = h) =
                Finset.univ.biUnion fun g : Fin m ↪ Fin M =>
                  ((Finset.univ : Finset (Fin M ↪ V)).filter fun f₂ => g.trans f₂ = h).image
                    (fun f₂ => (g, f₂)) := by
              ext ⟨g, f₂⟩; simp [eq_comm]
            rw [hb, Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun g _ =>
                Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)
            · intro a₁ _ a₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp₁ hp₂
              rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hp₂ with ⟨_, _, he⟩
              exact hne (Prod.mk.inj he).1.symm
          rw [hbi, Finset.sum_congr rfl fun g _ => hconst g]
          simp only [Finset.sum_const, Finset.card_univ, card_fin_embedding,
            Fintype.card_fin, smul_eq_mul]
        exact (Nat.eq_of_mul_eq_mul_left (descFactorial_pos_of_le hmM) hsum_tot).symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
      have hE₁ : E₁.card = (M - k).descFactorial (m - k) := by
        simpa [E₁, Fintype.card_fin, idRoot] using card_extEmb hk (Fin.castLEEmb hkM)
      rw [hE₁]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl
  have hsum : ∑ K : Flag hkM σ,
      (flagCount F K.graph.toDigraph idRoot : ℚ) / ((M - k).descFactorial (m - k) : ℚ) *
        flagDensity K G φ =
      (∑ K : Flag hkM σ, (flagCount F K.graph.toDigraph idRoot * flagCount K G φ : ℚ)) /
        (((M - k).descFactorial (m - k) : ℚ) *
          ((Fintype.card V - k).descFactorial (M - k) : ℚ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun K _ => ?_
    unfold flagDensity
    ring
  rw [hsum]
  have hcntQ : (∑ K : Flag hkM σ,
      (flagCount F K.graph.toDigraph idRoot * flagCount K G φ : ℚ)) =
      ((M - k).descFactorial (m - k) : ℚ) * ((Fintype.card V - m).descFactorial (M - m) : ℚ) *
        (flagCount F G φ : ℚ) := by
    exact_mod_cast hcnt
  have hsplit : ((Fintype.card V - k).descFactorial (M - k) : ℚ) =
      ((Fintype.card V - k).descFactorial (m - k) : ℚ) *
        ((Fintype.card V - m).descFactorial (M - m) : ℚ) := by
    have h1 := descFactorial_mul_split (m := m - k) (M := M - k) (n := Fintype.card V - k) (by omega)
    have hs1 : Fintype.card V - k - (m - k) = Fintype.card V - m := by omega
    have hs2 : M - k - (m - k) = M - m := by omega
    rw [hs1, hs2] at h1
    exact_mod_cast h1
  have h1ne : ((M - k).descFactorial (m - k) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right hmM k)).ne'
  have h2ne : ((Fintype.card V - k).descFactorial (m - k) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right (hmM.trans hMn) k)).ne'
  have h3ne : ((Fintype.card V - m).descFactorial (M - m) : ℚ) ≠ 0 := by
    exact_mod_cast (descFactorial_pos_of_le (Nat.sub_le_sub_right hMn m)).ne'
  rw [hcntQ, hsplit]
  unfold flagDensity
  field_simp [h1ne, h2ne, h3ne]

/-! ### Exact Finite Flag-Product Formula -/

/-- Canonical embedding of the first factor `Fin m₁` into the joint vertex set
`Fin (m₁ + (m₂ - k))`. -/
def jointIncl₁ {k m₁ m₂ : ℕ} : Fin m₁ ↪ Fin (m₁ + (m₂ - k)) :=
  Fin.castLEEmb (Nat.le_add_right m₁ (m₂ - k))

/-- Canonical embedding of the second factor `Fin m₂` into `Fin (m₁ + (m₂ - k))`,
sharing `0, …, k - 1` and placing free vertices at `m₁, …, m₁ + (m₂ - k) - 1`. -/
def jointIncl₂ {k m₁ m₂ : ℕ} (hk₁ : k ≤ m₁) : Fin m₂ ↪ Fin (m₁ + (m₂ - k)) where
  toFun i :=
    if h : i.val < k then ⟨i.val, by omega⟩
    else ⟨m₁ + (i.val - k), by omega⟩
  inj' := by
    intro i₁ i₂ heq
    by_cases h1 : i₁.val < k <;> by_cases h2 : i₂.val < k <;>
      simp only [h1, h2, dite_true, dite_false, Fin.ext_iff] at heq <;>
      exact Fin.ext (by omega)

lemma jointIncl₁_root {k m₁ m₂ : ℕ} (hk₁ : k ≤ m₁) (i : Fin k) :
    jointIncl₁ (m₂ := m₂) (i.castLE hk₁) =
      i.castLE (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) := by
  ext; rfl

lemma jointIncl₂_root {k m₁ m₂ : ℕ} (hk₁ : k ≤ m₁) (hk₂ : k ≤ m₂) (i : Fin k) :
    jointIncl₂ (m₁ := m₁) hk₁ (i.castLE hk₂) =
      i.castLE (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) := by
  ext
  change (if h : (i.castLE hk₂).val < k then (⟨i.val, _⟩ : Fin (m₁ + (m₂ - k)))
    else ⟨m₁ + (i.val - k), _⟩).val = i.val
  rw [dite_eq_left (by simp [Fin.val_castLE])]

private lemma jointIncl₂_val_lt {k m₁ m₂ : ℕ} (hk₁ : k ≤ m₁) {i : Fin m₂} (hi : i.val < k) :
    (jointIncl₂ (m₁ := m₁) hk₁ i).val = i.val := by
  change (if h : i.val < k then (⟨i.val, _⟩ : Fin (m₁ + (m₂ - k)))
    else ⟨m₁ + (i.val - k), _⟩).val = i.val
  rw [dite_eq_left hi]

private lemma jointIncl₂_val_ge {k m₁ m₂ : ℕ} (hk₁ : k ≤ m₁) {i : Fin m₂} (hi : ¬ i.val < k) :
    (jointIncl₂ (m₁ := m₁) hk₁ i).val = m₁ + (i.val - k) := by
  change (if h : i.val < k then (⟨i.val, _⟩ : Fin (m₁ + (m₂ - k)))
    else ⟨m₁ + (i.val - k), _⟩).val = m₁ + (i.val - k)
  rw [dite_eq_right hi]

/-- A flag `K` of size `m₁ + (m₂ - k)` over `σ` is a disjoint-free-vertex joint extension of
`(F₁, F₂)` if its restrictions along `jointIncl₁` and `jointIncl₂` agree with `F₁` and `F₂`. -/
def IsJointExt {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂} {σ : FinDigraph k}
    (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    (K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ) : Prop :=
  (∀ i j : Fin m₁, K.graph.adj (jointIncl₁ i) (jointIncl₁ j) = F₁.graph.adj i j) ∧
  (∀ i j : Fin m₂, K.graph.adj (jointIncl₂ hk₁ i) (jointIncl₂ hk₁ j) = F₂.graph.adj i j)

/-- Exact disjoint-free-vertex joint flag density `p(F₁, F₂; G, φ)` summed over all joint
extensions `K` of `(F₁, F₂)`. -/
noncomputable def jointFlagDensity {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℚ := by
  classical
  exact ∑ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ,
    if IsJointExt F₁ F₂ K then flagDensity K G φ else 0

/-- Exact count of pairs `(f₁ ∈ flagEmbs F₁ G φ, f₂ ∈ flagEmbs F₂ G φ)` whose free vertices are
disjoint. -/
noncomputable def disjointPairCount {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℕ := by
  classical
  exact ((flagEmbs F₁ G φ ×ˢ flagEmbs F₂ G φ).filter fun p =>
    ∀ a : Fin (m₁ - k), ∀ b : Fin (m₂ - k),
      p.1 ⟨k + a.val, by omega⟩ ≠ p.2 ⟨k + b.val, by omega⟩).card

/-- Exact count of pairs `(f₁ ∈ flagEmbs F₁ G φ, f₂ ∈ flagEmbs F₂ G φ)` overlapping on at least
one free vertex. -/
noncomputable def overlapPairCount {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℕ := by
  classical
  exact ((flagEmbs F₁ G φ ×ˢ flagEmbs F₂ G φ).filter fun p =>
    ∃ a : Fin (m₁ - k), ∃ b : Fin (m₂ - k),
      p.1 ⟨k + a.val, by omega⟩ = p.2 ⟨k + b.val, by omega⟩).card

/-- Exact splitting of `flagCount F₁ G φ * flagCount F₂ G φ` into disjoint and overlapping pairs. -/
lemma flagCount_mul_eq_disjoint_add_overlap {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    flagCount F₁ G φ * flagCount F₂ G φ =
      disjointPairCount F₁ F₂ G φ + overlapPairCount F₁ F₂ G φ := by
  classical
  let s := flagEmbs F₁ G φ ×ˢ flagEmbs F₂ G φ
  let d := s.filter fun p =>
    ∀ a : Fin (m₁ - k), ∀ b : Fin (m₂ - k),
      p.1 ⟨k + a.val, by omega⟩ ≠ p.2 ⟨k + b.val, by omega⟩
  let o := s.filter fun p =>
    ∃ a : Fin (m₁ - k), ∃ b : Fin (m₂ - k),
      p.1 ⟨k + a.val, by omega⟩ = p.2 ⟨k + b.val, by omega⟩
  have hdisj : Disjoint d o := by
    rw [Finset.disjoint_filter]
    rintro p _ hd ⟨a, b, hab⟩
    exact hd a b hab
  have hunion : d ∪ o = s := by
    ext p
    simp only [d, o, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hov : ∃ a : Fin (m₁ - k), ∃ b : Fin (m₂ - k),
          p.1 ⟨k + a.val, by omega⟩ = p.2 ⟨k + b.val, by omega⟩
      · exact Or.inr ⟨h, hov⟩
      · push Not at hov; exact Or.inl ⟨h, hov⟩
  have hcard : s.card = flagCount F₁ G φ * flagCount F₂ G φ := Finset.card_product _ _
  rw [← hcard, ← hunion, Finset.card_union_of_disjoint hdisj]
  rfl

open scoped Classical in
/-- Bijection identifying `disjointPairCount` with the sum of `flagCount K G φ` over all
joint extensions `K` of `(F₁, F₂)`. -/
lemma disjointPairCount_eq_sum_joint {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) {φ : Fin k ↪ V}
    (hφ : IsInducedEmb σ.toDigraph G φ) :
    disjointPairCount F₁ F₂ G φ =
      ∑ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ,
        if IsJointExt F₁ F₂ K then flagCount K G φ else 0 := by
  let hkM : k ≤ m₁ + (m₂ - k) := hk₁.trans (Nat.le_add_right m₁ (m₂ - k))
  let D : Finset ((Fin m₁ ↪ V) × (Fin m₂ ↪ V)) :=
    (flagEmbs F₁ G φ ×ˢ flagEmbs F₂ G φ).filter fun p =>
      ∀ a : Fin (m₁ - k), ∀ b : Fin (m₂ - k),
        p.1 ⟨k + a.val, by omega⟩ ≠ p.2 ⟨k + b.val, by omega⟩
  let J : Finset (Fin (m₁ + (m₂ - k)) ↪ V) :=
    (Finset.univ.filter fun K : Flag hkM σ => IsJointExt F₁ F₂ K).biUnion fun K => flagEmbs K G φ
  have hsumJ : J.card =
      ∑ K : Flag hkM σ, if IsJointExt F₁ F₂ K then flagCount K G φ else 0 := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_filter]; rfl
    · intro K₁ _ K₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      have h1 := (isInducedEmb_finDigraph_iff K₁.graph G f).mp (mem_flagEmbs.mp hf₁).1
      have h2 := (isInducedEmb_finDigraph_iff K₂.graph G f).mp (mem_flagEmbs.mp hf₂).1
      exact hne (flag_eq_of_graph_eq (h1.trans h2.symm))
  rw [← hsumJ]
  change D.card = J.card
  let mkJoint : (p : (Fin m₁ ↪ V) × (Fin m₂ ↪ V)) → p ∈ D → Fin (m₁ + (m₂ - k)) ↪ V :=
    fun p hp =>
      { toFun := fun i =>
          if h : i.val < m₁ then p.1 ⟨i.val, h⟩
          else p.2 ⟨k + (i.val - m₁), by omega⟩
        inj' := by
          rcases Finset.mem_filter.mp hp with ⟨hp_mem, hp_disj⟩
          rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
          have hr1 := (mem_flagEmbs.mp hp1).2
          have hr2 := (mem_flagEmbs.mp hp2).2
          intro i₁ i₂ heq
          dsimp only at heq
          by_cases h1 : i₁.val < m₁ <;> by_cases h2 : i₂.val < m₁
          · rw [dite_eq_left h1, dite_eq_left h2] at heq
            have harg := congr_arg Fin.val (p.1.injective heq)
            dsimp only [Fin.val_mk] at harg; exact Fin.ext harg
          · rw [dite_eq_left h1, dite_eq_right h2] at heq
            exfalso
            by_cases hk1 : i₁.val < k
            · have heq' : p.2 (Fin.castLE hk₂ ⟨i₁.val, hk1⟩) =
                  p.2 ⟨k + (i₂.val - m₁), by omega⟩ := by
                rw [hr2 ⟨i₁.val, hk1⟩, ← hr1 ⟨i₁.val, hk1⟩]; exact heq
              have harg := congr_arg Fin.val (p.2.injective heq')
              dsimp only [Fin.val_castLE, Fin.val_mk] at harg; omega
            · have harg : (⟨k + (i₁.val - k), by omega⟩ : Fin m₁) = ⟨i₁.val, h1⟩ :=
                Fin.ext (by dsimp only; omega)
              have hbad := hp_disj ⟨i₁.val - k, by omega⟩ ⟨i₂.val - m₁, by omega⟩
              exact hbad (by rw [harg]; exact heq)
          · rw [dite_eq_right h1, dite_eq_left h2] at heq
            exfalso
            by_cases hk2 : i₂.val < k
            · have heq' : p.2 (Fin.castLE hk₂ ⟨i₂.val, hk2⟩) =
                  p.2 ⟨k + (i₁.val - m₁), by omega⟩ := by
                rw [hr2 ⟨i₂.val, hk2⟩, ← hr1 ⟨i₂.val, hk2⟩]; exact heq.symm
              have harg := congr_arg Fin.val (p.2.injective heq')
              dsimp only [Fin.val_castLE, Fin.val_mk] at harg; omega
            · have harg : (⟨k + (i₂.val - k), by omega⟩ : Fin m₁) = ⟨i₂.val, h2⟩ :=
                Fin.ext (by dsimp only; omega)
              have hbad := hp_disj ⟨i₂.val - k, by omega⟩ ⟨i₁.val - m₁, by omega⟩
              exact hbad (by rw [harg]; exact heq.symm)
          · rw [dite_eq_right h1, dite_eq_right h2] at heq
            have harg := congr_arg Fin.val (p.2.injective heq)
            dsimp only [Fin.val_mk] at harg; exact Fin.ext (by omega) }
  refine Finset.card_bij mkJoint ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_mem, _⟩
    rcases Finset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
    rcases mem_flagEmbs.mp hp1 with ⟨hE1, hr1⟩
    rcases mem_flagEmbs.mp hp2 with ⟨hE2, hr2⟩
    let f : Fin (m₁ + (m₂ - k)) ↪ V := mkJoint p hp
    have hf_root : ∀ i : Fin k, f (i.castLE hkM) = φ i := fun i => by
      have hi : (i.castLE hkM).val < m₁ := by rw [Fin.val_castLE]; omega
      change (if h : (i.castLE hkM).val < m₁ then p.1 ⟨(i.castLE hkM).val, h⟩
        else p.2 ⟨k + ((i.castLE hkM).val - m₁), by omega⟩) = φ i
      rw [dite_eq_left hi]
      have hcast : (⟨(i.castLE hkM).val, hi⟩ : Fin m₁) = i.castLE hk₁ := Fin.ext rfl
      rw [hcast]; exact hr1 i
    have hf_1 : ∀ i : Fin m₁, f (jointIncl₁ i) = p.1 i := fun i => by
      change (if h : i.val < m₁ then p.1 ⟨i.val, h⟩
        else p.2 ⟨k + (i.val - m₁), by omega⟩) = p.1 i
      rw [dite_eq_left i.isLt]
    have hf_2 : ∀ i : Fin m₂, f (jointIncl₂ hk₁ i) = p.2 i := fun i => by
      by_cases hi : i.val < k
      · have hj : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val = i.val :=
          jointIncl₂_val_lt hk₁ hi
        have hm : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁ := by omega
        change (if h : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁ then _ else _) = p.2 i
        rw [dite_eq_left hm]
        have hc1 : (⟨(jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val, hm⟩ : Fin m₁) =
            Fin.castLE hk₁ ⟨i.val, hi⟩ := Fin.ext (by dsimp only [Fin.val_mk, Fin.val_castLE]; exact hj)
        have hc2 : Fin.castLE hk₂ ⟨i.val, hi⟩ = i := Fin.ext rfl
        rw [hc1, hr1 ⟨i.val, hi⟩, ← hr2 ⟨i.val, hi⟩, hc2]
      · have hj : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val = m₁ + (i.val - k) :=
          jointIncl₂_val_ge hk₁ hi
        have hm : ¬ ((jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁) := by omega
        change (if h : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁ then _ else _) = p.2 i
        rw [dite_eq_right hm]
        exact congr_arg p.2 (Fin.ext (by dsimp only [Fin.val_mk]; omega))
    let K : Flag hkM σ :=
      { graph := toFinDigraph (pullbackDigraph G f)
        extends_type := fun i j => by
          apply Bool.eq_iff_iff.mpr
          rw [toFinDigraph_adj]
          change G.adj (f (i.castLE hkM)) (f (j.castLE hkM)) ↔ σ.adj i j = true
          rw [hf_root i, hf_root j]
          exact (hφ.2 i j).symm }
    refine Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · intro i j
      apply Bool.eq_iff_iff.mpr
      rw [show K.graph.adj (jointIncl₁ i) (jointIncl₁ j) = true ↔
        G.adj (f (jointIncl₁ i)) (f (jointIncl₁ j)) from toFinDigraph_adj _ _ _]
      rw [hf_1 i, hf_1 j]
      exact (hE1.2 i j).symm
    · intro i j
      apply Bool.eq_iff_iff.mpr
      rw [show K.graph.adj (jointIncl₂ hk₁ i) (jointIncl₂ hk₁ j) = true ↔
        G.adj (f (jointIncl₂ hk₁ i)) (f (jointIncl₂ hk₁ j)) from toFinDigraph_adj _ _ _]
      rw [hf_2 i, hf_2 j]
      exact (hE2.2 i j).symm
    · exact mem_flagEmbs.mpr ⟨(isInducedEmb_finDigraph_iff K.graph G f).mpr rfl, hf_root⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    apply Prod.ext
    · ext i
      have h := congr_fun (congr_arg DFunLike.coe heq) (jointIncl₁ i)
      change (if h1 : i.val < m₁ then p₁.1 ⟨i.val, h1⟩ else _) =
        (if h2 : i.val < m₁ then p₂.1 ⟨i.val, h2⟩ else _) at h
      rwa [dite_eq_left i.isLt, dite_eq_left i.isLt] at h
    · ext i
      by_cases hi : i.val < k
      · have hr1 := (mem_flagEmbs.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).2 ⟨i.val, hi⟩
        have hr2 := (mem_flagEmbs.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).2 ⟨i.val, hi⟩
        exact hr1.trans hr2.symm
      · have h := congr_fun (congr_arg DFunLike.coe heq) (jointIncl₂ hk₁ i)
        have hj : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val = m₁ + (i.val - k) :=
          jointIncl₂_val_ge hk₁ hi
        have hm : ¬ ((jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁) := by omega
        change (if h1 : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁ then _ else _) =
          (if h2 : (jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val < m₁ then _ else _) at h
        rw [dite_eq_right hm, dite_eq_right hm] at h
        have hi_eq : (⟨k + ((jointIncl₂ (m₁ := m₁) (m₂ := m₂) hk₁ i).val - m₁), by omega⟩ : Fin m₂) = i :=
          Fin.ext (by dsimp only [Fin.val_mk]; omega)
        rwa [hi_eq] at h
  · intro f hf
    rcases Finset.mem_biUnion.mp hf with ⟨K, hKmem, hfK⟩
    rcases (Finset.mem_filter.mp hKmem).2 with ⟨hJ1, hJ2⟩
    rcases mem_flagEmbs.mp hfK with ⟨hKemb, hf_root⟩
    let p₁ : Fin m₁ ↪ V := jointIncl₁.trans f
    let p₂ : Fin m₂ ↪ V := (jointIncl₂ hk₁).trans f
    refine ⟨(p₁, p₂), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine mem_flagEmbs.mpr ⟨⟨p₁.injective, fun i j => ?_⟩, fun i => ?_⟩
        · change F₁.graph.adj i j = true ↔ G.adj (f (jointIncl₁ i)) (f (jointIncl₁ j))
          rw [← hJ1 i j]; exact hKemb.2 (jointIncl₁ i) (jointIncl₁ j)
        · change f (jointIncl₁ (i.castLE hk₁)) = φ i
          rw [jointIncl₁_root hk₁ i]; exact hf_root i
      · refine mem_flagEmbs.mpr ⟨⟨p₂.injective, fun i j => ?_⟩, fun i => ?_⟩
        · change F₂.graph.adj i j = true ↔ G.adj (f (jointIncl₂ hk₁ i)) (f (jointIncl₂ hk₁ j))
          rw [← hJ2 i j]; exact hKemb.2 (jointIncl₂ hk₁ i) (jointIncl₂ hk₁ j)
        · change f (jointIncl₂ hk₁ (i.castLE hk₂)) = φ i
          rw [jointIncl₂_root hk₁ hk₂ i]; exact hf_root i
      · intro a b hab
        have h := congr_arg Fin.val (f.injective hab)
        have h1 : (jointIncl₁ (k := k) (m₁ := m₁) (m₂ := m₂) ⟨k + a.val, by omega⟩).val = k + a.val := rfl
        have h2 : (jointIncl₂ (k := k) (m₁ := m₁) (m₂ := m₂) hk₁ ⟨k + b.val, by omega⟩).val =
            m₁ + b.val := by
          rw [jointIncl₂_val_ge hk₁ (by omega : ¬ (k + b.val < k))]
          dsimp only; omega
        omega
    · ext i
      change (if h : i.val < m₁ then f (jointIncl₁ ⟨i.val, h⟩)
        else f (jointIncl₂ hk₁ ⟨k + (i.val - m₁), by omega⟩)) = f i
      by_cases hi : i.val < m₁
      · rw [dite_eq_left hi]
        exact congr_arg f (Fin.ext rfl)
      · rw [dite_eq_right hi]
        refine congr_arg f (Fin.ext ?_)
        rw [jointIncl₂_val_ge hk₁ (by omega : ¬ (k + (i.val - m₁) < k))]
        dsimp only; omega

/-- Exact overlap error bound: `overlapPairCount F₁ F₂ G φ` is bounded by the exact
union bound over pairs of free vertices. -/
lemma overlapPairCount_le {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    overlapPairCount F₁ F₂ G φ ≤
      (m₁ - k) * (m₂ - k) * (Fintype.card V - k) *
        (Fintype.card V - k - 1).descFactorial (m₁ - k - 1) *
        (Fintype.card V - k - 1).descFactorial (m₂ - k - 1) := by
  classical
  let α := {v : V // v ∉ Set.range φ}
  let s := (flagEmbs F₁ G φ ×ˢ flagEmbs F₂ G φ).filter fun p =>
    ∃ a : Fin (m₁ - k), ∃ b : Fin (m₂ - k),
      p.1 ⟨k + a.val, by omega⟩ = p.2 ⟨k + b.val, by omega⟩
  let ovlp : Finset ((Fin (m₁ - k) ↪ α) × (Fin (m₂ - k) ↪ α)) :=
    Finset.univ.filter fun q => ∃ a : Fin (m₁ - k), ∃ b : Fin (m₂ - k), q.1 a = q.2 b
  have hle : s.card ≤ ovlp.card := by
    by_cases hs : s.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hs
      have hrout : ∀ p ∈ s, (∀ i : Fin k, p.1 (i.castLE hk₁) = φ i) ∧
          (∀ i : Fin k, p.2 (i.castLE hk₂) = φ i) := fun p hp =>
        ⟨(mem_flagEmbs.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).2,
         (mem_flagEmbs.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).2⟩
      let dflt : (Fin (m₁ - k) ↪ α) × (Fin (m₂ - k) ↪ α) :=
        (extEmbEquiv hk₁ φ ⟨p₀.1, (hrout p₀ hp₀).1⟩, extEmbEquiv hk₂ φ ⟨p₀.2, (hrout p₀ hp₀).2⟩)
      let g : (Fin m₁ ↪ V) × (Fin m₂ ↪ V) → (Fin (m₁ - k) ↪ α) × (Fin (m₂ - k) ↪ α) :=
        fun p => if h : (∀ i : Fin k, p.1 (i.castLE hk₁) = φ i) ∧
            (∀ i : Fin k, p.2 (i.castLE hk₂) = φ i)
          then (extEmbEquiv hk₁ φ ⟨p.1, h.1⟩, extEmbEquiv hk₂ φ ⟨p.2, h.2⟩)
          else dflt
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, a, b, hab⟩
        have hr := hrout p hp
        change g p ∈ ovlp
        dsimp only [g]; rw [dite_eq_left hr]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, Subtype.ext hab⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hr1 := hrout p₁ hp₁
        have hr2 := hrout p₂ hp₂
        dsimp only [g] at heq; rw [dite_eq_left hr1, dite_eq_left hr2] at heq
        have h1 := (extEmbEquiv hk₁ φ).injective (Prod.mk.inj heq).1
        have h2 := (extEmbEquiv hk₂ φ).injective (Prod.mk.inj heq).2
        exact Prod.ext (congr_arg Subtype.val h1) (congr_arg Subtype.val h2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  have hcardα : Fintype.card α = Fintype.card V - k := by
    have hrange : (Finset.univ.filter fun v : V => v ∈ Set.range φ) = Finset.univ.image φ := by
      ext v; simp [Set.mem_range]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype, hrange,
      Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]
  calc overlapPairCount F₁ F₂ G φ = s.card := rfl
    _ ≤ ovlp.card := hle
    _ ≤ (m₁ - k) * (m₂ - k) * Fintype.card α *
          (Fintype.card α - 1).descFactorial (m₁ - k - 1) *
          (Fintype.card α - 1).descFactorial (m₂ - k - 1) :=
        card_overlapping_emb_pairs_le
    _ = (m₁ - k) * (m₂ - k) * (Fintype.card V - k) *
          (Fintype.card V - k - 1).descFactorial (m₁ - k - 1) *
          (Fintype.card V - k - 1).descFactorial (m₂ - k - 1) := by rw [hcardα]

/-- Exact finite overlap discrepancy defined by `flagDensity F₁ * flagDensity F₂ - jointFlagDensity`. -/
noncomputable def flagOverlapErr {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) : ℚ :=
  flagDensity F₁ G φ * flagDensity F₂ G φ - jointFlagDensity F₁ F₂ G φ

/-- Exact decomposition identity: `flagDensity F₁ * flagDensity F₂ = jointFlagDensity + flagOverlapErr`. -/
theorem flagDensity_mul_eq_joint_add_overlap {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (φ : Fin k ↪ V) :
    flagDensity F₁ G φ * flagDensity F₂ G φ =
      jointFlagDensity F₁ F₂ G φ + flagOverlapErr F₁ F₂ G φ := by
  unfold flagOverlapErr; ring

open scoped Classical in
/-- Exact finite bound on the overlap error term `|flagOverlapErr F₁ F₂ G φ|`:
sharp for all `n = |V| ≥ m₁ + (m₂ - k)` with explicit constant `(m₁ - k) * (m₂ - k) / (n - k)`. -/
theorem abs_flagDensity_mul_sub_joint_le {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) {φ : Fin k ↪ V}
    (hφ : IsInducedEmb σ.toDigraph G φ) (hM : m₁ + (m₂ - k) ≤ Fintype.card V) :
    |flagDensity F₁ G φ * flagDensity F₂ G φ - jointFlagDensity F₁ F₂ G φ| ≤
      (((m₁ - k) * (m₂ - k) : ℕ) : ℚ) / ((Fintype.card V - k : ℕ) : ℚ) := by
  set n := Fintype.card V
  set l₁ := m₁ - k
  set l₂ := m₂ - k
  set N := n - k
  set d₁ := N.descFactorial l₁
  set d₂ := N.descFactorial l₂
  set d₁₂ := N.descFactorial (l₁ + l₂)
  set D := disjointPairCount F₁ F₂ G φ
  set O := overlapPairCount F₁ F₂ G φ
  have hl_eq : m₁ + (m₂ - k) - k = l₁ + l₂ := by omega
  have hjoint_eq : jointFlagDensity F₁ F₂ G φ = (D : ℚ) / (d₁₂ : ℚ) := by
    have hD : D = ∑ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ,
        if IsJointExt F₁ F₂ K then flagCount K G φ else 0 :=
      disjointPairCount_eq_sum_joint F₁ F₂ G hφ
    have hjoint_term : ∀ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ,
        (if IsJointExt F₁ F₂ K then flagDensity K G φ else 0) =
          (if IsJointExt F₁ F₂ K then (flagCount K G φ : ℚ) else 0) / (d₁₂ : ℚ) := fun K => by
      by_cases hK : IsJointExt F₁ F₂ K
      · rw [ite_eq_left hK, ite_eq_left hK]; unfold flagDensity; rw [hl_eq]
      · rw [ite_eq_right hK, ite_eq_right hK, zero_div]
    rw [jointFlagDensity, Finset.sum_congr rfl fun K _ => hjoint_term K, ← Finset.sum_div]
    congr 1
    rw [hD, Nat.cast_sum]
    refine Finset.sum_congr rfl fun K _ => by by_cases hK : IsJointExt F₁ F₂ K <;> simp [hK]
  have hprod_eq : flagDensity F₁ G φ * flagDensity F₂ G φ =
      (D : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) + (O : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) := by
    unfold flagDensity
    have hsplit : (flagCount F₁ G φ : ℚ) * (flagCount F₂ G φ : ℚ) = (D : ℚ) + (O : ℚ) := by
      exact_mod_cast flagCount_mul_eq_disjoint_add_overlap F₁ F₂ G φ
    rw [div_mul_div_comm, hsplit, add_div]
  have hsub : flagDensity F₁ G φ * flagDensity F₂ G φ - jointFlagDensity F₁ F₂ G φ =
      (O : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) -
        ((D : ℚ) / (d₁₂ : ℚ)) * (1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ))) := by
    rw [hprod_eq, hjoint_eq]
    have hd12 : (d₁₂ : ℚ) ≠ 0 := by exact_mod_cast (descFactorial_pos_of_le (by omega : l₁ + l₂ ≤ N)).ne'
    have hd1 : (d₁ : ℚ) ≠ 0 := by exact_mod_cast (descFactorial_pos_of_le (by omega : l₁ ≤ N)).ne'
    have hd2 : (d₂ : ℚ) ≠ 0 := by exact_mod_cast (descFactorial_pos_of_le (by omega : l₂ ≤ N)).ne'
    field_simp [hd12, hd1, hd2]
    ring
  rw [hsub]
  by_cases hl : l₁ = 0 ∨ l₂ = 0
  · rcases hl with hl1 | hl2
    · have hO0 : O = 0 := Nat.eq_zero_of_le_zero (by
        have := overlapPairCount_le F₁ F₂ G φ
        simpa [l₁, hl1] using this)
      have hd1_1 : d₁ = 1 := by simp [d₁, hl1]
      have hd12_2 : d₁₂ = d₂ := by dsimp only [d₁₂, d₂]; simp [hl1]
      have hd2ne : (d₂ : ℚ) ≠ 0 := by exact_mod_cast (descFactorial_pos_of_le (by omega : l₂ ≤ N)).ne'
      simp [hO0, hd1_1, hd12_2, hd2ne, hl1]
    · have hO0 : O = 0 := Nat.eq_zero_of_le_zero (by
        have := overlapPairCount_le F₁ F₂ G φ
        simpa [l₂, hl2] using this)
      have hd2_1 : d₂ = 1 := by simp [d₂, hl2]
      have hd12_1 : d₁₂ = d₁ := by dsimp only [d₁₂, d₁]; simp [hl2]
      have hd1ne : (d₁ : ℚ) ≠ 0 := by exact_mod_cast (descFactorial_pos_of_le (by omega : l₁ ≤ N)).ne'
      simp [hO0, hd2_1, hd12_1, hd1ne, hl2]
  · push Not at hl
    have hl1_pos : 1 ≤ l₁ := Nat.pos_of_ne_zero hl.1
    have hl2_pos : 1 ≤ l₂ := Nat.pos_of_ne_zero hl.2
    have hN_pos : 0 < N := by omega
    have hNQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
    have hd1_eq : d₁ = N * (N - 1).descFactorial (l₁ - 1) := descFactorial_eq_mul_pred hl1_pos
    have hd2_eq : d₂ = N * (N - 1).descFactorial (l₂ - 1) := descFactorial_eq_mul_pred hl2_pos
    have hd1_pos : (0 : ℚ) < (d₁ : ℚ) := by exact_mod_cast descFactorial_pos_of_le (by omega : l₁ ≤ N)
    have hd2_pos : (0 : ℚ) < (d₂ : ℚ) := by exact_mod_cast descFactorial_pos_of_le (by omega : l₂ ≤ N)
    have hd12_pos : (0 : ℚ) < (d₁₂ : ℚ) := by exact_mod_cast descFactorial_pos_of_le (by omega : l₁ + l₂ ≤ N)
    have hprod_pos : (0 : ℚ) < (d₁ : ℚ) * (d₂ : ℚ) := mul_pos hd1_pos hd2_pos
    have hratio : ((l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) *
        (N - 1).descFactorial (l₂ - 1) : ℕ) : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) =
        ((l₁ * l₂ : ℕ) : ℚ) / (N : ℚ) := by
      have hd12_fac : ((d₁ : ℚ) * (d₂ : ℚ)) =
          (N : ℚ) * (N : ℚ) * ((N - 1).descFactorial (l₁ - 1) : ℚ) *
            ((N - 1).descFactorial (l₂ - 1) : ℚ) := by
        rw [hd1_eq, hd2_eq]; push_cast; ring
      have hf1ne : ((N - 1).descFactorial (l₁ - 1) : ℚ) ≠ 0 := by
        exact_mod_cast (descFactorial_pos_of_le (by omega : l₁ - 1 ≤ N - 1)).ne'
      have hf2ne : ((N - 1).descFactorial (l₂ - 1) : ℚ) ≠ 0 := by
        exact_mod_cast (descFactorial_pos_of_le (by omega : l₂ - 1 ≤ N - 1)).ne'
      rw [hd12_fac]
      push_cast
      field_simp [hNQ.ne', hf1ne, hf2ne]
    set B : ℚ := ((l₁ * l₂ : ℕ) : ℚ) / (N : ℚ)
    set A : ℚ := (O : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ))
    set C : ℚ := ((D : ℚ) / (d₁₂ : ℚ)) * (1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)))
    have hA0 : 0 ≤ A := by positivity
    have hAB : A ≤ B := by
      have hO : (O : ℚ) ≤ ((l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) *
          (N - 1).descFactorial (l₂ - 1) : ℕ) : ℚ) := by
        exact_mod_cast overlapPairCount_le F₁ F₂ G φ
      calc A ≤ ((l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) *
              (N - 1).descFactorial (l₂ - 1) : ℕ) : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) :=
            div_le_div_of_nonneg_right hO hprod_pos.le
        _ = B := hratio
    have hD_le : (D : ℚ) / (d₁₂ : ℚ) ≤ 1 := by
      rw [← hjoint_eq]
      unfold jointFlagDensity
      calc ∑ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ,
              (if IsJointExt F₁ F₂ K then flagDensity K G φ else 0)
          ≤ ∑ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ, flagDensity K G φ :=
            Finset.sum_le_sum fun K _ => by split_ifs <;> [exact le_rfl; exact flagDensity_nonneg K G φ]
        _ = 1 := sum_flagDensity_eq_one G hφ hM
    have hd12_le : d₁₂ ≤ d₁ * d₂ := descFactorial_add_le_mul N l₁ l₂
    have hdiff_nn : 0 ≤ 1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) := by
      rw [sub_nonneg, div_le_one hprod_pos]
      exact_mod_cast hd12_le
    have hC0 : 0 ≤ C := mul_nonneg (by positivity) hdiff_nn
    have hCB : C ≤ B := by
      have hsub_le : 1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) ≤ B := by
        have h1 : 1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) =
            ((d₁ * d₂ - d₁₂ : ℕ) : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) := by
          rw [Nat.cast_sub hd12_le, Nat.cast_mul, sub_div, div_self hprod_pos.ne']
        rw [h1]
        have hnat : ((d₁ * d₂ - d₁₂ : ℕ) : ℚ) ≤ ((l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) *
            (N - 1).descFactorial (l₂ - 1) : ℕ) : ℚ) := by
          exact_mod_cast descFactorial_mul_sub_add_le N l₁ l₂
        calc ((d₁ * d₂ - d₁₂ : ℕ) : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ))
            ≤ ((l₁ * l₂ * N * (N - 1).descFactorial (l₁ - 1) *
                (N - 1).descFactorial (l₂ - 1) : ℕ) : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) :=
              div_le_div_of_nonneg_right hnat hprod_pos.le
          _ = B := hratio
      calc C ≤ 1 * (1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ))) :=
            mul_le_mul_of_nonneg_right hD_le hdiff_nn
        _ = 1 - (d₁₂ : ℚ) / ((d₁ : ℚ) * (d₂ : ℚ)) := one_mul _
        _ ≤ B := hsub_le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unlabeled joint flag density obtained by summing `indDensity K.graph G` over all joint
extensions `K` of `(F₁, F₂)`. -/
noncomputable def unlabeledJointDensity {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) : ℚ := by
  classical
  exact ∑ K : Flag (hk₁.trans (Nat.le_add_right m₁ (m₂ - k))) σ,
    if IsJointExt F₁ F₂ K then indDensity K.graph.toDigraph G else 0

/-- Exact unlabeling identity for `jointFlagDensity` (no assumption on `embCount σ G`). -/
lemma inv_descFactorial_mul_sum_jointFlagDensity_eq {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (hM : m₁ + (m₂ - k) ≤ Fintype.card V) :
    ((Fintype.card V).descFactorial k : ℚ)⁻¹ *
      (∑ φ ∈ indEmbs σ.toDigraph G, jointFlagDensity F₁ F₂ G φ) =
      unlabeledJointDensity F₁ F₂ G := by
  classical
  unfold jointFlagDensity unlabeledJointDensity
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  split_ifs
  · exact inv_descFactorial_mul_sum_flagDensity_eq_indDensity K G hM
  · simp

/-- Unlabeled finite Razborov product approximation: holds unconditionally for EVERY finite
digraph `G` on `n ≥ m₁ + (m₂ - k)` vertices (even when `embCount σ G = 0`). -/
theorem abs_avg_flagDensity_mul_sub_joint_le {k m₁ m₂ : ℕ} {hk₁ : k ≤ m₁} {hk₂ : k ≤ m₂}
    {σ : FinDigraph k} (F₁ : Flag hk₁ σ) (F₂ : Flag hk₂ σ)
    {V : Type*} [Fintype V] (G : Digraph V) (hM : m₁ + (m₂ - k) ≤ Fintype.card V) :
    |((Fintype.card V).descFactorial k : ℚ)⁻¹ *
        (∑ φ ∈ indEmbs σ.toDigraph G, flagDensity F₁ G φ * flagDensity F₂ G φ) -
      unlabeledJointDensity F₁ F₂ G| ≤
      (((m₁ - k) * (m₂ - k) : ℕ) : ℚ) / ((Fintype.card V - k : ℕ) : ℚ) := by
  rw [← inv_descFactorial_mul_sum_jointFlagDensity_eq F₁ F₂ G hM, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul]
  have hinv_nn : (0 : ℚ) ≤ ((Fintype.card V).descFactorial k : ℚ)⁻¹ := by positivity
  rw [abs_of_nonneg hinv_nn]
  set B : ℚ := (((m₁ - k) * (m₂ - k) : ℕ) : ℚ) / ((Fintype.card V - k : ℕ) : ℚ)
  have hB_nn : 0 ≤ B := by positivity
  calc ((Fintype.card V).descFactorial k : ℚ)⁻¹ *
          |∑ φ ∈ indEmbs σ.toDigraph G,
            (flagDensity F₁ G φ * flagDensity F₂ G φ - jointFlagDensity F₁ F₂ G φ)|
      ≤ ((Fintype.card V).descFactorial k : ℚ)⁻¹ *
          ∑ φ ∈ indEmbs σ.toDigraph G,
            |flagDensity F₁ G φ * flagDensity F₂ G φ - jointFlagDensity F₁ F₂ G φ| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv_nn
    _ ≤ ((Fintype.card V).descFactorial k : ℚ)⁻¹ * ∑ _φ ∈ indEmbs σ.toDigraph G, B :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun φ hφ =>
            abs_flagDensity_mul_sub_joint_le F₁ F₂ G (mem_indEmbs.mp hφ) hM)
          hinv_nn
    _ = ((embCount σ.toDigraph G : ℚ) / ((Fintype.card V).descFactorial k : ℚ)) * B := by
        simp only [Finset.sum_const, nsmul_eq_mul]; unfold embCount; ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (indDensity_le_one σ.toDigraph G) hB_nn
    _ = B := one_mul B

end FlagDensityAlgebra

/-! ## Section 3: Exact-Rational & Real PSD / Gram / LDLᵀ / Schur-Complement Matrix Engine -/

section PSDMatrixEngine

/-- Quadratic form `xᵀ Q x = ∑ i, ∑ j, x i * Q i j * x j` over a commutative ring `R`. -/
def quadForm {R ι : Type*} [CommRing R] [Fintype ι] (Q : Matrix ι ι R) (x : ι → R) : R :=
  ∑ i : ι, ∑ j : ι, x i * Q i j * x j

/-- Positive semidefiniteness of a square matrix over an ordered commutative ring `R`. -/
def IsPSDMatrix {R ι : Type*} [CommRing R] [LinearOrder R] [Fintype ι]
    (Q : Matrix ι ι R) : Prop :=
  ∀ x : ι → R, 0 ≤ quadForm Q x

lemma quadForm_eq_dotProduct {R ι : Type*} [CommRing R] [Fintype ι]
    (Q : Matrix ι ι R) (x : ι → R) :
    quadForm Q x = dotProduct x (Q.mulVec x) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_zero {R ι : Type*} [CommRing R] [Fintype ι] (x : ι → R) :
    quadForm (0 : Matrix ι ι R) x = 0 := by
  simp [quadForm]

lemma quadForm_zero_vec {R ι : Type*} [CommRing R] [Fintype ι] (A : Matrix ι ι R) :
    quadForm A 0 = 0 := by
  simp [quadForm]

lemma quadForm_add {R ι : Type*} [CommRing R] [Fintype ι]
    (A B : Matrix ι ι R) (x : ι → R) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  simp only [quadForm, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma quadForm_sub {R ι : Type*} [CommRing R] [Fintype ι]
    (A B : Matrix ι ι R) (x : ι → R) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  simp only [quadForm, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

lemma quadForm_smul {R ι : Type*} [CommRing R] [Fintype ι]
    (c : R) (A : Matrix ι ι R) (x : ι → R) :
    quadForm (c • A) x = c * quadForm A x := by
  simp only [quadForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma quadForm_sum {R ι α : Type*} [CommRing R] [Fintype ι]
    (s : Finset α) (A : α → Matrix ι ι R) (x : ι → R) :
    quadForm (∑ a ∈ s, A a) x = ∑ a ∈ s, quadForm (A a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadForm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quadForm_add, ih]

lemma quadForm_diagonal {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (d : ι → R) (x : ι → R) :
    quadForm (Matrix.diagonal d) x = ∑ i : ι, d i * (x i) ^ 2 := by
  simp only [quadForm, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exact congruence identity: `xᵀ (Lᵀ D L) x = (L x)ᵀ D (L x)`. -/
lemma quadForm_congruence {R κ ι : Type*} [CommRing R] [Fintype κ] [Fintype ι]
    (L : Matrix κ ι R) (D : Matrix κ κ R) (x : ι → R) :
    quadForm (Lᵀ * D * L) x = quadForm D (L.mulVec x) := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext k
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- Exact LDLᵀ quadratic-form expansion: `xᵀ (Lᵀ diag(d) L) x = ∑ k, d k * (L x)_k^2`. -/
lemma quadForm_ldl {R κ ι : Type*} [CommRing R] [Fintype κ] [Fintype ι] [DecidableEq κ]
    (L : Matrix κ ι R) (d : κ → R) (x : ι → R) :
    quadForm (Lᵀ * Matrix.diagonal d * L) x = ∑ k : κ, d k * (L.mulVec x k) ^ 2 := by
  rw [quadForm_congruence, quadForm_diagonal]

/-- **Congruence Closure of PSD:** if `D` is PSD then `Lᵀ D L` is PSD. -/
theorem congruence_isPSD {R κ ι : Type*} [CommRing R] [LinearOrder R]
    [Fintype κ] [Fintype ι] (L : Matrix κ ι R) {D : Matrix κ κ R} (hD : IsPSDMatrix D) :
    IsPSDMatrix (Lᵀ * D * L) := fun x => by
  rw [quadForm_congruence]; exact hD (L.mulVec x)

/-- **Diagonal PSD:** `diagonal d` is PSD whenever every diagonal entry is nonnegative. -/
theorem psd_diagonal {R ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype ι] [DecidableEq ι] {d : ι → R} (hd : ∀ i : ι, 0 ≤ d i) :
    IsPSDMatrix (Matrix.diagonal d) := fun x => by
  rw [quadForm_diagonal]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hd i) (sq_nonneg (x i))

/-- **Factored LDLᵀ Soundness:** `Lᵀ diag(d) L` is unconditionally PSD whenever `d ≥ 0`. -/
theorem ldl_isPSD {R κ ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype κ] [Fintype ι] [DecidableEq κ] (L : Matrix κ ι R) {d : κ → R}
    (hd : ∀ k : κ, 0 ≤ d k) :
    IsPSDMatrix (Lᵀ * Matrix.diagonal d * L) :=
  congruence_isPSD L (psd_diagonal hd)

/-- **Factored Gram Soundness:** `Lᵀ L` is unconditionally PSD for any matrix `L`. -/
theorem gram_isPSD {R κ ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype κ] [Fintype ι] (L : Matrix κ ι R) :
    IsPSDMatrix (Lᵀ * L) := by
  classical
  have h := ldl_isPSD L (d := fun _ : κ => (1 : R)) (fun _ => zero_le_one)
  rwa [Matrix.diagonal_one, Matrix.mul_one] at h

theorem psd_zero {R ι : Type*} [CommRing R] [LinearOrder R] [Fintype ι] :
    IsPSDMatrix (0 : Matrix ι ι R) := fun x => by simp [quadForm_zero]

theorem psd_add {R ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]
    {A B : Matrix ι ι R} (hA : IsPSDMatrix A) (hB : IsPSDMatrix B) :
    IsPSDMatrix (A + B) := fun x => by
  rw [quadForm_add]; exact add_nonneg (hA x) (hB x)

theorem psd_smul {R ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]
    {c : R} (hc : 0 ≤ c) {A : Matrix ι ι R} (hA : IsPSDMatrix A) :
    IsPSDMatrix (c • A) := fun x => by
  rw [quadForm_smul]; exact mul_nonneg hc (hA x)

theorem psd_sum {R ι α : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]
    (s : Finset α) {A : α → Matrix ι ι R} (hA : ∀ a ∈ s, IsPSDMatrix (A a)) :
    IsPSDMatrix (∑ a ∈ s, A a) := fun x => by
  rw [quadForm_sum]; exact Finset.sum_nonneg fun a ha => hA a ha x

/-- Principal submatrix of a PSD matrix is PSD. -/
theorem psd_submatrix {R ι κ : Type*} [CommRing R] [LinearOrder R] [Fintype ι] [Fintype κ]
    {Q : Matrix ι ι R} (hQ : IsPSDMatrix Q) (e : κ ↪ ι) :
    IsPSDMatrix (Q.submatrix e e) := by
  classical
  intro y
  let x : ι → R := fun i =>
    if h : ∃ j : κ, e j = i then y (Classical.choose h) else 0
  have hx_sum : quadForm Q x = quadForm (Q.submatrix e e) y := by
    unfold quadForm
    have houter : ∀ f : ι → R, (∀ i, i ∉ Set.range e → f i = 0) →
        ∑ i : ι, f i = ∑ j : κ, f (e j) := by
      intro f hf0
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e))]
      · exact Finset.sum_image (fun _ _ _ _ h => e.injective h)
      · intro i _ hi
        refine hf0 i fun ⟨j, hj⟩ => hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    have hx_e : ∀ j : κ, x (e j) = y j := fun j => by
      have h : ∃ j' : κ, e j' = e j := ⟨j, rfl⟩
      simp only [x, h, dite_true]
      rw [e.injective (Classical.choose_spec h)]
    have hx_0 : ∀ i : ι, i ∉ Set.range e → x i = 0 := fun i hi => by
      simp only [x, Set.mem_range.symm] at hi ⊢; simp [hi]
    rw [houter _ (fun i hi => by simp [hx_0 i hi])]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [houter _ (fun i hi => by simp [hx_0 i hi])]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    simp [hx_e, Matrix.submatrix_apply]
  rw [← hx_sum]; exact hQ x

/-- Quadratic form of a `2 × 2` block matrix. -/
lemma quadForm_fromBlocks {R α β : Type*} [CommRing R] [Fintype α] [Fintype β]
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R)
    (x : α → R) (y : β → R) :
    quadForm (Matrix.fromBlocks A B C D) (Sum.elim x y) =
      quadForm A x + (dotProduct x (B.mulVec y) + dotProduct y (C.mulVec x)) + quadForm D y := by
  simp only [quadForm, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Finset.sum_add_distrib, dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hB : ∑ i : α, ∑ j : β, x i * B i j * y j = ∑ i : α, ∑ j : β, x i * (B i j * y j) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hC : ∑ i : β, ∑ j : α, y i * C i j * x j = ∑ i : β, ∑ j : α, y i * (C i j * x j) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hB, hC]; ring

/-- **Block-Diagonal PSD Characterization:** `fromBlocks A 0 0 D` is PSD iff both `A` and `D` are PSD. -/
theorem psd_blockDiag_iff {R α β : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype α] [Fintype β] (A : Matrix α α R) (D : Matrix β β R) :
    IsPSDMatrix (Matrix.fromBlocks A 0 0 D) ↔ IsPSDMatrix A ∧ IsPSDMatrix D := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have h1 := h (Sum.elim x 0)
      rw [quadForm_fromBlocks] at h1
      simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero] at h1
      rwa [quadForm_zero_vec, add_zero] at h1
    · have h1 := h (Sum.elim 0 y)
      rw [quadForm_fromBlocks] at h1
      simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero] at h1
      rwa [quadForm_zero_vec, zero_add] at h1
  · rintro ⟨hA, hD⟩ z
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (a | b) <;> rfl
    rw [hz, quadForm_fromBlocks]
    simp only [Matrix.zero_mulVec, dotProduct_zero, add_zero]
    exact add_nonneg (hA _) (hD _)

private lemma ldl_entry_eq {R κ ι : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ ι R) (w : κ → R) (i j : ι) :
    (Mᵀ * Matrix.diagonal w * M) i j = ∑ k : κ, w k * M k i * M k j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun a _ hak => by simp [hak])
    (fun h => (h (Finset.mem_univ k)).elim)]
  simp only [ite_true]; ring

/-- **Schur Product Theorem for LDLᵀ-Factored Matrices:** over any ordered commutative ring `R`,
the entrywise (Hadamard) product of two LDLᵀ-factored PSD matrices is PSD. -/
theorem psd_hadamard_of_ldl {R κ₁ κ₂ ι : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype κ₁] [Fintype κ₂] [Fintype ι]
    [DecidableEq κ₁] [DecidableEq κ₂]
    (L₁ : Matrix κ₁ ι R) {d₁ : κ₁ → R} (hd₁ : ∀ k, 0 ≤ d₁ k)
    (L₂ : Matrix κ₂ ι R) {d₂ : κ₂ → R} (hd₂ : ∀ k, 0 ≤ d₂ k) :
    IsPSDMatrix (Matrix.of fun i j =>
      (L₁ᵀ * Matrix.diagonal d₁ * L₁) i j * (L₂ᵀ * Matrix.diagonal d₂ * L₂) i j) := by
  let L : Matrix (κ₁ × κ₂) ι R := Matrix.of fun p i => L₁ p.1 i * L₂ p.2 i
  let d : κ₁ × κ₂ → R := fun p => d₁ p.1 * d₂ p.2
  have heq : (Matrix.of fun i j =>
      (L₁ᵀ * Matrix.diagonal d₁ * L₁) i j * (L₂ᵀ * Matrix.diagonal d₂ * L₂) i j) =
      Lᵀ * Matrix.diagonal d * L := by
    ext i j
    rw [Matrix.of_apply, ldl_entry_eq L₁ d₁ i j, ldl_entry_eq L₂ d₂ i j, ldl_entry_eq L d i j,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [L, d, Matrix.of_apply]
    ring
  rw [heq]
  exact ldl_isPSD L fun p => mul_nonneg (hd₁ p.1) (hd₂ p.2)

/-- **Exact Symmetric Diagonally Dominant PSD Theorem:** over any ordered commutative ring `R`,
every symmetric matrix with `∑ j ≠ i, |Q i j| ≤ Q i i` for all `i` is PSD via an exact pairwise
SOS decomposition (zero square roots or divisions). -/
theorem symm_diagDom_isPSD {R ι : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι R} (hSym : Q.IsSymm)
    (hDD : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j| ≤ Q i i) :
    IsPSDMatrix Q := by
  intro x
  have h2_id : (2 : R) * quadForm Q x =
      (2 : R) * ∑ i : ι, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * (x i) ^ 2 +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          (|Q i j| * (x i) ^ 2 + |Q i j| * (x j) ^ 2 + 2 * Q i j * x i * x j) := by
    have hsplit : quadForm Q x =
        (∑ i : ι, Q i i * (x i) ^ 2) +
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * Q i j * x j := by
      unfold quadForm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := Finset.add_sum_erase Finset.univ (fun j => x i * Q i j * x j) (Finset.mem_univ i)
      rw [← h]; ring
    have hswap : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j| * (x j) ^ 2 =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j| * (x i) ^ 2 := by
      have hrw : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j| * (x j) ^ 2 =
          ∑ j : ι, if j ≠ i then |Q i j| * (x j) ^ 2 else 0 := fun i => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext j; simp
      have hlhs : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |Q i j| * (x i) ^ 2 =
          ∑ j : ι, if i ≠ j then |Q i j| * (x i) ^ 2 else 0 := fun i => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext j; simp [ne_comm]
      simp_rw [hrw, hlhs]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      by_cases h : j = i
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, ite_true]
        have hji : Q i j = Q j i := (congr_fun (congr_fun hSym.eq i) j).symm
        rw [hji]
    rw [hsplit]
    simp only [Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    have h2Q : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, 2 * Q i j * x i * x j =
        2 * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * Q i j * x j := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswap, h2Q]
    ring
  have hnn_diag : 0 ≤ (2 : R) * ∑ i : ι, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * (x i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hDD i)) (sq_nonneg (x i)))
  have hnn_off : 0 ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
      (|Q i j| * (x i) ^ 2 + |Q i j| * (x j) ^ 2 + 2 * Q i j * x i * x j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      by_cases hq : 0 ≤ Q i j
      · have heq : |Q i j| * (x i) ^ 2 + |Q i j| * (x j) ^ 2 + 2 * Q i j * x i * x j =
            Q i j * (x i + x j) ^ 2 := by rw [abs_of_nonneg hq]; ring
        rw [heq]; exact mul_nonneg hq (sq_nonneg _)
      · have hq' : Q i j ≤ 0 := le_of_not_ge hq
        have heq : |Q i j| * (x i) ^ 2 + |Q i j| * (x j) ^ 2 + 2 * Q i j * x i * x j =
            (-Q i j) * (x i - x j) ^ 2 := by rw [abs_of_nonpos hq']; ring
        rw [heq]; exact mul_nonneg (neg_nonneg.mpr hq') (sq_nonneg _)
  have h2nn : 0 ≤ (2 : R) * quadForm Q x := by rw [h2_id]; exact add_nonneg hnn_diag hnn_off
  exact nonneg_of_mul_nonneg_right h2nn (by positivity : (0 : R) < 2)

/-- Exact Haynsworth block Schur-complement quadratic-form identity over any field `K`. -/
lemma quadForm_fromBlocks_schur {K α β : Type*} [Field K] [Fintype α] [Fintype β]
    [DecidableEq α] {A : Matrix α α K} (hSym : A.IsSymm) (hUnit : IsUnit A.det)
    (B : Matrix α β K) (C : Matrix β β K) (x : α → K) (y : β → K) :
    quadForm (Matrix.fromBlocks A B Bᵀ C) (Sum.elim x y) =
      quadForm A (x + A⁻¹.mulVec (B.mulVec y)) + quadForm (C - Bᵀ * A⁻¹ * B) y := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hUnit
  have hinv_sym : (A⁻¹)ᵀ = A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSym.eq]
  rw [quadForm_fromBlocks, quadForm_sub]
  simp only [quadForm_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  have h1 : A.mulVec (A⁻¹.mulVec (B.mulVec y)) = B.mulVec y := by
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have h2 : dotProduct (A⁻¹.mulVec (B.mulVec y)) (A.mulVec x) = dotProduct x (B.mulVec y) := by
    calc dotProduct (A⁻¹.mulVec (B.mulVec y)) (A.mulVec x)
        = dotProduct (Aᵀ.mulVec (A⁻¹.mulVec (B.mulVec y))) x := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose]
            congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      _ = dotProduct (B.mulVec y) x := by rw [hSym.eq, h1]
      _ = dotProduct x (B.mulVec y) := dotProduct_comm _ _
  have h3 : dotProduct (A⁻¹.mulVec (B.mulVec y)) (B.mulVec y) =
      dotProduct y ((Bᵀ * A⁻¹ * B).mulVec y) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec]
    rw [dotProduct_comm]
    congr 1
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  have h4 : dotProduct y (Bᵀ.mulVec x) = dotProduct x (B.mulVec y) := by
    rw [Matrix.dotProduct_mulVec]
    rw [dotProduct_comm]
    congr 1
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [h1, h2, h3, h4]
  ring

/-- **Exact Two-Sided Block Schur Complement PSD Criterion:** over any ordered field `K`, for
symmetric invertible `A`, `fromBlocks A B Bᵀ C` is PSD iff both `A` and `C - Bᵀ A⁻¹ B` are PSD. -/
theorem schurComplement_isPSD_iff {K α β : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype α] [Fintype β] [DecidableEq α]
    {A : Matrix α α K} (hSym : A.IsSymm) (hUnit : IsUnit A.det)
    (B : Matrix α β K) (C : Matrix β β K) :
    IsPSDMatrix (Matrix.fromBlocks A B Bᵀ C) ↔
      IsPSDMatrix A ∧ IsPSDMatrix (C - Bᵀ * A⁻¹ * B) := by
  constructor
  · intro h
    refine ⟨fun x => ?_, fun y => ?_⟩
    · have h1 := h (Sum.elim x 0)
      rw [quadForm_fromBlocks] at h1
      simp only [Matrix.mulVec_zero, dotProduct_zero, zero_dotProduct, add_zero] at h1
      rwa [quadForm_zero_vec, add_zero] at h1
    · have := h (Sum.elim (-(A⁻¹.mulVec (B.mulVec y))) y)
      rw [quadForm_fromBlocks_schur hSym hUnit B C, neg_add_cancel] at this
      have h0 : quadForm A 0 = 0 := by simp [quadForm]
      rw [h0, zero_add] at this
      exact this
  · rintro ⟨hA, hS⟩ z
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by ext (a | b) <;> rfl
    rw [hz, quadForm_fromBlocks_schur hSym hUnit B C]
    exact add_nonneg (hA _) (hS _)

/-- Sufficiency form of the block Schur complement criterion. -/
theorem schurComplement_isPSD {K α β : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype α] [Fintype β] [DecidableEq α]
    {A : Matrix α α K} (hSym : A.IsSymm) (hUnit : IsUnit A.det)
    (B : Matrix α β K) (C : Matrix β β K)
    (hA : IsPSDMatrix A) (hS : IsPSDMatrix (C - Bᵀ * A⁻¹ * B)) :
    IsPSDMatrix (Matrix.fromBlocks A B Bᵀ C) :=
  (schurComplement_isPSD_iff hSym hUnit B C).mpr ⟨hA, hS⟩

/-- Factored LDLᵀ block Schur complement certificate: if `A = Lᵀ diag(d) L` with invertible `L`
and strictly positive `d > 0`, and `C - Bᵀ A⁻¹ B` is PSD, then `fromBlocks A B Bᵀ C` is PSD. -/
theorem schurComplement_of_ldl_isPSD {K α β : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype α] [Fintype β] [DecidableEq α]
    (L : Matrix α α K) (hL : IsUnit L.det) {d : α → K} (hd : ∀ i : α, 0 < d i)
    (B : Matrix α β K) (C : Matrix β β K)
    (hS : IsPSDMatrix (C - Bᵀ * (Lᵀ * Matrix.diagonal d * L)⁻¹ * B)) :
    IsPSDMatrix (Matrix.fromBlocks (Lᵀ * Matrix.diagonal d * L) B Bᵀ C) := by
  have hSym : (Lᵀ * Matrix.diagonal d * L).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hDet : IsUnit (Lᵀ * Matrix.diagonal d * L).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact (hL.mul (Finset.prod_ne_zero_iff.mpr fun i _ => (hd i).ne').isUnit).mul hL
  exact schurComplement_isPSD hSym hDet B C (ldl_isPSD L fun i => (hd i).le) hS

/-- Rational PSD matrices lift cleanly to real PSD matrices. -/
theorem isPSD_rat_to_real {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℚ} (hQ : IsPSDMatrix Q) :
    IsPSDMatrix (Q.map (Rat.cast : ℚ → ℝ)) := by
  -- For any real vector `x`, approximate? Wait: for exact LDLᵀ factors, lifting is immediate;
  -- for arbitrary rational PSD matrices, density of `ℚ` in `ℝ` gives `0 ≤ quadForm`.
  intro x
  by_contra hneg
  have hlt : quadForm (Q.map (Rat.cast : ℚ → ℝ)) x < 0 := lt_of_not_ge hneg
  have hcont : Continuous (fun y : ι → ℝ => quadForm (Q.map (Rat.cast : ℚ → ℝ)) y) := by
    unfold quadForm
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  have hopen : IsOpen {y : ι → ℝ | quadForm (Q.map (Rat.cast : ℚ → ℝ)) y < 0} :=
    isOpen_lt hcont continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hlt
  have hq_exists : ∀ i : ι, ∃ q : ℚ, |(q : ℝ) - x i| < δ := fun i => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - δ < x i + δ by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hq_exists
  have hmem : (fun i => (q i : ℝ)) ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i; simpa [Real.dist_eq] using hq i
  have hlt_q : quadForm (Q.map (Rat.cast : ℚ → ℝ)) (fun i => (q i : ℝ)) < 0 := hball hmem
  have hnn : (0 : ℝ) ≤ quadForm (Q.map (Rat.cast : ℚ → ℝ)) (fun i => (q i : ℝ)) := by
    have heq : quadForm (Q.map (Rat.cast : ℚ → ℝ)) (fun i => (q i : ℝ)) =
        ((quadForm Q q : ℚ) : ℝ) := by
      unfold quadForm; push_cast; rfl
    rw [heq]; exact_mod_cast hQ q
  linarith

/-- **Trace–PSD Pairing (General Ordered Ring):** if `P` is PSD and `Q = Lᵀ diag(d) L` with
`d ≥ 0`, then `0 ≤ tr(P * Q)` (zero square roots required). -/
theorem trace_mul_nonneg_of_isPSD_ldl {R κ ι : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype κ] [Fintype ι] [DecidableEq κ]
    {P : Matrix ι ι R} (hP : IsPSDMatrix P) (L : Matrix κ ι R) {d : κ → R}
    (hd : ∀ k : κ, 0 ≤ d k) :
    0 ≤ (P * (Lᵀ * Matrix.diagonal d * L)).trace := by
  have hcyc : (P * (Lᵀ * Matrix.diagonal d * L)).trace =
      ∑ k : κ, d k * quadForm P (fun i => L k i) := by
    calc (P * (Lᵀ * Matrix.diagonal d * L)).trace
        = (L * (P * (Lᵀ * Matrix.diagonal d))).trace := by
            rw [← Matrix.mul_assoc P (Lᵀ * Matrix.diagonal d) L, Matrix.trace_mul_comm]
      _ = ((L * P * Lᵀ) * Matrix.diagonal d).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ k : κ, (L * P * Lᵀ) k k * d k := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
      _ = ∑ k : κ, d k * quadForm P (fun i => L k i) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_comm]; congr 1
            simp only [Matrix.mul_apply, Matrix.transpose_apply, quadForm, Finset.sum_mul]
            rw [Finset.sum_comm]
  rw [hcyc]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hd k) (hP (fun i => L k i))

open scoped ComplexOrder in
/-- **Bridge to `DATG.Core.TracialSOS` (Complex PSD Lift of Real/Rational LDLᵀ Factor):**
every real LDLᵀ-factored PSD matrix lifts to a Hermitian `Matrix.PosSemidef` matrix over `ℂ`. -/
theorem posSemidef_complex_of_ldl_real {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (L : Matrix κ ι ℝ) {d : κ → ℝ} (hd : ∀ k : κ, 0 ≤ d k) :
    ((Lᵀ * Matrix.diagonal d * L).map (Complex.ofReal : ℝ → ℂ)).PosSemidef := by
  let Lc : Matrix κ ι ℂ := L.map Complex.ofReal
  let Dc : Matrix κ κ ℂ := Matrix.diagonal fun k => ((d k : ℝ) : ℂ)
  have hmap : (Lᵀ * Matrix.diagonal d * L).map (Complex.ofReal : ℝ → ℂ) =
      Lcᴴ * Dc * Lc := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Lc, Dc, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hmap]
  have hD : Dc.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact_mod_cast hd k
  simpa [Matrix.mul_assoc] using hD.mul_mul_conjTranspose_same Lcᴴ

open scoped ComplexOrder in
/-- **Bridge to `DATG.Core.TracialSOS` (Complex Trace–PSD Pairing):**
for any complex `P.PosSemidef` and any real LDLᵀ-factored `Q = Lᵀ diag(d) L` (`d ≥ 0`),
`0 ≤ Re tr(P * Q_ℂ)`. -/
theorem trace_re_mul_ldl_nonneg_complex {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (L : Matrix κ ι ℝ) {d : κ → ℝ} (hd : ∀ k : κ, 0 ≤ d k) :
    0 ≤ ((P * (Lᵀ * Matrix.diagonal d * L).map (Complex.ofReal : ℝ → ℂ)).trace).re := by
  obtain ⟨R, hR, hRsq⟩ := DATG.Core.TracialSOS.exists_hermitian_sq_eq hP
  let Lc : Matrix κ ι ℂ := L.map Complex.ofReal
  let sqD : Matrix κ κ ℂ := Matrix.diagonal fun k => ((Real.sqrt (d k) : ℝ) : ℂ)
  have hQ : (Lᵀ * Matrix.diagonal d * L).map (Complex.ofReal : ℝ → ℂ) =
      (sqD * Lc)ᴴ * (sqD * Lc) := by
    ext i j
    have hL : ((Lᵀ * Matrix.diagonal d * L).map (Complex.ofReal : ℝ → ℂ)) i j =
        ∑ k : κ, (d k : ℂ) * (L k i : ℂ) * (L k j : ℂ) := by
      rw [Matrix.map_apply, ldl_entry_eq L d i j]
      push_cast; rfl
    have hR' : ((sqD * Lc)ᴴ * (sqD * Lc)) i j =
        ∑ k : κ, ((Real.sqrt (d k) : ℂ) * (L k i : ℂ)) * ((Real.sqrt (d k) : ℂ) * (L k j : ℂ)) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.conjTranspose_apply]
      have hent : ∀ a : ι, (sqD * Lc) k a = (Real.sqrt (d k) : ℂ) * (L k a : ℂ) := fun a => by
        simp [sqD, Lc, Matrix.diagonal_mul]
      rw [hent i, hent j]
      simp [mul_comm]
    rw [hL, hR']
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsq : (Real.sqrt (d k) : ℂ) * (Real.sqrt (d k) : ℂ) = (d k : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hd k)
    calc (d k : ℂ) * (L k i : ℂ) * (L k j : ℂ)
        = ((Real.sqrt (d k) : ℂ) * (Real.sqrt (d k) : ℂ)) * (L k i : ℂ) * (L k j : ℂ) := by rw [hsq]
      _ = ((Real.sqrt (d k) : ℂ) * (L k i : ℂ)) * ((Real.sqrt (d k) : ℂ) * (L k j : ℂ)) := by ring
  have htr : (P * (Lᵀ * Matrix.diagonal d * L).map (Complex.ofReal : ℝ → ℂ)).trace =
      ((sqD * Lc * R)ᴴ * (sqD * Lc * R)).trace := by
    rw [hQ, ← hRsq, Matrix.conjTranspose_mul (sqD * Lc) R, hR.eq]
    calc (R * R * ((sqD * Lc)ᴴ * (sqD * Lc))).trace
        = (R * ((sqD * Lc)ᴴ * (sqD * Lc)) * R).trace := by
            rw [Matrix.mul_assoc R R, Matrix.trace_mul_comm]
      _ = (R * (sqD * Lc)ᴴ * (sqD * Lc * R)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  exact DATG.Core.TracialSOS.frobSq_nonneg (sqD * Lc * R)

open scoped ComplexOrder in
/-- Rational LDLᵀ certificate lifts to complex `Matrix.PosSemidef`. -/
theorem posSemidef_complex_of_ldl_rat {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (L : Matrix κ ι ℚ) {d : κ → ℚ} (hd : ∀ k : κ, 0 ≤ d k) :
    ((Lᵀ * Matrix.diagonal d * L).map (Rat.cast : ℚ → ℂ)).PosSemidef := by
  have h := posSemidef_complex_of_ldl_real (L.map (Rat.cast : ℚ → ℝ))
    (d := fun k => (d k : ℝ)) (fun k => by exact_mod_cast hd k)
  convert h using 1
  ext i j
  rw [Matrix.map_apply, ldl_entry_eq L d i j, Matrix.map_apply,
    ldl_entry_eq (L.map (Rat.cast : ℚ → ℝ)) (fun k => (d k : ℝ)) i j]
  push_cast
  rfl

end PSDMatrixEngine

/-! ## Section 4: Sovereign Finite Flag-SOS Certificate Verifier & `DPCG` Weak Duality -/

section FlagSOSVerifier

/-- Helper: every `M`-vertex induced subdigraph of `G` satisfies a predicate `theory`. -/
def SatisfiesTheory {M : ℕ} (theory : FinDigraph M → Prop) {V : Type*} (G : Digraph V) : Prop :=
  ∀ f : Fin M ↪ V, theory (toFinDigraph (pullbackDigraph G f))

/-- A single rooted type block in a factored Flag-SOS certificate at target size `M` over an
ordered field `K`. -/
structure FlagBlock (K : Type*) [Field K] [LinearOrder K] (M : ℕ) where
  /-- Root type size `k`. -/
  k : ℕ
  /-- Basis flag size `m`. -/
  m : ℕ
  /-- Number of flags in the basis. -/
  r : ℕ
  /-- Number of rank-1 square terms in the LDLᵀ factorization. -/
  s : ℕ
  /-- Constraint `k ≤ m`. -/
  hk : k ≤ m
  /-- Constraint that two flags sharing `k` roots fit inside `M` vertices. -/
  hM : m + (m - k) ≤ M
  /-- Root type digraph on `Fin k`. -/
  typeGraph : FinDigraph k
  /-- Basis of rooted flags extending `typeGraph`. -/
  basis : Fin r → Flag hk typeGraph
  /-- LDLᵀ factor matrix `L : Matrix (Fin s) (Fin r) K`. -/
  factor : Matrix (Fin s) (Fin r) K
  /-- Nonnegative diagonal weights `d : Fin s → K`. -/
  weights : Fin s → K
  /-- Nonnegativity certificate for every weight. -/
  weights_nonneg : ∀ j : Fin s, 0 ≤ weights j

/-- The Gram/LDLᵀ PSD matrix `Q = Lᵀ diag(d) L` of a `FlagBlock`. -/
def FlagBlock.gramMat {K : Type*} [Field K] [LinearOrder K] {M : ℕ}
    (B : FlagBlock K M) : Matrix (Fin B.r) (Fin B.r) K :=
  B.factorᵀ * Matrix.diagonal B.weights * B.factor

lemma FlagBlock.gramMat_isPSD {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : ℕ} (B : FlagBlock K M) : IsPSDMatrix B.gramMat :=
  ldl_isPSD B.factor B.weights_nonneg

/-- Exact evaluation of a single `FlagBlock` quadratic form averaged over all root embeddings
(normalized by `|V|.descFactorial B.k`). -/
noncomputable def FlagBlock.evalBlock {K : Type*} [Field K] [LinearOrder K] {M : ℕ}
    (B : FlagBlock K M) {V : Type*} [Fintype V] (G : Digraph V) : K :=
  ((Fintype.card V).descFactorial B.k : K)⁻¹ *
    ∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
      quadForm B.gramMat (fun i => (flagDensity (B.basis i) G φ : K))

/-- **Zero-Error Block Nonnegativity:** for EVERY finite digraph `G`, `0 ≤ B.evalBlock G`. -/
theorem flagBlock_eval_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : ℕ} (B : FlagBlock K M) {V : Type*} [Fintype V] (G : Digraph V) :
    0 ≤ B.evalBlock G := by
  unfold FlagBlock.evalBlock
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun φ _ => B.gramMat_isPSD _)

open scoped Classical in
/-- Exact lifted coefficient of `H : FinDigraph M` in the non-overlapping Gram expansion of `B`. -/
noncomputable def FlagBlock.blockCoeff {K : Type*} [Field K] [LinearOrder K] {M : ℕ}
    (B : FlagBlock K M) (H : FinDigraph M) : K :=
  ∑ i : Fin B.r, ∑ j : Fin B.r,
    B.gramMat i j *
      ∑ J : Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
        if IsJointExt (B.basis i) (B.basis j) J then
          (indDensity J.graph.toDigraph H.toDigraph : K)
        else 0

/-- Exact overlap error numerator `∑_{i, j} |Q_{ij}| * (m - k)^2` for a single `FlagBlock`. -/
def FlagBlock.overlapBound {K : Type*} [Field K] [LinearOrder K] {M : ℕ}
    (B : FlagBlock K M) : K :=
  (∑ i : Fin B.r, ∑ j : Fin B.r, |B.gramMat i j|) * (((B.m - B.k) * (B.m - B.k) : ℕ) : K)

/-- Closed-form `1 / n`-scaled overlap constant valid for all `n ≥ M`. -/
def FlagBlock.scaledOverlapConst {K : Type*} [Field K] [LinearOrder K] {M : ℕ}
    (B : FlagBlock K M) : K :=
  if B.k < M then B.overlapBound * ((M : K) / ((M - B.k : ℕ) : K)) else 0

lemma FlagBlock.overlapBound_div_le_scaled {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M n : ℕ} (B : FlagBlock K M) (hMn : M ≤ n) :
    B.overlapBound / ((n - B.k : ℕ) : K) ≤ B.scaledOverlapConst / (n : K) := by
  unfold FlagBlock.scaledOverlapConst
  by_cases hlt : B.k < M
  · simp only [hlt, ite_true]
    have hMpos : (0 : K) < (M : K) := by exact_mod_cast (by omega : 0 < M)
    have hMkpos : (0 : K) < ((M - B.k : ℕ) : K) := by exact_mod_cast (by omega : 0 < M - B.k)
    have hnpos : (0 : K) < (n : K) := by exact_mod_cast (by omega : 0 < n)
    have hnkpos : (0 : K) < ((n - B.k : ℕ) : K) := by exact_mod_cast (by omega : 0 < n - B.k)
    have hkey : ((M - B.k : ℕ) : K) * (n : K) ≤ (M : K) * ((n - B.k : ℕ) : K) := by
      have hnat : (M - B.k) * n ≤ M * (n - B.k) := by
        zify [hlt.le, (hlt.le.trans hMn)]
        have : (M : ℤ) ≤ (n : ℤ) := by exact_mod_cast hMn
        have : (0 : ℤ) ≤ (B.k : ℤ) := by positivity
        nlinarith
      exact_mod_cast hnat
    have hOB_nn : 0 ≤ B.overlapBound := by
      unfold FlagBlock.overlapBound
      exact mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (by positivity)
    rw [div_le_div_iff₀ hnkpos hnpos]
    have hmul : B.overlapBound * ((M : K) / ((M - B.k : ℕ) : K)) * ((n - B.k : ℕ) : K) =
        B.overlapBound * ((M : K) * ((n - B.k : ℕ) : K)) / ((M - B.k : ℕ) : K) := by ring
    rw [hmul, le_div_iff₀ hMkpos]
    calc B.overlapBound * (n : K) * ((M - B.k : ℕ) : K)
        = B.overlapBound * (((M - B.k : ℕ) : K) * (n : K)) := by ring
      _ ≤ B.overlapBound * ((M : K) * ((n - B.k : ℕ) : K)) :=
          mul_le_mul_of_nonneg_left hkey hOB_nn
  · have hm_eq : B.m = B.k := by have := B.hk; have := B.hM; omega
    simp [hlt, FlagBlock.overlapBound, hm_eq]

/-- Relating the linear combination of `blockCoeff` against `G`'s `M`-vertex densities to
`unlabeledJointDensity`. -/
lemma FlagBlock.sum_blockCoeff_eq_joint {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : FlagBlock K M) {V : Type*} [Fintype V]
    (G : Digraph V) (hMn : M ≤ Fintype.card V) :
    ∑ H : FinDigraph M, B.blockCoeff H * (indDensity H.toDigraph G : K) =
      ∑ i : Fin B.r, ∑ j : Fin B.r,
        B.gramMat i j * (unlabeledJointDensity (B.basis i) (B.basis j) G : K) := by
  classical
  unfold FlagBlock.blockCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  unfold unlabeledJointDensity
  push_cast
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : IsJointExt (B.basis i) (B.basis j) J
  · simp only [hJ, ite_true]
    have hlift := indDensity_lift_chain_rule J.graph.toDigraph G B.hM hMn
    rw [hlift]; push_cast; rfl
  · simp [hJ]

/-- Exact finite bound on the gap between `B.evalBlock G` and its non-overlapping `M`-vertex
linear expansion. -/
theorem flagBlock_eval_sub_expansion_abs_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : FlagBlock K M) {V : Type*} [Fintype V]
    (G : Digraph V) (hMn : M ≤ Fintype.card V) :
    |B.evalBlock G - ∑ H : FinDigraph M, B.blockCoeff H * (indDensity H.toDigraph G : K)| ≤
      B.overlapBound / ((Fintype.card V - B.k : ℕ) : K) := by
  rw [B.sum_blockCoeff_eq_joint G hMn]
  have heval : B.evalBlock G =
      ∑ i : Fin B.r, ∑ j : Fin B.r,
        B.gramMat i j *
          (((Fintype.card V).descFactorial B.k : K)⁻¹ *
            ∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
              ((flagDensity (B.basis i) G φ * flagDensity (B.basis j) G φ : ℚ) : K)) := by
    unfold FlagBlock.evalBlock quadForm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun φ _ => ?_
    push_cast; ring
  rw [heval]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  unfold FlagBlock.overlapBound
  rw [Finset.sum_mul, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hQ := abs_avg_flagDensity_mul_sub_joint_le (B.basis i) (B.basis j) G (B.hM.trans hMn)
  have hK : |((Fintype.card V).descFactorial B.k : K)⁻¹ *
        (∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
          ((flagDensity (B.basis i) G φ * flagDensity (B.basis j) G φ : ℚ) : K)) -
      (unlabeledJointDensity (B.basis i) (B.basis j) G : K)| =
      ((|((Fintype.card V).descFactorial B.k : ℚ)⁻¹ *
          (∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
            flagDensity (B.basis i) G φ * flagDensity (B.basis j) G φ) -
        unlabeledJointDensity (B.basis i) (B.basis j) G| : ℚ) : K) := by
    have heq_in : ((Fintype.card V).descFactorial B.k : K)⁻¹ *
          (∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
            ((flagDensity (B.basis i) G φ * flagDensity (B.basis j) G φ : ℚ) : K)) -
        (unlabeledJointDensity (B.basis i) (B.basis j) G : K) =
        ((((Fintype.card V).descFactorial B.k : ℚ)⁻¹ *
            (∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
              flagDensity (B.basis i) G φ * flagDensity (B.basis j) G φ) -
          unlabeledJointDensity (B.basis i) (B.basis j) G : ℚ) : K) := by
      push_cast; rfl
    rw [heq_in, Rat.cast_abs]
  rw [hK]
  have hQ' : ((|((Fintype.card V).descFactorial B.k : ℚ)⁻¹ *
          (∑ φ ∈ indEmbs B.typeGraph.toDigraph G,
            flagDensity (B.basis i) G φ * flagDensity (B.basis j) G φ) -
        unlabeledJointDensity (B.basis i) (B.basis j) G| : ℚ) : K) ≤
      ((((B.m - B.k) * (B.m - B.k) : ℕ) : ℚ) / ((Fintype.card V - B.k : ℕ) : ℚ) : K) := by
    exact_mod_cast hQ
  simpa using hQ'

/-- **Sovereign Multi-Type Factored Flag-SOS Certificate:**
certifies a lower bound `gamma` on `∑ H, target H * indDensity H G` over all finite digraphs `G`
whose `M`-vertex induced subdigraphs satisfy `theory`. Set `theory := fun _ => True` for the
unrestricted theory of all finite loopless digraphs. -/
structure FlagSOSCert (K : Type*) [Field K] [LinearOrder K] (M : ℕ) where
  /-- Hereditary theory predicate on `M`-vertex labeled digraphs. -/
  theory : FinDigraph M → Prop
  /-- Target coefficient on each `M`-vertex labeled digraph. -/
  target : FinDigraph M → K
  /-- Certified asymptotic lower bound. -/
  gamma : K
  /-- Finite list of rooted LDLᵀ-factored PSD Flag-SOS blocks. -/
  blocks : List (FlagBlock K M)
  /-- Pointwise certificate inequality over all `M`-vertex digraphs in `theory`. -/
  cert_ge : ∀ H : FinDigraph M, theory H →
    gamma + (blocks.map fun B => B.blockCoeff H).sum ≤ target H

/-- Total explicit `C / n` error constant of a `FlagSOSCert`. -/
def FlagSOSCert.explicitErrorConst {K : Type*} [Field K] [LinearOrder K] {M : ℕ}
    (cert : FlagSOSCert K M) : K :=
  (cert.blocks.map FlagBlock.scaledOverlapConst).sum

/-- **Zero-Error Multi-Type Quadratic Form Soundness:**
for EVERY finite digraph `G`, the summed Flag-SOS block evaluation is nonnegative. -/
theorem flagSOS_quadForm_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : ℕ} (cert : FlagSOSCert K M) {V : Type*} [Fintype V] (G : Digraph V) :
    0 ≤ (cert.blocks.map fun B => B.evalBlock G).sum := by
  induction cert.blocks with
  | nil => simp
  | cons B bs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (flagBlock_eval_nonneg B G) ih

/-- **Certified Finite Linear Density Lower Bound (Sharp `(n - k_t)` Denominator):**
for every finite digraph `G` on `n = |V| ≥ M` vertices satisfying `cert.theory`. -/
theorem flagSOS_linear_lower_bound_sharp {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (cert : FlagSOSCert K M) {V : Type*} [Fintype V]
    (G : Digraph V) (hG : SatisfiesTheory cert.theory G) (hMn : M ≤ Fintype.card V) :
    cert.gamma -
        (cert.blocks.map fun B => B.overlapBound / ((Fintype.card V - B.k : ℕ) : K)).sum ≤
      ∑ H : FinDigraph M, cert.target H * (indDensity H.toDigraph G : K) := by
  have hpart : ∑ H : FinDigraph M, (indDensity H.toDigraph G : K) = 1 := by
    have h1 := sum_indDensity_eq_one G hMn
    exact_mod_cast h1
  have hpoint : cert.gamma +
        ∑ H : FinDigraph M,
          (cert.blocks.map fun B => B.blockCoeff H).sum * (indDensity H.toDigraph G : K) ≤
      ∑ H : FinDigraph M, cert.target H * (indDensity H.toDigraph G : K) := by
    calc cert.gamma +
            ∑ H : FinDigraph M,
              (cert.blocks.map fun B => B.blockCoeff H).sum * (indDensity H.toDigraph G : K)
        = cert.gamma * ∑ H : FinDigraph M, (indDensity H.toDigraph G : K) +
            ∑ H : FinDigraph M,
              (cert.blocks.map fun B => B.blockCoeff H).sum * (indDensity H.toDigraph G : K) := by
            rw [hpart, mul_one]
      _ = ∑ H : FinDigraph M,
            (cert.gamma + (cert.blocks.map fun B => B.blockCoeff H).sum) *
              (indDensity H.toDigraph G : K) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun H _ => by ring
      _ ≤ ∑ H : FinDigraph M, cert.target H * (indDensity H.toDigraph G : K) := by
            refine Finset.sum_le_sum fun H _ => ?_
            by_cases hH : embCount H.toDigraph G = 0
            · simp [indDensity, hH]
            · obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hH)
              have hth : cert.theory H := by
                have hHeq := (isInducedEmb_finDigraph_iff H G f).mp (mem_indEmbs.mp hf)
                rw [hHeq]; exact hG f
              have hd_nn : (0 : K) ≤ (indDensity H.toDigraph G : K) := by
                exact_mod_cast indDensity_nonneg H.toDigraph G
              exact mul_le_mul_of_nonneg_right (cert.cert_ge H hth) hd_nn
  have hlist_swap : ∀ bs : List (FlagBlock K M),
      ∑ H : FinDigraph M,
        (bs.map fun B => B.blockCoeff H).sum * (indDensity H.toDigraph G : K) =
        (bs.map fun B =>
          ∑ H : FinDigraph M, B.blockCoeff H * (indDensity H.toDigraph G : K)).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
  have hlist_lb : ∀ bs : List (FlagBlock K M),
      (bs.map fun B => B.evalBlock G).sum -
          (bs.map fun B => B.overlapBound / ((Fintype.card V - B.k : ℕ) : K)).sum ≤
        (bs.map fun B =>
          ∑ H : FinDigraph M, B.blockCoeff H * (indDensity H.toDigraph G : K)).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hB := (abs_le.mp (flagBlock_eval_sub_expansion_abs_le B G hMn)).2
      linarith
  have heval_nn : 0 ≤ (cert.blocks.map fun B => B.evalBlock G).sum :=
    flagSOS_quadForm_nonneg cert G
  linarith [hpoint, hlist_swap cert.blocks, hlist_lb cert.blocks, heval_nn]

/-- **Certified Finite Linear Density Lower Bound (Closed-Form `C / n` Error):**
for every finite digraph `G` on `n = |V| ≥ M` vertices satisfying `cert.theory`. -/
theorem flagSOS_linear_lower_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (cert : FlagSOSCert K M) {V : Type*} [Fintype V]
    (G : Digraph V) (hG : SatisfiesTheory cert.theory G) (hMn : M ≤ Fintype.card V) :
    cert.gamma - cert.explicitErrorConst / (Fintype.card V : K) ≤
      ∑ H : FinDigraph M, cert.target H * (indDensity H.toDigraph G : K) := by
  have hsharp := flagSOS_linear_lower_bound_sharp cert G hG hMn
  have herr_le : ∀ bs : List (FlagBlock K M),
      (bs.map fun B => B.overlapBound / ((Fintype.card V - B.k : ℕ) : K)).sum ≤
        (bs.map FlagBlock.scaledOverlapConst).sum / (Fintype.card V : K) := by
    intro bs
    induction bs with
    | nil => simp
    | cons B bs ih =>
      simp only [List.map_cons, List.sum_cons, add_div]
      exact add_le_add (B.overlapBound_div_le_scaled hMn) ih
  unfold FlagSOSCert.explicitErrorConst
  linarith [herr_le cert.blocks]

/-- Lift a rational `FlagBlock` to a real `FlagBlock`. -/
def FlagBlock.toReal {M : ℕ} (B : FlagBlock ℚ M) : FlagBlock ℝ M where
  k := B.k
  m := B.m
  r := B.r
  s := B.s
  hk := B.hk
  hM := B.hM
  typeGraph := B.typeGraph
  basis := B.basis
  factor := B.factor.map (Rat.cast : ℚ → ℝ)
  weights := fun j => (B.weights j : ℝ)
  weights_nonneg := fun j => by exact_mod_cast B.weights_nonneg j

lemma FlagBlock.toReal_gramMat {M : ℕ} (B : FlagBlock ℚ M) :
    B.toReal.gramMat = B.gramMat.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  have h : (B.toReal.factorᵀ * Matrix.diagonal B.toReal.weights * B.toReal.factor) i j =
      (((B.factorᵀ * Matrix.diagonal B.weights * B.factor) i j : ℚ) : ℝ) := by
    rw [ldl_entry_eq B.toReal.factor B.toReal.weights i j, ldl_entry_eq B.factor B.weights i j]
    push_cast; rfl
  exact h

open scoped Classical in
lemma FlagBlock.toReal_blockCoeff {M : ℕ} (B : FlagBlock ℚ M) (H : FinDigraph M) :
    B.toReal.blockCoeff H = (B.blockCoeff H : ℝ) := by
  have hcast : ∀ i j : Fin B.r, B.toReal.gramMat i j = (B.gramMat i j : ℝ) := fun i j => by
    have h := congr_fun (congr_fun B.toReal_gramMat i) j
    rwa [Matrix.map_apply] at h
  change (∑ i : Fin B.r, ∑ j : Fin B.r, B.toReal.gramMat i j *
      ∑ J : Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
        if IsJointExt (B.basis i) (B.basis j) J then
          (indDensity J.graph.toDigraph H.toDigraph : ℝ) else 0) =
    ((∑ i : Fin B.r, ∑ j : Fin B.r, B.gramMat i j *
      ∑ J : Flag (B.hk.trans (Nat.le_add_right B.m (B.m - B.k))) B.typeGraph,
        if IsJointExt (B.basis i) (B.basis j) J then
          (indDensity J.graph.toDigraph H.toDigraph : ℚ) else 0 : ℚ) : ℝ)
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.cast_mul, hcast i j, Rat.cast_sum]
  refine congr_arg (fun x => (B.gramMat i j : ℝ) * x) (Finset.sum_congr rfl fun J _ => ?_)
  by_cases hJ : IsJointExt (B.basis i) (B.basis j) J
  · rw [ite_eq_left hJ, ite_eq_left hJ]
  · rw [ite_eq_right hJ, ite_eq_right hJ, Rat.cast_zero]

/-- Lift a rational `FlagSOSCert` to a real `FlagSOSCert`. -/
def FlagSOSCert.toReal {M : ℕ} (cert : FlagSOSCert ℚ M) : FlagSOSCert ℝ M where
  theory := cert.theory
  target := fun H => (cert.target H : ℝ)
  gamma := (cert.gamma : ℝ)
  blocks := cert.blocks.map FlagBlock.toReal
  cert_ge := fun H hH => by
    have hsum : ((cert.blocks.map FlagBlock.toReal).map fun B => B.blockCoeff H).sum =
        (((cert.blocks.map fun B => B.blockCoeff H).sum : ℚ) : ℝ) := by
      induction cert.blocks with
      | nil => simp
      | cons B bs ih =>
        simp only [List.map_cons, List.sum_cons, FlagBlock.toReal_blockCoeff, Rat.cast_add, ih]
    rw [hsum]
    exact_mod_cast cert.cert_ge H hH

open scoped Classical in
/-- Simplification of `FlagBlock.blockCoeff` when `B.m + (B.m - B.k) = M`: the joint sum reduces
to a direct count over permutations `f : Equiv.Perm (Fin M)`. -/
lemma FlagBlock.blockCoeff_eq_perm_sum {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : ℕ} (B : FlagBlock K M) (hEq : B.m + (B.m - B.k) = M)
    (H : FinDigraph M) :
    B.blockCoeff H =
      (M.factorial : K)⁻¹ *
        ∑ i : Fin B.r, ∑ j : Fin B.r,
          B.gramMat i j *
            (((Finset.univ : Finset (Fin M ↪ Fin M)).filter fun f : Fin M ↪ Fin M =>
              IsInducedEmb (B.basis i).graph.toDigraph H.toDigraph
                (fun a => f ⟨(jointIncl₁ (m₂ := B.m) a).val,
                  by have := (jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) a).isLt; omega⟩) ∧
              IsInducedEmb (B.basis j).graph.toDigraph H.toDigraph
                (fun a => f ⟨(jointIncl₂ (k := B.k) (m₁ := B.m) B.hk a).val,
                  by have := (jointIncl₂ (k := B.k) (m₁ := B.m) (m₂ := B.m) B.hk a).isLt; omega⟩)).card : K) := by
  let e : Fin (B.m + (B.m - B.k)) ≃ Fin M := finCongr hEq
  let hkM : B.k ≤ B.m + (B.m - B.k) := B.hk.trans (Nat.le_add_right B.m (B.m - B.k))
  rw [Finset.mul_sum]
  dsimp only [FlagBlock.blockCoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  refine congr_arg (fun x => B.gramMat i j * x) ?_
  have hdesc : (Fintype.card (Fin M)).descFactorial (B.m + (B.m - B.k)) = M.factorial := by
    rw [Fintype.card_fin, hEq, Nat.descFactorial_self]
  have hsum : ∑ J : Flag hkM B.typeGraph,
      (if IsJointExt (B.basis i) (B.basis j) J then
        (indDensity J.graph.toDigraph H.toDigraph : K) else 0) =
      (M.factorial : K)⁻¹ *
        ((∑ J : Flag hkM B.typeGraph,
          if IsJointExt (B.basis i) (B.basis j) J then
            embCount J.graph.toDigraph H.toDigraph else 0 : ℕ) : K) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hJ : IsJointExt (B.basis i) (B.basis j) J
    · rw [ite_eq_left hJ, ite_eq_left hJ]; unfold indDensity; rw [hdesc]; push_cast; ring
    · rw [ite_eq_right hJ, ite_eq_right hJ, Nat.cast_zero, mul_zero]
  rw [hsum]
  refine congr_arg (fun x : ℕ => (M.factorial : K)⁻¹ * (x : K)) ?_
  let S_lhs := (Finset.univ.filter fun J : Flag hkM B.typeGraph =>
    IsJointExt (B.basis i) (B.basis j) J).biUnion fun J => indEmbs J.graph.toDigraph H.toDigraph
  let S_rhs := (Finset.univ : Finset (Fin M ↪ Fin M)).filter fun f : Fin M ↪ Fin M =>
    IsInducedEmb (B.basis i).graph.toDigraph H.toDigraph
      (fun a => f ⟨(jointIncl₁ (m₂ := B.m) a).val,
        by have := (jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) a).isLt; omega⟩) ∧
    IsInducedEmb (B.basis j).graph.toDigraph H.toDigraph
      (fun a => f ⟨(jointIncl₂ (k := B.k) (m₁ := B.m) B.hk a).val,
        by have := (jointIncl₂ (k := B.k) (m₁ := B.m) (m₂ := B.m) B.hk a).isLt; omega⟩)
  have hcard_lhs : S_lhs.card = ∑ J : Flag hkM B.typeGraph,
      if IsJointExt (B.basis i) (B.basis j) J then embCount J.graph.toDigraph H.toDigraph else 0 := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_filter]; rfl
    · intro J₁ _ J₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      have h1 := (isInducedEmb_finDigraph_iff J₁.graph H.toDigraph g).mp (mem_indEmbs.mp hg₁)
      have h2 := (isInducedEmb_finDigraph_iff J₂.graph H.toDigraph g).mp (mem_indEmbs.mp hg₂)
      exact hne (flag_eq_of_graph_eq (h1.trans h2.symm))
  rw [← hcard_lhs]
  change S_lhs.card = S_rhs.card
  refine Finset.card_bij (fun g _ => e.symm.toEmbedding.trans g) ?_ ?_ ?_
  · intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨J, hJmem, hgJ⟩
    rcases (Finset.mem_filter.mp hJmem).2 with ⟨hJ1, hJ2⟩
    have hG := mem_indEmbs.mp hgJ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro a b hab
      have h1 := congr_arg Fin.val (g.injective hab)
      have h2 := congr_arg Fin.val (e.symm.injective (Fin.ext h1 : e.symm _ = e.symm _))
      exact Fin.ext (by simp only [jointIncl₁, Fin.castLEEmb_apply, Fin.val_castLE] at h2; exact h2)
    · intro a b
      change (B.basis i).graph.adj a b = true ↔
        H.toDigraph.adj (g (e.symm ⟨(jointIncl₁ (m₂ := B.m) a).val, by omega⟩))
          (g (e.symm ⟨(jointIncl₁ (m₂ := B.m) b).val, by omega⟩))
      rw [← hJ1 a b]
      change J.graph.toDigraph.adj (jointIncl₁ a) (jointIncl₁ b) ↔ _
      rw [hG.2]
      have ha : e.symm ⟨(jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) a).val,
          by have := (jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) a).isLt; omega⟩ =
          jointIncl₁ a := Fin.ext rfl
      have hb : e.symm ⟨(jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) b).val,
          by have := (jointIncl₁ (k := B.k) (m₁ := B.m) (m₂ := B.m) b).isLt; omega⟩ =
          jointIncl₁ b := Fin.ext rfl
      rw [ha, hb]
    · intro a b hab
      have h1 := g.injective hab
      have h2 := e.symm.injective h1
      have hval : (jointIncl₂ (m₁ := B.m) B.hk a).val = (jointIncl₂ (m₁ := B.m) B.hk b).val := by
        simpa only [Fin.ext_iff] using h2
      exact (jointIncl₂ (m₁ := B.m) B.hk).injective (Fin.ext hval)
    · intro a b
      change (B.basis j).graph.adj a b = true ↔
        H.toDigraph.adj (g (e.symm ⟨(jointIncl₂ (m₁ := B.m) B.hk a).val, by omega⟩))
          (g (e.symm ⟨(jointIncl₂ (m₁ := B.m) B.hk b).val, by omega⟩))
      rw [← hJ2 a b]
      change J.graph.toDigraph.adj (jointIncl₂ B.hk a) (jointIncl₂ B.hk b) ↔ _
      rw [hG.2]
      have ha : e.symm ⟨(jointIncl₂ (m₁ := B.m) B.hk a).val, by omega⟩ = jointIncl₂ B.hk a :=
        Fin.ext rfl
      have hb : e.symm ⟨(jointIncl₂ (m₁ := B.m) B.hk b).val, by omega⟩ = jointIncl₂ B.hk b :=
        Fin.ext rfl
      rw [ha, hb]
  · intro g₁ _ g₂ _ heq
    apply Function.Embedding.ext; intro x
    have := congr_fun (congr_arg DFunLike.coe heq) (e x)
    simpa using this
  · intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hf1, hf2⟩
    let g : Fin (B.m + (B.m - B.k)) ↪ Fin M := e.toEmbedding.trans f
    let J : Flag hkM B.typeGraph :=
      { graph := toFinDigraph (pullbackDigraph H.toDigraph g)
        extends_type := fun a b => by
          apply Bool.eq_iff_iff.mpr
          rw [toFinDigraph_adj]
          have h1 := (hf1.2 (a.castLE B.hk) (b.castLE B.hk)).symm
          change H.toDigraph.adj _ _ ↔ (B.basis i).graph.adj (a.castLE B.hk) (b.castLE B.hk) = true at h1
          rw [(B.basis i).extends_type a b] at h1
          exact h1 }
    refine ⟨g, Finset.mem_biUnion.mpr ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro a b
      apply Bool.eq_iff_iff.mpr
      rw [show J.graph.adj (jointIncl₁ a) (jointIncl₁ b) = true ↔
        H.toDigraph.adj (g (jointIncl₁ a)) (g (jointIncl₁ b)) from toFinDigraph_adj _ _ _]
      exact (hf1.2 a b).symm
    · intro a b
      apply Bool.eq_iff_iff.mpr
      rw [show J.graph.adj (jointIncl₂ B.hk a) (jointIncl₂ B.hk b) = true ↔
        H.toDigraph.adj (g (jointIncl₂ B.hk a)) (g (jointIncl₂ B.hk b)) from toFinDigraph_adj _ _ _]
      exact (hf2.2 a b).symm
    · exact mem_indEmbs.mpr ((isInducedEmb_finDigraph_iff J.graph H.toDigraph g).mpr rfl)
    · ext x; simp [g]

/-! ### Weak Duality Bridge to `DATG.Core.DPCG` -/

/-- Every `FinDigraph M` type is nonempty (witnessed by the edgeless digraph). -/
instance (M : ℕ) : Nonempty (FinDigraph M) :=
  ⟨{ adj := fun _ _ => false, loopless := fun _ => rfl }⟩

/-- The `M`-vertex induced-density vector of any finite digraph `G` on `|V| ≥ M` vertices,
packaged directly as a `DATG.Core.DPCG.Simplex (FinDigraph M)`. -/
noncomputable def densitySimplex {M : ℕ} {V : Type*} [Fintype V] (G : Digraph V)
    (hMn : M ≤ Fintype.card V) : DATG.Core.DPCG.Simplex (FinDigraph M) where
  toFun H := indDensityR H.toDigraph G
  nonneg H := indDensityR_nonneg H.toDigraph G
  sum_eq_one := sum_indDensityR_eq_one G hMn

/-- **DPCG Row Lower Bound from Flag-SOS:** a `FlagSOSCert ℝ M` certifying row `r` of a `DPCG`
payoff matrix gives a universal finite lower bound on `(payoff · densitySimplex G)_r`. -/
theorem dpcg_flagSOS_row_lower_bound {R : Type*} [Fintype R] {M : ℕ}
    (payoff : R → FinDigraph M → ℝ) (r : R) (cert : FlagSOSCert ℝ M)
    (htarget : cert.target = payoff r) {V : Type*} [Fintype V] (G : Digraph V)
    (hG : SatisfiesTheory cert.theory G) (hMn : M ≤ Fintype.card V) :
    cert.gamma - cert.explicitErrorConst / (Fintype.card V : ℝ) ≤
      DATG.Core.DPCG.matVec payoff (densitySimplex G hMn) r := by
  have h := flagSOS_linear_lower_bound cert G hG hMn
  rw [htarget] at h
  simpa [DATG.Core.DPCG.matVec, densitySimplex, indDensityR] using h

/-- **DPCG Weak Duality Bridge from Flag-SOS:** if `cert` certifies the dual-weighted column
combination `H ↦ (payoffᵀ y)_H` for `y ∈ Δ(R)`, then every finite digraph `G` on `|V| ≥ M`
vertices satisfying `cert.theory` obeys both the expected-payoff lower bound and the dual
column-maximum upper bound `cert.gamma - C / |V| ≤ colMax payoff y`. -/
theorem dpcg_flagSOS_weak_duality {R : Type*} [Fintype R] [Nonempty R] {M : ℕ}
    (payoff : R → FinDigraph M → ℝ) (y : DATG.Core.DPCG.Simplex R)
    (cert : FlagSOSCert ℝ M) (htarget : cert.target = DATG.Core.DPCG.matTVec payoff y)
    {V : Type*} [Fintype V] (G : Digraph V) (hG : SatisfiesTheory cert.theory G)
    (hMn : M ≤ Fintype.card V) :
    cert.gamma - cert.explicitErrorConst / (Fintype.card V : ℝ) ≤
        ∑ r : R, y r * DATG.Core.DPCG.matVec payoff (densitySimplex G hMn) r ∧
      cert.gamma - cert.explicitErrorConst / (Fintype.card V : ℝ) ≤
        DATG.Core.DPCG.colMax payoff y := by
  have h := flagSOS_linear_lower_bound cert G hG hMn
  rw [htarget] at h
  have hswap := DATG.Core.DPCG.bilinear_swap payoff (densitySimplex G hMn) y
  have h1 : cert.gamma - cert.explicitErrorConst / (Fintype.card V : ℝ) ≤
      ∑ r : R, y r * DATG.Core.DPCG.matVec payoff (densitySimplex G hMn) r := by
    rw [hswap]
    simpa [densitySimplex, indDensityR] using h
  have h2 : ∑ r : R, y r * DATG.Core.DPCG.matVec payoff (densitySimplex G hMn) r ≤
      DATG.Core.DPCG.colMax payoff y := by
    rw [hswap]
    calc ∑ H : FinDigraph M,
            DATG.Core.DPCG.matTVec payoff y H * densitySimplex G hMn H
        ≤ ∑ H : FinDigraph M, DATG.Core.DPCG.colMax payoff y * densitySimplex G hMn H :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_right
            (DATG.Core.DPCG.le_colMax payoff y H) ((densitySimplex G hMn).nonneg H)
      _ = DATG.Core.DPCG.colMax payoff y := by
          rw [← Finset.mul_sum, (densitySimplex G hMn).sum_eq_one, mul_one]
  exact ⟨h1, h1.trans h2⟩

end FlagSOSVerifier

/-! ## Section 5: Canonical General Benchmark Applications -/

section CanonicalBenchmarks

open scoped Classical

/-- Symmetric loopless digraph (i.e., a simple undirected graph). -/
def IsSimpleUndirected {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, G.adj u v ↔ G.adj v u

/-- Triangle-free digraph (no triple `u, v, w` with `u → v`, `v → w`, and `u → w`). -/
def IsTriangleFree {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v w : V, ¬ (G.adj u v ∧ G.adj v w ∧ G.adj u w)

/-- Tournament digraph: between any two distinct vertices there is exactly one directed arc. -/
def IsTournament {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v → (G.adj u v ↔ ¬ G.adj v u)

/-- Out-degree `d⁺(v)` of a vertex in a finite digraph. -/
noncomputable def degOut {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : V => G.adj v u).card

/-- In-degree `d⁻(v)` of a vertex in a finite digraph. -/
noncomputable def degIn {V : Type*} [Fintype V] (G : Digraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : V => G.adj u v).card

/-- Undirected edge count `(∑ v, d⁺(v)) / 2`. -/
noncomputable def edgeCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  (∑ v : V, degOut G v) / 2

/-- Unique 1-vertex loopless digraph. -/
def singleFin : FinDigraph 1 where
  adj _ _ := false
  loopless _ := rfl

/-- Symmetric edge `K₂` on `Fin 2`. -/
def edgeFin : FinDigraph 2 where
  adj i j := decide (i ≠ j)
  loopless i := by simp

/-- Empty 2-vertex graph `E₂` on `Fin 2`. -/
def nonEdgeFin : FinDigraph 2 where
  adj _ _ := false
  loopless _ := rfl

/-- Complete symmetric graph `K₃` on `Fin 3`. -/
def triFin : FinDigraph 3 where
  adj i j := decide (i ≠ j)
  loopless i := by simp

/-- Empty 3-vertex graph `E₃` on `Fin 3`. -/
def antiTriFin : FinDigraph 3 where
  adj _ _ := false
  loopless _ := rfl

/-- Directed 3-cycle `0 → 1 → 2 → 0` on `Fin 3`. -/
def cyc3Fin : FinDigraph 3 where
  adj i j := decide ((i.val + 1) % 3 = j.val)
  loopless i := by fin_cases i <;> decide

/-- Transitive tournament triple `0 → 1, 1 → 2, 0 → 2` on `Fin 3`. -/
def trans3Fin : FinDigraph 3 where
  adj i j := decide (i.val < j.val)
  loopless i := by simp

/-- Unordered triangle count in a finite digraph. -/
noncomputable def triUnordCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard 3).filter fun s =>
    ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v).card

/-- Unordered independent-triple count in a finite digraph. -/
noncomputable def antiTriUnordCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard 3).filter fun s =>
    ∀ u ∈ s, ∀ v ∈ s, ¬ G.adj u v).card

/-- Unordered directed 3-cycle count in a finite tournament. -/
noncomputable def c3UnordCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard 3).filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj c a).card

/-- Unordered transitive-triple count in a finite tournament. -/
noncomputable def transUnordCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ := by
  classical
  exact ((Finset.univ.powersetCard 3).filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj a c).card

/-! ### Benchmark 1: Goodman's Exact Identity & Goodman's Theorem (1959) via `FlagSOSCert` -/

lemma degOut_le_card_sub_one {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    degOut G v ≤ Fintype.card V - 1 := by
  classical
  unfold degOut
  have hsub : (Finset.univ.filter fun u : V => G.adj v u) ⊆ Finset.univ.erase v := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
    rintro rfl
    exact G.loopless u (Finset.mem_filter.mp hu).2
  calc (Finset.univ.filter fun u : V => G.adj v u).card
      ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

lemma card_nonOutN {V : Type*} [Fintype V] (G : Digraph V) (v : V) :
    ((Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.adj v u).card) =
      Fintype.card V - 1 - degOut G v := by
  classical
  let A := Finset.univ.filter fun u : V => G.adj v u
  let B := Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.adj v u
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro u _ h1 h2; exact h2.2 h1
  have hunion : A ∪ B = Finset.univ.erase v := by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · rintro rfl; exact G.loopless u h
      · exact hne
    · intro hne
      by_cases h : G.adj v u
      · exact Or.inl h
      · exact Or.inr ⟨hne, h⟩
  have hcard : A.card + B.card = Fintype.card V - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  change B.card = Fintype.card V - 1 - A.card
  omega

/-- Helper: exact count of valid `(v, u, w)` triples with `v → u` and `v ↛ w` lying inside a
3-element subset `{a, b, c}` of a simple undirected graph equals `2` for every non-monochromatic
triple. -/
private lemma card_mixed_in_triple {V : Type*} [Fintype V]
    (G : Digraph V) (hG : IsSimpleUndirected G) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hmix1 : ¬ (∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V), u ≠ v → G.adj u v))
    (hmix2 : ¬ (∀ u ∈ ({a, b, c} : Finset V), ∀ v ∈ ({a, b, c} : Finset V), ¬ G.adj u v)) :
    ((({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V)).filter
      fun p => p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ G.adj p.1 p.2.1 ∧ ¬ G.adj p.1 p.2.2).card = 2 := by
  have hba : G.adj b a ↔ G.adj a b := hG b a
  have hcb : G.adj c b ↔ G.adj b c := hG c b
  have hca : G.adj c a ↔ G.adj a c := hG c a
  have hna := G.loopless a
  have hnb := G.loopless b
  have hnc := G.loopless c
  have hcases :
      ((G.adj a b ∧ ¬ G.adj a c ∧ ¬ G.adj b c) ∨
       (¬ G.adj a b ∧ G.adj a c ∧ ¬ G.adj b c) ∨
       (¬ G.adj a b ∧ ¬ G.adj a c ∧ G.adj b c) ∨
       (G.adj a b ∧ G.adj a c ∧ ¬ G.adj b c) ∨
       (G.adj a b ∧ ¬ G.adj a c ∧ G.adj b c) ∨
       (¬ G.adj a b ∧ G.adj a c ∧ G.adj b c)) := by
    by_cases e1 : G.adj a b <;> by_cases e2 : G.adj a c <;> by_cases e3 : G.adj b c
    · exfalso; apply hmix1; intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact (huv rfl).elim | exact e1 | exact e2 | exact e3 |
          exact hba.mpr e1 | exact hca.mpr e2 | exact hcb.mpr e3
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩))))
    · exact Or.inl ⟨e1, e2, e3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, e2, e3⟩))))
    · exact Or.inr (Or.inl ⟨e1, e2, e3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e1, e2, e3⟩))
    · exfalso; apply hmix2; intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact hna | exact hnb | exact hnc | exact e1 | exact e2 | exact e3 |
          exact fun h => e1 (hba.mp h) | exact fun h => e2 (hca.mp h) | exact fun h => e3 (hcb.mp h)
  have hshow : ∀ x y : V × V × V, x ≠ y →
      ((({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V)).filter
        fun p => p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ G.adj p.1 p.2.1 ∧ ¬ G.adj p.1 p.2.2) = {x, y} →
      ((({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V)).filter
        fun p => p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ G.adj p.1 p.2.1 ∧ ¬ G.adj p.1 p.2.2).card = 2 :=
    fun x y hxy heq => by rw [heq, Finset.card_pair hxy]
  rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ |
    ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · refine hshow (a, b, c) (b, a, c) (by simp [hab]) ?_
    ext ⟨v, u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        tauto
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, hab.symm, hac.symm, e1, e2⟩
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩, hab, hbc.symm, hba.mpr e1, e3⟩
  · refine hshow (a, c, b) (c, a, b) (by simp [hac]) ?_
    ext ⟨v, u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        tauto
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, hac.symm, hab.symm, e2, e1⟩
      · exact ⟨⟨Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩, hac, hbc, hca.mpr e2, fun h => e3 (hcb.mp h)⟩
  · refine hshow (b, c, a) (c, b, a) (by simp [hbc]) ?_
    ext ⟨v, u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        tauto
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩, hbc.symm, hab, e3, fun h => e1 (hba.mp h)⟩
      · exact ⟨⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩, hbc, hac, hcb.mpr e3, fun h => e2 (hca.mp h)⟩
  · refine hshow (b, a, c) (c, a, b) (by simp [hbc]) ?_
    ext ⟨v, u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        tauto
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr rfl)⟩, hab, hbc.symm, hba.mpr e1, e3⟩
      · exact ⟨⟨Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩, hac, hbc, hca.mpr e2, fun h => e3 (hcb.mp h)⟩
  · refine hshow (a, b, c) (c, b, a) (by simp [hac]) ?_
    ext ⟨v, u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        tauto
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, hab.symm, hac.symm, e1, e2⟩
      · exact ⟨⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), Or.inl rfl⟩, hbc, hac, hcb.mpr e3, fun h => e2 (hca.mp h)⟩
  · refine hshow (a, c, b) (b, c, a) (by simp [hab]) ?_
    ext ⟨v, u, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
      rcases hv with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        tauto
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact ⟨⟨Or.inl rfl, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩, hac.symm, hab.symm, e2, e1⟩
      · exact ⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩, hbc.symm, hab, e3, fun h => e1 (hba.mp h)⟩

/-- **Exact Finite Goodman Identity (1959):** for every simple undirected graph `G` on
`n = |V|` vertices,
`2 * (triUnordCount G + antiTriUnordCount G) + ∑ v, d(v) * (n - 1 - d(v)) = 2 * C(n, 3)`. -/
theorem goodman_exact_identity {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) :
    2 * (triUnordCount G + antiTriUnordCount G) +
      ∑ v : V, degOut G v * (Fintype.card V - 1 - degOut G v) =
      2 * (Fintype.card V).choose 3 := by
  classical
  let triples := (Finset.univ : Finset V).powersetCard 3
  let T := triples.filter fun s => ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v
  let A := triples.filter fun s => ∀ u ∈ s, ∀ v ∈ s, ¬ G.adj u v
  let M := triples.filter fun s =>
    ¬ (∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v) ∧ ¬ (∀ u ∈ s, ∀ v ∈ s, ¬ G.adj u v)
  have hpart : T.card + A.card + M.card = (Fintype.card V).choose 3 := by
    have hTA : Disjoint T A := by
      rw [Finset.disjoint_filter]
      intro s hs hT hA
      have hcard : s.card = 3 := (Finset.mem_powersetCard.mp hs).2
      obtain ⟨a, b, c, hab, _, _, rfl⟩ := Finset.card_eq_three.mp hcard
      exact hA a (by simp) b (by simp) (hT a (by simp) b (by simp) hab)
    have hM : Disjoint (T ∪ A) M := by
      rw [Finset.disjoint_left]
      intro s hs hMs
      rcases (Finset.mem_filter.mp hMs).2 with ⟨hnT, hnA⟩
      rcases Finset.mem_union.mp hs with hTs | hAs
      · exact hnT (Finset.mem_filter.mp hTs).2
      · exact hnA (Finset.mem_filter.mp hAs).2
    have hunion : (T ∪ A) ∪ M = triples := by
      ext s
      simp only [T, A, M, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v
        · exact Or.inl (Or.inl ⟨h, h1⟩)
        · by_cases h2 : ∀ u ∈ s, ∀ v ∈ s, ¬ G.adj u v
          · exact Or.inl (Or.inr ⟨h, h2⟩)
          · exact Or.inr ⟨h, h1, h2⟩
    have hc : triples.card = (Fintype.card V).choose 3 := by
      simp [triples, Finset.card_powersetCard]
    rw [← hc, ← hunion, Finset.card_union_of_disjoint hM, Finset.card_union_of_disjoint hTA]
  let S : Finset (V × V × V) := Finset.univ.filter fun p =>
    p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ G.adj p.1 p.2.1 ∧ ¬ G.adj p.1 p.2.2
  have hS_deg : S.card = ∑ v : V, degOut G v * (Fintype.card V - 1 - degOut G v) := by
    have hbi : S = Finset.univ.biUnion fun v : V =>
        ((Finset.univ.filter fun u : V => G.adj v u) ×ˢ
         (Finset.univ.filter fun w : V => w ≠ v ∧ ¬ G.adj v w)).image (fun p => (v, p)) := by
      ext ⟨v, u, w⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hu, hw, hadj, hnadj⟩
        exact ⟨v, (u, w), ⟨hadj, hw, hnadj⟩, rfl, rfl⟩
      · rintro ⟨v', ⟨u', w'⟩, ⟨ha', hw', hn'⟩, rfl, hp⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨fun he => G.loopless v' (he ▸ ha'), hw', ha', hn'⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2),
        Finset.card_product, card_nonOutN]
      rfl
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm
  have hS_mix : S.card = 2 * M.card := by
    have hfib : S.card = ∑ s ∈ M, (S.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = s).card := by
      have hf := Finset.sum_card_fiberwise_eq_card_filter S M
        (fun p => ({p.1, p.2.1, p.2.2} : Finset V))
      rw [hf]
      congr 1; ext p
      have hmem : p ∈ S ↔ p ∈ S ∧ ({p.1, p.2.1, p.2.2} : Finset V) ∈ M := by
        refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
        rcases (Finset.mem_filter.mp h).2 with ⟨h1, h2, h3, h4⟩
        have h12 : p.2.1 ≠ p.2.2 := fun he => h4 (he ▸ h3)
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        · intro hall; exact h4 (hall p.1 (by simp) p.2.2 (by simp) (Ne.symm h2))
        · intro hnone; exact hnone p.1 (by simp) p.2.1 (by simp) h3
      simpa only [Finset.mem_filter] using hmem
    rw [hfib]
    have hterm : ∀ s ∈ M,
        (S.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = s).card = 2 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsp, hm1, hm2⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
        Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hsp).2
      have hfilt : (S.filter fun p => ({p.1, p.2.1, p.2.2} : Finset V) = {a, b, c}) =
          ((({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V) ×ˢ ({a, b, c} : Finset V)).filter
            fun p => p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ G.adj p.1 p.2.1 ∧ ¬ G.adj p.1 p.2.2) := by
        ext ⟨v, u, w⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
        constructor
        · rintro ⟨⟨h1, h2, h3, h4⟩, hset⟩
          refine ⟨⟨?_, ?_, ?_⟩, h1, h2, h3, h4⟩ <;> (rw [← hset]; simp)
        · rintro ⟨⟨hv, hu, hw⟩, h1, h2, h3, h4⟩
          refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
          have h12 : u ≠ w := by rintro rfl; exact h4 h3
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · have hc1 : ({v, u, w} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [Ne.symm h1, Ne.symm h2]),
                Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
            have hc2 : ({a, b, c} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
                Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
            rw [hc1, hc2]
      rw [hfilt]
      exact card_mixed_in_triple G hG hab hbc hac hm1 hm2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  change 2 * (T.card + A.card) + ∑ v : V, degOut G v * (Fintype.card V - 1 - degOut G v) =
    2 * (Fintype.card V).choose 3
  omega

/-- Rooted edge flag over `singleFin`. -/
def edgeFlag : Flag (by decide : 1 ≤ 2) singleFin where
  graph := edgeFin
  extends_type i j := by fin_cases i; fin_cases j; rfl

/-- Rooted non-edge flag over `singleFin`. -/
def nonEdgeFlag : Flag (by decide : 1 ≤ 2) singleFin where
  graph := nonEdgeFin
  extends_type i j := by fin_cases i; fin_cases j; rfl

/-- The 1-type, 2-flag, rank-1 LDLᵀ `FlagBlock ℚ 3` certifying Goodman's theorem:
`(3 / 4) * 𝔼_v [(p(edge | v) - p(nonedge | v))^2]`. -/
def goodmanBlock : FlagBlock ℚ 3 where
  k := 1
  m := 2
  r := 2
  s := 1
  hk := by decide
  hM := by decide
  typeGraph := singleFin
  basis := ![edgeFlag, nonEdgeFlag]
  factor := ![![1, -1]]
  weights := ![3 / 4]
  weights_nonneg j := by fin_cases j; norm_num

private lemma goodmanBlock_gramMat (i j : Fin 2) :
    goodmanBlock.gramMat i j = if i = j then (3 / 4 : ℚ) else -(3 / 4 : ℚ) := by
  have h : (goodmanBlock.factorᵀ * Matrix.diagonal goodmanBlock.weights * goodmanBlock.factor) i j =
      ∑ k : Fin 1, (goodmanBlock.weights k) * goodmanBlock.factor k i * goodmanBlock.factor k j :=
    ldl_entry_eq (M := goodmanBlock.factor) (w := goodmanBlock.weights) i j
  rw [show goodmanBlock.gramMat i j = _ from h, Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> simp [goodmanBlock]

private lemma goodmanBlock_blockCoeff_eq (H : FinDigraph 3) (hH : IsSimpleUndirected H.toDigraph) :
    goodmanBlock.blockCoeff H =
      (1 / 4 : ℚ) *
        ((if H.adj 0 1 then (1 : ℚ) else -1) * (if H.adj 0 2 then (1 : ℚ) else -1) +
         (if H.adj 0 1 then (1 : ℚ) else -1) * (if H.adj 1 2 then (1 : ℚ) else -1) +
         (if H.adj 0 2 then (1 : ℚ) else -1) * (if H.adj 1 2 then (1 : ℚ) else -1)) := by
  rw [goodmanBlock.blockCoeff_eq_perm_sum (by decide : 2 + (2 - 1) = 3) H]
  let sgn : Fin 3 → Fin 3 → ℚ := fun a b => if H.adj a b then 1 else -1
  have hsym : ∀ a b : Fin 3, H.adj b a = H.adj a b := fun a b => Bool.eq_iff_iff.mpr (hH b a)
  have hsgn_sym : ∀ a b : Fin 3, sgn b a = sgn a b := fun a b => by simp [sgn, hsym b a]
  have hcond : ∀ (i : Fin 2) (f : Fin 3 ↪ Fin 3) (c : Fin 3) (hc : c ≠ f 0),
      IsInducedEmb (goodmanBlock.basis i).graph.toDigraph H.toDigraph
        (fun x : Fin 2 => if x = 0 then f 0 else c) ↔
        (if i = 0 then H.adj (f 0) c = true else H.adj (f 0) c = false) := by
    intro i f c hc
    fin_cases i
    · change IsInducedEmb edgeFin.toDigraph H.toDigraph _ ↔ H.adj (f 0) c = true
      constructor
      · intro he; exact (he.2 0 1).mp (by simp [edgeFin, FinDigraph.toDigraph])
      · intro ha
        have ha' : H.adj c (f 0) = true := (hsym (f 0) c).trans ha
        refine ⟨?_, ?_⟩
        · intro x y hxy; fin_cases x <;> fin_cases y <;> first | rfl | exact (hc (by simpa using hxy.symm)).elim | exact (hc (by simpa using hxy)).elim
        · intro x y; fin_cases x <;> fin_cases y <;>
            simp [edgeFin, FinDigraph.toDigraph, H.loopless, ha, ha']
    · change IsInducedEmb nonEdgeFin.toDigraph H.toDigraph _ ↔ H.adj (f 0) c = false
      constructor
      · intro he
        have : ¬ H.adj (f 0) c = true := fun h => by
          have := (he.2 0 1).mpr h; simp [nonEdgeFin, FinDigraph.toDigraph] at this
        exact Bool.eq_false_iff.mpr this
      · intro ha
        have ha' : H.adj c (f 0) = false := (hsym (f 0) c).trans ha
        refine ⟨?_, ?_⟩
        · intro x y hxy; fin_cases x <;> fin_cases y <;> first | rfl | exact (hc (by simpa using hxy.symm)).elim | exact (hc (by simpa using hxy)).elim
        · intro x y; fin_cases x <;> fin_cases y <;>
            simp [nonEdgeFin, FinDigraph.toDigraph, H.loopless, ha, ha']
  -- Swap sum over `(i, j)` with sum over all 6 permutations `f : Fin 3 ↪ Fin 3`.
  have hswap : ∑ i : Fin 2, ∑ j : Fin 2,
      goodmanBlock.gramMat i j *
        (((Finset.univ : Finset (Fin 3 ↪ Fin 3)).filter fun f : Fin 3 ↪ Fin 3 =>
          IsInducedEmb (goodmanBlock.basis i).graph.toDigraph H.toDigraph
            (fun a : Fin 2 => f ⟨(jointIncl₁ (k := 1) (m₁ := 2) (m₂ := 2) a).val,
              by have := (jointIncl₁ (k := 1) (m₁ := 2) (m₂ := 2) a).isLt; omega⟩) ∧
          IsInducedEmb (goodmanBlock.basis j).graph.toDigraph H.toDigraph
            (fun a : Fin 2 => f ⟨(jointIncl₂ (k := 1) (m₁ := 2) (m₂ := 2) (by decide) a).val,
              by have := (jointIncl₂ (k := 1) (m₁ := 2) (m₂ := 2) (by decide) a).isLt; omega⟩)).card : ℚ) =
      (3 / 4 : ℚ) * ∑ f : Fin 3 ↪ Fin 3, sgn (f 0) (f 1) * sgn (f 0) (f 2) := by
    have hcard_sum : ∀ i j : Fin 2,
        (((Finset.univ : Finset (Fin 3 ↪ Fin 3)).filter fun f : Fin 3 ↪ Fin 3 =>
          IsInducedEmb (goodmanBlock.basis i).graph.toDigraph H.toDigraph
            (fun a : Fin 2 => f ⟨(jointIncl₁ (k := 1) (m₁ := 2) (m₂ := 2) a).val,
              by have := (jointIncl₁ (k := 1) (m₁ := 2) (m₂ := 2) a).isLt; omega⟩) ∧
          IsInducedEmb (goodmanBlock.basis j).graph.toDigraph H.toDigraph
            (fun a : Fin 2 => f ⟨(jointIncl₂ (k := 1) (m₁ := 2) (m₂ := 2) (by decide) a).val,
              by have := (jointIncl₂ (k := 1) (m₁ := 2) (m₂ := 2) (by decide) a).isLt; omega⟩)).card : ℚ) =
        ∑ f : Fin 3 ↪ Fin 3,
          if (if i = 0 then H.adj (f 0) (f 1) = true else H.adj (f 0) (f 1) = false) ∧
             (if j = 0 then H.adj (f 0) (f 2) = true else H.adj (f 0) (f 2) = false)
          then (1 : ℚ) else 0 := by
      intro i j
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast; congr 1; ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1' : (fun a : Fin 2 =>
          f ⟨(jointIncl₁ (k := 1) (m₁ := 2) (m₂ := 2) a).val,
            by have := (jointIncl₁ (k := 1) (m₁ := 2) (m₂ := 2) a).isLt; omega⟩) =
          (fun a : Fin 2 => if a = 0 then f 0 else f 1) :=
        funext fun a => by fin_cases a <;> rfl
      have h2' : (fun a : Fin 2 =>
          f ⟨(jointIncl₂ (k := 1) (m₁ := 2) (m₂ := 2) (by decide) a).val,
            by have := (jointIncl₂ (k := 1) (m₁ := 2) (m₂ := 2) (by decide) a).isLt; omega⟩) =
          (fun a : Fin 2 => if a = 0 then f 0 else f 2) :=
        funext fun a => by fin_cases a <;> rfl
      rw [h1', h2', hcond i f (f 1) (f.injective.ne (by decide)),
        hcond j f (f 2) (f.injective.ne (by decide))]
    simp_rw [hcard_sum, Finset.mul_sum]
    have hswap1 : ∑ i : Fin 2, ∑ j : Fin 2, ∑ f : Fin 3 ↪ Fin 3,
        goodmanBlock.gramMat i j *
          (if (if i = 0 then H.adj (f 0) (f 1) = true else H.adj (f 0) (f 1) = false) ∧
              (if j = 0 then H.adj (f 0) (f 2) = true else H.adj (f 0) (f 2) = false)
           then (1 : ℚ) else 0) =
        ∑ f : Fin 3 ↪ Fin 3, ∑ i : Fin 2, ∑ j : Fin 2,
          goodmanBlock.gramMat i j *
            (if (if i = 0 then H.adj (f 0) (f 1) = true else H.adj (f 0) (f 1) = false) ∧
                (if j = 0 then H.adj (f 0) (f 2) = true else H.adj (f 0) (f 2) = false)
             then (1 : ℚ) else 0) := by
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      exact Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [Fin.sum_univ_two, goodmanBlock_gramMat, sgn]
    cases h1 : H.adj (f 0) (f 1) <;> cases h2 : H.adj (f 0) (f 2) <;> norm_num
  -- Rewrite the sum over `Fin 3 ↪ Fin 3` explicitly as the 6 permutations of `Fin 3`.
  let mkP : Fin 3 → Fin 3 → Fin 3 → (Fin 3 ↪ Fin 3) := fun a b c =>
    if h : a ≠ b ∧ b ≠ c ∧ a ≠ c then
      ⟨![a, b, c], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    else Function.Embedding.refl _
  let P6 : Finset (Fin 3 ↪ Fin 3) :=
    {mkP 0 1 2, mkP 0 2 1, mkP 1 0 2, mkP 1 2 0, mkP 2 0 1, mkP 2 1 0}
  have hP6 : Finset.univ = P6 := by
    ext f
    simp only [Finset.mem_univ, true_iff, P6, Finset.mem_insert, Finset.mem_singleton]
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have hcases : (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2) ∨ (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 1) ∨
        (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 2) ∨ (f 0 = 1 ∧ f 1 = 2 ∧ f 2 = 0) ∨
        (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 1) ∨ (f 0 = 2 ∧ f 1 = 1 ∧ f 2 = 0) := by
      generalize f 0 = a at h01 h02 ⊢
      generalize f 1 = b at h01 h12 ⊢
      generalize f 2 = c at h02 h12 ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first
          | exact (h01 rfl).elim
          | exact (h12 rfl).elim
          | exact (h02 rfl).elim
          | (left; exact ⟨rfl, rfl, rfl⟩)
          | (right; left; exact ⟨rfl, rfl, rfl⟩)
          | (right; right; left; exact ⟨rfl, rfl, rfl⟩)
          | (right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
          | (right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩)
          | (right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩)
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left; apply Function.Embedding.ext; intro i; fin_cases i <;> (dsimp only [mkP]; rw [dite_eq_left (by decide)])
      · exact a
      · exact b
      · exact c
    · right; left; apply Function.Embedding.ext; intro i; fin_cases i <;> (dsimp only [mkP]; rw [dite_eq_left (by decide)])
      · exact a
      · exact b
      · exact c
    · right; right; left; apply Function.Embedding.ext; intro i; fin_cases i <;> (dsimp only [mkP]; rw [dite_eq_left (by decide)])
      · exact a
      · exact b
      · exact c
    · right; right; right; left; apply Function.Embedding.ext; intro i; fin_cases i <;> (dsimp only [mkP]; rw [dite_eq_left (by decide)])
      · exact a
      · exact b
      · exact c
    · right; right; right; right; left; apply Function.Embedding.ext; intro i; fin_cases i <;> (dsimp only [mkP]; rw [dite_eq_left (by decide)])
      · exact a
      · exact b
      · exact c
    · right; right; right; right; right; apply Function.Embedding.ext; intro i; fin_cases i <;> (dsimp only [mkP]; rw [dite_eq_left (by decide)])
      · exact a
      · exact b
      · exact c
  have hsum6 : ∑ f : Fin 3 ↪ Fin 3, sgn (f 0) (f 1) * sgn (f 0) (f 2) =
      2 * (sgn 0 1 * sgn 0 2 + sgn 0 1 * sgn 1 2 + sgn 0 2 * sgn 1 2) := by
    have hval : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
        sgn (mkP a b c 0) (mkP a b c 1) * sgn (mkP a b c 0) (mkP a b c 2) =
          sgn a b * sgn a c := fun a b c h1 h2 h3 => by
      have hd : a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨h1, h2, h3⟩
      have h0 : mkP a b c 0 = a := by dsimp only [mkP]; rw [dite_eq_left hd]; rfl
      have h1' : mkP a b c 1 = b := by dsimp only [mkP]; rw [dite_eq_left hd]; rfl
      have h2' : mkP a b c 2 = c := by dsimp only [mkP]; rw [dite_eq_left hd]; rfl
      rw [h0, h1', h2']
    have hne : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ : Fin 3),
        (a₁ ≠ b₁ ∧ b₁ ≠ c₁ ∧ a₁ ≠ c₁) → (a₂ ≠ b₂ ∧ b₂ ≠ c₂ ∧ a₂ ≠ c₂) →
        (a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂) → mkP a₁ b₁ c₁ ≠ mkP a₂ b₂ c₂ := by
      intro a₁ b₁ c₁ a₂ b₂ c₂ h1 h2 hd heq
      have h0 := congr_fun (congr_arg DFunLike.coe heq) 0
      have h1' := congr_fun (congr_arg DFunLike.coe heq) 1
      have h2' := congr_fun (congr_arg DFunLike.coe heq) 2
      dsimp only [mkP] at h0 h1' h2'
      rw [dite_eq_left h1, dite_eq_left h2] at h0 h1' h2'
      change a₁ = a₂ at h0
      change b₁ = b₂ at h1'
      change c₁ = c₂ at h2'
      rcases hd with h | h | h
      · exact h h0
      · exact h h1'
      · exact h h2'
    rw [show (∑ f : Fin 3 ↪ Fin 3, sgn (f 0) (f 1) * sgn (f 0) (f 2)) =
      ∑ f ∈ P6, sgn (f 0) (f 1) * sgn (f 0) (f 2) by rw [← hP6]]
    simp only [P6]
    rw [Finset.sum_insert (by simp; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact hne _ _ _ _ _ _ (by decide) (by decide) (by decide)),
      Finset.sum_insert (by simp; refine ⟨?_, ?_, ?_, ?_⟩ <;> exact hne _ _ _ _ _ _ (by decide) (by decide) (by decide)),
      Finset.sum_insert (by simp; refine ⟨?_, ?_, ?_⟩ <;> exact hne _ _ _ _ _ _ (by decide) (by decide) (by decide)),
      Finset.sum_insert (by simp; refine ⟨?_, ?_⟩ <;> exact hne _ _ _ _ _ _ (by decide) (by decide) (by decide)),
      Finset.sum_insert (by simp; exact hne _ _ _ _ _ _ (by decide) (by decide) (by decide)),
      Finset.sum_singleton]
    rw [hval 0 1 2 (by decide) (by decide) (by decide),
      hval 0 2 1 (by decide) (by decide) (by decide),
      hval 1 0 2 (by decide) (by decide) (by decide),
      hval 1 2 0 (by decide) (by decide) (by decide),
      hval 2 0 1 (by decide) (by decide) (by decide),
      hval 2 1 0 (by decide) (by decide) (by decide)]
    rw [hsgn_sym 1 0, hsgn_sym 2 0, hsgn_sym 2 1]
    ring
  have hfact : (Nat.factorial 3 : ℚ) = 6 := by norm_num
  have hfinal : (Nat.factorial 3 : ℚ)⁻¹ *
      ((3 / 4 : ℚ) * (2 * (sgn 0 1 * sgn 0 2 + sgn 0 1 * sgn 1 2 + sgn 0 2 * sgn 1 2))) =
      (1 / 4 : ℚ) * (sgn 0 1 * sgn 0 2 + sgn 0 1 * sgn 1 2 + sgn 0 2 * sgn 1 2) := by
    rw [hfact]; ring
  exact (congr_arg (fun t : ℚ => (Nat.factorial 3 : ℚ)⁻¹ * t) hswap).trans
    (by rw [hsum6]; exact hfinal)

/-- The 1-type `FlagSOSCert ℚ 3` certifying **Goodman's Theorem (1959)**:
`p(K₃) + p(E₃) ≥ 1 / 4 - O(1 / n)`. -/
def goodmanFlagCert : FlagSOSCert ℚ 3 where
  theory H := IsSimpleUndirected H.toDigraph
  target H := if H = triFin ∨ H = antiTriFin then 1 else 0
  gamma := 1 / 4
  blocks := [goodmanBlock]
  cert_ge H hH := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [goodmanBlock_blockCoeff_eq H hH]
    have hsym : ∀ a b : Fin 3, H.adj b a = H.adj a b := fun a b => Bool.eq_iff_iff.mpr (hH b a)
    have htri : H = triFin ↔ H.adj 0 1 = true ∧ H.adj 0 2 = true ∧ H.adj 1 2 = true := by
      constructor
      · rintro rfl; simp [triFin]
      · rintro ⟨h01, h02, h12⟩; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [triFin, H.loopless, h01, h02, h12, hsym 0 1, hsym 0 2, hsym 1 2]
    have hanti : H = antiTriFin ↔ H.adj 0 1 = false ∧ H.adj 0 2 = false ∧ H.adj 1 2 = false := by
      constructor
      · rintro rfl; simp [antiTriFin]
      · rintro ⟨h01, h02, h12⟩; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [antiTriFin, H.loopless, h01, h02, h12, hsym 0 1, hsym 0 2, hsym 1 2]
    cases h01 : H.adj 0 1 <;> cases h02 : H.adj 0 2 <;> cases h12 : H.adj 1 2
    · rw [ite_eq_left (Or.inr (hanti.mpr ⟨h01, h02, h12⟩))]; norm_num
    · have hne : ¬ (H = triFin ∨ H = antiTriFin) := by rw [htri, hanti]; simp [h01, h02, h12]
      rw [ite_eq_right hne]; norm_num
    · have hne : ¬ (H = triFin ∨ H = antiTriFin) := by rw [htri, hanti]; simp [h01, h02, h12]
      rw [ite_eq_right hne]; norm_num
    · have hne : ¬ (H = triFin ∨ H = antiTriFin) := by rw [htri, hanti]; simp [h01, h02, h12]
      rw [ite_eq_right hne]; norm_num
    · have hne : ¬ (H = triFin ∨ H = antiTriFin) := by rw [htri, hanti]; simp [h01, h02, h12]
      rw [ite_eq_right hne]; norm_num
    · have hne : ¬ (H = triFin ∨ H = antiTriFin) := by rw [htri, hanti]; simp [h01, h02, h12]
      rw [ite_eq_right hne]; norm_num
    · have hne : ¬ (H = triFin ∨ H = antiTriFin) := by rw [htri, hanti]; simp [h01, h02, h12]
      rw [ite_eq_right hne]; norm_num
    · rw [ite_eq_left (Or.inl (htri.mpr ⟨h01, h02, h12⟩))]; norm_num

/-- **Goodman's Theorem (1959) via the Flag-SOS Engine:** for every simple undirected graph `G`
on `n ≥ 3` vertices, `indDensity K₃ G + indDensity E₃ G ≥ 1 / 4 - 9 / (2 * n)`. -/
theorem goodman_triangle_density_bound {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) (hn : 3 ≤ Fintype.card V) :
    (1 : ℚ) / 4 - 9 / (2 * (Fintype.card V : ℚ)) ≤
      indDensity triFin.toDigraph G + indDensity antiTriFin.toDigraph G := by
  have hth : SatisfiesTheory goodmanFlagCert.theory G := fun f u v => by
    change (toFinDigraph (pullbackDigraph G f)).adj u v = true ↔
      (toFinDigraph (pullbackDigraph G f)).adj v u = true
    rw [toFinDigraph_adj, toFinDigraph_adj]
    exact hG (f u) (f v)
  have h := flagSOS_linear_lower_bound goodmanFlagCert G hth hn
  have hsum_target : ∑ H : FinDigraph 3, goodmanFlagCert.target H * (indDensity H.toDigraph G : ℚ) =
      indDensity triFin.toDigraph G + indDensity antiTriFin.toDigraph G := by
    have hne : triFin ≠ antiTriFin := by
      intro heq
      have := congr_fun (congr_fun (congr_arg FinDigraph.adj heq) 0) 1
      simp [triFin, antiTriFin] at this
    simp only [goodmanFlagCert, ite_mul, one_mul, zero_mul]
    have hite : ∑ H : FinDigraph 3,
        (if H = triFin ∨ H = antiTriFin then indDensity H.toDigraph G else 0) =
        ∑ H ∈ ({triFin, antiTriFin} : Finset (FinDigraph 3)), indDensity H.toDigraph G := by
      rw [← Finset.sum_filter]
      congr 1; ext H; simp
    rw [hite, Finset.sum_pair hne]
  have herr : goodmanFlagCert.explicitErrorConst = 9 / 2 := by
    have h1 : goodmanFlagCert.explicitErrorConst = goodmanBlock.scaledOverlapConst := by
      simp [FlagSOSCert.explicitErrorConst, goodmanFlagCert]
    rw [h1]
    unfold FlagBlock.scaledOverlapConst
    rw [ite_eq_left (by decide : goodmanBlock.k < 3)]
    change (∑ i : Fin 2, ∑ j : Fin 2, |goodmanBlock.gramMat i j|) *
      (((2 - 1) * (2 - 1) : ℕ) : ℚ) * ((3 : ℚ) / ((3 - 1 : ℕ) : ℚ)) = 9 / 2
    simp only [Fin.sum_univ_two, goodmanBlock_gramMat]
    norm_num
  simp only [Rat.cast_id] at h
  rw [hsum_target, herr] at h
  have hrew : (9 / 2 : ℚ) / (Fintype.card V : ℚ) = 9 / (2 * (Fintype.card V : ℚ)) := by ring
  rw [hrew] at h
  exact h

private lemma six_mul_choose_three (n : ℕ) :
    6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  by_cases hn : 3 ≤ n
  · have hnat : n.descFactorial 3 = Nat.factorial 3 * n.choose 3 :=
      Nat.descFactorial_eq_factorial_mul_choose n 3
    have hfac : Nat.factorial 3 = 6 := by norm_num
    rw [hfac] at hnat
    have hd : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]; ring
    rw [hd] at hnat
    have hZ : ((n * (n - 1) * (n - 2) : ℕ) : ℤ) = ((6 * n.choose 3 : ℕ) : ℤ) :=
      congr_arg Nat.cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_mul] at hZ
    push_cast at hZ
    linarith
  · have h0 : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases h0 with rfl | rfl | rfl <;> decide

/-- Ultra-sharp finite corollary of `goodman_exact_identity`:
`4 * (triUnordCount G + antiTriUnordCount G) ≥ n * (n - 1) * (n - 5) / 6`. -/
theorem goodman_exact_lower_bound {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) :
    (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 5) ≤
      24 * ((triUnordCount G : ℤ) + (antiTriUnordCount G : ℤ)) := by
  have hid := goodman_exact_identity G hG
  have hidZ : 2 * ((triUnordCount G : ℤ) + (antiTriUnordCount G : ℤ)) +
      ∑ v : V, (degOut G v : ℤ) * (((Fintype.card V : ℤ) - 1) - (degOut G v : ℤ)) =
      2 * ((Fintype.card V).choose 3 : ℤ) := by
    have hsum : ∑ v : V, (degOut G v : ℤ) * (((Fintype.card V : ℤ) - 1) - (degOut G v : ℤ)) =
        ((∑ v : V, degOut G v * (Fintype.card V - 1 - degOut G v) : ℕ) : ℤ) := by
      push_cast
      refine Finset.sum_congr rfl fun v _ => ?_
      have hd := degOut_le_card_sub_one G v
      have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      zify [hd, hn]
    rw [hsum]; exact_mod_cast hid
  have hamgm : ∑ v : V, 4 * ((degOut G v : ℤ) * (((Fintype.card V : ℤ) - 1) - (degOut G v : ℤ))) ≤
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) ^ 2 := by
    calc ∑ v : V, 4 * ((degOut G v : ℤ) * (((Fintype.card V : ℤ) - 1) - (degOut G v : ℤ)))
        ≤ ∑ _v : V, ((Fintype.card V : ℤ) - 1) ^ 2 :=
          Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg (2 * (degOut G v : ℤ) - ((Fintype.card V : ℤ) - 1))]
      _ = (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) - 1) ^ 2 := by
          simp [Finset.sum_const]
  rw [← Finset.mul_sum] at hamgm
  have hchoose := six_mul_choose_three (Fintype.card V)
  nlinarith

/-! ### Benchmark 2: Mantel's Triangle-Free Bound via 1-Type Flag-SOS Cauchy–Schwarz -/

/-- Double-counting handshake lemma: for every simple undirected graph `G`,
`2 * edgeCount G = ∑ v, degOut G v`. -/
lemma two_mul_edgeCount_eq_sum_deg {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) :
    2 * edgeCount G = ∑ v : V, degOut G v := by
  classical
  have hpairs : 2 * ((Finset.univ.powersetCard 2).filter fun s =>
      ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v).card = ∑ v : V, degOut G v := by
    let E := (Finset.univ.powersetCard 2).filter fun s => ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.adj u v
    let O := Finset.univ.filter fun p : V × V => G.adj p.1 p.2
    have hO : O.card = ∑ v : V, degOut G v := by
      have h1 : O.card = ∑ u : V, (Finset.univ.filter fun v : V => G.adj u v).card := by
        have hbi : O = Finset.univ.biUnion fun u : V =>
            (Finset.univ.filter fun v : V => G.adj u v).image (fun v => (u, v)) := by
          ext ⟨u, v⟩; simp [O]
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun u _ =>
            Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)
        · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
          exact hne (Prod.mk.inj he).1.symm
      exact h1
    rw [← hO]
    have hfib : O.card = ∑ s ∈ E, (O.filter fun p => ({p.1, p.2} : Finset V) = s).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1; ext ⟨u, v⟩
      simp only [O, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_univ]
      refine ⟨fun huv => ⟨huv, ?_⟩, And.left⟩
      have hne : u ≠ v := fun he => G.loopless u (he ▸ huv)
      refine ⟨Finset.card_pair hne, fun x hx y hy hxy => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy] at hxy; exact (hxy rfl).elim
      · rw [hx, hy]; exact huv
      · rw [hx, hy]; exact (hG v u).mpr huv
      · rw [hx, hy] at hxy; exact (hxy rfl).elim
    rw [hfib]
    have hterm : ∀ s ∈ E, (O.filter fun p => ({p.1, p.2} : Finset V) = s).card = 2 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsp, hcl⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hsp).2
      have h1 : G.adj a b := hcl a (by simp) b (by simp) hab
      have h2 : G.adj b a := (hG b a).mpr h1
      have hfilt : (O.filter fun p => ({p.1, p.2} : Finset V) = {a, b}) = {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨huv, heq⟩
          have hu : u ∈ ({a, b} : Finset V) := by rw [← heq]; simp
          have hv : v ∈ ({a, b} : Finset V) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · rw [hu, hv] at huv; exact (G.loopless a huv).elim
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
          · rw [hu, hv] at huv; exact (G.loopless b huv).elim
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨h1, rfl⟩
          · exact ⟨h2, Finset.pair_comm u v⟩
      rw [hfilt, Finset.card_pair (by simp [hab])]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  unfold edgeCount
  omega

/-- Triangle-free degree-square bound: `∑ v, deg(v)^2 ≤ edgeCount G * |V|`. -/
lemma mantel_deg_sq_le {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) (hTF : IsTriangleFree G) :
    ∑ v : V, (degOut G v) ^ 2 ≤ edgeCount G * Fintype.card V := by
  classical
  have hsum_adj : ∀ u v : V, G.adj u v → degOut G u + degOut G v ≤ Fintype.card V := by
    intro u v huv
    let Nu := Finset.univ.filter fun w : V => G.adj u w
    let Nv := Finset.univ.filter fun w : V => G.adj v w
    have hdisj : Disjoint Nu Nv := by
      rw [Finset.disjoint_filter]
      intro w _ huw hvw
      exact hTF u v w ⟨huv, hvw, huw⟩
    calc degOut G u + degOut G v = (Nu ∪ Nv).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hdouble : 2 * ∑ u : V, (degOut G u) ^ 2 ≤ (∑ u : V, degOut G u) * Fintype.card V := by
    have hlhs : ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => G.adj u v),
        (degOut G u + degOut G v) = 2 * ∑ u : V, (degOut G u) ^ 2 := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h1 : ∑ u : V, degOut G u * degOut G u = ∑ u : V, (degOut G u) ^ 2 :=
        Finset.sum_congr rfl fun u _ => by ring
      have h2 : ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => G.adj u v), degOut G v =
          ∑ v : V, (degOut G v) ^ 2 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hsym : ∀ u : V, G.adj u v ↔ G.adj v u := fun u => hG u v
        simp_rw [hsym]
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        change degOut G v * degOut G v = (degOut G v) ^ 2
        ring
      change (∑ u : V, degOut G u * degOut G u) +
        (∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => G.adj u v), degOut G v) =
        2 * ∑ u : V, (degOut G u) ^ 2
      rw [h1, h2]; ring
    rw [← hlhs]
    calc ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v => G.adj u v), (degOut G u + degOut G v)
        ≤ ∑ u : V, ∑ _v ∈ Finset.univ.filter (fun v => G.adj u v), Fintype.card V :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
            hsum_adj u v (Finset.mem_filter.mp hv).2
      _ = ∑ u : V, degOut G u * Fintype.card V :=
          Finset.sum_congr rfl fun u _ => by simp [degOut, Finset.sum_const, smul_eq_mul]
      _ = (∑ u : V, degOut G u) * Fintype.card V := (Finset.sum_mul _ _ _).symm
  rw [← two_mul_edgeCount_eq_sum_deg G hG] at hdouble
  exact Nat.le_of_mul_le_mul_left (by linarith) (by decide : 0 < 2)

/-- Rooted flag `0 → 1, 1 ↛ 0` on `Fin 2` over `singleFin`. -/
def outOnlyFlag : Flag (by decide : 1 ≤ 2) singleFin where
  graph :=
    { adj := fun i j => decide (i = 0 ∧ j = 1)
      loopless := fun i => by fin_cases i <;> decide }
  extends_type i j := by fin_cases i; fin_cases j; rfl

/-- Rooted flag `0 ↛ 1, 1 → 0` on `Fin 2` over `singleFin`. -/
def inOnlyFlag : Flag (by decide : 1 ≤ 2) singleFin where
  graph :=
    { adj := fun i j => decide (i = 1 ∧ j = 0)
      loopless := fun i => by fin_cases i <;> decide }
  extends_type i j := by fin_cases i; fin_cases j; rfl

/-- **1-Type Flag-SOS Out-Degree Variance Inequality (valid for ALL finite digraphs, digons
allowed!):** applying `flagBlock_eval_nonneg` to the 1-type `FlagBlock ℚ 3` centered at the mean
out-arc density `p = (∑ v, d⁺(v)) / (n * (n - 1))` proves
`(∑ v, d⁺(v))^2 ≤ n * ∑ v, d⁺(v)^2`. -/
theorem sq_sum_degOut_le_card_mul_sum_sq {V : Type*} [Fintype V] (G : Digraph V) :
    (∑ v : V, (degOut G v : ℚ)) ^ 2 ≤
      (Fintype.card V : ℚ) * ∑ v : V, (degOut G v : ℚ) ^ 2 := by
  by_cases hn : Fintype.card V ≤ 1
  · by_cases h0 : Fintype.card V = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
      simp
    · have h1 : Fintype.card V = 1 := by omega
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hdeg : ∀ v : V, degOut G v = 0 := fun v =>
        Nat.eq_zero_of_le_zero (by simpa [h1] using degOut_le_card_sub_one G v)
      simp [hdeg]
  · have hn2 : 2 ≤ Fintype.card V := by omega
    let p : ℚ := (∑ v : V, (degOut G v : ℚ)) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))
    let B : FlagBlock ℚ 3 :=
      { k := 1
        m := 2
        r := 4
        s := 1
        hk := by decide
        hM := by decide
        typeGraph := singleFin
        basis := ![edgeFlag, outOnlyFlag, inOnlyFlag, nonEdgeFlag]
        factor := ![![1 - p, 1 - p, -p, -p]]
        weights := ![1]
        weights_nonneg := fun j => by fin_cases j; exact zero_le_one }
    have hnn := flagBlock_eval_nonneg B G
    have hlin : ∀ φ : Fin 1 ↪ V,
        B.factor.mulVec (fun i => flagDensity (B.basis i) G φ) 0 =
          (degOut G (φ 0) : ℚ) / ((Fintype.card V : ℚ) - 1) - p := by
      intro φ
      have hφ : IsInducedEmb singleFin.toDigraph G φ :=
        ⟨φ.injective, fun i j => by
          fin_cases i; fin_cases j
          simp [singleFin, FinDigraph.toDigraph, G.loopless]⟩
      have hpart : ∑ F : Flag (by decide : 1 ≤ 2) singleFin, flagDensity F G φ = 1 :=
        sum_flagDensity_eq_one G hφ hn2
      have hall : Finset.univ = ({edgeFlag, outOnlyFlag, inOnlyFlag, nonEdgeFlag} :
          Finset (Flag (Nat.le_succ 1) singleFin)) := by
        ext F
        simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
        cases h01 : F.graph.adj 0 1 <;> cases h10 : F.graph.adj 1 0
        · right; right; right; ext i j
          fin_cases i <;> fin_cases j <;> simp [nonEdgeFlag, nonEdgeFin, F.graph.loopless, h01, h10]
        · right; right; left; ext i j
          fin_cases i <;> fin_cases j <;> simp [inOnlyFlag, F.graph.loopless, h01, h10]
        · right; left; ext i j
          fin_cases i <;> fin_cases j <;> simp [outOnlyFlag, F.graph.loopless, h01, h10]
        · left; ext i j
          fin_cases i <;> fin_cases j <;> simp [edgeFlag, edgeFin, F.graph.loopless, h01, h10]
      have hne01 : edgeFlag ≠ outOnlyFlag := fun h => by
        have := congr_fun (congr_fun (congr_arg (fun F => F.graph.adj) h) 1) 0
        simp [edgeFlag, edgeFin, outOnlyFlag] at this
      have hne02 : edgeFlag ≠ inOnlyFlag := fun h => by
        have := congr_fun (congr_fun (congr_arg (fun F => F.graph.adj) h) 0) 1
        simp [edgeFlag, edgeFin, inOnlyFlag] at this
      have hne03 : edgeFlag ≠ nonEdgeFlag := fun h => by
        have := congr_fun (congr_fun (congr_arg (fun F => F.graph.adj) h) 0) 1
        simp [edgeFlag, edgeFin, nonEdgeFlag, nonEdgeFin] at this
      have hne12 : outOnlyFlag ≠ inOnlyFlag := fun h => by
        have := congr_fun (congr_fun (congr_arg (fun F => F.graph.adj) h) 0) 1
        simp [outOnlyFlag, inOnlyFlag] at this
      have hne13 : outOnlyFlag ≠ nonEdgeFlag := fun h => by
        have := congr_fun (congr_fun (congr_arg (fun F => F.graph.adj) h) 0) 1
        simp [outOnlyFlag, nonEdgeFlag, nonEdgeFin] at this
      have hne23 : inOnlyFlag ≠ nonEdgeFlag := fun h => by
        have := congr_fun (congr_fun (congr_arg (fun F => F.graph.adj) h) 1) 0
        simp [inOnlyFlag, nonEdgeFlag, nonEdgeFin] at this
      have hsum4 : flagDensity edgeFlag G φ + flagDensity outOnlyFlag G φ +
          flagDensity inOnlyFlag G φ + flagDensity nonEdgeFlag G φ = 1 := by
        rw [← hpart, hall]
        rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
          Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
        ring
      have hout_cnt : flagCount edgeFlag G φ + flagCount outOnlyFlag G φ = degOut G (φ 0) := by
        classical
        have hdisj : Disjoint (flagEmbs edgeFlag G φ) (flagEmbs outOnlyFlag G φ) := by
          rw [Finset.disjoint_left]
          intro f hf1 hf2
          have ha := ((mem_flagEmbs.mp hf1).1.2 1 0).mp (by simp [edgeFlag, edgeFin, FinDigraph.toDigraph])
          have hb := ((mem_flagEmbs.mp hf2).1.2 1 0).mpr ha
          simp [outOnlyFlag, FinDigraph.toDigraph] at hb
        change (flagEmbs edgeFlag G φ).card + (flagEmbs outOnlyFlag G φ).card = degOut G (φ 0)
        rw [← Finset.card_union_of_disjoint hdisj]
        unfold degOut
        refine Finset.card_bij (fun f _ => f 1) ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_union.mp hf with h1 | h2
          · rcases mem_flagEmbs.mp h1 with ⟨hE, hr⟩
            rw [← hr 0]; exact (hE.2 0 1).mp (by simp [edgeFlag, edgeFin, FinDigraph.toDigraph])
          · rcases mem_flagEmbs.mp h2 with ⟨hE, hr⟩
            rw [← hr 0]; exact (hE.2 0 1).mp (by simp [outOnlyFlag, FinDigraph.toDigraph])
        · intro f₁ hf₁ f₂ hf₂ heq
          have hr1 : f₁ 0 = φ 0 := by
            rcases Finset.mem_union.mp hf₁ with h1 | h2
            · exact (mem_flagEmbs.mp h1).2 0
            · exact (mem_flagEmbs.mp h2).2 0
          have hr2 : f₂ 0 = φ 0 := by
            rcases Finset.mem_union.mp hf₂ with h1 | h2
            · exact (mem_flagEmbs.mp h1).2 0
            · exact (mem_flagEmbs.mp h2).2 0
          ext i; fin_cases i
          · exact hr1.trans hr2.symm
          · exact heq
        · intro u hu
          have hadj : G.adj (φ 0) u := (Finset.mem_filter.mp hu).2
          have hne : φ 0 ≠ u := fun he => G.loopless (φ 0) (he ▸ hadj)
          let f : Fin 2 ↪ V := ⟨![φ 0, u], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
          have hf0 : f 0 = φ 0 := rfl
          have hf1 : f 1 = u := rfl
          refine ⟨f, ?_, rfl⟩
          by_cases hback : G.adj u (φ 0)
          · apply Finset.mem_union_left
            refine mem_flagEmbs.mpr ⟨⟨f.injective, fun i j => ?_⟩, fun i => by fin_cases i; rfl⟩
            fin_cases i <;> fin_cases j <;>
              simp [hf0, hf1, edgeFlag, edgeFin, FinDigraph.toDigraph, G.loopless, hadj, hback]
          · apply Finset.mem_union_right
            refine mem_flagEmbs.mpr ⟨⟨f.injective, fun i j => ?_⟩, fun i => by fin_cases i; rfl⟩
            fin_cases i <;> fin_cases j <;>
              simp [hf0, hf1, outOnlyFlag, FinDigraph.toDigraph, G.loopless, hadj, hback]
      have hout_den : flagDensity edgeFlag G φ + flagDensity outOnlyFlag G φ =
          (degOut G (φ 0) : ℚ) / ((Fintype.card V : ℚ) - 1) := by
        unfold flagDensity
        rw [← add_div, ← Nat.cast_add, hout_cnt, show (2 - 1 : ℕ) = 1 from rfl,
          Nat.descFactorial_one]
        congr 1; zify [(by omega : 1 ≤ Fintype.card V)]
      have hmul : B.factor.mulVec (fun i => flagDensity (B.basis i) G φ) 0 =
          (1 - p) * flagDensity edgeFlag G φ + (1 - p) * flagDensity outOnlyFlag G φ +
            (-p) * flagDensity inOnlyFlag G φ + (-p) * flagDensity nonEdgeFlag G φ := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        rfl
      rw [hmul]
      calc (1 - p) * flagDensity edgeFlag G φ + (1 - p) * flagDensity outOnlyFlag G φ +
            (-p) * flagDensity inOnlyFlag G φ + (-p) * flagDensity nonEdgeFlag G φ
          = (flagDensity edgeFlag G φ + flagDensity outOnlyFlag G φ) -
              p * (flagDensity edgeFlag G φ + flagDensity outOnlyFlag G φ +
                flagDensity inOnlyFlag G φ + flagDensity nonEdgeFlag G φ) := by ring
        _ = (degOut G (φ 0) : ℚ) / ((Fintype.card V : ℚ) - 1) - p * 1 := by rw [hsum4, hout_den]
        _ = (degOut G (φ 0) : ℚ) / ((Fintype.card V : ℚ) - 1) - p := by ring
    have hqf : ∑ φ ∈ indEmbs singleFin.toDigraph G,
        quadForm B.gramMat (fun i => flagDensity (B.basis i) G φ) =
        ∑ v : V, ((degOut G v : ℚ) / ((Fintype.card V : ℚ) - 1) - p) ^ 2 := by
      have hall_single : indEmbs singleFin.toDigraph G = Finset.univ := by
        ext φ; simp only [mem_indEmbs, Finset.mem_univ, iff_true]
        exact ⟨φ.injective, fun i j => by
          fin_cases i; fin_cases j; simp [singleFin, FinDigraph.toDigraph, G.loopless]⟩
      rw [hall_single]
      refine Finset.sum_bij (fun φ _ => φ 0) (fun _ _ => Finset.mem_univ _)
        (fun φ₁ _ φ₂ _ h => by ext i; fin_cases i; exact h)
        (fun v _ => ⟨⟨fun _ => v, fun i j _ => Subsingleton.elim i j⟩, Finset.mem_univ _, rfl⟩)
        (fun φ _ => by
          change quadForm (B.factorᵀ * Matrix.diagonal B.weights * B.factor) _ = _
          rw [quadForm_ldl, Fin.sum_univ_one, hlin φ]
          simp [B])
    unfold FlagBlock.evalBlock at hnn
    simp only [Rat.cast_id] at hnn
    change 0 ≤ ((Fintype.card V).descFactorial 1 : ℚ)⁻¹ *
      ∑ φ ∈ indEmbs singleFin.toDigraph G,
        quadForm B.gramMat (fun i => flagDensity (B.basis i) G φ) at hnn
    rw [hqf] at hnn
    have hinv_pos : (0 : ℚ) < ((Fintype.card V).descFactorial 1 : ℚ)⁻¹ := by
      rw [Nat.descFactorial_one]; positivity
    have hsum_nn : 0 ≤ ∑ v : V, ((degOut G v : ℚ) / ((Fintype.card V : ℚ) - 1) - p) ^ 2 :=
      nonneg_of_mul_nonneg_right hnn hinv_pos
    have hnm1 : (0 : ℚ) < (Fintype.card V : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn2
      linarith
    have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by linarith
    have hexp : ∑ v : V, ((degOut G v : ℚ) / ((Fintype.card V : ℚ) - 1) - p) ^ 2 =
        (∑ v : V, (degOut G v : ℚ) ^ 2) / ((Fintype.card V : ℚ) - 1) ^ 2 -
          (∑ v : V, (degOut G v : ℚ)) ^ 2 /
            ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ^ 2) := by
      have hterm : ∀ v : V, ((degOut G v : ℚ) / ((Fintype.card V : ℚ) - 1) - p) ^ 2 =
          (degOut G v : ℚ) ^ 2 / ((Fintype.card V : ℚ) - 1) ^ 2 -
            2 * p * (degOut G v : ℚ) / ((Fintype.card V : ℚ) - 1) + p ^ 2 := fun v => by
        field_simp [hnm1.ne']; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [p]
      field_simp [hnm1.ne', hn_pos.ne']
      ring
    rw [hexp] at hsum_nn
    have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mp hsum_nn)
      (mul_nonneg hn_pos.le (sq_nonneg ((Fintype.card V : ℚ) - 1)))
    have hlhs : (∑ v : V, (degOut G v : ℚ)) ^ 2 /
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ^ 2) *
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ^ 2) =
        (∑ v : V, (degOut G v : ℚ)) ^ 2 := div_mul_cancel₀ _ (by positivity)
    have hrhs : (∑ v : V, (degOut G v : ℚ) ^ 2) / ((Fintype.card V : ℚ) - 1) ^ 2 *
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) ^ 2) =
        (Fintype.card V : ℚ) * ∑ v : V, (degOut G v : ℚ) ^ 2 := by
      field_simp [hnm1.ne']
    linarith

/-- **Mantel's Theorem (Exact Form, 1907):** every triangle-free simple undirected graph on `n`
vertices has `4 * |E| ≤ n ^ 2`. -/
theorem mantel_exact_edge_bound {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) (hTF : IsTriangleFree G) :
    4 * edgeCount G ≤ Fintype.card V ^ 2 := by
  have hcsQ := sq_sum_degOut_le_card_mul_sum_sq G
  have hcs : (∑ v : V, degOut G v) ^ 2 ≤ Fintype.card V * ∑ v : V, (degOut G v) ^ 2 := by
    exact_mod_cast hcsQ
  have hdeg := mantel_deg_sq_le G hG hTF
  have hhand := two_mul_edgeCount_eq_sum_deg G hG
  by_cases he : edgeCount G = 0
  · simp [he]
  · have hpos : 0 < edgeCount G := Nat.pos_of_ne_zero he
    have hmul : 4 * edgeCount G * edgeCount G ≤ Fintype.card V ^ 2 * edgeCount G := by
      calc 4 * edgeCount G * edgeCount G
          = (2 * edgeCount G) ^ 2 := by ring
        _ = (∑ v : V, degOut G v) ^ 2 := by rw [hhand]
        _ ≤ Fintype.card V * ∑ v : V, (degOut G v) ^ 2 := hcs
        _ ≤ Fintype.card V * (edgeCount G * Fintype.card V) := Nat.mul_le_mul_left _ hdeg
        _ = Fintype.card V ^ 2 * edgeCount G := by ring
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- **Mantel's Triangle-Free Density Bound:** normalized edge density `2 * |E| / n^2 ≤ 1 / 2`
(exact) and induced edge density `indDensity K₂ G ≤ 1 / 2 + 1 / (2 * (n - 1))`. -/
theorem mantel_density_bound {V : Type*} [Fintype V] (G : Digraph V)
    (hG : IsSimpleUndirected G) (hTF : IsTriangleFree G) (hn : 2 ≤ Fintype.card V) :
    2 * (edgeCount G : ℚ) / (Fintype.card V : ℚ) ^ 2 ≤ 1 / 2 ∧
      indDensity edgeFin.toDigraph G ≤ 1 / 2 + 1 / (2 * ((Fintype.card V : ℚ) - 1)) := by
  have h4 : 4 * (edgeCount G : ℚ) ≤ (Fintype.card V : ℚ) ^ 2 := by
    exact_mod_cast mantel_exact_edge_bound G hG hTF
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hnm1 : (0 : ℚ) < (Fintype.card V : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  constructor
  · rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]; linarith
  · have hemb : embCount edgeFin.toDigraph G = 2 * edgeCount G := by
      rw [two_mul_edgeCount_eq_sum_deg G hG]
      classical
      have h1 : embCount edgeFin.toDigraph G =
          (Finset.univ.filter fun p : V × V => G.adj p.1 p.2).card := by
        unfold embCount
        refine Finset.card_bij (fun f _ => (f 0, f 1)) ?_ ?_ ?_
        · intro f hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((mem_indEmbs.mp hf).2 0 1).mp (by simp [edgeFin, FinDigraph.toDigraph])⟩
        · intro f₁ _ f₂ _ heq
          ext i; fin_cases i
          · exact (Prod.mk.inj heq).1
          · exact (Prod.mk.inj heq).2
        · intro ⟨u, v⟩ huv
          have h : G.adj u v := (Finset.mem_filter.mp huv).2
          have hne : u ≠ v := fun he => G.loopless u (he ▸ h)
          let f : Fin 2 ↪ V := ⟨![u, v], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
          have hf0 : f 0 = u := rfl
          have hf1 : f 1 = v := rfl
          refine ⟨f, mem_indEmbs.mpr ⟨f.injective, fun i j => ?_⟩, rfl⟩
          fin_cases i <;> fin_cases j <;>
            simp [hf0, hf1, edgeFin, FinDigraph.toDigraph, G.loopless, h, (hG v u).mpr h]
      rw [h1]
      have hbi : (Finset.univ.filter fun p : V × V => G.adj p.1 p.2) =
          Finset.univ.biUnion fun u : V =>
            (Finset.univ.filter fun v : V => G.adj u v).image (fun v => (u, v)) := by
        ext ⟨u, v⟩; simp
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => by
          rw [Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2)]; rfl
      · intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
        exact hne (Prod.mk.inj he).1.symm
    unfold indDensity
    rw [hemb]
    have hdesc : ((Fintype.card V).descFactorial 2 : ℚ) =
        (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      zify [(by omega : 1 ≤ Fintype.card V)]; ring
    rw [hdesc]
    rw [div_le_iff₀ (mul_pos hn_pos hnm1)]
    have hrhs : (1 / 2 + 1 / (2 * ((Fintype.card V : ℚ) - 1))) *
        ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1)) = (Fintype.card V : ℚ) ^ 2 / 2 := by
      field_simp [hnm1.ne']; ring
    rw [hrhs]
    push_cast
    linarith

/-! ### Benchmark 3: Directed Out-Cherry Density & Tournament Triple Laws -/

/-- Normalized out-arc density `(∑ v, d⁺(v)) / (n * (n - 1))` (digons allowed). -/
noncomputable def outArcDensity {V : Type*} [Fintype V] (G : Digraph V) : ℚ :=
  (∑ v : V, (degOut G v : ℚ)) / ((Fintype.card V).descFactorial 2 : ℚ)

/-- Normalized out-cherry density `(∑ v, d⁺(v) * (d⁺(v) - 1)) / (n * (n - 1) * (n - 2))`. -/
noncomputable def outCherryDensity {V : Type*} [Fintype V] (G : Digraph V) : ℚ :=
  (∑ v : V, (degOut G v : ℚ) * ((degOut G v : ℚ) - 1)) / ((Fintype.card V).descFactorial 3 : ℚ)

/-- **Directed Out-Cherry Flag-SOS Cauchy–Schwarz Law:** for every finite digraph `G`
(digons allowed!) on `n ≥ 3` vertices,
`outArcDensity G ^ 2 - 1 / (4 * (n - 2)) ≤ outCherryDensity G` (and hence `≤ outCherryDensity G + 1 / n`). -/
theorem outCherry_density_ge_arc_sq {V : Type*} [Fintype V] (G : Digraph V)
    (hn : 3 ≤ Fintype.card V) :
    (outArcDensity G) ^ 2 - 1 / (4 * ((Fintype.card V : ℚ) - 2)) ≤ outCherryDensity G ∧
      (outArcDensity G) ^ 2 - 1 / (Fintype.card V : ℚ) ≤ outCherryDensity G := by
  set n : ℚ := (Fintype.card V : ℚ)
  set p : ℚ := outArcDensity G
  set c : ℚ := outCherryDensity G
  have hn_ge3 : (3 : ℚ) ≤ n := by
    show (3 : ℚ) ≤ (Fintype.card V : ℚ); exact_mod_cast hn
  have hnm1 : (0 : ℚ) < n - 1 := by linarith
  have hnm2 : (0 : ℚ) < n - 2 := by linarith
  have hn_pos : (0 : ℚ) < n := by linarith
  have hd2 : ((Fintype.card V).descFactorial 2 : ℚ) = n * (n - 1) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    zify [(by omega : 1 ≤ Fintype.card V)]; ring
  have hd3 : ((Fintype.card V).descFactorial 3 : ℚ) = n * (n - 1) * (n - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    zify [(by omega : 1 ≤ Fintype.card V), (by omega : 2 ≤ Fintype.card V)]; ring
  have hcs := sq_sum_degOut_le_card_mul_sum_sq G
  have hsum_sq : ∑ v : V, (degOut G v : ℚ) ^ 2 = n * (n - 1) * (n - 2) * c + n * (n - 1) * p := by
    have hsplit : ∑ v : V, (degOut G v : ℚ) ^ 2 =
        (∑ v : V, (degOut G v : ℚ) * ((degOut G v : ℚ) - 1)) + ∑ v : V, (degOut G v : ℚ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    have hc_eq : n * (n - 1) * (n - 2) * c =
        ∑ v : V, (degOut G v : ℚ) * ((degOut G v : ℚ) - 1) := by
      dsimp only [c, outCherryDensity]; rw [hd3]; field_simp [hn_pos.ne', hnm1.ne', hnm2.ne']
    have hp_eq : n * (n - 1) * p = ∑ v : V, (degOut G v : ℚ) := by
      dsimp only [p, outArcDensity]; rw [hd2]; field_simp [hn_pos.ne', hnm1.ne']
    rw [hc_eq, hp_eq]
  have hp_sq_eq : (∑ v : V, (degOut G v : ℚ)) ^ 2 = (n * (n - 1) * p) ^ 2 := by
    congr 1; dsimp only [p, outArcDensity]; rw [hd2]; field_simp [hn_pos.ne', hnm1.ne']
  rw [hsum_sq, hp_sq_eq] at hcs
  have hkey : (n - 1) * p ^ 2 ≤ (n - 2) * c + p := by
    have hdiv : n * n * (n - 1) * ((n - 1) * p ^ 2) ≤ n * n * (n - 1) * ((n - 2) * c + p) := by
      nlinarith
    exact le_of_mul_le_mul_left hdiv (by positivity)
  have hsharp : p ^ 2 - 1 / (4 * (n - 2)) ≤ c := by
    have hquad : 0 ≤ p * (1 - p) := by
      have hp0 : 0 ≤ p := by dsimp only [p, outArcDensity]; positivity
      have hp1 : p ≤ 1 := by
        dsimp only [p, outArcDensity]; rw [hd2, div_le_one (mul_pos hn_pos hnm1)]
        calc ∑ v : V, (degOut G v : ℚ)
            ≤ ∑ _v : V, (n - 1) := Finset.sum_le_sum fun v _ => by
              have hd := degOut_le_card_sub_one G v
              have : (degOut G v : ℚ) ≤ ((Fintype.card V - 1 : ℕ) : ℚ) := by exact_mod_cast hd
              rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V)] at this; simpa using this
          _ = n * (n - 1) := by simp [Finset.sum_const, nsmul_eq_mul]; dsimp only [n]; ring
      nlinarith
    have hquarter : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hmul : (n - 2) * (p ^ 2 - 1 / (4 * (n - 2))) ≤ (n - 2) * c := by
      have h1 : (n - 2) * (p ^ 2 - 1 / (4 * (n - 2))) = (n - 2) * p ^ 2 - 1 / 4 := by
        field_simp [hnm2.ne']
      rw [h1]; linarith
    exact le_of_mul_le_mul_left hmul hnm2
  have hloose : p ^ 2 - 1 / n ≤ c := by
    have hfrac : 1 / (4 * (n - 2)) ≤ 1 / n :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (by linarith)
    linarith
  exact ⟨hsharp, hloose⟩

/-- Every 3-element subset of a tournament is either cyclic or transitive (disjoint partition). -/
theorem tournament_triple_partition {V : Type*} [Fintype V] (G : Digraph V)
    (hT : IsTournament G) :
    c3UnordCount G + transUnordCount G = (Fintype.card V).choose 3 := by
  classical
  let triples := (Finset.univ : Finset V).powersetCard 3
  let C := triples.filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj c a
  let T := triples.filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj a c
  have hdisj : Disjoint C T := by
    rw [Finset.disjoint_filter]
    rintro s _ ⟨a, b, c, hsC, hab, hbc, hac, e1, e2, e3⟩ ⟨x, y, z, hsT, hxy, hyz, hxz, f1, f2, f3⟩
    have hx : x ∈ ({a, b, c} : Finset V) := by rw [← hsC, hsT]; simp
    have hy : y ∈ ({a, b, c} : Finset V) := by rw [← hsC, hsT]; simp
    have hz : z ∈ ({a, b, c} : Finset V) := by rw [← hsC, hsT]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    have hna : ∀ u v : V, u ≠ v → G.adj u v → ¬ G.adj v u :=
      fun u v hne huv hvu => (hT u v hne).mp huv hvu
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact (hyz rfl).elim | exact (hxz rfl).elim |
        exact hna _ _ hab e1 f1 | exact hna _ _ hbc e2 f2 |
        exact hna _ _ hab e1 f2 | exact hna _ _ hbc e2 f3 |
        exact hna _ _ hab e1 f3 | exact hna _ _ hac.symm e3 f3
  have hunion : C ∪ T = triples := by
    ext s
    simp only [C, T, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp h).2
      by_cases e1 : G.adj a b <;> by_cases e2 : G.adj b c <;> by_cases e3 : G.adj c a
      · exact Or.inl ⟨h, a, b, c, rfl, hab, hbc, hac, e1, e2, e3⟩
      · exact Or.inr ⟨h, a, b, c, rfl, hab, hbc, hac, e1, e2,
          by_contra fun hn => e3 ((hT c a hac.symm).mpr hn)⟩
      · exact Or.inr ⟨h, c, a, b, by ext x; simp; tauto, hac.symm, hab, hbc.symm, e3, e1,
          by_contra fun hn => e2 ((hT b c hbc).mpr hn)⟩
      · exact Or.inr ⟨h, a, c, b, by ext x; simp; tauto, hac, hbc.symm, hab,
          by_contra fun hn => e3 ((hT c a hac.symm).mpr hn),
          by_contra fun hn => e2 ((hT b c hbc).mpr hn), e1⟩
      · exact Or.inr ⟨h, b, c, a, by ext x; simp; tauto, hbc, hac.symm, hab.symm, e2, e3,
          by_contra fun hn => e1 ((hT a b hab).mpr hn)⟩
      · exact Or.inr ⟨h, b, a, c, by ext x; simp; tauto, hab.symm, hac, hbc,
          by_contra fun hn => e1 ((hT a b hab).mpr hn),
          by_contra fun hn => e3 ((hT c a hac.symm).mpr hn), e2⟩
      · exact Or.inr ⟨h, c, b, a, by ext x; simp; tauto, hbc.symm, hab.symm, hac.symm,
          by_contra fun hn => e2 ((hT b c hbc).mpr hn),
          by_contra fun hn => e1 ((hT a b hab).mpr hn), e3⟩
      · exact Or.inl ⟨h, c, b, a, by ext x; simp; tauto, hbc.symm, hab.symm, hac.symm,
          by_contra fun hn => e2 ((hT b c hbc).mpr hn),
          by_contra fun hn => e1 ((hT a b hab).mpr hn),
          by_contra fun hn => e3 ((hT c a hac.symm).mpr hn)⟩
  have hcard : triples.card = (Fintype.card V).choose 3 := by
    simp [triples, Finset.card_powersetCard]
  change C.card + T.card = (Fintype.card V).choose 3
  rw [← hcard, ← hunion, Finset.card_union_of_disjoint hdisj]

/-- In any tournament, each cyclic 3-subset admits exactly `3` labeled embeddings of `cyc3Fin`. -/
theorem tournament_embCount_cyc3 {V : Type*} [Fintype V] (G : Digraph V) (hT : IsTournament G) :
    embCount cyc3Fin.toDigraph G = 3 * c3UnordCount G := by
  classical
  let C := (Finset.univ.powersetCard 3).filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj c a
  let E := indEmbs cyc3Fin.toDigraph G
  have hfib : E.card = ∑ s ∈ C, (E.filter fun f => ({f 0, f 1, f 2} : Finset V) = s).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    congr 1; ext f
    simp only [E, C, mem_indEmbs, Finset.mem_filter, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    refine ⟨fun hf => ⟨hf, ?_⟩, And.left⟩
    have h01 : f 0 ≠ f 1 := hf.1.ne (by decide)
    have h12 : f 1 ≠ f 2 := hf.1.ne (by decide)
    have h02 : f 0 ≠ f 2 := hf.1.ne (by decide)
    refine ⟨?_, f 0, f 1, f 2, rfl, h01, h12, h02,
      (hf.2 0 1).mp (by simp [cyc3Fin, FinDigraph.toDigraph]),
      (hf.2 1 2).mp (by simp [cyc3Fin, FinDigraph.toDigraph]),
      (hf.2 2 0).mp (by simp [cyc3Fin, FinDigraph.toDigraph])⟩
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  change E.card = 3 * C.card
  rw [hfib]
  have hterm : ∀ s ∈ C, (E.filter fun f => ({f 0, f 1, f 2} : Finset V) = s).card = 3 := by
    intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨a, b, c, rfl, hab, hbc, hac, e1, e2, e3⟩
    have hna : ∀ u v : V, u ≠ v → G.adj u v → ¬ G.adj v u :=
      fun u v hne huv hvu => (hT u v hne).mp huv hvu
    let mkE : V → V → V → (Fin 3 ↪ V) := fun x y z =>
      if h : x ≠ y ∧ y ≠ z ∧ x ≠ z then
        ⟨![x, y, z], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
      else ⟨![a, b, c], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    have hmk0 : ∀ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z → mkE x y z 0 = x := fun x y z h => by
      dsimp only [mkE]; rw [dite_eq_left h]; rfl
    have hmk1 : ∀ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z → mkE x y z 1 = y := fun x y z h => by
      dsimp only [mkE]; rw [dite_eq_left h]; rfl
    have hmk2 : ∀ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z → mkE x y z 2 = z := fun x y z h => by
      dsimp only [mkE]; rw [dite_eq_left h]; rfl
    have d1 : a ≠ b ∧ b ≠ c ∧ a ≠ c := ⟨hab, hbc, hac⟩
    have d2 : b ≠ c ∧ c ≠ a ∧ b ≠ a := ⟨hbc, hac.symm, hab.symm⟩
    have d3 : c ≠ a ∧ a ≠ b ∧ c ≠ b := ⟨hac.symm, hab, hbc.symm⟩
    have hset : (E.filter fun f => ({f 0, f 1, f 2} : Finset V) = {a, b, c}) =
        {mkE a b c, mkE b c a, mkE c a b} := by
      ext f
      simp only [E, mem_indEmbs, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, heq⟩
        have h0 : f 0 ∈ ({a, b, c} : Finset V) := by rw [← heq]; simp
        have h1 : f 1 ∈ ({a, b, c} : Finset V) := by rw [← heq]; simp
        have h2 : f 2 ∈ ({a, b, c} : Finset V) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
        have f01 : G.adj (f 0) (f 1) := (hf.2 0 1).mp (by simp [cyc3Fin, FinDigraph.toDigraph])
        have n01 : f 0 ≠ f 1 := hf.1.ne (by decide)
        have n12 : f 1 ≠ f 2 := hf.1.ne (by decide)
        have n02 : f 0 ≠ f 2 := hf.1.ne (by decide)
        rcases h0 with h0 | h0 | h0
        · have h1' : f 1 = b := by
            rcases h1 with h1 | h1 | h1
            · exact (n01 (h0.trans h1.symm)).elim
            · exact h1
            · rw [h0, h1] at f01; exact (hna c a hac.symm e3 f01).elim
          have h2' : f 2 = c := by
            rcases h2 with h2 | h2 | h2
            · exact (n02 (h0.trans h2.symm)).elim
            · exact (n12 (h1'.trans h2.symm)).elim
            · exact h2
          left; apply Function.Embedding.ext; intro i; fin_cases i
          · exact h0.trans (hmk0 a b c d1).symm
          · exact h1'.trans (hmk1 a b c d1).symm
          · exact h2'.trans (hmk2 a b c d1).symm
        · have h1' : f 1 = c := by
            rcases h1 with h1 | h1 | h1
            · rw [h0, h1] at f01; exact (hna a b hab e1 f01).elim
            · exact (n01 (h0.trans h1.symm)).elim
            · exact h1
          have h2' : f 2 = a := by
            rcases h2 with h2 | h2 | h2
            · exact h2
            · exact (n02 (h0.trans h2.symm)).elim
            · exact (n12 (h1'.trans h2.symm)).elim
          right; left; apply Function.Embedding.ext; intro i; fin_cases i
          · exact h0.trans (hmk0 b c a d2).symm
          · exact h1'.trans (hmk1 b c a d2).symm
          · exact h2'.trans (hmk2 b c a d2).symm
        · have h1' : f 1 = a := by
            rcases h1 with h1 | h1 | h1
            · exact h1
            · rw [h0, h1] at f01; exact (hna b c hbc e2 f01).elim
            · exact (n01 (h0.trans h1.symm)).elim
          have h2' : f 2 = b := by
            rcases h2 with h2 | h2 | h2
            · exact (n12 (h1'.trans h2.symm)).elim
            · exact h2
            · exact (n02 (h0.trans h2.symm)).elim
          right; right; apply Function.Embedding.ext; intro i; fin_cases i
          · exact h0.trans (hmk0 c a b d3).symm
          · exact h1'.trans (hmk1 c a b d3).symm
          · exact h2'.trans (hmk2 c a b d3).symm
      · have hmk_emb : ∀ (x y z : V) (hd : x ≠ y ∧ y ≠ z ∧ x ≠ z),
            G.adj x y → G.adj y z → G.adj z x → IsInducedEmb cyc3Fin.toDigraph G (mkE x y z) := by
          intro x y z hd g1 g2 g3
          have h0 : mkE x y z 0 = x := hmk0 x y z hd
          have h1 : mkE x y z 1 = y := hmk1 x y z hd
          have h2 : mkE x y z 2 = z := hmk2 x y z hd
          refine ⟨(mkE x y z).injective, fun i j => ?_⟩
          fin_cases i <;> fin_cases j <;>
            (dsimp only [cyc3Fin, FinDigraph.toDigraph]; rw [decide_eq_true_eq])
          · rw [show mkE x y z ⟨0, by decide⟩ = x from h0]; exact ⟨by omega, fun h => (G.loopless x h).elim⟩
          · rw [show mkE x y z ⟨0, by decide⟩ = x from h0,
              show mkE x y z ⟨1, by decide⟩ = y from h1]; exact ⟨fun _ => g1, fun _ => rfl⟩
          · rw [show mkE x y z ⟨0, by decide⟩ = x from h0,
              show mkE x y z ⟨2, by decide⟩ = z from h2]; exact ⟨by omega, fun h => (hna z x hd.2.2.symm g3 h).elim⟩
          · rw [show mkE x y z ⟨1, by decide⟩ = y from h1,
              show mkE x y z ⟨0, by decide⟩ = x from h0]; exact ⟨by omega, fun h => (hna x y hd.1 g1 h).elim⟩
          · rw [show mkE x y z ⟨1, by decide⟩ = y from h1]; exact ⟨by omega, fun h => (G.loopless y h).elim⟩
          · rw [show mkE x y z ⟨1, by decide⟩ = y from h1,
              show mkE x y z ⟨2, by decide⟩ = z from h2]; exact ⟨fun _ => g2, fun _ => rfl⟩
          · rw [show mkE x y z ⟨2, by decide⟩ = z from h2,
              show mkE x y z ⟨0, by decide⟩ = x from h0]; exact ⟨fun _ => g3, fun _ => rfl⟩
          · rw [show mkE x y z ⟨2, by decide⟩ = z from h2,
              show mkE x y z ⟨1, by decide⟩ = y from h1]; exact ⟨by omega, fun h => (hna y z hd.2.1 g2 h).elim⟩
          · rw [show mkE x y z ⟨2, by decide⟩ = z from h2]; exact ⟨by omega, fun h => (G.loopless z h).elim⟩
        rintro (rfl | rfl | rfl)
        · refine ⟨hmk_emb a b c d1 e1 e2 e3, ?_⟩
          rw [hmk0 a b c d1, hmk1 a b c d1, hmk2 a b c d1]
        · refine ⟨hmk_emb b c a d2 e2 e3 e1, ?_⟩
          rw [hmk0 b c a d2, hmk1 b c a d2, hmk2 b c a d2]
          exact Finset.ext fun x => by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · refine ⟨hmk_emb c a b d3 e3 e1 e2, ?_⟩
          rw [hmk0 c a b d3, hmk1 c a b d3, hmk2 c a b d3]
          exact Finset.ext fun x => by simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hne1 : mkE a b c ≠ mkE b c a := fun h => by
      have := congr_fun (congr_arg DFunLike.coe h) 0
      rw [hmk0 a b c d1, hmk0 b c a d2] at this; exact hab this
    have hne2 : mkE a b c ≠ mkE c a b := fun h => by
      have := congr_fun (congr_arg DFunLike.coe h) 0
      rw [hmk0 a b c d1, hmk0 c a b d3] at this; exact hac this
    have hne3 : mkE b c a ≠ mkE c a b := fun h => by
      have := congr_fun (congr_arg DFunLike.coe h) 0
      rw [hmk0 b c a d2, hmk0 c a b d3] at this; exact hbc this
    rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]

/-- In any tournament, `transUnordCount G = ∑ v, (degOut G v).choose 2` (every transitive triple
has a unique source vertex sending arcs to the other two). -/
theorem tournament_trans_eq_sum_choose_two {V : Type*} [Fintype V] (G : Digraph V)
    (hT : IsTournament G) :
    transUnordCount G = ∑ v : V, (degOut G v).choose 2 := by
  classical
  let T := (Finset.univ.powersetCard 3).filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj a c
  let S := Finset.univ.biUnion fun v : V =>
    ((Finset.univ.filter fun u : V => G.adj v u).powersetCard 2).image (fun p => (v, p))
  have hS_card : S.card = ∑ v : V, (degOut G v).choose 2 := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => by
        rw [Finset.card_image_of_injective _ (fun _ _ he => (Prod.mk.inj he).2),
          Finset.card_powersetCard]; rfl
    · intro v₁ _ v₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, he⟩
      exact hne (Prod.mk.inj he).1.symm
  rw [← hS_card]
  change T.card = S.card
  refine Finset.card_bij
    (fun s hs =>
      let h := (Finset.mem_filter.mp hs).2
      (Classical.choose h, insert (Classical.choose (Classical.choose_spec h))
        {Classical.choose (Classical.choose_spec (Classical.choose_spec h))}))
    ?_ ?_ ?_
  · intro s hs
    have h := (Finset.mem_filter.mp hs).2
    set a := Classical.choose h
    have ha := Classical.choose_spec h
    set b := Classical.choose ha
    have hb := Classical.choose_spec ha
    set c := Classical.choose hb
    rcases Classical.choose_spec hb with ⟨_, _, hbc, _, eab, _, eac⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_image.mpr ⟨{b, c}, ?_, rfl⟩⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hbc⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    have eq1 := (Prod.mk.inj heq).1
    have eq2 := (Prod.mk.inj heq).2
    have hs1_eq := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h1))).1
    have hs2_eq := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h2))).1
    rw [hs1_eq, hs2_eq]
    exact congr_arg₂ insert eq1 eq2
  · intro vp hvp
    rcases Finset.mem_biUnion.mp hvp with ⟨v, _, hv⟩
    rcases Finset.mem_image.mp hv with ⟨p, hp, rfl⟩
    rcases Finset.mem_powersetCard.mp hp with ⟨hsub, hcard⟩
    obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hcard
    have hvu : G.adj v u := (Finset.mem_filter.mp (hsub (by simp))).2
    have hvw : G.adj v w := (Finset.mem_filter.mp (hsub (by simp))).2
    have hne_vu : v ≠ u := fun he => G.loopless v (he ▸ hvu)
    have hne_vw : v ≠ w := fun he => G.loopless v (he ▸ hvw)
    have hs_mem : ({v, u, w} : Finset V) ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hne_vu, hne_vw]),
          Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]
      · by_cases h1 : G.adj u w
        · exact ⟨v, u, w, rfl, hne_vu, huw, hne_vw, hvu, h1, hvw⟩
        · exact ⟨v, w, u, by ext x; simp; tauto, hne_vw, huw.symm, hne_vu, hvw,
            (hT w u huw.symm).mpr h1, hvu⟩
    refine ⟨{v, u, w}, hs_mem, ?_⟩
    have h := (Finset.mem_filter.mp hs_mem).2
    let a := Classical.choose h
    have ha := Classical.choose_spec h
    let b := Classical.choose ha
    have hb := Classical.choose_spec ha
    let c := Classical.choose hb
    have hspec : {v, u, w} = ({a, b, c} : Finset V) ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
        G.adj a b ∧ G.adj b c ∧ G.adj a c := Classical.choose_spec hb
    rcases hspec with ⟨hs_eq, hab, hbc, hac, eab, _, eac⟩
    have hna : ∀ x y : V, x ≠ y → G.adj x y → ¬ G.adj y x :=
      fun x y hne hxy hyx => (hT x y hne).mp hxy hyx
    have ha_in : a ∈ ({v, u, w} : Finset V) := by rw [hs_eq]; simp
    have hb_in : b ∈ ({v, u, w} : Finset V) := by rw [hs_eq]; simp
    have hc_in : c ∈ ({v, u, w} : Finset V) := by rw [hs_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in hc_in
    have ha_eq : a = v := by
      rcases ha_in with h1 | h1 | h1
      · exact h1
      · rcases hb_in with h2 | h2 | h2
        · rw [h1, h2] at eab; exact (hna _ _ hne_vu hvu eab).elim
        · exact (hab (h1.trans h2.symm)).elim
        · rcases hc_in with h3 | h3 | h3
          · rw [h1, h3] at eac; exact (hna _ _ hne_vu hvu eac).elim
          · exact (hac (h1.trans h3.symm)).elim
          · exact (hbc (h2.trans h3.symm)).elim
      · rcases hb_in with h2 | h2 | h2
        · rw [h1, h2] at eab; exact (hna _ _ hne_vw hvw eab).elim
        · rcases hc_in with h3 | h3 | h3
          · rw [h1, h3] at eac; exact (hna _ _ hne_vw hvw eac).elim
          · exact (hbc (h2.trans h3.symm)).elim
          · exact (hac (h1.trans h3.symm)).elim
        · exact (hab (h1.trans h2.symm)).elim
    apply Prod.ext ha_eq
    have herase : ({a, b, c} : Finset V).erase a = {b, c} :=
      Finset.erase_insert (by simp [hab, hac])
    have herase' : ({v, u, w} : Finset V).erase v = {u, w} :=
      Finset.erase_insert (by simp [hne_vu, hne_vw])
    change ({b, c} : Finset V) = {u, w}
    rw [← herase, ← hs_eq, ha_eq, herase']

/-- In any tournament, the count of directed 2-paths satisfies the exact identity
`∑ v, degOut G v * degIn G v = 3 * c3UnordCount G + transUnordCount G`. -/
theorem tournament_twoPath_eq_three_c3_add_trans {V : Type*} [Fintype V] (G : Digraph V)
    (hT : IsTournament G) :
    ∑ v : V, degOut G v * degIn G v = 3 * c3UnordCount G + transUnordCount G := by
  classical
  have hsum : ∀ v : V, degOut G v + degIn G v = Fintype.card V - 1 := by
    intro v
    have hdisj : Disjoint (Finset.univ.filter fun u : V => G.adj v u)
        (Finset.univ.filter fun u : V => G.adj u v) := by
      rw [Finset.disjoint_filter]
      intro u _ h1 h2
      have hne : v ≠ u := fun he => G.loopless v (he ▸ h1)
      exact (hT v u hne).mp h1 h2
    have hunion : (Finset.univ.filter fun u : V => G.adj v u) ∪
        (Finset.univ.filter fun u : V => G.adj u v) = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h) <;> (rintro rfl; exact G.loopless u h)
      · intro hne
        by_cases h : G.adj v u
        · exact Or.inl h
        · exact Or.inr ((hT u v hne).mpr h)
    unfold degOut degIn
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hdeg_sum : ∑ v : V, degOut G v = (Fintype.card V).choose 2 := by
    have h2 : 2 * ∑ v : V, degOut G v = Fintype.card V * (Fintype.card V - 1) := by
      have hrev : ∑ v : V, degOut G v = ∑ v : V, degIn G v := by
        unfold degOut degIn
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      calc 2 * ∑ v : V, degOut G v
          = (∑ v : V, degOut G v) + ∑ v : V, degIn G v := by rw [← hrev]; ring
        _ = ∑ v : V, (degOut G v + degIn G v) := (Finset.sum_add_distrib).symm
        _ = ∑ _v : V, (Fintype.card V - 1) := Finset.sum_congr rfl fun v _ => hsum v
        _ = Fintype.card V * (Fintype.card V - 1) := by simp [Finset.sum_const, smul_eq_mul]
    have hc2 : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    omega
  have htrans := tournament_trans_eq_sum_choose_two G hT
  have hpart := tournament_triple_partition G hT
  have hsq : ∑ v : V, degOut G v * degIn G v + 2 * ∑ v : V, (degOut G v).choose 2 =
      (Fintype.card V - 2) * ∑ v : V, degOut G v := by
    have hterm : ∀ v : V, degOut G v * degIn G v + 2 * (degOut G v).choose 2 =
        (Fintype.card V - 2) * degOut G v := fun v => by
      have hc2 : 2 * (degOut G v).choose 2 = degOut G v * (degOut G v - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      rw [hc2]
      have hd := hsum v
      cases h0 : degOut G v with
      | zero => simp
      | succ k =>
        have hn2 : 2 ≤ Fintype.card V := by
          have : 1 ≤ degOut G v := by omega
          by_contra hlt
          have hle := degOut_le_card_sub_one G v
          omega
        have hZ : ((k + 1) * degIn G v + (k + 1) * k : ℤ) =
            ((Fintype.card V - 2 : ℕ) * (k + 1) : ℤ) := by
          have hdZ : (k + 1 : ℤ) + (degIn G v : ℤ) = (Fintype.card V : ℤ) - 1 := by
            have := congr_arg (Nat.cast (R := ℤ)) hd
            rw [h0] at this
            zify [(by omega : 1 ≤ Fintype.card V)] at this
            linarith
          zify [hn2]; nlinarith
        exact_mod_cast hZ
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => hterm v
  have hbinom : (Fintype.card V - 2) * (Fintype.card V).choose 2 =
      3 * (Fintype.card V).choose 3 := by
    set n := Fintype.card V
    have hc2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hc3 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 3
      have hf : Nat.factorial 3 = 6 := by norm_num
      rw [hf] at h
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero] at h
      calc 6 * n.choose 3 = (n - 2) * ((n - 1) * (n * 1)) := h.symm
        _ = n * (n - 1) * (n - 2) := by ring
    have h2 : 2 * ((n - 2) * n.choose 2) = 2 * (3 * n.choose 3) := by
      calc 2 * ((n - 2) * n.choose 2)
          = (n - 2) * (2 * n.choose 2) := by ring
        _ = (n - 2) * (n * (n - 1)) := by rw [hc2]
        _ = n * (n - 1) * (n - 2) := by ring
        _ = 6 * n.choose 3 := hc3.symm
        _ = 2 * (3 * n.choose 3) := by ring
    omega
  rw [hdeg_sum, hbinom, ← htrans] at hsq
  omega

/-- In any tournament, each transitive 3-subset admits a unique labeled embedding of `trans3Fin`. -/
theorem tournament_embCount_trans3 {V : Type*} [Fintype V] (G : Digraph V) (hT : IsTournament G) :
    embCount trans3Fin.toDigraph G = transUnordCount G := by
  classical
  let T := (Finset.univ.powersetCard 3).filter fun s =>
    ∃ a b c : V, s = {a, b, c} ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      G.adj a b ∧ G.adj b c ∧ G.adj a c
  have hna : ∀ u v : V, u ≠ v → G.adj u v → ¬ G.adj v u :=
    fun u v hne huv hvu => (hT u v hne).mp huv hvu
  unfold embCount
  change (indEmbs trans3Fin.toDigraph G).card = T.card
  refine Finset.card_bij (fun f _ => ({f 0, f 1, f 2} : Finset V)) ?_ ?_ ?_
  · intro f hf
    have hE := mem_indEmbs.mp hf
    have h01 : f 0 ≠ f 1 := hE.1.ne (by decide)
    have h12 : f 1 ≠ f 2 := hE.1.ne (by decide)
    have h02 : f 0 ≠ f 2 := hE.1.ne (by decide)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      f 0, f 1, f 2, rfl, h01, h12, h02,
      (hE.2 0 1).mp (by simp [trans3Fin, FinDigraph.toDigraph]),
      (hE.2 1 2).mp (by simp [trans3Fin, FinDigraph.toDigraph]),
      (hE.2 0 2).mp (by simp [trans3Fin, FinDigraph.toDigraph])⟩
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  · intro f₁ hf₁ f₂ hf₂ heq
    have hE1 := mem_indEmbs.mp hf₁
    have hE2 := mem_indEmbs.mp hf₂
    have e1_01 : G.adj (f₁ 0) (f₁ 1) := (hE1.2 0 1).mp (by simp [trans3Fin, FinDigraph.toDigraph])
    have e1_12 : G.adj (f₁ 1) (f₁ 2) := (hE1.2 1 2).mp (by simp [trans3Fin, FinDigraph.toDigraph])
    have e1_02 : G.adj (f₁ 0) (f₁ 2) := (hE1.2 0 2).mp (by simp [trans3Fin, FinDigraph.toDigraph])
    have e2_01 : G.adj (f₂ 0) (f₂ 1) := (hE2.2 0 1).mp (by simp [trans3Fin, FinDigraph.toDigraph])
    have e2_12 : G.adj (f₂ 1) (f₂ 2) := (hE2.2 1 2).mp (by simp [trans3Fin, FinDigraph.toDigraph])
    have e2_02 : G.adj (f₂ 0) (f₂ 2) := (hE2.2 0 2).mp (by simp [trans3Fin, FinDigraph.toDigraph])
    have n1_01 : f₁ 0 ≠ f₁ 1 := hE1.1.ne (by decide)
    have n1_12 : f₁ 1 ≠ f₁ 2 := hE1.1.ne (by decide)
    have n1_02 : f₁ 0 ≠ f₁ 2 := hE1.1.ne (by decide)
    have n2_01 : f₂ 0 ≠ f₂ 1 := hE2.1.ne (by decide)
    have n2_12 : f₂ 1 ≠ f₂ 2 := hE2.1.ne (by decide)
    have n2_02 : f₂ 0 ≠ f₂ 2 := hE2.1.ne (by decide)
    have m0 : f₂ 0 ∈ ({f₁ 0, f₁ 1, f₁ 2} : Finset V) := by rw [heq]; simp
    have m1 : f₂ 1 ∈ ({f₁ 0, f₁ 1, f₁ 2} : Finset V) := by rw [heq]; simp
    have m2 : f₂ 2 ∈ ({f₁ 0, f₁ 1, f₁ 2} : Finset V) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
    rcases m0 with h0 | h0 | h0 <;> rcases m1 with h1 | h1 | h1 <;>
      rcases m2 with h2 | h2 | h2 <;>
      first
        | exact (n2_01 (h0.trans h1.symm)).elim
        | exact (n2_02 (h0.trans h2.symm)).elim
        | exact (n2_12 (h1.trans h2.symm)).elim
        | (rw [h1, h2] at e2_12; exact (hna _ _ n1_12 e1_12 e2_12).elim)
        | (rw [h0, h1] at e2_01; exact (hna _ _ n1_01 e1_01 e2_01).elim)
        | (rw [h0, h2] at e2_02; exact (hna _ _ n1_01 e1_01 e2_02).elim)
        | (rw [h0, h1] at e2_01; exact (hna _ _ n1_02 e1_02 e2_01).elim)
        | (rw [h0, h2] at e2_02; exact (hna _ _ n1_02 e1_02 e2_02).elim)
        | (apply Function.Embedding.ext; intro i; fin_cases i <;> simp [h0, h1, h2])
  · intro s hs
    rcases (Finset.mem_filter.mp hs).2 with ⟨a, b, c, rfl, hab, hbc, hac, e1, e2, e3⟩
    let f : Fin 3 ↪ V :=
      ⟨![a, b, c], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all⟩
    have hf0 : f 0 = a := rfl
    have hf1 : f 1 = b := rfl
    have hf2 : f 2 = c := rfl
    refine ⟨f, mem_indEmbs.mpr ⟨f.injective, fun i j => ?_⟩, rfl⟩
    fin_cases i <;> fin_cases j <;>
      simp [hf0, hf1, hf2, trans3Fin, FinDigraph.toDigraph, G.loopless,
        e1, e2, e3, hna a b hab e1, hna b c hbc e2, hna a c hac e3]

/-- **Exact Kendall–Babington Smith / Moon–Moser Variance Identity:**
for every finite tournament `G` on `n = |V|` vertices,
`24 * c3UnordCount G + 3 * ∑ v, (2 * degOut G v - (n - 1)) ^ 2 = n * (n ^ 2 - 1)`. -/
theorem tournament_c3_variance_identity {V : Type*} [Fintype V] (G : Digraph V)
    (hT : IsTournament G) :
    24 * (c3UnordCount G : ℤ) +
      3 * ∑ v : V, (2 * (degOut G v : ℤ) - ((Fintype.card V : ℤ) - 1)) ^ 2 =
      (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) ^ 2 - 1) := by
  classical
  set n : ℕ := Fintype.card V
  have hsum : ∀ v : V, degOut G v + degIn G v = n - 1 := by
    intro v
    have hdisj : Disjoint (Finset.univ.filter fun u : V => G.adj v u)
        (Finset.univ.filter fun u : V => G.adj u v) := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2
      exact (hT v u (fun he => G.loopless v (he ▸ h1))).mp h1 h2
    have hunion : (Finset.univ.filter fun u : V => G.adj v u) ∪
        (Finset.univ.filter fun u : V => G.adj u v) = Finset.univ.erase v := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h) <;> (rintro rfl; exact G.loopless u h)
      · intro hne
        by_cases h : G.adj v u
        · exact Or.inl h
        · exact Or.inr ((hT u v hne).mpr h)
    unfold degOut degIn
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hdeg_sum : 2 * (∑ v : V, (degOut G v : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
    have hrev : ∑ v : V, degOut G v = ∑ v : V, degIn G v := by
      unfold degOut degIn; simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have h2 : 2 * ∑ v : V, degOut G v = n * (n - 1) := by
      calc 2 * ∑ v : V, degOut G v
          = (∑ v : V, degOut G v) + ∑ v : V, degIn G v := by rw [← hrev]; ring
        _ = ∑ v : V, (degOut G v + degIn G v) := (Finset.sum_add_distrib).symm
        _ = ∑ _v : V, (n - 1) := Finset.sum_congr rfl fun v _ => hsum v
        _ = n * (n - 1) := by simp [Finset.sum_const, smul_eq_mul, n]
    by_cases hn0 : n = 0
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      simp [hn0]
    · have hZ : (2 * ∑ v : V, degOut G v : ℤ) = ((n * (n - 1) : ℕ) : ℤ) := by exact_mod_cast h2
      rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hn0)] at hZ
      simpa using hZ
  have hpart := tournament_triple_partition G hT
  have htrans := tournament_trans_eq_sum_choose_two G hT
  have h2trans : 2 * (transUnordCount G : ℤ) =
      (∑ v : V, (degOut G v : ℤ) ^ 2) - ∑ v : V, (degOut G v : ℤ) := by
    rw [htrans]
    have hterm : ∀ v : V, 2 * ((degOut G v).choose 2 : ℤ) =
        (degOut G v : ℤ) ^ 2 - (degOut G v : ℤ) := fun v => by
      have hc2 : 2 * (degOut G v).choose 2 = degOut G v * (degOut G v - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
      cases h0 : degOut G v with
      | zero => simp
      | succ k =>
        have hZ : (2 * (k + 1).choose 2 : ℤ) = ((k + 1) * k : ℤ) := by
          exact_mod_cast (by simpa [h0] using hc2)
        push_cast at hZ ⊢; linarith
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => hterm v
  have hchoose3 : 6 * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) :=
    six_mul_choose_three n
  have hvar : ∑ v : V, (2 * (degOut G v : ℤ) - ((n : ℤ) - 1)) ^ 2 =
      4 * (∑ v : V, (degOut G v : ℤ) ^ 2) - 4 * ((n : ℤ) - 1) * (∑ v : V, (degOut G v : ℤ)) +
        (n : ℤ) * ((n : ℤ) - 1) ^ 2 := by
    have hterm : ∀ v : V, (2 * (degOut G v : ℤ) - ((n : ℤ) - 1)) ^ 2 =
        4 * (degOut G v : ℤ) ^ 2 - 4 * ((n : ℤ) - 1) * (degOut G v : ℤ) + ((n : ℤ) - 1) ^ 2 :=
      fun _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
  have hpartZ : (c3UnordCount G : ℤ) + (transUnordCount G : ℤ) = (n.choose 3 : ℤ) := by
    exact_mod_cast hpart
  have hs1_mul : 2 * ((n : ℤ) - 1) * (∑ v : V, (degOut G v : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) ^ 2 := by
    have := congr_arg (fun x : ℤ => ((n : ℤ) - 1) * x) hdeg_sum
    linarith
  linarith

/-- **Exact Tournament `C₃` Upper Bound (All `n`, Sharp for Odd `n`):**
`24 * c3UnordCount G ≤ n * (n ^ 2 - 1)`. -/
theorem tournament_c3_le_odd {V : Type*} [Fintype V] (G : Digraph V) (hT : IsTournament G) :
    24 * (c3UnordCount G : ℤ) ≤ (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) ^ 2 - 1) := by
  have hid := tournament_c3_variance_identity G hT
  have hnn : 0 ≤ ∑ v : V, (2 * (degOut G v : ℤ) - ((Fintype.card V : ℤ) - 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **Exact Tournament `C₃` Upper Bound (Even `n`, Sharp):**
`24 * c3UnordCount G ≤ n * (n ^ 2 - 4)`. -/
theorem tournament_c3_le_even {V : Type*} [Fintype V] (G : Digraph V) (hT : IsTournament G)
    (heven : Even (Fintype.card V)) :
    24 * (c3UnordCount G : ℤ) ≤ (Fintype.card V : ℤ) * ((Fintype.card V : ℤ) ^ 2 - 4) := by
  have hid := tournament_c3_variance_identity G hT
  obtain ⟨k, hk⟩ := heven
  have hge : (Fintype.card V : ℤ) ≤
      ∑ v : V, (2 * (degOut G v : ℤ) - ((Fintype.card V : ℤ) - 1)) ^ 2 := by
    calc (Fintype.card V : ℤ) = ∑ _v : V, (1 : ℤ) := by simp [Finset.sum_const]
      _ ≤ ∑ v : V, (2 * (degOut G v : ℤ) - ((Fintype.card V : ℤ) - 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => by
            set x : ℤ := (degOut G v : ℤ) - (k : ℤ)
            have hodd : 2 * (degOut G v : ℤ) - ((Fintype.card V : ℤ) - 1) = 2 * x + 1 := by
              rw [hk]; push_cast; omega
            rw [hodd]
            by_cases hx : 0 ≤ x
            · nlinarith
            · nlinarith
  linarith

/-- **Tournament Cyclic-Triple Density Bound:** for every tournament `G` on `n ≥ 3` vertices,
`indDensity cyc3Fin.toDigraph G ≤ (n + 1) / (8 * (n - 2))`. -/
theorem tournament_cyc3_density_le {V : Type*} [Fintype V] (G : Digraph V)
    (hT : IsTournament G) (hn : 3 ≤ Fintype.card V) :
    indDensity cyc3Fin.toDigraph G ≤
      ((Fintype.card V : ℚ) + 1) / (8 * ((Fintype.card V : ℚ) - 2)) := by
  unfold indDensity
  rw [tournament_embCount_cyc3 G hT]
  set n : ℚ := (Fintype.card V : ℚ)
  have hn_ge3 : (3 : ℚ) ≤ n := by
    show (3 : ℚ) ≤ (Fintype.card V : ℚ); exact_mod_cast hn
  have hnm1 : (0 : ℚ) < n - 1 := by linarith
  have hnm2 : (0 : ℚ) < n - 2 := by linarith
  have hn_pos : (0 : ℚ) < n := by linarith
  have hd3 : ((Fintype.card V).descFactorial 3 : ℚ) = n * (n - 1) * (n - 2) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
    zify [(by omega : 1 ≤ Fintype.card V), (by omega : 2 ≤ Fintype.card V)]; ring
  have hub : 24 * (c3UnordCount G : ℚ) ≤ n * (n ^ 2 - 1) := by
    have hubZ := tournament_c3_le_odd G hT
    have hubQ : (((24 * (c3UnordCount G : ℤ) : ℤ) : ℚ)) ≤
        (((Fintype.card V : ℤ) * ((Fintype.card V : ℤ) ^ 2 - 1) : ℤ) : ℚ) := by
      exact_mod_cast hubZ
    push_cast at hubQ
    exact hubQ
  rw [hd3, Nat.cast_mul, Nat.cast_ofNat, div_le_div_iff₀ (mul_pos (mul_pos hn_pos hnm1) hnm2) (by linarith)]
  nlinarith

end CanonicalBenchmarks

/-! ## Section 6: Lexicographic Blow-Up, Density Invariance, & Error-Free Flag-SOS Elimination -/

section BlowupElimination

open scoped Classical

/-- Balanced lexicographic blow-up `G[t]`: replaces every vertex by an independent set of size `t`. -/
def lexBlowup {V : Type*} (G : Digraph V) (t : ℕ) : Digraph (V × Fin t) where
  adj x y := G.adj x.1 y.1
  loopless x := G.loopless x.1

lemma lexBlowup_card {V : Type*} [Fintype V] (t : ℕ) :
    Fintype.card (V × Fin t) = t * Fintype.card V := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

lemma lexBlowup_degOut {V : Type*} [Fintype V] (G : Digraph V) (t : ℕ) (x : V × Fin t) :
    degOut (lexBlowup G t) x = t * degOut G x.1 := by
  unfold degOut
  have hbij : (Finset.univ.filter fun y : V × Fin t => (lexBlowup G t).adj x y).card =
      ((Finset.univ.filter fun u : V => G.adj x.1 u) ×ˢ (Finset.univ : Finset (Fin t))).card := by
    refine Finset.card_bij (fun y _ => y) ?_ (fun _ _ _ _ h => h) ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, Finset.mem_univ _⟩
    · intro y hy
      rw [Finset.mem_product, Finset.mem_filter] at hy
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1.2⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

lemma lexBlowup_degIn {V : Type*} [Fintype V] (G : Digraph V) (t : ℕ) (x : V × Fin t) :
    degIn (lexBlowup G t) x = t * degIn G x.1 := by
  unfold degIn
  have hbij : (Finset.univ.filter fun y : V × Fin t => (lexBlowup G t).adj y x).card =
      ((Finset.univ.filter fun u : V => G.adj u x.1) ×ˢ (Finset.univ : Finset (Fin t))).card := by
    refine Finset.card_bij (fun y _ => y) ?_ (fun _ _ _ _ h => h) ?_
    · intro y hy
      rw [Finset.mem_filter] at hy
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩, Finset.mem_univ _⟩
    · intro y hy
      rw [Finset.mem_product, Finset.mem_filter] at hy
      exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1.2⟩, rfl⟩
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Count of maps `φ : Fin m → V` preserving and reflecting all directed adjacencies of `H` in `G`. -/
noncomputable def homIndCount {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) : ℕ := by
  classical
  exact (Finset.univ.filter fun φ : Fin m → V => ∀ i j : Fin m, H.adj i j ↔ G.adj (φ i) (φ j)).card

/-- With-replacement induced density `homIndCount H G / |V| ^ m` (the `t → ∞` blow-up limit). -/
noncomputable def homIndDensity {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) : ℚ :=
  (homIndCount H G : ℚ) / ((Fintype.card V : ℚ) ^ m)

lemma homIndCount_lexBlowup {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) (t : ℕ) :
    homIndCount H (lexBlowup G t) = homIndCount H G * t ^ m := by
  classical
  unfold homIndCount
  let e : (Fin m → V × Fin t) ≃ (Fin m → V) × (Fin m → Fin t) := Equiv.arrowProdEquivProdArrow _ _ _
  have hbij :
      (Finset.univ.filter fun f : Fin m → V × Fin t =>
        ∀ i j : Fin m, H.adj i j ↔ (lexBlowup G t).adj (f i) (f j)).card =
      ((Finset.univ.filter fun φ : Fin m → V =>
        ∀ i j : Fin m, H.adj i j ↔ G.adj (φ i) (φ j)) ×ˢ
        (Finset.univ : Finset (Fin m → Fin t))).card := by
    refine Finset.card_bij (fun f _ => e f) ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      exact hf
    · intro f₁ _ f₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- **Exact Blow-Up Flag-Density Invariance:** `homIndDensity H (lexBlowup G t) = homIndDensity H G`
for every `t ≥ 1`. -/
theorem lexBlowup_homIndDensity_eq {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) {t : ℕ} (ht : 1 ≤ t) :
    homIndDensity H (lexBlowup G t) = homIndDensity H G := by
  unfold homIndDensity
  rw [homIndCount_lexBlowup, lexBlowup_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, mul_pow]
  have ht0 : (t : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  rw [mul_comm ((t : ℚ) ^ m) ((Fintype.card V : ℚ) ^ m), mul_div_mul_right _ _ ht0]

private lemma pow_le_descFactorial_add_sq_mul_pow (N m : ℕ) :
    N ^ m ≤ N.descFactorial m + m ^ 2 * N ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.reduceAdd, pow_one, Nat.descFactorial_one, one_pow, Nat.sub_self, pow_zero,
        mul_one]
      omega
    | succ k =>
      set m := k + 1
      have hdesc_le : N.descFactorial m ≤ N ^ m := by
        have hcard : Fintype.card (Fin m ↪ Fin N) ≤ Fintype.card (Fin m → Fin N) :=
          Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective
        simpa [card_fin_embedding, Fintype.card_fun, Fintype.card_fin] using hcard
      by_cases hmN : m ≤ N
      · have h1 : N ^ (m + 1) = N * N ^ m := by rw [pow_succ, mul_comm]
        have h2 : N * N ^ m ≤ N * (N.descFactorial m + m ^ 2 * N ^ (m - 1)) :=
          Nat.mul_le_mul_left N ih
        have h3 : N * N.descFactorial m = (N - m) * N.descFactorial m + m * N.descFactorial m := by
          rw [← add_mul, Nat.sub_add_cancel hmN]
        have h4 : N * (m ^ 2 * N ^ (m - 1)) = m ^ 2 * N ^ m := by
          have hpow : N * N ^ (m - 1) = N ^ m := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
          calc N * (m ^ 2 * N ^ (m - 1)) = m ^ 2 * (N * N ^ (m - 1)) := by ring
            _ = m ^ 2 * N ^ m := by rw [hpow]
        have h5 : m * N.descFactorial m ≤ m * N ^ m := Nat.mul_le_mul_left m hdesc_le
        have h6 : (m + 1) ^ 2 * N ^ m = m ^ 2 * N ^ m + 2 * m * N ^ m + N ^ m := by ring
        rw [h1, Nat.descFactorial_succ, Nat.add_sub_cancel]
        rw [mul_add, h3, h4] at h2
        nlinarith
      · have hNlt : N ≤ m := by omega
        have h1 : N ^ (m + 1) = N * N ^ m := by rw [pow_succ, mul_comm]
        have h2 : N * N ^ m ≤ (m + 1) ^ 2 * N ^ m :=
          Nat.mul_le_mul_right _ (by nlinarith)
        rw [h1, Nat.add_sub_cancel]
        omega

/-- **Quantitative Blow-Up Density Convergence (`O(1 / (t * |V|))`):**
For every `m`-vertex pattern `H`, digraph `G`, and blow-up factor `t ≥ 1` with `m ≤ t * |V|`,
`|indDensity H (lexBlowup G t) - homIndDensity H G| ≤ m^2 / (t * |V|)`. -/
theorem abs_indDensity_lexBlowup_sub_homIndDensity_le {m : ℕ} {V : Type*} [Fintype V]
    (H : Digraph (Fin m)) (G : Digraph V) {t : ℕ} (ht : 1 ≤ t) (hm : m ≤ t * Fintype.card V) :
    |indDensity H (lexBlowup G t) - homIndDensity H G| ≤
      ((m : ℚ) ^ 2) / ((t * Fintype.card V : ℕ) : ℚ) := by
  classical
  set N : ℕ := t * Fintype.card V
  have hcard : Fintype.card (V × Fin t) = N := lexBlowup_card t
  by_cases hN0 : N = 0
  · have hm0 : m = 0 := by omega
    subst hm0
    have hE : embCount H (lexBlowup G t) = 1 := by
      unfold embCount indEmbs
      have : (Finset.univ.filter fun f : Fin 0 ↪ V × Fin t => IsInducedEmb H (lexBlowup G t) f) =
          Finset.univ := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨f.injective, fun i => Fin.elim0 i⟩
      rw [this, Finset.card_univ, card_fin_embedding, Nat.descFactorial_zero]
    have hH : homIndCount H G = 1 := by
      unfold homIndCount
      have : (Finset.univ.filter fun φ : Fin 0 → V => ∀ i j : Fin 0, H.adj i j ↔ G.adj (φ i) (φ j)) =
          Finset.univ := by
        ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fun i => Fin.elim0 i
      rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp [indDensity, homIndDensity, hE, hH]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  let A : Finset (Fin m → V × Fin t) :=
    Finset.univ.filter fun f => ∀ i j : Fin m, H.adj i j ↔ (lexBlowup G t).adj (f i) (f j)
  let I : Finset (Fin m → V × Fin t) :=
    Finset.univ.filter fun f => Function.Injective f
  have hA_card : A.card = homIndCount H G * t ^ m := by
    simpa [A, homIndCount] using homIndCount_lexBlowup H G t
  have hI_card : I.card = N.descFactorial m := by
    have hbij : I.card = Fintype.card (Fin m ↪ V × Fin t) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg DFunLike.coe h)
        (fun g _ => ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.injective⟩, rfl⟩)
    rw [hbij, card_fin_embedding, hcard]
  have hAI_card : (A ∩ I).card = embCount H (lexBlowup G t) := by
    unfold embCount indEmbs
    refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2⟩) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hf).2).2,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hf).1).2⟩
    · intro _ _ _ _ h; exact congrArg DFunLike.coe h
    · intro g hg
      have hg' := (Finset.mem_filter.mp hg).2
      exact ⟨g, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg'.1⟩⟩, rfl⟩
  have hE_le_C : embCount H (lexBlowup G t) ≤ homIndCount H G * t ^ m := by
    rw [← hAI_card, ← hA_card]
    exact Finset.card_le_card Finset.inter_subset_left
  have hE_le_D : embCount H (lexBlowup G t) ≤ N.descFactorial m := by
    rw [← hcard]; exact embCount_le_descFactorial H (lexBlowup G t)
  have hD_le_P : N.descFactorial m ≤ N ^ m := by
    rw [← hI_card]
    have := Finset.card_le_univ I
    simpa [Fintype.card_fun, Fintype.card_fin, hcard] using this
  have hC_sub_E : homIndCount H G * t ^ m - embCount H (lexBlowup G t) ≤
      N ^ m - N.descFactorial m := by
    have h1 : A.card - (A ∩ I).card = (A \ I).card := by
      have := Finset.card_sdiff_add_card_inter A I; omega
    have h2 : (Finset.univ : Finset (Fin m → V × Fin t)).card - I.card = (Finset.univ \ I).card := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m → V × Fin t)) I
      have hinter : (Finset.univ : Finset (Fin m → V × Fin t)) ∩ I = I := Finset.univ_inter I
      rw [hinter] at this; omega
    have h3 : (A \ I).card ≤ (Finset.univ \ I).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ A) Finset.Subset.rfl)
    have huniv : (Finset.univ : Finset (Fin m → V × Fin t)).card = N ^ m := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard]
    rw [← hA_card, ← hAI_card, h1, ← huniv, ← hI_card, h2]
    exact h3
  have hDpos : (0 : ℚ) < (N.descFactorial m : ℚ) := by exact_mod_cast descFactorial_pos_of_le hm
  have hNposQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hNpos
  have hPpos : (0 : ℚ) < (N : ℚ) ^ m := pow_pos hNposQ m
  have hhom_eq : homIndDensity H G = ((homIndCount H G * t ^ m : ℕ) : ℚ) / ((N : ℚ) ^ m) := by
    rw [← lexBlowup_homIndDensity_eq H G ht, homIndDensity, homIndCount_lexBlowup, hcard]
  have hind_eq : indDensity H (lexBlowup G t) =
      (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) := by
    rw [indDensity, hcard]
  have hPsubD : ((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / ((N : ℚ) ^ m) ≤
      ((m : ℚ) ^ 2) / (N : ℚ) := by
    have hnat := pow_le_descFactorial_add_sq_mul_pow N m
    have hQ : (N : ℚ) ^ m ≤ (N.descFactorial m : ℚ) + (m : ℚ) ^ 2 * (N : ℚ) ^ (m - 1) := by
      exact_mod_cast hnat
    cases m with
    | zero =>
      simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, sub_self, zero_div, Nat.cast_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, le_refl]
    | succ m' =>
      rw [div_le_div_iff₀ hPpos hNposQ]
      have hpow_split : (N : ℚ) ^ (m' + 1) = (N : ℚ) ^ m' * (N : ℚ) := pow_succ (N : ℚ) m'
      have h1 : (N : ℚ) ^ (m' + 1) - (N.descFactorial (m' + 1) : ℚ) ≤
          ((m' + 1 : ℕ) : ℚ) ^ 2 * (N : ℚ) ^ m' := by
        simpa using sub_le_iff_le_add'.mpr hQ
      have h2 := mul_le_mul_of_nonneg_right h1 hNposQ.le
      rw [mul_assoc, ← hpow_split] at h2
      simpa using h2
  have hE_le_CQ : (embCount H (lexBlowup G t) : ℚ) ≤ ((homIndCount H G * t ^ m : ℕ) : ℚ) := by
    exact_mod_cast hE_le_C
  have hE_le_DQ : (embCount H (lexBlowup G t) : ℚ) ≤ (N.descFactorial m : ℚ) := by
    exact_mod_cast hE_le_D
  have hD_le_PQ : (N.descFactorial m : ℚ) ≤ (N : ℚ) ^ m := by exact_mod_cast hD_le_P
  have hCsubEQ : ((homIndCount H G * t ^ m : ℕ) : ℚ) - (embCount H (lexBlowup G t) : ℚ) ≤
      (N : ℚ) ^ m - (N.descFactorial m : ℚ) := by
    have h1 : ((homIndCount H G * t ^ m - embCount H (lexBlowup G t) : ℕ) : ℚ) ≤
        ((N ^ m - N.descFactorial m : ℕ) : ℚ) := by exact_mod_cast hC_sub_E
    rw [Nat.cast_sub hE_le_C, Nat.cast_sub hD_le_P, Nat.cast_pow] at h1
    exact h1
  rw [hind_eq, hhom_eq, abs_le]
  constructor
  · have hlow : ((homIndCount H G * t ^ m : ℕ) : ℚ) / (N : ℚ) ^ m -
        (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) ≤
        ((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / (N : ℚ) ^ m := by
      have hdiv : (embCount H (lexBlowup G t) : ℚ) / (N : ℚ) ^ m ≤
          (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDpos hD_le_PQ
      have hsub : ((homIndCount H G * t ^ m : ℕ) : ℚ) / (N : ℚ) ^ m -
          (embCount H (lexBlowup G t) : ℚ) / (N : ℚ) ^ m ≤
          ((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / (N : ℚ) ^ m := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right hCsubEQ hPpos.le
      linarith
    linarith
  · have hup : (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) -
        ((homIndCount H G * t ^ m : ℕ) : ℚ) / (N : ℚ) ^ m ≤
        ((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / (N : ℚ) ^ m := by
      have hdiv : (embCount H (lexBlowup G t) : ℚ) / (N : ℚ) ^ m ≤
          ((homIndCount H G * t ^ m : ℕ) : ℚ) / (N : ℚ) ^ m :=
        div_le_div_of_nonneg_right hE_le_CQ hPpos.le
      have hdiff : (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) -
          (embCount H (lexBlowup G t) : ℚ) / (N : ℚ) ^ m ≤
          ((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / (N : ℚ) ^ m := by
        have hEq : (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) -
            (embCount H (lexBlowup G t) : ℚ) / (N : ℚ) ^ m =
            ((embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ)) *
              (((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / (N : ℚ) ^ m) := by
          field_simp [hDpos.ne', hPpos.ne']
        rw [hEq]
        have hle1 : (embCount H (lexBlowup G t) : ℚ) / (N.descFactorial m : ℚ) ≤ 1 :=
          (div_le_one hDpos).mpr hE_le_DQ
        have hnn : 0 ≤ ((N : ℚ) ^ m - (N.descFactorial m : ℚ)) / (N : ℚ) ^ m :=
          div_nonneg (sub_nonneg.mpr hD_le_PQ) hPpos.le
        nlinarith
      linarith
    exact hup.trans hPsubD

/-- **Error-Free Flag-SOS Blow-Up Elimination:**
If a `FlagSOSCert ℚ M` has `0 < cert.gamma`, its theory is preserved by `lexBlowup`, and on
every `lexBlowup G t` with `t ≥ t₀` the target density sum is `≤ 0`, then no finite nonempty
digraph `G` can exist (eliminating ALL `O(1 / n)` finite error). -/
theorem flagSOS_error_free_of_blowup {M : ℕ} (cert : FlagSOSCert ℚ M)
    (hγ : 0 < cert.gamma)
    {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    (hblow : ∀ t : ℕ, 1 ≤ t → SatisfiesTheory cert.theory (lexBlowup G t))
    (hupper : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∑ H : FinDigraph M, cert.target H * indDensity H.toDigraph (lexBlowup G t) ≤ 0) :
    False := by
  obtain ⟨t₀, ht₀, hub⟩ := hupper
  obtain ⟨K_nat, hK⟩ := exists_nat_gt (cert.explicitErrorConst / cert.gamma)
  let t' : ℕ := max t₀ (max M (K_nat + 1))
  have ht'1 : 1 ≤ t' := ht₀.trans (le_max_left _ _)
  have ht'_ge0 : t₀ ≤ t' := le_max_left _ _
  have ht'_M : M ≤ Fintype.card (V × Fin t') := by
    rw [lexBlowup_card]
    calc M ≤ t' := (le_max_left _ _).trans (le_max_right _ _)
      _ = t' * 1 := (mul_one t').symm
      _ ≤ t' * Fintype.card V := Nat.mul_le_mul_left t' Fintype.card_pos
  have hlb' := flagSOS_linear_lower_bound cert (lexBlowup G t') (hblow t' ht'1) ht'_M
  simp only [Rat.cast_id] at hlb'
  have hle0' := hub t' ht'_ge0
  have hn'_pos : (0 : ℚ) < (Fintype.card (V × Fin t') : ℚ) := by
    exact_mod_cast (show 0 < Fintype.card (V × Fin t') by
      rw [lexBlowup_card]; exact Nat.mul_pos (by omega) Fintype.card_pos)
  have hdiv_lt : cert.explicitErrorConst / cert.gamma < (Fintype.card (V × Fin t') : ℚ) := by
    have h1 : K_nat + 1 ≤ t' := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : t' ≤ Fintype.card (V × Fin t') := by
      rw [lexBlowup_card]
      calc t' = t' * 1 := (mul_one t').symm
        _ ≤ t' * Fintype.card V := Nat.mul_le_mul_left t' Fintype.card_pos
    have h3 : (K_nat : ℚ) < (Fintype.card (V × Fin t') : ℚ) := by
      exact_mod_cast (by omega : K_nat < _)
    linarith only [hK, h3]
  have hC_lt_gn : cert.explicitErrorConst < cert.gamma * (Fintype.card (V × Fin t') : ℚ) := by
    have := (div_lt_iff₀ hγ).mp hdiv_lt
    linarith only [this]
  have herr_lt : cert.explicitErrorConst / (Fintype.card (V × Fin t') : ℚ) < cert.gamma :=
    (div_lt_iff₀ hn'_pos).mpr hC_lt_gn
  linarith only [hlb', hle0', herr_lt]

/-- **Generic Blow-Up-Invariant Predicate Flag-SOS Elimination:**
For any blow-up-invariant digraph predicate `P` implying `SatisfiesTheory cert.theory`,
any `FlagSOSCert ℚ M` with `0 < cert.gamma` eliminates every finite nonempty `P`-digraph `G`
whose blow-ups satisfy `∑ H, cert.target H * indDensity H (lexBlowup G t) ≤ 0` for `t ≥ t₀`. -/
theorem flagSOS_error_free_of_blowup_pred.{u} {M : ℕ} (cert : FlagSOSCert ℚ M)
    (hγ : 0 < cert.gamma)
    (P : ∀ {W : Type u}, Digraph W → Prop)
    (hP_theory : ∀ {W : Type u} [Fintype W] (H : Digraph W), P H → SatisfiesTheory cert.theory H)
    (hP_blowup : ∀ {W : Type u} (H : Digraph W) (t : ℕ), 1 ≤ t → P H → P (lexBlowup H t))
    {V : Type u} [Fintype V] [Nonempty V] (G : Digraph V) (hPG : P G)
    (hupper : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∑ H : FinDigraph M, cert.target H * indDensity H.toDigraph (lexBlowup G t) ≤ 0) :
    False :=
  flagSOS_error_free_of_blowup cert hγ G
    (fun t ht => hP_theory (lexBlowup G t) (hP_blowup G t ht hPG)) hupper

/-- **Zero-Error Asymptotic Flag-SOS Lower Bound on Blow-Up-Closed Digraphs:**
For any `FlagSOSCert ℚ M` and any finite nonempty digraph `G` whose blow-ups `lexBlowup G t`
(`t ≥ 1`) satisfy `cert.theory`, the with-replacement target density satisfies
`cert.gamma ≤ ∑ H : FinDigraph M, cert.target H * homIndDensity H.toDigraph G` with ZERO error. -/
theorem flagSOS_homIndDensity_ge_gamma {M : ℕ} (cert : FlagSOSCert ℚ M)
    {V : Type*} [Fintype V] [Nonempty V] (G : Digraph V)
    (hblow : ∀ t : ℕ, 1 ≤ t → SatisfiesTheory cert.theory (lexBlowup G t)) :
    cert.gamma ≤ ∑ H : FinDigraph M, cert.target H * homIndDensity H.toDigraph G := by
  by_contra hlt
  push Not at hlt
  set δ : ℚ := cert.gamma - ∑ H : FinDigraph M, cert.target H * homIndDensity H.toDigraph G
  have hδ : 0 < δ := sub_pos.mpr hlt
  set L : ℚ := ∑ H : FinDigraph M, |cert.target H|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Ctot : ℚ := cert.explicitErrorConst + L * (M : ℚ) ^ 2
  obtain ⟨K_nat, hK⟩ := exists_nat_gt (Ctot / δ)
  let t : ℕ := max 1 (max M (K_nat + 1))
  have ht1 : 1 ≤ t := le_max_left _ _
  have htM : M ≤ t * Fintype.card V := by
    calc M ≤ t := (le_max_left _ _).trans (le_max_right _ _)
      _ = t * 1 := (mul_one t).symm
      _ ≤ t * Fintype.card V := Nat.mul_le_mul_left t Fintype.card_pos
  have hNpos : (0 : ℚ) < ((t * Fintype.card V : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega) Fintype.card_pos
  have hlb := flagSOS_linear_lower_bound cert (lexBlowup G t) (hblow t ht1)
    (by rw [lexBlowup_card]; exact htM)
  simp only [Rat.cast_id, lexBlowup_card] at hlb
  have hdiff : ∑ H : FinDigraph M, cert.target H * indDensity H.toDigraph (lexBlowup G t) -
      ∑ H : FinDigraph M, cert.target H * homIndDensity H.toDigraph G ≤
      L * (M : ℚ) ^ 2 / ((t * Fintype.card V : ℕ) : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ H : FinDigraph M,
          (cert.target H * indDensity H.toDigraph (lexBlowup G t) -
            cert.target H * homIndDensity H.toDigraph G)
        ≤ ∑ H : FinDigraph M,
          |cert.target H| * (((M : ℚ) ^ 2) / ((t * Fintype.card V : ℕ) : ℚ)) := by
          refine Finset.sum_le_sum fun H _ => ?_
          rw [← mul_sub]
          calc cert.target H * (indDensity H.toDigraph (lexBlowup G t) - homIndDensity H.toDigraph G)
              ≤ |cert.target H * (indDensity H.toDigraph (lexBlowup G t) - homIndDensity H.toDigraph G)| :=
                le_abs_self _
            _ = |cert.target H| * |indDensity H.toDigraph (lexBlowup G t) - homIndDensity H.toDigraph G| :=
                abs_mul _ _
            _ ≤ |cert.target H| * (((M : ℚ) ^ 2) / ((t * Fintype.card V : ℕ) : ℚ)) :=
                mul_le_mul_of_nonneg_left
                  (abs_indDensity_lexBlowup_sub_homIndDensity_le H.toDigraph G ht1 htM)
                  (abs_nonneg _)
      _ = L * (M : ℚ) ^ 2 / ((t * Fintype.card V : ℕ) : ℚ) := by
          rw [← Finset.sum_mul, mul_div_assoc]
  have hNt_gt : Ctot / δ < ((t * Fintype.card V : ℕ) : ℚ) := by
    have h1 : K_nat + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : t ≤ t * Fintype.card V := by
      calc t = t * 1 := (mul_one t).symm
        _ ≤ t * Fintype.card V := Nat.mul_le_mul_left t Fintype.card_pos
    have h3 : (K_nat : ℚ) < ((t * Fintype.card V : ℕ) : ℚ) := by
      exact_mod_cast (by omega : K_nat < _)
    linarith only [hK, h3]
  have hCtot_lt : Ctot / ((t * Fintype.card V : ℕ) : ℚ) < δ := by
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδ).mp hNt_gt
    linarith only [this]
  have hsplit : Ctot / ((t * Fintype.card V : ℕ) : ℚ) =
      cert.explicitErrorConst / ((t * Fintype.card V : ℕ) : ℚ) +
        L * (M : ℚ) ^ 2 / ((t * Fintype.card V : ℕ) : ℚ) := by
    dsimp only [Ctot]; rw [add_div]
  linarith only [hlb, hdiff, hCtot_lt, hsplit]

end BlowupElimination

end DATG.Core.FlagSOS


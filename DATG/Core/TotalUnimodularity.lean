/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# DATG.Core.TotalUnimodularity — Ghouila-Houri TU, Integral Minimax & Network-Matrix TU

Pure, maximum-generality polyhedral total-unimodularity engine for Directed Arithmetic Tensor
Geometry (DATG) — zero conjecture-specific graph specializations:

1. **Total Unimodularity & Ghouila-Houri's Theorem (1962)**:
   - `IsTotallyUnimodular`, `HasEquitableRowSigning`, submatrix / transpose / negation /
     identity-augmentation closures.
   - Self-contained pure-`ℤ` proof of Ghouila-Houri sufficiency
     (`isTotallyUnimodular_of_equitableRowSigning`).
   - Self-contained TU box-polyhedron integer optimum theorem (`tu_box_polytope_exists_int_min`),
     Ghouila-Houri necessity (`hasEquitableRowSigning_of_isTotallyUnimodular`),
     Hahn–Banach strong LP duality (`lp_packing_covering_duality`), and exact quadruple
     TU packing–covering minimax (`tu_integral_packing_covering`: `τ = τ* = ν* = ν`).
2. **Laminar Cuts, Cross-Free Dicut TU, Two-Laminar TU & Directed-Tree Network-Matrix TU**:
   - `laminar_cut_matrix_isTotallyUnimodular`, `crossFree_dicut_isTotallyUnimodular`,
     `crossFree_dicut_minimax`, Edmonds's two-laminar matrix TU (`twoLaminar_isTotallyUnimodular`),
     cross-free root-complementation laminarity (`laminar_of_crossFree_root`), concrete rooted
     directed trees (`RootedDirectedTree`), and `networkMatrix_isTotallyUnimodular`.
-/

namespace DATG.Core.TotalUnimodularity

open scoped BigOperators Classical Matrix

/-! ## Section 1: Total Unimodularity, Ghouila-Houri (1962) & TU Integral Minimax -/

section GhouilaHouri

/-- A matrix over `ℤ` is totally unimodular if every square submatrix has determinant in
`{-1, 0, 1}`. -/
def IsTotallyUnimodular {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (k : ℕ) (r : Fin k → R) (c : Fin k → C), (M.submatrix r c).det ∈ ({-1, 0, 1} : Set ℤ)

/-- Ghouila-Houri's equitable row-signing condition: every nonempty finite subset `S` of rows
admits signs `ε : R → {-1, +1}` on `S` such that every signed column sum lies in `{-1, 0, 1}`. -/
def HasEquitableRowSigning {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∀ (S : Finset R), S.Nonempty →
    ∃ ε : R → ℤ,
      (∀ r ∈ S, ε r = 1 ∨ ε r = -1) ∧
      ∀ c : C, (∑ r ∈ S, ε r * M r c) ∈ ({-1, 0, 1} : Set ℤ)

lemma mem_pm_one_zero_iff (z : ℤ) :
    z ∈ ({-1, 0, 1} : Set ℤ) ↔ z = -1 ∨ z = 0 ∨ z = 1 := by
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

lemma zero_mem_pm_one_zero : (0 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
lemma one_mem_pm_one_zero : (1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
lemma neg_one_mem_pm_one_zero : (-1 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp

lemma neg_mem_pm_one_zero {z : ℤ} (hz : z ∈ ({-1, 0, 1} : Set ℤ)) :
    -z ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mem_pm_one_zero_iff] at hz ⊢
  rcases hz with rfl | rfl | rfl <;> simp

lemma mul_mem_pm_one_zero {a b : ℤ}
    (ha : a ∈ ({-1, 0, 1} : Set ℤ)) (hb : b ∈ ({-1, 0, 1} : Set ℤ)) :
    a * b ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mem_pm_one_zero_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide

lemma neg_one_pow_mem_pm_one_zero (n : ℕ) :
    ((-1 : ℤ) ^ n) ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, pow_mul]
    norm_num
  · rw [pow_succ, pow_mul]
    norm_num

lemma zero_of_even_mem_pm_one_zero {z : ℤ} (hz : z ∈ ({-1, 0, 1} : Set ℤ)) (h2 : (2 : ℤ) ∣ z) :
    z = 0 := by
  rw [mem_pm_one_zero_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exfalso; omega
  · rfl
  · exfalso; omega

/-- Submatrices of totally unimodular matrices are totally unimodular. -/
theorem IsTotallyUnimodular.submatrix {R C R' C' : Type*} {M : Matrix R C ℤ}
    (hM : IsTotallyUnimodular M) (f : R' → R) (g : C' → C) :
    IsTotallyUnimodular (M.submatrix f g) := by
  intro k r c
  simpa [Matrix.submatrix_submatrix] using hM k (f ∘ r) (g ∘ c)

/-- Transpose of a totally unimodular matrix is totally unimodular. -/
theorem IsTotallyUnimodular.transpose {R C : Type*} {M : Matrix R C ℤ}
    (hM : IsTotallyUnimodular M) : IsTotallyUnimodular Mᵀ := by
  intro k r c
  have h : (Mᵀ.submatrix r c) = (M.submatrix c r)ᵀ := rfl
  rw [h, Matrix.det_transpose]
  exact hM k c r

theorem isTotallyUnimodular_transpose_iff {R C : Type*} (M : Matrix R C ℤ) :
    IsTotallyUnimodular Mᵀ ↔ IsTotallyUnimodular M :=
  ⟨fun h => by simpa [Matrix.transpose_transpose] using h.transpose, fun h => h.transpose⟩

/-- Negation preserves total unimodularity. -/
theorem IsTotallyUnimodular.neg {R C : Type*} {M : Matrix R C ℤ}
    (hM : IsTotallyUnimodular M) : IsTotallyUnimodular (-M) := by
  intro k r c
  have hsub : ((-M).submatrix r c) = -(M.submatrix r c) := rfl
  rw [hsub, Matrix.det_neg, Fintype.card_fin]
  exact mul_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero k) (hM k r c)

/-- Every entry of a totally unimodular matrix lies in `{-1, 0, 1}`. -/
theorem IsTotallyUnimodular.entry_mem {R C : Type*} {M : Matrix R C ℤ}
    (hM : IsTotallyUnimodular M) (r : R) (c : C) :
    M r c ∈ ({-1, 0, 1} : Set ℤ) := by
  have h := hM 1 (fun _ => r) (fun _ => c)
  simpa [Matrix.det_fin_one] using h

/-- Stacking `M` with the identity matrix `I_C` preserves total unimodularity. -/
noncomputable def augmentId {R C : Type*} (M : Matrix R C ℤ) : Matrix (R ⊕ C) C ℤ
  | Sum.inl r, c => M r c
  | Sum.inr c', c => if c' = c then 1 else 0

theorem IsTotallyUnimodular.augment_id {R C : Type*} {M : Matrix R C ℤ}
    (hM : IsTotallyUnimodular M) : IsTotallyUnimodular (augmentId M) := by
  intro k
  induction k with
  | zero =>
    intro r c
    simp
  | succ n ih =>
    intro r c
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := (augmentId M).submatrix r c
    by_cases hall : ∀ i : Fin (n + 1), ∃ r' : R, r i = Sum.inl r'
    · choose r' hr' using hall
      have hB : B = M.submatrix r' c := by
        ext i j
        simp [B, augmentId, hr' i]
      rw [show ((augmentId M).submatrix r c) = B from rfl, hB]
      exact hM (n + 1) r' c
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      cases hri : r i₀ with
      | inl r₀ => exact False.elim (hi₀ r₀ hri)
      | inr c₀ =>
        change B.det ∈ ({-1, 0, 1} : Set ℤ)
        by_cases hex : ∃ j₀ : Fin (n + 1), c j₀ = c₀
        · obtain ⟨j₀, hj₀⟩ := hex
          by_cases huniq : ∀ j : Fin (n + 1), c j = c₀ → j = j₀
          · rw [Matrix.det_succ_row B i₀]
            have hsingle :
                ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i₀.val + j.val) * B i₀ j *
                    (B.submatrix i₀.succAbove j.succAbove).det =
                  (-1 : ℤ) ^ (i₀.val + j₀.val) * B i₀ j₀ *
                    (B.submatrix i₀.succAbove j₀.succAbove).det := by
              refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ j₀) h)
              have hcj : c j ≠ c₀ := fun hc => hne (huniq j hc)
              have hzero : B i₀ j = 0 := by
                simp [B, augmentId, hri, Ne.symm hcj]
              simp [hzero]
            rw [hsingle]
            have h1 : B i₀ j₀ = 1 := by simp [B, augmentId, hri, hj₀]
            rw [h1, mul_one]
            have hsub : B.submatrix i₀.succAbove j₀.succAbove =
                (augmentId M).submatrix (r ∘ i₀.succAbove) (c ∘ j₀.succAbove) := rfl
            rw [hsub]
            exact mul_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero _) (ih _ _)
          · push Not at huniq
            obtain ⟨j₁, hj₁, hne⟩ := huniq
            have hcol_eq : Bᵀ j₁ = Bᵀ j₀ := by
              ext i
              simp [B, hj₁, hj₀]
            have hdet0 : B.det = 0 := by
              rw [← Matrix.det_transpose]
              exact Matrix.det_zero_of_row_eq hne hcol_eq
            rw [hdet0]
            exact zero_mem_pm_one_zero
        · push Not at hex
          have hrow0 : ∀ j : Fin (n + 1), B i₀ j = 0 := fun j => by
            simp [B, augmentId, hri, Ne.symm (hex j)]
          rw [Matrix.det_eq_zero_of_row_eq_zero i₀ hrow0]
          exact zero_mem_pm_one_zero

/-- Explicit cofactor identity `B.adjugate 0 i = (-1)^i * det (B.submatrix i.succAbove Fin.succ)`. -/
private lemma adjugate_zero_eq_minor {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (i : Fin (n + 1)) :
    B.adjugate 0 i = (-1 : ℤ) ^ i.val * (B.submatrix i.succAbove Fin.succ).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ i]
  have hsingle :
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (i.val + j.val) * (B.updateRow i (Pi.single 0 1)) i j *
          ((B.updateRow i (Pi.single 0 1)).submatrix i.succAbove j.succAbove).det =
        (-1 : ℤ) ^ (i.val + (0 : Fin (n + 1)).val) *
          (B.updateRow i (Pi.single 0 1)) i 0 *
          ((B.updateRow i (Pi.single 0 1)).submatrix i.succAbove (0 : Fin (n + 1)).succAbove).det := by
    refine Finset.sum_eq_single 0 (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ 0) h)
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hne]
  rw [hsingle]
  have h1 : (B.updateRow i (Pi.single 0 1)) i 0 = 1 := by
    simp [Matrix.updateRow_self]
  have hsub : (B.updateRow i (Pi.single 0 1)).submatrix i.succAbove (0 : Fin (n + 1)).succAbove =
      B.submatrix i.succAbove Fin.succ := by
    ext k l
    simp [Matrix.submatrix_apply, Fin.succAbove_zero]
  rw [h1, hsub]
  simp

/-- **Ghouila-Houri Sufficiency Theorem (1962):**
If every nonempty finite subset of rows of `M : Matrix R C ℤ` admits an equitable `±1` signing
with all signed column sums in `{-1, 0, 1}`, then `M` is totally unimodular.
Proved 100% self-containedly over `ℤ` via adjugate parity and `B * B.adjugate = det B • I`. -/
theorem isTotallyUnimodular_of_equitableRowSigning {R C : Type*} {M : Matrix R C ℤ}
    (hM : HasEquitableRowSigning M) : IsTotallyUnimodular M := by
  intro k
  induction k with
  | zero =>
    intro r c
    simp
  | succ n ih =>
    intro r c
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix r c
    change B.det ∈ ({-1, 0, 1} : Set ℤ)
    by_cases hdet0 : B.det = 0
    · rw [hdet0]; exact zero_mem_pm_one_zero
    · -- Since `B.det ≠ 0`, `r` is injective.
      have hr_inj : Function.Injective r := by
        intro i j hij
        by_contra hne
        have hrow : B i = B j := by
          ext l
          simp [B, hij]
        exact hdet0 (Matrix.det_zero_of_row_eq hne hrow)
      -- First row of `B.adjugate`: `u i = B.adjugate 0 i ∈ {-1, 0, 1}` by IH.
      let u : Fin (n + 1) → ℤ := fun i => B.adjugate 0 i
      have hu_mem : ∀ i : Fin (n + 1), u i ∈ ({-1, 0, 1} : Set ℤ) := by
        intro i
        dsimp only [u]
        rw [adjugate_zero_eq_minor]
        have hsub : B.submatrix i.succAbove Fin.succ =
            M.submatrix (r ∘ i.succAbove) (c ∘ Fin.succ) := rfl
        rw [hsub]
        exact mul_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero i.val) (ih _ _)
      have huB : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), u i * B i j =
          if (0 : Fin (n + 1)) = j then B.det else 0 := by
        intro j
        have hmul := congrFun (congrFun (Matrix.adjugate_mul B) 0) j
        simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, u] using hmul
      -- Support `I = {i | u i ≠ 0}` is nonempty since `∑ i, u i * B i 0 = B.det ≠ 0`.
      let I : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => u i ≠ 0)
      have hI_ne : I.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hu0 : ∀ i : Fin (n + 1), u i = 0 := by
          intro i
          by_contra hne
          have hmem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        have h0 := huB 0
        simp [hu0] at h0
        exact hdet0 h0.symm
      -- Apply equitable row signing to `S = I.image r`.
      obtain ⟨ε, hε_pm, hε_sum⟩ := hM (I.image r) (hI_ne.image r)
      let e : Fin (n + 1) → ℤ := fun i => if i ∈ I then ε (r i) else 0
      let v : Fin (n + 1) → ℤ := fun j => ∑ i : Fin (n + 1), e i * B i j
      have hv_mem : ∀ j : Fin (n + 1), v j ∈ ({-1, 0, 1} : Set ℤ) := by
        intro j
        have heq : v j = ∑ x ∈ I.image r, ε x * M x (c j) := by
          rw [Finset.sum_image (fun a _ b _ hab => hr_inj hab)]
          dsimp only [v, e, B]
          simp only [ite_mul, zero_mul, Matrix.submatrix_apply, Finset.sum_ite_mem, Finset.univ_inter]
        rw [heq]
        exact hε_sum (c j)
      -- Mod-2 congruence `2 ∣ e i - u i` for all `i`.
      have hmod2_i : ∀ i : Fin (n + 1), (2 : ℤ) ∣ (e i - u i) := by
        intro i
        by_cases hi : i ∈ I
        · have hu_ne : u i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hu_pm : u i = -1 ∨ u i = 1 := by
            have := (mem_pm_one_zero_iff (u i)).mp (hu_mem i)
            tauto
          have he_pm : e i = 1 ∨ e i = -1 := by
            simp only [e, hi, ite_true]
            exact hε_pm (r i) (Finset.mem_image_of_mem r hi)
          rcases hu_pm with hu1 | hu1 <;> rcases he_pm with he1 | he1 <;> rw [hu1, he1] <;> norm_num
        · have hu0 : u i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [e, hi, hu0]
      -- For `j ≠ 0`, `2 ∣ v j` and `v j ∈ {-1, 0, 1}` force `v j = 0`.
      have hv_zero : ∀ j : Fin (n + 1), j ≠ 0 → v j = 0 := by
        intro j hj
        have h2 : (2 : ℤ) ∣ v j := by
          have hdiff : v j - ∑ i : Fin (n + 1), u i * B i j =
              ∑ i : Fin (n + 1), (e i - u i) * B i j := by
            dsimp only [v]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          have huBj : ∑ i : Fin (n + 1), u i * B i j = 0 := by
            simpa [Ne.symm hj] using huB j
          rw [huBj, sub_zero] at hdiff
          rw [hdiff]
          exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hmod2_i i) (B i j)
        exact zero_of_even_mem_pm_one_zero (hv_mem j) h2
      -- Pure-`ℤ` identity: `B.det * e i = v 0 * u i` for all `i`.
      have hkey : ∀ i : Fin (n + 1), B.det * e i = v 0 * u i := by
        intro i
        have h1 : ∑ j : Fin (n + 1), v j * B.adjugate j i = v 0 * u i := by
          rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hv_zero j hj])
            (fun h => absurd (Finset.mem_univ 0) h)]
        have h2 : ∑ j : Fin (n + 1), v j * B.adjugate j i = B.det * e i := by
          calc ∑ j : Fin (n + 1), v j * B.adjugate j i
              = ∑ j : Fin (n + 1), ∑ l : Fin (n + 1), e l * (B l j * B.adjugate j i) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  dsimp only [v]
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun l _ => by ring
            _ = ∑ l : Fin (n + 1), e l * ∑ j : Fin (n + 1), B l j * B.adjugate j i := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
            _ = ∑ l : Fin (n + 1), e l * (if l = i then B.det else 0) := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  have hmul := congrFun (congrFun (Matrix.mul_adjugate B) l) i
                  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
                    congrArg (e l * ·) hmul
            _ = B.det * e i := by
                  rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl])
                    (fun h => absurd (Finset.mem_univ i) h)]
                  simp [mul_comm]
        linarith
      -- Evaluate at any `i₀ ∈ I` where `e i₀, u i₀ ∈ {-1, 1}` and `v 0 ∈ {-1, 0, 1}`.
      obtain ⟨i₀, hi₀⟩ := hI_ne
      have hk0 := hkey i₀
      have he0 : e i₀ = 1 ∨ e i₀ = -1 := by
        simp only [e, hi₀, ite_true]
        exact hε_pm (r i₀) (Finset.mem_image_of_mem r hi₀)
      have hu0 : u i₀ = -1 ∨ u i₀ = 1 := by
        have hne := (Finset.mem_filter.mp hi₀).2
        have := (mem_pm_one_zero_iff (u i₀)).mp (hu_mem i₀)
        tauto
      have hv0 := (mem_pm_one_zero_iff (v 0)).mp (hv_mem 0)
      rw [mem_pm_one_zero_iff]
      rcases he0 with he | he <;> rcases hu0 with hu | hu <;>
        rcases hv0 with hv | hv | hv <;> rw [he, hu, hv] at hk0 <;> omega

end GhouilaHouri

/-! ### Self-Contained TU Integer Box-Polyhedron Optimum & Strong LP Duality -/

section TUIntegrality

/-- Compact box-constrained TU polyhedron
`{x : C → ℝ | l ≤ x ≤ u ∧ L ≤ M x ≤ U}`. -/
def BoxPoly {R C : Type*} [Fintype C] (M : Matrix R C ℤ)
    (l u : C → ℤ) (L U : R → ℤ) : Set (C → ℝ) :=
  {x | (∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)) ∧
       (∀ r : R, (L r : ℝ) ≤ (∑ c : C, (M r c : ℝ) * x c) ∧
                 (∑ c : C, (M r c : ℝ) * x c) ≤ (U r : ℝ))}

lemma isCompact_boxPoly {R C : Type*} [Fintype R] [Fintype C]
    (M : Matrix R C ℤ) (l u : C → ℤ) (L U : R → ℤ) :
    IsCompact (BoxPoly M l u L U) := by
  have hsub : BoxPoly M l u L U ⊆ Set.univ.pi (fun c : C => Set.Icc (l c : ℝ) (u c : ℝ)) :=
    fun x hx c _ => hx.1 c
  have hclosed_box : IsClosed {x : C → ℝ | ∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)} := by
    have : {x : C → ℝ | ∀ c : C, (l c : ℝ) ≤ x c ∧ x c ≤ (u c : ℝ)} =
        ⋂ c : C, ({x : C → ℝ | (l c : ℝ) ≤ x c} ∩ {x : C → ℝ | x c ≤ (u c : ℝ)}) := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun c =>
      (isClosed_le continuous_const (continuous_apply c)).inter
        (isClosed_le (continuous_apply c) continuous_const)
  have hclosed_row : IsClosed {x : C → ℝ | ∀ r : R,
      (L r : ℝ) ≤ (∑ c : C, (M r c : ℝ) * x c) ∧
      (∑ c : C, (M r c : ℝ) * x c) ≤ (U r : ℝ)} := by
    have : {x : C → ℝ | ∀ r : R,
        (L r : ℝ) ≤ (∑ c : C, (M r c : ℝ) * x c) ∧
        (∑ c : C, (M r c : ℝ) * x c) ≤ (U r : ℝ)} =
        ⋂ r : R, ({x : C → ℝ | (L r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c} ∩
                  {x : C → ℝ | ∑ c : C, (M r c : ℝ) * x c ≤ (U r : ℝ)}) := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun r => ?_
    have hcont : Continuous (fun x : C → ℝ => ∑ c : C, (M r c : ℝ) * x c) :=
      continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  exact (isCompact_univ_pi fun c => isCompact_Icc).of_isClosed_subset
    (hclosed_box.inter hclosed_row) hsub

/-- Linear-algebra basis extraction: if a finite family of row vectors in `C → ℝ` has trivial
right-kernel, then there exist `|C|` rows forming a nonsingular square submatrix. -/
private lemma exists_nonsingular_row_subset {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    (row : ι → C → ℝ)
    (hker : ∀ d : C → ℝ, (∀ i : ι, ∑ c : C, row i c * d c = 0) → d = 0) :
    ∃ (f : Fin (Fintype.card C) → ι),
      (Matrix.of fun k j => row (f k) ((Fintype.equivFin C).symm j)).det ≠ 0 := by
  -- Step 1: `Submodule.span ℝ (Set.range row) = ⊤`.
  have hspan : Submodule.span ℝ (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range row))
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      apply hne
      have htop : Submodule.span ℝ (Set.range row) ⊔ W = ⊤ := hcompl.codisjoint.eq_top
      rw [hbot, sup_bot_eq] at htop
      exact htop
    obtain ⟨w₀, hw₀W, hw₀_ne⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hW_ne (le_antisymm (fun w hw => (Submodule.mem_bot ℝ).mpr (hall w hw)) bot_le)
    -- Construct a linear functional `φ : (C → ℝ) →ₗ[ℝ] ℝ` vanishing on `span (range row)` with `φ w₀ ≠ 0`.
    let projW : (C → ℝ) →ₗ[ℝ] W := Submodule.projectionOnto _ _ hcompl.symm
    -- Coordinate projection at an index where `w₀` is nonzero.
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, w₀ c₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw₀_ne (funext hall)
    let evalC₀ : W →ₗ[ℝ] ℝ := (LinearMap.proj c₀).comp W.subtype
    let φ : (C → ℝ) →ₗ[ℝ] ℝ := evalC₀.comp projW
    let d : C → ℝ := fun c => φ (Pi.single c 1)
    have hφ_eq : ∀ v : C → ℝ, φ v = ∑ c : C, v c * d c := by
      intro v
      have hv : v = ∑ c : C, v c • Pi.single c (1 : ℝ) := by
        ext c'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => by simp [d]
    have hd_zero : d = 0 := by
      apply hker
      intro i
      rw [← hφ_eq (row i)]
      have hmem : row i ∈ Submodule.span ℝ (Set.range row) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hproj0 : projW (row i) = 0 :=
        Submodule.projectionOnto_apply_right hcompl.symm ⟨row i, hmem⟩
      simp [φ, hproj0]
    have hφw₀ : φ w₀ = w₀ c₀ := by
      have hprojw : projW w₀ = ⟨w₀, hw₀W⟩ :=
        Submodule.projectionOnto_apply_left hcompl.symm ⟨w₀, hw₀W⟩
      simp [φ, evalC₀, hprojw]
    have h0 : φ w₀ = 0 := by
      rw [hφ_eq w₀, hd_zero]
      simp
    exact hc₀ (hφw₀.symm.trans h0)
  -- Step 2: Extract a linearly independent spanning subset `t ⊆ Set.range row`.
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range row)
  rw [hspan] at ht_span
  have hrange_t : Set.range ((↑) : t → C → ℝ) = t := Subtype.range_coe
  let b : Module.Basis t ℝ (C → ℝ) := Module.Basis.mk ht_li (by rw [hrange_t, ht_span])
  have ht_fin : Set.Finite t := (Set.finite_range row).subset ht_sub
  let _instFin : Fintype t := ht_fin.fintype
  have hcard : Fintype.card t = Fintype.card C := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 : Module.finrank ℝ (C → ℝ) = Fintype.card C := Module.finrank_pi ℝ
    linarith
  let et : Fin (Fintype.card C) ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ k : Fin (Fintype.card C), ∃ i : ι, row i = (et k).1 := fun k => ht_sub (et k).2
  choose f hf using hpre
  refine ⟨f, ?_⟩
  let e := (Fintype.equivFin C).symm
  let B : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℝ :=
    Matrix.of fun k j => row (f k) (e j)
  intro hdet0
  have hdetT : Bᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hlin : ∑ k : Fin (Fintype.card C), v k • (et k).1 = 0 := by
    ext c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hc := congrFun hv_mul (e.symm c)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply,
      Equiv.apply_symm_apply, Pi.zero_apply] at hc
    calc ∑ k, v k * (et k).1 c
        = ∑ k, row (f k) c * v k := Finset.sum_congr rfl fun k _ => by rw [← hf k, mul_comm]
      _ = 0 := hc
  have hli_f : LinearIndependent ℝ (fun k : Fin (Fintype.card C) => (et k).1) :=
    ht_li.comp et et.injective
  have hv0 : ∀ k, v k = 0 := fun k =>
    (Fintype.linearIndependent_iff.mp hli_f v hlin) k
  exact hv_ne (funext hv0)

/-- **Self-Contained TU Box-Polyhedron Integer Optimum Theorem (Hoffman–Kruskal / Cramer):**
For any finite totally unimodular matrix `M : Matrix R C ℤ`, integer bounds `l, u, L, U`, and
arbitrary real linear objective `w : C → ℝ`, whenever `BoxPoly M l u L U` is nonempty, the
minimum of `∑ c, w c * x c` over `BoxPoly M l u L U` is attained at an **integer** point
`z : C → ℤ`. -/
theorem tu_box_polytope_exists_int_min {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    {M : Matrix R C ℤ} (hM : IsTotallyUnimodular M)
    (l u : C → ℤ) (L U : R → ℤ) (w : C → ℝ)
    (hne : (BoxPoly M l u L U).Nonempty) :
    ∃ z : C → ℤ,
      (fun c => (z c : ℝ)) ∈ BoxPoly M l u L U ∧
      ∀ x ∈ BoxPoly M l u L U, ∑ c : C, w c * (z c : ℝ) ≤ ∑ c : C, w c * x c := by
  let P := BoxPoly M l u L U
  let obj : (C → ℝ) → ℝ := fun x => ∑ c : C, w c * x c
  have hcont_obj : Continuous obj :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (continuous_apply c)
  obtain ⟨x₀, hx₀P, hx₀min⟩ := (isCompact_boxPoly M l u L U).exists_isMinOn hne hcont_obj.continuousOn
  let m : ℝ := obj x₀
  let Pmin : Set (C → ℝ) := {x | x ∈ P ∧ obj x = m}
  have hPmin_ne : Pmin.Nonempty := ⟨x₀, hx₀P, rfl⟩
  -- Index all `2|C| + 2|R|` linear inequalities as `α : (C ⊕ C) ⊕ (R ⊕ R)`.
  -- Each constraint is of the form `val α x ≤ rhs α` (i.e. `slack α x = rhs α - val α x ≥ 0`).
  let val : ((C ⊕ C) ⊕ (R ⊕ R)) → (C → ℝ) → ℝ
    | Sum.inl (Sum.inl c), x => -x c
    | Sum.inl (Sum.inr c), x => x c
    | Sum.inr (Sum.inl r), x => -(∑ c : C, (M r c : ℝ) * x c)
    | Sum.inr (Sum.inr r), x => ∑ c : C, (M r c : ℝ) * x c
  let rhs : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ
    | Sum.inl (Sum.inl c) => -(l c : ℝ)
    | Sum.inl (Sum.inr c) => (u c : ℝ)
    | Sum.inr (Sum.inl r) => -(L r : ℝ)
    | Sum.inr (Sum.inr r) => (U r : ℝ)
  have hmem_P_iff : ∀ x : C → ℝ, x ∈ P ↔ ∀ α, val α x ≤ rhs α := by
    intro x
    constructor
    · intro hx α
      rcases α with (c | c) | (r | r)
      · exact neg_le_neg (hx.1 c).1
      · exact (hx.1 c).2
      · exact neg_le_neg (hx.2 r).1
      · exact (hx.2 r).2
    · intro h
      refine ⟨fun c => ⟨?_, h (Sum.inl (Sum.inr c))⟩, fun r => ⟨?_, h (Sum.inr (Sum.inr r))⟩⟩
      · linarith [h (Sum.inl (Sum.inl c))]
      · linarith [h (Sum.inr (Sum.inl r))]
  have hval_add : ∀ α x d, val α (fun c => x c + d c) = val α x + val α d := by
    intro α x d
    rcases α with (c | c) | (r | r)
    · simp [val]; ring
    · simp [val]
    · simp only [val, mul_add, Finset.sum_add_distrib]; ring
    · simp only [val, mul_add, Finset.sum_add_distrib]
  have hval_smul : ∀ α (t : ℝ) d, val α (fun c => t * d c) = t * val α d := by
    intro α t d
    rcases α with (c | c) | (r | r)
    · simp only [val]; ring
    · rfl
    · simp only [val, mul_neg]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · simp only [val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
  let tight (x : C → ℝ) : Finset ((C ⊕ C) ⊕ (R ⊕ R)) :=
    Finset.univ.filter fun α => val α x = rhs α
  -- Pick `x* ∈ Pmin` maximizing `(tight x*).card`.
  let N_max : ℕ := Fintype.card ((C ⊕ C) ⊕ (R ⊕ R))
  have hex_k : ∃ k : ℕ, k ≤ N_max ∧ ∃ x ∈ Pmin, (tight x).card = k :=
    ⟨(tight x₀).card, Finset.card_le_univ _, x₀, ⟨hx₀P, rfl⟩, rfl⟩
  let kMax : ℕ := Nat.findGreatest (fun k => ∃ x ∈ Pmin, (tight x).card = k) N_max
  have hkMax_spec : ∃ x ∈ Pmin, (tight x).card = kMax :=
    Nat.findGreatest_spec (P := fun k => ∃ x ∈ Pmin, (tight x).card = k)
      (m := (tight x₀).card) (Finset.card_le_univ _) ⟨x₀, ⟨hx₀P, rfl⟩, rfl⟩
  obtain ⟨xStar, hxStar_min, hxStar_card⟩ := hkMax_spec
  have hxStar_max : ∀ x ∈ Pmin, (tight x).card ≤ (tight xStar).card := by
    intro x hx
    rw [hxStar_card]
    exact Nat.le_findGreatest (Finset.card_le_univ _) ⟨x, hx, rfl⟩
  -- Step 1: The tight constraints at `xStar` have trivial nullspace.
  have hker_tight : ∀ d : C → ℝ, (∀ α ∈ tight xStar, val α d = 0) → d = 0 := by
    intro d hd_tight
    by_contra hd_ne
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, d c₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd_ne (funext hall)
    -- Choose direction `d₁ = ±d` so `0 < d₁ c₀`.
    let d₁ : C → ℝ := if 0 < d c₀ then d else fun c => -d c
    have hd₁_pos : 0 < d₁ c₀ := by
      dsimp only [d₁]
      split_ifs with h
      · exact h
      · have hlt : d c₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hc₀
        linarith
    have hd₁_tight : ∀ α ∈ tight xStar, val α d₁ = 0 := by
      intro α hα
      dsimp only [d₁]
      split_ifs
      · exact hd_tight α hα
      · have hneg := hval_smul α (-1) d
        have hfun : (fun c => -d c) = (fun c => (-1 : ℝ) * d c) := by funext c; ring
        rw [hfun, hneg, hd_tight α hα, mul_zero]
    -- Step 1a: `obj d₁ = 0`, because `xStar ± ε d₁ ∈ P` for small `ε > 0`.
    have hobj_d₁ : obj d₁ = 0 := by
      let nonTight := Finset.univ.filter fun α => α ∉ tight xStar
      have hslack_pos : ∀ α ∈ nonTight, 0 < rhs α - val α xStar := by
        intro α hα
        have hle := (hmem_P_iff xStar).mp hxStar_min.1 α
        have hne : val α xStar ≠ rhs α := fun heq =>
          (Finset.mem_filter.mp hα).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ α, heq⟩)
        linarith [lt_of_le_of_ne hle hne]
      let ε : ℝ := if hnt : nonTight.Nonempty then
          nonTight.inf' hnt (fun α => (rhs α - val α xStar) / (|val α d₁| + 1))
        else 1
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hnt
        · rw [Finset.lt_inf'_iff]
          intro α hα
          exact div_pos (hslack_pos α hα) (by positivity)
        · norm_num
      have hpm_mem : ∀ s : ℝ, |s| ≤ ε → (fun c => xStar c + s * d₁ c) ∈ P := by
        intro s hs
        rw [hmem_P_iff]
        intro α
        rw [hval_add, hval_smul]
        by_cases hα : α ∈ tight xStar
        · rw [hd₁_tight α hα, mul_zero, add_zero]
          exact le_of_eq (Finset.mem_filter.mp hα).2
        · have hα_nt : α ∈ nonTight := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hα⟩
          have hnt : nonTight.Nonempty := ⟨α, hα_nt⟩
          have hε_le : ε ≤ (rhs α - val α xStar) / (|val α d₁| + 1) := by
            dsimp only [ε]
            simp only [hnt, dite_true]
            exact Finset.inf'_le _ hα_nt
          have hden : 0 < |val α d₁| + 1 := by positivity
          have h1 : |s| * (|val α d₁| + 1) ≤ rhs α - val α xStar := by
            have := (le_div_iff₀ hden).mp (hs.trans hε_le)
            linarith
          have h2 : s * val α d₁ ≤ |s| * |val α d₁| := by
            calc s * val α d₁ ≤ |s * val α d₁| := le_abs_self _
              _ = |s| * |val α d₁| := abs_mul _ _
          nlinarith [abs_nonneg s]
      have hplus : m ≤ obj (fun c => xStar c + ε * d₁ c) :=
        hx₀min (hpm_mem ε (by rw [abs_of_pos hε_pos]))
      have hminus : m ≤ obj (fun c => xStar c + (-ε) * d₁ c) :=
        hx₀min (hpm_mem (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
      have hlin_obj : ∀ s : ℝ, obj (fun c => xStar c + s * d₁ c) = m + s * obj d₁ := by
        intro s
        have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
        dsimp only [obj]
        calc ∑ c, w c * (xStar c + s * d₁ c)
            = (∑ c, w c * xStar c) + s * (∑ c, w c * d₁ c) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => by ring
          _ = m + s * ∑ c, w c * d₁ c := by rw [hxStar_m]
      rw [hlin_obj ε] at hplus
      rw [hlin_obj (-ε)] at hminus
      nlinarith
    -- Step 1b: Approach the nearest approaching non-tight constraint along `+d₁`.
    let appr := Finset.univ.filter fun α => α ∉ tight xStar ∧ 0 < val α d₁
    have happr_ne : appr.Nonempty := by
      refine ⟨Sum.inl (Sum.inr c₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hd₁_pos⟩⟩
      intro ht
      have := hd₁_tight (Sum.inl (Sum.inr c₀)) ht
      dsimp only [val] at this
      linarith
    let ratio : ((C ⊕ C) ⊕ (R ⊕ R)) → ℝ := fun α => (rhs α - val α xStar) / val α d₁
    obtain ⟨αStar, hαStar_mem, hαStar_min⟩ := appr.exists_min_image ratio happr_ne
    let tStar : ℝ := ratio αStar
    have htStar_pos : 0 < tStar := by
      rcases (Finset.mem_filter.mp hαStar_mem).2 with ⟨hnot, hpos⟩
      have hle := (hmem_P_iff xStar).mp hxStar_min.1 αStar
      have hne : val αStar xStar ≠ rhs αStar := fun heq =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      exact div_pos (by linarith [lt_of_le_of_ne hle hne]) hpos
    let x' : C → ℝ := fun c => xStar c + tStar * d₁ c
    have hx'_P : x' ∈ P := by
      rw [hmem_P_iff]
      intro α
      rw [hval_add, hval_smul]
      by_cases hα : α ∈ tight xStar
      · rw [hd₁_tight α hα, mul_zero, add_zero]
        exact le_of_eq (Finset.mem_filter.mp hα).2
      · by_cases hpos : 0 < val α d₁
        · have hmem : α ∈ appr := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα, hpos⟩
          have hle_t : tStar ≤ ratio α := hαStar_min α hmem
          have := (le_div_iff₀ hpos).mp hle_t
          linarith
        · have hle0 : val α d₁ ≤ 0 := not_lt.mp hpos
          have hbase := (hmem_P_iff xStar).mp hxStar_min.1 α
          nlinarith
    have hx'_min : x' ∈ Pmin := by
      refine ⟨hx'_P, ?_⟩
      have hxStar_m : ∑ c : C, w c * xStar c = m := hxStar_min.2
      have hd₁_0 : ∑ c : C, w c * d₁ c = 0 := hobj_d₁
      dsimp only [obj, x']
      calc ∑ c, w c * (xStar c + tStar * d₁ c)
          = (∑ c, w c * xStar c) + tStar * (∑ c, w c * d₁ c) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ => by ring
        _ = m + tStar * 0 := by rw [hxStar_m, hd₁_0]
        _ = m := by ring
    have htight_sub : tight xStar ⊆ tight x' := by
      intro α hα
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul, hd₁_tight α hα, mul_zero, add_zero]
      exact (Finset.mem_filter.mp hα).2
    have hαStar_tight : αStar ∈ tight x' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hval_add, hval_smul]
      have hpos : 0 < val αStar d₁ := (Finset.mem_filter.mp hαStar_mem).2.2
      dsimp only [tStar, ratio]
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
      ring
    have hcard_lt : (tight xStar).card < (tight x').card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨htight_sub, fun heq => (Finset.mem_filter.mp hαStar_mem).2.1 (heq ▸ hαStar_tight)⟩)
    exact absurd (hxStar_max x' hx'_min) (not_le.mpr hcard_lt)
  -- Step 2: Every tight constraint corresponds to a row of `augmentId M` with an integer RHS!
  let tightIdx := {α : (C ⊕ C) ⊕ (R ⊕ R) // α ∈ tight xStar}
  let rowMap : tightIdx → R ⊕ C
    | ⟨Sum.inl (Sum.inl c), _⟩ => Sum.inr c
    | ⟨Sum.inl (Sum.inr c), _⟩ => Sum.inr c
    | ⟨Sum.inr (Sum.inl r), _⟩ => Sum.inl r
    | ⟨Sum.inr (Sum.inr r), _⟩ => Sum.inl r
  let rhsInt : tightIdx → ℤ
    | ⟨Sum.inl (Sum.inl c), _⟩ => l c
    | ⟨Sum.inl (Sum.inr c), _⟩ => u c
    | ⟨Sum.inr (Sum.inl r), _⟩ => L r
    | ⟨Sum.inr (Sum.inr r), _⟩ => U r
  have htight_eq : ∀ i : tightIdx,
      ∑ c : C, ((augmentId M (rowMap i) c : ℤ) : ℝ) * xStar c = (rhsInt i : ℝ) := by
    rintro ⟨((c₀ | c₀) | (r₀ | r₀)), hi⟩
    · have h := (Finset.mem_filter.mp hi).2
      dsimp only [val, rhs] at h
      simp only [rowMap, rhsInt, augmentId, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      linarith
    · have h := (Finset.mem_filter.mp hi).2
      dsimp only [val, rhs] at h
      simp only [rowMap, rhsInt, augmentId, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact h
    · have h := (Finset.mem_filter.mp hi).2
      dsimp only [val, rhs] at h
      simp only [rowMap, rhsInt, augmentId]
      linarith
    · have h := (Finset.mem_filter.mp hi).2
      dsimp only [val, rhs] at h
      simp only [rowMap, rhsInt, augmentId]
      exact h
  have hrow_ker : ∀ d : C → ℝ,
      (∀ i : tightIdx, ∑ c : C, ((augmentId M (rowMap i) c : ℤ) : ℝ) * d c = 0) → d = 0 := by
    intro d hd
    apply hker_tight
    intro α hα
    have hi := hd ⟨α, hα⟩
    rcases α with (c₀ | c₀) | (r₀ | r₀)
    · simp only [rowMap, augmentId, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
      simp [val, hi]
    · simp only [rowMap, augmentId, Int.cast_ite, Int.cast_one, Int.cast_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
      simp [val, hi]
    · simp only [rowMap, augmentId] at hi
      simp [val, hi]
    · simp only [rowMap, augmentId] at hi
      simp [val, hi]
  -- Extract a nonsingular `|C| × |C|` square submatrix `B_int` of `augmentId M`.
  obtain ⟨f, hdet_real_ne⟩ := exists_nonsingular_row_subset
    (fun (i : tightIdx) (c : C) => ((augmentId M (rowMap i) c : ℤ) : ℝ)) hrow_ker
  let e : Fin (Fintype.card C) ≃ C := (Fintype.equivFin C).symm
  let B_int : Matrix (Fin (Fintype.card C)) (Fin (Fintype.card C)) ℤ :=
    (augmentId M).submatrix (rowMap ∘ f) e
  have hB_map : B_int.map (Int.cast : ℤ → ℝ) =
      Matrix.of (fun k j => ((augmentId M (rowMap (f k)) (e j) : ℤ) : ℝ)) := by
    ext k j; simp [B_int]
  have hdet_int_ne : B_int.det ≠ 0 := by
    intro h0
    apply hdet_real_ne
    rw [← hB_map]
    change ((Int.castRingHom ℝ).mapMatrix B_int).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  have hdet_tu : B_int.det ∈ ({-1, 0, 1} : Set ℤ) := hM.augment_id _ _ _
  have hdet_pm : B_int.det = -1 ∨ B_int.det = 1 := by
    have := (mem_pm_one_zero_iff B_int.det).mp hdet_tu
    tauto
  -- Cramer's rule over `ℤ`: `B_int.det • (xStar ∘ e) = B_int.adjugate *ᵥ (rhsInt ∘ f)`.
  let b_int : Fin (Fintype.card C) → ℤ := fun k => rhsInt (f k)
  let z_fin : Fin (Fintype.card C) → ℤ := fun j =>
    B_int.det * ∑ k : Fin (Fintype.card C), B_int.adjugate j k * b_int k
  have hxStar_eq_z : ∀ j : Fin (Fintype.card C), xStar (e j) = (z_fin j : ℝ) := by
    intro j
    have hBx : ∀ k : Fin (Fintype.card C),
        ∑ l : Fin (Fintype.card C), (B_int k l : ℝ) * xStar (e l) = (b_int k : ℝ) := by
      intro k
      have h1 := htight_eq (f k)
      rw [← Equiv.sum_comp e] at h1
      simpa [B_int, b_int] using h1
    have hmul : (B_int.det : ℝ) * xStar (e j) =
        ∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by
      calc (B_int.det : ℝ) * xStar (e j)
          = ∑ l : Fin (Fintype.card C), (if j = l then (B_int.det : ℝ) else 0) * xStar (e l) := by
              rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl])
                (fun h => absurd (Finset.mem_univ j) h)]
              simp
        _ = ∑ l : Fin (Fintype.card C),
              (∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) * (B_int k l : ℝ)) * xStar (e l) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hadj := congrFun (congrFun (Matrix.adjugate_mul B_int) j) l
              have hadjR : ∑ k, (B_int.adjugate j k : ℝ) * (B_int k l : ℝ) =
                  if j = l then (B_int.det : ℝ) else 0 := by
                have hcast := congrArg (Int.cast : ℤ → ℝ) hadj
                simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using hcast
              rw [hadjR]
        _ = ∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) *
              (∑ l : Fin (Fintype.card C), (B_int k l : ℝ) * xStar (e l)) := by
              simp_rw [Finset.sum_mul, mul_assoc]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k : Fin (Fintype.card C), (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by
              refine Finset.sum_congr rfl fun k _ => by rw [hBx k]
    have hsq : (B_int.det : ℝ) * (B_int.det : ℝ) = 1 := by
      rcases hdet_pm with h | h <;> rw [h] <;> norm_num
    calc xStar (e j)
        = (B_int.det : ℝ) * ((B_int.det : ℝ) * xStar (e j)) := by
            rw [← mul_assoc, hsq, one_mul]
      _ = (B_int.det : ℝ) * ∑ k, (B_int.adjugate j k : ℝ) * (b_int k : ℝ) := by rw [hmul]
      _ = (z_fin j : ℝ) := by simp [z_fin]
  let z : C → ℤ := fun c => z_fin (e.symm c)
  have hfun_eq : (fun c => (z c : ℝ)) = xStar := by
    funext c
    simpa [z] using (hxStar_eq_z (e.symm c)).symm
  refine ⟨z, hfun_eq ▸ hxStar_min.1, fun x hx => ?_⟩
  change obj (fun c => (z c : ℝ)) ≤ obj x
  rw [hfun_eq, hxStar_min.2]
  exact hx₀min hx

/-- **Ghouila-Houri Necessity Theorem (1962):**
Every finite totally unimodular matrix satisfies the equitable row-signing condition
(proved in 15 lines via `tu_box_polytope_exists_int_min` at `x = (1/2) 1_S`). -/
theorem hasEquitableRowSigning_of_isTotallyUnimodular {R C : Type*} [Fintype C]
    {M : Matrix R C ℤ} (hM : IsTotallyUnimodular M) :
    HasEquitableRowSigning M := by
  classical
  intro S _
  let MS : Matrix C {r : R // r ∈ S} ℤ := fun c r => M r.1 c
  have hMS : IsTotallyUnimodular MS :=
    (hM.submatrix Subtype.val id).transpose
  let colSum : C → ℤ := fun c => ∑ r : {r : R // r ∈ S}, M r.1 c
  let L : C → ℤ := fun c => colSum c / 2
  let U : C → ℤ := fun c => (colSum c + 1) / 2
  have hhalf : (fun _ : {r : R // r ∈ S} => (1 / 2 : ℝ)) ∈
      BoxPoly MS (fun _ => 0) (fun _ => 1) L U := by
    refine ⟨fun _ => by norm_num, fun c => ?_⟩
    have hsum : ∑ r : {r : R // r ∈ S}, (MS c r : ℝ) * (1 / 2 : ℝ) = (colSum c : ℝ) / 2 := by
      rw [← Finset.sum_mul]
      simp [MS, colSum, div_eq_mul_inv]
    rw [hsum]
    have hdiv : 2 * (colSum c / 2) ≤ colSum c ∧ colSum c ≤ 2 * (colSum c / 2) + 1 :=
      ⟨by omega, by omega⟩
    have hdiv2 : colSum c ≤ 2 * ((colSum c + 1) / 2) := by omega
    have h1 : (2 : ℝ) * (L c : ℝ) ≤ (colSum c : ℝ) := by exact_mod_cast hdiv.1
    have h2 : (colSum c : ℝ) ≤ (2 : ℝ) * (U c : ℝ) := by exact_mod_cast hdiv2
    constructor <;> linarith
  obtain ⟨z, hzP, _⟩ := tu_box_polytope_exists_int_min hMS (fun _ => 0) (fun _ => 1) L U
    (fun _ => 0) ⟨_, hhalf⟩
  let ε : R → ℤ := fun r => if h : r ∈ S then 2 * z ⟨r, h⟩ - 1 else 1
  refine ⟨ε, fun r hr => ?_, fun c => ?_⟩
  · have h01 : (0 : ℝ) ≤ (z ⟨r, hr⟩ : ℝ) ∧ (z ⟨r, hr⟩ : ℝ) ≤ 1 := by
      simpa using hzP.1 ⟨r, hr⟩
    have hz0 : 0 ≤ z ⟨r, hr⟩ := by exact_mod_cast h01.1
    have hz1 : z ⟨r, hr⟩ ≤ 1 := by exact_mod_cast h01.2
    simp only [ε, hr, dite_true]
    omega
  · have hrow := hzP.2 c
    have hsum_z : ∑ r : {r : R // r ∈ S}, (MS c r : ℝ) * (z r : ℝ) =
        ((∑ r : {r : R // r ∈ S}, z r * M r.1 c : ℤ) : ℝ) := by
      simp [MS, mul_comm]
    rw [hsum_z] at hrow
    have hLo : L c ≤ ∑ r : {r : R // r ∈ S}, z r * M r.1 c := by exact_mod_cast hrow.1
    have hHi : ∑ r : {r : R // r ∈ S}, z r * M r.1 c ≤ U c := by exact_mod_cast hrow.2
    have hsum_eps : ∑ r ∈ S, ε r * M r c =
        2 * (∑ r : {r : R // r ∈ S}, z r * M r.1 c) - colSum c := by
      have h1 : ∑ r ∈ S, ε r * M r c = ∑ r : {r : R // r ∈ S}, (2 * z r - 1) * M r.1 c := by
        rw [← Finset.sum_attach S]
        refine Finset.sum_congr rfl fun r _ => by simp [ε, r.2]
      rw [h1]
      dsimp only [colSum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hsum_eps, mem_pm_one_zero_iff]
    dsimp only [L, U] at hLo hHi
    omega

/-- **Full Ghouila-Houri Equivalence (1962)** for matrices with finite column index. -/
theorem isTotallyUnimodular_iff_equitableRowSigning {R C : Type*} [Fintype C] (M : Matrix R C ℤ) :
    IsTotallyUnimodular M ↔ HasEquitableRowSigning M :=
  ⟨hasEquitableRowSigning_of_isTotallyUnimodular, isTotallyUnimodular_of_equitableRowSigning⟩

/-! ### Packing–Covering Definitions, Hahn–Banach Strong LP Duality & Quadruple TU Minimax -/

/-- Integer covering feasibility: `x : C → ℕ` with `M x ≥ w`. -/
def IsIntCover {R C : Type*} [Fintype C] (M : Matrix R C ℤ) (w : R → ℕ) (x : C → ℕ) : Prop :=
  ∀ r : R, (w r : ℤ) ≤ ∑ c : C, M r c * (x c : ℤ)

/-- Fractional covering feasibility: `x : C → ℝ`, `x ≥ 0`, `M x ≥ w`. -/
def IsFracCover {R C : Type*} [Fintype C] (M : Matrix R C ℤ) (w : R → ℕ) (x : C → ℝ) : Prop :=
  (∀ c : C, 0 ≤ x c) ∧ ∀ r : R, (w r : ℝ) ≤ ∑ c : C, (M r c : ℝ) * x c

/-- Integer packing feasibility: `y : R → ℕ` with `Mᵀ y ≤ c`. -/
def IsIntPacking {R C : Type*} [Fintype R] (M : Matrix R C ℤ) (c : C → ℕ) (y : R → ℕ) : Prop :=
  ∀ j : C, ∑ r : R, M r j * (y r : ℤ) ≤ (c j : ℤ)

/-- Fractional packing feasibility: `y : R → ℝ`, `y ≥ 0`, `Mᵀ y ≤ c`. -/
def IsFracPacking {R C : Type*} [Fintype R] (M : Matrix R C ℤ) (c : C → ℕ) (y : R → ℝ) : Prop :=
  (∀ r : R, 0 ≤ y r) ∧ ∀ j : C, ∑ r : R, (M r j : ℝ) * y r ≤ (c j : ℝ)

/-- Minimum weighted integer cover value `τ_M(c, w)`. -/
noncomputable def tauInt {R C : Type*} [Fintype C] (M : Matrix R C ℤ)
    (c : C → ℕ) (w : R → ℕ) : ℕ :=
  sInf {v : ℕ | ∃ x : C → ℕ, IsIntCover M w x ∧ ∑ j : C, c j * x j = v}

/-- Minimum weighted fractional cover value `τ*_M(c, w)`. -/
noncomputable def tauStar {R C : Type*} [Fintype C] (M : Matrix R C ℤ)
    (c : C → ℕ) (w : R → ℕ) : ℝ :=
  sInf {v : ℝ | ∃ x : C → ℝ, IsFracCover M w x ∧ ∑ j : C, (c j : ℝ) * x j = v}

/-- Maximum weighted fractional packing value `ν*_M(c, w)`. -/
noncomputable def nuStar {R C : Type*} [Fintype R] (M : Matrix R C ℤ)
    (c : C → ℕ) (w : R → ℕ) : ℝ :=
  sSup {v : ℝ | ∃ y : R → ℝ, IsFracPacking M c y ∧ ∑ r : R, (w r : ℝ) * y r = v}

/-- Maximum weighted integer packing value `ν_M(c, w)`. -/
noncomputable def nuInt {R C : Type*} [Fintype R] (M : Matrix R C ℤ)
    (c : C → ℕ) (w : R → ℕ) : ℕ :=
  sSup {v : ℕ | ∃ y : R → ℕ, IsIntPacking M c y ∧ ∑ r : R, w r * y r = v}

/-- Weak packing–covering duality for arbitrary fractional packing and cover. -/
theorem weak_packing_covering_le {R C : Type*} [Fintype R] [Fintype C]
    {M : Matrix R C ℤ} {c : C → ℕ} {w : R → ℕ}
    {x : C → ℝ} {y : R → ℝ} (hx : IsFracCover M w x) (hy : IsFracPacking M c y) :
    ∑ r : R, (w r : ℝ) * y r ≤ ∑ j : C, (c j : ℝ) * x j := by
  calc ∑ r : R, (w r : ℝ) * y r
      ≤ ∑ r : R, (∑ j : C, (M r j : ℝ) * x j) * y r :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hx.2 r) (hy.1 r)
    _ = ∑ j : C, (∑ r : R, (M r j : ℝ) * y r) * x j := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ∑ j : C, (c j : ℝ) * x j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hy.2 j) (hx.1 j)

theorem isFracCover_of_isIntCover {R C : Type*} [Fintype C]
    {M : Matrix R C ℤ} {w : R → ℕ} {x : C → ℕ} (hx : IsIntCover M w x) :
    IsFracCover M w (fun j => (x j : ℝ)) := by
  refine ⟨fun j => Nat.cast_nonneg _, fun r => ?_⟩
  have h := hx r
  have hR : ((w r : ℤ) : ℝ) ≤ ((∑ j : C, M r j * (x j : ℤ) : ℤ) : ℝ) := by exact_mod_cast h
  simpa using hR

theorem isFracPacking_of_isIntPacking {R C : Type*} [Fintype R]
    {M : Matrix R C ℤ} {c : C → ℕ} {y : R → ℕ} (hy : IsIntPacking M c y) :
    IsFracPacking M c (fun r => (y r : ℝ)) := by
  refine ⟨fun r => Nat.cast_nonneg _, fun j => ?_⟩
  have h := hy j
  have hR : ((∑ r : R, M r j * (y r : ℤ) : ℤ) : ℝ) ≤ ((c j : ℤ) : ℝ) := by exact_mod_cast h
  simpa using hR

/-- **Strong LP Packing–Covering Duality (`τ* = ν*`):**
For any finite nonnegative integer matrix `M : Matrix R C ℤ` and integer weights `(c, w)`
with covering feasibility `∀ r, 0 < w r → ∃ j, 1 ≤ M r j`, `tauStar M c w = nuStar M c w`.
Proved self-containedly via `geometric_hahn_banach_compact_closed` and compact-box limits. -/
theorem lp_packing_covering_duality {R C : Type*} [Fintype R] [Fintype C]
    {M : Matrix R C ℤ} (hM_nn : ∀ r j, 0 ≤ M r j)
    (c : C → ℕ) (w : R → ℕ)
    (hfeas : ∀ r : R, 0 < w r → ∃ j : C, 1 ≤ M r j) :
    tauStar M c w = nuStar M c w := by
  classical
  -- Primal feasibility: setting `x j = ∑ r, w r` covers every row with `w r > 0`.
  let W_max : ℕ := (∑ r : R, w r) + 1
  have hprimal_ex : ∃ x : C → ℝ, IsFracCover M w x := by
    refine ⟨fun _ => (W_max : ℝ), fun _ => Nat.cast_nonneg _, fun r => ?_⟩
    by_cases hw : 0 < w r
    · obtain ⟨j₀, hj₀⟩ := hfeas r hw
      have hterm : (M r j₀ : ℝ) * (W_max : ℝ) ≤ ∑ j : C, (M r j : ℝ) * (W_max : ℝ) :=
        Finset.single_le_sum (f := fun j : C => (M r j : ℝ) * (W_max : ℝ))
          (fun j _ => mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j)
          (Nat.cast_nonneg _)) (Finset.mem_univ j₀)
      have h1 : (1 : ℝ) ≤ (M r j₀ : ℝ) := by exact_mod_cast hj₀
      have h2 : (w r : ℝ) ≤ (W_max : ℝ) := by
        have : w r ≤ W_max := by
          have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
          omega
        exact_mod_cast this
      nlinarith [Nat.cast_nonneg (α := ℝ) W_max]
    · have hw0 : w r = 0 := Nat.eq_zero_of_not_pos hw
      rw [hw0, Nat.cast_zero]
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (by exact_mod_cast hM_nn r j) (Nat.cast_nonneg _)
  have hdual_ex : ∃ y : R → ℝ, IsFracPacking M c y :=
    ⟨fun _ => 0, fun _ => le_rfl, fun j => by simp⟩
  let S_cov : Set ℝ := {v : ℝ | ∃ x : C → ℝ, IsFracCover M w x ∧ ∑ j : C, (c j : ℝ) * x j = v}
  let S_pak : Set ℝ := {v : ℝ | ∃ y : R → ℝ, IsFracPacking M c y ∧ ∑ r : R, (w r : ℝ) * y r = v}
  have hScov_ne : S_cov.Nonempty := by
    obtain ⟨x, hx⟩ := hprimal_ex; exact ⟨_, x, hx, rfl⟩
  have hSpak_ne : S_pak.Nonempty := by
    obtain ⟨y, hy⟩ := hdual_ex; exact ⟨_, y, hy, rfl⟩
  have hScov_bdd : BddBelow S_cov :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 j)⟩
  have hSpak_bdd : BddAbove S_pak := by
    obtain ⟨x₀, hx₀⟩ := hprimal_ex
    exact ⟨∑ j : C, (c j : ℝ) * x₀ j, by rintro _ ⟨y, hy, rfl⟩; exact weak_packing_covering_le hx₀ hy⟩
  have hnu_nn : 0 ≤ nuStar M c w := by
    refine le_csSup hSpak_bdd ⟨fun _ => 0, ⟨fun _ => le_rfl, fun j => by simp⟩, by simp⟩
  -- Weak duality: `nuStar ≤ tauStar`.
  have hweak : nuStar M c w ≤ tauStar M c w := by
    refine csSup_le hSpak_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    refine le_csInf hScov_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact weak_packing_covering_le hx hy
  -- Strong duality: for every `γ > nuStar`, `tauStar ≤ γ`.
  apply le_antisymm _ hweak
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set γ : ℝ := nuStar M c w + ε
  have hγ_gt : nuStar M c w < γ := by linarith
  have hγ_pos : 0 < γ := by linarith
  -- For every `n : ℕ`, separate the compact image of `[0, n + 1]^R` from the nonpositive orthant.
  have hstep : ∀ n : ℕ, ∃ x : C → ℝ,
      (∀ j : C, 0 ≤ x j ∧ x j ≤ (W_max : ℝ)) ∧
      (∑ j : C, (c j : ℝ) * x j ≤ γ) ∧
      (∀ r : R, (w r : ℝ) - γ / ((n : ℝ) + 1) ≤ ∑ j : C, (M r j : ℝ) * x j) := by
    intro n
    set Rn : ℝ := (n : ℝ) + 1
    have hRn_pos : 0 < Rn := by positivity
    let Qy : Set (R → ℝ) := Set.univ.pi (fun _ : R => Set.Icc (0 : ℝ) Rn)
    have hQy_comp : IsCompact Qy := isCompact_univ_pi fun _ => isCompact_Icc
    have hQy_conv : Convex ℝ Qy := convex_pi fun _ _ => convex_Icc 0 Rn
    let Φ : (R → ℝ) → (C → ℝ) × ℝ :=
      fun y => (fun j => (∑ r : R, (M r j : ℝ) * y r) - (c j : ℝ),
                γ - ∑ r : R, (w r : ℝ) * y r)
    have hΦ_cont : Continuous Φ := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_pi fun j =>
          (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r)).sub
            continuous_const
      · exact continuous_const.sub
          (continuous_finsetSum _ fun r _ => continuous_const.mul (continuous_apply r))
    have hK_comp : IsCompact (Φ '' Qy) := hQy_comp.image hΦ_cont
    have hK_conv : Convex ℝ (Φ '' Qy) := by
      rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
      refine ⟨a • y₁ + b • y₂, hQy_conv hy₁ hy₂ ha hb hab, ?_⟩
      ext j
      · simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_fst, Prod.fst_add]
        have hsum : ∑ r, (M r j : ℝ) * (a * y₁ r + b * y₂ r) =
            a * ∑ r, (M r j : ℝ) * y₁ r + b * ∑ r, (M r j : ℝ) * y₂ r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum]
        calc a * ∑ r, (M r j : ℝ) * y₁ r + b * ∑ r, (M r j : ℝ) * y₂ r - (c j : ℝ)
            = a * ∑ r, (M r j : ℝ) * y₁ r + b * ∑ r, (M r j : ℝ) * y₂ r - (a + b) * (c j : ℝ) := by
                rw [hab, one_mul]
          _ = a * ((∑ r, (M r j : ℝ) * y₁ r) - (c j : ℝ)) +
              b * ((∑ r, (M r j : ℝ) * y₂ r) - (c j : ℝ)) := by ring
      · simp only [Φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.smul_snd, Prod.snd_add]
        have hsum : ∑ r, (w r : ℝ) * (a * y₁ r + b * y₂ r) =
            a * ∑ r, (w r : ℝ) * y₁ r + b * ∑ r, (w r : ℝ) * y₂ r := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsum]
        calc γ - (a * ∑ r, (w r : ℝ) * y₁ r + b * ∑ r, (w r : ℝ) * y₂ r)
            = (a + b) * γ - (a * ∑ r, (w r : ℝ) * y₁ r + b * ∑ r, (w r : ℝ) * y₂ r) := by
                rw [hab, one_mul]
          _ = a * (γ - ∑ r, (w r : ℝ) * y₁ r) + b * (γ - ∑ r, (w r : ℝ) * y₂ r) := by ring
    let Orth : Set ((C → ℝ) × ℝ) := {p | (∀ j : C, p.1 j ≤ 0) ∧ p.2 ≤ 0}
    have hO_closed : IsClosed Orth := by
      have : Orth = (⋂ j : C, {p : (C → ℝ) × ℝ | p.1 j ≤ 0}) ∩
          {p : (C → ℝ) × ℝ | p.2 ≤ 0} := by
        ext p; simp [Orth]
      rw [this]
      exact (isClosed_iInter fun j =>
        isClosed_le ((continuous_apply j).comp continuous_fst) continuous_const).inter
        (isClosed_le continuous_snd continuous_const)
    have hO_conv : Convex ℝ Orth := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb _
      refine ⟨fun j => ?_, ?_⟩
      · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hp₁.1 j, hp₂.1 j]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        nlinarith [hp₁.2, hp₂.2]
    have hdisj : Disjoint (Φ '' Qy) Orth := by
      rw [Set.disjoint_left]
      rintro _ ⟨y, hyQy, rfl⟩ hO
      have hy_pak : IsFracPacking M c y :=
        ⟨fun r => (hyQy r (Set.mem_univ r)).1, fun j => by linarith [hO.1 j]⟩
      have hval_le : ∑ r : R, (w r : ℝ) * y r ≤ nuStar M c w :=
        le_csSup hSpak_bdd ⟨y, hy_pak, rfl⟩
      linarith [hO.2]
    -- Apply Hahn–Banach separation between compact convex `Φ '' Qy` and closed convex `Orth`.
    obtain ⟨f, u, v, hfK, huv, hfO⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hO_conv hO_closed hdisj
    -- Negate so `g = -f` satisfies `g < -v` on `Orth` and `-u < g` on `Φ '' Qy`.
    let x_raw : C → ℝ := fun j => -(f (Pi.single j 1, 0))
    let β : ℝ := -(f (0, 1))
    have hf_decomp : ∀ p : (C → ℝ) × ℝ, -(f p) = (∑ j : C, x_raw j * p.1 j) + β * p.2 := by
      intro ⟨p1, p2⟩
      have hp : (p1, p2) = (∑ j : C, p1 j • (Pi.single j (1 : ℝ), (0 : ℝ))) + p2 • ((0 : C → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · ext j
          simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Pi.add_apply, Pi.smul_apply,
            Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Finset.sum_apply, Pi.single_apply,
            mul_ite, mul_one]
          simp
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      conv_lhs => rw [hp]
      rw [map_add, map_sum]
      simp only [map_smul, smul_eq_mul, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by dsimp only [x_raw]; ring
      · dsimp only [β]; ring
    have h0_mem : ((0 : C → ℝ), (0 : ℝ)) ∈ Orth := ⟨fun _ => le_rfl, le_rfl⟩
    have hv_neg : v < 0 := by
      have h := hfO _ h0_mem
      have h0 : f ((0 : C → ℝ), (0 : ℝ)) = 0 := map_zero f
      linarith
    have hu_neg : u < 0 := lt_trans huv hv_neg
    -- From `Orth`, `x_raw j ≥ 0` and `β ≥ 0`.
    have hx_raw_nn : ∀ j : C, 0 ≤ x_raw j := by
      intro j
      by_contra hlt
      have hneg : x_raw j < 0 := not_le.mp hlt
      let t : ℝ := (-v + 1) / (-x_raw j)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      let p : (C → ℝ) × ℝ := (Pi.single j (-t), 0)
      have hpO : p ∈ Orth := by
        refine ⟨fun j' => ?_, le_rfl⟩
        dsimp only [p]
        by_cases hjj : j' = j
        · subst hjj; simp [le_of_lt ht_pos]
        · simp [Pi.single_eq_of_ne hjj]
      have hfp := hfO p hpO
      have hgp := hf_decomp p
      have hsum : ∑ j' : C, x_raw j' * p.1 j' = x_raw j * (-t) := by
        rw [Finset.sum_eq_single j (fun j' _ hne => by simp [p, Pi.single_eq_of_ne hne])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp [p]
      rw [hsum] at hgp
      have hval : x_raw j * (-t) = -v + 1 := by
        dsimp only [t]
        have : x_raw j * (-((-v + 1) / (-x_raw j))) = ((-x_raw j) * ((-v + 1) / (-x_raw j))) := by ring
        rw [this, mul_div_cancel₀ _ (by linarith)]
      linarith
    have hβ_nn : 0 ≤ β := by
      by_contra hlt
      have hneg : β < 0 := not_le.mp hlt
      let t : ℝ := (-v + 1) / (-β)
      have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
      let p : (C → ℝ) × ℝ := (0, -t)
      have hpO : p ∈ Orth := ⟨fun _ => le_rfl, neg_nonpos.mpr (le_of_lt ht_pos)⟩
      have hfp := hfO p hpO
      have hgp := hf_decomp p
      have hval : β * (-t) = -v + 1 := by
        dsimp only [t]
        have : β * (-((-v + 1) / (-β))) = (-β) * ((-v + 1) / (-β)) := by ring
        rw [this, mul_div_cancel₀ _ (by linarith)]
      have hsum0 : ∑ j' : C, x_raw j' * p.1 j' = 0 :=
        Finset.sum_eq_zero fun j' _ => by change x_raw j' * (0 : C → ℝ) j' = 0; simp
      rw [hsum0, zero_add] at hgp
      linarith
    -- For every `y ∈ Qy`, `0 < -u < -(f (Φ y))`.
    have hg_pos : ∀ y ∈ Qy,
        0 < (β * γ - ∑ j : C, (c j : ℝ) * x_raw j) +
            ∑ r : R, ((∑ j : C, (M r j : ℝ) * x_raw j) - β * (w r : ℝ)) * y r := by
      intro y hy
      have h1 : f (Φ y) < u := hfK (Φ y) ⟨y, hy, rfl⟩
      have h2 := hf_decomp (Φ y)
      have hrew : (∑ j : C, x_raw j * ((∑ r : R, (M r j : ℝ) * y r) - (c j : ℝ))) +
            β * (γ - ∑ r : R, (w r : ℝ) * y r) =
          (β * γ - ∑ j : C, (c j : ℝ) * x_raw j) +
            ∑ r : R, ((∑ j : C, (M r j : ℝ) * x_raw j) - β * (w r : ℝ)) * y r := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        have hswap : ∑ j : C, ∑ r : R, x_raw j * ((M r j : ℝ) * y r) =
            ∑ r : R, ∑ j : C, (M r j : ℝ) * x_raw j * y r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hswap]
        have hsub_r : ∑ r : R, ((∑ j : C, (M r j : ℝ) * x_raw j) - β * (w r : ℝ)) * y r =
            (∑ r : R, ∑ j : C, (M r j : ℝ) * x_raw j * y r) -
            ∑ r : R, β * ((w r : ℝ) * y r) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [hsub_r]
        have hcomm : ∑ j : C, x_raw j * (c j : ℝ) = ∑ j : C, (c j : ℝ) * x_raw j :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hcomm]
        ring
      dsimp only [Φ] at h2
      linarith
    -- Plug in `y = 0 ∈ Qy` to deduce `β > 0` and `c · x_raw / β < γ`.
    have h0Qy : (0 : R → ℝ) ∈ Qy := fun _ _ => ⟨le_rfl, le_of_lt hRn_pos⟩
    have hβ_gamma : 0 < β * γ - ∑ j : C, (c j : ℝ) * x_raw j := by
      simpa using hg_pos 0 h0Qy
    have hcx_nn : 0 ≤ ∑ j : C, (c j : ℝ) * x_raw j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hx_raw_nn j)
    have hβ_pos : 0 < β := by
      by_contra hle
      have h0 : β = 0 := le_antisymm (not_lt.mp hle) hβ_nn
      rw [h0, zero_mul] at hβ_gamma
      linarith
    let x' : C → ℝ := fun j => x_raw j / β
    have hx'_nn : ∀ j, 0 ≤ x' j := fun j => div_nonneg (hx_raw_nn j) (le_of_lt hβ_pos)
    have hx'_cost : ∑ j : C, (c j : ℝ) * x' j ≤ γ := by
      have h1 : ∑ j : C, (c j : ℝ) * x' j = (∑ j : C, (c j : ℝ) * x_raw j) / β := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [x']; ring
      rw [h1, div_le_iff₀ hβ_pos]
      linarith
    have hx'_row : ∀ r : R, (w r : ℝ) - γ / Rn ≤ ∑ j : C, (M r j : ℝ) * x' j := by
      intro r
      let er : R → ℝ := Pi.single r Rn
      have herQy : er ∈ Qy := fun r' _ => by
        dsimp only [er]
        by_cases hrr : r' = r
        · subst hrr; simp [le_of_lt hRn_pos]
        · simp [Pi.single_eq_of_ne hrr, le_of_lt hRn_pos]
      have hpos := hg_pos er herQy
      have hsum_er : ∑ r' : R, ((∑ j : C, (M r' j : ℝ) * x_raw j) - β * (w r' : ℝ)) * er r' =
          ((∑ j : C, (M r j : ℝ) * x_raw j) - β * (w r : ℝ)) * Rn := by
        rw [Finset.sum_eq_single r (fun r' _ hne => by simp [er, Pi.single_eq_of_ne hne])
          (fun h => absurd (Finset.mem_univ r) h)]
        simp [er]
      rw [hsum_er] at hpos
      have hM_eq : ∑ j : C, (M r j : ℝ) * x' j = (∑ j : C, (M r j : ℝ) * x_raw j) / β := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by dsimp only [x']; ring
      rw [hM_eq]
      have hdiv_β : 0 < γ + ((∑ j : C, (M r j : ℝ) * x_raw j) / β - (w r : ℝ)) * Rn := by
        have hstep1 : 0 < β * γ + ((∑ j : C, (M r j : ℝ) * x_raw j) - β * (w r : ℝ)) * Rn := by
          linarith
        have hstep2 : (β * γ + ((∑ j : C, (M r j : ℝ) * x_raw j) - β * (w r : ℝ)) * Rn) / β =
            γ + ((∑ j : C, (M r j : ℝ) * x_raw j) / β - (w r : ℝ)) * Rn := by
          field_simp [ne_of_gt hβ_pos]
        rw [← hstep2]
        exact div_pos hstep1 hβ_pos
      have h3 : (w r : ℝ) - (∑ j : C, (M r j : ℝ) * x_raw j) / β < γ / Rn := by
        rw [lt_div_iff₀ hRn_pos]
        linarith
      linarith
    -- Clamp `x'` into the compact box `[0, W_max]^C` without violating cost or row bounds!
    let xClamp : C → ℝ := fun j => min (x' j) (W_max : ℝ)
    refine ⟨xClamp, fun j => ⟨le_min (hx'_nn j) (Nat.cast_nonneg _), min_le_right _ _⟩, ?_, ?_⟩
    · calc ∑ j : C, (c j : ℝ) * xClamp j
          ≤ ∑ j : C, (c j : ℝ) * x' j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
        _ ≤ γ := hx'_cost
    · intro r
      by_cases hex_big : ∃ j : C, 1 ≤ M r j ∧ (W_max : ℝ) ≤ x' j
      · obtain ⟨j₀, hj₀, hbig⟩ := hex_big
        have h1 : (M r j₀ : ℝ) * xClamp j₀ ≤ ∑ j : C, (M r j : ℝ) * xClamp j :=
          Finset.single_le_sum (f := fun j : C => (M r j : ℝ) * xClamp j)
            (fun j _ => mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j)
            (le_min (hx'_nn j) (Nat.cast_nonneg _))) (Finset.mem_univ j₀)
        have hclamp : xClamp j₀ = (W_max : ℝ) := min_eq_right hbig
        have hM1 : (1 : ℝ) ≤ (M r j₀ : ℝ) := by exact_mod_cast hj₀
        have hw_le : (w r : ℝ) ≤ (W_max : ℝ) := by
          have : w r ≤ W_max := by
            have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            omega
          exact_mod_cast this
        have hdiv_nn : 0 ≤ γ / Rn := div_nonneg (le_of_lt hγ_pos) (le_of_lt hRn_pos)
        rw [hclamp] at h1
        nlinarith [Nat.cast_nonneg (α := ℝ) W_max]
      · push Not at hex_big
        have hEq : ∑ j : C, (M r j : ℝ) * xClamp j = ∑ j : C, (M r j : ℝ) * x' j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hM0 : M r j = 0
          · simp [hM0]
          · have hM1 : 1 ≤ M r j := by have := hM_nn r j; omega
            have hlt : x' j < (W_max : ℝ) := hex_big j hM1
            simp [xClamp, min_eq_left (le_of_lt hlt)]
        rw [hEq]
        exact hx'_row r
  -- Extract convergent subsequence from the compact box `[0, W_max]^C`.
  choose seq hseq_box hseq_cost hseq_row using hstep
  have hbox_comp : IsCompact (Set.univ.pi fun _ : C => Set.Icc (0 : ℝ) (W_max : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨xStar, hxStar_box, φ, hφ_mono, hφ_tend⟩ :=
    hbox_comp.tendsto_subseq (fun n c _ => hseq_box n c)
  have hxStar_cov : IsFracCover M w xStar := by
    refine ⟨fun c => (hxStar_box c (Set.mem_univ c)).1, fun r => ?_⟩
    have hL : Filter.Tendsto (fun n : ℕ => (w r : ℝ) - γ / ((φ n : ℝ) + 1))
        Filter.atTop (nhds ((w r : ℝ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have hdiv0 : Filter.Tendsto (fun n : ℕ => γ / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact hdiv0.comp hφ_mono.tendsto_atTop
    have hR : Filter.Tendsto (fun n : ℕ => ∑ j : C, (M r j : ℝ) * seq (φ n) j)
        Filter.atTop (nhds (∑ j : C, (M r j : ℝ) * xStar j)) :=
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j)).continuousAt.tendsto.comp hφ_tend
    have hle := le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun n => hseq_row (φ n) r)
    simpa using hle
  have hxStar_cost : ∑ j : C, (c j : ℝ) * xStar j ≤ γ := by
    have hL : Filter.Tendsto (fun n : ℕ => ∑ j : C, (c j : ℝ) * seq (φ n) j)
        Filter.atTop (nhds (∑ j : C, (c j : ℝ) * xStar j)) :=
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul (continuous_apply j)).continuousAt.tendsto.comp hφ_tend
    exact le_of_tendsto hL (Filter.Eventually.of_forall fun n => hseq_cost (φ n))
  exact (csInf_le hScov_bdd ⟨xStar, hxStar_cov, rfl⟩).trans hxStar_cost

/-- **Quadruple TU Integral Packing–Covering Minimax Theorem:**
For any finite nonnegative totally unimodular matrix `M : Matrix R C ℤ` and integer weights
`c : C → ℕ`, `w : R → ℕ` (with covering feasibility `∀ r, 0 < w r → ∃ j, M r j = 1`),
there exist an optimal integer cover `x* : C → ℕ` and an optimal integer packing `y* : R → ℕ`
achieving exact equality, and:
`tauInt M c w = tauStar M c w = nuStar M c w = nuInt M c w`. -/
theorem tu_integral_packing_covering {R C : Type*} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C]
    {M : Matrix R C ℤ} (hM : IsTotallyUnimodular M) (hM_nn : ∀ r j, 0 ≤ M r j)
    (c : C → ℕ) (w : R → ℕ)
    (hfeas : ∀ r : R, 0 < w r → ∃ j : C, M r j = 1) :
    (∃ (x : C → ℕ) (y : R → ℕ),
      IsIntCover M w x ∧ IsIntPacking M c y ∧ ∑ j : C, c j * x j = ∑ r : R, w r * y r) ∧
    (tauInt M c w : ℝ) = tauStar M c w ∧
    tauStar M c w = nuStar M c w ∧
    nuStar M c w = (nuInt M c w : ℝ) := by
  have hM_le1 : ∀ r j, M r j ≤ 1 := fun r j => by
    have := (mem_pm_one_zero_iff (M r j)).mp (hM.entry_mem r j)
    rcases this with h | h | h <;> omega
  have hfeas' : ∀ r : R, 0 < w r → ∃ j : C, 1 ≤ M r j := fun r hr => by
    obtain ⟨j, hj⟩ := hfeas r hr; exact ⟨j, by omega⟩
  have hLP : tauStar M c w = nuStar M c w := lp_packing_covering_duality hM_nn c w hfeas'
  -- Step 1: Primal integer attainment on the compact TU box `0 ≤ x_j ≤ W_max, w_r ≤ (Mx)_r ≤ |C|*W_max`.
  let W_max : ℕ := (∑ r : R, w r) + 1
  let U_row : ℤ := (Fintype.card C : ℤ) * (W_max : ℤ)
  have hP_box_ne : (BoxPoly M (fun _ => 0) (fun _ => (W_max : ℤ))
      (fun r => (w r : ℤ)) (fun _ => U_row)).Nonempty := by
    refine ⟨fun _ => (W_max : ℝ), fun _ => ⟨by simp, by simp⟩, fun r => ⟨?_, ?_⟩⟩
    · by_cases hw : 0 < w r
      · obtain ⟨j₀, hj₀⟩ := hfeas r hw
        have h1 : (M r j₀ : ℝ) * (W_max : ℝ) ≤ ∑ j : C, (M r j : ℝ) * (W_max : ℝ) :=
          Finset.single_le_sum (f := fun j : C => (M r j : ℝ) * (W_max : ℝ))
            (fun j _ => mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j)
            (Nat.cast_nonneg _)) (Finset.mem_univ j₀)
        have h2 : (w r : ℝ) ≤ (W_max : ℝ) := by
          have : w r ≤ W_max := by
            have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
            omega
          exact_mod_cast this
        rw [hj₀, Int.cast_one, one_mul] at h1
        simpa using h2.trans h1
      · have hw0 : w r = 0 := Nat.eq_zero_of_not_pos hw
        simp only [hw0, Nat.cast_zero, Int.cast_zero]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j) (Nat.cast_nonneg _)
    · calc ∑ j : C, (M r j : ℝ) * (W_max : ℝ)
          ≤ ∑ _j : C, (1 : ℝ) * (W_max : ℝ) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hM_le1 r j)
              (Nat.cast_nonneg _)
        _ = (U_row : ℝ) := by simp [U_row]
  obtain ⟨zx, hzx_box, hzx_min⟩ := tu_box_polytope_exists_int_min hM
    (fun _ => 0) (fun _ => (W_max : ℤ)) (fun r => (w r : ℤ)) (fun _ => U_row)
    (fun j => (c j : ℝ)) hP_box_ne
  let xOpt : C → ℕ := fun j => (zx j).toNat
  have hzx_nn : ∀ j, 0 ≤ zx j := fun j => by
    have h0 : (0 : ℝ) ≤ (zx j : ℝ) := by simpa using (hzx_box.1 j).1
    exact_mod_cast h0
  have hxOpt_cast : ∀ j, (xOpt j : ℤ) = zx j := fun j => Int.toNat_of_nonneg (hzx_nn j)
  have hxOpt_cov : IsIntCover M w xOpt := fun r => by
    have hR := (hzx_box.2 r).1
    have hcast : ((∑ j : C, M r j * (xOpt j : ℤ) : ℤ) : ℝ) = ∑ j : C, (M r j : ℝ) * (zx j : ℝ) := by
      simp [hxOpt_cast]
    rw [← hcast] at hR
    exact_mod_cast hR
  have hxOpt_le_tauStar : (∑ j : C, (c j : ℝ) * (xOpt j : ℝ)) ≤ tauStar M c w := by
    have hScov_ne : {v : ℝ | ∃ x : C → ℝ, IsFracCover M w x ∧ ∑ j : C, (c j : ℝ) * x j = v}.Nonempty :=
      ⟨_, fun j => (xOpt j : ℝ), isFracCover_of_isIntCover hxOpt_cov, rfl⟩
    refine le_csInf hScov_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    -- Clamp `x` to `[0, W_max]^C`: stays in `BoxPoly` and decreases cost!
    let x' : C → ℝ := fun j => min (x j) (W_max : ℝ)
    have hx'_box : x' ∈ BoxPoly M (fun _ => 0) (fun _ => (W_max : ℤ))
        (fun r => (w r : ℤ)) (fun _ => U_row) := by
      refine ⟨fun j => ⟨by simp [x', hx.1 j], by simp [x']⟩, fun r => ⟨?_, ?_⟩⟩
      · by_cases hex : ∃ j : C, M r j = 1 ∧ (W_max : ℝ) ≤ x j
        · obtain ⟨j₀, hj₀, hbig⟩ := hex
          have h1 : (M r j₀ : ℝ) * x' j₀ ≤ ∑ j : C, (M r j : ℝ) * x' j :=
            Finset.single_le_sum (f := fun j : C => (M r j : ℝ) * x' j)
              (fun j _ => mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j)
              (le_min (hx.1 j) (Nat.cast_nonneg _))) (Finset.mem_univ j₀)
          have hw_le : (w r : ℝ) ≤ (W_max : ℝ) := by
            have : w r ≤ W_max := by
              have := Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              omega
            exact_mod_cast this
          have hx'0 : x' j₀ = (W_max : ℝ) := min_eq_right hbig
          rw [hj₀, Int.cast_one, one_mul, hx'0] at h1
          simpa using hw_le.trans h1
        · push Not at hex
          have hEq : ∑ j : C, (M r j : ℝ) * x' j = ∑ j : C, (M r j : ℝ) * x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have h01 : M r j = 0 ∨ M r j = 1 := by
              have := hM_nn r j; have := hM_le1 r j; omega
            rcases h01 with h0 | h1
            · simp [h0]
            · simp [x', min_eq_left (le_of_lt (hex j h1))]
          rw [hEq]
          simpa using hx.2 r
      · calc ∑ j : C, (M r j : ℝ) * x' j
            ≤ ∑ _j : C, (1 : ℝ) * (W_max : ℝ) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul (by exact_mod_cast hM_le1 r j) (min_le_right _ _)
                  (le_min (hx.1 j) (Nat.cast_nonneg _)) zero_le_one
          _ = (U_row : ℝ) := by simp [U_row]
    calc ∑ j : C, (c j : ℝ) * (xOpt j : ℝ)
        = ∑ j : C, (c j : ℝ) * (zx j : ℝ) := by
            refine Finset.sum_congr rfl fun j _ => by rw [← hxOpt_cast j, Int.cast_natCast]
      _ ≤ ∑ j : C, (c j : ℝ) * x' j := hzx_min x' hx'_box
      _ ≤ ∑ j : C, (c j : ℝ) * x j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
  -- Step 2: Dual integer attainment on the compact TU box for `Mᵀ` (minimizing `-w · y`).
  let C_max : ℕ := (∑ j : C, c j) + 1
  let u_y : R → ℤ := fun r => if ∃ j : C, M r j = 1 then (C_max : ℤ) else 0
  have hD_box_ne : (BoxPoly Mᵀ (fun _ => 0) u_y (fun _ => 0) (fun j => (c j : ℤ))).Nonempty := by
    refine ⟨fun _ => 0, fun r => ⟨by simp, ?_⟩, fun j => by simp⟩
    dsimp only [u_y]; split_ifs <;> positivity
  obtain ⟨zy, hzy_box, hzy_min⟩ := tu_box_polytope_exists_int_min hM.transpose
    (fun _ => 0) u_y (fun _ => 0) (fun j => (c j : ℤ)) (fun r => -(w r : ℝ)) hD_box_ne
  let yOpt : R → ℕ := fun r => (zy r).toNat
  have hzy_nn : ∀ r, 0 ≤ zy r := fun r => by
    have h0 : (0 : ℝ) ≤ (zy r : ℝ) := by simpa using (hzy_box.1 r).1
    exact_mod_cast h0
  have hyOpt_cast : ∀ r, (yOpt r : ℤ) = zy r := fun r => Int.toNat_of_nonneg (hzy_nn r)
  have hyOpt_pak : IsIntPacking M c yOpt := fun j => by
    have hR := (hzy_box.2 j).2
    have hcast : ((∑ r : R, M r j * (yOpt r : ℤ) : ℤ) : ℝ) = ∑ r : R, (Mᵀ j r : ℝ) * (zy r : ℝ) := by
      simp [hyOpt_cast]
    rw [← hcast] at hR
    exact_mod_cast hR
  have hnuStar_le_yOpt : nuStar M c w ≤ ∑ r : R, (w r : ℝ) * (yOpt r : ℝ) := by
    have hSpak_ne : {v : ℝ | ∃ y : R → ℝ, IsFracPacking M c y ∧ ∑ r : R, (w r : ℝ) * y r = v}.Nonempty :=
      ⟨_, fun r => (yOpt r : ℝ), isFracPacking_of_isIntPacking hyOpt_pak, rfl⟩
    refine csSup_le hSpak_ne ?_
    rintro _ ⟨y, hy, rfl⟩
    -- Zero out `y` on all-zero rows (which must have `w r = 0` by `hfeas`!):
    let y' : R → ℝ := fun r => if ∃ j : C, M r j = 1 then y r else 0
    have hy'_nn : ∀ r : R, 0 ≤ y' r := fun r => by
      dsimp only [y']; split_ifs; exact hy.1 r; exact le_rfl
    have hy'_box : y' ∈ BoxPoly Mᵀ (fun _ => 0) u_y (fun _ => 0) (fun j => (c j : ℤ)) := by
      refine ⟨fun r => ?_, fun j => ⟨?_, ?_⟩⟩
      · dsimp only [y', u_y]
        split_ifs with h
        · refine ⟨by simpa using hy.1 r, ?_⟩
          obtain ⟨j₀, hj₀⟩ := h
          have h1 : (M r j₀ : ℝ) * y r ≤ ∑ r' : R, (M r' j₀ : ℝ) * y r' :=
            Finset.single_le_sum (f := fun r' : R => (M r' j₀ : ℝ) * y r')
              (fun r' _ => mul_nonneg (show (0 : ℝ) ≤ (M r' j₀ : ℝ) from by exact_mod_cast hM_nn r' j₀) (hy.1 r'))
              (Finset.mem_univ r)
          have hc_le : (c j₀ : ℝ) ≤ (C_max : ℝ) := by
            have : c j₀ ≤ C_max := by
              have := Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
              omega
            exact_mod_cast this
          rw [hj₀, Int.cast_one, one_mul] at h1
          have hle := hy.2 j₀
          simp only [Int.cast_natCast]
          linarith
        · exact ⟨by simp, by simp⟩
      · simp only [Int.cast_zero]
        exact Finset.sum_nonneg fun r _ =>
          mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j) (hy'_nn r)
      · calc ∑ r : R, (Mᵀ j r : ℝ) * y' r
            ≤ ∑ r : R, (M r j : ℝ) * y r :=
              Finset.sum_le_sum fun r _ => by
                dsimp only [y', Matrix.transpose_apply]
                split_ifs
                · exact le_rfl
                · rw [mul_zero]; exact mul_nonneg (show (0 : ℝ) ≤ (M r j : ℝ) from by exact_mod_cast hM_nn r j) (hy.1 r)
          _ ≤ (c j : ℝ) := hy.2 j
          _ = ((c j : ℤ) : ℝ) := by simp
    have hwy_eq : ∑ r : R, (w r : ℝ) * y' r = ∑ r : R, (w r : ℝ) * y r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [y']
      split_ifs with h
      · rfl
      · have hw0 : w r = 0 := by
          by_contra hne
          exact h (hfeas r (Nat.pos_of_ne_zero hne))
        simp [hw0]
    have hmin := hzy_min y' hy'_box
    have hzy_eq : ∑ r : R, (-(w r : ℝ)) * (zy r : ℝ) = -(∑ r : R, (w r : ℝ) * (yOpt r : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => by
        rw [← hyOpt_cast r, Int.cast_natCast]; ring
    have hy'_eq : ∑ r : R, (-(w r : ℝ)) * y' r = -(∑ r : R, (w r : ℝ) * y' r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hzy_eq, hy'_eq, hwy_eq] at hmin
    linarith
  -- Step 3: Stitch all four values into exact equality!
  have hweak_opt : ∑ r : R, (w r : ℝ) * (yOpt r : ℝ) ≤ ∑ j : C, (c j : ℝ) * (xOpt j : ℝ) :=
    weak_packing_covering_le (isFracCover_of_isIntCover hxOpt_cov)
      (isFracPacking_of_isIntPacking hyOpt_pak)
  have hall_eq_R : ∑ j : C, (c j : ℝ) * (xOpt j : ℝ) = ∑ r : R, (w r : ℝ) * (yOpt r : ℝ) := by
    linarith
  have hall_eq_N : ∑ j : C, c j * xOpt j = ∑ r : R, w r * yOpt r := by
    have : ((∑ j : C, c j * xOpt j : ℕ) : ℝ) = ((∑ r : R, w r * yOpt r : ℕ) : ℝ) := by
      simpa using hall_eq_R
    exact_mod_cast this
  have htauInt_eq : tauInt M c w = ∑ j : C, c j * xOpt j := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨xOpt, hxOpt_cov, rfl⟩
    · refine le_csInf ⟨_, xOpt, hxOpt_cov, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : ∑ r : R, (w r : ℝ) * (yOpt r : ℝ) ≤ ∑ j : C, (c j : ℝ) * (x j : ℝ) :=
        weak_packing_covering_le (isFracCover_of_isIntCover hx)
          (isFracPacking_of_isIntPacking hyOpt_pak)
      rw [← hall_eq_R] at h1
      have h2 : ((∑ j : C, c j * xOpt j : ℕ) : ℝ) ≤ ((∑ j : C, c j * x j : ℕ) : ℝ) := by
        simpa using h1
      exact_mod_cast h2
  have hnuInt_eq : nuInt M c w = ∑ r : R, w r * yOpt r := by
    have hbdd_N : BddAbove {v : ℕ | ∃ y : R → ℕ, IsIntPacking M c y ∧ ∑ r : R, w r * y r = v} := by
      refine ⟨∑ j : C, c j * xOpt j, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ∑ r : R, (w r : ℝ) * (y r : ℝ) ≤ ∑ j : C, (c j : ℝ) * (xOpt j : ℝ) :=
        weak_packing_covering_le (isFracCover_of_isIntCover hxOpt_cov)
          (isFracPacking_of_isIntPacking hy)
      have h2 : ((∑ r : R, w r * y r : ℕ) : ℝ) ≤ ((∑ j : C, c j * xOpt j : ℕ) : ℝ) := by
        simpa using h1
      exact_mod_cast h2
    apply le_antisymm
    · refine csSup_le ⟨_, yOpt, hyOpt_pak, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 : ∑ r : R, (w r : ℝ) * (y r : ℝ) ≤ ∑ j : C, (c j : ℝ) * (xOpt j : ℝ) :=
        weak_packing_covering_le (isFracCover_of_isIntCover hxOpt_cov)
          (isFracPacking_of_isIntPacking hy)
      rw [hall_eq_R] at h1
      have h2 : ((∑ r : R, w r * y r : ℕ) : ℝ) ≤ ((∑ r : R, w r * yOpt r : ℕ) : ℝ) := by
        simpa using h1
      exact_mod_cast h2
    · exact le_csSup hbdd_N ⟨yOpt, hyOpt_pak, rfl⟩
  refine ⟨⟨xOpt, yOpt, hxOpt_cov, hyOpt_pak, hall_eq_N⟩, ?_, hLP, ?_⟩
  · rw [htauInt_eq]
    have : ((∑ j : C, c j * xOpt j : ℕ) : ℝ) = ∑ j : C, (c j : ℝ) * (xOpt j : ℝ) := by simp
    rw [this]
    linarith
  · rw [hnuInt_eq]
    have : ((∑ r : R, w r * yOpt r : ℕ) : ℝ) = ∑ r : R, (w r : ℝ) * (yOpt r : ℝ) := by simp
    rw [this]
    linarith

end TUIntegrality


/-! ## Section 5: Laminar Cut TU, Cross-Free Dicut TU, Two-Laminar TU & Network-Matrix TU -/

section NetworkAndCrossFreeTU

/-- A family of finite sets is **laminar** if every pair is nested or disjoint. -/
def IsLaminar {V : Type*} (ℱ : Finset (Finset V)) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W

/-- A family of finite subsets of `V` is **cross-free** if every pair is nested, disjoint, or
covers `Finset.univ`. -/
def IsCrossFree {V : Type*} [Fintype V] (ℱ : Finset (Finset V)) : Prop :=
  ∀ U ∈ ℱ, ∀ W ∈ ℱ, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W ∨ U ∪ W = Finset.univ

/-- Strict superset nesting depth of `U` in a laminar family `𝒮`. -/
noncomputable def laminarDepth {V : Type*} (𝒮 : Finset (Finset V)) (U : Finset V) : ℕ :=
  (𝒮.filter (fun W => U ⊂ W)).card

/-- Key laminar telescoping identity: for any laminar family `𝒮` and any vertex `v`,
`∑_{U ∈ 𝒮} (-1)^{depth_𝒮(U)} 1[v ∈ U] ∈ {0, 1}`. -/
theorem laminar_alternating_vertex_sum {V : Type*} (𝒮 : Finset (Finset V))
    (hlam : IsLaminar 𝒮) (v : V) :
    ∑ U ∈ 𝒮, (-1 : ℤ) ^ (laminarDepth 𝒮 U) * (if v ∈ U then 1 else 0) =
      if (𝒮.filter (fun U => v ∈ U)).card % 2 = 1 then 1 else 0 := by
  let C : Finset (Finset V) := 𝒮.filter (fun U => v ∈ U)
  have hrew : ∑ U ∈ 𝒮, (-1 : ℤ) ^ (laminarDepth 𝒮 U) * (if v ∈ U then 1 else 0) =
      ∑ U ∈ C, (-1 : ℤ) ^ (laminarDepth 𝒮 U) := by
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, C]
  rw [hrew]
  -- Every two distinct members of `C` both contain `v`, hence are strictly comparable by `⊂`.
  have htot : ∀ U ∈ C, ∀ W ∈ C, U ≠ W → U ⊂ W ∨ W ⊂ U := by
    intro U hU W hW hne
    rcases Finset.mem_filter.mp hU with ⟨hU𝒮, hvU⟩
    rcases Finset.mem_filter.mp hW with ⟨hW𝒮, hvW⟩
    rcases hlam U hU𝒮 W hW𝒮 with hsub | hsub | hdisj
    · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne.symm⟩)
    · exact False.elim (Finset.disjoint_left.mp hdisj hvU hvW)
  -- For any `U ∈ C`, `laminarDepth 𝒮 U = (C.filter (fun W => U ⊂ W)).card`.
  have hdepth_eq : ∀ U ∈ C, laminarDepth 𝒮 U = (C.filter (fun W => U ⊂ W)).card := by
    intro U hU
    dsimp only [laminarDepth]
    congr 1
    ext W
    simp only [Finset.mem_filter, C]
    constructor
    · rintro ⟨hW𝒮, hUW⟩
      exact ⟨⟨hW𝒮, hUW.1 (Finset.mem_filter.mp hU).2⟩, hUW⟩
    · rintro ⟨⟨hW𝒮, _⟩, hUW⟩
      exact ⟨hW𝒮, hUW⟩
  have hsum_C : ∑ U ∈ C, (-1 : ℤ) ^ (laminarDepth 𝒮 U) =
      ∑ U ∈ C, (-1 : ℤ) ^ ((C.filter (fun W => U ⊂ W)).card) :=
    Finset.sum_congr rfl fun U hU => by rw [hdepth_eq U hU]
  rw [hsum_C]
  -- Now prove the pure finite-chain sum `∑ U ∈ C, (-1)^{|{W ∈ C | U ⊂ W}|} = 1[|C| odd]` by induction on `C.card`!
  suffices hchain : ∀ (n : ℕ) (K : Finset (Finset V)), K.card = n →
      (∀ U ∈ K, ∀ W ∈ K, U ≠ W → U ⊂ W ∨ W ⊂ U) →
      ∑ U ∈ K, (-1 : ℤ) ^ ((K.filter (fun W => U ⊂ W)).card) =
        if K.card % 2 = 1 then 1 else 0 by
    exact hchain C.card C rfl htot
  intro n
  induction n with
  | zero =>
    intro K hK _
    rw [Finset.card_eq_zero.mp hK]
    simp
  | succ k ih =>
    intro K hK hKtot
    have hKne : K.Nonempty := Finset.card_pos.mp (by omega)
    -- Pick the unique maximum element `M ∈ K` (maximizing `card` in the chain!).
    obtain ⟨M, hMK, hMmax_card⟩ := K.exists_max_image Finset.card hKne
    have hMmax : ∀ U ∈ K, U ≠ M → U ⊂ M := by
      intro U hUK hne
      rcases hKtot U hUK M hMK hne with hUM | hMU
      · exact hUM
      · exfalso
        have hlt := Finset.card_lt_card hMU
        have hle := hMmax_card U hUK
        omega
    let K' := K.erase M
    have hK'_card : K'.card = k := by rw [Finset.card_erase_of_mem hMK, hK]; rfl
    have hK'_tot : ∀ U ∈ K', ∀ W ∈ K', U ≠ W → U ⊂ W ∨ W ⊂ U :=
      fun U hU W hW => hKtot U (Finset.mem_of_mem_erase hU) W (Finset.mem_of_mem_erase hW)
    have hM_depth0 : (K.filter (fun W => M ⊂ W)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro W hWK hMW
      exact absurd (Finset.card_lt_card hMW) (not_lt.mpr (hMmax_card W hWK))
    have hstep_depth : ∀ U ∈ K', (K.filter (fun W => U ⊂ W)).card =
        (K'.filter (fun W => U ⊂ W)).card + 1 := by
      intro U hU
      have hUM : U ⊂ M := hMmax U (Finset.mem_of_mem_erase hU) (Finset.ne_of_mem_erase hU)
      have hflt : K.filter (fun W => U ⊂ W) = insert M (K'.filter (fun W => U ⊂ W)) := by
        ext W
        simp only [Finset.mem_filter, Finset.mem_insert, K', Finset.mem_erase]
        constructor
        · rintro ⟨hWK, hUW⟩
          by_cases hWM : W = M
          · exact Or.inl hWM
          · exact Or.inr ⟨⟨hWM, hWK⟩, hUW⟩
        · rintro (rfl | ⟨⟨_, hWK⟩, hUW⟩)
          · exact ⟨hMK, hUM⟩
          · exact ⟨hWK, hUW⟩
      rw [hflt, Finset.card_insert_of_notMem (by simp [K'])]
    rw [← Finset.add_sum_erase K _ hMK, hM_depth0, pow_zero]
    have hK'_sum : ∑ U ∈ K', (-1 : ℤ) ^ ((K.filter (fun W => U ⊂ W)).card) =
        -(∑ U ∈ K', (-1 : ℤ) ^ ((K'.filter (fun W => U ⊂ W)).card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU => by
        rw [hstep_depth U hU, pow_succ]; ring
    rw [hK'_sum, ih K' hK'_card hK'_tot, hK, hK'_card]
    by_cases hpar : k % 2 = 1
    · have hpar2 : (k + 1) % 2 ≠ 1 := by omega
      simp [hpar, hpar2]
    · have hpar2 : (k + 1) % 2 = 1 := by omega
      simp [hpar, hpar2]

/-- **Laminar Signed-Cut Matrix TU:**
For any laminar family `ℱ` on `V` and arbitrary ordered arc family `arc : A → V × V`, the
signed cut incidence matrix `M U a = 1[head a ∈ U] - 1[tail a ∈ U]` satisfies Ghouila-Houri's
`HasEquitableRowSigning` and is therefore `IsTotallyUnimodular`. -/
noncomputable def laminarCutMatrix {V A : Type*} (ℱ : Finset (Finset V)) (arc : A → V × V) :
    Matrix {U : Finset V // U ∈ ℱ} A ℤ :=
  fun U a => (if (arc a).2 ∈ U.1 then 1 else 0) - (if (arc a).1 ∈ U.1 then 1 else 0)

theorem laminar_cut_matrix_equitableRowSigning {V A : Type*} (ℱ : Finset (Finset V))
    (hlam : IsLaminar ℱ) (arc : A → V × V) :
    HasEquitableRowSigning (laminarCutMatrix ℱ arc) := by
  intro S _
  let 𝒮 : Finset (Finset V) := S.image Subtype.val
  have h𝒮_lam : IsLaminar 𝒮 := fun U hU W hW => by
    rcases Finset.mem_image.mp hU with ⟨U', _, rfl⟩
    rcases Finset.mem_image.mp hW with ⟨W', _, rfl⟩
    exact hlam U'.1 U'.2 W'.1 W'.2
  refine ⟨fun U => (-1 : ℤ) ^ (laminarDepth 𝒮 U.1), fun U _ => ?_, fun a => ?_⟩
  · have hp := (mem_pm_one_zero_iff ((-1 : ℤ) ^ laminarDepth 𝒮 U.1)).mp
      (neg_one_pow_mem_pm_one_zero _)
    have hne : (-1 : ℤ) ^ laminarDepth 𝒮 U.1 ≠ 0 := by positivity
    rcases hp with h | h | h <;> simp [h] at hne ⊢
  · have hrew : ∑ U ∈ S, (-1 : ℤ) ^ (laminarDepth 𝒮 U.1) * laminarCutMatrix ℱ arc U a =
        (∑ U ∈ 𝒮, (-1 : ℤ) ^ (laminarDepth 𝒮 U) * (if (arc a).2 ∈ U then 1 else 0)) -
        (∑ U ∈ 𝒮, (-1 : ℤ) ^ (laminarDepth 𝒮 U) * (if (arc a).1 ∈ U then 1 else 0)) := by
      have hinj : ∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁.1 = U₂.1 → U₁ = U₂ := fun _ _ _ _ h => Subtype.ext h
      dsimp only [𝒮, laminarCutMatrix]
      rw [Finset.sum_image hinj, Finset.sum_image hinj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ => by ring
    rw [hrew, laminar_alternating_vertex_sum 𝒮 h𝒮_lam (arc a).2,
        laminar_alternating_vertex_sum 𝒮 h𝒮_lam (arc a).1]
    split_ifs <;> decide

theorem laminar_cut_matrix_isTotallyUnimodular {V A : Type*} (ℱ : Finset (Finset V))
    (hlam : IsLaminar ℱ) (arc : A → V × V) :
    IsTotallyUnimodular (laminarCutMatrix ℱ arc) :=
  isTotallyUnimodular_of_equitableRowSigning (laminar_cut_matrix_equitableRowSigning ℱ hlam arc)

/-- **Cross-Free Dicut Incidence Matrix TU:**
For any cross-free family `ℱ` of dicut shores (`δ⁻(U) = ∅`, i.e., no arc enters `U`), the
`{0, 1}` dicut–arc incidence matrix `M U a = 1[tail a ∈ U ∧ head a ∉ U]` satisfies
`HasEquitableRowSigning` and is therefore `IsTotallyUnimodular`! -/
noncomputable def dicutMatrix {V A : Type*} (ℱ : Finset (Finset V)) (arc : A → V × V) :
    Matrix {U : Finset V // U ∈ ℱ} A ℤ :=
  fun U a => if (arc a).1 ∈ U.1 ∧ (arc a).2 ∉ U.1 then 1 else 0

theorem crossFree_dicut_equitableRowSigning {V A : Type*} [Fintype V]
    (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) (arc : A → V × V)
    (hdicut : ∀ U ∈ ℱ, ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) :
    HasEquitableRowSigning (dicutMatrix ℱ arc) := by
  intro S _
  by_cases hV : Nonempty V
  · rcases hV with ⟨r₀⟩
    -- Uncross around reference vertex `r₀`: flip any `U` containing `r₀` to `univ \ U`.
    let norm : Finset V → Finset V := fun U => if r₀ ∈ U then Finset.univ \ U else U
    let sgn : Finset V → ℤ := fun U => if r₀ ∈ U then -1 else 1
    have hnorm_no_r₀ : ∀ U : Finset V, r₀ ∉ norm U := by
      intro U; dsimp only [norm]; split_ifs with h <;> simp [h]
    have hnorm_lam : ∀ U ∈ ℱ, ∀ W ∈ ℱ, norm U ⊆ norm W ∨ norm W ⊆ norm U ∨ Disjoint (norm U) (norm W) := by
      intro U hU W hW
      rcases hcf U hU W hW with hUW | hWU | hdisj | huniv
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ite_true]
          exact Or.inr (Or.inl (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hUW))
        · exact False.elim (h2 (hUW h1))
        · simp only [h1, h2, ite_false, ite_true]
          exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxU hxW =>
            (Finset.mem_sdiff.mp hxW).2 (hUW hxU)))
        · simp only [h1, h2, ite_false]; exact Or.inl hUW
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ite_true]
          exact Or.inl (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hWU)
        · simp only [h1, h2, ite_true, ite_false]
          exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hxU hxW =>
            (Finset.mem_sdiff.mp hxU).2 (hWU hxW)))
        · exact False.elim (h1 (hWU h2))
        · simp only [h1, h2, ite_false]; exact Or.inr (Or.inl hWU)
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · exact False.elim (Finset.disjoint_left.mp hdisj h1 h2)
        · simp only [h1, h2, ite_true, ite_false]
          exact Or.inr (Or.inl (fun x hxW => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxU => Finset.disjoint_left.mp hdisj hxU hxW⟩))
        · simp only [h1, h2, ite_false, ite_true]
          exact Or.inl (fun x hxU => Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, fun hxW => Finset.disjoint_left.mp hdisj hxU hxW⟩)
        · simp only [h1, h2, ite_false]; exact Or.inr (Or.inr hdisj)
      · dsimp only [norm]
        by_cases h1 : r₀ ∈ U <;> by_cases h2 : r₀ ∈ W
        · simp only [h1, h2, ite_true]
          refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun x hx1 hx2 => ?_))
          have hx_in : x ∈ U ∪ W := by rw [huniv]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hx_in with hU' | hW'
          · exact (Finset.mem_sdiff.mp hx1).2 hU'
          · exact (Finset.mem_sdiff.mp hx2).2 hW'
        · simp only [h1, h2, ite_true, ite_false]
          refine Or.inl fun x hx1 => ?_
          have hx_in : x ∈ U ∪ W := by rw [huniv]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hx_in with hU' | hW'
          · exact False.elim ((Finset.mem_sdiff.mp hx1).2 hU')
          · exact hW'
        · simp only [h1, h2, ite_false, ite_true]
          refine Or.inr (Or.inl fun x hx2 => ?_)
          have hx_in : x ∈ U ∪ W := by rw [huniv]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hx_in with hU' | hW'
          · exact hU'
          · exact False.elim ((Finset.mem_sdiff.mp hx2).2 hW')
        · exfalso
          have hr : r₀ ∈ U ∪ W := by rw [huniv]; exact Finset.mem_univ r₀
          rcases Finset.mem_union.mp hr with h | h <;> tauto
    -- For every dicut shore `U ∈ ℱ`, `dicutMatrix U a = sgn U * (1[u ∈ norm U] - 1[v ∈ norm U])`!
    have hdicut_eq : ∀ (U : {U : Finset V // U ∈ ℱ}) (a : A),
        dicutMatrix ℱ arc U a =
          sgn U.1 * ((if (arc a).1 ∈ norm U.1 then 1 else 0) -
                     (if (arc a).2 ∈ norm U.1 then 1 else 0)) := by
      intro U a
      have hno := hdicut U.1 U.2 a
      dsimp only [dicutMatrix, sgn, norm]
      by_cases h1 : (arc a).1 ∈ U.1 <;> by_cases h2 : (arc a).2 ∈ U.1 <;>
        by_cases hr : r₀ ∈ U.1 <;> simp [h1, h2, hr] at hno ⊢
    -- Split `S` into paired complementary shores (whose sum is identically 0!) and singletons (injective `norm`).
    let Spaired := S.filter fun U => ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1
    let Ssingle := S.filter fun U => ¬ ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1
    let ℒ : Finset (Finset V) := Ssingle.image (fun U => norm U.1)
    have hℒ_lam : IsLaminar ℒ := fun X hX Y hY => by
      rcases Finset.mem_image.mp hX with ⟨U, _, rfl⟩
      rcases Finset.mem_image.mp hY with ⟨W, _, rfl⟩
      exact hnorm_lam U.1 U.2 W.1 W.2
    -- Any two distinct shores `U, U'` with `norm U = norm U'` are exact complements, so `dicutMatrix` is 0 on both!
    have hpaired_zero : ∀ U ∈ Spaired, ∀ a : A, dicutMatrix ℱ arc U a = 0 := by
      intro U hU a
      rcases (Finset.mem_filter.mp hU).2 with ⟨U', _, hne, hnorm_eq⟩
      -- Since `U ≠ U'` and `norm U = norm U'`, one contains `r₀` and the other is its complement!
      have hcomp : U'.1 = Finset.univ \ U.1 := by
        dsimp only [norm] at hnorm_eq
        by_cases h1 : r₀ ∈ U'.1 <;> by_cases h2 : r₀ ∈ U.1
        · simp only [h1, h2, ite_true] at hnorm_eq
          exfalso; apply hne; apply Subtype.ext
          ext x
          have hx := Finset.ext_iff.mp hnorm_eq x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx
          tauto
        · simp only [h1, h2, ite_true, ite_false] at hnorm_eq
          ext x
          have hx := Finset.ext_iff.mp hnorm_eq x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
          tauto
        · simp only [h1, h2, ite_false, ite_true] at hnorm_eq
          exact hnorm_eq
        · simp only [h1, h2, ite_false] at hnorm_eq
          exact False.elim (hne (Subtype.ext hnorm_eq))
      have hnoU' := hdicut U'.1 U'.2 a
      rw [hcomp] at hnoU'
      dsimp only [dicutMatrix]
      split_ifs with h
      · exfalso
        exact hnoU' ⟨by simp [h.1], by simp [h.2]⟩
      · rfl
    let ε : {U : Finset V // U ∈ ℱ} → ℤ := fun U =>
      if U ∈ Spaired then 1 else sgn U.1 * (-1 : ℤ) ^ (laminarDepth ℒ (norm U.1))
    refine ⟨ε, fun U _ => ?_, fun a => ?_⟩
    · dsimp only [ε]
      split_ifs
      · exact Or.inl rfl
      · have hp := (mem_pm_one_zero_iff ((-1 : ℤ) ^ laminarDepth ℒ (norm U.1))).mp
          (neg_one_pow_mem_pm_one_zero _)
        have hne : (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) ≠ 0 := by positivity
        dsimp only [sgn]
        split_ifs <;> rcases hp with h | h | h <;> simp [h] at hne ⊢
    · rw [← Finset.sum_filter_add_sum_filter_not S
        (fun U => ∃ U' ∈ S, U' ≠ U ∧ norm U'.1 = norm U.1)]
      have hzero_p : ∑ U ∈ Spaired, ε U * dicutMatrix ℱ arc U a = 0 :=
        Finset.sum_eq_zero fun U hU => by rw [hpaired_zero U hU a, mul_zero]
      change (∑ U ∈ Spaired, ε U * dicutMatrix ℱ arc U a) +
          (∑ U ∈ Ssingle, ε U * dicutMatrix ℱ arc U a) ∈ ({-1, 0, 1} : Set ℤ)
      rw [hzero_p, zero_add]
      have hinj : ∀ U₁ ∈ Ssingle, ∀ U₂ ∈ Ssingle, norm U₁.1 = norm U₂.1 → U₁ = U₂ := by
        intro U₁ hU₁ U₂ hU₂ heq
        by_contra hne
        exact (Finset.mem_filter.mp hU₁).2 ⟨U₂, (Finset.mem_filter.mp hU₂).1, Ne.symm hne, heq.symm⟩
      have hsingle_rew : ∑ U ∈ Ssingle, ε U * dicutMatrix ℱ arc U a =
          (∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).1 ∈ L then 1 else 0)) -
          (∑ L ∈ ℒ, (-1 : ℤ) ^ (laminarDepth ℒ L) * (if (arc a).2 ∈ L then 1 else 0)) := by
        dsimp only [ℒ]
        rw [Finset.sum_image hinj, Finset.sum_image hinj, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hnotp : U ∉ Spaired := fun hp => (Finset.mem_filter.mp hU).2 (Finset.mem_filter.mp hp).2
        simp only [ε, hnotp, ite_false, hdicut_eq U a]
        have hsgn_sq : sgn U.1 * sgn U.1 = 1 := by dsimp only [sgn]; split_ifs <;> decide
        calc sgn U.1 * (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) *
              (sgn U.1 * ((if (arc a).1 ∈ norm U.1 then 1 else 0) -
                          (if (arc a).2 ∈ norm U.1 then 1 else 0)))
            = (sgn U.1 * sgn U.1) * ((-1 : ℤ) ^ laminarDepth ℒ (norm U.1) *
                ((if (arc a).1 ∈ norm U.1 then 1 else 0) -
                 (if (arc a).2 ∈ norm U.1 then 1 else 0))) := by ring
          _ = (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) * (if (arc a).1 ∈ norm U.1 then 1 else 0) -
              (-1 : ℤ) ^ laminarDepth ℒ (norm U.1) * (if (arc a).2 ∈ norm U.1 then 1 else 0) := by
                rw [hsgn_sq, one_mul]; ring
      rw [hsingle_rew, laminar_alternating_vertex_sum ℒ hℒ_lam (arc a).1,
          laminar_alternating_vertex_sum ℒ hℒ_lam (arc a).2]
      split_ifs <;> decide
  · refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun a => False.elim (hV ⟨(arc a).1⟩)⟩

/-- **Cross-Free Dicut Network-Matrix TU Theorem:**
The dicut–arc incidence matrix of ANY cross-free family of dicut shores is totally unimodular! -/
theorem crossFree_dicut_isTotallyUnimodular {V A : Type*} [Fintype V]
    (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) (arc : A → V × V)
    (hdicut : ∀ U ∈ ℱ, ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) :
    IsTotallyUnimodular (dicutMatrix ℱ arc) :=
  isTotallyUnimodular_of_equitableRowSigning (crossFree_dicut_equitableRowSigning ℱ hcf arc hdicut)

/-- **Weighted Integral Minimax on Cross-Free Dicuts:** -/
theorem crossFree_dicut_minimax {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) (arc : A → V × V)
    (hdicut : ∀ U ∈ ℱ, ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U))
    (c : A → ℕ) (w : {U : Finset V // U ∈ ℱ} → ℕ)
    (hnonempty : ∀ U, 0 < w U → ∃ a : A, (arc a).1 ∈ U.1 ∧ (arc a).2 ∉ U.1) :
    (tauInt (dicutMatrix ℱ arc) c w : ℝ) = tauStar (dicutMatrix ℱ arc) c w ∧
    tauStar (dicutMatrix ℱ arc) c w = nuStar (dicutMatrix ℱ arc) c w ∧
    nuStar (dicutMatrix ℱ arc) c w = (nuInt (dicutMatrix ℱ arc) c w : ℝ) := by
  have h := tu_integral_packing_covering (crossFree_dicut_isTotallyUnimodular ℱ hcf arc hdicut)
    (fun U a => by dsimp only [dicutMatrix]; split_ifs <;> norm_num) c w
    (fun U hU => by obtain ⟨a, ha⟩ := hnonempty U hU; exact ⟨a, by simp [dicutMatrix, ha]⟩)
  exact h.2

/-! ### Concrete Rooted Directed Trees & Tutte's Network-Matrix Total Unimodularity -/

/-- A concrete finite rooted directed tree on vertex set `V`:
- `root : V` is the root;
- `parent : V → V` maps every non-root vertex strictly closer to `root` (`depth (parent v) < depth v`);
- `orient v : Bool` chooses the direction of the tree edge between `v` and `parent v`
  (`true` = `parent v → v` downward, `false` = `v → parent v` upward). -/
structure RootedDirectedTree (V : Type*) [Fintype V] where
  root : V
  parent : V → V
  depth : V → ℕ
  depth_parent_lt : ∀ v : V, v ≠ root → depth (parent v) < depth v
  orient : {v : V // v ≠ root} → Bool

namespace RootedDirectedTree

variable {V : Type*} [Fintype V] (T : RootedDirectedTree V)

/-- Ancestor relation `u` is in the subtree rooted at `v` (`v` lies on the path from `u` to `root`). -/
def InSubtree (v u : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ≠ T.root ∧ y = T.parent x) u v

/-- Subtree vertex set `subtree v = {u ∈ V | u descends from v}`. -/
noncomputable def subtree (v : V) : Finset V :=
  Finset.univ.filter (T.InSubtree v)

lemma mem_subtree_self (v : V) : v ∈ T.subtree v :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ v, Relation.ReflTransGen.refl⟩

private lemma depth_le_of_inSubtree {v u : V} (h : T.InSubtree v u) :
    T.depth v ≤ T.depth u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have hlt := T.depth_parent_lt _ hstep.1
    rw [← hstep.2] at hlt
    omega

private lemma eq_of_inSubtree_of_inSubtree {u v : V}
    (h1 : T.InSubtree v u) (h2 : T.InSubtree u v) : u = v := by
  have hd1 := T.depth_le_of_inSubtree h1
  have hd2 := T.depth_le_of_inSubtree h2
  cases h1 with
  | refl => rfl
  | tail h1' hstep =>
    have hlt := T.depth_parent_lt _ hstep.1
    have hle := T.depth_le_of_inSubtree h1'
    rw [← hstep.2] at hlt
    omega

end RootedDirectedTree

/-- Clean head-induction version of rooted-tree ancestor comparability. -/
private lemma rootedTree_ancestors_comparable {V : Type*} [Fintype V]
    (T : RootedDirectedTree V) {x v w : V}
    (hv : T.InSubtree v x) (hw : T.InSubtree w x) :
    T.InSubtree w v ∨ T.InSubtree v w := by
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hw
  | head hstep hrest ih =>
    cases hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inr (Relation.ReflTransGen.head hstep hrest)
    | head hstep' hrest' =>
      have heq : _ = _ := hstep.2.trans hstep'.2.symm
      subst heq
      exact ih hrest'

/-- Subtrees of a `RootedDirectedTree` are pairwise laminar and uniquely determine their root. -/
theorem RootedDirectedTree.subtrees_laminar {V : Type*} [Fintype V]
    (T : RootedDirectedTree V) :
    IsLaminar (Finset.univ.image fun e : {v : V // v ≠ T.root} => T.subtree e.1) := by
  intro U hU W hW
  rcases Finset.mem_image.mp hU with ⟨e₁, _, rfl⟩
  rcases Finset.mem_image.mp hW with ⟨e₂, _, rfl⟩
  by_cases hdisj : Disjoint (T.subtree e₁.1) (T.subtree e₂.1)
  · exact Or.inr (Or.inr hdisj)
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨x, hx1, hx2⟩ := hdisj
    have h1 : T.InSubtree e₁.1 x := (Finset.mem_filter.mp hx1).2
    have h2 : T.InSubtree e₂.1 x := (Finset.mem_filter.mp hx2).2
    rcases rootedTree_ancestors_comparable T h1 h2 with h12 | h21
    · exact Or.inl fun u hu => Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, Relation.ReflTransGen.trans (Finset.mem_filter.mp hu).2 h12⟩
    · exact Or.inr (Or.inl fun u hu => Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, Relation.ReflTransGen.trans (Finset.mem_filter.mp hu).2 h21⟩)

theorem RootedDirectedTree.subtree_injective {V : Type*} [Fintype V]
    (T : RootedDirectedTree V) :
    Function.Injective (fun e : {v : V // v ≠ T.root} => T.subtree e.1) := by
  intro e₁ e₂ heq
  have hsub_eq : T.subtree e₁.1 = T.subtree e₂.1 := heq
  have h1 : e₁.1 ∈ T.subtree e₂.1 := hsub_eq ▸ T.mem_subtree_self e₁.1
  have h2 : e₂.1 ∈ T.subtree e₁.1 := hsub_eq.symm ▸ T.mem_subtree_self e₂.1
  have h1' : T.InSubtree e₂.1 e₁.1 := (Finset.mem_filter.mp h1).2
  have h2' : T.InSubtree e₁.1 e₂.1 := (Finset.mem_filter.mp h2).2
  exact Subtype.ext (T.eq_of_inSubtree_of_inSubtree h1' h2')

/-- **Directed-Tree Path-Incidence (Network) Matrix:**
Entry `(e, a)` is `+1` if the unique simple path in `T` from `(arc a).1` to `(arc a).2` traverses
tree edge `e` forward, `-1` if backward, and `0` if it does not cross `e`. -/
noncomputable def networkMatrix {V A : Type*} [Fintype V]
    (T : RootedDirectedTree V) (arc : A → V × V) :
    Matrix {v : V // v ≠ T.root} A ℤ :=
  fun e a =>
    (if T.orient e then (1 : ℤ) else -1) *
      ((if (arc a).2 ∈ T.subtree e.1 then 1 else 0) -
       (if (arc a).1 ∈ T.subtree e.1 then 1 else 0))

/-- **Tutte's Network-Matrix Total Unimodularity Theorem:**
Every directed-tree path-incidence (network) matrix satisfies Ghouila-Houri's
`HasEquitableRowSigning` and is therefore `IsTotallyUnimodular`! -/
theorem networkMatrix_equitableRowSigning {V A : Type*} [Fintype V]
    (T : RootedDirectedTree V) (arc : A → V × V) :
    HasEquitableRowSigning (networkMatrix T arc) := by
  let ℱ := Finset.univ.image fun e : {v : V // v ≠ T.root} => T.subtree e.1
  have hlam : IsLaminar ℱ := T.subtrees_laminar
  have hbase := laminar_cut_matrix_equitableRowSigning ℱ hlam arc
  intro S hS
  let f : {v : V // v ≠ T.root} → {U : Finset V // U ∈ ℱ} :=
    fun e => ⟨T.subtree e.1, Finset.mem_image_of_mem _ (Finset.mem_univ e)⟩
  have hf_inj : Function.Injective f := fun e₁ e₂ h =>
    T.subtree_injective (congrArg Subtype.val h)
  obtain ⟨ε₀, hε₀_pm, hε₀_sum⟩ := hbase (S.image f) (hS.image f)
  let ε : {v : V // v ≠ T.root} → ℤ := fun e =>
    ε₀ (f e) * (if T.orient e then 1 else -1)
  refine ⟨ε, fun e he => ?_, fun a => ?_⟩
  · have hpm := hε₀_pm (f e) (Finset.mem_image_of_mem f he)
    dsimp only [ε]
    cases T.orient e <;> rcases hpm with h | h <;> simp [h]
  · have hrew : ∑ e ∈ S, ε e * networkMatrix T arc e a =
        ∑ U ∈ S.image f, ε₀ U * laminarCutMatrix ℱ arc U a := by
      rw [Finset.sum_image (fun e₁ _ e₂ _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [ε, networkMatrix, laminarCutMatrix, f]
      cases T.orient e <;> (simp only [ite_true, ite_false, Bool.false_eq_true]; ring)
    rw [hrew]
    exact hε₀_sum a

theorem networkMatrix_isTotallyUnimodular {V A : Type*} [Fintype V]
    (T : RootedDirectedTree V) (arc : A → V × V) :
    IsTotallyUnimodular (networkMatrix T arc) :=
  isTotallyUnimodular_of_equitableRowSigning (networkMatrix_equitableRowSigning T arc)

/-- **Edmonds's Two-Laminar Matrix Total Unimodularity Theorem (1970):**
Stacking the `{0, 1}` vertex-indicator matrices of any two laminar families `ℒ₁, ℒ₂` yields a
totally unimodular integer matrix (via Ghouila-Houri equitable row signing and
`laminar_alternating_vertex_sum`). -/
theorem twoLaminar_isTotallyUnimodular {V : Type*} [DecidableEq V]
    (ℒ₁ ℒ₂ : Finset (Finset V))
    (h₁ : IsLaminar ℒ₁) (h₂ : IsLaminar ℒ₂) :
    IsTotallyUnimodular
      (fun (r : {U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) (v : V) =>
        match r with
        | Sum.inl U => if v ∈ U.1 then (1 : ℤ) else 0
        | Sum.inr U => if v ∈ U.1 then (1 : ℤ) else 0) := by
  let M : Matrix ({U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) V ℤ :=
    fun r v => match r with
      | Sum.inl U => if v ∈ U.1 then 1 else 0
      | Sum.inr U => if v ∈ U.1 then 1 else 0
  apply isTotallyUnimodular_of_equitableRowSigning (M := M)
  intro S _
  let S₁ : Finset (Finset V) := S.biUnion fun r => match r with | Sum.inl U => {U.1} | Sum.inr _ => ∅
  let S₂ : Finset (Finset V) := S.biUnion fun r => match r with | Sum.inl _ => ∅ | Sum.inr U => {U.1}
  have hS₁_lam : IsLaminar S₁ := fun U hU W hW => by
    have hU' : U ∈ ℒ₁ := by
      rcases Finset.mem_biUnion.mp hU with ⟨r, _, hr⟩
      cases r with | inl X => rw [Finset.mem_singleton.mp hr]; exact X.2 | inr _ => simp at hr
    have hW' : W ∈ ℒ₁ := by
      rcases Finset.mem_biUnion.mp hW with ⟨r, _, hr⟩
      cases r with | inl X => rw [Finset.mem_singleton.mp hr]; exact X.2 | inr _ => simp at hr
    exact h₁ U hU' W hW'
  have hS₂_lam : IsLaminar S₂ := fun U hU W hW => by
    have hU' : U ∈ ℒ₂ := by
      rcases Finset.mem_biUnion.mp hU with ⟨r, _, hr⟩
      cases r with | inl _ => simp at hr | inr X => rw [Finset.mem_singleton.mp hr]; exact X.2
    have hW' : W ∈ ℒ₂ := by
      rcases Finset.mem_biUnion.mp hW with ⟨r, _, hr⟩
      cases r with | inl _ => simp at hr | inr X => rw [Finset.mem_singleton.mp hr]; exact X.2
    exact h₂ U hU' W hW'
  let sgn : ({U : Finset V // U ∈ ℒ₁} ⊕ {U : Finset V // U ∈ ℒ₂}) → ℤ := fun r =>
    match r with
    | Sum.inl U => (-1 : ℤ) ^ laminarDepth S₁ U.1
    | Sum.inr U => -((-1 : ℤ) ^ laminarDepth S₂ U.1)
  refine ⟨sgn, fun r _ => ?_, fun v => ?_⟩
  · cases r with
    | inl U =>
      rcases neg_one_pow_eq_or ℤ (laminarDepth S₁ U.1) with h | h <;> simp [sgn, h]
    | inr U =>
      rcases neg_one_pow_eq_or ℤ (laminarDepth S₂ U.1) with h | h <;> simp [sgn, h]
  · let T₁ := S.filter fun r => match r with | Sum.inl _ => True | Sum.inr _ => False
    let T₂ := S.filter fun r => match r with | Sum.inl _ => False | Sum.inr _ => True
    have hsplit : S = T₁ ∪ T₂ := by
      ext r; cases r <;> simp [T₁, T₂]
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; cases r <;> simp [T₁, T₂] at hr1 hr2
    have hsum1 : ∑ r ∈ T₁, sgn r * M r v =
        ∑ U ∈ S₁, (-1 : ℤ) ^ laminarDepth S₁ U * (if v ∈ U then 1 else 0) := by
      refine Finset.sum_bij (fun r _ => match r with | Sum.inl U => U.1 | Sum.inr U => U.1)
        (fun r hr => by
          cases r with
          | inl U => exact Finset.mem_biUnion.mpr ⟨Sum.inl U, (Finset.mem_filter.mp hr).1, Finset.mem_singleton_self _⟩
          | inr U => simp [T₁] at hr)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          cases r₁ with
          | inl U₁ => cases r₂ with | inl U₂ => exact congrArg Sum.inl (Subtype.ext heq) | inr _ => simp [T₁] at hr₂
          | inr _ => simp [T₁] at hr₁)
        (fun U hU => by
          rcases Finset.mem_biUnion.mp hU with ⟨r, hrS, hrU⟩
          cases r with
          | inl X =>
            rw [Finset.mem_singleton.mp hrU]
            exact ⟨Sum.inl X, Finset.mem_filter.mpr ⟨hrS, trivial⟩, rfl⟩
          | inr _ => simp at hrU)
        (fun r hr => by cases r with | inl U => rfl | inr _ => simp [T₁] at hr)
    have hsum2 : ∑ r ∈ T₂, sgn r * M r v =
        -(∑ U ∈ S₂, (-1 : ℤ) ^ laminarDepth S₂ U * (if v ∈ U then 1 else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ => match r with | Sum.inl U => U.1 | Sum.inr U => U.1)
        (fun r hr => by
          cases r with
          | inl _ => simp [T₂] at hr
          | inr U => exact Finset.mem_biUnion.mpr ⟨Sum.inr U, (Finset.mem_filter.mp hr).1, Finset.mem_singleton_self _⟩)
        (fun r₁ hr₁ r₂ hr₂ heq => by
          cases r₁ with
          | inl _ => simp [T₂] at hr₁
          | inr U₁ => cases r₂ with | inl _ => simp [T₂] at hr₂ | inr U₂ => exact congrArg Sum.inr (Subtype.ext heq))
        (fun U hU => by
          rcases Finset.mem_biUnion.mp hU with ⟨r, hrS, hrU⟩
          cases r with
          | inl _ => simp at hrU
          | inr X =>
            rw [Finset.mem_singleton.mp hrU]
            exact ⟨Sum.inr X, Finset.mem_filter.mpr ⟨hrS, trivial⟩, rfl⟩)
        (fun r hr => by cases r with | inl _ => simp [T₂] at hr | inr U => dsimp only [sgn, M]; split_ifs <;> ring)
    rw [hsplit, Finset.sum_union hdisj, hsum1, hsum2]
    have hl1 : ∑ U ∈ S₁, (-1 : ℤ) ^ laminarDepth S₁ U * (if v ∈ U then 1 else 0) =
        if (S₁.filter fun U => v ∈ U).card % 2 = 1 then 1 else 0 := by
      convert laminar_alternating_vertex_sum S₁ hS₁_lam v
    have hl2 : ∑ U ∈ S₂, (-1 : ℤ) ^ laminarDepth S₂ U * (if v ∈ U then 1 else 0) =
        if (S₂.filter fun U => v ∈ U).card % 2 = 1 then 1 else 0 := by
      convert laminar_alternating_vertex_sum S₂ hS₂_lam v
    rw [hl1, hl2]; split_ifs <;> decide

/-- Convert any cross-free family into a laminar family by complementing every set containing a
chosen root vertex `v₀`. -/
lemma laminar_of_crossFree_root {V : Type*} [Fintype V] [DecidableEq V]
    (v₀ : V) (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) :
    IsLaminar (ℱ.image fun U => if v₀ ∈ U then Uᶜ else U) := by
  intro X hX Y hY
  rcases Finset.mem_image.mp hX with ⟨U, hU, rfl⟩
  rcases Finset.mem_image.mp hY with ⟨W, hW, rfl⟩
  have hrel := hcf U hU W hW
  by_cases hu : v₀ ∈ U <;> by_cases hw : v₀ ∈ W
  · simp only [hu, hw, ite_true]
    rcases hrel with hsub | hsub | hdisj | huniv
    · exact Or.inr (Or.inl (Finset.compl_subset_compl.mpr hsub))
    · exact Or.inl (Finset.compl_subset_compl.mpr hsub)
    · exfalso; exact Finset.disjoint_left.mp hdisj hu hw
    · right; right; rw [Finset.disjoint_left]; intro x hx1 hx2
      have : x ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
      rcases Finset.mem_union.mp this with h | h
      · exact (Finset.mem_compl.mp hx1) h
      · exact (Finset.mem_compl.mp hx2) h
  · simp only [hu, hw, ite_true, ite_false]
    rcases hrel with hsub | hsub | hdisj | huniv
    · exfalso; exact hw (hsub hu)
    · right; right; rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_compl.mp hx1) (hsub hx2)
    · exact Or.inr (Or.inl fun x hx => Finset.mem_compl.mpr (Finset.disjoint_right.mp hdisj hx))
    · exact Or.inl fun x hx => by
        have h' : x ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
        exact (Finset.mem_union.mp h').resolve_left (Finset.mem_compl.mp hx)
  · simp only [hu, hw, ite_true, ite_false]
    rcases hrel with hsub | hsub | hdisj | huniv
    · right; right; rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_compl.mp hx2) (hsub hx1)
    · exfalso; exact hu (hsub hw)
    · exact Or.inl fun x hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp hdisj hx)
    · exact Or.inr (Or.inl fun x hx => by
        have h' : x ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv x).mpr (Finset.mem_univ x)
        exact (Finset.mem_union.mp h').resolve_right (Finset.mem_compl.mp hx))
  · simp only [hu, hw, ite_false]
    rcases hrel with hsub | hsub | hdisj | huniv
    · exact Or.inl hsub
    · exact Or.inr (Or.inl hsub)
    · exact Or.inr (Or.inr hdisj)
    · exfalso
      have : v₀ ∈ U ∪ W := by simpa [Finset.mem_union] using (Finset.ext_iff.mp huniv v₀).mpr (Finset.mem_univ v₀)
      exact (Finset.mem_union.mp this).elim hu hw

end NetworkAndCrossFreeTU

end DATG.Core.TotalUnimodularity

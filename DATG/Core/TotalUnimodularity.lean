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
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# DATG.Core.TotalUnimodularity — Ghouila-Houri TU, Planar Oriented C₃-TU, Zero-4CT Tuza, φ-Rounding & Network-Matrix TU

Standalone Mathlib-only formalization of the Total Unimodularity and Tuza / Woodall
integrality engines for Directed Arithmetic Tensor Geometry (DATG):

1. **Total Unimodularity & Ghouila-Houri's Theorem (1962)**:
   - `IsTotallyUnimodular`, `HasEquitableRowSigning`, submatrix / transpose / negation /
     identity-augmentation closures.
   - Self-contained pure-`ℤ` proof of Ghouila-Houri sufficiency
     (`isTotallyUnimodular_of_equitableRowSigning`).
   - Self-contained TU box-polyhedron integer optimum theorem (`tu_box_polytope_exists_int_min`),
     Ghouila-Houri necessity (`hasEquitableRowSigning_of_isTotallyUnimodular`),
     Hahn–Banach strong LP duality (`lp_packing_covering_duality`), and exact quadruple
     TU packing–covering minimax (`tu_integral_packing_covering`).
2. **Planar Oriented `C₃`-Total Unimodularity (`Neon #11 Thm 3.2`)**:
   - `PlanarTriangleSystem`: combinatorial Jordan-curve laminar nesting structure of directed
     triangles in a planar oriented graph.
   - Alternating nesting-depth signing (`planar_oriented_c3_equitableRowSigning`),
     `planar_oriented_c3_totally_unimodular`, exact weighted minimax (`planar_oriented_c3_minimax`),
     and the sharp non-planar obstruction `I(5, 2)` (`i52_not_totallyUnimodular`).
3. **Zero-4CT Weighted Undirected Planar Tuza (`Neon #11 Thm 3.4`)**:
   - Elementary Kempe 5-Color Theorem (`kempe_five_color`) via explicit Kempe chain swapping.
   - Exact `K₅`-triple 2-orientation partition `K₃(K₅) = T(I(5,2)) ⊔ T(σ(I(5,2)))`
     (`k5_triple_two_orientation_partition`).
   - Exact factor-1 minimax for 3-colorable planar graphs (`three_colorable_planar_tuza_exact`)
     and Zero-4CT weighted undirected planar Tuza (`zero_4ct_weighted_planar_tuza`).
4. **Unified Sharp Piecewise-Linear `φ`-Rounding (`Neon #11 Thm 3.3`)**:
   - Exact `φ(x)` rounding for BOTH oriented `C₃` (`oriented_phi_rounding`) via random linear
     orders and undirected `K₃` (`undirected_phi_rounding`) via random 2-colorings, giving
     `τ ≤ ⌊∑ c_e φ(x_e)⌋ ≤ 2 τ*` and sharpening to `τ ≤ ⌊(3/2) τ*⌋` whenever `x_e ≤ 1/3`.
5. **Laminar Cuts, Cross-Free Dicut TU & Directed-Tree Network-Matrix TU (`Neon #6 Thm 2.2`)**:
   - `laminar_cut_matrix_isTotallyUnimodular`, `crossFree_dicut_isTotallyUnimodular`,
     `crossFree_dicut_minimax`, concrete rooted directed trees (`RootedDirectedTree`), and
     `networkMatrix_isTotallyUnimodular`.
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

/-! ## Section 2: Crown Jewel — Planar Oriented `C₃`-Total Unimodularity (`Neon #11 Thm 3.2`) -/

section PlanarOrientedC3TU

/-- Combinatorial Jordan-curve laminar nesting structure of directed triangles in a planar
oriented graph (`Neon #11 §3.2`, Sub-claims 1–4):
- `mem t e`: directed triangle `t` contains directed arc `e`;
- `orient t`: geometric orientation (`true` = CCW, `false` = CW);
- `enclosed t₁ t₂`: strict Jordan interior inclusion `int(t₁) ⊂neq int(t₂)`. -/
structure PlanarTriangleSystem (T A : Type*) where
  /-- Triangle–arc incidence relation. -/
  mem : T → A → Prop
  /-- Geometric orientation (`true` = CCW `+1`, `false` = CW `-1`). -/
  orient : T → Bool
  /-- Strict Jordan interior inclusion `int(t₁) ⊂neq int(t₂)`. -/
  enclosed : T → T → Prop
  /-- Strict inclusion is irreflexive. -/
  enclosed_irrefl : ∀ t, ¬ enclosed t t
  /-- Strict inclusion is transitive. -/
  enclosed_trans : ∀ {t₁ t₂ t₃}, enclosed t₁ t₂ → enclosed t₂ t₃ → enclosed t₁ t₃
  /-- Laminar ancestor chain: any two distinct strict enclosures of `t` are comparable. -/
  laminar_ancestors : ∀ {t t₁ t₂}, enclosed t t₁ → enclosed t t₂ → t₁ ≠ t₂ →
    enclosed t₁ t₂ ∨ enclosed t₂ t₁
  /-- Sub-claim 2a: same-side triangles sharing arc `e` are strictly nested. -/
  same_side_comparable : ∀ {t₁ t₂ e}, t₁ ≠ t₂ → mem t₁ e → mem t₂ e → orient t₁ = orient t₂ →
    enclosed t₁ t₂ ∨ enclosed t₂ t₁
  /-- Sub-claim 2b: opposite-side triangles sharing arc `e` have disjoint interiors. -/
  opp_side_incomparable : ∀ {t₁ t₂ e}, mem t₁ e → mem t₂ e → orient t₁ ≠ orient t₂ →
    ¬ enclosed t₁ t₂
  /-- Sub-claim 3 (No-Gap Lemma): any triangle strictly between two same-side triangles on `e`
  also contains `e` on the same side. -/
  no_gap_between_same_side : ∀ {t₁ t₂ t₃ e}, mem t₁ e → mem t₂ e → orient t₁ = orient t₂ →
    enclosed t₁ t₃ → enclosed t₃ t₂ → mem t₃ e ∧ orient t₃ = orient t₁
  /-- Sub-claim 4 (Equal-Outer-Depth Transfer): any triangle strictly enclosing `t₁` without
  using `e` on `t₁`'s side must contain the open arc `e` in its interior, hence strictly encloses
  any opposite-side triangle `t₂` sharing `e`. -/
  opp_side_enclose_transfer : ∀ {t₁ t₂ t₃ e}, mem t₁ e → mem t₂ e → orient t₁ ≠ orient t₂ →
    enclosed t₁ t₃ → ¬ (mem t₃ e ∧ orient t₃ = orient t₁) → enclosed t₂ t₃

namespace PlanarTriangleSystem

variable {T A : Type*} (sys : PlanarTriangleSystem T A)

/-- The `{0, 1}` triangle–arc incidence matrix of a `PlanarTriangleSystem`. -/
noncomputable def incidenceMatrix : Matrix T A ℤ :=
  fun t e => if sys.mem t e then 1 else 0

/-- Strict nesting depth of `t` inside a finite subcollection `S`. -/
noncomputable def depth (S : Finset T) (t : T) : ℕ :=
  (S.filter (fun t' => sys.enclosed t t')).card

/-- Alternating planar nesting-depth sign `ε_S(t) = σ(t) * (-1)^{depth_S(t)}`. -/
noncomputable def depthSign (S : Finset T) (t : T) : ℤ :=
  (if sys.orient t then (1 : ℤ) else -1) * (-1 : ℤ) ^ (sys.depth S t)

lemma enclosed_asym {t₁ t₂ : T} (h : sys.enclosed t₁ t₂) : ¬ sys.enclosed t₂ t₁ :=
  fun h' => sys.enclosed_irrefl t₁ (sys.enclosed_trans h h')

/-- Every nonempty finite chain under `sys.enclosed` has a unique maximal element. -/
private lemma exists_max_in_chain {C : Finset T} (hC : C.Nonempty)
    (htot : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → sys.enclosed x y ∨ sys.enclosed y x) :
    ∃ m ∈ C, ∀ x ∈ C, x ≠ m → sys.enclosed x m := by
  classical
  induction hcard : C.card generalizing C with
  | zero => exact absurd hcard (ne_of_gt hC.card_pos)
  | succ k ih =>
    obtain ⟨a, ha⟩ := hC
    by_cases hrest : (C.erase a).Nonempty
    · have hcard' : (C.erase a).card = k := by
        rw [Finset.card_erase_of_mem ha, hcard]; rfl
      have htot' : ∀ x ∈ C.erase a, ∀ y ∈ C.erase a, x ≠ y →
          sys.enclosed x y ∨ sys.enclosed y x :=
        fun x hx y hy => htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨m', hm', hm'_max⟩ := ih hrest htot' hcard'
      have hm'C : m' ∈ C := Finset.mem_of_mem_erase hm'
      have hne : a ≠ m' := (Finset.ne_of_mem_erase hm').symm
      rcases htot a ha m' hm'C hne with ham | hma
      · refine ⟨m', hm'C, fun x hx hxm => ?_⟩
        by_cases hxa : x = a
        · exact hxa ▸ ham
        · exact hm'_max x (Finset.mem_erase.mpr ⟨hxa, hx⟩) hxm
      · refine ⟨a, ha, fun x hx hxa => ?_⟩
        by_cases hxm : x = m'
        · exact hxm ▸ hma
        · exact sys.enclosed_trans (hm'_max x (Finset.mem_erase.mpr ⟨hxa, hx⟩) hxm) hma
    · rw [Finset.not_nonempty_iff_eq_empty] at hrest
      refine ⟨a, ha, fun x hx hxa => ?_⟩
      have : x ∈ C.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hrest] at this
      exact absurd this (Finset.notMem_empty x)

/-- Telescoping alternating sum along any consecutive-depth chain. -/
private lemma chain_alternating_sum {C : Finset T} (d : T → ℕ)
    (hC : C.Nonempty)
    (htot : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → sys.enclosed x y ∨ sys.enclosed y x)
    (hstep : ∀ x ∈ C, ∀ y ∈ C, sys.enclosed x y →
      (∀ z ∈ C, ¬ (sys.enclosed x z ∧ sys.enclosed z y)) → d x = d y + 1)
    {m : T} (hm : m ∈ C) (hm_max : ∀ x ∈ C, x ≠ m → sys.enclosed x m) :
    ∑ x ∈ C, (-1 : ℤ) ^ (d x) = if C.card % 2 = 1 then (-1 : ℤ) ^ (d m) else 0 := by
  classical
  induction hcard : C.card generalizing C m with
  | zero => exact absurd hcard (ne_of_gt hC.card_pos)
  | succ k ih =>
    cases k with
    | zero =>
      have hC1 : C = {m} := Finset.card_eq_one.mp hcard |>.elim fun a ha => by
        have : m = a := Finset.mem_singleton.mp (ha ▸ hm)
        rw [this, ha]
      simp [hC1]
    | succ k' =>
      let C' := C.erase m
      have hC'_card : C'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm, hcard]; rfl
      have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
      have htot' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → sys.enclosed x y ∨ sys.enclosed y x :=
        fun x hx y hy => htot x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      have hstep' : ∀ x ∈ C', ∀ y ∈ C', sys.enclosed x y →
          (∀ z ∈ C', ¬ (sys.enclosed x z ∧ sys.enclosed z y)) → d x = d y + 1 := by
        intro x hx y hy hxy hnogap
        refine hstep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy ?_
        intro z hz ⟨hxz, hzy⟩
        have hzm : z ≠ m := fun h =>
          sys.enclosed_asym (hm_max y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy))
            (h ▸ hzy)
        exact hnogap z (Finset.mem_erase.mpr ⟨hzm, hz⟩) ⟨hxz, hzy⟩
      obtain ⟨m', hm', hm'_max⟩ := sys.exists_max_in_chain hC'_ne htot'
      have hdm' : d m' = d m + 1 := by
        refine hstep m' (Finset.mem_of_mem_erase hm') m hm
          (hm_max m' (Finset.mem_of_mem_erase hm') (Finset.ne_of_mem_erase hm')) ?_
        intro z hz ⟨hm'z, hzm⟩
        have hzne : z ≠ m := fun h => sys.enclosed_irrefl m (h ▸ hzm)
        exact sys.enclosed_asym (hm'_max z (Finset.mem_erase.mpr ⟨hzne, hz⟩)
          (fun h => sys.enclosed_irrefl z (h ▸ hm'z))) hm'z
      have hsum_split : ∑ x ∈ C, (-1 : ℤ) ^ (d x) =
          (-1 : ℤ) ^ (d m) + ∑ x ∈ C', (-1 : ℤ) ^ (d x) := by
        rw [← Finset.add_sum_erase C (fun x => (-1 : ℤ) ^ (d x)) hm]
      rw [hsum_split, ih hC'_ne htot' hstep' hm' hm'_max hC'_card, hdm']
      by_cases hpar : (k' + 1) % 2 = 1
      · have hpar2 : (k' + 1 + 1) % 2 ≠ 1 := by omega
        simp [hpar, hpar2, pow_succ]
      · have hpar2 : (k' + 1 + 1) % 2 = 1 := by omega
        simp [hpar, hpar2]

/-- **Consecutive-Depth / No-Gap Lemma (`Neon #11 §3.2` Sub-claim 3):**
Consecutive same-side triangles on `e` inside `S` differ in `depth S` by exactly `1`. -/
private lemma consecutive_depth_step (S : Finset T) (e : A) (b : Bool)
    {t₁ t₂ : T} (_ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S)
    (hm₁ : sys.mem t₁ e) (hm₂ : sys.mem t₂ e)
    (ho₁ : sys.orient t₁ = b) (ho₂ : sys.orient t₂ = b)
    (henc : sys.enclosed t₁ t₂)
    (hnogap : ∀ t₃ ∈ S, sys.mem t₃ e → sys.orient t₃ = b →
      ¬ (sys.enclosed t₁ t₃ ∧ sys.enclosed t₃ t₂)) :
    sys.depth S t₁ = sys.depth S t₂ + 1 := by
  have hset : S.filter (fun t' => sys.enclosed t₁ t') =
      insert t₂ (S.filter (fun t' => sys.enclosed t₂ t')) := by
    ext t'
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨ht'S, h1t'⟩
      by_cases hEq : t' = t₂
      · exact Or.inl hEq
      · rcases sys.laminar_ancestors h1t' henc hEq with ht'2 | h2t'
        · exfalso
          obtain ⟨hm3, ho3⟩ := sys.no_gap_between_same_side hm₁ hm₂ (ho₁.trans ho₂.symm) h1t' ht'2
          exact hnogap t' ht'S hm3 (ho3.trans ho₁) ⟨h1t', ht'2⟩
        · exact Or.inr ⟨ht'S, h2t'⟩
    · rintro (rfl | ⟨ht'S, h2t'⟩)
      · exact ⟨ht₂, henc⟩
      · exact ⟨ht'S, sys.enclosed_trans henc h2t'⟩
  have hnotmem : t₂ ∉ S.filter (fun t' => sys.enclosed t₂ t') := fun h =>
    sys.enclosed_irrefl t₂ (Finset.mem_filter.mp h).2
  dsimp only [depth]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- **Equal-Outer-Depth Lemma (`Neon #11 §3.2` Sub-claim 4):**
The outermost CCW triangle and outermost CW triangle on `e` inside `S` have identical nesting depth. -/
private lemma equal_outer_depth (S : Finset T) (e : A)
    {m₁ m₂ : T}
    (hm₁ : sys.mem m₁ e) (ho₁ : sys.orient m₁ = true)
    (hm₁_max : ∀ t ∈ S, sys.mem t e → sys.orient t = true → t ≠ m₁ → sys.enclosed t m₁)
    (hm₂ : sys.mem m₂ e) (ho₂ : sys.orient m₂ = false)
    (hm₂_max : ∀ t ∈ S, sys.mem t e → sys.orient t = false → t ≠ m₂ → sys.enclosed t m₂) :
    sys.depth S m₁ = sys.depth S m₂ := by
  have hset : S.filter (fun t' => sys.enclosed m₁ t') =
      S.filter (fun t' => sys.enclosed m₂ t') := by
    ext t'
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht'S, h1t'⟩
      refine ⟨ht'S, sys.opp_side_enclose_transfer hm₁ hm₂ (by rw [ho₁, ho₂]; decide) h1t' ?_⟩
      rintro ⟨hmt', hot'⟩
      have hne : t' ≠ m₁ := fun h => sys.enclosed_irrefl m₁ (h ▸ h1t')
      exact sys.enclosed_asym h1t' (hm₁_max t' ht'S hmt' (hot'.trans ho₁) hne)
    · rintro ⟨ht'S, h2t'⟩
      refine ⟨ht'S, sys.opp_side_enclose_transfer hm₂ hm₁ (by rw [ho₁, ho₂]; decide) h2t' ?_⟩
      rintro ⟨hmt', hot'⟩
      have hne : t' ≠ m₂ := fun h => sys.enclosed_irrefl m₂ (h ▸ h2t')
      exact sys.enclosed_asym h2t' (hm₂_max t' ht'S hmt' (hot'.trans ho₂) hne)
  dsimp only [depth]
  rw [hset]

/-- **Planar Oriented `C₃` Equitable Row-Signing Theorem (`Neon #11 Thm 3.2`):**
The explicit alternating depth signing `ε_S(t) = σ(t) * (-1)^{depth_S(t)}` certifies
Ghouila-Houri's condition on every nonempty subset `S`. -/
theorem hasEquitableRowSigning : HasEquitableRowSigning sys.incidenceMatrix := by
  intro S _
  refine ⟨sys.depthSign S, fun t _ => ?_, fun e => ?_⟩
  · dsimp only [depthSign]
    have hp := (mem_pm_one_zero_iff ((-1 : ℤ) ^ sys.depth S t)).mp
      (neg_one_pow_mem_pm_one_zero (sys.depth S t))
    have hne : (-1 : ℤ) ^ sys.depth S t ≠ 0 := by positivity
    cases sys.orient t <;> rcases hp with h | h | h <;> simp [h] at hne ⊢
  · let Spos := S.filter (fun t => sys.mem t e ∧ sys.orient t = true)
    let Sneg := S.filter (fun t => sys.mem t e ∧ sys.orient t = false)
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have ho1 := (Finset.mem_filter.mp h1).2.2
      have ho2 := (Finset.mem_filter.mp h2).2.2
      rw [ho1] at ho2
      exact Bool.noConfusion ho2
    have hsum_eq : ∑ t ∈ S, sys.depthSign S t * sys.incidenceMatrix t e =
        (∑ t ∈ Spos, (-1 : ℤ) ^ (sys.depth S t)) - (∑ t ∈ Sneg, (-1 : ℤ) ^ (sys.depth S t)) := by
      have hsub : Spos ∪ Sneg ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun t ht => ?_
          rcases (Finset.mem_filter.mp ht).2 with ⟨hme, hot⟩
          simp [depthSign, incidenceMatrix, hme, hot]
        · refine Finset.sum_congr rfl fun t ht => ?_
          rcases (Finset.mem_filter.mp ht).2 with ⟨hme, hot⟩
          simp [depthSign, incidenceMatrix, hme, hot]
      · intro t ht hnot
        have hnot_mem : ¬ sys.mem t e := by
          intro hme
          cases ho : sys.orient t
          · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hme, ho⟩))
          · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hme, ho⟩))
        simp [incidenceMatrix, hnot_mem]
    rw [hsum_eq]
    have htot_side : ∀ b : Bool, ∀ x ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
        ∀ y ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
        x ≠ y → sys.enclosed x y ∨ sys.enclosed y x := by
      intro b x hx y hy hxy
      exact sys.same_side_comparable hxy (Finset.mem_filter.mp hx).2.1
        (Finset.mem_filter.mp hy).2.1 ((Finset.mem_filter.mp hx).2.2.trans (Finset.mem_filter.mp hy).2.2.symm)
    have hstep_side : ∀ b : Bool, ∀ x ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
        ∀ y ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b), sys.enclosed x y →
        (∀ z ∈ S.filter (fun t => sys.mem t e ∧ sys.orient t = b),
          ¬ (sys.enclosed x z ∧ sys.enclosed z y)) →
        sys.depth S x = sys.depth S y + 1 := by
      intro b x hx y hy hxy hnogap
      exact sys.consecutive_depth_step S e b (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
        (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1
        (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2 hxy
        (fun z hz hmz hoz => hnogap z (Finset.mem_filter.mpr ⟨hz, hmz, hoz⟩))
    by_cases hp : Spos.Nonempty <;> by_cases hn : Sneg.Nonempty
    · obtain ⟨m₁, hm₁, hm₁_max⟩ := sys.exists_max_in_chain hp (htot_side true)
      obtain ⟨m₂, hm₂, hm₂_max⟩ := sys.exists_max_in_chain hn (htot_side false)
      rw [sys.chain_alternating_sum (sys.depth S) hp (htot_side true) (hstep_side true) hm₁ hm₁_max,
          sys.chain_alternating_sum (sys.depth S) hn (htot_side false) (hstep_side false) hm₂ hm₂_max]
      have hd_eq : sys.depth S m₁ = sys.depth S m₂ :=
        sys.equal_outer_depth S e
          (Finset.mem_filter.mp hm₁).2.1 (Finset.mem_filter.mp hm₁).2.2
          (fun t ht hmt hot hne => hm₁_max t (Finset.mem_filter.mpr ⟨ht, hmt, hot⟩) hne)
          (Finset.mem_filter.mp hm₂).2.1 (Finset.mem_filter.mp hm₂).2.2
          (fun t ht hmt hot hne => hm₂_max t (Finset.mem_filter.mpr ⟨ht, hmt, hot⟩) hne)
      rw [hd_eq]
      split_ifs
      · simp
      · rw [sub_zero]; exact neg_one_pow_mem_pm_one_zero _
      · rw [zero_sub]; exact neg_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero _)
      · simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hn
      obtain ⟨m₁, hm₁, hm₁_max⟩ := sys.exists_max_in_chain hp (htot_side true)
      rw [hn, Finset.sum_empty, sub_zero,
          sys.chain_alternating_sum (sys.depth S) hp (htot_side true) (hstep_side true) hm₁ hm₁_max]
      split_ifs
      · exact neg_one_pow_mem_pm_one_zero _
      · exact zero_mem_pm_one_zero
    · rw [Finset.not_nonempty_iff_eq_empty] at hp
      obtain ⟨m₂, hm₂, hm₂_max⟩ := sys.exists_max_in_chain hn (htot_side false)
      rw [hp, Finset.sum_empty, zero_sub,
          sys.chain_alternating_sum (sys.depth S) hn (htot_side false) (hstep_side false) hm₂ hm₂_max]
      split_ifs
      · exact neg_mem_pm_one_zero (neg_one_pow_mem_pm_one_zero _)
      · simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hp hn
      simp [hp, hn]

/-- **Crown Jewel — Planar Oriented `C₃`-Total Unimodularity (`Neon #11 Thm 3.2`):**
The triangle–arc incidence matrix of ANY `PlanarTriangleSystem` is totally unimodular! -/
theorem isTotallyUnimodular : IsTotallyUnimodular sys.incidenceMatrix :=
  isTotallyUnimodular_of_equitableRowSigning sys.hasEquitableRowSigning

/-- **Exact Weighted Minimax for Planar Oriented `C₃`-Tuza (`Neon #11 Thm 3.2`):**
For every finite `PlanarTriangleSystem`, nonnegative integer arc costs `c`, and triangle weights
`w` (with every positively weighted triangle containing an arc):
`τ_{C₃}(c, w) = τ*_{C₃}(c, w) = ν*_{C₃}(c, w) = ν_{C₃}(c, w)`. -/
theorem weighted_minimax [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    (c : A → ℕ) (w : T → ℕ) (hnonempty : ∀ t : T, 0 < w t → ∃ e : A, sys.mem t e) :
    (∃ (x : A → ℕ) (y : T → ℕ),
      IsIntCover sys.incidenceMatrix w x ∧ IsIntPacking sys.incidenceMatrix c y ∧
      ∑ e : A, c e * x e = ∑ t : T, w t * y t) ∧
    (tauInt sys.incidenceMatrix c w : ℝ) = tauStar sys.incidenceMatrix c w ∧
    tauStar sys.incidenceMatrix c w = nuStar sys.incidenceMatrix c w ∧
    nuStar sys.incidenceMatrix c w = (nuInt sys.incidenceMatrix c w : ℝ) := by
  refine tu_integral_packing_covering sys.isTotallyUnimodular ?_ c w ?_
  · intro t e; dsimp only [incidenceMatrix]; split_ifs <;> norm_num
  · intro t ht; obtain ⟨e, he⟩ := hnonempty t ht; exact ⟨e, by simp [incidenceMatrix, he]⟩

end PlanarTriangleSystem

/-- Alias exposing `planar_oriented_c3_totally_unimodular` at namespace top level. -/
theorem planar_oriented_c3_totally_unimodular {T A : Type*} (sys : PlanarTriangleSystem T A) :
    IsTotallyUnimodular sys.incidenceMatrix :=
  sys.isTotallyUnimodular

/-- **Sharpness of Planarity (`I(5, 2) = K₅` breaks TU with `det = 2`):**
The `5 × 5` incidence submatrix of the 5 directed triangles `{i, i+1, i+3}` vs. the 5 step-2 arcs
`(i+1 → i+3)` in the non-planar tournament `I(5, 2)` has determinant `2 ∉ {-1, 0, 1}`. -/
def i52Submatrix : Matrix (Fin 5) (Fin 5) ℤ :=
  fun i j => if j = i ∨ j = i + 2 then 1 else 0

theorem i52Submatrix_det : i52Submatrix.det = 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [i52Submatrix, Matrix.submatrix_apply, Matrix.det_succ_row_zero,
    Fin.sum_univ_four, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  decide

theorem i52_not_totallyUnimodular : ¬ IsTotallyUnimodular i52Submatrix := by
  intro hTU
  have h := hTU 5 id id
  have hsub : i52Submatrix.submatrix id id = i52Submatrix := rfl
  rw [hsub, i52Submatrix_det, mem_pm_one_zero_iff] at h
  omega

end PlanarOrientedC3TU

/-! ## Section 3: Kempe 5-Coloring, `K₅` 2-Orientation Split & Zero-4CT Weighted Planar Tuza (`Neon #11 Thm 3.4`) -/

section Zero4CTPlanarTuza

/-- Kempe `(a, b)`-chain adjacency inside vertex subset `S` under a 5-coloring `c`. -/
def KempeAdj {V : Type*} (G : SimpleGraph V) (S : Finset V) (c : V → Fin 5) (a b : Fin 5)
    (u w : V) : Prop :=
  u ∈ S ∧ w ∈ S ∧ G.Adj u w ∧ (c u = a ∨ c u = b) ∧ (c w = a ∨ c w = b)

/-- Reachability along a Kempe `(a, b)`-chain inside `S`. -/
def KempeReach {V : Type*} (G : SimpleGraph V) (S : Finset V) (c : V → Fin 5) (a b : Fin 5)
    (u w : V) : Prop :=
  Relation.ReflTransGen (KempeAdj G S c a b) u w

/-- Swapping colors `a ↔ b` on the Kempe `(a, b)`-component of `root` inside `S`. -/
noncomputable def kempeSwap {V : Type*} (G : SimpleGraph V) (S : Finset V) (c : V → Fin 5)
    (a b : Fin 5) (root : V) (v : V) : Fin 5 :=
  if KempeReach G S c a b root v then
    if c v = a then b else a
  else c v

private lemma kempeReach_color_mem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {c : V → Fin 5} {root v : V} {a' b' : Fin 5}
    (hroot : c root = a' ∨ c root = b') (hreach : KempeReach G S c a' b' root v) :
    c v = a' ∨ c v = b' := by
  induction hreach with
  | refl => exact hroot
  | tail _ hstep _ => exact hstep.2.2.2.2

/-- Kempe chain swapping preserves properness of a 5-coloring on `S`. -/
theorem kempeSwap_proper {V : Type*} {G : SimpleGraph V} {S : Finset V} {c : V → Fin 5}
    {a b : Fin 5} {root : V} (hab : a ≠ b) (hroot : c root = a ∨ c root = b)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y) :
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
      kempeSwap G S c a b root x ≠ kempeSwap G S c a b root y := by
  intro x hx y hy hxy
  dsimp only [kempeSwap]
  by_cases hrx : KempeReach G S c a b root x <;> by_cases hry : KempeReach G S c a b root y
  · simp only [hrx, hry, ite_true]
    have hcx := kempeReach_color_mem hroot hrx
    have hcy := kempeReach_color_mem hroot hry
    have hne := hc x hx y hy hxy
    rcases hcx with hx1 | hx2 <;> rcases hcy with hy1 | hy2
    · exact False.elim (hne (hx1.trans hy1.symm))
    · simp [hx1, hy2, hab.symm]
    · simp [hx2, hy1, hab.symm]
      exact hab
    · exact False.elim (hne (hx2.trans hy2.symm))
  · simp only [hrx, hry, ite_true, ite_false]
    have hcx := kempeReach_color_mem hroot hrx
    have hcy_not : ¬ (c y = a ∨ c y = b) := fun hcy =>
      hry (Relation.ReflTransGen.tail hrx ⟨hx, hy, hxy, hcx, hcy⟩)
    split_ifs
    · exact fun h => hcy_not (Or.inr h.symm)
    · exact fun h => hcy_not (Or.inl h.symm)
  · simp only [hrx, hry, ite_true, ite_false]
    have hcy := kempeReach_color_mem hroot hry
    have hcx_not : ¬ (c x = a ∨ c x = b) := fun hcx =>
      hrx (Relation.ReflTransGen.tail hry ⟨hy, hx, hxy.symm, hcy, hcx⟩)
    split_ifs
    · exact fun h => hcx_not (Or.inr h)
    · exact fun h => hcx_not (Or.inl h)
  · simp only [hrx, hry, ite_false]
    exact hc x hx y hy hxy

/-- Axiomatization of the two planar combinatorial properties used in Kempe's elementary
5-Color Theorem (`Neon #11 Lemma 3.4A`):
1. Every nonempty induced subgraph has a vertex of degree `≤ 5` (Euler's `|E| ≤ 3n - 6`).
2. Around any degree-5 vertex `v`, its 5 neighbors have a cyclic planar ordering
   `(u 0, u 1, u 2, u 3, u 4)` satisfying Jordan-curve Kempe separation: if all 5 carry distinct
   colors in a proper 5-coloring of `S \ {v}`, then either `(u 0, u 2)` are Kempe-disconnected
   or `(u 1, u 3)` are Kempe-disconnected. -/
structure PlanarKempeGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop where
  exists_deg_le_five : ∀ S : Finset V, S.Nonempty →
    ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 5
  kempe_separation : ∀ (S : Finset V) (v : V), v ∈ S →
    (S.filter (G.Adj v)).card = 5 →
    ∃ u : Fin 5 → V,
      (∀ i : Fin 5, u i ∈ S.erase v ∧ G.Adj v (u i)) ∧
      Function.Injective u ∧
      ∀ c : V → Fin 5,
        (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c x ≠ c y) →
        Function.Injective (fun i => c (u i)) →
        ¬ KempeReach G (S.erase v) c (c (u 0)) (c (u 2)) (u 0) (u 2) ∨
        ¬ KempeReach G (S.erase v) c (c (u 1)) (c (u 3)) (u 1) (u 3)

/-- **Kempe's Elementary 5-Color Theorem (`Neon #11 Lemma 3.4A`):**
Every `PlanarKempeGraph` admits a proper vertex 5-coloring `χ : V → Fin 5`. -/
theorem kempe_five_color {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : PlanarKempeGraph G) :
    ∃ χ : V → Fin 5, ∀ x y : V, G.Adj x y → χ x ≠ χ y := by
  -- Strong induction on `S.card` for every `S : Finset V`.
  suffices hS : ∀ (n : ℕ) (S : Finset V), S.card = n →
      ∃ c : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y by
    obtain ⟨χ, hχ⟩ := hS (Fintype.card V) Finset.univ Finset.card_univ
    exact ⟨χ, fun x y hxy => hχ x (Finset.mem_univ x) y (Finset.mem_univ y) hxy⟩
  intro n
  induction n with
  | zero =>
    intro S hScard
    refine ⟨fun _ => 0, fun x hx => ?_⟩
    rw [Finset.card_eq_zero.mp hScard] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ k ih =>
    intro S hScard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvS, hvdeg⟩ := hG.exists_deg_le_five S hSne
    have hcard_erase : (S.erase v).card = k := by
      rw [Finset.card_erase_of_mem hvS, hScard]; rfl
    obtain ⟨c, hc_prop⟩ := ih (S.erase v) hcard_erase
    let N : Finset V := S.filter (G.Adj v)
    have hN_sub : N ⊆ S.erase v := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hwS, hvw⟩
      exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, hwS⟩
    -- Helper: extending any proper coloring `c'` of `S.erase v` when color `col` is absent on `N`.
    have extend_free : ∀ (c' : V → Fin 5) (col : Fin 5),
        (∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y → c' x ≠ c' y) →
        (∀ w ∈ N, c' w ≠ col) →
        ∃ χ : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
      intro c' col hc' hfree
      refine ⟨Function.update c' v col, fun x hx y hy hxy => ?_⟩
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        rw [Function.update_self, Function.update_of_ne hyv]
        exact (hfree y (Finset.mem_filter.mpr ⟨hy, hxy⟩)).symm
      · by_cases hyv : y = v
        · subst hyv
          rw [Function.update_self, Function.update_of_ne hxv]
          exact hfree x (Finset.mem_filter.mpr ⟨hx, hxy.symm⟩)
        · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc' x (Finset.mem_erase.mpr ⟨hxv, hx⟩) y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy
    by_cases hfree : ∃ col : Fin 5, ∀ w ∈ N, c w ≠ col
    · obtain ⟨col, hcol⟩ := hfree
      exact extend_free c col hc_prop hcol
    · push Not at hfree
      -- All 5 colors appear on `N`, forcing `N.card = 5`.
      have hN_ge5 : 5 ≤ N.card := by
        have hsurj : Finset.univ ⊆ N.image c := by
          intro col _
          obtain ⟨w, hwN, hcw⟩ := hfree col
          exact Finset.mem_image.mpr ⟨w, hwN, hcw⟩
        calc 5 = (Finset.univ : Finset (Fin 5)).card := by simp
          _ ≤ (N.image c).card := Finset.card_le_card hsurj
          _ ≤ N.card := Finset.card_image_le
      have hN_eq5 : N.card = 5 := le_antisymm hvdeg hN_ge5
      obtain ⟨u, hu_mem, hu_inj, hsep⟩ := hG.kempe_separation S v hvS hN_eq5
      -- `u : Fin 5 → V` bijects onto `N`.
      have hu_img : Finset.univ.image u = N := by
        refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
        · rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (hu_mem i).1, (hu_mem i).2⟩
        · rw [Finset.card_image_of_injective _ hu_inj, hN_eq5]; simp
      have hcu_surj : Function.Surjective (fun i : Fin 5 => c (u i)) := by
        intro col
        obtain ⟨w, hwN, hcw⟩ := hfree col
        rw [← hu_img] at hwN
        rcases Finset.mem_image.mp hwN with ⟨i, _, rfl⟩
        exact ⟨i, hcw⟩
      have hcu_inj : Function.Injective (fun i : Fin 5 => c (u i)) :=
        Finite.injective_iff_surjective.mpr hcu_surj
      -- Apply Kempe chain swap on whichever non-adjacent pair `(i, j)` is Kempe-disconnected.
      have hswap_step : ∀ (i j : Fin 5), i ≠ j →
          ¬ KempeReach G (S.erase v) c (c (u i)) (c (u j)) (u i) (u j) →
          ∃ χ : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → χ x ≠ χ y := by
        intro i j hij hdisconn
        let a := c (u i)
        let b := c (u j)
        have hab : a ≠ b := fun h => hij (hcu_inj h)
        let c' := kempeSwap G (S.erase v) c a b (u i)
        refine extend_free c' a (kempeSwap_proper hab (Or.inl rfl) hc_prop) ?_
        intro w hwN
        rw [← hu_img] at hwN
        rcases Finset.mem_image.mp hwN with ⟨k, _, rfl⟩
        dsimp only [c', kempeSwap]
        by_cases hki : k = i
        · subst hki
          have hrefl : KempeReach G (S.erase v) c a b (u k) (u k) := Relation.ReflTransGen.refl
          simp only [hrefl, ite_true, a]
          exact hab.symm
        · by_cases hkj : k = j
          · subst hkj
            have hnr : ¬ KempeReach G (S.erase v) c a b (u i) (u k) := hdisconn
            simp only [hnr, ite_false]
            exact hab.symm
          · have hck_a : c (u k) ≠ a := fun h => hki (hcu_inj h)
            have hck_b : c (u k) ≠ b := fun h => hkj (hcu_inj h)
            have hnot_reach : ¬ KempeReach G (S.erase v) c a b (u i) (u k) := fun hr => by
              rcases kempeReach_color_mem (Or.inl rfl) hr with h | h
              · exact hck_a h
              · exact hck_b h
            simp [hnot_reach, hck_a]
      rcases hsep c hc_prop hcu_inj with h02 | h13
      · exact hswap_step 0 2 (by decide) h02
      · exact hswap_step 1 3 (by decide) h13

/-! ### Exact `K₅` 2-Orientation Triple Partition (`I(5, 2) ⊔ σ(I(5, 2))`) -/

/-- The regular 5-tournament `I(5, 2)`: `i → i + 1, i + 2 (mod 5)`. -/
def tourI52 (i j : Fin 5) : Prop :=
  j - i = 1 ∨ j - i = 2

/-- The permuted 5-tournament `σ(I(5, 2))` (`σ(i) = 2i`): `i → i + 2, i + 4 (mod 5)`. -/
def tourI52Sigma (i j : Fin 5) : Prop :=
  j - i = 2 ∨ j - i = 4

/-- The directed 3-cycle `C₃` on `Fin 3`: `0 → 1 → 2 → 0`. -/
def tourC3 (i j : Fin 3) : Prop :=
  j - i = 1

/-- Whether three vertices form a directed 3-cycle under a binary relation `R`. -/
def IsDirCycle3 {α : Type*} (R : α → α → Prop) (a b c : α) : Prop :=
  (R a b ∧ R b c ∧ R c a) ∨ (R a c ∧ R c b ∧ R b a)

instance : DecidableRel tourI52 := fun i j => by unfold tourI52; infer_instance
instance : DecidableRel tourI52Sigma := fun i j => by unfold tourI52Sigma; infer_instance
instance : DecidableRel tourC3 := fun i j => by unfold tourC3; infer_instance
instance {α : Type*} (R : α → α → Prop) [DecidableRel R] (a b c : α) :
    Decidable (IsDirCycle3 R a b c) := by
  unfold IsDirCycle3; infer_instance

theorem tourI52_irrefl (i : Fin 5) : ¬ tourI52 i i := by revert i; decide
theorem tourI52_asym (i j : Fin 5) : tourI52 i j → ¬ tourI52 j i := by revert i j; decide
theorem tourI52_total (i j : Fin 5) : i ≠ j → tourI52 i j ∨ tourI52 j i := by revert i j; decide

theorem tourI52Sigma_irrefl (i : Fin 5) : ¬ tourI52Sigma i i := by revert i; decide
theorem tourI52Sigma_asym (i j : Fin 5) : tourI52Sigma i j → ¬ tourI52Sigma j i := by
  revert i j; decide
theorem tourI52Sigma_total (i j : Fin 5) : i ≠ j → tourI52Sigma i j ∨ tourI52Sigma j i := by
  revert i j; decide

theorem tourC3_all_triples (a b c : Fin 3) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsDirCycle3 tourC3 a b c := by
  revert a b c hab hbc hca; decide

/-- **Exact `K₅`-Triple 2-Orientation Partition (`Neon #11 Thm 3.4`):**
Every triangle `{a, b, c}` of `K₅` is a directed 3-cycle in **EXACTLY ONE** of `I(5, 2)` and
`σ(I(5, 2))` (`K₃(K₅) = T_{C₃}(I(5, 2)) ⊔ T_{C₃}(σ(I(5, 2)))`). -/
theorem k5_triple_two_orientation_partition (a b c : Fin 5)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    IsDirCycle3 tourI52 a b c ↔ ¬ IsDirCycle3 tourI52Sigma a b c := by
  revert a b c hab hbc hca; decide

/-! ### Undirected Triangles, Pullback Orientations & Zero-4CT Weighted Planar Tuza -/

/-- Undirected edges of a simple graph `G` represented as 2-element vertex subsets. -/
abbrev UndirEdge {V : Type*} (G : SimpleGraph V) : Type _ :=
  {e : Finset V // e.card = 2 ∧ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v}

/-- Undirected triangles of a simple graph `G` represented as 3-element vertex cliques. -/
abbrev UndirTriangle {V : Type*} (G : SimpleGraph V) : Type _ :=
  {t : Finset V // t.card = 3 ∧ ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v}

/-- Undirected triangle–edge incidence matrix `M_{K₃}(G)`. -/
noncomputable def undirTriMatrix {V : Type*} (G : SimpleGraph V) :
    Matrix (UndirTriangle G) (UndirEdge G) ℤ :=
  fun t e => if e.1 ⊆ t.1 then 1 else 0

/-- Whether an undirected triangle `t` becomes a directed 3-cycle under the orientation pulled
back along a coloring `χ : V → κ` from a tournament `R` on `κ`. -/
def IsDirTriUnder {V κ : Type*} {G : SimpleGraph V}
    (χ : V → κ) (R : κ → κ → Prop) (t : UndirTriangle G) : Prop :=
  ∃ a b c : V, a ∈ t.1 ∧ b ∈ t.1 ∧ c ∈ t.1 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
    IsDirCycle3 R (χ a) (χ b) (χ c)

/-- Every undirected triangle `t` contains an undirected edge `e ⊆ t`. -/
lemma undirTriangle_exists_edge {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (t : UndirTriangle G) : ∃ e : UndirEdge G, e.1 ⊆ t.1 := by
  obtain ⟨a, b, c, hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
  have hsub : ({a, b} : Finset V) ⊆ t.1 := by rw [hteq]; intro x hx; simp at hx ⊢; tauto
  refine ⟨⟨{a, b}, Finset.card_pair hab, fun u hu v hv huv =>
    t.2.2 u (hsub hu) v (hsub hv) huv⟩, hsub⟩

/-- **Exact Factor-1 Weighted Minimax for All 3-Colorable Planar Graphs (`Neon #11 Thm 3.4(1)`):**
If a finite simple graph `G` is properly 3-colorable and its cyclic-pullback oriented triangle
hypergraph carries a `PlanarTriangleSystem` (with `sys.mem t e ↔ e.1 ⊆ t.1`), then `M_{K₃}(G)`
is totally unimodular and `τ_△(G; c, w) = τ*_△(G; c, w) = ν*_△(G; c, w) = ν_△(G; c, w)`. -/
theorem three_colorable_planar_tuza_exact {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (χ : V → Fin 3) (hχ : ∀ u v : V, G.Adj u v → χ u ≠ χ v)
    (sys : PlanarTriangleSystem (UndirTriangle G) (UndirEdge G))
    (hmem : ∀ t e, sys.mem t e ↔ e.1 ⊆ t.1)
    (c : UndirEdge G → ℕ) (w : UndirTriangle G → ℕ) :
    (∀ t : UndirTriangle G, IsDirTriUnder χ tourC3 t) ∧
    IsTotallyUnimodular (undirTriMatrix G) ∧
    (tauInt (undirTriMatrix G) c w : ℝ) = tauStar (undirTriMatrix G) c w ∧
    tauStar (undirTriMatrix G) c w = nuStar (undirTriMatrix G) c w ∧
    nuStar (undirTriMatrix G) c w = (nuInt (undirTriMatrix G) c w : ℝ) := by
  have hall_dir : ∀ t : UndirTriangle G, IsDirTriUnder χ tourC3 t := by
    intro t
    obtain ⟨a, b, c', hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
    have ha : a ∈ t.1 := by rw [hteq]; simp
    have hb : b ∈ t.1 := by rw [hteq]; simp
    have hc' : c' ∈ t.1 := by rw [hteq]; simp
    exact ⟨a, b, c', ha, hb, hc', hab, hbc, hac.symm,
      tourC3_all_triples _ _ _ (hχ a b (t.2.2 a ha b hb hab))
        (hχ b c' (t.2.2 b hb c' hc' hbc)) (hχ c' a (t.2.2 c' hc' a ha hac.symm))⟩
  have hmat : undirTriMatrix G = sys.incidenceMatrix := by
    ext t e
    simp [undirTriMatrix, PlanarTriangleSystem.incidenceMatrix, hmem t e]
  have hmin := sys.weighted_minimax c w (fun t _ => by
    obtain ⟨e, he⟩ := undirTriangle_exists_edge t
    exact ⟨e, (hmem t e).mpr he⟩)
  rw [← hmat] at hmin
  exact ⟨hall_dir, hmat ▸ sys.isTotallyUnimodular, hmin.2⟩

/-- **Zero-4CT Pure-DATG Weighted Undirected Planar Tuza (`Neon #11 Thm 3.4(2)`):**
For EVERY finite simple graph `G` with a proper 5-coloring `χ : V → Fin 5` whose two pulled-back
oriented triangle families `𝒯₁ = T_{C₃}(D₁)` and `𝒯₂ = T_{C₃}(D₂)` (from `I(5, 2)` and
`σ(I(5, 2))`) carry `PlanarTriangleSystem`s, and EVERY nonnegative integer edge-cost vector `c`:
`τ_△(G; c) ≤ ν_{C₃}(D₁; c) + ν_{C₃}(D₂; c) ≤ 2 * ν_△(G; c)`. -/
theorem zero_4ct_weighted_planar_tuza_of_five_coloring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V}
    (χ : V → Fin 5) (hχ : ∀ u v : V, G.Adj u v → χ u ≠ χ v)
    (sys₁ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52 t} (UndirEdge G))
    (sys₂ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t} (UndirEdge G))
    (hmem₁ : ∀ t e, sys₁.mem t e ↔ e.1 ⊆ t.1.1)
    (hmem₂ : ∀ t e, sys₂.mem t e ↔ e.1 ⊆ t.1.1)
    (c : UndirEdge G → ℕ) :
    tauInt (undirTriMatrix G) c (fun _ => 1) ≤
      nuInt sys₁.incidenceMatrix c (fun _ => 1) + nuInt sys₂.incidenceMatrix c (fun _ => 1) ∧
    nuInt sys₁.incidenceMatrix c (fun _ => 1) + nuInt sys₂.incidenceMatrix c (fun _ => 1) ≤
      2 * nuInt (undirTriMatrix G) c (fun _ => 1) := by
  -- Every triangle of `G` falls into `sys₁` or `sys₂` by `k5_triple_two_orientation_partition`.
  have hcover_part : ∀ t : UndirTriangle G,
      IsDirTriUnder χ tourI52 t ∨ IsDirTriUnder χ tourI52Sigma t := by
    intro t
    obtain ⟨a, b, c', hab, hac, hbc, hteq⟩ := Finset.card_eq_three.mp t.2.1
    have ha : a ∈ t.1 := by rw [hteq]; simp
    have hb : b ∈ t.1 := by rw [hteq]; simp
    have hc' : c' ∈ t.1 := by rw [hteq]; simp
    have hpart := k5_triple_two_orientation_partition (χ a) (χ b) (χ c')
      (hχ a b (t.2.2 a ha b hb hab)) (hχ b c' (t.2.2 b hb c' hc' hbc))
      (hχ c' a (t.2.2 c' hc' a ha hac.symm))
    by_cases h1 : IsDirCycle3 tourI52 (χ a) (χ b) (χ c')
    · exact Or.inl ⟨a, b, c', ha, hb, hc', hab, hbc, hac.symm, h1⟩
    · exact Or.inr ⟨a, b, c', ha, hb, hc', hab, hbc, hac.symm, by
        by_contra h2; exact h1 (hpart.mpr h2)⟩
  -- Apply Planar Oriented `C₃`-TU minimax to BOTH `sys₁` and `sys₂`!
  obtain ⟨⟨x₁, y₁, hx₁, hy₁, heq₁⟩, htau1, hlp1, hnu1⟩ :=
    sys₁.weighted_minimax c (fun _ => 1) (fun t _ => by
      obtain ⟨e, he⟩ := undirTriangle_exists_edge t.1
      exact ⟨e, (hmem₁ t e).mpr he⟩)
  obtain ⟨⟨x₂, y₂, hx₂, hy₂, heq₂⟩, htau2, hlp2, hnu2⟩ :=
    sys₂.weighted_minimax c (fun _ => 1) (fun t _ => by
      obtain ⟨e, he⟩ := undirTriangle_exists_edge t.1
      exact ⟨e, (hmem₂ t e).mpr he⟩)
  -- Sum `x₁ + x₂` covers every undirected triangle of `G`.
  let xSum : UndirEdge G → ℕ := fun e => x₁ e + x₂ e
  have hxSum_cov : IsIntCover (undirTriMatrix G) (fun _ => 1) xSum := by
    intro t
    rcases hcover_part t with h1 | h2
    · have hcov1 := hx₁ ⟨t, h1⟩
      have hle : ∑ e : UndirEdge G, sys₁.incidenceMatrix ⟨t, h1⟩ e * (x₁ e : ℤ) ≤
          ∑ e : UndirEdge G, undirTriMatrix G t e * (xSum e : ℤ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hmeq : sys₁.incidenceMatrix ⟨t, h1⟩ e = undirTriMatrix G t e := by
          simp [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix, hmem₁]
        rw [hmeq]
        have hnn : 0 ≤ undirTriMatrix G t e := by dsimp only [undirTriMatrix]; split_ifs <;> norm_num
        have hxle : (x₁ e : ℤ) ≤ (xSum e : ℤ) := by dsimp only [xSum]; omega
        exact mul_le_mul_of_nonneg_left hxle hnn
      exact hcov1.trans hle
    · have hcov2 := hx₂ ⟨t, h2⟩
      have hle : ∑ e : UndirEdge G, sys₂.incidenceMatrix ⟨t, h2⟩ e * (x₂ e : ℤ) ≤
          ∑ e : UndirEdge G, undirTriMatrix G t e * (xSum e : ℤ) := by
        refine Finset.sum_le_sum fun e _ => ?_
        have hmeq : sys₂.incidenceMatrix ⟨t, h2⟩ e = undirTriMatrix G t e := by
          simp [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix, hmem₂]
        rw [hmeq]
        have hnn : 0 ≤ undirTriMatrix G t e := by dsimp only [undirTriMatrix]; split_ifs <;> norm_num
        have hxle : (x₂ e : ℤ) ≤ (xSum e : ℤ) := by dsimp only [xSum]; omega
        exact mul_le_mul_of_nonneg_left hxle hnn
      exact hcov2.trans hle
  have htau_le_sum : tauInt (undirTriMatrix G) c (fun _ => 1) ≤
      ∑ e : UndirEdge G, c e * x₁ e + ∑ e : UndirEdge G, c e * x₂ e := by
    have hcost : ∑ e : UndirEdge G, c e * xSum e =
        ∑ e : UndirEdge G, c e * x₁ e + ∑ e : UndirEdge G, c e * x₂ e := by
      dsimp only [xSum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [← hcost]
    exact Nat.sInf_le ⟨xSum, hxSum_cov, rfl⟩
  -- Both `y₁` and `y₂` lift to valid undirected triangle packings of `G`.
  have hbdd_G : BddAbove {v : ℕ | ∃ y : UndirTriangle G → ℕ,
      IsIntPacking (undirTriMatrix G) c y ∧ ∑ t : UndirTriangle G, 1 * y t = v} := by
    refine ⟨∑ e : UndirEdge G, c e * xSum e, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 := weak_packing_covering_le (isFracCover_of_isIntCover hxSum_cov)
      (isFracPacking_of_isIntPacking hy)
    have h2 : ((∑ t : UndirTriangle G, 1 * y t : ℕ) : ℝ) ≤
        ((∑ e : UndirEdge G, c e * xSum e : ℕ) : ℝ) := by simpa using h1
    exact_mod_cast h2
  have hnu1_le : ∑ t, 1 * y₁ t ≤ nuInt (undirTriMatrix G) c (fun _ => 1) := by
    let y₁' : UndirTriangle G → ℕ := fun t => if h : IsDirTriUnder χ tourI52 t then y₁ ⟨t, h⟩ else 0
    have hy₁'_pak : IsIntPacking (undirTriMatrix G) c y₁' := by
      intro e
      have hsum : ∑ t : UndirTriangle G, undirTriMatrix G t e * (y₁' t : ℤ) =
          ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52 t},
            sys₁.incidenceMatrix t e * (y₁ t : ℤ) := by
        have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52 t},
              sys₁.incidenceMatrix t e * (y₁ t : ℤ) =
            ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52 t}).image Subtype.val,
              undirTriMatrix G t e * (y₁' t : ℤ) := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmeq : sys₁.incidenceMatrix t e = undirTriMatrix G t.1 e := by
            dsimp only [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix]
            by_cases h : e.1 ⊆ t.1.1 <;> simp [h, hmem₁ t e]
          have hyeq : y₁' t.1 = y₁ t := by
            dsimp only [y₁']
            split_ifs with h
            · rfl
            · exact False.elim (h t.2)
          rw [hmeq, hyeq]
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
        dsimp only [y₁']
        split_ifs with h
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
        · simp
      rw [hsum]
      exact hy₁ e
    have hval_eq : ∑ t : UndirTriangle G, 1 * y₁' t = ∑ t, 1 * y₁ t := by
      have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52 t}, 1 * y₁ t =
          ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52 t}).image Subtype.val,
            1 * y₁' t := by
        rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hyeq : y₁' t.1 = y₁ t := by
          dsimp only [y₁']
          split_ifs with h
          · rfl
          · exact False.elim (h t.2)
        rw [hyeq]
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
      dsimp only [y₁']
      split_ifs with h
      · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
      · simp
    rw [← hval_eq]
    exact le_csSup hbdd_G ⟨y₁', hy₁'_pak, rfl⟩
  have hnu2_le : ∑ t, 1 * y₂ t ≤ nuInt (undirTriMatrix G) c (fun _ => 1) := by
    let y₂' : UndirTriangle G → ℕ := fun t => if h : IsDirTriUnder χ tourI52Sigma t then y₂ ⟨t, h⟩ else 0
    have hy₂'_pak : IsIntPacking (undirTriMatrix G) c y₂' := by
      intro e
      have hsum : ∑ t : UndirTriangle G, undirTriMatrix G t e * (y₂' t : ℤ) =
          ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t},
            sys₂.incidenceMatrix t e * (y₂ t : ℤ) := by
        have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t},
              sys₂.incidenceMatrix t e * (y₂ t : ℤ) =
            ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t}).image Subtype.val,
              undirTriMatrix G t e * (y₂' t : ℤ) := by
          rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmeq : sys₂.incidenceMatrix t e = undirTriMatrix G t.1 e := by
            dsimp only [PlanarTriangleSystem.incidenceMatrix, undirTriMatrix]
            by_cases h : e.1 ⊆ t.1.1 <;> simp [h, hmem₂ t e]
          have hyeq : y₂' t.1 = y₂ t := by
            dsimp only [y₂']
            split_ifs with h
            · rfl
            · exact False.elim (h t.2)
          rw [hmeq, hyeq]
        rw [h1]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
        dsimp only [y₂']
        split_ifs with h
        · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
        · simp
      rw [hsum]
      exact hy₂ e
    have hval_eq : ∑ t : UndirTriangle G, 1 * y₂' t = ∑ t, 1 * y₂ t := by
      have h1 : ∑ t : {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t}, 1 * y₂ t =
          ∑ t ∈ (Finset.univ : Finset {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t}).image Subtype.val,
            1 * y₂' t := by
        rw [Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hyeq : y₂' t.1 = y₂ t := by
          dsimp only [y₂']
          split_ifs with h
          · rfl
          · exact False.elim (h t.2)
        rw [hyeq]
      rw [h1]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot => ?_
      dsimp only [y₂']
      split_ifs with h
      · exfalso; exact hnot (Finset.mem_image.mpr ⟨⟨t, h⟩, Finset.mem_univ _, rfl⟩)
      · simp
    rw [← hval_eq]
    exact le_csSup hbdd_G ⟨y₂', hy₂'_pak, rfl⟩
  have hnu1_eq : nuInt sys₁.incidenceMatrix c (fun _ => 1) = ∑ t, 1 * y₁ t := by
    have hbdd1 : BddAbove {v : ℕ | ∃ y, IsIntPacking sys₁.incidenceMatrix c y ∧ ∑ t, 1 * y t = v} := by
      refine ⟨∑ e, c e * x₁ e, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₁) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₁ e : ℕ) : ℝ) := by simpa using h
      exact_mod_cast h'
    apply le_antisymm
    · refine csSup_le ⟨_, y₁, hy₁, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₁) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₁ e : ℕ) : ℝ) := by simpa using h
      have hnat : ∑ t, 1 * y t ≤ ∑ e, c e * x₁ e := by exact_mod_cast h'
      exact hnat.trans (le_of_eq heq₁)
    · exact le_csSup hbdd1 ⟨y₁, hy₁, rfl⟩
  have hnu2_eq : nuInt sys₂.incidenceMatrix c (fun _ => 1) = ∑ t, 1 * y₂ t := by
    have hbdd2 : BddAbove {v : ℕ | ∃ y, IsIntPacking sys₂.incidenceMatrix c y ∧ ∑ t, 1 * y t = v} := by
      refine ⟨∑ e, c e * x₂ e, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₂) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₂ e : ℕ) : ℝ) := by simpa using h
      exact_mod_cast h'
    apply le_antisymm
    · refine csSup_le ⟨_, y₂, hy₂, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have h := weak_packing_covering_le (isFracCover_of_isIntCover hx₂) (isFracPacking_of_isIntPacking hy)
      have h' : ((∑ t, 1 * y t : ℕ) : ℝ) ≤ ((∑ e, c e * x₂ e : ℕ) : ℝ) := by simpa using h
      have hnat : ∑ t, 1 * y t ≤ ∑ e, c e * x₂ e := by exact_mod_cast h'
      exact hnat.trans (le_of_eq heq₂)
    · exact le_csSup hbdd2 ⟨y₂, hy₂, rfl⟩
  have _ := htau1; have _ := hlp1; have _ := hnu1
  have _ := htau2; have _ := hlp2; have _ := hnu2
  omega

/-- **Full Zero-4CT Weighted Undirected Planar Tuza Theorem (`Neon #11 Thm 3.4`):**
Combines `kempe_five_color` + `k5_triple_two_orientation_partition` +
`planar_oriented_c3_totally_unimodular` directly on any `PlanarKempeGraph` whose pulled-back
orientations support `PlanarTriangleSystem`s! -/
theorem zero_4ct_weighted_planar_tuza {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hKempe : PlanarKempeGraph G)
    (hPlanarPullback : ∀ (χ : V → Fin 5), (∀ u v : V, G.Adj u v → χ u ≠ χ v) →
      (∃ sys₁ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52 t} (UndirEdge G),
        ∀ t e, sys₁.mem t e ↔ e.1 ⊆ t.1.1) ∧
      (∃ sys₂ : PlanarTriangleSystem {t : UndirTriangle G // IsDirTriUnder χ tourI52Sigma t} (UndirEdge G),
        ∀ t e, sys₂.mem t e ↔ e.1 ⊆ t.1.1))
    (c : UndirEdge G → ℕ) :
    tauInt (undirTriMatrix G) c (fun _ => 1) ≤ 2 * nuInt (undirTriMatrix G) c (fun _ => 1) := by
  obtain ⟨χ, hχ⟩ := kempe_five_color hKempe
  obtain ⟨⟨sys₁, hmem₁⟩, ⟨sys₂, hmem₂⟩⟩ := hPlanarPullback χ hχ
  have h := zero_4ct_weighted_planar_tuza_of_five_coloring χ hχ sys₁ sys₂ hmem₁ hmem₂ c
  omega

end Zero4CTPlanarTuza

/-! ## Section 4: Unified Sharp Piecewise-Linear `φ`-Rounding (`Neon #11 Thm 3.3`) -/

section UnifiedPhiRounding

/-- The sharp piecewise-linear rounding function (`Neon #11 Eq. (3.4)`):
`φ(x) = (3/2)x` on `[0, 1/3]`, `3x - 1/2` on `[1/3, 1/2]`, and `1` on `[1/2, ∞)`. -/
noncomputable def phi (x : ℝ) : ℝ :=
  if x ≤ 1 / 3 then (3 / 2 : ℝ) * x
  else if x ≤ 1 / 2 then 3 * x - 1 / 2
  else 1

lemma phi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ phi x := by
  unfold phi; split_ifs <;> linarith

lemma phi_le_one {x : ℝ} : phi x ≤ 1 := by
  unfold phi; split_ifs <;> linarith

lemma phi_le_two_mul {x : ℝ} (hx : 0 ≤ x) : phi x ≤ 2 * x := by
  unfold phi; split_ifs <;> linarith

lemma phi_eq_three_halves {x : ℝ} (hx : x ≤ 1 / 3) : phi x = (3 / 2 : ℝ) * x := by
  unfold phi; simp only [hx, ite_true]

lemma phi_eq_half_avg {x : ℝ} (_hx : 0 ≤ x) :
    (1 / 2 : ℝ) * min (3 * x) 1 + (1 / 2 : ℝ) * max 0 (min (6 * x - 2) 1) = phi x := by
  unfold phi
  by_cases h1 : x ≤ 1 / 3
  · simp only [h1, ite_true, min_eq_left (by linarith : 3 * x ≤ 1),
      min_eq_left (by linarith : 6 * x - 2 ≤ 1), max_eq_left (by linarith : 6 * x - 2 ≤ 0)]
    ring
  · simp only [h1, ite_false]
    by_cases h2 : x ≤ 1 / 2
    · simp only [h2, ite_true, min_eq_right (by linarith : 1 ≤ 3 * x),
        min_eq_left (by linarith : 6 * x - 2 ≤ 1), max_eq_right (by linarith : 0 ≤ 6 * x - 2)]
      ring
    · simp only [h2, ite_false, min_eq_right (by linarith : 1 ≤ 3 * x),
        min_eq_right (by linarith : 1 ≤ 6 * x - 2), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
      ring

/-- Midpoint grid `t_k = 1/3 + (k + 1/2) / (6 N) ∈ (1/3, 1/2)`. -/
private noncomputable def tGrid (N : ℕ) (k : Fin N) : ℝ :=
  1 / 3 + ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ))

private lemma tGrid_gt_third {N : ℕ} (hN : 0 < N) (k : Fin N) : (1 / 3 : ℝ) < tGrid N k := by
  dsimp only [tGrid]
  have hpos : (0 : ℝ) < ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ)) := by positivity
  linarith

private lemma tGrid_lt_half {N : ℕ} (hN : 0 < N) (k : Fin N) : tGrid N k < (1 / 2 : ℝ) := by
  dsimp only [tGrid]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_le : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
  have h1 : ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ)) < 1 / 6 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma card_filter_tGrid_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ((Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card : ℝ) ≤
      (N : ℝ) * max 0 (min (6 * x - 2) 1) + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases h1 : 6 * x - 2 ≤ 0
  · have hemp : Finset.univ.filter (fun k : Fin N => tGrid N k < x) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      linarith [tGrid_gt_third hN k]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hnn : 0 ≤ max (0 : ℝ) (min (6 * x - 2) 1) := le_max_left _ _
    nlinarith
  · by_cases h2 : 1 ≤ 6 * x - 2
    · have hmax : max (0 : ℝ) (min (6 * x - 2) 1) = 1 := by
        rw [min_eq_right h2]; norm_num
      rw [hmax, mul_one]
      have hle : (Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card ≤ N := by
        calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
          _ = N := by simp
      have hleR : ((Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hpos : 0 < 6 * x - 2 := not_le.mp h1
      have hlt1 : 6 * x - 2 < 1 := not_le.mp h2
      have hmax : max (0 : ℝ) (min (6 * x - 2) 1) = 6 * x - 2 := by
        rw [min_eq_left (le_of_lt hlt1), max_eq_right (le_of_lt hpos)]
      rw [hmax]
      let M : ℕ := Nat.ceil ((N : ℝ) * (6 * x - 2))
      have hsub : (Finset.univ.filter (fun k : Fin N => tGrid N k < x)).image Fin.val ⊆
          Finset.range M := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
        have hlt := (Finset.mem_filter.mp hk).2
        dsimp only [tGrid] at hlt
        have hkR : (k.val : ℝ) < (N : ℝ) * (6 * x - 2) := by
          have hdiv : ((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ)) < x - 1 / 3 := by linarith
          have hmul := (div_lt_iff₀ (by linarith : (0 : ℝ) < 6 * (N : ℝ))).mp hdiv
          linarith
        exact Finset.mem_range.mpr (by
          have : (k.val : ℝ) < (M : ℝ) := lt_of_lt_of_le hkR (Nat.le_ceil _)
          exact_mod_cast this)
      have hcard_le : (Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card ≤ M := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective]
        exact (Finset.card_le_card hsub).trans (by simp)
      have hcardR : ((Finset.univ.filter (fun k : Fin N => tGrid N k < x)).card : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast hcard_le
      have hceil : (M : ℝ) < (N : ℝ) * (6 * x - 2) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hN_pos) (le_of_lt hpos))
      linarith

private lemma card_filter_one_sub_two_tGrid_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card : ℝ) ≤
      (N : ℝ) * min (3 * x) 1 + 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases h1 : 1 ≤ 3 * x
  · rw [min_eq_right h1, mul_one]
    have hle : (Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card ≤ N := by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_filter_le _ _
        _ = N := by simp
    have hleR : ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hle
    linarith
  · have hlt1 : 3 * x < 1 := not_le.mp h1
    rw [min_eq_left (le_of_lt hlt1)]
    let M : ℕ := Nat.ceil ((N : ℝ) * (3 * x))
    have hsub : (Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).image
        (fun k : Fin N => (Fin.rev k).val) ⊆ Finset.range M := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hle := (Finset.mem_filter.mp hk).2
      dsimp only [tGrid] at hle
      have hrev : ((Fin.rev k).val : ℝ) = (N : ℝ) - 1 - (k.val : ℝ) := by
        have h1' : (Fin.rev k).val = N - (k.val + 1) := rfl
        have h2' : k.val + 1 ≤ N := k.isLt
        rw [h1', Nat.cast_sub h2', Nat.cast_add, Nat.cast_one]
        ring
      have hbound : ((Fin.rev k).val : ℝ) + 1 / 2 ≤ (N : ℝ) * (3 * x) := by
        have hdiv : 1 / 3 - x ≤ 2 * (((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ))) := by linarith
        have hmul : (1 / 3 - x) * (3 * (N : ℝ)) ≤ (k.val : ℝ) + 1 / 2 := by
          have : 2 * (((k.val : ℝ) + 1 / 2) / (6 * (N : ℝ))) = ((k.val : ℝ) + 1 / 2) / (3 * (N : ℝ)) := by
            ring
          rw [this, le_div_iff₀ (by linarith : (0 : ℝ) < 3 * (N : ℝ))] at hdiv
          exact hdiv
        linarith
      exact Finset.mem_range.mpr (by
        have : ((Fin.rev k).val : ℝ) < (M : ℝ) :=
          lt_of_lt_of_le (by linarith) (Nat.le_ceil _)
        exact_mod_cast this)
    have hinj : Function.Injective (fun k : Fin N => (Fin.rev k).val) :=
      Fin.val_injective.comp Fin.rev_injective
    have hcard_le : (Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card ≤ M := by
      rw [← Finset.card_image_of_injective _ hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hcardR : ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x)).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hcard_le
    have hceil : (M : ℝ) < (N : ℝ) * (3 * x) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hN_pos) (by linarith))
    linarith

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp),
      Finset.filter_union_filter_not_eq]

private lemma card_perm_lt_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    (e : V ≃ Fin (Fintype.card V)) {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun π : Equiv.Perm V => e (π u) < e (π v))).card =
      Fintype.card (Equiv.Perm V) := by
  let A := Finset.univ.filter (fun π : Equiv.Perm V => e (π u) < e (π v))
  let B := Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π u) < e (π v))
  have hsum : A.card + B.card = Fintype.card (Equiv.Perm V) := by
    rw [card_filter_add_not, Finset.card_univ]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun π _ => π * Equiv.swap u v) (fun π hπ => ?_) (fun π₁ _ π₂ _ h => ?_) (fun π hπ => ?_)
    · have hlt := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt.mpr (le_of_lt hlt)
    · exact mul_right_cancel h
    · refine ⟨π * Equiv.swap u v, ?_, by simp⟩
      have hnot := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have hne : e (π u) ≠ e (π v) := fun heq => huv (π.injective (e.injective heq))
      exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
  dsimp only [A, B] at hsum hAB
  omega

private lemma card_bool_eq_eq_half {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    2 * (Finset.univ.filter (fun χ : V → Bool => χ u = χ v)).card =
      Fintype.card (V → Bool) := by
  let A := Finset.univ.filter (fun χ : V → Bool => χ u = χ v)
  let B := Finset.univ.filter (fun χ : V → Bool => ¬ χ u = χ v)
  have hsum : A.card + B.card = Fintype.card (V → Bool) := by
    rw [card_filter_add_not, Finset.card_univ]
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun χ _ => Function.update χ u (!χ u))
      (fun χ hχ => ?_) (fun χ₁ _ χ₂ _ h => ?_) (fun χ hχ => ?_)
    · have heq := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Function.update_self, Function.update_of_ne huv.symm, heq]
      cases χ v <;> decide
    · funext w
      by_cases hw : w = u
      · subst hw
        have h1 := congrFun h w
        simp only [Function.update_self] at h1
        cases hc1 : χ₁ w <;> cases hc2 : χ₂ w <;> simp [hc1, hc2] at h1 ⊢
      · have h1 := congrFun h w
        simpa [Function.update_of_ne hw] using h1
    · refine ⟨Function.update χ u (!χ u), ?_, ?_⟩
      · have hne := (Finset.mem_filter.mp hχ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Function.update_self, Function.update_of_ne huv.symm]
        cases hcu : χ u <;> cases hcv : χ v <;> simp [hcu, hcv] at hne ⊢
      · funext w
        by_cases hw : w = u
        · subst hw; simp
        · simp [Function.update_of_ne hw]
  dsimp only [A, B] at hsum hAB
  omega

/-- **Unified Oriented `C₃` Piecewise-Linear `φ`-Rounding Theorem (`Neon #11 Thm 3.3(2)`):**
For ANY finite loopless oriented graph `adj : V → V → Prop` (`∀ v, ¬ adj v v`), nonnegative
integer arc costs `c`, and fractional directed-triangle cover `x ≥ 0` (`x(u,v) + x(v,w) + x(w,u) ≥ 1`
on every directed 3-cycle), there exists an integral directed-triangle arc cover `F` with cost
`c(F) ≤ ⌊∑_a c(a) φ(x(a))⌋ ≤ 2 ∑_a c(a) x(a)`! -/
theorem oriented_phi_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hloopless : ∀ v : V, ¬ adj v v)
    (c : {a : V × V // adj a.1 a.2} → ℕ)
    (x : {a : V × V // adj a.1 a.2} → ℝ)
    (hx_nn : ∀ a, 0 ≤ x a)
    (hx_cov : ∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
      1 ≤ x ⟨(u, v), huv⟩ + x ⟨(v, w), hvw⟩ + x ⟨(w, u), hwu⟩) :
    ∃ F : Finset {a : V × V // adj a.1 a.2},
      (∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
        ⟨(u, v), huv⟩ ∈ F ∨ ⟨(v, w), hvw⟩ ∈ F ∨ ⟨(w, u), hwu⟩ ∈ F) ∧
      ((∑ a ∈ F, c a : ℕ) : ℤ) ≤ ⌊∑ a, (c a : ℝ) * phi (x a)⌋ := by
  let Arc := {a : V × V // adj a.1 a.2}
  let e := Fintype.equivFin V
  -- Define `IsHit F` and minimum cover cost `τ : ℕ`.
  let IsHit (F : Finset Arc) : Prop :=
    ∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
      ⟨(u, v), huv⟩ ∈ F ∨ ⟨(v, w), hvw⟩ ∈ F ∨ ⟨(w, u), hwu⟩ ∈ F
  have hall_hit : IsHit Finset.univ := fun _ _ _ _ _ _ => Or.inl (Finset.mem_univ _)
  let hitFinsets : Finset (Finset Arc) := Finset.univ.filter IsHit
  have hhit_ne : hitFinsets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_hit⟩⟩
  obtain ⟨Fmin, hFmin_mem, hFmin_le⟩ := hitFinsets.exists_min_image (fun F => ∑ a ∈ F, c a) hhit_ne
  refine ⟨Fmin, (Finset.mem_filter.mp hFmin_mem).2, Int.le_floor.mpr ?_⟩
  -- Prove `(∑ a ∈ Fmin, c a : ℝ) ≤ (∑ a, c a * φ(x a)) + (∑ a, c a) / N` for every `N ≥ 1`.
  have hbound_N : ∀ N : ℕ, 0 < N →
      ((∑ a ∈ Fmin, c a : ℕ) : ℝ) ≤
        (∑ a : Arc, (c a : ℝ) * phi (x a)) + (∑ a : Arc, (c a : ℝ)) / (N : ℝ) := by
    intro N hN
    let Fof : Equiv.Perm V → Fin N → Finset Arc := fun π k =>
      Finset.univ.filter fun a =>
        (e (π a.1.1) < e (π a.1.2) ∧ tGrid N k < x a) ∨
        (¬ e (π a.1.1) < e (π a.1.2) ∧ 1 - 2 * tGrid N k ≤ x a)
    have hFof_hit : ∀ π k, IsHit (Fof π k) := by
      intro π k u v w huv hvw hwu
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨h1, h2, h3⟩
      have hnot1 : (e (π u) < e (π v) → x ⟨(u, v), huv⟩ ≤ tGrid N k) ∧
                   (e (π v) ≤ e (π u) → x ⟨(u, v), huv⟩ < 1 - 2 * tGrid N k) := by
        simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt, not_le] at h1
        exact h1
      have hnot2 : (e (π v) < e (π w) → x ⟨(v, w), hvw⟩ ≤ tGrid N k) ∧
                   (e (π w) ≤ e (π v) → x ⟨(v, w), hvw⟩ < 1 - 2 * tGrid N k) := by
        simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt, not_le] at h2
        exact h2
      have hnot3 : (e (π w) < e (π u) → x ⟨(w, u), hwu⟩ ≤ tGrid N k) ∧
                   (e (π u) ≤ e (π w) → x ⟨(w, u), hwu⟩ < 1 - 2 * tGrid N k) := by
        simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_lt, not_le] at h3
        exact h3
      have ht := tGrid_gt_third hN k
      have hcov := hx_cov u v w huv hvw hwu
      by_cases f1 : e (π u) < e (π v) <;> by_cases f2 : e (π v) < e (π w) <;> by_cases f3 : e (π w) < e (π u)
      · exact absurd (lt_trans (lt_trans f1 f2) f3) (lt_irrefl _)
      · linarith [hnot1.1 f1, hnot2.1 f2, hnot3.2 (not_lt.mp f3)]
      · linarith [hnot1.1 f1, hnot2.2 (not_lt.mp f2), hnot3.1 f3]
      · linarith [hnot1.1 f1, hnot2.2 (not_lt.mp f2), hnot3.2 (not_lt.mp f3)]
      · linarith [hnot1.2 (not_lt.mp f1), hnot2.1 f2, hnot3.1 f3]
      · linarith [hnot1.2 (not_lt.mp f1), hnot2.1 f2, hnot3.2 (not_lt.mp f3)]
      · linarith [hnot1.2 (not_lt.mp f1), hnot2.2 (not_lt.mp f2), hnot3.1 f3]
      · have huv_ne : u ≠ v := fun h => hloopless u (h ▸ huv)
        have hvw_ne : v ≠ w := fun h => hloopless v (h ▸ hvw)
        have hwu_ne : w ≠ u := fun h => hloopless w (h ▸ hwu)
        have g1 : e (π v) < e (π u) := lt_of_le_of_ne (not_lt.mp f1)
          (fun h => huv_ne (π.injective (e.injective h.symm)))
        have g2 : e (π w) < e (π v) := lt_of_le_of_ne (not_lt.mp f2)
          (fun h => hvw_ne (π.injective (e.injective h.symm)))
        have g3 : e (π u) < e (π w) := lt_of_le_of_ne (not_lt.mp f3)
          (fun h => hwu_ne (π.injective (e.injective h.symm)))
        exact absurd (lt_trans (lt_trans g3 g2) g1) (lt_irrefl _)
    -- Average cost over `Equiv.Perm V × Fin N`.
    let Pcard : ℝ := (Fintype.card (Equiv.Perm V) : ℝ)
    have hPpos : 0 < Pcard := Nat.cast_pos.mpr Fintype.card_pos
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmin_sum : Pcard * (N : ℝ) * ((∑ a ∈ Fmin, c a : ℕ) : ℝ) ≤
        ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) := by
      calc Pcard * (N : ℝ) * ((∑ a ∈ Fmin, c a : ℕ) : ℝ)
          = ∑ _π : Equiv.Perm V, ∑ _k : Fin N, ((∑ a ∈ Fmin, c a : ℕ) : ℝ) := by
              simp [Pcard, mul_assoc]
        _ ≤ ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k _ => ?_
              exact_mod_cast hFmin_le (Fof π k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFof_hit π k⟩)
    -- Swap sums and bound each arc `a` individually!
    have hswap_bound :
        ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) ≤
          ∑ a : Arc, (c a : ℝ) * (Pcard * ((N : ℝ) * phi (x a) + 1)) := by
      have hrew : ∑ π : Equiv.Perm V, ∑ k : Fin N, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) =
          ∑ a : Arc, (c a : ℝ) *
            ∑ π : Equiv.Perm V, ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) := by
        have h1 : ∀ π k, ((∑ a ∈ Fof π k, c a : ℕ) : ℝ) =
            ∑ a : Arc, (c a : ℝ) * (if a ∈ Fof π k then (1 : ℝ) else 0) := by
          intro π k
          simp only [Nat.cast_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π _ => by rw [Finset.mul_sum]
      rw [hrew]
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hne : a.1.1 ≠ a.1.2 := fun h => hloopless a.1.1 (h ▸ a.2)
      have hhalf := card_perm_lt_eq_half e hne
      have hhalfR : ((Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))).card : ℝ) =
          Pcard / 2 := by
        have hcast : (2 : ℝ) * ((Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))).card : ℝ) =
            (Fintype.card (Equiv.Perm V) : ℝ) := by exact_mod_cast hhalf
        dsimp only [Pcard]; linarith
      have hhalfNegR : ((Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π a.1.1) < e (π a.1.2))).card : ℝ) =
          Pcard / 2 := by
        have htot := card_filter_add_not (Finset.univ : Finset (Equiv.Perm V))
          (fun π => e (π a.1.1) < e (π a.1.2))
        have htotR : ((Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))).card : ℝ) +
            ((Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π a.1.1) < e (π a.1.2))).card : ℝ) =
            (Fintype.card (Equiv.Perm V) : ℝ) := by
          have : _ = Fintype.card (Equiv.Perm V) := htot.trans Finset.card_univ
          exact_mod_cast this
        dsimp only [Pcard] at hhalfR ⊢; linarith
      -- Split the sum over `π` into forward and backward permutations.
      have hsplit_π :
          ∑ π : Equiv.Perm V, ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) =
            (Pcard / 2) * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x a)).card : ℝ) +
            (Pcard / 2) * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x a)).card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2))]
        congr 1
        · have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm V => e (π a.1.1) < e (π a.1.2)),
              ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun k : Fin N => tGrid N k < x a)).card : ℝ) := by
            intro π hπ
            have hf := (Finset.mem_filter.mp hπ).2
            simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, hf, not_true_eq_false,
              false_and, or_false, true_and]
            simp
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfR]
        · have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm V => ¬ e (π a.1.1) < e (π a.1.2)),
              ∑ k : Fin N, (if a ∈ Fof π k then (1 : ℝ) else 0) =
                ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x a)).card : ℝ) := by
            intro π hπ
            have hf := (Finset.mem_filter.mp hπ).2
            simp only [Fof, Finset.mem_filter, Finset.mem_univ, true_and, hf, false_and,
              not_false_eq_true, true_and, false_or]
            simp
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfNegR]
      rw [hsplit_π]
      have h1 := card_filter_tGrid_lt hN (x a)
      have h2 := card_filter_one_sub_two_tGrid_le hN (hx_nn a)
      have hphi := phi_eq_half_avg (hx_nn a)
      have hPnn : 0 ≤ Pcard / 2 := by linarith
      calc Pcard / 2 * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x a)).card : ℝ) +
           Pcard / 2 * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x a)).card : ℝ)
          ≤ Pcard / 2 * ((N : ℝ) * max 0 (min (6 * x a - 2) 1) + 1) +
            Pcard / 2 * ((N : ℝ) * min (3 * x a) 1 + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hPnn) (mul_le_mul_of_nonneg_left h2 hPnn)
        _ = Pcard * ((N : ℝ) * ((1 / 2 : ℝ) * min (3 * x a) 1 + (1 / 2 : ℝ) * max 0 (min (6 * x a - 2) 1)) + 1) := by ring
        _ = Pcard * ((N : ℝ) * phi (x a) + 1) := by rw [hphi]
    have hcomb : Pcard * (N : ℝ) * ((∑ a ∈ Fmin, c a : ℕ) : ℝ) ≤
        Pcard * (N : ℝ) * ((∑ a : Arc, (c a : ℝ) * phi (x a)) + (∑ a : Arc, (c a : ℝ)) / (N : ℝ)) := by
      have hrhs : ∑ a : Arc, (c a : ℝ) * (Pcard * ((N : ℝ) * phi (x a) + 1)) =
          Pcard * (N : ℝ) * ((∑ a : Arc, (c a : ℝ) * phi (x a)) + (∑ a : Arc, (c a : ℝ)) / (N : ℝ)) := by
        have hdiv_cancel : Pcard * (N : ℝ) * ((∑ a : Arc, (c a : ℝ)) / (N : ℝ)) =
            Pcard * ∑ a : Arc, (c a : ℝ) := by
          field_simp [ne_of_gt hNpos]
        rw [mul_add, hdiv_cancel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      linarith
    exact le_of_mul_le_mul_left hcomb (mul_pos hPpos hNpos)
  -- Letting `N → ∞` eliminates the `(∑ c a) / N` slack!
  by_contra hlt
  have hgap : 0 < ((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a) := by
    have : (∑ a : Arc, (c a : ℝ) * phi (x a)) < ((∑ a ∈ Fmin, c a : ℕ) : ℝ) := not_le.mp hlt
    linarith
  let Ctot : ℝ := ∑ a : Arc, (c a : ℝ)
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun a _ => Nat.cast_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (Ctot / (((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a)))
  have hN1 : 0 < N + 1 := Nat.succ_pos N
  have hN1_gt : Ctot / (((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a)) < (N + 1 : ℝ) := by
    linarith
  have hdiv_lt : Ctot / ((N + 1 : ℕ) : ℝ) < ((∑ a ∈ Fmin, c a : ℕ) : ℝ) - ∑ a : Arc, (c a : ℝ) * phi (x a) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    have hmul := (div_lt_iff₀ hgap).mp hN1_gt
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    linarith
  have hstep := hbound_N (N + 1) hN1
  dsimp only [Ctot] at hdiv_lt
  linarith

/-- **Oriented `φ`-Rounding Corollaries (`≤ 2 τ*` universally, and `≤ ⌊(3/2) τ*⌋` when `x ≤ 1/3`):** -/
theorem oriented_phi_rounding_corollaries {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (hloopless : ∀ v : V, ¬ adj v v)
    (c : {a : V × V // adj a.1 a.2} → ℕ)
    (x : {a : V × V // adj a.1 a.2} → ℝ)
    (hx_nn : ∀ a, 0 ≤ x a)
    (hx_cov : ∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
      1 ≤ x ⟨(u, v), huv⟩ + x ⟨(v, w), hvw⟩ + x ⟨(w, u), hwu⟩) :
    ∃ F : Finset {a : V × V // adj a.1 a.2},
      (∀ (u v w : V) (huv : adj u v) (hvw : adj v w) (hwu : adj w u),
        ⟨(u, v), huv⟩ ∈ F ∨ ⟨(v, w), hvw⟩ ∈ F ∨ ⟨(w, u), hwu⟩ ∈ F) ∧
      ((∑ a ∈ F, c a : ℕ) : ℝ) ≤ 2 * ∑ a, (c a : ℝ) * x a ∧
      ((∀ a, x a ≤ 1 / 3) → ((∑ a ∈ F, c a : ℕ) : ℤ) ≤ ⌊(3 / 2 : ℝ) * ∑ a, (c a : ℝ) * x a⌋) := by
  obtain ⟨F, hF_hit, hF_phi⟩ := oriented_phi_rounding adj hloopless c x hx_nn hx_cov
  refine ⟨F, hF_hit, ?_, ?_⟩
  · have h1 : ((∑ a ∈ F, c a : ℕ) : ℝ) ≤ ∑ a, (c a : ℝ) * phi (x a) := by
      have := Int.le_floor.mp hF_phi
      exact_mod_cast this
    calc ((∑ a ∈ F, c a : ℕ) : ℝ)
        ≤ ∑ a, (c a : ℝ) * phi (x a) := h1
      _ ≤ ∑ a, (c a : ℝ) * (2 * x a) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (phi_le_two_mul (hx_nn a)) (Nat.cast_nonneg _)
      _ = 2 * ∑ a, (c a : ℝ) * x a := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  · intro hle
    have heq : ∑ a, (c a : ℝ) * phi (x a) = (3 / 2 : ℝ) * ∑ a, (c a : ℝ) * x a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by rw [phi_eq_three_halves (hle a)]; ring
    rwa [heq] at hF_phi

/-- Every undirected triangle `t` has exactly three distinct edges `{a, b}`, `{a, d}`, `{b, d}`. -/
private lemma undirTriangle_three_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : UndirTriangle G) :
    ∃ (a b d : V) (eab ead ebd : UndirEdge G),
      eab.1 = {a, b} ∧ ead.1 = {a, d} ∧ ebd.1 = {b, d} ∧
      eab ≠ ead ∧ eab ≠ ebd ∧ ead ≠ ebd ∧
      eab.1 ⊆ t.1 ∧ ead.1 ⊆ t.1 ∧ ebd.1 ⊆ t.1 ∧
      Finset.univ.filter (fun e : UndirEdge G => e.1 ⊆ t.1) = {eab, ead, ebd} := by
  obtain ⟨a, b, d, hab, had, hbd, hteq⟩ := Finset.card_eq_three.mp t.2.1
  have hsub_ab : ({a, b} : Finset V) ⊆ t.1 := by
    intro z hz; rw [hteq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
  have hsub_ad : ({a, d} : Finset V) ⊆ t.1 := by
    intro z hz; rw [hteq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl)
  have hsub_bd : ({b, d} : Finset V) ⊆ t.1 := by
    intro z hz; rw [hteq]; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  let eab : UndirEdge G := ⟨{a, b}, Finset.card_pair hab,
    fun u hu v hv huv => t.2.2 u (hsub_ab hu) v (hsub_ab hv) huv⟩
  let ead : UndirEdge G := ⟨{a, d}, Finset.card_pair had,
    fun u hu v hv huv => t.2.2 u (hsub_ad hu) v (hsub_ad hv) huv⟩
  let ebd : UndirEdge G := ⟨{b, d}, Finset.card_pair hbd,
    fun u hu v hv huv => t.2.2 u (hsub_bd hu) v (hsub_bd hv) huv⟩
  have hne1 : eab ≠ ead := fun h => by
    have hv : ({a, b} : Finset V) = {a, d} := congrArg Subtype.val h
    have hd_in : d ∈ ({a, b} : Finset V) := by rw [hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h1 | h2
    · exact had h1.symm
    · exact hbd h2.symm
  have hne2 : eab ≠ ebd := fun h => by
    have hv : ({a, b} : Finset V) = {b, d} := congrArg Subtype.val h
    have hd_in : d ∈ ({a, b} : Finset V) := by rw [hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
    rcases hd_in with h1 | h2
    · exact had h1.symm
    · exact hbd h2.symm
  have hne3 : ead ≠ ebd := fun h => by
    have hv : ({a, d} : Finset V) = {b, d} := congrArg Subtype.val h
    have hb_in : b ∈ ({a, d} : Finset V) := by rw [hv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
    rcases hb_in with h1 | h2
    · exact hab h1.symm
    · exact hbd h2
  refine ⟨a, b, d, eab, ead, ebd, rfl, rfl, rfl, hne1, hne2, hne3, hsub_ab, hsub_ad, hsub_bd, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsub
    obtain ⟨u, v, huv, heeq⟩ := Finset.card_eq_two.mp e.2.1
    have hu : u ∈ t.1 := hsub (by rw [heeq]; simp)
    have hv : v ∈ t.1 := hsub (by rw [heeq]; simp)
    rw [hteq] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact Or.inl (Subtype.ext heeq)
    · exact Or.inr (Or.inl (Subtype.ext heeq))
    · exact Or.inl (Subtype.ext (heeq.trans (Finset.pair_comm u v)))
    · exact absurd rfl huv
    · exact Or.inr (Or.inr (Subtype.ext heeq))
    · exact Or.inr (Or.inl (Subtype.ext (heeq.trans (Finset.pair_comm u v))))
    · exact Or.inr (Or.inr (Subtype.ext (heeq.trans (Finset.pair_comm u v))))
    · exact absurd rfl huv
  · rintro (rfl | rfl | rfl)
    · exact hsub_ab
    · exact hsub_ad
    · exact hsub_bd

/-- Whether an undirected edge `e` is monochromatic under a 2-coloring `χ : V → Bool`. -/
private def undirEdgeMono {V : Type*} {G : SimpleGraph V} (χ : V → Bool) (e : UndirEdge G) : Prop :=
  ∀ u ∈ e.1, ∀ v ∈ e.1, χ u = χ v

private lemma undirEdgeMono_pair_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (χ : V → Bool) (u v : V) (e : UndirEdge G) (he : e.1 = {u, v}) :
    undirEdgeMono χ e ↔ χ u = χ v := by
  constructor
  · intro hm; exact hm u (by rw [he]; simp) v (by rw [he]; simp)
  · intro heq x hx y hy
    rw [he] at hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [heq]

/-- Thresholded edge set picked by random 2-coloring `χ` and grid threshold `tGrid N k`. -/
private noncomputable def undirPhiSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : UndirEdge G → ℝ) (N : ℕ) (χ : V → Bool) (k : Fin N) :
    Finset (UndirEdge G) :=
  Finset.univ.filter fun e =>
    (undirEdgeMono χ e ∧ 1 - 2 * tGrid N k ≤ x e) ∨
    (¬ undirEdgeMono χ e ∧ tGrid N k < x e)

private lemma undirPhiSet_hits {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : UndirEdge G → ℝ) (N : ℕ) (hN : 0 < N)
    (hx_cov : ∀ t : UndirTriangle G,
      1 ≤ ∑ e ∈ Finset.univ.filter (fun e : UndirEdge G => e.1 ⊆ t.1), x e)
    (χ : V → Bool) (k : Fin N) (t : UndirTriangle G) :
    ∃ e ∈ undirPhiSet G x N χ k, e.1 ⊆ t.1 := by
  obtain ⟨a, b, d, eab, ead, ebd, heab, head, hebd, hne1, hne2, hne3,
    hsub_ab, hsub_ad, hsub_bd, htri_edges⟩ := undirTriangle_three_edges G t
  have hcov := hx_cov t
  rw [htri_edges, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
    Finset.sum_singleton] at hcov
  by_contra hnone
  push Not at hnone
  have hnot : ∀ e' : UndirEdge G, e'.1 ⊆ t.1 →
      (undirEdgeMono χ e' → x e' < 1 - 2 * tGrid N k) ∧
      (¬ undirEdgeMono χ e' → x e' ≤ tGrid N k) := by
    intro e' hsub
    have hm : e' ∉ undirPhiSet G x N χ k := fun h => hnone e' h hsub
    simp only [undirPhiSet, Finset.mem_filter, Finset.mem_univ, true_and,
      not_or, not_and, not_lt, not_le] at hm
    exact hm
  have hb_ab := hnot eab hsub_ab
  have hb_ad := hnot ead hsub_ad
  have hb_bd := hnot ebd hsub_bd
  have ht := tGrid_gt_third hN k
  have hab_iff := undirEdgeMono_pair_iff χ a b eab heab
  have had_iff := undirEdgeMono_pair_iff χ a d ead head
  have hbd_iff := undirEdgeMono_pair_iff χ b d ebd hebd
  cases hca : χ a <;> cases hcb : χ b <;> cases hcd : χ d
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])), hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]
  · linarith [hb_ab.2 (fun h => by have := hab_iff.mp h; rw [hca, hcb] at this; exact Bool.noConfusion this),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.2 (fun h => by have := had_iff.mp h; rw [hca, hcd] at this; exact Bool.noConfusion this),
      hb_bd.2 (fun h => by have := hbd_iff.mp h; rw [hcb, hcd] at this; exact Bool.noConfusion this)]
  · linarith [hb_ab.1 (hab_iff.mpr (by rw [hca, hcb])),
      hb_ad.1 (had_iff.mpr (by rw [hca, hcd])), hb_bd.1 (hbd_iff.mpr (by rw [hcb, hcd]))]

private lemma undirPhiSet_edge_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (x : UndirEdge G → ℝ) (N : ℕ) (hN : 0 < N)
    (e : UndirEdge G) (hxe : 0 ≤ x e) :
    ∑ χ : V → Bool, ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) ≤
      (Fintype.card (V → Bool) : ℝ) * ((N : ℝ) * phi (x e) + 1) := by
  let Bcard : ℝ := (Fintype.card (V → Bool) : ℝ)
  obtain ⟨u, v, huv, heeq⟩ := Finset.card_eq_two.mp e.2.1
  have hflt_eq : Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e) =
      Finset.univ.filter (fun χ : V → Bool => χ u = χ v) := by
    ext χ; simp [undirEdgeMono_pair_iff χ u v e heeq]
  have hhalfR : ((Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e)).card : ℝ) = Bcard / 2 := by
    rw [hflt_eq]
    have hcast : (2 : ℝ) * ((Finset.univ.filter (fun χ : V → Bool => χ u = χ v)).card : ℝ) =
        (Fintype.card (V → Bool) : ℝ) := by exact_mod_cast card_bool_eq_eq_half huv
    dsimp only [Bcard]; linarith
  have hhalfNegR : ((Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e)).card : ℝ) = Bcard / 2 := by
    have htot := card_filter_add_not (Finset.univ : Finset (V → Bool)) (fun χ => undirEdgeMono χ e)
    have htotR : ((Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e)).card : ℝ) +
        ((Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e)).card : ℝ) =
        (Fintype.card (V → Bool) : ℝ) := by
      have : _ = Fintype.card (V → Bool) := htot.trans Finset.card_univ
      exact_mod_cast this
    dsimp only [Bcard] at hhalfR ⊢; linarith
  have hpart1 :
      ∑ χ ∈ Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e),
          ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) := by
    have hconst : ∀ χ ∈ Finset.univ.filter (fun χ : V → Bool => undirEdgeMono χ e),
        ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) := by
      intro χ hχ
      have hm := (Finset.mem_filter.mp hχ).2
      have hite : ∀ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          if 1 - 2 * tGrid N k ≤ x e then (1 : ℝ) else 0 := fun k => by
        simp only [undirPhiSet, Finset.mem_filter, Finset.mem_univ, true_and, hm,
          not_true_eq_false, false_and, or_false]
      simp_rw [hite]
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfR]
  have hpart2 :
      ∑ χ ∈ Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e),
          ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ) := by
    have hconst : ∀ χ ∈ Finset.univ.filter (fun χ : V → Bool => ¬ undirEdgeMono χ e),
        ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ) := by
      intro χ hχ
      have hm := (Finset.mem_filter.mp hχ).2
      have hite : ∀ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
          if tGrid N k < x e then (1 : ℝ) else 0 := fun k => by
        simp only [undirPhiSet, Finset.mem_filter, Finset.mem_univ, true_and, hm,
          false_and, not_false_eq_true, false_or]
      simp_rw [hite]
      simp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hhalfNegR]
  have hsplit :
      ∑ χ : V → Bool, ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) =
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) +
        (Bcard / 2) * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : V → Bool => undirEdgeMono χ e),
      hpart1, hpart2]
  rw [hsplit]
  have h1 := card_filter_tGrid_lt hN (x e)
  have h2 := card_filter_one_sub_two_tGrid_le hN hxe
  have hphi := phi_eq_half_avg hxe
  have hBnn : 0 ≤ Bcard / 2 := by positivity
  calc Bcard / 2 * ((Finset.univ.filter (fun k : Fin N => 1 - 2 * tGrid N k ≤ x e)).card : ℝ) +
       Bcard / 2 * ((Finset.univ.filter (fun k : Fin N => tGrid N k < x e)).card : ℝ)
      ≤ Bcard / 2 * ((N : ℝ) * min (3 * x e) 1 + 1) +
        Bcard / 2 * ((N : ℝ) * max 0 (min (6 * x e - 2) 1) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left h2 hBnn) (mul_le_mul_of_nonneg_left h1 hBnn)
    _ = Bcard * ((N : ℝ) * ((1 / 2 : ℝ) * min (3 * x e) 1 + (1 / 2 : ℝ) * max 0 (min (6 * x e - 2) 1)) + 1) := by ring
    _ = Bcard * ((N : ℝ) * phi (x e) + 1) := by rw [hphi]

/-- **Unified Undirected `K₃` Piecewise-Linear `φ`-Rounding Theorem (`Neon #11 Thm 3.3(2)`):**
For ANY finite simple undirected graph `G`, nonnegative integer edge costs `c`, and fractional
triangle cover `x ≥ 0`, random 2-coloring rounding yields an integral triangle edge cover `F` with
`c(F) ≤ ⌊∑_e c(e) φ(x(e))⌋ ≤ 2 ∑_e c(e) x(e)` (and `c(F) ≤ ⌊(3/2) ∑_e c(e) x(e)⌋` whenever
`x(e) ≤ 1/3` everywhere, strictly sharpening Krivelevich's `2 τ*`!). -/
theorem undirected_phi_rounding {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (c : UndirEdge G → ℕ) (x : UndirEdge G → ℝ)
    (hx_nn : ∀ e, 0 ≤ x e)
    (hx_cov : ∀ t : UndirTriangle G, 1 ≤ ∑ e ∈ Finset.univ.filter (fun e : UndirEdge G => e.1 ⊆ t.1), x e) :
    ∃ F : Finset (UndirEdge G),
      (∀ t : UndirTriangle G, ∃ e ∈ F, e.1 ⊆ t.1) ∧
      ((∑ e ∈ F, c e : ℕ) : ℤ) ≤ ⌊∑ e, (c e : ℝ) * phi (x e)⌋ ∧
      ((∑ e ∈ F, c e : ℕ) : ℝ) ≤ 2 * ∑ e, (c e : ℝ) * x e ∧
      ((∀ e, x e ≤ 1 / 3) → ((∑ e ∈ F, c e : ℕ) : ℤ) ≤ ⌊(3 / 2 : ℝ) * ∑ e, (c e : ℝ) * x e⌋) := by
  let IsHit (F : Finset (UndirEdge G)) : Prop := ∀ t : UndirTriangle G, ∃ e ∈ F, e.1 ⊆ t.1
  have hall_hit : IsHit Finset.univ := fun t => by
    obtain ⟨e, he⟩ := undirTriangle_exists_edge t
    exact ⟨e, Finset.mem_univ e, he⟩
  let hitFinsets : Finset (Finset (UndirEdge G)) := Finset.univ.filter IsHit
  have hhit_ne : hitFinsets.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_hit⟩⟩
  obtain ⟨Fmin, hFmin_mem, hFmin_le⟩ := hitFinsets.exists_min_image (fun F => ∑ e ∈ F, c e) hhit_ne
  have hbound_N : ∀ N : ℕ, 0 < N →
      ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤
        (∑ e : UndirEdge G, (c e : ℝ) * phi (x e)) + (∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ) := by
    intro N hN
    let Bcard : ℝ := (Fintype.card (V → Bool) : ℝ)
    have hBpos : 0 < Bcard := Nat.cast_pos.mpr Fintype.card_pos
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmin_sum : Bcard * (N : ℝ) * ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤
        ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) := by
      calc Bcard * (N : ℝ) * ((∑ e ∈ Fmin, c e : ℕ) : ℝ)
          = ∑ _χ : V → Bool, ∑ _k : Fin N, ((∑ e ∈ Fmin, c e : ℕ) : ℝ) := by
              simp [Bcard, mul_assoc]
        _ ≤ ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun k _ => ?_
              exact_mod_cast hFmin_le (undirPhiSet G x N χ k)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, undirPhiSet_hits G x N hN hx_cov χ k⟩)
    have hswap_bound :
        ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) ≤
          ∑ e : UndirEdge G, (c e : ℝ) * (Bcard * ((N : ℝ) * phi (x e) + 1)) := by
      have hrew : ∑ χ : V → Bool, ∑ k : Fin N, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) =
          ∑ e : UndirEdge G, (c e : ℝ) *
            ∑ χ : V → Bool, ∑ k : Fin N, (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) := by
        have h1 : ∀ χ k, ((∑ e ∈ undirPhiSet G x N χ k, c e : ℕ) : ℝ) =
            ∑ e : UndirEdge G, (c e : ℝ) * (if e ∈ undirPhiSet G x N χ k then (1 : ℝ) else 0) := by
          intro χ k
          simp only [Nat.cast_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
        simp_rw [h1]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin N))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by rw [Finset.mul_sum]
      rw [hrew]
      refine Finset.sum_le_sum fun e _ =>
        mul_le_mul_of_nonneg_left (undirPhiSet_edge_count G x N hN e (hx_nn e)) (Nat.cast_nonneg _)
    have hcomb : Bcard * (N : ℝ) * ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤
        Bcard * (N : ℝ) * ((∑ e : UndirEdge G, (c e : ℝ) * phi (x e)) + (∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ)) := by
      have hrhs : ∑ e : UndirEdge G, (c e : ℝ) * (Bcard * ((N : ℝ) * phi (x e) + 1)) =
          Bcard * (N : ℝ) * ((∑ e : UndirEdge G, (c e : ℝ) * phi (x e)) + (∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ)) := by
        have hdiv_cancel : Bcard * (N : ℝ) * ((∑ e : UndirEdge G, (c e : ℝ)) / (N : ℝ)) =
            Bcard * ∑ e : UndirEdge G, (c e : ℝ) := by
          field_simp [ne_of_gt hNpos]
        rw [mul_add, hdiv_cancel, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      linarith
    exact le_of_mul_le_mul_left hcomb (mul_pos hBpos hNpos)
  have hphi_le : ((∑ e ∈ Fmin, c e : ℕ) : ℝ) ≤ ∑ e : UndirEdge G, (c e : ℝ) * phi (x e) := by
    by_contra hlt
    have hgap : 0 < ((∑ e ∈ Fmin, c e : ℕ) : ℝ) - ∑ e : UndirEdge G, (c e : ℝ) * phi (x e) := by
      have := not_le.mp hlt; linarith
    let Ctot : ℝ := ∑ e : UndirEdge G, (c e : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt (Ctot / (((∑ e ∈ Fmin, c e : ℕ) : ℝ) - ∑ e : UndirEdge G, (c e : ℝ) * phi (x e)))
    have hN1 : 0 < N + 1 := Nat.succ_pos N
    have hdiv_lt : Ctot / ((N + 1 : ℕ) : ℝ) <
        ((∑ e ∈ Fmin, c e : ℕ) : ℝ) - ∑ e : UndirEdge G, (c e : ℝ) * phi (x e) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
      have hmul := (div_lt_iff₀ hgap).mp (by linarith : Ctot / _ < (N + 1 : ℝ))
      have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
      rw [hcast]
      linarith
    have hstep := hbound_N (N + 1) hN1
    dsimp only [Ctot] at hdiv_lt
    linarith
  refine ⟨Fmin, (Finset.mem_filter.mp hFmin_mem).2, Int.le_floor.mpr (by exact_mod_cast hphi_le), ?_, ?_⟩
  · calc ((∑ e ∈ Fmin, c e : ℕ) : ℝ)
        ≤ ∑ e, (c e : ℝ) * phi (x e) := hphi_le
      _ ≤ ∑ e, (c e : ℝ) * (2 * x e) :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (phi_le_two_mul (hx_nn e)) (Nat.cast_nonneg _)
      _ = 2 * ∑ e, (c e : ℝ) * x e := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
  · intro hle
    have heq : ∑ e, (c e : ℝ) * phi (x e) = (3 / 2 : ℝ) * ∑ e, (c e : ℝ) * x e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by rw [phi_eq_three_halves (hle e)]; ring
    rw [heq] at hphi_le
    exact Int.le_floor.mpr (by exact_mod_cast hphi_le)

end UnifiedPhiRounding

/-! ## Section 5: Laminar Cut TU, Cross-Free Dicut TU & Network-Matrix TU (`Neon #6 Thm 2.2`) -/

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

/-- **Cross-Free Dicut Incidence Matrix TU (`Neon #6 Thm 2.2`):**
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

/-- **Cross-Free Dicut Network-Matrix TU Theorem (`Neon #6 Thm 2.2`):**
The dicut–arc incidence matrix of ANY cross-free family of dicut shores is totally unimodular! -/
theorem crossFree_dicut_isTotallyUnimodular {V A : Type*} [Fintype V]
    (ℱ : Finset (Finset V)) (hcf : IsCrossFree ℱ) (arc : A → V × V)
    (hdicut : ∀ U ∈ ℱ, ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) :
    IsTotallyUnimodular (dicutMatrix ℱ arc) :=
  isTotallyUnimodular_of_equitableRowSigning (crossFree_dicut_equitableRowSigning ℱ hcf arc hdicut)

/-- **Weighted Integral Minimax on Cross-Free Dicuts (`Neon #6 Thm 2.2`):** -/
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

/-- **Tutte's Network-Matrix Total Unimodularity Theorem (`Neon #6 Thm 2.2`):**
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

end NetworkAndCrossFreeTU

end DATG.Core.TotalUnimodularity

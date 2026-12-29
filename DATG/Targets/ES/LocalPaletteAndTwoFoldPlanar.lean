/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.DPCG
import DATG.Core.Bridges
import DATG.Core.PlanarDuality
import DATG.Core.MapContraction
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.AsymmetricIndegreeEight
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Targets.ES.ObligationPruning
import DATG.Targets.ES.BoundedTreewidth
import Mathlib.Tactic

/-!
# DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar — Local Color-Order KP Cover (`γ_KP ≥ 7/18`, `v_QK ≤ 11/18`), Mixed Barrier B/C Closure, & Zero-4CT Two-Fold 9-Coloring Planar `v_QK ≤ 7/12`

Machine-checked Lean 4.35 formalization of Astra #129 §§4, 5, 6, 8 for the Erdős–Székely
quasi-kernel conjecture (`ES-QK`), allowing arbitrary digons and unbounded out-degrees throughout,
with zero Four-Color Theorem assumptions:

1. **Theorem 3 (`deltaIn_le_three_kp_cover_seven_eighteenths`, `deltaIn_le_four_vQK_le_eleven_eighteenths`,
   `H7tb_gammaKP_eq_three_fifths`):**
   - Local color-order threshold KP rule `paletteThresholdSet` and its unconditional kernel-perfection
     `isKernelPerfect_paletteThresholdSet` (arbitrary digons).
   - Exact exclusion inequality `(11)` via permutation symmetry on `Equiv.Perm (Fin 6)`, paired-block
     `tbEvenSet` (`r = 3`) joint rescue count `8 * C(k, 2)`, and the `2/3–1/3` mixture simultaneously
     achieving `(7/18, 4/9, 28/45, 1)` at internal indegrees `(3, 2, 1, 0)`.
   - Unconditional `Δ⁻(D) ≤ 4 ⇒ HasQKLoadLe D (11/18)`, `v_QK(D) ≤ 11/18 < 19/30`, and weighted QK
     bound `18 * ∑_{v ∈ Q} w v ≤ 11 * ∑ w`.
   - Exact `γ_KP(H7tb) = 3/5` primal 5-DAG law & 5-vertex dual certificate.
2. **Theorem 4 (`deltaIn_le_six_mixed_barriers_BC_q2_le_half`):**
   - Local protected replacement `(3)–(4)`, global comparison `(7)`, parameterized heavy target
     lemma `(8)`, and global reselection for arbitrary disjoint mixtures of Barrier B (`C_3`, weight 4)
     and Barrier C (`C_5(1, 2)`, weight 3) copies with a remainder `H₀` satisfying
     `d⁻_{D^a[H₀]}(v) + w(v) ≤ 4` at `Δ⁻(D) ≤ 6`, proving `2 * q₂(D) ≤ |V|`.
3. **Theorem 5 (`HasTwoFoldNineColoring`, `twoFoldNineColorable_es_qk_seven_twelfths`,
   `planar_combMap_hasTwoFoldNineColoring`, `planar_digons_es_qk_seven_twelfths`):**
   - Conditional two-fold 9-coloring bridge: `γ_KP ≥ 5/12`, `γ_cov ≥ 5/12`, and when sink-free:
     `v_QK ≤ 7/12`, `12 * q₂ ≤ 7 * |V|`, and weighted `12 * ∑_{v ∈ Q} w v ≤ 7 * ∑ w`.
   - Unconditional zero-4CT Cranston–Rabern two-fold 9-coloring on every finite simple planar
     combinatorial map `CombMap`, proved purely algebraically via `PlanarDuality` and
     `MapContraction.contractEdge` (triangulation completion, separating-triangle gluing, chordless
     rings, degree-`≤ 4` & 3 forbidden-star minor contractions, and integer discharging).
   - Headline planar digraph export `planar_digons_es_qk_seven_twelfths` (arbitrary digons,
     unbounded degrees, zero 4CT).
-/

namespace DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar

open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.BrooksAndPlanar
open scoped BigOperators Classical

/-! ## Section 1: Local Color-Order KP Cover (`γ_KP ≥ 7/18`, `v_QK ≤ 11/18`) & `H7tb` Certificate -/

section LocalPaletteCover

variable {V : Type*}

/-- Rank `rank6 π c = (π.symm c).val ∈ {0, ..., 5}` of color `c : Fin 6` in permutation `π`. -/
def rank6 (π : Equiv.Perm (Fin 6)) (c : Fin 6) : ℕ :=
  (π.symm c).val

lemma rank6_lt_six (π : Equiv.Perm (Fin 6)) (c : Fin 6) : rank6 π c < 6 :=
  (π.symm c).isLt

lemma rank6_inj (π : Equiv.Perm (Fin 6)) {c₁ c₂ : Fin 6} (h : rank6 π c₁ = rank6 π c₂) :
    c₁ = c₂ :=
  π.symm.injective (Fin.ext h)

lemma rank6_mul_left (τ π : Equiv.Perm (Fin 6)) (c : Fin 6) :
    rank6 (τ * π) (τ c) = rank6 π c := by
  unfold rank6
  congr 1
  rw [Equiv.symm_apply_eq]
  simp

/-- Local color palette `S_v = {col v} ∪ {col u | u ∈ T, u → v}` of vertex `v` in `D[T]`. -/
noncomputable def paletteOf (D : HoleRotation.Digraph V) (T : Finset V) (col : V → Fin 6)
    (v : V) : Finset (Fin 6) :=
  insert (col v) ((D.inNbrsOn T v).image col)

lemma col_mem_paletteOf (D : HoleRotation.Digraph V) (T : Finset V) (col : V → Fin 6) (v : V) :
    col v ∈ paletteOf D T col v :=
  Finset.mem_insert_self _ _

lemma pred_col_mem_paletteOf (D : HoleRotation.Digraph V) (T : Finset V) (col : V → Fin 6)
    {u v : V} (hu : u ∈ T) (huv : D.adj u v) :
    col u ∈ paletteOf D T col v :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨hu, huv⟩, rfl⟩)

lemma paletteOf_card_le (D : HoleRotation.Digraph V) (T : Finset V) (col : V → Fin 6) (v : V) :
    (paletteOf D T col v).card ≤ D.inDegOn T v + 1 := by
  unfold paletteOf HoleRotation.Digraph.inDegOn
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)

/-- Second-earliest rank in `paletteOf D T col v` under `π`, or sentinel `6` for a singleton. -/
noncomputable def paletteThreshold (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) (v : V) : ℕ :=
  let R := (paletteOf D T col v).image (rank6 π)
  if h : 2 ≤ R.card then
    let m := R.min' (Finset.card_pos.mp (by omega))
    (R.erase m).min' (Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega))
  else 6

/-- Local color-order candidate predicate: `v ∈ T` and `rank6 π (col v) ≤ t_v`. -/
def isPaletteCandidate (D : HoleRotation.Digraph V) (T : Finset V) (col : V → Fin 6)
    (π : Equiv.Perm (Fin 6)) (v : V) : Prop :=
  v ∈ T ∧ rank6 π (col v) ≤ paletteThreshold D T col π v

/-- Local color-order threshold KP set: candidates having no candidate predecessor with strictly
smaller threshold. -/
noncomputable def paletteThresholdSet (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) : Finset V :=
  T.filter (fun v =>
    rank6 π (col v) ≤ paletteThreshold D T col π v ∧
    ∀ u ∈ T, D.adj u v →
      rank6 π (col u) ≤ paletteThreshold D T col π u →
      ¬ paletteThreshold D T col π u < paletteThreshold D T col π v)

lemma mem_paletteThresholdSet {D : HoleRotation.Digraph V} {T : Finset V}
    {col : V → Fin 6} {π : Equiv.Perm (Fin 6)} {v : V} :
    v ∈ paletteThresholdSet D T col π ↔
      v ∈ T ∧ rank6 π (col v) ≤ paletteThreshold D T col π v ∧
      ∀ u ∈ T, D.adj u v →
        rank6 π (col u) ≤ paletteThreshold D T col π u →
        ¬ paletteThreshold D T col π u < paletteThreshold D T col π v :=
  Finset.mem_filter

lemma paletteThresholdSet_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    paletteThresholdSet D T col π ⊆ T :=
  Finset.filter_subset _ T

lemma paletteThreshold_spec_of_card_ge_two (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) (v : V)
    (h2 : 2 ≤ (paletteOf D T col v).card) :
    let R := (paletteOf D T col v).image (rank6 π)
    let m := R.min' (Finset.card_pos.mp (by
      rw [Finset.card_image_of_injective _ (fun _ _ h => rank6_inj π h)]; omega))
    paletteThreshold D T col π v ∈ R ∧
    m < paletteThreshold D T col π v ∧
    (∀ r ∈ R, r < paletteThreshold D T col π v ↔ r = m) ∧
    (∀ r ∈ R, r ≠ m → paletteThreshold D T col π v ≤ r) := by
  have hRcard : ((paletteOf D T col v).image (rank6 π)).card = (paletteOf D T col v).card :=
    Finset.card_image_of_injective _ (fun _ _ h => rank6_inj π h)
  have hR2 : 2 ≤ ((paletteOf D T col v).image (rank6 π)).card := by omega
  dsimp only
  set R := (paletteOf D T col v).image (rank6 π)
  have hRpos : 0 < R.card := by omega
  set m := R.min' (Finset.card_pos.mp hRpos)
  have hR2pos : 0 < (R.erase m).card := by
    rw [Finset.card_erase_of_mem (Finset.min'_mem _ _)]; omega
  have ht_eq : paletteThreshold D T col π v = (R.erase m).min' (Finset.card_pos.mp hR2pos) := by
    unfold paletteThreshold
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd hR2 h
  have ht_mem_er : paletteThreshold D T col π v ∈ R.erase m := ht_eq ▸ Finset.min'_mem _ _
  have ht_mem : paletteThreshold D T col π v ∈ R := Finset.erase_subset m R ht_mem_er
  have ht_ne_m : paletteThreshold D T col π v ≠ m := (Finset.mem_erase.mp ht_mem_er).1
  have hm_le_t : m ≤ paletteThreshold D T col π v := Finset.min'_le R _ ht_mem
  have hm_lt_t : m < paletteThreshold D T col π v := lt_of_le_of_ne hm_le_t ht_ne_m.symm
  have hge : ∀ r ∈ R, r ≠ m → paletteThreshold D T col π v ≤ r := fun r hr hrm => by
    rw [ht_eq]; exact Finset.min'_le (R.erase m) r (Finset.mem_erase.mpr ⟨hrm, hr⟩)
  refine ⟨ht_mem, hm_lt_t, fun r hr => ?_, hge⟩
  constructor
  · intro hlt
    by_contra hrm
    have := hge r hr hrm
    omega
  · rintro rfl; exact hm_lt_t

lemma paletteThreshold_le_six (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) (v : V) :
    paletteThreshold D T col π v ≤ 6 := by
  by_cases h2 : 2 ≤ (paletteOf D T col v).card
  · obtain ⟨ht_mem, _, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π v h2
    rcases Finset.mem_image.mp ht_mem with ⟨c, _, hc⟩
    rw [← hc]
    exact le_of_lt (rank6_lt_six π c)
  · have hcard : ((paletteOf D T col v).image (rank6 π)).card = (paletteOf D T col v).card :=
      Finset.card_image_of_injective _ (fun _ _ h => rank6_inj π h)
    unfold paletteThreshold; dsimp only; split_ifs with h
    · omega
    · exact le_rfl

lemma paletteThreshold_eq_six_iff (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) (v : V) :
    paletteThreshold D T col π v = 6 ↔ (paletteOf D T col v).card ≤ 1 := by
  by_cases h2 : 2 ≤ (paletteOf D T col v).card
  · obtain ⟨ht_mem, _, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π v h2
    rcases Finset.mem_image.mp ht_mem with ⟨c, _, hc⟩
    have hlt := rank6_lt_six π c
    constructor <;> intro <;> omega
  · have hcard : ((paletteOf D T col v).image (rank6 π)).card = (paletteOf D T col v).card :=
      Finset.card_image_of_injective _ (fun _ _ h => rank6_inj π h)
    have h6 : paletteThreshold D T col π v = 6 := by
      unfold paletteThreshold; dsimp only; split_ifs with h
      · omega
      · rfl
    constructor <;> intro <;> omega

/-- **Kernel-Perfection of `paletteThresholdSet` (Arbitrary Digons Allowed):**
For every proper `6`-coloring `col` of `D[T]` and every permutation `π ∈ S_6`,
`paletteThresholdSet D T col π` is hereditarily kernel-perfect in `D`. -/
theorem isKernelPerfect_paletteThresholdSet [Fintype V] (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    (π : Equiv.Perm (Fin 6)) :
    D.IsKernelPerfect (paletteThresholdSet D T col π) := by
  let S := paletteThresholdSet D T col π
  let B (k : ℕ) : Finset V := S.filter (fun v => paletteThreshold D T col π v = k)
  let U (k : ℕ) : Finset V := S.filter (fun v => paletteThreshold D T col π v ≤ k)
  have hB_kp : ∀ k ≤ 6, D.IsKernelPerfect (B k) := by
    intro k hk
    by_cases hk6 : k = 6
    · subst hk6
      have hB_ind : D.IsIndep (B 6) := by
        intro u hu v hv huv
        have huT : u ∈ T := paletteThresholdSet_subset D T col π (Finset.mem_filter.mp hu).1
        have hvT : v ∈ T := paletteThresholdSet_subset D T col π (Finset.mem_filter.mp hv).1
        have hv6 : paletteThreshold D T col π v = 6 := (Finset.mem_filter.mp hv).2
        have hle1 : (paletteOf D T col v).card ≤ 1 :=
          (paletteThreshold_eq_six_iff D T col π v).mp hv6
        have hpair : ({col v, col u} : Finset (Fin 6)) ⊆ paletteOf D T col v := by
          intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact col_mem_paletteOf D T col v
          · rw [Finset.mem_singleton.mp hc']; exact pred_col_mem_paletteOf D T col huT huv
        have hne : col v ≠ col u := (hproper u huT v hvT huv).symm
        have h2 := Finset.card_le_card hpair
        rw [Finset.card_pair hne] at h2
        omega
      have hkp_u := TotalBipartite.isKernelPerfect_of_bipartite D hB_ind
        (fun _ h => False.elim (Finset.notMem_empty _ h))
      simpa using hkp_u
    · let X : Finset V := (B k).filter (fun v => rank6 π (col v) = k)
      let Y : Finset V := (B k).filter (fun v => rank6 π (col v) < k)
      have hXY_eq : B k = X ∪ Y := by
        ext v
        simp only [X, Y, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hv
          have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
          have htk : paletteThreshold D T col π v = k := (Finset.mem_filter.mp hv).2
          have hle : rank6 π (col v) ≤ k := htk ▸ (mem_paletteThresholdSet.mp hvS).2.1
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inr ⟨hv, hlt⟩
          · exact Or.inl ⟨hv, heq⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      have hX_ind : D.IsIndep X := by
        intro u hu v hv huv
        have huT : u ∈ T := paletteThresholdSet_subset D T col π
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
        have hvT : v ∈ T := paletteThresholdSet_subset D T col π
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
        exact hproper u huT v hvT huv
          (rank6_inj π ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))
      have hY_ind : D.IsIndep Y := by
        intro u hu v hv huv
        have huB : u ∈ B k := (Finset.mem_filter.mp hu).1
        have hvB : v ∈ B k := (Finset.mem_filter.mp hv).1
        have huT : u ∈ T := paletteThresholdSet_subset D T col π (Finset.mem_filter.mp huB).1
        have hvT : v ∈ T := paletteThresholdSet_subset D T col π (Finset.mem_filter.mp hvB).1
        have htv : paletteThreshold D T col π v = k := (Finset.mem_filter.mp hvB).2
        have h2 : 2 ≤ (paletteOf D T col v).card := by
          by_contra hlt
          have h6 := (paletteThreshold_eq_six_iff D T col π v).mpr (by omega)
          omega
        obtain ⟨_, _, hlt_iff, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π v h2
        have hru : rank6 π (col u) ∈ (paletteOf D T col v).image (rank6 π) :=
          Finset.mem_image_of_mem _ (pred_col_mem_paletteOf D T col huT huv)
        have hrv : rank6 π (col v) ∈ (paletteOf D T col v).image (rank6 π) :=
          Finset.mem_image_of_mem _ (col_mem_paletteOf D T col v)
        have h1 := (hlt_iff (rank6 π (col u)) hru).mp (htv.symm ▸ (Finset.mem_filter.mp hu).2)
        have h2' := (hlt_iff (rank6 π (col v)) hrv).mp (htv.symm ▸ (Finset.mem_filter.mp hv).2)
        exact hproper u huT v hvT huv (rank6_inj π (h1.trans h2'.symm))
      rw [hXY_eq]
      exact TotalBipartite.isKernelPerfect_of_bipartite D hX_ind hY_ind
  have hU_kp : ∀ k ≤ 6, D.IsKernelPerfect (U k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : U 0 = B 0 := by ext v; simp [U, B]
      rw [heq]; exact hB_kp 0 (by omega)
    | succ k ih =>
      intro hk
      have hsplit : U (k + 1) = U k ∪ B (k + 1) := by
        ext v; simp only [U, B, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hvS, hle⟩
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hvS, by omega⟩
          · exact Or.inr ⟨hvS, heq⟩
        · rintro (⟨hvS, hle⟩ | ⟨hvS, heq⟩) <;> exact ⟨hvS, by omega⟩
      rw [hsplit]
      refine TotalBipartite.isKernelPerfect_union_of_no_arcs_into D (ih (by omega))
        (hB_kp (k + 1) hk) (fun u hu v hv huv => ?_)
      have huS : u ∈ S := (Finset.mem_filter.mp hu).1
      have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
      have htu : paletteThreshold D T col π u ≤ k := (Finset.mem_filter.mp hu).2
      have htv : paletteThreshold D T col π v = k + 1 := (Finset.mem_filter.mp hv).2
      have huT : u ∈ T := paletteThresholdSet_subset D T col π huS
      have hcand_u : rank6 π (col u) ≤ paletteThreshold D T col π u := (mem_paletteThresholdSet.mp huS).2.1
      exact (mem_paletteThresholdSet.mp hvS).2.2 u huT huv hcand_u (by omega)
  have hU6 : U 6 = S := by
    ext v; simp only [U, Finset.mem_filter, and_iff_left_iff_imp]
    intro _; exact paletteThreshold_le_six D T col π v
  change D.IsKernelPerfect S
  rw [← hU6]
  exact hU_kp 6 le_rfl

/-! ### Exact Permutation-Symmetry Counting on `Equiv.Perm (Fin 6)` & Inequality `(11)` -/

/-- `a` is the earliest element of `A` under `π`. -/
def IsFirstIn (π : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) (a : Fin 6) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, x ≠ a → rank6 π a < rank6 π x

/-- `(a, b)` are the 1st- and 2nd-earliest elements of `A` under `π`. -/
def IsFirstTwoIn (π : Equiv.Perm (Fin 6)) (A : Finset (Fin 6)) (a b : Fin 6) : Prop :=
  a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ rank6 π a < rank6 π b ∧
    ∀ x ∈ A, x ≠ a → x ≠ b → rank6 π b < rank6 π x

private lemma card_perm_fin6 : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

/-- Constructing a permutation of `Fin 6` supported on `A` sending distinct `(a, b)` to `(a', b')`. -/
private lemma exists_perm_support_pair {A : Finset (Fin 6)} {a b a' b' : Fin 6}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (ha' : a' ∈ A) (hb' : b' ∈ A) (hab' : a' ≠ b') :
    ∃ τ : Equiv.Perm (Fin 6),
      (∀ x, x ∉ A → τ x = x) ∧ (∀ x, x ∈ A ↔ τ x ∈ A) ∧ τ a = a' ∧ τ b = b' := by
  let τ₁ : Equiv.Perm (Fin 6) := Equiv.swap a a'
  let τ₂ : Equiv.Perm (Fin 6) := Equiv.swap (τ₁ b) b'
  let τ : Equiv.Perm (Fin 6) := τ₂ * τ₁
  have hτ₁_b_mem : τ₁ b ∈ A := by
    dsimp only [τ₁]
    by_cases hba' : b = a'
    · subst hba'; rw [Equiv.swap_apply_right]; exact ha
    · rw [Equiv.swap_apply_of_ne_of_ne hab.symm hba']; exact hb
  have hτ₁_b_ne : τ₁ b ≠ a' := by
    intro h; exact hab (τ₁.injective (by simp [τ₁, h]))
  have hfix : ∀ x, x ∉ A → τ x = x := by
    intro x hx
    have h1 : τ₁ x = x := Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hx (h ▸ ha'))
    have h2 : τ₂ x = x := Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hτ₁_b_mem)) (fun h => hx (h ▸ hb'))
    simp [τ, Equiv.Perm.mul_apply, h1, h2]
  have hpres : ∀ x, x ∈ A ↔ τ x ∈ A := by
    intro x
    constructor
    · intro hxA; by_contra hnot
      have hfix_inv := hfix (τ x) hnot
      exact hnot ((τ.injective hfix_inv).symm ▸ hxA)
    · intro hτA; by_contra hnot
      rw [hfix x hnot] at hτA; exact hnot hτA
  have hτa : τ a = a' := by
    change τ₂ (τ₁ a) = a'
    have h1 : τ₁ a = a' := Equiv.swap_apply_left a a'
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁_b_ne.symm hab'
  have hτb : τ b = b' := by
    change τ₂ (τ₁ b) = b'
    exact Equiv.swap_apply_left (τ₁ b) b'
  exact ⟨τ, hfix, hpres, hτa, hτb⟩

/-- Exact uniformity of the earliest element in any nonempty `A ⊆ Fin 6`. -/
lemma card_isFirstIn (A : Finset (Fin 6)) {a : Fin 6} (ha : a ∈ A) :
    A.card * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π A a)).card = 720 := by
  have heq_card : ∀ a' ∈ A,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π A a')).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π A a)).card := by
    intro a' ha'
    let τ := Equiv.swap a' a
    refine Finset.card_bij (fun π _ => τ * π) (fun π hπ => ?_)
      (fun π₁ _ π₂ _ h => mul_left_cancel h) (fun π hπ => ?_)
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hmin⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, fun x hx hxa => ?_⟩
      have hτx_mem : τ x ∈ A := by
        dsimp only [τ]
        by_cases h1 : x = a'
        · subst h1; rw [Equiv.swap_apply_left]; exact ha
        · by_cases h2 : x = a
          · exact False.elim (hxa h2)
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx
      have hτx_ne : τ x ≠ a' := fun h => hxa (by
        have := congrArg τ h; simpa [τ] using this)
      have hlt := hmin (τ x) hτx_mem hτx_ne
      have h1 : rank6 (τ * π) a = rank6 π a' := by
        have := rank6_mul_left τ π a'; simpa [τ] using this
      have h2 : rank6 (τ * π) x = rank6 π (τ x) := by
        have := rank6_mul_left τ π (τ x); simpa [τ] using this
      rw [h1, h2]; exact hlt
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hmin⟩
      refine ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', fun x hx hxa' => ?_⟩, ?_⟩
      · have hτx_mem : τ x ∈ A := by
          dsimp only [τ]
          by_cases h1 : x = a'
          · exact False.elim (hxa' h1)
          · by_cases h2 : x = a
            · subst h2; rw [Equiv.swap_apply_right]; exact ha'
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx
        have hτx_ne : τ x ≠ a := fun h => hxa' (by
          have := congrArg τ h; simpa [τ] using this)
        have hlt := hmin (τ x) hτx_mem hτx_ne
        have h1 : rank6 (τ * π) a' = rank6 π a := by
          have := rank6_mul_left τ π a; simpa [τ] using this
        have h2 : rank6 (τ * π) x = rank6 π (τ x) := by
          have := rank6_mul_left τ π (τ x); simpa [τ] using this
        rw [h1, h2]; exact hlt
      · ext z; simp [τ]
  have hpart : A.biUnion (fun a' => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π A a')) =
      Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hRne : (A.image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨a, ha⟩ _
    let m := (A.image (rank6 π)).min' hRne
    rcases Finset.mem_image.mp (Finset.min'_mem _ hRne) with ⟨a', ha', ha'm⟩
    refine ⟨a', ha', ha', fun x hx hxa' => ?_⟩
    have hle : m ≤ rank6 π x := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
    have hne : rank6 π a' ≠ rank6 π x := fun h => hxa' (rank6_inj π h).symm
    omega
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Fin 6))
      (fun a' => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π A a')) := by
    intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    have hlt1 := (Finset.mem_filter.mp h1).2.2 a₂ (Finset.mem_filter.mp h2).2.1 hne.symm
    have hlt2 := (Finset.mem_filter.mp h2).2.2 a₁ (Finset.mem_filter.mp h1).2.1 hne
    omega
  have hsum : ∑ a' ∈ A, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π A a')).card = 720 := by
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, card_perm_fin6]
  rw [Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- Exact uniformity of the ordered first two elements in any `A ⊆ Fin 6` (`|A| ≥ 2`). -/
lemma card_isFirstTwoIn (A : Finset (Fin 6)) {a b : Fin 6} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A.card * (A.card - 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π A a b)).card = 720 := by
  have heq_card : ∀ p ∈ A.offDiag,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π A p.1 p.2)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π A a b)).card := by
    intro ⟨a', b'⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨ha', hb', hab'⟩
    obtain ⟨τ, _, hpres, hτa, hτb⟩ := exists_perm_support_pair ha' hb' hab' ha hb hab
    have hpres_inv : ∀ x, x ∈ A ↔ τ.symm x ∈ A := fun x => by
      simpa using (hpres (τ.symm x)).symm
    refine Finset.card_bij (fun π _ => τ * π) (fun π hπ => ?_)
      (fun π₁ _ π₂ _ h => mul_left_cancel h) (fun π hπ => ?_)
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hltab, hmin⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb, hab, ?_, fun x hx hxa hxb => ?_⟩
      · rw [← hτa, ← hτb, rank6_mul_left, rank6_mul_left]; exact hltab
      · have hτxA : τ.symm x ∈ A := (hpres_inv x).mp hx
        have h1 : τ.symm x ≠ a' := fun h => hxa (by rw [← hτa, ← h, Equiv.apply_symm_apply])
        have h2 : τ.symm x ≠ b' := fun h => hxb (by rw [← hτb, ← h, Equiv.apply_symm_apply])
        have hlt := hmin (τ.symm x) hτxA h1 h2
        have hrx : rank6 (τ * π) x = rank6 π (τ.symm x) := by
          have := rank6_mul_left τ π (τ.symm x); simpa using this
        rw [← hτb, rank6_mul_left, hrx]; exact hlt
    · rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hltab, hmin⟩
      refine ⟨τ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha', hb', hab', ?_, fun x hx hxa' hxb' => ?_⟩, ?_⟩
      · have h1 : rank6 (τ⁻¹ * π) a' = rank6 π a := by
          have := rank6_mul_left τ⁻¹ π a; simpa [← hτa] using this
        have h2 : rank6 (τ⁻¹ * π) b' = rank6 π b := by
          have := rank6_mul_left τ⁻¹ π b; simpa [← hτb] using this
        rw [h1, h2]; exact hltab
      · have hτxA : τ x ∈ A := (hpres x).mp hx
        have h1 : τ x ≠ a := fun h => hxa' (τ.injective (h.trans hτa.symm))
        have h2 : τ x ≠ b := fun h => hxb' (τ.injective (h.trans hτb.symm))
        have hlt := hmin (τ x) hτxA h1 h2
        have hrb : rank6 (τ⁻¹ * π) b' = rank6 π b := by
          have := rank6_mul_left τ⁻¹ π b; simpa [← hτb] using this
        have hrx : rank6 (τ⁻¹ * π) x = rank6 π (τ x) := by
          have := rank6_mul_left τ⁻¹ π (τ x); simpa using this
        rw [hrb, hrx]; exact hlt
      · ext z; simp
  have hpart : A.offDiag.biUnion
      (fun p => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π A p.1 p.2)) =
      Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hA2 : 2 ≤ A.card := by
      have hsub : ({a, b} : Finset (Fin 6)) ⊆ A := by
        intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact ha
        · rw [Finset.mem_singleton.mp hc']; exact hb
      exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
    have hRcard : (A.image (rank6 π)).card = A.card :=
      Finset.card_image_of_injective _ (fun _ _ h => rank6_inj π h)
    have hRne : (A.image (rank6 π)).Nonempty := Finset.card_pos.mp (by omega)
    let m1 := (A.image (rank6 π)).min' hRne
    rcases Finset.mem_image.mp (Finset.min'_mem _ hRne) with ⟨a', ha', ha'm⟩
    have hR2ne : ((A.image (rank6 π)).erase m1).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.min'_mem _ hRne)]; omega)
    let m2 := ((A.image (rank6 π)).erase m1).min' hR2ne
    rcases Finset.mem_image.mp (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne)) with ⟨b', hb', hb'm⟩
    have hm12_ne : m2 ≠ m1 := (Finset.mem_erase.mp (Finset.min'_mem _ hR2ne)).1
    have hab'_ne : a' ≠ b' := fun h => hm12_ne (hb'm.symm.trans ((congrArg (rank6 π) h.symm).trans ha'm))
    have hm1_lt_m2 : m1 < m2 := lt_of_le_of_ne
      (Finset.min'_le _ _ (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne))) hm12_ne.symm
    refine ⟨(a', b'), ⟨ha', hb', hab'_ne⟩, ha', hb', hab'_ne,
      by dsimp only; rw [ha'm, hb'm]; exact hm1_lt_m2, fun x hx hxa' hxb' => ?_⟩
    dsimp only at hxa' hxb' ⊢
    have hrx_ne1 : rank6 π x ≠ m1 := fun h => hxa' (rank6_inj π (h.trans ha'm.symm))
    have hrx_ne2 : rank6 π x ≠ m2 := fun h => hxb' (rank6_inj π (h.trans hb'm.symm))
    have hle : m2 ≤ rank6 π x := Finset.min'_le _ _
      (Finset.mem_erase.mpr ⟨hrx_ne1, Finset.mem_image_of_mem _ hx⟩)
    rw [hb'm]; omega
  have hdisj : Set.PairwiseDisjoint (↑A.offDiag : Set (Fin 6 × Fin 6))
      (fun p => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π A p.1 p.2)) := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    rcases (Finset.mem_filter.mp h1).2 with ⟨ha₁, hb₁, hab₁, hlt₁, hmin₁⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨ha₂, hb₂, hab₂, hlt₂, hmin₂⟩
    dsimp only at ha₁ hb₁ hab₁ hlt₁ hmin₁ ha₂ hb₂ hab₂ hlt₂ hmin₂
    have ha_eq : a₁ = a₂ := by
      by_contra h
      have h1' : rank6 π a₁ < rank6 π a₂ := by
        by_cases hba : a₂ = b₁
        · exact hba ▸ hlt₁
        · exact lt_trans hlt₁ (hmin₁ a₂ ha₂ (Ne.symm h) hba)
      have h2' : rank6 π a₂ < rank6 π a₁ := by
        by_cases hba : a₁ = b₂
        · exact hba ▸ hlt₂
        · exact lt_trans hlt₂ (hmin₂ a₁ ha₁ h hba)
      omega
    subst ha_eq
    have hb_eq : b₁ = b₂ := by
      by_contra h
      have h1' := hmin₁ b₂ hb₂ hab₂.symm (Ne.symm h)
      have h2' := hmin₂ b₁ hb₁ hab₁.symm h
      omega
    exact hne (Prod.ext rfl hb_eq)
  have hoff_card : A.offDiag.card = A.card * (A.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : A.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  have hsum : ∑ p ∈ A.offDiag,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π A p.1 p.2)).card = 720 := by
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, card_perm_fin6]
  rw [Finset.sum_congr rfl heq_card, Finset.sum_const, smul_eq_mul, hoff_card] at hsum
  exact hsum

/-- Joint uniformity when the first two elements of `A ∪ H` lie in `H` (disjoint from `A`). -/
lemma card_isFirstTwoIn_joint {A H : Finset (Fin 6)} (hdisj : Disjoint A H)
    {a b : Fin 6} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) *
      (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
        (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ IsFirstTwoIn π (A ∪ H) x y) ∧
        IsFirstTwoIn π A a b)).card =
      H.card * (H.card - 1) * 720 := by
  let E_xy (p : Fin 6 × Fin 6) : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun π => IsFirstTwoIn π (A ∪ H) p.1 p.2 ∧ IsFirstTwoIn π A a b)
  let E_all := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ IsFirstTwoIn π (A ∪ H) x y) ∧ IsFirstTwoIn π A a b)
  have hE_union : H.offDiag.biUnion E_xy = E_all := by
    ext π
    simp only [E_xy, E_all, Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, h1, h2⟩; exact ⟨⟨x, hx, y, hy, hxy, h1⟩, h2⟩
    · rintro ⟨⟨x, hx, y, hy, hxy, h1⟩, h2⟩; exact ⟨(x, y), ⟨hx, hy, hxy⟩, h1, h2⟩
  have hE_disj : Set.PairwiseDisjoint (↑H.offDiag : Set (Fin 6 × Fin 6)) E_xy := by
    intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    rcases (Finset.mem_filter.mp h1).2.1 with ⟨hx₁, hy₁, hxy₁, hlt₁, hmin₁⟩
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨hx₂, hy₂, hxy₂, hlt₂, hmin₂⟩
    dsimp only at hx₁ hy₁ hxy₁ hlt₁ hmin₁ hx₂ hy₂ hxy₂ hlt₂ hmin₂
    have hx_eq : x₁ = x₂ := by
      by_contra h
      have h1' : rank6 π x₁ < rank6 π x₂ := by
        by_cases h' : x₂ = y₁
        · exact h' ▸ hlt₁
        · exact lt_trans hlt₁ (hmin₁ x₂ hx₂ (Ne.symm h) h')
      have h2' : rank6 π x₂ < rank6 π x₁ := by
        by_cases h' : x₁ = y₂
        · exact h' ▸ hlt₂
        · exact lt_trans hlt₂ (hmin₂ x₁ hx₁ h h')
      omega
    subst hx_eq
    have hy_eq : y₁ = y₂ := by
      by_contra h
      have h1' := hmin₁ y₂ hy₂ hxy₂.symm (Ne.symm h)
      have h2' := hmin₂ y₁ hy₁ hxy₁.symm h
      omega
    exact hne (Prod.ext rfl hy_eq)
  have hfib_eq : ∀ p ∈ H.offDiag,
      (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) * (E_xy p).card = 720 := by
    intro ⟨x, y⟩ hp
    rcases Finset.mem_offDiag.mp hp with ⟨hxH, hyH, hxy⟩
    have hfixed_count : ∀ q ∈ A.offDiag,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          IsFirstTwoIn π (A ∪ H) x y ∧ IsFirstTwoIn π A q.1 q.2)).card = (E_xy (x, y)).card := by
      intro ⟨a', b'⟩ hq
      rcases Finset.mem_offDiag.mp hq with ⟨ha', hb', hab'⟩
      obtain ⟨τ, hfix, hpres, hτa, hτb⟩ := exists_perm_support_pair ha' hb' hab' ha hb hab
      have hτx : τ x = x := hfix x (Finset.disjoint_right.mp hdisj hxH)
      have hτy : τ y = y := hfix y (Finset.disjoint_right.mp hdisj hyH)
      have hτU : ∀ z, z ∈ A ∪ H ↔ τ z ∈ A ∪ H := fun z => by
        by_cases hzA : z ∈ A
        · simp [hzA, (hpres z).mp hzA]
        · rw [hfix z hzA]
      have hpres_inv : ∀ z, z ∈ A ↔ τ.symm z ∈ A := fun z => by simpa using (hpres (τ.symm z)).symm
      have hτU_inv : ∀ z, z ∈ A ∪ H ↔ τ.symm z ∈ A ∪ H := fun z => by simpa using (hτU (τ.symm z)).symm
      have hτinv_x : τ.symm x = x := τ.injective (by simp [hτx])
      have hτinv_y : τ.symm y = y := τ.injective (by simp [hτy])
      refine Finset.card_bij (fun π _ => τ * π) (fun π hπ => ?_)
        (fun π₁ _ π₂ _ h => mul_left_cancel h) (fun π hπ => ?_)
      · rcases (Finset.mem_filter.mp hπ).2 with ⟨⟨hxU, hyU, _, hlt_xy, hmin_xy⟩, ⟨_, _, _, hlt_ab, hmin_ab⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hxU, hyU, hxy, ?_, fun z hz hzx hzy => ?_⟩,
          ⟨ha, hb, hab, ?_, fun z hz hza hzb => ?_⟩⟩
        · rw [← hτx, ← hτy, rank6_mul_left, rank6_mul_left]; exact hlt_xy
        · have hz' : τ.symm z ∈ A ∪ H := (hτU_inv z).mp hz
          have h1 : τ.symm z ≠ x := fun h => hzx (by rw [← hτx, ← h, Equiv.apply_symm_apply])
          have h2 : τ.symm z ≠ y := fun h => hzy (by rw [← hτy, ← h, Equiv.apply_symm_apply])
          have hrx : rank6 (τ * π) z = rank6 π (τ.symm z) := by
            have := rank6_mul_left τ π (τ.symm z); simpa using this
          rw [← hτy, rank6_mul_left, hrx]; exact hmin_xy _ hz' h1 h2
        · rw [← hτa, ← hτb, rank6_mul_left, rank6_mul_left]; exact hlt_ab
        · have hz' : τ.symm z ∈ A := (hpres_inv z).mp hz
          have h1 : τ.symm z ≠ a' := fun h => hza (by rw [← hτa, ← h, Equiv.apply_symm_apply])
          have h2 : τ.symm z ≠ b' := fun h => hzb (by rw [← hτb, ← h, Equiv.apply_symm_apply])
          have hrx : rank6 (τ * π) z = rank6 π (τ.symm z) := by
            have := rank6_mul_left τ π (τ.symm z); simpa using this
          rw [← hτb, rank6_mul_left, hrx]; exact hmin_ab _ hz' h1 h2
      · rcases (Finset.mem_filter.mp hπ).2 with ⟨⟨hxU, hyU, _, hlt_xy, hmin_xy⟩, ⟨_, _, _, hlt_ab, hmin_ab⟩⟩
        refine ⟨τ⁻¹ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨hxU, hyU, hxy, ?_, fun z hz hzx hzy => ?_⟩,
          ⟨ha', hb', hab', ?_, fun z hz hza' hzb' => ?_⟩⟩, by ext z; simp⟩
        · have h1 : rank6 (τ⁻¹ * π) x = rank6 π x := by
            have := rank6_mul_left τ⁻¹ π x; simpa [hτinv_x] using this
          have h2 : rank6 (τ⁻¹ * π) y = rank6 π y := by
            have := rank6_mul_left τ⁻¹ π y; simpa [hτinv_y] using this
          rw [h1, h2]; exact hlt_xy
        · have hz' : τ z ∈ A ∪ H := (hτU z).mp hz
          have h1 : τ z ≠ x := fun h => hzx (τ.injective (h.trans hτx.symm))
          have h2 : τ z ≠ y := fun h => hzy (τ.injective (h.trans hτy.symm))
          have hry : rank6 (τ⁻¹ * π) y = rank6 π y := by
            have := rank6_mul_left τ⁻¹ π y; simpa [hτinv_y] using this
          have hrz : rank6 (τ⁻¹ * π) z = rank6 π (τ z) := by
            have := rank6_mul_left τ⁻¹ π (τ z); simpa using this
          rw [hry, hrz]; exact hmin_xy _ hz' h1 h2
        · have h1 : rank6 (τ⁻¹ * π) a' = rank6 π a := by
            have := rank6_mul_left τ⁻¹ π a; simpa [← hτa] using this
          have h2 : rank6 (τ⁻¹ * π) b' = rank6 π b := by
            have := rank6_mul_left τ⁻¹ π b; simpa [← hτb] using this
          rw [h1, h2]; exact hlt_ab
        · have hz' : τ z ∈ A := (hpres z).mp hz
          have h1 : τ z ≠ a := fun h => hza' (τ.injective (h.trans hτa.symm))
          have h2 : τ z ≠ b := fun h => hzb' (τ.injective (h.trans hτb.symm))
          have hrb : rank6 (τ⁻¹ * π) b' = rank6 π b := by
            have := rank6_mul_left τ⁻¹ π b; simpa [← hτb] using this
          have hrz : rank6 (τ⁻¹ * π) z = rank6 π (τ z) := by
            have := rank6_mul_left τ⁻¹ π (τ z); simpa using this
          rw [hrb, hrz]; exact hmin_ab _ hz' h1 h2
    have hpart_A : A.offDiag.biUnion (fun q => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
        IsFirstTwoIn π (A ∪ H) x y ∧ IsFirstTwoIn π A q.1 q.2)) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π (A ∪ H) x y) := by
      ext π
      simp only [Finset.mem_biUnion, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, _, h1, _⟩; exact h1
      · intro hxy_ft
        have hA2 : 2 ≤ A.card := by
          have hsub : ({a, b} : Finset (Fin 6)) ⊆ A := by
            intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact ha
            · rw [Finset.mem_singleton.mp hc']; exact hb
          exact (Finset.card_pair hab).symm ▸ Finset.card_le_card hsub
        have hRcard : (A.image (rank6 π)).card = A.card :=
          Finset.card_image_of_injective _ (fun _ _ h => rank6_inj π h)
        have hRne : (A.image (rank6 π)).Nonempty := Finset.card_pos.mp (by omega)
        let m1 := (A.image (rank6 π)).min' hRne
        rcases Finset.mem_image.mp (Finset.min'_mem _ hRne) with ⟨a', ha', ha'm⟩
        have hR2ne : ((A.image (rank6 π)).erase m1).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.min'_mem _ hRne)]; omega)
        let m2 := ((A.image (rank6 π)).erase m1).min' hR2ne
        rcases Finset.mem_image.mp (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne)) with ⟨b', hb', hb'm⟩
        have hm12_ne : m2 ≠ m1 := (Finset.mem_erase.mp (Finset.min'_mem _ hR2ne)).1
        have hab'_ne : a' ≠ b' := fun h => hm12_ne (hb'm.symm.trans ((congrArg (rank6 π) h.symm).trans ha'm))
        have hm1_lt_m2 : m1 < m2 := lt_of_le_of_ne
          (Finset.min'_le _ _ (Finset.erase_subset m1 _ (Finset.min'_mem _ hR2ne))) hm12_ne.symm
        refine ⟨(a', b'), ⟨ha', hb', hab'_ne⟩, hxy_ft, ha', hb', hab'_ne,
          by dsimp only; rw [ha'm, hb'm]; exact hm1_lt_m2, fun z hz hza' hzb' => ?_⟩
        dsimp only at hza' hzb' ⊢
        have hrz_ne1 : rank6 π z ≠ m1 := fun h => hza' (rank6_inj π (h.trans ha'm.symm))
        have hrz_ne2 : rank6 π z ≠ m2 := fun h => hzb' (rank6_inj π (h.trans hb'm.symm))
        have hle : m2 ≤ rank6 π z := Finset.min'_le _ _
          (Finset.mem_erase.mpr ⟨hrz_ne1, Finset.mem_image_of_mem _ hz⟩)
        rw [hb'm]; omega
    have hdisj_A : Set.PairwiseDisjoint (↑A.offDiag : Set (Fin 6 × Fin 6))
        (fun q => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          IsFirstTwoIn π (A ∪ H) x y ∧ IsFirstTwoIn π A q.1 q.2)) := by
      intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
      rcases (Finset.mem_filter.mp h1).2.2 with ⟨ha₁, hb₁, hab₁, hlt₁, hmin₁⟩
      rcases (Finset.mem_filter.mp h2).2.2 with ⟨ha₂, hb₂, hab₂, hlt₂, hmin₂⟩
      dsimp only at ha₁ hb₁ hab₁ hlt₁ hmin₁ ha₂ hb₂ hab₂ hlt₂ hmin₂
      have ha_eq : a₁ = a₂ := by
        by_contra h
        have h1' : rank6 π a₁ < rank6 π a₂ := by
          by_cases h' : a₂ = b₁
          · exact h' ▸ hlt₁
          · exact lt_trans hlt₁ (hmin₁ a₂ ha₂ (Ne.symm h) h')
        have h2' : rank6 π a₂ < rank6 π a₁ := by
          by_cases h' : a₁ = b₂
          · exact h' ▸ hlt₂
          · exact lt_trans hlt₂ (hmin₂ a₁ ha₁ h h')
        omega
      subst ha_eq
      have hb_eq : b₁ = b₂ := by
        by_contra h
        have h1' := hmin₁ b₂ hb₂ hab₂.symm (Ne.symm h)
        have h2' := hmin₂ b₁ hb₁ hab₁.symm h
        omega
      exact hne (Prod.ext rfl hb_eq)
    have hsum_A : A.card * (A.card - 1) * (E_xy (x, y)).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π (A ∪ H) x y)).card := by
      have hoff : A.offDiag.card = A.card * (A.card - 1) := by
        rw [Finset.offDiag_card]
        cases h : A.card with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
          omega
      rw [← hoff, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hfixed_count,
        ← Finset.card_biUnion hdisj_A, hpart_A]
    have hU := card_isFirstTwoIn (A ∪ H) (Finset.mem_union_right A hxH) (Finset.mem_union_right A hyH) hxy
    calc (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) * (E_xy (x, y)).card
        = (A ∪ H).card * ((A ∪ H).card - 1) * (A.card * (A.card - 1) * (E_xy (x, y)).card) := by ring
      _ = (A ∪ H).card * ((A ∪ H).card - 1) *
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π (A ∪ H) x y)).card := by
          rw [hsum_A]
      _ = 720 := hU
  have hoff_H : H.offDiag.card = H.card * (H.card - 1) := by
    rw [Finset.offDiag_card]
    cases h : H.card with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
  have hsum_H : ∑ p ∈ H.offDiag,
      (A ∪ H).card * ((A ∪ H).card - 1) * A.card * (A.card - 1) * (E_xy p).card =
      H.card * (H.card - 1) * 720 := by
    rw [Finset.sum_congr rfl hfib_eq, Finset.sum_const, hoff_H, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.card_biUnion hE_disj, hE_union] at hsum_H
  exact hsum_H

/-- Exact exclusion inequality `(11)` in integer counts out of `720`:
for `u → v` inside `T` under proper 6-coloring `col`, the number of permutations `π ∈ S_6`
in which `v` is a candidate, `u` is a candidate, and `t_u < t_v` satisfies
`count ≤ 720 / (s*(s-1)) - 720 / ((s+h)*(s+h-1)) - 720*h*(h-1) / ((s+h)*(s+h-1)*s*(s-1))`,
and equals `0` whenever `h = 0`! -/
lemma paletteThreshold_loss_bound (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {u v : V} (huT : u ∈ T) (hvT : v ∈ T) (huv : D.adj u v) :
    let Sv := paletteOf D T col v
    let Su := paletteOf D T col u
    let s := Sv.card
    let h := (Su \ Sv).card
    let Loss := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
      rank6 π (col v) ≤ paletteThreshold D T col π v ∧
      rank6 π (col u) ≤ paletteThreshold D T col π u ∧
      paletteThreshold D T col π u < paletteThreshold D T col π v)
    (h = 0 → Loss.card = 0) ∧
    (s = 2 → h ≤ 3 → Loss.card ≤ 240) ∧
    (s = 3 → h ≤ 3 → Loss.card ≤ 72) ∧
    (s = 4 → h ≤ 2 → Loss.card ≤ 32) := by
  intro Sv Su s h Loss
  have hcu_ne_cv : col u ≠ col v := hproper u huT v hvT huv
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  have hcu_Sv : col u ∈ Sv := pred_col_mem_paletteOf D T col huT huv
  have hcu_Su : col u ∈ Su := col_mem_paletteOf D T col u
  have hs2 : 2 ≤ s := by
    have hsub : ({col u, col v} : Finset (Fin 6)) ⊆ Sv := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact hcu_Sv
      · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv
    exact (Finset.card_pair hcu_ne_cv).symm ▸ Finset.card_le_card hsub
  let H : Finset (Fin 6) := Su \ Sv
  have hdisj : Disjoint Sv H := Finset.disjoint_sdiff
  have hUH_eq : Sv ∪ H = Sv ∪ Su := Finset.union_sdiff_self_eq_union
  have hU_card : (Sv ∪ H).card = s + h := Finset.card_union_of_disjoint hdisj
  -- Any `π ∈ Loss` MUST satisfy `IsFirstTwoIn π Sv (col u) (col v)`.
  have hLoss_sub_E0 : ∀ π ∈ Loss, IsFirstTwoIn π Sv (col u) (col v) := by
    intro π hπ
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hcv_cand, hcu_cand, htu_lt_tv⟩
    obtain ⟨htv_mem, hmv_lt, hlt_iff, hge⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
    have hcu_lt_tv : rank6 π (col u) < paletteThreshold D T col π v := lt_of_le_of_lt hcu_cand htu_lt_tv
    have hcu_eq_m : rank6 π (col u) = ((Sv.image (rank6 π)).min' _) :=
      (hlt_iff (rank6 π (col u)) (Finset.mem_image_of_mem _ hcu_Sv)).mp hcu_lt_tv
    have hcv_ne_m : rank6 π (col v) ≠ ((Sv.image (rank6 π)).min' _) := fun h =>
      hcu_ne_cv (rank6_inj π (hcu_eq_m.trans h.symm))
    have hcv_ge_tv : paletteThreshold D T col π v ≤ rank6 π (col v) :=
      hge (rank6 π (col v)) (Finset.mem_image_of_mem _ hcv_Sv) hcv_ne_m
    have hcv_eq_tv : rank6 π (col v) = paletteThreshold D T col π v := le_antisymm hcv_cand hcv_ge_tv
    refine ⟨hcu_Sv, hcv_Sv, hcu_ne_cv, by omega, fun x hx hxu hxv => ?_⟩
    have hrx_ne_m : rank6 π x ≠ ((Sv.image (rank6 π)).min' _) := fun heq =>
      hxu (rank6_inj π (heq.trans hcu_eq_m.symm))
    have hrx_ge : paletteThreshold D T col π v ≤ rank6 π x :=
      hge (rank6 π x) (Finset.mem_image_of_mem _ hx) hrx_ne_m
    have hrx_ne : rank6 π x ≠ rank6 π (col v) := fun heq => hxv (rank6_inj π heq)
    omega
  -- Part 1: `h = 0 → Loss.card = 0`.
  have hh0 : h = 0 → Loss.card = 0 := by
    intro h0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    have hSu_sub_Sv : Su ⊆ Sv := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    rcases (Finset.mem_filter.mp hπ).2 with ⟨hcv_cand, hcu_cand, htu_lt_tv⟩
    have hft := hLoss_sub_E0 π hπ
    obtain ⟨_, _, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
    have htv_eq : paletteThreshold D T col π v = rank6 π (col v) := by
      have hne_v : (Sv.image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
      have hmin_le : (Sv.image (rank6 π)).min' hne_v ≤ rank6 π (col u) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcu_Sv)
      have hcv_ne : rank6 π (col v) ≠ (Sv.image (rank6 π)).min' hne_v := by
        have := hft.2.2.2.1; omega
      exact le_antisymm (hge_v _ (Finset.mem_image_of_mem _ hcv_Sv) hcv_ne) hcv_cand
    by_cases hSu2 : 2 ≤ Su.card
    · obtain ⟨htu_mem, hmu_lt, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π u hSu2
      rcases Finset.mem_image.mp htu_mem with ⟨c, hcSu, hrc⟩
      have hcSv : c ∈ Sv := hSu_sub_Sv hcSu
      have hne_u : (Su.image (rank6 π)).Nonempty := Finset.Nonempty.image ⟨col u, hcu_Su⟩ _
      have hmu_mem : (Su.image (rank6 π)).min' hne_u ∈ Su.image (rank6 π) := Finset.min'_mem _ hne_u
      rcases Finset.mem_image.mp hmu_mem with ⟨c₀, hc₀Su, hrc₀⟩
      have hc₀Sv : c₀ ∈ Sv := hSu_sub_Sv hc₀Su
      have hc_ne_c₀ : c ≠ c₀ := fun heq => by rw [heq] at hrc; dsimp only [Su] at hrc₀; omega
      have hc_ne_v : c ≠ col v := fun heq => by rw [heq] at hrc; omega
      by_cases hc_u : c = col u
      · rw [hc_u] at hrc
        have hc₀_ne_u : c₀ ≠ col u := fun heq => hc_ne_c₀ (hc_u.trans heq.symm)
        have hc₀_ne_v : c₀ ≠ col v := fun heq => by rw [heq] at hrc₀; dsimp only [Su] at hrc₀; omega
        have := hft.2.2.2.2 c₀ hc₀Sv hc₀_ne_u hc₀_ne_v
        dsimp only [Su] at hrc₀; omega
      · have := hft.2.2.2.2 c hcSv hc_u hc_ne_v
        omega
    · have htu6 : paletteThreshold D T col π u = 6 :=
        (paletteThreshold_eq_six_iff D T col π u).mpr (by change Su.card ≤ 1; omega)
      have htv6 := paletteThreshold_le_six D T col π v
      omega
  -- Now define the three events `E0`, `E1`, `E2` for `(11)`.
  let E0 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π Sv (col u) (col v))
  let E1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π (Sv ∪ H) (col u) (col v))
  let E2 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
    (∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ IsFirstTwoIn π (Sv ∪ H) x y) ∧ IsFirstTwoIn π Sv (col u) (col v))
  have hE1_sub : E1 ⊆ E0 := fun π hπ => by
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, _, _, hlt, hmin⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu_Sv, hcv_Sv, hcu_ne_cv, hlt,
      fun x hx hxu hxv => hmin x (Finset.mem_union_left H hx) hxu hxv⟩
  have hE2_sub : E2 ⊆ E0 := fun π hπ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2.2⟩
  have hE1_E2_disj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun π h1 h2 => by
    rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, hlt1, hmin1⟩
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨x, hxH, y, hyH, _, hxU, _, _, hlt2, hmin2⟩
    have hx_ne_u : x ≠ col u := fun h => Finset.disjoint_left.mp hdisj hcu_Sv (h ▸ hxH)
    have hx_ne_v : x ≠ col v := fun h => Finset.disjoint_left.mp hdisj hcv_Sv (h ▸ hxH)
    have hy_ne_u : y ≠ col u := fun h => Finset.disjoint_left.mp hdisj hcu_Sv (h ▸ hyH)
    have hlt_vx : rank6 π (col v) < rank6 π x := hmin1 x hxU hx_ne_u hx_ne_v
    have hlt_yu : rank6 π y < rank6 π (col u) :=
      hmin2 (col u) (Finset.mem_union_left H hcu_Sv) hx_ne_u.symm hy_ne_u.symm
    omega
  have hLoss_disj_E1 : Disjoint Loss E1 := Finset.disjoint_left.mpr fun π hL h1 => by
    rcases (Finset.mem_filter.mp hL).2 with ⟨hcv_cand, _, htu_lt_tv⟩
    rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, _, hlt_uv, hmin_uv⟩
    have htv_le_cv : paletteThreshold D T col π v ≤ rank6 π (col v) := by
      obtain ⟨_, _, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
      have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
        Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
      have hmin_le : ((paletteOf D T col v).image (rank6 π)).min' hne_v ≤ rank6 π (col u) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcu_Sv)
      have hcv_ne : rank6 π (col v) ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by omega
      exact le_of_eq (le_antisymm (hge_v _ (Finset.mem_image_of_mem _ hcv_Sv) hcv_ne) hcv_cand)
    by_cases hSu2 : 2 ≤ Su.card
    · obtain ⟨htu_mem, hmu_lt, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π u hSu2
      rcases Finset.mem_image.mp htu_mem with ⟨c, hcSu, hrc⟩
      have hcU : c ∈ Sv ∪ H := hUH_eq.symm ▸ Finset.mem_union_right Sv hcSu
      have hne_u : ((paletteOf D T col u).image (rank6 π)).Nonempty :=
        Finset.Nonempty.image ⟨col u, hcu_Su⟩ _
      have hcu_le_mu : rank6 π (col u) ≤ ((paletteOf D T col u).image (rank6 π)).min' hne_u := by
        apply Finset.le_min'
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨z, hzSu, rfl⟩
        by_cases hzu : z = col u
        · rw [hzu]
        · by_cases hzv : z = col v
          · rw [hzv]; exact le_of_lt hlt_uv
          · exact le_of_lt (lt_trans hlt_uv (hmin_uv z (hUH_eq.symm ▸ Finset.mem_union_right Sv hzSu) hzu hzv))
      have hc_ne_u : c ≠ col u := fun heq => by rw [heq] at hrc; omega
      by_cases hc_v : c = col v
      · rw [hc_v] at hrc; omega
      · have := hmin_uv c hcU hc_ne_u hc_v; omega
    · have htu6 := (paletteThreshold_eq_six_iff D T col π u).mpr (by change Su.card ≤ 1; omega)
      have htv6 := paletteThreshold_le_six D T col π v
      omega
  have hLoss_disj_E2 : Disjoint Loss E2 := Finset.disjoint_left.mpr fun π hL h2 => by
    rcases (Finset.mem_filter.mp hL).2 with ⟨_, hcu_cand, _⟩
    rcases (Finset.mem_filter.mp h2).2.1 with ⟨x, hxH, y, hyH, hxy, _, _, _, hlt_xy, hmin_xy⟩
    have hxSu : x ∈ Su := (Finset.mem_sdiff.mp hxH).1
    have hySu : y ∈ Su := (Finset.mem_sdiff.mp hyH).1
    have hcu_ne_x : col u ≠ x := fun h => Finset.disjoint_left.mp hdisj hcu_Sv (h ▸ hxH)
    have hcu_ne_y : col u ≠ y := fun h => Finset.disjoint_left.mp hdisj hcu_Sv (h ▸ hyH)
    have hy_lt_cu : rank6 π y < rank6 π (col u) :=
      hmin_xy (col u) (Finset.mem_union_left H hcu_Sv) hcu_ne_x hcu_ne_y
    have hSu2 : 2 ≤ Su.card := by
      have hsub : ({x, y} : Finset (Fin 6)) ⊆ Su := by
        intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact hxSu
        · rw [Finset.mem_singleton.mp hc']; exact hySu
      exact (Finset.card_pair hxy).symm ▸ Finset.card_le_card hsub
    obtain ⟨_, hmu_lt, _, hge_u⟩ := paletteThreshold_spec_of_card_ge_two D T col π u hSu2
    have hne_u : ((paletteOf D T col u).image (rank6 π)).Nonempty :=
      Finset.Nonempty.image ⟨x, hxSu⟩ _
    have hmu_le_x : ((paletteOf D T col u).image (rank6 π)).min' hne_u ≤ rank6 π x :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxSu)
    have hy_ne_m : rank6 π y ≠ ((paletteOf D T col u).image (rank6 π)).min' hne_u := by omega
    have htu_le_y : paletteThreshold D T col π u ≤ rank6 π y :=
      hge_u (rank6 π y) (Finset.mem_image_of_mem _ hySu) hy_ne_m
    omega
  have hLoss_card_le : Loss.card + E1.card + E2.card ≤ E0.card := by
    have hd1 : Disjoint Loss (E1 ∪ E2) := Finset.disjoint_union_right.mpr ⟨hLoss_disj_E1, hLoss_disj_E2⟩
    have hsub : Loss ∪ (E1 ∪ E2) ⊆ E0 := Finset.union_subset
      (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLoss_sub_E0 π hπ⟩)
      (Finset.union_subset hE1_sub hE2_sub)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hE1_E2_disj] at hle
    omega
  have hE0_eq : s * (s - 1) * E0.card = 720 := card_isFirstTwoIn Sv hcu_Sv hcv_Sv hcu_ne_cv
  have hE1_eq : (s + h) * (s + h - 1) * E1.card = 720 := by
    rw [← hU_card]
    exact card_isFirstTwoIn (Sv ∪ H) (Finset.mem_union_left H hcu_Sv)
      (Finset.mem_union_left H hcv_Sv) hcu_ne_cv
  have hE2_eq : (s + h) * (s + h - 1) * s * (s - 1) * E2.card = h * (h - 1) * 720 := by
    rw [← hU_card]
    exact card_isFirstTwoIn_joint hdisj hcu_Sv hcv_Sv hcu_ne_cv
  refine ⟨hh0, ?_, ?_, ?_⟩
  · intro hs hh3
    rw [hs] at hE0_eq hE1_eq hE2_eq
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with hh | hh | hh | hh <;>
      · rw [hh] at hE1_eq hE2_eq; omega
  · intro hs hh3
    rw [hs] at hE0_eq hE1_eq hE2_eq
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 by omega) with hh | hh | hh | hh <;>
      · rw [hh] at hE1_eq hE2_eq; omega
  · intro hs hh2
    rw [hs] at hE0_eq hE1_eq hE2_eq
    rcases (show h = 0 ∨ h = 1 ∨ h = 2 by omega) with hh | hh | hh <;>
      · rw [hh] at hE1_eq hE2_eq; omega

/-! ### Exact `tbEvenSet` (`r = 3`) Count + `8 * C(k, 2)` Joint Rescue Orders -/

section PairedBlockRescue

variable [Fintype V]

private lemma tbEvenUnion_six_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    ∀ b, tbEvenUnion D T (r := 3) col π b ⊆ T
  | 0 => Finset.empty_subset _
  | b + 1 => Finset.union_subset (tbEvenUnion_six_subset D T col π b)
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ T))

private lemma tbEvenSet_six_subset (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    tbEvenSet D T (r := 3) col π ⊆ T :=
  tbEvenUnion_six_subset D T col π 3

private lemma tbEvenUnion_six_mono (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) :
    tbEvenUnion D T (r := 3) col π b₁ ⊆ tbEvenUnion D T (r := 3) col π b₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans Finset.subset_union_left

private lemma tbEvenUnion_six_block_lt (D : HoleRotation.Digraph V) (T : Finset V)
    (col : V → Fin 6) (π : Equiv.Perm (Fin 6)) :
    ∀ (b : ℕ) {v : V}, v ∈ tbEvenUnion D T (r := 3) col π b → (π.symm (col v)).val / 2 < b
  | 0, _, hv => False.elim (Finset.notMem_empty _ hv)
  | b + 1, _, hv => by
    rcases Finset.mem_union.mp hv with hprev | hcur
    · exact Nat.lt_succ_of_lt (tbEvenUnion_six_block_lt D T col π b hprev)
    · have := (Finset.mem_filter.mp (Finset.mem_filter.mp hcur).1).2; omega

private lemma isKernelPerfect_tbEvenSet_six (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    (π : Equiv.Perm (Fin 6)) :
    D.IsKernelPerfect (tbEvenSet D T (r := 3) col π) := by
  have hcol_ind : ∀ c : Fin 6, D.IsIndep (T.filter (fun v => col v = c)) := fun c u hu v hv hadj =>
    hproper u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hadj
      ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hblock_kp : ∀ b : ℕ, D.IsKernelPerfect (T.filter (fun v => (π.symm (col v)).val / 2 = b)) := by
    intro b
    by_cases hb : 2 * b + 1 < 6
    · let c₁ := π ⟨2 * b, by omega⟩
      let c₂ := π ⟨2 * b + 1, hb⟩
      have hsub : T.filter (fun v => (π.symm (col v)).val / 2 = b) ⊆
          T.filter (fun v => col v = c₁) ∪ T.filter (fun v => col v = c₂) := by
        intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvT, hdiv⟩
        rcases (show (π.symm (col v)).val = 2 * b ∨ (π.symm (col v)).val = 2 * b + 1 by omega) with h0 | h1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvT, by
            have : π.symm (col v) = ⟨2 * b, by omega⟩ := Fin.ext h0
            dsimp only [c₁]; rw [← this, Equiv.apply_symm_apply]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvT, by
            have : π.symm (col v) = ⟨2 * b + 1, hb⟩ := Fin.ext h1
            dsimp only [c₂]; rw [← this, Equiv.apply_symm_apply]⟩)
      exact fun U hU => TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind c₁) (hcol_ind c₂) U (hU.trans hsub)
    · have hemp : T.filter (fun v => (π.symm (col v)).val / 2 = b) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hdiv; have := (π.symm (col v)).isLt; omega
      rw [hemp]; intro U hU; rw [Finset.subset_empty.mp hU]
      exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  suffices ∀ b, D.IsKernelPerfect (tbEvenUnion D T (r := 3) col π b) from this 3
  intro b
  induction b with
  | zero =>
    intro U hU; simp only [tbEvenUnion] at hU; rw [Finset.subset_empty.mp hU]
    exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
  | succ b ih =>
    exact TotalBipartite.isKernelPerfect_union_of_no_arcs_into D ih
      (fun U hU => hblock_kp b U (hU.trans (Finset.filter_subset _ _)))
      (fun u hu _ hv => (Finset.mem_filter.mp hv).2 u hu)

/-- Exact count of permutations in `Equiv.Perm (Fin 6)` placing a given 2-2-2 partition into
blocks `{0, 1}`, `{2, 3}`, `{4, 5}` equals `8`. -/
private lemma card_perm_three_blocks_eq_eight {A B C : Finset (Fin 6)}
    (hA : A.card = 2) (hB : B.card = 2) (hC : C.card = 2)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
      π 0 ∈ A ∧ π 1 ∈ A ∧ π 2 ∈ B ∧ π 3 ∈ B ∧ π 4 ∈ C ∧ π 5 ∈ C)).card = 8 := by
  obtain ⟨a₀, a₁, ha_ne, rfl⟩ := Finset.card_eq_two.mp hA
  obtain ⟨b₀, b₁, hb_ne, rfl⟩ := Finset.card_eq_two.mp hB
  obtain ⟨c₀, c₁, hc_ne, rfl⟩ := Finset.card_eq_two.mp hC
  let mkFun : Bool × Bool × Bool → Fin 6 → Fin 6 := fun ⟨s1, s2, s3⟩ i =>
    match i.val with
    | 0 => if s1 then a₁ else a₀
    | 1 => if s1 then a₀ else a₁
    | 2 => if s2 then b₁ else b₀
    | 3 => if s2 then b₀ else b₁
    | 4 => if s3 then c₁ else c₀
    | _ => if s3 then c₀ else c₁
  have hmk_inj : ∀ t : Bool × Bool × Bool, Function.Injective (mkFun t) := by
    rintro ⟨s1, s2, s3⟩ i j hij
    have hmem : ∀ k : Fin 6,
        (k.val < 2 → mkFun (s1, s2, s3) k ∈ ({a₀, a₁} : Finset (Fin 6))) ∧
        (2 ≤ k.val ∧ k.val < 4 → mkFun (s1, s2, s3) k ∈ ({b₀, b₁} : Finset (Fin 6))) ∧
        (4 ≤ k.val → mkFun (s1, s2, s3) k ∈ ({c₀, c₁} : Finset (Fin 6))) := by
      intro k; fin_cases k
      · refine ⟨fun _ => by cases s1 <;> simp [mkFun], fun h => by simp at h, fun h => by simp at h⟩
      · refine ⟨fun _ => by cases s1 <;> simp [mkFun], fun h => by simp at h, fun h => by simp at h⟩
      · refine ⟨fun h => by simp at h, fun _ => by cases s2 <;> simp [mkFun], fun h => by simp at h⟩
      · refine ⟨fun h => by simp at h, fun _ => by cases s2 <;> simp [mkFun], fun h => by simp at h⟩
      · refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ => by cases s3 <;> simp [mkFun]⟩
      · refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ => by cases s3 <;> simp [mkFun]⟩
    have hsame : (i.val < 2 ∧ j.val < 2) ∨ (2 ≤ i.val ∧ i.val < 4 ∧ 2 ≤ j.val ∧ j.val < 4) ∨
        (4 ≤ i.val ∧ 4 ≤ j.val) := by
      by_cases hi1 : i.val < 2
      · by_cases hj1 : j.val < 2
        · exact Or.inl ⟨hi1, hj1⟩
        · by_cases hj2 : j.val < 4
          · exact False.elim (Finset.disjoint_left.mp hAB ((hmem i).1 hi1) (hij ▸ (hmem j).2.1 ⟨by omega, hj2⟩))
          · exact False.elim (Finset.disjoint_left.mp hAC ((hmem i).1 hi1) (hij ▸ (hmem j).2.2 (by omega)))
      · by_cases hi2 : i.val < 4
        · by_cases hj1 : j.val < 2
          · exact False.elim (Finset.disjoint_left.mp hAB (hij.symm ▸ (hmem j).1 hj1) ((hmem i).2.1 ⟨by omega, hi2⟩))
          · by_cases hj2 : j.val < 4
            · exact Or.inr (Or.inl ⟨by omega, hi2, by omega, hj2⟩)
            · exact False.elim (Finset.disjoint_left.mp hBC ((hmem i).2.1 ⟨by omega, hi2⟩) (hij ▸ (hmem j).2.2 (by omega)))
        · by_cases hj1 : j.val < 2
          · exact False.elim (Finset.disjoint_left.mp hAC (hij.symm ▸ (hmem j).1 hj1) ((hmem i).2.2 (by omega)))
          · by_cases hj2 : j.val < 4
            · exact False.elim (Finset.disjoint_left.mp hBC (hij.symm ▸ (hmem j).2.1 ⟨by omega, hj2⟩) ((hmem i).2.2 (by omega)))
            · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    rcases hsame with ⟨hi, hj⟩ | ⟨hi1, hi2, hj1, hj2⟩ | ⟨hi, hj⟩
    · fin_cases i <;> fin_cases j <;> simp at hi hj <;> cases s1 <;>
        simp [mkFun] at hij <;> first | rfl | exact False.elim (ha_ne hij) | exact False.elim (ha_ne hij.symm)
    · fin_cases i <;> fin_cases j <;> simp at hi1 hi2 hj1 hj2 <;> cases s2 <;>
        simp [mkFun] at hij <;> first | rfl | exact False.elim (hb_ne hij) | exact False.elim (hb_ne hij.symm)
    · fin_cases i <;> fin_cases j <;> simp at hi hj <;> cases s3 <;>
        simp [mkFun] at hij <;> first | rfl | exact False.elim (hc_ne hij) | exact False.elim (hc_ne hij.symm)
  let mkPerm : Bool × Bool × Bool → Equiv.Perm (Fin 6) := fun t =>
    Equiv.ofBijective (mkFun t) ⟨hmk_inj t, Finite.injective_iff_surjective.mp (hmk_inj t)⟩
  have hmkPerm_inj : Function.Injective mkPerm := by
    rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ hEq
    have h0 : mkFun (a1, b1, c1) 0 = mkFun (a2, b2, c2) 0 := congrArg (fun p => p 0) hEq
    have h2 : mkFun (a1, b1, c1) 2 = mkFun (a2, b2, c2) 2 := congrArg (fun p => p 2) hEq
    have h4 : mkFun (a1, b1, c1) 4 = mkFun (a2, b2, c2) 4 := congrArg (fun p => p 4) hEq
    have ha_eq : a1 = a2 := by cases a1 <;> cases a2 <;> simp [mkFun] at h0 <;> first | rfl | exact False.elim (ha_ne h0) | exact False.elim (ha_ne h0.symm)
    have hb_eq : b1 = b2 := by cases b1 <;> cases b2 <;> simp [mkFun] at h2 <;> first | rfl | exact False.elim (hb_ne h2) | exact False.elim (hb_ne h2.symm)
    have hc_eq : c1 = c2 := by cases c1 <;> cases c2 <;> simp [mkFun] at h4 <;> first | rfl | exact False.elim (hc_ne h4) | exact False.elim (hc_ne h4.symm)
    subst ha_eq; subst hb_eq; subst hc_eq; rfl
  have himg : (Finset.univ : Finset (Bool × Bool × Bool)).image mkPerm =
      Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
        π 0 ∈ ({a₀, a₁} : Finset (Fin 6)) ∧ π 1 ∈ ({a₀, a₁} : Finset (Fin 6)) ∧
        π 2 ∈ ({b₀, b₁} : Finset (Fin 6)) ∧ π 3 ∈ ({b₀, b₁} : Finset (Fin 6)) ∧
        π 4 ∈ ({c₀, c₁} : Finset (Fin 6)) ∧ π 5 ∈ ({c₀, c₁} : Finset (Fin 6))) := by
    ext π
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨s1, s2, s3⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases s1 <;> simp [mkPerm, mkFun]
      · cases s1 <;> simp [mkPerm, mkFun]
      · cases s2 <;> simp [mkPerm, mkFun]
      · cases s2 <;> simp [mkPerm, mkFun]
      · cases s3 <;> simp [mkPerm, mkFun]
      · cases s3 <;> simp [mkPerm, mkFun]
    · rintro ⟨h0, h1, h2, h3, h4, h5⟩
      refine ⟨(decide (π 0 = a₁), decide (π 2 = b₁), decide (π 4 = c₁)), ?_⟩
      ext i
      have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; simp at this
      have h23 : π 2 ≠ π 3 := fun h => by have := π.injective h; simp at this
      have h45 : π 4 ≠ π 5 := fun h => by have := π.injective h; simp at this
      fin_cases i
      · rcases h0 with h0 | h0 <;> simp [mkPerm, mkFun, h0, ha_ne]
      · rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp [mkPerm, mkFun, h0, h1, ha_ne] at h01 ⊢
      · rcases h2 with h2 | h2 <;> simp [mkPerm, mkFun, h2, hb_ne]
      · rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> simp [mkPerm, mkFun, h2, h3, hb_ne] at h23 ⊢
      · rcases h4 with h4 | h4 <;> simp [mkPerm, mkFun, h4, hc_ne]
      · rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> simp [mkPerm, mkFun, h4, h5, hc_ne] at h45 ⊢
  rw [← himg, Finset.card_image_of_injective _ hmkPerm_inj]
  decide

/-- Paired-block `tbEvenSet` (`r = 3`) exact lower bound WITH `8 * C(k, 2)` joint rescue orders
when `|S_v| = 4` and `k` predecessors have outside palette colors (`S_u \ S_v ≠ ∅`). -/
lemma tbEvenSet_six_count_with_rescue (D : HoleRotation.Digraph V) (T : Finset V)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v)
    {v : V} (hvT : v ∈ T) :
    let Sv := paletteOf D T col v
    let s := Sv.card
    let Kpreds := (D.inNbrsOn T v).filter (fun u => (paletteOf D T col u \ Sv).Nonempty)
    let Np := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card
    (s = 1 → 720 ≤ Np) ∧
    (s = 2 → 432 ≤ Np) ∧
    (s = 3 → 312 ≤ Np) ∧
    (s = 4 → D.inDegOn T v = 3 → 264 + 8 * Kpreds.card.choose 2 ≤ Np) := by
  intro Sv s Kpreds Np
  let c₀ : Fin 6 := col v
  let Cv : Finset (Fin 6) := (D.inNbrsOn T v).image col
  have hc₀_not_Cv : c₀ ∉ Cv := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨u, hu, heq⟩
    rcases D.mem_inNbrsOn.mp hu with ⟨huT, huv⟩
    exact hproper u huT v hvT huv heq
  have hSv_eq : Sv = insert c₀ Cv := rfl
  have hCv_card : Cv.card + 1 = s := by
    dsimp only [s]; rw [hSv_eq, Finset.card_insert_of_notMem hc₀_not_Cv]
  let Out : Finset (Fin 6) := (Finset.univ.erase c₀) \ Cv
  have hOut_card : Out.card = 6 - s := by
    have hCv_sub : Cv ⊆ Finset.univ.erase c₀ := fun c hc =>
      Finset.mem_erase.mpr ⟨fun h => hc₀_not_Cv (h ▸ hc), Finset.mem_univ c⟩
    rw [Finset.card_sdiff_of_subset hCv_sub, Finset.card_erase_of_mem (Finset.mem_univ c₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hc₀_not_Out : c₀ ∉ Out := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  let fib (p : Fin 6) : Finset (Equiv.Perm (Fin 6)) :=
    Finset.univ.filter (fun π => π p = c₀ ∧
      ∀ x ∈ Finset.univ.filter (fun z : Fin 6 => z.val < 2 * (p.val / 2)), π x ∈ Out)
  have hfib_sub : (Finset.univ : Finset (Fin 6)).biUnion fib ⊆
      Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π) := by
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨p, _, hπp⟩
    rcases (Finset.mem_filter.mp hπp).2 with ⟨hπ_eq, hGood⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
    let b := (π.symm (col v)).val / 2
    have hb_le : b + 1 ≤ 3 := by have := (π.symm (col v)).isLt; omega
    change v ∈ tbEvenUnion D T (r := 3) col π 3
    refine tbEvenUnion_six_mono D T col π hb_le ?_
    change v ∈ tbEvenUnion D T (r := 3) col π b ∪ _
    apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvT, rfl⟩, fun u hu hadj => ?_⟩
    have huT : u ∈ T := tbEvenUnion_six_subset D T col π b hu
    have hlt : (π.symm (col u)).val / 2 < b := tbEvenUnion_six_block_lt D T col π b hu
    have hp_eq : π.symm c₀ = p := by rw [← hπ_eq, Equiv.symm_apply_apply]
    have hlt' : (π.symm (col u)).val < 2 * (p.val / 2) := by
      have : b = p.val / 2 := by dsimp only [b, c₀]; rw [hp_eq]
      omega
    have hmemG := hGood (π.symm (col u)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
    rw [Equiv.apply_symm_apply] at hmemG
    exact (Finset.mem_sdiff.mp hmemG).2 (Finset.mem_image.mpr ⟨u, D.mem_inNbrsOn.mpr ⟨huT, hadj⟩, rfl⟩)
  have hfib_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)) fib :=
    fun p₁ _ p₂ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
      hne (π.injective ((Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm))
  have hfib_card : ∀ p : Fin 6,
      (fib p).card = (6 - s).descFactorial (2 * (p.val / 2)) * (5 - 2 * (p.val / 2)).factorial := by
    intro p
    let Bad : Finset (Fin 6) := Finset.univ.filter (fun z : Fin 6 => z.val < 2 * (p.val / 2))
    have hp_not_Bad : p ∉ Bad := by simp [Bad]; omega
    have hBad_card : Bad.card = 2 * (p.val / 2) := by
      have hbij : Bad.card = (Finset.range (2 * (p.val / 2))).card := by
        refine Finset.card_bij (fun z _ => z.val) (fun z hz => Finset.mem_range.mpr (Finset.mem_filter.mp hz).2)
          (fun a _ b _ h => Fin.ext h) (fun m hm => ?_)
        have hmlt : m < 2 * (p.val / 2) := Finset.mem_range.mp hm
        have hp_lt := p.isLt
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hfc := TotalBipartite.card_perm_fix_mapsTo (p := p) (c₀ := c₀) (Bad := Bad) (Good := Out)
      hp_not_Bad hc₀_not_Out
    rw [Fintype.card_fin, hBad_card, hOut_card] at hfc
    convert hfc
  have hstd_sum : ((Finset.univ : Finset (Fin 6)).biUnion fib).card =
      ∑ p : Fin 6, (6 - s).descFactorial (2 * (p.val / 2)) * (5 - 2 * (p.val / 2)).factorial := by
    rw [Finset.card_biUnion hfib_disj]
    exact Finset.sum_congr rfl fun p _ => hfib_card p
  have hstd_le : ((Finset.univ : Finset (Fin 6)).biUnion fib).card ≤ Np :=
    Finset.card_le_card hfib_sub
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [hs] at hstd_sum
    have hval : ∑ p : Fin 6, (6 - 1).descFactorial (2 * (p.val / 2)) * (5 - 2 * (p.val / 2)).factorial = 720 := by
      decide
    omega
  · intro hs
    rw [hs] at hstd_sum
    have hval : ∑ p : Fin 6, (6 - 2).descFactorial (2 * (p.val / 2)) * (5 - 2 * (p.val / 2)).factorial = 432 := by
      decide
    omega
  · intro hs
    rw [hs] at hstd_sum
    have hval : ∑ p : Fin 6, (6 - 3).descFactorial (2 * (p.val / 2)) * (5 - 2 * (p.val / 2)).factorial = 312 := by
      decide
    omega
  · intro hs hdeg3
    have hstd264 : ((Finset.univ : Finset (Fin 6)).biUnion fib).card = 264 := by
      rw [hstd_sum, hs]; decide
    -- For `s = 4`, `Out.card = 2`, so `fib 4 = fib 5 = ∅`: every standard perm has `rank6 π c₀ < 4`.
    have hstd_lt4 : ∀ π ∈ (Finset.univ : Finset (Fin 6)).biUnion fib, rank6 π c₀ < 4 := by
      intro π hπ
      rcases Finset.mem_biUnion.mp hπ with ⟨p, _, hπp⟩
      have hp_eq : π.symm c₀ = p := by
        rw [← (Finset.mem_filter.mp hπp).2.1, Equiv.symm_apply_apply]
      have hcard_pos : 0 < (fib p).card := Finset.card_pos.mpr ⟨π, hπp⟩
      rw [hfib_card p, hs] at hcard_pos
      have hp_lt4 : p.val < 4 := by
        fin_cases p <;> simp_all [Nat.descFactorial]
      unfold rank6; rw [hp_eq]; exact hp_lt4
    -- `col` is injective on `D.inNbrsOn T v` since `Cv.card = 3 = D.inDegOn T v`.
    have hcol_inj : Set.InjOn col ↑(D.inNbrsOn T v) := by
      apply Finset.injOn_of_card_image_eq
      change Cv.card = D.inDegOn T v; omega
    let KC : Finset (Fin 6) := Kpreds.image col
    have hKC_card : KC.card = Kpreds.card :=
      Finset.card_image_of_injOn (hcol_inj.mono (Finset.filter_subset _ _))
    have hKC_sub_Cv : KC ⊆ Cv := Finset.image_subset_image (Finset.filter_subset _ _)
    let Resc (P : Finset (Fin 6)) : Finset (Equiv.Perm (Fin 6)) :=
      Finset.univ.filter (fun π =>
        π 0 ∈ Out ∧ π 1 ∈ Out ∧ π 2 ∈ P ∧ π 3 ∈ P ∧ π 4 ∈ Sv \ P ∧ π 5 ∈ Sv \ P)
    let AllResc : Finset (Equiv.Perm (Fin 6)) := (KC.powersetCard 2).biUnion Resc
    have hResc_card : ∀ P ∈ KC.powersetCard 2, (Resc P).card = 8 := by
      intro P hP
      rcases Finset.mem_powersetCard.mp hP with ⟨hPKC, hP2⟩
      have hPSv : P ⊆ Sv := hPKC.trans (hKC_sub_Cv.trans (Finset.subset_insert c₀ Cv))
      have hRem2 : (Sv \ P).card = 2 := by rw [Finset.card_sdiff_of_subset hPSv]; omega
      have hOut2 : Out.card = 2 := by omega
      have hOut_disj_Sv : Disjoint Out Sv := Finset.disjoint_left.mpr fun c hcO hcS => by
        rcases Finset.mem_insert.mp hcS with rfl | hcCv
        · exact hc₀_not_Out hcO
        · exact (Finset.mem_sdiff.mp hcO).2 hcCv
      exact card_perm_three_blocks_eq_eight hOut2 hP2 hRem2
        (hOut_disj_Sv.mono_right hPSv) (hOut_disj_Sv.mono_right Finset.sdiff_subset)
        Finset.disjoint_sdiff
    have hResc_disj : Set.PairwiseDisjoint (↑(KC.powersetCard 2) : Set (Finset (Fin 6))) Resc := by
      intro P₁ hP₁ P₂ hP₂ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, hp2_1, hp3_1, _, _⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, hp2_2, hp3_2, _, _⟩
      have h23_ne : π 2 ≠ π 3 := fun h => by have := π.injective h; simp at this
      have hP1_eq : P₁ = {π 2, π 3} := (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hp2_1
          · rw [Finset.mem_singleton.mp hx']; exact hp3_1)
        (by rw [Finset.card_pair h23_ne, (Finset.mem_powersetCard.mp hP₁).2])).symm
      have hP2_eq : P₂ = {π 2, π 3} := (Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hp2_2
          · rw [Finset.mem_singleton.mp hx']; exact hp3_2)
        (by rw [Finset.card_pair h23_ne, (Finset.mem_powersetCard.mp hP₂).2])).symm
      exact hne (hP1_eq.trans hP2_eq.symm)
    have hAllResc_card : AllResc.card = 8 * Kpreds.card.choose 2 := by
      rw [Finset.card_biUnion hResc_disj, Finset.sum_congr rfl hResc_card, Finset.sum_const,
        Finset.card_powersetCard, hKC_card, smul_eq_mul, mul_comm]
    -- Every `π ∈ AllResc` has `rank6 π c₀ ≥ 4`, hence disjoint from standard `264`.
    have hAllResc_ge4 : ∀ π ∈ AllResc, 4 ≤ rank6 π c₀ := by
      intro π hπ
      rcases Finset.mem_biUnion.mp hπ with ⟨P, hP, hπP⟩
      rcases (Finset.mem_filter.mp hπP).2 with ⟨h0, h1, h2, h3, _, _⟩
      have hc₀_not_P : c₀ ∉ P := fun h => hc₀_not_Cv (hKC_sub_Cv ((Finset.mem_powersetCard.mp hP).1 h))
      by_contra hlt4
      have hr := (π.symm c₀).isLt
      have hcases : π.symm c₀ = 0 ∨ π.symm c₀ = 1 ∨ π.symm c₀ = 2 ∨ π.symm c₀ = 3 := by
        unfold rank6 at hlt4
        rcases (show (π.symm c₀).val = 0 ∨ (π.symm c₀).val = 1 ∨ (π.symm c₀).val = 2 ∨ (π.symm c₀).val = 3 by omega)
          with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rcases hcases with h | h | h | h
      · exact hc₀_not_Out (by rw [← Equiv.apply_symm_apply π c₀, h]; exact h0)
      · exact hc₀_not_Out (by rw [← Equiv.apply_symm_apply π c₀, h]; exact h1)
      · exact hc₀_not_P (by rw [← Equiv.apply_symm_apply π c₀, h]; exact h2)
      · exact hc₀_not_P (by rw [← Equiv.apply_symm_apply π c₀, h]; exact h3)
    have hdisj_std_resc : Disjoint ((Finset.univ : Finset (Fin 6)).biUnion fib) AllResc :=
      Finset.disjoint_left.mpr fun π h1 h2 => by
        have := hstd_lt4 π h1; have := hAllResc_ge4 π h2; omega
    -- Every `π ∈ AllResc` puts `v ∈ tbEvenSet D T col π`!
    have hAllResc_sub : AllResc ⊆
        Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π) := by
      intro π hπ
      rcases Finset.mem_biUnion.mp hπ with ⟨P, hP, hπP⟩
      rcases (Finset.mem_filter.mp hπP).2 with ⟨h0, h1, h2, h3, h4, h5⟩
      have hge4 := hAllResc_ge4 π hπ
      have hlt6 := rank6_lt_six π c₀
      have hdiv2 : (π.symm (col v)).val / 2 = 2 := by
        unfold rank6 at hge4 hlt6; dsimp only [c₀] at hge4 hlt6; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ π, ?_⟩
      change v ∈ tbEvenUnion D T (r := 3) col π 2 ∪ _
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvT, hdiv2⟩, fun u hu huv => ?_⟩
      have huT : u ∈ T := tbEvenUnion_six_subset D T col π 2 hu
      have hu_lt2 : (π.symm (col u)).val / 2 < 2 := tbEvenUnion_six_block_lt D T col π 2 hu
      have huCv : col u ∈ Cv := Finset.mem_image_of_mem col (D.mem_inNbrsOn.mpr ⟨huT, huv⟩)
      have hu_not_Out : col u ∉ Out := fun h => (Finset.mem_sdiff.mp h).2 huCv
      have hu_not_b0 : (π.symm (col u)).val / 2 ≠ 0 := by
        intro h0'
        have hc : π.symm (col u) = 0 ∨ π.symm (col u) = 1 := by
          rcases (show (π.symm (col u)).val = 0 ∨ (π.symm (col u)).val = 1 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hc with h | h
        · exact hu_not_Out (by rw [← Equiv.apply_symm_apply π (col u), h]; exact h0)
        · exact hu_not_Out (by rw [← Equiv.apply_symm_apply π (col u), h]; exact h1)
      have hu_b1 : (π.symm (col u)).val / 2 = 1 := by omega
      -- Since `u` is in block 1, `col u ∈ P ⊆ KC`, so `u ∈ Kpreds`, giving an outside predecessor!
      have hu_in_P : col u ∈ P := by
        have hc : π.symm (col u) = 2 ∨ π.symm (col u) = 3 := by
          rcases (show (π.symm (col u)).val = 2 ∨ (π.symm (col u)).val = 3 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hc with h | h
        · rw [← Equiv.apply_symm_apply π (col u), h]; exact h2
        · rw [← Equiv.apply_symm_apply π (col u), h]; exact h3
      have hu_KC : col u ∈ KC := (Finset.mem_powersetCard.mp hP).1 hu_in_P
      rcases Finset.mem_image.mp hu_KC with ⟨u', hu'K, hcol_eq⟩
      have hu_eq : u' = u := hcol_inj (Finset.filter_subset _ _ hu'K)
        (D.mem_inNbrsOn.mpr ⟨huT, huv⟩) hcol_eq
      subst hu_eq
      rcases (Finset.mem_filter.mp hu'K).2 with ⟨c_out, hc_out⟩
      rcases Finset.mem_sdiff.mp hc_out with ⟨hc_Su, hc_not_Sv⟩
      have hc_ne_u : c_out ≠ col u' := fun h => hc_not_Sv (h ▸ pred_col_mem_paletteOf D T col huT huv)
      rcases Finset.mem_insert.mp hc_Su with hEq | hImg
      · exact hc_ne_u hEq
      · rcases Finset.mem_image.mp hImg with ⟨z, hzIn, hcz⟩
        rcases D.mem_inNbrsOn.mp hzIn with ⟨hzT, hzu⟩
        have hz_Out : col z ∈ Out := by
          rw [hcz]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hc_not_Sv (h ▸ col_mem_paletteOf D T col v),
            Finset.mem_univ _⟩, fun hCv => hc_not_Sv (Finset.mem_insert_of_mem hCv)⟩
        -- Since `col z ∈ Out`, `π.symm (col z) ∈ {0, 1}`, so `z ∈ tbEvenUnion D T col π 1`!
        have hz_b0 : (π.symm (col z)).val / 2 = 0 := by
          by_contra hne0
          have hge2 : 2 ≤ (π.symm (col z)).val := by omega
          have hlt6' := (π.symm (col z)).isLt
          have hOut_disj_Sv : Disjoint Out Sv := Finset.disjoint_left.mpr fun c hcO hcS => by
            rcases Finset.mem_insert.mp hcS with rfl | hcCv
            · exact hc₀_not_Out hcO
            · exact (Finset.mem_sdiff.mp hcO).2 hcCv
          have hPSv : P ⊆ Sv := (Finset.mem_powersetCard.mp hP).1.trans
            (hKC_sub_Cv.trans (Finset.subset_insert c₀ Cv))
          have hcases : π.symm (col z) = 2 ∨ π.symm (col z) = 3 ∨ π.symm (col z) = 4 ∨ π.symm (col z) = 5 := by
            rcases (show (π.symm (col z)).val = 2 ∨ (π.symm (col z)).val = 3 ∨
              (π.symm (col z)).val = 4 ∨ (π.symm (col z)).val = 5 by omega) with h | h | h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Or.inl (Fin.ext h))
            · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
            · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
          rcases hcases with h | h | h | h
          · exact Finset.disjoint_left.mp hOut_disj_Sv hz_Out (hPSv (by rw [← Equiv.apply_symm_apply π (col z), h]; exact h2))
          · exact Finset.disjoint_left.mp hOut_disj_Sv hz_Out (hPSv (by rw [← Equiv.apply_symm_apply π (col z), h]; exact h3))
          · exact Finset.disjoint_left.mp hOut_disj_Sv hz_Out (Finset.sdiff_subset (by rw [← Equiv.apply_symm_apply π (col z), h]; exact h4))
          · exact Finset.disjoint_left.mp hOut_disj_Sv hz_Out (Finset.sdiff_subset (by rw [← Equiv.apply_symm_apply π (col z), h]; exact h5))
        have hz_taken : z ∈ tbEvenUnion D T (r := 3) col π 1 := by
          change z ∈ ∅ ∪ _
          apply Finset.mem_union_right
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hzT, hz_b0⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        -- Contradiction: `u'` was in `tbEvenUnion ... 2` with block 1, yet has taken predecessor `z` in block 0!
        rcases Finset.mem_union.mp hu with hu1 | hu2
        · have := tbEvenUnion_six_block_lt D T col π 1 hu1; omega
        · exact (Finset.mem_filter.mp hu2).2 z hz_taken hzu
    have htotal := Finset.card_le_card (Finset.union_subset hfib_sub hAllResc_sub)
    rw [Finset.card_union_of_disjoint hdisj_std_resc, hstd264, hAllResc_card] at htotal
    exact htotal

/-- Degree-sensitive KP floor function for Theorem 3 (`Δ⁻ ≤ 3`):
`0 ↦ 1`, `1 ↦ 28 / 45`, `2 ↦ 4 / 9`, `≥ 3 ↦ 7 / 18`. -/
noncomputable def kappaLocalPaletteDeg : ℕ → ℝ
  | 0 => 1
  | 1 => 28 / 45
  | 2 => 4 / 9
  | _ => 7 / 18

lemma kappaLocalPaletteDeg_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    kappaLocalPaletteDeg d₂ ≤ kappaLocalPaletteDeg d₁ := by
  match d₁, d₂ with
  | 0, 0 => exact le_rfl
  | 0, 1 => unfold kappaLocalPaletteDeg; norm_num
  | 0, 2 => unfold kappaLocalPaletteDeg; norm_num
  | 0, _ + 3 => unfold kappaLocalPaletteDeg; norm_num
  | 1, 0 => omega
  | 1, 1 => exact le_rfl
  | 1, 2 => unfold kappaLocalPaletteDeg; norm_num
  | 1, _ + 3 => unfold kappaLocalPaletteDeg; norm_num
  | 2, 0 => omega
  | 2, 1 => omega
  | 2, 2 => exact le_rfl
  | 2, _ + 3 => unfold kappaLocalPaletteDeg; norm_num
  | _ + 3, 0 => omega
  | _ + 3, 1 => omega
  | _ + 3, 2 => omega
  | _ + 3, _ + 3 => unfold kappaLocalPaletteDeg; exact le_rfl

/-- **2/3–1/3 Mixed Color-Order Law on Any Properly 6-Colored `Δ⁻ ≤ 3` Subdigraph:**
Simultaneously achieves inclusion probabilities `1, 28/45, 4/9, 7/18` at internal indegrees
`0, 1, 2, 3` (arbitrary digons allowed!). -/
theorem hasKPCoverProbFn_localPalette_of_six_coloring (D : HoleRotation.Digraph V) (T : Finset V)
    (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3)
    {col : V → Fin 6} (hproper : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → col u ≠ col v) :
    HasKPCoverProbFn D T (fun v => kappaLocalPaletteDeg (D.inDegOn T v)) := by
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  let μ : Finset V → ℝ := fun K =>
    ((2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tbEvenSet D T (r := 3) col π = K)).card +
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => paletteThresholdSet D T col π = K)).card : ℕ) : ℝ) / 2160
  have htb_mem : ∀ π : Equiv.Perm (Fin 6), tbEvenSet D T (r := 3) col π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (tbEvenSet_six_subset D T col π),
      isKernelPerfect_tbEvenSet_six D T hproper π⟩
  have hpal_mem : ∀ π : Equiv.Perm (Fin 6), paletteThresholdSet D T col π ∈ KP := fun π =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (paletteThresholdSet_subset D T col π),
      isKernelPerfect_paletteThresholdSet D T hproper π⟩
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; positivity, fun K hK => ?_, ?_⟩
    · have h1 : Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tbEvenSet D T (r := 3) col π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq; exact hK (hEq ▸ htb_mem π)
      have h2 : Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => paletteThresholdSet D T col π = K) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hEq; exact hK (hEq ▸ hpal_mem π)
      simp [μ, h1, h2]
    · have hpart1 : KP.biUnion (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          tbEvenSet D T (r := 3) col π = K)) = Finset.univ := by
        ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨_, htb_mem π, rfl⟩
      have hpart2 : KP.biUnion (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          paletteThresholdSet D T col π = K)) = Finset.univ := by
        ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨_, hpal_mem π, rfl⟩
      have hd1 : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tbEvenSet D T (r := 3) col π = K)) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hd2 : Set.PairwiseDisjoint (↑KP : Set (Finset V))
          (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => paletteThresholdSet D T col π = K)) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hc1 : ∑ K ∈ KP, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          tbEvenSet D T (r := 3) col π = K)).card = 720 := by
        rw [← Finset.card_biUnion hd1, hpart1, Finset.card_univ, card_perm_fin6]
      have hc2 : ∑ K ∈ KP, (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          paletteThresholdSet D T col π = K)).card = 720 := by
        rw [← Finset.card_biUnion hd2, hpart2, Finset.card_univ, card_perm_fin6]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hc1, hc2]
      norm_num
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  let Np := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π)).card
  let Nl := (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π)).card
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) = ((2 * Np + Nl : ℕ) : ℝ) / 2160 := by
    rw [← Finset.sum_filter]
    have hpart1 : (KP.filter (fun K => v ∈ K)).biUnion
        (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tbEvenSet D T (r := 3) col π = K)) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ tbEvenSet D T (r := 3) col π) := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨_, hvK⟩, rfl⟩ => hvK, fun hv => ⟨_, ⟨htb_mem π, hv⟩, rfl⟩⟩
    have hpart2 : (KP.filter (fun K => v ∈ K)).biUnion
        (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => paletteThresholdSet D T col π = K)) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => v ∈ paletteThresholdSet D T col π) := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, ⟨_, hvK⟩, rfl⟩ => hvK, fun hv => ⟨_, ⟨hpal_mem π, hv⟩, rfl⟩⟩
    have hd1 : Set.PairwiseDisjoint (↑(KP.filter (fun K => v ∈ K)) : Set (Finset V))
        (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => tbEvenSet D T (r := 3) col π = K)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hd2 : Set.PairwiseDisjoint (↑(KP.filter (fun K => v ∈ K)) : Set (Finset V))
        (fun K => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => paletteThresholdSet D T col π = K)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun π h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← Finset.card_biUnion hd1, hpart1, ← Finset.card_biUnion hd2, hpart2]
  rw [hsum_v]
  let Sv := paletteOf D T col v
  let s := Sv.card
  let Kpreds := (D.inNbrsOn T v).filter (fun u => (paletteOf D T col u \ Sv).Nonempty)
  obtain ⟨hNp1, hNp2, hNp3, hNp4⟩ := tbEvenSet_six_count_with_rescue D T hproper hvT
  have hcv_Sv : col v ∈ Sv := col_mem_paletteOf D T col v
  -- Helper A: whenever `col v` is 1st-earliest in `Sv`, `v ∈ paletteThresholdSet D T col π`!
  have hFirst_in_Nl : (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))).card ≤ Nl := by
    refine Finset.card_le_card fun π hπ => ?_
    rcases (Finset.mem_filter.mp hπ).2 with ⟨_, hmin⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_paletteThresholdSet.mpr ⟨hvT, ?_, ?_⟩⟩
    · by_cases hs2 : 2 ≤ s
      · obtain ⟨htv_mem, hmv_lt, _, _⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
        have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
          Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
        have hm_eq : ((paletteOf D T col v).image (rank6 π)).min' hne_v = rank6 π (col v) := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv)
          · rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hc, hrc⟩
            by_cases hcv : c = col v
            · rw [← hrc, hcv]
            · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
        omega
      · rw [(paletteThreshold_eq_six_iff D T col π v).mpr (by change s ≤ 1; omega)]
        exact le_of_lt (rank6_lt_six π (col v))
    · intro u huT huv hcu_cand htu_lt_tv
      have hcu_Sv : col u ∈ Sv := pred_col_mem_paletteOf D T col huT huv
      have hcu_ne : col u ≠ col v := hproper u huT v hvT huv
      have hs2 : 2 ≤ s := by
        have hsub : ({col u, col v} : Finset (Fin 6)) ⊆ Sv := by
          intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact hcu_Sv
          · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv
        exact (Finset.card_pair hcu_ne).symm ▸ Finset.card_le_card hsub
      obtain ⟨_, _, _, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
      have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
        Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
      have hm_le : ((paletteOf D T col v).image (rank6 π)).min' hne_v ≤ rank6 π (col v) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv)
      have hlt_vu := hmin (col u) hcu_Sv hcu_ne
      have hcu_ne_m : rank6 π (col u) ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by omega
      have htv_le_cu := hge_v (rank6 π (col u)) (Finset.mem_image_of_mem _ hcu_Sv) hcu_ne_m
      omega
  have hFirst_count : s * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))).card = 720 :=
    card_isFirstIn Sv hcv_Sv
  -- Helper B: exact candidate count (`720 * 2 / s` for `s ≥ 2`) minus union of predecessor losses.
  have hCand_count : ∀ (hs2 : 2 ≤ s),
      s * (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
        rank6 π (col v) ≤ paletteThreshold D T col π v)).card = 1440 := by
    intro hs2
    let Cand := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
      rank6 π (col v) ≤ paletteThreshold D T col π v)
    let F1 := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstIn π Sv (col v))
    let F2 (c : Fin 6) := Finset.univ.filter (fun π : Equiv.Perm (Fin 6) => IsFirstTwoIn π Sv c (col v))
    have hCand_eq : Cand = F1 ∪ (Sv.erase (col v)).biUnion F2 := by
      ext π
      simp only [Cand, F1, F2, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_univ, true_and]
      obtain ⟨htv_mem, hmv_lt, hlt_iff, hge_v⟩ := paletteThreshold_spec_of_card_ge_two D T col π v hs2
      constructor
      · intro hle
        by_cases hlt : rank6 π (col v) < paletteThreshold D T col π v
        · left
          have hm_eq := (hlt_iff _ (Finset.mem_image_of_mem _ hcv_Sv)).mp hlt
          refine ⟨hcv_Sv, fun x hx hxv => ?_⟩
          have hrx_ne : rank6 π x ≠ (Sv.image (rank6 π)).min' _ := fun h =>
            hxv (rank6_inj π (h.trans hm_eq.symm))
          have := hge_v _ (Finset.mem_image_of_mem _ hx) hrx_ne
          omega
        · right
          have htv_eq : rank6 π (col v) = paletteThreshold D T col π v := by omega
          have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
            Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
          rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hcSv, hcm⟩
          have hcv_ne : c ≠ col v := fun h => by rw [h] at hcm; omega
          refine ⟨c, ⟨hcv_ne, hcSv⟩, hcSv, hcv_Sv, hcv_ne, by omega, fun x hx hxc hxv => ?_⟩
          have hrx_ne : rank6 π x ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := fun h =>
            hxc (rank6_inj π (h.trans hcm.symm))
          have hge := hge_v _ (Finset.mem_image_of_mem _ hx) hrx_ne
          have hne : rank6 π x ≠ rank6 π (col v) := fun h => hxv (rank6_inj π h)
          omega
      · rintro (⟨_, hmin⟩ | ⟨c, ⟨hcv_ne, hcSv⟩, _, _, _, hlt_cv, hmin2⟩)
        · have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
            Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
          have hm_le : ((paletteOf D T col v).image (rank6 π)).min' hne_v ≤ rank6 π (col v) :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcv_Sv)
          have hmin_ge : rank6 π (col v) ≤ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by
            rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨c, hc, hrc⟩
            by_cases hcv : c = col v
            · rw [← hrc, hcv]
            · rw [← hrc]; exact le_of_lt (hmin c hc hcv)
          omega
        · have hne_v : ((paletteOf D T col v).image (rank6 π)).Nonempty :=
            Finset.Nonempty.image ⟨col v, hcv_Sv⟩ _
          have hcm : rank6 π c = ((paletteOf D T col v).image (rank6 π)).min' hne_v := by
            apply le_antisymm
            · rcases Finset.mem_image.mp (Finset.min'_mem ((paletteOf D T col v).image (rank6 π)) hne_v) with ⟨x, hx, hrx⟩
              by_cases hxc : x = c
              · rw [← hrx, hxc]
              · by_cases hxv : x = col v
                · rw [← hrx, hxv]; exact le_of_lt hlt_cv
                · rw [← hrx]; exact le_of_lt (lt_trans hlt_cv (hmin2 x hx hxc hxv))
            · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcSv)
          have hne_m : rank6 π (col v) ≠ ((paletteOf D T col v).image (rank6 π)).min' hne_v := by omega
          rcases Finset.mem_image.mp htv_mem with ⟨x, hxSv, hrx⟩
          have hxc : x ≠ c := fun h => by rw [h] at hrx; omega
          by_cases hxv : x = col v
          · rw [← hrx, hxv]
          · have hlt := hmin2 x hxSv hxc hxv
            have hle := hge_v _ (Finset.mem_image_of_mem _ hcv_Sv) hne_m
            omega
    have hF1_disj : Disjoint F1 ((Sv.erase (col v)).biUnion F2) :=
      Finset.disjoint_left.mpr fun π h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨c, hc, hπc⟩
        have hlt1 := (Finset.mem_filter.mp h1).2.2 c (Finset.mem_erase.mp hc).2 (Finset.mem_erase.mp hc).1
        have hlt2 := (Finset.mem_filter.mp hπc).2.2.2.2.1
        omega
    have hF2_disj : Set.PairwiseDisjoint (↑(Sv.erase (col v)) : Set (Fin 6)) F2 := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
      rcases (Finset.mem_filter.mp h1).2 with ⟨hc₁, _, hne1, hlt1, hmin1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hc₂, _, hne2, hlt2, hmin2⟩
      have h1' := hmin1 c₂ hc₂ hne.symm hne2
      have h2' := hmin2 c₁ hc₁ hne hne1
      omega
    have hsum_F2 : s * (s - 1) * ((Sv.erase (col v)).biUnion F2).card = (s - 1) * 720 := by
      rw [Finset.card_biUnion hF2_disj, Finset.mul_sum]
      have heq : ∀ c ∈ Sv.erase (col v), s * (s - 1) * (F2 c).card = 720 := fun c hc =>
        card_isFirstTwoIn Sv (Finset.mem_erase.mp hc).2 hcv_Sv (Finset.mem_erase.mp hc).1
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem hcv_Sv, smul_eq_mul]
    have hF2_eq : s * ((Sv.erase (col v)).biUnion F2).card = 720 := by
      have hs1 : 0 < s - 1 := by omega
      have hmul : (s - 1) * (s * ((Sv.erase (col v)).biUnion F2).card) = (s - 1) * 720 := by
        linarith
      exact Nat.eq_of_mul_eq_mul_left hs1 hmul
    change s * Cand.card = 1440
    rw [hCand_eq, Finset.card_union_of_disjoint hF1_disj, mul_add, hFirst_count, hF2_eq]
  have hNl_sub_union : ∀ (Cand : Finset (Equiv.Perm (Fin 6))),
      Cand = Finset.univ.filter (fun π => rank6 π (col v) ≤ paletteThreshold D T col π v) →
      Cand.card ≤ Nl + ∑ u ∈ D.inNbrsOn T v,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)).card := by
    intro Cand hCand
    have hsub : Cand ⊆ Finset.univ.filter (fun π => v ∈ paletteThresholdSet D T col π) ∪
        (D.inNbrsOn T v).biUnion (fun u => Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)) := by
      intro π hπ
      rw [hCand] at hπ
      have hcv := (Finset.mem_filter.mp hπ).2
      by_cases hwin : ∀ u ∈ T, D.adj u v →
          rank6 π (col u) ≤ paletteThreshold D T col π u →
          ¬ paletteThreshold D T col π u < paletteThreshold D T col π v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          mem_paletteThresholdSet.mpr ⟨hvT, hcv, hwin⟩⟩)
      · push Not at hwin
        rcases hwin with ⟨u, huT, huv, hcu, hlt⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, D.mem_inNbrsOn.mpr ⟨huT, huv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv, hcu, hlt⟩⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  -- Split on `d = D.inDegOn T v ∈ {0, 1, 2, 3}`.
  have hdv : D.inDegOn T v ≤ 3 := hΔ v hvT
  have hs_le : s ≤ D.inDegOn T v + 1 := paletteOf_card_le D T col v
  have hs_ge1 : 1 ≤ s := Finset.card_pos.mpr ⟨col v, hcv_Sv⟩
  have hs_ge2_of_pos : 1 ≤ D.inDegOn T v → 2 ≤ s := fun hpos => by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    rcases D.mem_inNbrsOn.mp hu with ⟨huT, huv⟩
    have hsub : ({col u, col v} : Finset (Fin 6)) ⊆ Sv := by
      intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact pred_col_mem_paletteOf D T col huT huv
      · rw [Finset.mem_singleton.mp hc']; exact hcv_Sv
    exact (Finset.card_pair (hproper u huT v hvT huv)).symm ▸ Finset.card_le_card hsub
  -- Helper: bound on `|Su \ Sv|` for any `u ∈ D.inNbrsOn T v`.
  have hh_le3 : ∀ u ∈ D.inNbrsOn T v, (paletteOf D T col u \ Sv).card ≤ 3 := fun u hu => by
    have huT : u ∈ T := (D.mem_inNbrsOn.mp hu).1
    have huv : D.adj u v := (D.mem_inNbrsOn.mp hu).2
    have hcu_inter : col u ∈ paletteOf D T col u ∩ Sv :=
      Finset.mem_inter.mpr ⟨col_mem_paletteOf D T col u, pred_col_mem_paletteOf D T col huT huv⟩
    have h1 : 1 ≤ (paletteOf D T col u ∩ Sv).card := Finset.card_pos.mpr ⟨col u, hcu_inter⟩
    have h2 : (paletteOf D T col u).card ≤ 4 := (paletteOf_card_le D T col u).trans (Nat.add_le_add_right (hΔ u huT) 1)
    have h3 := Finset.card_sdiff_add_card_inter (paletteOf D T col u) Sv
    omega
  have hh_le2_of_s4 : s = 4 → ∀ u ∈ D.inNbrsOn T v, (paletteOf D T col u \ Sv).card ≤ 2 := fun hs4 u _ => by
    have hsub : paletteOf D T col u \ Sv ⊆ Finset.univ \ Sv := Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases (show D.inDegOn T v = 0 ∨ D.inDegOn T v = 1 ∨ D.inDegOn T v = 2 ∨ D.inDegOn T v = 3 by omega)
    with hd0 | hd1 | hd2 | hd3
  · -- `d = 0`, `s = 1`, target `2160`.
    have hs1 : s = 1 := by omega
    have hNp_720 : 720 ≤ Np := hNp1 hs1
    have hNl_720 : 720 ≤ Nl := by rw [hs1] at hFirst_count; omega
    dsimp only; rw [hd0]; simp only [kappaLocalPaletteDeg]
    have hnum : (2160 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast (by omega : 2160 ≤ 2 * Np + Nl)
    linarith
  · -- `d = 1`, `s = 2`, target `1344` (`28 / 45`).
    have hs2 : s = 2 := by have := hs_ge2_of_pos (by omega); omega
    have hNp_432 : 432 ≤ Np := hNp2 hs2
    have hCand := hCand_count (by omega)
    rw [hs2] at hCand
    have hbound := hNl_sub_union _ rfl
    have hloss_sum : ∑ u ∈ D.inNbrsOn T v,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
          rank6 π (col v) ≤ paletteThreshold D T col π v ∧
          rank6 π (col u) ≤ paletteThreshold D T col π u ∧
          paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ 240 := by
      calc ∑ u ∈ D.inNbrsOn T v, _
          ≤ ∑ _u ∈ D.inNbrsOn T v, 240 := Finset.sum_le_sum fun u hu =>
            (paletteThreshold_loss_bound D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2).2.1 hs2 (hh_le3 u hu)
        _ = (D.inDegOn T v) * 240 := by simp [HoleRotation.Digraph.inDegOn]
        _ = 240 := by rw [hd1]
    dsimp only; rw [hd1]; simp only [kappaLocalPaletteDeg]
    have hnum : (1344 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast (by omega : 1344 ≤ 2 * Np + Nl)
    linarith
  · -- `d = 2`, `s ∈ {2, 3}`, target `960` (`4 / 9`).
    have hs23 : s = 2 ∨ s = 3 := by have := hs_ge2_of_pos (by omega); omega
    dsimp only; rw [hd2]; simp only [kappaLocalPaletteDeg]
    rcases hs23 with hs2 | hs3
    · have hNp_432 : 432 ≤ Np := hNp2 hs2
      rw [hs2] at hFirst_count
      have hnum : (960 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast (by omega : 960 ≤ 2 * Np + Nl)
      linarith
    · have hNp_312 : 312 ≤ Np := hNp3 hs3
      have hCand := hCand_count (by omega)
      rw [hs3] at hCand
      have hbound := hNl_sub_union _ rfl
      have hloss_sum : ∑ u ∈ D.inNbrsOn T v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ 144 := by
        calc ∑ u ∈ D.inNbrsOn T v, _
            ≤ ∑ _u ∈ D.inNbrsOn T v, 72 := Finset.sum_le_sum fun u hu =>
              (paletteThreshold_loss_bound D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2).2.2.1 hs3 (hh_le3 u hu)
          _ = (D.inDegOn T v) * 72 := by simp [HoleRotation.Digraph.inDegOn]
          _ = 144 := by rw [hd2]
      have hnum : (960 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast (by omega : 960 ≤ 2 * Np + Nl)
      linarith
  · -- `d = 3`, `s ∈ {2, 3, 4}`, target `840` (`7 / 18`).
    have hs234 : s = 2 ∨ s = 3 ∨ s = 4 := by have := hs_ge2_of_pos (by omega); omega
    dsimp only; rw [hd3]; simp only [kappaLocalPaletteDeg]
    rcases hs234 with hs2 | hs3 | hs4
    · have hNp_432 : 432 ≤ Np := hNp2 hs2
      rw [hs2] at hFirst_count
      have hnum : (840 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast (by omega : 840 ≤ 2 * Np + Nl)
      linarith
    · have hNp_312 : 312 ≤ Np := hNp3 hs3
      rw [hs3] at hFirst_count
      have hnum : (840 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast (by omega : 840 ≤ 2 * Np + Nl)
      linarith
    · have hNp_resc : 264 + 8 * Kpreds.card.choose 2 ≤ Np := hNp4 hs4 hd3
      have hCand := hCand_count (by omega)
      rw [hs4] at hCand
      have hbound := hNl_sub_union _ rfl
      have hloss_sum : ∑ u ∈ D.inNbrsOn T v,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin 6) =>
            rank6 π (col v) ≤ paletteThreshold D T col π v ∧
            rank6 π (col u) ≤ paletteThreshold D T col π u ∧
            paletteThreshold D T col π u < paletteThreshold D T col π v)).card ≤ 32 * Kpreds.card := by
        calc ∑ u ∈ D.inNbrsOn T v, _
            ≤ ∑ u ∈ D.inNbrsOn T v, (if u ∈ Kpreds then 32 else 0) := Finset.sum_le_sum fun u hu => by
              have hlb := paletteThreshold_loss_bound D T hproper (D.mem_inNbrsOn.mp hu).1 hvT (D.mem_inNbrsOn.mp hu).2
              by_cases huK : u ∈ Kpreds
              · simp only [huK, ↓reduceIte]; exact hlb.2.2.2 hs4 (hh_le2_of_s4 hs4 u hu)
              · simp only [huK, ↓reduceIte]
                have h0 : (paletteOf D T col u \ Sv).card = 0 := by
                  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
                  intro hne; exact huK (Finset.mem_filter.mpr ⟨hu, hne⟩)
                exact le_of_eq (hlb.1 h0)
          _ = 32 * Kpreds.card := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            have hfilt : (D.inNbrsOn T v).filter (fun u => u ∈ Kpreds) = Kpreds := by
              ext u; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun h => (Finset.mem_filter.mp h).1
            rw [hfilt]
      have hk_le3 : Kpreds.card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by change D.inDegOn T v ≤ 3; omega)
      have h840 : 840 ≤ 2 * Np + Nl := by
        rcases (show Kpreds.card = 0 ∨ Kpreds.card = 1 ∨ Kpreds.card = 2 ∨ Kpreds.card = 3 by omega)
          with hk | hk | hk | hk
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
        · rw [hk] at hNp_resc hloss_sum; simp only [Nat.choose] at hNp_resc; omega
      have hnum : (840 : ℝ) ≤ ((2 * Np + Nl : ℕ) : ℝ) := by exact_mod_cast h840
      linarith

/-- **Theorem 3 (Subset Form — Degree-Sensitive `Δ⁻(D[T]) ≤ 3` KP Cover `(1, 28/45, 4/9, 7/18)`):**
Every finite induced subdigraph `D[T]` (arbitrary digons, sinks allowed) with `Δ⁻(D[T]) ≤ 3`
has a single KP probability law simultaneously covering every vertex `v ∈ T` with probability
at least `kappaLocalPaletteDeg (D.inDegOn T v)` (`1, 28/45, 4/9, 7/18` for `d = 0, 1, 2, 3`). -/
theorem inDegOn_le_three_kp_cover_seven_eighteenths (D : HoleRotation.Digraph V)
    (T : Finset V) (hΔ : ∀ v ∈ T, D.inDegOn T v ≤ 3) :
    HasKPCoverProbFn D T (fun v => kappaLocalPaletteDeg (D.inDegOn T v)) := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    by_cases hTne : T.Nonempty
    · by_cases hstrong : ∀ u ∈ T, ∀ v ∈ T, Relation.ReflTransGen (D.stepIn T) u v
      · by_cases hcore : ∃ W : Finset V, W ⊆ T ∧ W.Nonempty ∧ ∀ w ∈ W, 6 ≤ D.totDegOn W w
        · rcases hcore with ⟨W, hWT, hWne, hW6⟩
          have hW_in_le : ∀ w ∈ W, D.inDegOn W w ≤ 3 := fun w hw =>
            (D.inDegOn_mono hWT w).trans (hΔ w (hWT hw))
          have hW_tot_le : ∀ w ∈ W, D.totDegOn W w ≤ D.outDegOn W w + D.inDegOn W w := fun w _ => by
            unfold HoleRotation.Digraph.totDegOn HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn
            rw [D.undirNbrsOn_eq_union W w]
            exact Finset.card_union_le _ _
          have hsum_eq : ∑ w ∈ W, D.totDegOn W w = 6 * W.card ∧
              ∑ w ∈ W, D.inDegOn W w = 3 * W.card := by
            have h1 : 6 * W.card ≤ ∑ w ∈ W, D.totDegOn W w := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW6
            have h2 : ∑ w ∈ W, D.totDegOn W w ≤ ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) :=
              Finset.sum_le_sum hW_tot_le
            have h3 : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 2 * ∑ w ∈ W, D.inDegOn W w := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W]; ring
            have h4 : ∑ w ∈ W, D.inDegOn W w ≤ 3 * W.card := by
              rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hW_in_le
            omega
          have hW_in3 : ∀ w ∈ W, D.inDegOn W w = 3 := fun w hw => by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u hu => hW_in_le u hu) ⟨w, hw, by have := hW_in_le w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_tot6 : ∀ w ∈ W, D.totDegOn W w = 6 := fun w hw => by
            by_contra hne
            have hlt := Finset.sum_lt_sum (fun u hu => hW6 u hu) ⟨w, hw, by have := hW6 w hw; omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hW_no_in_ext : ∀ u ∈ T, ∀ w ∈ W, D.adj u w → u ∈ W := by
            intro u huT w hwW huw
            have hsub : D.inNbrsOn W w ⊆ D.inNbrsOn T w := Finset.filter_subset_filter _ hWT
            have hcard : (D.inNbrsOn T w).card ≤ (D.inNbrsOn W w).card := by
              change D.inDegOn T w ≤ D.inDegOn W w; rw [hW_in3 w hwW]; exact hΔ w (hWT hwW)
            exact (D.mem_inNbrsOn.mp ((Finset.eq_of_subset_of_card_le hsub hcard).symm ▸
              D.mem_inNbrsOn.mpr ⟨huT, huw⟩)).1
          have hWT_eq : W = T := by
            refine Finset.Subset.antisymm hWT fun u huT => ?_
            obtain ⟨w₀, hw₀⟩ := hWne
            have hreach := hstrong u huT w₀ (hWT hw₀)
            induction hreach using Relation.ReflTransGen.head_induction_on with
            | refl => exact hw₀
            | @head a b hab _ ih => exact hW_no_in_ext a hab.1 b (ih hab.2.1) hab.2.2
          subst hWT_eq
          have hT_out_in : ∀ w ∈ W, D.outDegOn W w + D.inDegOn W w = 6 := by
            have hsum_oi : ∑ w ∈ W, (D.outDegOn W w + D.inDegOn W w) = 6 * W.card := by
              rw [Finset.sum_add_distrib, D.sum_outDegOn_eq_sum_inDegOn W, hsum_eq.2]; ring
            intro w hw
            have hge : 6 ≤ D.outDegOn W w + D.inDegOn W w := by
              have := hW_tot_le w hw; have := hW_tot6 w hw; omega
            by_contra hne
            have hlt : ∑ _u ∈ W, 6 < ∑ u ∈ W, (D.outDegOn W u + D.inDegOn W u) :=
              Finset.sum_lt_sum (fun u hu => by have := hW_tot_le u hu; have := hW_tot6 u hu; omega)
                ⟨w, hw, by omega⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hlt; omega
          have hT_reg : ∀ w ∈ W, D.inDegOn W w = 3 ∧ D.outDegOn W w = 3 ∧ D.totDegOn W w = 6 :=
            fun w hw => by
              have := hW_in3 w hw; have := hT_out_in w hw; have := hW_tot6 w hw
              exact ⟨by omega, by omega, by omega⟩
          have hT_ori : ∀ u ∈ W, ∀ v ∈ W, D.adj u v → ¬ D.adj v u := by
            intro u hu v hv huv hvu
            have hcard_u : (D.outNbrsOn W u ∪ D.inNbrsOn W u).card = 6 := by
              rw [← D.undirNbrsOn_eq_union W u]; exact hW_tot6 u hu
            have hcard_inter : 1 ≤ (D.outNbrsOn W u ∩ D.inNbrsOn W u).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
                ⟨D.mem_outNbrsOn.mpr ⟨hv, huv⟩, D.mem_inNbrsOn.mpr ⟨hv, hvu⟩⟩⟩
            have hiu := Finset.card_union_add_card_inter (D.outNbrsOn W u) (D.inNbrsOn W u)
            have := hT_out_in u hu
            unfold HoleRotation.Digraph.outDegOn HoleRotation.Digraph.inDegOn at this
            omega
          have hW_ge : 7 ≤ W.card := by
            obtain ⟨w₀, hw₀⟩ := hWne
            have hsub : D.undirNbrsOn W w₀ ⊆ W.erase w₀ := fun u hu =>
              Finset.mem_erase.mpr ⟨by rintro rfl; rcases (D.mem_undirNbrsOn.mp hu).2 with h | h <;> exact D.loopless u h,
                (D.mem_undirNbrsOn.mp hu).1⟩
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hw₀] at hle
            have h6 := hW_tot6 w₀ hw₀; unfold HoleRotation.Digraph.totDegOn at h6; omega
          by_cases hcard_eq : W.card = 7
          · have ht := regular_odd_tournament_kp_cover D (r := 3) (by omega) W hcard_eq hT_ori hT_reg
            exact hasKPCoverProbFn_mono ht fun w hw => by
              rw [hW_in3 w hw]; unfold kappaLocalPaletteDeg; norm_num
          · have hconn_u : ∀ u ∈ W, ∀ v ∈ W, D.undirReach W u v := fun u hu v hv =>
              Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, h.2.1, Or.inl h.2.2⟩) u v (hstrong u hu v hv)
            obtain ⟨col, hcol⟩ := IndegreeFive.brooks_regular_coloring D (Δ := 6) (by omega)
              W hconn_u hW_tot6 (by omega)
            exact hasKPCoverProbFn_localPalette_of_six_coloring D W hΔ hcol
        · push Not at hcore
          obtain ⟨col, hcol⟩ := exists_proper_coloring_of_degen D (k := 6) (by omega) T hcore
          exact hasKPCoverProbFn_localPalette_of_six_coloring D T hΔ hcol
      · push Not at hstrong
        rcases hstrong with ⟨u₀, hu₀T, v₀, hv₀T, hno_uv⟩
        let C : Finset V := T.filter (fun w => Relation.ReflTransGen (D.stepIn T) u₀ w)
        have hCT : C ⊆ T := Finset.filter_subset _ T
        have hu₀C : u₀ ∈ C := Finset.mem_filter.mpr ⟨hu₀T, Relation.ReflTransGen.refl⟩
        have hv₀NotC : v₀ ∉ C := fun h => hno_uv (Finset.mem_filter.mp h).2
        have hC_lt : C.card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCT, fun h => hv₀NotC (h.symm ▸ hv₀T)⟩)
        have hR_lt : (T \ C).card < n := by
          rw [Finset.card_sdiff_of_subset hCT, hn]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨u₀, hu₀C⟩
          have hle : C.card ≤ T.card := Finset.card_le_card hCT
          omega
        have hno_CR : ∀ u ∈ C, ∀ v ∈ T \ C, ¬ D.adj u v := fun u hu v hv huv =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,
            Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 ⟨hCT hu, (Finset.mem_sdiff.mp hv).1, huv⟩⟩)
        have hC_prob := ih C.card hC_lt C (fun v hv => (D.inDegOn_mono hCT v).trans (hΔ v (hCT hv))) rfl
        have hR_prob := ih (T \ C).card hR_lt (T \ C)
          (fun v hv => (D.inDegOn_mono Finset.sdiff_subset v).trans (hΔ v (Finset.sdiff_subset hv))) rfl
        exact hasKPCoverProbFn_of_outClosed D hCT hno_CR hC_prob hR_prob
          (fun v _ => kappaLocalPaletteDeg_anti (D.inDegOn_mono hCT v))
          (fun v _ => kappaLocalPaletteDeg_anti (D.inDegOn_mono Finset.sdiff_subset v))
    · rw [Finset.not_nonempty_iff_eq_empty] at hTne; subst hTne
      let μ0 : Finset V → ℝ := fun K => if K = ∅ then 1 else 0
      have hEq : (∅ : Finset V).powerset.filter D.IsKernelPerfect = {∅} := by
        ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton]
        refine ⟨fun h => h.1, fun h => ⟨h, fun U hU => ?_⟩⟩
        rw [h] at hU; rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h' => False.elim (Finset.notMem_empty _ h'), Finset.empty_subset _⟩
      refine ⟨μ0, ⟨fun K _ => by dsimp only [μ0]; split_ifs <;> norm_num,
        fun K hK => by
          have hne : K ≠ ∅ := fun h => hK (by rw [hEq, h]; exact Finset.mem_singleton_self _)
          simp [μ0, hne],
        by rw [hEq]; simp [μ0]⟩, fun _ h => False.elim (Finset.notMem_empty _ h)⟩

/-- **Theorem 3 (HEADLINE — Global `Δ⁻(H) ≤ 3` Simultaneous KP Cover `(7/18, 4/9, 28/45, 1)`):**
Every finite loopless digraph `H` (arbitrary digons, sinks allowed!) with `Δ⁻(H) ≤ 3` has a
single probability law on its hereditarily kernel-perfect subsets simultaneously covering every
vertex of in-degree `3, 2, 1, 0` with probabilities at least `7/18, 4/9, 28/45, 1` respectively
(and in particular uniformly at least `7/18 > 11/30`). -/
theorem deltaIn_le_three_kp_cover_seven_eighteenths (H : HoleRotation.Digraph V)
    (hΔ : ∀ v : V, H.inDeg v ≤ 3) :
    HasKPCoverProbFn H Finset.univ (fun v =>
      match H.inDeg v with
      | 0 => 1
      | 1 => 28 / 45
      | 2 => 4 / 9
      | _ => 7 / 18) ∧
    HasKPCoverProb H Finset.univ (7 / 18 : ℝ) := by
  have h := inDegOn_le_three_kp_cover_seven_eighteenths H Finset.univ (fun v _ => hΔ v)
  refine ⟨h, hasKPCoverProbFn_mono h fun v _ => ?_⟩
  have := hΔ v
  have hle : kappaLocalPaletteDeg 3 ≤ kappaLocalPaletteDeg (H.inDegOn Finset.univ v) :=
    kappaLocalPaletteDeg_anti this
  exact hle

/-- **Theorem 3 Corollary (`Δ⁻(D) ≤ 4 ⇒ v_QK(D) ≤ 11/18 < 19/30`, Distribution + `DPCG.vQK` + Weighted QK):**
Every finite sink-free loopless digraph `D` (arbitrary digons, unbounded out-degrees!) with
`Δ⁻(D) ≤ 4` satisfies:
1. `HasQKLoadLe D (11 / 18)` (and `(11 / 18 : ℝ) < 19 / 30`),
2. `∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∃ Q, D.IsQuasiKernel 2 Q ∧ 18 * ∑ v ∈ Q, w v ≤ 11 * ∑ v, w v`,
3. `∀ [DecidableEq V] [Nonempty V] [DecidableRel (hrToDPCG D).adj]
    [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)],
    DPCG.vQK (hrToDPCG D) 2 ≤ 11 / 18`. -/
theorem deltaIn_le_four_vQK_le_eleven_eighteenths (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 4) :
    HasQKLoadLe D (11 / 18 : ℝ) ∧
    ((11 / 18 : ℝ) < 19 / 30) ∧
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧
        18 * ∑ v ∈ Q, w v ≤ 11 * ∑ v : V, w v) ∧
    (∀ [DecidableEq V] [Nonempty V] [DecidableRel (hrToDPCG D).adj]
      [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)],
      DPCG.vQK (hrToDPCG D) 2 ≤ 11 / 18) := by
  have hload : HasQKLoadLe D (11 / 18 : ℝ) := by
    have h1 : (11 / 18 : ℝ) = 1 - (7 / 18 : ℝ) := by norm_num
    rw [h1]
    refine kp_cover_exit_vQK_dist D hsf (by norm_num : (7 / 18 : ℝ) ≤ 1 / 2) (fun S hS ex hex => ?_)
    let T : Finset V := S.image ex
    have hdisj_ST : Disjoint S T := Finset.disjoint_left.mpr fun s hs hT => by
      rcases Finset.mem_image.mp hT with ⟨s', hs', heq⟩
      exact hS s' hs' s hs (heq ▸ hex s')
    have hT_in3 : ∀ y ∈ T, D.inDegOn T y ≤ 3 := by
      intro y hyT
      rcases Finset.mem_image.mp hyT with ⟨s, hsS, rfl⟩
      have hsub : insert s (D.inNbrsOn T (ex s)) ⊆ D.inNbrs (ex s) := fun u hu => by
        rcases Finset.mem_insert.mp hu with rfl | huT
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hex u⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp huT).2⟩
      have hs_not : s ∉ D.inNbrsOn T (ex s) := fun h =>
        Finset.disjoint_left.mp hdisj_ST hsS (D.mem_inNbrsOn.mp h).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hs_not] at hcard
      have hΔy := hΔ (ex s)
      unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn at hΔy
      unfold HoleRotation.Digraph.inNbrs at hcard
      unfold HoleRotation.Digraph.inDegOn; omega
    exact hasKPCoverProbFn_mono (inDegOn_le_three_kp_cover_seven_eighteenths D T hT_in3)
      (fun y hy => kappaLocalPaletteDeg_anti (hT_in3 y hy))
  refine ⟨hload, by norm_num, ?_, ?_⟩
  · intro w hw
    rcases hload with ⟨μ, hprob, hmarg⟩
    obtain ⟨Q, hQ, hQw⟩ := BoundedTreewidth.weighted_qk_of_membership_dist D hprob hmarg w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (hrToDPCG D) hload

end PairedBlockRescue

/-! ### Exact `γ_KP(H7tb) = 3/5` Certificate (Astra #129 §8) -/

/-- Boolean adjacency of the 7-vertex `Δ⁻ ≤ 3` benchmark digraph `H7tb` (outgoing lists
`0→{4,5}, 1→{0,2,5}, 2→{0,5}, 3→{0,1,2,6}, 4→{1,2,3,6}, 5→{3,4,6}, 6→{1}`). -/
def h7tbAdjBool (u v : Fin 7) : Bool :=
  match u.val, v.val with
  | 0, 4 | 0, 5 => true
  | 1, 0 | 1, 2 | 1, 5 => true
  | 2, 0 | 2, 5 => true
  | 3, 0 | 3, 1 | 3, 2 | 3, 6 => true
  | 4, 1 | 4, 2 | 4, 3 | 4, 6 => true
  | 5, 3 | 5, 4 | 5, 6 => true
  | 6, 1 => true
  | _, _ => false

/-- The 7-vertex digraph `H7tb : HoleRotation.Digraph (Fin 7)`. -/
def H7tb : HoleRotation.Digraph (Fin 7) where
  adj u v := h7tbAdjBool u v = true
  loopless v := by fin_cases v <;> decide

/-- Helper: a subset `S ⊆ Fin 7` having a strict rank function `r : Fin 7 → ℕ` with
`u → v ⇒ r u < r v` on `S` is acyclic, hence kernel-perfect. -/
private lemma isKernelPerfect_of_topoRank {D : HoleRotation.Digraph (Fin 7)} {S : Finset (Fin 7)}
    (r : Fin 7 → ℕ) (hord : ∀ u ∈ S, ∀ v ∈ S, D.adj u v → r u < r v) :
    D.IsKernelPerfect S := by
  apply D.Richardson_asym_dag_kp S
  intro v hv
  have hlt : ∀ {a b : Fin 7}, Relation.TransGen (D.asym.stepIn S) a b → r a < r b := by
    intro a b hab
    induction hab with
    | single h => exact hord _ h.1 _ h.2.1 h.2.2.1
    | tail _ h ih => exact lt_trans ih (hord _ h.1 _ h.2.1 h.2.2.1)
  exact lt_irrefl (r v) (hlt hv)

/-- Helper: an induced directed 3-cycle `a → b → c → a` (no reverse arcs) has no kernel. -/
private lemma not_isKernelPerfect_of_induced_c3 {D : HoleRotation.Digraph (Fin 7)} {K : Finset (Fin 7)}
    {a b c : Fin 7} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a)
    (hba : ¬ D.adj b a) (hcb : ¬ D.adj c b) (hac : ¬ D.adj a c) :
    ¬ D.IsKernelPerfect K := by
  intro hKP
  let C : Finset (Fin 7) := {a, b, c}
  have hCK : C ⊆ K := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hb
      · rw [Finset.mem_singleton.mp hx'']; exact hc
  obtain ⟨J, hJC, hJind, hJabs⟩ := hKP C hCK
  have hmem : ∀ x ∈ C, x ∈ J ∨ ∃ y ∈ J, D.adj x y := fun x hx => (D.mem_closedInOn.mp (hJabs hx)).2
  have hane : a ≠ b := fun h => D.loopless a (h ▸ hab)
  have hbne : b ≠ c := fun h => D.loopless b (h ▸ hbc)
  have hcne : c ≠ a := fun h => D.loopless c (h ▸ hca)
  have hJ_cases : ∀ x ∈ J, x = a ∨ x = b ∨ x = c := fun x hx => by
    have := hJC hx; simp only [C, Finset.mem_insert, Finset.mem_singleton] at this; exact this
  rcases hmem a (by simp [C]) with haJ | ⟨y, hyJ, hay⟩
  · have hc_not : c ∉ J := fun hcJ => hJind c hcJ a haJ hca
    have hb_not : b ∉ J := fun hbJ => hJind a haJ b hbJ hab
    rcases hmem b (by simp [C]) with hbJ | ⟨y, hyJ, hby⟩
    · exact hb_not hbJ
    · rcases hJ_cases y hyJ with hy | hy | hy
      · rw [hy] at hby; exact hba hby
      · rw [hy] at hby; exact D.loopless b hby
      · rw [hy] at hyJ; exact hc_not hyJ
  · rcases hJ_cases y hyJ with hy | hy | hy
    · rw [hy] at hay; exact D.loopless a hay
    · rw [hy] at hyJ
      have ha_not : a ∉ J := fun haJ => hJind a haJ b hyJ hab
      have hc_not : c ∉ J := fun hcJ => hJind b hyJ c hcJ hbc
      rcases hmem c (by simp [C]) with hcJ | ⟨z, hzJ, hcz⟩
      · exact hc_not hcJ
      · rcases hJ_cases z hzJ with hz | hz | hz
        · rw [hz] at hzJ; exact ha_not hzJ
        · rw [hz] at hcz; exact hcb hcz
        · rw [hz] at hcz; exact D.loopless c hcz
    · rw [hy] at hay; exact hac hay

private lemma h7tb_topo_ok (L : List (Fin 7)) (r : Fin 7 → ℕ)
    (h : (L.all fun u => L.all fun v => !h7tbAdjBool u v || decide (r u < r v)) = true) :
    ∀ u ∈ L.toFinset, ∀ v ∈ L.toFinset, H7tb.adj u v → r u < r v := by
  intro u hu v hv huv
  rw [List.mem_toFinset] at hu hv
  have h1 := List.all_eq_true.mp h u hu
  have h2 := List.all_eq_true.mp h1 v hv
  change h7tbAdjBool u v = true at huv
  simpa [huv] using h2

/-- **Exact `γ_KP(H7tb) = 3 / 5` Certificate (Astra #129 §8):**
1. `H7tb` has maximum in-degree `≤ 3`.
2. **Primal:** explicit uniform law over 5 acyclic subsets `{1,2,0,5}`, `{4,3,6,1,2}`,
   `{3,6,1,2,0}`, `{0,5,4,6}`, `{5,4,3,6}` certifying `HasKPCoverProb H7tb Finset.univ (3 / 5)`.
3. **Dual:** every KP subset of `H7tb` contains at most `3` vertices of `{0, 1, 3, 4, 5}`,
   certifying `∀ θ, HasKPCoverProb H7tb Finset.univ θ → θ ≤ 3 / 5`. -/
theorem H7tb_gammaKP_eq_three_fifths :
    (∀ v : Fin 7, H7tb.inDeg v ≤ 3) ∧
    HasKPCoverProb H7tb Finset.univ (3 / 5 : ℝ) ∧
    (∀ K : Finset (Fin 7), H7tb.IsKernelPerfect K →
      (K ∩ ({0, 1, 3, 4, 5} : Finset (Fin 7))).card ≤ 3) ∧
    (∀ θ : ℝ, HasKPCoverProb H7tb Finset.univ θ → θ ≤ 3 / 5) := by
  have hΔ : ∀ v : Fin 7, H7tb.inDeg v ≤ 3 := by
    intro v
    have hcard : H7tb.inDeg v = (Finset.univ.filter (fun u : Fin 7 => h7tbAdjBool u v = true)).card := by
      unfold HoleRotation.Digraph.inDeg HoleRotation.Digraph.inDegOn
      congr 1; ext u; simp [HoleRotation.Digraph.mem_inNbrsOn, H7tb]
    rw [hcard]; fin_cases v <;> decide
  let K0 : Finset (Fin 7) := [1, 2, 0, 5].toFinset
  let K1 : Finset (Fin 7) := [4, 3, 6, 1, 2].toFinset
  let K2 : Finset (Fin 7) := [3, 6, 1, 2, 0].toFinset
  let K3 : Finset (Fin 7) := [0, 5, 4, 6].toFinset
  let K4 : Finset (Fin 7) := [5, 4, 3, 6].toFinset
  have hK0_kp : H7tb.IsKernelPerfect K0 :=
    isKernelPerfect_of_topoRank (fun x : Fin 7 => match x.val with | 1 => 0 | 2 => 1 | 0 => 2 | 5 => 3 | _ => 9)
      (h7tb_topo_ok [1, 2, 0, 5] _ rfl)
  have hK1_kp : H7tb.IsKernelPerfect K1 :=
    isKernelPerfect_of_topoRank (fun x : Fin 7 => match x.val with | 4 => 0 | 3 => 1 | 6 => 2 | 1 => 3 | 2 => 4 | _ => 9)
      (h7tb_topo_ok [4, 3, 6, 1, 2] _ rfl)
  have hK2_kp : H7tb.IsKernelPerfect K2 :=
    isKernelPerfect_of_topoRank (fun x : Fin 7 => match x.val with | 3 => 0 | 6 => 1 | 1 => 2 | 2 => 3 | 0 => 4 | _ => 9)
      (h7tb_topo_ok [3, 6, 1, 2, 0] _ rfl)
  have hK3_kp : H7tb.IsKernelPerfect K3 :=
    isKernelPerfect_of_topoRank (fun x : Fin 7 => match x.val with | 0 => 0 | 5 => 1 | 4 => 2 | 6 => 3 | _ => 9)
      (h7tb_topo_ok [0, 5, 4, 6] _ rfl)
  have hK4_kp : H7tb.IsKernelPerfect K4 :=
    isKernelPerfect_of_topoRank (fun x : Fin 7 => match x.val with | 5 => 0 | 4 => 1 | 3 => 2 | 6 => 3 | _ => 9)
      (h7tb_topo_ok [5, 4, 3, 6] _ rfl)
  let fam : Fin 5 → Finset (Fin 7) := ![K0, K1, K2, K3, K4]
  have hfam_kp : ∀ i : Fin 5, H7tb.IsKernelPerfect (fam i) := by
    intro i; fin_cases i <;> assumption
  have hfam_inj : Function.Injective fam := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      exfalso
      have h0 := Finset.ext_iff.mp hij 0
      have h1 := Finset.ext_iff.mp hij 1
      have h3 := Finset.ext_iff.mp hij 3
      have h4 := Finset.ext_iff.mp hij 4
      simp [fam, K0, K1, K2, K3, K4] at h0 h1 h3 h4)
  let Sfam : Finset (Finset (Fin 7)) := Finset.univ.image fam
  let KP : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).powerset.filter H7tb.IsKernelPerfect
  have hSfam_sub : Sfam ⊆ KP := fun K hK => by
    rcases Finset.mem_image.mp hK with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hfam_kp i⟩
  let μ : Finset (Fin 7) → ℝ := fun K => if K ∈ Sfam then 1 / 5 else 0
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; split_ifs <;> norm_num,
      fun K hK => by
        have hnot : K ∉ Sfam := fun h => hK (hSfam_sub h)
        simp [μ, hnot], ?_⟩
    rw [← Finset.sum_subset hSfam_sub (fun K _ hnot => by simp [μ, hnot])]
    have hc : ∀ K ∈ Sfam, μ K = 1 / 5 := fun K hK => by simp [μ, hK]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_image_of_injective _ hfam_inj,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hprimal : HasKPCoverProb H7tb Finset.univ (3 / 5 : ℝ) := by
    refine ⟨μ, hμ_prob, fun v _ => ?_⟩
    rw [← Finset.sum_subset hSfam_sub (fun K _ hnot => by simp [μ, hnot]),
      Finset.sum_image (fun i _ j _ h => hfam_inj h)]
    have hval : (3 / 5 : ℝ) ≤ ∑ i : Fin 5, if v ∈ fam i then (1 / 5 : ℝ) else 0 := by
      fin_cases v <;> simp [Fin.sum_univ_five, fam, K0, K1, K2, K3, K4] <;> norm_num
    refine hval.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hmem : fam i ∈ Sfam := Finset.mem_image_of_mem fam (Finset.mem_univ i)
    split_ifs <;> simp [μ, hmem]
  have hdual_card : ∀ K : Finset (Fin 7), H7tb.IsKernelPerfect K →
      (K ∩ ({0, 1, 3, 4, 5} : Finset (Fin 7))).card ≤ 3 := by
    intro K hKP
    by_contra hgt
    let W : Finset (Fin 7) := {0, 1, 3, 4, 5}
    change ¬ (K ∩ W).card ≤ 3 at hgt
    have hmem_of : ∀ x ∈ W, x ∉ K → ∀ y ∈ W, y ≠ x → y ∈ K := by
      intro x hxW hxNotK y hyW hyx
      by_contra hyNotK
      have hsub : K ∩ W ⊆ (W.erase x).erase y := fun z hz => by
        rcases Finset.mem_inter.mp hz with ⟨hzK, hzW⟩
        exact Finset.mem_erase.mpr ⟨fun h => hyNotK (h ▸ hzK),
          Finset.mem_erase.mpr ⟨fun h => hxNotK (h ▸ hzK), hzW⟩⟩
      have hle3 : (K ∩ W).card ≤ 3 := (Finset.card_le_card hsub).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hyW⟩), Finset.card_erase_of_mem hxW]
        have hW5 : W.card = 5 := by decide
        omega)
      omega
    have hc_041 : ¬ ((0 : Fin 7) ∈ K ∧ (4 : Fin 7) ∈ K ∧ (1 : Fin 7) ∈ K) := by
      rintro ⟨h0, h4, h1⟩
      exact not_isKernelPerfect_of_induced_c3 h0 h4 h1 rfl rfl rfl
        (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) hKP
    have hc_053 : ¬ ((0 : Fin 7) ∈ K ∧ (5 : Fin 7) ∈ K ∧ (3 : Fin 7) ∈ K) := by
      rintro ⟨h0, h5, h3⟩
      exact not_isKernelPerfect_of_induced_c3 h0 h5 h3 rfl rfl rfl
        (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) hKP
    have hc_043 : ¬ ((0 : Fin 7) ∈ K ∧ (4 : Fin 7) ∈ K ∧ (3 : Fin 7) ∈ K) := by
      rintro ⟨h0, h4, h3⟩
      exact not_isKernelPerfect_of_induced_c3 h0 h4 h3 rfl rfl rfl
        (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) hKP
    have hc_153 : ¬ ((1 : Fin 7) ∈ K ∧ (5 : Fin 7) ∈ K ∧ (3 : Fin 7) ∈ K) := by
      rintro ⟨h1, h5, h3⟩
      exact not_isKernelPerfect_of_induced_c3 h1 h5 h3 rfl rfl rfl
        (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) (by simp [H7tb, h7tbAdjBool]) hKP
    by_cases h0 : (0 : Fin 7) ∈ K
    · by_cases h4 : (4 : Fin 7) ∈ K
      · by_cases h1 : (1 : Fin 7) ∈ K
        · exact hc_041 ⟨h0, h4, h1⟩
        · exact hc_043 ⟨h0, h4, hmem_of 1 (by decide) h1 3 (by decide) (by decide)⟩
      · exact hc_053 ⟨h0, hmem_of 4 (by decide) h4 5 (by decide) (by decide),
          hmem_of 4 (by decide) h4 3 (by decide) (by decide)⟩
    · exact hc_153 ⟨hmem_of 0 (by decide) h0 1 (by decide) (by decide),
        hmem_of 0 (by decide) h0 5 (by decide) (by decide),
        hmem_of 0 (by decide) h0 3 (by decide) (by decide)⟩
  have hdual : ∀ θ : ℝ, HasKPCoverProb H7tb Finset.univ θ → θ ≤ 3 / 5 := by
    rintro θ ⟨ν, hν_prob, hν_cov⟩
    let W : Finset (Fin 7) := {0, 1, 3, 4, 5}
    have hW5 : (W.card : ℝ) = 5 := by norm_cast
    have hlow : 5 * θ ≤ ∑ v ∈ W, ∑ K ∈ KP, (if v ∈ K then ν K else 0) := by
      calc 5 * θ = ∑ _v ∈ W, θ := by rw [Finset.sum_const, nsmul_eq_mul, hW5]
        _ ≤ ∑ v ∈ W, ∑ K ∈ KP, (if v ∈ K then ν K else 0) :=
          Finset.sum_le_sum fun v _ =>
            (hν_cov v (Finset.mem_univ v)).trans_eq
              (Finset.sum_congr rfl fun K _ => by split_ifs <;> rfl)
    have hswap : ∑ v ∈ W, ∑ K ∈ KP, (if v ∈ K then ν K else 0) =
        ∑ K ∈ KP, ν K * ((K ∩ W).card : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hfilt : W.filter (fun v => v ∈ K) = K ∩ W := by ext v; simp [and_comm]
      rw [hfilt]
    have hup : ∑ K ∈ KP, ν K * ((K ∩ W).card : ℝ) ≤ 3 := by
      calc ∑ K ∈ KP, ν K * ((K ∩ W).card : ℝ)
          ≤ ∑ K ∈ KP, ν K * 3 := Finset.sum_le_sum fun K hK =>
            mul_le_mul_of_nonneg_left
              (by exact_mod_cast hdual_card K (Finset.mem_filter.mp hK).2)
              (hν_prob.1 K hK)
        _ = (∑ K ∈ KP, ν K) * 3 := (Finset.sum_mul _ _ _).symm
        _ = 3 := by rw [hν_prob.2.2, one_mul]
    linarith
  exact ⟨hΔ, hprimal, hdual_card, hdual⟩

end LocalPaletteCover

/-! ## Section 2: Global Reselection for Arbitrary Mixtures of Barrier B & C Copies (Theorem 4, §5) -/

section MixedBarriersBC

variable {V : Type*} [Fintype V]

/-- Global Target Lemma for any kernel-perfect set `K` in `HoleRotation.Digraph V`, exporting
direct coverage AND exterior avoidance `Disjoint Q* (D.inNbrsSet K \ K)`. -/
theorem target_lemma_global_kp (D : HoleRotation.Digraph V) (K : Finset V)
    (hKP : D.IsKernelPerfect K) :
    ∃ Qs : Finset V, D.IsQuasiKernel 2 Qs ∧ K ⊆ D.closedIn Qs ∧
      Disjoint Qs (D.inNbrsSet K \ K) := by
  obtain ⟨R, hR_sub, hR_ind, hR_abs⟩ := D.exists_quasiKernelOn_two (Finset.univ \ D.closedIn K)
  have hK'_sub : K \ D.inNbrsSet R ⊆ K := Finset.sdiff_subset
  obtain ⟨K₀, hK₀_sub, hK₀_ind, hK₀_abs⟩ := hKP (K \ D.inNbrsSet R) hK'_sub
  have hK₀_K : K₀ ⊆ K := hK₀_sub.trans hK'_sub
  let Qs : Finset V := K₀ ∪ R
  have hQs_ind : D.IsIndep Qs := by
    intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with huK | huR <;> rcases Finset.mem_union.mp hv with hvK | hvR
    · exact hK₀_ind u huK v hvK hadj
    · exact (Finset.mem_sdiff.mp (hK₀_sub huK)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨v, hvR, hadj⟩⟩)
    · exact (Finset.mem_sdiff.mp (hR_sub huR)).2
        (D.mem_closedIn.mpr (Or.inr ⟨v, hK₀_K hvK, hadj⟩))
    · exact hR_ind u huR v hvR hadj
  have hK_cov : K ⊆ D.closedIn Qs := by
    intro k hkK
    by_cases hkIR : k ∈ D.inNbrsSet R
    · rcases (Finset.mem_filter.mp hkIR).2 with ⟨r, hrR, hkr⟩
      exact D.mem_closedIn.mpr (Or.inr ⟨r, Finset.mem_union_right K₀ hrR, hkr⟩)
    · have hkU : k ∈ K \ D.inNbrsSet R := Finset.mem_sdiff.mpr ⟨hkK, hkIR⟩
      have hcov := hK₀_abs hkU
      exact D.closedInOn_mono (Finset.subset_univ _) Finset.subset_union_left hcov
  have hQs_qk : D.IsQuasiKernel 2 Qs := by
    refine ⟨Finset.subset_univ _, hQs_ind, fun v _ => ?_⟩
    change v ∈ D.iterClosedIn 2 Qs
    by_cases hvB : v ∈ D.closedIn K
    · rcases D.mem_closedIn.mp hvB with hvK | ⟨k, hkK, hvk⟩
      · have hv1 : v ∈ D.iterClosedIn 1 Qs := by rw [D.iterClosedIn_one]; exact hK_cov hvK
        exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Qs hv1
      · have hk1 : k ∈ D.iterClosedIn 1 Qs := by rw [D.iterClosedIn_one]; exact hK_cov hkK
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨k, hk1, hvk⟩
    · have hvRem : v ∈ Finset.univ \ D.closedIn K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvB⟩
      exact D.iterClosedInOn_mono (Finset.subset_univ _) Finset.subset_union_right 2 (hR_abs hvRem)
  have hdisj : Disjoint Qs (D.inNbrsSet K \ K) := Finset.disjoint_left.mpr fun v hvQ hvExt => by
    rcases Finset.mem_sdiff.mp hvExt with ⟨hvIK, hvNotK⟩
    rcases Finset.mem_union.mp hvQ with hvK₀ | hvR
    · exact hvNotK (hK₀_K hvK₀)
    · rcases (Finset.mem_filter.mp hvIK).2 with ⟨k, hkK, hvk⟩
      exact (Finset.mem_sdiff.mp (hR_sub hvR)).2 (D.mem_closedIn.mpr (Or.inr ⟨k, hkK, hvk⟩))
  exact ⟨Qs, hQs_qk, hK_cov, hdisj⟩

/-- Predicate: `P ⊆ Q` is an inclusion-minimal in-cover of `I(Q)`. -/
def IsMinimalInCover (D : HoleRotation.Digraph V) (Q P : Finset V) : Prop :=
  P ⊆ Q ∧ D.inNbrsSet P = D.inNbrsSet Q ∧ ∀ p ∈ P, D.inNbrsSet (P.erase p) ≠ D.inNbrsSet Q

/-- Any inclusion-minimal in-cover `P` has an injective private predecessor map `priv : P → A`. -/
lemma exists_priv_of_isMinimalInCover (D : HoleRotation.Digraph V) {Q P : Finset V}
    (hmin : IsMinimalInCover D Q P) :
    ∃ priv : V → V, Set.InjOn priv P ∧
      ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p ∧ priv p ∉ D.inNbrsSet (P.erase p) := by
  rcases hmin with ⟨_, hPA, hminP⟩
  have hex_priv : ∀ p ∈ P, ∃ a ∈ D.inNbrsSet Q, D.adj a p ∧ a ∉ D.inNbrsSet (P.erase p) := by
    intro p hpP
    have hsub : D.inNbrsSet (P.erase p) ⊆ D.inNbrsSet Q := by
      rw [← hPA]
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨x, hx, hux⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨x, Finset.erase_subset p P hx, hux⟩⟩
    have hex_a : ∃ a ∈ D.inNbrsSet Q, a ∉ D.inNbrsSet (P.erase p) := by
      by_contra hnone; push Not at hnone
      exact hminP p hpP (Finset.Subset.antisymm hsub hnone)
    rcases hex_a with ⟨a, haA, haNot⟩
    have haIP : a ∈ D.inNbrsSet P := hPA.symm ▸ haA
    rcases (Finset.mem_filter.mp haIP).2 with ⟨x, hxP, hax⟩
    have hxp : x = p := by
      by_contra hne
      exact haNot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨x, Finset.mem_erase.mpr ⟨hne, hxP⟩, hax⟩⟩)
    subst hxp
    exact ⟨a, haA, hax, haNot⟩
  let priv : V → V := fun p => if hp : p ∈ P then (hex_priv p hp).choose else p
  have hpriv_spec : ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p ∧ priv p ∉ D.inNbrsSet (P.erase p) := by
    intro p hp; simp only [priv, hp, ↓reduceDIte]; exact (hex_priv p hp).choose_spec
  have hpriv_inj : Set.InjOn priv P := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ P := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ P := Finset.mem_coe.mp hp₂
    by_contra hne
    exact (hpriv_spec p₁ hp₁').2.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨p₂, Finset.mem_erase.mpr ⟨Ne.symm hne, hp₂'⟩, heq ▸ (hpriv_spec p₂ hp₂').2.1⟩⟩)
  exact ⟨priv, hpriv_inj, hpriv_spec⟩

/-- **Protected Image Bound (`(3)` & `(4)` of Astra #129 §1.1):**
For a minimum 2-QK decomposition `(Q, P, priv, ex)` and any 2-QK `R₀` of `D[F]`, produces
the protected endpoint set `J ⊆ R₀ ∩ Z`, an injective witness map `wit : J → (T ∩ I_F(R₀)) \ (T ∩ I_F(R₀ ∩ T))`,
and `W = ((Z ∩ R₀) \ J) ∩ I(Good)` satisfying:
- `(3)`: `E + τ + h + z ≤ y`,
- `(4)`: `E + τ ≤ J.card + z + b + W.card`. -/
theorem protected_image_bound (D : HoleRotation.Digraph V)
    {Q P : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hPQ : P ⊆ Q) (hPA : D.inNbrsSet P = D.inNbrsSet Q)
    {priv : V → V} (hpriv_inj : Set.InjOn priv P)
    (hpriv_spec : ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p)
    {ex : V → V} (hex : ∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ Finset.univ \ D.closedIn Q)
    {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn (Finset.univ \ D.closedIn Q) 2 R₀) :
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
    let I_R₀ := T ∩ D.inNbrsOnSet F R₀
    let I_R₀T := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
    let τ := I_R₀.card
    let U₀ := P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
    let Dis₀ := A.filter (fun a => ∀ p ∈ P \ U₀, ¬ D.adj a p)
    let Bad := Dis₀.filter (fun a => ∃ r ∈ R₀, D.adj a r)
    let Good := Dis₀ \ Bad
    let W_of (J : Finset V) := ((Z ∩ R₀) \ J).filter (fun r => ∃ a ∈ Good, D.adj r a)
    ∃ (J : Finset V) (wit : V → V),
      J ⊆ R₀ ∩ Z ∧
      Set.InjOn wit J ∧
      (∀ x ∈ J, wit x ∈ I_R₀ \ I_R₀T ∧ D.adj (wit x) x) ∧
      E + τ + Dis₀.card + (Z \ R₀).card ≤ y ∧
      E + τ ≤ J.card + (Z \ R₀).card + Bad.card + (W_of J).card := by
  intro A F X w T Z δ y D₀ E I_R₀ I_R₀T τ U₀ Dis₀ Bad Good W_of
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  change D.inNbrsSet P = A at hPA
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
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
      simpa using hsum1
    have hD₀_card : D₀.card = (R₀ ∩ T).card + τ := by
      rw [hD₀_split, Finset.card_union_of_disjoint hdisj_R₀T_I]
    dsimp only [E, τ] at h1 hD₀_card ⊢; omega
  have hXrem_ge : ∀ R : Finset V, D₀ ⊆ D.closedInOn F R →
      E + τ + (R₀ ∩ T).card ≤ (X ∩ D.iterClosedIn 2 R).card := by
    intro R hD₀_R
    rw [← hsum_w_D₀]
    have hdisj_fib : Set.PairwiseDisjoint (↑D₀ : Set V) (fun v => X.filter (fun x => ex x = v)) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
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
  -- Equation `(3)` via `(R₀, ∅)`.
  have hEq3 : E + τ + Dis₀.card + (Z \ R₀).card ≤ y := by
    have hEx1 := (ObligationPruning.two_layer_rs_exchange D hQ hPQ hPA hR₀_F (Finset.empty_subset _)
      (by simpa using hR₀_ind) (Finset.inter_subset_left : X ∩ D.iterClosedIn 2 R₀ ⊆ X)
      (by rw [Finset.union_empty]; exact Finset.inter_subset_right) (Finset.empty_subset _)
      (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun x hx w' hw' hxw' => by
        rw [Finset.union_empty] at hw'
        have hx1 : x ∈ D.iterClosedIn 1 R₀ := by
          rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w', hw', hxw'⟩
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R₀ hx1⟩))
      (fun v hv => by
        rw [Finset.union_empty]
        exact D.iterClosedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl 2
          (hR₀_abs (Finset.mem_filter.mp hv).1))).2 hQ_min
    simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx1
    have hX1 := hXrem_ge R₀ Finset.inter_subset_right
    have hR₀_split : R₀.card = (R₀ ∩ T).card + (R₀ ∩ Z).card := by
      have hunion : R₀ = (R₀ ∩ T) ∪ (R₀ ∩ Z) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Z, Finset.mem_sdiff]
        exact ⟨fun hv => by by_cases hvT : v ∈ T; · exact Or.inl ⟨hv, hvT⟩
                            · exact Or.inr ⟨hv, hR₀_F hv, hvT⟩,
          fun h => h.elim (fun h => h.1) (fun h => h.1)⟩
      have hd : Disjoint (R₀ ∩ T) (R₀ ∩ Z) := Finset.disjoint_left.mpr fun v h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
      conv_lhs => rw [hunion]; exact Finset.card_union_of_disjoint hd
    have hZ_split : (R₀ ∩ Z).card + (Z \ R₀).card = Z.card := by
      have h := Finset.card_sdiff_add_card_inter Z R₀
      rw [Finset.inter_comm] at h; omega
    have hDis_card : Dis₀.card ≤ δ + U₀.card := by
      have hsub : (P \ U₀).image priv ⊆ A \ Dis₀ := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
        refine Finset.mem_sdiff.mpr ⟨(hpriv_spec p hpP).1, fun hDis => ?_⟩
        exact (Finset.mem_filter.mp hDis).2 p hp (hpriv_spec p hpP).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn (hpriv_inj.mono Finset.sdiff_subset),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ P),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ A)] at hle
      have hUle : U₀.card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ P)
      have hDle : Dis₀.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
      change P.card - U₀.card ≤ A.card - Dis₀.card at hle
      dsimp only [δ]; omega
    change U₀.card + (X ∩ D.iterClosedIn 2 R₀).card ≤ R₀.card at hEx1
    dsimp only [y]; omega
  -- Construct `J`, `wit`, `W_z`, `W_b`, `W`, and `R_prot` for `(4)`.
  let S₁ : Finset V := I_R₀ \ I_R₀T
  have hex_z1 : ∀ v ∈ S₁, ∃ r ∈ R₀ ∩ Z, D.adj v r := by
    intro v hvS₁
    rcases Finset.mem_sdiff.mp hvS₁ with ⟨hvI, hvNotIT⟩
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).2 with ⟨r, hrR₀, hvr⟩
    have hrNotT : r ∉ T := fun hrT => hvNotIT
      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvI).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).2).1,
          ⟨r, Finset.mem_inter.mpr ⟨hrR₀, hrT⟩, hvr⟩⟩⟩)
    exact ⟨r, Finset.mem_inter.mpr ⟨hrR₀, Finset.mem_sdiff.mpr ⟨hR₀_F hrR₀, hrNotT⟩⟩, hvr⟩
  let f₁ : V → V := fun v => if hv : v ∈ S₁ then (hex_z1 v hv).choose else v
  let J : Finset V := S₁.image f₁
  have hJ_sub : J ⊆ R₀ ∩ Z := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hvS₁, rfl⟩
    simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_z1 v hvS₁).choose_spec.1
  have hex_wit : ∀ x ∈ J, ∃ v ∈ S₁, f₁ v = x := fun x hx => Finset.mem_image.mp hx
  let wit : V → V := fun x => if hx : x ∈ J then (hex_wit x hx).choose else x
  have hwit_spec : ∀ x ∈ J, wit x ∈ S₁ ∧ D.adj (wit x) x := by
    intro x hx
    simp only [wit, hx, ↓reduceDIte]
    have hs := (hex_wit x hx).choose_spec
    refine ⟨hs.1, ?_⟩
    have h1 := (hex_z1 _ hs.1).choose_spec.2
    have h2 : (hex_z1 _ hs.1).choose = x := by
      have hf := hs.2; simp only [f₁, hs.1, ↓reduceDIte] at hf; exact hf
    rw [h2] at h1; exact h1
  have hwit_inj : Set.InjOn wit J := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have h1 : f₁ (wit x₁) = x₁ := by
      simp only [wit, Finset.mem_coe.mp hx₁, ↓reduceDIte]; exact (hex_wit x₁ (Finset.mem_coe.mp hx₁)).choose_spec.2
    have h2 : f₁ (wit x₂) = x₂ := by
      simp only [wit, Finset.mem_coe.mp hx₂, ↓reduceDIte]; exact (hex_wit x₂ (Finset.mem_coe.mp hx₂)).choose_spec.2
    rw [← h1, ← h2, hEq]
  -- Shortest-path endpoint map `fz` on `Z \ R₀` (prefers 1-step whenever available!).
  have hex_fz : ∀ v ∈ Z \ R₀, ∃ r ∈ R₀,
      ((∃ r' ∈ R₀, D.adj v r') → D.adj v r) ∧ v ∈ D.iterClosedIn 2 {r} := by
    intro v hv
    by_cases h1 : ∃ r' ∈ R₀, D.adj v r'
    · rcases h1 with ⟨r, hr, hvr⟩
      refine ⟨r, hr, fun _ => hvr, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) {r} ?_⟩
      rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨r, Finset.mem_singleton_self r, hvr⟩
    · have hvF : v ∈ F := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
      have hv2 : v ∈ D.iterClosedInOn F 2 R₀ := hR₀_abs hvF
      rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv2
      rcases hv2.2 with hv1 | ⟨u, hu1, hvu⟩
      · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hR₀_F, D.mem_closedInOn] at hv1
        rcases hv1.2 with hvR | hexR
        · exact False.elim ((Finset.mem_sdiff.mp hv).2 hvR)
        · exact False.elim (h1 hexR)
      · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hR₀_F, D.mem_closedInOn] at hu1
        rcases hu1.2 with huR | ⟨r, hrR, hur⟩
        · exact False.elim (h1 ⟨u, huR, hvu⟩)
        · refine ⟨r, hrR, fun h => False.elim (h1 h), ?_⟩
          have hu1' : u ∈ D.iterClosedIn 1 {r} := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨r, Finset.mem_singleton_self r, hur⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨u, hu1', hvu⟩
  let fz : V → V := fun v => if hv : v ∈ Z \ R₀ then (hex_fz v hv).choose else v
  let Wz : Finset V := (Z \ R₀).image fz
  have hWz_sub : Wz ⊆ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
    simp only [fz, hv, ↓reduceDIte]; exact (hex_fz v hv).choose_spec.1
  -- Bad disabled vertices endpoint map `fb` on `Bad`.
  let fb : V → V := fun a => if ha : a ∈ Bad then (Finset.mem_filter.mp ha).2.choose else a
  let Wb : Finset V := Bad.image fb
  have hWb_sub : Wb ⊆ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    simp only [fb, ha, ↓reduceDIte]; exact (Finset.mem_filter.mp ha).2.choose_spec.1
  let W : Finset V := W_of J
  have hW_sub : W ⊆ R₀ := fun r hr => (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).2
  let Rprot : Finset V := (R₀ ∩ T) ∪ J ∪ Wz ∪ Wb ∪ W
  have hRprot_sub : Rprot ⊆ R₀ :=
    Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset Finset.inter_subset_left (hJ_sub.trans Finset.inter_subset_left))
          hWz_sub)
        hWb_sub)
      hW_sub
  have hD₀_prot : D₀ ⊆ D.closedInOn F Rprot := by
    intro v hvD₀
    rw [hD₀_split] at hvD₀
    rcases Finset.mem_union.mp hvD₀ with hvRT | hvI
    · exact D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp hvRT).1,
        Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvRT))))⟩
    · by_cases hvIT : v ∈ I_R₀T
      · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvIT).2).2 with ⟨r, hrRT, hvr⟩
        exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
          Or.inr ⟨r, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hrRT))), hvr⟩⟩
      · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr ⟨hvI, hvIT⟩
        have hadj : D.adj v (f₁ v) := by simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_z1 v hvS₁).choose_spec.2
        have hmemJ : f₁ v ∈ Rprot :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem f₁ hvS₁))))
        exact D.mem_closedInOn.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hvI).1).1,
          Or.inr ⟨f₁ v, hmemJ, hadj⟩⟩
  have hEx2 := (ObligationPruning.two_layer_rs_exchange D hQ hPQ hPA (hRprot_sub.trans hR₀_F) (Finset.empty_subset _)
    (by rw [Finset.union_empty]; exact fun u hu v hv => hR₀_ind u (hRprot_sub hu) v (hRprot_sub hv))
    (Finset.inter_subset_left : X ∩ D.iterClosedIn 2 Rprot ⊆ X)
    (by rw [Finset.union_empty]; exact Finset.inter_subset_right) (Finset.empty_subset _)
    (fun _ h => False.elim (Finset.notMem_empty _ h))
    (fun x hx w' hw' hxw' => by
      rw [Finset.union_empty] at hw'
      have hx1 : x ∈ D.iterClosedIn 1 Rprot := by
        rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w', hw', hxw'⟩
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Rprot hx1⟩))
    (fun v hv => by
      rw [Finset.union_empty]
      rcases Finset.mem_filter.mp hv with ⟨hvF, hnoAct⟩
      by_cases hvT : v ∈ T
      · by_cases hvD₀ : v ∈ D₀
        · have hv1 : v ∈ D.iterClosedIn 1 Rprot := by
            rw [D.iterClosedIn_one]
            exact D.closedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl (hD₀_prot hvD₀)
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Rprot hv1
        · have hv2 : v ∈ D.iterClosedInOn F 2 R₀ := hR₀_abs hvF
          rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv2
          rcases hv2.2 with hv1 | ⟨u, hu1, hvu⟩
          · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
              Finset.inter_eq_right.mpr hR₀_F] at hv1
            exact False.elim (hvD₀ (Finset.mem_inter.mpr ⟨hvT, hv1⟩))
          · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
              Finset.inter_eq_right.mpr hR₀_F] at hu1
            have huF : u ∈ F := (D.mem_closedInOn.mp hu1).1
            by_cases huT : u ∈ T
            · have hu1' : u ∈ D.iterClosedIn 1 Rprot := by
                rw [D.iterClosedIn_one]
                exact D.closedInOn_mono (Finset.subset_univ F) Finset.Subset.rfl
                  (hD₀_prot (Finset.mem_inter.mpr ⟨huT, hu1⟩))
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨u, hu1', hvu⟩
            · have huZ : u ∈ Z := Finset.mem_sdiff.mpr ⟨huF, huT⟩
              rcases (D.mem_closedInOn.mp hu1).2 with huR₀ | hexR
              · exact False.elim (hvD₀ (Finset.mem_inter.mpr
                  ⟨hvT, D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨u, huR₀, hvu⟩⟩⟩))
              · have huNotR₀ : u ∉ R₀ := fun huR =>
                  hvD₀ (Finset.mem_inter.mpr ⟨hvT, D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨u, huR, hvu⟩⟩⟩)
                have huZR : u ∈ Z \ R₀ := Finset.mem_sdiff.mpr ⟨huZ, huNotR₀⟩
                have hfz_adj : D.adj u (fz u) := by
                  simp only [fz, huZR, ↓reduceDIte]; exact (hex_fz u huZR).choose_spec.2.1 hexR
                have hfz_mem : fz u ∈ Rprot :=
                  Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_image_of_mem fz huZR)))
                have hu1' : u ∈ D.iterClosedIn 1 Rprot := by
                  rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨fz u, hfz_mem, hfz_adj⟩
                rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
                exact Or.inr ⟨u, hu1', hvu⟩
      · have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨hvF, hvT⟩
        by_cases hvR₀ : v ∈ R₀
        · by_cases hvJ : v ∈ J
          · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Rprot (by
              rw [D.iterClosedIn_zero]
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ hvJ))))
          · obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
            have haDis_prot : a ∈ A.filter (fun a => ∀ p ∈ P \ P.filter (fun p => ∃ w ∈ Rprot ∪ ∅, D.adj p w), ¬ D.adj a p) := by
              by_contra hnot
              exact hnoAct a (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, hnot⟩))) hva
            have haDis₀ : a ∈ Dis₀ := by
              refine Finset.mem_filter.mpr ⟨haA, fun p hp => (Finset.mem_filter.mp haDis_prot).2 p ?_⟩
              refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hp).1, fun hpU => (Finset.mem_sdiff.mp hp).2 ?_⟩
              rcases (Finset.mem_filter.mp hpU).2 with ⟨w', hw', hpw'⟩
              rw [Finset.union_empty] at hw'
              exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, w', hRprot_sub hw', hpw'⟩
            by_cases haBad : a ∈ Bad
            · have hfb_adj : D.adj a (fb a) := by
                simp only [fb, haBad, ↓reduceDIte]; exact (Finset.mem_filter.mp haBad).2.choose_spec.2
              have hfb_mem : fb a ∈ Rprot :=
                Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem fb haBad))
              have ha1 : a ∈ D.iterClosedIn 1 Rprot := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨fb a, hfb_mem, hfb_adj⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
            · have hvW : v ∈ W := Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvZ, hvR₀⟩, hvJ⟩,
                  a, Finset.mem_sdiff.mpr ⟨haDis₀, haBad⟩, hva⟩
              exact D.iterClosedIn_mono_step (Nat.zero_le 2) Rprot (by
                rw [D.iterClosedIn_zero]; exact Finset.mem_union_right _ hvW)
        · have hvZR : v ∈ Z \ R₀ := Finset.mem_sdiff.mpr ⟨hvZ, hvR₀⟩
          have hfz_cov : v ∈ D.iterClosedIn 2 {fz v} := by
            simp only [fz, hvZR, ↓reduceDIte]; exact (hex_fz v hvZR).choose_spec.2.2
          have hfz_mem : fz v ∈ Rprot :=
            Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_image_of_mem fz hvZR)))
          exact D.iterClosedIn_mono (Finset.singleton_subset_iff.mpr hfz_mem) 2 hfz_cov)).2 hQ_min
  simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx2
  have hX2 := hXrem_ge Rprot hD₀_prot
  have hRprot_card : Rprot.card ≤ (R₀ ∩ T).card + J.card + Wz.card + Wb.card + W.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)
  have hWz_le : Wz.card ≤ (Z \ R₀).card := Finset.card_image_le
  have hWb_le : Wb.card ≤ Bad.card := Finset.card_image_le
  have h4 : E + τ ≤ J.card + (Z \ R₀).card + Bad.card + (W_of J).card := by
    change (P.filter (fun p => ∃ r ∈ Rprot, D.adj p r)).card +
      (X ∩ D.iterClosedIn 2 Rprot).card ≤ Rprot.card at hEx2
    dsimp only [W] at hRprot_card
    omega
  exact ⟨J, wit, hJ_sub, hwit_inj, hwit_spec, hEq3, h4⟩

/-- **Global Trim Comparison Inequality (`(7)` of Astra #129 §1.3):**
For ANY 2-QK `Qs` of `D`, `E* + τ* + |Z \ Qs| ≤ y`. -/
theorem global_trim_ineq (D : HoleRotation.Digraph V)
    {Q P : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hPQ : P ⊆ Q)
    {priv : V → V} (hpriv_inj : Set.InjOn priv P)
    (hpriv_spec : ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p)
    {ex : V → V} (hex : ∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ Finset.univ \ D.closedIn Q)
    {Qs : Finset V} (hQs : D.IsQuasiKernel 2 Qs) :
    let A := D.inNbrsSet Q
    let F := Finset.univ \ D.closedIn Q
    let X := Q \ P
    let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
    let T := F.filter (fun v => 0 < w v)
    let Z := F \ T
    let δ := A.card - P.card
    let y := Z.card + δ
    let Dstar := T ∩ D.closedIn Qs
    let Estar := ∑ v ∈ Dstar, (w v - 1)
    let τstar := (T ∩ D.inNbrsSet Qs).card
    Estar + τstar + (Z \ Qs).card ≤ y := by
  intro A F X w T Z δ y Dstar Estar τstar
  have hdisj_QA : Disjoint Q A := Finset.disjoint_left.mpr fun q hqQ hqA => by
    rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩; exact hQ.2.1 q hqQ q' hq'Q hqq'
  have hdisj_FQ : Disjoint F Q := Finset.disjoint_left.mpr fun v hvF hvQ =>
    (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inl hvQ))
  have hdisj_FA : Disjoint F A := Finset.disjoint_left.mpr fun v hvF hvA => by
    rcases (Finset.mem_filter.mp hvA).2 with ⟨q, hqQ, hvq⟩
    exact (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hpP, rfl⟩; exact (hpriv_spec p hpP).1
    rw [← Finset.card_image_of_injOn hpriv_inj]; exact Finset.card_le_card hsub
  let Xelig : Finset V := (X ∩ Qs).filter (fun x => ex x ∈ D.closedIn Qs)
  let Qbase : Finset V := Qs \ Xelig
  have hXelig_sub_Qs : Xelig ⊆ Qs := (Finset.filter_subset _ _).trans Finset.inter_subset_right
  have hXelig_sub_X : Xelig ⊆ X := (Finset.filter_subset _ _).trans Finset.inter_subset_left
  let cands : Finset (Finset V) := Xelig.powerset.filter (fun K => D.inNbrsSet (Qbase ∪ K) = D.inNbrsSet Qs)
  have hXelig_mem : Xelig ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rw [Finset.sdiff_union_of_subset hXelig_sub_Qs]⟩
  obtain ⟨K₀, hK₀_mem, hK₀_min⟩ := Finset.exists_min_image cands Finset.card ⟨Xelig, hXelig_mem⟩
  have hK₀_sub : K₀ ⊆ Xelig := Finset.mem_powerset.mp (Finset.mem_filter.mp hK₀_mem).1
  have hIQ'_eq : D.inNbrsSet (Qbase ∪ K₀) = D.inNbrsSet Qs := (Finset.mem_filter.mp hK₀_mem).2
  let Q' : Finset V := Qbase ∪ K₀
  have hQ'_sub_Qs : Q' ⊆ Qs := Finset.union_subset Finset.sdiff_subset (hK₀_sub.trans hXelig_sub_Qs)
  have hQ'_qk : D.IsQuasiKernel 2 Q' := by
    refine ⟨Finset.subset_univ _, fun a ha b hb => hQs.2.1 a (hQ'_sub_Qs ha) b (hQ'_sub_Qs hb), fun v _ => ?_⟩
    change v ∈ D.iterClosedIn 2 Q'
    by_cases hvQ' : v ∈ Q'
    · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' (by rwa [D.iterClosedIn_zero])
    · by_cases hvQs : v ∈ Qs
      · have hvElig : v ∈ Xelig := by
          by_contra hnot; exact hvQ' (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvQs, hnot⟩))
        have hvX : v ∈ X := hXelig_sub_X hvElig
        have hex_F : ex v ∈ F := (hex v hvX).2
        have hex_cl : ex v ∈ D.closedIn Qs := (Finset.mem_filter.mp hvElig).2
        rcases D.mem_closedIn.mp hex_cl with hexQ | hexIn
        · have hex_not_elig : ex v ∉ Xelig := fun h =>
            Finset.disjoint_left.mp hdisj_FQ hex_F (Finset.mem_sdiff.mp (hXelig_sub_X h)).1
          have hex_Q' : ex v ∈ Q' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hexQ, hex_not_elig⟩)
          have hv1 : v ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨ex v, hex_Q', (hex v hvX).1⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1
        · have hex_IQ' : ex v ∈ D.inNbrsSet Q' :=
            hIQ'_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hexIn⟩
          rcases (Finset.mem_filter.mp hex_IQ').2 with ⟨q', hq', hxq'⟩
          have hex1 : ex v ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq', hxq'⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨ex v, hex1, (hex v hvX).1⟩
      · have hv2 : v ∈ D.iterClosedIn 2 Qs := hQs.2.2 (Finset.mem_univ v)
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
        rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
        · rcases D.mem_closedIn.mp hv1 with hvQ | hvIn
          · exact False.elim (hvQs hvQ)
          · have hvIn' : v ∈ D.inNbrsSet Q' :=
              hIQ'_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvIn⟩
            rcases (Finset.mem_filter.mp hvIn').2 with ⟨q', hq', hvq'⟩
            have hv1' : v ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq', hvq'⟩
            exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1'
        · rcases D.mem_closedIn.mp hu1 with huQ | huIn
          · have hvIn : v ∈ D.inNbrsSet Qs := Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨u, huQ, hvu⟩⟩
            have hvIn' : v ∈ D.inNbrsSet Q' := hIQ'_eq.symm ▸ hvIn
            rcases (Finset.mem_filter.mp hvIn').2 with ⟨q', hq', hvq'⟩
            have hv1' : v ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq', hvq'⟩
            exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1'
          · have huIn' : u ∈ D.inNbrsSet Q' :=
              hIQ'_eq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huIn⟩
            rcases (Finset.mem_filter.mp huIn').2 with ⟨q', hq', huq'⟩
            have hu1' : u ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq', huq'⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨u, hu1', hvu⟩
  have hQ_le_Q' : Q.card ≤ Q'.card := hQ_min Q' hQ'_qk
  -- Private predecessor `pk x ∈ A` for each `x ∈ K₀`.
  have hex_pk : ∀ x ∈ K₀, ∃ a ∈ A, D.adj a x ∧ a ∉ D.inNbrsSet (Q'.erase x) := by
    intro x hxK₀
    have hnot_eq : D.inNbrsSet (Qbase ∪ K₀.erase x) ≠ D.inNbrsSet Qs := by
      intro heq
      have hmem : K₀.erase x ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x K₀).trans hK₀_sub), heq⟩
      have hlt : (K₀.erase x).card < K₀.card := Finset.card_erase_lt_of_mem hxK₀
      have hle := hK₀_min (K₀.erase x) hmem; omega
    have hEq_er : Q'.erase x = Qbase ∪ K₀.erase x := by
      ext z; simp only [Q', Finset.mem_erase, Finset.mem_union]
      have hxNotBase : x ∉ Qbase := fun h => (Finset.mem_sdiff.mp h).2 (hK₀_sub hxK₀)
      exact ⟨fun ⟨hzx, h⟩ => h.elim (fun hb => Or.inl hb) (fun hk => Or.inr ⟨hzx, hk⟩),
        fun h => h.elim (fun hb => ⟨fun heq => hxNotBase (heq ▸ hb), Or.inl hb⟩) (fun ⟨hzx, hk⟩ => ⟨hzx, Or.inr hk⟩)⟩
    have hsub : D.inNbrsSet (Q'.erase x) ⊆ D.inNbrsSet Qs := by
      rw [← hIQ'_eq]
      intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨z, hz, huz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨z, Finset.erase_subset x Q' hz, huz⟩⟩
    have hex_a : ∃ a ∈ D.inNbrsSet Qs, a ∉ D.inNbrsSet (Q'.erase x) := by
      by_contra hnone; push Not at hnone
      rw [← hEq_er] at hnot_eq
      exact hnot_eq (Finset.Subset.antisymm hsub hnone)
    rcases hex_a with ⟨a, haIQs, haNot⟩
    have haIQ' : a ∈ D.inNbrsSet Q' := hIQ'_eq.symm ▸ haIQs
    rcases (Finset.mem_filter.mp haIQ').2 with ⟨z, hzQ', haz⟩
    have hzx : z = x := by
      by_contra hne
      exact haNot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ⟨z, Finset.mem_erase.mpr ⟨hne, hzQ'⟩, haz⟩⟩)
    subst hzx
    have haA : a ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, ⟨z, (Finset.mem_sdiff.mp (hXelig_sub_X (hK₀_sub hxK₀))).1, haz⟩⟩
    exact ⟨a, haA, haz, haNot⟩
  let pk : V → V := fun x => if hx : x ∈ K₀ then (hex_pk x hx).choose else x
  have hpk_spec : ∀ x ∈ K₀, pk x ∈ A ∧ D.adj (pk x) x ∧ pk x ∉ D.inNbrsSet (Q'.erase x) := by
    intro x hx; simp only [pk, hx, ↓reduceDIte]; exact (hex_pk x hx).choose_spec
  have hpk_inj : Set.InjOn pk K₀ := by
    intro x₁ hx₁ x₂ hx₂ heq
    by_contra hne
    exact (hpk_spec x₁ (Finset.mem_coe.mp hx₁)).2.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨x₂, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_union_right _ (Finset.mem_coe.mp hx₂)⟩,
        heq ▸ (hpk_spec x₂ (Finset.mem_coe.mp hx₂)).2.1⟩⟩)
  -- Three pairwise disjoint subsets of `A`: `A ∩ Qs`, `(P ∩ Qs).image priv`, `K₀.image pk`.
  let S₁ : Finset V := A ∩ Qs
  let S₂ : Finset V := (P ∩ Qs).image priv
  let S₃ : Finset V := K₀.image pk
  have hS_sub : S₁ ∪ S₂ ∪ S₃ ⊆ A := Finset.union_subset
    (Finset.union_subset Finset.inter_subset_left fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩; exact (hpriv_spec p (Finset.mem_inter.mp hp).1).1)
    (fun a ha => by rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; exact (hpk_spec x hx).1)
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun a h1 h2 => by
    rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
    exact hQs.2.1 (priv p) (Finset.mem_inter.mp h1).2 p (Finset.mem_inter.mp hp).2
      (hpriv_spec p (Finset.mem_inter.mp hp).1).2
  have hd13 : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun a h1 h3 => by
    rcases Finset.mem_image.mp h3 with ⟨x, hx, rfl⟩
    exact hQs.2.1 (pk x) (Finset.mem_inter.mp h1).2 x (hXelig_sub_Qs (hK₀_sub hx)) (hpk_spec x hx).2.1
  have hd23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun a h2 h3 => by
    rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp h3 with ⟨x, hx, hEq⟩
    have hpP : p ∈ P := (Finset.mem_inter.mp hp).1
    have hpNotElig : p ∉ Xelig := fun h => (Finset.mem_sdiff.mp (hXelig_sub_X h)).2 hpP
    have hpQ' : p ∈ Q' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hp).2, hpNotElig⟩)
    have hpx : p ≠ x := fun h => (Finset.mem_sdiff.mp (hXelig_sub_X (hK₀_sub hx))).2 (h ▸ hpP)
    exact (hpk_spec x hx).2.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨p, Finset.mem_erase.mpr ⟨hpx, hpQ'⟩, hEq.symm ▸ (hpriv_spec p hpP).2⟩⟩)
  have hA_bound : (A ∩ Qs).card + (P ∩ Qs).card + K₀.card ≤ A.card := by
    have hle := Finset.card_le_card hS_sub
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injOn (hpriv_inj.mono Finset.inter_subset_left),
      Finset.card_image_of_injOn hpk_inj] at hle
    exact hle
  -- Bound `Q'.card` via partition of `Qbase` into `P`, `X \ Xelig`, `A`, `T`, `Z`.
  have hQ'_bound : Q'.card ≤ (P ∩ Qs).card + (A ∩ Qs).card + K₀.card +
      ((X ∩ Qs) \ Xelig).card + (T ∩ Qs).card + (Z ∩ Qs).card := by
    have hsub : Q' ⊆ (P ∩ Qs) ∪ (A ∩ Qs) ∪ K₀ ∪ ((X ∩ Qs) \ Xelig) ∪ (T ∩ Qs) ∪ (Z ∩ Qs) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hvB | hvK₀
      · have hvQs : v ∈ Qs := (Finset.mem_sdiff.mp hvB).1
        have hvNotElig : v ∉ Xelig := (Finset.mem_sdiff.mp hvB).2
        by_cases hvP : v ∈ P
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvP, hvQs⟩)))))
        · by_cases hvX : v ∈ X
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvX, hvQs⟩, hvNotElig⟩)))
          · by_cases hvA : v ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvA, hvQs⟩)))))
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvCl => by
                rcases D.mem_closedIn.mp hvCl with hvQ | ⟨q, hqQ, hvq⟩
                · exact hvX (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩)
                · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hqQ, hvq⟩⟩)⟩
              by_cases hvT : v ∈ T
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvT, hvQs⟩))
              · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvF, hvT⟩, hvQs⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hvK₀)))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _))
  -- Remaining `X` bound: `((X ∩ Qs) \ Xelig).card + ∑_{v ∈ Dstar} w v ≤ X.card`.
  have hX_rem : ((X ∩ Qs) \ Xelig).card + ∑ v ∈ Dstar, w v ≤ X.card := by
    have hdisj_fib : Set.PairwiseDisjoint (↑Dstar : Set V) (fun v => X.filter (fun x => ex x = v)) :=
      fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hdisj_ux : Disjoint ((X ∩ Qs) \ Xelig) (Dstar.biUnion (fun v => X.filter (fun x => ex x = v))) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨v, hvD, hxv⟩
        rcases Finset.mem_filter.mp hxv with ⟨hxX, rfl⟩
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨hxX, (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).2⟩,
            (Finset.mem_inter.mp hvD).2⟩)
    have hsub_X : ((X ∩ Qs) \ Xelig) ∪ Dstar.biUnion (fun v => X.filter (fun x => ex x = v)) ⊆ X :=
      Finset.union_subset (Finset.sdiff_subset.trans Finset.inter_subset_left)
        (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ X)
    have hle := Finset.card_le_card hsub_X
    rw [Finset.card_union_of_disjoint hdisj_ux, Finset.card_biUnion hdisj_fib] at hle
    exact hle
  -- `∑_{v ∈ Dstar} w v = Estar + τstar + (T ∩ Qs).card`.
  have hsum_Dstar : ∑ v ∈ Dstar, w v = Estar + τstar + (T ∩ Qs).card := by
    have hsplit : Dstar = (T ∩ Qs) ∪ (T ∩ D.inNbrsSet Qs) := by
      ext v; simp only [Dstar, Finset.mem_inter, Finset.mem_union, D.mem_closedIn,
        HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, Or.inl h2⟩
        · exact ⟨h1, Or.inr h2⟩
    have hdisj : Disjoint (T ∩ Qs) (T ∩ D.inNbrsSet Qs) := Finset.disjoint_left.mpr fun v h1 h2 => by
      rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨q, hq, hvq⟩
      exact hQs.2.1 v (Finset.mem_inter.mp h1).2 q hq hvq
    have h1 : ∑ v ∈ Dstar, (w v - 1) + Dstar.card = ∑ v ∈ Dstar, w v := by
      have hsum1 : ∑ v ∈ Dstar, (w v - 1) + ∑ _v ∈ Dstar, 1 = ∑ v ∈ Dstar, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
      simpa using hsum1
    have hcard : Dstar.card = (T ∩ Qs).card + τstar := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    dsimp only [Estar, τstar] at h1 hcard ⊢; omega
  have hQ_split : Q.card = P.card + X.card := by
    have h1 := Finset.card_sdiff_of_subset hPQ
    have h2 := Finset.card_le_card hPQ; dsimp only [X]; omega
  have hZ_split : (Z ∩ Qs).card + (Z \ Qs).card = Z.card := by
    have h := Finset.card_sdiff_add_card_inter Z Qs; omega
  dsimp only [y, δ]; omega

/-- Private helper: period existence for a permutation on a finite type. -/
private lemma perm_exists_period_local {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq

private lemma perm_iter_symm_local {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period_local σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := fun q => by
    induction q with | zero => simp | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p := (Nat.le_succ k).trans (by simpa using Nat.mul_le_mul_left (k + 1) hp)
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := fun n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by apply σ.injective.iterate m; rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

private lemma transGen_of_trans_reflTrans_local {β : Type*} {r : β → β → Prop} {a b c : β}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

omit [Fintype V] in
private lemma isAcyclic_union_of_no_back_arcs_local (H : HoleRotation.Digraph V) {A B : Finset V}
    (hA : H.IsAcyclic A) (hB : H.IsAcyclic B)
    (hno : ∀ b ∈ B, ∀ a ∈ A, ¬ H.adj b a) : H.IsAcyclic (A ∪ B) := by
  intro v hv
  obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
  by_cases hhasB : ∃ i < k, f i ∈ B
  · rcases hhasB with ⟨i₀, hi₀, hfi₀B⟩
    have hstay : ∀ t : ℕ, f ((i₀ + t) % k) ∈ B := fun t => by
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
          · have hlast' : (i₀ + t) % k + 1 = k := by omega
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

omit [Fintype V] in
/-- Parameterized heavy two-color rotation target on any oriented subdigraph `H` with weights
`2, 3, 4` and acyclic `W ⊆ V₃`. -/
private lemma heavy_two_color_target_local (H : HoleRotation.Digraph V) (hH_ori : H.IsOriented)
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
  let G : IndegreeFive.LoopDigraph α :=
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
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_left W u.2), hdir⟩, ?_⟩
        simp [psi, u.2]
      · refine Finset.mem_image.mpr ⟨x, H.mem_inNbrsOn.mpr
          ⟨Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hxW), hxv⟩, ?_⟩
        have hxNot2 : x ∉ V₂ := Finset.disjoint_right.mp hdisj_V₂W hxW
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [psi, hxNot2, ↓reduceDIte, hex]
        congr 1; exact Subtype.ext (hWReach_uniq hex.choose_spec hreach)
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
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hne (Subtype.ext (hWReach_uniq (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2))
    have hge2 : ∀ v ∈ G.loops, 2 ≤ (fib v).card := by
      intro v hv
      rcases (G.mem_loops.mp hv) with hdir | ⟨x, hxW, hxv, _, _, x₀, hx₀W, hvx₀, hwalk⟩
      · exact False.elim (H.loopless v.1 hdir)
      · have hx_ne : x₀ ≠ x := fun h => hH_ori v.1 x₀ hvx₀ (h ▸ hxv)
        have hsub : ({x₀, x} : Finset V) ⊆ fib v := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact Finset.mem_filter.mpr ⟨hx₀W, v.2, hx₀W, z, hx₀W, hvx₀, Relation.ReflTransGen.refl⟩
          · rw [Finset.mem_singleton.mp hz1]
            exact Finset.mem_filter.mpr ⟨hxW, v.2, hxW, x₀, hx₀W, hvx₀, hwalk⟩
        exact (Finset.card_pair hx_ne).symm ▸ Finset.card_le_card hsub
    calc 2 * G.loops.card
        = ∑ _v ∈ G.loops, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ G.loops, (fib v).card := Finset.sum_le_sum hge2
      _ = (G.loops.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ W.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W)
  obtain ⟨Rα, Bα, _, hRα_acyc, hBα_acyc, hRα_max, h2h_le⟩ :=
    IndegreeFive.two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => Or.inl h) hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_acyc : H.IsAcyclic B := by
    intro v hv
    have hvB : v ∈ B := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hv2 : v ∈ V₂ := hB_sub_V₂ hvB
    have hmem : ∀ {a : V} (ha : a ∈ V₂), a ∈ B → (⟨a, ha⟩ : α) ∈ Bα := fun {a} ha hB => by
      rcases Finset.mem_image.mp hB with ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨a, ha⟩) ▸ hu
    have hwalk : ∀ {a b : V}, Relation.TransGen (H.stepIn B) a b →
        ∀ (ha : a ∈ V₂) (hb : b ∈ V₂), Relation.TransGen (Gb.stepIn Bα) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | single hxy => intro ha hb; exact Relation.TransGen.single ⟨hmem ha hxy.1, hmem hb hxy.2.1, hxy.2.2⟩
      | @tail y z _ hyz ih =>
        intro ha hb; exact Relation.TransGen.tail (ih ha (hB_sub_V₂ hyz.1)) ⟨hmem (hB_sub_V₂ hyz.1) hyz.1, hmem hb hyz.2.1, hyz.2.2⟩
    exact hBα_acyc ⟨v, hv2⟩ (hwalk hv hv2 hv2)
  have hK'_acyc : H.IsAcyclic (R ∪ W ∪ V₄) := by
    have hRW_acyc : H.IsAcyclic (R ∪ W) := by
      intro v hv
      obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv
      by_cases hhasR : ∃ i < k, f i ∈ R
      · rcases hhasR with ⟨i₀, hi₀, hfi₀R⟩
        let g : ℕ → V := fun t => f ((i₀ + t) % k)
        have hg_step : ∀ t : ℕ, g t ∈ R ∪ W ∧ g (t + 1) ∈ R ∪ W ∧ H.adj (g t) (g (t + 1)) := fun t => by
          have hlt : (i₀ + t) % k < k := Nat.mod_lt _ hk
          have hs := hstep ((i₀ + t) % k) hlt
          by_cases hlast : (i₀ + t) % k + 1 < k
          · have hmod : (i₀ + (t + 1)) % k = (i₀ + t) % k + 1 := by
              rw [show i₀ + (t + 1) = (i₀ + t) + 1 by omega]
              conv_lhs => rw [← Nat.div_add_mod (i₀ + t) k]
              rw [add_assoc, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlast]
            simpa only [g, hmod, HoleRotation.Digraph.stepIn] using hs
          · have hlast' : (i₀ + t) % k + 1 = k := by omega
            have hmod : (i₀ + (t + 1)) % k = 0 := by
              have hdm := Nat.div_add_mod (i₀ + t) k
              have hmul : i₀ + (t + 1) = k * ((i₀ + t) / k + 1) := by rw [mul_add, mul_one]; omega
              rw [hmul, Nat.mul_mod_right]
            rw [hlast', hfk, ← hf0] at hs
            simpa only [g, hmod, HoleRotation.Digraph.stepIn] using hs
        have hg0 : g 0 ∈ R := by simpa only [g, add_zero, Nat.mod_eq_of_lt hi₀] using hfi₀R
        have hgk : g k = g 0 := by dsimp only [g]; rw [Nat.add_mod_right, add_zero]
        have hmemR : ∀ {a : V} (ha : a ∈ V₂), a ∈ R → (⟨a, ha⟩ : α) ∈ Rα := fun {a} ha hR => by
          rcases Finset.mem_image.mp hR with ⟨u, hu, heq⟩; exact (Subtype.ext heq : u = ⟨a, ha⟩) ▸ hu
        have hbridge : ∀ n : ℕ, ∀ t : ℕ, (hgt : g t ∈ R) → (hgt' : g (t + n) ∈ R) →
            0 < n → Relation.TransGen (G.stepIn Rα) ⟨g t, hR_sub_V₂ hgt⟩
              ⟨g (t + n), hR_sub_V₂ hgt'⟩ := by
          intro n
          induction n using Nat.strong_induction_on with
          | h n ihn =>
            intro t hgt hgt' hn
            by_cases hmid : ∃ s : ℕ, 0 < s ∧ s < n ∧ g (t + s) ∈ R
            · rcases hmid with ⟨s, hs0, hsn, hgs⟩
              have h1 := ihn s hsn t hgt hgs hs0
              have hgt2 : g (t + s + (n - s)) ∈ R := by rw [add_assoc, Nat.add_sub_cancel' hsn.le]; exact hgt'
              have h2 := ihn (n - s) (by omega) (t + s) hgs hgt2 (by omega)
              have h2' : Relation.TransGen (G.stepIn Rα) ⟨g (t + s), hR_sub_V₂ hgs⟩ ⟨g (t + n), hR_sub_V₂ hgt'⟩ := by
                have heq : (⟨g (t + s + (n - s)), hR_sub_V₂ hgt2⟩ : α) = ⟨g (t + n), hR_sub_V₂ hgt'⟩ :=
                  Subtype.ext (congrArg g (by omega))
                exact heq ▸ h2
              exact h1.trans h2'
            · push Not at hmid
              apply Relation.TransGen.single
              refine ⟨hmemR (hR_sub_V₂ hgt) hgt, hmemR (hR_sub_V₂ hgt') hgt', ?_⟩
              by_cases hn1 : n = 1
              · subst hn1; exact Or.inl (hg_step t).2.2
              · right
                have hallW : ∀ s : ℕ, 0 < s → s < n → g (t + s) ∈ W := fun s hs0 hsn =>
                  (Finset.mem_union.mp (hg_step (t + s)).1).resolve_left (hmid s hs0 hsn)
                have hwalkW : ∀ m : ℕ, 1 ≤ m → m < n →
                    Relation.ReflTransGen (H.stepIn W) (g (t + 1)) (g (t + m)) := fun m hm1 hmn => by
                  induction m with
                  | zero => omega
                  | succ m ihm =>
                    by_cases hm0 : m = 0
                    · subst hm0; exact Relation.ReflTransGen.refl
                    · exact Relation.ReflTransGen.tail (ihm (by omega) (by omega))
                        ⟨hallW m (by omega) (by omega), hallW (m + 1) (by omega) hmn,
                          by rw [show t + (m + 1) = (t + m) + 1 by omega]; exact (hg_step (t + m)).2.2⟩
                refine ⟨g (t + (n - 1)), hallW (n - 1) (by omega) (by omega),
                  by dsimp only; rw [show t + n = (t + (n - 1)) + 1 by omega]; exact (hg_step (t + (n - 1))).2.2,
                  hR_sub_V₂ hgt, hallW (n - 1) (by omega) (by omega),
                  g (t + 1), hallW 1 (by omega) (by omega), (hg_step t).2.2,
                  hwalkW (n - 1) (by omega) (by omega)⟩
        have hgk0 : g (0 + k) ∈ R := by rw [zero_add, hgk]; exact hg0
        have hcyc := hbridge k 0 hg0 hgk0 hk
        have hcyc' : Relation.TransGen (G.stepIn Rα) ⟨g 0, hR_sub_V₂ hg0⟩ ⟨g 0, hR_sub_V₂ hg0⟩ := by
          have heq : (⟨g (0 + k), hR_sub_V₂ hgk0⟩ : α) = ⟨g 0, hR_sub_V₂ hg0⟩ :=
            Subtype.ext (by dsimp only; rw [zero_add, hgk])
          exact heq ▸ hcyc
        exact hRα_acyc ⟨g 0, hR_sub_V₂ hg0⟩ hcyc'
      · push Not at hhasR
        have hallW : ∀ i < k, f i ∈ W := fun i hi =>
          (Finset.mem_union.mp (hstep i hi).1).resolve_left (hhasR i hi)
        apply hW_acyc v
        rw [HoleRotation.Digraph.transGen_iff_exists_walk]
        refine ⟨k, f, hk, hf0, hfk, fun i hi => ⟨hallW i hi, ?_, (hstep i hi).2.2⟩⟩
        by_cases hlt : i + 1 < k
        · exact hallW (i + 1) hlt
        · rw [show i + 1 = k by omega, hfk, ← hf0]; exact hallW 0 hk
    have hV₄_acyc : H.IsAcyclic V₄ := fun v hv => by
      have hex : ∃ u ∈ V₄, H.adj u v := by cases hv with | single h => exact ⟨v, h.1, h.2.2⟩ | tail _ h => exact ⟨_, h.1, h.2.2⟩
      rcases hex with ⟨u, hu, huv⟩
      have hv4 : v ∈ V₄ := by cases hv with | single h => exact h.2.1 | tail _ h => exact h.2.1
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₄_sub hu, huv⟩⟩
      have := hV₄_in v hv4; omega
    rw [Finset.union_comm (R ∪ W) V₄]
    refine isAcyclic_union_of_no_back_arcs_local H hV₄_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := by
      rcases Finset.mem_union.mp hb with hR | hW
      · exact hV₂_sub (hR_sub_V₂ hR)
      · exact hW_sub hW
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    have := hV₄_in a ha; omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₄).card := by
    intro S hSH' hS_acyc
    have hK'_card : (R ∪ W ∪ V₄).card = R.card + W.card + V₄.card := by
      have hd1 : Disjoint R W := hdisj_V₂W.mono_left hR_sub_V₂
      have hd2 : Disjoint (R ∪ W) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄.mono_left hR_sub_V₂, hdisj_WV₄⟩
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : α → V := fun u => if h : u ∈ Del then (Finset.mem_filter.mp h).2.choose else u.1
      have hsub : Del.image f ⊆ Wmiss := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        simp only [f, hu, ↓reduceDIte]; exact (Finset.mem_filter.mp hu).2.choose_spec.1
      have hinj : Set.InjOn f ↑Del := fun u₁ hu₁ u₂ hu₂ hEq => by
        simp only [f, Finset.mem_coe.mp hu₁, Finset.mem_coe.mp hu₂, ↓reduceDIte] at hEq
        exact Subtype.ext (hWReach_uniq (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2.choose_spec.2
          (hEq ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2.choose_spec.2))
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hstep_lift : ∀ a b : α, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b ⟨haRS, hbRS, hadj⟩
        have haS : a.1 ∈ S := (Finset.mem_filter.mp haRS).2.1
        have hbS : b.1 ∈ S := (Finset.mem_filter.mp hbRS).2.1
        have haNotDel : a ∉ Del := (Finset.mem_filter.mp haRS).2.2
        rcases hadj with hdir | ⟨x, hxW, hxb, _, _, x₀, hx₀W, hax₀, hwalk⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · have hall_in_S : ∀ {y : V}, Relation.ReflTransGen (H.stepIn W) x₀ y → y ∈ S := by
            intro y hry; by_contra hyNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, y,
              Finset.mem_sdiff.mpr ⟨by cases hry with | refl => exact hx₀W | tail _ h => exact h.2.1, hyNotS⟩,
              a.2, by cases hry with | refl => exact hx₀W | tail _ h => exact h.2.1, x₀, hx₀W, hax₀, hry⟩)
          have hliftW : ∀ {y : V}, Relation.ReflTransGen (H.stepIn W) x₀ y →
              Relation.ReflTransGen (H.stepIn S) x₀ y := by
            intro y hry; induction hry with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih ⟨hall_in_S hrp, hall_in_S (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          exact Relation.TransGen.tail (transGen_of_trans_reflTrans_local
            (Relation.TransGen.single ⟨haS, hall_in_S Relation.ReflTransGen.refl, hax₀⟩) (hliftW hwalk))
            ⟨hall_in_S hwalk, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab; induction hab with
        | single h => exact hstep_lift _ _ h
        | tail _ h ih => exact ih.trans (hstep_lift _ _ h)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ R.card := by
      have h1 := hRα_max RS hRS_acyc
      have h2 : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective
      omega
    have hSV₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := fun z hz => by
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (Finset.card_union_le RS Del)
    have hS_split : S.card = (S ∩ V₂).card + (S ∩ W).card + (S ∩ V₄).card := by
      have hEq : S = (S ∩ V₂) ∪ (S ∩ W) ∪ (S ∩ V₄) := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter]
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

/-- **Barrier B Copy (`C_3` of weight `4`):** directed triangle on `3` distinct vertices all of weight `4`. -/
def IsBarrierBCopy (D : HoleRotation.Digraph V) (w : V → ℕ) (B : Finset V) : Prop :=
  ∃ f : Fin 3 → V, Function.Injective f ∧ B = Finset.univ.image f ∧
    (∀ i : Fin 3, w (f i) = 4) ∧
    (∀ i : Fin 3, D.adj (f i) (f ⟨(i.val + 1) % 3, Nat.mod_lt _ (by omega)⟩))

/-- **Barrier C Copy (`C_5(1, 2)` of weight `3`):** regular 5-tournament (steps `+1, +2` mod `5`)
on `5` distinct vertices all of weight `3`. -/
def IsBarrierCCopy (D : HoleRotation.Digraph V) (w : V → ℕ) (C : Finset V) : Prop :=
  ∃ f : Fin 5 → V, Function.Injective f ∧ C = Finset.univ.image f ∧
    (∀ i : Fin 5, w (f i) = 3) ∧
    (∀ i : Fin 5,
      D.adj (f i) (f ⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩) ∧
      D.adj (f i) (f ⟨(i.val + 2) % 5, Nat.mod_lt _ (by omega)⟩))

/-- **Heavy Target Lemma Parameterized on Arbitrary `H₀` (`(8)` of Astra #129 §2):**
Splits `H₀` (satisfying `2 ≤ w v` and `d⁻_{D^a[H₀]}(v) + w v ≤ 4`) into `N` and pairwise disjoint
asymmetric weight-3 cycles `orbits`, returning an asymmetric DAG target `K_H₀ ⊆ H₀`, hole count `r`,
and the exact coverage guarantees for every independent set directly covering `K_H₀`. -/
theorem heavy_target_on_subset (D : HoleRotation.Digraph V) (w : V → ℕ) (H₀ : Finset V)
    (hH₀_w : ∀ v ∈ H₀, 2 ≤ w v)
    (hH₀_deg : ∀ v ∈ H₀, D.asym.inDegOn H₀ v + w v ≤ 4) :
    ∃ (N : Finset V) (orbits : Finset (Finset V)) (K_H₀ : Finset V) (W₃ : Finset V) (r : ℕ),
      N ⊆ H₀ ∧
      (∀ O ∈ orbits, O ⊆ H₀ ∧ 3 ≤ O.card ∧ (∀ v ∈ O, w v = 3)) ∧
      Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
      Disjoint N (orbits.biUnion id) ∧
      N ∪ orbits.biUnion id = H₀ ∧
      W₃ ⊆ N ∧
      (∀ v ∈ W₃, w v = 3) ∧
      4 * r ≤ W₃.card ∧
      K_H₀ ⊆ H₀ ∧
      D.asym.IsAcyclic K_H₀ ∧
      -- Guarantee on `N` for ANY independent `R₀` directly covering `K_H₀` inside `F ⊇ H₀`:
      (∀ F R₀ : Finset V, H₀ ⊆ F → R₀ ⊆ F → D.IsIndep R₀ → K_H₀ ⊆ D.closedInOn F R₀ →
        let EN := ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)
        let τN := (N ∩ D.inNbrsOnSet F R₀).card
        let LN := ∑ v ∈ N, (w v - 1)
        LN ≤ EN + τN + r ∧ 2 * W₃.card ≤ EN) ∧
      -- Guarantee on each `O ∈ orbits` for ANY independent `R₀` directly covering `K_H₀` inside `F ⊇ H₀`:
      (∀ O ∈ orbits, ∀ F R₀ : Finset V, H₀ ⊆ F → R₀ ⊆ F → D.IsIndep R₀ → K_H₀ ⊆ D.closedInOn F R₀ →
        let EO := ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1)
        let τO := (O ∩ D.inNbrsOnSet F R₀).card
        let σO := (O ∩ D.inNbrsOnSet F (R₀ ∩ H₀)).card
        2 * (O.card - 1) ≤ EO ∧
        (O ⊆ D.closedInOn F R₀ ∨ (1 ≤ τO ∧ (τO = 1 → 1 ≤ σO)))) ∧
      -- Structural 3-cycle guarantee for global KP target `K` and global independent `Qs`:
      (∀ O ∈ orbits, O.card = 3 →
        ∀ K Qs : Finset V, D.IsKernelPerfect K → D.IsIndep Qs → K ∩ O ⊆ D.closedIn Qs →
          5 * (K ∩ O).card ≤ 2 * ((∑ v ∈ O ∩ D.closedIn Qs, (w v - 1)) + (O ∩ D.inNbrsSet Qs).card)) := by
  let H : HoleRotation.Digraph V := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let V₂ : Finset V := H₀.filter (fun v => w v = 2)
  let V₃ : Finset V := H₀.filter (fun v => w v = 3)
  let V₄ : Finset V := H₀.filter (fun v => w v = 4)
  have hH₀_part : H₀ = V₂ ∪ V₃ ∪ V₄ := by
    ext v; simp only [V₂, V₃, V₄, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hv
      have h1 := hH₀_w v hv; have h2 := hH₀_deg v hv
      rcases (show w v = 2 ∨ w v = 3 ∨ w v = 4 by omega) with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hV₂_in : ∀ v ∈ V₂, H.inDegOn H₀ v ≤ 2 := fun v hv => by
    have := hH₀_deg v (Finset.mem_filter.mp hv).1; have := (Finset.mem_filter.mp hv).2
    change D.asym.inDegOn H₀ v ≤ 2; omega
  have hV₃_in : ∀ v ∈ V₃, H.inDegOn H₀ v ≤ 1 := fun v hv => by
    have := hH₀_deg v (Finset.mem_filter.mp hv).1; have := (Finset.mem_filter.mp hv).2
    change D.asym.inDegOn H₀ v ≤ 1; omega
  have hV₄_in : ∀ v ∈ V₄, H.inDegOn H₀ v = 0 := fun v hv => by
    have := hH₀_deg v (Finset.mem_filter.mp hv).1; have := (Finset.mem_filter.mp hv).2
    change D.asym.inDegOn H₀ v = 0; omega
  let Cyc : Finset V := V₃.filter (fun v => Relation.TransGen (H.stepIn V₃) v v)
  let W : Finset V := V₃ \ Cyc
  let N : Finset V := V₂ ∪ W ∪ V₄
  have hCyc_sub_V₃ : Cyc ⊆ V₃ := Finset.filter_subset _ V₃
  have hCyc_sub_H₀ : Cyc ⊆ H₀ := hCyc_sub_V₃.trans (Finset.filter_subset _ H₀)
  have hN_sub_H₀ : N ⊆ H₀ := Finset.union_subset
    (Finset.union_subset (Finset.filter_subset _ H₀) (Finset.sdiff_subset.trans (Finset.filter_subset _ H₀)))
    (Finset.filter_subset _ H₀)
  have hCyc_unique_in : ∀ v ∈ Cyc, ∃! u : V, u ∈ H₀ ∧ H.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV₃, hcyc⟩
    have hex_u : ∃ u ∈ V₃, H.adj u v := by
      cases hcyc with | single h => exact ⟨v, hvV₃, h.2.2⟩ | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huV₃, huv⟩
    refine ⟨u, ⟨(Finset.mem_filter.mp huV₃).1, huv⟩, fun u' ⟨hu'H, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn H₀ v := by
      have hsub : ({u', u} : Finset V) ⊆ H.inNbrsOn H₀ v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hu'H, hu'v⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨(Finset.mem_filter.mp huV₃).1, huv⟩
      calc 2 = ({u', u} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn H₀ v := Finset.card_le_card hsub
    have := hV₃_in v hvV₃; omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ H₀, H.adj u v → u ∈ Cyc := fun v hv u huH huv => by
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_unique_in v hv).choose_spec
    have hex_in_cyc : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv => exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in_cyc with ⟨w', hwCyc, hwv⟩
    exact ((huniq.2 u ⟨huH, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_H₀ hwCyc, hwv⟩).symm) ▸ hwCyc
  let predCyc : {v // v ∈ Cyc} → {v // v ∈ Cyc} := fun v =>
    ⟨(hCyc_unique_in v.1 v.2).choose,
      hCyc_pred_in_Cyc v.1 v.2 _ (hCyc_unique_in v.1 v.2).choose_spec.1.1
        (hCyc_unique_in v.1 v.2).choose_spec.1.2⟩
  have hpred_adj : ∀ v : {v // v ∈ Cyc}, H.adj (predCyc v).1 v.1 := fun v =>
    (hCyc_unique_in v.1 v.2).choose_spec.1.2
  have hpred_surj : Function.Surjective predCyc := fun u => by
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
    exact ⟨⟨v, hvCyc⟩, Subtype.ext (((hCyc_unique_in v hvCyc).choose_spec.2 u.1 ⟨hCyc_sub_H₀ u.2, huv⟩).symm)⟩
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
  have horb_eq_or_disj : ∀ (v₁ v₂ : {v // v ∈ Cyc}), orb v₁ = orb v₂ ∨ Disjoint (orb v₁) (orb v₂) := fun v₁ v₂ => by
    by_cases hdisj : Disjoint (orb v₁) (orb v₂)
    · exact Or.inr hdisj
    · left; rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨z, hz1, hz2⟩
      rcases (Finset.mem_filter.mp hz1).2 with ⟨_, k₁, hk₁⟩
      rcases (Finset.mem_filter.mp hz2).2 with ⟨_, k₂, hk₂⟩
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm_local succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm_local succCyc v₂ k₂
      rw [hk₁] at hm₁; rw [hk₂] at hm₂
      ext w'; simp only [orb, Finset.mem_filter]
      exact ⟨fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₁ + k₂, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₂, hm₁, hk]⟩,
        fun ⟨hwC, _, k, hk⟩ => ⟨hwC, hwC, k + m₂ + k₁, by
          rw [Function.iterate_add_apply, Function.iterate_add_apply, hk₁, hm₂, hk]⟩⟩
  let orbits : Finset (Finset V) := (Finset.univ : Finset {v // v ∈ Cyc}).image orb
  have horbits_disj : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id := fun O₁ hO₁ O₂ hO₂ hne => by
    rcases Finset.mem_image.mp hO₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hO₂ with ⟨v₂, _, rfl⟩
    exact (horb_eq_or_disj v₁ v₂).resolve_left hne
  have horbits_biUnion : orbits.biUnion id = Cyc := by
    ext v; simp only [Finset.mem_biUnion, id_eq, orbits, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨u, rfl⟩, hv⟩ => horb_sub_Cyc u hv, fun hv => ⟨orb ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, horb_self ⟨v, hv⟩⟩⟩
  have horbits_ne : ∀ O ∈ orbits, O.Nonempty := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact ⟨v.1, horb_self v⟩
  have horbits_card3 : ∀ O ∈ orbits, 3 ≤ O.card := fun O hO => by
    rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩
    let v₁ := succCyc v; let v₂ := succCyc v₁
    have h01 : v.1 ≠ v₁.1 := fun h => H.loopless v.1 (by have := hsucc_adj v; rwa [← h] at this)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (by have := hsucc_adj v₁; rwa [← h] at this)
    have h02 : v.1 ≠ v₂.1 := fun h => hH_ori v.1 v₁.1 (hsucc_adj v) (by have := hsucc_adj v₁; rwa [← h] at this)
    have hsub : ({v.1, v₁.1, v₂.1} : Finset V) ⊆ orb v := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v v (horb_self v)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v v₁ (horb_closed_succ v v (horb_self v))
    have hc3 : ({v.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  let rep (O : Finset V) (hO : O ∈ orbits) : V := (horbits_ne O hO).choose
  have hrep_mem : ∀ O (hO : O ∈ orbits), rep O hO ∈ O := fun O hO => (horbits_ne O hO).choose_spec
  let Reps : Finset V := orbits.attach.image (fun O => rep O.1 O.2)
  have hW_acyc : H.IsAcyclic W := fun v hv => by
    have hvW : v ∈ W := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn W) a b → Relation.TransGen (H.stepIn V₃) a b := by
      intro a b h; induction h with
      | single hxy => exact Relation.TransGen.single ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1, hxy.2.2⟩
      | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨(Finset.mem_sdiff.mp hbc.1).1, (Finset.mem_sdiff.mp hbc.2.1).1, hbc.2.2⟩
    exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hlift hv⟩)
  have hdisj_V₂W : Disjoint V₂ W := Finset.disjoint_left.mpr fun z h2 hW => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
  have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hdisj_WV₄ : Disjoint W V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
  obtain ⟨R, B, hR_sub_V₂, hB_sub_V₂, hB_acyc, hK'_acyc, hK'_max, h4r_le_W⟩ :=
    heavy_two_color_target_local H hH_ori H₀ V₂ W V₄
      (Finset.filter_subset _ H₀) (Finset.sdiff_subset.trans (Finset.filter_subset _ H₀))
      (Finset.filter_subset _ H₀) hdisj_V₂W hdisj_V₂V₄ hdisj_WV₄
      hV₂_in (fun v hv => hV₃_in v (Finset.mem_sdiff.mp hv).1) hV₄_in hW_acyc
  let K' : Finset V := R ∪ W ∪ V₄
  let K_H₀ : Finset V := K' ∪ (Cyc \ Reps)
  have hK'_sub_N : K' ⊆ N := Finset.union_subset
    (Finset.union_subset (hR_sub_V₂.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left))
    Finset.subset_union_right
  have hK_H₀_sub : K_H₀ ⊆ H₀ := Finset.union_subset (hK'_sub_N.trans hN_sub_H₀) (Finset.sdiff_subset.trans hCyc_sub_H₀)
  have hK_H₀_acyc : H.IsAcyclic K_H₀ := by
    have hCyc_no_reps_acyc : H.IsAcyclic (Cyc \ Reps) := fun v hv => by
      have hvC : v ∈ Cyc :=
        (Finset.mem_sdiff.mp (by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1)).1
      have hpred_closed : ∀ (x : {z // z ∈ Cyc}),
          Relation.TransGen (H.stepIn (Cyc \ Reps)) x.1 x.1 →
          Relation.TransGen (H.stepIn (Cyc \ Reps)) (predEquiv x).1 (predEquiv x).1 := fun x hx => by
        cases hx with
        | single h => exact False.elim (H.loopless _ h.2.2)
        | @tail y _ hxy hyx =>
          have hy_eq : y = (predEquiv x).1 :=
            (hCyc_unique_in x.1 x.2).choose_spec.2 y ⟨hCyc_sub_H₀ (Finset.mem_sdiff.mp hyx.1).1, hyx.2.2⟩
          exact hy_eq ▸ Relation.TransGen.head hyx hxy
      have hback : ∀ n : ℕ, ((predEquiv^[n]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := by
        have hcyc_n : ∀ n : ℕ, Relation.TransGen (H.stepIn (Cyc \ Reps))
            ((predEquiv^[n]) ⟨v, hvC⟩).1 ((predEquiv^[n]) ⟨v, hvC⟩).1 := fun n => by
          induction n with | zero => exact hv | succ n ih => rw [Function.iterate_succ_apply']; exact hpred_closed _ ih
        intro n; cases hcyc_n n with | single h => exact h.1 | tail _ h => exact h.2.1
      have horb_mem : orb ⟨v, hvC⟩ ∈ orbits := Finset.mem_image_of_mem orb (Finset.mem_univ _)
      rcases (Finset.mem_filter.mp (hrep_mem (orb ⟨v, hvC⟩) horb_mem)).2 with ⟨_, k, hk⟩
      obtain ⟨m, _, hbwd⟩ := perm_iter_symm_local succCyc ⟨v, hvC⟩ k
      have hnotRep : ((predEquiv^[m]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := hback m
      rw [Equiv.symm_symm predEquiv, hk] at hbwd; rw [hbwd] at hnotRep
      exact (Finset.mem_sdiff.mp hnotRep).2
        (Finset.mem_image.mpr ⟨⟨orb ⟨v, hvC⟩, horb_mem⟩, Finset.mem_attach _ _, rfl⟩)
    dsimp only [K_H₀]; rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs_local H hCyc_no_reps_acyc hK'_acyc fun b hb a ha hadj => ?_
    have hbN : b ∈ N := hK'_sub_N hb
    have hbCyc : b ∈ Cyc := hCyc_pred_in_Cyc a (Finset.mem_sdiff.mp ha).1 b (hN_sub_H₀ hbN) hadj
    rcases Finset.mem_union.mp hbN with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hbCyc
    · have := (Finset.mem_filter.mp h4).2; have := (Finset.mem_filter.mp (hCyc_sub_V₃ hbCyc)).2; omega
  have hdisj_NCyc : Disjoint N Cyc := Finset.disjoint_left.mpr fun z hzN hzC => by
    rcases Finset.mem_union.mp hzN with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (hCyc_sub_V₃ hzC)).2; omega
      · exact (Finset.mem_sdiff.mp hW).2 hzC
    · have := (Finset.mem_filter.mp h4).2; have := (Finset.mem_filter.mp (hCyc_sub_V₃ hzC)).2; omega
  have hunion_NCyc : N ∪ Cyc = H₀ := by
    rw [hH₀_part]; ext z; simp only [N, W, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (((h2 | ⟨h3, _⟩) | h4) | hc)
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h4
      · exact Or.inl (Or.inr (hCyc_sub_V₃ hc))
    · rintro ((h2 | h3) | h4)
      · exact Or.inl (Or.inl (Or.inl h2))
      · by_cases hc : z ∈ Cyc
        · exact Or.inr hc
        · exact Or.inl (Or.inl (Or.inr ⟨h3, hc⟩))
      · exact Or.inl (Or.inr h4)
  have horb_sub_Cyc_mem : ∀ O ∈ orbits, O ⊆ Cyc := fun O hO => by
    rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
  refine ⟨N, orbits, K_H₀, W, (V₂ \ (R ∪ B)).card, hN_sub_H₀,
    fun O hO => ⟨(horb_sub_Cyc_mem O hO).trans hCyc_sub_H₀,
      horbits_card3 O hO, fun v hv => (Finset.mem_filter.mp (hCyc_sub_V₃
        (horb_sub_Cyc_mem O hO hv))).2⟩,
    horbits_disj, horbits_biUnion.symm ▸ hdisj_NCyc, horbits_biUnion.symm ▸ hunion_NCyc,
    Finset.subset_union_right.trans Finset.subset_union_left,
    fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2,
    h4r_le_W, hK_H₀_sub, hK_H₀_acyc, ?_, ?_, ?_⟩
  · -- Guarantee on `N`
    intro F R₀ hH₀F hR₀F hR₀_ind hK_cov
    have hK'_cov : K' ⊆ D.closedInOn F R₀ := Finset.subset_union_left.trans hK_cov
    have hW_cov : W ⊆ N ∩ D.closedInOn F R₀ := fun v hv =>
      Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hv),
        hK'_cov (Finset.mem_union_left _ (Finset.mem_union_right _ hv))⟩
    have h2W : 2 * W.card ≤ ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) := by
      calc 2 * W.card = ∑ v ∈ W, (w v - 1) := by
            rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by
              have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega]
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) := Finset.sum_le_sum_of_subset hW_cov
    let M : Finset V := N \ D.closedInOn F R₀
    have hM_sub_V₂ : M ⊆ V₂ := fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNotB⟩
      rcases Finset.mem_union.mp hvN with h1 | h4
      · rcases Finset.mem_union.mp h1 with h2 | hW
        · exact h2
        · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_left _ (Finset.mem_union_right _ hW))))
      · exact False.elim (hvNotB (hK'_cov (Finset.mem_union_right _ h4)))
    have hMB_acyc : H.IsAcyclic ((K' ∩ R₀) ∪ (M ∩ B)) := by
      have h1 : H.IsAcyclic (K' ∩ R₀) :=
        H.isAcyclic_of_isIndep (fun u hu v hv huv => hR₀_ind u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv.1)
      have h2 : H.IsAcyclic (M ∩ B) := hB_acyc.mono Finset.inter_subset_right
      refine isAcyclic_union_of_no_back_arcs_local H h1 h2 fun b hb a ha hadj => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
        (D.mem_closedInOn.mpr ⟨hH₀F (hN_sub_H₀ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).1),
          Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩⟩)
    have hMB_disj : Disjoint (K' ∩ R₀) (M ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedInOn.mpr ⟨hR₀F (Finset.mem_inter.mp h1).2, Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hMB_sub_N : (K' ∩ R₀) ∪ (M ∩ B) ⊆ N :=
      Finset.union_subset (Finset.inter_subset_left.trans hK'_sub_N)
        (Finset.inter_subset_left.trans Finset.sdiff_subset)
    have hMB_le : (K' ∩ R₀).card + (M ∩ B).card ≤ K'.card := by
      rw [← Finset.card_union_of_disjoint hMB_disj]; exact hK'_max _ hMB_sub_N hMB_acyc
    have hK'_split : K'.card = (K' ∩ R₀).card + (K' ∩ D.inNbrsOnSet F R₀).card := by
      have hu : K' = (K' ∩ R₀) ∪ (K' ∩ D.inNbrsOnSet F R₀) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        constructor
        · intro hv; rcases D.mem_closedInOn.mp (hK'_cov hv) with ⟨hvF, hvR | hexR⟩
          · exact Or.inl ⟨hv, hvR⟩
          · exact Or.inr ⟨hv, hvF, hexR⟩
        · rintro (⟨hv, _⟩ | ⟨hv, _, _⟩) <;> exact hv
      have hd : Disjoint (K' ∩ R₀) (K' ∩ D.inNbrsOnSet F R₀) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
        exact hR₀_ind v (Finset.mem_inter.mp h1).2 r hr hvr
      conv_lhs => rw [hu]; exact Finset.card_union_of_disjoint hd
    have hM_not_R : Disjoint M R := Finset.disjoint_left.mpr fun v hvM hvR =>
      (Finset.mem_sdiff.mp hvM).2 (hK'_cov (Finset.mem_union_left _ (Finset.mem_union_left _ hvR)))
    have hM_sdiff_B : M \ B ⊆ V₂ \ (R ∪ B) := fun v hv =>
      Finset.mem_sdiff.mpr ⟨hM_sub_V₂ (Finset.mem_sdiff.mp hv).1, fun hRB =>
        (Finset.mem_union.mp hRB).elim (fun hR => Finset.disjoint_left.mp hM_not_R (Finset.mem_sdiff.mp hv).1 hR)
          (Finset.mem_sdiff.mp hv).2⟩
    have hM_card : M.card ≤ (N ∩ D.inNbrsOnSet F R₀).card + (V₂ \ (R ∪ B)).card := by
      have hms := Finset.card_sdiff_add_card_inter M B
      have h1 : (M \ B).card ≤ (V₂ \ (R ∪ B)).card := Finset.card_le_card hM_sdiff_B
      have h2 : (K' ∩ D.inNbrsOnSet F R₀).card ≤ (N ∩ D.inNbrsOnSet F R₀).card :=
        Finset.card_le_card (Finset.inter_subset_inter_right hK'_sub_N)
      omega
    have hLN_split : ∑ v ∈ N, (w v - 1) = (∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)) + M.card := by
      have hu : N = (N ∩ D.closedInOn F R₀) ∪ M := by
        ext z; simp only [M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h : z ∈ D.closedInOn F R₀ <;> simp [h]
      have hd : Disjoint (N ∩ D.closedInOn F R₀) M := Finset.disjoint_sdiff.mono_left Finset.inter_subset_right
      conv_lhs => rw [hu]
      rw [Finset.sum_union hd]
      congr 1
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 1 by
        have := (Finset.mem_filter.mp (hM_sub_V₂ hv)).2; omega]
      simp
    exact ⟨by omega, h2W⟩
  · -- Guarantee on each `O ∈ orbits`
    intro O hO F R₀ hH₀F hR₀F hR₀_ind hK_cov
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    have hO_w3 : ∀ v ∈ O, w v = 3 := fun v hv => (Finset.mem_filter.mp (hCyc_sub_V₃ (hO_sub_Cyc hv))).2
    have hO_inter_Reps : O ∩ Reps = {rep O hO} := by
      ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
          subst h; by_cases hEq : O' = O
          · subst hEq; rfl
          · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
        fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
    have hO_er_cov : O.erase (rep O hO) ⊆ O ∩ D.closedInOn F R₀ := fun v hv => by
      have hvO : v ∈ O := Finset.mem_of_mem_erase hv
      have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
        (Finset.mem_singleton.mp (hO_inter_Reps ▸ Finset.mem_inter.mpr ⟨hvO, hr⟩))
      exact Finset.mem_inter.mpr ⟨hvO, hK_cov (Finset.mem_union_right _
        (Finset.mem_sdiff.mpr ⟨hO_sub_Cyc hvO, hvNotRep⟩))⟩
    have hEO_ge : 2 * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) := by
      calc 2 * (O.card - 1) = 2 * (O.erase (rep O hO)).card := by rw [Finset.card_erase_of_mem (hrep_mem O hO)]
        _ = ∑ v ∈ O.erase (rep O hO), (w v - 1) := by
            rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := hO_w3 v (Finset.mem_of_mem_erase hv); omega]
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) := Finset.sum_le_sum_of_subset hO_er_cov
    refine ⟨hEO_ge, ?_⟩
    by_cases hfull : O ⊆ D.closedInOn F R₀
    · exact Or.inl hfull
    · right
      have hrNotB : rep O hO ∉ D.closedInOn F R₀ := fun hcov => hfull fun v hv => by
        by_cases hvr : v = rep O hO
        · exact hvr ▸ hcov
        · exact (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hvr, hv⟩))).2
      rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
      let r₀ : {v // v ∈ Cyc} := ⟨rep (orb v₀) hO, hO_sub_Cyc (hrep_mem (orb v₀) hO)⟩
      let s₁ := succCyc r₀; let s₂ := succCyc s₁
      have hs₁O : s₁.1 ∈ orb v₀ := horb_closed_succ v₀ r₀ (hrep_mem (orb v₀) hO)
      have hs₂O : s₂.1 ∈ orb v₀ := horb_closed_succ v₀ s₁ hs₁O
      have hs₁_ne : s₁.1 ≠ r₀.1 := fun h => H.loopless r₀.1 (h ▸ hsucc_adj r₀)
      have hs₂_ne_s₁ : s₂.1 ≠ s₁.1 := fun h => H.loopless s₁.1 (h ▸ hsucc_adj s₁)
      have hs₂_ne_r₀ : s₂.1 ≠ r₀.1 := fun h => hH_ori r₀.1 s₁.1 (hsucc_adj r₀) (h ▸ hsucc_adj s₁)
      have hs₁_cov : s₁.1 ∈ D.closedInOn F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₁_ne, hs₁O⟩))).2
      have hs₁_notR : s₁.1 ∉ R₀ := fun hsR => hrNotB
        (D.mem_closedInOn.mpr ⟨hH₀F (hCyc_sub_H₀ r₀.2), Or.inr ⟨s₁.1, hsR, (hsucc_adj r₀).1⟩⟩)
      have hs₁_I : s₁.1 ∈ orb v₀ ∩ D.inNbrsOnSet F R₀ := Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₁_cov).1, (D.mem_closedInOn.mp hs₁_cov).2.resolve_left hs₁_notR⟩⟩
      refine ⟨Finset.card_pos.mpr ⟨s₁.1, hs₁_I⟩, fun hτ1 => ?_⟩
      have hs₂_cov : s₂.1 ∈ D.closedInOn F R₀ := (Finset.mem_inter.mp (hO_er_cov (Finset.mem_erase.mpr ⟨hs₂_ne_r₀, hs₂O⟩))).2
      have hs₂_R : s₂.1 ∈ R₀ := by
        by_contra hs₂NotR
        have hs₂_I : s₂.1 ∈ orb v₀ ∩ D.inNbrsOnSet F R₀ := Finset.mem_inter.mpr ⟨hs₂O,
          Finset.mem_filter.mpr ⟨(D.mem_closedInOn.mp hs₂_cov).1, (D.mem_closedInOn.mp hs₂_cov).2.resolve_left hs₂NotR⟩⟩
        have hsub : ({s₁.1, s₂.1} : Finset V) ⊆ orb v₀ ∩ D.inNbrsOnSet F R₀ := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact hs₁_I
          · rw [Finset.mem_singleton.mp hz']; exact hs₂_I
        have h2 : 2 ≤ (orb v₀ ∩ D.inNbrsOnSet F R₀).card :=
          (Finset.card_pair hs₂_ne_s₁.symm).symm ▸ Finset.card_le_card hsub
        omega
      exact Finset.card_pos.mpr ⟨s₁.1, Finset.mem_inter.mpr ⟨hs₁O,
        Finset.mem_filter.mpr ⟨hH₀F (hCyc_sub_H₀ s₁.2),
          ⟨s₂.1, Finset.mem_inter.mpr ⟨hs₂_R, hCyc_sub_H₀ s₂.2⟩, (hsucc_adj s₁).1⟩⟩⟩⟩
  · -- Length-3 cycle KP guarantee
    intro O hO hO3 K Qs hKP hQs_ind hKO_cov
    have hO_sub_Cyc : O ⊆ Cyc := by rw [← horbits_biUnion]; exact Finset.subset_biUnion_of_mem id hO
    have hO_w3 : ∀ v ∈ O, w v = 3 := fun v hv => (Finset.mem_filter.mp (hCyc_sub_V₃ (hO_sub_Cyc hv))).2
    rcases Finset.mem_image.mp hO with ⟨v₀, _, rfl⟩
    let v₁ := succCyc v₀; let v₂ := succCyc v₁
    have h01 : v₀.1 ≠ v₁.1 := fun h => H.loopless v₀.1 (h ▸ hsucc_adj v₀)
    have h12 : v₁.1 ≠ v₂.1 := fun h => H.loopless v₁.1 (h ▸ hsucc_adj v₁)
    have h02 : v₀.1 ≠ v₂.1 := fun h => hH_ori v₀.1 v₁.1 (hsucc_adj v₀) (h ▸ hsucc_adj v₁)
    have hsub3 : ({v₀.1, v₁.1, v₂.1} : Finset V) ⊆ orb v₀ := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact horb_self v₀
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact horb_closed_succ v₀ v₀ (horb_self v₀)
        · rw [Finset.mem_singleton.mp hz2]; exact horb_closed_succ v₀ v₁ (horb_closed_succ v₀ v₀ (horb_self v₀))
    have hc3 : ({v₀.1, v₁.1, v₂.1} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    have hO_eq : orb v₀ = {v₀.1, v₁.1, v₂.1} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hsucc_v₂ : succCyc v₂ = v₀ := by
      have hm : (succCyc v₂).1 ∈ orb v₀ := horb_closed_succ v₀ v₂ (hO_eq ▸ by simp)
      rw [hO_eq] at hm
      rcases Finset.mem_insert.mp hm with h | h1
      · exact Subtype.ext h
      · rcases Finset.mem_insert.mp h1 with h | h2
        · exact False.elim (hH_ori v₁.1 v₂.1 (hsucc_adj v₁) (h ▸ hsucc_adj v₂))
        · exact False.elim (H.loopless v₂.1 ((Finset.mem_singleton.mp h2) ▸ hsucc_adj v₂))
    have hadj01 : D.adj v₀.1 v₁.1 ∧ ¬ D.adj v₁.1 v₀.1 := hsucc_adj v₀
    have hadj12 : D.adj v₁.1 v₂.1 ∧ ¬ D.adj v₂.1 v₁.1 := hsucc_adj v₁
    have hadj20 : D.adj v₂.1 v₀.1 ∧ ¬ D.adj v₀.1 v₂.1 := by have := hsucc_adj v₂; rw [hsucc_v₂] at this; exact this
    -- An induced digon-free 3-cycle has no kernel, so `¬ orb v₀ ⊆ K` ⇒ `(K ∩ orb v₀).card ≤ 2`.
    have hnot_all : ¬ orb v₀ ⊆ K := by
      intro hsub
      obtain ⟨J, hJO, hJind, hJabs⟩ := hKP (orb v₀) hsub
      have hmem : ∀ x ∈ orb v₀, x ∈ J ∨ ∃ y ∈ J, D.adj x y := fun x hx => (D.mem_closedInOn.mp (hJabs hx)).2
      have hJc : ∀ x ∈ J, x = v₀.1 ∨ x = v₁.1 ∨ x = v₂.1 := fun x hx => by
        have := hJO hx; rw [hO_eq] at this; simpa using this
      rcases hmem v₀.1 (hO_eq ▸ by simp) with h0J | ⟨y, hyJ, h0y⟩
      · have h2n : v₂.1 ∉ J := fun h => hJind v₂.1 h v₀.1 h0J hadj20.1
        have h1n : v₁.1 ∉ J := fun h => hJind v₀.1 h0J v₁.1 h hadj01.1
        rcases hmem v₁.1 (hO_eq ▸ by simp) with h1J | ⟨y, hyJ, h1y⟩
        · exact h1n h1J
        · rcases hJc y hyJ with hy | hy | hy
          · rw [hy] at h1y; exact hadj01.2 h1y
          · rw [hy] at h1y; exact D.loopless _ h1y
          · rw [hy] at hyJ; exact h2n hyJ
      · rcases hJc y hyJ with hy | hy | hy
        · rw [hy] at h0y; exact D.loopless _ h0y
        · rw [hy] at hyJ
          have h0n : v₀.1 ∉ J := fun h => hJind v₀.1 h v₁.1 hyJ hadj01.1
          have h2n : v₂.1 ∉ J := fun h => hJind v₁.1 hyJ v₂.1 h hadj12.1
          rcases hmem v₂.1 (hO_eq ▸ by simp) with h2J | ⟨z, hzJ, h2z⟩
          · exact h2n h2J
          · rcases hJc z hzJ with hz | hz | hz
            · rw [hz] at hzJ; exact h0n hzJ
            · rw [hz] at h2z; exact hadj12.2 h2z
            · rw [hz] at h2z; exact D.loopless _ h2z
        · rw [hy] at h0y; exact hadj20.2 h0y
    have hKO_le2 : (K ∩ orb v₀).card ≤ 2 := by
      have hlt : (K ∩ orb v₀).card < (orb v₀).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun h =>
          hnot_all (by rw [← h]; exact Finset.inter_subset_left)⟩)
      omega
    -- Any two distinct vertices of `orb v₀` have an arc between them, so `|orb v₀ ∩ Qs| ≤ 1`!
    have hQsO_le1 : (orb v₀ ∩ Qs).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      by_contra hne
      have haO : a ∈ ({v₀.1, v₁.1, v₂.1} : Finset V) := hO_eq ▸ (Finset.mem_inter.mp ha).1
      have hbO : b ∈ ({v₀.1, v₁.1, v₂.1} : Finset V) := hO_eq ▸ (Finset.mem_inter.mp hb).1
      have haQ : a ∈ Qs := (Finset.mem_inter.mp ha).2
      have hbQ : b ∈ Qs := (Finset.mem_inter.mp hb).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at haO hbO
      rcases haO with rfl | rfl | rfl <;> rcases hbO with rfl | rfl | rfl
      · exact hne rfl
      · exact hQs_ind _ haQ _ hbQ hadj01.1
      · exact hQs_ind _ hbQ _ haQ hadj20.1
      · exact hQs_ind _ hbQ _ haQ hadj01.1
      · exact hne rfl
      · exact hQs_ind _ haQ _ hbQ hadj12.1
      · exact hQs_ind _ haQ _ hbQ hadj20.1
      · exact hQs_ind _ hbQ _ haQ hadj12.1
      · exact hne rfl
    have hEO_eq : ∑ v ∈ orb v₀ ∩ D.closedIn Qs, (w v - 1) = 2 * (orb v₀ ∩ D.closedIn Qs).card := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := hO_w3 v (Finset.mem_inter.mp hv).1; omega]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hcl_split : (orb v₀ ∩ D.closedIn Qs).card = (orb v₀ ∩ Qs).card + (orb v₀ ∩ D.inNbrsSet Qs).card := by
      have hu : orb v₀ ∩ D.closedIn Qs = (orb v₀ ∩ Qs) ∪ (orb v₀ ∩ D.inNbrsSet Qs) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, D.mem_closedIn,
          HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨h1, Or.inr h2⟩
      have hd : Disjoint (orb v₀ ∩ Qs) (orb v₀ ∩ D.inNbrsSet Qs) := Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨q, hq, hzq⟩
        exact hQs_ind z (Finset.mem_inter.mp h1).2 q hq hzq
      rw [hu, Finset.card_union_of_disjoint hd]
    have hKO_le_cl : (K ∩ orb v₀).card ≤ (orb v₀ ∩ D.closedIn Qs).card :=
      Finset.card_le_card fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hKO_cov hz⟩
    rw [hEO_eq]
    by_cases h0 : (K ∩ orb v₀).card = 0
    · omega
    · -- Since `K ∩ orb v₀` is nonempty, `orb v₀ ∩ D.closedIn Qs` is nonempty, so `orb v₀ ∩ D.inNbrsSet Qs` is nonempty!
      have hτ_pos : 1 ≤ (orb v₀ ∩ D.inNbrsSet Qs).card := by
        by_cases hq0 : (orb v₀ ∩ Qs).card = 0
        · omega
        · obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (orb v₀ ∩ Qs).card)
          have hqO : q ∈ ({v₀.1, v₁.1, v₂.1} : Finset V) := hO_eq ▸ (Finset.mem_inter.mp hq).1
          have hqQ : q ∈ Qs := (Finset.mem_inter.mp hq).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqO
          rcases hqO with rfl | rfl | rfl
          · exact Finset.card_pos.mpr ⟨v₂.1, Finset.mem_inter.mpr ⟨hO_eq ▸ by simp,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₀.1, hqQ, hadj20.1⟩⟩⟩⟩
          · exact Finset.card_pos.mpr ⟨v₀.1, Finset.mem_inter.mpr ⟨hO_eq ▸ by simp,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₁.1, hqQ, hadj01.1⟩⟩⟩⟩
          · exact Finset.card_pos.mpr ⟨v₁.1, Finset.mem_inter.mpr ⟨hO_eq ▸ by simp,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₂.1, hqQ, hadj12.1⟩⟩⟩⟩
      omega

/-- Structural target lemma for a single Barrier B copy (`C_3`, weight `4`): no entering arcs from
`V \ (Q ∪ B)`, and its 2-vertex DAG target `TB` forces `E_B ≥ 6`, `τ_B ≥ 1`, and `τ_B = 1 ⇒ σ_B ≥ 1`. -/
private lemma barrierB_struct_local (D : HoleRotation.Digraph V) (Q : Finset V) (w : V → ℕ)
    {B : Finset V} (hB_sub_F : B ⊆ Finset.univ \ D.closedIn Q)
    (hB_inDeg : ∀ v ∈ B, D.inDegOn (Finset.univ \ Q) v + w v + 1 ≤ 6)
    (hB_spec : IsBarrierBCopy D w B) :
    let F := Finset.univ \ D.closedIn Q
    let T := F.filter (fun v => 0 < w v)
    ∃ TB : Finset V,
      TB ⊆ B ∧ D.asym.IsAcyclic TB ∧
      B.card = 3 ∧ (∀ v ∈ B, w v = 4) ∧
      (∀ u ∈ Finset.univ \ Q, ∀ v ∈ B, D.adj u v → u ∈ B) ∧
      (∀ S : Finset V, D.IsIndep S → TB ⊆ D.closedIn S →
        6 ≤ ∑ v ∈ B ∩ D.closedIn S, (w v - 1) ∧ 1 ≤ (B ∩ D.inNbrsSet S).card) ∧
      (∀ R₀ : Finset V, R₀ ⊆ F → D.IsIndep R₀ → TB ⊆ D.closedInOn F R₀ →
        6 ≤ ∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) ∧
        1 ≤ (B ∩ D.inNbrsOnSet F R₀).card ∧
        ((B ∩ D.inNbrsOnSet F R₀).card = 1 → 1 ≤ (B ∩ D.inNbrsOnSet F (R₀ ∩ T)).card)) := by
  intro F T
  obtain ⟨f, hfinj, hBeq, hfw, hfadj⟩ := hB_spec
  have hB_w : ∀ v ∈ B, w v = 4 := fun v hv => by
    rw [hBeq] at hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfw i
  have hB_sub_T : B ⊆ T := fun v hv => Finset.mem_filter.mpr
    ⟨hB_sub_F hv, by have := hB_w v hv; omega⟩
  have hB_disj_Q : Disjoint B Q := Finset.disjoint_left.mpr fun v hvB hvQ =>
    (Finset.mem_sdiff.mp (hB_sub_F hvB)).2 (D.mem_closedIn.mpr (Or.inl hvQ))
  have hB_card : B.card = 3 := by
    rw [hBeq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hpred_uniq : ∀ i : Fin 3, ∀ u ∈ Finset.univ \ Q, D.adj u (f i) →
      u = f ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩ := by
    intro i u huNQ huadj
    let p : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    have hpadj : D.adj (f p) (f i) := by
      have h := hfadj p
      have hidx : (⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = i := by
        apply Fin.ext; dsimp only [p]; omega
      rwa [hidx] at h
    have hfpNQ : f p ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hB_disj_Q (hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ p))⟩
    have h1 : D.inDegOn (Finset.univ \ Q) (f i) ≤ 1 := by
      have := hB_inDeg (f i) (hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      have := hfw i; omega
    by_contra hne
    have hsub : ({u, f p} : Finset V) ⊆ D.inNbrsOn (Finset.univ \ Q) (f i) := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact D.mem_inNbrsOn.mpr ⟨huNQ, huadj⟩
      · rw [Finset.mem_singleton.mp hz']; exact D.mem_inNbrsOn.mpr ⟨hfpNQ, hpadj⟩
    have h2 : 2 ≤ D.inDegOn (Finset.univ \ Q) (f i) :=
      (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    omega
  have hno_ext : ∀ u ∈ Finset.univ \ Q, ∀ v ∈ B, D.adj u v → u ∈ B := by
    intro u huNQ v hvB huv
    rw [hBeq] at hvB; rcases Finset.mem_image.mp hvB with ⟨i, _, rfl⟩
    rw [hpred_uniq i u huNQ huv, hBeq]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  let TB : Finset V := {f 0, f 1}
  have hTB_sub : TB ⊆ B := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0)
    · rw [Finset.mem_singleton.mp hz']; exact hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 1)
  have h01_ne : f 0 ≠ f 1 := fun h => by have := hfinj h; simp at this
  have hnot10 : ¬ D.adj (f 1) (f 0) := fun h => by
    have hf1NQ : f 1 ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hB_disj_Q (hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 1))⟩
    have heq := hpred_uniq 0 (f 1) hf1NQ h
    have := hfinj heq; simp at this
  have hTB_acyc : D.asym.IsAcyclic TB := by
    have h1 : D.asym.IsAcyclic {f 1} := D.asym.isAcyclic_of_isIndep (fun a ha b hb hadj => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hadj; exact D.asym.loopless _ hadj)
    exact D.asym.isAcyclic_insert_of_no_in h1 fun u hu hadj => by
      rw [Finset.mem_singleton.mp hu] at hadj; exact hnot10 hadj.1
  have hB_tourn : ∀ i j : Fin 3, i ≠ j → D.adj (f i) (f j) ∨ D.adj (f j) (f i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Or.inl (hfadj 0)
    · exact Or.inr (hfadj 2)
    · exact Or.inr (hfadj 0)
    · exact Or.inl (hfadj 1)
    · exact Or.inl (hfadj 2)
    · exact Or.inr (hfadj 1)
  have hB_ind_le1 : ∀ S : Finset V, D.IsIndep S → (B ∩ S).card ≤ 1 := fun S hSind =>
    Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have haB := (Finset.mem_inter.mp ha).1; have hbB := (Finset.mem_inter.mp hb).1
      rw [hBeq] at haB hbB
      rcases Finset.mem_image.mp haB with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hbB with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (congrArg f h)
      rcases hB_tourn i j hij with h | h
      · exact hSind _ (Finset.mem_inter.mp ha).2 _ (Finset.mem_inter.mp hb).2 h
      · exact hSind _ (Finset.mem_inter.mp hb).2 _ (Finset.mem_inter.mp ha).2 h
  refine ⟨TB, hTB_sub, hTB_acyc, hB_card, hB_w, hno_ext, ?_, ?_⟩
  · intro S hSind hTBcov
    have hsub2 : TB ⊆ B ∩ D.closedIn S := fun z hz => Finset.mem_inter.mpr ⟨hTB_sub hz, hTBcov hz⟩
    have hcl_ge2 : 2 ≤ (B ∩ D.closedIn S).card := (Finset.card_pair h01_ne).symm ▸ Finset.card_le_card hsub2
    have hE : 6 ≤ ∑ v ∈ B ∩ D.closedIn S, (w v - 1) := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 3 by have := hB_w v (Finset.mem_inter.mp hv).1; omega]
      rw [Finset.sum_const, smul_eq_mul]; omega
    have hcl_eq : (B ∩ D.closedIn S).card = (B ∩ S).card + (B ∩ D.inNbrsSet S).card := by
      have hu : B ∩ D.closedIn S = (B ∩ S) ∪ (B ∩ D.inNbrsSet S) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, D.mem_closedIn,
          HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨h1, Or.inr h2⟩
      have hd : Disjoint (B ∩ S) (B ∩ D.inNbrsSet S) := Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨s, hs, hzs⟩
        exact hSind z (Finset.mem_inter.mp h1).2 s hs hzs
      rw [hu, Finset.card_union_of_disjoint hd]
    have hle1 := hB_ind_le1 S hSind
    exact ⟨hE, by omega⟩
  · intro R₀ hR₀F hR₀_ind hTBcov
    have hsub2 : TB ⊆ B ∩ D.closedInOn F R₀ := fun z hz => Finset.mem_inter.mpr ⟨hTB_sub hz, hTBcov hz⟩
    have hcl_ge2 : 2 ≤ (B ∩ D.closedInOn F R₀).card := (Finset.card_pair h01_ne).symm ▸ Finset.card_le_card hsub2
    have hE : 6 ≤ ∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 3 by have := hB_w v (Finset.mem_inter.mp hv).1; omega]
      rw [Finset.sum_const, smul_eq_mul]; omega
    have hcl_eq : (B ∩ D.closedInOn F R₀).card = (B ∩ R₀).card + (B ∩ D.inNbrsOnSet F R₀).card := by
      have hu : B ∩ D.closedInOn F R₀ = (B ∩ R₀) ∪ (B ∩ D.inNbrsOnSet F R₀) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, D.mem_closedInOn,
          HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        constructor
        · rintro ⟨hzB, hzF, hzR | hex⟩
          · exact Or.inl ⟨hzB, hzR⟩
          · exact Or.inr ⟨hzB, hzF, hex⟩
        · rintro (⟨hzB, hzR⟩ | ⟨hzB, hzF, hex⟩)
          · exact ⟨hzB, hR₀F hzR, Or.inl hzR⟩
          · exact ⟨hzB, hzF, Or.inr hex⟩
      have hd : Disjoint (B ∩ R₀) (B ∩ D.inNbrsOnSet F R₀) := Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hzr⟩
        exact hR₀_ind z (Finset.mem_inter.mp h1).2 r hr hzr
      rw [hu, Finset.card_union_of_disjoint hd]
    have hle1 := hB_ind_le1 R₀ hR₀_ind
    refine ⟨hE, by omega, fun hτ1 => ?_⟩
    have hBR_pos : 0 < (B ∩ R₀).card := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hBR_pos
    have hrB : r ∈ B := (Finset.mem_inter.mp hr).1
    have hrR : r ∈ R₀ := (Finset.mem_inter.mp hr).2
    rw [hBeq] at hrB; rcases Finset.mem_image.mp hrB with ⟨i, _, rfl⟩
    let p : Fin 3 := ⟨(i.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    have hpadj : D.adj (f p) (f i) := by
      have h := hfadj p
      have hidx : (⟨(p.val + 1) % 3, Nat.mod_lt _ (by omega)⟩ : Fin 3) = i := by
        apply Fin.ext; dsimp only [p]; omega
      rwa [hidx] at h
    have hfpB : f p ∈ B := hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ p)
    exact Finset.card_pos.mpr ⟨f p, Finset.mem_inter.mpr ⟨hfpB,
      Finset.mem_filter.mpr ⟨hB_sub_F hfpB, ⟨f i, Finset.mem_inter.mpr ⟨hrR, hB_sub_T (hBeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))⟩, hpadj⟩⟩⟩⟩

/-- Structural target lemma for a single Barrier C copy (`C_5(1,2)`, weight `3`): no entering arcs
from `V \ (Q ∪ C)`, and its 3-vertex DAG target `TC` forces `E_C ≥ 6`, `τ_C ≥ 2`, and
`τ_C = 2 ⇒ σ_C ≥ 2`. -/
private lemma barrierC_struct_local (D : HoleRotation.Digraph V) (Q : Finset V) (w : V → ℕ)
    {C : Finset V} (hC_sub_F : C ⊆ Finset.univ \ D.closedIn Q)
    (hC_inDeg : ∀ v ∈ C, D.inDegOn (Finset.univ \ Q) v + w v + 1 ≤ 6)
    (hC_spec : IsBarrierCCopy D w C) :
    let F := Finset.univ \ D.closedIn Q
    let T := F.filter (fun v => 0 < w v)
    ∃ TC : Finset V,
      TC ⊆ C ∧ D.asym.IsAcyclic TC ∧
      C.card = 5 ∧ (∀ v ∈ C, w v = 3) ∧
      (∀ u ∈ Finset.univ \ Q, ∀ v ∈ C, D.adj u v → u ∈ C) ∧
      (∀ S : Finset V, D.IsIndep S → TC ⊆ D.closedIn S →
        6 ≤ ∑ v ∈ C ∩ D.closedIn S, (w v - 1) ∧ 2 ≤ (C ∩ D.inNbrsSet S).card) ∧
      (∀ R₀ : Finset V, R₀ ⊆ F → D.IsIndep R₀ → TC ⊆ D.closedInOn F R₀ →
        6 ≤ ∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) ∧
        2 ≤ (C ∩ D.inNbrsOnSet F R₀).card ∧
        ((C ∩ D.inNbrsOnSet F R₀).card = 2 → 2 ≤ (C ∩ D.inNbrsOnSet F (R₀ ∩ T)).card)) := by
  intro F T
  obtain ⟨f, hfinj, hCeq, hfw, hfadj⟩ := hC_spec
  have hC_w : ∀ v ∈ C, w v = 3 := fun v hv => by
    rw [hCeq] at hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfw i
  have hC_sub_T : C ⊆ T := fun v hv => Finset.mem_filter.mpr
    ⟨hC_sub_F hv, by have := hC_w v hv; omega⟩
  have hC_disj_Q : Disjoint C Q := Finset.disjoint_left.mpr fun v hvC hvQ =>
    (Finset.mem_sdiff.mp (hC_sub_F hvC)).2 (D.mem_closedIn.mpr (Or.inl hvQ))
  have hC_card : C.card = 5 := by
    rw [hCeq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hpred_pair : ∀ i : Fin 5, ∀ u ∈ Finset.univ \ Q, D.adj u (f i) →
      u = f ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩ ∨ u = f ⟨(i.val + 4) % 5, Nat.mod_lt _ (by omega)⟩ := by
    intro i u huNQ huadj
    let p1 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    let p2 : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
    have hp1_adj : D.adj (f p1) (f i) := by
      have h := (hfadj p1).2
      have hidx : (⟨(p1.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
        apply Fin.ext; dsimp only [p1]; omega
      rwa [hidx] at h
    have hp2_adj : D.adj (f p2) (f i) := by
      have h := (hfadj p2).1
      have hidx : (⟨(p2.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
        apply Fin.ext; dsimp only [p2]; omega
      rwa [hidx] at h
    have hp12_ne : f p1 ≠ f p2 := fun h => by
      have := hfinj h; fin_cases i <;> simp [p1, p2] at this
    have hfp1NQ : f p1 ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hC_disj_Q (hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ p1))⟩
    have hfp2NQ : f p2 ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hC_disj_Q (hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ p2))⟩
    have h2 : D.inDegOn (Finset.univ \ Q) (f i) ≤ 2 := by
      have := hC_inDeg (f i) (hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
      have := hfw i; omega
    by_contra hnot; push Not at hnot
    have hsub : ({u, f p1, f p2} : Finset V) ⊆ D.inNbrsOn (Finset.univ \ Q) (f i) := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact D.mem_inNbrsOn.mpr ⟨huNQ, huadj⟩
      · rcases Finset.mem_insert.mp hz1 with rfl | hz2
        · exact D.mem_inNbrsOn.mpr ⟨hfp1NQ, hp1_adj⟩
        · rw [Finset.mem_singleton.mp hz2]; exact D.mem_inNbrsOn.mpr ⟨hfp2NQ, hp2_adj⟩
    have h3 : 3 ≤ D.inDegOn (Finset.univ \ Q) (f i) := by
      have hc : ({u, f p1, f p2} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hp12_ne]; simp [p1, p2, hnot.1, hnot.2]
      exact hc ▸ Finset.card_le_card hsub
    omega
  have hno_ext : ∀ u ∈ Finset.univ \ Q, ∀ v ∈ C, D.adj u v → u ∈ C := by
    intro u huNQ v hvC huv
    rw [hCeq] at hvC; rcases Finset.mem_image.mp hvC with ⟨i, _, rfl⟩
    rcases hpred_pair i u huNQ huv with h | h <;>
      · rw [h, hCeq]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
  let TC : Finset V := {f 0, f 1, f 2}
  have hTC_sub : TC ⊆ C := by
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
    · exact hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0)
    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
      · exact hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 1)
      · rw [Finset.mem_singleton.mp hz2]; exact hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ 2)
  have hTC_card : TC.card = 3 := by
    have h01 : f 0 ≠ f 1 := fun h => by have := hfinj h; simp at this
    have h02 : f 0 ≠ f 2 := fun h => by have := hfinj h; simp at this
    have h12 : f 1 ≠ f 2 := fun h => by have := hfinj h; simp at this
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
  have hno_back : ∀ i j : Fin 5, i.val < 3 → j.val < 3 → j.val < i.val → ¬ D.adj (f i) (f j) := by
    intro i j hi hj hji hadj
    have hfiNQ : f i ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      Finset.disjoint_left.mp hC_disj_Q (hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
    rcases hpred_pair j (f i) hfiNQ hadj with h | h <;>
      · have := hfinj h; fin_cases i <;> fin_cases j <;> simp at hi hj hji this
  have hTC_acyc : D.asym.IsAcyclic TC := by
    have h2 : D.asym.IsAcyclic {f 2} := D.asym.isAcyclic_of_isIndep (fun a ha b hb hadj => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hadj; exact D.asym.loopless _ hadj)
    have h12 : D.asym.IsAcyclic ({f 1, f 2} : Finset V) :=
      D.asym.isAcyclic_insert_of_no_in h2 fun u hu hadj => by
        rw [Finset.mem_singleton.mp hu] at hadj; exact hno_back 2 1 (by decide) (by decide) (by decide) hadj.1
    exact D.asym.isAcyclic_insert_of_no_in h12 fun u hu hadj => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hno_back 1 0 (by decide) (by decide) (by decide) hadj.1
      · rw [Finset.mem_singleton.mp hu'] at hadj; exact hno_back 2 0 (by decide) (by decide) (by decide) hadj.1
  have hC_tourn : ∀ i j : Fin 5, i ≠ j → D.adj (f i) (f j) ∨ D.adj (f j) (f i) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact Or.inl (hfadj 0).1
    · exact Or.inl (hfadj 0).2
    · exact Or.inr (hfadj 3).2
    · exact Or.inr (hfadj 4).1
    · exact Or.inr (hfadj 0).1
    · exact Or.inl (hfadj 1).1
    · exact Or.inl (hfadj 1).2
    · exact Or.inr (hfadj 4).2
    · exact Or.inr (hfadj 0).2
    · exact Or.inr (hfadj 1).1
    · exact Or.inl (hfadj 2).1
    · exact Or.inl (hfadj 2).2
    · exact Or.inl (hfadj 3).2
    · exact Or.inr (hfadj 1).2
    · exact Or.inr (hfadj 2).1
    · exact Or.inl (hfadj 3).1
    · exact Or.inl (hfadj 4).1
    · exact Or.inl (hfadj 4).2
    · exact Or.inr (hfadj 2).2
    · exact Or.inr (hfadj 3).1
  have hC_ind_le1 : ∀ S : Finset V, D.IsIndep S → (C ∩ S).card ≤ 1 := fun S hSind =>
    Finset.card_le_one.mpr fun a ha b hb => by
      by_contra hne
      have haC := (Finset.mem_inter.mp ha).1; have hbC := (Finset.mem_inter.mp hb).1
      rw [hCeq] at haC hbC
      rcases Finset.mem_image.mp haC with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hbC with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hne (congrArg f h)
      rcases hC_tourn i j hij with h | h
      · exact hSind _ (Finset.mem_inter.mp ha).2 _ (Finset.mem_inter.mp hb).2 h
      · exact hSind _ (Finset.mem_inter.mp hb).2 _ (Finset.mem_inter.mp ha).2 h
  refine ⟨TC, hTC_sub, hTC_acyc, hC_card, hC_w, hno_ext, ?_, ?_⟩
  · intro S hSind hTCcov
    have hsub3 : TC ⊆ C ∩ D.closedIn S := fun z hz => Finset.mem_inter.mpr ⟨hTC_sub hz, hTCcov hz⟩
    have hcl_ge3 : 3 ≤ (C ∩ D.closedIn S).card := hTC_card ▸ Finset.card_le_card hsub3
    have hE : 6 ≤ ∑ v ∈ C ∩ D.closedIn S, (w v - 1) := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := hC_w v (Finset.mem_inter.mp hv).1; omega]
      rw [Finset.sum_const, smul_eq_mul]; omega
    have hcl_eq : (C ∩ D.closedIn S).card = (C ∩ S).card + (C ∩ D.inNbrsSet S).card := by
      have hu : C ∩ D.closedIn S = (C ∩ S) ∪ (C ∩ D.inNbrsSet S) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, D.mem_closedIn,
          HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨h1, Or.inr h2⟩
      have hd : Disjoint (C ∩ S) (C ∩ D.inNbrsSet S) := Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨s, hs, hzs⟩
        exact hSind z (Finset.mem_inter.mp h1).2 s hs hzs
      rw [hu, Finset.card_union_of_disjoint hd]
    have hle1 := hC_ind_le1 S hSind
    exact ⟨hE, by omega⟩
  · intro R₀ hR₀F hR₀_ind hTCcov
    have hsub3 : TC ⊆ C ∩ D.closedInOn F R₀ := fun z hz => Finset.mem_inter.mpr ⟨hTC_sub hz, hTCcov hz⟩
    have hcl_ge3 : 3 ≤ (C ∩ D.closedInOn F R₀).card := hTC_card ▸ Finset.card_le_card hsub3
    have hE : 6 ≤ ∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) := by
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := hC_w v (Finset.mem_inter.mp hv).1; omega]
      rw [Finset.sum_const, smul_eq_mul]; omega
    have hcl_eq : (C ∩ D.closedInOn F R₀).card = (C ∩ R₀).card + (C ∩ D.inNbrsOnSet F R₀).card := by
      have hu : C ∩ D.closedInOn F R₀ = (C ∩ R₀) ∪ (C ∩ D.inNbrsOnSet F R₀) := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union, D.mem_closedInOn,
          HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter]
        constructor
        · rintro ⟨hzC, hzF, hzR | hex⟩
          · exact Or.inl ⟨hzC, hzR⟩
          · exact Or.inr ⟨hzC, hzF, hex⟩
        · rintro (⟨hzC, hzR⟩ | ⟨hzC, hzF, hex⟩)
          · exact ⟨hzC, hR₀F hzR, Or.inl hzR⟩
          · exact ⟨hzC, hzF, Or.inr hex⟩
      have hd : Disjoint (C ∩ R₀) (C ∩ D.inNbrsOnSet F R₀) := Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hzr⟩
        exact hR₀_ind z (Finset.mem_inter.mp h1).2 r hr hzr
      rw [hu, Finset.card_union_of_disjoint hd]
    have hle1 := hC_ind_le1 R₀ hR₀_ind
    refine ⟨hE, by omega, fun hτ2 => ?_⟩
    have hCR_pos : 0 < (C ∩ R₀).card := by omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hCR_pos
    have hrC : r ∈ C := (Finset.mem_inter.mp hr).1
    have hrR : r ∈ R₀ := (Finset.mem_inter.mp hr).2
    rw [hCeq] at hrC; rcases Finset.mem_image.mp hrC with ⟨i, _, rfl⟩
    let p1 : Fin 5 := ⟨(i.val + 3) % 5, Nat.mod_lt _ (by omega)⟩
    let p2 : Fin 5 := ⟨(i.val + 4) % 5, Nat.mod_lt _ (by omega)⟩
    have hp1_adj : D.adj (f p1) (f i) := by
      have h := (hfadj p1).2
      have hidx : (⟨(p1.val + 2) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
        apply Fin.ext; dsimp only [p1]; omega
      rwa [hidx] at h
    have hp2_adj : D.adj (f p2) (f i) := by
      have h := (hfadj p2).1
      have hidx : (⟨(p2.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i := by
        apply Fin.ext; dsimp only [p2]; omega
      rwa [hidx] at h
    have hp12_ne : f p1 ≠ f p2 := fun h => by
      have := hfinj h; fin_cases i <;> simp [p1, p2] at this
    have hfiT : f i ∈ T := hC_sub_T (hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ i))
    have hsub : ({f p1, f p2} : Finset V) ⊆ C ∩ D.inNbrsOnSet F (R₀ ∩ T) := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · have hzC : f p1 ∈ C := hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ p1)
        exact Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨hC_sub_F hzC, ⟨f i, Finset.mem_inter.mpr ⟨hrR, hfiT⟩, hp1_adj⟩⟩⟩
      · rw [Finset.mem_singleton.mp hz']
        have hzC : f p2 ∈ C := hCeq ▸ Finset.mem_image_of_mem f (Finset.mem_univ p2)
        exact Finset.mem_inter.mpr ⟨hzC, Finset.mem_filter.mpr ⟨hC_sub_F hzC, ⟨f i, Finset.mem_inter.mpr ⟨hrR, hfiT⟩, hp2_adj⟩⟩⟩
    exact (Finset.card_pair hp12_ne).symm ▸ Finset.card_le_card hsub

/-- **Theorem 4 (HEADLINE, `HoleRotation.Digraph` Form — Global Reselection for Arbitrary Mixtures
of Barrier B & C Copies with Lower-Degree Remainder `H₀`):**
At `Δ⁻(D) ≤ 6` (arbitrary digons, arbitrary structure in `A`), if some minimum-QK decomposition has
heavy set `H` splitting into pairwise disjoint Barrier B copies (`C_3`, weight 4), Barrier C copies
(`C_5(1,2)`, weight 3), and a remainder `H₀` satisfying `d⁻_{D^a[H₀]}(v) + w(v) ≤ 4`, then
`2 * Q.card ≤ Fintype.card V`! -/
theorem deltaIn_le_six_mixed_barriers_BC_hr (D : HoleRotation.Digraph V)
    (_hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6)
    {Q P : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card)
    (hP_min : IsMinimalInCover D Q P)
    {ex : V → V} (hex : ∀ x ∈ Q \ P, D.adj x (ex x) ∧ ex x ∈ Finset.univ \ D.closedIn Q)
    {Bs Cs : Finset (Finset V)}
    (hBs_sub : ∀ B ∈ Bs, B ⊆ (Finset.univ \ D.closedIn Q).filter (fun v => 2 ≤ ((Q \ P).filter (fun x => ex x = v)).card))
    (hCs_sub : ∀ C ∈ Cs, C ⊆ (Finset.univ \ D.closedIn Q).filter (fun v => 2 ≤ ((Q \ P).filter (fun x => ex x = v)).card))
    (hBs_disj : Set.PairwiseDisjoint (↑Bs : Set (Finset V)) id)
    (hCs_disj : Set.PairwiseDisjoint (↑Cs : Set (Finset V)) id)
    (hBC_disj : Disjoint (Bs.biUnion id) (Cs.biUnion id))
    (hBs_spec : ∀ B ∈ Bs, IsBarrierBCopy D (fun v => ((Q \ P).filter (fun x => ex x = v)).card) B)
    (hCs_spec : ∀ C ∈ Cs, IsBarrierCCopy D (fun v => ((Q \ P).filter (fun x => ex x = v)).card) C)
    (hH₀_deg :
      let F := Finset.univ \ D.closedIn Q
      let w : V → ℕ := fun v => ((Q \ P).filter (fun x => ex x = v)).card
      let H := F.filter (fun v => 2 ≤ w v)
      let H₀ := H \ (Bs.biUnion id ∪ Cs.biUnion id)
      ∀ v ∈ H₀, D.asym.inDegOn H₀ v + w v ≤ 4) :
    2 * Q.card ≤ Fintype.card V := by
  let A : Finset V := D.inNbrsSet Q
  let F : Finset V := Finset.univ \ D.closedIn Q
  let X : Finset V := Q \ P
  let w : V → ℕ := fun v => (X.filter (fun x => ex x = v)).card
  let T : Finset V := F.filter (fun v => 0 < w v)
  let Z : Finset V := F \ T
  let H : Finset V := F.filter (fun v => 2 ≤ w v)
  let V₁ : Finset V := F.filter (fun v => w v = 1)
  let Ball : Finset V := Bs.biUnion id
  let Call : Finset V := Cs.biUnion id
  let H₀ : Finset V := H \ (Ball ∪ Call)
  let δ : ℕ := A.card - P.card
  let y : ℕ := Z.card + δ
  let L : ℕ := ∑ v ∈ T, (w v - 1)
  obtain ⟨priv, hpriv_inj, hpriv_spec⟩ := exists_priv_of_isMinimalInCover D hP_min
  have hPQ : P ⊆ Q := hP_min.1
  have hPA : D.inNbrsSet P = A := hP_min.2.1
  have hP_le_A : P.card ≤ A.card := by
    have hsub : P.image priv ⊆ A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩; exact (hpriv_spec p hp).1
    rw [← Finset.card_image_of_injOn hpriv_inj]; exact Finset.card_le_card hsub
  have hdisj_QA : Disjoint Q A := Finset.disjoint_left.mpr fun q hqQ hqA => by
    rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩; exact hQ.2.1 q hqQ q' hq'Q hqq'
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
  -- Equation `(1)`: `|V| + L = 2 * |Q| + y`.
  have hEq1 : Fintype.card V + L = 2 * Q.card + y := by
    have hsum_w_T : ∑ v ∈ T, w v = X.card := by
      have hpart : T.biUnion (fun v => X.filter (fun x => ex x = v)) = X := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, T]
        exact ⟨fun ⟨_, _, hxX, _⟩ => hxX, fun hxX =>
          ⟨ex x, ⟨(hex x hxX).2, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, rfl⟩⟩⟩, hxX, rfl⟩⟩
      have hd : Set.PairwiseDisjoint (↑T : Set V) (fun v => X.filter (fun x => ex x = v)) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      dsimp only [w]; rw [← Finset.card_biUnion hd, hpart]
    have hX_split : L + T.card = X.card := by
      have h1 : ∑ v ∈ T, (w v - 1) + ∑ _v ∈ T, 1 = ∑ v ∈ T, w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hvT => ?_
        have hw1 : 1 ≤ w v := (Finset.mem_filter.mp hvT).2; omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, hsum_w_T] at h1; exact h1
    have hQ_split : Q.card = P.card + X.card := by
      have h1 := Finset.card_sdiff_of_subset hPQ; have h2 := Finset.card_le_card hPQ; dsimp only [X]; omega
    have hF_split : F.card = T.card + Z.card := by
      have hTF : T ⊆ F := Finset.filter_subset _ F
      have h1 := Finset.card_sdiff_of_subset hTF; have h2 := Finset.card_le_card hTF; dsimp only [Z]; omega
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
  -- Extra predecessor from `P` for every heavy vertex `v ∈ H`, giving `inDegOn (V \ Q) v + w v + 1 ≤ 6`.
  have hExtraPred : ∀ v ∈ H, ∃ p ∈ P, D.adj p v := by
    intro v hvH
    have hvF : v ∈ F := (Finset.mem_filter.mp hvH).1
    have hw2 : 2 ≤ w v := (Finset.mem_filter.mp hvH).2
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
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hxv ▸ (hex x hxX).1⟩
      exact hw2.trans (Finset.card_le_card hsub)
    have hQ_part : (Q.filter (fun q => ¬ D.adj q v)).card + (Q.filter (fun q => D.adj q v)).card = Q.card := by
      have hd' : Disjoint (Q.filter (fun q => ¬ D.adj q v)) (Q.filter (fun q => D.adj q v)) :=
        Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd']
      congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : D.adj q v <;> simp [h]
    have hQ'_card : Q'.card ≤ (Q.filter (fun q => ¬ D.adj q v)).card + 1 := Finset.card_insert_le _ _
    have hle := hQ_min Q' hQ'_qk; omega
  have hH_inDeg_outside_Q : ∀ v ∈ H, D.inDegOn (Finset.univ \ Q) v + w v + 1 ≤ 6 := by
    intro v hvH
    obtain ⟨p, hpP, hpv⟩ := hExtraPred v hvH
    let Xv : Finset V := X.filter (fun x => ex x = v)
    have hsub : D.inNbrsOn (Finset.univ \ Q) v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
      rcases Finset.mem_union.mp hu with huN | huQ
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huN).2⟩
      · rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
        · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ (hex u (Finset.mem_filter.mp huX).1).1⟩
    have hdisj : Disjoint (D.inNbrsOn (Finset.univ \ Q) v) (insert p Xv) :=
      Finset.disjoint_left.mpr fun u huN huQ => by
        have huNotQ : u ∉ Q := (Finset.mem_sdiff.mp (D.mem_inNbrsOn.mp huN).1).2
        rcases Finset.mem_insert.mp huQ with rfl | huX
        · exact huNotQ (hPQ hpP)
        · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
    have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
    have hΔv : (D.inNbrs v).card ≤ 6 := hΔ v
    unfold HoleRotation.Digraph.inDegOn; dsimp only [w, Xv] at hcard ⊢; omega
  -- Structural facts for Barrier B copies and Barrier C copies (zero entering arcs from `V \ (Q ∪ copy)`!).
  have hB_struct : ∀ B ∈ Bs, ∃ TB : Finset V,
      TB ⊆ B ∧ D.asym.IsAcyclic TB ∧
      B.card = 3 ∧ (∀ v ∈ B, w v = 4) ∧
      (∀ u ∈ Finset.univ \ Q, ∀ v ∈ B, D.adj u v → u ∈ B) ∧
      (∀ S : Finset V, D.IsIndep S → TB ⊆ D.closedIn S →
        6 ≤ ∑ v ∈ B ∩ D.closedIn S, (w v - 1) ∧ 1 ≤ (B ∩ D.inNbrsSet S).card) ∧
      (∀ R₀ : Finset V, R₀ ⊆ F → D.IsIndep R₀ → TB ⊆ D.closedInOn F R₀ →
        6 ≤ ∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) ∧
        1 ≤ (B ∩ D.inNbrsOnSet F R₀).card ∧
        ((B ∩ D.inNbrsOnSet F R₀).card = 1 → 1 ≤ (B ∩ D.inNbrsOnSet F (R₀ ∩ T)).card)) :=
    fun B hB => barrierB_struct_local D Q w ((hBs_sub B hB).trans (Finset.filter_subset _ F))
      (fun v hv => hH_inDeg_outside_Q v (hBs_sub B hB hv)) (hBs_spec B hB)
  have hC_struct : ∀ C ∈ Cs, ∃ TC : Finset V,
      TC ⊆ C ∧ D.asym.IsAcyclic TC ∧
      C.card = 5 ∧ (∀ v ∈ C, w v = 3) ∧
      (∀ u ∈ Finset.univ \ Q, ∀ v ∈ C, D.adj u v → u ∈ C) ∧
      (∀ S : Finset V, D.IsIndep S → TC ⊆ D.closedIn S →
        6 ≤ ∑ v ∈ C ∩ D.closedIn S, (w v - 1) ∧ 2 ≤ (C ∩ D.inNbrsSet S).card) ∧
      (∀ R₀ : Finset V, R₀ ⊆ F → D.IsIndep R₀ → TC ⊆ D.closedInOn F R₀ →
        6 ≤ ∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) ∧
        2 ≤ (C ∩ D.inNbrsOnSet F R₀).card ∧
        ((C ∩ D.inNbrsOnSet F R₀).card = 2 → 2 ≤ (C ∩ D.inNbrsOnSet F (R₀ ∩ T)).card)) :=
    fun C hC => barrierC_struct_local D Q w ((hCs_sub C hC).trans (Finset.filter_subset _ F))
      (fun v hv => hH_inDeg_outside_Q v (hCs_sub C hC hv)) (hCs_spec C hC)
  -- Choose targets `TB B` and `TC C` on all copies, combine with `heavy_target_on_subset` on `H₀`.
  let TB_of (B : Finset V) : Finset V := if hB : B ∈ Bs then (hB_struct B hB).choose else ∅
  let TC_of (C : Finset V) : Finset V := if hC : C ∈ Cs then (hC_struct C hC).choose else ∅
  let TBC : Finset V := Bs.biUnion TB_of ∪ Cs.biUnion TC_of
  have hBall_sub_H : Ball ⊆ H := Finset.biUnion_subset.mpr hBs_sub
  have hCall_sub_H : Call ⊆ H := Finset.biUnion_subset.mpr hCs_sub
  have hTBC_sub : TBC ⊆ Ball ∪ Call := Finset.union_subset
    (Finset.biUnion_subset.mpr fun B hB => by
      have hsub : TB_of B ⊆ B := by simp only [TB_of, hB, ↓reduceDIte]; exact (hB_struct B hB).choose_spec.1
      exact hsub.trans ((Finset.subset_biUnion_of_mem id hB).trans Finset.subset_union_left))
    (Finset.biUnion_subset.mpr fun C hC => by
      have hsub : TC_of C ⊆ C := by simp only [TC_of, hC, ↓reduceDIte]; exact (hC_struct C hC).choose_spec.1
      exact hsub.trans ((Finset.subset_biUnion_of_mem id hC).trans Finset.subset_union_right))
  have hTBC_acyc : D.asym.IsAcyclic TBC := by
    have hTB_acyc : ∀ S : Finset (Finset V), S ⊆ Bs → D.asym.IsAcyclic (S.biUnion TB_of) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simpa using D.asym.isAcyclic_empty
      | @insert B S' hBnot ih =>
        intro hSsub
        rw [Finset.biUnion_insert]
        have hB : B ∈ Bs := hSsub (Finset.mem_insert_self B S')
        have hS' : S' ⊆ Bs := (Finset.subset_insert B S').trans hSsub
        have h1 : D.asym.IsAcyclic (TB_of B) := by
          simp only [TB_of, hB, ↓reduceDIte]; exact (hB_struct B hB).choose_spec.2.1
        refine isAcyclic_union_of_no_back_arcs_local D.asym h1 (ih hS') fun b hb a ha hadj => ?_
        rcases Finset.mem_biUnion.mp hb with ⟨B', hB'S', hbTB'⟩
        have hB' : B' ∈ Bs := hS' hB'S'
        have hbB' : b ∈ B' := by
          have hs : TB_of B' ⊆ B' := by simp only [TB_of, hB', ↓reduceDIte]; exact (hB_struct B' hB').choose_spec.1
          exact hs hbTB'
        have haB : a ∈ B := by
          have hs : TB_of B ⊆ B := by simp only [TB_of, hB, ↓reduceDIte]; exact (hB_struct B hB).choose_spec.1
          exact hs ha
        have hbNQ : b ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hbQ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hBs_sub B' hB' hbB')).1).2
            (D.mem_closedIn.mpr (Or.inl hbQ))⟩
        have hbB : b ∈ B := (hB_struct B hB).choose_spec.2.2.2.2.1 b hbNQ a haB hadj.1
        exact Finset.disjoint_left.mp (hBs_disj hB' hB (fun h => hBnot (h ▸ hB'S'))) hbB' hbB
    have hTC_acyc : ∀ S : Finset (Finset V), S ⊆ Cs → D.asym.IsAcyclic (S.biUnion TC_of) := by
      intro S; induction S using Finset.induction_on with
      | empty => intro _; simpa using D.asym.isAcyclic_empty
      | @insert C S' hCnot ih =>
        intro hSsub
        rw [Finset.biUnion_insert]
        have hC : C ∈ Cs := hSsub (Finset.mem_insert_self C S')
        have hS' : S' ⊆ Cs := (Finset.subset_insert C S').trans hSsub
        have h1 : D.asym.IsAcyclic (TC_of C) := by
          simp only [TC_of, hC, ↓reduceDIte]; exact (hC_struct C hC).choose_spec.2.1
        refine isAcyclic_union_of_no_back_arcs_local D.asym h1 (ih hS') fun b hb a ha hadj => ?_
        rcases Finset.mem_biUnion.mp hb with ⟨C', hC'S', hbTC'⟩
        have hC' : C' ∈ Cs := hS' hC'S'
        have hbC' : b ∈ C' := by
          have hs : TC_of C' ⊆ C' := by simp only [TC_of, hC', ↓reduceDIte]; exact (hC_struct C' hC').choose_spec.1
          exact hs hbTC'
        have haC : a ∈ C := by
          have hs : TC_of C ⊆ C := by simp only [TC_of, hC, ↓reduceDIte]; exact (hC_struct C hC).choose_spec.1
          exact hs ha
        have hbNQ : b ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hbQ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hCs_sub C' hC' hbC')).1).2
            (D.mem_closedIn.mpr (Or.inl hbQ))⟩
        have hbC : b ∈ C := (hC_struct C hC).choose_spec.2.2.2.2.1 b hbNQ a haC hadj.1
        exact Finset.disjoint_left.mp (hCs_disj hC' hC (fun h => hCnot (h ▸ hC'S'))) hbC' hbC
    refine isAcyclic_union_of_no_back_arcs_local D.asym (hTB_acyc Bs Finset.Subset.rfl)
      (hTC_acyc Cs Finset.Subset.rfl) fun b hb a ha hadj => ?_
    rcases Finset.mem_biUnion.mp ha with ⟨B, hB, haTB⟩
    rcases Finset.mem_biUnion.mp hb with ⟨C, hC, hbTC⟩
    have haB : a ∈ B := by
      have hs : TB_of B ⊆ B := by simp only [TB_of, hB, ↓reduceDIte]; exact (hB_struct B hB).choose_spec.1
      exact hs haTB
    have hbC : b ∈ C := by
      have hs : TC_of C ⊆ C := by simp only [TC_of, hC, ↓reduceDIte]; exact (hC_struct C hC).choose_spec.1
      exact hs hbTC
    have hbNQ : b ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hbQ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hCs_sub C hC hbC)).1).2
        (D.mem_closedIn.mpr (Or.inl hbQ))⟩
    have hbB : b ∈ B := (hB_struct B hB).choose_spec.2.2.2.2.1 b hbNQ a haB hadj.1
    exact Finset.disjoint_left.mp hBC_disj (Finset.mem_biUnion.mpr ⟨B, hB, hbB⟩)
      (Finset.mem_biUnion.mpr ⟨C, hC, hbC⟩)
  have hno_into_BC : ∀ u ∈ Finset.univ \ Q, u ∉ Ball ∪ Call → ∀ v ∈ Ball ∪ Call, ¬ D.adj u v := by
    intro u huNQ huNotBC v hvBC huv
    rcases Finset.mem_union.mp hvBC with hvB | hvC
    · rcases Finset.mem_biUnion.mp hvB with ⟨B, hB, hvB'⟩
      have huB := (hB_struct B hB).choose_spec.2.2.2.2.1 u huNQ v hvB' huv
      exact huNotBC (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨B, hB, huB⟩))
    · rcases Finset.mem_biUnion.mp hvC with ⟨C, hC, hvC'⟩
      have huC := (hC_struct C hC).choose_spec.2.2.2.2.1 u huNQ v hvC' huv
      exact huNotBC (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, huC⟩))
  -- Heavy target lemma on `H₀`.
  obtain ⟨N, orbits, K_H₀, W₃, r, hN_sub_H₀, horbits_spec, horbits_disj, hdisj_NO, hunion_NO,
      hW₃_sub_N, _, h4r_le_W₃, hK_H₀_sub, hK_H₀_acyc, hN_guar, hO_guar, hO3_guar⟩ :=
    heavy_target_on_subset D w H₀
      (fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2) hH₀_deg
  -- Combine `K_H₀` and `TBC` into an asymmetric DAG target inside `F`, and hit it by `R₀`!
  have hKR₀_acyc : D.asym.IsAcyclic (TBC ∪ K_H₀) := by
    refine isAcyclic_union_of_no_back_arcs_local D.asym hTBC_acyc hK_H₀_acyc fun b hb a ha hadj => ?_
    have hbH₀ : b ∈ H₀ := hK_H₀_sub hb
    have hbNQ : b ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
      fun hbQ => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbH₀).1).1).2
        (D.mem_closedIn.mpr (Or.inl hbQ))⟩
    exact hno_into_BC b hbNQ (Finset.mem_sdiff.mp hbH₀).2 a (hTBC_sub ha) hadj.1
  have hKR₀_sub_F : TBC ∪ K_H₀ ⊆ F := Finset.union_subset
    (hTBC_sub.trans (Finset.union_subset (hBall_sub_H.trans (Finset.filter_subset _ F))
      (hCall_sub_H.trans (Finset.filter_subset _ F))))
    (hK_H₀_sub.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ F)))
  obtain ⟨R₀, hR₀, hKR₀_cov⟩ := IndegreeFive.target_lemma_on_asym_acyclic D F (TBC ∪ K_H₀) hKR₀_sub_F hKR₀_acyc
  -- Apply `protected_image_bound` to `R₀`.
  obtain ⟨J, wit, hJ_sub, hwit_inj, hwit_spec, hEq3, hEq4⟩ :=
    protected_image_bound D hQ hQ_min hPQ hPA hpriv_inj
      (fun p hp => ⟨(hpriv_spec p hp).1, (hpriv_spec p hp).2.1⟩) hex hR₀
  let D₀ : Finset V := T ∩ D.closedInOn F R₀
  let E : ℕ := ∑ v ∈ D₀, (w v - 1)
  let I_R₀ : Finset V := T ∩ D.inNbrsOnSet F R₀
  let I_R₀T : Finset V := T ∩ D.inNbrsOnSet F (R₀ ∩ T)
  let τ : ℕ := I_R₀.card
  let U₀ : Finset V := P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
  let Dis₀ : Finset V := A.filter (fun a => ∀ p ∈ P \ U₀, ¬ D.adj a p)
  let Bad : Finset V := Dis₀.filter (fun a => ∃ r ∈ R₀, D.adj a r)
  let Good : Finset V := Dis₀ \ Bad
  let W : Finset V := ((Z ∩ R₀) \ J).filter (fun r => ∃ a ∈ Good, D.adj r a)
  -- Assign one good disabled successor `g(x) ∈ Good` to each `x ∈ W`.
  let g : V → V := fun x => if hx : x ∈ W then (Finset.mem_filter.mp hx).2.choose else x
  have hg_spec : ∀ x ∈ W, g x ∈ Good ∧ D.adj x (g x) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]; exact (Finset.mem_filter.mp hx).2.choose_spec
  let fa (a : V) : ℕ := (W.filter (fun x => g x = a)).card
  let A₃ : Finset V := Good.filter (fun a => 3 ≤ fa a)
  have hsum_fa : ∑ a ∈ Good, fa a = W.card := by
    have hpart : Good.biUnion (fun a => W.filter (fun x => g x = a)) = W := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hxW, _⟩ => hxW, fun hxW => ⟨g x, (hg_spec x hxW).1, hxW, rfl⟩⟩
    have hd : Set.PairwiseDisjoint (↑Good : Set V) (fun a => W.filter (fun x => g x = a)) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    dsimp only [fa]; rw [← Finset.card_biUnion hd, hpart]
  -- Build Theorem 3 degree-sensitive KP law on `U_samp := A₃ ∪ H₀`!
  let Usamp : Finset V := A₃ ∪ H₀
  have hW_disj_Usamp : Disjoint W Usamp := Finset.disjoint_left.mpr fun x hxW hxU => by
    have hxZ : x ∈ Z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
    have hxF : x ∈ F := (Finset.mem_sdiff.mp hxZ).1
    have hxNotT : x ∉ T := (Finset.mem_sdiff.mp hxZ).2
    rcases Finset.mem_union.mp hxU with hxA₃ | hxH₀
    · have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxA₃).1).1).1
      rcases (Finset.mem_filter.mp hxA).2 with ⟨q, hq, hxq⟩
      exact (Finset.mem_sdiff.mp hxF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, hxq⟩))
    · exact hxNotT (Finset.mem_filter.mpr ⟨hxF, by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxH₀).1).2; omega⟩)
  have hUsamp_disj_Q : Disjoint Usamp Q := Finset.disjoint_left.mpr fun u huU huQ => by
    rcases Finset.mem_union.mp huU with huA₃ | huH₀
    · have huA : u ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA₃).1).1).1
      exact Finset.disjoint_left.mp hdisj_QA huQ huA
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp huH₀).1).1).2
        (D.mem_closedIn.mpr (Or.inl huQ))
  have hUsamp_in_A₃ : ∀ a ∈ A₃, D.inDegOn Usamp a + fa a ≤ 6 := by
    intro a haA₃
    have hsub : D.inNbrsOn Usamp a ∪ W.filter (fun x => g x = a) ⊆ D.inNbrs a := fun u hu => by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (D.mem_inNbrsOn.mp h1).2⟩
      · rcases Finset.mem_filter.mp h2 with ⟨huW, rfl⟩
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (hg_spec u huW).2⟩
    have hd : Disjoint (D.inNbrsOn Usamp a) (W.filter (fun x => g x = a)) :=
      Finset.disjoint_left.mpr fun u h1 h2 =>
        Finset.disjoint_left.mp hW_disj_Usamp (Finset.mem_filter.mp h2).1 (D.mem_inNbrsOn.mp h1).1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hle
    have hΔa : (D.inNbrs a).card ≤ 6 := hΔ a
    unfold HoleRotation.Digraph.inDegOn; dsimp only [fa]; omega
  have hUsamp_in_H₀ : ∀ v ∈ H₀, D.inDegOn Usamp v + w v ≤ 5 := by
    intro v hvH₀
    have hUsamp_NQ : Usamp ⊆ Finset.univ \ Q := fun u hu =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q hu⟩
    have h1 : D.inDegOn Usamp v ≤ D.inDegOn (Finset.univ \ Q) v := D.inDegOn_mono hUsamp_NQ v
    have h2 := hH_inDeg_outside_Q v (Finset.mem_sdiff.mp hvH₀).1
    omega
  have hUsamp_in3 : ∀ u ∈ Usamp, D.inDegOn Usamp u ≤ 3 := fun u hu => by
    rcases Finset.mem_union.mp hu with huA₃ | huH₀
    · have h1 := hUsamp_in_A₃ u huA₃; have h2 : 3 ≤ fa u := (Finset.mem_filter.mp huA₃).2; omega
    · have h1 := hUsamp_in_H₀ u huH₀; have h2 : 2 ≤ w u := (Finset.mem_filter.mp (Finset.mem_sdiff.mp huH₀).1).2; omega
  obtain ⟨μ, hμ_prob, hμ_cov⟩ := inDegOn_le_three_kp_cover_seven_eighteenths D Usamp hUsamp_in3
  let KP : Finset (Finset V) := Usamp.powerset.filter D.IsKernelPerfect
  -- For EVERY `K ∈ KP`, `K ∪ TBC` is KP in `D` (since no arc goes from `K ⊆ Usamp` into `TBC ⊆ Ball ∪ Call`!).
  have hUsamp_disj_BC : Disjoint Usamp (Ball ∪ Call) := Finset.disjoint_left.mpr fun u huU huBC => by
    have huF : u ∈ F := (Finset.mem_filter.mp ((Finset.union_subset hBall_sub_H hCall_sub_H) huBC)).1
    rcases Finset.mem_union.mp huU with huA₃ | huH₀
    · have huA : u ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp huA₃).1).1).1
      rcases (Finset.mem_filter.mp huA).2 with ⟨q, hq, huq⟩
      exact (Finset.mem_sdiff.mp huF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hq, huq⟩))
    · exact (Finset.mem_sdiff.mp huH₀).2 huBC
  have hK_TBC_kp : ∀ K ∈ KP, D.IsKernelPerfect (K ∪ TBC) := by
    intro K hK
    have hK_sub : K ⊆ Usamp := Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1
    have hK_kp : D.IsKernelPerfect K := (Finset.mem_filter.mp hK).2
    have hTBC_kp : D.IsKernelPerfect TBC := D.Richardson_asym_dag_kp TBC hTBC_acyc
    refine TotalBipartite.isKernelPerfect_union_of_no_arcs_into D hK_kp hTBC_kp fun u huK v hvTBC huv => ?_
    have huU : u ∈ Usamp := hK_sub huK
    have huNQ : u ∈ Finset.univ \ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_left.mp hUsamp_disj_Q huU⟩
    exact hno_into_BC u huNQ (Finset.disjoint_left.mp hUsamp_disj_BC huU) v (hTBC_sub hvTBC) huv
  -- For each `K ∈ KP`, pick a global 2-QK `Qs K` covering `K ∪ TBC` and avoiding `I(K ∪ TBC) \ (K ∪ TBC)`.
  let Qs (K : Finset V) : Finset V :=
    if hK : K ∈ KP then (target_lemma_global_kp D (K ∪ TBC) (hK_TBC_kp K hK)).choose else Q
  have hQs_spec : ∀ K ∈ KP, D.IsQuasiKernel 2 (Qs K) ∧ K ∪ TBC ⊆ D.closedIn (Qs K) ∧
      Disjoint (Qs K) (D.inNbrsSet (K ∪ TBC) \ (K ∪ TBC)) := by
    intro K hK; simp only [Qs, hK, ↓reduceDIte]
    exact (target_lemma_global_kp D (K ∪ TBC) (hK_TBC_kp K hK)).choose_spec
  -- Partition `T` into `V₁ ⊔ N ⊔ (orbits.biUnion id) ⊔ Ball ⊔ Call`.
  have hT_sub_parts : ∀ v ∈ T, v ∈ V₁ ∨ v ∈ N ∨ v ∈ orbits.biUnion id ∨ v ∈ Ball ∨ v ∈ Call := by
    intro v hvT
    have hvF : v ∈ F := (Finset.mem_filter.mp hvT).1
    have hw1 : 0 < w v := (Finset.mem_filter.mp hvT).2
    by_cases hw2 : 2 ≤ w v
    · have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hvF, hw2⟩
      by_cases hvBC : v ∈ Ball ∪ Call
      · rcases Finset.mem_union.mp hvBC with hB | hC
        · exact Or.inr (Or.inr (Or.inr (Or.inl hB)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hC)))
      · have hvH₀ : v ∈ H₀ := Finset.mem_sdiff.mpr ⟨hvH, hvBC⟩
        rw [← hunion_NO] at hvH₀
        rcases Finset.mem_union.mp hvH₀ with hN | hO
        · exact Or.inr (Or.inl hN)
        · exact Or.inr (Or.inr (Or.inl hO))
    · exact Or.inl (Finset.mem_filter.mpr ⟨hvF, by omega⟩)
  -- Helper: allocate `J` by witness part `U ⊆ T`: `J_part U := J.filter (fun x => wit x ∈ U)`.
  let Jp (U : Finset V) : Finset V := J.filter (fun x => wit x ∈ U)
  have hJp_le : ∀ U : Finset V, U ⊆ T →
      (Jp U).card + (U ∩ D.inNbrsOnSet F (R₀ ∩ T)).card ≤ (U ∩ D.inNbrsOnSet F R₀).card := by
    intro U _
    have hsub : (Jp U).image wit ⊆ (U ∩ D.inNbrsOnSet F R₀) \ (U ∩ D.inNbrsOnSet F (R₀ ∩ T)) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxJ, hwxU⟩
      rcases Finset.mem_sdiff.mp (hwit_spec x hxJ).1 with ⟨hwI, hwNotIT⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwxU, (Finset.mem_inter.mp hwI).2⟩, fun h => hwNotIT ?_⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwI).1, (Finset.mem_inter.mp h).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn (hwit_inj.mono (Finset.filter_subset _ J)),
      Finset.card_sdiff_of_subset (Finset.inter_subset_inter_left (fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, r, hr, hzr⟩
        exact Finset.mem_filter.mpr ⟨hzF, r, (Finset.mem_inter.mp hr).1, hzr⟩))] at hle
    have hle2 : (U ∩ D.inNbrsOnSet F (R₀ ∩ T)).card ≤ (U ∩ D.inNbrsOnSet F R₀).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, r, hr, hzr⟩
        exact Finset.mem_filter.mpr ⟨hzF, r, (Finset.mem_inter.mp hr).1, hzr⟩)
    dsimp only [Jp]; omega
  have hsum_biUnion_inter : ∀ (fam : Finset (Finset V)) (S : Finset V) (fn : V → ℕ),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      ∑ v ∈ fam.biUnion id ∩ S, fn v = ∑ U ∈ fam, ∑ v ∈ U ∩ S, fn v := fun fam S fn hdisj => by
    have hbi : fam.biUnion id ∩ S = fam.biUnion (fun U => U ∩ S) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨U, hU, hzU⟩, hzS⟩ => ⟨U, hU, hzU, hzS⟩, fun ⟨U, hU, hzU, hzS⟩ => ⟨⟨U, hU, hzU⟩, hzS⟩⟩
    rw [hbi]
    exact Finset.sum_biUnion fun U₁ hU₁ U₂ hU₂ hne =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj hU₁ hU₂ hne)
  have hcard_biUnion_inter : ∀ (fam : Finset (Finset V)) (S : Finset V),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      (fam.biUnion id ∩ S).card = ∑ U ∈ fam, (U ∩ S).card := fun fam S hdisj => by
    have hbi : fam.biUnion id ∩ S = fam.biUnion (fun U => U ∩ S) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨⟨U, hU, hzU⟩, hzS⟩ => ⟨U, hU, hzU, hzS⟩, fun ⟨U, hU, hzU, hzS⟩ => ⟨⟨U, hU, hzU⟩, hzS⟩⟩
    rw [hbi]
    exact Finset.card_biUnion fun U₁ hU₁ U₂ hU₂ hne =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hdisj hU₁ hU₂ hne)
  have hcard_Jp_biUnion : ∀ (fam : Finset (Finset V)),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      (Jp (fam.biUnion id)).card = ∑ U ∈ fam, (Jp U).card := fun fam hdisj => by
    have hbi : Jp (fam.biUnion id) = fam.biUnion Jp := by
      ext x; simp only [Jp, Finset.mem_filter, Finset.mem_biUnion, id_eq]
      exact ⟨fun ⟨hxJ, U, hU, hwx⟩ => ⟨U, hU, hxJ, hwx⟩, fun ⟨U, hU, hxJ, hwx⟩ => ⟨hxJ, U, hU, hwx⟩⟩
    rw [hbi]
    exact Finset.card_biUnion fun U₁ hU₁ U₂ hU₂ hne =>
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp (hdisj hU₁ hU₂ hne) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsum_biUnion_id : ∀ (fam : Finset (Finset V)) (fn : V → ℕ),
      Set.PairwiseDisjoint (↑fam : Set (Finset V)) id →
      ∑ v ∈ fam.biUnion id, fn v = ∑ U ∈ fam, ∑ v ∈ U, fn v := fun fam fn hdisj =>
    Finset.sum_biUnion hdisj
  -- Pairwise disjointness among the 5 top-level blocks `V₁, N, Cyc₀, Ball, Call` inside `T`.
  let Cyc₀ : Finset V := orbits.biUnion id
  have hV₁_sub_T : V₁ ⊆ T := fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩
  have hH₀_sub_T : H₀ ⊆ T := fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1,
    by have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega⟩
  have hN_sub_T : N ⊆ T := hN_sub_H₀.trans hH₀_sub_T
  have hCyc₀_sub_H₀ : Cyc₀ ⊆ H₀ := Finset.biUnion_subset.mpr fun O hO => (horbits_spec O hO).1
  have hCyc₀_sub_T : Cyc₀ ⊆ T := hCyc₀_sub_H₀.trans hH₀_sub_T
  have hBall_sub_T : Ball ⊆ T := fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hBall_sub_H hv)).1,
    by have := (Finset.mem_filter.mp (hBall_sub_H hv)).2; omega⟩
  have hCall_sub_T : Call ⊆ T := fun v hv => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hCall_sub_H hv)).1,
    by have := (Finset.mem_filter.mp (hCall_sub_H hv)).2; omega⟩
  have hd_V₁H : Disjoint V₁ H := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_H₀_BC : Disjoint H₀ (Ball ∪ Call) := Finset.disjoint_sdiff.symm
  have hT_eq : T = V₁ ∪ N ∪ Cyc₀ ∪ Ball ∪ Call := by
    ext v; simp only [Finset.mem_union]
    constructor
    · intro hvT; rcases hT_sub_parts v hvT with h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((((h | h) | h) | h) | h)
      · exact hV₁_sub_T h
      · exact hN_sub_T h
      · exact hCyc₀_sub_T h
      · exact hBall_sub_T h
      · exact hCall_sub_T h
  have hd_V₁_N : Disjoint V₁ N := hd_V₁H.mono_right (hN_sub_H₀.trans Finset.sdiff_subset)
  have hd_V₁N_Cyc : Disjoint (V₁ ∪ N) Cyc₀ :=
    Finset.disjoint_union_left.mpr ⟨hd_V₁H.mono_right (hCyc₀_sub_H₀.trans Finset.sdiff_subset), hdisj_NO⟩
  have hd_V₁NC_B : Disjoint (V₁ ∪ N ∪ Cyc₀) Ball := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hd_V₁H.mono_right hBall_sub_H,
      (hd_H₀_BC.mono_left hN_sub_H₀).mono_right Finset.subset_union_left⟩,
      (hd_H₀_BC.mono_left hCyc₀_sub_H₀).mono_right Finset.subset_union_left⟩
  have hd_V₁NCB_C : Disjoint (V₁ ∪ N ∪ Cyc₀ ∪ Ball) Call := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hd_V₁H.mono_right hCall_sub_H,
        (hd_H₀_BC.mono_left hN_sub_H₀).mono_right Finset.subset_union_right⟩,
        (hd_H₀_BC.mono_left hCyc₀_sub_H₀).mono_right Finset.subset_union_right⟩,
      hBC_disj⟩
  -- For EVERY `K ∈ KP`, prove the deterministic per-`K` lower bound on `y` from `global_trim_ineq`!
  have hperK : ∀ K ∈ KP,
      ((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) +
      (7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) +
      ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) +
      ((W.filter (fun x => g x ∈ K)).card : ℝ) ≤ (y : ℝ) := by
    intro K hK
    obtain ⟨hQs_qk, hQs_cov, hQs_ext⟩ := hQs_spec K hK
    have htrim := global_trim_ineq D hQ hQ_min hPQ hpriv_inj
      (fun p hp => ⟨(hpriv_spec p hp).1, (hpriv_spec p hp).2.1⟩) hex hQs_qk
    let Dstar := T ∩ D.closedIn (Qs K)
    let Estar := ∑ v ∈ Dstar, (w v - 1)
    let τstar := (T ∩ D.inNbrsSet (Qs K)).card
    -- Split `Estar` across the 5 blocks and sub-copies:
    have hEstar_split : Estar =
        (∑ v ∈ N ∩ D.closedIn (Qs K), (w v - 1)) +
        (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1)) +
        (∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedIn (Qs K), (w v - 1)) +
        (∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedIn (Qs K), (w v - 1)) := by
      have hV₁_zero : ∑ v ∈ V₁ ∩ D.closedIn (Qs K), (w v - 1) = 0 :=
        Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
      have h1 : Dstar = (V₁ ∩ D.closedIn (Qs K)) ∪ (N ∩ D.closedIn (Qs K)) ∪
          (Cyc₀ ∩ D.closedIn (Qs K)) ∪ (Ball ∩ D.closedIn (Qs K)) ∪ (Call ∩ D.closedIn (Qs K)) := by
        dsimp only [Dstar]; rw [hT_eq]
        simp only [Finset.union_inter_distrib_right]
      have hE1 : Estar = (∑ v ∈ V₁ ∩ D.closedIn (Qs K), (w v - 1)) +
          (∑ v ∈ N ∩ D.closedIn (Qs K), (w v - 1)) +
          (∑ v ∈ Cyc₀ ∩ D.closedIn (Qs K), (w v - 1)) +
          (∑ v ∈ Ball ∩ D.closedIn (Qs K), (w v - 1)) +
          (∑ v ∈ Call ∩ D.closedIn (Qs K), (w v - 1)) := by
        dsimp only [Estar]; rw [h1]
        rw [Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NCB_C.mono Finset.inter_subset_left Finset.inter_subset_left),
          Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NC_B.mono Finset.inter_subset_left Finset.inter_subset_left),
          Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
          Finset.sum_union (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left)]
      have hOsum : ∑ v ∈ Cyc₀ ∩ D.closedIn (Qs K), (w v - 1) =
          ∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) :=
        hsum_biUnion_inter orbits _ (fun v => w v - 1) horbits_disj
      have hBsum : ∑ v ∈ Ball ∩ D.closedIn (Qs K), (w v - 1) =
          ∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedIn (Qs K), (w v - 1) :=
        hsum_biUnion_inter Bs _ (fun v => w v - 1) hBs_disj
      have hCsum : ∑ v ∈ Call ∩ D.closedIn (Qs K), (w v - 1) =
          ∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedIn (Qs K), (w v - 1) :=
        hsum_biUnion_inter Cs _ (fun v => w v - 1) hCs_disj
      rw [hE1, hV₁_zero, zero_add, hOsum, hBsum, hCsum]
    -- Split `τstar` similarly:
    have hτstar_split : τstar =
        (V₁ ∩ D.inNbrsSet (Qs K)).card + (N ∩ D.inNbrsSet (Qs K)).card +
        (∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs K)).card) +
        (∑ B ∈ Bs, (B ∩ D.inNbrsSet (Qs K)).card) +
        (∑ C ∈ Cs, (C ∩ D.inNbrsSet (Qs K)).card) := by
      have h1 : T ∩ D.inNbrsSet (Qs K) = (V₁ ∩ D.inNbrsSet (Qs K)) ∪ (N ∩ D.inNbrsSet (Qs K)) ∪
          (Cyc₀ ∩ D.inNbrsSet (Qs K)) ∪ (Ball ∩ D.inNbrsSet (Qs K)) ∪ (Call ∩ D.inNbrsSet (Qs K)) := by
        rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
      have hτ1 : τstar = (V₁ ∩ D.inNbrsSet (Qs K)).card + (N ∩ D.inNbrsSet (Qs K)).card +
          (Cyc₀ ∩ D.inNbrsSet (Qs K)).card + (Ball ∩ D.inNbrsSet (Qs K)).card + (Call ∩ D.inNbrsSet (Qs K)).card := by
        dsimp only [τstar]; rw [h1]
        rw [Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NCB_C.mono Finset.inter_subset_left Finset.inter_subset_left),
          Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NC_B.mono Finset.inter_subset_left Finset.inter_subset_left),
          Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
          Finset.card_union_of_disjoint (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left)]
      have hOc : (Cyc₀ ∩ D.inNbrsSet (Qs K)).card = ∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs K)).card :=
        hcard_biUnion_inter orbits _ horbits_disj
      have hBc : (Ball ∩ D.inNbrsSet (Qs K)).card = ∑ B ∈ Bs, (B ∩ D.inNbrsSet (Qs K)).card :=
        hcard_biUnion_inter Bs _ hBs_disj
      have hCc : (Call ∩ D.inNbrsSet (Qs K)).card = ∑ C ∈ Cs, (C ∩ D.inNbrsSet (Qs K)).card :=
        hcard_biUnion_inter Cs _ hCs_disj
      rw [hτ1, hOc, hBc, hCc]
    -- Bound 1: `K ∩ N ⊆ N ∩ D.closedIn (Qs K)`.
    have hN_le : ∑ v ∈ K ∩ N, (w v - 1) ≤ ∑ v ∈ N ∩ D.closedIn (Qs K), (w v - 1) :=
      Finset.sum_le_sum_of_subset fun v hv =>
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hQs_cov (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)⟩
    -- Bound 2: `O ∈ orbits`.
    have hO_le : ∀ O ∈ orbits,
        (if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) ≤
        ((∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsSet (Qs K)).card : ℝ) := by
      intro O hO
      have hKO_cov : K ∩ O ⊆ D.closedIn (Qs K) := fun v hv =>
        hQs_cov (Finset.mem_union_left _ (Finset.mem_inter.mp hv).1)
      split_ifs with h3
      · have h5 := hO3_guar O hO h3 K (Qs K) (Finset.mem_filter.mp hK).2 hQs_qk.2.1 hKO_cov
        have h5r : (5 : ℝ) * ((K ∩ O).card : ℝ) ≤
            2 * (((∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsSet (Qs K)).card : ℝ)) := by
          exact_mod_cast h5
        linarith
      · have h2 : 2 * (K ∩ O).card ≤ ∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) := by
          calc 2 * (K ∩ O).card = ∑ v ∈ K ∩ O, (w v - 1) := by
                rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by
                  have := (horbits_spec O hO).2.2 v (Finset.mem_inter.mp hv).2; omega]
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) :=
                Finset.sum_le_sum_of_subset fun v hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, hKO_cov hv⟩
        have h2r : (2 : ℝ) * ((K ∩ O).card : ℝ) ≤ ((∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) := by
          exact_mod_cast h2
        linarith [Nat.cast_nonneg (α := ℝ) (O ∩ D.inNbrsSet (Qs K)).card]
    -- Bound 3: `B ∈ Bs` gives `≥ 7`.
    have hB_le : 7 * Bs.card ≤ (∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedIn (Qs K), (w v - 1)) +
        ∑ B ∈ Bs, (B ∩ D.inNbrsSet (Qs K)).card := by
      rw [← Finset.sum_add_distrib]
      calc 7 * Bs.card = ∑ _B ∈ Bs, 7 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ B ∈ Bs, ((∑ v ∈ B ∩ D.closedIn (Qs K), (w v - 1)) + (B ∩ D.inNbrsSet (Qs K)).card) :=
          Finset.sum_le_sum fun B hB => by
            have hTB_cov : TB_of B ⊆ D.closedIn (Qs K) := fun z hz =>
              hQs_cov (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨B, hB, hz⟩)))
            have hsp := (hB_struct B hB).choose_spec.2.2.2.2.2.1 (Qs K) hQs_qk.2.1
              (by simpa [TB_of, hB] using hTB_cov)
            omega
    -- Bound 4: `C ∈ Cs` gives `≥ 8`.
    have hC_le : 8 * Cs.card ≤ (∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedIn (Qs K), (w v - 1)) +
        ∑ C ∈ Cs, (C ∩ D.inNbrsSet (Qs K)).card := by
      rw [← Finset.sum_add_distrib]
      calc 8 * Cs.card = ∑ _C ∈ Cs, 8 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ C ∈ Cs, ((∑ v ∈ C ∩ D.closedIn (Qs K), (w v - 1)) + (C ∩ D.inNbrsSet (Qs K)).card) :=
          Finset.sum_le_sum fun C hC => by
            have hTC_cov : TC_of C ⊆ D.closedIn (Qs K) := fun z hz =>
              hQs_cov (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hz⟩)))
            have hsp := (hC_struct C hC).choose_spec.2.2.2.2.2.1 (Qs K) hQs_qk.2.1
              (by simpa [TC_of, hC] using hTC_cov)
            omega
    -- Bound 5: `(Jp N).card + (Jp V₁).card + (W.filter (g · ∈ K)).card ≤ τ*_N + τ*_{V₁} + (Z \ Qs K).card`.
    have hJW_le : (Jp N).card + (Jp V₁).card + (W.filter (fun x => g x ∈ K)).card ≤
        (N ∩ D.inNbrsSet (Qs K)).card + (V₁ ∩ D.inNbrsSet (Qs K)).card + (Z \ Qs K).card := by
      have hJN_Q : (Jp N ∩ Qs K).card ≤ (N ∩ D.inNbrsSet (Qs K)).card := by
        have hsub : (Jp N ∩ Qs K).image wit ⊆ N ∩ D.inNbrsSet (Qs K) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJN, hxQ⟩
          rcases Finset.mem_filter.mp hxJN with ⟨hxJ, hwxN⟩
          exact Finset.mem_inter.mpr ⟨hwxN, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ).2⟩⟩⟩
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card hsub
      have hJV₁_Q : (Jp V₁ ∩ Qs K).card ≤ (V₁ ∩ D.inNbrsSet (Qs K)).card := by
        have hsub : (Jp V₁ ∩ Qs K).image wit ⊆ V₁ ∩ D.inNbrsSet (Qs K) := fun v hv => by
          rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
          rcases Finset.mem_inter.mp hx with ⟨hxJV, hxQ⟩
          rcases Finset.mem_filter.mp hxJV with ⟨hxJ, hwxV⟩
          exact Finset.mem_inter.mpr ⟨hwxV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxQ, (hwit_spec x hxJ).2⟩⟩⟩
        rw [← Finset.card_image_of_injOn (hwit_inj.mono (Finset.inter_subset_left.trans (Finset.filter_subset _ J)))]
        exact Finset.card_le_card hsub
      have hW_not_Q : W.filter (fun x => g x ∈ K) ⊆ Z \ Qs K := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxW, hgxK⟩
        have hxZ : x ∈ Z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxW).1).1).1
        refine Finset.mem_sdiff.mpr ⟨hxZ, fun hxQ => ?_⟩
        have hxNotK : x ∉ K ∪ TBC := by
          intro hmem
          rcases Finset.mem_union.mp hmem with hxK | hxTBC
          · exact Finset.disjoint_left.mp hW_disj_Usamp hxW ((Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1) hxK)
          · have hxT : x ∈ T := (Finset.union_subset hBall_sub_T hCall_sub_T) (hTBC_sub hxTBC)
            exact (Finset.mem_sdiff.mp hxZ).2 hxT
        have hxIK : x ∈ D.inNbrsSet (K ∪ TBC) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, ⟨g x, Finset.mem_union_left _ hgxK, (hg_spec x hxW).2⟩⟩
        exact Finset.disjoint_left.mp hQs_ext hxQ (Finset.mem_sdiff.mpr ⟨hxIK, hxNotK⟩)
      have hZ_sub : (Jp N \ Qs K) ∪ (Jp V₁ \ Qs K) ∪ W.filter (fun x => g x ∈ K) ⊆ Z \ Qs K :=
        Finset.union_subset
          (Finset.union_subset
            (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl)
            (Finset.sdiff_subset_sdiff ((Finset.filter_subset _ J).trans (hJ_sub.trans Finset.inter_subset_right)) Finset.Subset.rfl))
          hW_not_Q
      have hd_NV : Disjoint (Jp N \ Qs K) (Jp V₁ \ Qs K) := Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hd_V₁_N (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have hd_JW : Disjoint ((Jp N \ Qs K) ∪ (Jp V₁ \ Qs K)) (W.filter (fun x => g x ∈ K)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          have hxNotJ : x ∉ J := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
          rcases Finset.mem_union.mp h1 with hN | hV
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hN).1).1
          · exact hxNotJ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hV).1).1
      have hZ_le := Finset.card_le_card hZ_sub
      rw [Finset.card_union_of_disjoint hd_JW, Finset.card_union_of_disjoint hd_NV] at hZ_le
      have hspN := Finset.card_sdiff_add_card_inter (Jp N) (Qs K)
      have hspV := Finset.card_sdiff_add_card_inter (Jp V₁) (Qs K)
      omega
    -- Combine all 5 bounds with `htrim`!
    have hO_sum_le : (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) ≤
        ((∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) +
        ((∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hO_le
    have htrim_r : ((Estar : ℕ) : ℝ) + ((τstar : ℕ) : ℝ) + (((Z \ Qs K).card : ℕ) : ℝ) ≤ (y : ℝ) := by
      exact_mod_cast htrim
    have hE_r : ((Estar : ℕ) : ℝ) = ((∑ v ∈ N ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) +
        ((∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) +
        ((∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) +
        ((∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) := by exact_mod_cast hEstar_split
    have hτ_r : ((τstar : ℕ) : ℝ) = ((V₁ ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((N ∩ D.inNbrsSet (Qs K)).card : ℝ) +
        ((∑ O ∈ orbits, (O ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) +
        ((∑ B ∈ Bs, (B ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) +
        ((∑ C ∈ Cs, (C ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by exact_mod_cast hτstar_split
    have hNr : ((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ N ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) := by
      exact_mod_cast hN_le
    have hBr : (7 : ℝ) * (Bs.card : ℝ) ≤ ((∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) +
        ((∑ B ∈ Bs, (B ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by exact_mod_cast hB_le
    have hCr : (8 : ℝ) * (Cs.card : ℝ) ≤ ((∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedIn (Qs K), (w v - 1) : ℕ) : ℝ) +
        ((∑ C ∈ Cs, (C ∩ D.inNbrsSet (Qs K)).card : ℕ) : ℝ) := by exact_mod_cast hC_le
    have hJWr : ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) + ((W.filter (fun x => g x ∈ K)).card : ℝ) ≤
        ((N ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((V₁ ∩ D.inNbrsSet (Qs K)).card : ℝ) + ((Z \ Qs K).card : ℝ) := by
      exact_mod_cast hJW_le
    linarith only [htrim_r, hE_r, hτ_r, hNr, hO_sum_le, hBr, hCr, hJWr]
  -- Average `hperK` over `μ` on `KP`!
  let prob (u : V) : ℝ := ∑ K ∈ KP, if u ∈ K then μ K else 0
  have hprob_ge : ∀ u ∈ Usamp, kappaLocalPaletteDeg (D.inDegOn Usamp u) ≤ prob u := fun u hu => hμ_cov u hu
  have havg_y :
      (∑ v ∈ N, ((w v - 1 : ℕ) : ℝ) * prob v) +
      (∑ O ∈ orbits, (if O.card = 3 then (5 / 2 : ℝ) else 2) * ∑ v ∈ O, prob v) +
      (7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) +
      ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) +
      (∑ a ∈ A₃, (fa a : ℝ) * prob a) ≤ (y : ℝ) := by
    have h1 : ∑ K ∈ KP, μ K *
        (((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ) +
         (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) +
         (7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) +
         ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) +
         ((W.filter (fun x => g x ∈ K)).card : ℝ)) ≤ (y : ℝ) := by
      calc _ ≤ ∑ K ∈ KP, μ K * (y : ℝ) :=
            Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hperK K hK) (hμ_prob.1 K hK)
        _ = (∑ K ∈ KP, μ K) * (y : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (y : ℝ) := by rw [hμ_prob.2.2, one_mul]
    have hswap_N : ∑ K ∈ KP, μ K * ((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ) =
        ∑ v ∈ N, ((w v - 1 : ℕ) : ℝ) * prob v := by
      have hterm : ∀ K ∈ KP, μ K * ((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ) =
          ∑ v ∈ N, if v ∈ K then ((w v - 1 : ℕ) : ℝ) * μ K else 0 := fun K _ => by
        rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_filter]
        have hf : N.filter (fun v => v ∈ K) = K ∩ N := by ext v; simp [and_comm]
        rw [hf]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [prob]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
    have hswap_O : ∑ K ∈ KP, μ K * (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) =
        ∑ O ∈ orbits, (if O.card = 3 then (5 / 2 : ℝ) else 2) * ∑ v ∈ O, prob v := by
      have hterm : ∀ K ∈ KP, μ K * (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) =
          ∑ O ∈ orbits, (if O.card = 3 then (5 / 2 : ℝ) else 2) * (μ K * ((K ∩ O).card : ℝ)) := fun K _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun O _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun O _ => ?_
      rw [← Finset.mul_sum]; congr 1
      have hcard_eq : ∀ K ∈ KP, μ K * ((K ∩ O).card : ℝ) = ∑ v ∈ O, if v ∈ K then μ K else 0 := fun K _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hf : O.filter (fun v => v ∈ K) = K ∩ O := by ext v; simp [and_comm]
        rw [hf]
      rw [Finset.sum_congr rfl hcard_eq, Finset.sum_comm]
    have hswap_W : ∑ a ∈ A₃, (fa a : ℝ) * prob a ≤ ∑ K ∈ KP, μ K * ((W.filter (fun x => g x ∈ K)).card : ℝ) := by
      have hle_K : ∀ K ∈ KP, (∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) else 0) ≤ ((W.filter (fun x => g x ∈ K)).card : ℝ) := by
        intro K _
        have hsub : (A₃.filter (fun a => a ∈ K)).biUnion (fun a => W.filter (fun x => g x = a)) ⊆
            W.filter (fun x => g x ∈ K) := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
          rcases Finset.mem_filter.mp hxa with ⟨hxW, rfl⟩
          exact Finset.mem_filter.mpr ⟨hxW, (Finset.mem_filter.mp ha).2⟩
        have hd : Set.PairwiseDisjoint (↑(A₃.filter (fun a => a ∈ K)) : Set V)
            (fun a => W.filter (fun x => g x = a)) :=
          fun _ _ _ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_biUnion hd] at hc
        rw [← Finset.sum_filter]
        exact_mod_cast hc
      calc ∑ a ∈ A₃, (fa a : ℝ) * prob a
          = ∑ K ∈ KP, μ K * (∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) else 0) := by
            have h1' : ∀ K ∈ KP, μ K * (∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) else 0) =
                ∑ a ∈ A₃, if a ∈ K then (fa a : ℝ) * μ K else 0 := fun K _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl h1', Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [prob]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun K _ => by split_ifs <;> ring
        _ ≤ ∑ K ∈ KP, μ K * ((W.filter (fun x => g x ∈ K)).card : ℝ) :=
            Finset.sum_le_sum fun K hK => mul_le_mul_of_nonneg_left (hle_K K hK) (hμ_prob.1 K hK)
    have hconst : ∑ K ∈ KP, μ K * ((7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) + ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ)) =
        (7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) + ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) := by
      rw [← Finset.sum_mul, hμ_prob.2.2, one_mul]
    have hsplit_sum : ∑ K ∈ KP, μ K *
        (((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ) +
         (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ)) +
         (7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) +
         ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ) +
         ((W.filter (fun x => g x ∈ K)).card : ℝ)) =
        (∑ K ∈ KP, μ K * ((∑ v ∈ K ∩ N, (w v - 1) : ℕ) : ℝ)) +
        (∑ K ∈ KP, μ K * (∑ O ∈ orbits, if O.card = 3 then (5 / 2 : ℝ) * ((K ∩ O).card : ℝ) else 2 * ((K ∩ O).card : ℝ))) +
        (∑ K ∈ KP, μ K * ((7 : ℝ) * (Bs.card : ℝ) + (8 : ℝ) * (Cs.card : ℝ) + ((Jp N).card : ℝ) + ((Jp V₁).card : ℝ))) +
        (∑ K ∈ KP, μ K * ((W.filter (fun x => g x ∈ K)).card : ℝ)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun K _ => by ring
    rw [hsplit_sum, hswap_N, hswap_O, hconst] at h1
    linarith only [h1, hswap_W]
  -- Apply Theorem 3 probability floors to `N`, `orbits`, and `A₃` (equation `(12)`)!
  have hlow_N : (7 / 18 : ℝ) * ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) ≤ ∑ v ∈ N, ((w v - 1 : ℕ) : ℝ) * prob v := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hvN => ?_
    have hvU : v ∈ Usamp := Finset.mem_union_right _ (hN_sub_H₀ hvN)
    have hp7 : (7 / 18 : ℝ) ≤ prob v :=
      (kappaLocalPaletteDeg_anti (hUsamp_in3 v hvU)).trans (hprob_ge v hvU)
    rw [mul_comm (7 / 18 : ℝ)]
    exact mul_le_mul_of_nonneg_left hp7 (Nat.cast_nonneg _)
  have hlow_O : ∀ O ∈ orbits,
      (if O.card = 3 then (10 / 3 : ℝ) else (8 / 9 : ℝ) * (O.card : ℝ)) ≤
      (if O.card = 3 then (5 / 2 : ℝ) else 2) * ∑ v ∈ O, prob v := by
    intro O hO
    have hprob49 : ∀ v ∈ O, (4 / 9 : ℝ) ≤ prob v := fun v hvO => by
      have hvH₀ : v ∈ H₀ := (horbits_spec O hO).1 hvO
      have hvU : v ∈ Usamp := Finset.mem_union_right _ hvH₀
      have hdeg2 : D.inDegOn Usamp v ≤ 2 := by
        have := hUsamp_in_H₀ v hvH₀; have := (horbits_spec O hO).2.2 v hvO; omega
      have hle := kappaLocalPaletteDeg_anti hdeg2
      simp only [kappaLocalPaletteDeg] at hle
      exact hle.trans (hprob_ge v hvU)
    have hsum49 : (4 / 9 : ℝ) * (O.card : ℝ) ≤ ∑ v ∈ O, prob v := by
      calc (4 / 9 : ℝ) * (O.card : ℝ) = ∑ _v ∈ O, (4 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ O, prob v := Finset.sum_le_sum hprob49
    split_ifs with h3
    · rw [h3] at hsum49; norm_num at hsum49; linarith only [hsum49]
    · linarith only [hsum49]
  -- Equation `(12)`: `((4 * W.card : ℝ) - 11 * (Good.card : ℝ)) / 3 ≤ ∑ a ∈ A₃, (fa a : ℝ) * prob a`.
  have hEq12 : (4 * (W.card : ℝ) - 11 * (Good.card : ℝ)) / 3 ≤ ∑ a ∈ A₃, (fa a : ℝ) * prob a := by
    have hpt : ∀ a ∈ Good, (4 * (fa a : ℝ) - 11) / 3 ≤ if a ∈ A₃ then (fa a : ℝ) * prob a else 0 := by
      intro a haGood
      have hfa_le6 : fa a ≤ 6 := by
        have hsub : W.filter (fun x => g x = a) ⊆ D.inNbrs a := fun x hx =>
          D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2 ▸ (hg_spec x (Finset.mem_filter.mp hx).1).2⟩
        exact (Finset.card_le_card hsub).trans (hΔ a)
      by_cases ha3 : a ∈ A₃
      · simp only [ha3, ↓reduceIte]
        have hfa3 : 3 ≤ fa a := (Finset.mem_filter.mp ha3).2
        have hdeg := hUsamp_in_A₃ a ha3
        have hp := hprob_ge a (Finset.mem_union_left _ ha3)
        rcases (show fa a = 3 ∨ fa a = 4 ∨ fa a = 5 ∨ fa a = 6 by omega) with hf | hf | hf | hf
        · have hle : (7 / 18 : ℝ) ≤ prob a :=
            (show (7 / 18 : ℝ) = kappaLocalPaletteDeg 3 by rfl).trans_le
              ((kappaLocalPaletteDeg_anti (by omega : D.inDegOn Usamp a ≤ 3)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
        · have hle : (4 / 9 : ℝ) ≤ prob a :=
            (show (4 / 9 : ℝ) = kappaLocalPaletteDeg 2 by rfl).trans_le
              ((kappaLocalPaletteDeg_anti (by omega : D.inDegOn Usamp a ≤ 2)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
        · have hle : (28 / 45 : ℝ) ≤ prob a :=
            (show (28 / 45 : ℝ) = kappaLocalPaletteDeg 1 by rfl).trans_le
              ((kappaLocalPaletteDeg_anti (by omega : D.inDegOn Usamp a ≤ 1)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
        · have hle : (1 : ℝ) ≤ prob a :=
            (show (1 : ℝ) = kappaLocalPaletteDeg 0 by rfl).trans_le
              ((kappaLocalPaletteDeg_anti (by omega : D.inDegOn Usamp a ≤ 0)).trans hp)
          rw [hf]; norm_num; linarith only [hle]
      · simp only [ha3, ↓reduceIte]
        have hfa2 : fa a ≤ 2 := by
          by_contra h3; exact ha3 (Finset.mem_filter.mpr ⟨haGood, by omega⟩)
        have hfar : (fa a : ℝ) ≤ 2 := by exact_mod_cast hfa2
        linarith only [hfar]
    have hsum_pt := Finset.sum_le_sum hpt
    have hfilt : (∑ a ∈ Good, if a ∈ A₃ then (fa a : ℝ) * prob a else 0) = ∑ a ∈ A₃, (fa a : ℝ) * prob a := by
      rw [← Finset.sum_filter]
      have hf : Good.filter (fun a => a ∈ A₃) = A₃ := by
        ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => (Finset.mem_filter.mp h).1
      rw [hf]
    rw [hfilt] at hsum_pt
    have hLHS : ∑ a ∈ Good, (4 * (fa a : ℝ) - 11) / 3 = (4 * (W.card : ℝ) - 11 * (Good.card : ℝ)) / 3 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum_fa,
        Finset.sum_const, nsmul_eq_mul, mul_comm (Good.card : ℝ)]
    linarith only [hsum_pt, hLHS]
  -- Now combine `havg_y`, `hEq12`, `hEq4`, `hEq3` into `14 * y ≥ 14 * L`!
  -- First derive the scaled equation `(13)`:
  have hGood_card : Good.card + Bad.card = Dis₀.card := by
    have h := Finset.card_sdiff_add_card_inter Dis₀ Bad
    have hsub : Bad ⊆ Dis₀ := Finset.filter_subset _ Dis₀
    rw [Finset.inter_eq_right.mpr hsub] at h; exact h
  have hEq13 :
      (7 / 6 : ℝ) * ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ orbits, if O.card = 3 then (10 : ℝ) else (8 / 3 : ℝ) * (O.card : ℝ)) +
      (21 : ℝ) * (Bs.card : ℝ) + (24 : ℝ) * (Cs.card : ℝ) +
      (3 : ℝ) * ((Jp N).card : ℝ) + (3 : ℝ) * ((Jp V₁).card : ℝ) +
      (15 : ℝ) * ((E : ℝ) + (τ : ℝ)) - (4 : ℝ) * (J.card : ℝ) ≤ (14 : ℝ) * (y : ℝ) := by
    have hO_sum_low : ∑ O ∈ orbits, (if O.card = 3 then (10 / 3 : ℝ) else (8 / 9 : ℝ) * (O.card : ℝ)) ≤
        ∑ O ∈ orbits, (if O.card = 3 then (5 / 2 : ℝ) else 2) * ∑ v ∈ O, prob v :=
      Finset.sum_le_sum hlow_O
    have hO3_mul : (3 : ℝ) * ∑ O ∈ orbits, (if O.card = 3 then (10 / 3 : ℝ) else (8 / 9 : ℝ) * (O.card : ℝ)) =
        ∑ O ∈ orbits, if O.card = 3 then (10 : ℝ) else (8 / 3 : ℝ) * (O.card : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun O _ => by split_ifs <;> ring
    have hEq3_r : (E : ℝ) + (τ : ℝ) + (Dis₀.card : ℝ) + ((Z \ R₀).card : ℝ) ≤ (y : ℝ) := by exact_mod_cast hEq3
    have hEq4_r : (E : ℝ) + (τ : ℝ) ≤ (J.card : ℝ) + ((Z \ R₀).card : ℝ) + (Bad.card : ℝ) + (W.card : ℝ) := by
      exact_mod_cast hEq4
    have hG_r : (Good.card : ℝ) + (Bad.card : ℝ) = (Dis₀.card : ℝ) := by exact_mod_cast hGood_card
    have hz_nn : (0 : ℝ) ≤ ((Z \ R₀).card : ℝ) := Nat.cast_nonneg _
    have hb_nn : (0 : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_nonneg _
    linarith only [havg_y, hlow_N, hO_sum_low, hO3_mul, hEq12, hEq3_r, hEq4_r, hG_r, hz_nn, hb_nn]
  -- Split `E`, `τ`, `J.card`, and `L` across the 5 blocks and sub-copies!
  have hE_split : E =
      (∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)) +
      (∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1)) +
      (∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1)) +
      (∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1)) := by
    have hV₁_zero : ∑ v ∈ V₁ ∩ D.closedInOn F R₀, (w v - 1) = 0 :=
      Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2; omega
    have h1 : D₀ = (V₁ ∩ D.closedInOn F R₀) ∪ (N ∩ D.closedInOn F R₀) ∪
        (Cyc₀ ∩ D.closedInOn F R₀) ∪ (Ball ∩ D.closedInOn F R₀) ∪ (Call ∩ D.closedInOn F R₀) := by
      dsimp only [D₀]; rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    have hE1 : E = (∑ v ∈ V₁ ∩ D.closedInOn F R₀, (w v - 1)) +
        (∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1)) +
        (∑ v ∈ Cyc₀ ∩ D.closedInOn F R₀, (w v - 1)) +
        (∑ v ∈ Ball ∩ D.closedInOn F R₀, (w v - 1)) +
        (∑ v ∈ Call ∩ D.closedInOn F R₀, (w v - 1)) := by
      dsimp only [E]; rw [h1]
      rw [Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NCB_C.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NC_B.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.sum_union (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left)]
    have hOs : ∑ v ∈ Cyc₀ ∩ D.closedInOn F R₀, (w v - 1) = ∑ O ∈ orbits, ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) :=
      hsum_biUnion_inter orbits _ (fun v => w v - 1) horbits_disj
    have hBs' : ∑ v ∈ Ball ∩ D.closedInOn F R₀, (w v - 1) = ∑ B ∈ Bs, ∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) :=
      hsum_biUnion_inter Bs _ (fun v => w v - 1) hBs_disj
    have hCs' : ∑ v ∈ Call ∩ D.closedInOn F R₀, (w v - 1) = ∑ C ∈ Cs, ∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) :=
      hsum_biUnion_inter Cs _ (fun v => w v - 1) hCs_disj
    rw [hE1, hV₁_zero, zero_add, hOs, hBs', hCs']
  have hτ_split : τ =
      (V₁ ∩ D.inNbrsOnSet F R₀).card + (N ∩ D.inNbrsOnSet F R₀).card +
      (∑ O ∈ orbits, (O ∩ D.inNbrsOnSet F R₀).card) +
      (∑ B ∈ Bs, (B ∩ D.inNbrsOnSet F R₀).card) +
      (∑ C ∈ Cs, (C ∩ D.inNbrsOnSet F R₀).card) := by
    have h1 : I_R₀ = (V₁ ∩ D.inNbrsOnSet F R₀) ∪ (N ∩ D.inNbrsOnSet F R₀) ∪
        (Cyc₀ ∩ D.inNbrsOnSet F R₀) ∪ (Ball ∩ D.inNbrsOnSet F R₀) ∪ (Call ∩ D.inNbrsOnSet F R₀) := by
      dsimp only [I_R₀]; rw [hT_eq]; simp only [Finset.union_inter_distrib_right]
    have hτ1 : τ = (V₁ ∩ D.inNbrsOnSet F R₀).card + (N ∩ D.inNbrsOnSet F R₀).card +
        (Cyc₀ ∩ D.inNbrsOnSet F R₀).card + (Ball ∩ D.inNbrsOnSet F R₀).card + (Call ∩ D.inNbrsOnSet F R₀).card := by
      dsimp only [τ]; rw [h1]
      rw [Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NCB_C.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁NC_B.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (by simp only [← Finset.union_inter_distrib_right]; exact hd_V₁N_Cyc.mono Finset.inter_subset_left Finset.inter_subset_left),
        Finset.card_union_of_disjoint (hd_V₁_N.mono Finset.inter_subset_left Finset.inter_subset_left)]
    have hOc : (Cyc₀ ∩ D.inNbrsOnSet F R₀).card = ∑ O ∈ orbits, (O ∩ D.inNbrsOnSet F R₀).card :=
      hcard_biUnion_inter orbits _ horbits_disj
    have hBc : (Ball ∩ D.inNbrsOnSet F R₀).card = ∑ B ∈ Bs, (B ∩ D.inNbrsOnSet F R₀).card :=
      hcard_biUnion_inter Bs _ hBs_disj
    have hCc : (Call ∩ D.inNbrsOnSet F R₀).card = ∑ C ∈ Cs, (C ∩ D.inNbrsOnSet F R₀).card :=
      hcard_biUnion_inter Cs _ hCs_disj
    rw [hτ1, hOc, hBc, hCc]
  have hJ_split : J.card = (Jp V₁).card + (Jp N).card +
      (∑ O ∈ orbits, (Jp O).card) + (∑ B ∈ Bs, (Jp B).card) + (∑ C ∈ Cs, (Jp C).card) := by
    have h1 : J = Jp V₁ ∪ Jp N ∪ Jp Cyc₀ ∪ Jp Ball ∪ Jp Call := by
      ext x; simp only [Jp, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hxJ
        have hwxT : wit x ∈ T := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hwit_spec x hxJ).1).1).1
        rcases hT_sub_parts (wit x) hwxT with h | h | h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hxJ, h⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxJ, h⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨hxJ, h⟩))
        · exact Or.inl (Or.inr ⟨hxJ, h⟩)
        · exact Or.inr ⟨hxJ, h⟩
      · rintro ((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hdJ : ∀ {U₁ U₂ : Finset V}, Disjoint U₁ U₂ → Disjoint (Jp U₁) (Jp U₂) := fun hU =>
      Finset.disjoint_left.mpr fun x h1 h2 =>
        Finset.disjoint_left.mp hU (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hJ1 : J.card = (Jp V₁).card + (Jp N).card + (Jp Cyc₀).card + (Jp Ball).card + (Jp Call).card := by
      conv_lhs => rw [h1]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
            have hxC := (Finset.mem_filter.mp h2).2
            have hx1 : wit x ∈ V₁ ∪ N ∪ Cyc₀ ∪ Ball := by
              rcases Finset.mem_union.mp h1 with h1' | hB
              · rcases Finset.mem_union.mp h1' with h1'' | hCy
                · rcases Finset.mem_union.mp h1'' with hV | hN
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hN).2))
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hCy).2)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mp hB).2
            exact Finset.disjoint_left.mp hd_V₁NCB_C hx1 hxC),
          Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
            have hxB := (Finset.mem_filter.mp h2).2
            have hx1 : wit x ∈ V₁ ∪ N ∪ Cyc₀ := by
              rcases Finset.mem_union.mp h1 with h1' | hCy
              · rcases Finset.mem_union.mp h1' with hV | hN
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hV).2)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hN).2)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mp hCy).2
            exact Finset.disjoint_left.mp hd_V₁NC_B hx1 hxB),
          Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 => by
            have hxCy := (Finset.mem_filter.mp h2).2
            have hx1 : wit x ∈ V₁ ∪ N := by
              rcases Finset.mem_union.mp h1 with hV | hN
              · exact Finset.mem_union_left _ (Finset.mem_filter.mp hV).2
              · exact Finset.mem_union_right _ (Finset.mem_filter.mp hN).2
            exact Finset.disjoint_left.mp hd_V₁N_Cyc hx1 hxCy),
          Finset.card_union_of_disjoint (hdJ hd_V₁_N)]
    have hJO : (Jp Cyc₀).card = ∑ O ∈ orbits, (Jp O).card := hcard_Jp_biUnion orbits horbits_disj
    have hJB : (Jp Ball).card = ∑ B ∈ Bs, (Jp B).card := hcard_Jp_biUnion Bs hBs_disj
    have hJC : (Jp Call).card = ∑ C ∈ Cs, (Jp C).card := hcard_Jp_biUnion Cs hCs_disj
    rw [hJ1, hJO, hJB, hJC]
  have hL_split : L = (∑ v ∈ N, (w v - 1)) + (∑ O ∈ orbits, 2 * O.card) + 9 * Bs.card + 10 * Cs.card := by
    have hV₁0 : ∑ v ∈ V₁, (w v - 1) = 0 := Finset.sum_eq_zero fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
    have hL1 : L = (∑ v ∈ V₁, (w v - 1)) + (∑ v ∈ N, (w v - 1)) + (∑ v ∈ Cyc₀, (w v - 1)) +
        (∑ v ∈ Ball, (w v - 1)) + (∑ v ∈ Call, (w v - 1)) := by
      dsimp only [L]; rw [hT_eq]
      rw [Finset.sum_union hd_V₁NCB_C, Finset.sum_union hd_V₁NC_B, Finset.sum_union hd_V₁N_Cyc, Finset.sum_union hd_V₁_N]
    have hLO : ∑ v ∈ Cyc₀, (w v - 1) = ∑ O ∈ orbits, 2 * O.card := by
      rw [hsum_biUnion_id orbits _ horbits_disj]
      refine Finset.sum_congr rfl fun O hO => ?_
      rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := (horbits_spec O hO).2.2 v hv; omega]
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hLB : ∑ v ∈ Ball, (w v - 1) = 9 * Bs.card := by
      rw [hsum_biUnion_id Bs _ hBs_disj]
      have hB9 : ∀ B ∈ Bs, ∑ v ∈ B, (w v - 1) = 9 := fun B hB => by
        have hsp := (hB_struct B hB).choose_spec
        rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 3 by have := hsp.2.2.2.1 v hv; omega]
        rw [Finset.sum_const, smul_eq_mul, hsp.2.2.1]
      rw [Finset.sum_congr rfl hB9, Finset.sum_const, smul_eq_mul, mul_comm]
    have hLC : ∑ v ∈ Call, (w v - 1) = 10 * Cs.card := by
      rw [hsum_biUnion_id Cs _ hCs_disj]
      have hC10 : ∀ C ∈ Cs, ∑ v ∈ C, (w v - 1) = 10 := fun C hC => by
        have hsp := (hC_struct C hC).choose_spec
        rw [Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := hsp.2.2.2.1 v hv; omega]
        rw [Finset.sum_const, smul_eq_mul, hsp.2.2.1]
      rw [Finset.sum_congr rfl hC10, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hL1, hV₁0, zero_add, hLO, hLB, hLC]
  -- Check each part contributes at least `14 * L_part`!
  have hpart_V₁ : (0 : ℝ) ≤ (15 : ℝ) * ((V₁ ∩ D.inNbrsOnSet F R₀).card : ℝ) - ((Jp V₁).card : ℝ) := by
    have h1 := hJp_le V₁ hV₁_sub_T
    have h1r : ((Jp V₁).card : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet F R₀).card : ℝ) := by exact_mod_cast (by omega : (Jp V₁).card ≤ (V₁ ∩ D.inNbrsOnSet F R₀).card)
    have hnn : (0 : ℝ) ≤ ((V₁ ∩ D.inNbrsOnSet F R₀).card : ℝ) := Nat.cast_nonneg _
    linarith only [h1r, hnn]
  have hpart_N : (14 : ℝ) * ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) ≤
      (7 / 6 : ℝ) * ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) +
      (15 : ℝ) * (((∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((N ∩ D.inNbrsOnSet F R₀).card : ℝ)) -
      ((Jp N).card : ℝ) := by
    have hH₀F : H₀ ⊆ F := Finset.sdiff_subset.trans (Finset.filter_subset _ F)
    obtain ⟨hLN, h2W⟩ := hN_guar F R₀ hH₀F hR₀.1 hR₀.2.1 (Finset.subset_union_right.trans hKR₀_cov)
    have hEN_le_LN : ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) ≤ ∑ v ∈ N, (w v - 1) :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_left
    have hJN := hJp_le N hN_sub_T
    have h1r : ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) +
        ((N ∩ D.inNbrsOnSet F R₀).card : ℝ) + (r : ℝ) := by exact_mod_cast hLN
    have h2r : (8 : ℝ) * (r : ℝ) ≤ ((∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 8 * r ≤ ∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1))
    have h3r : ((∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) ≤ ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) := by
      exact_mod_cast hEN_le_LN
    have h4r : ((Jp N).card : ℝ) ≤ ((N ∩ D.inNbrsOnSet F R₀).card : ℝ) := by
      exact_mod_cast (by omega : (Jp N).card ≤ (N ∩ D.inNbrsOnSet F R₀).card)
    linarith only [h1r, h2r, h3r, h4r]
  have hpart_O : ∀ O ∈ orbits,
      (14 : ℝ) * ((2 * O.card : ℕ) : ℝ) ≤
      (if O.card = 3 then (10 : ℝ) else (8 / 3 : ℝ) * (O.card : ℝ)) +
      (15 : ℝ) * (((∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet F R₀).card : ℝ)) -
      (4 : ℝ) * ((Jp O).card : ℝ) := by
    intro O hO
    have hH₀F : H₀ ⊆ F := Finset.sdiff_subset.trans (Finset.filter_subset _ F)
    obtain ⟨hEO, hOcases⟩ := hO_guar O hO F R₀ hH₀F hR₀.1 hR₀.2.1 (Finset.subset_union_right.trans hKR₀_cov)
    have hO3 : 3 ≤ O.card := (horbits_spec O hO).2.1
    have hO_sub_T : O ⊆ T := (horbits_spec O hO).1.trans hH₀_sub_T
    have hJO := hJp_le O hO_sub_T
    have hσ_mono : (O ∩ D.inNbrsOnSet F (R₀ ∩ H₀)).card ≤ (O ∩ D.inNbrsOnSet F (R₀ ∩ T)).card :=
      Finset.card_le_card (Finset.inter_subset_inter_left fun z hz => by
        rcases Finset.mem_filter.mp hz with ⟨hzF, u, hu, hzu⟩
        exact Finset.mem_filter.mpr ⟨hzF, u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, hH₀_sub_T (Finset.mem_inter.mp hu).2⟩, hzu⟩)
    -- Show local term `15 * (E_O + τ_O) - 4 * j_O ≥ 30 * O.card - 15`!
    have hloc : 30 * O.card - 15 + 4 * (Jp O).card ≤
        15 * ((∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1)) + (O ∩ D.inNbrsOnSet F R₀).card) := by
      rcases hOcases with hfull | ⟨hτ1, hτ1_σ⟩
      · have hEfull : ∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) = 2 * O.card := by
          rw [Finset.inter_eq_left.mpr hfull,
            Finset.sum_congr rfl fun v hv => show w v - 1 = 2 by have := (horbits_spec O hO).2.2 v hv; omega,
            Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      · by_cases hτeq1 : (O ∩ D.inNbrsOnSet F R₀).card = 1
        · have hσ1 := hτ1_σ hτeq1
          have hj0 : (Jp O).card = 0 := by omega
          omega
        · have hτ2 : 2 ≤ (O ∩ D.inNbrsOnSet F R₀).card := by omega
          omega
    have hloc_r : (30 : ℝ) * (O.card : ℝ) - 15 ≤
        (15 : ℝ) * (((∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet F R₀).card : ℝ)) -
        (4 : ℝ) * ((Jp O).card : ℝ) := by
      have h1 : 30 * O.card + 4 * (Jp O).card ≤
          15 * ((∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1)) + (O ∩ D.inNbrsOnSet F R₀).card) + 15 := by omega
      have h1r : (30 : ℝ) * (O.card : ℝ) + 4 * ((Jp O).card : ℝ) ≤
          15 * (((∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((O ∩ D.inNbrsOnSet F R₀).card : ℝ)) + 15 := by
        exact_mod_cast h1
      linarith only [h1r]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    split_ifs with heq3
    · rw [heq3] at hloc_r ⊢; norm_num at hloc_r ⊢; linarith only [hloc_r]
    · have h4 : (4 : ℝ) ≤ (O.card : ℝ) := by exact_mod_cast (by omega : 4 ≤ O.card)
      linarith only [hloc_r, h4]
  have hpart_B : ∀ B ∈ Bs,
      (126 : ℝ) ≤ (21 : ℝ) +
      (15 : ℝ) * (((∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((B ∩ D.inNbrsOnSet F R₀).card : ℝ)) -
      (4 : ℝ) * ((Jp B).card : ℝ) := by
    intro B hB
    have hTB_cov : TB_of B ⊆ D.closedInOn F R₀ := fun z hz =>
      hKR₀_cov (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨B, hB, hz⟩)))
    obtain ⟨hEB, hτ1, hτ1_σ⟩ := (hB_struct B hB).choose_spec.2.2.2.2.2.2 R₀ hR₀.1 hR₀.2.1
      (by simpa [TB_of, hB] using hTB_cov)
    have hJB := hJp_le B ((Finset.subset_biUnion_of_mem id hB).trans hBall_sub_T)
    have hnat : 105 + 4 * (Jp B).card ≤
        15 * ((∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1)) + (B ∩ D.inNbrsOnSet F R₀).card) := by
      by_cases h1 : (B ∩ D.inNbrsOnSet F R₀).card = 1
      · have hσ1 := hτ1_σ h1; omega
      · omega
    have hnat_r : (105 : ℝ) + 4 * ((Jp B).card : ℝ) ≤
        15 * (((∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((B ∩ D.inNbrsOnSet F R₀).card : ℝ)) := by
      exact_mod_cast hnat
    linarith only [hnat_r]
  have hpart_C : ∀ C ∈ Cs,
      (140 : ℝ) ≤ (24 : ℝ) +
      (15 : ℝ) * (((∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((C ∩ D.inNbrsOnSet F R₀).card : ℝ)) -
      (4 : ℝ) * ((Jp C).card : ℝ) := by
    intro C hC
    have hTC_cov : TC_of C ⊆ D.closedInOn F R₀ := fun z hz =>
      hKR₀_cov (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hC, hz⟩)))
    obtain ⟨hEC, hτ2, hτ2_σ⟩ := (hC_struct C hC).choose_spec.2.2.2.2.2.2 R₀ hR₀.1 hR₀.2.1
      (by simpa [TC_of, hC] using hTC_cov)
    have hJC := hJp_le C ((Finset.subset_biUnion_of_mem id hC).trans hCall_sub_T)
    have hnat : 116 + 4 * (Jp C).card ≤
        15 * ((∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1)) + (C ∩ D.inNbrsOnSet F R₀).card) := by
      by_cases h2 : (C ∩ D.inNbrsOnSet F R₀).card = 2
      · have hσ2 := hτ2_σ h2; omega
      · omega
    have hnat_r : (116 : ℝ) + 4 * ((Jp C).card : ℝ) ≤
        15 * (((∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) + ((C ∩ D.inNbrsOnSet F R₀).card : ℝ)) := by
      exact_mod_cast hnat
    linarith only [hnat_r]
  -- Sum all part inequalities to get `14 * L ≤ 14 * y`!
  have hsum_O := Finset.sum_le_sum hpart_O
  have hsum_B := Finset.sum_le_sum hpart_B
  have hsum_C := Finset.sum_le_sum hpart_C
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_O hsum_B hsum_C
  have hEr : (E : ℝ) = ((∑ v ∈ N ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ orbits, ((∑ v ∈ O ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ)) +
      (∑ B ∈ Bs, ((∑ v ∈ B ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ)) +
      (∑ C ∈ Cs, ((∑ v ∈ C ∩ D.closedInOn F R₀, (w v - 1) : ℕ) : ℝ)) := by
    rw [hE_split]; simp only [Nat.cast_add, Nat.cast_sum]
  have hτr : (τ : ℝ) = ((V₁ ∩ D.inNbrsOnSet F R₀).card : ℝ) + ((N ∩ D.inNbrsOnSet F R₀).card : ℝ) +
      (∑ O ∈ orbits, ((O ∩ D.inNbrsOnSet F R₀).card : ℝ)) +
      (∑ B ∈ Bs, ((B ∩ D.inNbrsOnSet F R₀).card : ℝ)) +
      (∑ C ∈ Cs, ((C ∩ D.inNbrsOnSet F R₀).card : ℝ)) := by
    rw [hτ_split]; simp only [Nat.cast_add, Nat.cast_sum]
  have hJr : (J.card : ℝ) = ((Jp V₁).card : ℝ) + ((Jp N).card : ℝ) +
      (∑ O ∈ orbits, ((Jp O).card : ℝ)) + (∑ B ∈ Bs, ((Jp B).card : ℝ)) + (∑ C ∈ Cs, ((Jp C).card : ℝ)) := by
    rw [hJ_split]; simp only [Nat.cast_add, Nat.cast_sum]
  have hLr : (L : ℝ) = ((∑ v ∈ N, (w v - 1) : ℕ) : ℝ) +
      (∑ O ∈ orbits, ((2 * O.card : ℕ) : ℝ)) + 9 * (Bs.card : ℝ) + 10 * (Cs.card : ℝ) := by
    rw [hL_split, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_sum (s := orbits)]
  have h14Ly : (14 : ℝ) * (L : ℝ) ≤ (14 : ℝ) * (y : ℝ) := by
    linarith only [hEq13, hpart_V₁, hpart_N, hsum_O, hsum_B, hsum_C, hEr, hτr, hJr, hLr]
  have hLy : L ≤ y := by
    have : (L : ℝ) ≤ (y : ℝ) := by linarith only [h14Ly]
    exact_mod_cast this
  omega

/-- **Theorem 4 (HEADLINE, `Coverage.Digraph` Form — `2 * q₂(D) ≤ |V|` for Mixed Barrier B & C Copies):**
For any finite nonempty sink-free digraph `D` with `Δ⁻(D) ≤ 6` (arbitrary digons, arbitrary structure
in `A`), if some minimum-QK decomposition of `covToHR D` splits the heavy set `H` into pairwise
disjoint Barrier B copies (`C_3` of weight `4`), Barrier C copies (`C_5(1, 2)` of weight `3`), and a
remainder `H₀` satisfying `d⁻_{D^a[H₀]}(v) + w(v) ≤ 4`, then `2 * D.q2 ≤ Fintype.card V`! -/
theorem deltaIn_le_six_mixed_barriers_BC_q2_le_half [inst : DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6)
    (hdecomp :
      let H_D := covToHR D
      ∃ (Q P : Finset V) (ex : V → V) (Bs Cs : Finset (Finset V)),
        H_D.IsQuasiKernel 2 Q ∧
        (∀ Q' : Finset V, H_D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) ∧
        IsMinimalInCover H_D Q P ∧
        (∀ x ∈ Q \ P, H_D.adj x (ex x) ∧ ex x ∈ Finset.univ \ H_D.closedIn Q) ∧
        (let F := Finset.univ \ H_D.closedIn Q
         let w : V → ℕ := fun v => ((Q \ P).filter (fun x => ex x = v)).card
         let H := F.filter (fun v => 2 ≤ w v)
         let H₀ := H \ (Bs.biUnion id ∪ Cs.biUnion id)
         (∀ B ∈ Bs, B ⊆ H) ∧
         (∀ C ∈ Cs, C ⊆ H) ∧
         Set.PairwiseDisjoint (↑Bs : Set (Finset V)) id ∧
         Set.PairwiseDisjoint (↑Cs : Set (Finset V)) id ∧
         Disjoint (Bs.biUnion id) (Cs.biUnion id) ∧
         (∀ B ∈ Bs, IsBarrierBCopy H_D w B) ∧
         (∀ C ∈ Cs, IsBarrierCCopy H_D w C) ∧
         (∀ v ∈ H₀, H_D.asym.inDegOn H₀ v + w v ≤ 4))) :
    2 * D.q2 ≤ Fintype.card V := by
  obtain rfl : inst = Classical.decEq V := Subsingleton.elim _ _
  rcases hdecomp with ⟨Q, P, ex, Bs, Cs, hQ, hQ_min, hP_min, hex, hBs_sub, hCs_sub, hBs_disj,
    hCs_disj, hBC_disj, hBs_spec, hCs_spec, hH₀_deg⟩
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by
    rw [AsymmetricIndegreeEight.covToHR_inDeg_eq]; exact hΔ v
  have h2Q : 2 * Q.card ≤ Fintype.card V :=
    deltaIn_le_six_mixed_barriers_BC_hr (covToHR D) hsf hΔ_hr hQ hQ_min hP_min hex
      hBs_sub hCs_sub hBs_disj hCs_disj hBC_disj hBs_spec hCs_spec hH₀_deg
  have hq2_le : D.q2 ≤ Q.card :=
    D.q2_le_of_isQuasiKernel ((AsymmetricIndegreeEight.covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

end MixedBarriersBC

/-! ## Section 3: Two-Fold 9-Coloring Bridge (`γ_KP ≥ 5/12`, `γ_cov ≥ 5/12`, `v_QK ≤ 7/12`) -/

section TwoFoldNineBridge

/-- **Two-Fold 9-Coloring (`2`-Fold `9`-Coloring):** assigns each vertex a 2-element subset of
`Fin 9` so that adjacent vertices receive disjoint 2-element color sets. -/
def HasTwoFoldNineColoring {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → Finset (Fin 9),
    (∀ v : V, (f v).card = 2) ∧
    (∀ u v : V, G.Adj u v → Disjoint (f u) (f v))

/-- Underlying simple graph of a `HoleRotation.Digraph V` (ignoring orientation and collapsing digons). -/
def undirSimpleGraph {V : Type*} (D : HoleRotation.Digraph V) : SimpleGraph V where
  Adj u v := D.adj u v ∨ D.adj v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => Or.elim h (D.loopless v) (D.loopless v)⟩

/-- **Uniform 2-Subset KP Cover from a Two-Fold 9-Coloring (`γ_KP ≥ 5 / 12`):**
On any induced subdigraph `D[T]` (arbitrary digons!) equipped with a 2-fold 9-coloring, sampling
a uniform unordered pair `{a, b} ⊆ Fin 9` hits each vertex with probability
`1 - C(7, 2) / C(9, 2) = 15 / 36 = 5 / 12` and yields a bipartite (hence KP!) set. -/
theorem twoFoldNineColoring_kp_cover_five_twelfths {V : Type*} [Fintype V]
    (D : HoleRotation.Digraph V) (T : Finset V) (f : V → Finset (Fin 9))
    (hf2 : ∀ v ∈ T, (f v).card = 2)
    (hfadj : ∀ u ∈ T, ∀ v ∈ T, D.adj u v → Disjoint (f u) (f v)) :
    HasKPCoverProb D T (5 / 12 : ℝ) := by
  let P2 : Finset (Finset (Fin 9)) := (Finset.univ : Finset (Fin 9)).powersetCard 2
  have hP2_card : P2.card = 36 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  let hitSet (P : Finset (Fin 9)) : Finset V := T.filter (fun v => (f v ∩ P).Nonempty)
  have hcol_ind : ∀ c : Fin 9, D.IsIndep (T.filter (fun v => c ∈ f v)) := fun c u hu v hv huv =>
    Finset.disjoint_left.mp (hfadj u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  have hhit_kp : ∀ P ∈ P2, D.IsKernelPerfect (hitSet P) := by
    intro P hP
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    have hEq : hitSet {a, b} = T.filter (fun v => a ∈ f v) ∪ T.filter (fun v => b ∈ f v) := by
      ext v; simp only [hitSet, Finset.mem_filter, Finset.mem_union, Finset.Nonempty, Finset.mem_inter,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hvT, c, hcf, rfl | rfl⟩
        · exact Or.inl ⟨hvT, hcf⟩
        · exact Or.inr ⟨hvT, hcf⟩
      · rintro (⟨hvT, ha⟩ | ⟨hvT, hb⟩)
        · exact ⟨hvT, a, ha, Or.inl rfl⟩
        · exact ⟨hvT, b, hb, Or.inr rfl⟩
    rw [hEq]
    exact TotalBipartite.isKernelPerfect_of_bipartite D (hcol_ind a) (hcol_ind b)
  let KP : Finset (Finset V) := T.powerset.filter D.IsKernelPerfect
  have hhit_mem : ∀ P ∈ P2, hitSet P ∈ KP := fun P hP =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ T), hhit_kp P hP⟩
  let μ : Finset V → ℝ := fun K => ((P2.filter (fun P => hitSet P = K)).card : ℝ) / 36
  have hμ_prob : HoleRotation.Digraph.IsProbDist KP μ := by
    refine ⟨fun K _ => by dsimp only [μ]; positivity, fun K hK => ?_, ?_⟩
    · have hemp : P2.filter (fun P => hitSet P = K) = ∅ := by
        ext P; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hP hEq; exact hK (hEq ▸ hhit_mem P hP)
      simp [μ, hemp]
    · have hpart : KP.biUnion (fun K => P2.filter (fun P => hitSet P = K)) = P2 := by
        ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hP, _⟩ => hP, fun hP => ⟨hitSet P, hhit_mem P hP, hP, rfl⟩⟩
      have hd : Set.PairwiseDisjoint (↑KP : Set (Finset V)) (fun K => P2.filter (fun P => hitSet P = K)) :=
        fun _ _ _ _ hne => Finset.disjoint_left.mpr fun P h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hc : ∑ K ∈ KP, (P2.filter (fun P => hitSet P = K)).card = 36 := by
        rw [← Finset.card_biUnion hd, hpart, hP2_card]
      simp only [μ, ← Finset.sum_div, ← Nat.cast_sum, hc]; norm_num
  refine ⟨μ, hμ_prob, fun v hvT => ?_⟩
  have hpart_v : (KP.filter (fun K => v ∈ K)).biUnion (fun K => P2.filter (fun P => hitSet P = K)) =
      P2.filter (fun P => v ∈ hitSet P) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hvK⟩, hP, hEq⟩ => ⟨hP, hEq ▸ hvK⟩,
      fun ⟨hP, hvP⟩ => ⟨hitSet P, ⟨hhit_mem P hP, hvP⟩, hP, rfl⟩⟩
  have hd_v : Set.PairwiseDisjoint (↑(KP.filter (fun K => v ∈ K)) : Set (Finset V))
      (fun K => P2.filter (fun P => hitSet P = K)) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun P h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_v : ∑ K ∈ KP, (if v ∈ K then μ K else 0) = ((P2.filter (fun P => v ∈ hitSet P)).card : ℝ) / 36 := by
    rw [← Finset.sum_filter, ← Finset.sum_div]
    congr 1; exact_mod_cast (Finset.card_biUnion hd_v).symm.trans (congrArg Finset.card hpart_v)
  rw [hsum_v]
  have hmiss_eq : P2.filter (fun P => v ∉ hitSet P) = (Finset.univ \ f v).powersetCard 2 := by
    ext P
    simp only [P2, hitSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      hvT, Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]
    constructor
    · rintro ⟨hP2, hdisj⟩
      exact ⟨fun c hc => Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, Finset.disjoint_right.mp hdisj hc⟩, hP2⟩
    · rintro ⟨hsub, hP2⟩
      exact ⟨hP2, Finset.disjoint_right.mpr fun c hc => (Finset.mem_sdiff.mp (hsub hc)).2⟩
  have hmiss_card : (P2.filter (fun P => v ∉ hitSet P)).card = 21 := by
    rw [hmiss_eq, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, hf2 v hvT]
    decide
  have hhit_card : (P2.filter (fun P => v ∈ hitSet P)).card = 15 := by
    have hd : Disjoint (P2.filter (fun P => v ∈ hitSet P)) (P2.filter (fun P => v ∉ hitSet P)) :=
      Finset.disjoint_left.mpr fun P h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsp : (P2.filter (fun P => v ∈ hitSet P)).card + (P2.filter (fun P => v ∉ hitSet P)).card = P2.card := by
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext P; simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h : v ∈ hitSet P <;> simp [h]
    omega
  rw [hhit_card]; norm_num

/-- **Conditional Two-Fold 9-Coloring `ES-QK` Bridge (`γ_KP ≥ 5/12`, `γ_cov ≥ 5/12`, `v_QK ≤ 7/12`):**
For EVERY finite loopless digraph `D` (arbitrary digons, unbounded degrees!) whose underlying
simple graph satisfies `HasTwoFoldNineColoring`:
1. `HasKPCoverProb D Finset.univ (5 / 12 : ℝ)`,
2. `∀ [DecidableEq V], (hrToCov D).HasCovGe (5 / 12 : ℝ) ∧ (5 / 12 : ℝ) ≤ (hrToCov D).gammaCov`,
3. Whenever `D` is sink-free:
   - `HasQKLoadLe D (7 / 12 : ℝ)`,
   - `∀ [DecidableEq V], 12 * (hrToCov D).q2 ≤ 7 * Fintype.card V`,
   - `∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) → ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 12 * ∑ v ∈ Q, w v ≤ 7 * ∑ v : V, w v`,
   - `∀ [DecidableEq V] [Nonempty V] [DecidableRel (hrToDPCG D).adj] [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)], DPCG.vQK (hrToDPCG D) 2 ≤ 7 / 12`. -/
theorem twoFoldNineColorable_es_qk_seven_twelfths {V : Type*} [Fintype V]
    (D : HoleRotation.Digraph V) (hcol : HasTwoFoldNineColoring (undirSimpleGraph D)) :
    HasKPCoverProb D Finset.univ (5 / 12 : ℝ) ∧
    (∀ [DecidableEq V], (hrToCov D).HasCovGe (5 / 12 : ℝ) ∧ (5 / 12 : ℝ) ≤ (hrToCov D).gammaCov) ∧
    (D.IsSinkFree →
      HasQKLoadLe D (7 / 12 : ℝ) ∧
      (∀ [DecidableEq V], 12 * (hrToCov D).q2 ≤ 7 * Fintype.card V) ∧
      (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
        ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 12 * ∑ v ∈ Q, w v ≤ 7 * ∑ v : V, w v) ∧
      (∀ [DecidableEq V] [Nonempty V] [DecidableRel (hrToDPCG D).adj]
        [Fintype (DPCG.QKSet (hrToDPCG D) 2)] [Nonempty (DPCG.QKSet (hrToDPCG D) 2)],
        DPCG.vQK (hrToDPCG D) 2 ≤ 7 / 12)) := by
  rcases hcol with ⟨f, hf2, hfadj⟩
  have hfadj_D : ∀ u v : V, D.adj u v → Disjoint (f u) (f v) := fun u v huv => hfadj u v (Or.inl huv)
  have hkp : HasKPCoverProb D Finset.univ (5 / 12 : ℝ) :=
    twoFoldNineColoring_kp_cover_five_twelfths D Finset.univ f (fun v _ => hf2 v) (fun u _ v _ huv => hfadj_D u v huv)
  have hcov_all : ∀ [DecidableEq V], (hrToCov D).HasCovGe (5 / 12 : ℝ) ∧ (5 / 12 : ℝ) ≤ (hrToCov D).gammaCov := by
    intro _
    have hcov : (hrToCov D).HasCovGe (5 / 12 : ℝ) := by
      intro w hw
      rcases hkp with ⟨μ, hμ_prob, hμ_cov⟩
      let KP : Finset (Finset V) := (Finset.univ : Finset V).powerset.filter D.IsKernelPerfect
      have hKP_ne : KP.Nonempty := by
        refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun U hU => ?_⟩⟩
        rw [Finset.subset_empty.mp hU]
        exact ⟨∅, Finset.Subset.rfl, fun _ h => False.elim (Finset.notMem_empty _ h), Finset.empty_subset _⟩
      obtain ⟨K, hK_mem, hK_max⟩ := KP.exists_max_image (fun K => ∑ v ∈ K, w v) hKP_ne
      have havg : (5 / 12 : ℝ) * (∑ v : V, w v) ≤ ∑ v ∈ K, w v := by
        have hswap : ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) =
            ∑ v : V, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) := by
          have h1 : ∀ K' ∈ KP, μ K' * (∑ v ∈ K', w v) = ∑ v : V, if v ∈ K' then w v * μ K' else 0 := fun K' _ => by
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hf : Finset.univ.filter (fun v => v ∈ K') = K' := by ext v; simp
            rw [hf]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K' _ => by split_ifs <;> ring
        calc (5 / 12 : ℝ) * (∑ v : V, w v)
            = ∑ v : V, w v * (5 / 12 : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => mul_comm _ _
          _ ≤ ∑ v : V, w v * (∑ K' ∈ KP, if v ∈ K' then μ K' else 0) :=
              Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
                ((hμ_cov v (Finset.mem_univ v)).trans_eq (Finset.sum_congr rfl fun K' _ => by split_ifs <;> rfl))
                (hw v)
          _ = ∑ K' ∈ KP, μ K' * (∑ v ∈ K', w v) := hswap.symm
          _ ≤ ∑ K' ∈ KP, μ K' * (∑ v ∈ K, w v) :=
              Finset.sum_le_sum fun K' hK' => mul_le_mul_of_nonneg_left (hK_max K' hK') (hμ_prob.1 K' hK')
          _ = (∑ K' ∈ KP, μ K') * (∑ v ∈ K, w v) := (Finset.sum_mul _ _ _).symm
          _ = ∑ v ∈ K, w v := by rw [hμ_prob.2.2, one_mul]
      obtain ⟨Q, hQ_qk, hK_cl, _⟩ := target_lemma_global_kp D K (Finset.mem_filter.mp hK_mem).2
      refine ⟨Q, (hrToCov_isQuasiKernel_iff D Q).mpr hQ_qk, havg.trans ?_⟩
      have hsub : K ⊆ (hrToCov D).closedIn Q := by
        intro v hv
        have := hK_cl hv
        rw [D.mem_closedIn] at this
        rcases this with hvQ | ⟨q, hq, hvq⟩
        · exact (hrToCov D).subset_closedIn Q hvQ
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨q, hq, hvq⟩⟩)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
    refine ⟨hcov, ?_⟩
    by_cases hE : IsEmpty V
    · rw [Coverage.Digraph.gammaCov_of_isEmpty]; norm_num
    · have : Nonempty V := not_isEmpty_iff.mp hE
      exact ((hrToCov D).hasCovGe_iff_le_gammaCov _).mp hcov
  refine ⟨hkp, hcov_all, fun hsf => ?_⟩
  have hload : HasQKLoadLe D (7 / 12 : ℝ) := by
    have h1 : (7 / 12 : ℝ) = 1 - (5 / 12 : ℝ) := by norm_num
    rw [h1]
    refine kp_cover_exit_vQK_dist D hsf (by norm_num : (5 / 12 : ℝ) ≤ 1 / 2) (fun S _ ex _ => ?_)
    exact twoFoldNineColoring_kp_cover_five_twelfths D (S.image ex) f (fun v _ => hf2 v)
      (fun u _ v _ huv => hfadj_D u v huv)
  refine ⟨hload, ?_, ?_, ?_⟩
  · intro _
    have hq := q2_le_of_hr_probDist (hrToCov D) hload
    have hq12 : (12 * (hrToCov D).q2 : ℝ) ≤ (7 * Fintype.card V : ℝ) := by linarith
    exact_mod_cast hq12
  · intro w hw
    rcases hload with ⟨μ, hprob, hmarg⟩
    obtain ⟨Q, hQ, hQw⟩ := BoundedTreewidth.weighted_qk_of_membership_dist D hprob hmarg w hw
    exact ⟨Q, hQ, by linarith⟩
  · intro _ _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (hrToDPCG D) hload

end TwoFoldNineBridge

/-! ## Section 4: Zero-4CT Cranston–Rabern Two-Fold 9-Coloring on Planar `CombMap`s (Theorem 5, §6.1–6.2) -/

section PlanarTwoFoldNine

open DATG.Core.PlanarDuality
open DATG.Core.MapContraction

/-- Local cyclic-orbit power enumeration: for any permutation `π` on a finite type `α` and element
`a : α`, `k ↦ (π ^ k.1) a` is a bijection from `Fin (orbitSize π (orbitOf π a))` onto the orbit of `a`. -/
private lemma orbit_pow_bijection_local {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (a : α) :
    let m := orbitSize π (orbitOf π a)
    Function.Injective (fun k : Fin m => (π ^ k.1) a) ∧
    (π ^ m) a = a ∧
    (∀ x : α, orbitOf π x = orbitOf π a ↔ ∃ k : Fin m, (π ^ k.1) a = x) := by
  intro m
  have hex_pos : ∃ p : ℕ, 0 < p ∧ (π ^ p) a = a := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (π ^ k) a)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, by omega, (π ^ i).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
    · refine ⟨i - j, by omega, (π ^ j).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
  let p := Nat.find hex_pos
  have hp_pos : 0 < p := (Nat.find_spec hex_pos).1
  have hp_fix : (π ^ p) a = a := (Nat.find_spec hex_pos).2
  have hp_inj : Function.Injective (fun k : Fin p => (π ^ k.1) a) := by
    intro i j hij
    by_contra hne
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hfix : (π ^ (j.1 - i.1)) a = a := (π ^ i.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact hij.symm)
      exact Nat.find_min hex_pos (by omega : j.1 - i.1 < p) ⟨by omega, hfix⟩
    · have hfix : (π ^ (i.1 - j.1)) a = a := (π ^ j.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]; exact hij)
      exact Nat.find_min hex_pos (by omega : i.1 - j.1 < p) ⟨by omega, hfix⟩
  have hpow_mod : ∀ n : ℕ, (π ^ n) a = (π ^ (n % p)) a := by
    intro n
    have hq : ∀ q : ℕ, (π ^ (p * q)) a = a := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
    conv_lhs => rw [← Nat.div_add_mod n p, add_comm]
    rw [pow_add, Equiv.Perm.mul_apply, hq (n / p)]
  have hmem_iff : ∀ x : α, orbitOf π x = orbitOf π a ↔ ∃ k : Fin p, (π ^ k.1) a = x := by
    intro x
    rw [orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, hn⟩
      have h1 : (π ^ (p - n % p)) ((π ^ n) x) = (π ^ (p - n % p)) a := congrArg _ hn
      have h2 : (π ^ (p - n % p)) ((π ^ n) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        have hmul : ∃ q, p - n % p + n = p * q := ⟨n / p + 1, by
          have hdm := Nat.div_add_mod n p; have hml := Nat.mod_lt n hp_pos
          rw [Nat.mul_succ]; omega⟩
        rcases hmul with ⟨q, hq⟩
        rw [hq]
        have hinv : ∀ k : ℕ, (π ^ k) a = a → (π ^ k) x = x := fun k hk => by
          have hcomm := congrArg (π ^ k) hn.symm
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm k n, pow_add, Equiv.Perm.mul_apply] at hcomm
          exact (π ^ n).injective (by rw [← hcomm, hk, hn])
        have hqp : ∀ q : ℕ, (π ^ (p * q)) a = a := fun q => by
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
        exact hinv (p * q) (hqp q)
      refine ⟨⟨(p - n % p) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
      rw [← hpow_mod, ← h1, h2]
    · rintro ⟨k, rfl⟩
      refine ⟨p - k.1, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt k.2), hp_fix]
  have hm_eq : m = p := by
    have hset : Finset.univ.filter (fun x : α => orbitOf π x = orbitOf π a) =
        Finset.univ.image (fun k : Fin p => (π ^ k.1) a) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmem_iff]
    dsimp only [m, orbitSize]
    rw [hset, Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  rw [hm_eq]
  exact ⟨hp_inj, hp_fix, hmem_iff⟩

/-- Helper: `hasTwoFoldNineColoring` transfers across any simple-graph homomorphism `g : G₁ →g G₂`. -/
private lemma hasTwoFoldNineColoring_of_hom {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ →g G₂) (h : HasTwoFoldNineColoring G₂) : HasTwoFoldNineColoring G₁ := by
  rcases h with ⟨f, hf2, hfadj⟩
  exact ⟨fun v => f (φ v), fun v => hf2 (φ v), fun u v huv => hfadj (φ u) (φ v) (φ.map_rel' huv)⟩

/-- Helper: transport a `CombMap D₁` along any bijection `e : D₁ ≃ D₂`. -/
private def combMapTransport {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M : CombMap D₁) (e : D₁ ≃ D₂) : CombMap D₂ where
  α := e.symm.trans (M.α.trans e)
  σ := e.symm.trans (M.σ.trans e)
  α_invol x := by simp [M.α_invol]
  α_ne x h := M.α_ne (e.symm x) (e.injective (by simpa using h))

private lemma combMapTransport_invariants {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M : CombMap D₁) (e : D₁ ≃ D₂) :
    let M' := combMapTransport M e
    M'.numVertices = M.numVertices ∧
    M'.numEdges = M.numEdges ∧
    M'.numFaces = M.numFaces ∧
    M'.numComps = M.numComps ∧
    (M'.IsPlanarMap ↔ M.IsPlanarMap) ∧
    (M'.IsSimpleMap ↔ M.IsSimpleMap) ∧
    (HasTwoFoldNineColoring M'.toSimpleGraph ↔ HasTwoFoldNineColoring M.toSimpleGraph) := by
  intro M'
  have hσ_eq : M'.σ = e.symm.trans (M.σ.trans e) := rfl
  have hα_eq : M'.α = e.symm.trans (M.α.trans e) := rfl
  have hφ_eq : M'.φ = e.symm.trans (M.φ.trans e) := by
    ext x
    have hinv : M'.σ⁻¹ = e.symm.trans (M.σ⁻¹.trans e) :=
      (eq_inv_of_mul_eq_one_right (by ext z; simp [M', combMapTransport])).symm
    change M'.σ⁻¹ (M'.α x) = e (M.σ⁻¹ (M.α (e.symm x)))
    rw [hinv]; simp [M', combMapTransport]
  have hV : M'.numVertices = M.numVertices := numOrbits_conj_equiv e M.σ
  have hE : M'.numEdges = M.numEdges := numOrbits_conj_equiv e M.α
  have hF : M'.numFaces = M.numFaces := by
    unfold CombMap.numFaces; rw [hφ_eq]; exact numOrbits_conj_equiv e M.φ
  have hsc : ∀ x y : D₁, M'.σ.SameCycle (e x) (e y) ↔ M.σ.SameCycle x y := fun x y => by
    simp only [sameCycle_iff_exists_nat_pow]
    have hpow : ∀ n : ℕ, (M'.σ ^ n) (e x) = e ((M.σ ^ n) x) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [M', combMapTransport]
    constructor <;> rintro ⟨n, hn⟩
    · exact ⟨n, e.injective ((hpow n).symm.trans hn)⟩
    · exact ⟨n, (hpow n).trans (congrArg e hn)⟩
  have hvert : ∀ x y : D₁, M'.vertOf (e x) = M'.vertOf (e y) ↔ M.vertOf x = M.vertOf y := fun x y => by
    simp only [CombMap.vertOf, orbitOf_eq_iff]; exact hsc x y
  have hC : M'.numComps = M.numComps := Fintype.card_congr
    { toFun := Quotient.lift (fun x => M.compOf (e.symm x)) fun x y h => M.compOf_eq_iff.mpr (by
        induction h with
        | rel u v huv => rcases huv with rfl | rfl
                         · simpa [M', combMapTransport] using M.compRel_σ (e.symm u)
                         · simpa [M', combMapTransport] using M.compRel_α (e.symm u)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      invFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h => M'.compOf_eq_iff.mpr (by
        induction h with
        | rel u v huv => rcases huv with rfl | rfl
                         · simpa [M', combMapTransport] using M'.compRel_σ (e u)
                         · simpa [M', combMapTransport] using M'.compRel_α (e u)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; change M'.compOf (e (e.symm x)) = M'.compOf x; simp
      right_inv := fun c => by obtain ⟨x, rfl⟩ := M.compOf_surjective c; change M.compOf (e.symm (e x)) = M.compOf x; simp }
  have hP_iff : M'.IsPlanarMap ↔ M.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV, hE, hF, hC]
  have hS_iff : M'.IsSimpleMap ↔ M.IsSimpleMap := by
    constructor
    · rintro ⟨hnl, hnp⟩
      refine ⟨fun d h => hnl (e d) (by simpa [M', combMapTransport] using (hvert d (M.α d)).mpr h), fun d₁ d₂ h1 h2 => ?_⟩
      exact e.injective (hnp (e d₁) (e d₂) ((hvert d₁ d₂).mpr h1) (by simpa [M', combMapTransport] using (hvert (M.α d₁) (M.α d₂)).mpr h2))
    · rintro ⟨hnl, hnp⟩
      refine ⟨fun x h => hnl (e.symm x) ((hvert (e.symm x) (M.α (e.symm x))).mp (by simpa [M', combMapTransport] using h)),
        fun x y h1 h2 => ?_⟩
      have heq := hnp (e.symm x) (e.symm y)
        ((hvert (e.symm x) (e.symm y)).mp (by simpa using h1))
        ((hvert (M.α (e.symm x)) (M.α (e.symm y))).mp (by simpa [M', combMapTransport] using h2))
      exact e.symm.injective heq
  let ι : M.Vertex ≃ M'.Vertex :=
    { toFun := Quotient.lift (fun x => M'.vertOf (e x)) fun x y h => (hvert x y).mpr (orbitOf_eq_iff.mpr h)
      invFun := Quotient.lift (fun x => M.vertOf (e.symm x)) fun x y h =>
        (hvert (e.symm x) (e.symm y)).mp (by
          have h' : M'.vertOf x = M'.vertOf y := orbitOf_eq_iff.mpr h
          simpa using h')
      left_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ v; change M.vertOf (e.symm (e x)) = M.vertOf x; simp
      right_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v; change M'.vertOf (e (e.symm x)) = M'.vertOf x; simp }
  have hadj_iff : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ M'.toSimpleGraph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, d, rfl, rfl⟩
      refine ⟨fun h => hne (ι.injective h), e d, rfl, ?_⟩
      have hαd : M'.α (e d) = e (M.α d) := by simp [M', combMapTransport]
      rw [hαd]; rfl
    · rintro ⟨hne, x, h1, h2⟩
      refine ⟨fun h => hne (congrArg ι h), e.symm x, ?_, ?_⟩
      · exact ι.injective (by change M'.vertOf (e (e.symm x)) = ι u; simpa using h1)
      · exact ι.injective (by change M'.vertOf (e (M.α (e.symm x))) = ι v; simpa [M', combMapTransport] using h2)
  have hcol_iff : HasTwoFoldNineColoring M'.toSimpleGraph ↔ HasTwoFoldNineColoring M.toSimpleGraph :=
    ⟨hasTwoFoldNineColoring_of_hom ⟨ι, fun {u v} h => (hadj_iff u v).mp h⟩,
     hasTwoFoldNineColoring_of_hom ⟨ι.symm, fun {u v} h => (hadj_iff (ι.symm u) (ι.symm v)).mpr (by simpa using h)⟩⟩
  exact ⟨hV, hE, hF, hC, hP_iff, hS_iff, hcol_iff⟩

/-- **Planar Map Simplification (`simplify_planar_map`):**
Every finite planar `CombMap` (allowing loops and parallel edges) can be simplified by deleting loops
and duplicate edges into a SIMPLE planar `CombMap M'` with `M'.numVertices ≤ M.numVertices` whose
2-fold 9-colorability immediately implies 2-fold 9-colorability of `M.toSimpleGraph`! -/
private lemma simplify_planar_map :
    ∀ (m : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = m → M.IsPlanarMap →
      ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D'),
        M'.IsPlanarMap ∧ M'.IsSimpleMap ∧ M'.numVertices ≤ M.numVertices ∧
        (HasTwoFoldNineColoring M'.toSimpleGraph → HasTwoFoldNineColoring M.toSimpleGraph) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D _ _ M hm hP
    by_cases hS : M.IsSimpleMap
    · exact ⟨D, inferInstance, inferInstance, M, hP, hS, le_rfl, id⟩
    · have hdel_vle : ∀ d₀ : D, (M.deleteEdge d₀).numVertices ≤ M.numVertices := fun d₀ => by
        have hdrop := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
        change (M.numVertices : ℤ) - ((M.deleteEdge d₀).numVertices : ℤ) = _ at hdrop
        split_ifs at hdrop <;> omega
      have hdel_lift : ∀ d₀ : D,
          (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
            ∃ x : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}, M.vertOf x.1 = u ∧ M.vertOf (M.α x.1) = v) →
          HasTwoFoldNineColoring (M.deleteEdge d₀).toSimpleGraph →
          HasTwoFoldNineColoring M.toSimpleGraph := by
        intro d₀ hkeep ⟨f', hf'2, hf'adj⟩
        let ι : (M.deleteEdge d₀).Vertex → M.Vertex :=
          Quotient.lift (fun x => M.vertOf x.1) fun x y h =>
            (M.deleteEdge_vertOf_eq_iff d₀ x y).mp (orbitOf_eq_iff.mpr h)
        have hι_inj : Function.Injective ι := fun v₁ v₂ h => by
          obtain ⟨x₁, rfl⟩ := orbitOf_surjective (M.deleteEdge d₀).σ v₁
          obtain ⟨x₂, rfl⟩ := orbitOf_surjective (M.deleteEdge d₀).σ v₂
          exact (M.deleteEdge_vertOf_eq_iff d₀ x₁ x₂).mpr h
        let f : M.Vertex → Finset (Fin 9) := fun v =>
          if h : ∃ v', ι v' = v then f' h.choose else ({0, 1} : Finset (Fin 9))
        refine ⟨f, fun v => ?_, fun u v huv => ?_⟩
        · dsimp only [f]; split_ifs with h
          · exact hf'2 h.choose
          · decide
        · obtain ⟨x, hxu, hxv⟩ := hkeep u v huv
          have hu_ex : ∃ v', ι v' = u := ⟨(M.deleteEdge d₀).vertOf x, hxu⟩
          have hv_ex : ∃ v', ι v' = v := ⟨(M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x), hxv⟩
          have hfu : f u = f' ((M.deleteEdge d₀).vertOf x) := by
            simp only [f, hu_ex, ↓reduceDIte]
            exact congrArg f' (hι_inj (hu_ex.choose_spec.trans hxu.symm))
          have hfv : f v = f' ((M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x)) := by
            simp only [f, hv_ex, ↓reduceDIte]
            exact congrArg f' (hι_inj (hv_ex.choose_spec.trans hxv.symm))
          rw [hfu, hfv]
          refine hf'adj _ _ ⟨fun heq => huv.1 (hxu.symm.trans ((congrArg ι heq).trans hxv)), x, rfl, rfl⟩
      by_cases hloop : ∃ d₀ : D, M.vertOf d₀ = M.vertOf (M.α d₀)
      · obtain ⟨d₀, hloop0⟩ := hloop
        have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < m := by
          have := M.deleteEdge_card d₀; omega
        obtain ⟨D', hF', hDec', M', hP', hS', hV', hcol'⟩ :=
          ih _ hcard_lt (M.deleteEdge d₀) rfl (M.isPlanarMap_deleteEdge hP d₀)
        refine ⟨D', hF', hDec', M', hP', hS', hV'.trans (hdel_vle d₀), fun hc =>
          hdel_lift d₀ (fun u v ⟨hne, d, hdu, hdv⟩ => ?_) (hcol' hc)⟩
        have hd0 : d ≠ d₀ := fun h => hne (by subst h; exact hdu.symm.trans (hloop0.trans hdv))
        have hd1 : d ≠ M.α d₀ := fun h => hne (by subst h; rw [M.α_invol] at hdv; exact hdu.symm.trans (hloop0.symm.trans hdv))
        exact ⟨⟨d, hd0, hd1⟩, hdu, hdv⟩
      · push Not at hloop
        have hpar : ∃ d₁ d₂ : D, d₁ ≠ d₂ ∧ M.vertOf d₁ = M.vertOf d₂ ∧ M.vertOf (M.α d₁) = M.vertOf (M.α d₂) := by
          by_contra hnone; push Not at hnone
          exact hS ⟨hloop, fun d₁ d₂ h1 h2 => by by_contra hne; exact hnone d₁ d₂ hne h1 h2⟩
        obtain ⟨d₁, d₂, hne12, h1, h2⟩ := hpar
        have hcard_lt : Fintype.card {d : D // d ≠ d₁ ∧ d ≠ M.α d₁} < m := by
          have := M.deleteEdge_card d₁; omega
        obtain ⟨D', hF', hDec', M', hP', hS', hV', hcol'⟩ :=
          ih _ hcard_lt (M.deleteEdge d₁) rfl (M.isPlanarMap_deleteEdge hP d₁)
        refine ⟨D', hF', hDec', M', hP', hS', hV'.trans (hdel_vle d₁), fun hc =>
          hdel_lift d₁ (fun u v ⟨_, d, hdu, hdv⟩ => ?_) (hcol' hc)⟩
        have hd2_ne_α1 : d₂ ≠ M.α d₁ := fun h => hloop d₁ (h1.trans (by rw [h]))
        by_cases hdd1 : d = d₁
        · subst hdd1; exact ⟨⟨d₂, hne12.symm, hd2_ne_α1⟩, h1.symm.trans hdu, h2.symm.trans hdv⟩
        · by_cases hdd1' : d = M.α d₁
          · subst hdd1'
            have hα2_ne_1 : M.α d₂ ≠ d₁ := fun h => hloop d₂ (by rw [h]; exact h1.symm)
            have hα2_ne_α1 : M.α d₂ ≠ M.α d₁ := fun h => hne12 (M.α.injective h).symm
            exact ⟨⟨M.α d₂, hα2_ne_1, hα2_ne_α1⟩, h2.symm.trans hdu, by rw [M.α_invol] at hdv ⊢; exact h1.symm.trans hdv⟩
          · exact ⟨⟨d, hdd1, hdd1'⟩, hdu, hdv⟩

/-- **Add an Edge Between Two Distinct Corners (`addEdgeAtCorners`):**
Inserts a new edge `{Sum.inr false, Sum.inr true}` directly after `d₁` and `d₂` (`d₁ ≠ d₂`) in
the vertex rotation `M.σ` of `M : CombMap D`. Deleting `Sum.inr false` recovers `M` up to
canonical bijection, and adding the edge preserves planarity whenever `d₁, d₂` share a face OR lie
in distinct connected components. -/
private def addEdgeAtCorners {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₁ d₂ : D) (hne : d₁ ≠ d₂) : CombMap (D ⊕ Bool) where
  α :=
    { toFun := fun x => match x with
        | Sum.inl d => Sum.inl (M.α d)
        | Sum.inr b => Sum.inr (!b)
      invFun := fun x => match x with
        | Sum.inl d => Sum.inl (M.α d)
        | Sum.inr b => Sum.inr (!b)
      left_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
      right_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl }
  σ :=
    { toFun := fun x => match x with
        | Sum.inl d => if d = d₁ then Sum.inr false else if d = d₂ then Sum.inr true else Sum.inl (M.σ d)
        | Sum.inr false => Sum.inl (M.σ d₁)
        | Sum.inr true => Sum.inl (M.σ d₂)
      invFun := fun x => match x with
        | Sum.inl d => if d = M.σ d₁ then Sum.inr false else if d = M.σ d₂ then Sum.inr true else Sum.inl (M.σ⁻¹ d)
        | Sum.inr false => Sum.inl d₁
        | Sum.inr true => Sum.inl d₂
      left_inv := fun x => by
        cases x with
        | inl d =>
          dsimp only
          by_cases h1 : d = d₁
          · subst h1; simp
          · by_cases h2 : d = d₂
            · subst h2; simp [h1]
            · have hs1 : M.σ d ≠ M.σ d₁ := fun h => h1 (M.σ.injective h)
              have hs2 : M.σ d ≠ M.σ d₂ := fun h => h2 (M.σ.injective h)
              simp [h1, h2, hs1, hs2]
        | inr b =>
          cases b with
          | false => simp
          | true =>
            have hsne : M.σ d₂ ≠ M.σ d₁ := fun h => hne (M.σ.injective h).symm
            simp [hsne]
      right_inv := fun x => by
        cases x with
        | inl d =>
          dsimp only
          by_cases h1 : d = M.σ d₁
          · subst h1; simp
          · by_cases h2 : d = M.σ d₂
            · subst h2; simp [h1]
            · have hs1 : M.σ⁻¹ d ≠ d₁ := fun h => h1 (by rw [← h]; exact (M.σ.apply_symm_apply d).symm)
              have hs2 : M.σ⁻¹ d ≠ d₂ := fun h => h2 (by rw [← h]; exact (M.σ.apply_symm_apply d).symm)
              simp only [h1, h2, hs1, hs2, ↓reduceIte]
              exact congrArg Sum.inl (M.σ.apply_symm_apply d)
        | inr b =>
          cases b with
          | false => simp
          | true => simp [hne.symm] }
  α_invol x := by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
  α_ne x h := by cases x with | inl d => exact M.α_ne d (Sum.inl.inj h) | inr b => cases b <;> simp at h

private lemma faceOf_eq_imp_compOf_eq {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) {x y : D} (h : M.faceOf x = M.faceOf y) : M.compOf x = M.compOf y := by
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.φ x y).mp (orbitOf_eq_iff.mp h)
  rw [← hn]; clear hn h y
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.compOf_φ, ih]

private lemma addEdgeAtCorners_props {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) {d₁ d₂ : D} (hne : d₁ ≠ d₂) :
    let M' := addEdgeAtCorners M d₁ d₂ hne
    M'.numVertices = M.numVertices ∧
    M'.numEdges = M.numEdges + 1 ∧
    (M'.numFaces : ℤ) = (M.numFaces : ℤ) + (if M.faceOf d₁ = M.faceOf d₂ then 1 else -1) ∧
    (∀ x y : D, M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) ↔ M.vertOf x = M.vertOf y) ∧
    M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl d₁) ∧
    M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl d₂) ∧
    M'.φ (Sum.inr false) = Sum.inl d₂ ∧
    M'.φ (Sum.inr true) = Sum.inl d₁ ∧
    (∀ x : D, M'.φ (Sum.inl x) =
      if M.φ x = d₁ then Sum.inr false else if M.φ x = d₂ then Sum.inr true else Sum.inl (M.φ x)) ∧
    (M.IsPlanarMap → (M.faceOf d₁ = M.faceOf d₂ ∨ M.compOf d₁ ≠ M.compOf d₂) → M'.IsPlanarMap) ∧
    (M.faceOf d₁ = M.faceOf d₂ → M'.numComps = M.numComps) ∧
    (M.IsSimpleMap → M.vertOf d₁ ≠ M.vertOf d₂ → ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → M'.IsSimpleMap) ∧
    (HasTwoFoldNineColoring M'.toSimpleGraph → HasTwoFoldNineColoring M.toSimpleGraph) := by
  intro M'
  let e₀ : D ⊕ Bool := Sum.inr false
  let e₁ : D ⊕ Bool := Sum.inr true
  have hαe₀ : M'.α e₀ = e₁ := rfl
  have hαe₁ : M'.α e₁ = e₀ := rfl
  let eDel : D ≃ {x : D ⊕ Bool // x ≠ e₀ ∧ x ≠ e₁} :=
    { toFun := fun d => ⟨Sum.inl d, by simp [e₀], by simp [e₁]⟩
      invFun := fun x => match h : x.1 with
        | Sum.inl d => d
        | Sum.inr false => False.elim (x.2.1 h)
        | Sum.inr true => False.elim (x.2.2 h)
      left_inv := fun _ => rfl
      right_inv := fun x => by
        rcases x with ⟨v, h0, h1⟩
        cases v with
        | inl d => rfl
        | inr b => cases b with | false => exact False.elim (h0 rfl) | true => exact False.elim (h1 rfl) }
  have hdel_eq : M'.deleteEdge e₀ = combMapTransport M eDel := by
    have hα_sub : (M'.deleteEdge e₀).α = (combMapTransport M eDel).α := by
      ext ⟨v, h0, h1⟩; cases v with
      | inl d => rfl
      | inr b => cases b with | false => exact False.elim (h0 rfl) | true => exact False.elim (h1 rfl)
    have hσ_sub : (M'.deleteEdge e₀).σ = (combMapTransport M eDel).σ := by
      ext ⟨v, h0, h1⟩
      cases v with
      | inl d =>
        change ((spliceOutPair M'.σ (M'.α_ne e₀).symm) ⟨Sum.inl d, h0, h1⟩).1 = Sum.inl (M.σ d)
        rw [spliceOutPair_apply_val]
        by_cases hd1 : d = d₁
        · subst hd1
          have hstep : M'.σ (Sum.inl d) = e₀ := by simp [M', addEdgeAtCorners, e₀]
          have hstep0 : M'.σ e₀ = Sum.inl (M.σ d) := rfl
          have hne1 : Sum.inl (M.σ d) ≠ M'.α e₀ := by simp [hαe₀, e₁]
          rw [hstep, ite_eq_left rfl, hstep0, ite_eq_right hne1]
        · by_cases hd2 : d = d₂
          · subst hd2
            have hstep : M'.σ (Sum.inl d) = M'.α e₀ := by rw [hαe₀]; simp [M', addEdgeAtCorners, hd1, e₁]
            have hne0 : M'.α e₀ ≠ e₀ := M'.α_ne e₀
            have hstep1 : M'.σ (M'.α e₀) = Sum.inl (M.σ d) := rfl
            have hne0' : Sum.inl (M.σ d) ≠ e₀ := by simp [e₀]
            rw [hstep, ite_eq_right hne0, ite_eq_left rfl, hstep1, ite_eq_right hne0']
          · have hstep : M'.σ (Sum.inl d) = Sum.inl (M.σ d) := by simp [M', addEdgeAtCorners, hd1, hd2]
            rw [hstep, ite_eq_right (by simp [e₀]), ite_eq_right (by simp [hαe₀, e₁])]
      | inr b => cases b with | false => exact False.elim (h0 rfl) | true => exact False.elim (h1 rfl)
    cases h1 : M'.deleteEdge e₀
    cases h2 : combMapTransport M eDel
    rw [h1, h2] at hα_sub hσ_sub; dsimp only at hα_sub hσ_sub; subst hα_sub; subst hσ_sub; rfl
  have hinv := combMapTransport_invariants M eDel
  rw [← hdel_eq] at hinv
  have hσ_ne0 : M'.σ e₀ ≠ e₀ := by simp [M', addEdgeAtCorners, e₀]
  have hσ_ne1 : M'.σ (M'.α e₀) ≠ M'.α e₀ := by rw [hαe₀]; simp [M', addEdgeAtCorners, e₁]
  have hσ_no2 : ¬ (M'.σ e₀ = M'.α e₀ ∧ M'.σ (M'.α e₀) = e₀) := by rw [hαe₀]; simp [M', addEdgeAtCorners, e₀, e₁]
  have hV : M'.numVertices = M.numVertices := by
    have hsp := numOrbits_spliceOutPair M'.σ (M'.α_ne e₀).symm
    simp only [hσ_ne0, hσ_ne1, hσ_no2, and_false, false_and, or_self, ite_false] at hsp
    have hVdel : (M'.deleteEdge e₀).numVertices = M.numVertices := hinv.1
    change (M'.numVertices : ℤ) - ((M'.deleteEdge e₀).numVertices : ℤ) = 0 at hsp
    omega
  have hE : M'.numEdges = M.numEdges + 1 := by
    have := M'.deleteEdge_numEdges e₀; have hEdel : (M'.deleteEdge e₀).numEdges = M.numEdges := hinv.2.1; omega
  have hφ_e0 : M'.φ e₀ = Sum.inl d₂ := rfl
  have hφ_e1 : M'.φ e₁ = Sum.inl d₁ := rfl
  have hφ_inl : ∀ x : D, M'.φ (Sum.inl x) =
      if M.φ x = d₁ then e₀ else if M.φ x = d₂ then e₁ else Sum.inl (M.φ x) := fun x => by
    change (M'.σ⁻¹ (Sum.inl (M.α x))) = _
    change (if M.α x = M.σ d₁ then e₀ else if M.α x = M.σ d₂ then e₁ else Sum.inl (M.σ⁻¹ (M.α x))) = _
    have h1 : M.α x = M.σ d₁ ↔ M.φ x = d₁ := by
      rw [CombMap.φ_apply]; exact ⟨fun h => by rw [h]; exact M.σ.symm_apply_apply d₁, fun h => by rw [← h]; exact (M.σ.apply_symm_apply (M.α x)).symm⟩
    have h2 : M.α x = M.σ d₂ ↔ M.φ x = d₂ := by
      rw [CombMap.φ_apply]; exact ⟨fun h => by rw [h]; exact M.σ.symm_apply_apply d₂, fun h => by rw [← h]; exact (M.σ.apply_symm_apply (M.α x)).symm⟩
    simp only [h1, h2, CombMap.φ_apply]
    rfl
  have hF : (M'.numFaces : ℤ) = (M.numFaces : ℤ) + (if M.faceOf d₁ = M.faceOf d₂ then 1 else -1) := by
    let ψ : Equiv.Perm (D ⊕ Bool) := M'.φ * Equiv.swap e₀ e₁
    have hψ_e0 : ψ e₀ = Sum.inl d₁ := by simp [ψ, Equiv.Perm.mul_apply, hφ_e1]
    have hψ_e1 : ψ e₁ = Sum.inl d₂ := by simp [ψ, Equiv.Perm.mul_apply, hφ_e0]
    have hψ_ne0 : ψ e₀ ≠ e₀ := by rw [hψ_e0]; simp [e₀]
    have hψ_ne1 : ψ e₁ ≠ e₁ := by rw [hψ_e1]; simp [e₁]
    have hψ_no2 : ¬ (ψ e₀ = e₁ ∧ ψ e₁ = e₀) := by rw [hψ_e0]; simp [e₁]
    have hsp := numOrbits_spliceOutPair ψ (show e₀ ≠ e₁ by simp [e₀, e₁])
    simp only [hψ_ne0, hψ_ne1, hψ_no2, and_false, false_and, or_self, ite_false] at hsp
    have hdelφ : (M'.deleteEdge e₀).φ = spliceOutPair ψ (show e₀ ≠ e₁ by simp [e₀, e₁]) := M'.deleteEdge_φ e₀
    have hψ_orb : numOrbits ψ = M.numFaces := by
      have hFdel : (M'.deleteEdge e₀).numFaces = M.numFaces := hinv.2.2.1
      rw [← hdelφ] at hsp
      change (numOrbits ψ : ℤ) - ((M'.deleteEdge e₀).numFaces : ℤ) = 0 at hsp
      omega
    have hback : M'.φ = ψ * Equiv.swap e₀ e₁ := by ext z; simp [ψ]
    have hsw := numOrbits_mul_swap ψ (show e₀ ≠ e₁ by simp [e₀, e₁])
    rw [← hback, hψ_orb] at hsw
    have hsc_iff : ψ.SameCycle e₀ e₁ ↔ M.faceOf d₁ = M.faceOf d₂ := by
      have h1 : ψ.SameCycle e₀ e₁ ↔ ψ.SameCycle (Sum.inl d₁) (Sum.inl d₂) := by
        constructor
        · intro h; exact ((hψ_e0 ▸ sameCycle_apply ψ e₀).symm.trans h).trans (hψ_e1 ▸ sameCycle_apply ψ e₁)
        · intro h; exact ((hψ_e0 ▸ sameCycle_apply ψ e₀).trans h).trans (hψ_e1 ▸ sameCycle_apply ψ e₁).symm
      rw [h1]
      change ψ.SameCycle (eDel d₁).1 (eDel d₂).1 ↔ _
      rw [← spliceOutPair_sameCycle_iff ψ (show e₀ ≠ e₁ by simp [e₀, e₁]) (eDel d₁) (eDel d₂),
        ← hdelφ]
      let φtr : Equiv.Perm {x : D ⊕ Bool // x ≠ e₀ ∧ x ≠ e₁} := eDel.symm.trans (M.φ.trans eDel)
      have hφ_tr : (M'.deleteEdge e₀).φ = φtr := by
        rw [hdel_eq]; apply Equiv.ext; intro x
        have hinvσ : (combMapTransport M eDel).σ⁻¹ = eDel.symm.trans (M.σ⁻¹.trans eDel) :=
          (eq_inv_of_mul_eq_one_right (by ext z; simp [combMapTransport])).symm
        change (combMapTransport M eDel).σ⁻¹ ((combMapTransport M eDel).α x) = eDel (M.σ⁻¹ (M.α (eDel.symm x)))
        rw [hinvσ]
        change eDel (M.σ⁻¹ (eDel.symm (eDel (M.α (eDel.symm x))))) = eDel (M.σ⁻¹ (M.α (eDel.symm x)))
        rw [eDel.symm_apply_apply]
      rw [hφ_tr, CombMap.faceOf, CombMap.faceOf, orbitOf_eq_iff,
        sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
      have hpow : ∀ n : ℕ, (φtr ^ n) (eDel d₁) = eDel ((M.φ ^ n) d₁) := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [φtr]
      constructor <;> rintro ⟨n, hn⟩
      · exact ⟨n, eDel.injective ((hpow n).symm.trans hn)⟩
      · exact ⟨n, (hpow n).trans (congrArg eDel hn)⟩
    by_cases hc : M.faceOf d₁ = M.faceOf d₂
    · simp only [hc, hsc_iff.mpr hc, ite_true] at hsw ⊢; exact hsw
    · simp only [hc, mt hsc_iff.mp hc, ite_false] at hsw ⊢; exact hsw
  have hvert_inl : ∀ x y : D, M'.vertOf (Sum.inl x) = M'.vertOf (Sum.inl y) ↔ M.vertOf x = M.vertOf y := by
    intro x y
    change M'.vertOf (eDel x).1 = M'.vertOf (eDel y).1 ↔ _
    rw [← M'.deleteEdge_vertOf_eq_iff e₀ (eDel x) (eDel y), hdel_eq]
    change orbitOf (combMapTransport M eDel).σ (eDel x) = orbitOf (combMapTransport M eDel).σ (eDel y) ↔
      orbitOf M.σ x = orbitOf M.σ y
    rw [orbitOf_eq_iff, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
    have hpow : ∀ n : ℕ, ((combMapTransport M eDel).σ ^ n) (eDel x) = eDel ((M.σ ^ n) x) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]; simp [combMapTransport]
    constructor <;> rintro ⟨n, hn⟩
    · exact ⟨n, eDel.injective ((hpow n).symm.trans hn)⟩
    · exact ⟨n, (hpow n).trans (congrArg eDel hn)⟩
  have hve0 : M'.vertOf e₀ = M'.vertOf (Sum.inl d₁) := by
    have : M'.σ (Sum.inl d₁) = e₀ := by simp [M', addEdgeAtCorners, e₀]
    rw [← this, M'.vertOf_σ]
  have hve1 : M'.vertOf e₁ = M'.vertOf (Sum.inl d₂) := by
    have : M'.σ (Sum.inl d₂) = e₁ := by simp [M', addEdgeAtCorners, hne.symm, e₁]
    rw [← this, M'.vertOf_σ]
  have hcomp_lift : ∀ x y : D, M.compRel x y → M'.compRel (Sum.inl x) (Sum.inl y) := fun x y h => by
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · by_cases hu1 : u = d₁
        · subst hu1
          have h1 : M'.σ (Sum.inl u) = e₀ := by simp [M', addEdgeAtCorners, e₀]
          have h2 : M'.σ e₀ = Sum.inl (M.σ u) := rfl
          exact Relation.EqvGen.trans _ e₀ _ (h1 ▸ M'.compRel_σ (Sum.inl u)) (h2 ▸ M'.compRel_σ e₀)
        · by_cases hu2 : u = d₂
          · subst hu2
            have h1 : M'.σ (Sum.inl u) = e₁ := by simp [M', addEdgeAtCorners, hu1, e₁]
            have h2 : M'.σ e₁ = Sum.inl (M.σ u) := rfl
            exact Relation.EqvGen.trans _ e₁ _ (h1 ▸ M'.compRel_σ (Sum.inl u)) (h2 ▸ M'.compRel_σ e₁)
          · have h1 : M'.σ (Sum.inl u) = Sum.inl (M.σ u) := by simp [M', addEdgeAtCorners, hu1, hu2]
            exact h1 ▸ M'.compRel_σ (Sum.inl u)
      · exact M'.compRel_α (Sum.inl u)
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hce0 : M'.compOf e₀ = M'.compOf (Sum.inl d₁) := by
    have : M'.σ (Sum.inl d₁) = e₀ := by simp [M', addEdgeAtCorners, e₀]
    rw [← this, M'.compOf_σ]
  have hce1 : M'.compOf e₁ = M'.compOf (Sum.inl d₂) := by
    have : M'.σ (Sum.inl d₂) = e₁ := by simp [M', addEdgeAtCorners, hne.symm, e₁]
    rw [← this, M'.compOf_σ]
  have hcd12 : M'.compOf (Sum.inl d₁) = M'.compOf (Sum.inl d₂) := by
    rw [← hce0, ← hce1, ← hαe₀, M'.compOf_α]
  let proj : D ⊕ Bool → M.Comp := fun x => match x with
    | Sum.inl d => M.compOf d
    | Sum.inr false => M.compOf d₁
    | Sum.inr true => M.compOf d₂
  have hC_same : M.compOf d₁ = M.compOf d₂ → M'.numComps = M.numComps := fun hcd => Fintype.card_congr
    { toFun := Quotient.lift proj fun x y h => by
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · cases u with
            | inl d =>
              dsimp only [M', addEdgeAtCorners]
              by_cases h1 : d = d₁
              · subst h1; simp [proj]
              · by_cases h2 : d = d₂
                · subst h2; simp [h1, proj]
                · simp [h1, h2, proj, M.compOf_σ]
            | inr b => cases b with | false => simp [M', addEdgeAtCorners, proj, M.compOf_σ] | true => simp [M', addEdgeAtCorners, proj, M.compOf_σ]
          · cases u with
            | inl d => simp [M', addEdgeAtCorners, proj, M.compOf_α]
            | inr b => cases b with | false => exact hcd | true => exact hcd.symm
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      invFun := Quotient.lift (fun d => M'.compOf (Sum.inl d)) fun x y h => M'.compOf_eq_iff.mpr (hcomp_lift x y h)
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := M'.compOf_surjective c
        cases x with
        | inl d => rfl
        | inr b => cases b with | false => exact hce0.symm | true => exact hce1.symm
      right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
  have hC_diff : M.compOf d₁ ≠ M.compOf d₂ → M'.numComps + 1 = M.numComps := fun hcd => by
    let q : M.Comp → {c : M.Comp // c ≠ M.compOf d₂} := fun c =>
      if h : c = M.compOf d₂ then ⟨M.compOf d₁, hcd⟩ else ⟨c, h⟩
    have hq_inv : ∀ x y : D ⊕ Bool, M'.compRel x y → q (proj x) = q (proj y) := fun x y h => by
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · cases u with
          | inl d =>
            dsimp only [M', addEdgeAtCorners]
            by_cases h1 : d = d₁
            · subst h1; simp [proj]
            · by_cases h2 : d = d₂
              · subst h2; simp [h1, proj]
              · simp [h1, h2, proj, M.compOf_σ]
          | inr b => cases b with | false => simp [M', addEdgeAtCorners, proj, M.compOf_σ] | true => simp [M', addEdgeAtCorners, proj, M.compOf_σ]
        · cases u with
          | inl d => simp [M', addEdgeAtCorners, proj, M.compOf_α]
          | inr b => cases b with
            | false => simp [M', addEdgeAtCorners, proj, q, hcd]
            | true => simp [M', addEdgeAtCorners, proj, q, hcd]
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    have hcard := Fintype.card_congr (α := M'.Comp) (β := {c : M.Comp // c ≠ M.compOf d₂})
      { toFun := Quotient.lift (fun x => q (proj x)) hq_inv
        invFun := fun ⟨c, _⟩ => Quotient.lift (fun d => M'.compOf (Sum.inl d))
          (fun x y h => M'.compOf_eq_iff.mpr (hcomp_lift x y h)) c
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := M'.compOf_surjective c
          cases x with
          | inl d =>
            change Quotient.lift _ _ (q (M.compOf d)).1 = M'.compOf (Sum.inl d)
            dsimp only [q]; split_ifs with h
            · exact hcd12.trans (M'.compOf_eq_iff.mpr (hcomp_lift d₂ d (M.compOf_eq_iff.mp h.symm)))
            · rfl
          | inr b =>
            cases b with
            | false =>
              change Quotient.lift _ _ (q (M.compOf d₁)).1 = M'.compOf e₀
              simp only [q, hcd, ↓reduceDIte]; exact hce0.symm
            | true =>
              change Quotient.lift _ _ (q (M.compOf d₂)).1 = M'.compOf e₁
              simp only [q, ↓reduceDIte]; exact hcd12.trans hce1.symm
        right_inv := fun ⟨c, hc⟩ => by
          obtain ⟨d, rfl⟩ := M.compOf_surjective c
          change q (M.compOf d) = ⟨M.compOf d, hc⟩
          simp only [q, hc, ↓reduceDIte] }
    have hcomp := Fintype.card_subtype_compl (p := fun c : M.Comp => c = M.compOf d₂)
    have h1 : Fintype.card {c : M.Comp // c = M.compOf d₂} = 1 := Fintype.card_unique
    change Fintype.card M'.Comp + 1 = Fintype.card M.Comp
    rw [hcard]; change Fintype.card {c : M.Comp // ¬ c = M.compOf d₂} + 1 = Fintype.card M.Comp
    have hle := Fintype.card_subtype_le (fun c : M.Comp => c = M.compOf d₂)
    omega
  have hP' : M.IsPlanarMap → (M.faceOf d₁ = M.faceOf d₂ ∨ M.compOf d₁ ≠ M.compOf d₂) → M'.IsPlanarMap := by
    intro hP hcase
    unfold CombMap.IsPlanarMap CombMap.eulerChar at hP ⊢
    rcases hcase with hf | hc
    · have hCeq := hC_same (faceOf_eq_imp_compOf_eq M hf)
      simp only [hf, ite_true] at hF; omega
    · have hfn : M.faceOf d₁ ≠ M.faceOf d₂ := fun hf => hc (faceOf_eq_imp_compOf_eq M hf)
      have hCd := hC_diff hc
      simp only [hfn, ite_false] at hF; omega
  have hS' : M.IsSimpleMap → M.vertOf d₁ ≠ M.vertOf d₂ →
      ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₂) → M'.IsSimpleMap := by
    intro hS hvne hna
    have hnl : ∀ x : D ⊕ Bool, M'.vertOf x ≠ M'.vertOf (M'.α x) := fun x h => by
      cases x with
      | inl d => exact hS.1 d ((hvert_inl d (M.α d)).mp h)
      | inr b => cases b with
        | false => exact hvne ((hvert_inl d₁ d₂).mp (hve0.symm.trans (h.trans hve1)))
        | true => exact hvne ((hvert_inl d₁ d₂).mp (hve0.symm.trans (h.symm.trans hve1)))
    refine ⟨hnl, fun x y h1 h2 => ?_⟩
    cases x with
    | inl dx =>
      cases y with
      | inl dy => exact congrArg Sum.inl (hS.2 dx dy ((hvert_inl dx dy).mp h1) ((hvert_inl (M.α dx) (M.α dy)).mp h2))
      | inr by' =>
        cases by' with
        | false => exact False.elim (hna ⟨hvne, dx, ((hvert_inl dx d₁).mp (h1.trans hve0)), ((hvert_inl (M.α dx) d₂).mp (h2.trans hve1))⟩)
        | true => exact False.elim (hna ⟨hvne, M.α dx, ((hvert_inl (M.α dx) d₁).mp (h2.trans hve0)), by rw [M.α_invol]; exact (hvert_inl dx d₂).mp (h1.trans hve1)⟩)
    | inr bx =>
      cases y with
      | inl dy =>
        cases bx with
        | false => exact False.elim (hna ⟨hvne, dy, ((hvert_inl dy d₁).mp (h1.symm.trans hve0)), ((hvert_inl (M.α dy) d₂).mp (h2.symm.trans hve1))⟩)
        | true => exact False.elim (hna ⟨hvne, M.α dy, ((hvert_inl (M.α dy) d₁).mp (h2.symm.trans hve0)), by rw [M.α_invol]; exact (hvert_inl dy d₂).mp (h1.symm.trans hve1)⟩)
      | inr by' =>
        cases bx <;> cases by'
        · rfl
        · exact False.elim (hvne ((hvert_inl d₁ d₂).mp (hve0.symm.trans (h1.trans hve1))))
        · exact False.elim (hvne ((hvert_inl d₁ d₂).mp (hve0.symm.trans (h1.symm.trans hve1))))
        · rfl
  have hcol : HasTwoFoldNineColoring M'.toSimpleGraph → HasTwoFoldNineColoring M.toSimpleGraph := by
    let ι : M.Vertex → M'.Vertex :=
      Quotient.lift (fun d => M'.vertOf (Sum.inl d)) fun x y h => (hvert_inl x y).mpr (orbitOf_eq_iff.mpr h)
    have hι_inj : Function.Injective ι := fun u v h => by
      obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ u; obtain ⟨y, rfl⟩ := orbitOf_surjective M.σ v
      exact (hvert_inl x y).mp h
    exact hasTwoFoldNineColoring_of_hom
      ⟨ι, fun {u v} ⟨hne, d, hdu, hdv⟩ => ⟨fun h => hne (hι_inj h), Sum.inl d, hdu ▸ rfl, hdv ▸ rfl⟩⟩
  exact ⟨hV, hE, hF, hvert_inl, hve0, hve1, hφ_e0, hφ_e1, hφ_inl, hP', fun hf => hC_same (faceOf_eq_imp_compOf_eq M hf), hS', hcol⟩

/-- **Universal Algebraic Jordan-Curve Separation (`simple_dicycle_dual_dicut_separation`):**
For ANY connected planar combinatorial map `M` (not necessarily simple!) and ANY simple directed
cycle `c : Fin m → D` (`m ≥ 1`, distinct vertices, no opposite cycle darts), genus-0 cut–cycle
duality yields a face subset `U ⊆ F(M)` placing every `faceOf (c k)` inside `U`, every
`faceOf (M.α (c k))` outside `U`, constant across every non-cycle edge (`hwall`) and around every
non-cycle vertex (`hrot`). Consequently, no edge of `M.toSimpleGraph` connects the `U`-side to the
`Uᶜ`-side outside the cycle vertices! -/
private lemma simple_dicycle_dual_dicut_separation {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    {m : ℕ} (hm : 1 ≤ m) (c : Fin m → D)
    (hc_step : ∀ k : Fin m, M.vertOf (M.α (c k)) = M.vertOf (c ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hc_inj : Function.Injective (fun k => M.vertOf (c k)))
    (hc_no_opp : ∀ i j : Fin m, c i ≠ M.α (c j)) :
    ∃ U : Finset M.Face,
      (∀ k : Fin m, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U) ∧
      (∀ x : D, (∀ k : Fin m, x ≠ c k) → (∀ k : Fin m, M.α x ≠ c k) →
        (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U)) ∧
      (∀ x y : D, M.vertOf x = M.vertOf y → (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
        (M.faceOf x ∈ U ↔ M.faceOf y ∈ U)) ∧
      (∀ x y : D, (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
        (∀ k : Fin m, M.vertOf y ≠ M.vertOf (c k)) →
        M.faceOf x ∈ U → M.faceOf y ∉ U →
        M.vertOf x ≠ M.vertOf y ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf y)) := by
  let C_raw : Finset D := Finset.univ.image c
  let idx : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let dirFn : D → Bool := fun x =>
    if x ∈ C_raw then true
    else if M.α x ∈ C_raw then false
    else decide (idx x < idx (M.α x))
  have hdir_α : ∀ x : D, dirFn (M.α x) = !dirFn x := fun x => by
    dsimp only [dirFn]
    by_cases hx : x ∈ C_raw
    · have hαx : M.α x ∉ C_raw := fun h => by
        rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
        exact hc_no_opp j i (hj.trans (by rw [← hi]))
      simp [hx, hαx, M.α_invol]
    · by_cases hαx : M.α x ∈ C_raw
      · simp [hx, hαx]
      · simp only [hx, hαx, M.α_invol, ↓reduceIte]
        have hne : idx x ≠ idx (M.α x) := fun h => M.α_ne x (idx.injective h).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  let M_or : OrientedCombMap D := { toCombMap := M, dir := dirFn, dir_α := hdir_α }
  have hc_dir : ∀ k : Fin m, M_or.dir (c k) = true := fun k => by
    change dirFn (c k) = true
    simp [dirFn, C_raw]
  let cycFwd : Fin m → M_or.FwdDarts := fun k => ⟨c k, hc_dir k⟩
  have hcyc_inj : Function.Injective cycFwd := fun i j h =>
    hc_inj (congrArg M.vertOf (congrArg Subtype.val h))
  let C : Finset M_or.FwdDarts := Finset.univ.image cycFwd
  have hC_ne : C.Nonempty := ⟨cycFwd ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hout_eq : ∀ k : Fin m, C.filter (fun e => M_or.src e = M.vertOf (c k)) = {cycFwd k} := fun k => by
    ext e; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hsrc⟩; exact congrArg cycFwd (hc_inj hsrc)
    · rintro rfl; exact ⟨⟨k, rfl⟩, rfl⟩
  have hin_eq : ∀ k : Fin m, C.filter (fun e => M_or.tgt e = M.vertOf (c k)) =
      {cycFwd ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := fun k => by
    let p : Fin m := ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hp_next : (⟨(p.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k := by
      apply Fin.ext; dsimp only [p]
      have hk := k.2
      rw [Nat.mod_add_mod, show k.val + m - 1 + 1 = k.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    ext e; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, htgt⟩
      have hj : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
        hc_inj ((hc_step j).symm.trans htgt)
      have hjp : j = p := by
        apply Fin.ext; dsimp only [p]
        have h1 : (j.val + 1) % m = k.val := congrArg Fin.val hj
        have hjlt := j.2; have hklt := k.2
        by_cases hjm : j.val + 1 = m
        · rw [hjm, Nat.mod_self] at h1; rw [← h1, show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h1; rw [← h1, show j.val + 1 + m - 1 = j.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
      exact congrArg cycFwd hjp
    · rintro rfl; refine ⟨⟨p, rfl⟩, ?_⟩
      change M.vertOf (M.α (c p)) = M.vertOf (c k); rw [hc_step p, hp_next]
  have hC_dicyc : M_or.IsDicycle C := by
    refine ⟨hC_ne, fun v => ?_⟩
    by_cases hv : ∃ k : Fin m, M.vertOf (c k) = v
    · rcases hv with ⟨k, rfl⟩
      unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
      rw [hout_eq k, hin_eq k, Finset.card_singleton, Finset.card_singleton]
    · push Not at hv
      have h1 : C.filter (fun e => M_or.src e = v) = ∅ := by
        ext e; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨k, rfl⟩, hsrc⟩; exact hv k hsrc
      have h2 : C.filter (fun e => M_or.tgt e = v) = ∅ := by
        ext e; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨k, rfl⟩, htgt⟩; exact hv ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ((hc_step k).symm.trans htgt)
      unfold OrientedCombMap.outDegC OrientedCombMap.inDegC; rw [h1, h2]
  have hC_out1 : ∀ v : M.Vertex, M_or.outDegC C v ≤ 1 := fun v => by
    by_cases hv : ∃ k : Fin m, M.vertOf (c k) = v
    · rcases hv with ⟨k, rfl⟩; unfold OrientedCombMap.outDegC; rw [hout_eq k]; simp
    · push Not at hv
      have h1 : C.filter (fun e => M_or.src e = v) = ∅ := by
        ext e; simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨k, rfl⟩, hsrc⟩; exact hv k hsrc
      unfold OrientedCombMap.outDegC; rw [h1]; simp
  have hC_min : ∀ C' : Finset M_or.FwdDarts, C' ⊆ C → M_or.IsDicycle C' → C' = C := by
    intro C' hsub ⟨hC'ne, hC'bal⟩
    obtain ⟨e₀, he₀C'⟩ := hC'ne
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (hsub he₀C')
    have hreach : ∀ t : ℕ, cycFwd ⟨(k₀.val + t) % m, Nat.mod_lt _ (by omega)⟩ ∈ C' := fun t => by
      induction t with
      | zero =>
        have h0 : (⟨(k₀.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt k₀.2])
        rw [h0, hk₀]; exact he₀C'
      | succ t iht =>
        let kt : Fin m := ⟨(k₀.val + t) % m, Nat.mod_lt _ (by omega)⟩
        let kn : Fin m := ⟨(k₀.val + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩
        have hstep_idx : (⟨(kt.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = kn := by
          apply Fin.ext; dsimp only [kt, kn]; rw [Nat.mod_add_mod, add_assoc]
        have hin_pos : 0 < M_or.inDegC C' (M.vertOf (c kn)) := Finset.card_pos.mpr
          ⟨cycFwd kt, Finset.mem_filter.mpr ⟨iht, (hc_step kt).trans (congrArg (fun z => M.vertOf (c z)) hstep_idx)⟩⟩
        have hout_pos : 0 < M_or.outDegC C' (M.vertOf (c kn)) := by rw [hC'bal]; exact hin_pos
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hout_pos
        rcases Finset.mem_filter.mp he' with ⟨he'C', he'src⟩
        have he'_mem : e' ∈ C.filter (fun e => M_or.src e = M.vertOf (c kn)) :=
          Finset.mem_filter.mpr ⟨hsub he'C', he'src⟩
        rw [hout_eq kn, Finset.mem_singleton] at he'_mem
        rwa [← he'_mem]
    refine Finset.Subset.antisymm hsub fun e he => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    have hr := hreach ((j.val + m - k₀.val) % m)
    have hj_eq : (⟨(k₀.val + (j.val + m - k₀.val) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
      apply Fin.ext; dsimp only
      have hk0 := k₀.2; have hj := j.2
      rw [Nat.add_mod_mod, show k₀.val + (j.val + m - k₀.val) = j.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rwa [hj_eq] at hr
  obtain ⟨U, hU_shore, hU_out⟩ := M_or.exists_dual_dicut_of_simple_dicycle hconn hP ⟨hC_dicyc, hC_out1, hC_min⟩
  have hcyc_side : ∀ k : Fin m, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U := fun k => by
    have hmem : cycFwd k ∈ M_or.dualOutDarts U := by rw [hU_out]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact (Finset.mem_filter.mp hmem).2
  have hwall : ∀ x : D, (∀ k : Fin m, x ≠ c k) → (∀ k : Fin m, M.α x ≠ c k) →
      (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U) := by
    intro x hx hαx
    have hfwd_wall : ∀ e : M_or.FwdDarts, (∀ k : Fin m, e.1 ≠ c k) →
        (M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∈ U) := fun e he => by
      have hnot_out : e ∉ M_or.dualOutDarts U := by
        rw [hU_out]; intro hm; rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩; exact he k (congrArg Subtype.val hk.symm)
      have hnot_in : e ∉ M_or.dualInDarts U := by rw [hU_shore.2.2]; exact Finset.notMem_empty e
      simp only [OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
        Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot_out hnot_in
      exact ⟨hnot_out, fun hα => by by_contra hxU; exact hnot_in hxU hα⟩
    cases hd : M_or.dir x
    · have hα_dir : M_or.dir (M.α x) = true := by rw [M_or.dir_α, hd]; rfl
      have h := hfwd_wall ⟨M.α x, hα_dir⟩ hαx
      simpa [M.α_invol] using h.symm
    · exact hfwd_wall ⟨x, hd⟩ hx
  have hnot_C : ∀ x : D, (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
      (∀ k : Fin m, x ≠ c k) ∧ (∀ k : Fin m, M.α x ≠ c k) := fun x hx =>
    ⟨fun k h => hx k (congrArg M.vertOf h),
     fun k h => hx ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
       ((congrArg M.vertOf (by rw [← M.α_invol x, h])).trans (hc_step k))⟩
  have hrot : ∀ x y : D, M.vertOf x = M.vertOf y → (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
      (M.faceOf x ∈ U ↔ M.faceOf y ∈ U) := by
    intro x y hxy hxnot
    obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M.σ x y).mp (orbitOf_eq_iff.mp hxy)
    subst hr; clear hxy
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      let z := (M.σ ^ r) x
      have hz_vert : M.vertOf z = M.vertOf x :=
        orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M.σ x z).mpr ⟨r, rfl⟩).symm
      have hzσ_vert : M.vertOf (M.σ z) = M.vertOf x := (M.vertOf_σ z).trans hz_vert
      have hnc := hnot_C (M.σ z) (fun k => hzσ_vert.symm ▸ hxnot k)
      have hstep : M.faceOf (M.σ z) ∈ U ↔ M.faceOf z ∈ U := by
        rw [hwall (M.σ z) hnc.1 hnc.2, M.faceOf_α_σ z]
      exact ihr.trans hstep.symm
  refine ⟨U, hcyc_side, hwall, hrot, fun x y hxnot hynot hxU hyU => ⟨fun hveq => hyU ((hrot x y hveq hxnot).mp hxU), ?_⟩⟩
  rintro ⟨_, d, hdx, hdy⟩
  have hd_in : M.faceOf d ∈ U := (hrot x d hdx.symm hxnot).mp hxU
  have hnc := hnot_C d (fun k => hdx.symm ▸ hxnot k)
  have hαd_in : M.faceOf (M.α d) ∈ U := (hwall d hnc.1 hnc.2).mp hd_in
  exact hyU ((hrot (M.α d) y hdy (fun k => hdy.symm ▸ hynot k)).mp hαd_in)

/-- Monotonicity of `Relation.EqvGen`. -/
private lemma eqvGen_mono {α : Type*} {R₁ R₂ : α → α → Prop}
    (himp : ∀ u v, R₁ u v → R₂ u v) {x y : α} (h : Relation.EqvGen R₁ x y) :
    Relation.EqvGen R₂ x y := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (himp _ _ hr)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `Relation.EqvGen` of an empty relation is equality. -/
private lemma eqvGen_false_eq {α : Type*} {R : α → α → Prop}
    (hfalse : ∀ u v, ¬ R u v) {x y : α} (h : Relation.EqvGen R x y) : x = y := by
  induction h with
  | rel u v hr => exact False.elim (hfalse u v hr)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Helper: adding a single relation pair `(a, b)` to an equivalence relation merges at most the
two equivalence classes of `a` and `b`. -/
private lemma eqvGen_add_edge_iff {α : Type*} (R : α → α → Prop) (a b x y : α) :
    Relation.EqvGen (fun u v => R u v ∨ (u = a ∧ v = b)) x y ↔
      Relation.EqvGen R x y ∨
      ((Relation.EqvGen R x a ∨ Relation.EqvGen R x b) ∧
       (Relation.EqvGen R y a ∨ Relation.EqvGen R y b)) := by
  let R' : α → α → Prop := fun u v => R u v ∨ (u = a ∧ v = b)
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with hR | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.EqvGen.rel u v hR)
      · exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
    | refl u => exact Or.inl (Relation.EqvGen.refl u)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨hx, hz⟩ <;> rcases ih2 with h2 | ⟨hz', hy⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr ⟨hz'.imp (fun h => Relation.EqvGen.trans _ _ _ h1 h) (fun h => Relation.EqvGen.trans _ _ _ h1 h), hy⟩
      · exact Or.inr ⟨hx, hz.imp (fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)
          (fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)⟩
      · exact Or.inr ⟨hx, hy⟩
  · have hmono : ∀ u v, Relation.EqvGen R u v → Relation.EqvGen R' u v := fun u v h => by
      induction h with
      | rel _ _ hr => exact Relation.EqvGen.rel _ _ (Or.inl hr)
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    have hab : Relation.EqvGen R' a b := Relation.EqvGen.rel a b (Or.inr ⟨rfl, rfl⟩)
    rintro (h | ⟨hx, hy⟩)
    · exact hmono _ _ h
    · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hxa) (Relation.EqvGen.symm _ _ (hmono _ _ hya))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hxa) hab)
          (Relation.EqvGen.symm _ _ (hmono _ _ hyb))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hxb) (Relation.EqvGen.symm _ _ hab))
          (Relation.EqvGen.symm _ _ (hmono _ _ hya))
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hxb) (Relation.EqvGen.symm _ _ (hmono _ _ hyb))

/-- Iterative planar edge-list contraction: given any planar submap `M₀` embedded in `M` via `emb`,
contracting (or deleting if already a loop) an arbitrary dart list `es` preserves planarity and
merges vertex orbits by the exact equivalence relation generated by `es`! -/
private lemma contract_dartList_planar {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (es : List D) :
    ∀ {D₀ : Type} [Fintype D₀] [DecidableEq D₀] (M₀ : CombMap D₀) (emb : D₀ → D)
      (R : M.Vertex → M.Vertex → Prop),
      M₀.IsPlanarMap →
      Function.Injective emb →
      (∀ x : D₀, emb (M₀.α x) = M.α (emb x)) →
      (∀ x y : D₀, M₀.vertOf x = M₀.vertOf y ↔ Relation.EqvGen R (M.vertOf (emb x)) (M.vertOf (emb y))) →
      (∀ d ∈ es, (∃ x : D₀, emb x = d) ∨ Relation.EqvGen R (M.vertOf d) (M.vertOf (M.α d))) →
      ∃ (D₁ : Type) (_ : Fintype D₁) (_ : DecidableEq D₁) (M₁ : CombMap D₁) (emb₁ : D₁ → D),
        M₁.IsPlanarMap ∧
        Function.Injective emb₁ ∧
        (∀ x : D₁, emb₁ (M₁.α x) = M.α (emb₁ x)) ∧
        (∀ d : D, (∃ x : D₀, emb x = d) → d ∉ es → M.α d ∉ es → ∃ y : D₁, emb₁ y = d) ∧
        (∀ y : D₁, ∃ x : D₀, emb x = emb₁ y) ∧
        (∀ y : D₁, emb₁ y ∉ es ∧ M.α (emb₁ y) ∉ es) ∧
        (∀ x y : D₁, M₁.vertOf x = M₁.vertOf y ↔
          Relation.EqvGen (fun u v => R u v ∨ ∃ d ∈ es, u = M.vertOf d ∧ v = M.vertOf (M.α d))
            (M.vertOf (emb₁ x)) (M.vertOf (emb₁ y))) := by
  induction es with
  | nil =>
    intro D₀ _ _ M₀ emb R hP hinj hα hV _
    refine ⟨D₀, inferInstance, inferInstance, M₀, emb, hP, hinj, hα,
      fun d h _ _ => h, fun y => ⟨y, rfl⟩, fun y => ⟨List.not_mem_nil, List.not_mem_nil⟩, fun x y => ?_⟩
    rw [hV x y]
    have hReq : (fun u v => R u v ∨ ∃ d ∈ ([] : List D), u = M.vertOf d ∧ v = M.vertOf (M.α d)) = R := by
      ext u v; simp
    rw [hReq]
  | cons d₀ rest ih =>
    intro D₀ _ _ M₀ emb R hP hinj hα hV hcov
    let R' : M.Vertex → M.Vertex → Prop := fun u v => R u v ∨ (u = M.vertOf d₀ ∧ v = M.vertOf (M.α d₀))
    have hEqv_combine : ∀ u v : M.Vertex,
        Relation.EqvGen (fun a b => R' a b ∨ ∃ d ∈ rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) u v ↔
        Relation.EqvGen (fun a b => R a b ∨ ∃ d ∈ d₀ :: rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) u v := by
      intro u v
      have hrel : (fun a b => R' a b ∨ ∃ d ∈ rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) =
          (fun a b => R a b ∨ ∃ d ∈ d₀ :: rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) := by
        ext a b; simp only [R', List.mem_cons]
        constructor
        · rintro ((hR | ⟨rfl, rfl⟩) | ⟨d, hd, rfl, rfl⟩)
          · exact Or.inl hR
          · exact Or.inr ⟨d₀, Or.inl rfl, rfl, rfl⟩
          · exact Or.inr ⟨d, Or.inr hd, rfl, rfl⟩
        · rintro (hR | ⟨d, rfl | hd, rfl, rfl⟩)
          · exact Or.inl (Or.inl hR)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr ⟨d, hd, rfl, rfl⟩
      rw [hrel]
    by_cases hex : ∃ x₀ : D₀, emb x₀ = d₀
    · obtain ⟨x₀, hx₀⟩ := hex
      have hαx₀ : emb (M₀.α x₀) = M.α d₀ := (hα x₀).trans (congrArg M.α hx₀)
      let D' := {x : D₀ // x ≠ x₀ ∧ x ≠ M₀.α x₀}
      let emb' : D' → D := fun z => emb z.1
      have hinj' : Function.Injective emb' := fun a b h => Subtype.ext (hinj h)
      have hstep_map : ∃ M' : CombMap D',
          M'.IsPlanarMap ∧
          (∀ z : D', emb' (M'.α z) = M.α (emb' z)) ∧
          (∀ x y : D', M'.vertOf x = M'.vertOf y ↔ Relation.EqvGen R' (M.vertOf (emb' x)) (M.vertOf (emb' y))) := by
        by_cases hloop : M₀.vertOf x₀ = M₀.vertOf (M₀.α x₀)
        · refine ⟨M₀.deleteEdge x₀, M₀.isPlanarMap_deleteEdge hP x₀, fun z => hα z.1, fun x y => ?_⟩
          rw [M₀.deleteEdge_vertOf_eq_iff x₀ x y, hV x.1 y.1, eqvGen_add_edge_iff]
          have hR0 : Relation.EqvGen R (M.vertOf d₀) (M.vertOf (M.α d₀)) := by
            rw [← hαx₀, ← hx₀]; exact (hV x₀ (M₀.α x₀)).mp hloop
          constructor
          · exact Or.inl
          · rintro (h | ⟨hx, hy⟩)
            · exact h
            · rcases hx with h1 | h1 <;> rcases hy with h2 | h2
              · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
              · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hR0) (Relation.EqvGen.symm _ _ h2)
              · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hR0)) (Relation.EqvGen.symm _ _ h2)
              · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
        · refine ⟨contractEdge M₀ x₀, planar_contractEdge_isPlanar hP x₀, fun z => hα z.1, fun x y => ?_⟩
          rw [contractEdge_vertOf_eq_iff hloop x y, hV x.1 y.1, hV x.1 x₀, hV x.1 (M₀.α x₀),
            hV y.1 x₀, hV y.1 (M₀.α x₀), hx₀, hαx₀, eqvGen_add_edge_iff]
      obtain ⟨M', hP', hα', hV'⟩ := hstep_map
      have hcov' : ∀ d ∈ rest, (∃ z : D', emb' z = d) ∨ Relation.EqvGen R' (M.vertOf d) (M.vertOf (M.α d)) := by
        intro d hd
        rcases hcov d (List.mem_cons_of_mem d₀ hd) with ⟨x, hxd⟩ | hR
        · by_cases h1 : x = x₀
          · right; subst h1; subst hxd
            exact Relation.EqvGen.rel _ _ (Or.inr ⟨congrArg M.vertOf hx₀, congrArg (fun z => M.vertOf (M.α z)) hx₀⟩)
          · by_cases h2 : x = M₀.α x₀
            · right; subst h2
              have hda : d = M.α d₀ := hxd.symm.trans hαx₀
              have h1' : M.vertOf d = M.vertOf (M.α d₀) := congrArg M.vertOf hda
              have h2' : M.vertOf (M.α d) = M.vertOf d₀ := by rw [hda, M.α_invol]
              rw [h1', h2']
              exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
            · exact Or.inl ⟨⟨x, h1, h2⟩, hxd⟩
        · exact Or.inr (eqvGen_mono (fun _ _ hr => Or.inl hr) hR)
      obtain ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, hkeep₁, hsub₁, havoid₁, hV₁⟩ :=
        ih M' emb' R' hP' hinj' hα' hV' hcov'
      refine ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, ?_, ?_, ?_, fun x y => (hV₁ x y).trans (hEqv_combine _ _)⟩
      · intro d ⟨x, hxd⟩ hnot hαnot
        have hx1 : x ≠ x₀ := fun h => hnot (List.mem_cons.mpr (Or.inl (hxd.symm.trans (congrArg emb h |>.trans hx₀))))
        have hx2 : x ≠ M₀.α x₀ := fun h => hαnot (List.mem_cons.mpr (Or.inl (by
          rw [← hxd, h, hαx₀, M.α_invol])))
        exact hkeep₁ d ⟨⟨x, hx1, hx2⟩, hxd⟩ (fun h => hnot (List.mem_cons_of_mem d₀ h))
          (fun h => hαnot (List.mem_cons_of_mem d₀ h))
      · intro y; rcases hsub₁ y with ⟨z, hz⟩; exact ⟨z.1, hz⟩
      · intro y
        rcases hsub₁ y with ⟨z, hz⟩
        have hne0 : emb₁ y ≠ d₀ := fun h => z.2.1 (hinj (hz.trans (h.trans hx₀.symm)))
        have hne1 : M.α (emb₁ y) ≠ d₀ := fun h => z.2.2 (hinj (hz.trans (by
          have : emb₁ y = M.α d₀ := by rw [← h, M.α_invol]
          exact this.trans hαx₀.symm)))
        exact ⟨fun h => (List.mem_cons.mp h).elim hne0 (havoid₁ y).1,
          fun h => (List.mem_cons.mp h).elim hne1 (havoid₁ y).2⟩
    · have hR0 : Relation.EqvGen R (M.vertOf d₀) (M.vertOf (M.α d₀)) :=
        (hcov d₀ List.mem_cons_self).resolve_left hex
      have hV' : ∀ x y : D₀, M₀.vertOf x = M₀.vertOf y ↔ Relation.EqvGen R' (M.vertOf (emb x)) (M.vertOf (emb y)) := by
        intro x y; rw [hV x y, eqvGen_add_edge_iff]
        constructor
        · exact Or.inl
        · rintro (h | ⟨hx, hy⟩)
          · exact h
          · rcases hx with h1 | h1 <;> rcases hy with h2 | h2
            · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
            · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hR0) (Relation.EqvGen.symm _ _ h2)
            · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hR0)) (Relation.EqvGen.symm _ _ h2)
            · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
      have hcov' : ∀ d ∈ rest, (∃ x : D₀, emb x = d) ∨ Relation.EqvGen R' (M.vertOf d) (M.vertOf (M.α d)) := fun d hd =>
        (hcov d (List.mem_cons_of_mem d₀ hd)).imp id (eqvGen_mono fun _ _ hr => Or.inl hr)
      obtain ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, hkeep₁, hsub₁, havoid₁, hV₁⟩ :=
        ih M₀ emb R' hP hinj hα hV' hcov'
      refine ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, ?_, hsub₁, ?_, fun x y => (hV₁ x y).trans (hEqv_combine _ _)⟩
      · intro d hd hnot hαnot
        exact hkeep₁ d hd (fun h => hnot (List.mem_cons_of_mem d₀ h)) (fun h => hαnot (List.mem_cons_of_mem d₀ h))
      · intro y
        rcases hsub₁ y with ⟨x, hx⟩
        have hne0 : emb₁ y ≠ d₀ := fun h => hex ⟨x, hx.trans h⟩
        have hne1 : M.α (emb₁ y) ≠ d₀ := fun h => hex ⟨M₀.α x, (hα x).trans (by rw [hx, h])⟩
        exact ⟨fun h => (List.mem_cons.mp h).elim hne0 (havoid₁ y).1,
          fun h => (List.mem_cons.mp h).elim hne1 (havoid₁ y).2⟩

/-- **Universal Planar Vertex-Deletion & Dart-List Contraction Coloring Engine (`planar_dartList_contraction_coloring`):**
Given a planar map `M`, a nonempty set `Del ⊆ M.Vertex` of deleted vertices, and a dart list `es`
(every dart in `es` touching `Del`), let `Eqv` be the equivalence relation on `M.Vertex` generated
by identifying the endpoints of each dart in `es`. If every `Eqv`-class restricted to `V \ Del` is
independent in `M.toSimpleGraph` and every planar map on strictly fewer vertices has a 2-fold
9-coloring, then there exists `f₀ : M.Vertex → Finset (Fin 9)` with:
1. `∀ u, (f₀ u).card = 2`,
2. `∀ u w, u ∉ Del → w ∉ Del → M.toSimpleGraph.Adj u w → Disjoint (f₀ u) (f₀ w)`,
3. `∀ u w, Eqv u w → f₀ u = f₀ w`! -/
private lemma planar_dartList_contraction_coloring {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (Del : Finset M.Vertex) (hDel_ne : Del.Nonempty)
    (es : List D) (hes_touch : ∀ d ∈ es, M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del)
    (hind : ∀ u w : M.Vertex, u ∉ Del → w ∉ Del →
      Relation.EqvGen (fun a b => ∃ d ∈ es, a = M.vertOf d ∧ b = M.vertOf (M.α d)) u w →
      ¬ M.toSimpleGraph.Adj u w) :
    ∃ f₀ : M.Vertex → Finset (Fin 9),
      (∀ u : M.Vertex, (f₀ u).card = 2) ∧
      (∀ u w : M.Vertex, u ∉ Del → w ∉ Del → M.toSimpleGraph.Adj u w → Disjoint (f₀ u) (f₀ w)) ∧
      (∀ u w : M.Vertex,
        Relation.EqvGen (fun a b => ∃ d ∈ es, a = M.vertOf d ∧ b = M.vertOf (M.α d)) u w →
        f₀ u = f₀ w) := by
  let KeepSet : Finset D := es.toFinset ∪ es.toFinset.image M.α
  let DelDarts : Finset D := Finset.univ.filter fun d =>
    (M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del) ∧ d ∉ KeepSet
  have hDel_α : ∀ d ∈ DelDarts, M.α d ∈ DelDarts := fun d hd => by
    rcases Finset.mem_filter.mp hd with ⟨_, htouch, hnotK⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun hK => hnotK ?_⟩
    · rw [M.α_invol]; exact htouch.symm
    · rcases Finset.mem_union.mp hK with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨M.α d, h1, M.α_invol d⟩)
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, hEq⟩
        exact Finset.mem_union_left _ (by rwa [M.α.injective hEq] at hz)
  obtain ⟨M₀, hP₀, hV₀, hα₀⟩ := CombMap.deleteEdgeSet_planar_submap DelDarts.card M DelDarts rfl hDel_α hP
  let R₀ : M.Vertex → M.Vertex → Prop := fun _ _ => False
  have hV₀' : ∀ x y : {d : D // d ∉ DelDarts},
      M₀.vertOf x = M₀.vertOf y ↔ Relation.EqvGen R₀ (M.vertOf x.1) (M.vertOf y.1) := fun x y => by
    rw [hV₀ x y]
    exact ⟨fun h => h ▸ Relation.EqvGen.refl _, eqvGen_false_eq fun _ _ hf => hf⟩
  have hcov₀ : ∀ d ∈ es, (∃ x : {d : D // d ∉ DelDarts}, x.1 = d) ∨ Relation.EqvGen R₀ (M.vertOf d) (M.vertOf (M.α d)) := fun d hd => by
    left
    refine ⟨⟨d, fun hdel => (Finset.mem_filter.mp hdel).2.2 (Finset.mem_union_left _ (List.mem_toFinset.mpr hd))⟩, rfl⟩
  obtain ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, hkeep₁, hsub₁, havoid₁, hV₁⟩ :=
    contract_dartList_planar M es M₀ Subtype.val R₀ hP₀ Subtype.val_injective hα₀ hV₀' hcov₀
  let Eqv : M.Vertex → M.Vertex → Prop :=
    Relation.EqvGen (fun a b => ∃ d ∈ es, a = M.vertOf d ∧ b = M.vertOf (M.α d))
  have hEqv_iff : ∀ x y : D₁, M₁.vertOf x = M₁.vertOf y ↔ Eqv (M.vertOf (emb₁ x)) (M.vertOf (emb₁ y)) := by
    intro x y; rw [hV₁ x y]
    have hrel : (fun u v => R₀ u v ∨ ∃ d ∈ es, u = M.vertOf d ∧ v = M.vertOf (M.α d)) =
        (fun u v => ∃ d ∈ es, u = M.vertOf d ∧ v = M.vertOf (M.α d)) := by ext u v; simp [R₀]
    rw [hrel]
  -- Every dart `y : D₁` has `M.vertOf (emb₁ y) ∉ Del`!
  have hout_Del : ∀ y : D₁, M.vertOf (emb₁ y) ∉ Del := by
    intro y hmem
    rcases hsub₁ y with ⟨x, hx⟩
    have hnotD : emb₁ y ∉ DelDarts := hx ▸ x.2
    have hK : emb₁ y ∈ KeepSet := by
      by_contra hnotK
      exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hmem, hnotK⟩)
    rcases Finset.mem_union.mp hK with h1 | h2
    · exact (havoid₁ y).1 (List.mem_toFinset.mp h1)
    · rcases Finset.mem_image.mp h2 with ⟨z, hz, hEq⟩
      have hαz : M.α (emb₁ y) = z := by rw [← hEq, M.α_invol]
      exact (havoid₁ y).2 (hαz ▸ List.mem_toFinset.mp hz)
  -- `M₁.numVertices < M.numVertices` via injection `M₁.Vertex ↪ {v : M.Vertex // v ∉ Del}`!
  have hV_lt : M₁.numVertices < M.numVertices := by
    let g : M₁.Vertex → {v : M.Vertex // v ∉ Del} := fun w =>
      let y := (orbitOf_surjective M₁.σ w).choose
      ⟨M.vertOf (emb₁ y), hout_Del y⟩
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ hEq
      have h1 := (orbitOf_surjective M₁.σ w₁).choose_spec
      have h2 := (orbitOf_surjective M₁.σ w₂).choose_spec
      have hvEq : M.vertOf (emb₁ (orbitOf_surjective M₁.σ w₁).choose) =
          M.vertOf (emb₁ (orbitOf_surjective M₁.σ w₂).choose) := congrArg Subtype.val hEq
      have hmEq : M₁.vertOf (orbitOf_surjective M₁.σ w₁).choose =
          M₁.vertOf (orbitOf_surjective M₁.σ w₂).choose :=
        (hEqv_iff _ _).mpr (hvEq ▸ Relation.EqvGen.refl _)
      exact h1.symm.trans (hmEq.trans h2)
    have hle : M₁.numVertices ≤ Fintype.card {v : M.Vertex // v ∉ Del} :=
      Fintype.card_le_of_injective g hg_inj
    obtain ⟨v₀, hv₀⟩ := hDel_ne
    have hlt : Fintype.card {v : M.Vertex // v ∉ Del} < M.numVertices :=
      Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := v₀)
        fun ⟨x, hx⟩ => x.2 (hx ▸ hv₀)
    omega
  obtain ⟨f₁, hf₁2, hf₁adj⟩ := ihV M₁ hP₁ hV_lt
  let f₀ : M.Vertex → Finset (Fin 9) := fun u =>
    if h : ∃ y : D₁, Eqv u (M.vertOf (emb₁ y)) then f₁ (M₁.vertOf h.choose) else ({0, 1} : Finset (Fin 9))
  have hf₀_eq_of_eqv : ∀ u w : M.Vertex, Eqv u w → f₀ u = f₀ w := by
    intro u w huw
    have hex_iff : (∃ y : D₁, Eqv u (M.vertOf (emb₁ y))) ↔ (∃ y : D₁, Eqv w (M.vertOf (emb₁ y))) :=
      ⟨fun ⟨y, hy⟩ => ⟨y, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ huw) hy⟩,
       fun ⟨y, hy⟩ => ⟨y, Relation.EqvGen.trans _ _ _ huw hy⟩⟩
    by_cases hu : ∃ y : D₁, Eqv u (M.vertOf (emb₁ y))
    · have hw : ∃ y : D₁, Eqv w (M.vertOf (emb₁ y)) := hex_iff.mp hu
      simp only [f₀, hu, hw, ↓reduceDIte]
      have hyeq : M₁.vertOf hu.choose = M₁.vertOf hw.choose :=
        (hEqv_iff _ _).mpr (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hu.choose_spec)
          (Relation.EqvGen.trans _ _ _ huw hw.choose_spec))
      rw [hyeq]
    · have hw : ¬ ∃ y : D₁, Eqv w (M.vertOf (emb₁ y)) := fun h => hu (hex_iff.mpr h)
      simp only [f₀, hu, hw, ↓reduceDIte]
  refine ⟨f₀, fun u => ?_, fun u w huNot hwNot hadj => ?_, hf₀_eq_of_eqv⟩
  · dsimp only [f₀]; split_ifs with h
    · exact hf₁2 _
    · decide
  · obtain ⟨hne_uw, d, hdu, hdw⟩ := hadj
    have hdNotDel : d ∉ DelDarts := fun h => by
      rcases (Finset.mem_filter.mp h).2.1 with h1 | h2
      · exact huNot (hdu ▸ h1)
      · exact hwNot (hdw ▸ h2)
    have hdNotEs : d ∉ es := fun h => (hes_touch d h).elim (fun h1 => huNot (hdu ▸ h1)) (fun h2 => hwNot (hdw ▸ h2))
    have hαdNotEs : M.α d ∉ es := fun h => (hes_touch (M.α d) h).elim (fun h1 => hwNot (hdw ▸ h1))
      (fun h2 => huNot (by rw [M.α_invol] at h2; exact hdu ▸ h2))
    obtain ⟨y, hy⟩ := hkeep₁ d ⟨⟨d, hdNotDel⟩, rfl⟩ hdNotEs hαdNotEs
    have hy_u : M.vertOf (emb₁ y) = u := hy.symm ▸ hdu
    have hαy_w : M.vertOf (emb₁ (M₁.α y)) = w := by rw [hα₁ y, hy, hdw]
    have hu_ex : ∃ z : D₁, Eqv u (M.vertOf (emb₁ z)) := ⟨y, by rw [hy_u]; exact Relation.EqvGen.refl _⟩
    have hw_ex : ∃ z : D₁, Eqv w (M.vertOf (emb₁ z)) := ⟨M₁.α y, by rw [hαy_w]; exact Relation.EqvGen.refl _⟩
    have hfu : f₀ u = f₁ (M₁.vertOf y) := by
      simp only [f₀, hu_ex, ↓reduceDIte]
      exact congrArg f₁ ((hEqv_iff _ _).mpr (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ hu_ex.choose_spec) (by rw [hy_u]; exact Relation.EqvGen.refl _)))
    have hfw : f₀ w = f₁ (M₁.vertOf (M₁.α y)) := by
      simp only [f₀, hw_ex, ↓reduceDIte]
      exact congrArg f₁ ((hEqv_iff _ _).mpr (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.symm _ _ hw_ex.choose_spec) (by rw [hαy_w]; exact Relation.EqvGen.refl _)))
    rw [hfu, hfw]
    have hne_v : M₁.vertOf y ≠ M₁.vertOf (M₁.α y) := fun hEq =>
      hind u w huNot hwNot (hy_u ▸ hαy_w ▸ (hEqv_iff y (M₁.α y)).mp hEq) ⟨hne_uw, d, hdu, hdw⟩
    exact hf₁adj _ _ ⟨hne_v, y, rfl, rfl⟩

/-- **Star List-Coloring Extension Lemma (§6.1 Pigeonhole):**
Given a center `v` and an independent leaf set `L` (`|L| ≤ 3`, `v ∉ L`), if `f₀` properly 2-fold
9-colors `V \ ({v} ∪ L)` using at most `2` distinct external 2-sets on `v`'s neighbors outside
`{v} ∪ L` and at most `3` distinct external 2-sets on each `u ∈ L`'s neighbors outside `{v} ∪ L`,
then `G` has a full 2-fold 9-coloring! -/
private lemma extend_star_twoFoldNineColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (L : Finset V) (hL3 : L.card ≤ 3) (hvL : v ∉ L)
    (hL_ind : ∀ u ∈ L, ∀ w ∈ L, ¬ G.Adj u w)
    (f₀ : V → Finset (Fin 9)) (hf₀2 : ∀ x : V, (f₀ x).card = 2)
    (hf₀_prop : ∀ x y : V, x ∉ insert v L → y ∉ insert v L → G.Adj x y → Disjoint (f₀ x) (f₀ y))
    (hv_ext : ((Finset.univ.filter (fun w => w ∉ insert v L ∧ G.Adj v w)).image f₀).card ≤ 2)
    (hL_ext : ∀ u ∈ L, ((Finset.univ.filter (fun w => w ∉ insert v L ∧ G.Adj u w)).image f₀).card ≤ 3) :
    HasTwoFoldNineColoring G := by
  let extN (x : V) : Finset V := Finset.univ.filter (fun w => w ∉ insert v L ∧ G.Adj x w)
  let used (x : V) : Finset (Fin 9) := (extN x).biUnion f₀
  let avail (x : V) : Finset (Fin 9) := Finset.univ \ used x
  have hused_le : ∀ x : V, (used x).card ≤ 2 * ((extN x).image f₀).card := fun x => by
    have hbi : used x = ((extN x).image f₀).biUnion id := by
      ext c; simp only [used, Finset.mem_biUnion, Finset.mem_image, id_eq]
      exact ⟨fun ⟨w, hw, hc⟩ => ⟨f₀ w, ⟨w, hw, rfl⟩, hc⟩, fun ⟨s, ⟨w, hw, hws⟩, hc⟩ => ⟨w, hw, hws ▸ hc⟩⟩
    rw [hbi]
    calc (((extN x).image f₀).biUnion id).card
        ≤ ∑ s ∈ (extN x).image f₀, s.card := Finset.card_biUnion_le
      _ = ∑ _s ∈ (extN x).image f₀, 2 := Finset.sum_congr rfl fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩; exact hf₀2 w
      _ = 2 * ((extN x).image f₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have havail_v : 5 ≤ (avail v).card := by
    have h1 := hused_le v
    have h2 : (avail v).card = 9 - (used v).card := by
      dsimp only [avail]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [extN] at h1; omega
  have havail_L : ∀ u ∈ L, 3 ≤ (avail u).card := fun u hu => by
    have h1 := hused_le u; have h3 := hL_ext u hu
    have h2 : (avail u).card = 9 - (used u).card := by
      dsimp only [avail]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    dsimp only [extN] at h1; omega
  obtain ⟨Av, hAv_sub, hAv_card⟩ := Finset.exists_subset_card_eq havail_v
  have hexAu : ∀ u ∈ L, ∃ S ⊆ avail u, S.card = 3 := fun u hu => Finset.exists_subset_card_eq (havail_L u hu)
  let Au (u : V) : Finset (Fin 9) := if hu : u ∈ L then (hexAu u hu).choose else ∅
  have hAu_sub : ∀ u ∈ L, Au u ⊆ avail u := fun u hu => by simp only [Au, hu, ↓reduceDIte]; exact (hexAu u hu).choose_spec.1
  have hAu_card : ∀ u ∈ L, (Au u).card = 3 := fun u hu => by simp only [Au, hu, ↓reduceDIte]; exact (hexAu u hu).choose_spec.2
  -- Pigeonhole on incidences between `Av` (size 5) and `{Au u | u ∈ L}` (at most 3 lists of size 3):
  have hsum_inc : ∑ c ∈ Av, (L.filter (fun u => c ∈ Au u)).card ≤ 9 := by
    have hswap : ∑ c ∈ Av, (L.filter (fun u => c ∈ Au u)).card = ∑ u ∈ L, (Av.filter (fun c => c ∈ Au u)).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    calc ∑ u ∈ L, (Av.filter (fun c => c ∈ Au u)).card
        ≤ ∑ u ∈ L, (Au u).card := Finset.sum_le_sum fun u _ =>
            Finset.card_le_card fun c hc => (Finset.mem_filter.mp hc).2
      _ = ∑ _u ∈ L, 3 := Finset.sum_congr rfl hAu_card
      _ = 3 * L.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 9 := by omega
  have hex_c1 : ∃ c₁ ∈ Av, (L.filter (fun u => c₁ ∈ Au u)).card ≤ 1 := by
    by_contra hge2; push Not at hge2
    have h10 : 10 ≤ ∑ c ∈ Av, (L.filter (fun u => c ∈ Au u)).card := by
      calc 10 = ∑ _c ∈ Av, 2 := by rw [Finset.sum_const, smul_eq_mul, hAv_card]
        _ ≤ ∑ c ∈ Av, (L.filter (fun u => c ∈ Au u)).card := Finset.sum_le_sum fun c hc => hge2 c hc
    omega
  obtain ⟨c₁, hc₁Av, hc₁_le1⟩ := hex_c1
  have hex_c2 : ∃ c₂ ∈ Av.erase c₁, ∀ u ∈ L, c₁ ∈ Au u → c₂ ∉ Au u := by
    by_cases hemp : (L.filter (fun u => c₁ ∈ Au u)) = ∅
    · obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hc₁Av, hAv_card]; omega)
      refine ⟨c₂, hc₂, fun u hu hc1 => False.elim ?_⟩
      have hmem : u ∈ L.filter (fun u => c₁ ∈ Au u) := Finset.mem_filter.mpr ⟨hu, hc1⟩
      rw [hemp] at hmem; exact Finset.notMem_empty u hmem
    · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfilt_eq : L.filter (fun u => c₁ ∈ Au u) = {u₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₀, fun u hu => Finset.card_le_one.mp hc₁_le1 u hu u₀ hu₀⟩
      have hlt : (Au u₀).card < (Av.erase c₁).card := by
        rw [hAu_card u₀ (Finset.mem_filter.mp hu₀).1, Finset.card_erase_of_mem hc₁Av, hAv_card]; omega
      obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp (show 0 < ((Av.erase c₁) \ Au u₀).card by
        have h1 := Finset.card_sdiff_add_card_inter (Av.erase c₁) (Au u₀)
        have h2 : ((Av.erase c₁) ∩ Au u₀).card ≤ (Au u₀).card := Finset.card_le_card Finset.inter_subset_right
        omega)
      refine ⟨c₂, (Finset.mem_sdiff.mp hc₂).1, fun u hu hc1 => ?_⟩
      have hu_eq : u = u₀ := Finset.mem_singleton.mp (hfilt_eq ▸ Finset.mem_filter.mpr ⟨hu, hc1⟩)
      exact hu_eq ▸ (Finset.mem_sdiff.mp hc₂).2
  obtain ⟨c₂, hc₂_er, hc₂_avoid⟩ := hex_c2
  have hc₂_ne_c₁ : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_er).1
  have hc₂Av : c₂ ∈ Av := Finset.mem_of_mem_erase hc₂_er
  let fv : Finset (Fin 9) := {c₁, c₂}
  have hfv_card : fv.card = 2 := Finset.card_pair hc₂_ne_c₁.symm
  have hfv_sub : fv ⊆ avail v := fun c hc => by
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hAv_sub hc₁Av
    · rw [Finset.mem_singleton.mp hc']; exact hAv_sub hc₂Av
  have hex_fu : ∀ u ∈ L, ∃ S ⊆ Au u \ fv, S.card = 2 := fun u hu => by
    apply Finset.exists_subset_card_eq
    have hAu3 := hAu_card u hu
    have hsp := Finset.card_sdiff_add_card_inter (Au u) fv
    have hinter_le1 : (Au u ∩ fv).card ≤ 1 := by
      by_cases hc1 : c₁ ∈ Au u
      · have hc2 : c₂ ∉ Au u := hc₂_avoid u hu hc1
        have hsub : Au u ∩ fv ⊆ {c₁} := fun c hc => by
          rcases Finset.mem_inter.mp hc with ⟨hA, hF⟩
          rcases Finset.mem_insert.mp hF with hcc1 | hF'
          · exact hcc1 ▸ Finset.mem_singleton_self c₁
          · exact False.elim (hc2 ((Finset.mem_singleton.mp hF') ▸ hA))
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hsub : Au u ∩ fv ⊆ {c₂} := fun c hc => by
          rcases Finset.mem_inter.mp hc with ⟨hA, hF⟩
          rcases Finset.mem_insert.mp hF with rfl | hF'
          · exact False.elim (hc1 hA)
          · exact hF'
        exact (Finset.card_le_card hsub).trans (by simp)
    omega
  let fu (u : V) : Finset (Fin 9) := if hu : u ∈ L then (hex_fu u hu).choose else ({0, 1} : Finset (Fin 9))
  let f : V → Finset (Fin 9) := fun x => if x = v then fv else if x ∈ L then fu x else f₀ x
  have hdisj_avail : ∀ x w : V, w ∉ insert v L → G.Adj x w → Disjoint (avail x) (f₀ w) := fun x w hw hxw =>
    Finset.disjoint_left.mpr fun c hcA hcw =>
      (Finset.mem_sdiff.mp hcA).2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hxw⟩, hcw⟩)
  refine ⟨f, fun x => ?_, fun x y hxy => ?_⟩
  · dsimp only [f]; split_ifs with hx1 hx2
    · exact hfv_card
    · simp only [fu, hx2, ↓reduceDIte]; exact (hex_fu x hx2).choose_spec.2
    · exact hf₀2 x
  · by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (G.ne_of_adj hxy).symm
      by_cases hyL : y ∈ L
      · simp only [f, ↓reduceIte, hyv, hyL, fu, ↓reduceDIte]
        exact Finset.disjoint_right.mpr fun c hc => (Finset.mem_sdiff.mp ((hex_fu y hyL).choose_spec.1 hc)).2
      · have hyOut : y ∉ insert x L := fun h => (Finset.mem_insert.mp h).elim hyv hyL
        simp only [f, ↓reduceIte, hyv, hyL]
        exact (hdisj_avail x y hyOut hxy).mono_left hfv_sub
    · by_cases hyv : y = v
      · subst hyv
        by_cases hxL : x ∈ L
        · simp only [f, hxv, hxL, ↓reduceIte, fu, ↓reduceDIte]
          exact Finset.disjoint_left.mpr fun c hc => (Finset.mem_sdiff.mp ((hex_fu x hxL).choose_spec.1 hc)).2
        · have hxOut : x ∉ insert y L := fun h => (Finset.mem_insert.mp h).elim hxv hxL
          simp only [f, hxv, hxL, ↓reduceIte]
          exact (hdisj_avail y x hxOut hxy.symm).symm.mono_right hfv_sub
      · by_cases hxL : x ∈ L
        · by_cases hyL : y ∈ L
          · exact False.elim (hL_ind x hxL y hyL hxy)
          · have hyOut : y ∉ insert v L := fun h => (Finset.mem_insert.mp h).elim hyv hyL
            simp only [f, hxv, hyv, hxL, hyL, ↓reduceIte, fu, ↓reduceDIte]
            exact (hdisj_avail x y hyOut hxy).mono_left
              (((hex_fu x hxL).choose_spec.1.trans Finset.sdiff_subset).trans (hAu_sub x hxL))
        · by_cases hyL : y ∈ L
          · have hxOut : x ∉ insert v L := fun h => (Finset.mem_insert.mp h).elim hxv hxL
            simp only [f, hxv, hyv, hxL, hyL, ↓reduceIte, fu, ↓reduceDIte]
            exact (hdisj_avail y x hxOut hxy.symm).symm.mono_right
              (((hex_fu y hyL).choose_spec.1.trans Finset.sdiff_subset).trans (hAu_sub y hyL))
          · have hxOut : x ∉ insert v L := fun h => (Finset.mem_insert.mp h).elim hxv hxL
            have hyOut : y ∉ insert v L := fun h => (Finset.mem_insert.mp h).elim hyv hyL
            simp only [f, hxv, hyv, hxL, hyL, ↓reduceIte]
            exact hf₀_prop x y hxOut hyOut hxy

/-- **Permuting `Fin 9` to Match Three Pairwise Disjoint 2-Sets (Separating-Triangle Gluing Helper):** -/
private lemma perm_fin9_three_pairs (A₁ A₂ A₃ B₁ B₂ B₃ : Finset (Fin 9))
    (hA1 : A₁.card = 2) (hA2 : A₂.card = 2) (hA3 : A₃.card = 2)
    (hB1 : B₁.card = 2) (hB2 : B₂.card = 2) (hB3 : B₃.card = 2)
    (hdA12 : Disjoint A₁ A₂) (hdA13 : Disjoint A₁ A₃) (hdA23 : Disjoint A₂ A₃)
    (hdB12 : Disjoint B₁ B₂) (hdB13 : Disjoint B₁ B₃) (hdB23 : Disjoint B₂ B₃) :
    ∃ π : Equiv.Perm (Fin 9), B₁.image π = A₁ ∧ B₂.image π = A₂ ∧ B₃.image π = A₃ := by
  let R_A : Finset (Fin 9) := Finset.univ \ (A₁ ∪ A₂ ∪ A₃)
  let R_B : Finset (Fin 9) := Finset.univ \ (B₁ ∪ B₂ ∪ B₃)
  have hcard_uA : (A₁ ∪ A₂ ∪ A₃).card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdA13, hdA23⟩),
      Finset.card_union_of_disjoint hdA12, hA1, hA2, hA3]
  have hcard_uB : (B₁ ∪ B₂ ∪ B₃).card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdB13, hdB23⟩),
      Finset.card_union_of_disjoint hdB12, hB1, hB2, hB3]
  have hRA : R_A.card = 3 := by
    dsimp only [R_A]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard_uA]
  have hRB : R_B.card = 3 := by
    dsimp only [R_B]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard_uB]
  let e1 : {c // c ∈ B₁} ≃ {c // c ∈ A₁} := Fintype.equivOfCardEq (by simp [hA1, hB1])
  let e2 : {c // c ∈ B₂} ≃ {c // c ∈ A₂} := Fintype.equivOfCardEq (by simp [hA2, hB2])
  let e3 : {c // c ∈ B₃} ≃ {c // c ∈ A₃} := Fintype.equivOfCardEq (by simp [hA3, hB3])
  let eR : {c // c ∈ R_B} ≃ {c // c ∈ R_A} := Fintype.equivOfCardEq (by simp [hRA, hRB])
  let toF : Fin 9 → Fin 9 := fun c =>
    if h1 : c ∈ B₁ then (e1 ⟨c, h1⟩).1
    else if h2 : c ∈ B₂ then (e2 ⟨c, h2⟩).1
    else if h3 : c ∈ B₃ then (e3 ⟨c, h3⟩).1
    else (eR ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hu => by
      rcases Finset.mem_union.mp hu with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact h1 h1'
        · exact h2 h2'
      · exact h3 h3'⟩⟩).1
  let invF : Fin 9 → Fin 9 := fun c =>
    if h1 : c ∈ A₁ then (e1.symm ⟨c, h1⟩).1
    else if h2 : c ∈ A₂ then (e2.symm ⟨c, h2⟩).1
    else if h3 : c ∈ A₃ then (e3.symm ⟨c, h3⟩).1
    else (eR.symm ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hu => by
      rcases Finset.mem_union.mp hu with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact h1 h1'
        · exact h2 h2'
      · exact h3 h3'⟩⟩).1
  have hleft : Function.LeftInverse invF toF := fun c => by
    dsimp only [toF, invF]
    by_cases h1 : c ∈ B₁
    · simp only [h1, ↓reduceDIte, (e1 ⟨c, h1⟩).2]; exact congrArg Subtype.val (e1.symm_apply_apply ⟨c, h1⟩)
    · by_cases h2 : c ∈ B₂
      · have hn1 : (e2 ⟨c, h2⟩).1 ∉ A₁ := Finset.disjoint_right.mp hdA12 (e2 ⟨c, h2⟩).2
        simp only [h1, h2, hn1, ↓reduceDIte, (e2 ⟨c, h2⟩).2]; exact congrArg Subtype.val (e2.symm_apply_apply ⟨c, h2⟩)
      · by_cases h3 : c ∈ B₃
        · have hn1 : (e3 ⟨c, h3⟩).1 ∉ A₁ := Finset.disjoint_right.mp hdA13 (e3 ⟨c, h3⟩).2
          have hn2 : (e3 ⟨c, h3⟩).1 ∉ A₂ := Finset.disjoint_right.mp hdA23 (e3 ⟨c, h3⟩).2
          simp only [h1, h2, h3, hn1, hn2, ↓reduceDIte, (e3 ⟨c, h3⟩).2]; exact congrArg Subtype.val (e3.symm_apply_apply ⟨c, h3⟩)
        · have hRmem : c ∈ R_B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hu => by
            rcases Finset.mem_union.mp hu with h12 | h3'
            · rcases Finset.mem_union.mp h12 with h1' | h2' <;> [exact h1 h1'; exact h2 h2']
            · exact h3 h3'⟩
          have hRAm := (eR ⟨c, hRmem⟩).2
          have hn1 : (eR ⟨c, hRmem⟩).1 ∉ A₁ := fun h => (Finset.mem_sdiff.mp hRAm).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hn2 : (eR ⟨c, hRmem⟩).1 ∉ A₂ := fun h => (Finset.mem_sdiff.mp hRAm).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hn3 : (eR ⟨c, hRmem⟩).1 ∉ A₃ := fun h => (Finset.mem_sdiff.mp hRAm).2 (Finset.mem_union_right _ h)
          simp only [h1, h2, h3, hn1, hn2, hn3, ↓reduceDIte]; exact congrArg Subtype.val (eR.symm_apply_apply ⟨c, hRmem⟩)
  have hright : Function.RightInverse invF toF := fun c => by
    dsimp only [toF, invF]
    by_cases h1 : c ∈ A₁
    · simp only [h1, ↓reduceDIte, (e1.symm ⟨c, h1⟩).2]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨c, h1⟩)
    · by_cases h2 : c ∈ A₂
      · have hn1 : (e2.symm ⟨c, h2⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdB12 (e2.symm ⟨c, h2⟩).2
        simp only [h1, h2, hn1, ↓reduceDIte, (e2.symm ⟨c, h2⟩).2]; exact congrArg Subtype.val (e2.apply_symm_apply ⟨c, h2⟩)
      · by_cases h3 : c ∈ A₃
        · have hn1 : (e3.symm ⟨c, h3⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdB13 (e3.symm ⟨c, h3⟩).2
          have hn2 : (e3.symm ⟨c, h3⟩).1 ∉ B₂ := Finset.disjoint_right.mp hdB23 (e3.symm ⟨c, h3⟩).2
          simp only [h1, h2, h3, hn1, hn2, ↓reduceDIte, (e3.symm ⟨c, h3⟩).2]; exact congrArg Subtype.val (e3.apply_symm_apply ⟨c, h3⟩)
        · have hRmem : c ∈ R_A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, fun hu => by
            rcases Finset.mem_union.mp hu with h12 | h3'
            · rcases Finset.mem_union.mp h12 with h1' | h2' <;> [exact h1 h1'; exact h2 h2']
            · exact h3 h3'⟩
          have hRBm := (eR.symm ⟨c, hRmem⟩).2
          have hn1 : (eR.symm ⟨c, hRmem⟩).1 ∉ B₁ := fun h => (Finset.mem_sdiff.mp hRBm).2 (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hn2 : (eR.symm ⟨c, hRmem⟩).1 ∉ B₂ := fun h => (Finset.mem_sdiff.mp hRBm).2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hn3 : (eR.symm ⟨c, hRmem⟩).1 ∉ B₃ := fun h => (Finset.mem_sdiff.mp hRBm).2 (Finset.mem_union_right _ h)
          simp only [h1, h2, h3, hn1, hn2, hn3, ↓reduceDIte]; exact congrArg Subtype.val (eR.apply_symm_apply ⟨c, hRmem⟩)
  let π : Equiv.Perm (Fin 9) := ⟨toF, invF, hleft, hright⟩
  refine ⟨π, ?_, ?_, ?_⟩
  · ext a; simp only [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; change toF b ∈ A₁; simp only [toF, hb, ↓reduceDIte]; exact (e1 ⟨b, hb⟩).2
    · intro ha; refine ⟨(e1.symm ⟨a, ha⟩).1, (e1.symm ⟨a, ha⟩).2, ?_⟩
      change toF (e1.symm ⟨a, ha⟩).1 = a
      simp only [toF, (e1.symm ⟨a, ha⟩).2, ↓reduceDIte]; exact congrArg Subtype.val (e1.apply_symm_apply ⟨a, ha⟩)
  · ext a; simp only [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; change toF b ∈ A₂
      have hn1 : b ∉ B₁ := Finset.disjoint_right.mp hdB12 hb
      simp only [toF, hn1, hb, ↓reduceDIte]; exact (e2 ⟨b, hb⟩).2
    · intro ha; refine ⟨(e2.symm ⟨a, ha⟩).1, (e2.symm ⟨a, ha⟩).2, ?_⟩
      change toF (e2.symm ⟨a, ha⟩).1 = a
      have hn1 : (e2.symm ⟨a, ha⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdB12 (e2.symm ⟨a, ha⟩).2
      simp only [toF, hn1, (e2.symm ⟨a, ha⟩).2, ↓reduceDIte]; exact congrArg Subtype.val (e2.apply_symm_apply ⟨a, ha⟩)
  · ext a; simp only [Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩; change toF b ∈ A₃
      have hn1 : b ∉ B₁ := Finset.disjoint_right.mp hdB13 hb
      have hn2 : b ∉ B₂ := Finset.disjoint_right.mp hdB23 hb
      simp only [toF, hn1, hn2, hb, ↓reduceDIte]; exact (e3 ⟨b, hb⟩).2
    · intro ha; refine ⟨(e3.symm ⟨a, ha⟩).1, (e3.symm ⟨a, ha⟩).2, ?_⟩
      change toF (e3.symm ⟨a, ha⟩).1 = a
      have hn1 : (e3.symm ⟨a, ha⟩).1 ∉ B₁ := Finset.disjoint_right.mp hdB13 (e3.symm ⟨a, ha⟩).2
      have hn2 : (e3.symm ⟨a, ha⟩).1 ∉ B₂ := Finset.disjoint_right.mp hdB23 (e3.symm ⟨a, ha⟩).2
      simp only [toF, hn1, hn2, (e3.symm ⟨a, ha⟩).2, ↓reduceDIte]; exact congrArg Subtype.val (e3.apply_symm_apply ⟨a, ha⟩)

/-- Helper: in a simple map `M`, the number of `M.toSimpleGraph`-neighbors of `v` equals `M.vertexDeg v`. -/
private lemma card_neighbors_eq_vertexDeg {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (v : M.Vertex) :
    (Finset.univ.filter (fun w => M.toSimpleGraph.Adj v w)).card = M.vertexDeg v := by
  unfold CombMap.vertexDeg orbitSize
  symm
  refine Finset.card_bij (fun d _ => M.vertOf (M.α d)) ?_ ?_ ?_
  · intro d hd
    have hdv : M.vertOf d = v := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨d, hdv, rfl⟩⟩
  · intro d₁ hd₁ d₂ hd₂ hEq
    exact hS.2 d₁ d₂ ((Finset.mem_filter.mp hd₁).2.trans (Finset.mem_filter.mp hd₂).2.symm) hEq
  · intro w hw
    obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (Finset.mem_filter.mp hw).2
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hdv⟩, hdw⟩

/-- **Minimal-Counterexample Structural Package (Connected, `δ ≥ 4`, Triangulation, No Separating
Triangles, Chordless Rings, and `δ ≥ 5`):**
For any simple planar map `M` with `5 ≤ M.numVertices` and `¬ HasTwoFoldNineColoring M.toSimpleGraph`,
assuming every planar map with `< M.numVertices` vertices (`ihV`) and every simple planar map with
`= M.numVertices` vertices and `> M.numEdges` edges (`ihE`) is 2-fold 9-colorable:
1. `M.numComps = 1` (connected),
2. `∀ f : M.Face, M.faceDeg f = 3` and `∀ d : D, M.φ (M.φ (M.φ d)) = d` (triangulation!),
3. `∀ v : M.Vertex, 5 ≤ M.vertexDeg v` (minimum degree `≥ 5`),
4. **Chordless neighbor rings:** for every vertex `v`, dart `d₀` at `v` (`M.vertOf d₀ = v`), and
   indices `i, j : Fin (M.vertexDeg v)` with `i ≠ j`, `(i.1 + 1) % d ≠ j.1`, `(j.1 + 1) % d ≠ i.1`,
   `¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀)))`! -/
private lemma min_counterexample_structure {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hV5 : 5 ≤ M.numVertices) (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (ihE : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.IsSimpleMap → M'.numVertices = M.numVertices → M.numEdges < M'.numEdges →
      HasTwoFoldNineColoring M'.toSimpleGraph) :
    M.numComps = 1 ∧
    (∀ f : M.Face, M.faceDeg f = 3) ∧
    (∀ d : D, M.φ (M.φ (M.φ d)) = d) ∧
    (∀ v : M.Vertex, 5 ≤ M.vertexDeg v) ∧
    (∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀)))) := by
  have hD_ne : Nonempty D := by
    by_contra hE; rw [not_nonempty_iff] at hE
    have hV0 : M.numVertices = 0 := by
      have hcard : Fintype.card D = 0 := Fintype.card_eq_zero
      have hsum := M.sum_vertex_deg_eq_two_edges
      have h2 := M.two_mul_numEdges_eq_card
      have hpos : ∀ v : M.Vertex, 1 ≤ M.vertexDeg v := fun v => by
        obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
        exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩⟩
      have hle : M.numVertices ≤ ∑ v : M.Vertex, M.vertexDeg v := by
        calc M.numVertices = ∑ _v : M.Vertex, 1 := by simp [CombMap.numVertices, numOrbits]
          _ ≤ ∑ v : M.Vertex, M.vertexDeg v := Finset.sum_le_sum fun v _ => hpos v
      omega
    omega
  -- 1. Connected (`M.numComps = 1`):
  have hconn : M.numComps = 1 := by
    by_contra hne1
    obtain ⟨d₀⟩ := hD_ne
    have hpos : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
    have hex2 : ∃ d₁ : D, M.compOf d₁ ≠ M.compOf d₀ := by
      by_contra hall; push Not at hall
      have hsub : Subsingleton M.Comp := ⟨fun c₁ c₂ => by
        obtain ⟨x₁, rfl⟩ := M.compOf_surjective c₁; obtain ⟨x₂, rfl⟩ := M.compOf_surjective c₂
        exact (hall x₁).trans (hall x₂).symm⟩
      have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨d₁, hcd⟩ := hex2
    have hdne : d₁ ≠ d₀ := fun h => hcd (congrArg M.compOf h)
    have hvne : M.vertOf d₁ ≠ M.vertOf d₀ := fun h => hcd
      (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h)))
    have hna : ¬ M.toSimpleGraph.Adj (M.vertOf d₁) (M.vertOf d₀) := by
      rintro ⟨_, d, h1, h2⟩
      have hc1 : M.compOf d₁ = M.compOf d := M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h1.symm))
      have hc2 : M.compOf (M.α d) = M.compOf d₀ := M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h2))
      exact hcd (hc1.trans ((M.compOf_α d).symm.trans hc2))
    have hp := addEdgeAtCorners_props M hdne
    exact hno (hp.2.2.2.2.2.2.2.2.2.2.2.2 (ihE _ (hp.2.2.2.2.2.2.2.2.2.1 hP (Or.inr hcd))
      (hp.2.2.2.2.2.2.2.2.2.2.2.1 hS hvne hna) hp.1 (by omega)))
  -- 2. Minimum degree ≥ 4 (greedy extension for deg ≤ 3):
  have hdeg4 : ∀ v : M.Vertex, 4 ≤ M.vertexDeg v := by
    intro v
    by_contra hlt
    obtain ⟨f₀, hf₀2, hf₀prop, _⟩ := planar_dartList_contraction_coloring M hP ihV {v}
      (Finset.singleton_nonempty v) [] (fun _ h => False.elim (List.not_mem_nil h))
      (fun u w _ _ heq hadj =>
        M.toSimpleGraph.ne_of_adj hadj (eqvGen_false_eq (fun _ _ ⟨_, hm, _⟩ => List.not_mem_nil hm) heq))
    let Nv : Finset M.Vertex := Finset.univ.filter (fun w => M.toSimpleGraph.Adj v w)
    have hNv_card : Nv.card ≤ 3 := by rw [card_neighbors_eq_vertexDeg M hS v]; omega
    let used : Finset (Fin 9) := Nv.biUnion f₀
    have hused_le : used.card ≤ 6 := by
      calc used.card ≤ ∑ w ∈ Nv, (f₀ w).card := Finset.card_biUnion_le
        _ = ∑ _w ∈ Nv, 2 := Finset.sum_congr rfl fun w _ => hf₀2 w
        _ = 2 * Nv.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 6 := by omega
    have havail : 2 ≤ (Finset.univ \ used).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨fv, hfv_sub, hfv_card⟩ := Finset.exists_subset_card_eq havail
    apply hno
    refine ⟨fun u => if u = v then fv else f₀ u, fun u => by dsimp only; split_ifs <;> [exact hfv_card; exact hf₀2 u],
      fun u w huw => ?_⟩
    by_cases huv : u = v
    · subst huv
      have hwv : w ≠ u := (M.toSimpleGraph.ne_of_adj huw).symm
      simp only [↓reduceIte, hwv]
      exact Finset.disjoint_left.mpr fun c hcf hcw =>
        (Finset.mem_sdiff.mp (hfv_sub hcf)).2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩, hcw⟩)
    · by_cases hwv : w = v
      · subst hwv
        simp only [huv, ↓reduceIte]
        exact Finset.disjoint_right.mpr fun c hcf hcu =>
          (Finset.mem_sdiff.mp (hfv_sub hcf)).2 (Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huw.symm⟩, hcu⟩)
      · simp only [huv, hwv, ↓reduceIte]
        exact hf₀prop u w (Finset.notMem_singleton.mpr huv) (Finset.notMem_singleton.mpr hwv) huw
  -- 3. Simple face boundaries (no repeated vertex on a face):
  have hface_simple : ∀ d₁ d₂ : D, M.faceOf d₁ = M.faceOf d₂ → M.vertOf d₁ = M.vertOf d₂ → d₁ = d₂ := by
    intro d₁ d₂ hf hv
    by_contra hdne
    obtain ⟨_, _, _, hvert', hve0, hve1, hφe0, hφe1, _, hP'fn, hC'fn, _, _⟩ := addEdgeAtCorners_props M hdne
    let M' := addEdgeAtCorners M d₁ d₂ hdne
    have hP' : M'.IsPlanarMap := hP'fn hP (Or.inl hf)
    have hC' : M'.numComps = 1 := (hC'fn hf).trans hconn
    have hv01 : M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inr true) :=
      hve0.trans (((hvert' d₁ d₂).mpr hv).trans hve1.symm)
    obtain ⟨U, hU_cyc, hU_wall, _, hU_sep⟩ := simple_dicycle_dual_dicut_separation M' hC' hP' (m := 1) le_rfl
      (fun _ => Sum.inr false)
      (fun k => by fin_cases k; exact hv01.symm)
      (fun i j _ => by fin_cases i; fin_cases j; rfl)
      (fun i j h => by cases h)
    have hf_d2_in : M'.faceOf (Sum.inl d₂) ∈ U := by
      have h1 : M'.faceOf (M'.φ (Sum.inr false)) = M'.faceOf (Sum.inr false) := orbitOf_apply M'.φ _
      rw [hφe0] at h1; rw [h1]; exact (hU_cyc 0).1
    have hf_d1_out : M'.faceOf (Sum.inl d₁) ∉ U := by
      have h1 : M'.faceOf (M'.φ (Sum.inr true)) = M'.faceOf (Sum.inr true) := orbitOf_apply M'.φ _
      rw [hφe1] at h1; rw [h1]; exact (hU_cyc 0).2
    have hαd2_in : M'.faceOf (M'.α (Sum.inl d₂)) ∈ U :=
      (hU_wall (Sum.inl d₂) (fun _ h => by cases h) (fun _ h => by cases h)).mp hf_d2_in
    have hαd1_out : M'.faceOf (M'.α (Sum.inl d₁)) ∉ U := fun h =>
      hf_d1_out ((hU_wall (Sum.inl d₁) (fun _ h => by cases h) (fun _ h => by cases h)).mpr h)
    have hnot_c2 : ∀ k : Fin 1, M'.vertOf (M'.α (Sum.inl d₂)) ≠ M'.vertOf (Sum.inr false) := fun _ h =>
      hS.1 d₂ ((hvert' d₂ (M.α d₂)).mp (hve1.symm.trans (hv01.symm.trans h.symm)))
    have hnot_c1 : ∀ k : Fin 1, M'.vertOf (M'.α (Sum.inl d₁)) ≠ M'.vertOf (Sum.inr false) := fun _ h =>
      hS.1 d₁ ((hvert' d₁ (M.α d₁)).mp (hve0.symm.trans h.symm))
    obtain ⟨hne_u', hna_u'⟩ := hU_sep (M'.α (Sum.inl d₂)) (M'.α (Sum.inl d₁)) hnot_c2 hnot_c1 hαd2_in hαd1_out
    have hvφ : ∀ d : D, M.vertOf (M.φ d) = M.vertOf (M.α d) := fun d => by
      rw [CombMap.φ_apply, CombMap.vertOf, CombMap.vertOf, orbitOf_eq_iff]
      exact ⟨1, by simp⟩
    have hne_u : M.vertOf (M.φ d₂) ≠ M.vertOf (M.φ d₁) := fun h =>
      hne_u' ((hvert' (M.α d₂) (M.α d₁)).mpr ((hvφ d₂).symm.trans (h.trans (hvφ d₁))))
    have hna_u : ¬ M.toSimpleGraph.Adj (M.vertOf (M.φ d₂)) (M.vertOf (M.φ d₁)) := by
      rintro ⟨_, e, he2, he1⟩
      exact hna_u' ⟨hne_u', Sum.inl e, (hvert' e (M.α d₂)).mpr (he2.trans (hvφ d₂)),
        (hvert' (M.α e) (M.α d₁)).mpr (he1.trans (hvφ d₁))⟩
    have hdφ_ne : M.φ d₂ ≠ M.φ d₁ := fun h => hne_u (congrArg M.vertOf h)
    have hfφ : M.faceOf (M.φ d₂) = M.faceOf (M.φ d₁) := by
      rw [CombMap.faceOf, CombMap.faceOf, orbitOf_apply, orbitOf_apply]; exact hf.symm
    obtain ⟨hV2, hE2, _, _, _, _, _, _, _, hP2fn, _, hS2fn, hcol2⟩ := addEdgeAtCorners_props M hdφ_ne
    exact hno (hcol2 (ihE _ (hP2fn hP (Or.inl hfφ)) (hS2fn hS hne_u hna_u) hV2 (by omega)))
  -- 4. Triangulation (`faceDeg f = 3` and `M.φ (M.φ (M.φ d)) = d`):
  have hface3 : ∀ f : M.Face, M.faceDeg f = 3 := by
    intro f
    have hge3 : 3 ≤ M.faceDeg f := M.simple_faceDeg_ge_three hS (fun v => by have := hdeg4 v; omega) f
    by_contra hne3
    have hge4 : 4 ≤ M.faceDeg f := by omega
    obtain ⟨d₀, rfl⟩ := orbitOf_surjective M.φ f
    have horb := orbit_pow_bijection_local M.φ d₀
    have hm4 : 4 ≤ orbitSize M.φ (orbitOf M.φ d₀) := hge4
    let fd (i : Fin 4) : D := (M.φ ^ i.1) d₀
    have hfd_inj : Function.Injective fd := fun i j h => by
      have := horb.1 (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) h
      exact Fin.ext (by simpa using congrArg Fin.val this)
    have hfd_face : ∀ i : Fin 4, M.faceOf (fd i) = M.faceOf d₀ := fun i =>
      (horb.2.2 (fd i)).mpr ⟨⟨i.1, by omega⟩, rfl⟩
    have hv_inj : Function.Injective (fun i : Fin 4 => M.vertOf (fd i)) := fun i j h =>
      hfd_inj (hface_simple _ _ ((hfd_face i).trans (hfd_face j).symm) h)
    have hφ01 : M.φ (fd 0) = fd 1 := by simp [fd]
    have hφ23 : M.φ (fd 2) = fd 3 := by dsimp only [fd]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl
    have hadj02 : M.toSimpleGraph.Adj (M.vertOf (fd 0)) (M.vertOf (fd 2)) := by
      by_contra hna
      obtain ⟨hV2, hE2, _, _, _, _, _, _, _, hP2fn, _, hS2fn, hcol2⟩ :=
        addEdgeAtCorners_props M (show fd 0 ≠ fd 2 from fun h => absurd (hfd_inj h) (by decide))
      exact hno (hcol2 (ihE _ (hP2fn hP (Or.inl ((hfd_face 0).trans (hfd_face 2).symm)))
        (hS2fn hS (fun h => absurd (hv_inj h) (by decide)) hna) hV2 (by omega)))
    have hadj13 : M.toSimpleGraph.Adj (M.vertOf (fd 1)) (M.vertOf (fd 3)) := by
      by_contra hna
      obtain ⟨hV2, hE2, _, _, _, _, _, _, _, hP2fn, _, hS2fn, hcol2⟩ :=
        addEdgeAtCorners_props M (show fd 1 ≠ fd 3 from fun h => absurd (hfd_inj h) (by decide))
      exact hno (hcol2 (ihE _ (hP2fn hP (Or.inl ((hfd_face 1).trans (hfd_face 3).symm)))
        (hS2fn hS (fun h => absurd (hv_inj h) (by decide)) hna) hV2 (by omega)))
    obtain ⟨_, e02, he02_s, he02_t⟩ := hadj02
    have hne02 : fd 0 ≠ fd 2 := fun h => absurd (hfd_inj h) (by decide)
    obtain ⟨_, _, _, hvert', hve0, hve1, hφe0, hφe1, hφinl, hP'fn, hC'fn, _, _⟩ := addEdgeAtCorners_props M hne02
    let M' := addEdgeAtCorners M (fd 0) (fd 2) hne02
    have hP' : M'.IsPlanarMap := hP'fn hP (Or.inl ((hfd_face 0).trans (hfd_face 2).symm))
    have hC' : M'.numComps = 1 := (hC'fn ((hfd_face 0).trans (hfd_face 2).symm)).trans hconn
    let cyc : Fin 2 → D ⊕ Bool := ![Sum.inr false, Sum.inl (M.α e02)]
    obtain ⟨U, hU_cyc, _, _, hU_sep⟩ := simple_dicycle_dual_dicut_separation M' hC' hP' (m := 2) (by omega) cyc
      (fun k => by
        fin_cases k
        · change M'.vertOf (Sum.inr true) = M'.vertOf (Sum.inl (M.α e02))
          exact hve1.trans ((hvert' (fd 2) (M.α e02)).mpr he02_t.symm)
        · change M'.vertOf (Sum.inl (M.α (M.α e02))) = M'.vertOf (Sum.inr false)
          rw [M.α_invol]; exact ((hvert' e02 (fd 0)).mpr he02_s).trans hve0.symm)
      (fun i j h => by
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso; change M'.vertOf (Sum.inr false) = M'.vertOf (Sum.inl (M.α e02)) at h
          have := (hvert' (fd 0) (M.α e02)).mp (hve0.symm.trans h)
          exact absurd (hv_inj (this.trans he02_t)) (by decide)
        · exfalso; change M'.vertOf (Sum.inl (M.α e02)) = M'.vertOf (Sum.inr false) at h
          have := (hvert' (fd 0) (M.α e02)).mp (hve0.symm.trans h.symm)
          exact absurd (hv_inj (this.trans he02_t)) (by decide)
        · rfl)
      (fun i j h => by
        fin_cases i <;> fin_cases j <;> simp [cyc, M', addEdgeAtCorners] at h
        exact M.α_ne e02 h.symm)
    -- `Sum.inl (fd 3)` is on `U`-side (`M'.φ (Sum.inr false) = Sum.inl (fd 2)` and `M'.φ (Sum.inl (fd 2)) = Sum.inl (fd 3)`):
    have hfd3_in : M'.faceOf (Sum.inl (fd 3)) ∈ U := by
      have h2 : M'.φ (Sum.inl (fd 2)) = Sum.inl (fd 3) := by
        rw [hφinl (fd 2), hφ23]
        have hn0 : fd 3 ≠ fd 0 := fun h => absurd (hfd_inj h) (by decide)
        have hn2 : fd 3 ≠ fd 2 := fun h => absurd (hfd_inj h) (by decide)
        simp [hn0, hn2]
      have hf3 : M'.faceOf (Sum.inl (fd 3)) = M'.faceOf (Sum.inr false) := by
        calc M'.faceOf (Sum.inl (fd 3)) = M'.faceOf (M'.φ (Sum.inl (fd 2))) := by rw [h2]
          _ = M'.faceOf (Sum.inl (fd 2)) := orbitOf_apply M'.φ _
          _ = M'.faceOf (M'.φ (Sum.inr false)) := by rw [hφe0]
          _ = M'.faceOf (Sum.inr false) := orbitOf_apply M'.φ _
      rw [hf3]; exact (hU_cyc 0).1
    -- `Sum.inl (fd 1)` is on `Uᶜ`-side (`M'.φ (Sum.inr true) = Sum.inl (fd 0)` and `M'.φ (Sum.inl (fd 0)) = Sum.inl (fd 1)`):
    have hfd1_out : M'.faceOf (Sum.inl (fd 1)) ∉ U := by
      have h2 : M'.φ (Sum.inl (fd 0)) = Sum.inl (fd 1) := by
        rw [hφinl (fd 0), hφ01]
        have hn0 : fd 1 ≠ fd 0 := fun h => absurd (hfd_inj h) (by decide)
        have hn2 : fd 1 ≠ fd 2 := fun h => absurd (hfd_inj h) (by decide)
        simp [hn0, hn2]
      have hf1 : M'.faceOf (Sum.inl (fd 1)) = M'.faceOf (Sum.inr true) := by
        calc M'.faceOf (Sum.inl (fd 1)) = M'.faceOf (M'.φ (Sum.inl (fd 0))) := by rw [h2]
          _ = M'.faceOf (Sum.inl (fd 0)) := orbitOf_apply M'.φ _
          _ = M'.faceOf (M'.φ (Sum.inr true)) := by rw [hφe1]
          _ = M'.faceOf (Sum.inr true) := orbitOf_apply M'.φ _
      rw [hf1]; exact (hU_cyc 0).2
    have hnot3 : ∀ k : Fin 2, M'.vertOf (Sum.inl (fd 3)) ≠ M'.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact absurd (hv_inj ((hvert' (fd 3) (fd 0)).mp (h.trans hve0))) (by decide)
      · exact absurd (hv_inj (((hvert' (fd 3) (M.α e02)).mp h).trans he02_t)) (by decide)
    have hnot1 : ∀ k : Fin 2, M'.vertOf (Sum.inl (fd 1)) ≠ M'.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact absurd (hv_inj ((hvert' (fd 1) (fd 0)).mp (h.trans hve0))) (by decide)
      · exact absurd (hv_inj (((hvert' (fd 1) (M.α e02)).mp h).trans he02_t)) (by decide)
    obtain ⟨hne31, hna31⟩ := hU_sep (Sum.inl (fd 3)) (Sum.inl (fd 1)) hnot3 hnot1 hfd3_in hfd1_out
    obtain ⟨_, e13, he13_s, he13_t⟩ := hadj13
    exact hna31 ⟨hne31, Sum.inl (M.α e13), (hvert' (M.α e13) (fd 3)).mpr he13_t,
      by change M'.vertOf (Sum.inl (M.α (M.α e13))) = _; rw [M.α_invol]; exact (hvert' e13 (fd 1)).mpr he13_s⟩
  have hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d := fun d => by
    have horb := orbit_pow_bijection_local M.φ d
    have h3 : orbitSize M.φ (orbitOf M.φ d) = 3 := hface3 (M.faceOf d)
    have hpow := horb.2.1; rw [h3] at hpow
    simpa [pow_succ', Equiv.Perm.mul_apply] using hpow
  -- 5. No separating triangle:
  have hno_sep_tri : ∀ (c : Fin 3 → D),
      (∀ k : Fin 3, M.vertOf (M.α (c k)) = M.vertOf (c ⟨(k.val + 1) % 3, Nat.mod_lt _ (by omega)⟩)) →
      Function.Injective (fun k => M.vertOf (c k)) →
      ∀ U : Finset M.Face,
        (∀ k : Fin 3, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U) →
        (∀ x : D, (∀ k : Fin 3, x ≠ c k) → (∀ k : Fin 3, M.α x ≠ c k) → (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U)) →
        (∀ x y : D, M.vertOf x = M.vertOf y → (∀ k : Fin 3, M.vertOf x ≠ M.vertOf (c k)) → (M.faceOf x ∈ U ↔ M.faceOf y ∈ U)) →
        (∀ x y : D, (∀ k : Fin 3, M.vertOf x ≠ M.vertOf (c k)) → (∀ k : Fin 3, M.vertOf y ≠ M.vertOf (c k)) →
          M.faceOf x ∈ U → M.faceOf y ∉ U → M.vertOf x ≠ M.vertOf y ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf y)) →
        ¬ ((∃ x : D, (∀ k : Fin 3, M.vertOf x ≠ M.vertOf (c k)) ∧ M.faceOf x ∈ U) ∧
           (∃ y : D, (∀ k : Fin 3, M.vertOf y ≠ M.vertOf (c k)) ∧ M.faceOf y ∉ U)) := by
    rintro c hc_step hc_inj U _ _ hU_rot hU_sep ⟨⟨x_in, hx_not, hx_U⟩, ⟨x_out, hy_not, hy_U⟩⟩
    let Vin : Finset M.Vertex := Finset.univ.filter fun v =>
      (∀ k : Fin 3, v ≠ M.vertOf (c k)) ∧ ∃ x : D, M.vertOf x = v ∧ M.faceOf x ∈ U
    let Vout : Finset M.Vertex := Finset.univ.filter fun v =>
      (∀ k : Fin 3, v ≠ M.vertOf (c k)) ∧ ∃ y : D, M.vertOf y = v ∧ M.faceOf y ∉ U
    have hVin_ne : Vin.Nonempty := ⟨M.vertOf x_in, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_not, x_in, rfl, hx_U⟩⟩
    have hVout_ne : Vout.Nonempty := ⟨M.vertOf x_out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_not, x_out, rfl, hy_U⟩⟩
    obtain ⟨f₁, hf₁2, hf₁prop, _⟩ := planar_dartList_contraction_coloring M hP ihV Vout hVout_ne []
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun u w _ _ heq hadj =>
        M.toSimpleGraph.ne_of_adj hadj (eqvGen_false_eq (fun _ _ ⟨_, hm, _⟩ => List.not_mem_nil hm) heq))
    obtain ⟨f₂, hf₂2, hf₂prop, _⟩ := planar_dartList_contraction_coloring M hP ihV Vin hVin_ne []
      (fun _ h => False.elim (List.not_mem_nil h))
      (fun u w _ _ heq hadj =>
        M.toSimpleGraph.ne_of_adj hadj (eqvGen_false_eq (fun _ _ ⟨_, hm, _⟩ => List.not_mem_nil hm) heq))
    have hc_not_in : ∀ k : Fin 3, M.vertOf (c k) ∉ Vin := fun k h => (Finset.mem_filter.mp h).2.1 k rfl
    have hc_not_out : ∀ k : Fin 3, M.vertOf (c k) ∉ Vout := fun k h => (Finset.mem_filter.mp h).2.1 k rfl
    have hc_adj : ∀ i j : Fin 3, i ≠ j → M.toSimpleGraph.Adj (M.vertOf (c i)) (M.vertOf (c j)) := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 0, rfl, hc_step 0⟩
      · exact ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 2, rfl, hc_step 2⟩).symm
      · exact ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 0, rfl, hc_step 0⟩).symm
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 1, rfl, hc_step 1⟩
      · exact (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 2, rfl, hc_step 2⟩
      · exact ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨c 1, rfl, hc_step 1⟩).symm
    obtain ⟨π, hπ0, hπ1, hπ2⟩ := perm_fin9_three_pairs
      (f₁ (M.vertOf (c 0))) (f₁ (M.vertOf (c 1))) (f₁ (M.vertOf (c 2)))
      (f₂ (M.vertOf (c 0))) (f₂ (M.vertOf (c 1))) (f₂ (M.vertOf (c 2)))
      (hf₁2 _) (hf₁2 _) (hf₁2 _) (hf₂2 _) (hf₂2 _) (hf₂2 _)
      (hf₁prop _ _ (hc_not_out 0) (hc_not_out 1) (hc_adj 0 1 (by decide)))
      (hf₁prop _ _ (hc_not_out 0) (hc_not_out 2) (hc_adj 0 2 (by decide)))
      (hf₁prop _ _ (hc_not_out 1) (hc_not_out 2) (hc_adj 1 2 (by decide)))
      (hf₂prop _ _ (hc_not_in 0) (hc_not_in 1) (hc_adj 0 1 (by decide)))
      (hf₂prop _ _ (hc_not_in 0) (hc_not_in 2) (hc_adj 0 2 (by decide)))
      (hf₂prop _ _ (hc_not_in 1) (hc_not_in 2) (hc_adj 1 2 (by decide)))
    let f₂' (v : M.Vertex) : Finset (Fin 9) := (f₂ v).image π
    have hf₂'_eq : ∀ k : Fin 3, f₂' (M.vertOf (c k)) = f₁ (M.vertOf (c k)) := fun k => by
      fin_cases k <;> [exact hπ0; exact hπ1; exact hπ2]
    have hno_cross : ∀ u ∈ Vin, ∀ w ∈ Vout, ¬ M.toSimpleGraph.Adj u w := fun u hu w hw => by
      rcases (Finset.mem_filter.mp hu).2 with ⟨hunot, x, rfl, hxU⟩
      rcases (Finset.mem_filter.mp hw).2 with ⟨hwnot, y, rfl, hyU⟩
      exact (hU_sep x y hunot hwnot hxU hyU).2
    have hnot_in_not_out : ∀ v : M.Vertex, v ∉ Vout → v ∉ Vin → ∃ k : Fin 3, v = M.vertOf (c k) := fun v hnoO hnoI => by
      by_contra hnone; push Not at hnone
      obtain ⟨d, hd⟩ := orbitOf_surjective M.σ v
      by_cases hfU : M.faceOf d ∈ U
      · exact hnoI (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnone, d, hd, hfU⟩)
      · exact hnoO (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hnone, d, hd, hfU⟩)
    have hdisj_IO : Disjoint Vin Vout := Finset.disjoint_left.mpr fun v hI hO => by
      rcases (Finset.mem_filter.mp hI).2 with ⟨hnot, x, hxv, hxU⟩
      rcases (Finset.mem_filter.mp hO).2 with ⟨_, y, hyv, hyU⟩
      exact hyU ((hU_rot x y (hxv.trans hyv.symm) (hxv.symm ▸ hnot)).mp hxU)
    have hdisj_img : ∀ {s t : Finset (Fin 9)}, Disjoint s t → Disjoint (s.image π) (t.image π) := fun hst =>
      Finset.disjoint_left.mpr fun z h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, hb, hEq⟩
        exact Finset.disjoint_left.mp hst ha (π.injective hEq ▸ hb)
    apply hno
    refine ⟨fun v => if v ∈ Vout then f₂' v else f₁ v, fun v => ?_, fun u w huw => ?_⟩
    · dsimp only; split_ifs
      · dsimp only [f₂']; rw [Finset.card_image_of_injective _ π.injective]; exact hf₂2 v
      · exact hf₁2 v
    · by_cases huO : u ∈ Vout <;> by_cases hwO : w ∈ Vout
      · simp only [huO, hwO, ↓reduceIte]
        have huNotI : u ∉ Vin := Finset.disjoint_right.mp hdisj_IO huO
        have hwNotI : w ∉ Vin := Finset.disjoint_right.mp hdisj_IO hwO
        exact hdisj_img (hf₂prop u w huNotI hwNotI huw)
      · simp only [huO, hwO, ↓reduceIte]
        by_cases hwI : w ∈ Vin
        · exact False.elim (hno_cross w hwI u huO huw.symm)
        · obtain ⟨k, rfl⟩ := hnot_in_not_out w hwO hwI
          rw [← hf₂'_eq k]
          exact hdisj_img (hf₂prop u _ (Finset.disjoint_right.mp hdisj_IO huO) (hc_not_in k) huw)
      · simp only [huO, hwO, ↓reduceIte]
        by_cases huI : u ∈ Vin
        · exact False.elim (hno_cross u huI w hwO huw)
        · obtain ⟨k, rfl⟩ := hnot_in_not_out u huO huI
          rw [← hf₂'_eq k]
          exact hdisj_img (hf₂prop _ w (hc_not_in k) (Finset.disjoint_right.mp hdisj_IO hwO) huw)
      · simp only [huO, hwO, ↓reduceIte]
        exact hf₁prop u w huO hwO huw
  -- 6. Chordless neighbor rings:
  have hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))) := by
    intro d₀ i j hij hni hnj hadj
    let d := M.vertexDeg (M.vertOf d₀)
    have horb := orbit_pow_bijection_local M.σ d₀
    let r (k : Fin d) : D := (M.σ ^ k.1) d₀
    let u (k : Fin d) : M.Vertex := M.vertOf (M.α (r k))
    have hr_vert : ∀ k : Fin d, M.vertOf (r k) = M.vertOf d₀ := fun k =>
      (horb.2.2 (r k)).mpr ⟨k, rfl⟩
    have hr_inj : Function.Injective r := horb.1
    have hu_inj : Function.Injective u := fun a b h =>
      hr_inj (hS.2 (r a) (r b) ((hr_vert a).trans (hr_vert b).symm) h)
    have hu_ne_v : ∀ k : Fin d, u k ≠ M.vertOf d₀ := fun k h =>
      hS.1 (r k) ((hr_vert k).trans h.symm)
    obtain ⟨_, e, hes, het⟩ := hadj
    let cyc : Fin 3 → D := ![r i, e, M.α (r j)]
    have hcyc_step : ∀ k : Fin 3, M.vertOf (M.α (cyc k)) = M.vertOf (cyc ⟨(k.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) := by
      intro k; fin_cases k
      · exact hes.symm
      · exact het
      · simp [cyc, M.α_invol, hr_vert]
    have hcyc_inj : Function.Injective (fun k => M.vertOf (cyc k)) := by
      intro a b h; fin_cases a <;> fin_cases b
      · rfl
      · exfalso; change M.vertOf (r i) = M.vertOf e at h; exact hu_ne_v i (hes.symm.trans (h.symm.trans (hr_vert i)))
      · exfalso; change M.vertOf (r i) = M.vertOf (M.α (r j)) at h; exact hu_ne_v j (h.symm.trans (hr_vert i))
      · exfalso; change M.vertOf e = M.vertOf (r i) at h; exact hu_ne_v i (hes.symm.trans (h.trans (hr_vert i)))
      · rfl
      · exfalso; change M.vertOf e = M.vertOf (M.α (r j)) at h; exact hij (hu_inj (hes.symm.trans h))
      · exfalso; change M.vertOf (M.α (r j)) = M.vertOf (r i) at h; exact hu_ne_v j (h.trans (hr_vert i))
      · exfalso; change M.vertOf (M.α (r j)) = M.vertOf e at h; exact hij (hu_inj (hes.symm.trans h.symm))
      · rfl
    have hcyc_no_opp : ∀ a b : Fin 3, cyc a ≠ M.α (cyc b) := fun a b h => by
      have hv1 : M.vertOf (cyc a) = M.vertOf (cyc ⟨(b.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) :=
        (congrArg M.vertOf h).trans (hcyc_step b)
      have hv2 : M.vertOf (cyc b) = M.vertOf (cyc ⟨(a.val + 1) % 3, Nat.mod_lt _ (by omega)⟩) :=
        (congrArg M.vertOf (by rw [← M.α_invol (cyc b), ← h])).symm.trans (hcyc_step a)
      have h1 := hcyc_inj hv1; have h2 := hcyc_inj hv2
      fin_cases a <;> fin_cases b <;> simp at h1 h2
    obtain ⟨U, hU_cyc, hU_wall, hU_rot, hU_sep⟩ :=
      simple_dicycle_dual_dicut_separation M hconn hP (m := 3) (by omega) cyc hcyc_step hcyc_inj hcyc_no_opp
    let i1 : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ (by have := hdeg4 (M.vertOf d₀); omega)⟩
    let j1 : Fin d := ⟨(j.1 + 1) % d, Nat.mod_lt _ (by have := hdeg4 (M.vertOf d₀); omega)⟩
    have hσ_r : ∀ k : Fin d, M.σ (r k) = r ⟨(k.1 + 1) % d, Nat.mod_lt _ (by have := hdeg4 (M.vertOf d₀); omega)⟩ := fun k => by
      dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']
      by_cases hlast : k.1 + 1 = d
      · have hdm : orbitSize M.σ (orbitOf M.σ d₀) = d := rfl
        rw [hlast, Nat.mod_self, ← hdm, horb.2.1]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]
    have hi1_in : M.faceOf (M.α (r i1)) ∈ U := by
      rw [← hσ_r i, M.faceOf_α_σ (r i)]; exact (hU_cyc 0).1
    have hj1_out : M.faceOf (M.α (r j1)) ∉ U := by
      rw [← hσ_r j, M.faceOf_α_σ (r j)]
      have h2 : M.faceOf (M.α (cyc 2)) ∉ U := (hU_cyc 2).2
      simpa [cyc, M.α_invol] using h2
    have hi1_not : ∀ k : Fin 3, M.vertOf (M.α (r i1)) ≠ M.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact hu_ne_v i1 (h.trans (hr_vert i))
      · have : i1 = i := hu_inj (h.trans hes)
        have hlt := i.2; have hd4 := hdeg4 (M.vertOf d₀)
        have hval := congrArg Fin.val this; dsimp only [i1] at hval
        by_cases hl : i.1 + 1 = d
        · rw [hl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
      · exact hni (congrArg Fin.val (hu_inj h))
    have hj1_not : ∀ k : Fin 3, M.vertOf (M.α (r j1)) ≠ M.vertOf (cyc k) := fun k h => by
      fin_cases k
      · exact hu_ne_v j1 (h.trans (hr_vert i))
      · exact hnj (congrArg Fin.val (hu_inj (h.trans hes)))
      · have : j1 = j := hu_inj h
        have hlt := j.2; have hd4 := hdeg4 (M.vertOf d₀)
        have hval := congrArg Fin.val this; dsimp only [j1] at hval
        by_cases hl : j.1 + 1 = d
        · rw [hl, Nat.mod_self] at hval; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
    exact hno_sep_tri cyc hcyc_step hcyc_inj U hU_cyc hU_wall hU_rot hU_sep
      ⟨⟨M.α (r i1), hi1_not, hi1_in⟩, ⟨M.α (r j1), hj1_not, hj1_out⟩⟩
  -- 7. Minimum degree ≥ 5 (degree-4 reduction via `planar_dartList_contraction_coloring` + `extend_star`!):
  have hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v := by
    intro v
    have h4 := hdeg4 v
    by_contra hlt
    have hv4 : M.vertexDeg v = 4 := by omega
    obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
    have hd0_deg : M.vertexDeg (M.vertOf d₀) = 4 := by
      have hv_eq : M.vertOf d₀ = v := hd₀
      rw [hv_eq, hv4]
    have horb := orbit_pow_bijection_local M.σ d₀
    let r (k : Fin 4) : D := (M.σ ^ k.1) d₀
    let u (k : Fin 4) : M.Vertex := M.vertOf (M.α (r k))
    have hr_vert : ∀ k : Fin 4, M.vertOf (r k) = v := fun k =>
      ((horb.2.2 (r k)).mpr ⟨⟨k.1, by change k.1 < M.vertexDeg (M.vertOf d₀); rw [hd0_deg]; exact k.2⟩, rfl⟩).trans hd₀
    have hu02_na : ¬ M.toSimpleGraph.Adj (u 0) (u 2) :=
      hchordless d₀ ⟨0, by rw [hd0_deg]; omega⟩ ⟨2, by rw [hd0_deg]; omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this)
        (by change (0 + 1) % M.vertexDeg (M.vertOf d₀) ≠ 2; rw [hd0_deg]; decide)
        (by change (2 + 1) % M.vertexDeg (M.vertOf d₀) ≠ 0; rw [hd0_deg]; decide)
    have hu_ne_v : ∀ k : Fin 4, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV {v}
      (Finset.singleton_nonempty v) [r 0, r 2]
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h
        · exact Or.inl (by rw [h, hr_vert 0]; exact Finset.mem_singleton_self v)
        · exact Or.inl (by rw [h, hr_vert 2]; exact Finset.mem_singleton_self v))
      (fun x y hx hy heq hadj => by
        -- Only `{v, u 0, u 2}` are merged; since `x, y ≠ v`, `x = y` or `{x, y} = {u 0, u 2}`!
        have hsub : ∀ a b, Relation.EqvGen (fun p q => ∃ d ∈ [r 0, r 2], p = M.vertOf d ∧ q = M.vertOf (M.α d)) a b →
            a = b ∨ (a ∈ ({v, u 0, u 2} : Finset M.Vertex) ∧ b ∈ ({v, u 0, u 2} : Finset M.Vertex)) := fun a b h => by
          induction h with
          | rel p q hpq =>
            rcases hpq with ⟨d, hd, rfl, rfl⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h
            · exact Or.inr ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inr ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          | refl _ => exact Or.inl rfl
          | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
          | trans _ _ _ _ _ ih1 ih2 =>
            rcases ih1 with h1 | ⟨ha, _⟩ <;> rcases ih2 with h2 | ⟨_, hc⟩
            · exact Or.inl (h1.trans h2)
            · exact Or.inr ⟨h1 ▸ ‹_›, hc⟩
            · exact Or.inr ⟨ha, h2 ▸ ‹_›⟩
            · exact Or.inr ⟨ha, hc⟩
        rcases hsub x y heq with rfl | ⟨hx3, hy3⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 hy3
          have hxv : x ≠ v := Finset.notMem_singleton.mp hx
          have hyv : y ≠ v := Finset.notMem_singleton.mp hy
          rcases hx3 with rfl | rfl | rfl <;> rcases hy3 with rfl | rfl | rfl
          · exact hxv rfl
          · exact hxv rfl
          · exact hxv rfl
          · exact hyv rfl
          · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · exact hu02_na hadj
          · exact hyv rfl
          · exact hu02_na hadj.symm
          · exact M.toSimpleGraph.ne_of_adj hadj rfl)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq (u 0) (u 2) (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, List.mem_cons_self, (hr_vert 0).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 2, List.mem_cons_of_mem _ List.mem_cons_self, (hr_vert 2).symm, rfl⟩))
    -- At most 3 distinct 2-sets on the 4 neighbors `{u 0, u 1, u 2, u 3}` of `v`, leaving `≥ 3 ≥ 2` colors!
    let Nv : Finset M.Vertex := Finset.univ.filter (fun w => M.toSimpleGraph.Adj v w)
    have hNv_sub : Nv ⊆ {u 0, u 1, u 2, u 3} := fun w hw => by
      obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp (Finset.mem_filter.mp hw).2
      obtain ⟨k, hk⟩ := (horb.2.2 d).mp (hdv.trans hd₀.symm)
      have hk4 : k.1 < 4 := by have := k.2; change k.1 < M.vertexDeg (M.vertOf d₀) at this; rw [hd0_deg] at this; exact this
      let k4 : Fin 4 := ⟨k.1, hk4⟩
      have hweq : w = u k4 := hdw.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hk.symm)
      have h4cases : k4 = 0 ∨ k4 = 1 ∨ k4 = 2 ∨ k4 = 3 := by
        have hlt := k4.2; rcases (show k4.1 = 0 ∨ k4.1 = 1 ∨ k4.1 = 2 ∨ k4.1 = 3 by omega) with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rcases h4cases with h | h | h | h <;> simp [hweq, h]
    have himg_sub : Nv.image f₀ ⊆ {f₀ (u 0), f₀ (u 1), f₀ (u 3)} := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      have hw4 := hNv_sub hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw4 ⊢
      rcases hw4 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hf02.symm
      · exact Or.inr (Or.inr rfl)
    have hused_le : (Nv.biUnion f₀).card ≤ 6 := by
      have hbi : Nv.biUnion f₀ = (Nv.image f₀).biUnion id := by
        ext c; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
        exact ⟨fun ⟨w, hw, hc⟩ => ⟨f₀ w, ⟨w, hw, rfl⟩, hc⟩, fun ⟨s, ⟨w, hw, hws⟩, hc⟩ => ⟨w, hw, hws ▸ hc⟩⟩
      rw [hbi]
      calc ((Nv.image f₀).biUnion id).card
          ≤ ∑ s ∈ Nv.image f₀, s.card := Finset.card_biUnion_le
        _ = ∑ _s ∈ Nv.image f₀, 2 := Finset.sum_congr rfl fun s hs => by
            rcases Finset.mem_image.mp hs with ⟨w, _, rfl⟩; exact hf₀2 w
        _ = 2 * (Nv.image f₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * ({f₀ (u 0), f₀ (u 1), f₀ (u 3)} : Finset (Finset (Fin 9))).card :=
            Nat.mul_le_mul_left 2 (Finset.card_le_card himg_sub)
        _ ≤ 6 := by
            have h3 : ({f₀ (u 0), f₀ (u 1), f₀ (u 3)} : Finset (Finset (Fin 9))).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
            omega
    have havail : 2 ≤ (Finset.univ \ Nv.biUnion f₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨fv, hfv_sub, hfv_card⟩ := Finset.exists_subset_card_eq havail
    apply hno
    refine ⟨fun x => if x = v then fv else f₀ x, fun x => by dsimp only; split_ifs <;> [exact hfv_card; exact hf₀2 x],
      fun x y hxy => ?_⟩
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (M.toSimpleGraph.ne_of_adj hxy).symm
      simp only [↓reduceIte, hyv]
      exact Finset.disjoint_left.mpr fun c hcf hcy =>
        (Finset.mem_sdiff.mp (hfv_sub hcf)).2 (Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩, hcy⟩)
    · by_cases hyv : y = v
      · subst hyv
        simp only [hxv, ↓reduceIte]
        exact Finset.disjoint_right.mpr fun c hcf hcx =>
          (Finset.mem_sdiff.mp (hfv_sub hcf)).2 (Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy.symm⟩, hcx⟩)
      · simp only [hxv, hyv, ↓reduceIte]
        exact hf₀prop x y (Finset.notMem_singleton.mpr hxv) (Finset.notMem_singleton.mpr hyv) hxy
  exact ⟨hconn, hface3, hφ3, hdeg5, hchordless⟩

/-- **Mirror Reflection of a Combinatorial Map (`revMap M`):**
Replaces `M.σ` by `M.σ⁻¹` while keeping `M.α`, preserving planarity, simplicity, `numVertices`,
`numEdges`, `numFaces`, `numComps`, `vertexDeg`, and `toSimpleGraph` (hence 2-fold 9-colorability),
while reversing the cyclic rotation around every vertex! -/
private def revMap {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) : CombMap D where
  α := M.α
  σ := M.σ⁻¹
  α_invol := M.α_invol
  α_ne := M.α_ne

private lemma perm_apply_inv {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

private lemma vertOf_alpha_sigma_pow {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) (k : ℕ) :
    M.vertOf (M.α (M.σ ((M.σ ^ k) d₀))) = M.vertOf (M.α ((M.σ ^ (k + 1)) d₀)) :=
  congrArg (fun z => M.vertOf (M.α z)) (by rw [← Equiv.Perm.mul_apply, ← pow_succ'])

private lemma revMap_props {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    let Mr := revMap M
    Mr.numVertices = M.numVertices ∧
    Mr.numEdges = M.numEdges ∧
    Mr.numFaces = M.numFaces ∧
    Mr.numComps = M.numComps ∧
    (Mr.IsPlanarMap ↔ M.IsPlanarMap) ∧
    (Mr.IsSimpleMap ↔ M.IsSimpleMap) ∧
    (∀ x y : D, Mr.vertOf x = Mr.vertOf y ↔ M.vertOf x = M.vertOf y) ∧
    (∀ d : D, Mr.vertexDeg (Mr.vertOf d) = M.vertexDeg (M.vertOf d)) ∧
    (HasTwoFoldNineColoring Mr.toSimpleGraph ↔ HasTwoFoldNineColoring M.toSimpleGraph) := by
  intro Mr
  have hsc : ∀ x y : D, Mr.σ.SameCycle x y ↔ M.σ.SameCycle x y := fun x y => by
    change M.σ⁻¹.SameCycle x y ↔ M.σ.SameCycle x y
    constructor <;> rintro ⟨n, hn⟩
    · refine ⟨-n, ?_⟩; rwa [zpow_neg, ← inv_zpow]
    · refine ⟨-n, ?_⟩; rwa [zpow_neg, ← inv_zpow, inv_inv]
  have hvert : ∀ x y : D, Mr.vertOf x = Mr.vertOf y ↔ M.vertOf x = M.vertOf y := fun x y => by
    simp only [CombMap.vertOf, orbitOf_eq_iff]; exact hsc x y
  have hV : Mr.numVertices = M.numVertices := numOrbits_inv M.σ
  have hE : Mr.numEdges = M.numEdges := rfl
  have hφ_conj : Mr.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
    ext x
    have hαinv : M.α⁻¹ = M.α := (eq_inv_of_mul_eq_one_right (by ext z; simp [M.α_invol])).symm
    have hφinv : M.φ⁻¹ = M.α * M.σ := (eq_inv_of_mul_eq_one_right (by ext z; change M.σ⁻¹ (M.α (M.α (M.σ z))) = z; simp [M.α_invol])).symm
    rw [hαinv, hφinv]; change M.σ (M.α x) = M.α (M.α (M.σ (M.α x))); simp [M.α_invol]
  have hF : Mr.numFaces = M.numFaces := by
    unfold CombMap.numFaces; rw [hφ_conj, numOrbits_conj, numOrbits_inv]
  have hcomp_iff : ∀ x y : D, Mr.compRel x y ↔ M.compRel x y := fun x y => by
    constructor
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · have hstep : M.compRel (M.σ⁻¹ u) u := by
            have h := M.compRel_σ (M.σ⁻¹ u); rwa [perm_apply_inv] at h
          exact Relation.EqvGen.symm _ _ hstep
        · exact M.compRel_α u
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · have hstep : Mr.compRel (M.σ u) u := by
            have h := Mr.compRel_σ (M.σ u)
            change Mr.compRel (M.σ u) (M.σ⁻¹ (M.σ u)) at h
            rwa [perm_inv_apply] at h
          exact Relation.EqvGen.symm _ _ hstep
        · exact Mr.compRel_α u
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hC : Mr.numComps = M.numComps := Fintype.card_congr
    { toFun := Quotient.lift (fun x => M.compOf x) fun x y h => M.compOf_eq_iff.mpr ((hcomp_iff x y).mp h)
      invFun := Quotient.lift (fun x => Mr.compOf x) fun x y h => Mr.compOf_eq_iff.mpr ((hcomp_iff x y).mpr h)
      left_inv := fun c => by obtain ⟨x, rfl⟩ := Mr.compOf_surjective c; rfl
      right_inv := fun c => by obtain ⟨x, rfl⟩ := M.compOf_surjective c; rfl }
  have hP_iff : Mr.IsPlanarMap ↔ M.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar; rw [hV, hE, hF, hC]
  have hS_iff : Mr.IsSimpleMap ↔ M.IsSimpleMap := by
    constructor
    · rintro ⟨hnl, hnp⟩
      exact ⟨fun d h => hnl d ((hvert d (M.α d)).mpr h),
        fun d₁ d₂ h1 h2 => hnp d₁ d₂ ((hvert d₁ d₂).mpr h1) ((hvert (M.α d₁) (M.α d₂)).mpr h2)⟩
    · rintro ⟨hnl, hnp⟩
      exact ⟨fun d h => hnl d ((hvert d (M.α d)).mp h),
        fun d₁ d₂ h1 h2 => hnp d₁ d₂ ((hvert d₁ d₂).mp h1) ((hvert (M.α d₁) (M.α d₂)).mp h2)⟩
  have hdeg : ∀ d : D, Mr.vertexDeg (Mr.vertOf d) = M.vertexDeg (M.vertOf d) := fun d => by
    unfold CombMap.vertexDeg orbitSize
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hvert x d
  let ι : M.Vertex ≃ Mr.Vertex :=
    { toFun := Quotient.lift (fun x => Mr.vertOf x) fun x y h => (hvert x y).mpr (orbitOf_eq_iff.mpr h)
      invFun := Quotient.lift (fun x => M.vertOf x) fun x y h => (hvert x y).mp (orbitOf_eq_iff.mpr h)
      left_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ v; rfl
      right_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective Mr.σ v; rfl }
  have hadj_iff : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ Mr.toSimpleGraph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, d, h1, h2⟩
      exact ⟨fun h => hne (ι.injective h), d, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · rintro ⟨hne, d, h1, h2⟩
      exact ⟨fun h => hne (congrArg ι h), d, ι.injective h1, ι.injective h2⟩
  have hcol_iff : HasTwoFoldNineColoring Mr.toSimpleGraph ↔ HasTwoFoldNineColoring M.toSimpleGraph :=
    ⟨hasTwoFoldNineColoring_of_hom ⟨ι, fun {u v} h => (hadj_iff u v).mp h⟩,
     hasTwoFoldNineColoring_of_hom ⟨ι.symm, fun {u v} h => (hadj_iff (ι.symm u) (ι.symm v)).mpr (by simpa using h)⟩⟩
  exact ⟨hV, hE, hF, hC, hP_iff, hS_iff, hvert, hdeg, hcol_iff⟩

/-- Helper: in `revMap M`, rotating `k` steps equals rotating `(d - k) % d` steps in `M`. -/
private lemma revMap_pow_eq {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) (d₀ : D) (k : ℕ) :
    let d := M.vertexDeg (M.vertOf d₀)
    k ≤ d → ((revMap M).σ ^ k) d₀ = (M.σ ^ (d - k)) d₀ := by
  intro d hk
  have horb := orbit_pow_bijection_local M.σ d₀
  have hfix : (M.σ ^ d) d₀ = d₀ := horb.2.1
  apply (M.σ ^ k).injective
  have hL_all : ∀ j : ℕ, (M.σ ^ j) ((M.σ⁻¹ ^ j) d₀) = d₀ := fun j => by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, perm_apply_inv, ih]
  have hL : (M.σ ^ k) (((revMap M).σ ^ k) d₀) = d₀ := hL_all k
  have hR : (M.σ ^ k) ((M.σ ^ (d - k)) d₀) = d₀ := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hfix]
  exact hL.trans hR.symm

private lemma orbit_pow_mem_vertOf {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (k : Fin m) :
    M.vertOf ((M.σ ^ k.1) d₀) = M.vertOf d₀ :=
  ((orbit_pow_bijection_local M.σ d₀).2.2 _).mpr
    ⟨⟨k.1, by change k.1 < M.vertexDeg (M.vertOf d₀); rw [hm]; exact k.2⟩, rfl⟩

private lemma orbit_pow_inj_of_deg {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) :
    Function.Injective (fun k : Fin m => (M.σ ^ k.1) d₀) := fun i j h => by
  have h2 := (orbit_pow_bijection_local M.σ d₀).1
    (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); rw [hm]; exact i.2⟩)
    (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); rw [hm]; exact j.2⟩) h
  exact Fin.ext (by simpa using congrArg Fin.val h2)

private lemma sigma_pow_deg_sub_one {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d) = m) (hm1 : 1 ≤ m) :
    (M.σ ^ (m - 1)) d = M.σ⁻¹ d := by
  have hfix : (M.σ ^ m) d = d := by
    have := (orbit_pow_bijection_local M.σ d).2.1
    change (M.σ ^ M.vertexDeg (M.vertOf d)) d = d at this
    rwa [hm] at this
  exact M.σ.injective (by
    rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm1, hfix])

private lemma nonAdj_of_chordless {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (a b : ℕ)
    (ha : a < m) (hb : b < m) (hab : a ≠ b)
    (h1 : (a + 1) % m ≠ b) (h2 : (b + 1) % m ≠ a) :
    ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ a) d₀))) (M.vertOf (M.α ((M.σ ^ b) d₀))) :=
  hchordless d₀ ⟨a, hm.symm ▸ ha⟩ ⟨b, hm.symm ▸ hb⟩
    (fun h => hab (congrArg Fin.val h)) (by dsimp only; rwa [hm]) (by dsimp only; rwa [hm])

/-- Helper: partition of `Relation.EqvGen` along at most three pairwise disjoint vertex groups. -/
private lemma eqvGen_three_disjoint_groups {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (es : List D) (G₁ G₂ G₃ : Finset M.Vertex)
    (hd12 : Disjoint G₁ G₂) (hd13 : Disjoint G₁ G₃) (hd23 : Disjoint G₂ G₃)
    (hmem : ∀ d ∈ es,
      (M.vertOf d ∈ G₁ ∧ M.vertOf (M.α d) ∈ G₁) ∨
      (M.vertOf d ∈ G₂ ∧ M.vertOf (M.α d) ∈ G₂) ∨
      (M.vertOf d ∈ G₃ ∧ M.vertOf (M.α d) ∈ G₃))
    {x y : M.Vertex}
    (heq : Relation.EqvGen (fun a b => ∃ d ∈ es, a = M.vertOf d ∧ b = M.vertOf (M.α d)) x y) :
    x = y ∨ (x ∈ G₁ ∧ y ∈ G₁) ∨ (x ∈ G₂ ∧ y ∈ G₂) ∨ (x ∈ G₃ ∧ y ∈ G₃) := by
  induction heq with
  | rel a b hab =>
    rcases hab with ⟨d, hd, rfl, rfl⟩
    exact Or.inr (hmem d hd)
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with h1 | ⟨ha1, hb1⟩ | ⟨ha2, hb2⟩ | ⟨ha3, hb3⟩
    · exact h1 ▸ ih2
    · rcases ih2 with h2 | ⟨_, hc1⟩ | ⟨hb2, _⟩ | ⟨hb3, _⟩
      · exact Or.inr (Or.inl ⟨ha1, h2 ▸ hb1⟩)
      · exact Or.inr (Or.inl ⟨ha1, hc1⟩)
      · exact False.elim (Finset.disjoint_left.mp hd12 hb1 hb2)
      · exact False.elim (Finset.disjoint_left.mp hd13 hb1 hb3)
    · rcases ih2 with h2 | ⟨hb1, _⟩ | ⟨_, hc2⟩ | ⟨hb3, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ha2, h2 ▸ hb2⟩))
      · exact False.elim (Finset.disjoint_left.mp hd12 hb1 hb2)
      · exact Or.inr (Or.inr (Or.inl ⟨ha2, hc2⟩))
      · exact False.elim (Finset.disjoint_left.mp hd23 hb2 hb3)
    · rcases ih2 with h2 | ⟨hb1, _⟩ | ⟨hb2, _⟩ | ⟨_, hc3⟩
      · exact Or.inr (Or.inr (Or.inr ⟨ha3, h2 ▸ hb3⟩))
      · exact False.elim (Finset.disjoint_left.mp hd13 hb1 hb3)
      · exact False.elim (Finset.disjoint_left.mp hd23 hb2 hb3)
      · exact Or.inr (Or.inr (Or.inr ⟨ha3, hc3⟩))

/-- **Triangulation Golden Ring Identities:**
In any simple triangulation (`M.φ³ = 1`), for EVERY dart `d : D`:
1. `M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d))` (clockwise successor around `v` is
   `σ⁻¹ (α d)` around `u = vertOf (α d)`),
2. `M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d))` (predecessor around `v` is
   `σ (α d)` around `u`),
3. `M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d)))` (consecutive neighbors in any
   vertex's cyclic ring are adjacent!). -/
private lemma tri_ring_step {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d) (d : D) :
    M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d)) ∧
    M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) ∧
    M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d))) := by
  have hφ2 : ∀ x : D, M.φ (M.φ x) = M.α (M.σ x) := fun x => by
    have h1 := hφ3 x
    have h2 : M.σ (M.φ (M.φ (M.φ x))) = M.σ x := congrArg M.σ h1
    rw [CombMap.φ_apply, perm_apply_inv] at h2
    exact M.α.injective (by rw [h2, M.α_invol])
  have h1 : M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d)) := by
    have hφd : M.φ d = M.σ⁻¹ (M.α d) := CombMap.φ_apply M d
    rw [← hφd]
    have hnext : M.vertOf (M.φ (M.φ d)) = M.vertOf (M.α (M.φ d)) := by
      rw [CombMap.φ_apply]
      exact (M.vertOf_σ (M.σ⁻¹ (M.α (M.φ d)))).symm.trans (by rw [perm_apply_inv])
    rw [← hnext, hφ2 d]
  have h2 : M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) := by
    have hαφ : M.α (M.φ (M.σ⁻¹ d)) = M.σ (M.α d) := by
      have h := hφ2 (M.σ⁻¹ d)
      rw [perm_apply_inv] at h
      have h' : M.σ (M.φ (M.φ (M.σ⁻¹ d))) = M.σ (M.α d) := congrArg M.σ h
      rw [CombMap.φ_apply, perm_apply_inv] at h'
      exact h'
    rw [← hαφ, M.α_invol, CombMap.φ_apply]
    exact (M.vertOf_σ (M.σ⁻¹ (M.α (M.σ⁻¹ d)))).symm.trans (by rw [perm_apply_inv])
  have hadj : M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d))) := by
    rw [M.toSimpleGraph_adj_iff_of_simple hS]
    refine ⟨M.σ⁻¹ (M.α d), ?_, h1⟩
    exact (M.vertOf_σ (M.σ⁻¹ (M.α d))).symm.trans (by rw [perm_apply_inv])
  exact ⟨h1, h2, hadj⟩

/-- Helper: in a simple triangulation with chordless rings and `δ ≥ 5`, every internal neighbor
`x = M.vertOf (M.α ((M.σ ^ k) (M.α d)))` (`2 ≤ k ≤ deg U - 2`) of a leaf `U = M.vertOf (M.α d)`
lies strictly outside `{v} ∪ N(v)` (neither `v` nor adjacent to `v`)! -/
private lemma internal_leaf_not_on_ring {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (d : D) {v : M.Vertex} (hdv : M.vertOf d = v) (k : ℕ) (hk1 : 2 ≤ k)
    (hk2 : k + 2 ≤ M.vertexDeg (M.vertOf (M.α d))) :
    let x := M.vertOf (M.α ((M.σ ^ k) (M.α d)))
    x ≠ v ∧ ¬ M.toSimpleGraph.Adj v x := by
  subst hdv
  intro x
  let dU := M.vertexDeg (M.vertOf (M.α d))
  have hk2' : k + 2 ≤ dU := hk2
  have horbU := orbit_pow_bijection_local M.σ (M.α d)
  have hU_vert : ∀ i : Fin dU, M.vertOf ((M.σ ^ i.1) (M.α d)) = M.vertOf (M.α d) := fun i =>
    (horbU.2.2 _).mpr ⟨i, rfl⟩
  have hU_inj : Function.Injective (fun i : Fin dU => M.vertOf (M.α ((M.σ ^ i.1) (M.α d)))) := fun i j h =>
    horbU.1 (hS.2 _ _ ((hU_vert i).trans (hU_vert j).symm) h)
  have hne_v : x ≠ M.vertOf d := by
    intro h
    have h0 : M.vertOf (M.α ((M.σ ^ (0 : ℕ)) (M.α d))) = M.vertOf d := by simp [M.α_invol]
    have hEq := hU_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨0, by omega⟩) (h.trans h0.symm)
    have := congrArg Fin.val hEq; simp at this; omega
  refine ⟨hne_v, fun hadj => ?_⟩
  have horbV := orbit_pow_bijection_local M.σ d
  let dV := M.vertexDeg (M.vertOf d)
  have hdV5 : 5 ≤ dV := hdeg5 (M.vertOf d)
  obtain ⟨e, hev, hex⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
  obtain ⟨j, hj⟩ := (horbV.2.2 e).mp hev
  have hx_eq_j : x = M.vertOf (M.α ((M.σ ^ j.1) d)) := hex.symm.trans (congrArg (fun z => M.vertOf (M.α z)) hj.symm)
  have hUx : M.toSimpleGraph.Adj (M.vertOf (M.α d)) x :=
    (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k) (M.α d), hU_vert ⟨k, by omega⟩, rfl⟩
  have hU_eq_0 : M.vertOf (M.α d) = M.vertOf (M.α ((M.σ ^ (0 : ℕ)) d)) := by simp
  have hj_ne0 : j ≠ ⟨0, by change 0 < dV; omega⟩ := fun h => by
    have : x = M.vertOf (M.α d) := hx_eq_j.trans (by rw [h]; exact hU_eq_0.symm)
    exact M.toSimpleGraph.ne_of_adj hUx this.symm
  have hj_cons : j.1 = 1 ∨ j.1 = dV - 1 := by
    by_contra hnot
    have h1 : (0 + 1) % dV ≠ j.1 := by rw [Nat.mod_eq_of_lt (by omega)]; intro h; exact hnot (Or.inl h.symm)
    have h2 : (j.1 + 1) % dV ≠ 0 := by
      have hjlt : j.1 < dV := j.2
      by_cases hlast : j.1 + 1 = dV
      · exact False.elim (hnot (Or.inr (by omega)))
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    exact hchordless d ⟨0, by change 0 < dV; omega⟩ j (Ne.symm hj_ne0) h1 h2 (hU_eq_0 ▸ hx_eq_j ▸ hUx)
  have htri := tri_ring_step M hS hφ3 d
  rcases hj_cons with hj1 | hjlast
  · have hR_eq : M.vertOf (M.α ((M.σ ^ (dU - 1)) (M.α d))) = M.vertOf (M.α (M.σ d)) := by
      rw [sigma_pow_deg_sub_one M (M.α d) rfl (by omega)]; exact htri.1
    have hEq := hU_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨dU - 1, by omega⟩)
      (hx_eq_j.trans ((by rw [hj1]; simp : M.vertOf (M.α ((M.σ ^ j.1) d)) = M.vertOf (M.α (M.σ d))).trans hR_eq.symm))
    have := congrArg Fin.val hEq; dsimp only at this; omega
  · have hL_eq : M.vertOf (M.α ((M.σ ^ (1 : ℕ)) (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) := by
      simpa using htri.2.1
    have hpowV : (M.σ ^ (dV - 1)) d = M.σ⁻¹ d := sigma_pow_deg_sub_one M d rfl (by omega)
    have hEq := hU_inj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨1, by omega⟩)
      (hx_eq_j.trans ((by rw [hjlast, hpowV] : M.vertOf (M.α ((M.σ ^ j.1) d)) = M.vertOf (M.α (M.σ⁻¹ d))).trans hL_eq.symm))
    have := congrArg Fin.val hEq; dsimp only at this; omega

/-- **Adjacent-Leaf Collision Lemma (§6.1):**
When a degree-6 leaf `U` (dart `d_U`) and a degree-5 leaf `W` (dart `d_W = M.σ (M.σ d_U)`) share
an intervening rim vertex `h = M.vertOf (M.α (M.σ d_U))` with `M.vertexDeg h ≥ 5`, the first
internal neighbor `y = M.vertOf (M.α ((M.σ ^ 2) (M.α d_W)))` of `W` measured from `h` is distinct
from both `x₁ = M.vertOf (M.α ((M.σ ^ 2) (M.α d_U)))` and `x₃ = M.vertOf (M.α ((M.σ ^ 4) (M.α d_U)))`! -/
private lemma adj_leaf_y_ne_x1_x3 {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (dU : D) (hU6 : M.vertexDeg (M.vertOf (M.α dU)) = 6) (_hW5 : M.vertexDeg (M.vertOf (M.α (M.σ (M.σ dU)))) = 5) :
    let dW := M.σ (M.σ dU)
    let x₁ := M.vertOf (M.α ((M.σ ^ 2) (M.α dU)))
    let x₃ := M.vertOf (M.α ((M.σ ^ 4) (M.α dU)))
    let y := M.vertOf (M.α ((M.σ ^ 2) (M.α dW)))
    y ≠ x₁ ∧ y ≠ x₃ := by
  intro dW x₁ x₃ y
  let dh := M.σ dU
  let h := M.vertOf (M.α dh)
  have h1W : M.vertOf (M.α (M.σ (M.α dW))) = h := by
    have htri := (tri_ring_step M hS hφ3 dW).2.1
    have hs : M.σ⁻¹ dW = dh := perm_inv_apply M.σ dh
    rwa [hs] at htri
  have hhy : M.toSimpleGraph.Adj h y := by
    have hadj := (tri_ring_step M hS hφ3 (M.σ (M.α dW))).2.2
    rw [h1W] at hadj
    simpa [y, pow_succ', Equiv.Perm.mul_apply] using hadj
  have h5U : M.vertOf (M.α ((M.σ ^ 5) (M.α dU))) = h := by
    rw [sigma_pow_deg_sub_one M (M.α dU) hU6 (by omega)]
    exact (tri_ring_step M hS hφ3 dU).1
  have hne1 : y ≠ x₁ := by
    intro hEq
    have hna := nonAdj_of_chordless M hchordless (M.α dU) hU6 5 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h5U] at hna
    exact hna (show M.toSimpleGraph.Adj h x₁ from hEq ▸ hhy)
  have hne3 : y ≠ x₃ := by
    intro hEq
    have hinv_v : ∀ z : D, M.vertOf (M.σ⁻¹ z) = M.vertOf z := fun z =>
      (M.vertOf_σ (M.σ⁻¹ z)).symm.trans (by rw [perm_apply_inv])
    have hd_U_h : M.σ (M.α dh) = M.α (M.σ⁻¹ (M.α dU)) := by
      have h1 : M.vertOf (M.σ (M.α dh)) = h := M.vertOf_σ (M.α dh)
      have h2 : M.vertOf (M.α (M.σ⁻¹ (M.α dU))) = h := (tri_ring_step M hS hφ3 dU).1
      have h3 : M.vertOf (M.α (M.σ (M.α dh))) = M.vertOf (M.α dU) := by
        have ht := (tri_ring_step M hS hφ3 dh).2.1
        have hs : M.σ⁻¹ dh = dU := perm_inv_apply M.σ dU
        rwa [hs] at ht
      have h4 : M.vertOf (M.α (M.α (M.σ⁻¹ (M.α dU)))) = M.vertOf (M.α dU) := by
        rw [M.α_invol]; exact hinv_v (M.α dU)
      exact hS.2 _ _ (h1.trans h2.symm) (h3.trans h4.symm)
    have hσ2_x3 : M.vertOf (M.α ((M.σ ^ 2) (M.α dh))) = x₃ := by
      have hpow2 : (M.σ ^ 2) (M.α dh) = M.σ (M.α (M.σ⁻¹ (M.α dU))) := by
        rw [pow_two, Equiv.Perm.mul_apply, hd_U_h]
      rw [hpow2, (tri_ring_step M hS hφ3 (M.σ⁻¹ (M.α dU))).2.1]
      have h4 : (M.σ ^ 4) (M.α dU) = M.σ⁻¹ (M.σ⁻¹ (M.α dU)) := by
        have h5 := sigma_pow_deg_sub_one M (M.α dU) hU6 (by omega)
        exact M.σ.injective (by
          rw [perm_apply_inv, ← h5, ← Equiv.Perm.mul_apply, ← pow_succ'])
      rw [← h4]
    have hd_W_h : M.σ⁻¹ (M.α dh) = M.α (M.σ (M.α dW)) := by
      have h1 : M.vertOf (M.σ⁻¹ (M.α dh)) = h := hinv_v (M.α dh)
      have h2 : M.vertOf (M.α (M.σ (M.α dW))) = h := h1W
      have h3 : M.vertOf (M.α (M.σ⁻¹ (M.α dh))) = M.vertOf (M.α dW) := (tri_ring_step M hS hφ3 dh).1
      have h4 : M.vertOf (M.α (M.α (M.σ (M.α dW)))) = M.vertOf (M.α dW) := by
        rw [M.α_invol]; exact M.vertOf_σ (M.α dW)
      exact hS.2 _ _ (h1.trans h2.symm) (h3.trans h4.symm)
    have hσm2_y : M.vertOf (M.α (M.σ⁻¹ (M.σ⁻¹ (M.α dh)))) = y := by
      rw [hd_W_h, (tri_ring_step M hS hφ3 (M.σ (M.α dW))).1]
      simp [y, pow_two, Equiv.Perm.mul_apply]
    have hsame_dart : (M.σ ^ 2) (M.α dh) = M.σ⁻¹ (M.σ⁻¹ (M.α dh)) := by
      have hv1 : M.vertOf ((M.σ ^ 2) (M.α dh)) = h := by
        rw [pow_two, Equiv.Perm.mul_apply, M.vertOf_σ, M.vertOf_σ]
      have hv2 : M.vertOf (M.σ⁻¹ (M.σ⁻¹ (M.α dh))) = h := (hinv_v _).trans (hinv_v _)
      exact hS.2 _ _ (hv1.trans hv2.symm) (hσ2_x3.trans (hEq.symm.trans hσm2_y.symm))
    have h4fix : (M.σ ^ 4) (M.α dh) = M.α dh := by
      have hstep := congrArg (fun z => (M.σ ^ (2 : ℕ)) z) hsame_dart
      rw [← Equiv.Perm.mul_apply, ← pow_add] at hstep
      rw [hstep, pow_two, Equiv.Perm.mul_apply, perm_apply_inv, perm_apply_inv]
    have horbh := orbit_pow_bijection_local M.σ (M.α dh)
    have hdh5 : 5 ≤ M.vertexDeg h := hdeg5 h
    have h04 := horbh.1 (a₁ := ⟨4, by change 4 < M.vertexDeg h; omega⟩) (a₂ := ⟨0, by change 0 < M.vertexDeg h; omega⟩)
      (by simpa using h4fix)
    have := congrArg Fin.val h04; simp at this
  exact ⟨hne1, hne3⟩

/-- **Row-4 4-Cycle Separation Helper (§6.1):**
At a degree-7 center `v` with ring `a, U₁, b, U₂, c, U₃, d` (`deg U₁ = 6`, `deg U₃ = 5`),
with `x₁, x₂, x₃` the 3 internal neighbors of `U₁` (`a → x₁ → x₂ → x₃ → b`) and `y` the first
internal neighbor of `U₃` from `c`:
1. If `y = x₁`: `d ≠ x₃ ∧ ¬ M.toSimpleGraph.Adj d x₃`.
2. If `y = x₃`: `x₂ ≠ c ∧ ¬ M.toSimpleGraph.Adj x₂ c`. -/
private lemma row4_four_cycle_sep {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j →
      (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 6)
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5) :
    let r (k : Fin 7) : D := (M.σ ^ k.1) d₀
    let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let f₃ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 5))
    let c := M.vertOf (M.α (r 4))
    let d := M.vertOf (M.α (r 6))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₂ := M.vertOf (M.α (e₁ 3))
    let x₃ := M.vertOf (M.α (e₁ 4))
    let y := M.vertOf (M.α (f₃ 2))
    (y = x₁ → d ≠ x₃ ∧ ¬ M.toSimpleGraph.Adj d x₃) ∧
    (y = x₃ → x₂ ≠ c ∧ ¬ M.toSimpleGraph.Adj x₂ c) := by
  intro r e₁ f₃ c d x₁ x₂ x₃ y
  let v := M.vertOf d₀
  let u (k : Fin 7) : M.Vertex := M.vertOf (M.α (r k))
  have horbV := orbit_pow_bijection_local M.σ d₀
  have horb1 := orbit_pow_bijection_local M.σ (M.α (r 1))
  have horb3 := orbit_pow_bijection_local M.σ (M.α (r 5))
  have hr_vert : ∀ k : Fin 7, M.vertOf (r k) = v := fun k =>
    (horbV.2.2 (r k)).mpr ⟨⟨k.1, by change k.1 < M.vertexDeg (M.vertOf d₀); rw [hv7]; exact k.2⟩, rfl⟩
  have hu_inj : Function.Injective u := fun i j h => by
    have h1 := hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h
    have h2 := horbV.1 (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); rw [hv7]; exact i.2⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); rw [hv7]; exact j.2⟩) h1
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hu_ne_v : ∀ k : Fin 7, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hU1 : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6
  have hU3 : M.vertexDeg (M.vertOf (M.α (r 5))) = 5 := hU3_5
  have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k =>
    orbit_pow_mem_vertOf M (M.α (r 1)) hU1 k
  have he1_u_inj : Function.Injective (fun k : Fin 6 => M.vertOf (M.α (e₁ k))) := fun i j h =>
    orbit_pow_inj_of_deg M (M.α (r 1)) hU1 (hS.2 (e₁ i) (e₁ j) ((he1_vert i).trans (he1_vert j).symm) h)
  have hf3_vert : ∀ k : Fin 5, M.vertOf (f₃ k) = u 5 := fun k =>
    orbit_pow_mem_vertOf M (M.α (r 5)) hU3 k
  have hy_out : y ≠ v ∧ ¬ M.toSimpleGraph.Adj v y :=
    internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 5) (hr_vert 5) 2 (by omega) (by have := hU3; omega)
  have hx2_out : x₂ ≠ v ∧ ¬ M.toSimpleGraph.Adj v x₂ :=
    internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 3 (by omega) (by have := hU1; omega)
  have hx3_out : x₃ ≠ v ∧ ¬ M.toSimpleGraph.Adj v x₃ :=
    internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 4 (by omega) (by have := hU1; omega)
  have hout_ne_u : ∀ (z : M.Vertex), ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 7, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  -- Helper building the 4-cycle `(v, u 1, y, u 5)` when `y = M.vertOf (M.α (e₁ j))` (`j ∈ {2, 4}`):
  have hcyc_run : ∀ (j : Fin 6), (j = 2 ∨ j = 4) → y = M.vertOf (M.α (e₁ j)) →
      ∃ U : Finset M.Face,
        M.faceOf (M.α (r 6)) ∉ U ∧
        M.faceOf (M.α (r 4)) ∈ U ∧
        (j = 2 → M.faceOf (M.α (e₁ 4)) ∈ U) ∧
        (j = 4 → M.faceOf (M.α (e₁ 3)) ∉ U) ∧
        (∀ x w : D,
          (M.vertOf x ≠ v ∧ M.vertOf x ≠ u 1 ∧ M.vertOf x ≠ y ∧ M.vertOf x ≠ u 5) →
          (M.vertOf w ≠ v ∧ M.vertOf w ≠ u 1 ∧ M.vertOf w ≠ y ∧ M.vertOf w ≠ u 5) →
          M.faceOf x ∈ U → M.faceOf w ∉ U →
          M.vertOf x ≠ M.vertOf w ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf w)) := by
    intro j hj24 hyj
    let cyc : Fin 4 → D := ![r 1, e₁ j, M.α (f₃ 2), f₃ 0]
    have hcv0 : M.vertOf (cyc 0) = v := hr_vert 1
    have hcv1 : M.vertOf (cyc 1) = u 1 := he1_vert j
    have hcv2 : M.vertOf (cyc 2) = y := rfl
    have hcv3 : M.vertOf (cyc 3) = u 5 := hf3_vert 0
    have hcyc_step : ∀ k : Fin 4, M.vertOf (M.α (cyc k)) = M.vertOf (cyc ⟨(k.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) := by
      intro k; fin_cases k
      · exact (he1_vert j).symm
      · exact hyj.symm
      · change M.vertOf (M.α (M.α (f₃ 2))) = M.vertOf (f₃ 0); rw [M.α_invol, hf3_vert 2, hf3_vert 0]
      · change M.vertOf (M.α (M.α (r 5))) = M.vertOf (r 1); rw [M.α_invol, hr_vert 5, hr_vert 1]
    have hcv_eq : ∀ k : Fin 4, M.vertOf (cyc k) =
        match k with | 0 => v | 1 => u 1 | 2 => y | 3 => u 5 := fun k => by
      fin_cases k
      · exact hcv0
      · exact hcv1
      · exact hcv2
      · exact hcv3
    have hcyc_inj : Function.Injective (fun k : Fin 4 => M.vertOf (cyc k)) := by
      intro a b h
      dsimp only at h
      rw [hcv_eq a, hcv_eq b] at h
      fin_cases a <;> fin_cases b <;> dsimp only at h <;> first | rfl | (
        exfalso
        first
        | exact hu_ne_v 1 h.symm
        | exact hu_ne_v 5 h.symm
        | exact hy_out.1 h.symm
        | exact hu_ne_v 1 h
        | exact hu_ne_v 5 h
        | exact hy_out.1 h
        | exact absurd (hu_inj h) (by decide)
        | exact hout_ne_u y hy_out.2 1 h
        | exact hout_ne_u y hy_out.2 1 h.symm
        | exact hout_ne_u y hy_out.2 5 h
        | exact hout_ne_u y hy_out.2 5 h.symm)
    have hcyc_no_opp : ∀ a b : Fin 4, cyc a ≠ M.α (cyc b) := fun a b h => by
      have h1 := hcyc_inj ((congrArg M.vertOf h).trans (hcyc_step b))
      have h2 := hcyc_inj ((congrArg M.vertOf (by rw [← M.α_invol (cyc b), ← h])).symm.trans (hcyc_step a))
      fin_cases a <;> fin_cases b <;> simp at h1 h2
    obtain ⟨U, hU_cyc, hU_wall, _, hU_sep⟩ :=
      simple_dicycle_dual_dicut_separation M hconn hP (m := 4) (by omega) cyc hcyc_step hcyc_inj hcyc_no_opp
    have hnot_cyc_dart : ∀ z : D, M.vertOf z = v → (∀ k : Fin 7, z = r k → k ≠ 1 ∧ k ≠ 5) →
        (∀ m : Fin 4, z ≠ cyc m) ∧ (∀ m : Fin 4, M.α z ≠ cyc m) := fun z hzv hne15 => by
      have hne_c : ∀ m : Fin 4, z ≠ cyc m := fun m h => by
        fin_cases m
        · exact (hne15 1 h).1 rfl
        · exact hu_ne_v 1 (hcv1.symm.trans ((congrArg M.vertOf h.symm).trans hzv))
        · exact hy_out.1 (hcv2.symm.trans ((congrArg M.vertOf h.symm).trans hzv))
        · exact hu_ne_v 5 (hcv3.symm.trans ((congrArg M.vertOf h.symm).trans hzv))
      have hne_αc : ∀ m : Fin 4, M.α z ≠ cyc m := fun m h => by
        have hstep := hcyc_step m
        have hzv_eq : M.vertOf (cyc ⟨(m.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) = v :=
          hstep.symm.trans ((congrArg M.vertOf (by rw [← M.α_invol z, h])).symm.trans hzv)
        fin_cases m
        · exact hu_ne_v 1 (hcv1.symm.trans hzv_eq)
        · exact hy_out.1 (hcv2.symm.trans hzv_eq)
        · exact hu_ne_v 5 (hcv3.symm.trans hzv_eq)
        · have hz5 : z = r 5 := M.α.injective (h.trans (by simp [cyc, f₃]))
          exact (hne15 5 hz5).2 rfl
      exact ⟨hne_c, hne_αc⟩
    have hr_inj : Function.Injective r := fun a b h => hu_inj (congrArg (fun z => M.vertOf (M.α z)) h)
    have hr2_eq : M.σ (r 1) = r 2 := by change M.σ ((M.σ ^ 1) d₀) = (M.σ ^ (1 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr3_eq : M.σ (r 2) = r 3 := by change M.σ ((M.σ ^ 2) d₀) = (M.σ ^ (2 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr4_eq : M.σ (r 3) = r 4 := by change M.σ ((M.σ ^ 3) d₀) = (M.σ ^ (3 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr6_eq : M.σ (r 5) = r 6 := by change M.σ ((M.σ ^ 5) d₀) = (M.σ ^ (5 + 1)) d₀; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hr6_out : M.faceOf (M.α (r 6)) ∉ U := by
      rw [← hr6_eq, M.faceOf_α_σ (r 5)]
      have h3 := (hU_cyc 3).2
      simpa [cyc, f₃, M.α_invol] using h3
    have hr4_in : M.faceOf (M.α (r 4)) ∈ U := by
      have h2_in : M.faceOf (M.α (r 2)) ∈ U := by
        rw [← hr2_eq, M.faceOf_α_σ (r 1)]; exact (hU_cyc 0).1
      have h2_nc := hnot_cyc_dart (r 2) (hr_vert 2) (fun k hk => by
        have := hr_inj hk; subst this; exact ⟨by decide, by decide⟩)
      have h2_r_in : M.faceOf (r 2) ∈ U := (hU_wall (r 2) h2_nc.1 h2_nc.2).mpr h2_in
      have h3_in : M.faceOf (M.α (r 3)) ∈ U := by rw [← hr3_eq, M.faceOf_α_σ (r 2)]; exact h2_r_in
      have h3_nc := hnot_cyc_dart (r 3) (hr_vert 3) (fun k hk => by
        have := hr_inj hk; subst this; exact ⟨by decide, by decide⟩)
      have h3_r_in : M.faceOf (r 3) ∈ U := (hU_wall (r 3) h3_nc.1 h3_nc.2).mpr h3_in
      rw [← hr4_eq, M.faceOf_α_σ (r 3)]; exact h3_r_in
    have he1_inj : Function.Injective e₁ := fun a b h => he1_u_inj (congrArg (fun z => M.vertOf (M.α z)) h)
    have hnot_cyc_e1 : ∀ i : Fin 6, i ≠ 0 → i ≠ j →
        (∀ m : Fin 4, e₁ i ≠ cyc m) ∧ (∀ m : Fin 4, M.α (e₁ i) ≠ cyc m) := fun i hi0 hij => by
      have hne_c : ∀ m : Fin 4, e₁ i ≠ cyc m := fun m h => by
        fin_cases m
        · exact hu_ne_v 1 ((he1_vert i).symm.trans ((congrArg M.vertOf h).trans hcv0))
        · exact hij (he1_inj h)
        · exact hout_ne_u y hy_out.2 1 (hcv2.symm.trans ((congrArg M.vertOf h.symm).trans (he1_vert i)))
        · exact absurd (hu_inj ((he1_vert i).symm.trans ((congrArg M.vertOf h).trans hcv3))) (by decide)
      have hne_αc : ∀ m : Fin 4, M.α (e₁ i) ≠ cyc m := fun m h => by
        have hzv_eq : M.vertOf (cyc ⟨(m.val + 1) % 4, Nat.mod_lt _ (by omega)⟩) = u 1 :=
          (hcyc_step m).symm.trans ((congrArg M.vertOf (by rw [← M.α_invol (e₁ i), h])).symm.trans (he1_vert i))
        fin_cases m
        · have he0 : e₁ i = e₁ 0 := M.α.injective (h.trans (by simp [cyc, e₁, M.α_invol]))
          exact hi0 (he1_inj he0)
        · exact hout_ne_u y hy_out.2 1 (hcv2.symm.trans hzv_eq)
        · exact absurd (hu_inj (hcv3.symm.trans hzv_eq)) (by decide)
        · exact hu_ne_v 1 (hcv0.symm.trans hzv_eq).symm
      exact ⟨hne_c, hne_αc⟩
    have he1_1_eq : M.σ (e₁ 0) = e₁ 1 := by change M.σ ((M.σ ^ 0) _) = (M.σ ^ (0 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he1_2_eq : M.σ (e₁ 1) = e₁ 2 := by change M.σ ((M.σ ^ 1) _) = (M.σ ^ (1 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he1_3_eq : M.σ (e₁ 2) = e₁ 3 := by change M.σ ((M.σ ^ 2) _) = (M.σ ^ (2 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he1_4_eq : M.σ (e₁ 3) = e₁ 4 := by change M.σ ((M.σ ^ 3) _) = (M.σ ^ (3 + 1)) _; rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have he4_in : j = 2 → M.faceOf (M.α (e₁ 4)) ∈ U := fun hj2 => by
      have h3_in : M.faceOf (M.α (e₁ 3)) ∈ U := by
        rw [← he1_3_eq, M.faceOf_α_σ (e₁ 2)]
        have h1 := (hU_cyc 1).1; simpa [cyc, hj2] using h1
      have h3_nc := hnot_cyc_e1 3 (by decide) (by rw [hj2]; decide)
      have h3_e_in : M.faceOf (e₁ 3) ∈ U := (hU_wall (e₁ 3) h3_nc.1 h3_nc.2).mpr h3_in
      rw [← he1_4_eq, M.faceOf_α_σ (e₁ 3)]; exact h3_e_in
    have he3_out : j = 4 → M.faceOf (M.α (e₁ 3)) ∉ U := fun hj4 => by
      have h1_out : M.faceOf (M.α (e₁ 1)) ∉ U := by
        rw [← he1_1_eq, M.faceOf_α_σ (e₁ 0)]
        have h0 := (hU_cyc 0).2; simpa [cyc, e₁] using h0
      have h1_nc := hnot_cyc_e1 1 (by decide) (by rw [hj4]; decide)
      have h1_e_out : M.faceOf (e₁ 1) ∉ U := fun h => h1_out ((hU_wall (e₁ 1) h1_nc.1 h1_nc.2).mp h)
      have h2_out : M.faceOf (M.α (e₁ 2)) ∉ U := by rw [← he1_2_eq, M.faceOf_α_σ (e₁ 1)]; exact h1_e_out
      have h2_nc := hnot_cyc_e1 2 (by decide) (by rw [hj4]; decide)
      have h2_e_out : M.faceOf (e₁ 2) ∉ U := fun h => h2_out ((hU_wall (e₁ 2) h2_nc.1 h2_nc.2).mp h)
      rw [← he1_3_eq, M.faceOf_α_σ (e₁ 2)]; exact h2_e_out
    refine ⟨U, hr6_out, hr4_in, he4_in, he3_out, fun x w hx hw hxU hwU => hU_sep x w (fun m => by
      fin_cases m <;> [exact hcv0.symm ▸ hx.1; exact hcv1.symm ▸ hx.2.1; exact hcv2.symm ▸ hx.2.2.1; exact hcv3.symm ▸ hx.2.2.2])
      (fun m => by
      fin_cases m <;> [exact hcv0.symm ▸ hw.1; exact hcv1.symm ▸ hw.2.1; exact hcv2.symm ▸ hw.2.2.1; exact hcv3.symm ▸ hw.2.2.2])
      hxU hwU⟩
  constructor
  · intro hy1
    obtain ⟨U, hd_out, _, hx3_in, _, hsep⟩ := hcyc_run 2 (Or.inl rfl) hy1
    have hd_not : M.vertOf (M.α (r 6)) ≠ v ∧ M.vertOf (M.α (r 6)) ≠ u 1 ∧ M.vertOf (M.α (r 6)) ≠ y ∧ M.vertOf (M.α (r 6)) ≠ u 5 :=
      ⟨hu_ne_v 6, fun h => absurd (hu_inj h) (by decide), (hout_ne_u y hy_out.2 6).symm, fun h => absurd (hu_inj h) (by decide)⟩
    have hx3_not : M.vertOf (M.α (e₁ 4)) ≠ v ∧ M.vertOf (M.α (e₁ 4)) ≠ u 1 ∧ M.vertOf (M.α (e₁ 4)) ≠ y ∧ M.vertOf (M.α (e₁ 4)) ≠ u 5 :=
      ⟨hx3_out.1, hout_ne_u x₃ hx3_out.2 1, fun h => absurd (he1_u_inj (h.trans hy1)) (by decide), hout_ne_u x₃ hx3_out.2 5⟩
    have hres := hsep (M.α (e₁ 4)) (M.α (r 6)) hx3_not hd_not (hx3_in rfl) hd_out
    exact ⟨hres.1.symm, fun h => hres.2 h.symm⟩
  · intro hy3
    obtain ⟨U, _, hc_in, _, hx2_out_U, hsep⟩ := hcyc_run 4 (Or.inr rfl) hy3
    have hc_not : M.vertOf (M.α (r 4)) ≠ v ∧ M.vertOf (M.α (r 4)) ≠ u 1 ∧ M.vertOf (M.α (r 4)) ≠ y ∧ M.vertOf (M.α (r 4)) ≠ u 5 :=
      ⟨hu_ne_v 4, fun h => absurd (hu_inj h) (by decide), (hout_ne_u y hy_out.2 4).symm, fun h => absurd (hu_inj h) (by decide)⟩
    have hx2_not : M.vertOf (M.α (e₁ 3)) ≠ v ∧ M.vertOf (M.α (e₁ 3)) ≠ u 1 ∧ M.vertOf (M.α (e₁ 3)) ≠ y ∧ M.vertOf (M.α (e₁ 3)) ≠ u 5 :=
      ⟨hx2_out.1, hout_ne_u x₂ hx2_out.2 1, fun h => absurd (he1_u_inj (h.trans hy3)) (by decide), hout_ne_u x₂ hx2_out.2 5⟩
    have hres := hsep (M.α (r 4)) (M.α (e₁ 3)) hc_not hx2_not hc_in (hx2_out_U rfl)
    exact ⟨hres.1.symm, fun h => hres.2 h.symm⟩

/-- Helper: in a simple map, every neighbor `w` of `v = M.vertOf d₀` equals `M.vertOf (M.α ((M.σ ^ k) d₀))`
for some `k < M.vertexDeg v`. -/
private lemma adj_iff_exists_ring_dart {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m)
    (w : M.Vertex) (hadj : M.toSimpleGraph.Adj (M.vertOf d₀) w) :
    ∃ k : Fin m, M.vertOf (M.α ((M.σ ^ k.1) d₀)) = w := by
  have horb := orbit_pow_bijection_local M.σ d₀
  obtain ⟨d, hdv, hdw⟩ := (M.toSimpleGraph_adj_iff_of_simple hS).mp hadj
  obtain ⟨k, hk⟩ := (horb.2.2 d).mp hdv
  exact ⟨⟨k.1, hm ▸ k.2⟩, (congrArg (fun z => M.vertOf (M.α z)) hk).trans hdw⟩

/-- Helper: cardinality of a subset of a 2-element or 3-element `Finset`. -/
private lemma card_le_two_of_sub {α : Type*} [DecidableEq α] {s : Finset α} {a b : α}
    (h : s ⊆ {a, b}) : s.card ≤ 2 :=
  (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma card_le_three_of_sub {α : Type*} [DecidableEq α] {s : Finset α} {a b c : α}
    (h : s ⊆ {a, b, c}) : s.card ≤ 3 :=
  (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))

/-- **Forbidden Configuration Row 1 (`a U₁ b c U₂ d`, `deg v = 6`, `deg U₁ = 5`, `deg U₂ ≤ 6`):** -/
private lemma forbid_row1 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv6 : M.vertexDeg (M.vertOf d₀) = 6)
    (hU1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 5)
    (hU2_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₀))) ≤ 6) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 6) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 6) : M.Vertex := M.vertOf (M.α (r k))
  let e₁ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 1))
  have horbV := orbit_pow_bijection_local M.σ d₀
  have horb1 := orbit_pow_bijection_local M.σ (M.α (r 1))
  have horb2 := orbit_pow_bijection_local M.σ (M.α (r 4))
  have hr_vert : ∀ k : Fin 6, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf M d₀ hv6 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg M d₀ hv6 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 6, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 6, i ≠ j → (i.1 + 1) % 6 ≠ j.1 → (j.1 + 1) % 6 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless M hchordless d₀ hv6 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have he1_vert : ∀ k : Fin 5, M.vertOf (e₁ k) = u 1 := fun k => orbit_pow_mem_vertOf M (M.α (r 1)) hU1_5 k
  have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
    have ht := (tri_ring_step M hS hφ3 (r 1)).2.1
    have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply M.σ d₀
    simpa [e₁, hs] using ht
  have he1_4 : M.vertOf (M.α (e₁ 4)) = u 2 := by
    have hpow : e₁ 4 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_5 (by omega)
    rw [hpow, (tri_ring_step M hS hφ3 (r 1)).1]
    simp [u, r, pow_two, Equiv.Perm.mul_apply]
  let L : Finset M.Vertex := {u 1, u 4}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> exact hu_ne_v _ h.symm
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => M.toSimpleGraph.ne_of_adj h rfl
    · exact hna_v 1 4 (by decide) (by decide) (by decide)
    · exact hna_v 4 1 (by decide) (by decide) (by decide)
    · exact fun h => M.toSimpleGraph.ne_of_adj h rfl
  have hdegU2_cases : M.vertexDeg (u 4) = 5 ∨ M.vertexDeg (u 4) = 6 := by
    have h6 : M.vertexDeg (u 4) ≤ 6 := hU2_6; have := hdeg5 (u 4); omega
  have hG12_disj : Disjoint ({u 1, u 0, u 2} : Finset M.Vertex) ({v, u 3, u 5} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;>
        first | exact hu_ne_v _ h | exact absurd (hu_inj h) (by decide)
  -- Common final extension given `f₀` with `f₀ (u 0) = f₀ (u 2)`, `f₀ (u 3) = f₀ (u 5)`, and `extN (u 4)` bound:
  have hfinish : ∀ f₀ : M.Vertex → Finset (Fin 9),
      (∀ x, (f₀ x).card = 2) →
      (∀ x y, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x) (f₀ y)) →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 3) = f₀ (u 5) →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 4) w)).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀2 hf₀prop hf02 hf35 hU2_ext
    apply hno
    refine extend_star_twoFoldNineColoring M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀2 hf₀prop ?_ ?_
    · refine card_le_two_of_sub (a := f₀ (u 0)) (b := f₀ (u 3)) fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
      obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS d₀ hv6 w hvw
      fin_cases k
      · exact Finset.mem_insert_self _ _
      · exact False.elim (hwDel (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact hf02 ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact False.elim (hwDel (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      · exact hf35 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro U hU
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · refine card_le_three_of_sub (a := f₀ (u 0)) (b := f₀ (M.vertOf (M.α (e₁ 2)))) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => ?_
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ (M.vertOf (M.α (e₁ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 4))) ∈ _; rw [he1_4, ← hf02]; simp
      · exact hU2_ext
  rcases hdegU2_cases with hU2_5 | hU2_eq6
  · let es : List D := [e₁ 1, e₁ 4, r 3, r 5]
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
      ⟨v, Finset.mem_insert_self v L⟩ es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h
        · exact Or.inl (by rw [h, he1_vert 1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Or.inl (by rw [h, he1_vert 4]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Or.inl (by rw [h, hr_vert 3]; exact Finset.mem_insert_self _ _)
        · exact Or.inl (by rw [h, hr_vert 5]; exact Finset.mem_insert_self _ _))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups M es {u 1, u 0, u 2} {v, u 3, u 5} ∅ hG12_disj
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h
          · exact Or.inl ⟨by rw [h, he1_vert 1]; simp, by rw [h, he1_1]; simp⟩
          · exact Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h, he1_4]; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 3]; simp, by rw [h]; change u 3 ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 5]; simp, by rw [h]; change u 5 ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | exact hx (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            | exact hy (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | exact hx (Finset.mem_insert_self _ _)
            | exact hy (Finset.mem_insert_self _ _)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 3 5 (by decide) (by decide) (by decide) hadj
            | exact hna_v 5 3 (by decide) (by decide) (by decide) hadj
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 1, by simp [es], (he1_vert 1).symm, he1_1.symm⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, he1_4.symm⟩))
    have hf35 : f₀ (u 3) = f₀ (u 5) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 3, by simp [es], (hr_vert 3).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 5, by simp [es], (hr_vert 5).symm, rfl⟩))
    let e₂ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 4))
    have he2_1 : M.vertOf (M.α (e₂ 1)) = u 3 := by
      have ht := (tri_ring_step M hS hφ3 (r 4)).2.1
      have hs : M.σ⁻¹ (r 4) = r 3 := M.σ.injective (by
        rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
      simpa [e₂, hs] using ht
    have he2_4 : M.vertOf (M.α (e₂ 4)) = u 5 := by
      have hpow : e₂ 4 = M.σ⁻¹ (M.α (r 4)) := sigma_pow_deg_sub_one M (M.α (r 4)) hU2_5 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 4)).1]
      exact vertOf_alpha_sigma_pow M d₀ 4
    exact hfinish f₀ hf₀2 hf₀prop hf02 hf35 (card_le_three_of_sub
      (a := f₀ (u 3)) (b := f₀ (M.vertOf (M.α (e₂ 2)))) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 4)) hU2_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 4]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ (M.vertOf (M.α (e₂ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 4))) ∈ _; rw [he2_4, ← hf35]; simp)
  · -- `deg (u 4) = 6`: add `[e₂ 2, e₂ 4]` as third disjoint group `G₃ = {u 4, x₁, x₃}`!
    let e₂ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 4))
    let x₁ := M.vertOf (M.α (e₂ 2))
    let x₃ := M.vertOf (M.α (e₂ 4))
    have he2_vert : ∀ k : Fin 6, M.vertOf (e₂ k) = u 4 := fun k =>
      orbit_pow_mem_vertOf M (M.α (r 4)) hU2_eq6 k
    have hx1_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 4) (hr_vert 4) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 4))) = 6 := hU2_eq6; omega)
    have hx3_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 4) (hr_vert 4) 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 4))) = 6 := hU2_eq6; omega)
    have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 6, z ≠ u k := fun z hna k h =>
      hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless M hchordless (M.α (r 4)) hU2_eq6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG13_disj : Disjoint ({u 1, u 0, u 2} : Finset M.Vertex) ({u 4, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
        rcases h1 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact absurd (hu_inj h) (by decide)
          | exact (hout_ne_u x₁ hx1_out.2 _ h.symm)
          | exact (hout_ne_u x₃ hx3_out.2 _ h.symm)
    have hG23_disj : Disjoint ({v, u 3, u 5} : Finset M.Vertex) ({u 4, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h2 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact hu_ne_v 4 h.symm
          | exact hx1_out.1 h.symm
          | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact (hout_ne_u x₁ hx1_out.2 _ h.symm)
          | exact (hout_ne_u x₃ hx3_out.2 _ h.symm)
    let es : List D := [e₁ 1, e₁ 4, r 3, r 5, e₂ 2, e₂ 4]
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
      ⟨v, Finset.mem_insert_self v L⟩ es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h
        · exact Or.inl (by rw [h, he1_vert 1]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, hr_vert 3]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 5]; simp [Del])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups M es {u 1, u 0, u 2} {v, u 3, u 5} {u 4, x₁, x₃}
          hG12_disj hG13_disj hG23_disj (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h
          · exact Or.inl ⟨by rw [h, he1_vert 1]; simp, by rw [h, he1_1]; simp⟩
          · exact Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h, he1_4]; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 3]; simp, by rw [h]; change u 3 ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, hr_vert 5]; simp, by rw [h]; change u 5 ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 3 5 (by decide) (by decide) (by decide) hadj
            | exact hna_v 5 3 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hx13_na hadj | exact hx13_na hadj.symm)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 1, by simp [es], (he1_vert 1).symm, he1_1.symm⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, he1_4.symm⟩))
    have hf35 : f₀ (u 3) = f₀ (u 5) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 3, by simp [es], (hr_vert 3).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 5, by simp [es], (hr_vert 5).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 4) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, rfl⟩))
    have he2_1 : M.vertOf (M.α (e₂ 1)) = u 3 := by
      have ht := (tri_ring_step M hS hφ3 (r 4)).2.1
      have hs : M.σ⁻¹ (r 4) = r 3 := M.σ.injective (by
        rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
      simpa [e₂, hs] using ht
    have he2_5 : M.vertOf (M.α (e₂ 5)) = u 5 := by
      have hpow : e₂ 5 = M.σ⁻¹ (M.α (r 4)) := sigma_pow_deg_sub_one M (M.α (r 4)) hU2_eq6 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 4)).1]
      exact vertOf_alpha_sigma_pow M d₀ 4
    exact hfinish f₀ hf₀2 hf₀prop hf02 hf35 (card_le_three_of_sub
      (a := f₀ (u 3)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 4)) hU2_eq6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 4]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₂ 5))) ∈ _; rw [he2_5, ← hf35]; simp)

/-- **Forbidden Configuration Row 2 (`a U₁ b U₂ c d`, `deg v = 6`, `deg U₁ ≤ 6`, `deg U₂ = 5`):** -/
private lemma forbid_row2 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv6 : M.vertexDeg (M.vertOf d₀) = 6)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) ≤ 6)
    (hU2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 6) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 6) : M.Vertex := M.vertOf (M.α (r k))
  let e₂ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 3))
  have horbV := orbit_pow_bijection_local M.σ d₀
  have horb1 := orbit_pow_bijection_local M.σ (M.α (r 1))
  have horb2 := orbit_pow_bijection_local M.σ (M.α (r 3))
  have hr_vert : ∀ k : Fin 6, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf M d₀ hv6 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg M d₀ hv6 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 6, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 6, i ≠ j → (i.1 + 1) % 6 ≠ j.1 → (j.1 + 1) % 6 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless M hchordless d₀ hv6 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have he2_1 : M.vertOf (M.α (e₂ 1)) = u 2 := by
    have ht := (tri_ring_step M hS hφ3 (r 3)).2.1
    have hs : M.σ⁻¹ (r 3) = r 2 := M.σ.injective (by
      rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [e₂, hs] using ht
  have he2_4 : M.vertOf (M.α (e₂ 4)) = u 4 := by
    have hpow : e₂ 4 = M.σ⁻¹ (M.α (r 3)) := sigma_pow_deg_sub_one M (M.α (r 3)) hU2_5 (by omega)
    rw [hpow, (tri_ring_step M hS hφ3 (r 3)).1]
    exact vertOf_alpha_sigma_pow M d₀ 3
  let L : Finset M.Vertex := {u 1, u 3}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> exact hu_ne_v _ h.symm
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => M.toSimpleGraph.ne_of_adj h rfl
    · exact hna_v 1 3 (by decide) (by decide) (by decide)
    · exact hna_v 3 1 (by decide) (by decide) (by decide)
    · exact fun h => M.toSimpleGraph.ne_of_adj h rfl
  have hfinish : ∀ f₀ : M.Vertex → Finset (Fin 9),
      (∀ x, (f₀ x).card = 2) →
      (∀ x y, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x) (f₀ y)) →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 2) = f₀ (u 4) →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w)).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀2 hf₀prop hf02 hf24 hU1_ext
    apply hno
    refine extend_star_twoFoldNineColoring M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀2 hf₀prop ?_ ?_
    · refine card_le_two_of_sub (a := f₀ (u 0)) (b := f₀ (u 5)) fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
      obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS d₀ hv6 w hvw
      fin_cases k
      · change f₀ (u 0) ∈ _; simp
      · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
      · change f₀ (u 2) ∈ _; rw [← hf02]; simp
      · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
      · change f₀ (u 4) ∈ _; rw [← hf24, ← hf02]; simp
      · change f₀ (u 5) ∈ _; simp
    · intro U hU
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · exact hU1_ext
      · refine card_le_three_of_sub (a := f₀ (u 2)) (b := f₀ (M.vertOf (M.α (e₂ 2)))) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => ?_
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 3)) hU2_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 3]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ (M.vertOf (M.α (e₂ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 4))) ∈ _; rw [he2_4, ← hf24]; simp
  rcases (show M.vertexDeg (u 1) = 5 ∨ M.vertexDeg (u 1) = 6 by have h6 : M.vertexDeg (u 1) ≤ 6 := hU1_6; have := hdeg5 (u 1); omega) with hU1_5 | hU1_eq6
  · let es : List D := [r 0, r 2, r 4]
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
      ⟨v, Finset.mem_insert_self v L⟩ es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h <;> exact Or.inl (by rw [h, hr_vert]; simp [Del]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2, u 4} ∅ ∅
          (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
        · exact Finset.notMem_empty _ h1
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    let e₁ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 1))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (tri_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply M.σ d₀
      simpa [e₁, hs] using ht
    have he1_4 : M.vertOf (M.α (e₁ 4)) = u 2 := by
      have hpow : e₁ 4 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_5 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 1)).1]; simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 (card_le_three_of_sub
      (a := f₀ (u 0)) (b := f₀ (M.vertOf (M.α (e₁ 2)))) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ (M.vertOf (M.α (e₁ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 4))) ∈ _; rw [he1_4, ← hf02]; simp)
  · let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₃ := M.vertOf (M.α (e₁ 4))
    have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k =>
      orbit_pow_mem_vertOf M (M.α (r 1)) hU1_eq6 k
    have hx1_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hx3_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 6, z ≠ u k := fun z hna k h =>
      hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless M hchordless (M.α (r 1)) hU1_eq6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG12_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
          | exact hu_ne_v 1 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    let es : List D := [r 0, r 2, r 4, e₁ 2, e₁ 4]
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
      ⟨v, Finset.mem_insert_self v L⟩ es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
        · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
      (fun x y hx hy heq hadj => by
        have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2, u 4} {u 1, x₁, x₃} ∅
          hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hy; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
            | exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hy; simp [Del, L]; done)
            | exact M.toSimpleGraph.ne_of_adj hadj rfl | exact hx13_na hadj | exact hx13_na hadj.symm
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (tri_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply M.σ d₀
      simpa [e₁, hs] using ht
    have he1_5 : M.vertOf (M.α (e₁ 5)) = u 2 := by
      have hpow : e₁ 5 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_eq6 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 1)).1]; simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 (card_le_three_of_sub
      (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_eq6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)

/-- **Forbidden Configuration Row 3 (`a U₁ b U₂ c`, `deg v = 5`, `deg U₁ ≤ 6`, `deg U₂ = 5`):** -/
private lemma forbid_row3 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) ≤ 6)
    (hU2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 5) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 5) : M.Vertex := M.vertOf (M.α (r k))
  let e₂ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 3))
  let y := M.vertOf (M.α (e₂ 2))
  have horbV := orbit_pow_bijection_local M.σ d₀
  have horb1 := orbit_pow_bijection_local M.σ (M.α (r 1))
  have horb2 := orbit_pow_bijection_local M.σ (M.α (r 3))
  have hr_vert : ∀ k : Fin 5, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf M d₀ hv5 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg M d₀ hv5 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 5, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 5, i ≠ j → (i.1 + 1) % 5 ≠ j.1 → (j.1 + 1) % 5 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless M hchordless d₀ hv5 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have he2_vert : ∀ k : Fin 5, M.vertOf (e₂ k) = u 3 := fun k => orbit_pow_mem_vertOf M (M.α (r 3)) hU2_5 k
  have he2_1 : M.vertOf (M.α (e₂ 1)) = u 2 := by
    have ht := (tri_ring_step M hS hφ3 (r 3)).2.1
    have hs : M.σ⁻¹ (r 3) = r 2 := M.σ.injective (by
      rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [e₂, hs] using ht
  have he2_4 : M.vertOf (M.α (e₂ 4)) = u 4 := by
    have hpow : e₂ 4 = M.σ⁻¹ (M.α (r 3)) := sigma_pow_deg_sub_one M (M.α (r 3)) hU2_5 (by omega)
    rw [hpow, (tri_ring_step M hS hφ3 (r 3)).1]
    exact vertOf_alpha_sigma_pow M d₀ 3
  have hy_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 3) (hr_vert 3) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 3))) = 5 := hU2_5; omega)
  have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 5, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hcy_na : ¬ M.toSimpleGraph.Adj (u 4) y := by
    have h := nonAdj_of_chordless M hchordless (M.α (r 3)) hU2_5 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ M.toSimpleGraph.Adj (M.vertOf (M.α (e₂ 4))) y at h
    rwa [he2_4] at h
  let L : Finset M.Vertex := {u 1, u 3}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 := (Finset.card_insert_le _ _).trans (by simp)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h <;> exact hu_ne_v _ h.symm
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact fun h => M.toSimpleGraph.ne_of_adj h rfl
    · exact hna_v 1 3 (by decide) (by decide) (by decide)
    · exact hna_v 3 1 (by decide) (by decide) (by decide)
    · exact fun h => M.toSimpleGraph.ne_of_adj h rfl
  have hG12_disj : Disjoint ({v, u 0, u 2} : Finset M.Vertex) ({u 3, u 4, y} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
        | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
        | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
  have hfinish : ∀ f₀ : M.Vertex → Finset (Fin 9),
      (∀ x, (f₀ x).card = 2) →
      (∀ x y, x ∉ Del → y ∉ Del → M.toSimpleGraph.Adj x y → Disjoint (f₀ x) (f₀ y)) →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 4) = f₀ y →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w)).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀2 hf₀prop hf02 hf4y hU1_ext
    apply hno
    refine extend_star_twoFoldNineColoring M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀2 hf₀prop ?_ ?_
    · refine card_le_two_of_sub (a := f₀ (u 0)) (b := f₀ (u 4)) fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
      obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS d₀ hv5 w hvw
      fin_cases k
      · change f₀ (u 0) ∈ _; simp
      · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
      · change f₀ (u 2) ∈ _; rw [← hf02]; simp
      · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
      · change f₀ (u 4) ∈ _; simp
    · intro U hU
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl
      · exact hU1_ext
      · refine card_le_three_of_sub (a := f₀ (u 2)) (b := f₀ (u 4)) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => ?_
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 3)) hU2_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 3]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
        · change f₀ y ∈ _; rw [← hf4y]; simp
        · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₂ 4))) ∈ _; rw [he2_4]; simp
  rcases (show M.vertexDeg (u 1) = 5 ∨ M.vertexDeg (u 1) = 6 by have h6 : M.vertexDeg (u 1) ≤ 6 := hU1_6; have := hdeg5 (u 1); omega) with hU1_5 | hU1_eq6
  · let es : List D := [r 0, r 2, e₂ 4, e₂ 2]
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
      ⟨v, Finset.mem_insert_self v L⟩ es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2} {u 3, u 4, y} ∅
          hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 4]; simp, by rw [h, he2_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hw; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hcy_na hadj | exact hcy_na hadj.symm
        · exact Finset.notMem_empty _ h1)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf4y : f₀ (u 4) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 3) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, he2_4.symm⟩))
      (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
    let e₁ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 1))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (tri_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply M.σ d₀
      simpa [e₁, hs] using ht
    have he1_4 : M.vertOf (M.α (e₁ 4)) = u 2 := by
      have hpow : e₁ 4 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_5 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 1)).1]; simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀2 hf₀prop hf02 hf4y (card_le_three_of_sub
      (a := f₀ (u 0)) (b := f₀ (M.vertOf (M.α (e₁ 2)))) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ (M.vertOf (M.α (e₁ 2))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 4))) ∈ _; rw [he1_4, ← hf02]; simp)
  · let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₃ := M.vertOf (M.α (e₁ 4))
    have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k =>
      orbit_pow_mem_vertOf M (M.α (r 1)) hU1_eq6 k
    have hx1_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hx3_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_eq6; omega)
    have hcoll : y ≠ x₁ ∧ y ≠ x₃ := by
      have hss : M.σ (M.σ (r 1)) = r 3 := by dsimp only [r]; simp [pow_succ', Equiv.Perm.mul_apply]
      have h := adj_leaf_y_ne_x1_x3 M hS hφ3 hdeg5 hchordless (r 1) hU1_eq6 (hss.symm ▸ hU2_5)
      simpa [hss, y, x₁, x₃, e₁, e₂] using h
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless M hchordless (M.α (r 1)) hU1_eq6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hG13_disj : Disjoint ({v, u 0, u 2} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h1 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
        rcases h1 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact hu_ne_v 1 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
    have hG23_disj : Disjoint ({u 3, u 4, y} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
      Finset.disjoint_left.mpr fun z h2 h3 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
        rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
          | exact absurd (hu_inj h) (by decide)
          | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
          | exact hout_ne_u y hy_out.2 1 h | exact hcoll.1 h | exact hcoll.2 h
    let es : List D := [r 0, r 2, e₂ 4, e₂ 2, e₁ 2, e₁ 4]
    obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
      ⟨v, Finset.mem_insert_self v L⟩ es
      (fun d hd => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with h | h | h | h | h | h
        · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
        · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
        · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L])
        · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
        · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
      (fun x w hx hw heq hadj => by
        have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2} {u 3, u 4, y} {u 1, x₁, x₃}
          hG12_disj hG13_disj hG23_disj (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h
          · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
          · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 4]; simp, by rw [h, he2_4]; simp⟩)
          · exact Or.inr (Or.inl ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
          · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
        rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact M.toSimpleGraph.ne_of_adj hadj rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del]; done) | (apply hw; simp [Del]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
            | exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hcy_na hadj | exact hcy_na hadj.symm
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first
            | (apply hx; simp [Del, L]; done) | (apply hw; simp [Del, L]; done) | exact M.toSimpleGraph.ne_of_adj hadj rfl
            | exact hx13_na hadj | exact hx13_na hadj.symm)
    have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
    have hf4y : f₀ (u 4) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 3) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, he2_4.symm⟩))
      (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
    have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
      (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (tri_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply M.σ d₀
      simpa [e₁, hs] using ht
    have he1_5 : M.vertOf (M.α (e₁ 5)) = u 2 := by
      have hpow : e₁ 5 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_eq6 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 1)).1]; simp [u, r, pow_two, Equiv.Perm.mul_apply]
    exact hfinish f₀ hf₀2 hf₀prop hf02 hf4y (card_le_three_of_sub
      (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₁ 3)))) fun s hs => by
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_eq6 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
        · change f₀ x₁ ∈ _; simp
        · change f₀ (M.vertOf (M.α (e₁ 3))) ∈ _; simp
        · change f₀ x₃ ∈ _; rw [← hfx13]; simp
        · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)

private lemma forbid_row4_u1_five {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5)
    (hU1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 5)
    (hU2_le6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) ≤ 6) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 7) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 7) : M.Vertex := M.vertOf (M.α (r k))
  let f₃ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 5))
  let y := M.vertOf (M.α (f₃ 2))
  have horbV := orbit_pow_bijection_local M.σ d₀
  have horb1 := orbit_pow_bijection_local M.σ (M.α (r 1))
  have horb2 := orbit_pow_bijection_local M.σ (M.α (r 3))
  have horb3 := orbit_pow_bijection_local M.σ (M.α (r 5))
  have hr_vert : ∀ k : Fin 7, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf M d₀ hv7 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg M d₀ hv7 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 7, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 7, i ≠ j → (i.1 + 1) % 7 ≠ j.1 → (j.1 + 1) % 7 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless M hchordless d₀ hv7 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have hf3_vert : ∀ k : Fin 5, M.vertOf (f₃ k) = u 5 := fun k => orbit_pow_mem_vertOf M (M.α (r 5)) hU3_5 k
  have hf3_1 : M.vertOf (M.α (f₃ 1)) = u 4 := by
    have ht := (tri_ring_step M hS hφ3 (r 5)).2.1
    have hs : M.σ⁻¹ (r 5) = r 4 := M.σ.injective (by
      rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [f₃, hs] using ht
  have hf3_4 : M.vertOf (M.α (f₃ 4)) = u 6 := by
    have hpow : f₃ 4 = M.σ⁻¹ (M.α (r 5)) := sigma_pow_deg_sub_one M (M.α (r 5)) hU3_5 (by omega)
    rw [hpow, (tri_ring_step M hS hφ3 (r 5)).1]
    exact vertOf_alpha_sigma_pow M d₀ 5
  have hy_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 5) (hr_vert 5) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 5))) = 5 := hU3_5; omega)
  have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 7, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hdy_na : ¬ M.toSimpleGraph.Adj (u 6) y := by
    have h := nonAdj_of_chordless M hchordless (M.α (r 5)) hU3_5 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ M.toSimpleGraph.Adj (M.vertOf (M.α (f₃ 4))) y at h
    rwa [hf3_4] at h
  let L : Finset M.Vertex := {u 1, u 3, u 5}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> exact hu_ne_v _ h.symm
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 3 (by decide) (by decide) (by decide)
      | exact hna_v 3 1 (by decide) (by decide) (by decide)
      | exact hna_v 1 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 1 (by decide) (by decide) (by decide)
      | exact hna_v 3 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 3 (by decide) (by decide) (by decide)
  have hG12_base_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 5, u 6, y} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
        | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
        | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
  -- Helper: external color bound on a degree-5 leaf `u i` (`i ∈ {1, 3}`) when `f₀ (u (i-1)) = f₀ (u (i+1))`:
  have hdeg5_leaf_ext : ∀ (f₀ : M.Vertex → Finset (Fin 9)) (i : Fin 5)
      (hdeg : M.vertexDeg (u ⟨i.1 + 1, by omega⟩) = 5)
      (hpair : f₀ (u ⟨i.1, by omega⟩) = f₀ (u ⟨i.1 + 2, by omega⟩)),
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u ⟨i.1 + 1, by omega⟩) w)).image f₀).card ≤ 3 := by
    intro f₀ i hdeg hpair
    let e (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r ⟨i.1 + 1, by omega⟩))
    have horbi := orbit_pow_bijection_local M.σ (M.α (r ⟨i.1 + 1, by omega⟩))
    have he1 : M.vertOf (M.α (e 1)) = u ⟨i.1, by omega⟩ := by
      have ht := (tri_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).2.1
      have hs : M.σ⁻¹ (r ⟨i.1 + 1, by omega⟩) = r ⟨i.1, by omega⟩ := M.σ.injective (by
        rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ'])
      simpa [e, hs] using ht
    have he4 : M.vertOf (M.α (e 4)) = u ⟨i.1 + 2, by omega⟩ := by
      have hpow : e 4 = M.σ⁻¹ (M.α (r ⟨i.1 + 1, by omega⟩)) :=
        sigma_pow_deg_sub_one M (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).1]
      exact vertOf_alpha_sigma_pow M d₀ (i.1 + 1)
    refine card_le_three_of_sub (a := f₀ (u ⟨i.1, by omega⟩))
      (b := f₀ (M.vertOf (M.α (e 2)))) (c := f₀ (M.vertOf (M.α (e 3)))) fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
    obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg w hUw
    fin_cases k
    · exact False.elim (hwDel (by
        have h0 : M.vertOf (M.α (e 0)) = v := by simp [e, M.α_invol, hr_vert ⟨i.1 + 1, by omega⟩]
        exact h0 ▸ Finset.mem_insert_self v L))
    · change f₀ (M.vertOf (M.α (e 1))) ∈ _; rw [he1]; simp
    · change f₀ (M.vertOf (M.α (e 2))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 3))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 4))) ∈ _; rw [he4, ← hpair]; simp
  -- Common final extension when `f₀ (u 0) = f₀ (u 2) = f₀ (u 4)` and `f₀ (u 6) = f₀ y`:
  have hfinish : ∀ f₀ : M.Vertex → Finset (Fin 9),
      (∀ x, (f₀ x).card = 2) →
      (∀ x w, x ∉ Del → w ∉ Del → M.toSimpleGraph.Adj x w → Disjoint (f₀ x) (f₀ w)) →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 2) = f₀ (u 4) → f₀ (u 6) = f₀ y →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w)).image f₀).card ≤ 3 →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 3) w)).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀2 hf₀prop hf02 hf24 hf6y hU1_ext hU2_ext
    apply hno
    refine extend_star_twoFoldNineColoring M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀2 hf₀prop ?_ ?_
    · refine card_le_two_of_sub (a := f₀ (u 0)) (b := f₀ (u 6)) fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
      obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS d₀ hv7 w hvw
      fin_cases k
      · change f₀ (u 0) ∈ _; simp
      · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
      · change f₀ (u 2) ∈ _; rw [← hf02]; simp
      · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
      · change f₀ (u 4) ∈ _; rw [← hf24, ← hf02]; simp
      · exact False.elim (hwDel (by change u 5 ∈ Del; simp [Del, L]))
      · change f₀ (u 6) ∈ _; simp
    · intro U hU
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl
      · exact hU1_ext
      · exact hU2_ext
      · refine card_le_three_of_sub (a := f₀ (u 4)) (b := f₀ (u 6)) (c := f₀ (M.vertOf (M.α (f₃ 3)))) fun s hs => ?_
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 5)) hU3_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (f₃ 0)) = v := by simp [f₃, M.α_invol, hr_vert 5]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (f₃ 1))) ∈ _; rw [hf3_1]; simp
        · change f₀ y ∈ _; rw [← hf6y]; simp
        · change f₀ (M.vertOf (M.α (f₃ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (f₃ 4))) ∈ _; rw [hf3_4]; simp
  have hG1_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) → w ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl
    · exact hx (Finset.mem_insert_self v L)
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact hw (Finset.mem_insert_self v L)
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
      · exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
      · exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact hw (Finset.mem_insert_self v L)
      · exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
      · exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact hw (Finset.mem_insert_self v L)
      · exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
      · exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
  have hG2_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({u 5, u 6, y} : Finset M.Vertex) → w ∈ ({u 5, u 6, y} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl
    · exact hx (by simp [Del, L])
    · rcases h2 with rfl | rfl | rfl
      · exact hw (by simp [Del, L])
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
      · exact hdy_na hadj
    · rcases h2 with rfl | rfl | rfl
      · exact hw (by simp [Del, L])
      · exact hdy_na hadj.symm
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
  rcases (show M.vertexDeg (u 3) = 5 ∨ M.vertexDeg (u 3) = 6 by have h6 : M.vertexDeg (u 3) ≤ 6 := hU2_le6; have := hdeg5 (u 3); omega) with hU2_5 | hU2_6
  · -- Subcase 4a (`deg U₁ = 5, deg U₂ = 5, deg U₃ = 5`):
      let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2]
      obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
        ⟨v, Finset.mem_insert_self v L⟩ es
        (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h
          · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
          · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
          · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L]))
        (fun x w hx hw heq hadj => by
          have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2, u 4} {u 5, u 6, y} ∅
            hG12_base_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h
            · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)) heq
          rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · exact hG1_ind x w hx hw h1 h2 hadj
          · exact hG2_ind x w hx hw h1 h2 hadj
          · exact Finset.notMem_empty _ h1)
      have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
      have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 5) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
      exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 hf6y
        (hdeg5_leaf_ext f₀ 0 hU1_5 hf02) (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)
  · -- Subcase 4b (`deg U₁ = 5, deg U₂ = 6, deg U₃ = 5`): adjacent-leaf collision check at `c = u 4`!
      let e₂ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 3))
      let x₁ := M.vertOf (M.α (e₂ 2))
      let x₃ := M.vertOf (M.α (e₂ 4))
      have he2_vert : ∀ k : Fin 6, M.vertOf (e₂ k) = u 3 := fun k =>
        orbit_pow_mem_vertOf M (M.α (r 3)) hU2_6 k
      have hx1_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 3) (hr_vert 3) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 3))) = 6 := hU2_6; omega)
      have hx3_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 3) (hr_vert 3) 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 3))) = 6 := hU2_6; omega)
      have hcoll : y ≠ x₁ ∧ y ≠ x₃ := by
        have hss : M.σ (M.σ (r 3)) = r 5 := by dsimp only [r]; simp [pow_succ', Equiv.Perm.mul_apply]
        have h := adj_leaf_y_ne_x1_x3 M hS hφ3 hdeg5 hchordless (r 3) hU2_6 (hss.symm ▸ hU3_5)
        simpa [hss, y, x₁, x₃, e₂, f₃] using h
      have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
        nonAdj_of_chordless M hchordless (M.α (r 3)) hU2_6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hG13_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 3, x₁, x₃} : Finset M.Vertex) :=
        Finset.disjoint_left.mpr fun z h1 h3 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
            | exact hu_ne_v 3 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
            | exact absurd (hu_inj h) (by decide)
            | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
      have hG23_disj : Disjoint ({u 5, u 6, y} : Finset M.Vertex) ({u 3, x₁, x₃} : Finset M.Vertex) :=
        Finset.disjoint_left.mpr fun z h2 h3 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
          rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
            | exact absurd (hu_inj h) (by decide)
            | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
            | exact hout_ne_u y hy_out.2 3 h | exact hcoll.1 h | exact hcoll.2 h
      let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2, e₂ 2, e₂ 4]
      obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
        ⟨v, Finset.mem_insert_self v L⟩ es
        (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
          · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
          · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L])
          · exact Or.inl (by rw [h, he2_vert 2]; simp [Del, L])
          · exact Or.inl (by rw [h, he2_vert 4]; simp [Del, L]))
        (fun x w hx hw heq hadj => by
          have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2, u 4} {u 5, u 6, y} {u 3, x₁, x₃}
            hG12_base_disj hG13_disj hG23_disj (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h | h | h
            · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
            · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
            · exact Or.inr (Or.inr ⟨by rw [h, he2_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
          rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · exact hG1_ind x w hx hw h1 h2 hadj
          · exact hG2_ind x w hx hw h1 h2 hadj
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl | rfl
            · exact hx (by simp [Del, L])
            · rcases h2 with rfl | rfl | rfl
              · exact hw (by simp [Del, L])
              · exact M.toSimpleGraph.ne_of_adj hadj rfl
              · exact hx13_na hadj
            · rcases h2 with rfl | rfl | rfl
              · exact hw (by simp [Del, L])
              · exact hx13_na hadj.symm
              · exact M.toSimpleGraph.ne_of_adj hadj rfl)
      have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
      have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 5) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
      have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 3) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₂ 2, by simp [es], (he2_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨e₂ 4, by simp [es], (he2_vert 4).symm, rfl⟩))
      have he2_1 : M.vertOf (M.α (e₂ 1)) = u 2 := by
        have ht := (tri_ring_step M hS hφ3 (r 3)).2.1
        have hs : M.σ⁻¹ (r 3) = r 2 := M.σ.injective (by
          rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
        simpa [e₂, hs] using ht
      have he2_5 : M.vertOf (M.α (e₂ 5)) = u 4 := by
        have hpow : e₂ 5 = M.σ⁻¹ (M.α (r 3)) := sigma_pow_deg_sub_one M (M.α (r 3)) hU2_6 (by omega)
        rw [hpow, (tri_ring_step M hS hφ3 (r 3)).1]
        exact vertOf_alpha_sigma_pow M d₀ 3
      exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 hf6y (hdeg5_leaf_ext f₀ 0 hU1_5 hf02)
        (card_le_three_of_sub (a := f₀ (u 2)) (b := f₀ x₁) (c := f₀ (M.vertOf (M.α (e₂ 3)))) fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 3)) hU2_6 w hUw
          fin_cases k
          · exact False.elim (hwDel (by
              have h0 : M.vertOf (M.α (e₂ 0)) = v := by simp [e₂, M.α_invol, hr_vert 3]
              exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₂ 1))) ∈ _; rw [he2_1]; simp
          · change f₀ x₁ ∈ _; simp
          · change f₀ (M.vertOf (M.α (e₂ 3))) ∈ _; simp
          · change f₀ x₃ ∈ _; rw [← hfx13]; simp
          · change f₀ (M.vertOf (M.α (e₂ 5))) ∈ _; rw [he2_5, ← hf24]; simp)

set_option maxHeartbeats 600000 in
private lemma forbid_row4_u1_six {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5)
    (hU1_6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 6)
    (hU2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5) : False := by
  let v := M.vertOf d₀
  let r (k : Fin 7) : D := (M.σ ^ k.1) d₀
  let u (k : Fin 7) : M.Vertex := M.vertOf (M.α (r k))
  let f₃ (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r 5))
  let y := M.vertOf (M.α (f₃ 2))
  have hr_vert : ∀ k : Fin 7, M.vertOf (r k) = v := fun k => orbit_pow_mem_vertOf M d₀ hv7 k
  have hu_inj : Function.Injective u := fun i j h =>
    orbit_pow_inj_of_deg M d₀ hv7 (hS.2 (r i) (r j) ((hr_vert i).trans (hr_vert j).symm) h)
  have hu_ne_v : ∀ k : Fin 7, u k ≠ v := fun k h => hS.1 (r k) ((hr_vert k).trans h.symm)
  have hna_v : ∀ i j : Fin 7, i ≠ j → (i.1 + 1) % 7 ≠ j.1 → (j.1 + 1) % 7 ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (u i) (u j) := fun i j hij h1 h2 =>
    nonAdj_of_chordless M hchordless d₀ hv7 i.1 j.1 i.2 j.2 (fun h => hij (Fin.ext h)) h1 h2
  have hf3_vert : ∀ k : Fin 5, M.vertOf (f₃ k) = u 5 := fun k => orbit_pow_mem_vertOf M (M.α (r 5)) hU3_5 k
  have hf3_1 : M.vertOf (M.α (f₃ 1)) = u 4 := by
    have ht := (tri_ring_step M hS hφ3 (r 5)).2.1
    have hs : M.σ⁻¹ (r 5) = r 4 := M.σ.injective (by
      rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; rfl)
    simpa [f₃, hs] using ht
  have hf3_4 : M.vertOf (M.α (f₃ 4)) = u 6 := by
    have hpow : f₃ 4 = M.σ⁻¹ (M.α (r 5)) := sigma_pow_deg_sub_one M (M.α (r 5)) hU3_5 (by omega)
    rw [hpow, (tri_ring_step M hS hφ3 (r 5)).1]
    exact vertOf_alpha_sigma_pow M d₀ 5
  have hy_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 5) (hr_vert 5) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 5))) = 5 := hU3_5; omega)
  have hout_ne_u : ∀ z : M.Vertex, ¬ M.toSimpleGraph.Adj v z → ∀ k : Fin 7, z ≠ u k := fun z hna k h =>
    hna ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨r k, hr_vert k, h.symm⟩)
  have hdy_na : ¬ M.toSimpleGraph.Adj (u 6) y := by
    have h := nonAdj_of_chordless M hchordless (M.α (r 5)) hU3_5 4 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    change ¬ M.toSimpleGraph.Adj (M.vertOf (M.α (f₃ 4))) y at h
    rwa [hf3_4] at h
  let L : Finset M.Vertex := {u 1, u 3, u 5}
  let Del : Finset M.Vertex := insert v L
  have hL_card : L.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hvL : v ∉ L := fun h => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> exact hu_ne_v _ h.symm
  have hL_ind : ∀ a ∈ L, ∀ b ∈ L, ¬ M.toSimpleGraph.Adj a b := fun a ha b hb => by
    simp only [L, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> first
      | exact fun h => M.toSimpleGraph.ne_of_adj h rfl
      | exact hna_v 1 3 (by decide) (by decide) (by decide)
      | exact hna_v 3 1 (by decide) (by decide) (by decide)
      | exact hna_v 1 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 1 (by decide) (by decide) (by decide)
      | exact hna_v 3 5 (by decide) (by decide) (by decide)
      | exact hna_v 5 3 (by decide) (by decide) (by decide)
  have hG12_base_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 5, u 6, y} : Finset M.Vertex) :=
    Finset.disjoint_left.mpr fun z h1 h2 => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
        | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
        | exact absurd (hu_inj h) (by decide) | exact hout_ne_u y hy_out.2 _ h.symm
  have hdeg5_leaf_ext : ∀ (f₀ : M.Vertex → Finset (Fin 9)) (i : Fin 5)
      (hdeg : M.vertexDeg (u ⟨i.1 + 1, by omega⟩) = 5)
      (hpair : f₀ (u ⟨i.1, by omega⟩) = f₀ (u ⟨i.1 + 2, by omega⟩)),
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u ⟨i.1 + 1, by omega⟩) w)).image f₀).card ≤ 3 := by
    intro f₀ i hdeg hpair
    let e (k : Fin 5) : D := (M.σ ^ k.1) (M.α (r ⟨i.1 + 1, by omega⟩))
    have he1 : M.vertOf (M.α (e 1)) = u ⟨i.1, by omega⟩ := by
      have ht := (tri_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).2.1
      have hs : M.σ⁻¹ (r ⟨i.1 + 1, by omega⟩) = r ⟨i.1, by omega⟩ := M.σ.injective (by
        rw [perm_apply_inv]; dsimp only [r]; rw [← Equiv.Perm.mul_apply, ← pow_succ'])
      simpa [e, hs] using ht
    have he4 : M.vertOf (M.α (e 4)) = u ⟨i.1 + 2, by omega⟩ := by
      have hpow : e 4 = M.σ⁻¹ (M.α (r ⟨i.1 + 1, by omega⟩)) :=
        sigma_pow_deg_sub_one M (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r ⟨i.1 + 1, by omega⟩)).1]
      exact vertOf_alpha_sigma_pow M d₀ (i.1 + 1)
    refine card_le_three_of_sub (a := f₀ (u ⟨i.1, by omega⟩))
      (b := f₀ (M.vertOf (M.α (e 2)))) (c := f₀ (M.vertOf (M.α (e 3)))) fun s hs => ?_
    rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
    obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r ⟨i.1 + 1, by omega⟩)) hdeg w hUw
    fin_cases k
    · exact False.elim (hwDel (by
        have h0 : M.vertOf (M.α (e 0)) = v := by simp [e, M.α_invol, hr_vert ⟨i.1 + 1, by omega⟩]
        exact h0 ▸ Finset.mem_insert_self v L))
    · change f₀ (M.vertOf (M.α (e 1))) ∈ _; rw [he1]; simp
    · change f₀ (M.vertOf (M.α (e 2))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 3))) ∈ _; simp
    · change f₀ (M.vertOf (M.α (e 4))) ∈ _; rw [he4, ← hpair]; simp
  have hfinish : ∀ f₀ : M.Vertex → Finset (Fin 9),
      (∀ x, (f₀ x).card = 2) →
      (∀ x w, x ∉ Del → w ∉ Del → M.toSimpleGraph.Adj x w → Disjoint (f₀ x) (f₀ w)) →
      f₀ (u 0) = f₀ (u 2) → f₀ (u 2) = f₀ (u 4) → f₀ (u 6) = f₀ y →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 1) w)).image f₀).card ≤ 3 →
      ((Finset.univ.filter (fun w => w ∉ Del ∧ M.toSimpleGraph.Adj (u 3) w)).image f₀).card ≤ 3 → False := by
    intro f₀ hf₀2 hf₀prop hf02 hf24 hf6y hU1_ext hU2_ext
    apply hno
    refine extend_star_twoFoldNineColoring M.toSimpleGraph v L hL_card hvL hL_ind f₀ hf₀2 hf₀prop ?_ ?_
    · refine card_le_two_of_sub (a := f₀ (u 0)) (b := f₀ (u 6)) fun s hs => ?_
      rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
      rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hvw⟩
      obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS d₀ hv7 w hvw
      fin_cases k
      · change f₀ (u 0) ∈ _; simp
      · exact False.elim (hwDel (by change u 1 ∈ Del; simp [Del, L]))
      · change f₀ (u 2) ∈ _; rw [← hf02]; simp
      · exact False.elim (hwDel (by change u 3 ∈ Del; simp [Del, L]))
      · change f₀ (u 4) ∈ _; rw [← hf24, ← hf02]; simp
      · exact False.elim (hwDel (by change u 5 ∈ Del; simp [Del, L]))
      · change f₀ (u 6) ∈ _; simp
    · intro U hU
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl
      · exact hU1_ext
      · exact hU2_ext
      · refine card_le_three_of_sub (a := f₀ (u 4)) (b := f₀ (u 6)) (c := f₀ (M.vertOf (M.α (f₃ 3)))) fun s hs => ?_
        rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
        rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
        obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 5)) hU3_5 w hUw
        fin_cases k
        · exact False.elim (hwDel (by
            have h0 : M.vertOf (M.α (f₃ 0)) = v := by simp [f₃, M.α_invol, hr_vert 5]
            exact h0 ▸ Finset.mem_insert_self v L))
        · change f₀ (M.vertOf (M.α (f₃ 1))) ∈ _; rw [hf3_1]; simp
        · change f₀ y ∈ _; rw [← hf6y]; simp
        · change f₀ (M.vertOf (M.α (f₃ 3))) ∈ _; simp
        · change f₀ (M.vertOf (M.α (f₃ 4))) ∈ _; rw [hf3_4]; simp
  have hG1_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) → w ∈ ({v, u 0, u 2, u 4} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl
    · exact hx (Finset.mem_insert_self v L)
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact hw (Finset.mem_insert_self v L)
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
      · exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
      · exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact hw (Finset.mem_insert_self v L)
      · exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
      · exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
    · rcases h2 with rfl | rfl | rfl | rfl
      · exact hw (Finset.mem_insert_self v L)
      · exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
      · exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
  have hG2_ind : ∀ x w : M.Vertex, x ∉ Del → w ∉ Del →
      x ∈ ({u 5, u 6, y} : Finset M.Vertex) → w ∈ ({u 5, u 6, y} : Finset M.Vertex) →
      ¬ M.toSimpleGraph.Adj x w := fun x w hx hw h1 h2 hadj => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl | rfl
    · exact hx (by simp [Del, L])
    · rcases h2 with rfl | rfl | rfl
      · exact hw (by simp [Del, L])
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
      · exact hdy_na hadj
    · rcases h2 with rfl | rfl | rfl
      · exact hw (by simp [Del, L])
      · exact hdy_na hadj.symm
      · exact M.toSimpleGraph.ne_of_adj hadj rfl
  · -- Subcases 4c / 4d / 4e (`deg U₁ = 6, deg U₂ = 5, deg U₃ = 5`):
    let e₁ (k : Fin 6) : D := (M.σ ^ k.1) (M.α (r 1))
    let x₁ := M.vertOf (M.α (e₁ 2))
    let x₂ := M.vertOf (M.α (e₁ 3))
    let x₃ := M.vertOf (M.α (e₁ 4))
    have he1_vert : ∀ k : Fin 6, M.vertOf (e₁ k) = u 1 := fun k =>
      orbit_pow_mem_vertOf M (M.α (r 1)) hU1_6 k
    have he1_1 : M.vertOf (M.α (e₁ 1)) = u 0 := by
      have ht := (tri_ring_step M hS hφ3 (r 1)).2.1
      have hs : M.σ⁻¹ (r 1) = r 0 := by change M.σ⁻¹ (M.σ d₀) = d₀; exact perm_inv_apply M.σ d₀
      simpa [e₁, hs] using ht
    have he1_5 : M.vertOf (M.α (e₁ 5)) = u 2 := by
      have hpow : e₁ 5 = M.σ⁻¹ (M.α (r 1)) := sigma_pow_deg_sub_one M (M.α (r 1)) hU1_6 (by omega)
      rw [hpow, (tri_ring_step M hS hφ3 (r 1)).1]; simp [u, r, pow_two, Equiv.Perm.mul_apply]
    have hx1_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 2 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6; omega)
    have hx2_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 3 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6; omega)
    have hx3_out := internal_leaf_not_on_ring M hS hφ3 hdeg5 hchordless (r 1) (hr_vert 1) 4 (by omega) (by have : M.vertexDeg (M.vertOf (M.α (r 1))) = 6 := hU1_6; omega)
    have hx13_na : ¬ M.toSimpleGraph.Adj x₁ x₃ :=
      nonAdj_of_chordless M hchordless (M.α (r 1)) hU1_6 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hsep4 := row4_four_cycle_sep M hconn hP hS hφ3 hdeg5 hchordless d₀ hv7 hU1_6 hU3_5
    by_cases hy1 : y = x₁
    · -- Subcase 4d (`y = x₁`): merge `{u 0, u 2, u 4}` and `{u 6, y (= x₁), x₃}` via `G₂ = {u 5, u 1, u 6, y, x₃}`!
      have hdx3 : u 6 ≠ x₃ ∧ ¬ M.toSimpleGraph.Adj (u 6) x₃ := hsep4.1 hy1
      have hG12_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 5, u 1, u 6, y, x₃} : Finset M.Vertex) :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h | h <;> first
            | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm | exact hx3_out.1 h.symm
            | exact absurd (hu_inj h) (by decide)
            | exact hout_ne_u y hy_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
      let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2, e₁ 2, e₁ 4]
      obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
        ⟨v, Finset.mem_insert_self v L⟩ es
        (fun d hd => by
          simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with h | h | h | h | h | h | h
          · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
          · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
          · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
          · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L])
          · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
          · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
        (fun x w hx hw heq hadj => by
          have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2, u 4} {u 5, u 1, u 6, y, x₃} ∅
            hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h | h | h
            · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
            · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; rw [← hy1]; simp⟩)
            · exact Or.inr (Or.inl ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
          rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · exact hG1_ind x w hx hw h1 h2 hadj
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl | rfl | rfl | rfl
            · exact hx (by simp [Del, L])
            · exact hx (by simp [Del, L])
            · rcases h2 with rfl | rfl | rfl | rfl | rfl
              · exact hw (by simp [Del, L])
              · exact hw (by simp [Del, L])
              · exact M.toSimpleGraph.ne_of_adj hadj rfl
              · exact hdy_na hadj
              · exact hdx3.2 hadj
            · rcases h2 with rfl | rfl | rfl | rfl | rfl
              · exact hw (by simp [Del, L])
              · exact hw (by simp [Del, L])
              · exact hdy_na hadj.symm
              · exact M.toSimpleGraph.ne_of_adj hadj rfl
              · exact hx13_na (hy1 ▸ hadj)
            · rcases h2 with rfl | rfl | rfl | rfl | rfl
              · exact hw (by simp [Del, L])
              · exact hw (by simp [Del, L])
              · exact hdx3.2 hadj.symm
              · exact hx13_na (hy1 ▸ hadj.symm)
              · exact M.toSimpleGraph.ne_of_adj hadj rfl
          · exact Finset.notMem_empty _ h1)
      have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
      have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
      have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 5) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
        (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
      have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
        (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
      exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 hf6y
        (card_le_three_of_sub (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ x₂) fun s hs => by
          rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
          obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_6 w hUw
          fin_cases k
          · exact False.elim (hwDel (by
              have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
              exact h0 ▸ Finset.mem_insert_self v L))
          · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
          · change f₀ x₁ ∈ _; simp
          · change f₀ x₂ ∈ _; simp
          · change f₀ x₃ ∈ _; rw [← hfx13]; simp
          · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)
        (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)
    · by_cases hy3 : y = x₃
      · -- Subcase 4e (`y = x₃`): put `x₂` into `{u 0, u 2, u 4}` via `G₁ = {v, u 1, u 0, u 2, u 4, x₂}` and `G₂ = {u 5, u 6, y}`!
        have hx2c : x₂ ≠ u 4 ∧ ¬ M.toSimpleGraph.Adj x₂ (u 4) := hsep4.2 hy3
        have hx2a : ¬ M.toSimpleGraph.Adj x₂ (u 0) := by
          have h := nonAdj_of_chordless M hchordless (M.α (r 1)) hU1_6 3 1 (by omega) (by omega) (by omega) (by omega) (by omega)
          change ¬ M.toSimpleGraph.Adj x₂ (M.vertOf (M.α (e₁ 1))) at h
          rwa [he1_1] at h
        have hx2b : ¬ M.toSimpleGraph.Adj x₂ (u 2) := by
          have h := nonAdj_of_chordless M hchordless (M.α (r 1)) hU1_6 3 5 (by omega) (by omega) (by omega) (by omega) (by omega)
          change ¬ M.toSimpleGraph.Adj x₂ (M.vertOf (M.α (e₁ 5))) at h
          rwa [he1_5] at h
        have hx2_ne_x3 : x₂ ≠ x₃ := fun h => by
          have h1 := hS.2 (e₁ 3) (e₁ 4) ((he1_vert 3).trans (he1_vert 4).symm) h
          have h2 := orbit_pow_inj_of_deg M (M.α (r 1)) hU1_6 (a₁ := 3) (a₂ := 4) h1
          exact absurd h2 (by decide)
        have hG12_disj : Disjoint ({v, u 1, u 0, u 2, u 4, x₂} : Finset M.Vertex) ({u 5, u 6, y} : Finset M.Vertex) :=
          Finset.disjoint_left.mpr fun z h1 h2 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h <;> first
              | exact hu_ne_v _ h.symm | exact hy_out.1 h.symm
              | exact absurd (hu_inj h) (by decide)
              | exact hout_ne_u y hy_out.2 _ h.symm
              | exact hout_ne_u x₂ hx2_out.2 _ h | exact hx2_ne_x3 (h.trans hy3)
        let es : List D := [r 0, r 2, r 4, e₁ 1, e₁ 3, f₃ 4, f₃ 2]
        obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
          ⟨v, Finset.mem_insert_self v L⟩ es
          (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h | h | h
            · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
            · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
            · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
            · exact Or.inl (by rw [h, he1_vert 1]; simp [Del, L])
            · exact Or.inl (by rw [h, he1_vert 3]; simp [Del, L])
            · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
            · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L]))
          (fun x w hx hw heq hadj => by
            have hpart := eqvGen_three_disjoint_groups M es {v, u 1, u 0, u 2, u 4, x₂} {u 5, u 6, y} ∅
              hG12_disj (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _) (fun d hd => by
              simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with h | h | h | h | h | h | h
              · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
              · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
              · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
              · exact Or.inl ⟨by rw [h, he1_vert 1]; simp, by rw [h, he1_1]; simp⟩
              · exact Or.inl ⟨by rw [h, he1_vert 3]; simp, by rw [h]; change x₂ ∈ _; simp⟩
              · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
              · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)) heq
            rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact M.toSimpleGraph.ne_of_adj hadj rfl
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact hx (by simp [Del, L])
              · exact hx (by simp [Del, L])
              · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hw (by simp [Del, L])
                · exact hw (by simp [Del, L])
                · exact M.toSimpleGraph.ne_of_adj hadj rfl
                · exact hna_v 0 2 (by decide) (by decide) (by decide) hadj
                · exact hna_v 0 4 (by decide) (by decide) (by decide) hadj
                · exact hx2a hadj.symm
              · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hw (by simp [Del, L])
                · exact hw (by simp [Del, L])
                · exact hna_v 2 0 (by decide) (by decide) (by decide) hadj
                · exact M.toSimpleGraph.ne_of_adj hadj rfl
                · exact hna_v 2 4 (by decide) (by decide) (by decide) hadj
                · exact hx2b hadj.symm
              · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hw (by simp [Del, L])
                · exact hw (by simp [Del, L])
                · exact hna_v 4 0 (by decide) (by decide) (by decide) hadj
                · exact hna_v 4 2 (by decide) (by decide) (by decide) hadj
                · exact M.toSimpleGraph.ne_of_adj hadj rfl
                · exact hx2c.2 hadj.symm
              · rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hw (by simp [Del, L])
                · exact hw (by simp [Del, L])
                · exact hx2a hadj
                · exact hx2b hadj
                · exact hx2c.2 hadj
                · exact M.toSimpleGraph.ne_of_adj hadj rfl
            · exact hG2_ind x w hx hw h1 h2 hadj
            · exact Finset.notMem_empty _ h1)
        have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
        have hf0x2 : f₀ (u 0) = f₀ x₂ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 1, by simp [es], (he1_vert 1).symm, he1_1.symm⟩))
          (Relation.EqvGen.rel _ _ ⟨e₁ 3, by simp [es], (he1_vert 3).symm, rfl⟩))
        have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 5) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
          (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
        exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 hf6y
          (card_le_three_of_sub (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ x₃) fun s hs => by
            rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
            rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
            obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_6 w hUw
            fin_cases k
            · exact False.elim (hwDel (by
                have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                exact h0 ▸ Finset.mem_insert_self v L))
            · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
            · change f₀ x₁ ∈ _; simp
            · change f₀ x₂ ∈ _; rw [← hf0x2]; simp
            · change f₀ x₃ ∈ _; simp
            · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)
          (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)
      · -- Subcase 4c (`y ≠ x₁ ∧ y ≠ x₃`): three pairwise disjoint groups `{v, u 0, u 2, u 4}`, `{u 5, u 6, y}`, `{u 1, x₁, x₃}`!
        have hG13_disj : Disjoint ({v, u 0, u 2, u 4} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
          Finset.disjoint_left.mpr fun z h1 h3 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h3
            rcases h1 with rfl | rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
              | exact hu_ne_v 1 h.symm | exact hx1_out.1 h.symm | exact hx3_out.1 h.symm
              | exact absurd (hu_inj h) (by decide)
              | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
        have hG23_disj : Disjoint ({u 5, u 6, y} : Finset M.Vertex) ({u 1, x₁, x₃} : Finset M.Vertex) :=
          Finset.disjoint_left.mpr fun z h2 h3 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
            rcases h2 with rfl | rfl | rfl <;> rcases h3 with h | h | h <;> first
              | exact absurd (hu_inj h) (by decide)
              | exact hout_ne_u x₁ hx1_out.2 _ h.symm | exact hout_ne_u x₃ hx3_out.2 _ h.symm
              | exact hout_ne_u y hy_out.2 1 h | exact hy1 h | exact hy3 h
        let es : List D := [r 0, r 2, r 4, f₃ 4, f₃ 2, e₁ 2, e₁ 4]
        obtain ⟨f₀, hf₀2, hf₀prop, hf₀eq⟩ := planar_dartList_contraction_coloring M hP ihV Del
          ⟨v, Finset.mem_insert_self v L⟩ es
          (fun d hd => by
            simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with h | h | h | h | h | h | h
            · exact Or.inl (by rw [h, hr_vert 0]; simp [Del])
            · exact Or.inl (by rw [h, hr_vert 2]; simp [Del])
            · exact Or.inl (by rw [h, hr_vert 4]; simp [Del])
            · exact Or.inl (by rw [h, hf3_vert 4]; simp [Del, L])
            · exact Or.inl (by rw [h, hf3_vert 2]; simp [Del, L])
            · exact Or.inl (by rw [h, he1_vert 2]; simp [Del, L])
            · exact Or.inl (by rw [h, he1_vert 4]; simp [Del, L]))
          (fun x w hx hw heq hadj => by
            have hpart := eqvGen_three_disjoint_groups M es {v, u 0, u 2, u 4} {u 5, u 6, y} {u 1, x₁, x₃}
              hG12_base_disj hG13_disj hG23_disj (fun d hd => by
              simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with h | h | h | h | h | h | h
              · exact Or.inl ⟨by rw [h, hr_vert 0]; simp, by rw [h]; change u 0 ∈ _; simp⟩
              · exact Or.inl ⟨by rw [h, hr_vert 2]; simp, by rw [h]; change u 2 ∈ _; simp⟩
              · exact Or.inl ⟨by rw [h, hr_vert 4]; simp, by rw [h]; change u 4 ∈ _; simp⟩
              · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 4]; simp, by rw [h, hf3_4]; simp⟩)
              · exact Or.inr (Or.inl ⟨by rw [h, hf3_vert 2]; simp, by rw [h]; change y ∈ _; simp⟩)
              · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 2]; simp, by rw [h]; change x₁ ∈ _; simp⟩)
              · exact Or.inr (Or.inr ⟨by rw [h, he1_vert 4]; simp, by rw [h]; change x₃ ∈ _; simp⟩)) heq
            rcases hpart with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact M.toSimpleGraph.ne_of_adj hadj rfl
            · exact hG1_ind x w hx hw h1 h2 hadj
            · exact hG2_ind x w hx hw h1 h2 hadj
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl | rfl
              · exact hx (by simp [Del, L])
              · rcases h2 with rfl | rfl | rfl
                · exact hw (by simp [Del, L])
                · exact M.toSimpleGraph.ne_of_adj hadj rfl
                · exact hx13_na hadj
              · rcases h2 with rfl | rfl | rfl
                · exact hw (by simp [Del, L])
                · exact hx13_na hadj.symm
                · exact M.toSimpleGraph.ne_of_adj hadj rfl)
        have hf02 : f₀ (u 0) = f₀ (u 2) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 0, by simp [es], (hr_vert 0).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
        have hf24 : f₀ (u 2) = f₀ (u 4) := hf₀eq _ _ (Relation.EqvGen.trans _ v _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨r 2, by simp [es], (hr_vert 2).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨r 4, by simp [es], (hr_vert 4).symm, rfl⟩))
        have hf6y : f₀ (u 6) = f₀ y := hf₀eq _ _ (Relation.EqvGen.trans _ (u 5) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨f₃ 4, by simp [es], (hf3_vert 4).symm, hf3_4.symm⟩))
          (Relation.EqvGen.rel _ _ ⟨f₃ 2, by simp [es], (hf3_vert 2).symm, rfl⟩))
        have hfx13 : f₀ x₁ = f₀ x₃ := hf₀eq _ _ (Relation.EqvGen.trans _ (u 1) _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨e₁ 2, by simp [es], (he1_vert 2).symm, rfl⟩))
          (Relation.EqvGen.rel _ _ ⟨e₁ 4, by simp [es], (he1_vert 4).symm, rfl⟩))
        exact hfinish f₀ hf₀2 hf₀prop hf02 hf24 hf6y
          (card_le_three_of_sub (a := f₀ (u 0)) (b := f₀ x₁) (c := f₀ x₂) fun s hs => by
            rcases Finset.mem_image.mp hs with ⟨w, hw, rfl⟩
            rcases Finset.mem_filter.mp hw with ⟨_, hwDel, hUw⟩
            obtain ⟨k, rfl⟩ := adj_iff_exists_ring_dart M hS (M.α (r 1)) hU1_6 w hUw
            fin_cases k
            · exact False.elim (hwDel (by
                have h0 : M.vertOf (M.α (e₁ 0)) = v := by simp [e₁, M.α_invol, hr_vert 1]
                exact h0 ▸ Finset.mem_insert_self v L))
            · change f₀ (M.vertOf (M.α (e₁ 1))) ∈ _; rw [he1_1]; simp
            · change f₀ x₁ ∈ _; simp
            · change f₀ x₂ ∈ _; simp
            · change f₀ x₃ ∈ _; rw [← hfx13]; simp
            · change f₀ (M.vertOf (M.α (e₁ 5))) ∈ _; rw [he1_5, ← hf02]; simp)
          (hdeg5_leaf_ext f₀ 2 hU2_5 hf24)

/-- **Forbidden Configuration Row 4 (`a U₁ b U₂ c U₃ d`, `deg v = 7`, `deg U₃ = 5`, at most one of
`U₁, U₂` of degree 6):** handles all 5 subcases including both 4-cycle collision subcases `y = x₁`
and `y = x₃`! -/
private lemma forbid_row4 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7)
    (hU3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₀))) = 5)
    (hU12 : (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 5 ∧ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) ≤ 6) ∨
            (M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₀))) = 6 ∧ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₀))) = 5)) : False := by
  rcases hU12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact forbid_row4_u1_five M hP hS hφ3 hdeg5 hchordless hno ihV d₀ hv7 hU3_5 h1 h2
  · exact forbid_row4_u1_six M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₀ hv7 hU3_5 h1 h2

/-! ### Part 4F: Cyclic-Shift / Mirror Star Corollaries, Pure-Integer Discharging & Unconditional Theorem 5 -/

private lemma vertOf_sigma_pow {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) (k : ℕ) :
    M.vertOf ((M.σ ^ k) d₀) = M.vertOf d₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, M.vertOf_σ, ih]

private lemma sigma_pow_mod {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (n : ℕ) :
    (M.σ ^ n) d₀ = (M.σ ^ (n % m)) d₀ := by
  have hfix : (M.σ ^ m) d₀ = d₀ := by
    have := (orbit_pow_bijection_local M.σ d₀).2.1
    change (M.σ ^ M.vertexDeg (M.vertOf d₀)) d₀ = d₀ at this
    rwa [hm] at this
  have hmul : ∀ q : ℕ, (M.σ ^ (m * q)) d₀ = d₀ := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
  conv_lhs => rw [← Nat.div_add_mod n m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]

private lemma sigma_pow_shift {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (s k : ℕ) :
    (M.σ ^ k) ((M.σ ^ s) d₀) = (M.σ ^ ((s + k) % m)) d₀ := by
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, sigma_pow_mod M d₀ hm]

private lemma revMap_sigma_pow_shift {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (s k : ℕ) (hk : k ≤ m) :
    ((revMap M).σ ^ k) ((M.σ ^ s) d₀) = (M.σ ^ ((s + m - k) % m)) d₀ := by
  have hm1 : M.vertexDeg (M.vertOf ((M.σ ^ s) d₀)) = m := by rw [vertOf_sigma_pow, hm]
  have hrev := revMap_pow_eq M ((M.σ ^ s) d₀) k (by rw [hm1]; exact hk)
  rw [hm1] at hrev
  rw [hrev, ← Equiv.Perm.mul_apply, ← pow_add, sigma_pow_mod M d₀ hm]
  have hnat : m - k + s = s + m - k := by omega
  rw [hnat]

/-- Minimal-counterexample invariants transport verbatim to the mirror map `revMap M`. -/
private lemma revMap_min_counterexample {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph) :
    let Mr := revMap M
    Mr.numComps = 1 ∧ Mr.IsPlanarMap ∧ Mr.IsSimpleMap ∧
    (∀ d : D, Mr.φ (Mr.φ (Mr.φ d)) = d) ∧
    (∀ v : Mr.Vertex, 5 ≤ Mr.vertexDeg v) ∧
    (∀ (d₀ : D) (i j : Fin (Mr.vertexDeg (Mr.vertOf d₀))),
      i ≠ j → (i.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ i.1 →
      ¬ Mr.toSimpleGraph.Adj (Mr.vertOf (Mr.α ((Mr.σ ^ i.1) d₀))) (Mr.vertOf (Mr.α ((Mr.σ ^ j.1) d₀)))) ∧
    ¬ HasTwoFoldNineColoring Mr.toSimpleGraph ∧
    (∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < Mr.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph) := by
  intro Mr
  obtain ⟨hV, _, _, hC, hP_iff, hS_iff, hvert, hdeg, hcol_iff⟩ := revMap_props M
  have hφ2 : ∀ z : D, M.φ (M.φ z) = M.α (M.σ z) := fun z => by
    have h2 : M.σ (M.φ (M.φ (M.φ z))) = M.σ z := congrArg M.σ (hφ3 z)
    rw [CombMap.φ_apply, perm_apply_inv] at h2
    exact M.α.injective (by rw [h2, M.α_invol])
  have hMrφ : ∀ z : D, Mr.φ z = M.α (M.φ (M.φ (M.α z))) := fun z => by
    change M.σ⁻¹⁻¹ (M.α z) = M.α (M.φ (M.φ (M.α z)))
    rw [inv_inv, hφ2 (M.α z), M.α_invol]
  have hφ3' : ∀ d : D, Mr.φ (Mr.φ (Mr.φ d)) = d := fun d => by
    rw [hMrφ, hMrφ, hMrφ, M.α_invol, M.α_invol, hφ3, hφ3, M.α_invol]
  have hdeg5' : ∀ v : Mr.Vertex, 5 ≤ Mr.vertexDeg v := fun v => by
    obtain ⟨d, rfl⟩ := orbitOf_surjective Mr.σ v
    change 5 ≤ Mr.vertexDeg (Mr.vertOf d); rw [hdeg d]; exact hdeg5 (M.vertOf d)
  have hchordless' : ∀ (d₀ : D) (i j : Fin (Mr.vertexDeg (Mr.vertOf d₀))),
      i ≠ j → (i.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % Mr.vertexDeg (Mr.vertOf d₀) ≠ i.1 →
      ¬ Mr.toSimpleGraph.Adj (Mr.vertOf (Mr.α ((Mr.σ ^ i.1) d₀))) (Mr.vertOf (Mr.α ((Mr.σ ^ j.1) d₀))) := by
    intro d₀ i j hij h1 h2 hadj
    let m := M.vertexDeg (M.vertOf d₀)
    have hm : Mr.vertexDeg (Mr.vertOf d₀) = m := hdeg d₀
    have hm5 : 5 ≤ m := hdeg5 (M.vertOf d₀)
    have hi_lt : i.1 < m := hm ▸ i.2
    have hj_lt : j.1 < m := hm ▸ j.2
    have h1_m : (i.1 + 1) % m ≠ j.1 := by convert h1 using 2; exact hm.symm
    have h2_m : (j.1 + 1) % m ≠ i.1 := by convert h2 using 2; exact hm.symm
    let i' := (m - i.1) % m
    let j' := (m - j.1) % m
    have hpow_i : (Mr.σ ^ i.1) d₀ = (M.σ ^ i') d₀ := by
      have hr := revMap_pow_eq M d₀ i.1 (by omega)
      rw [hr, sigma_pow_mod M d₀ rfl]
    have hpow_j : (Mr.σ ^ j.1) d₀ = (M.σ ^ j') d₀ := by
      have hr := revMap_pow_eq M d₀ j.1 (by omega)
      rw [hr, sigma_pow_mod M d₀ rfl]
    have hsub_mod : ∀ a < m, (m - a) % m = if a = 0 then 0 else m - a := fun a ha => by
      split_ifs with h0
      · subst h0; simp
      · exact Nat.mod_eq_of_lt (by omega)
    have hadd_mod : ∀ a < m, (a + 1) % m = if a + 1 = m then 0 else a + 1 := fun a ha => by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have hi'_lt : i' < m := Nat.mod_lt _ (by omega)
    have hj'_lt : j' < m := Nat.mod_lt _ (by omega)
    have hi'_eq : i' = if i.1 = 0 then 0 else m - i.1 := hsub_mod i.1 hi_lt
    have hj'_eq : j' = if j.1 = 0 then 0 else m - j.1 := hsub_mod j.1 hj_lt
    have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    have hi'_ne : i' ≠ j' := by
      rw [hi'_eq, hj'_eq]; split_ifs <;> omega
    have h1' : (i' + 1) % m ≠ j' := by
      rw [hadd_mod i' hi'_lt, hi'_eq, hj'_eq]
      rw [hadd_mod i.1 hi_lt] at h1_m; rw [hadd_mod j.1 hj_lt] at h2_m
      split_ifs at * <;> omega
    have h2' : (j' + 1) % m ≠ i' := by
      rw [hadd_mod j' hj'_lt, hi'_eq, hj'_eq]
      rw [hadd_mod i.1 hi_lt] at h1_m; rw [hadd_mod j.1 hj_lt] at h2_m
      split_ifs at * <;> omega
    have hadjM : M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i') d₀))) (M.vertOf (M.α ((M.σ ^ j') d₀))) := by
      rw [← hpow_i, ← hpow_j]
      rcases hadj with ⟨hne, e, he1, he2⟩
      exact ⟨fun h => hne ((hvert _ _).mpr h), e, (hvert _ _).mp he1, (hvert _ _).mp he2⟩
    exact nonAdj_of_chordless M hchordless d₀ rfl i' j' hi'_lt hj'_lt hi'_ne h1' h2' hadjM
  exact ⟨hC.trans hconn, hP_iff.mpr hP, hS_iff.mpr hS, hφ3', hdeg5', hchordless',
    fun hc => hno (hcol_iff.mp hc), fun M' hP' hlt => ihV M' hP' (hV ▸ hlt)⟩

/-- **Forbidden Star 1 (`deg v = 5`):** No two nonconsecutive neighbors of a degree-5 vertex can have
degrees `(5, ≤ 6)`. -/
private lemma forbid_star_deg5 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv5 : M.vertexDeg (M.vertOf d₀) = 5) (i j : Fin 5)
    (hij : i ≠ j) (h1 : (i.1 + 1) % 5 ≠ j.1) (h2 : (j.1 + 1) % 5 ≠ i.1)
    (hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = 5)
    (hj6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₀))) ≤ 6) : False := by
  have hgap : (j.1 + 5 - i.1) % 5 = 2 ∨ (j.1 + 5 - i.1) % 5 = 3 := by
    have := Fin.val_ne_of_ne hij; omega
  rcases hgap with h2g | h3g
  · -- `(i + 2) % 5 = j`: reflect in `revMap M` at `s = (j + 1) % 5`!
    obtain ⟨_, hP', hS', hφ3', hdeg5', hchord', hno', ihV'⟩ :=
      revMap_min_counterexample M hconn hP hS hφ3 hdeg5 hchordless hno ihV
    have hdeg_eq := (revMap_props M).2.2.2.2.2.2.2.1
    let d₁ := (M.σ ^ ((j.1 + 1) % 5)) d₀
    have hv5' : (revMap M).vertexDeg ((revMap M).vertOf d₁) = 5 := by
      rw [hdeg_eq d₁, vertOf_sigma_pow, hv5]
    have hp1 : ((revMap M).σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv5 _ 1 (by omega)]; congr 2; omega
    have hp3 : ((revMap M).σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv5 _ 3 (by omega)]; congr 2; omega
    exact forbid_row3 (revMap M) hP' hS' hφ3' hdeg5' hchord' hno' ihV' d₁ hv5'
      (by rw [hdeg_eq, hp1]; exact hj6) (by rw [hdeg_eq, hp3]; exact hi5)
  · -- `(j + 2) % 5 = i`: shift in `M` at `s = (j + 4) % 5`!
    let d₁ := (M.σ ^ ((j.1 + 4) % 5)) d₀
    have hv5' : M.vertexDeg (M.vertOf d₁) = 5 := by rw [vertOf_sigma_pow, hv5]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by
      rw [sigma_pow_shift M d₀ hv5]; congr 2; omega
    have hp3 : (M.σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by
      rw [sigma_pow_shift M d₀ hv5]; congr 2; omega
    exact forbid_row3 M hP hS hφ3 hdeg5 hchordless hno ihV d₁ hv5'
      (by rw [hp1]; exact hj6) (by rw [hp3]; exact hi5)

/-- **Forbidden Star 2 (`deg v = 6`):** No two nonconsecutive neighbors of a degree-6 vertex can have
degrees `(5, ≤ 6)`. -/
private lemma forbid_star_deg6 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv6 : M.vertexDeg (M.vertOf d₀) = 6) (i j : Fin 6)
    (hij : i ≠ j) (h1 : (i.1 + 1) % 6 ≠ j.1) (h2 : (j.1 + 1) % 6 ≠ i.1)
    (hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = 5)
    (hj6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₀))) ≤ 6) : False := by
  have hgap : (j.1 + 6 - i.1) % 6 = 2 ∨ (j.1 + 6 - i.1) % 6 = 3 ∨ (j.1 + 6 - i.1) % 6 = 4 := by
    have := Fin.val_ne_of_ne hij; omega
  rcases hgap with h2g | h3g | h4g
  · -- `(i + 2) % 6 = j`: reflect in `revMap M` at `s = (j + 1) % 6` → Row 2!
    obtain ⟨_, hP', hS', hφ3', hdeg5', hchord', hno', ihV'⟩ :=
      revMap_min_counterexample M hconn hP hS hφ3 hdeg5 hchordless hno ihV
    have hdeg_eq := (revMap_props M).2.2.2.2.2.2.2.1
    let d₁ := (M.σ ^ ((j.1 + 1) % 6)) d₀
    have hv6' : (revMap M).vertexDeg ((revMap M).vertOf d₁) = 6 := by
      rw [hdeg_eq d₁, vertOf_sigma_pow, hv6]
    have hp1 : ((revMap M).σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv6 _ 1 (by omega)]; congr 2; omega
    have hp3 : ((revMap M).σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv6 _ 3 (by omega)]; congr 2; omega
    exact forbid_row2 (revMap M) hP' hS' hφ3' hdeg5' hchord' hno' ihV' d₁ hv6'
      (by rw [hdeg_eq, hp1]; exact hj6) (by rw [hdeg_eq, hp3]; exact hi5)
  · -- `(i + 3) % 6 = j`: shift in `M` at `s = (i + 5) % 6` → Row 1!
    let d₁ := (M.σ ^ ((i.1 + 5) % 6)) d₀
    have hv6' : M.vertexDeg (M.vertOf d₁) = 6 := by rw [vertOf_sigma_pow, hv6]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ i.1) d₀ := by
      rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    have hp4 : (M.σ ^ 4) d₁ = (M.σ ^ j.1) d₀ := by
      rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    exact forbid_row1 M hP hS hφ3 hdeg5 hchordless hno ihV d₁ hv6'
      (by rw [hp1]; exact hi5) (by rw [hp4]; exact hj6)
  · -- `(j + 2) % 6 = i`: shift in `M` at `s = (j + 5) % 6` → Row 2!
    let d₁ := (M.σ ^ ((j.1 + 5) % 6)) d₀
    have hv6' : M.vertexDeg (M.vertOf d₁) = 6 := by rw [vertOf_sigma_pow, hv6]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ j.1) d₀ := by
      rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    have hp3 : (M.σ ^ 3) d₁ = (M.σ ^ i.1) d₀ := by
      rw [sigma_pow_shift M d₀ hv6]; congr 2; omega
    exact forbid_row2 M hP hS hφ3 hdeg5 hchordless hno ihV d₁ hv6'
      (by rw [hp1]; exact hj6) (by rw [hp3]; exact hi5)

/-- Any 3 pairwise nonconsecutive indices on `C_7` match `{(s+1)%7, (s+3)%7, (s+5)%7}` for some shift `s`. -/
private lemma fin7_indep3_shift : ∀ i j k : Fin 7,
    i ≠ j → (i.1 + 1) % 7 ≠ j.1 → (j.1 + 1) % 7 ≠ i.1 →
    i ≠ k → (i.1 + 1) % 7 ≠ k.1 → (k.1 + 1) % 7 ≠ i.1 →
    j ≠ k → (j.1 + 1) % 7 ≠ k.1 → (k.1 + 1) % 7 ≠ j.1 →
    ∃ s : Fin 7,
      ((s.1 + 1) % 7 = i.1 ∧ (s.1 + 3) % 7 = j.1 ∧ (s.1 + 5) % 7 = k.1) ∨
      ((s.1 + 1) % 7 = j.1 ∧ (s.1 + 3) % 7 = i.1 ∧ (s.1 + 5) % 7 = k.1) ∨
      ((s.1 + 1) % 7 = i.1 ∧ (s.1 + 3) % 7 = k.1 ∧ (s.1 + 5) % 7 = j.1) ∨
      ((s.1 + 1) % 7 = j.1 ∧ (s.1 + 3) % 7 = k.1 ∧ (s.1 + 5) % 7 = i.1) ∨
      ((s.1 + 1) % 7 = k.1 ∧ (s.1 + 3) % 7 = i.1 ∧ (s.1 + 5) % 7 = j.1) ∨
      ((s.1 + 1) % 7 = k.1 ∧ (s.1 + 3) % 7 = j.1 ∧ (s.1 + 5) % 7 = i.1) := by
  have hord : ∀ a b c : ℕ, a < b → b < c → c < 7 →
      (a + 1) % 7 ≠ b → (b + 1) % 7 ≠ c → (c + 1) % 7 ≠ a →
      ∃ s : Fin 7,
        ((s.1 + 1) % 7 = a ∧ (s.1 + 3) % 7 = b ∧ (s.1 + 5) % 7 = c) ∨
        ((s.1 + 1) % 7 = b ∧ (s.1 + 3) % 7 = c ∧ (s.1 + 5) % 7 = a) ∨
        ((s.1 + 1) % 7 = c ∧ (s.1 + 3) % 7 = a ∧ (s.1 + 5) % 7 = b) := by
    intro a b c hab hbc hc7 h1 h2 h3
    by_cases hba : b - a = 2 ∧ c - b = 2
    · exact ⟨⟨(a + 6) % 7, by omega⟩, Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
    · by_cases hcb : b - a = 3
      · exact ⟨⟨(b + 6) % 7, by omega⟩, Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)⟩
      · exact ⟨⟨(c + 6) % 7, by omega⟩, Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)⟩
  intro i j k hij hij1 hij2 hik hik1 hik2 hjk hjk1 hjk2
  have hne1 : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  have hne2 : i.1 ≠ k.1 := Fin.val_ne_of_ne hik
  have hne3 : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
  by_cases h1 : i.1 < j.1
  · by_cases h2 : j.1 < k.1
    · obtain ⟨s, hs⟩ := hord i.1 j.1 k.1 h1 h2 k.2 hij1 hjk1 hik2
      rcases hs with h | h | h
      · exact ⟨s, Or.inl h⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · by_cases h3 : i.1 < k.1
      · obtain ⟨s, hs⟩ := hord i.1 k.1 j.1 h3 (by omega) j.2 hik1 hjk2 hij2
        rcases hs with h | h | h
        · exact ⟨s, Or.inr (Or.inr (Or.inl h))⟩
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
        · exact ⟨s, Or.inr (Or.inl h)⟩
      · obtain ⟨s, hs⟩ := hord k.1 i.1 j.1 (by omega) h1 j.2 hik2 hij1 hjk1
        rcases hs with h | h | h
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
        · exact ⟨s, Or.inl h⟩
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  · by_cases h2 : i.1 < k.1
    · obtain ⟨s, hs⟩ := hord j.1 i.1 k.1 (by omega) h2 k.2 hij2 hik1 hjk2
      rcases hs with h | h | h
      · exact ⟨s, Or.inr (Or.inl h)⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · by_cases h3 : j.1 < k.1
      · obtain ⟨s, hs⟩ := hord j.1 k.1 i.1 h3 (by omega) i.2 hjk1 hik2 hij1
        rcases hs with h | h | h
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
        · exact ⟨s, Or.inl h⟩
      · obtain ⟨s, hs⟩ := hord k.1 j.1 i.1 (by omega) (by omega) i.2 hjk2 hij2 hik1
        rcases hs with h | h | h
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
        · exact ⟨s, Or.inr (Or.inl h)⟩
        · exact ⟨s, Or.inr (Or.inr (Or.inl h))⟩

/-- **Forbidden Star 3 (`deg v = 7`):** No three pairwise nonconsecutive neighbors of a degree-7
vertex can have degrees `(5, 5, ≤ 6)`. -/
private lemma forbid_star_deg7 {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph)
    (d₀ : D) (hv7 : M.vertexDeg (M.vertOf d₀) = 7) (i j k : Fin 7)
    (hij : i ≠ j) (hij1 : (i.1 + 1) % 7 ≠ j.1) (hij2 : (j.1 + 1) % 7 ≠ i.1)
    (hik : i ≠ k) (hik1 : (i.1 + 1) % 7 ≠ k.1) (hik2 : (k.1 + 1) % 7 ≠ i.1)
    (hjk : j ≠ k) (hjk1 : (j.1 + 1) % 7 ≠ k.1) (hjk2 : (k.1 + 1) % 7 ≠ j.1)
    (hi5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i.1) d₀))) = 5)
    (hj5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ j.1) d₀))) = 5)
    (hk6 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) ≤ 6) : False := by
  have hk_cases : M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 5 ∨
      M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 6 := by
    have := hdeg5 (M.vertOf (M.α ((M.σ ^ k.1) d₀))); omega
  obtain ⟨s, hs⟩ := fin7_indep3_shift i j k hij hij1 hij2 hik hik1 hik2 hjk hjk1 hjk2
  -- Helper: given a shift `s` with `(s+5)%7` of deg 5, `(s+1)%7` and `(s+3)%7` having `{5, ≤6}`, close via `forbid_row4`!
  have hdirect : ∀ (s : Fin 7),
      M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 5) % 7)) d₀))) = 5 →
      ((M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 1) % 7)) d₀))) = 5 ∧
        M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 3) % 7)) d₀))) ≤ 6) ∨
       (M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 1) % 7)) d₀))) = 6 ∧
        M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 3) % 7)) d₀))) = 5)) → False := by
    intro s h5 h12
    let d₁ := (M.σ ^ s.1) d₀
    have hv7' : M.vertexDeg (M.vertOf d₁) = 7 := by rw [vertOf_sigma_pow, hv7]
    have hp1 : (M.σ ^ 1) d₁ = (M.σ ^ ((s.1 + 1) % 7)) d₀ := sigma_pow_shift M d₀ hv7 s.1 1
    have hp3 : (M.σ ^ 3) d₁ = (M.σ ^ ((s.1 + 3) % 7)) d₀ := sigma_pow_shift M d₀ hv7 s.1 3
    have hp5 : (M.σ ^ 5) d₁ = (M.σ ^ ((s.1 + 5) % 7)) d₀ := sigma_pow_shift M d₀ hv7 s.1 5
    exact forbid_row4 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hv7'
      (by rw [hp5]; exact h5) (by rw [hp1, hp3]; exact h12)
  have hmirror : ∀ (s : Fin 7),
      M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 1) % 7)) d₀))) = 5 →
      M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 3) % 7)) d₀))) = 5 →
      M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 5) % 7)) d₀))) ≤ 6 → False := by
    intro s h1_5 h3_5 h5_6
    obtain ⟨hconn', hP', hS', hφ3', hdeg5', hchord', hno', ihV'⟩ :=
      revMap_min_counterexample M hconn hP hS hφ3 hdeg5 hchordless hno ihV
    have hdeg_eq := (revMap_props M).2.2.2.2.2.2.2.1
    let d₁ := (M.σ ^ ((s.1 + 6) % 7)) d₀
    have hv7' : (revMap M).vertexDeg ((revMap M).vertOf d₁) = 7 := by
      rw [hdeg_eq d₁, vertOf_sigma_pow, hv7]
    have hp1 : ((revMap M).σ ^ 1) d₁ = (M.σ ^ ((s.1 + 5) % 7)) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv7 _ 1 (by omega)]; congr 2; omega
    have hp3 : ((revMap M).σ ^ 3) d₁ = (M.σ ^ ((s.1 + 3) % 7)) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv7 _ 3 (by omega)]; congr 2; omega
    have hp5 : ((revMap M).σ ^ 5) d₁ = (M.σ ^ ((s.1 + 1) % 7)) d₀ := by
      rw [revMap_sigma_pow_shift M d₀ hv7 _ 5 (by omega)]; congr 2; omega
    have h5_cases : M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 5) % 7)) d₀))) = 5 ∨
        M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 5) % 7)) d₀))) = 6 := by
      have := hdeg5 (M.vertOf (M.α ((M.σ ^ ((s.1 + 5) % 7)) d₀))); omega
    refine forbid_row4 (revMap M) hconn' hP' hS' hφ3' hdeg5' hchord' hno' ihV' d₁ hv7'
      (by rw [hdeg_eq, hp5]; exact h1_5) ?_
    rcases h5_cases with h5eq5 | h5eq6
    · exact Or.inl ⟨by rw [hdeg_eq, hp1]; exact h5eq5,
        by rw [hdeg_eq, hp3]; change M.vertexDeg (M.vertOf (M.α ((M.σ ^ ((s.1 + 3) % 7)) d₀))) ≤ 6; omega⟩
    · exact Or.inr ⟨by rw [hdeg_eq, hp1]; exact h5eq6, by rw [hdeg_eq, hp3]; exact h3_5⟩
  rcases hs with ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩ | ⟨h1, h3, h5⟩
  · exact hmirror s (h1 ▸ hi5) (h3 ▸ hj5) (h5 ▸ hk6)
  · exact hmirror s (h1 ▸ hj5) (h3 ▸ hi5) (h5 ▸ hk6)
  · exact hdirect s (h5 ▸ hj5) (Or.inl ⟨h1 ▸ hi5, h3 ▸ hk6⟩)
  · exact hdirect s (h5 ▸ hi5) (Or.inl ⟨h1 ▸ hj5, h3 ▸ hk6⟩)
  · rcases hk_cases with hk5 | hk6e
    · exact hdirect s (h5 ▸ hj5) (Or.inl ⟨h1 ▸ hk5, by rw [h3, hi5]; omega⟩)
    · exact hdirect s (h5 ▸ hj5) (Or.inr ⟨h1 ▸ hk6e, h3 ▸ hi5⟩)
  · rcases hk_cases with hk5 | hk6e
    · exact hdirect s (h5 ▸ hi5) (Or.inl ⟨h1 ▸ hk5, by rw [h3, hj5]; omega⟩)
    · exact hdirect s (h5 ▸ hi5) (Or.inr ⟨h1 ▸ hk6e, h3 ▸ hj5⟩)

/-- **Discharging Bonus-Pair Predicate (§6.2):** `u` (`deg ≥ 7`) is the unique middle `7+`-neighbor
of a degree-5 vertex `v` whose 5-ring consists of `(7+, 7+, 7+, 5, 5)` centered at `u`. -/
private def IsBonusPair {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (u v : M.Vertex) : Prop :=
  M.vertexDeg v = 5 ∧ 7 ≤ M.vertexDeg u ∧
  ∃ d : D, M.vertOf d = v ∧ M.vertOf (M.α d) = u ∧
    7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d))) ∧
    7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) ∧
    M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d))) = 5 ∧
    M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d))) = 5

/-- **Pure-Integer Discharging Transfer (`× 24` scaling, §6.2):**
- `6+ → 5`: sends `6` (`1/4` before scaling);
- `IsBonusPair u v`: sends an extra `+6` (`+1/4`);
- `7+ → 6`: sends `3` (`1/8`). -/
private noncomputable def sendCharge {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (u v : M.Vertex) : ℤ :=
  if M.toSimpleGraph.Adj u v then
    (if 6 ≤ M.vertexDeg u ∧ M.vertexDeg v = 5 then 6 else 0) +
    (if IsBonusPair M u v then 6 else 0) +
    (if 7 ≤ M.vertexDeg u ∧ M.vertexDeg v = 6 then 3 else 0)
  else 0

set_option maxHeartbeats 800000 in
/-- **Zero-4CT Planar 2-Fold 9-Coloring Discharging Contradiction (§6.2):**
No minimal counterexample (connected simple planar triangulation with `δ ≥ 5`, chordless vertex
rings, and no forbidden stars 1–3) can exist, since `∑ ch_final = -288 < 0` yet `ch_final v ≥ 0`
for every vertex `v`! -/
private lemma min_counterexample_discharging_false {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3)
    (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d)
    (hdeg5 : ∀ v : M.Vertex, 5 ≤ M.vertexDeg v)
    (hchordless : ∀ (d₀ : D) (i j : Fin (M.vertexDeg (M.vertOf d₀))),
      i ≠ j → (i.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ j.1 →
      (j.1 + 1) % M.vertexDeg (M.vertOf d₀) ≠ i.1 →
      ¬ M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ i.1) d₀))) (M.vertOf (M.α ((M.σ ^ j.1) d₀))))
    (hno : ¬ HasTwoFoldNineColoring M.toSimpleGraph)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → HasTwoFoldNineColoring M'.toSimpleGraph) :
    False := by
  let ch0 (v : M.Vertex) : ℤ := 24 * ((M.vertexDeg v : ℤ) - 6)
  let finalCharge (v : M.Vertex) : ℤ :=
    ch0 v - (∑ w : M.Vertex, sendCharge M v w) + (∑ w : M.Vertex, sendCharge M w v)
  have hsum_ch0 : ∑ v : M.Vertex, ch0 v = -288 := by
    have he := M.euler_discharging_six hconn hP
    have hf0 : ∑ f : M.Face, (6 - 2 * (M.faceDeg f : ℤ)) = 0 :=
      Finset.sum_eq_zero fun f _ => by rw [hface3 f]; norm_num
    rw [hf0, add_zero] at he
    have hneg : ∑ v : M.Vertex, ch0 v = -24 * ∑ v : M.Vertex, (6 - (M.vertexDeg v : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp only [ch0]; ring
    rw [hneg, he]; norm_num
  have hcons : ∑ v : M.Vertex, finalCharge v = -288 := by
    have hswap : ∑ v : M.Vertex, finalCharge v = ∑ v : M.Vertex, ch0 v := by
      simp only [finalCharge, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun v w => sendCharge M w v)]
      ring
    exact hswap.trans hsum_ch0
  have hsend_nonneg : ∀ u w : M.Vertex, 0 ≤ sendCharge M u w := fun u w => by
    unfold sendCharge; split_ifs <;> omega
  -- Helper: sum of a function supported on `N(v)` equals the cyclic sum over `Fin (deg v)`.
  have hring_sum : ∀ (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (g : M.Vertex → ℤ),
      (∀ w, ¬ M.toSimpleGraph.Adj (M.vertOf d₀) w → g w = 0) →
      ∑ w : M.Vertex, g w = ∑ k : Fin m, g (M.vertOf (M.α ((M.σ ^ k.1) d₀))) := by
    intro d₀ m hm g hzero
    let N : Finset M.Vertex := Finset.univ.filter (fun w => M.toSimpleGraph.Adj (M.vertOf d₀) w)
    rw [← Finset.sum_subset (Finset.subset_univ N)
      (fun w _ hw => hzero w (fun ha => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩)))]
    symm
    refine Finset.sum_nbij (fun k : Fin m => M.vertOf (M.α ((M.σ ^ k.1) d₀))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k.1) d₀, orbit_pow_mem_vertOf M d₀ hm k, rfl⟩⟩
    · intro i _ j _ h
      exact orbit_pow_inj_of_deg M d₀ hm
        (hS.2 _ _ ((orbit_pow_mem_vertOf M d₀ hm i).trans (orbit_pow_mem_vertOf M d₀ hm j).symm) h)
    · intro w hw
      obtain ⟨k, hk⟩ := adj_iff_exists_ring_dart M hS d₀ hm w (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact ⟨k, Finset.mem_coe.mpr (Finset.mem_univ k), hk⟩
  -- Helper: both flanks of a bonus-pair neighbor `v` in `u`'s ring have degree `≥ 7`.
  have hbonus_flanks : ∀ (d₀ : D), IsBonusPair M (M.vertOf d₀) (M.vertOf (M.α d₀)) →
      7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d₀))) ∧
      7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d₀))) := by
    intro d₀ ⟨_, _, d, hdv, hdu, hσ, hσinv, _, _⟩
    have hd_eq : d = M.α d₀ := hS.2 d (M.α d₀) hdv (by rw [M.α_invol]; exact hdu)
    subst hd_eq
    have htri := tri_ring_step M hS hφ3 (M.α d₀)
    rw [M.α_invol] at htri
    exact ⟨htri.2.1.symm ▸ hσinv, htri.1.symm ▸ hσ⟩
  -- Helper: consecutive degree-5 neighbors on any vertex's ring force both outer flanks to have degree `≥ 7`.
  have hconsec5_flanks : ∀ (d₀ : D),
      M.vertexDeg (M.vertOf (M.α d₀)) = 5 →
      (M.vertexDeg (M.vertOf (M.α (M.σ d₀))) = 5 → 7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d₀)))) ∧
      (M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d₀))) = 5 → 7 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d₀)))) := by
    intro d₀ hU5
    have htri := tri_ring_step M hS hφ3 d₀
    have h4_eq : (M.σ ^ 4) (M.α d₀) = M.σ⁻¹ (M.α d₀) := sigma_pow_deg_sub_one M (M.α d₀) hU5 (by omega)
    have h1_u : M.vertOf (M.α ((M.σ ^ 1) (M.α d₀))) = M.vertOf (M.α (M.σ⁻¹ d₀)) := by simpa using htri.2.1
    have h4_u : M.vertOf (M.α ((M.σ ^ 4) (M.α d₀))) = M.vertOf (M.α (M.σ d₀)) := by rw [h4_eq]; exact htri.1
    constructor
    · intro hnext5
      by_contra hlt; push Not at hlt
      exact forbid_star_deg5 M hconn hP hS hφ3 hdeg5 hchordless hno ihV (M.α d₀) hU5 4 1
        (by decide) (by decide) (by decide)
        (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) (M.α d₀)))) = 5; rw [h4_u]; exact hnext5)
        (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) (M.α d₀)))) ≤ 6; rw [h1_u]; omega)
    · intro hprev5
      by_contra hlt; push Not at hlt
      exact forbid_star_deg5 M hconn hP hS hφ3 hdeg5 hchordless hno ihV (M.α d₀) hU5 1 4
        (by decide) (by decide) (by decide)
        (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) (M.α d₀)))) = 5; rw [h1_u]; exact hprev5)
        (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) (M.α d₀)))) ≤ 6; rw [h4_u]; omega)
  have hnonneg : ∀ v : M.Vertex, 0 ≤ finalCharge v := by
    intro v
    obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
    have hdv : M.vertOf d₀ = v := hd₀
    have hv5 : 5 ≤ M.vertexDeg v := hdeg5 v
    by_cases h5 : M.vertexDeg v = 5
    · -- Case 1: `deg v = 5`, `ch0 = -24`, sends `0`, receives `≥ 24`.
      have hch : ch0 v = -24 := by dsimp only [ch0]; omega
      have hout0 : ∑ w : M.Vertex, sendCharge M v w = 0 :=
        Finset.sum_eq_zero fun w _ => by
          unfold sendCharge
          have hnb : ¬ IsBonusPair M v w := fun h => by have := h.2.1; omega
          split_ifs <;> simp_all
      suffices hin : 24 ≤ ∑ w : M.Vertex, sendCharge M w v by
        dsimp only [finalCharge]; linarith
      have hadj_of_pow : ∀ (d₁ : D) (k : ℕ), M.vertOf d₁ = v →
          M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ k) d₁))) v := fun d₁ k hd1 =>
        ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k) d₁, (vertOf_sigma_pow M d₁ k).trans hd1, rfl⟩).symm
      have hrec6 : ∀ (d₁ : D) (k : ℕ), M.vertOf d₁ = v →
          6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k) d₁))) →
          6 ≤ sendCharge M (M.vertOf (M.α ((M.σ ^ k) d₁))) v := fun d₁ k hd1 h6 => by
        unfold sendCharge
        have ha := hadj_of_pow d₁ k hd1
        split_ifs <;> omega
      have hrec12 : ∀ (d₁ : D) (k : ℕ), M.vertOf d₁ = v →
          IsBonusPair M (M.vertOf (M.α ((M.σ ^ k) d₁))) v →
          12 ≤ sendCharge M (M.vertOf (M.α ((M.σ ^ k) d₁))) v := fun d₁ k hd1 hb => by
        unfold sendCharge
        have ha := hadj_of_pow d₁ k hd1
        have h7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k) d₁))) := hb.2.1
        split_ifs <;> omega
      have hsum_shift : ∀ d₁ : D, M.vertOf d₁ = v →
          ∑ w : M.Vertex, sendCharge M w v =
          ∑ k : Fin 5, sendCharge M (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v := fun d₁ hd1 =>
        hring_sum d₁ (by rw [hd1, h5]) (fun w => sendCharge M w v) (fun w hna => by
          unfold sendCharge; have hna' : ¬ M.toSimpleGraph.Adj w (M.vertOf d₁) := fun ha => hna ha.symm
          rw [hd1] at hna'; simp [hna'])
      by_cases hall6 : ∀ k : Fin 5, 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀)))
      · rw [hsum_shift d₀ hdv]
        have hle : ∑ _k : Fin 5, (6 : ℤ) ≤ ∑ k : Fin 5, sendCharge M (M.vertOf (M.α ((M.σ ^ k.1) d₀))) v :=
          Finset.sum_le_sum fun k _ => hrec6 d₀ k.1 hdv (hall6 k)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle; omega
      · push Not at hall6
        obtain ⟨i₀, hi₀⟩ := hall6
        have hi₀5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i₀.1) d₀))) = 5 := by
          have := hdeg5 (M.vertOf (M.α ((M.σ ^ i₀.1) d₀))); omega
        let d₁ := (M.σ ^ i₀.1) d₀
        have hd1v : M.vertOf d₁ = v := (vertOf_sigma_pow M d₀ i₀.1).trans hdv
        have hd1_5 : M.vertexDeg (M.vertOf d₁) = 5 := by rw [hd1v, h5]
        have h0_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))) = 5 := by simpa [d₁] using hi₀5
        have h2_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) := by
          by_contra hlt; push Not at hlt
          exact forbid_star_deg5 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_5 0 2
            (by decide) (by decide) (by decide) h0_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) ≤ 6; omega)
        have h3_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) := by
          by_contra hlt; push Not at hlt
          exact forbid_star_deg5 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_5 0 3
            (by decide) (by decide) (by decide) h0_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) ≤ 6; omega)
        have hfin5 : ∑ k : Fin 5, sendCharge M (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v =
            sendCharge M (M.vertOf (M.α ((M.σ ^ 0) d₁))) v +
            sendCharge M (M.vertOf (M.α ((M.σ ^ 1) d₁))) v +
            sendCharge M (M.vertOf (M.α ((M.σ ^ 2) d₁))) v +
            sendCharge M (M.vertOf (M.α ((M.σ ^ 3) d₁))) v +
            sendCharge M (M.vertOf (M.α ((M.σ ^ 4) d₁))) v := by
          rw [Fin.sum_univ_five]; rfl
        rw [hsum_shift d₁ hd1v, hfin5]
        by_cases h1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) = 5
        · have h4_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) := by
            by_contra hlt; push Not at hlt
            exact forbid_star_deg5 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_5 1 4
              (by decide) (by decide) (by decide) h1_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) ≤ 6; omega)
          have hb3 : IsBonusPair M (M.vertOf (M.α ((M.σ ^ 3) d₁))) v := by
            refine ⟨h5, h3_7, (M.σ ^ 3) d₁, (vertOf_sigma_pow M d₁ 3).trans hd1v, rfl, ?_, ?_, ?_, ?_⟩
            · have hσ3 : M.σ ((M.σ ^ 3) d₁) = (M.σ ^ 4) d₁ := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
              rw [hσ3]; exact h4_7
            · have hσi3 : M.σ⁻¹ ((M.σ ^ 3) d₁) = (M.σ ^ 2) d₁ := by
                rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, perm_inv_apply]
              rw [hσi3]; exact h2_7
            · have hp2 : (M.σ ^ 2) ((M.σ ^ 3) d₁) = (M.σ ^ 0) d₁ := by
                rw [sigma_pow_shift M d₁ hd1_5]
              rw [hp2]; exact h0_5
            · have hp3 : (M.σ ^ 3) ((M.σ ^ 3) d₁) = (M.σ ^ 1) d₁ := by
                rw [sigma_pow_shift M d₁ hd1_5]
              rw [hp3]; exact h1_5
          have c0 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 0) d₁))) v
          have c1 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 1) d₁))) v
          have c2 := hrec6 d₁ 2 hd1v (by omega)
          have c3 := hrec12 d₁ 3 hd1v hb3
          have c4 := hrec6 d₁ 4 hd1v (by omega)
          omega
        · by_cases h4_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) = 5
          · have h1_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) := by
              by_contra hlt; push Not at hlt
              exact forbid_star_deg5 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_5 4 1
                (by decide) (by decide) (by decide) h4_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) ≤ 6; omega)
            have hb2 : IsBonusPair M (M.vertOf (M.α ((M.σ ^ 2) d₁))) v := by
              refine ⟨h5, h2_7, (M.σ ^ 2) d₁, (vertOf_sigma_pow M d₁ 2).trans hd1v, rfl, ?_, ?_, ?_, ?_⟩
              · have hσ2 : M.σ ((M.σ ^ 2) d₁) = (M.σ ^ 3) d₁ := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
                rw [hσ2]; exact h3_7
              · have hσi2 : M.σ⁻¹ ((M.σ ^ 2) d₁) = (M.σ ^ 1) d₁ := by
                  rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, perm_inv_apply]
                rw [hσi2]; exact h1_7
              · have hp2 : (M.σ ^ 2) ((M.σ ^ 2) d₁) = (M.σ ^ 4) d₁ := by
                  rw [sigma_pow_shift M d₁ hd1_5]
                rw [hp2]; exact h4_5
              · have hp3 : (M.σ ^ 3) ((M.σ ^ 2) d₁) = (M.σ ^ 0) d₁ := by
                  rw [sigma_pow_shift M d₁ hd1_5]
                rw [hp3]; exact h0_5
            have c0 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 0) d₁))) v
            have c1 := hrec6 d₁ 1 hd1v (by omega)
            have c2 := hrec12 d₁ 2 hd1v hb2
            have c3 := hrec6 d₁ 3 hd1v (by omega)
            have c4 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 4) d₁))) v
            omega
          · have h1_6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) := by
              have := hdeg5 (M.vertOf (M.α ((M.σ ^ 1) d₁))); omega
            have h4_6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) := by
              have := hdeg5 (M.vertOf (M.α ((M.σ ^ 4) d₁))); omega
            have c0 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 0) d₁))) v
            have c1 := hrec6 d₁ 1 hd1v h1_6
            have c2 := hrec6 d₁ 2 hd1v (by omega)
            have c3 := hrec6 d₁ 3 hd1v (by omega)
            have c4 := hrec6 d₁ 4 hd1v h4_6
            omega
    · by_cases h6 : M.vertexDeg v = 6
      · -- Case 2: `deg v = 6`, `ch0 = 0`, sends `6` to each `5`-nbr, receives `3` from each `7+`-nbr.
        have hch : ch0 v = 0 := by dsimp only [ch0]; omega
        suffices hbal : ∑ w : M.Vertex, sendCharge M v w ≤ ∑ w : M.Vertex, sendCharge M w v by
          dsimp only [finalCharge]; linarith
        have hout_eq : ∀ w : M.Vertex, sendCharge M v w =
            if M.toSimpleGraph.Adj v w ∧ M.vertexDeg w = 5 then 6 else 0 := fun w => by
          unfold sendCharge
          have hnb : ¬ IsBonusPair M v w := fun h => by have := h.2.1; omega
          split_ifs <;> simp_all
        have hsum_out : ∀ d₁ : D, M.vertOf d₁ = v →
            ∑ w : M.Vertex, sendCharge M v w =
            ∑ k : Fin 6, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := fun d₁ hd1 =>
          hring_sum d₁ (by rw [hd1, h6]) (fun w => sendCharge M v w) (fun w hna => by
            rw [hout_eq]; rw [hd1] at hna; simp [hna])
        have hsum_in : ∀ d₁ : D, M.vertOf d₁ = v →
            ∑ w : M.Vertex, sendCharge M w v =
            ∑ k : Fin 6, sendCharge M (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v := fun d₁ hd1 =>
          hring_sum d₁ (by rw [hd1, h6]) (fun w => sendCharge M w v) (fun w hna => by
            unfold sendCharge; have hna' : ¬ M.toSimpleGraph.Adj w (M.vertOf d₁) := fun ha => hna ha.symm
            rw [hd1] at hna'; simp [hna'])
        have hrec3 : ∀ (d₁ : D) (k : ℕ), M.vertOf d₁ = v →
            7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k) d₁))) →
            3 ≤ sendCharge M (M.vertOf (M.α ((M.σ ^ k) d₁))) v := fun d₁ k hd1 h7 => by
          unfold sendCharge
          have ha : M.toSimpleGraph.Adj (M.vertOf (M.α ((M.σ ^ k) d₁))) v :=
            ((M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k) d₁, (vertOf_sigma_pow M d₁ k).trans hd1, rfl⟩).symm
          split_ifs <;> omega
        have hout_le6 : ∀ w : M.Vertex, sendCharge M v w ≤ 6 := fun w => by rw [hout_eq]; split_ifs <;> omega
        have hout_0 : ∀ w : M.Vertex, 6 ≤ M.vertexDeg w → sendCharge M v w = 0 := fun w hw => by
          rw [hout_eq]; split_ifs with h
          · omega
          · rfl
        by_cases hall6 : ∀ k : Fin 6, 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀)))
        · rw [hsum_out d₀ hdv]
          have hz : ∑ k : Fin 6, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 0 :=
            Finset.sum_eq_zero fun k _ => hout_0 _ (hall6 k)
          rw [hz]; exact Finset.sum_nonneg fun w _ => hsend_nonneg w v
        · push Not at hall6
          obtain ⟨i₀, hi₀⟩ := hall6
          have hi₀5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i₀.1) d₀))) = 5 := by
            have := hdeg5 (M.vertOf (M.α ((M.σ ^ i₀.1) d₀))); omega
          let d₁ := (M.σ ^ i₀.1) d₀
          have hd1v : M.vertOf d₁ = v := (vertOf_sigma_pow M d₀ i₀.1).trans hdv
          have hd1_6 : M.vertexDeg (M.vertOf d₁) = 6 := by rw [hd1v, h6]
          have h0_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))) = 5 := by simpa [d₁] using hi₀5
          have h2_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) := by
            by_contra hlt; push Not at hlt
            exact forbid_star_deg6 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_6 0 2
              (by decide) (by decide) (by decide) h0_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) ≤ 6; omega)
          have h3_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) := by
            by_contra hlt; push Not at hlt
            exact forbid_star_deg6 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_6 0 3
              (by decide) (by decide) (by decide) h0_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) ≤ 6; omega)
          have h4_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) := by
            by_contra hlt; push Not at hlt
            exact forbid_star_deg6 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_6 0 4
              (by decide) (by decide) (by decide) h0_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) ≤ 6; omega)
          have hfin6_out : ∑ k : Fin 6, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) =
              sendCharge M v (M.vertOf (M.α ((M.σ ^ 0) d₁))) +
              sendCharge M v (M.vertOf (M.α ((M.σ ^ 1) d₁))) +
              sendCharge M v (M.vertOf (M.α ((M.σ ^ 2) d₁))) +
              sendCharge M v (M.vertOf (M.α ((M.σ ^ 3) d₁))) +
              sendCharge M v (M.vertOf (M.α ((M.σ ^ 4) d₁))) +
              sendCharge M v (M.vertOf (M.α ((M.σ ^ 5) d₁))) := by
            rw [Fin.sum_univ_six]; rfl
          have hfin6_in : ∑ k : Fin 6, sendCharge M (M.vertOf (M.α ((M.σ ^ k.1) d₁))) v =
              sendCharge M (M.vertOf (M.α ((M.σ ^ 0) d₁))) v +
              sendCharge M (M.vertOf (M.α ((M.σ ^ 1) d₁))) v +
              sendCharge M (M.vertOf (M.α ((M.σ ^ 2) d₁))) v +
              sendCharge M (M.vertOf (M.α ((M.σ ^ 3) d₁))) v +
              sendCharge M (M.vertOf (M.α ((M.σ ^ 4) d₁))) v +
              sendCharge M (M.vertOf (M.α ((M.σ ^ 5) d₁))) v := by
            rw [Fin.sum_univ_six]; rfl
          rw [hsum_out d₁ hd1v, hsum_in d₁ hd1v, hfin6_out, hfin6_in]
          have o0 := hout_le6 (M.vertOf (M.α ((M.σ ^ 0) d₁)))
          have o2 := hout_0 _ (by omega : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))))
          have o3 := hout_0 _ (by omega : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))))
          have o4 := hout_0 _ (by omega : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))))
          have i0 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 0) d₁))) v
          have i2 := hrec3 d₁ 2 hd1v h2_7
          have i3 := hrec3 d₁ 3 hd1v h3_7
          have i4 := hrec3 d₁ 4 hd1v h4_7
          by_cases h1_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) = 5
          · have h5_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) := by
              by_contra hlt; push Not at hlt
              exact forbid_star_deg6 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_6 1 5
                (by decide) (by decide) (by decide) h1_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) ≤ 6; omega)
            have o1 := hout_le6 (M.vertOf (M.α ((M.σ ^ 1) d₁)))
            have o5 := hout_0 _ (by omega : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))))
            have i1 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 1) d₁))) v
            have i5 := hrec3 d₁ 5 hd1v h5_7
            omega
          · by_cases h5_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) = 5
            · have h1_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) := by
                by_contra hlt; push Not at hlt
                exact forbid_star_deg6 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_6 5 1
                  (by decide) (by decide) (by decide) h5_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) ≤ 6; omega)
              have o1 := hout_0 _ (by omega : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))))
              have o5 := hout_le6 (M.vertOf (M.α ((M.σ ^ 5) d₁)))
              have i1 := hrec3 d₁ 1 hd1v h1_7
              have i5 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 5) d₁))) v
              omega
            · have h1_6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 1) d₁))) := by
                have := hdeg5 (M.vertOf (M.α ((M.σ ^ 1) d₁))); omega
              have h5_6 : 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) := by
                have := hdeg5 (M.vertOf (M.α ((M.σ ^ 5) d₁))); omega
              have o1 := hout_0 _ h1_6
              have o5 := hout_0 _ h5_6
              have i1 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 1) d₁))) v
              have i5 := hsend_nonneg (M.vertOf (M.α ((M.σ ^ 5) d₁))) v
              omega
      · by_cases h7 : M.vertexDeg v = 7
        · -- Case 3: `deg v = 7`, `ch0 = 24`, receives `≥ 0`, prove `∑ sendCharge M v w ≤ 24`!
          have hch : ch0 v = 24 := by dsimp only [ch0]; omega
          have hin_nn : 0 ≤ ∑ w : M.Vertex, sendCharge M w v :=
            Finset.sum_nonneg fun w _ => hsend_nonneg w v
          suffices hout : ∑ w : M.Vertex, sendCharge M v w ≤ 24 by
            dsimp only [finalCharge]; linarith
          have hsum_out : ∀ d₁ : D, M.vertOf d₁ = v →
              ∑ w : M.Vertex, sendCharge M v w =
              ∑ k : Fin 7, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₁))) := fun d₁ hd1 =>
            hring_sum d₁ (by rw [hd1, h7]) (fun w => sendCharge M v w) (fun w hna => by
              unfold sendCharge; rw [hd1] at hna; simp [hna])
          have hout_0_of_ge7 : ∀ w : M.Vertex, 7 ≤ M.vertexDeg w → sendCharge M v w = 0 := fun w hw => by
            unfold sendCharge
            have hnb : ¬ IsBonusPair M v w := fun h => by have := h.1; omega
            split_ifs <;> simp_all
          have hout_le3_of_ge6 : ∀ w : M.Vertex, 6 ≤ M.vertexDeg w → sendCharge M v w ≤ 3 := fun w hw => by
            unfold sendCharge
            have hnb : ¬ IsBonusPair M v w := fun h => by have := h.1; omega
            split_ifs <;> simp_all
          have hout_le6_of_not_bonus : ∀ w : M.Vertex, ¬ IsBonusPair M v w → sendCharge M v w ≤ 6 := fun w hnb => by
            unfold sendCharge; split_ifs <;> simp_all
          have hout_le12 : ∀ w : M.Vertex, sendCharge M v w ≤ 12 := fun w => by
            unfold sendCharge; split_ifs <;> omega
          -- Golden triple lemma: for ANY dart `d` at `v` with `deg (u d) = 5`,
          -- `send(σ⁻¹ d) + send(d) + send(σ d) ≤ 12`!
          have htriple_le12 : ∀ d : D, M.vertOf d = v → M.vertexDeg (M.vertOf (M.α d)) = 5 →
              sendCharge M v (M.vertOf (M.α (M.σ⁻¹ d))) +
              sendCharge M v (M.vertOf (M.α d)) +
              sendCharge M v (M.vertOf (M.α (M.σ d))) ≤ 12 := by
            intro d hdv' hU5
            by_cases hb : IsBonusPair M v (M.vertOf (M.α d))
            · have hf := hbonus_flanks d (hdv'.symm ▸ hb)
              have s1 := hout_0_of_ge7 _ hf.2
              have s2 := hout_le12 (M.vertOf (M.α d))
              have s3 := hout_0_of_ge7 _ hf.1
              omega
            · have s2 := hout_le6_of_not_bonus _ hb
              by_cases hp5 : M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) = 5
              · have hs7 := (hconsec5_flanks d hU5).2 hp5
                have hnbp : ¬ IsBonusPair M v (M.vertOf (M.α (M.σ⁻¹ d))) := fun hbp => by
                  have hfp := hbonus_flanks (M.σ⁻¹ d) (by rwa [show M.vertOf (M.σ⁻¹ d) = v from
                    (M.vertOf_σ (M.σ⁻¹ d)).symm.trans (by rw [perm_apply_inv, hdv'])])
                  rw [perm_apply_inv] at hfp; omega
                have s1 := hout_le6_of_not_bonus _ hnbp
                have s3 := hout_0_of_ge7 _ hs7
                omega
              · by_cases hn5 : M.vertexDeg (M.vertOf (M.α (M.σ d))) = 5
                · have hp7 := (hconsec5_flanks d hU5).1 hn5
                  have hnbn : ¬ IsBonusPair M v (M.vertOf (M.α (M.σ d))) := fun hbn => by
                    have hfn := hbonus_flanks (M.σ d) (by rwa [M.vertOf_σ, hdv'])
                    rw [perm_inv_apply] at hfn; omega
                  have s1 := hout_0_of_ge7 _ hp7
                  have s3 := hout_le6_of_not_bonus _ hnbn
                  omega
                · have hp6 : 6 ≤ M.vertexDeg (M.vertOf (M.α (M.σ⁻¹ d))) := by
                    have := hdeg5 (M.vertOf (M.α (M.σ⁻¹ d))); omega
                  have hn6 : 6 ≤ M.vertexDeg (M.vertOf (M.α (M.σ d))) := by
                    have := hdeg5 (M.vertOf (M.α (M.σ d))); omega
                  have s1 := hout_le3_of_ge6 _ hp6
                  have s3 := hout_le3_of_ge6 _ hn6
                  omega
          by_cases hall6 : ∀ k : Fin 7, 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀)))
          · rw [hsum_out d₀ hdv]
            have hle : ∑ k : Fin 7, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) ≤ ∑ _k : Fin 7, (3 : ℤ) :=
              Finset.sum_le_sum fun k _ => hout_le3_of_ge6 _ (hall6 k)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle; omega
          · push Not at hall6
            obtain ⟨i₀, hi₀⟩ := hall6
            have hi₀5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ i₀.1) d₀))) = 5 := by
              have := hdeg5 (M.vertOf (M.α ((M.σ ^ i₀.1) d₀))); omega
            let d₁ := (M.σ ^ i₀.1) d₀
            have hd1v : M.vertOf d₁ = v := (vertOf_sigma_pow M d₀ i₀.1).trans hdv
            have hd1_7 : M.vertexDeg (M.vertOf d₁) = 7 := by rw [hd1v, h7]
            let s (k : Fin 7) : ℤ := sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₁)))
            have h0_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 0) d₁))) = 5 := by simpa [d₁] using hi₀5
            have htri_at : ∀ k : Fin 7, M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₁))) = 5 →
                s ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ + s k + s ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ ≤ 12 := by
              intro k hk5
              have h := htriple_le12 ((M.σ ^ k.1) d₁) ((vertOf_sigma_pow M d₁ k.1).trans hd1v) hk5
              have hprev : M.σ⁻¹ ((M.σ ^ k.1) d₁) = (M.σ ^ ((k.1 + 6) % 7)) d₁ := by
                have h6 : (M.σ ^ 6) ((M.σ ^ k.1) d₁) = M.σ⁻¹ ((M.σ ^ k.1) d₁) :=
                  sigma_pow_deg_sub_one M ((M.σ ^ k.1) d₁) (by rw [vertOf_sigma_pow, hd1_7]) (by omega)
                rw [← h6, sigma_pow_shift M d₁ hd1_7]
              have hnext : M.σ ((M.σ ^ k.1) d₁) = (M.σ ^ ((k.1 + 1) % 7)) d₁ := by
                have h1 : (M.σ ^ 1) ((M.σ ^ k.1) d₁) = (M.σ ^ ((k.1 + 1) % 7)) d₁ :=
                  sigma_pow_shift M d₁ hd1_7 k.1 1
                simpa using h1
              rw [hprev, hnext] at h; exact h
            have htri0 : s 6 + s 0 + s 1 ≤ 12 := htri_at 0 h0_5
            have hs_nn : ∀ k : Fin 7, 0 ≤ s k := fun k => hsend_nonneg v _
            have hsum_s : ∑ w : M.Vertex, sendCharge M v w = s 0 + s 1 + s 2 + s 3 + s 4 + s 5 + s 6 := by
              rw [hsum_out d₁ hd1v, Fin.sum_univ_seven]
            rw [hsum_s]
            by_cases h2_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) = 5
            · have h4_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) := by
                by_contra hlt; push Not at hlt
                exact forbid_star_deg7 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_7 0 2 4
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) h0_5 h2_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) ≤ 6; omega)
              have h5_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) := by
                by_contra hlt; push Not at hlt
                exact forbid_star_deg7 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_7 0 2 5
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) h0_5 h2_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) ≤ 6; omega)
              have htri2 : s 1 + s 2 + s 3 ≤ 12 := htri_at 2 h2_5
              have s4z : s 4 = 0 := hout_0_of_ge7 _ h4_7
              have s5z : s 5 = 0 := hout_0_of_ge7 _ h5_7
              have := hs_nn 1; omega
            · by_cases h3_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) = 5
              · have h5_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) := by
                  by_contra hlt; push Not at hlt
                  exact forbid_star_deg7 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_7 0 3 5
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) h0_5 h3_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) ≤ 6; omega)
                have htri3 : s 2 + s 3 + s 4 ≤ 12 := htri_at 3 h3_5
                have s5z : s 5 = 0 := hout_0_of_ge7 _ h5_7
                omega
              · by_cases h4_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))) = 5
                · have h2_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) := by
                    by_contra hlt; push Not at hlt
                    exact forbid_star_deg7 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_7 0 4 2
                      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) (by decide) h0_5 h4_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) ≤ 6; omega)
                  have htri4 : s 3 + s 4 + s 5 ≤ 12 := htri_at 4 h4_5
                  have s2z : s 2 = 0 := hout_0_of_ge7 _ h2_7
                  omega
                · by_cases h5_5 : M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))) = 5
                  · have h2_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) := by
                      by_contra hlt; push Not at hlt
                      exact forbid_star_deg7 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_7 0 5 2
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) h0_5 h5_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))) ≤ 6; omega)
                    have h3_7 : 7 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) := by
                      by_contra hlt; push Not at hlt
                      exact forbid_star_deg7 M hconn hP hS hφ3 hdeg5 hchordless hno ihV d₁ hd1_7 0 5 3
                        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) (by decide) (by decide) h0_5 h5_5 (by change M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))) ≤ 6; omega)
                    have htri5 : s 4 + s 5 + s 6 ≤ 12 := htri_at 5 h5_5
                    have s2z : s 2 = 0 := hout_0_of_ge7 _ h2_7
                    have s3z : s 3 = 0 := hout_0_of_ge7 _ h3_7
                    have := hs_nn 6; omega
                  · -- None of `{2, 3, 4, 5}` has degree 5 ⇒ each sends `≤ 3`, plus `s 6 + s 0 + s 1 ≤ 12`!
                    have s2le : s 2 ≤ 3 := hout_le3_of_ge6 _ (by change 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 2) d₁))); have := hdeg5 (M.vertOf (M.α ((M.σ ^ 2) d₁))); omega)
                    have s3le : s 3 ≤ 3 := hout_le3_of_ge6 _ (by change 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 3) d₁))); have := hdeg5 (M.vertOf (M.α ((M.σ ^ 3) d₁))); omega)
                    have s4le : s 4 ≤ 3 := hout_le3_of_ge6 _ (by change 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 4) d₁))); have := hdeg5 (M.vertOf (M.α ((M.σ ^ 4) d₁))); omega)
                    have s5le : s 5 ≤ 3 := hout_le3_of_ge6 _ (by change 6 ≤ M.vertexDeg (M.vertOf (M.α ((M.σ ^ 5) d₁))); have := hdeg5 (M.vertOf (M.α ((M.σ ^ 5) d₁))); omega)
                    omega
        · -- Case 4: `deg v ≥ 8`, `ch0 = 24 * (deg v - 6) ≥ 6 * deg v`, cyclic amortization!
          have hv8 : 8 ≤ M.vertexDeg v := by omega
          let m := M.vertexDeg v
          have hm : M.vertexDeg (M.vertOf d₀) = m := by rw [hdv]
          have hin_nn : 0 ≤ ∑ w : M.Vertex, sendCharge M w v :=
            Finset.sum_nonneg fun w _ => hsend_nonneg w v
          suffices hout : ∑ w : M.Vertex, sendCharge M v w ≤ 6 * (m : ℤ) by
            dsimp only [finalCharge, ch0]; change 0 ≤ 24 * ((m : ℤ) - 6) - _ + _; omega
          have hsum_out : ∑ w : M.Vertex, sendCharge M v w =
              ∑ k : Fin m, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) :=
            hring_sum d₀ hm (fun w => sendCharge M v w) (fun w hna => by
              unfold sendCharge; rw [hdv] at hna; simp [hna])
          rw [hsum_out]
          let bonus (k : Fin m) : ℤ := if IsBonusPair M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) then 6 else 0
          let prev : Fin m ≃ Fin m :=
            { toFun := fun k => ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
              invFun := fun k => ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
              left_inv := fun k => Fin.ext (by
                dsimp only
                by_cases hk0 : k.1 = 0
                · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
                    Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.mod_self]
                · have h1 : (k.1 + m - 1) % m = k.1 - 1 := by
                    have hsub : k.1 + m - 1 = (k.1 - 1) + m := by omega
                    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.2])
              right_inv := fun k => Fin.ext (by
                dsimp only
                by_cases hklast : k.1 + 1 = m
                · rw [hklast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]; omega
                · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m)]
                  have hsub : k.1 + 1 + m - 1 = k.1 + m := by omega
                  rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]) }
          have hsum_bonus : ∑ k : Fin m, bonus (prev k) = ∑ k : Fin m, bonus k :=
            Fintype.sum_equiv prev _ _ (fun _ => rfl)
          have hamort : ∑ k : Fin m, sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) =
              ∑ k : Fin m, (sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) - bonus k + bonus (prev k)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_bonus]; ring
          rw [hamort]
          have hpt : ∀ k : Fin m,
              sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) - bonus k + bonus (prev k) ≤ 6 := by
            intro k
            by_cases hbp : IsBonusPair M v (M.vertOf (M.α ((M.σ ^ (prev k).1) d₀)))
            · have hσ_prev : M.σ ((M.σ ^ (prev k).1) d₀) = (M.σ ^ k.1) d₀ := by
                have h1 := sigma_pow_shift M d₀ hm (prev k).1 1
                have hmod : ((prev k).1 + 1) % m = k.1 := congrArg Fin.val (prev.left_inv k)
                simpa [hmod] using h1
              have hfl := (hbonus_flanks ((M.σ ^ (prev k).1) d₀)
                (by rwa [(vertOf_sigma_pow M d₀ (prev k).1).trans hdv])).1
              rw [hσ_prev] at hfl
              have hsend0 : sendCharge M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) = 0 := by
                unfold sendCharge
                have hnb : ¬ IsBonusPair M v (M.vertOf (M.α ((M.σ ^ k.1) d₀))) := fun h => by have := h.1; omega
                split_ifs <;> simp_all
              have hbk0 : bonus k = 0 := by
                dsimp only [bonus]; split_ifs with h
                · exact False.elim (by have := h.1; omega)
                · rfl
              have hbp6 : bonus (prev k) = 6 := by simp only [bonus, hbp, ↓reduceIte]
              omega
            · have hbp0 : bonus (prev k) = 0 := by simp only [bonus, hbp, ↓reduceIte]
              dsimp only [bonus]; unfold sendCharge
              split_ifs <;> omega
          have hle := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpt k
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
          linarith
  have hsum_nn : 0 ≤ ∑ v : M.Vertex, finalCharge v := Finset.sum_nonneg fun v _ => hnonneg v
  linarith

/-- Core `Type`-universe proof of Cranston–Rabern zero-4CT two-fold 9-coloring on planar `CombMap`s. -/
private theorem planar_combMap_hasTwoFoldNineColoring_type0 :
    ∀ (nV : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.numVertices = nV → M.IsPlanarMap → HasTwoFoldNineColoring M.toSimpleGraph := by
  intro nV
  induction nV using Nat.strong_induction_on with
  | h nV ihV =>
    intro D _ _ M hnV hP
    by_cases hle4 : nV ≤ 4
    · -- Base case: `|V| ≤ 4`, assign disjoint 2-subsets `{2i, 2i+1} ⊆ Fin 9`!
      let e : M.Vertex ≃ Fin (Fintype.card M.Vertex) := Fintype.equivFin M.Vertex
      have hcard : Fintype.card M.Vertex ≤ 4 := by change M.numVertices ≤ 4; omega
      let f (v : M.Vertex) : Finset (Fin 9) :=
        {⟨2 * (e v).1, by omega⟩, ⟨2 * (e v).1 + 1, by omega⟩}
      refine ⟨f, fun v => Finset.card_pair (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
        fun u w hadj => Finset.disjoint_left.mpr fun c hu hw => ?_⟩
      have hne : (e u).1 ≠ (e w).1 := fun h => M.toSimpleGraph.ne_of_adj hadj (e.injective (Fin.ext h))
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with h | h <;> (have := congrArg Fin.val h; dsimp only at this; omega)
    · -- Inductive step `5 ≤ nV`: first simplify loops and parallel edges!
      obtain ⟨D₁, _, _, M₁, hP₁, hS₁, hV₁, hcol₁⟩ := simplify_planar_map (Fintype.card D) M rfl hP
      by_cases hlt : M₁.numVertices < nV
      · exact hcol₁ (ihV M₁.numVertices hlt M₁ rfl hP₁)
      · have hV₁_eq : M₁.numVertices = nV := by omega
        -- Inner strong induction on `gap = 3 * nV - M'.numEdges` over simple planar maps on `nV` vertices!
        suffices hinner : ∀ (gap : ℕ) {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
            M'.IsPlanarMap → M'.IsSimpleMap → M'.numVertices = nV →
            3 * nV - M'.numEdges = gap → HasTwoFoldNineColoring M'.toSimpleGraph by
          exact hcol₁ (hinner (3 * nV - M₁.numEdges) M₁ hP₁ hS₁ hV₁_eq rfl)
        intro gap
        induction gap using Nat.strong_induction_on with
        | h gap ihE =>
          intro D' _ _ M' hP' hS' hV' hgap
          by_contra hno
          have hE_le : M'.numEdges ≤ 3 * nV := hV' ▸ M'.simple_planar_numEdges_le_three_mul hP' hS'
          obtain ⟨hconn, hface3, hφ3, hdeg5, hchordless⟩ :=
            min_counterexample_structure M' hP' hS' (by omega) hno
              (fun M'' hP'' hlt' => ihV M''.numVertices (hV' ▸ hlt') M'' rfl hP'')
              (fun M'' hP'' hS'' hV'' hElt => by
                have hE''_le : M''.numEdges ≤ 3 * nV :=
                  (hV''.trans hV') ▸ M''.simple_planar_numEdges_le_three_mul hP'' hS''
                exact ihE (3 * nV - M''.numEdges) (by omega) M'' hP'' hS'' (hV''.trans hV') rfl)
          exact min_counterexample_discharging_false M' hconn hP' hS' hface3 hφ3 hdeg5 hchordless hno
            (fun M'' hP'' hlt' => ihV M''.numVertices (hV' ▸ hlt') M'' rfl hP'')

/-- **Zero-4CT Cranston–Rabern Two-Fold 9-Coloring Theorem on Finite Planar `CombMap`s (Astra #129 §6.1–6.2):**
Every finite planar combinatorial map `M` has a two-fold 9-coloring of its underlying simple
graph `M.toSimpleGraph`, proved purely algebraically via `PlanarDuality` and `MapContraction`
with **zero Four-Color Theorem assumptions**! -/
theorem planar_combMap_hasTwoFoldNineColoring {D : Type*} [Fintype D] [DecidableEq D]
    (M : PlanarDuality.CombMap D) (hP : M.IsPlanarMap) :
    HasTwoFoldNineColoring M.toSimpleGraph := by
  let e : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  have hinv := combMapTransport_invariants M e
  exact hinv.2.2.2.2.2.2.mp
    (planar_combMap_hasTwoFoldNineColoring_type0 _ (combMapTransport M e) rfl (hinv.2.2.2.2.1.mpr hP))

/-- **Theorem 5 (HEADLINE — Unconditional Zero-4CT Planar Arbitrary-Digons `v_QK ≤ 7/12`, Astra #129 §6):**
For EVERY finite loopless digraph `G` (arbitrary digons, unbounded degrees!) whose underlying
simple graph embeds into a finite simple planar combinatorial map `M : PlanarDuality.CombMap Dart`
(with ZERO Four-Color Theorem assumptions!):
1. `HasKPCoverProb (covToHR G) Finset.univ (5 / 12 : ℝ)`,
2. `G.HasCovGe (5 / 12 : ℝ)` and `(5 / 12 : ℝ) ≤ G.gammaCov`,
3. Whenever `G` is sink-free:
   - `HasQKLoadLe (covToHR G) (7 / 12 : ℝ)`,
   - `12 * G.q2 ≤ 7 * Fintype.card M.Vertex`,
   - weighted QK bound: `∀ w ≥ 0, ∃ Q, (covToHR G).IsQuasiKernel 2 Q ∧ 12 * ∑ v ∈ Q, w v ≤ 7 * ∑ v, w v`,
   - `DPCG.vQK (covToDPCG G) 2 ≤ 7 / 12` (strictly improving `3 / 5`!). -/
theorem planar_digons_es_qk_seven_twelfths {Dart : Type*} [Fintype Dart] [DecidableEq Dart]
    (M : PlanarDuality.CombMap Dart) (hP : M.IsPlanarMap) (_hS : M.IsSimpleMap)
    (G : Coverage.Digraph M.Vertex)
    (hsub : ∀ u v : M.Vertex, G.adj u v → M.toSimpleGraph.Adj u v) :
    HasKPCoverProb (covToHR G) Finset.univ (5 / 12 : ℝ) ∧
    G.HasCovGe (5 / 12 : ℝ) ∧
    (5 / 12 : ℝ) ≤ G.gammaCov ∧
    (G.SinkFree →
      HasQKLoadLe (covToHR G) (7 / 12 : ℝ) ∧
      12 * G.q2 ≤ 7 * Fintype.card M.Vertex ∧
      (∀ w : M.Vertex → ℝ, (∀ v : M.Vertex, 0 ≤ w v) →
        ∃ Q : Finset M.Vertex, (covToHR G).IsQuasiKernel 2 Q ∧
          12 * ∑ v ∈ Q, w v ≤ 7 * ∑ v : M.Vertex, w v) ∧
      (∀ [Nonempty M.Vertex] [DecidableRel (covToDPCG G).adj]
        [Fintype (DPCG.QKSet (covToDPCG G) 2)] [Nonempty (DPCG.QKSet (covToDPCG G) 2)],
        DPCG.vQK (covToDPCG G) 2 ≤ 7 / 12)) := by
  have hcolM : HasTwoFoldNineColoring M.toSimpleGraph :=
    planar_combMap_hasTwoFoldNineColoring M hP
  have hcolG : HasTwoFoldNineColoring (undirSimpleGraph (covToHR G)) :=
    hasTwoFoldNineColoring_of_hom
      ⟨id, fun {u v} huv => huv.elim (hsub u v) (fun h => (hsub v u h).symm)⟩ hcolM
  obtain ⟨hkp, hcov_all, hsf_all⟩ := twoFoldNineColorable_es_qk_seven_twelfths (covToHR G) hcolG
  have hG_cov : hrToCov (covToHR G) = G := by cases G; rfl
  have hcov_G : G.HasCovGe (5 / 12 : ℝ) ∧ (5 / 12 : ℝ) ≤ G.gammaCov := by
    have h := @hcov_all inferInstance
    rwa [hG_cov] at h
  refine ⟨hkp, hcov_G.1, hcov_G.2, fun hsf => ?_⟩
  obtain ⟨hload, hq2, hw, _⟩ := hsf_all hsf
  refine ⟨hload, ?_, hw, ?_⟩
  · have h := @hq2 inferInstance
    rwa [hG_cov] at h
  · intro _ _ _ _
    exact dpcg_vQK_le_of_hr_probDist (covToDPCG G) hload

end PlanarTwoFoldNine

end DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar

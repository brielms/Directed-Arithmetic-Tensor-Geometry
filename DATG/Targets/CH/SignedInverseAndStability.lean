/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.SignedSupport
import DATG.Core.MeasuredStability
import DATG.Core.GaloisResidual
import DATG.Core.DPCG
import DATG.Core.DirectedConnectivity
import DATG.Targets.CH
import Mathlib.Tactic

/-!
# DATG.Targets.CH.SignedInverseAndStability — `CH(q)` Amplification, Signed-Inverse Rigidity, Replacement-LP Block-Cactus Closure, Cyclic-Interval Cleanup Exclusion, & Residual Fixed-Point Refutation

Target instantiation of the sovereign Core engines `DATG.Core.SignedSupport` (#21 + #23) and
`DATG.Core.MeasuredStability` (#22) (coupled with `DATG.Core.GaloisResidual`, `DATG.Core.DPCG`,
and `DATG.Targets.CH`) for the all-`q` Caccetta–Häggkvist Conjecture (`CH(q)`):

1. **Block 1 — Amplification Equivalence (`Astra #118 Theorem A1`, all `q ≥ 2`):**
   - Cyclic-interval fiber blow-up `intervalBlowup G q a` preserving `QFree q`
     (`lex_qFree`, `intervalBlowup_qFree`).
   - Exact equivalence `ch_amplification_equivalence`: universal unweighted `CH(q)` ↔ universal
     additive-`C` degree bound ↔ universal sublinear `o(n)` degree bound ↔ universal weighted `CH(q)`.
2. **Block 2 — Matrix-Positivity Equivalence, Trace-Deficit, `CH(2)`, & `q = 3` SNC Separation
   (`Astra #118 Theorem A2` + `Neon #36 Theorems 1A–1B`):**
   - `chLoadMat D q = I + q • A` and `chSignedMat D q = I + q • A - J`.
   - `ch_iff_no_inv_nonneg`: universal `CH(q)` holds iff no finite `QFree(q)` digraph has
     invertible `chSignedMat D q` with entrywise nonnegative inverse.
   - `ch_minimal_failure_properties`: invertibility, strict off-diagonal inverse positivity,
     simultaneous positive primal/dual equations, bilateral open-neighborhood antichains, and
     arc-minimal edge bound `|E| ≤ n + T - tr(B)`.
   - `ch_loadMat_det_mod_q_eq_one`, `ch_trace_deficit_identities`, and the linear-algebra proof
     of `CH(2)` (`ch_q2_via_trace_deficit`).
   - `ch3_minimal_failure_snc_separation`: `2 ≤ ∑ i, |v i - u i|`, bilateral SNC(3) reverse-load
     gaps, and `2 < T` on every minimal `CH(3)` failure.
3. **Block 3 — Universal Mod-`q` Order & Gordan Exact-Load Rigidity (`Neon #36 Theorems 3A–3B`):**
   - `exact_load_mod_q_order`: `M w = w(V) 1` (`w(V) ≠ 0`) forces `|V| ≡ 1 [MOD q]` and every
     coordinate strictly nonzero (`w v ≠ 0`), unconditionally eliminating all `n ≢ 1 (mod q)`
     (including 9-vertex graphs at `q = 3`).
   - `zero_slack_strict_violation` & `exact_load_gordan_rigidity`: any strictly positive
     nonnegative-slack witness with one strict row yields a strict weighted failure; exact
     extremizers satisfy `|V| ≡ 1 [MOD q]`, `p = (Mᵀ)⁻¹ 1 > 0`, strong connectivity, `QFree(q)`
     arc-saturation, and bilateral antichains.
4. **Block 4 — Weight-Universal Reducible Shores, Cut-Vertex Dichotomy, 1-Sum/Block-Cactus
   Closure, Degree-1 Rigidity, & Bilateral Cut-Flow (`Neon #36 Theorems 2B–2D`):**
   - `weight_universal_reducible_shore_iff`: exact characterization of common-successor shores.
   - `minimal_failure_cutVertex_dichotomy`, `minimal_failure_no_oneSum`,
     `oneSum_weighted_ch_closure`, and `blockCactus_weighted_ch_closure`: exact weighted `CH(q)`
     is closed under arbitrary 1-sums and block-cactus gluing (a genuinely non-VT exact class).
   - `minimal_failure_degree_one_rigidity` and `bilateral_cutFlow_conservation`.
5. **Block 5 — Cyclic-Interval Cleanup Exclusion & Sharp `ε ≥ 0` Antipodal Elimination at
   `q = 3, m = 4` (`Astra #118 Theorem A3` + `Neon #36 Theorem 3C`):**
   - `ch_minimal_failure_excludes_interval_cores` &
     `ch_minimal_failure_excludes_interval_edit_partition`.
   - `ch3_no_purely_antipodal_uncovered` (sharp `ε ≥ 0`, no hypothesis (4)) &
     `ch3_minimal_failure_no_purely_antipodal_uncovered`.
6. **Block 6 — Exact `C₁₃` & All-`q` Circulant Refutation of Universal Fixed-Point Residual
   Extraction (`Astra #118 Proposition B1`):**
   - `allQ_circulant_fixed_point_residual_refutation` (`q ≥ 3, n = 4 q + 1`) and concrete
     `c13_fixed_point_residual_refutation` (`q = 3, n = 13`, `G = C₁₃`, `H = Circ₁₃(1, 3, 4)`):
     exact Left-Galois fixed point `F_G(H) = H` with `b_2(R_i) + b_3(R_i) = 3 < 4 = 2 * b_1(R_i)`
     at EVERY vertex `i : Fin 13`.
-/

namespace DATG.Targets.CH.SignedInverseAndStability

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.SignedSupport
open DATG.Core.MeasuredStability

/-! ## Shared Primitives: Universal `CH(q)`, Weighted `CH(q)`, & Signed Load Matrices -/

section SharedPrimitives

variable {V : Type*}

/-- Universal unweighted Caccetta–Häggkvist conjecture at girth cutoff `q`: every nonempty finite
`QFree(q)` digraph has a vertex satisfying `q * d^+(x) + 1 ≤ |V|`. -/
def UniversalCH (q : ℕ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → GaloisResidual.QFree D q →
    ∃ x : Fin n, q * (outNbhd D x).card + 1 ≤ n

/-- Universal additive-constant degree relaxation of `CH(q)`: there exists `C : ℝ` such that every
nonempty finite `QFree(q)` digraph has a vertex with `q * d^+(x) ≤ |V| + q * C`. -/
def UniversalCHAdditiveError (q : ℕ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → GaloisResidual.QFree D q →
    ∃ x : Fin n, (q : ℝ) * ((outNbhd D x).card : ℝ) ≤ (n : ℝ) + (q : ℝ) * C

/-- Universal sublinear `o(n)` degree relaxation of `CH(q)`. -/
def UniversalCHSublinearError (q : ℕ) : Prop :=
  ∃ f : ℕ → ℝ, (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ ε * (n : ℝ)) ∧
    ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → GaloisResidual.QFree D q →
      ∃ x : Fin n, (q : ℝ) * ((outNbhd D x).card : ℝ) ≤ (n : ℝ) + f n

/-- Weighted `CH(q)` on a single finite digraph `D`: for every nonnegative vertex weight `w ≥ 0`,
some vertex `x` satisfies `w x + q * w(O_x) ≤ w(V)`. -/
def WeightedCH [Fintype V] (D : Digraph V) (q : ℕ) : Prop :=
  ∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
    ∃ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≤ mass w Finset.univ

/-- Hereditary weighted `CH(q)` on `D`: every nonempty induced subdigraph of `D` satisfies
`WeightedCH · q`. -/
def HereditaryWeightedCH [Fintype V] (D : Digraph V) (q : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → WeightedCH (D.induce S) q

/-- Universal weighted `CH(q)` across all nonempty finite `QFree(q)` digraphs. -/
def UniversalWeightedCH (q : ℕ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), 0 < n → GaloisResidual.QFree D q → WeightedCH D q

/-- Integer adjacency matrix `A` of `D`: `A i j = 1` iff `D.adj i j`. -/
noncomputable def adjMatInt (D : Digraph V) : Matrix V V ℤ :=
  Matrix.of fun i j => if D.adj i j then 1 else 0

/-- Real adjacency matrix `A` of `D`: `A i j = 1` iff `D.adj i j`. -/
noncomputable def adjMat (D : Digraph V) : Matrix V V ℝ :=
  Matrix.of fun i j => if D.adj i j then 1 else 0

/-- Integer `CH(q)` load matrix `M_ℤ = I + q • A`. -/
noncomputable def chLoadMatInt [DecidableEq V] (D : Digraph V) (q : ℕ) : Matrix V V ℤ :=
  (1 : Matrix V V ℤ) + (q : ℤ) • adjMatInt D

/-- Real `CH(q)` load matrix `M = I + q • A`. -/
noncomputable def chLoadMat [DecidableEq V] (D : Digraph V) (q : ℕ) : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) + (q : ℝ) • adjMat D

/-- Integer signed `CH(q)` matrix `N_ℤ = I + q • A - J`. -/
noncomputable def chSignedMatInt [DecidableEq V] (D : Digraph V) (q : ℕ) : Matrix V V ℤ :=
  chLoadMatInt D q - allOnes

/-- Real signed `CH(q)` matrix `N = I + q • A - J`. -/
noncomputable def chSignedMat [DecidableEq V] (D : Digraph V) (q : ℕ) : Matrix V V ℝ :=
  chLoadMat D q - allOnes

lemma adjMat_apply (D : Digraph V) (i j : V) :
    adjMat D i j = if D.adj i j then 1 else 0 := rfl

lemma adjMat_diag (D : Digraph V) (i : V) : adjMat D i i = 0 := by
  simp [adjMat, D.loopless i]

lemma adjMat_nonneg (D : Digraph V) (i j : V) : 0 ≤ adjMat D i j := by
  simp only [adjMat, Matrix.of_apply]
  split_ifs <;> norm_num

lemma adjMat_bin (D : Digraph V) (i j : V) : adjMat D i j = 0 ∨ adjMat D i j = 1 := by
  simp only [adjMat, Matrix.of_apply]
  split_ifs <;> simp

lemma adjMat_transpose_eq_op (D : Digraph V) : (adjMat D)ᵀ = adjMat D.op := by
  ext i j
  rfl

lemma chLoadMat_map_int [DecidableEq V] (D : Digraph V) (q : ℕ) :
    (chLoadMatInt D q).map (Int.cast : ℤ → ℝ) = chLoadMat D q := by
  ext i j
  simp only [chLoadMatInt, chLoadMat, adjMatInt, adjMat, Matrix.map_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  split_ifs <;> simp

lemma chSignedMat_map_int [DecidableEq V] (D : Digraph V) (q : ℕ) :
    (chSignedMatInt D q).map (Int.cast : ℤ → ℝ) = chSignedMat D q := by
  ext i j
  simp only [chSignedMatInt, chSignedMat, chLoadMatInt, chLoadMat, adjMatInt, adjMat,
    Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, allOnes_apply, smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_one, Int.cast_natCast]
  split_ifs <;> simp

lemma chLoadMat_nonneg [DecidableEq V] (D : Digraph V) (q : ℕ) (i j : V) :
    0 ≤ chLoadMat D q i j := by
  simp only [chLoadMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ (q : ℝ) * adjMat D i j := mul_nonneg (Nat.cast_nonneg q) (adjMat_nonneg D i j)
  linarith

lemma chLoadMat_diag [DecidableEq V] (D : Digraph V) (q : ℕ) (i : V) :
    chLoadMat D q i i = 1 := by
  simp [chLoadMat, adjMat_diag]

lemma chLoadMat_transpose_eq_op [DecidableEq V] (D : Digraph V) (q : ℕ) :
    (chLoadMat D q)ᵀ = chLoadMat D.op q := by
  ext i j
  simp only [Matrix.transpose_apply, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, Digraph.op, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp [D.loopless i]
  · have hji : j ≠ i := Ne.symm hij
    by_cases ha : D.adj j i <;> simp [hij, hji, ha]

lemma chSignedMat_transpose_eq_op [DecidableEq V] (D : Digraph V) (q : ℕ) :
    (chSignedMat D q)ᵀ = chSignedMat D.op q := by
  rw [chSignedMat, Matrix.transpose_sub, chLoadMat_transpose_eq_op, allOnes_transpose, chSignedMat]

lemma chLoadMat_mulVec [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ) (w : V → ℝ) (i : V) :
    (chLoadMat D q *ᵥ w) i = w i + (q : ℝ) * mass w (outNbhd D i) := by
  simp only [chLoadMat, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  simp only [Matrix.mulVec, dotProduct, adjMat, Matrix.of_apply, mass]
  have hfilt : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
    ext j; simp [mem_outNbhd]
  rw [hfilt, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma chLoadMat_transpose_mulVec [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ)
    (w : V → ℝ) (i : V) :
    ((chLoadMat D q)ᵀ *ᵥ w) i = w i + (q : ℝ) * mass w (inNbhd D i) := by
  rw [chLoadMat_transpose_eq_op, chLoadMat_mulVec]
  rfl

lemma chSignedMat_mulVec [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ) (w : V → ℝ) (i : V) :
    (chSignedMat D q *ᵥ w) i = w i + (q : ℝ) * mass w (outNbhd D i) - mass w Finset.univ := by
  rw [chSignedMat, sub_allOnes_mulVec, chLoadMat_mulVec]
  rfl

lemma chSignedMat_transpose_mulVec [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ)
    (w : V → ℝ) (i : V) :
    ((chSignedMat D q)ᵀ *ᵥ w) i = w i + (q : ℝ) * mass w (inNbhd D i) - mass w Finset.univ := by
  rw [chSignedMat_transpose_eq_op, chSignedMat_mulVec]
  rfl

lemma chLoadMat_principalSub [DecidableEq V] (D : Digraph V) (q : ℕ) (S : Finset V) :
    principalSub (chLoadMat D q) S = chLoadMat (D.induce S) q := by
  ext i j
  simp only [principalSub, Matrix.submatrix_apply, chLoadMat, adjMat, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Digraph.induce, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp [D.loopless i.1]
  · have h' : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
    by_cases ha : D.adj i.1 j.1 <;> simp [h, h', ha]

lemma chSignedMat_principalSub [DecidableEq V] (D : Digraph V) (q : ℕ) (S : Finset V) :
    principalSub (chSignedMat D q) S = chSignedMat (D.induce S) q := by
  rw [chSignedMat, principalSub_sub, chLoadMat_principalSub, principalSub_allOnes, chSignedMat]

lemma chLoadMat_submatrix_equiv {W : Type*} [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (q : ℕ) (e : W ≃ V) :
    (chLoadMat D q).submatrix e e = chLoadMat (D.comap e) q := by
  ext i j
  simp only [Matrix.submatrix_apply, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, Digraph.comap, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp [D.loopless (e i)]
  · have h' : e i ≠ e j := fun hv => h (e.injective hv)
    by_cases ha : D.adj (e i) (e j) <;> simp [h, h', ha]

lemma chSignedMat_submatrix_equiv {W : Type*} [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (q : ℕ) (e : W ≃ V) :
    (chSignedMat D q).submatrix e e = chSignedMat (D.comap e) q := by
  rw [chSignedMat, chSignedMat, ← chLoadMat_submatrix_equiv]
  rfl

lemma not_weightedCH_iff_hasStrictPosWitness [Fintype V] [DecidableEq V]
    (D : Digraph V) (q : ℕ) :
    ¬ WeightedCH D q ↔ HasStrictPosWitness (chSignedMat D q) := by
  rw [chSignedMat, hasStrictPosWitness_sub_allOnes_iff]
  unfold WeightedCH
  push Not
  constructor
  · rintro ⟨w, hw0, hlt⟩
    refine ⟨w, hw0, fun i => ?_⟩
    rw [chLoadMat_mulVec]
    exact hlt i
  · rintro ⟨w, hw0, hlt⟩
    refine ⟨w, hw0, fun i => ?_⟩
    have hi := hlt i
    rw [chLoadMat_mulVec] at hi
    exact hi

lemma weightedCH_comap_iff {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (D : Digraph V) (e : W ≃ V) (q : ℕ) :
    WeightedCH (D.comap e) q ↔ WeightedCH D q := by
  rw [← not_iff_not, not_weightedCH_iff_hasStrictPosWitness, not_weightedCH_iff_hasStrictPosWitness,
    ← chSignedMat_submatrix_equiv, hasStrictPosWitness_reindex]

lemma qFree_op_iff (D : Digraph V) (q : ℕ) :
    GaloisResidual.QFree D.op q ↔ GaloisResidual.QFree D q := by
  have hrev : ∀ {G : Digraph V} {k : ℕ} {u v : V}, ReachIn G k u v → ReachIn G.op k v u := by
    intro G k
    induction k with
    | zero => intro u v h; exact h.symm
    | succ k ih =>
      intro u v ⟨w, huw, hwv⟩
      exact reachIn_trans (ih hwv) ⟨u, huw, rfl⟩
  constructor
  · intro hQ m hm1 hmq ⟨v, hcyc⟩
    exact hQ m hm1 hmq ⟨v, hrev hcyc⟩
  · intro hQ m hm1 hmq ⟨v, hcyc⟩
    exact hQ m hm1 hmq ⟨v, hrev (G := D.op) hcyc⟩

lemma qFree_induce' (D : Digraph V) (S : Finset V) {q : ℕ} (hQ : GaloisResidual.QFree D q) :
    GaloisResidual.QFree (D.induce S) q := by
  have hlift : ∀ {k : ℕ} {u v : {x : V // x ∈ S}},
      ReachIn (D.induce S) k u v → ReachIn D k u.1 v.1 := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg Subtype.val h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨w.1, huw, ih hwv⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨v.1, hlift hcyc⟩

lemma qFree_comap' {W : Type*} (D : Digraph V) (e : W ≃ V) {q : ℕ}
    (hQ : GaloisResidual.QFree D q) :
    GaloisResidual.QFree (D.comap e) q := by
  have hlift : ∀ {k : ℕ} {u v : W}, ReachIn (D.comap e) k u v → ReachIn D k (e u) (e v) := by
    intro k
    induction k with
    | zero => intro u v h; exact congrArg e h
    | succ k ih => rintro u v ⟨w, huw, hwv⟩; exact ⟨e w, huw, ih hwv⟩
  intro m hm1 hmq ⟨v, hcyc⟩
  exact hQ m hm1 hmq ⟨e v, hlift hcyc⟩

lemma outNbhd_induce_mass [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V)
    (w : V → ℝ) (u : {x : V // x ∈ S}) :
    mass (fun x : {x : V // x ∈ S} => w x.1) (outNbhd (D.induce S) u) =
      mass w (outNbhd D u.1 ∩ S) := by
  unfold mass
  refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    exact Finset.mem_inter.2
      ⟨(mem_outNbhd (D := D)).2 ((mem_outNbhd (D := D.induce S)).1 hy), y.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hyO, hyS⟩
    exact ⟨⟨y, hyS⟩, (mem_outNbhd (D := D.induce S)).2 ((mem_outNbhd (D := D)).1 hyO), rfl⟩

lemma mass_univ_induce [Fintype V] [DecidableEq V] (S : Finset V) (w : V → ℝ) :
    mass (fun x : {x : V // x ∈ S} => w x.1) Finset.univ = mass w S := by
  unfold mass
  rw [Finset.univ_eq_attach, Finset.sum_attach S w]

lemma weightedCH_induce_iff [Fintype V] [DecidableEq V] (D : Digraph V) (S : Finset V) (q : ℕ) :
    WeightedCH (D.induce S) q ↔
      ∀ w : V → ℝ, (∀ v ∈ S, 0 ≤ w v) →
        ∃ x ∈ S, w x + (q : ℝ) * mass w (outNbhd D x ∩ S) ≤ mass w S := by
  constructor
  · intro hW w hw
    obtain ⟨x, hx⟩ := hW (fun u => w u.1) (fun u => hw u.1 u.2)
    rw [outNbhd_induce_mass, mass_univ_induce] at hx
    exact ⟨x.1, x.2, hx⟩
  · intro hS w hw
    let wExt : V → ℝ := fun v => if hv : v ∈ S then w ⟨v, hv⟩ else 0
    have hwExt : ∀ v ∈ S, 0 ≤ wExt v := fun v hv => by simpa [wExt, hv] using hw ⟨v, hv⟩
    obtain ⟨x, hxS, hle⟩ := hS wExt hwExt
    refine ⟨⟨x, hxS⟩, ?_⟩
    have h1 : w ⟨x, hxS⟩ = wExt x := by simp [wExt, hxS]
    have h2 : mass w (outNbhd (D.induce S) ⟨x, hxS⟩) = mass wExt (outNbhd D x ∩ S) := by
      have hcongr : mass w (outNbhd (D.induce S) ⟨x, hxS⟩) =
          mass (fun u : {v : V // v ∈ S} => wExt u.1) (outNbhd (D.induce S) ⟨x, hxS⟩) :=
        Finset.sum_congr rfl fun u _ => by simp [wExt, u.2]
      rw [hcongr, outNbhd_induce_mass]
    have h3 : mass w Finset.univ = mass wExt S := by
      have hcongr : mass w Finset.univ =
          mass (fun u : {v : V // v ∈ S} => wExt u.1) Finset.univ :=
        Finset.sum_congr rfl fun u _ => by simp [wExt, u.2]
      rw [hcongr, mass_univ_induce]
    rw [h1, h2, h3]
    exact hle

/-- Every order-minimal `QFree(q)` weighted failure has minimal positive support. -/
theorem isMinimalPosSupport_of_orderMinimal_failure [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hQ : GaloisResidual.QFree D q) (hfail : ¬ WeightedCH D q)
    (hmin : ∀ (m : ℕ) (H : Digraph (Fin m)), 0 < m → m < Fintype.card V →
      GaloisResidual.QFree H q → WeightedCH H q) :
    IsMinimalPosSupport (chSignedMat D q) := by
  refine ⟨(not_weightedCH_iff_hasStrictPosWitness D q).1 hfail, fun S hSne hSuniv hSw => ?_⟩
  rw [chSignedMat_principalSub, ← not_weightedCH_iff_hasStrictPosWitness] at hSw
  let e : Fin S.card ≃ {x : V // x ∈ S} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hSlt : S.card < Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 hSuniv)
  have hWH : WeightedCH ((D.induce S).comap e) q :=
    hmin S.card ((D.induce S).comap e) hSne.card_pos hSlt (qFree_comap' _ e (qFree_induce' D S hQ))
  exact hSw ((weightedCH_comap_iff (D.induce S) e q).1 hWH)

private lemma ch_minimal_primal_dual_eq [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    let B := (chSignedMat D q)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    (∀ i : V, 0 < u i) ∧
    (∀ i : V, 0 < v i) ∧
    (∑ i : V, u i = ∑ i : V, v i) ∧
    (∀ i : V, (chLoadMat D q *ᵥ u) i = (∑ j : V, u j) + 1) ∧
    (∀ i : V, ((chLoadMat D q)ᵀ *ᵥ v) i = (∑ j : V, u j) + 1) := by
  dsimp only
  obtain ⟨hu_pos, hv_pos, hsum_uv, hMu, hMtv⟩ := minimal_support_sub_allOnes_primal_dual_eq hmin
  refine ⟨hu_pos, hv_pos, hsum_uv, hMu, fun i => ?_⟩
  change ((chLoadMat D q)ᵀ *ᵥ (chLoadMat D q - allOnes)⁻¹ᵀ *ᵥ fun _ => 1) i =
    (∑ j : V, ((chLoadMat D q - allOnes)⁻¹ *ᵥ fun _ => 1) j) + 1
  rw [hsum_uv]
  exact hMtv i

end SharedPrimitives

/-! ## Block 1: Astra #118 Theorem A1 — Amplification Equivalence (All `q ≥ 2`) -/

section Block1Amplification

/-- General `QFree(q)` preservation under lexicographic substitution `Digraph.lex B H`. -/
theorem lex_qFree {ι : Type*} {α : ι → Type*} {B : Digraph ι} {H : ∀ i, Digraph (α i)} {q : ℕ}
    (hB : GaloisResidual.QFree B q) (hH : ∀ i, GaloisResidual.QFree (H i) q) :
    GaloisResidual.QFree (Digraph.lex B H) q := by
  have hproj : ∀ (k : ℕ) (u v : Σ i, α i), ReachIn (Digraph.lex B H) k u v →
      (∃ h : u.1 = v.1, ReachIn (H v.1) k (h ▸ u.2) v.2) ∨
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ ReachIn B r u.1 v.1) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨i, x⟩ ⟨j, y⟩ h0
      cases h0
      exact Or.inl ⟨rfl, rfl⟩
    | succ k ih =>
      rintro ⟨i, x⟩ ⟨j, y⟩ ⟨⟨l, z⟩, hadj, hrest⟩
      rcases hadj with hBl | ⟨hEq, hHz⟩
      · rcases ih ⟨l, z⟩ ⟨j, y⟩ hrest with ⟨hEq2, _⟩ | ⟨r, hr1, hrk, hBr⟩
        · dsimp only at hEq2; subst hEq2
          exact Or.inr ⟨1, le_refl 1, by omega, ⟨l, hBl, rfl⟩⟩
        · exact Or.inr ⟨r + 1, by omega, by omega, ⟨l, hBl, hBr⟩⟩
      · dsimp only at hEq hHz; subst hEq
        rcases ih ⟨i, z⟩ ⟨j, y⟩ hrest with ⟨hEq2, hHrest⟩ | ⟨r, hr1, hrk, hBr⟩
        · dsimp only at hEq2 hHrest; subst hEq2
          exact Or.inl ⟨rfl, ⟨z, hHz, hHrest⟩⟩
        · exact Or.inr ⟨r, hr1, by omega, hBr⟩
  intro m hm1 hmq ⟨⟨i, x⟩, hcyc⟩
  rcases hproj m ⟨i, x⟩ ⟨i, x⟩ hcyc with ⟨_, hHcyc⟩ | ⟨r, hr1, hrm, hBcyc⟩
  · exact hH i m hm1 hmq ⟨x, hHcyc⟩
  · exact hB r hr1 (hrm.trans hmq) ⟨i, hBcyc⟩

/-- The `I(q * a(x) + 1, a(x))` cyclic-interval fiber-substitution digraph `intervalBlowup G q a`. -/
def intervalBlowup {V : Type*} (G : Digraph V) (q : ℕ) (a : V → ℕ) :
    Digraph (Σ x : V, Fin (q * a x + 1)) :=
  Digraph.lex G (fun x => cyclicIntervalDigraph (q * a x + 1) (a x))

/-- `intervalBlowup G q a` preserves `QFree(q)` for all `q` and arbitrary fiber sizes `a`. -/
theorem intervalBlowup_qFree {V : Type*} {G : Digraph V} {q : ℕ}
    (hQ : GaloisResidual.QFree G q) (a : V → ℕ) :
    GaloisResidual.QFree (intervalBlowup G q a) q :=
  lex_qFree hQ (fun x => cyclicIntervalDigraph_qFree q (a x))

lemma intervalBlowup_card {V : Type*} [Fintype V] (q : ℕ) (a : V → ℕ) :
    Fintype.card (Σ x : V, Fin (q * a x + 1)) = q * (∑ x : V, a x) + Fintype.card V := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]

private lemma cyclicIntervalDigraph_outDeg {q d : ℕ} (hq : 1 ≤ q) (i : Fin (q * d + 1)) :
    (outNbhd (cyclicIntervalDigraph (q * d + 1) d) i).card = d := by
  have hd_lt : d < q * d + 1 := by nlinarith
  have heq : outNbhd (cyclicIntervalDigraph (q * d + 1) d) i =
      (Finset.Icc 1 d).image (cycShift i) := by
    ext j
    simp only [mem_outNbhd, cyclicIntervalDigraph, CyclicIntervalRel, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨cycDist (q * d + 1) i j, ⟨h1, h2⟩, cycShift_cycDist i j⟩
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (lt_of_le_of_lt hr2 hd_lt)]
      exact ⟨hr1, hr2⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro s hs t ht hst
    simp only [Finset.mem_coe, Finset.mem_Icc] at hs ht
    exact (cycShift_cycShift_eq_iff i (lt_of_le_of_lt hs.2 hd_lt) (lt_of_le_of_lt ht.2 hd_lt)).1 hst

/-- Exact out-degree formula for every vertex `⟨x, i⟩` of `intervalBlowup G q a` (`q ≥ 1`). -/
theorem intervalBlowup_outDeg {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) {q : ℕ} (hq : 1 ≤ q) (a : V → ℕ) (x : V) (i : Fin (q * a x + 1)) :
    (outNbhd (intervalBlowup G q a) ⟨x, i⟩).card =
      a x + q * (∑ y ∈ outNbhd G x, a y) + (outNbhd G x).card := by
  let innerEmb : Fin (q * a x + 1) ↪ (Σ y : V, Fin (q * a y + 1)) :=
    ⟨fun j => ⟨x, j⟩, fun _ _ h => by cases h; rfl⟩
  let innerSet : Finset (Σ y : V, Fin (q * a y + 1)) :=
    (outNbhd (cyclicIntervalDigraph (q * a x + 1) (a x)) i).map innerEmb
  let crossSet : Finset (Σ y : V, Fin (q * a y + 1)) :=
    (outNbhd G x).sigma fun y => (Finset.univ : Finset (Fin (q * a y + 1)))
  have hdisj : Disjoint innerSet crossSet := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_map.1 hv1 with ⟨j, _, rfl⟩
    have hxO : x ∈ outNbhd G x := (Finset.mem_sigma.1 hv2).1
    exact G.loopless x (mem_outNbhd.1 hxO)
  have hunion : outNbhd (intervalBlowup G q a) ⟨x, i⟩ = innerSet ∪ crossSet := by
    ext ⟨y, j⟩
    simp only [mem_outNbhd, intervalBlowup, Digraph.lex, Finset.mem_union, innerSet, crossSet,
      Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, and_true, innerEmb]
    constructor
    · rintro (hG | ⟨hxy, hI⟩)
      · exact Or.inr hG
      · subst hxy
        exact Or.inl ⟨j, hI, rfl⟩
    · rintro (⟨j', hj', heq⟩ | hG)
      · cases heq
        exact Or.inr ⟨rfl, hj'⟩
      · exact Or.inl hG
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map,
    cyclicIntervalDigraph_outDeg hq i, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, mul_one]
  ring

private lemma outNbhd_comap_card {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (D : Digraph V) (e : W ≃ V) (w : W) :
    (outNbhd (D.comap e) w).card = (outNbhd D (e w)).card := by
  refine Finset.card_nbij e ?_ ?_ ?_
  · intro u hu; exact (mem_outNbhd (D := D)).2 ((mem_outNbhd (D := D.comap e)).1 hu)
  · intro _ _ _ _ h; exact e.injective h
  · intro v hv
    exact ⟨e.symm v, by simpa [mem_outNbhd, Digraph.comap] using (mem_outNbhd (D := D)).1 hv,
      e.apply_symm_apply v⟩

/-- **Astra #118 Theorem A1 (Amplification Equivalence, all `q ≥ 2`):**
For fixed `q ≥ 2`, the following four universal statements over all finite nonempty `QFree(q)`
digraphs are mutually equivalent:
1. Exact unweighted `CH(q)`: `∃ x, q * d^+(x) + 1 ≤ |V|`;
2. Additive-constant degree bound: `∃ C : ℝ, ∀ G, ∃ x, q * d^+(x) ≤ |V| + q * C`;
3. Sublinear `o(n)` degree bound: `∃ f = o(n), ∀ G, ∃ x, q * d^+(x) ≤ |V| + f(|V|)`;
4. Universal weighted `CH(q)`: `∀ G, ∀ w ≥ 0, ∃ x, w x + q * w(O_x) ≤ w(V)`. -/
theorem ch_amplification_equivalence {q : ℕ} (hq : 2 ≤ q) :
    (UniversalCH q ↔ UniversalCHAdditiveError q) ∧
    (UniversalCH q ↔ UniversalCHSublinearError q) ∧
    (UniversalCH q ↔ UniversalWeightedCH q) := by
  have h1_to_add : UniversalCH q → UniversalCHAdditiveError q := by
    intro hCH
    refine ⟨0, fun n D hn hQ => ?_⟩
    obtain ⟨x, hx⟩ := hCH n D hn hQ
    refine ⟨x, ?_⟩
    have hxR : (q : ℝ) * ((outNbhd D x).card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hx
    linarith
  have hadd_to_sub : UniversalCHAdditiveError q → UniversalCHSublinearError q := by
    rintro ⟨C, hC⟩
    refine ⟨fun _ => (q : ℝ) * C, ?_, hC⟩
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((q : ℝ) * C / ε)
    refine ⟨N, fun n hn => ?_⟩
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : (q : ℝ) * C < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).1 hN
      linarith
    nlinarith
  have hsub_to_1 : UniversalCHSublinearError q → UniversalCH q := by
    rintro ⟨f, hf_small, hf_bd⟩ n D hn hQ
    by_contra hfail
    push Not at hfail
    have hge : ∀ x : Fin n, n ≤ q * (outNbhd D x).card := fun x => by
      have := hfail x; omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hε_pos : (0 : ℝ) < 1 / (3 * (n : ℝ)) := by positivity
    obtain ⟨N₀, hN₀⟩ := hf_small (1 / (3 * (n : ℝ))) hε_pos
    let t : ℕ := max 1 N₀
    have ht1 : 1 ≤ t := le_max_left 1 N₀
    have htN : N₀ ≤ t := le_max_right 1 N₀
    let H := intervalBlowup D q (fun _ => t)
    have hHQ : GaloisResidual.QFree H q := intervalBlowup_qFree hQ (fun _ => t)
    let N' : ℕ := Fintype.card (Σ _ : Fin n, Fin (q * t + 1))
    have hN'_eq : N' = (q * t + 1) * n := by
      dsimp only [N']
      rw [intervalBlowup_card]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    have hN'_pos : 0 < N' := by rw [hN'_eq]; positivity
    have hN'_ge : N₀ ≤ N' := by
      rw [hN'_eq]
      have h1 : t ≤ q * t + 1 := by nlinarith
      have h2 : (q * t + 1) * 1 ≤ (q * t + 1) * n := Nat.mul_le_mul_left _ hn
      omega
    let e : Fin N' ≃ (Σ _ : Fin n, Fin (q * t + 1)) := (Fintype.equivFin _).symm
    obtain ⟨u, hu⟩ := hf_bd N' (H.comap e) hN'_pos (qFree_comap' H e hHQ)
    rw [outNbhd_comap_card] at hu
    rcases heu : e u with ⟨x, i⟩
    rw [heu] at hu
    have hdeg_eq := intervalBlowup_outDeg D (by omega) (fun _ => t) x i
    have hdeg_simp : (outNbhd H ⟨x, i⟩).card = t + (q * t + 1) * (outNbhd D x).card := by
      rw [hdeg_eq]
      simp only [Finset.sum_const, smul_eq_mul]
      ring
    rw [hdeg_simp] at hu
    have hq_deg : N' + q * t ≤ q * (t + (q * t + 1) * (outNbhd D x).card) := by
      rw [hN'_eq]
      have hmul := Nat.mul_le_mul_left (q * t + 1) (hge x)
      have hlhs : (q * t + 1) * (q * (outNbhd D x).card) + q * t =
          q * (t + (q * t + 1) * (outNbhd D x).card) := by ring
      omega
    have hq_degR : (N' : ℝ) + (q : ℝ) * (t : ℝ) ≤
        (q : ℝ) * ((t + (q * t + 1) * (outNbhd D x).card : ℕ) : ℝ) := by
      exact_mod_cast hq_deg
    have hf_le : f N' ≤ (1 / (3 * (n : ℝ))) * (N' : ℝ) := hN₀ N' hN'_ge
    have hN'R : (N' : ℝ) = ((q : ℝ) * (t : ℝ) + 1) * (n : ℝ) := by
      rw [hN'_eq]; push_cast; ring
    have hf_lt : f N' < (q : ℝ) * (t : ℝ) := by
      have hcalc : (1 / (3 * (n : ℝ))) * (N' : ℝ) = ((q : ℝ) * (t : ℝ) + 1) / 3 := by
        rw [hN'R]
        have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hne]
      have hqt_ge : (2 : ℝ) ≤ (q : ℝ) * (t : ℝ) := by
        have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        nlinarith
      linarith
    linarith
  have h1_to_w : UniversalCH q → UniversalWeightedCH q := by
    intro hCH n D hn hQ w hw
    by_contra hfail
    push Not at hfail
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let gap : Fin n → ℝ := fun x => w x + (q : ℝ) * mass w (outNbhd D x) - mass w Finset.univ
    obtain ⟨x₀, _, hx₀_min⟩ := Finset.univ.exists_min_image gap Finset.univ_nonempty
    set δ : ℝ := gap x₀
    have hδ_pos : 0 < δ := sub_pos.2 (hfail x₀)
    obtain ⟨K, hK⟩ := exists_nat_gt ((1 + (q : ℝ) * (n : ℝ)) / δ)
    let a : Fin n → ℕ := fun x => Nat.floor ((K : ℝ) * w x)
    have ha_strict : ∀ x : Fin n, ∑ y : Fin n, a y < a x + q * ∑ y ∈ outNbhd D x, a y := by
      intro x
      have ha_le : ∀ y : Fin n, (a y : ℝ) ≤ (K : ℝ) * w y := fun y =>
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hw y))
      have ha_gt : ∀ y : Fin n, (K : ℝ) * w y - 1 < (a y : ℝ) := fun y =>
        sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)
      have htot_le : (∑ y : Fin n, (a y : ℝ)) ≤ (K : ℝ) * mass w Finset.univ := by
        rw [mass, Finset.mul_sum]
        exact Finset.sum_le_sum fun y _ => ha_le y
      have hout_gt : (K : ℝ) * mass w (outNbhd D x) - (n : ℝ) ≤
          ∑ y ∈ outNbhd D x, (a y : ℝ) := by
        have h1 : ∑ y ∈ outNbhd D x, ((K : ℝ) * w y - 1) ≤ ∑ y ∈ outNbhd D x, (a y : ℝ) :=
          Finset.sum_le_sum fun y _ => le_of_lt (ha_gt y)
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
        have hcard : ((outNbhd D x).card : ℝ) ≤ (n : ℝ) := by
          have := Finset.card_le_univ (outNbhd D x)
          simpa only [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).2 this
        dsimp only [mass]
        linarith
      have hK_gap : 1 + (q : ℝ) * (n : ℝ) < (K : ℝ) * gap x := by
        have h1 : 1 + (q : ℝ) * (n : ℝ) < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).1 hK
        have h2 : δ ≤ gap x := hx₀_min x (Finset.mem_univ x)
        have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith
      have hreal : (∑ y : Fin n, (a y : ℝ)) < (a x : ℝ) + (q : ℝ) * ∑ y ∈ outNbhd D x, (a y : ℝ) := by
        have hax := ha_gt x
        have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        dsimp only [gap] at hK_gap
        nlinarith
      exact_mod_cast hreal
    let b : Fin n → ℕ := fun x => n * a x
    let H := intervalBlowup D q b
    let N' : ℕ := Fintype.card (Σ x : Fin n, Fin (q * b x + 1))
    have hN'_eq : N' = q * (∑ x : Fin n, b x) + n := by
      dsimp only [N']
      rw [intervalBlowup_card, Fintype.card_fin]
    have hN'_pos : 0 < N' := by rw [hN'_eq]; omega
    let e : Fin N' ≃ (Σ x : Fin n, Fin (q * b x + 1)) := (Fintype.equivFin _).symm
    obtain ⟨u, hu⟩ := hCH N' (H.comap e) hN'_pos (qFree_comap' H e (intervalBlowup_qFree hQ b))
    rw [outNbhd_comap_card] at hu
    rcases heu : e u with ⟨x, i⟩
    rw [heu] at hu
    have hdeg := intervalBlowup_outDeg D (by omega) b x i
    have hstep : ∑ y : Fin n, b y + n ≤ b x + q * ∑ y ∈ outNbhd D x, b y := by
      have h1 : ∑ y : Fin n, a y + 1 ≤ a x + q * ∑ y ∈ outNbhd D x, a y := ha_strict x
      have hmul := Nat.mul_le_mul_left n h1
      have hL : n * (∑ y : Fin n, a y + 1) = ∑ y : Fin n, b y + n := by
        simp only [b, ← Finset.mul_sum]; ring
      have hR : n * (a x + q * ∑ y ∈ outNbhd D x, a y) = b x + q * ∑ y ∈ outNbhd D x, b y := by
        simp only [b, ← Finset.mul_sum]; ring
      omega
    have hq_ge : N' ≤ q * (outNbhd H ⟨x, i⟩).card := by
      rw [hN'_eq, hdeg]
      have hmul := Nat.mul_le_mul_left q hstep
      have hqn : n ≤ q * n := Nat.le_mul_of_pos_left n (by omega)
      nlinarith
    omega
  have hw_to_1 : UniversalWeightedCH q → UniversalCH q := by
    intro hW n D hn hQ
    obtain ⟨x, hx⟩ := hW n D hn hQ (fun _ => 1) (fun _ => zero_le_one)
    refine ⟨x, ?_⟩
    simp only [mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hx
    have h1 : (q : ℝ) * ((outNbhd D x).card : ℝ) + 1 ≤ (n : ℝ) := by linarith
    exact_mod_cast h1
  exact ⟨⟨h1_to_add, fun h => hsub_to_1 (hadd_to_sub h)⟩,
    ⟨fun h => hadd_to_sub (h1_to_add h), hsub_to_1⟩,
    ⟨h1_to_w, hw_to_1⟩⟩

end Block1Amplification

/-! ## Block 2: Matrix-Positivity Equivalence, Trace-Deficit, `CH(2)`, & `q = 3` SNC Separation -/

section Block2SignedInverseAndTrace

variable {V : Type*}

/-- **Astra #118 Theorem A2 (Matrix-Positivity Equivalence, all `q ≥ 2`):**
Universal `CH(q)` holds if and only if NO finite nonempty `QFree(q)` digraph has invertible
signed load matrix `N = I + q A - J` with entrywise nonnegative inverse `N⁻¹ ≥ 0`. -/
theorem ch_iff_no_inv_nonneg {q : ℕ} (hq : 2 ≤ q) :
    UniversalCH q ↔
      ¬ ∃ (n : ℕ) (D : Digraph (Fin n)), 0 < n ∧ GaloisResidual.QFree D q ∧
        IsUnit (chSignedMat D q).det ∧ ∀ i j : Fin n, 0 ≤ (chSignedMat D q)⁻¹ i j := by
  rw [(ch_amplification_equivalence hq).2.2]
  let P : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Prop :=
    fun n L => ∃ D : Digraph (Fin n), GaloisResidual.QFree D q ∧ L = chSignedMat D q
  have hclosed : ∀ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
      (e : Fin S.card ≃ {i : Fin n // i ∈ S}),
      S.Nonempty → P n L → P S.card ((principalSub L S).submatrix e e) := by
    rintro n L S e _ ⟨D, hQ, rfl⟩
    refine ⟨(D.induce S).comap e, qFree_comap' _ e (qFree_induce' D S hQ), ?_⟩
    rw [chSignedMat_principalSub, chSignedMat_submatrix_equiv]
  have heq := exists_hereditary_inv_nonneg_iff_hasStrictPosWitness P hclosed
  have hLHS : (¬ UniversalWeightedCH q) ↔
      ∃ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ), 0 < n ∧ P n L ∧ HasStrictPosWitness L := by
    unfold UniversalWeightedCH
    push Not
    constructor
    · rintro ⟨n, D, hn, hQ, hfail⟩
      exact ⟨n, chSignedMat D q, hn, ⟨D, hQ, rfl⟩,
        (not_weightedCH_iff_hasStrictPosWitness D q).1 hfail⟩
    · rintro ⟨n, L, hn, ⟨D, hQ, rfl⟩, hw⟩
      exact ⟨n, D, hn, hQ, (not_weightedCH_iff_hasStrictPosWitness D q).2 hw⟩
  have hRHS : (∃ (n : ℕ) (D : Digraph (Fin n)), 0 < n ∧ GaloisResidual.QFree D q ∧
        IsUnit (chSignedMat D q).det ∧ ∀ i j : Fin n, 0 ≤ (chSignedMat D q)⁻¹ i j) ↔
      ∃ (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ), 0 < n ∧ P n L ∧
        IsUnit L.det ∧ ∀ i j : Fin n, 0 ≤ L⁻¹ i j := by
    constructor
    · rintro ⟨n, D, hn, hQ, hu, hnn⟩
      exact ⟨n, chSignedMat D q, hn, ⟨D, hQ, rfl⟩, hu, hnn⟩
    · rintro ⟨n, L, hn, ⟨D, hQ, rfl⟩, hu, hnn⟩
      exact ⟨n, D, hn, hQ, hu, hnn⟩
  rw [← not_iff_not, not_not, hLHS, heq, ← hRHS]

/-- Removing a single arc `(i₀, j₀)` from a digraph `D`. -/
def delArc (D : Digraph V) (i₀ j₀ : V) : Digraph V where
  adj a b := D.adj a b ∧ ¬ (a = i₀ ∧ b = j₀)
  loopless a h := D.loopless a h.1

private lemma chSignedMat_delArc [DecidableEq V] (D : Digraph V) (q : ℕ)
    {i₀ j₀ : V} (hij : D.adj i₀ j₀) :
    chSignedMat (delArc D i₀ j₀) q =
      chSignedMat D q - (q : ℝ) • Matrix.single i₀ j₀ (1 : ℝ) := by
  ext a b
  simp only [chSignedMat, chLoadMat, adjMat, delArc, Matrix.sub_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.single_apply, allOnes_apply,
    smul_eq_mul]
  by_cases ha : a = i₀
  · subst ha
    by_cases hb : b = j₀
    · subst hb
      simp only [hij, and_self, not_true_eq_false, and_false, ↓reduceIte, mul_zero, mul_one]
      ring
    · have hb' : j₀ ≠ b := Ne.symm hb
      simp [hb, hb']
  · have ha' : i₀ ≠ a := Ne.symm ha
    simp [ha, ha']

private lemma sum_adjMat_eq_arcSet_card [Fintype V] (D : Digraph V) :
    ∑ i : V, ∑ j : V, adjMat D i j = ((arcSet D).card : ℝ) := by
  have h0 : (∑ i : V, ∑ j : V, adjMat D i j) = ∑ p : V × V, adjMat D p.1 p.2 :=
    (Fintype.sum_prod_type' (fun i j => adjMat D i j)).symm
  have h1 : ∑ p : V × V, adjMat D p.1 p.2 = ∑ p ∈ arcSet D, (1 : ℝ) := by
    rw [arcSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => rfl
  rw [h0, h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Astra #118 Theorem A2 (Minimal Failure Structural Properties):**
Any minimal-support weighted `CH(q)` failure (`q ≥ 2`) satisfies:
1. `N = chSignedMat D q` is invertible with entrywise nonnegative inverse `B = N⁻¹`;
2. Every off-diagonal entry of `B` is STRICTLY positive (`i ≠ j → 0 < B i j`);
3. Simultaneous strictly positive primal/dual laws `u = B *ᵥ 1 > 0`, `v = Bᵀ *ᵥ 1 > 0` with
   common total mass `T = ∑ u = ∑ v`, `M *ᵥ u = (T + 1) • 1`, and `Mᵀ *ᵥ v = (T + 1) • 1`;
4. Bilateral open-neighborhood antichains (`x ≠ y → ¬ (I_x ⊆ I_y) ∧ ¬ (O_x ⊆ O_y)`);
5. If arc-minimal (deleting any arc restores weighted `CH(q)`), `|E| ≤ |V| + T - tr(B)`. -/
theorem ch_minimal_failure_properties [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    let B : Matrix V V ℝ := (chSignedMat D q)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    IsUnit (chSignedMat D q).det ∧
    (∀ i j : V, 0 ≤ B i j) ∧
    (∀ i j : V, i ≠ j → 0 < B i j) ∧
    (∀ i : V, 0 < u i) ∧
    (∀ i : V, 0 < v i) ∧
    (∑ i : V, u i = ∑ i : V, v i) ∧
    (∀ i : V, (chLoadMat D q *ᵥ u) i = T + 1) ∧
    (∀ i : V, ((chLoadMat D q)ᵀ *ᵥ v) i = T + 1) ∧
    (∀ x y : V, x ≠ y → ¬ (inNbhd D x ⊆ inNbhd D y) ∧ ¬ (outNbhd D x ⊆ outNbhd D y)) ∧
    ((∀ i j : V, D.adj i j → WeightedCH (delArc D i j) q) →
      ((arcSet D).card : ℝ) ≤ (Fintype.card V : ℝ) + T - B.trace) := by
  dsimp only
  obtain ⟨hu, hnn⟩ := minimal_pos_support_inv_nonneg hmin
  obtain ⟨hu_pos, hv_pos, hsum_uv, hMu, hMtv⟩ := ch_minimal_primal_dual_eq hmin
  have hoff : ∀ i j : V, i ≠ j → 0 < (chSignedMat D q)⁻¹ i j := by
    intro i j hij
    have hmap : ((1 : Matrix V V ℤ) + (q : ℤ) • adjMatInt D - allOnes).map (Int.cast : ℤ → ℝ) =
        chSignedMat D q := chSignedMat_map_int D q
    have h := strict_offdiag_pos_of_mod_q (adjMatInt D) (by exact_mod_cast hq : (2 : ℤ) ≤ (q : ℤ))
      (hmap.symm ▸ hu) (hmap.symm ▸ hnn) hij
    rwa [hmap] at h
  have hanti : ∀ x y : V, x ≠ y → ¬ (inNbhd D x ⊆ inNbhd D y) ∧ ¬ (outNbhd D x ⊆ outNbhd D y) := by
    intro x y hxy
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := bilateral_antichain_of_minimal_support (Nat.cast_nonneg q)
      (adjMat_diag D) hmin hxy
    constructor
    · intro hsub
      have hix : D.adj i x := by
        simp only [adjMat, Matrix.of_apply] at hi
        by_contra hno
        simp only [hno, ↓reduceIte] at hi
        split_ifs at hi <;> norm_num at hi
      have hiy : D.adj i y := mem_inNbhd.1 (hsub (mem_inNbhd.2 hix))
      simp only [adjMat, Matrix.of_apply, hix, hiy, ↓reduceIte, lt_self_iff_false] at hi
    · intro hsub
      have hxj : D.adj x j := by
        simp only [adjMat, Matrix.of_apply] at hj
        by_contra hno
        simp only [hno, ↓reduceIte] at hj
        split_ifs at hj <;> norm_num at hj
      have hyj : D.adj y j := mem_outNbhd.1 (hsub (mem_outNbhd.2 hxj))
      simp only [adjMat, Matrix.of_apply, hxj, hyj, ↓reduceIte, lt_self_iff_false] at hj
  refine ⟨hu, hnn, hoff, hu_pos, hv_pos, hsum_uv, hMu, hMtv, hanti, fun harc => ?_⟩
  have hcrit : ∀ i j : V, adjMat D i j = 1 →
      ¬ HasStrictPosWitness (chSignedMat D q - (q : ℝ) • Matrix.single i j (1 : ℝ)) := by
    intro i j h1
    have hij : D.adj i j := by
      simp only [adjMat, Matrix.of_apply] at h1
      by_contra hno
      simp [hno] at h1
    rw [← chSignedMat_delArc D q hij, ← not_weightedCH_iff_hasStrictPosWitness]
    exact not_not.2 (harc i j hij)
  obtain ⟨hle, hid⟩ := entry_critical_trace_bound (Nat.cast_nonneg q) (adjMat_bin D)
    (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu) hnn hcrit
  have hN_eq : (1 : Matrix V V ℝ) + (q : ℝ) • adjMat D - allOnes = chSignedMat D q := rfl
  rw [hN_eq, sum_adjMat_eq_arcSet_card] at hle
  rw [hN_eq] at hid
  linarith

/-- **Universal Integer-Matrix Mod-`q` Determinant Congruences (Astra §1.7 & §2.4):**
For EVERY finite square integer matrix `A : Matrix V V ℤ` and EVERY integer `q : ℤ`:
`det (I + q • A) ≡ 1 [ZMOD q]` and `det (I + q • A - J) ≡ 1 - |V| [ZMOD q]`. -/
theorem intMat_one_add_smul_det_mod_q [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (q : ℤ) :
    ((1 : Matrix V V ℤ) + q • A).det ≡ 1 [ZMOD q] ∧
    ((1 : Matrix V V ℤ) + q • A - allOnes).det ≡ 1 - (Fintype.card V : ℤ) [ZMOD q] := by
  let m : ℕ := q.natAbs
  let φ : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have hq0 : φ q = 0 := by
    change (q : ZMod m) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd.mpr dvd_rfl
  have hM_map : φ.mapMatrix ((1 : Matrix V V ℤ) + q • A) = (1 : Matrix V V (ZMod m)) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hq0, zero_mul, add_zero]
    split_ifs <;> simp
  have hdetM_zmod : ((((1 : Matrix V V ℤ) + q • A).det : ℤ) : ZMod m) = ((1 : ℤ) : ZMod m) := by
    change φ ((1 : Matrix V V ℤ) + q • A).det = φ 1
    rw [RingHom.map_det, hM_map, Matrix.det_one, map_one]
  have hdetM_mod : ((1 : Matrix V V ℤ) + q • A).det ≡ 1 [ZMOD q] := by
    have hm := (ZMod.intCast_eq_intCast_iff _ _ _).1 hdetM_zmod
    rw [Int.modEq_iff_dvd] at hm ⊢
    exact Int.natAbs_dvd.mp hm
  have hN_map : φ.mapMatrix ((1 : Matrix V V ℤ) + q • A - allOnes) =
      (1 : Matrix V V (ZMod m)) - allOnes := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, allOnes_apply, smul_eq_mul, map_sub, map_add, map_mul,
      map_one, hq0, zero_mul, add_zero]
  have hdetN_zmod : ((((1 : Matrix V V ℤ) + q • A - allOnes).det : ℤ) : ZMod m) =
      ((1 - (Fintype.card V : ℤ) : ℤ) : ZMod m) := by
    change φ ((1 : Matrix V V ℤ) + q • A - allOnes).det = _
    rw [RingHom.map_det, hN_map, det_one_sub_allOnes]
    simp
  have hdetN_mod : ((1 : Matrix V V ℤ) + q • A - allOnes).det ≡ 1 - (Fintype.card V : ℤ) [ZMOD q] := by
    have hm := (ZMod.intCast_eq_intCast_iff _ _ _).1 hdetN_zmod
    rw [Int.modEq_iff_dvd] at hm ⊢
    exact Int.natAbs_dvd.mp hm
  exact ⟨hdetM_mod, hdetN_mod⟩

/-- **Unconditional Non-Vanishing of `det(I + q • A)` for Arbitrary Integer Matrices & `|q| ≥ 2`:** -/
theorem intMat_one_add_smul_det_ne_zero [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) {q : ℤ} (hq : 2 ≤ |q|) :
    ((1 : Matrix V V ℤ) + q • A).det ≠ 0 := by
  intro h0
  have hmod := (intMat_one_add_smul_det_mod_q A q).1
  rw [h0, Int.modEq_iff_dvd, sub_zero] at hmod
  have hdvd : (q.natAbs : ℤ) ∣ 1 := Int.natAbs_dvd.mpr hmod
  have hle : (q.natAbs : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  have habs : (q.natAbs : ℤ) = |q| := Int.natCast_natAbs q
  omega

/-- **Invertibility of `I + q • A` Over Any Characteristic-Zero Field (`|q| ≥ 2`):** -/
theorem intMat_one_add_smul_isUnit_field [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] [CharZero K] (A : Matrix V V ℤ) {q : ℤ} (hq : 2 ≤ |q|) :
    IsUnit (((1 : Matrix V V ℤ) + q • A).map (Int.cast : ℤ → K)).det := by
  rw [isUnit_iff_ne_zero]
  have hmap : (((1 : Matrix V V ℤ) + q • A).map (Int.cast : ℤ → K)).det =
      ((((1 : Matrix V V ℤ) + q • A).det : ℤ) : K) :=
    (RingHom.map_det (Int.castRingHom K) ((1 : Matrix V V ℤ) + q • A)).symm
  rw [hmap]
  exact Int.cast_ne_zero.mpr (intMat_one_add_smul_det_ne_zero A hq)

/-- Sharpness of `|q| ≥ 2`: at `q = 1`, the `2 × 2` swap matrix `A = ![![0, 1], ![1, 0]]` has
`det (I + 1 • A) = 0`. -/
theorem swapMat_one_add_det_eq_zero :
    let A : Matrix (Fin 2) (Fin 2) ℤ := ![![0, 1], ![1, 0]]
    ((1 : Matrix (Fin 2) (Fin 2) ℤ) + (1 : ℤ) • A).det = 0 := by
  change ((1 : Matrix (Fin 2) (Fin 2) ℤ) + (1 : ℤ) • Matrix.of ![![0, 1], ![1, 0]]).det = 0
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  norm_num

/-- **Neon #36 Theorem 1A(1) & 3A(1) (Universal Mod-`q` Determinant Congruence):**
For EVERY finite digraph `D` and `q ≥ 2`, `det(I + q A) ≡ 1 [ZMOD q]`; consequently `I + q A` is
unconditionally invertible over both `ℚ` and `ℝ`, and `det(I + q A - J) ≡ 1 - |V| [ZMOD q]`.
Immediate specialization of `intMat_one_add_smul_det_mod_q` and `intMat_one_add_smul_isUnit_field`. -/
theorem ch_loadMat_det_mod_q_eq_one [Fintype V] [DecidableEq V]
    (D : Digraph V) {q : ℕ} (hq : 2 ≤ q) :
    (chLoadMatInt D q).det ≡ 1 [ZMOD (q : ℤ)] ∧
    (chSignedMatInt D q).det ≡ 1 - (Fintype.card V : ℤ) [ZMOD (q : ℤ)] ∧
    IsUnit ((chLoadMatInt D q).map (Int.cast : ℤ → ℚ)).det ∧
    IsUnit (chLoadMat D q).det := by
  have hqabs : (2 : ℤ) ≤ |(q : ℤ)| := by
    rw [abs_of_nonneg (Int.natCast_nonneg q)]; exact_mod_cast hq
  obtain ⟨hM, hN⟩ := intMat_one_add_smul_det_mod_q (adjMatInt D) (q : ℤ)
  have hQ := intMat_one_add_smul_isUnit_field (K := ℚ) (adjMatInt D) hqabs
  have hR : IsUnit ((chLoadMatInt D q).map (Int.cast : ℤ → ℝ)).det :=
    intMat_one_add_smul_isUnit_field (K := ℝ) (adjMatInt D) hqabs
  rw [chLoadMat_map_int] at hR
  exact ⟨hM, hN, hQ, hR⟩

/-- The set of ordered non-adjacent distinct pairs of `D`. -/
noncomputable def nonEdgePairs [Fintype V] (D : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1

/-- **Neon #36 Theorem 1A(2) (Exact Trace-Deficit Identities, all `q ≥ 2`):**
For any oriented digraph `D` with invertible `N = chSignedMat D q`, `B = N⁻¹`, and
`T = ∑ i, ∑ j, B i j`:
1. `q * ∑_{i → j} B_{ji} = |V| + T - tr(B)`;
2. `q * ∑_{i → j} B_{ij} + q * ∑_{non-edges} B_{ij} = (q - 1) * (T - tr(B)) - |V|`. -/
theorem ch_trace_deficit_identities [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : IsOriented D) {q : ℕ} (hu : IsUnit (chSignedMat D q).det) :
    let B : Matrix V V ℝ := (chSignedMat D q)⁻¹
    let T : ℝ := ∑ i : V, ∑ j : V, B i j
    (q : ℝ) * (∑ p ∈ arcSet D, B p.2 p.1) = (Fintype.card V : ℝ) + T - B.trace ∧
    (q : ℝ) * (∑ p ∈ arcSet D, B p.1 p.2) + (q : ℝ) * (∑ p ∈ nonEdgePairs D, B p.1 p.2) =
      ((q : ℝ) - 1) * (T - B.trace) - (Fintype.card V : ℝ) := by
  dsimp only
  let B : Matrix V V ℝ := (chSignedMat D q)⁻¹
  let T : ℝ := ∑ i : V, ∑ j : V, B i j
  have hT_eq : ∑ i : V, (B *ᵥ fun _ => 1) i = T := by
    simp only [T, Matrix.mulVec, dotProduct, mul_one]
  have htr_id : (q : ℝ) * (adjMat D * B).trace = (Fintype.card V : ℝ) + T - B.trace := by
    rw [← hT_eq]
    exact rankOne_shift_trace_identity (Matrix.mul_nonsing_inv _ hu)
  have hrev_sum : (adjMat D * B).trace = ∑ p ∈ arcSet D, B p.2 p.1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, adjMat, Matrix.of_apply]
    rw [← Fintype.sum_prod_type', arcSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  have hid1 : (q : ℝ) * (∑ p ∈ arcSet D, B p.2 p.1) = (Fintype.card V : ℝ) + T - B.trace := by
    rw [← hrev_sum]
    exact htr_id
  -- Partition `V × V` into diagonal, forward arcs, reverse arcs, and non-edges
  let diagP : Finset (V × V) := Finset.univ.filter fun p => p.1 = p.2
  let fwdP : Finset (V × V) := arcSet D
  let revP : Finset (V × V) := Finset.univ.filter fun p => D.adj p.2 p.1
  let nonP : Finset (V × V) := nonEdgePairs D
  have hpart : T = (∑ p ∈ diagP, B p.1 p.2) + (∑ p ∈ fwdP, B p.1 p.2) +
      (∑ p ∈ revP, B p.1 p.2) + (∑ p ∈ nonP, B p.1 p.2) := by
    have hT_prod : T = ∑ p : V × V, B p.1 p.2 := (Fintype.sum_prod_type' _).symm
    rw [hT_prod]
    simp only [diagP, fwdP, revP, nonP, arcSet, nonEdgePairs, Finset.sum_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : p.1 = p.2
    · simp [h1, D.loopless]
    · by_cases h2 : D.adj p.1 p.2
      · have hno : ¬ D.adj p.2 p.1 := hor p.1 p.2 h2
        simp [h1, h2, hno]
      · by_cases h3 : D.adj p.2 p.1
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  have hdiag_sum : ∑ p ∈ diagP, B p.1 p.2 = B.trace := by
    simp only [diagP, Finset.sum_filter, Matrix.trace, Matrix.diag]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hrev_eq : ∑ p ∈ revP, B p.1 p.2 = ∑ p ∈ arcSet D, B p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; exact mem_arcSet.2 (Finset.mem_filter.1 hp).2
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro p hp
      exact ⟨(p.2, p.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_arcSet.1 hp⟩, rfl⟩
  rw [hdiag_sum, hrev_eq] at hpart
  refine ⟨hid1, ?_⟩
  have hmul : (q : ℝ) * T = (q : ℝ) * B.trace + (q : ℝ) * (∑ p ∈ arcSet D, B p.1 p.2) +
      (q : ℝ) * (∑ p ∈ arcSet D, B p.2 p.1) + (q : ℝ) * (∑ p ∈ nonEdgePairs D, B p.1 p.2) := by
    rw [hpart]; ring
  linarith

/-- Explicit tournament extension of any oriented digraph on `Fin n`. -/
def tournamentExt {n : ℕ} (D : Digraph (Fin n)) : Digraph (Fin n) where
  adj i j := D.adj i j ∨ (¬ D.adj j i ∧ i < j)
  loopless i := by
    rintro (h | ⟨_, hlt⟩)
    · exact D.loopless i h
    · exact lt_irrefl i hlt

private lemma tournamentExt_isTournament {n : ℕ} {D : Digraph (Fin n)} (hor : IsOriented D) :
    Subdigraph D (tournamentExt D) ∧ IsTournament (tournamentExt D) := by
  refine ⟨fun _ _ h => Or.inl h, ⟨?_, ?_⟩⟩
  · intro i j hij hji
    rcases hij with h1 | ⟨hno1, hlt1⟩
    · rcases hji with h2 | ⟨hno2, _⟩
      · exact hor i j h1 h2
      · exact hno2 h1
    · rcases hji with h2 | ⟨_, hlt2⟩
      · exact hno1 h2
      · exact lt_asymm hlt1 hlt2
  · intro i j hij
    by_cases h1 : D.adj i j
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : D.adj j i
      · exact Or.inr (Or.inl h2)
      · rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact Or.inl (Or.inr ⟨h2, hlt⟩)
        · exact Or.inr (Or.inr ⟨h1, hgt⟩)

private lemma hasStrictPosWitness_mono_subdigraph [Fintype V] [DecidableEq V]
    {D₁ D₂ : Digraph V} {q : ℕ} (hsub : Subdigraph D₁ D₂)
    (hw : HasStrictPosWitness (chSignedMat D₁ q)) :
    HasStrictPosWitness (chSignedMat D₂ q) := by
  obtain ⟨w, hw0, hwpos⟩ := hw
  refine ⟨w, hw0, fun i => ?_⟩
  have h1 := hwpos i
  rw [chSignedMat_mulVec] at h1 ⊢
  have hsubO : outNbhd D₁ i ⊆ outNbhd D₂ i := fun j hj =>
    mem_outNbhd.2 (hsub i j (mem_outNbhd.1 hj))
  have hmono : mass w (outNbhd D₁ i) ≤ mass w (outNbhd D₂ i) := mass_mono hw0 hsubO
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  nlinarith

/-- **Neon #36 Theorem 1A(4) (3-Line Linear-Algebra Proof of `CH(2)`):**
For any tournament `T` at `q = 2`, `N = I + 2 A - J` is skew-symmetric (`Nᵀ = -N`), forcing
`Bᵀ = -B`, `tr B = 0`, `T_sum = 0`, and `2 * ∑_{i → j} B_{ij} = -|V| < 0` via the trace-deficit
identity — proving both universal unweighted and universal weighted `CH(2)`! -/
theorem ch_q2_via_trace_deficit :
    UniversalCH 2 ∧ UniversalWeightedCH 2 := by
  have hU : UniversalCH 2 := by
    rw [ch_iff_no_inv_nonneg (le_refl 2)]
    rintro ⟨n, D, hn, hQ2, hu, hnn⟩
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hor : IsOriented D := (qFree_two_iff_isOriented D).1 hQ2
    obtain ⟨hsub, hT⟩ := tournamentExt_isTournament hor
    have hwT : HasStrictPosWitness (chSignedMat (tournamentExt D) 2) :=
      hasStrictPosWitness_mono_subdigraph hsub (hasStrictPosWitness_of_inv_nonneg hu hnn)
    obtain ⟨S, hSne, hminS⟩ := exists_minimalPosSupport_of_hasStrictPosWitness hwT
    rw [chSignedMat_principalSub] at hminS
    obtain ⟨huS, hnnS⟩ := minimal_pos_support_inv_nonneg hminS
    let T' := (tournamentExt D).induce S
    have hT'_tour : IsTournament T' := by
      refine ⟨fun a b hab hba => hT.1 a.1 b.1 hab hba, fun a b hab =>
        hT.2 a.1 b.1 (fun h => hab (Subtype.ext h))⟩
    -- Skew-symmetry `Nᵀ = -N` on the tournament `T'`
    have hskewN : (chSignedMat T' 2)ᵀ = -chSignedMat T' 2 := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, chSignedMat, chLoadMat, adjMat,
        Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
        allOnes_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        simp [T'.loopless i]
      · have hji : j ≠ i := Ne.symm hij
        rcases hT'_tour.2 i j hij with h1 | h2
        · have hno : ¬ T'.adj j i := hT'_tour.1 i j h1
          simp [hij, hji, h1, hno]; ring
        · have hno : ¬ T'.adj i j := hT'_tour.1 j i h2
          simp [hij, hji, h2, hno]; ring
    -- Hence `B = N⁻¹` is also skew-symmetric: `Bᵀ = -B`
    let B := (chSignedMat T' 2)⁻¹
    have hskewB : Bᵀ = -B := by
      have h1 : chSignedMat T' 2 * (-Bᵀ) = 1 := by
        have hBN : B * chSignedMat T' 2 = 1 := Matrix.nonsing_inv_mul _ huS
        have ht := congrArg Matrix.transpose hBN
        rw [Matrix.transpose_mul, Matrix.transpose_one, hskewN] at ht
        calc chSignedMat T' 2 * (-Bᵀ)
            = (-chSignedMat T' 2) * Bᵀ := by simp
          _ = 1 := ht
      have h2 : -Bᵀ = B := by
        calc -Bᵀ = 1 * (-Bᵀ) := (Matrix.one_mul _).symm
          _ = (B * chSignedMat T' 2) * (-Bᵀ) := by rw [Matrix.nonsing_inv_mul _ huS]
          _ = B * (chSignedMat T' 2 * (-Bᵀ)) := Matrix.mul_assoc _ _ _
          _ = B * 1 := by rw [h1]
          _ = B := Matrix.mul_one _
      calc Bᵀ = -(-Bᵀ) := (neg_neg _).symm
        _ = -B := by rw [h2]
    have htr0 : B.trace = 0 := by
      have hdiag : ∀ i, B i i = 0 := fun i => by
        have h := congrFun (congrFun hskewB i) i
        simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
        linarith
      simp [Matrix.trace, Matrix.diag, hdiag]
    have hT0 : ∑ i, ∑ j, B i j = 0 := by
      have hswap : ∑ i, ∑ j, B i j = ∑ i, ∑ j, Bᵀ i j := by
        simp only [Matrix.transpose_apply]
        exact Finset.sum_comm
      have hneg : ∑ i, ∑ j, Bᵀ i j = -∑ i, ∑ j, B i j := by
        simp only [hskewB, Matrix.neg_apply, Finset.sum_neg_distrib]
      linarith
    have hnonEmpty : nonEdgePairs T' = ∅ := by
      ext ⟨i, j⟩
      simp only [nonEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and, not_not]
      intro hij hno1
      exact (hT'_tour.2 i j hij).resolve_left hno1
    have hid2 := (ch_trace_deficit_identities hT'_tour.1 huS).2
    rw [hnonEmpty, Finset.sum_empty, mul_zero, add_zero, hT0, htr0] at hid2
    have hsum_nn : 0 ≤ (2 : ℝ) * ∑ p ∈ arcSet T', B p.1 p.2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => hnnS p.1 p.2)
    have hcard_pos : (0 : ℝ) < (Fintype.card {x : Fin n // x ∈ S} : ℝ) := by
      rw [Fintype.card_coe]
      exact_mod_cast hSne.card_pos
    linarith
  exact ⟨hU, (ch_amplification_equivalence (le_refl 2)).2.2.1 hU⟩

/-- Open non-adjacent neighborhood `V \ ({i} ∪ O_i ∪ I_i)` of vertex `i`. -/
noncomputable def nonAdjNbhd [Fintype V] [DecidableEq V] (D : Digraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => j ≠ i ∧ ¬ D.adj i j ∧ ¬ D.adj j i

private lemma ch3_snc_row_combo_identity [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : IsOriented D) (y : V → ℝ) (i : V) :
    2 * (chSignedMat D 3 *ᵥ y) i + ((chSignedMat D 3)ᵀ *ᵥ y) i =
      3 * (mass y (outNbhd D i) - mass y (nonAdjNbhd D i)) := by
  rw [chSignedMat_mulVec, chSignedMat_transpose_mulVec]
  have hpart : mass y Finset.univ =
      y i + mass y (outNbhd D i) + mass y (inNbhd D i) + mass y (nonAdjNbhd D i) := by
    have hout : outNbhd D i = Finset.univ.filter fun j => D.adj i j := by
      ext j; simp [mem_outNbhd]
    have hin : inNbhd D i = Finset.univ.filter fun j => D.adj j i := by
      ext j; simp [mem_inNbhd]
    have hsingle : y i = ∑ j : V, if j = i then y j else 0 := by simp
    unfold mass
    rw [hout, hin, nonAdjNbhd, hsingle, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji
      simp [D.loopless j]
    · by_cases h1 : D.adj i j
      · have hno : ¬ D.adj j i := hor i j h1
        simp [hji, h1, hno]
      · by_cases h2 : D.adj j i
        · simp [hji, h1, h2]
        · simp [hji, h1, h2]
  push_cast
  linarith

private lemma secondOutN_subset_nonAdjNbhd [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ3 : GaloisResidual.QFree D 3) (i : V) :
    secondOutN D i ⊆ nonAdjNbhd D i := by
  intro w hw
  rcases mem_secondOutN.1 hw with ⟨hwi, hno1, u, hiu, huw⟩
  simp only [nonAdjNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hwi, hno1, fun hwi_adj => ?_⟩
  exact hQ3 3 (by omega) (le_refl 3) ⟨i, ⟨u, hiu, ⟨w, huw, ⟨i, hwi_adj, rfl⟩⟩⟩⟩

private lemma ch3_snc_exists_nonpos [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ3 : GaloisResidual.QFree D 3) {y : V → ℝ} (hy : ∀ v, 0 ≤ y v) :
    ∃ i : V, 2 * (chSignedMat D 3 *ᵥ y) i + ((chSignedMat D 3)ᵀ *ᵥ y) i ≤ 0 := by
  have hor : IsOriented D := isOriented_of_qFree (by omega) hQ3
  obtain ⟨i, hi⟩ := exists_real_weighted_secondOutN_ge_outN hor hy
  refine ⟨i, ?_⟩
  rw [ch3_snc_row_combo_identity hor y i]
  have hsub : mass y (secondOutN D i) ≤ mass y (nonAdjNbhd D i) :=
    mass_mono hy (secondOutN_subset_nonAdjNbhd hQ3 i)
  have hi' : mass y (outNbhd D i) ≤ mass y (secondOutN D i) := hi
  linarith

/-- **Astra #118 §III + Neon #36 Theorem 1B (`q = 3` SNC Separation & Reverse-Load Gaps):**
On every nonempty minimal-support weighted `CH(3)` failure `D` (`QFree D 3`) with canonical
primal/dual solutions `u = N⁻¹ *ᵥ 1`, `v = (N⁻¹)ᵀ *ᵥ 1`, and common mass `T = ∑ u = ∑ v`:
1. `2 ≤ ∑ i, |v i - u i|` (from `SignedSupport.separator_l1_gap_of_nonpos_rowMin` on `2 N + Nᵀ`);
2. `∃ j, u j + 3 * u(I_j) ≤ T - 2 ∧ 1 ≤ u(O_j) - u(I_j)`;
3. `∃ k, v k + 3 * v(O_k) ≤ T - 2 ∧ 1 ≤ v(I_k) - v(O_k)`;
4. `2 < T`. -/
theorem ch3_minimal_failure_snc_separation [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ3 : GaloisResidual.QFree D 3) (hmin : IsMinimalPosSupport (chSignedMat D 3)) :
    let B : Matrix V V ℝ := (chSignedMat D 3)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    2 ≤ ∑ i : V, |v i - u i| ∧
    (∃ j : V, u j + 3 * mass u (inNbhd D j) ≤ T - 2 ∧
      1 ≤ mass u (outNbhd D j) - mass u (inNbhd D j)) ∧
    (∃ k : V, v k + 3 * mass v (outNbhd D k) ≤ T - 2 ∧
      1 ≤ mass v (inNbhd D k) - mass v (outNbhd D k)) ∧
    2 < T := by
  dsimp only
  let N := chSignedMat D 3
  let B := N⁻¹
  let u := B *ᵥ fun _ => 1
  let v := Bᵀ *ᵥ fun _ => 1
  let T := ∑ i : V, u i
  obtain ⟨hu_pos, hv_pos, hsum_uv, hNu, hNtv⟩ := minimal_support_primal_dual_eq hmin
  -- Part 1: `2 ≤ ∑ i, |v i - u i|` via minimax separator on `P = 2 N + Nᵀ`
  have hgame : ∀ y : DATG.Core.DPCG.Simplex V,
      ∃ i : V, 2 * (N *ᵥ y) i + 1 * (Nᵀ *ᵥ y) i ≤ 0 := fun y => by
    obtain ⟨i, hi⟩ := ch3_snc_exists_nonpos hQ3 y.nonneg
    exact ⟨i, by linarith⟩
  obtain ⟨x, _, hgap⟩ := separator_l1_gap_of_nonpos_rowMin N hNu hNtv
    (fun i => le_of_lt (hu_pos i)) hsum_uv zero_lt_one hgame
  let β : V → ℝ := N *ᵥ x
  have hβ_lo : ∀ i : V, -1 ≤ β i := by
    intro i
    have h1 : β i = x i + 3 * mass x (outNbhd D i) - mass x Finset.univ := by
      simpa [β, N] using chSignedMat_mulVec D 3 x i
    have hsum1 : mass x Finset.univ = 1 := x.sum_eq_one
    have hnn1 : 0 ≤ x i := x.nonneg i
    have hnn2 : 0 ≤ mass x (outNbhd D i) := mass_nonneg x.nonneg _
    linarith
  have hβ_hi : ∀ i : V, β i ≤ 2 := by
    intro i
    have h1 : β i = x i + 3 * mass x (outNbhd D i) - mass x Finset.univ := by
      simpa [β, N] using chSignedMat_mulVec D 3 x i
    have hsum1 : mass x Finset.univ = 1 := x.sum_eq_one
    have hi_not : i ∉ outNbhd D i := by simp [mem_outNbhd, D.loopless i]
    have hdisj_sum : x i + mass x (outNbhd D i) ≤ 1 := by
      rw [← hsum1]
      have hsub : insert i (outNbhd D i) ⊆ Finset.univ := Finset.subset_univ _
      have hmono := mass_mono x.nonneg hsub
      unfold mass at hmono
      rw [Finset.sum_insert hi_not] at hmono
      exact hmono
    have hout_le : mass x (outNbhd D i) ≤ 1 := by
      rw [← hsum1]
      exact mass_mono x.nonneg (Finset.subset_univ _)
    linarith
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty β ≤ 2 :=
    Finset.sup'_le _ _ fun i _ => hβ_hi i
  have hinf_ge : -1 ≤ Finset.univ.inf' Finset.univ_nonempty β :=
    Finset.le_inf' _ _ fun i _ => hβ_lo i
  have hl1_nn : 0 ≤ ∑ i : V, |v i - u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hl1_ge : 2 ≤ ∑ i : V, |v i - u i| := by
    have hosc : (Finset.univ.sup' Finset.univ_nonempty β -
        Finset.univ.inf' Finset.univ_nonempty β) / 2 ≤ 3 / 2 := by linarith
    have hmul : ((Finset.univ.sup' Finset.univ_nonempty β -
        Finset.univ.inf' Finset.univ_nonempty β) / 2) * ∑ i : V, |v i - u i| ≤
        (3 / 2) * ∑ i : V, |v i - u i| :=
      mul_le_mul_of_nonneg_right hosc hl1_nn
    linarith
  -- Part 2 & 4: Direct SNC(3) on `u > 0`
  obtain ⟨j, hj⟩ := ch3_snc_exists_nonpos hQ3 (fun i => le_of_lt (hu_pos i))
  have hNu_j : (N *ᵥ u) j = 1 := congrFun hNu j
  have hNtu_j : (Nᵀ *ᵥ u) j ≤ -2 := by linarith
  have hu_out_eq : u j + 3 * mass u (outNbhd D j) = T + 1 := by
    have h := chSignedMat_mulVec D 3 u j
    push_cast at h
    have : mass u Finset.univ = T := rfl
    linarith
  have hu_in_le : u j + 3 * mass u (inNbhd D j) ≤ T - 2 := by
    have h := chSignedMat_transpose_mulVec D 3 u j
    push_cast at h
    have : mass u Finset.univ = T := rfl
    linarith
  have hu_diff : 1 ≤ mass u (outNbhd D j) - mass u (inNbhd D j) := by linarith
  have hT_gt2 : 2 < T := by
    have h1 : 0 < u j := hu_pos j
    have h2 : 0 ≤ mass u (inNbhd D j) := mass_nonneg (fun i => le_of_lt (hu_pos i)) _
    linarith
  -- Part 3: Direct SNC(3) on `D.op` and `v > 0`
  have hQ3_op : GaloisResidual.QFree D.op 3 := (qFree_op_iff D 3).2 hQ3
  obtain ⟨k, hk⟩ := ch3_snc_exists_nonpos hQ3_op (fun i => le_of_lt (hv_pos i))
  have hNop : chSignedMat D.op 3 = Nᵀ := (chSignedMat_transpose_eq_op D 3).symm
  rw [hNop, Matrix.transpose_transpose] at hk
  have hNtv_k : (Nᵀ *ᵥ v) k = 1 := congrFun hNtv k
  have hNv_k : (N *ᵥ v) k ≤ -2 := by linarith
  have hv_in_eq : v k + 3 * mass v (inNbhd D k) = T + 1 := by
    have h := chSignedMat_transpose_mulVec D 3 v k
    push_cast at h
    have : mass v Finset.univ = T := hsum_uv.symm
    linarith
  have hv_out_le : v k + 3 * mass v (outNbhd D k) ≤ T - 2 := by
    have h := chSignedMat_mulVec D 3 v k
    push_cast at h
    have : mass v Finset.univ = T := hsum_uv.symm
    linarith
  have hv_diff : 1 ≤ mass v (inNbhd D k) - mass v (outNbhd D k) := by linarith
  exact ⟨hl1_ge, ⟨j, hu_in_le, hu_diff⟩, ⟨k, hv_out_le, hv_diff⟩, hT_gt2⟩

end Block2SignedInverseAndTrace

/-! ## Block 3: Universal Mod-`q` Order & Gordan Exact-Load Rigidity (`Neon #36 Theorems 3A–3B`) -/

section Block3ExactLoadRigidity

variable {V : Type*}

/-- **Neon #36 Theorem 3A (Universal Mod-`q` Order & Strict-Support Obstruction, all `q ≥ 2`):**
For ANY finite digraph `D` and `q ≥ 2`:
1. The integer adjugate solution `wNum = adj(I + q A) *ᵥ 1` satisfies `wNum v ≡ 1 [ZMOD q]` (never
   zero!) and `∑ v, wNum v ≡ |V| [ZMOD q]`.
2. Any real vector `w` satisfying `(I + q A) *ᵥ w = c • 1` with `c ≠ 0` has EVERY coordinate
   strictly nonzero (`∀ v, w v ≠ 0`) and satisfies `(det(I + q A) / c) * w v = wNum v`.
3. If `c = ∑ v, w v ≠ 0` (an exact-load solution `M *ᵥ w = w(V) • 1`), then necessarily
   **`|V| ≡ 1 [MOD q]`**! -/
theorem exact_load_mod_q_order [Fintype V] [DecidableEq V]
    (D : Digraph V) {q : ℕ} (hq : 2 ≤ q) :
    let Mz := chLoadMatInt D q
    let wNum : V → ℤ := Mz.adjugate *ᵥ fun _ => 1
    (∀ v : V, wNum v ≡ 1 [ZMOD (q : ℤ)] ∧ wNum v ≠ 0) ∧
    (∀ (w : V → ℝ) (c : ℝ), c ≠ 0 → chLoadMat D q *ᵥ w = (fun _ => c) →
      (∀ v : V, w v ≠ 0) ∧
      (∀ v : V, ((Mz.det : ℝ) / c) * w v = (wNum v : ℝ))) ∧
    (∀ w : V → ℝ, (∑ v : V, w v) ≠ 0 → chLoadMat D q *ᵥ w = (fun _ => ∑ v : V, w v) →
      Fintype.card V ≡ 1 [MOD q] ∧ ∀ v : V, w v ≠ 0) := by
  dsimp only
  let Mz := chLoadMatInt D q
  let wNum : V → ℤ := Mz.adjugate *ᵥ fun _ => 1
  have hdet_mod := (ch_loadMat_det_mod_q_eq_one D hq).1
  have hdet_ne : Mz.det ≠ 0 := by
    intro h0
    rw [h0, Int.modEq_iff_dvd, sub_zero] at hdet_mod
    have hle : (q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdet_mod
    omega
  let φ : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hq0 : φ (q : ℤ) = 0 := by
    change ((q : ℤ) : ZMod q) = 0
    simp
  have hM_map : φ.mapMatrix Mz = (1 : Matrix V V (ZMod q)) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Mz, chLoadMatInt, Matrix.map_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, hq0, zero_mul, add_zero]
    split_ifs <;> simp
  have hadj_map : φ.mapMatrix Mz.adjugate = (1 : Matrix V V (ZMod q)) := by
    have hmul := congrArg (φ.mapMatrix) (Matrix.adjugate_mul Mz)
    rw [map_mul, hM_map, Matrix.mul_one] at hmul
    have hdet1 : φ Mz.det = 1 := by
      change (Mz.det : ZMod q) = (1 : ZMod q)
      simpa using (ZMod.intCast_eq_intCast_iff Mz.det 1 q).2 hdet_mod
    ext a b
    have hab := congrFun (congrFun hmul a) b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, map_mul, hdet1, one_mul] at hab ⊢
    convert hab using 1
    split_ifs <;> simp
  have hwNum_mod : ∀ v : V, wNum v ≡ 1 [ZMOD (q : ℤ)] := by
    intro v
    apply (ZMod.intCast_eq_intCast_iff _ _ _).1
    have hL : (wNum v : ZMod q) = φ (∑ j : V, Mz.adjugate v j * 1) := rfl
    rw [hL, map_sum, Int.cast_one]
    have hterm : ∀ j : V, φ (Mz.adjugate v j * 1) = if v = j then (1 : ZMod q) else 0 := by
      intro j
      rw [mul_one]
      have h := congrFun (congrFun hadj_map v) j
      simpa [RingHom.mapMatrix_apply, Matrix.one_apply] using h
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    simp
  have hwNum_ne : ∀ v : V, wNum v ≠ 0 := by
    intro v h0
    have hm := hwNum_mod v
    rw [h0, Int.modEq_iff_dvd, sub_zero] at hm
    have hle : (q : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hm
    omega
  have hMz_wNum : Mz *ᵥ wNum = fun _ => Mz.det := by
    ext i
    dsimp only [wNum]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp
  have hMR_eq : ∀ (w : V → ℝ) (c : ℝ), c ≠ 0 → chLoadMat D q *ᵥ w = (fun _ => c) →
      ∀ v : V, w v = (c / (Mz.det : ℝ)) * (wNum v : ℝ) := by
    intro w c _ hMw
    let w' : V → ℝ := fun v => (c / (Mz.det : ℝ)) * (wNum v : ℝ)
    have hdetR_ne : (Mz.det : ℝ) ≠ 0 := Int.cast_ne_zero.2 hdet_ne
    have hMw' : chLoadMat D q *ᵥ w' = fun _ => c := by
      ext i
      rw [← chLoadMat_map_int]
      have hsum : (Mz.map (Int.cast : ℤ → ℝ) *ᵥ w') i =
          (c / (Mz.det : ℝ)) * (((Mz *ᵥ wNum) i : ℤ) : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, w', Int.cast_sum, Int.cast_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, congrFun hMz_wNum i]
      field_simp [hdetR_ne]
    have huM : IsUnit (chLoadMat D q).det := (ch_loadMat_det_mod_q_eq_one D hq).2.2.2
    have hdiff : chLoadMat D q *ᵥ (w - w') = 0 := by
      rw [Matrix.mulVec_sub, hMw, hMw', sub_self]
    have hzero : w - w' = 0 := by
      calc w - w' = (1 : Matrix V V ℝ) *ᵥ (w - w') := (Matrix.one_mulVec _).symm
        _ = ((chLoadMat D q)⁻¹ * chLoadMat D q) *ᵥ (w - w') := by
            rw [Matrix.nonsing_inv_mul _ huM]
        _ = (chLoadMat D q)⁻¹ *ᵥ (chLoadMat D q *ᵥ (w - w')) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hdiff, Matrix.mulVec_zero]
    intro v
    have hv := congrFun hzero v
    simp only [Pi.sub_apply, Pi.zero_apply] at hv
    linarith
  refine ⟨fun v => ⟨hwNum_mod v, hwNum_ne v⟩, ?_, ?_⟩
  · intro w c hc hMw
    have hform := hMR_eq w c hc hMw
    have hdetR_ne : (Mz.det : ℝ) ≠ 0 := Int.cast_ne_zero.2 hdet_ne
    refine ⟨fun v => ?_, fun v => ?_⟩
    · rw [hform v]
      exact mul_ne_zero (div_ne_zero hc hdetR_ne) (Int.cast_ne_zero.2 (hwNum_ne v))
    · change ((Mz.det : ℝ) / c) * w v = (wNum v : ℝ)
      rw [hform v]
      field_simp [hc, hdetR_ne]
  · intro w hsum_ne hMw
    have hform := hMR_eq w (∑ v : V, w v) hsum_ne hMw
    have hdetR_ne : (Mz.det : ℝ) ≠ 0 := Int.cast_ne_zero.2 hdet_ne
    have hsum_eq : ∑ v : V, w v = ((∑ v : V, w v) / (Mz.det : ℝ)) * ∑ v : V, (wNum v : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => hform v
    have hdet_eq_sumR : (Mz.det : ℝ) = ∑ v : V, (wNum v : ℝ) := by
      have h1 : (∑ v : V, w v) * (Mz.det : ℝ) = (∑ v : V, w v) * ∑ v : V, (wNum v : ℝ) := by
        have hmul := congrArg (fun t => t * (Mz.det : ℝ)) hsum_eq
        rw [mul_comm, div_mul_eq_mul_div, div_mul_cancel₀ _ hdetR_ne] at hmul
        linarith
      exact mul_left_cancel₀ hsum_ne h1
    have hdet_eq_sumZ : Mz.det = ∑ v : V, wNum v := by
      exact_mod_cast (by simpa only [Int.cast_sum] using hdet_eq_sumR :
        (Mz.det : ℝ) = ((∑ v : V, wNum v : ℤ) : ℝ))
    have hsum_mod : (∑ v : V, wNum v) ≡ (Fintype.card V : ℤ) [ZMOD (q : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).1
      rw [Int.cast_sum, Int.cast_natCast]
      have h1 : ∀ v : V, (wNum v : ZMod q) = (1 : ZMod q) := fun v => by
        simpa using (ZMod.intCast_eq_intCast_iff (wNum v) 1 q).2 (hwNum_mod v)
      simp [h1]
    have hcard_modZ : (Fintype.card V : ℤ) ≡ (1 : ℤ) [ZMOD (q : ℤ)] :=
      hsum_mod.symm.trans (hdet_eq_sumZ ▸ hdet_mod)
    have hcard_mod : Fintype.card V ≡ 1 [MOD q] := by
      exact_mod_cast hcard_modZ
    refine ⟨hcard_mod, fun v => ?_⟩
    rw [hform v]
    exact mul_ne_zero (div_ne_zero hsum_ne hdetR_ne) (Int.cast_ne_zero.2 (hwNum_ne v))

/-- Immediate corollary of Theorem 3A: NO 9-vertex digraph at all (including Astra #118's `G₉`) can
satisfy exact load `w_v + 3 w(O_v) = w(V)` with `w(V) ≠ 0`. -/
theorem exact_load_rules_out_card_nine [Fintype V] [DecidableEq V]
    (D : Digraph V) (hcard : Fintype.card V = 9) (w : V → ℝ) (hsum : ∑ v : V, w v ≠ 0) :
    chLoadMat D 3 *ᵥ w ≠ (fun _ => ∑ v : V, w v) := by
  intro hMw
  have hmod := ((exact_load_mod_q_order D (by omega : 2 ≤ 3)).2.2 w hsum hMw).1
  rw [hcard] at hmod
  norm_num [Nat.ModEq] at hmod

/-- Gordan's Alternative via `DATG.Core.DPCG` finite minimax: if `L` has no strict positive
witness on nonempty `V`, then there exists a probability vector `y : Simplex V` with `Lᵀ *ᵥ y ≤ 0`. -/
theorem gordan_of_not_hasStrictPosWitness [Fintype V] [Nonempty V] {L : Matrix V V ℝ}
    (hno : ¬ HasStrictPosWitness L) :
    ∃ y : DATG.Core.DPCG.Simplex V, ∀ j : V, (Lᵀ *ᵥ y) j ≤ 0 := by
  obtain ⟨x₀, y₀, hsaddle⟩ := DATG.Core.DPCG.exists_saddle_point (fun i j => L i j)
  have hcol_le : DATG.Core.DPCG.colMax (fun i j => L i j) y₀ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hrow_pos : 0 < DATG.Core.DPCG.rowMin (fun i j => L i j) x₀ := by linarith
    refine hno ⟨x₀, x₀.nonneg, fun i => ?_⟩
    exact lt_of_lt_of_le hrow_pos (DATG.Core.DPCG.rowMin_le (fun a b => L a b) x₀ i)
  refine ⟨y₀, fun j => ?_⟩
  have hle := le_trans (DATG.Core.DPCG.le_colMax (fun a b => L a b) y₀ j) hcol_le
  simpa [DATG.Core.DPCG.matTVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hle

/-- **Neon #36 Theorem 3B(1) (Zero-Slack Strict-Violation Lemma, all `q ≥ 2`):**
If `z > 0` satisfies `N *ᵥ z ≥ 0` everywhere and `(N *ᵥ z) x > 0` at some vertex `x`, then `N`
has a strict positive witness `N *ᵥ z' > 0` (`z' ≥ 0`), i.e., `¬ WeightedCH D q`. -/
theorem zero_slack_strict_violation [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) {z : V → ℝ}
    (hz : ∀ v : V, 0 < z v)
    (hge : ∀ v : V, 0 ≤ (chSignedMat D q *ᵥ z) v)
    (hstrict : ∃ x : V, 0 < (chSignedMat D q *ᵥ z) x) :
    HasStrictPosWitness (chSignedMat D q) := by
  obtain ⟨x, hx⟩ := hstrict
  have : Nonempty V := ⟨x⟩
  by_contra hno
  obtain ⟨y, hy⟩ := gordan_of_not_hasStrictPosWitness hno
  let N := chSignedMat D q
  have hswap : ∑ v : V, z v * (Nᵀ *ᵥ y) v = ∑ v : V, (N *ᵥ z) v * y v := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
  have hle0 : ∑ v : V, z v * (Nᵀ *ᵥ y) v ≤ 0 :=
    Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (le_of_lt (hz v)) (hy v)
  have hge0 : 0 ≤ ∑ v : V, (N *ᵥ z) v * y v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hge v) (y.nonneg v)
  have hsumR0 : ∑ v : V, (N *ᵥ z) v * y v = 0 := le_antisymm (hswap ▸ hle0) hge0
  have hterm_x : (N *ᵥ z) x * y x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => mul_nonneg (hge v) (y.nonneg v))).1 hsumR0
      x (Finset.mem_univ x)
  have hyx0 : y x = 0 := (mul_eq_zero.1 hterm_x).resolve_left (ne_of_gt hx)
  have hsumL0 : ∑ v : V, z v * (-(Nᵀ *ᵥ y) v) = 0 := by
    have hneg : ∑ v : V, z v * (-(Nᵀ *ᵥ y) v) = -∑ v : V, z v * (Nᵀ *ᵥ y) v := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hNty0 : ∀ v : V, (Nᵀ *ᵥ y) v = 0 := by
    intro v
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => mul_nonneg (le_of_lt (hz u)) (neg_nonneg.2 (hy u)))).1 hsumL0 v (Finset.mem_univ v)
    have hneg0 : -(Nᵀ *ᵥ y) v = 0 := (mul_eq_zero.1 hterm).resolve_left (ne_of_gt (hz v))
    linarith
  have hMop_y : chLoadMat D.op q *ᵥ y = fun _ => (1 : ℝ) := by
    ext v
    have hv := hNty0 v
    rw [show Nᵀ = chSignedMat D.op q from chSignedMat_transpose_eq_op D q,
      chSignedMat, sub_allOnes_mulVec] at hv
    have hsum1 : ∑ j : V, y j = 1 := y.sum_eq_one
    linarith
  have hy_ne : ∀ v : V, y v ≠ 0 :=
    ((exact_load_mod_q_order D.op hq).2.1 y 1 one_ne_zero hMop_y).1
  exact hy_ne x hyx0

/-- Adding a single non-loop arc `(i₀, j₀)` to `D`. -/
def addArc (D : Digraph V) (i₀ j₀ : V) (hne : i₀ ≠ j₀) : Digraph V where
  adj a b := D.adj a b ∨ (a = i₀ ∧ b = j₀)
  loopless a := by
    rintro (h | ⟨rfl, hEq⟩)
    · exact D.loopless a h
    · exact hne hEq

private lemma weightedCH_of_fin_bound {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {n q : ℕ} {H : Digraph W} (hle : Fintype.card W ≤ n) (hQH : GaloisResidual.QFree H q)
    (hCH : ∀ (m : ℕ) (G : Digraph (Fin m)), 0 < m → m ≤ n → GaloisResidual.QFree G q →
      WeightedCH G q) :
    WeightedCH H q := by
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  exact (weightedCH_comap_iff H e q).1
    (hCH (Fintype.card W) (H.comap e) Fintype.card_pos hle (qFree_comap' H e hQH))

/-- **Neon #36 Theorem 3B(2) (Gordan + Mod-`q` Exact-Load Structural Rigidity, all `q ≥ 2`):**
Suppose `D ∈ QFree(q)` (`q ≥ 2`, nonempty `V`) has a strictly positive exact-load solution `w > 0`
with `chSignedMat D q *ᵥ w = 0`, and weighted `CH(q)` holds on all `QFree(q)` digraphs of order
`≤ |V|`. Then:
1. `|V| ≡ 1 [MOD q]`;
2. `p = ((chLoadMat D q)ᵀ)⁻¹ *ᵥ 1` is strictly positive (`∀ v, 0 < p v`) and satisfies
   `(chSignedMat D q)ᵀ *ᵥ p = 0`;
3. `D` is strongly connected (`D.IsStronglyConnected`);
4. `D` is arc-saturated in `QFree(q)`: adding any missing non-loop arc destroys `QFree(q)`;
5. `D` has bilateral open-neighborhood antichains (`u ≠ v → ¬ (I_u ⊆ I_v) ∧ ¬ (O_u ⊆ O_v)`). -/
theorem exact_load_gordan_rigidity [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree D q)
    {w : V → ℝ} (hw : ∀ v : V, 0 < w v) (hexact : chSignedMat D q *ᵥ w = 0)
    (hCH : ∀ (m : ℕ) (H : Digraph (Fin m)), 0 < m → m ≤ Fintype.card V →
      GaloisResidual.QFree H q → WeightedCH H q) :
    let p : V → ℝ := ((chLoadMat D q)ᵀ)⁻¹ *ᵥ fun _ => 1
    Fintype.card V ≡ 1 [MOD q] ∧
    (∀ v : V, 0 < p v) ∧
    (chSignedMat D q)ᵀ *ᵥ p = 0 ∧
    D.IsStronglyConnected ∧
    (∀ (i j : V) (hij : i ≠ j), ¬ D.adj i j → ¬ GaloisResidual.QFree (addArc D i j hij) q) ∧
    (∀ u v : V, u ≠ v → ¬ (inNbhd D u ⊆ inNbhd D v) ∧ ¬ (outNbhd D u ⊆ outNbhd D v)) := by
  dsimp only
  have hw_sum_pos : 0 < ∑ v : V, w v :=
    Finset.sum_pos (fun v _ => hw v) Finset.univ_nonempty
  have hMw : chLoadMat D q *ᵥ w = fun _ => ∑ v : V, w v := by
    ext v
    have hv := congrFun hexact v
    rw [chSignedMat, sub_allOnes_mulVec, Pi.zero_apply] at hv
    linarith
  -- 1. `|V| ≡ 1 [MOD q]`
  have hcard_mod : Fintype.card V ≡ 1 [MOD q] :=
    ((exact_load_mod_q_order D hq).2.2 w (ne_of_gt hw_sum_pos) hMw).1
  -- 2. Dual positive solution `p = (Mᵀ)⁻¹ *ᵥ 1 > 0`
  have hWD : WeightedCH D q := weightedCH_of_fin_bound le_rfl hQ hCH
  obtain ⟨y, hy⟩ := gordan_of_not_hasStrictPosWitness
    ((not_weightedCH_iff_hasStrictPosWitness D q).not.1 (not_not.2 hWD))
  have hswap : ∑ v : V, w v * ((chSignedMat D q)ᵀ *ᵥ y) v =
      ∑ v : V, (chSignedMat D q *ᵥ w) v * y v := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
  have hsum0 : ∑ v : V, w v * (-((chSignedMat D q)ᵀ *ᵥ y) v) = 0 := by
    have h1 : ∑ v : V, (chSignedMat D q *ᵥ w) v * y v = 0 := by simp [hexact]
    have h2 : ∑ v : V, w v * (-((chSignedMat D q)ᵀ *ᵥ y) v) =
        -∑ v : V, w v * ((chSignedMat D q)ᵀ *ᵥ y) v := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    linarith
  have hNty0 : (chSignedMat D q)ᵀ *ᵥ y = 0 := by
    ext v
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => mul_nonneg (le_of_lt (hw u)) (neg_nonneg.2 (hy u)))).1 hsum0 v (Finset.mem_univ v)
    have hneg0 : -((chSignedMat D q)ᵀ *ᵥ y) v = 0 := (mul_eq_zero.1 hterm).resolve_left (ne_of_gt (hw v))
    simp only [Pi.zero_apply]
    linarith
  have hMty1 : (chLoadMat D q)ᵀ *ᵥ y = fun _ => (1 : ℝ) := by
    ext v
    have hv := congrFun hNty0 v
    rw [chSignedMat, Matrix.transpose_sub, allOnes_transpose, sub_allOnes_mulVec, Pi.zero_apply] at hv
    have hsum1 : ∑ j : V, y j = 1 := y.sum_eq_one
    linarith
  have huMt : IsUnit (chLoadMat D q)ᵀ.det := by
    rw [Matrix.det_transpose]
    exact (ch_loadMat_det_mod_q_eq_one D hq).2.2.2
  have hp_eq_y : ((chLoadMat D q)ᵀ)⁻¹ *ᵥ (fun _ => 1) = y := by
    calc ((chLoadMat D q)ᵀ)⁻¹ *ᵥ (fun _ => 1)
        = ((chLoadMat D q)ᵀ)⁻¹ *ᵥ ((chLoadMat D q)ᵀ *ᵥ y) := by rw [hMty1]
      _ = (((chLoadMat D q)ᵀ)⁻¹ * (chLoadMat D q)ᵀ) *ᵥ y := Matrix.mulVec_mulVec _ _ _
      _ = (1 : Matrix V V ℝ) *ᵥ y := by rw [Matrix.nonsing_inv_mul _ huMt]
      _ = y := Matrix.one_mulVec y
  have hy_pos : ∀ v : V, 0 < y v := fun v => by
    have hne : y v ≠ 0 := ((exact_load_mod_q_order D.op hq).2.1 y 1 one_ne_zero
      (by rwa [← chLoadMat_transpose_eq_op])).1 v
    exact lt_of_le_of_ne (y.nonneg v) (Ne.symm hne)
  -- 3. Strong connectivity
  have hstrong : D.IsStronglyConnected := by
    intro u v
    let R : Finset V := Finset.univ.filter fun x => D.Reaches u x
    have huR : u ∈ R := Finset.mem_filter.2 ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
    have hRne : R.Nonempty := ⟨u, huR⟩
    have hRclosed : ∀ x ∈ R, ∀ y : V, D.adj x y → y ∈ R := fun x hx y hxy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ y,
        Relation.ReflTransGen.tail (Finset.mem_filter.1 hx).2 hxy⟩
    have hRuniv : R = Finset.univ := by
      by_contra hne
      obtain ⟨z, hzR⟩ : ∃ z : V, z ∉ R := by
        by_contra hall; push Not at hall
        exact hne (Finset.eq_univ_iff_forall.2 hall)
      have hmass_lt : mass w R < mass w Finset.univ := by
        have hsub : insert z R ⊆ Finset.univ := Finset.subset_univ _
        have hmono := mass_mono (fun x => le_of_lt (hw x)) hsub
        unfold mass at hmono ⊢
        rw [Finset.sum_insert hzR] at hmono
        linarith [hw z]
      have : Nonempty {x : V // x ∈ R} := hRne.to_subtype
      have hWR : WeightedCH (D.induce R) q :=
        weightedCH_of_fin_bound (by rw [Fintype.card_coe]; exact Finset.card_le_univ R)
          (qFree_induce' D R hQ) hCH
      obtain ⟨x, hxR, hle⟩ := (weightedCH_induce_iff D R q).1 hWR w (fun a _ => le_of_lt (hw a))
      have hout_sub : outNbhd D x ⊆ R := fun y hy => hRclosed x hxR y (mem_outNbhd.1 hy)
      rw [Finset.inter_eq_left.2 hout_sub] at hle
      have hx_eq : w x + (q : ℝ) * mass w (outNbhd D x) = mass w Finset.univ := by
        have := congrFun hMw x
        rwa [chLoadMat_mulVec] at this
      linarith
    have hvR : v ∈ R := by rw [hRuniv]; exact Finset.mem_univ v
    exact (Finset.mem_filter.1 hvR).2
  -- 4. Arc-saturation in `QFree(q)`
  have hsat : ∀ (i j : V) (hij : i ≠ j), ¬ D.adj i j →
      ¬ GaloisResidual.QFree (addArc D i j hij) q := by
    intro i j hij hno hQ'
    let D' := addArc D i j hij
    have hge' : ∀ v : V, 0 ≤ (chSignedMat D' q *ᵥ w) v := by
      intro v
      rw [chSignedMat_mulVec]
      have hsubO : outNbhd D v ⊆ outNbhd D' v := fun x hx =>
        (mem_outNbhd (D := D')).2 (Or.inl ((mem_outNbhd (D := D)).1 hx))
      have hmono := mass_mono (fun x => le_of_lt (hw x)) hsubO
      have hv0 := congrFun hexact v
      rw [chSignedMat_mulVec, Pi.zero_apply] at hv0
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hstr' : 0 < (chSignedMat D' q *ᵥ w) i := by
      rw [chSignedMat_mulVec]
      have hout' : outNbhd D' i = insert j (outNbhd D i) := by
        ext x; simp only [mem_outNbhd, D', addArc, Finset.mem_insert]; tauto
      have hj_not : j ∉ outNbhd D i := by simp [mem_outNbhd, hno]
      rw [hout', mass, Finset.sum_insert hj_not]
      have hv0 := congrFun hexact i
      rw [chSignedMat_mulVec, Pi.zero_apply, mass] at hv0
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hwj : 0 < w j := hw j
      nlinarith
    have hfail := zero_slack_strict_violation hq hw hge' ⟨i, hstr'⟩
    exact (not_weightedCH_iff_hasStrictPosWitness D' q).2 hfail
      (weightedCH_of_fin_bound le_rfl hQ' hCH)
  -- 5. Bilateral open-neighborhood antichains
  have hin_anti_gen : ∀ (G : Digraph V) (z : V → ℝ), GaloisResidual.QFree G q → (∀ x, 0 < z x) →
      chSignedMat G q *ᵥ z = 0 → ∀ u v : V, u ≠ v → ¬ (inNbhd G u ⊆ inNbhd G v) := by
    intro G z hQG hz hGz u v huv hsub
    have hno_vu : ¬ G.adj v u := fun hvu =>
      G.loopless v (mem_inNbhd.1 (hsub (mem_inNbhd.2 hvu)))
    let S : Finset V := Finset.univ.erase u
    have hvS : v ∈ S := Finset.mem_erase.2 ⟨huv.symm, Finset.mem_univ v⟩
    have hSne : S.Nonempty := ⟨v, hvS⟩
    have : Nonempty {x : V // x ∈ S} := hSne.to_subtype
    let z' : {x : V // x ∈ S} → ℝ := fun x => if x.1 = v then z v + z u else z x.1
    have hz'_pos : ∀ x, 0 < z' x := fun x => by
      dsimp only [z']; split_ifs
      · exact add_pos (hz v) (hz u)
      · exact hz x.1
    have hsum_z' : ∑ x : {x : V // x ∈ S}, z' x = ∑ x : V, z x := by
      dsimp only [z']
      rw [Finset.univ_eq_attach, Finset.sum_attach S (fun x => if x = v then z v + z u else z x)]
      have hsplit : ∑ x ∈ S, (if x = v then z v + z u else z x) =
          (∑ x ∈ S, z x) + z u := by
        have hrew : ∀ x ∈ S, (if x = v then z v + z u else z x) =
            z x + (if x = v then z u else 0) := fun x _ => by
          split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' S v]
        simp [hvS]
      rw [hsplit, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    have hge' : ∀ x : {x : V // x ∈ S}, 0 ≤ (chSignedMat (G.induce S) q *ᵥ z') x := by
      intro x
      have hx_ne_u : x.1 ≠ u := (Finset.mem_erase.1 x.2).1
      rw [chSignedMat_mulVec]
      have hout_eq : mass z' (outNbhd (G.induce S) x) =
          mass z (outNbhd G x.1) +
            (if G.adj x.1 v then z u else 0) - (if G.adj x.1 u then z u else 0) := by
        have h1 : mass z' (outNbhd (G.induce S) x) =
            ∑ y ∈ outNbhd G x.1 ∩ S, (if y = v then z v + z u else z y) := by
          unfold mass
          refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro y hy
            exact Finset.mem_inter.2
              ⟨(mem_outNbhd (D := G)).2 ((mem_outNbhd (D := G.induce S)).1 hy), y.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro y hy
            rcases Finset.mem_inter.1 hy with ⟨hyO, hyS⟩
            exact ⟨⟨y, hyS⟩, (mem_outNbhd (D := G.induce S)).2 ((mem_outNbhd (D := G)).1 hyO), rfl⟩
        rw [h1]
        have hrew : ∀ y ∈ outNbhd G x.1 ∩ S,
            (if y = v then z v + z u else z y) = z y + (if y = v then z u else 0) := fun y _ => by
          split_ifs with h
          · subst h; ring
          · ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_ite_eq' (outNbhd G x.1 ∩ S) v]
        have hv_mem : v ∈ outNbhd G x.1 ∩ S ↔ G.adj x.1 v := by
          simp [mem_outNbhd, hvS]
        simp only [hv_mem]
        have hsdiff : outNbhd G x.1 ∩ S = (outNbhd G x.1).erase u := by
          ext y; simp [S, Finset.mem_inter, Finset.mem_erase, and_comm]
        rw [hsdiff]
        have herase : (∑ y ∈ (outNbhd G x.1).erase u, z y) + (if G.adj x.1 u then z u else 0) =
            mass z (outNbhd G x.1) := by
          by_cases hxu : G.adj x.1 u
          · have huO : u ∈ outNbhd G x.1 := mem_outNbhd.2 hxu
            simp only [hxu, ↓reduceIte, mass]
            exact Finset.sum_erase_add _ _ huO
          · have huO : u ∉ outNbhd G x.1 := by simp [mem_outNbhd, hxu]
            simp only [hxu, ↓reduceIte, add_zero, mass, Finset.erase_eq_of_notMem huO]
        linarith
      have hgain : (if G.adj x.1 u then z u else 0) ≤ (if G.adj x.1 v then z u else 0) := by
        by_cases hxu : G.adj x.1 u
        · have hxv : G.adj x.1 v := mem_inNbhd.1 (hsub (mem_inNbhd.2 hxu))
          simp [hxu, hxv]
        · simp only [hxu, ↓reduceIte]
          split_ifs
          · exact le_of_lt (hz u)
          · exact le_rfl
      have hzx_le : z x.1 ≤ z' x := by
        dsimp only [z']
        split_ifs with h
        · rw [h]; linarith [hz u]
        · exact le_rfl
      have hx0 := congrFun hGz x.1
      rw [chSignedMat_mulVec, Pi.zero_apply] at hx0
      have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have htot : mass z' Finset.univ = mass z Finset.univ := hsum_z'
      nlinarith
    have hstr_v : 0 < (chSignedMat (G.induce S) q *ᵥ z') ⟨v, hvS⟩ := by
      rw [chSignedMat_mulVec]
      have hout_v : mass z' (outNbhd (G.induce S) ⟨v, hvS⟩) = mass z (outNbhd G v) := by
        have h1 : mass z' (outNbhd (G.induce S) ⟨v, hvS⟩) =
            ∑ y ∈ outNbhd G v ∩ S, (if y = v then z v + z u else z y) := by
          unfold mass
          refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro y hy
            exact Finset.mem_inter.2
              ⟨(mem_outNbhd (D := G)).2 ((mem_outNbhd (D := G.induce S)).1 hy), y.2⟩
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro y hy
            rcases Finset.mem_inter.1 hy with ⟨hyO, hyS⟩
            exact ⟨⟨y, hyS⟩, (mem_outNbhd (D := G.induce S)).2 ((mem_outNbhd (D := G)).1 hyO), rfl⟩
        rw [h1]
        have hsubS : outNbhd G v ⊆ S := fun y hy =>
          Finset.mem_erase.2 ⟨fun hyu => hno_vu (hyu ▸ mem_outNbhd.1 hy), Finset.mem_univ y⟩
        rw [Finset.inter_eq_left.2 hsubS]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hvy : G.adj v y := mem_outNbhd.1 hy
        have hyv : y ≠ v := fun heq => G.loopless v (heq ▸ hvy)
        simp [hyv]
      have hv0 := congrFun hGz v
      rw [chSignedMat_mulVec, Pi.zero_apply] at hv0
      have hzv : z' ⟨v, hvS⟩ = z v + z u := by simp [z']
      have htot : mass z' Finset.univ = mass z Finset.univ := hsum_z'
      rw [hzv, hout_v, htot]
      linarith [hz u]
    have hfail := zero_slack_strict_violation hq hz'_pos hge' ⟨⟨v, hvS⟩, hstr_v⟩
    have hWS : WeightedCH (G.induce S) q :=
      weightedCH_of_fin_bound (by rw [Fintype.card_coe]; exact Finset.card_le_univ S)
        (qFree_induce' G S hQG) hCH
    exact (not_weightedCH_iff_hasStrictPosWitness (G.induce S) q).2 hfail hWS
  have hanti : ∀ u v : V, u ≠ v → ¬ (inNbhd D u ⊆ inNbhd D v) ∧ ¬ (outNbhd D u ⊆ outNbhd D v) := by
    intro u v huv
    refine ⟨hin_anti_gen D w hQ hw hexact u v huv, ?_⟩
    have hop_in : ∀ x : V, inNbhd D.op x = outNbhd D x := fun x => by
      ext a; simp [mem_inNbhd, mem_outNbhd, Digraph.op]
    rw [← hop_in u, ← hop_in v]
    exact hin_anti_gen D.op y ((qFree_op_iff D q).2 hQ) hy_pos
      (by rwa [← chSignedMat_transpose_eq_op]) u v huv
  refine ⟨hcard_mod, ?_, ?_, hstrong, hsat, hanti⟩
  · rwa [hp_eq_y]
  · rwa [hp_eq_y]

end Block3ExactLoadRigidity

/-! ## Block 4: Weight-Universal Reducible Shores, Cut-Vertex Dichotomy, 1-Sum/Block-Cactus Closure, Degree-1 Rigidity, & Bilateral Cut-Flow (`Neon #36 Theorems 2B–2D`) -/

section Block4ShoreReplacementAndBlockCactus

variable {V : Type*}

private lemma exists_optimal_replacement [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (K : Finset V) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) :
    ∃ zStar : V → ℝ, IsReplacement (chLoadMat D q) K w zStar ∧
      ∑ i ∈ K, zStar i = minReplacementCost (chLoadMat D q) K w := by
  let M := chLoadMat D q
  have hM_nn : ∀ i j : V, 0 ≤ M i j := chLoadMat_nonneg D q
  have hdiag : ∀ i ∈ K, 0 < M i i := fun i _ => by
    dsimp only [M]; rw [chLoadMat_diag]; exact zero_lt_one
  obtain ⟨⟨zStar, lamStar, hzStar, hlamStar, hval⟩, _⟩ :=
    shore_replacement_lp_duality hM_nn hdiag (fun j _ => hw j)
  have hweak : ∀ z : V → ℝ, IsReplacement M K w z →
      ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j ≤ ∑ i ∈ K, z i := by
    intro z hz
    calc ∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j
        ≤ ∑ i ∈ K, lamStar i * ∑ j ∈ K, M i j * z j :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hz.2 i hi) (hlamStar.1 i hi)
      _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lamStar i) * z j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ K, 1 * z j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlamStar.2 j hj) (hz.1 j hj)
      _ = ∑ j ∈ K, z j := by simp
  refine ⟨zStar, hzStar, ?_⟩
  unfold minReplacementCost
  apply le_antisymm
  · refine le_csInf ⟨∑ i ∈ K, zStar i, zStar, hzStar, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hval]
    exact hweak z hz
  · refine csInf_le ⟨∑ i ∈ K, lamStar i * ∑ j ∈ Kᶜ, M i j * w j, ?_⟩ ⟨zStar, hzStar, rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hweak z hz

/-- **Neon #36 Theorem 2B (Exact Characterization of Weight-Universal Reducible Shores, all `q ≥ 2`):**
For any digraph `D`, `q ≥ 2`, and shore `K : Finset V`,
`(∀ w ≥ 0, minReplacementCost (chLoadMat D q) K w ≤ w(Kᶜ))` holds if and only if `K` is a
**common-successor shore**: every `f ∈ Kᶜ` either has `I_f ∩ K = ∅` or has a vertex `c ∈ K`
receiving an arc from every `i ∈ I_f ∩ K`. -/
theorem weight_universal_reducible_shore_iff [Fintype V] [DecidableEq V]
    (D : Digraph V) {q : ℕ} (hq : 2 ≤ q) (K : Finset V) :
    (∀ w : V → ℝ, (∀ v : V, 0 ≤ w v) →
      minReplacementCost (chLoadMat D q) K w ≤ ∑ j ∈ Kᶜ, w j) ↔
    (∀ f ∈ Kᶜ, inNbhd D f ∩ K = ∅ ∨ ∃ c ∈ K, ∀ i ∈ inNbhd D f ∩ K, D.adj i c) := by
  let M := chLoadMat D q
  constructor
  · intro hle f hf
    by_cases hemp : inNbhd D f ∩ K = ∅
    · exact Or.inl hemp
    · right
      have hne_in : (inNbhd D f ∩ K).Nonempty := Finset.nonempty_iff_ne_empty.2 hemp
      let w : V → ℝ := fun v => if v = f then 1 else 0
      have hw0 : ∀ v : V, 0 ≤ w v := fun v => by dsimp only [w]; split_ifs <;> norm_num
      obtain ⟨z, hz_rep, hz_eq⟩ := exists_optimal_replacement (D := D) (q := q) K hw0
      have hwF : ∑ j ∈ Kᶜ, w j = 1 := by
        dsimp only [w]
        rw [Finset.sum_ite_eq' Kᶜ f]
        simp [hf]
      have hz_sum_le : ∑ k ∈ K, z k ≤ 1 := by
        rw [hz_eq, ← hwF]
        exact hle w hw0
      have hrow_ge : ∀ i ∈ inNbhd D f ∩ K, 1 ≤ ∑ k ∈ outNbhd D i ∩ K, z k := by
        intro i hi
        have hiK : i ∈ K := (Finset.mem_inter.1 hi).2
        have hif : D.adj i f := mem_inNbhd.1 (Finset.mem_inter.1 hi).1
        have hne_if : i ≠ f := fun heq => D.loopless i (heq ▸ hif)
        have hrhs : ∑ j ∈ Kᶜ, M i j * w j = (q : ℝ) := by
          dsimp only [w]
          have hrew : ∀ j ∈ Kᶜ, M i j * (if j = f then (1 : ℝ) else 0) =
              if j = f then M i j else 0 := fun j _ => by split_ifs <;> ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' Kᶜ f]
          simp [hf, M, chLoadMat, adjMat, hne_if, hif]
        have hlhs : ∑ k ∈ K, M i k * z k = z i + (q : ℝ) * ∑ k ∈ outNbhd D i ∩ K, z k := by
          have hrew : ∀ k ∈ K, M i k * z k =
              (if i = k then z k else 0) + (q : ℝ) * (if D.adj i k then z k else 0) := by
            intro k _
            simp only [M, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
              Matrix.of_apply, smul_eq_mul]
            split_ifs <;> ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_ite_eq K i z]
          simp only [hiK, ↓reduceIte]
          congr 2
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp [Finset.mem_filter, Finset.mem_inter, mem_outNbhd, and_comm]
        have hrep_i := hz_rep.2 i hiK
        rw [hrhs, hlhs] at hrep_i
        have hi_not : i ∉ outNbhd D i ∩ K := by simp [mem_outNbhd, D.loopless i]
        have hsub : insert i (outNbhd D i ∩ K) ⊆ K :=
          Finset.insert_subset_iff.2 ⟨hiK, Finset.inter_subset_right⟩
        have hzi_add : z i + ∑ k ∈ outNbhd D i ∩ K, z k ≤ 1 := by
          have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hz_rep.1 k hk
          rw [Finset.sum_insert hi_not] at hmono
          linarith
        have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      obtain ⟨i₀, hi₀⟩ := hne_in
      have hsum_pos : 0 < ∑ k ∈ K, z k := by
        have h1 : 1 ≤ ∑ k ∈ outNbhd D i₀ ∩ K, z k := hrow_ge i₀ hi₀
        have h2 : ∑ k ∈ outNbhd D i₀ ∩ K, z k ≤ ∑ k ∈ K, z k :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k hk _ => hz_rep.1 k hk
        linarith
      obtain ⟨c, hcK, hzc_pos⟩ : ∃ c ∈ K, 0 < z c := by
        by_contra hall
        push Not at hall
        have h0 : ∑ k ∈ K, z k ≤ 0 := Finset.sum_nonpos fun k hk => hall k hk
        linarith
      refine ⟨c, hcK, fun i hi => ?_⟩
      by_contra hno
      have hc_not : c ∉ outNbhd D i ∩ K := by simp [mem_outNbhd, hno]
      have hsub : insert c (outNbhd D i ∩ K) ⊆ K :=
        Finset.insert_subset_iff.2 ⟨hcK, Finset.inter_subset_right⟩
      have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hz_rep.1 k hk
      rw [Finset.sum_insert hc_not] at hmono
      have h1 := hrow_ge i hi
      linarith
  · intro hcs w hw
    by_cases hKemp : K = ∅
    · subst hKemp
      obtain ⟨zStar, _, hz_eq⟩ := exists_optimal_replacement (D := D) (q := q) ∅ hw
      rw [← hz_eq, Finset.sum_empty]
      exact Finset.sum_nonneg fun j _ => hw j
    · obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.2 hKemp
      have hex_map : ∀ f : V, f ∈ Kᶜ → ∃ c ∈ K, ∀ i ∈ inNbhd D f ∩ K, D.adj i c := by
        intro f hf
        rcases hcs f hf with hemp | hex
        · exact ⟨k₀, hk₀, fun i hi => by rw [hemp] at hi; exact (Finset.notMem_empty i hi).elim⟩
        · exact hex
      choose π hπ_mem hπ_adj using hex_map
      let z : V → ℝ := fun k => ∑ f ∈ Kᶜ, if h : f ∈ Kᶜ then (if π f h = k then w f else 0) else 0
      have hz_rep : IsReplacement M K w z := by
        refine ⟨fun k _ => Finset.sum_nonneg fun f hf => by
          simp only [hf, ↓reduceDIte]
          split_ifs
          · exact hw f
          · exact le_rfl, fun i hi => ?_⟩
        have hsum : ∑ k ∈ K, M i k * z k =
            ∑ f ∈ Kᶜ, if h : f ∈ Kᶜ then M i (π f h) * w f else 0 := by
          simp_rw [z, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f hf => ?_
          simp only [hf, ↓reduceDIte]
          have hterm : ∑ k ∈ K, M i k * (if π f hf = k then w f else 0) =
              ∑ k ∈ K, if π f hf = k then M i k * w f else 0 :=
            Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
          rw [hterm, Finset.sum_ite_eq K (π f hf) (fun k => M i k * w f)]
          simp only [hπ_mem f hf, ↓reduceIte]
        rw [hsum]
        refine Finset.sum_le_sum fun f hf => ?_
        simp only [hf, ↓reduceDIte]
        have hMle : M i f ≤ M i (π f hf) := by
          have hne_if : i ≠ f := fun heq => (Finset.mem_compl.1 hf) (heq ▸ hi)
          by_cases hif : D.adj i f
          · have hic : D.adj i (π f hf) :=
              hπ_adj f hf i (Finset.mem_inter.2 ⟨mem_inNbhd.2 hif, hi⟩)
            simp only [M, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
              Matrix.of_apply, smul_eq_mul, hne_if, hif, hic, ↓reduceIte, zero_add, mul_one]
            split_ifs <;> linarith
          · have hMf0 : M i f = 0 := by
              simp [M, chLoadMat, adjMat, hne_if, hif]
            rw [hMf0]
            exact chLoadMat_nonneg D q i (π f hf)
        exact mul_le_mul_of_nonneg_right hMle (hw f)
      have hz_sum : ∑ k ∈ K, z k = ∑ f ∈ Kᶜ, w f := by
        dsimp only [z]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f hf => ?_
        simp only [hf, ↓reduceDIte, Finset.sum_ite_eq K (π f hf) (fun _ => w f), hπ_mem f hf,
          ↓reduceIte]
      have hbdd : BddBelow {s : ℝ | ∃ z' : V → ℝ, IsReplacement M K w z' ∧ s = ∑ k ∈ K, z' k} :=
        ⟨0, by rintro _ ⟨z', hz', rfl⟩; exact Finset.sum_nonneg fun k hk => hz'.1 k hk⟩
      rw [← hz_sum]
      exact csInf_le hbdd ⟨z, hz_rep, rfl⟩

private lemma minimal_support_not_commonSuccessor_shore [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hmin : IsMinimalPosSupport (chSignedMat D q))
    {K : Finset V} (hKne : K.Nonempty) (hKuniv : K ≠ Finset.univ) :
    ¬ (∀ f ∈ Kᶜ, inNbhd D f ∩ K = ∅ ∨ ∃ c ∈ K, ∀ i ∈ inNbhd D f ∩ K, D.adj i c) := by
  intro hcs
  obtain ⟨w, hw0, hwgt⟩ := (hasStrictPosWitness_sub_allOnes_iff (chLoadMat D q)).1 hmin.1
  have hgt := (minimal_support_shore_packing_gt_outside_mass (chLoadMat_nonneg D q)
    (fun i => by rw [chLoadMat_diag]; exact zero_lt_one) hmin hw0 hwgt hKne hKuniv).1
  have hle := (weight_universal_reducible_shore_iff D hq K).2 hcs w hw0
  linarith

/-- **Neon #36 Theorem 2C(2) (Strong Cut-Vertex Dichotomy, all `q ≥ 2`):**
If `v` is a strong cut-vertex (`V \ {v} = A ⊔ B`, no arcs `A → B`) in a minimal-support weighted
`CH(q)` failure `D`, then necessarily `O_v ⊆ B` AND `I_v ⊆ A`! -/
theorem minimal_failure_cutVertex_dichotomy [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hmin : IsMinimalPosSupport (chSignedMat D q))
    {v : V} {A B : Finset V}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hvA : v ∉ A) (hvB : v ∉ B) (hcover : insert v (A ∪ B) = Finset.univ)
    (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b) :
    outNbhd D v ⊆ B ∧ inNbhd D v ⊆ A := by
  have hout_gen : ∀ (G : Digraph V) (X Y : Finset V),
      IsMinimalPosSupport (chSignedMat G q) →
      X.Nonempty → Y.Nonempty → Disjoint X Y → v ∉ X → v ∉ Y →
      insert v (X ∪ Y) = Finset.univ → (∀ a ∈ X, ∀ b ∈ Y, ¬ G.adj a b) →
      outNbhd G v ⊆ Y := by
    intro G X Y hminG _ hYne hXY _ hvY hcov hnoXY
    have hno_vX : ∀ a ∈ X, ¬ G.adj v a := by
      intro a₀ ha₀ hva₀
      let K : Finset V := insert v X
      have hKne : K.Nonempty := ⟨v, Finset.mem_insert_self v X⟩
      have hKc : Kᶜ = Y := by
        ext x
        simp only [Finset.mem_compl, K, Finset.mem_insert]
        constructor
        · intro hx
          have hmem : x ∈ insert v (X ∪ Y) := by rw [hcov]; exact Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_union] at hmem
          rcases hmem with rfl | hxX | hxY
          · exact (hx (Or.inl rfl)).elim
          · exact (hx (Or.inr hxX)).elim
          · exact hxY
        · intro hxY
          rintro (rfl | hxX)
          · exact hvY hxY
          · exact Finset.disjoint_left.1 hXY hxX hxY
      have hKuniv : K ≠ Finset.univ := by
        intro heq
        obtain ⟨b, hb⟩ := hYne
        have hbKc : b ∈ Kᶜ := hKc ▸ hb
        exact (Finset.mem_compl.1 hbKc) (heq ▸ Finset.mem_univ b)
      refine minimal_support_not_commonSuccessor_shore hq hminG hKne hKuniv ?_
      intro f hf
      have hfY : f ∈ Y := hKc ▸ hf
      right
      refine ⟨a₀, Finset.mem_insert_of_mem ha₀, fun i hi => ?_⟩
      rcases Finset.mem_inter.1 hi with ⟨hif, hiK⟩
      rcases Finset.mem_insert.1 hiK with rfl | hiX
      · exact hva₀
      · exact (hnoXY i hiX f hfY (mem_inNbhd.1 hif)).elim
    intro x hx
    have hmem : x ∈ insert v (X ∪ Y) := by rw [hcov]; exact Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with rfl | hxX | hxY
    · exact (G.loopless x (mem_outNbhd.1 hx)).elim
    · exact (hno_vX x hxX (mem_outNbhd.1 hx)).elim
    · exact hxY
  refine ⟨hout_gen D A B hmin hAne hBne hdisj hvA hvB hcover hnoAB, ?_⟩
  have hmin_op : IsMinimalPosSupport (chSignedMat D.op q) := by
    rw [← chSignedMat_transpose_eq_op]
    exact (isMinimalPosSupport_transpose_iff (chSignedMat D q)).2 hmin
  have hcov_swap : insert v (B ∪ A) = Finset.univ := by rw [Finset.union_comm]; exact hcover
  have hout_op := hout_gen D.op B A hmin_op hBne hAne hdisj.symm hvB hvA hcov_swap
    (fun b hb a ha => hnoAB a ha b hb)
  intro x hx
  exact hout_op ((mem_outNbhd (D := D.op)).2 ((mem_inNbhd (D := D)).1 hx))

/-- A 1-sum decomposition `D = G₁ ∪_v G₂` at shared cut-vertex `v`: `V \ {v} = A ⊔ B` with
`A, B` nonempty and no arcs between `A` and `B` in either direction. -/
def IsOneSum [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ v ∉ A ∧ v ∉ B ∧
    insert v (A ∪ B) = Finset.univ ∧
    ∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b ∧ ¬ D.adj b a

/-- **Exact Equivalence `IsOneSum ↔ DirectedConnectivity.IsOneCut` (Astra §2.2):** -/
theorem isOneSum_iff_isOneCut [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) (A B : Finset V) :
    IsOneSum D v A B ↔ DATG.Core.DirectedConnectivity.IsOneCut D v A B :=
  DATG.Targets.CH.oneSum_partition_iff_isOneCut D v A B

/-- **Direct Non-Hereditary 1-Sum `WeightedCH` Closure (Astra §4.8, all `q : ℕ`):**
If `D` is a 1-sum along `(v, A, B)` whose two blocks `D[insert v A]` and `D[insert v B]` directly
satisfy `WeightedCH · q` (with NO hereditary hypothesis!), then `WeightedCH D q` holds directly. -/
theorem oneSum_direct_weighted_ch [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} {v : V} {A B : Finset V}
    (h1sum : IsOneSum D v A B)
    (hG1 : WeightedCH (D.induce (insert v A)) q)
    (hG2 : WeightedCH (D.induce (insert v B)) q) :
    WeightedCH D q :=
  DATG.Targets.CH.direct_oneCut_weighted_ch ((isOneSum_iff_isOneCut D v A B).mp h1sum) hG1 hG2

/-- **Direct Non-Hereditary Lexicographic Sub-Blowup `WeightedCH` Closure (Astra §4.8, all `q : ℕ`):**
For any `Subdigraph D (Digraph.lex B H)` where the base `B` and every fiber `H i` directly satisfy
`WeightedCH · q` (with NO hereditary hypothesis!), `WeightedCH D q` holds directly. -/
theorem subBlowup_direct_weighted_ch {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {B : Digraph ι} {H : ∀ i, Digraph (α i)} {D : Digraph (Σ i, α i)} {q : ℕ}
    (hsub : Subdigraph D (Digraph.lex B H))
    (hB : WeightedCH B q) (hH : ∀ i : ι, WeightedCH (H i) q) :
    WeightedCH D q :=
  DATG.Targets.CH.direct_subBlowup_weighted_ch hsub hB hH

/-- Direct non-hereditary lexicographic substitution `WeightedCH (Digraph.lex B H) q`. -/
theorem lex_direct_weighted_ch {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {B : Digraph ι} {H : ∀ i, Digraph (α i)} {q : ℕ}
    (hB : WeightedCH B q) (hH : ∀ i : ι, WeightedCH (H i) q) :
    WeightedCH (Digraph.lex B H) q :=
  subBlowup_direct_weighted_ch (fun _ _ h => h) hB hH

/-- **No 1-Sum Minimal Failure (`Neon #36 Theorem 2C(2)`):**
NO 1-sum `G₁ ∪_v G₂` can be a minimal-support weighted `CH(q)` failure (`q ≥ 2`). -/
theorem minimal_failure_no_oneSum [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) {v : V} {A B : Finset V}
    (h1sum : IsOneSum D v A B) :
    ¬ IsMinimalPosSupport (chSignedMat D q) := by
  intro hmin
  rcases h1sum with ⟨hAne, hBne, hdisj, hvA, hvB, hcov, hno⟩
  have h1 := (minimal_failure_cutVertex_dichotomy hq hmin hAne hBne hdisj hvA hvB hcov
    (fun a ha b hb => (hno a ha b hb).1)).1
  have hcov' : insert v (B ∪ A) = Finset.univ := by rw [Finset.union_comm]; exact hcov
  have h2 := (minimal_failure_cutVertex_dichotomy hq hmin hBne hAne hdisj.symm hvB hvA hcov'
    (fun b hb a ha => (hno a ha b hb).2)).1
  have hout_empty : outNbhd D v = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact Finset.disjoint_left.1 hdisj (h2 hx) (h1 hx)
  obtain ⟨w, hw0, hwpos⟩ := hmin.1
  have hw_strict : ∀ x : V, 0 < w x := minimal_support_witness_pos hmin hw0 hwpos
  have hv_pos := hwpos v
  rw [chSignedMat_mulVec, hout_empty] at hv_pos
  simp only [mass, Finset.sum_empty, mul_zero, add_zero] at hv_pos
  obtain ⟨a, ha⟩ := hAne
  have hva : a ≠ v := fun heq => hvA (heq ▸ ha)
  have hpair : w v + w a ≤ ∑ x : V, w x := by
    have hsub : ({v, a} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hw0 x
    rw [Finset.sum_pair hva.symm] at hmono
    exact hmono
  linarith [hw_strict a]

/-- No digraph with a one-way vertex cut `V = A ⊔ B` (no arcs `A → B`) can be a minimal failure. -/
private lemma minimal_failure_no_oneWay_cut [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) {A B : Finset V}
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hdisj : Disjoint A B)
    (hcov : A ∪ B = Finset.univ) (hnoAB : ∀ a ∈ A, ∀ b ∈ B, ¬ D.adj a b) :
    ¬ IsMinimalPosSupport (chSignedMat D q) := by
  intro hmin
  have hAc : Aᶜ = B := by
    ext x
    simp only [Finset.mem_compl]
    constructor
    · intro hx
      have hmem : x ∈ A ∪ B := by rw [hcov]; exact Finset.mem_univ x
      exact (Finset.mem_union.1 hmem).resolve_left hx
    · intro hxB hxA
      exact Finset.disjoint_left.1 hdisj hxA hxB
  have hAuniv : A ≠ Finset.univ := by
    intro heq
    obtain ⟨b, hb⟩ := hBne
    exact Finset.disjoint_left.1 hdisj (heq ▸ Finset.mem_univ b) hb
  refine minimal_support_not_commonSuccessor_shore hq hmin hAne hAuniv ?_
  intro f hf
  left
  have hfB : f ∈ B := hAc ▸ hf
  ext a
  simp only [Finset.mem_inter, mem_inNbhd, Finset.notMem_empty, iff_false, not_and]
  intro haf haA
  exact hnoAB a haA f hfB haf

/-- **Neon #36 Theorem 2C(2) (Exact Weighted `CH(q)` Closure Under 1-Sums, all `q ≥ 2`):**
If `D = G₁ ∪_v G₂` is a 1-sum at cut-vertex `v` whose two blocks `G₁ = D[insert v A]` and
`G₂ = D[insert v B]` satisfy hereditary weighted `CH(q)`, then `D` itself satisfies hereditary
weighted `CH(q)` (and in particular `WeightedCH D q`). -/
theorem oneSum_weighted_ch_closure [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) {v : V} {A B : Finset V}
    (h1sum : IsOneSum D v A B)
    (hG1 : HereditaryWeightedCH (D.induce (insert v A)) q)
    (hG2 : HereditaryWeightedCH (D.induce (insert v B)) q) :
    HereditaryWeightedCH D q ∧ WeightedCH D q := by
  have hhered : HereditaryWeightedCH D q := by
    intro T hTne
    by_contra hfail
    rw [not_weightedCH_iff_hasStrictPosWitness] at hfail
    have : Nonempty {x : V // x ∈ T} := hTne.to_subtype
    obtain ⟨Ssub, hSsub_ne, hminS⟩ := exists_minimalPosSupport_of_hasStrictPosWitness hfail
    let S : Finset V := Ssub.map ⟨Subtype.val, Subtype.val_injective⟩
    have hSne : S.Nonempty := hSsub_ne.map
    let eS : {x : {y : V // y ∈ T} // x ∈ Ssub} ≃ {x : V // x ∈ S} :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y =>
          ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.1 y.2; exact ha ▸ a.2⟩,
           by obtain ⟨a, ha, hval⟩ := Finset.mem_map.1 y.2
              have : (⟨y.1, hval ▸ a.2⟩ : {y : V // y ∈ T}) = a := Subtype.ext hval.symm
              simpa [this] using ha⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    have hmin_ind : IsMinimalPosSupport (chSignedMat (D.induce S) q) := by
      have hmat : principalSub (chSignedMat (D.induce T) q) Ssub =
          (chSignedMat (D.induce S) q).submatrix eS eS := by
        rw [chSignedMat_principalSub, chSignedMat_submatrix_equiv]
        rfl
      rw [hmat] at hminS
      refine ⟨(hasStrictPosWitness_reindex _ eS).1 hminS.1, fun U hUne hUuniv hUw => ?_⟩
      let U' : Finset {x : {y : V // y ∈ T} // x ∈ Ssub} := U.map eS.symm.toEmbedding
      have hU'ne : U'.Nonempty := hUne.map
      have hU'univ : U' ≠ Finset.univ := by
        intro heq
        apply hUuniv
        ext y
        simp only [Finset.mem_univ, iff_true]
        have hmem : eS.symm y ∈ U' := by rw [heq]; exact Finset.mem_univ _
        rcases Finset.mem_map.1 hmem with ⟨z, hz, heqz⟩
        exact (eS.symm.injective heqz) ▸ hz
      refine hminS.2 U' hU'ne hU'univ ?_
      let eU : {x : {a : {y : V // y ∈ T} // a ∈ Ssub} // x ∈ U'} ≃ {x : {y : V // y ∈ S} // x ∈ U} :=
        { toFun := fun x => ⟨eS x.1, by
            rcases Finset.mem_map.1 x.2 with ⟨z, hz, heqz⟩
            rw [← heqz]
            simpa only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hz⟩
          invFun := fun y => ⟨eS.symm y.1, Finset.mem_map.2 ⟨y.1, y.2, rfl⟩⟩
          left_inv := fun x => Subtype.ext (eS.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (eS.apply_symm_apply y.1) }
      have hsub_eq : principalSub ((chSignedMat (D.induce S) q).submatrix eS eS) U' =
          (principalSub (chSignedMat (D.induce S) q) U).submatrix eU eU := by
        ext i j
        rfl
      rw [hsub_eq, hasStrictPosWitness_reindex]
      exact hUw
    rcases h1sum with ⟨_, _, hdisj, hvA, hvB, hcov, hno⟩
    by_cases hSA : (S ∩ A).Nonempty
    · by_cases hSB : (S ∩ B).Nonempty
      · let SA' : Finset {x : V // x ∈ S} := Finset.univ.filter fun x => x.1 ∈ A
        let SB' : Finset {x : V // x ∈ S} := Finset.univ.filter fun x => x.1 ∈ B
        have hSA'ne : SA'.Nonempty := by
          obtain ⟨a, ha⟩ := hSA
          exact ⟨⟨a, (Finset.mem_inter.1 ha).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 ha).2⟩⟩
        have hSB'ne : SB'.Nonempty := by
          obtain ⟨b, hb⟩ := hSB
          exact ⟨⟨b, (Finset.mem_inter.1 hb).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_inter.1 hb).2⟩⟩
        have hdisj' : Disjoint SA' SB' := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact Finset.disjoint_left.1 hdisj (Finset.mem_filter.1 hx1).2 (Finset.mem_filter.1 hx2).2
        by_cases hvS : v ∈ S
        · have h1sum' : IsOneSum (D.induce S) ⟨v, hvS⟩ SA' SB' := by
            refine ⟨hSA'ne, hSB'ne, hdisj', by simp [SA', hvA], by simp [SB', hvB], ?_, ?_⟩
            · ext x
              simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true, SA', SB']
              have hmem : x.1 ∈ insert v (A ∪ B) := by rw [hcov]; exact Finset.mem_univ x.1
              simp only [Finset.mem_insert, Finset.mem_union] at hmem
              rcases hmem with hx | hx | hx
              · exact Or.inl (Subtype.ext hx)
              · exact Or.inr (Or.inl hx)
              · exact Or.inr (Or.inr hx)
            · intro a ha b hb
              exact hno a.1 (Finset.mem_filter.1 ha).2 b.1 (Finset.mem_filter.1 hb).2
          exact minimal_failure_no_oneSum hq h1sum' hmin_ind
        · have hcov' : SA' ∪ SB' = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              SA', SB']
            have hmem : x.1 ∈ insert v (A ∪ B) := by rw [hcov]; exact Finset.mem_univ x.1
            simp only [Finset.mem_insert, Finset.mem_union] at hmem
            rcases hmem with hx | hx | hx
            · exact (hvS (hx ▸ x.2)).elim
            · exact Or.inl hx
            · exact Or.inr hx
          exact minimal_failure_no_oneWay_cut hq hSA'ne hSB'ne hdisj' hcov'
            (fun a ha b hb => (hno a.1 (Finset.mem_filter.1 ha).2 b.1 (Finset.mem_filter.1 hb).2).1)
            hmin_ind
      · -- `S ∩ B = ∅` ⇒ `S ⊆ insert v A`, contradicting `hG1`
        have hSsub1 : S ⊆ insert v A := by
          intro x hxS
          have hmem : x ∈ insert v (A ∪ B) := by rw [hcov]; exact Finset.mem_univ x
          simp only [Finset.mem_insert, Finset.mem_union] at hmem ⊢
          rcases hmem with rfl | hxA | hxB
          · exact Or.inl rfl
          · exact Or.inr hxA
          · exact (hSB ⟨x, Finset.mem_inter.2 ⟨hxS, hxB⟩⟩).elim
        let S1 : Finset {x : V // x ∈ insert v A} := Finset.univ.filter fun x => x.1 ∈ S
        have hS1ne : S1.Nonempty := by
          obtain ⟨x, hxS⟩ := hSne
          exact ⟨⟨x, hSsub1 hxS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS⟩⟩
        let e1 : {x : {y : V // y ∈ insert v A} // x ∈ S1} ≃ {x : V // x ∈ S} :=
          { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
            invFun := fun y => ⟨⟨y.1, hSsub1 y.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl }
        have hW1 : WeightedCH (D.induce S) q := by
          have h := hG1 S1 hS1ne
          have hcomap : (D.induce (insert v A)).induce S1 = (D.induce S).comap e1 := rfl
          rw [hcomap, weightedCH_comap_iff] at h
          exact h
        exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) q).2 hmin_ind.1 hW1
    · -- `S ∩ A = ∅` ⇒ `S ⊆ insert v B`, contradicting `hG2`
      have hSsub2 : S ⊆ insert v B := by
        intro x hxS
        have hmem : x ∈ insert v (A ∪ B) := by rw [hcov]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_union] at hmem ⊢
        rcases hmem with rfl | hxA | hxB
        · exact Or.inl rfl
        · exact (hSA ⟨x, Finset.mem_inter.2 ⟨hxS, hxA⟩⟩).elim
        · exact Or.inr hxB
      let S2 : Finset {x : V // x ∈ insert v B} := Finset.univ.filter fun x => x.1 ∈ S
      have hS2ne : S2.Nonempty := by
        obtain ⟨x, hxS⟩ := hSne
        exact ⟨⟨x, hSsub2 hxS⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxS⟩⟩
      let e2 : {x : {y : V // y ∈ insert v B} // x ∈ S2} ≃ {x : V // x ∈ S} :=
        { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.1 x.2).2⟩
          invFun := fun y => ⟨⟨y.1, hSsub2 y.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      have hW2 : WeightedCH (D.induce S) q := by
        have h := hG2 S2 hS2ne
        have hcomap : (D.induce (insert v B)).induce S2 = (D.induce S).comap e2 := rfl
        rw [hcomap, weightedCH_comap_iff] at h
        exact h
      exact (not_weightedCH_iff_hasStrictPosWitness (D.induce S) q).2 hmin_ind.1 hW2
  refine ⟨hhered, ?_⟩
  by_cases hV : Nonempty V
  · let e : {x : V // x ∈ (Finset.univ : Finset V)} ≃ V :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := hhered Finset.univ Finset.univ_nonempty
    have hcomap : D.induce Finset.univ = D.comap e := rfl
    rw [hcomap, weightedCH_comap_iff] at h
    exact h
  · exfalso
    obtain ⟨a, _⟩ := h1sum.1
    exact hV ⟨a⟩

/-- **Block-Cactus Weighted `CH(q)` Closure (`Neon #36 Theorem 2C(2)`):**
If every nonempty induced subdigraph `H = D[S]` either satisfies `WeightedCH H q`, or has a
one-way cut `A ⊔ B` (no arcs `A → B`), or decomposes as a 1-sum `IsOneSum H v A B`, then `D`
satisfies `HereditaryWeightedCH D q` (and `WeightedCH D q` whenever `Nonempty V`). -/
theorem blockCactus_weighted_ch_closure [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q)
    (hdecomp : ∀ S : Finset V, S.Nonempty →
      WeightedCH (D.induce S) q ∨
      (∃ v A B, IsOneSum (D.induce S) v A B) ∨
      (∃ A B : Finset {x : V // x ∈ S},
        A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ (D.induce S).adj a b)) :
    HereditaryWeightedCH D q := by
  intro S hSne
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_contra hfail
    rw [not_weightedCH_iff_hasStrictPosWitness] at hfail
    have hmin : IsMinimalPosSupport (chSignedMat (D.induce S) q) := by
      refine ⟨hfail, fun T hTne hTuniv hTw => ?_⟩
      let S' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS'ne : S'.Nonempty := hTne.map
      have hS'lt : S'.card < n := by
        rw [← hcard, Finset.card_map]
        have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hTuniv)
        simpa only [Finset.card_univ, Fintype.card_coe] using hlt
      let e : {x : {y : V // y ∈ S} // x ∈ T} ≃ {y : V // y ∈ S'} :=
        { toFun := fun x => ⟨x.1.1, Finset.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            ⟨⟨y.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.1 y.2; exact ha ▸ a.2⟩,
             by obtain ⟨a, ha, hval⟩ := Finset.mem_map.1 y.2
                have : (⟨y.1, hval ▸ a.2⟩ : {y : V // y ∈ S}) = a := Subtype.ext hval.symm
                simpa [this] using ha⟩
          left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ => Subtype.ext rfl }
      have hmat : principalSub (chSignedMat (D.induce S) q) T =
          (chSignedMat (D.induce S') q).submatrix e e := by
        rw [chSignedMat_principalSub, chSignedMat_submatrix_equiv]
        rfl
      rw [hmat, hasStrictPosWitness_reindex, ← not_weightedCH_iff_hasStrictPosWitness] at hTw
      exact hTw (ih S'.card hS'lt S' hS'ne rfl)
    rcases hdecomp S hSne with hW | ⟨v, A, B, h1sum⟩ | ⟨A, B, hAne, hBne, hdisj, hcov, hnoAB⟩
    · exact (not_weightedCH_iff_hasStrictPosWitness _ q).2 hfail hW
    · exact minimal_failure_no_oneSum hq h1sum hmin
    · exact minimal_failure_no_oneWay_cut hq hAne hBne hdisj hcov hnoAB hmin

/-- **Neon #36 Theorem 2C(4) (Sharp Degree-1 Rigidity, all `q ≥ 2`):**
In any minimal-support weighted `CH(q)` failure:
1. If `d^-(f) = 1` with unique parent `i → f`, then `d^+(i) = 1` (`outNbhd D i = {f}`);
2. Symmetrically, if `d^+(i) = 1` with unique child `i → f`, then `d^-(f) = 1` (`inNbhd D f = {i}`). -/
theorem minimal_failure_degree_one_rigidity [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    (∀ i f : V, D.adj i f → (inNbhd D f).card = 1 →
      (outNbhd D i).card = 1 ∧ outNbhd D i = {f}) ∧
    (∀ i f : V, D.adj i f → (outNbhd D i).card = 1 →
      (inNbhd D f).card = 1 ∧ inNbhd D f = {i}) := by
  have hdir : ∀ (G : Digraph V), IsMinimalPosSupport (chSignedMat G q) →
      ∀ i f : V, G.adj i f → (inNbhd G f).card = 1 →
        (outNbhd G i).card = 1 ∧ outNbhd G i = {f} := by
    intro G hminG i f hif hin1
    have hin_eq : inNbhd G f = {i} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hin1
      have hi_mem : i ∈ inNbhd G f := mem_inNbhd.2 hif
      rw [hx, Finset.mem_singleton] at hi_mem
      subst hi_mem
      exact hx
    have hout_eq : outNbhd G i = {f} := by
      ext j
      simp only [mem_outNbhd, Finset.mem_singleton]
      constructor
      · intro hij
        by_contra hjf
        have hif_ne : i ≠ f := fun heq => G.loopless i (heq ▸ hif)
        let K : Finset V := Finset.univ.erase f
        have hKne : K.Nonempty := ⟨i, Finset.mem_erase.2 ⟨hif_ne, Finset.mem_univ i⟩⟩
        have hKuniv : K ≠ Finset.univ := fun heq =>
          (Finset.mem_erase.1 (heq ▸ Finset.mem_univ f)).1 rfl
        have hKc : Kᶜ = {f} := by
          ext x; simp [K]
        refine minimal_support_not_commonSuccessor_shore hq hminG hKne hKuniv ?_
        intro f' hf'
        have hf'_eq : f' = f := Finset.mem_singleton.1 (hKc ▸ hf')
        subst hf'_eq
        right
        refine ⟨j, Finset.mem_erase.2 ⟨hjf, Finset.mem_univ j⟩, fun a ha => ?_⟩
        have hai : a = i := Finset.mem_singleton.1 (hin_eq ▸ (Finset.mem_inter.1 ha).1)
        exact hai ▸ hij
      · rintro rfl
        exact hif
    exact ⟨by rw [hout_eq, Finset.card_singleton], hout_eq⟩
  refine ⟨hdir D hmin, fun i f hif hout1 => ?_⟩
  have hmin_op : IsMinimalPosSupport (chSignedMat D.op q) := by
    rw [← chSignedMat_transpose_eq_op]
    exact (isMinimalPosSupport_transpose_iff (chSignedMat D q)).2 hmin
  have h1 : inNbhd D.op i = outNbhd D i := by ext a; simp [mem_inNbhd, mem_outNbhd, Digraph.op]
  have h2 : outNbhd D.op f = inNbhd D f := by ext a; simp [mem_inNbhd, mem_outNbhd, Digraph.op]
  have res := hdir D.op hmin_op f i hif (by rwa [h1])
  rwa [h2] at res

/-- Bilateral arc-flow `Φ(A → C) = (q / (T + 1)) * ∑_{i ∈ A, j ∈ C, i → j} v_i u_j`. -/
noncomputable def bilateralArcFlow (D : Digraph V) (q : ℕ) (u v : V → ℝ) (T : ℝ)
    (A C : Finset V) : ℝ :=
  ((q : ℝ) / (T + 1)) * ∑ i ∈ A, ∑ j ∈ C, if D.adj i j then v i * u j else 0

/-- **Neon #36 Theorem 2D(2) (Bilateral Cut-Flow Conservation & Replacement-LP Lower Bound):**
On any minimal-support weighted `CH(q)` failure (`q ≥ 2`), with canonical solutions
`u = N⁻¹ *ᵥ 1`, `v = (N⁻¹)ᵀ *ᵥ 1`, `T = ∑ u = ∑ v`, and `lamK i = v i / (T + 1)`, for EVERY
shore `K : Finset V`:
1. `lamK` is dual-feasible (`IsShoreDualPacking (chLoadMat D q) K lamK`);
2. `Φ(K → Kᶜ) - Φ(Kᶜ → K) = v(K) - u(K)`;
3. `Φ(K → Kᶜ) ≤ minReplacementCost (chLoadMat D q) K u`. -/
theorem bilateral_cutFlow_conservation [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hmin : IsMinimalPosSupport (chSignedMat D q)) (K : Finset V) :
    let M := chLoadMat D q
    let B := (chSignedMat D q)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    let lamK : V → ℝ := fun i => v i / (T + 1)
    IsShoreDualPacking M K lamK ∧
    bilateralArcFlow D q u v T K Kᶜ - bilateralArcFlow D q u v T Kᶜ K =
      mass v K - mass u K ∧
    bilateralArcFlow D q u v T K Kᶜ ≤ minReplacementCost M K u := by
  dsimp only
  let M := chLoadMat D q
  let B := (chSignedMat D q)⁻¹
  let u : V → ℝ := B *ᵥ fun _ => 1
  let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
  let T : ℝ := ∑ i : V, u i
  let lamK : V → ℝ := fun i => v i / (T + 1)
  obtain ⟨hu_pos, hv_pos, _, hMu, hMtv⟩ := ch_minimal_primal_dual_eq hmin
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => le_of_lt (hu_pos i)
  have hT1_pos : 0 < T + 1 := by linarith
  have hT1_ne : T + 1 ≠ 0 := ne_of_gt hT1_pos
  have hMu' : ∀ i : V, (M *ᵥ u) i = T + 1 := hMu
  have hMtv' : ∀ i : V, (Mᵀ *ᵥ v) i = T + 1 := hMtv
  -- 1. Dual feasibility of `lamK`
  have hlam_feas : IsShoreDualPacking M K lamK := by
    refine ⟨fun i _ => div_nonneg (le_of_lt (hv_pos i)) (le_of_lt hT1_pos), fun j _ => ?_⟩
    have hsum : ∑ i ∈ K, M i j * lamK i = (∑ i ∈ K, M i j * v i) / (T + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [lamK]; ring
    rw [hsum, div_le_one hT1_pos]
    calc ∑ i ∈ K, M i j * v i
        ≤ ∑ i : V, M i j * v i :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (chLoadMat_nonneg D q i j) (le_of_lt (hv_pos i))
      _ = (Mᵀ *ᵥ v) j := rfl
      _ = T + 1 := hMtv' j
  -- Helper: cross-block pairing `∑ i ∈ A, ∑ j ∈ C, v i * M i j * u j` on disjoint `A, C`
  have hcross_eq : ∀ {A C : Finset V}, Disjoint A C →
      ∑ i ∈ A, ∑ j ∈ C, v i * (M i j * u j) = (T + 1) * bilateralArcFlow D q u v T A C := by
    intro A C hAC
    dsimp only [bilateralArcFlow]
    have hmul : (T + 1) * ((q : ℝ) / (T + 1)) = (q : ℝ) := by field_simp [hT1_ne]
    rw [← mul_assoc, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := fun heq => Finset.disjoint_left.1 hAC hi (heq ▸ hj)
    simp only [M, chLoadMat, adjMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, hij, ↓reduceIte, zero_add]
    split_ifs <;> ring
  -- 2. Exact bilateral conservation law
  have hrow_block : (T + 1) * mass v K =
      (∑ i ∈ K, ∑ j ∈ K, v i * (M i j * u j)) + (T + 1) * bilateralArcFlow D q u v T K Kᶜ := by
    have hL : (T + 1) * mass v K = ∑ i ∈ K, v i * (M *ᵥ u) i := by
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hMu' i]; ring
    rw [hL, ← hcross_eq disjoint_compl_right]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact (Finset.sum_add_sum_compl K (fun j => v i * (M i j * u j))).symm
  have hcol_block : (T + 1) * mass u K =
      (∑ i ∈ K, ∑ j ∈ K, v i * (M i j * u j)) + (T + 1) * bilateralArcFlow D q u v T Kᶜ K := by
    have hL : (T + 1) * mass u K = ∑ j ∈ K, (Mᵀ *ᵥ v) j * u j := by
      unfold mass
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [hMtv' j]
    rw [hL, ← hcross_eq disjoint_compl_left]
    have hswap1 : ∑ i ∈ K, ∑ j ∈ K, v i * (M i j * u j) =
        ∑ j ∈ K, ∑ i ∈ K, v i * (M i j * u j) := Finset.sum_comm
    have hswap2 : ∑ i ∈ Kᶜ, ∑ j ∈ K, v i * (M i j * u j) =
        ∑ j ∈ K, ∑ i ∈ Kᶜ, v i * (M i j * u j) := Finset.sum_comm
    rw [hswap1, hswap2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    have hcongr : ∑ i : V, M i j * v i * u j = ∑ i : V, v i * (M i j * u j) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hcongr]
    exact (Finset.sum_add_sum_compl K (fun i => v i * (M i j * u j))).symm
  have hcons : bilateralArcFlow D q u v T K Kᶜ - bilateralArcFlow D q u v T Kᶜ K =
      mass v K - mass u K := by
    have hscaled : (T + 1) * (bilateralArcFlow D q u v T K Kᶜ - bilateralArcFlow D q u v T Kᶜ K) =
        (T + 1) * (mass v K - mass u K) := by linarith
    exact mul_left_cancel₀ hT1_ne hscaled
  -- 3. `Φ(K → Kᶜ) ≤ minReplacementCost M K u`
  have hobj_eq : ∑ i ∈ K, lamK i * (∑ j ∈ Kᶜ, M i j * u j) = bilateralArcFlow D q u v T K Kᶜ := by
    have h1 : (T + 1) * ∑ i ∈ K, lamK i * (∑ j ∈ Kᶜ, M i j * u j) =
        ∑ i ∈ K, ∑ j ∈ Kᶜ, v i * (M i j * u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [lamK]
      field_simp [hT1_ne]
    rw [hcross_eq disjoint_compl_right] at h1
    exact mul_left_cancel₀ hT1_ne h1
  obtain ⟨zStar, hzStar, hzEq⟩ := exists_optimal_replacement (D := D) (q := q) K
    (fun i => le_of_lt (hu_pos i))
  have hzEq' : ∑ i ∈ K, zStar i = minReplacementCost M K u := hzEq
  have hle_cost : bilateralArcFlow D q u v T K Kᶜ ≤ minReplacementCost M K u := by
    rw [← hzEq', ← hobj_eq]
    calc ∑ i ∈ K, lamK i * ∑ j ∈ Kᶜ, M i j * u j
        ≤ ∑ i ∈ K, lamK i * ∑ j ∈ K, M i j * zStar j :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hzStar.2 i hi) (hlam_feas.1 i hi)
      _ = ∑ j ∈ K, (∑ i ∈ K, M i j * lamK i) * zStar j := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ j ∈ K, 1 * zStar j :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hlam_feas.2 j hj) (hzStar.1 j hj)
      _ = ∑ j ∈ K, zStar j := by simp
  exact ⟨hlam_feas, hcons, hle_cost⟩

end Block4ShoreReplacementAndBlockCactus

/-! ## Block 5: Cyclic-Interval Cleanup Exclusion & Sharp `ε ≥ 0` Antipodal Elimination at `q = 3, m = 4` (`Astra #118 Theorem A3` + `Neon #36 Theorem 3C`) -/

section Block5IntervalCleanupAndAntipodal

variable {V : Type*}

/-- **Astra #118 Theorem A3 (Cyclic-Interval Core Exclusion on Minimal Failures, all `q ≥ 3, d ≥ 1`):**
NO minimal-support weighted `CH(q)` failure `D ∈ QFree(q)` (`q ≥ 3, d ≥ 1, m = q d + 1`) possesses
disjoint approximate cyclic-interval cores `K : Fin m → Finset V` (with the `q = 3` local
discrepancy guard) for its canonical normalized primal/dual laws `w = (m / T) u`, `p = (m / T) v`. -/
theorem ch_minimal_failure_excludes_interval_cores [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hQ : GaloisResidual.QFree D q) (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    let m : ℕ := q * d + 1
    let B := (chSignedMat D q)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    let w : V → ℝ := fun x => ((m : ℝ) / T) * u x
    let p : V → ℝ := fun x => ((m : ℝ) / T) * v x
    ¬ ∃ K : Fin m → Finset V,
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, 1 - cleanupEta q d ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta q d) ∧
      (∀ i, 1 - cleanupEta q d ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + cleanupEta q d) ∧
      mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d ∧
      mass p (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ x ∈ K i, mass w (K j \ outNbhd D x) ≤ cleanupEta q d) ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ y ∈ K j, mass w (K i \ inNbhd D y) ≤ cleanupEta q d) ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ x ∈ K i, mass p (K j \ outNbhd D x) ≤ cleanupEta q d) ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ y ∈ K j, mass p (K i \ inNbhd D y) ≤ cleanupEta q d) ∧
      (q = 3 → ∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16) := by
  dsimp only
  let m : ℕ := q * d + 1
  let B := (chSignedMat D q)⁻¹
  let u : V → ℝ := B *ᵥ fun _ => 1
  let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
  let T : ℝ := ∑ i : V, u i
  let w : V → ℝ := fun x => ((m : ℝ) / T) * u x
  let p : V → ℝ := fun x => ((m : ℝ) / T) * v x
  rintro ⟨K, hK_disj, hw_core, hp_core, hw_unc, hp_unc, hw_lo, hw_li, hp_lo, hp_li, hdisc⟩
  obtain ⟨hu_pos, hv_pos, _, hMu, hMtv⟩ := ch_minimal_primal_dual_eq hmin
  have hMu' : ∀ x : V, (chLoadMat D q *ᵥ u) x = T + 1 := hMu
  have hMtv' : ∀ x : V, ((chLoadMat D q)ᵀ *ᵥ v) x = T + 1 := hMtv
  have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_pos (q * d))
  have hscale_pos : 0 < (m : ℝ) / T := div_pos hm_pos hT_pos
  have hw_nn : ∀ x, 0 ≤ w x := fun x => le_of_lt (mul_pos hscale_pos (hu_pos x))
  have hp_nn : ∀ x, 0 ≤ p x := fun x => le_of_lt (mul_pos hscale_pos (hv_pos x))
  have hw_tot : mass w Finset.univ = (m : ℝ) := by
    dsimp only [mass, w]
    rw [← Finset.mul_sum]
    have hTne : T ≠ 0 := ne_of_gt hT_pos
    change ((m : ℝ) / T) * T = (m : ℝ)
    field_simp [hTne]
  have hw_exact : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) = (m : ℝ) + (m : ℝ) / T := by
    intro x
    have h1 : w x + (q : ℝ) * mass w (outNbhd D x) =
        ((m : ℝ) / T) * (u x + (q : ℝ) * mass u (outNbhd D x)) := by
      dsimp only [mass, w]; rw [← Finset.mul_sum]; ring
    rw [h1, ← chLoadMat_mulVec, hMu' x]
    have hTne : T ≠ 0 := ne_of_gt hT_pos
    field_simp [hTne]
  have hp_exact : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) = (m : ℝ) + (m : ℝ) / T := by
    intro x
    have h1 : p x + (q : ℝ) * mass p (inNbhd D x) =
        ((m : ℝ) / T) * (v x + (q : ℝ) * mass v (inNbhd D x)) := by
      dsimp only [mass, p]; rw [← Finset.mul_sum]; ring
    rw [h1, ← chLoadMat_transpose_mulVec, hMtv' x]
    have hTne : T ≠ 0 := ne_of_gt hT_pos
    field_simp [hTne]
  have hproper : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, w x + (q : ℝ) * mass w (outNbhd D x ∩ S) ≤ mass w S := by
    intro S hSne hSuniv
    have hno := hmin.2 S hSne hSuniv
    rw [chSignedMat_principalSub, ← not_weightedCH_iff_hasStrictPosWitness, not_not,
      weightedCH_induce_iff] at hno
    exact hno w (fun x _ => hw_nn x)
  obtain ⟨x, hx⟩ := twoWeight_interval_global_load_of_proper_inner hq hd D hQ w p hw_nn hp_nn K
    hK_disj
    (fun x => by linarith [hw_exact x])
    (fun x => by linarith [hp_exact x])
    hw_core hp_core hw_unc hp_unc hw_lo hw_li hp_lo hp_li hdisc hproper
  rw [hw_exact x, hw_tot] at hx
  linarith

/-- **Astra #118 Theorem A3 Edit-Distance Corollary:**
NO minimal-support weighted `CH(q)` failure (`q ≥ 3, d ≥ 1`) possesses a partition `part : Fin m → Finset V`
within weighted edit-distance energy `η² / 8` of `I(m, d)` (with the `q = 3` discrepancy guard on `part`). -/
theorem ch_minimal_failure_excludes_interval_edit_partition [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hQ : GaloisResidual.QFree D q) (hmin : IsMinimalPosSupport (chSignedMat D q)) :
    let m : ℕ := q * d + 1
    let B := (chSignedMat D q)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    let w : V → ℝ := fun x => ((m : ℝ) / T) * u x
    let p : V → ℝ := fun x => ((m : ℝ) / T) * v x
    ¬ ∃ part : Fin m → Finset V,
      (Pairwise fun i j => Disjoint (part i) (part j)) ∧
      Finset.univ.biUnion part = Finset.univ ∧
      (∀ i, 1 - cleanupEta q d / 2 ≤ mass w (part i) ∧ mass w (part i) ≤ 1 + cleanupEta q d / 2) ∧
      (∀ i, 1 - cleanupEta q d / 2 ≤ mass p (part i) ∧ mass p (part i) ≤ 1 + cleanupEta q d / 2) ∧
      (let ν : V → ℝ := fun x => w x + p x
       ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
           (fun e => CyclicIntervalRel m d e.1 e.2),
         ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) ≤ (cleanupEta q d) ^ 2 / 8) ∧
      (q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16) := by
  dsimp only
  let m : ℕ := q * d + 1
  let B := (chSignedMat D q)⁻¹
  let u : V → ℝ := B *ᵥ fun _ => 1
  let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
  let T : ℝ := ∑ i : V, u i
  let w : V → ℝ := fun x => ((m : ℝ) / T) * u x
  let p : V → ℝ := fun x => ((m : ℝ) / T) * v x
  rintro ⟨part, hdisj, hcov, hw_part, hp_part, henergy, hdisc⟩
  obtain ⟨hu_pos, hv_pos, _, _, _⟩ := ch_minimal_primal_dual_eq hmin
  have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_pos (q * d))
  have hscale_pos : 0 < (m : ℝ) / T := div_pos hm_pos hT_pos
  have hw_nn : ∀ x, 0 ≤ w x := fun x => le_of_lt (mul_pos hscale_pos (hu_pos x))
  have hp_nn : ∀ x, 0 ≤ p x := fun x => le_of_lt (mul_pos hscale_pos (hv_pos x))
  have hη_pos : 0 < cleanupEta q d := by
    unfold cleanupEta
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  obtain ⟨K, _, hK_disj, hw_core, hp_core, hw_unc, hp_unc, hw_lo, hw_li, hp_lo, hp_li, hdisc_inh⟩ :=
    extract_cores_from_edit_distance D w p hw_nn hp_nn part hdisj hcov hη_pos hw_part hp_part henergy
  exact ch_minimal_failure_excludes_interval_cores hq hd hQ hmin
    ⟨K, hK_disj, hw_core, hp_core, hw_unc, hp_unc, hw_lo, hw_li, hp_lo, hp_li,
      fun hq3 i => le_trans (hdisc_inh i) (hdisc hq3 i)⟩

/-- Helper: partition of total mass into cores plus uncovered set. -/
private lemma mass_cores_add_unc [Fintype V] [DecidableEq V] {m : ℕ}
    (μ : V → ℝ) (K : Fin m → Finset V) (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (N : Finset V) :
    mass μ N =
      (∑ i : Fin m, mass μ (N ∩ K i)) + mass μ (N ∩ (Finset.univ \ Finset.univ.biUnion K)) := by
  let C := Finset.univ.biUnion K
  have hpart : (N ∩ C) ∪ (N ∩ (Finset.univ \ C)) = N := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]; tauto
  have hdisj : Disjoint (N ∩ C) (N ∩ (Finset.univ \ C)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2).2 (Finset.mem_inter.1 hx1).2
  have h1 : mass μ N = mass μ (N ∩ C) + mass μ (N ∩ (Finset.univ \ C)) := by
    unfold mass; rw [← Finset.sum_union hdisj, hpart]
  have h2 : N ∩ C = Finset.univ.biUnion fun i => N ∩ K i := by ext x; simp [C]
  rw [h1, h2]
  unfold mass
  rw [Finset.sum_biUnion fun i _ j _ hij =>
    (hK_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right]

/-- **Neon #36 Theorem 3C (Sharp `ε ≥ 0` Antipodal Elimination at `q = 3, m = 4`, NO Hypothesis (4)):**
For ANY `QFree(3)` digraph with 4 disjoint cores `K : Fin 4 → Finset V`, strictly positive laws
`w, p > 0` of total mass `4`, `ε ≥ 0`, load lower bounds `w x + 3 w(O_x) ≥ 4 + ε` and
`p x + 3 p(I_x) ≥ 4 - 1/32`, core/uncovered/link bounds A3(2)–(3) at `η = 1 / 768`, and weighted
`CH(3)` on every proper induced subgraph: NO nonempty purely antipodal uncovered set
`U = U_{02} ⊔ U_{13}` can exist! (Zero discrepancy guard required!) -/
theorem ch3_no_purely_antipodal_uncovered [Fintype V] [DecidableEq V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3)
    {w p : V → ℝ} (hw : ∀ x : V, 0 < w x) (hp : ∀ x : V, 0 < p x)
    (hw_tot : mass w Finset.univ = 4)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hw_load : ∀ x : V, w x + 3 * mass w (outNbhd D x) ≥ 4 + ε)
    {K : Fin 4 → Finset V} (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (hw_core : ∀ i, 1 - cleanupEta 3 1 ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta 3 1)
    (hU_ne : (Finset.univ \ Finset.univ.biUnion K).Nonempty)
    (hw_unc : mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta 3 1)
    (hw_link_out : ∀ i j, CyclicIntervalRel 4 1 i j →
      ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ cleanupEta 3 1)
    (hw_link_in : ∀ i j, CyclicIntervalRel 4 1 i j →
      ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ cleanupEta 3 1)
    (hp_link_out : ∀ i j, CyclicIntervalRel 4 1 i j →
      ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ cleanupEta 3 1)
    (hU_antipodal : ∀ x ∈ Finset.univ \ Finset.univ.biUnion K,
      (visOut D w K (cleanupEta 3 1) x = {0, 2} ∧ visIn D p K (cleanupEta 3 1) x = {0, 2}) ∨
      (visOut D w K (cleanupEta 3 1) x = {1, 3} ∧ visIn D p K (cleanupEta 3 1) x = {1, 3}))
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → WeightedCH (D.induce S) 3) :
    False := by
  let η : ℝ := cleanupEta 3 1
  have hη_eq : η = 1 / 768 := by dsimp only [η]; unfold cleanupEta; norm_num
  have hη_pos : 0 < η := by rw [hη_eq]; norm_num
  have hw_nn : ∀ x, 0 ≤ w x := fun x => le_of_lt (hw x)
  have hp_nn : ∀ x, 0 ≤ p x := fun x => le_of_lt (hp x)
  have hor : IsOriented D := isOriented_of_qFree (by omega) hQ
  let U : Finset V := Finset.univ \ Finset.univ.biUnion K
  have hcyc_rel4 : ∀ a b : Fin 4, CyclicIntervalRel 4 1 a b ↔ b = cycShift a 1 := by
    intro a b
    unfold CyclicIntervalRel
    constructor
    · rintro ⟨h1, h2⟩
      have hd : cycDist 4 a b = 1 := by omega
      rw [← hd, cycShift_cycDist]
    · rintro rfl
      rw [cycDist_cycShift_right]
      omega
  have hrel_step : ∀ i : Fin 4, CyclicIntervalRel 4 1 i (cycShift i 1) := fun i =>
    (hcyc_rel4 i _).2 rfl
  have hsum4_gen : ∀ (f : Fin 4 → ℝ) (i : Fin 4),
      ∑ j : Fin 4, f j = f i + f (cycShift i 1) + f (cycShift i 2) + f (cycShift i 3) := by
    intro f i
    have hbij : Function.Bijective (fun j : Fin 4 => cycShift j i.1) := cycShift_bijective i.1
    rw [← (Equiv.ofBijective _ hbij).sum_comp, Fin.sum_univ_four]
    have h0 : cycShift (0 : Fin 4) i.1 = i := by
      apply Fin.ext; simp [cycShift, Nat.mod_eq_of_lt i.isLt]
    have h1 : cycShift (1 : Fin 4) i.1 = cycShift i 1 := by
      apply Fin.ext; simp [cycShift, Nat.add_comm]
    have h2 : cycShift (2 : Fin 4) i.1 = cycShift i 2 := by
      apply Fin.ext; simp [cycShift, Nat.add_comm]
    have h3 : cycShift (3 : Fin 4) i.1 = cycShift i 3 := by
      apply Fin.ext; simp [cycShift, Nat.add_comm]
    simp only [Equiv.ofBijective_apply, h0, h1, h2, h3]
  have hne_shift1 : ∀ i : Fin 4, i ≠ cycShift i 1 := by
    intro i h
    have := congrArg (cycDist 4 i) h
    rw [cycDist_self, cycDist_cycShift_right] at this
    omega
  -- Step 1: Zero illegal arcs between cores (`K_i → K_{i+2}` and `K_i → K_{i+3}`)
  have hno_opp_core : ∀ (i : Fin 4), ∀ u ∈ K i, ∀ v ∈ K (cycShift i 2), ¬ D.adj u v := by
    intro i u hu v hv huv
    let k := cycShift i 3
    have hrel1 : CyclicIntervalRel 4 1 (cycShift i 2) k :=
      (hcyc_rel4 _ _).2 (by dsimp only [k]; rw [cycShift_add])
    have hrel2 : CyclicIntervalRel 4 1 k i :=
      (hcyc_rel4 _ _).2 (by dsimp only [k]; rw [cycShift_add, cycShift_period])
    have hMk : 2 * η < mass w (K k) := by linarith [(hw_core k).1, hη_eq]
    obtain ⟨z, _, hvz, hzu⟩ := link_compose_two hw_nn hMk
      (hw_link_out (cycShift i 2) k hrel1 v hv) (hw_link_in k i hrel2 u hu)
    exact hQ 3 (by omega) (le_refl 3) ⟨u, ⟨v, huv, ⟨z, hvz, ⟨u, hzu, rfl⟩⟩⟩⟩
  have hno_back_core : ∀ (i : Fin 4), ∀ u ∈ K i, ∀ v ∈ K (cycShift i 1), ¬ D.adj v u := by
    intro i u hu v hv hvu
    have hrel_i1 : CyclicIntervalRel 4 1 i (cycShift i 1) := hrel_step i
    by_cases hwu : (1 / 2 : ℝ) < w u
    · have hu_in : u ∈ inNbhd D v := by
        by_contra hnot
        have hmem : u ∈ K i \ inNbhd D v := Finset.mem_sdiff.2 ⟨hu, hnot⟩
        have hle := le_trans (mass_le_of_mem hw_nn hmem) (hw_link_in i (cycShift i 1) hrel_i1 v hv)
        linarith [hη_eq]
      exact hor u v (mem_inNbhd.1 hu_in) hvu
    · push Not at hwu
      have hpart_out := mass_cores_add_unc w K hK_disj (outNbhd D u)
      have hsum4 : ∑ j : Fin 4, mass w (outNbhd D u ∩ K j) =
          mass w (outNbhd D u ∩ K i) + mass w (outNbhd D u ∩ K (cycShift i 1)) +
          mass w (outNbhd D u ∩ K (cycShift i 2)) + mass w (outNbhd D u ∩ K (cycShift i 3)) :=
        hsum4_gen (fun j => mass w (outNbhd D u ∩ K j)) i
      have h0_i2 : mass w (outNbhd D u ∩ K (cycShift i 2)) = 0 := by
        have hemp : outNbhd D u ∩ K (cycShift i 2) = ∅ := by
          ext z; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
          exact fun huz hz => hno_opp_core i u hu z hz huz
        rw [hemp]; simp [mass]
      have hle_i3 : mass w (outNbhd D u ∩ K (cycShift i 3)) ≤ η := by
        have hrel3 : CyclicIntervalRel 4 1 (cycShift i 3) i :=
          (hcyc_rel4 _ _).2 (by rw [cycShift_add, cycShift_period])
        have hsub : outNbhd D u ∩ K (cycShift i 3) ⊆ K (cycShift i 3) \ inNbhd D u := by
          intro z hz
          rcases Finset.mem_inter.1 hz with ⟨huz, hz3⟩
          exact Finset.mem_sdiff.2 ⟨hz3, fun hzu => hor u z (mem_outNbhd.1 huz) (mem_inNbhd.1 hzu)⟩
        exact le_trans (mass_mono hw_nn hsub) (hw_link_in (cycShift i 3) i hrel3 u hu)
      have hle_U : mass w (outNbhd D u ∩ U) ≤ η :=
        le_trans (mass_mono hw_nn Finset.inter_subset_right) hw_unc
      have hle_i1 : mass w (outNbhd D u ∩ K (cycShift i 1)) ≤ 1 + η :=
        le_trans (mass_mono hw_nn Finset.inter_subset_right) (hw_core (cycShift i 1)).2
      have hload_u := hw_load u
      have hgt_η : η < mass w (outNbhd D u ∩ K i) := by linarith [hη_eq]
      obtain ⟨z, hz, hzv⟩ := in_hit_of_missing_le hw_nn Finset.inter_subset_right
        (hw_link_in i (cycShift i 1) hrel_i1 v hv) hgt_η
      have huz : D.adj u z := mem_outNbhd.1 (Finset.mem_inter.1 hz).1
      exact hQ 3 (by omega) (le_refl 3) ⟨v, ⟨u, hvu, ⟨z, huz, ⟨v, hzv, rfl⟩⟩⟩⟩
  -- Step 2: Zero arcs between antipodal sets `U₀₂, U₁₃` and complementary cores
  let U02 : Finset V := U.filter fun x => visOut D w K η x = {0, 2} ∧ visIn D p K η x = {0, 2}
  let U13 : Finset V := U.filter fun x => visOut D w K η x = {1, 3} ∧ visIn D p K η x = {1, 3}
  have hU_union : U02 ∪ U13 = U := by
    ext x
    simp only [U02, U13, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases hU_antipodal x hx with h02 | h13
      · exact Or.inl ⟨hx, h02⟩
      · exact Or.inr ⟨hx, h13⟩
  have hU_disj : Disjoint U02 U13 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.1 hx1).2.1
    have h2 := (Finset.mem_filter.1 hx2).2.1
    have heq : ({0, 2} : Finset (Fin 4)) = {1, 3} := h1.symm.trans h2
    have h0 : (0 : Fin 4) ∈ ({1, 3} : Finset (Fin 4)) := heq ▸ Finset.mem_insert_self 0 {2}
    simp [Fin.ext_iff] at h0
  have hno_anti_comp : ∀ (x : V) (a : Fin 4),
      a ∈ visOut D w K η x → cycShift a 2 ∈ visOut D w K η x →
      a ∈ visIn D p K η x → cycShift a 2 ∈ visIn D p K η x →
      ∀ v ∈ K (cycShift a 1), ¬ D.adj v x ∧ ¬ D.adj x v := by
    intro x a haO _ _ ha2I v hv
    have ha_mass : η < mass w (outNbhd D x ∩ K a) := (Finset.mem_filter.1 haO).2
    have ha2_mass : η < mass p (inNbhd D x ∩ K (cycShift a 2)) := (Finset.mem_filter.1 ha2I).2
    have hrel1 : CyclicIntervalRel 4 1 a (cycShift a 1) := hrel_step a
    have hrel2 : CyclicIntervalRel 4 1 (cycShift a 1) (cycShift a 2) :=
      (hcyc_rel4 _ _).2 (by rw [cycShift_add])
    constructor
    · intro hvx
      obtain ⟨z, hz, hzv⟩ := in_hit_of_missing_le hw_nn Finset.inter_subset_right
        (hw_link_in a (cycShift a 1) hrel1 v hv) ha_mass
      have hxz : D.adj x z := mem_outNbhd.1 (Finset.mem_inter.1 hz).1
      exact hQ 3 (by omega) (le_refl 3) ⟨v, ⟨x, hvx, ⟨z, hxz, ⟨v, hzv, rfl⟩⟩⟩⟩
    · intro hxv
      obtain ⟨z, hz, hvz⟩ := out_hit_of_missing_le hp_nn Finset.inter_subset_right
        (hp_link_out (cycShift a 1) (cycShift a 2) hrel2 v hv) ha2_mass
      have hzx : D.adj z x := mem_inNbhd.1 (Finset.mem_inter.1 hz).1
      exact hQ 3 (by omega) (le_refl 3) ⟨x, ⟨v, hxv, ⟨z, hvz, ⟨x, hzx, rfl⟩⟩⟩⟩
  have h0_sh2 : cycShift (0 : Fin 4) 2 = 2 := rfl
  have h2_sh2 : cycShift (2 : Fin 4) 2 = 0 := rfl
  have h1_sh2 : cycShift (1 : Fin 4) 2 = 3 := rfl
  have h3_sh2 : cycShift (3 : Fin 4) 2 = 1 := rfl
  have hU02_no_13 : ∀ x ∈ U02, ∀ v, (v ∈ K 1 ∨ v ∈ K 3) → ¬ D.adj v x ∧ ¬ D.adj x v := by
    intro x hx v hv
    obtain ⟨hO, hI⟩ := (Finset.mem_filter.1 hx).2
    rcases hv with hv1 | hv3
    · exact hno_anti_comp x 0 (by rw [hO]; simp) (by rw [hO, h0_sh2]; simp)
        (by rw [hI]; simp) (by rw [hI, h0_sh2]; simp) v hv1
    · exact hno_anti_comp x 2 (by rw [hO]; simp) (by rw [hO, h2_sh2]; simp)
        (by rw [hI]; simp) (by rw [hI, h2_sh2]; simp) v hv3
  have hU13_no_02 : ∀ x ∈ U13, ∀ v, (v ∈ K 0 ∨ v ∈ K 2) → ¬ D.adj v x ∧ ¬ D.adj x v := by
    intro x hx v hv
    obtain ⟨hO, hI⟩ := (Finset.mem_filter.1 hx).2
    rcases hv with hv0 | hv2
    · exact hno_anti_comp x 3 (by rw [hO]; simp) (by rw [hO, h3_sh2]; simp)
        (by rw [hI]; simp) (by rw [hI, h3_sh2]; simp) v hv0
    · exact hno_anti_comp x 1 (by rw [hO]; simp) (by rw [hO, h1_sh2]; simp)
        (by rw [hI]; simp) (by rw [hI, h1_sh2]; simp) v hv2
  -- Step 3: Partitioning `U02 = S 0 ⊔ S 2` and `U13 = S 1 ⊔ S 3`
  let W : Fin 4 → ℝ := fun i => mass w (K i)
  have hU02_split : ∀ x ∈ U02,
      W 0 + η < 3 * mass w (outNbhd D x ∩ K 0) ∨ W 2 + η < 3 * mass w (outNbhd D x ∩ K 2) := by
    intro x hx
    have hxU : x ∈ U := (Finset.mem_filter.1 hx).1
    have hwx_le : w x ≤ η := le_trans (mass_le_of_mem hw_nn hxU) hw_unc
    have hpart := mass_cores_add_unc w K hK_disj (outNbhd D x)
    have h1_empty : outNbhd D x ∩ K 1 = ∅ := by
      ext z; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
      exact fun hxz hz1 => (hU02_no_13 x hx z (Or.inl hz1)).2 hxz
    have h3_empty : outNbhd D x ∩ K 3 = ∅ := by
      ext z; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
      exact fun hxz hz3 => (hU02_no_13 x hx z (Or.inr hz3)).2 hxz
    have hle_U : mass w (outNbhd D x ∩ U) ≤ η :=
      le_trans (mass_mono hw_nn Finset.inter_subset_right) hw_unc
    have hm0 : mass w ∅ = 0 := Finset.sum_empty
    rw [Fin.sum_univ_four, h1_empty, h3_empty, hm0] at hpart
    have hload := hw_load x
    have hW0 : W 0 ≤ 1 + η := (hw_core 0).2
    have hW2 : W 2 ≤ 1 + η := (hw_core 2).2
    have hU_eq : Finset.univ \ Finset.univ.biUnion K = U := rfl
    rw [hU_eq] at hpart
    by_contra hboth
    push Not at hboth
    linarith [hη_eq]
  have hU13_split : ∀ x ∈ U13,
      W 1 + η < 3 * mass w (outNbhd D x ∩ K 1) ∨ W 3 + η < 3 * mass w (outNbhd D x ∩ K 3) := by
    intro x hx
    have hxU : x ∈ U := (Finset.mem_filter.1 hx).1
    have hwx_le : w x ≤ η := le_trans (mass_le_of_mem hw_nn hxU) hw_unc
    have hpart := mass_cores_add_unc w K hK_disj (outNbhd D x)
    have h0_empty : outNbhd D x ∩ K 0 = ∅ := by
      ext z; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
      exact fun hxz hz0 => (hU13_no_02 x hx z (Or.inl hz0)).2 hxz
    have h2_empty : outNbhd D x ∩ K 2 = ∅ := by
      ext z; simp only [Finset.mem_inter, mem_outNbhd, Finset.notMem_empty, iff_false, not_and]
      exact fun hxz hz2 => (hU13_no_02 x hx z (Or.inr hz2)).2 hxz
    have hle_U : mass w (outNbhd D x ∩ U) ≤ η :=
      le_trans (mass_mono hw_nn Finset.inter_subset_right) hw_unc
    have hm0 : mass w ∅ = 0 := Finset.sum_empty
    rw [Fin.sum_univ_four, h0_empty, h2_empty, hm0] at hpart
    have hload := hw_load x
    have hW1 : W 1 ≤ 1 + η := (hw_core 1).2
    have hW3 : W 3 ≤ 1 + η := (hw_core 3).2
    have hU_eq : Finset.univ \ Finset.univ.biUnion K = U := rfl
    rw [hU_eq] at hpart
    by_contra hboth
    push Not at hboth
    linarith [hη_eq]
  let S0 : Finset V := U02.filter fun x => W 0 + η < 3 * mass w (outNbhd D x ∩ K 0)
  let S2 : Finset V := U02 \ S0
  let S1 : Finset V := U13.filter fun x => W 1 + η < 3 * mass w (outNbhd D x ∩ K 1)
  let S3 : Finset V := U13 \ S1
  let S : Fin 4 → Finset V := fun i =>
    match i with
    | ⟨0, _⟩ => S0
    | ⟨1, _⟩ => S1
    | ⟨2, _⟩ => S2
    | ⟨3, _⟩ => S3
  have hS_sub_U : ∀ i : Fin 4, S i ⊆ U := by
    intro i
    fin_cases i
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
    · exact Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hS_disj : Pairwise fun i j : Fin 4 => Disjoint (S i) (S j) := by
    intro i j hij
    have h02 : Disjoint S0 S2 := disjoint_sdiff_self_right
    have h13 : Disjoint S1 S3 := disjoint_sdiff_self_right
    have h0_sub : S0 ⊆ U02 := Finset.filter_subset _ _
    have h2_sub : S2 ⊆ U02 := Finset.sdiff_subset
    have h1_sub : S1 ⊆ U13 := Finset.filter_subset _ _
    have h3_sub : S3 ⊆ U13 := Finset.sdiff_subset
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | exact h02
      | exact h02.symm
      | exact h13
      | exact h13.symm
      | exact hU_disj.mono h0_sub h1_sub
      | exact hU_disj.mono h0_sub h3_sub
      | exact hU_disj.mono h2_sub h1_sub
      | exact hU_disj.mono h2_sub h3_sub
      | exact hU_disj.symm.mono h1_sub h0_sub
      | exact hU_disj.symm.mono h1_sub h2_sub
      | exact hU_disj.symm.mono h3_sub h0_sub
      | exact hU_disj.symm.mono h3_sub h2_sub
  have hS_good : ∀ i : Fin 4, ∀ x ∈ S i, W i + η < 3 * mass w (outNbhd D x ∩ K i) := by
    intro i x hx
    fin_cases i
    · exact (Finset.mem_filter.1 hx).2
    · exact (Finset.mem_filter.1 hx).2
    · rcases Finset.mem_sdiff.1 hx with ⟨hx02, hxnot⟩
      refine (hU02_split x hx02).resolve_left fun h0 => hxnot (Finset.mem_filter.2 ⟨hx02, h0⟩)
    · rcases Finset.mem_sdiff.1 hx with ⟨hx13, hxnot⟩
      refine (hU13_split x hx13).resolve_left fun h1 => hxnot (Finset.mem_filter.2 ⟨hx13, h1⟩)
  have hS02_eq : S 0 ∪ S 2 = U02 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hS13_eq : S 1 ∪ S 3 = U13 := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  let s : Fin 4 → ℝ := fun i => mass w (S i)
  have hs_nn : ∀ i : Fin 4, 0 ≤ s i := fun i => mass_nonneg hw_nn (S i)
  have hU_mass_eq : mass w U = ∑ i : Fin 4, s i := by
    have h02_disj : Disjoint (S 0) (S 2) := disjoint_sdiff_self_right
    have h13_disj : Disjoint (S 1) (S 3) := disjoint_sdiff_self_right
    have h02 : mass w U02 = s 0 + s 2 := by
      dsimp only [s]; unfold mass; rw [← hS02_eq, Finset.sum_union h02_disj]
    have h13 : mass w U13 = s 1 + s 3 := by
      dsimp only [s]; unfold mass; rw [← hS13_eq, Finset.sum_union h13_disj]
    have hU : mass w U = mass w U02 + mass w U13 := by
      unfold mass; rw [← hU_union, Finset.sum_union hU_disj]
    rw [Fin.sum_univ_four]
    linarith
  have hW_sum : ∑ i : Fin 4, W i = 4 - mass w U := by
    have h := mass_cores_add_unc w K hK_disj Finset.univ
    simp only [Finset.univ_inter] at h
    rw [hw_tot] at h
    linarith
  -- Every vertex `v ∈ K i` has `outNbhd D v ⊆ K i ∪ K (cycShift i 1) ∪ S i ∪ S (cycShift i 2)`
  have hout_core_sub : ∀ (i : Fin 4), ∀ v ∈ K i,
      outNbhd D v ⊆ K i ∪ K (cycShift i 1) ∪ S i ∪ S (cycShift i 2) := by
    intro i v hv y hy
    have hvy : D.adj v y := mem_outNbhd.1 hy
    by_cases hyC : y ∈ Finset.univ.biUnion K
    · rcases Finset.mem_biUnion.1 hyC with ⟨j, _, hyj⟩
      have hcases : j = i ∨ j = cycShift i 1 ∨ j = cycShift i 2 ∨ j = cycShift i 3 := by
        have hlt := cycDist_lt i j
        have hcd := cycShift_cycDist i j
        have h4 : cycDist 4 i j = 0 ∨ cycDist 4 i j = 1 ∨ cycDist 4 i j = 2 ∨ cycDist 4 i j = 3 := by
          omega
        rcases h4 with hd | hd | hd | hd
        · rw [hd, cycShift_zero] at hcd; exact Or.inl hcd.symm
        · rw [hd] at hcd; exact Or.inr (Or.inl hcd.symm)
        · rw [hd] at hcd; exact Or.inr (Or.inr (Or.inl hcd.symm))
        · rw [hd] at hcd; exact Or.inr (Or.inr (Or.inr hcd.symm))
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hyj))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hyj))
      · exact (hno_opp_core i v hv y hyj hvy).elim
      · have hsh : cycShift (cycShift i 3) 1 = i := by rw [cycShift_add, cycShift_period]
        exact (hno_back_core (cycShift i 3) y hyj v (hsh.symm ▸ hv) hvy).elim
    · have hyU : y ∈ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hyC⟩
      have hyU' : y ∈ U02 ∪ U13 := hU_union.symm ▸ hyU
      rcases Finset.mem_union.1 hyU' with hy02 | hy13
      · fin_cases i
        · have hy' : y ∈ S 0 ∪ S 2 := hS02_eq.symm ▸ hy02
          rcases Finset.mem_union.1 hy' with h0 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h0)
          · exact Finset.mem_union_right _ h2
        · exact ((hU02_no_13 y hy02 v (Or.inl hv)).1 hvy).elim
        · have hy' : y ∈ S 0 ∪ S 2 := hS02_eq.symm ▸ hy02
          rcases Finset.mem_union.1 hy' with h0 | h2
          · exact Finset.mem_union_right _ h0
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact ((hU02_no_13 y hy02 v (Or.inr hv)).1 hvy).elim
      · fin_cases i
        · exact ((hU13_no_02 y hy13 v (Or.inl hv)).1 hvy).elim
        · have hy' : y ∈ S 1 ∪ S 3 := hS13_eq.symm ▸ hy13
          rcases Finset.mem_union.1 hy' with h1 | h3
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h3
        · exact ((hU13_no_02 y hy13 v (Or.inr hv)).1 hvy).elim
        · have hy' : y ∈ S 1 ∪ S 3 := hS13_eq.symm ▸ hy13
          rcases Finset.mem_union.1 hy' with h1 | h3
          · exact Finset.mem_union_right _ h1
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h3)
  -- Step 4: Core deficits `δ i = 4 + ε - 3 W_{i+1} - W_i` and bounds `δ i ≤ 3 (s_i + s_{i+2})`
  let δ : Fin 4 → ℝ := fun i => 4 + ε - 3 * W (cycShift i 1) - W i
  have hδ_sum : ∑ i : Fin 4, δ i = 4 * ε + ∑ i : Fin 4, (s i + 3 * s (cycShift i 2)) := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    rw [Fin.sum_univ_four] at hW_sum hU_mass_eq
    dsimp only [δ]
    have h01 : cycShift (0 : Fin 4) 1 = 1 := rfl
    have h11 : cycShift (1 : Fin 4) 1 = 2 := rfl
    have h21 : cycShift (2 : Fin 4) 1 = 3 := rfl
    have h31 : cycShift (3 : Fin 4) 1 = 0 := rfl
    rw [h01, h11, h21, h31, h0_sh2, h1_sh2, h2_sh2, h3_sh2]
    linarith
  have hK_ne : ∀ i : Fin 4, (K i).Nonempty := fun i =>
    nonempty_of_mass_pos (by linarith [(hw_core i).1, hη_eq])
  have hδ_le : ∀ i : Fin 4, δ i ≤ 3 * (s i + s (cycShift i 2)) := by
    intro i
    have hK_proper : K i ≠ Finset.univ := by
      intro heq
      obtain ⟨z, hz⟩ := hK_ne (cycShift i 1)
      exact Finset.disjoint_left.1 (hK_disj (hne_shift1 i)) (heq ▸ Finset.mem_univ z) hz
    obtain ⟨v, hv, hle⟩ := (weightedCH_induce_iff D (K i) 3).1
      (hproper (K i) (hK_ne i) hK_proper) w (fun x _ => hw_nn x)
    have hsub : outNbhd D v ⊆
        (outNbhd D v ∩ K i) ∪ K (cycShift i 1) ∪ S i ∪ S (cycShift i 2) := by
      intro y hy
      have h1 := hout_core_sub i v hv hy
      simp only [Finset.mem_union, Finset.mem_inter] at h1 ⊢
      rcases h1 with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl ⟨hy, h⟩))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hout_le : mass w (outNbhd D v) ≤
        mass w (outNbhd D v ∩ K i) + W (cycShift i 1) + s i + s (cycShift i 2) := by
      have h1 := mass_mono hw_nn hsub
      have h2 := mass_union_le hw_nn ((outNbhd D v ∩ K i) ∪ K (cycShift i 1) ∪ S i) (S (cycShift i 2))
      have h3 := mass_union_le hw_nn ((outNbhd D v ∩ K i) ∪ K (cycShift i 1)) (S i)
      have h4 := mass_union_le hw_nn (outNbhd D v ∩ K i) (K (cycShift i 1))
      linarith
    have hload_v := hw_load v
    push_cast at hle
    dsimp only [δ, W] at hle ⊢
    linarith
  -- Step 5: Contradiction on `H_i = K i ∪ S i`
  have hHi_bounds : ∀ i : Fin 4,
      let Hi := K i ∪ S i
      Hi.Nonempty ∧ Hi ≠ Finset.univ ∧ mass w Hi = W i + s i ∧
      (∀ v ∈ K i, w v + 3 * mass w (outNbhd D v ∩ Hi) ≥
        mass w Hi + (δ i - s i - 3 * s (cycShift i 2))) ∧
      (∀ x ∈ S i, w x + 3 * mass w (outNbhd D x ∩ Hi) > mass w Hi) := by
    intro i
    let Hi := K i ∪ S i
    have hKi_disj_Si : Disjoint (K i) (S i) := by
      rw [Finset.disjoint_left]
      intro z hzK hzS
      have hzU : z ∈ U := hS_sub_U i hzS
      exact (Finset.mem_sdiff.1 hzU).2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hzK⟩)
    have hHi_ne : Hi.Nonempty := (hK_ne i).mono Finset.subset_union_left
    have hHi_proper : Hi ≠ Finset.univ := by
      intro heq
      obtain ⟨z, hz⟩ := hK_ne (cycShift i 1)
      have hzHi : z ∈ Hi := heq ▸ Finset.mem_univ z
      rcases Finset.mem_union.1 hzHi with hzKi | hzSi
      · exact Finset.disjoint_left.1 (hK_disj (hne_shift1 i)) hzKi hz
      · exact (Finset.mem_sdiff.1 (hS_sub_U i hzSi)).2
          (Finset.mem_biUnion.2 ⟨cycShift i 1, Finset.mem_univ _, hz⟩)
    have hHi_mass : mass w Hi = W i + s i := by
      unfold mass W s Hi
      exact Finset.sum_union hKi_disj_Si
    refine ⟨hHi_ne, hHi_proper, hHi_mass, ?_, ?_⟩
    · intro v hv
      have hsub : outNbhd D v ⊆
          (outNbhd D v ∩ Hi) ∪ K (cycShift i 1) ∪ S (cycShift i 2) := by
        intro y hy
        have h1 := hout_core_sub i v hv hy
        simp only [Finset.mem_union, Finset.mem_inter, Hi] at h1 ⊢
        rcases h1 with ((h | h) | h) | h
        · exact Or.inl (Or.inl ⟨hy, Or.inl h⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl ⟨hy, Or.inr h⟩)
        · exact Or.inr h
      have hout_le : mass w (outNbhd D v) ≤
          mass w (outNbhd D v ∩ Hi) + W (cycShift i 1) + s (cycShift i 2) := by
        have h1 := mass_mono hw_nn hsub
        have h2 := mass_union_le hw_nn ((outNbhd D v ∩ Hi) ∪ K (cycShift i 1)) (S (cycShift i 2))
        have h3 := mass_union_le hw_nn (outNbhd D v ∩ Hi) (K (cycShift i 1))
        linarith
      have hload_v := hw_load v
      dsimp only [δ]
      linarith
    · intro x hx
      have hsub : outNbhd D x ∩ K i ⊆ outNbhd D x ∩ Hi :=
        Finset.inter_subset_inter_left Finset.subset_union_left
      have hmono := mass_mono hw_nn hsub
      have hgood := hS_good i x hx
      have hsi_le : s i ≤ η := le_trans (mass_mono hw_nn (hS_sub_U i)) hw_unc
      linarith [hw x]
  by_cases hcaseA : ∃ i : Fin 4, s i + 3 * s (cycShift i 2) < δ i
  · -- Case A: strict gap at some `i : Fin 4`
    obtain ⟨i, hi_gt⟩ := hcaseA
    by_cases hSi_emp : S i = ∅
    · have hsi0 : s i = 0 := by simp [s, hSi_emp, mass]
      have hle := hδ_le i
      linarith
    · obtain ⟨hHi_ne, hHi_proper, _, hKi_bd, hSi_bd⟩ := hHi_bounds i
      obtain ⟨z, hzHi, hle⟩ := (weightedCH_induce_iff D (K i ∪ S i) 3).1
        (hproper (K i ∪ S i) hHi_ne hHi_proper) w (fun x _ => hw_nn x)
      push_cast at hle
      rcases Finset.mem_union.1 hzHi with hzK | hzS
      · linarith [hKi_bd z hzK]
      · linarith [hSi_bd z hzS]
  · -- Case B: `ε = 0` and `δ i = s i + 3 s_{i+2}` for all `i`; apply Theorem 3B(1) on `H_i`!
    push Not at hcaseA
    have hδ_eq : ∀ i : Fin 4, δ i = s i + 3 * s (cycShift i 2) := by
      intro i
      have hle_sum : ∑ j : Fin 4, δ j ≤ ∑ j : Fin 4, (s j + 3 * s (cycShift j 2)) :=
        Finset.sum_le_sum fun j _ => hcaseA j
      have hsum_eq : ∑ j : Fin 4, (s j + 3 * s (cycShift j 2) - δ j) = 0 := by
        rw [Finset.sum_sub_distrib]
        linarith
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hcaseA j)).1
        hsum_eq i (Finset.mem_univ i)
      linarith
    obtain ⟨x₀, hx₀U⟩ := hU_ne
    have hex_i : ∃ i : Fin 4, x₀ ∈ S i := by
      have hx₀' : x₀ ∈ U02 ∪ U13 := hU_union.symm ▸ hx₀U
      rcases Finset.mem_union.1 hx₀' with hx02 | hx13
      · rcases Finset.mem_union.1 (hS02_eq.symm ▸ hx02) with h0 | h2
        · exact ⟨0, h0⟩
        · exact ⟨2, h2⟩
      · rcases Finset.mem_union.1 (hS13_eq.symm ▸ hx13) with h1 | h3
        · exact ⟨1, h1⟩
        · exact ⟨3, h3⟩
    obtain ⟨i, hx₀Si⟩ := hex_i
    obtain ⟨hHi_ne, hHi_proper, _, hKi_bd, hSi_bd⟩ := hHi_bounds i
    let Hi := K i ∪ S i
    let z : {y : V // y ∈ Hi} → ℝ := fun y => w y.1
    have hz_pos : ∀ y, 0 < z y := fun y => hw y.1
    have hge : ∀ y : {y : V // y ∈ Hi}, 0 ≤ (chSignedMat (D.induce Hi) 3 *ᵥ z) y := by
      intro y
      rw [chSignedMat_mulVec, outNbhd_induce_mass, mass_univ_induce]
      push_cast
      rcases Finset.mem_union.1 y.2 with hyK | hyS
      · have h1 := hKi_bd y.1 hyK
        have h2 := hδ_eq i
        linarith
      · linarith [hSi_bd y.1 hyS]
    have hstr : 0 < (chSignedMat (D.induce Hi) 3 *ᵥ z) ⟨x₀, Finset.mem_union_right _ hx₀Si⟩ := by
      rw [chSignedMat_mulVec, outNbhd_induce_mass, mass_univ_induce]
      push_cast
      linarith [hSi_bd x₀ hx₀Si]
    have hfail := zero_slack_strict_violation (by omega : 2 ≤ 3) hz_pos hge
      ⟨⟨x₀, Finset.mem_union_right _ hx₀Si⟩, hstr⟩
    exact (not_weightedCH_iff_hasStrictPosWitness (D.induce Hi) 3).2 hfail
      (hproper Hi hHi_ne hHi_proper)

/-- **Unconditional Minimal-Failure Corollary of Theorem 3C (`q = 3, m = 4`, NO Hypothesis (4)):**
On ANY nonempty minimal-support weighted `CH(3)` failure `D ∈ QFree(3)` with normalized primal/dual
laws `w = (4 / T) u`, `p = (4 / T) v`, NO 4-core system satisfying A3(2)–(3) can have a nonempty
purely antipodal uncovered set `U = U_{02} ⊔ U_{13}` — completely eliminating the antipodal case
without hypothesis (4)! -/
theorem ch3_minimal_failure_no_purely_antipodal_uncovered [Fintype V] [DecidableEq V] [Nonempty V]
    {D : Digraph V} (hQ : GaloisResidual.QFree D 3) (hmin : IsMinimalPosSupport (chSignedMat D 3)) :
    let B := (chSignedMat D 3)⁻¹
    let u : V → ℝ := B *ᵥ fun _ => 1
    let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
    let T : ℝ := ∑ i : V, u i
    let w : V → ℝ := fun x => (4 / T) * u x
    let p : V → ℝ := fun x => (4 / T) * v x
    ¬ ∃ K : Fin 4 → Finset V,
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, 1 - cleanupEta 3 1 ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta 3 1) ∧
      (Finset.univ \ Finset.univ.biUnion K).Nonempty ∧
      mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta 3 1 ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ x ∈ K i, mass w (K j \ outNbhd D x) ≤ cleanupEta 3 1) ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ y ∈ K j, mass w (K i \ inNbhd D y) ≤ cleanupEta 3 1) ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ x ∈ K i, mass p (K j \ outNbhd D x) ≤ cleanupEta 3 1) ∧
      (∀ x ∈ Finset.univ \ Finset.univ.biUnion K,
        (visOut D w K (cleanupEta 3 1) x = {0, 2} ∧ visIn D p K (cleanupEta 3 1) x = {0, 2}) ∨
        (visOut D w K (cleanupEta 3 1) x = {1, 3} ∧ visIn D p K (cleanupEta 3 1) x = {1, 3})) := by
  dsimp only
  let B := (chSignedMat D 3)⁻¹
  let u : V → ℝ := B *ᵥ fun _ => 1
  let v : V → ℝ := Bᵀ *ᵥ fun _ => 1
  let T : ℝ := ∑ i : V, u i
  let w : V → ℝ := fun x => (4 / T) * u x
  let p : V → ℝ := fun x => (4 / T) * v x
  rintro ⟨K, hK_disj, hw_core, hU_ne, hw_unc, hw_lo, hw_li, hp_lo, hU_anti⟩
  obtain ⟨hu_pos, hv_pos, _, hMu, _⟩ := ch_minimal_primal_dual_eq hmin
  have hMu' : ∀ x : V, (chLoadMat D 3 *ᵥ u) x = T + 1 := hMu
  have hT_pos : 0 < T := Finset.sum_pos (fun i _ => hu_pos i) Finset.univ_nonempty
  have hscale_pos : 0 < 4 / T := div_pos (by norm_num) hT_pos
  have hw_pos : ∀ x, 0 < w x := fun x => mul_pos hscale_pos (hu_pos x)
  have hp_pos : ∀ x, 0 < p x := fun x => mul_pos hscale_pos (hv_pos x)
  have hw_tot : mass w Finset.univ = 4 := by
    dsimp only [mass, w]
    rw [← Finset.mul_sum]
    have hTne : T ≠ 0 := ne_of_gt hT_pos
    change (4 / T) * T = 4
    field_simp [hTne]
  have hw_load : ∀ x : V, w x + 3 * mass w (outNbhd D x) ≥ 4 + 4 / T := by
    intro x
    have h1 : w x + 3 * mass w (outNbhd D x) = (4 / T) * (u x + 3 * mass u (outNbhd D x)) := by
      dsimp only [mass, w]; rw [← Finset.mul_sum]; ring
    have h2 : u x + 3 * mass u (outNbhd D x) = T + 1 := by
      have := hMu' x
      rw [chLoadMat_mulVec] at this
      push_cast at this
      exact this
    rw [h1, h2]
    have hTne : T ≠ 0 := ne_of_gt hT_pos
    have h3 : (4 / T) * (T + 1) = 4 + 4 / T := by field_simp [hTne]
    linarith
  have hproper : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → WeightedCH (D.induce S) 3 := by
    intro S hSne hSuniv
    have hno := hmin.2 S hSne hSuniv
    rw [chSignedMat_principalSub, ← not_weightedCH_iff_hasStrictPosWitness, not_not] at hno
    exact hno
  exact ch3_no_purely_antipodal_uncovered hQ hw_pos hp_pos hw_tot (le_of_lt hscale_pos)
    hw_load hK_disj hw_core hU_ne hw_unc hw_lo hw_li hp_lo hU_anti hproper

end Block5IntervalCleanupAndAntipodal

/-! ## Block 6: Exact `C₁₃` & All-`q` Circulant Refutation of Universal Fixed-Point Residual Extraction (`Astra #118 Proposition B1`) -/

section Block6ResidualFixedPointRefutation

/-- Base directed cycle `C_n = cyclicIntervalDigraph n 1` on `Fin n`. -/
def circCycle (n : ℕ) : Digraph (Fin n) :=
  cyclicIntervalDigraph n 1

/-- Circulant extension `Circ_n(1, 3, 4)` on `Fin n`: `i → j` iff `(j - i) mod n ∈ {1, 3, 4}`. -/
def circ134 (n : ℕ) : Digraph (Fin n) where
  adj i j := cycDist n i j = 1 ∨ cycDist n i j = 3 ∨ cycDist n i j = 4
  loopless i h := by
    rw [cycDist_self] at h
    omega

private lemma reachIn_circCycle_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (u v : Fin n) :
    ReachIn (circCycle n) k u v ↔ cycShift u k = v := by
  induction k generalizing u with
  | zero =>
    simp [ReachIn, cycShift_zero]
  | succ k ih =>
    constructor
    · rintro ⟨w, huw, hwv⟩
      have hd1 : cycDist n u w = 1 := by
        have h1 := huw.1; have h2 := huw.2; omega
      have hw_eq : cycShift u 1 = w := by rw [← hd1, cycShift_cycDist]
      have h1 := (ih w).1 hwv
      rw [← hw_eq, cycShift_add, Nat.add_comm 1 k] at h1
      exact h1
    · intro hsh
      refine ⟨cycShift u 1, ?_, (ih (cycShift u 1)).2 ?_⟩
      · change CyclicIntervalRel n 1 u (cycShift u 1)
        rw [CyclicIntervalRel, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨le_rfl, le_rfl⟩
      · rw [cycShift_add, Nat.add_comm 1 k]
        exact hsh

private lemma reachLe_circCycle_iff {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : k < n) (u v : Fin n) :
    ReachLe (circCycle n) k u v ↔ cycDist n u v ≤ k := by
  constructor
  · rintro ⟨m, hmk, hwalk⟩
    have hsh := (reachIn_circCycle_iff hn m u v).1 hwalk
    have hmod := (cycShift_eq_iff u v m).1 hsh
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hmk hk)] at hmod
    omega
  · intro hle
    exact ⟨cycDist n u v, hle, (reachIn_circCycle_iff hn _ u v).2 (cycShift_cycDist u v)⟩

/-- **Astra #118 Proposition B1 (All-`q` Circulant Refutation of Universal Fixed-Point Residual
Extraction, all `q ≥ 3`):**
For EVERY `q ≥ 3` and `n = 4 * q + 1`, taking `G = C_n` and `H = Circ_n(1, 3, 4)`:
1. `Subdigraph G H`, `QFree G q`, and `QFree H q`;
2. `galoisResidualSet G H i = {i, cycShift i 3}` for every `i : Fin n`;
3. `galoisResidualExpand G H = H` (EXACT Left-Galois fixed point!);
4. For EVERY vertex `i : Fin n`, `expansion G (R_i) = 2` (`b_1(R_i) = 2`) while
   `(reachBall G q (R_i) \ closedOut G (R_i)).card = q < 2 * (q - 1) = (q - 1) * expansion G (R_i)`! -/
theorem allQ_circulant_fixed_point_residual_refutation {q : ℕ} (hq : 3 ≤ q) :
    let n := 4 * q + 1
    let G := circCycle n
    let H := circ134 n
    Subdigraph G H ∧
    GaloisResidual.QFree G q ∧
    GaloisResidual.QFree H q ∧
    (∀ i : Fin n, galoisResidualSet G H i = {i, cycShift i 3}) ∧
    galoisResidualExpand G H = H ∧
    (∀ i : Fin n,
      expansion G (galoisResidualSet G H i) = 2 ∧
      (GaloisResidual.reachBall G q (galoisResidualSet G H i) \
        closedOut G (galoisResidualSet G H i)).card = q ∧
      (GaloisResidual.reachBall G q (galoisResidualSet G H i) \
        closedOut G (galoisResidualSet G H i)).card <
        (q - 1) * expansion G (galoisResidualSet G H i)) := by
  dsimp only
  let n := 4 * q + 1
  let G := circCycle n
  let H := circ134 n
  have hn_ge : 13 ≤ n := by dsimp only [n]; omega
  -- 1. `G ⊆ H ⊆ I(4q + 1, 4)` ⇒ both `QFree q`
  have hGH : Subdigraph G H := fun u v huv => Or.inl (by have := huv.1; have := huv.2; omega)
  have hH_sub_I4 : Subdigraph H (cyclicIntervalDigraph n 4) := by
    intro u v huv
    change CyclicIntervalRel n 4 u v
    rcases huv with h1 | h3 | h4 <;> exact ⟨by omega, by omega⟩
  have hHQ : GaloisResidual.QFree H q := by
    have hIQ : GaloisResidual.QFree (cyclicIntervalDigraph n 4) q := by
      have h : ∀ m : ℕ, m = q * 4 + 1 → GaloisResidual.QFree (cyclicIntervalDigraph m 4) q := by
        rintro m rfl; exact cyclicIntervalDigraph_qFree q 4
      exact h n (by dsimp only [n]; ring)
    exact qFree_mono hH_sub_I4 hIQ
  have hGQ : GaloisResidual.QFree G q := qFree_mono hGH hHQ
  -- Helper: closed out-neighborhood in `H`
  have hmem_closedH : ∀ u x : Fin n,
      x ∈ closedOutPt H u ↔
        cycDist n u x = 0 ∨ cycDist n u x = 1 ∨ cycDist n u x = 3 ∨ cycDist n u x = 4 := by
    intro u x
    rw [mem_closedOutPt, cycDist_eq_zero_iff]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h
    · rintro (h0 | h)
      · exact Or.inl h0.symm
      · exact Or.inr h
  -- 2. Exact residual set `R_i = {i, cycShift i 3}`
  have hres : ∀ i : Fin n, galoisResidualSet G H i = {i, cycShift i 3} := by
    intro i
    ext x
    rw [mem_galoisResidualSet, Finset.mem_insert, Finset.mem_singleton]
    have hpred_adj : G.adj (cycShiftBack i 1) i := by
      change CyclicIntervalRel n 1 (cycShiftBack i 1) i
      rw [CyclicIntervalRel, cycDist_cycShiftBack_left, Nat.mod_eq_of_lt (by omega)]
      exact ⟨le_rfl, le_rfl⟩
    have hdist_pred : cycDist n (cycShiftBack i 1) x = (cycDist n i x + 1) % n := by
      have hsh : cycShift (cycShiftBack i 1) (cycDist n i x + 1) = x := by
        rw [Nat.add_comm, ← cycShift_add, cycShift_cycShiftBack, cycShift_cycDist]
      exact ((cycShift_eq_iff (cycShiftBack i 1) x (cycDist n i x + 1)).1 hsh).symm
    constructor
    · intro hall
      have h1 := (hmem_closedH i x).1 (hall i (Or.inl rfl))
      have h2 := (hmem_closedH (cycShiftBack i 1) x).1 (hall (cycShiftBack i 1) (Or.inr hpred_adj))
      rw [hdist_pred] at h2
      rcases h1 with d0 | d1 | d3 | d4
      · exact Or.inl ((cycDist_eq_zero_iff i x).1 d0).symm
      · rw [d1, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · exact Or.inr (by rw [← d3, cycShift_cycDist])
      · rw [d4, Nat.mod_eq_of_lt (by omega)] at h2; omega
    · rintro (hx | hx)
      · rw [hx]
        rintro u (rfl | hui)
        · exact self_mem_closedOutPt H u
        · exact mem_closedOutPt.2 (Or.inr (hGH u i hui))
      · rw [hx]
        rintro u (rfl | hui)
        · exact (hmem_closedH u _).2 (Or.inr (Or.inr (Or.inl (by
            rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]))))
        · have hd1 : cycDist n u i = 1 := by have := hui.1; have := hui.2; omega
          have hu_eq : u = cycShiftBack i 1 := by
            apply cycShift_cancel 1
            rw [cycShift_cycShiftBack, ← hd1, cycShift_cycDist]
          subst hu_eq
          refine (hmem_closedH _ _).2 (Or.inr (Or.inr (Or.inr ?_)))
          rw [← hx, hdist_pred, hx, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : 3 < n),
            Nat.mod_eq_of_lt (by omega : 3 + 1 < n)]
  -- 3. Exact Left-Galois fixed point `F_G(H) = H`
  have hcl_res : ∀ i : Fin n, closedOut G (galoisResidualSet G H i) = closedOutPt H i := by
    intro i
    rw [hres i]
    ext x
    rw [mem_closedOut, hmem_closedH]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((hx | hx) | ⟨u, hu | hu, hux⟩)
      · rw [hx]; exact Or.inl (cycDist_self i)
      · rw [hx]
        exact Or.inr (Or.inr (Or.inl (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)])))
      · rw [hu] at hux
        have hd1 : cycDist n i x = 1 := by have := hux.1; have := hux.2; omega
        exact Or.inr (Or.inl hd1)
      · rw [hu] at hux
        have hd1 : cycDist n (cycShift i 3) x = 1 := by have := hux.1; have := hux.2; omega
        have hsh : cycShift i 4 = x := by
          rw [show (4 : ℕ) = 3 + 1 from rfl, ← cycShift_add, ← hd1, cycShift_cycDist]
        have hd4 : cycDist n i x = 4 := by
          rw [← hsh, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]
        exact Or.inr (Or.inr (Or.inr hd4))
    · rintro (d0 | d1 | d3 | d4)
      · exact Or.inl (Or.inl ((cycDist_eq_zero_iff i x).1 d0).symm)
      · refine Or.inr ⟨i, Or.inl rfl, ?_⟩
        change CyclicIntervalRel n 1 i x; rw [CyclicIntervalRel, d1]; exact ⟨le_rfl, le_rfl⟩
      · exact Or.inl (Or.inr (by rw [← d3, cycShift_cycDist]))
      · refine Or.inr ⟨cycShift i 3, Or.inr rfl, ?_⟩
        change CyclicIntervalRel n 1 (cycShift i 3) x
        have hsh : cycShift (cycShift i 3) 1 = x := by
          rw [cycShift_add, show 3 + 1 = 4 from rfl, ← d4, cycShift_cycDist]
        rw [CyclicIntervalRel, ← hsh, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨le_rfl, le_rfl⟩
  have hfix : galoisResidualExpand G H = H := by
    ext i j
    have hcl := closedOutPt_galoisResidualExpand hGH i
    have hmem : j ∈ closedOutPt (galoisResidualExpand G H) i ↔ j ∈ closedOutPt H i := by
      rw [hcl, hcl_res i]
    simp only [mem_closedOutPt] at hmem
    by_cases hij : j = i
    · subst hij; simp [Digraph.loopless]
    · simpa [hij] using hmem
  -- 4. Exact shell counts for every `i : Fin n`
  have hshells : ∀ i : Fin n,
      expansion G (galoisResidualSet G H i) = 2 ∧
      (GaloisResidual.reachBall G q (galoisResidualSet G H i) \
        closedOut G (galoisResidualSet G H i)).card = q ∧
      (GaloisResidual.reachBall G q (galoisResidualSet G H i) \
        closedOut G (galoisResidualSet G H i)).card <
        (q - 1) * expansion G (galoisResidualSet G H i) := by
    intro i
    have hcard_R : (galoisResidualSet G H i).card = 2 := by
      rw [hres i, Finset.card_pair]
      intro heq
      have := congrArg (cycDist n i) heq
      rw [cycDist_self, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)] at this
      omega
    have hcard_cl : (closedOut G (galoisResidualSet G H i)).card = 4 := by
      rw [hcl_res i]
      have hset : closedOutPt H i =
          ({0, 1, 3, 4} : Finset ℕ).image (cycShift i) := by
        ext x
        rw [hmem_closedH, Finset.mem_image]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h)
          · exact ⟨0, Or.inl rfl, by rw [← h, cycShift_cycDist]⟩
          · exact ⟨1, Or.inr (Or.inl rfl), by rw [← h, cycShift_cycDist]⟩
          · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), by rw [← h, cycShift_cycDist]⟩
          · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), by rw [← h, cycShift_cycDist]⟩
        · rintro ⟨r, rfl | rfl | rfl | rfl, rfl⟩
          · exact Or.inl (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)])
          · exact Or.inr (Or.inl (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]))
          · exact Or.inr (Or.inr (Or.inl (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)])))
          · exact Or.inr (Or.inr (Or.inr (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)])))
      rw [hset, Finset.card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
        have ha_lt : a < n := by rcases ha with rfl | rfl | rfl | rfl <;> omega
        have hb_lt : b < n := by rcases hb with rfl | rfl | rfl | rfl <;> omega
        exact (cycShift_cycShift_eq_iff i ha_lt hb_lt).1 hab
    have hb1 : expansion G (galoisResidualSet G H i) = 2 := by
      unfold expansion outBoundary
      have hsub := subset_closedOut G (galoisResidualSet G H i)
      have hc := Finset.card_sdiff_add_card_eq_card hsub
      omega
    have hball_eq : GaloisResidual.reachBall G q (galoisResidualSet G H i) = cycInterval n i (q + 4) := by
      ext x
      rw [GaloisResidual.mem_reachBall, hres i, mem_cycInterval_iff i x (by omega)]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, hu | hu, hreach⟩
        · rw [hu] at hreach
          have hle := (reachLe_circCycle_iff (by omega) (by omega : q < n) i x).1 hreach
          omega
        · rw [hu] at hreach
          have hle := (reachLe_circCycle_iff (by omega) (by omega : q < n) (cycShift i 3) x).1 hreach
          have hsh : cycShift i (3 + cycDist n (cycShift i 3) x) = x := by
            rw [← cycShift_add, cycShift_cycDist]
          have hmod := (cycShift_eq_iff i x (3 + cycDist n (cycShift i 3) x)).1 hsh
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
      · intro hlt
        by_cases hle3 : cycDist n i x ≤ q
        · exact ⟨i, Or.inl rfl, (reachLe_circCycle_iff (by omega) (by omega : q < n) i x).2 hle3⟩
        · refine ⟨cycShift i 3, Or.inr rfl,
            (reachLe_circCycle_iff (by omega) (by omega : q < n) (cycShift i 3) x).2 ?_⟩
          have hsh : cycShift (cycShift i 3) (cycDist n i x - 3) = x := by
            rw [cycShift_add]
            have hsum : 3 + (cycDist n i x - 3) = cycDist n i x := by omega
            rw [hsum, cycShift_cycDist]
          have hmod := (cycShift_eq_iff (cycShift i 3) x (cycDist n i x - 3)).1 hsh
          rw [Nat.mod_eq_of_lt (by omega)] at hmod
          omega
    have hsub_cl_ball : closedOut G (galoisResidualSet G H i) ⊆
        GaloisResidual.reachBall G q (galoisResidualSet G H i) := by
      rw [← reachBall_one_eq_closedOut]
      intro y hy
      rcases GaloisResidual.mem_reachBall.1 hy with ⟨u, hu, m, hm1, hwalk⟩
      exact GaloisResidual.mem_reachBall.2 ⟨u, hu, m, hm1.trans (by omega), hwalk⟩
    have hcard_ball : (GaloisResidual.reachBall G q (galoisResidualSet G H i)).card = q + 4 := by
      rw [hball_eq, card_cycInterval i (by omega)]
    have hcard_hi :
        (GaloisResidual.reachBall G q (galoisResidualSet G H i) \
          closedOut G (galoisResidualSet G H i)).card = q := by
      have hc := Finset.card_sdiff_add_card_eq_card hsub_cl_ball
      omega
    exact ⟨hb1, hcard_hi, by rw [hb1, hcard_hi]; omega⟩
  exact ⟨hGH, hGQ, hHQ, hres, hfix, hshells⟩

/-- **Astra #118 Proposition B1 Concrete `C₁₃` Kernel Witness (`q = 3, n = 13`):**
With `G = C₁₃` and `H = Circ₁₃(1, 3, 4)`:
- `Subdigraph G H`, `QFree G 3`, `QFree H 3`;
- Exact Left-Galois fixed point `galoisResidualExpand G H = H` with `R_i = {i, cycShift i 3}`;
- For EVERY vertex `i : Fin 13`, the exact shell sizes in `G` are `b_1(R_i) = 2`, `b_2(R_i) = 2`,
  `b_3(R_i) = 1`, giving `b_2(R_i) + b_3(R_i) = 3 < 4 = 2 * b_1(R_i)` — refuting universal
  fixed-point residual extraction in the Lean 4.35 kernel! -/
theorem c13_fixed_point_residual_refutation :
    let G := circCycle 13
    let H := circ134 13
    Subdigraph G H ∧
    GaloisResidual.QFree G 3 ∧
    GaloisResidual.QFree H 3 ∧
    (∀ i : Fin 13, galoisResidualSet G H i = {i, cycShift i 3}) ∧
    galoisResidualExpand G H = H ∧
    (∀ i : Fin 13,
      let R := galoisResidualSet G H i
      let b1 := expansion G R
      let b2 := (GaloisResidual.reachBall G 2 R \ closedOut G R).card
      let b3 := (GaloisResidual.reachBall G 3 R \ GaloisResidual.reachBall G 2 R).card
      b1 = 2 ∧ b2 = 2 ∧ b3 = 1 ∧ b2 + b3 = 3 ∧ b2 + b3 < 2 * b1) := by
  obtain ⟨hGH, hGQ, hHQ, hres, hfix, hshells⟩ :=
    allQ_circulant_fixed_point_residual_refutation (le_refl 3)
  refine ⟨hGH, hGQ, hHQ, hres, hfix, fun i => ?_⟩
  dsimp only
  obtain ⟨hb1, hhi, _⟩ := hshells i
  change expansion (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i) = 2 at hb1
  change (GaloisResidual.reachBall (circCycle 13) 3
      (galoisResidualSet (circCycle 13) (circ134 13) i) \
      closedOut (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i)).card = 3 at hhi
  have hball2 : GaloisResidual.reachBall (circCycle 13) 2
      (galoisResidualSet (circCycle 13) (circ134 13) i) = cycInterval 13 i 6 := by
    ext x
    rw [GaloisResidual.mem_reachBall, hres i, mem_cycInterval_iff i x (by omega)]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu | hu, hreach⟩
      · rw [hu] at hreach
        have hle := (reachLe_circCycle_iff (by omega) (by omega : 2 < 13) i x).1 hreach
        omega
      · rw [hu] at hreach
        have hle := (reachLe_circCycle_iff (by omega) (by omega : 2 < 13) (cycShift i 3) x).1 hreach
        have hsh : cycShift i (3 + cycDist 13 (cycShift i 3) x) = x := by
          rw [← cycShift_add, cycShift_cycDist]
        have hmod := (cycShift_eq_iff i x (3 + cycDist 13 (cycShift i 3) x)).1 hsh
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        omega
    · intro hlt
      by_cases hle2 : cycDist 13 i x ≤ 2
      · exact ⟨i, Or.inl rfl, (reachLe_circCycle_iff (by omega) (by omega : 2 < 13) i x).2 hle2⟩
      · refine ⟨cycShift i 3, Or.inr rfl,
          (reachLe_circCycle_iff (by omega) (by omega : 2 < 13) (cycShift i 3) x).2 ?_⟩
        have hsh : cycShift (cycShift i 3) (cycDist 13 i x - 3) = x := by
          rw [cycShift_add]
          have hsum : 3 + (cycDist 13 i x - 3) = cycDist 13 i x := by omega
          rw [hsum, cycShift_cycDist]
        have hmod := (cycShift_eq_iff (cycShift i 3) x (cycDist 13 i x - 3)).1 hsh
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        omega
  have hcard_b2_tot : (GaloisResidual.reachBall (circCycle 13) 2
      (galoisResidualSet (circCycle 13) (circ134 13) i)).card = 6 := by
    rw [hball2, card_cycInterval i (by omega)]
  have hsub12 : closedOut (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i) ⊆
      GaloisResidual.reachBall (circCycle 13) 2 (galoisResidualSet (circCycle 13) (circ134 13) i) := by
    rw [← reachBall_one_eq_closedOut]
    intro y hy
    rcases GaloisResidual.mem_reachBall.1 hy with ⟨u, hu, m, hm, hwalk⟩
    exact GaloisResidual.mem_reachBall.2 ⟨u, hu, m, hm.trans (by omega), hwalk⟩
  have hsub23 : GaloisResidual.reachBall (circCycle 13) 2
      (galoisResidualSet (circCycle 13) (circ134 13) i) ⊆
      GaloisResidual.reachBall (circCycle 13) 3
      (galoisResidualSet (circCycle 13) (circ134 13) i) := by
    intro y hy
    rcases GaloisResidual.mem_reachBall.1 hy with ⟨u, hu, m, hm, hwalk⟩
    exact GaloisResidual.mem_reachBall.2 ⟨u, hu, m, hm.trans (by omega), hwalk⟩
  have hsub13 : closedOut (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i) ⊆
      GaloisResidual.reachBall (circCycle 13) 3 (galoisResidualSet (circCycle 13) (circ134 13) i) :=
    hsub12.trans hsub23
  have hcard_R : (galoisResidualSet (circCycle 13) (circ134 13) i).card = 2 := by
    rw [hres i, Finset.card_pair]
    intro heq
    have := congrArg (cycDist 13 i) heq
    rw [cycDist_self, cycDist_cycShift_right] at this
    omega
  have hcard_cl : (closedOut (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i)).card = 4 := by
    have hc := Finset.card_sdiff_add_card_eq_card
      (subset_closedOut (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i))
    unfold expansion outBoundary at hb1
    omega
  have hcard_b3_tot : (GaloisResidual.reachBall (circCycle 13) 3
      (galoisResidualSet (circCycle 13) (circ134 13) i)).card = 7 := by
    have hc := Finset.card_sdiff_add_card_eq_card hsub13
    omega
  have hb2 : (GaloisResidual.reachBall (circCycle 13) 2 (galoisResidualSet (circCycle 13) (circ134 13) i) \
      closedOut (circCycle 13) (galoisResidualSet (circCycle 13) (circ134 13) i)).card = 2 := by
    have hc := Finset.card_sdiff_add_card_eq_card hsub12
    omega
  have hb3 : (GaloisResidual.reachBall (circCycle 13) 3 (galoisResidualSet (circCycle 13) (circ134 13) i) \
      GaloisResidual.reachBall (circCycle 13) 2 (galoisResidualSet (circCycle 13) (circ134 13) i)).card = 1 := by
    have hc := Finset.card_sdiff_add_card_eq_card hsub23
    omega
  exact ⟨hb1, hb2, hb3, by omega, by rw [hb1, hb2, hb3]; omega⟩

end Block6ResidualFixedPointRefutation

/-! ## Block 7: Astra #120 Stationary & Quotient-Relaxation Obstructions (§3.3 — Zero `native_decide`) -/

section Block7StationaryObstructions

/-! ### 7A. Three-Block Algebraic Quotient Obstruction `(E, K, M_*)` -/

/-- Exact rational `3 × 3` test matrix `E` of Astra #120's three-block algebraic obstruction. -/
def obstr3E : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![12, 1, -3], ![68, 12, -66], ![-59, 16, 16]]

/-- Skew-asymmetric combination `K = 2 E - Eᵀ`. -/
def obstr3K : Matrix (Fin 3) (Fin 3) ℚ :=
  (2 : ℚ) • obstr3E - obstr3Eᵀ

/-- Quotient load matrix `M_* = J - K / 256` violating weighted `CH(3)` with `σ = 768 / 769 < 1`. -/
def obstr3M : Matrix (Fin 3) (Fin 3) ℚ :=
  allOnes - (1 / 256 : ℚ) • obstr3K

/-- Exact strictly positive rational inverse witness `(M_* - J)⁻¹`. -/
def obstr3Inv : Matrix (Fin 3) (Fin 3) ℚ :=
  (256 / 30078 : ℚ) • Matrix.of ![![14696, 6250, 9132], ![14860, 6287, 8931], ![14610, 6414, 9054]]

private lemma principal_nonneg_of_left_cert {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (S : Finset (Fin n)) (c : Fin n → ℚ)
    (hc_nn : ∀ i ∈ S, 0 ≤ c i) (hc_pos : 0 < ∑ i ∈ S, c i)
    (hc_col : ∀ j ∈ S, 0 ≤ ∑ i ∈ S, c i * M i j) :
    ∀ w : Fin n → ℚ, (∀ j ∈ S, 0 ≤ w j) → ∃ i ∈ S, 0 ≤ ∑ j ∈ S, M i j * w j := by
  intro w hw
  by_contra hneg
  push Not at hneg
  have hlt : ∑ i ∈ S, c i * (∑ j ∈ S, M i j * w j) < 0 := by
    obtain ⟨i₀, hi₀S, hi₀_pos⟩ : ∃ i₀ ∈ S, 0 < c i₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i ∈ S, c i = 0 :=
        Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hc_nn i hi)
      linarith
    calc ∑ i ∈ S, c i * (∑ j ∈ S, M i j * w j)
        < ∑ _i ∈ S, (0 : ℚ) := by
          refine Finset.sum_lt_sum (fun i hi =>
            mul_nonpos_of_nonneg_of_nonpos (hc_nn i hi) (le_of_lt (hneg i hi))) ?_
          exact ⟨i₀, hi₀S, mul_neg_of_pos_of_neg hi₀_pos (hneg i₀ hi₀S)⟩
      _ = 0 := by simp
  have hge : 0 ≤ ∑ i ∈ S, c i * (∑ j ∈ S, M i j * w j) := by
    have hswap : ∑ i ∈ S, c i * (∑ j ∈ S, M i j * w j) =
        ∑ j ∈ S, (∑ i ∈ S, c i * M i j) * w j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hswap]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (hc_col j hj) (hw j hj)
  linarith

/-- **Astra #120 Three-Block Algebraic Obstruction (`§3.3`):**
For the explicit `3 × 3` rational triple `(obstr3E, obstr3K, obstr3M)`:
1. Exact quotient SNC relation: `J - (1/3) • (2 M_* + M_*ᵀ) = (1/256) • E`;
2. Scalar orientation feasibility: `0 < M_* i i ≤ 1` and for `i ≠ j`, `0 < M_* i j` and
   `M_* i j + M_* j i ≤ 3`;
3. Every nonempty principal submatrix of `E` and of `Eᵀ` passes the SNC test (no nonnegative vector
   has strictly negative image), certified by explicit nonnegative dual multipliers;
4. Yet `K *ᵥ 1 = -1`, `M_* *ᵥ (256/769 • 1) = 1` with total mass `σ = 768/769 < 1`,
   `M_* - J` has strictly positive two-sided inverse `obstr3Inv > 0`, and `M_*ᵀ` likewise has a
   strictly positive solution `y > 0` with `M_*ᵀ *ᵥ y = 1` and `∑ y = 768/769 < 1`. -/
theorem threeBlock_algebraic_obstruction :
    (allOnes - (1 / 3 : ℚ) • ((2 : ℚ) • obstr3M + obstr3Mᵀ) = (1 / 256 : ℚ) • obstr3E) ∧
    (∀ i : Fin 3, 0 < obstr3M i i ∧ obstr3M i i ≤ 1) ∧
    (∀ i j : Fin 3, i ≠ j → 0 < obstr3M i j ∧ obstr3M i j + obstr3M j i ≤ 3) ∧
    (∀ S : Finset (Fin 3), S.Nonempty →
      (∀ w : Fin 3 → ℚ, (∀ j ∈ S, 0 ≤ w j) → ∃ i ∈ S, 0 ≤ ∑ j ∈ S, obstr3E i j * w j) ∧
      (∀ w : Fin 3 → ℚ, (∀ j ∈ S, 0 ≤ w j) → ∃ i ∈ S, 0 ≤ ∑ j ∈ S, obstr3E j i * w j)) ∧
    (obstr3K *ᵥ (fun _ => (1 : ℚ)) = fun _ => -1) ∧
    (obstr3M *ᵥ (fun _ => (256 / 769 : ℚ)) = fun _ => 1) ∧
    (∑ _i : Fin 3, (256 / 769 : ℚ) = 768 / 769) ∧
    ((obstr3M - allOnes) * obstr3Inv = 1) ∧
    (obstr3Inv * (obstr3M - allOnes) = 1) ∧
    (∀ i j : Fin 3, 0 < obstr3Inv i j) ∧
    (let y : Fin 3 → ℚ := (1 / 769 : ℚ) • (obstr3Invᵀ *ᵥ fun _ => 1)
     (∀ i : Fin 3, 0 < y i) ∧ obstr3Mᵀ *ᵥ y = (fun _ => 1) ∧ ∑ i : Fin 3, y i = 768 / 769) := by
  have hrel : allOnes - (1 / 3 : ℚ) • ((2 : ℚ) • obstr3M + obstr3Mᵀ) = (1 / 256 : ℚ) • obstr3E := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [obstr3M, obstr3K, obstr3E, allOnes, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hdiag : ∀ i : Fin 3, 0 < obstr3M i i ∧ obstr3M i i ≤ 1 := by
    intro i; fin_cases i <;>
      norm_num [obstr3M, obstr3K, obstr3E, allOnes, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hoff : ∀ i j : Fin 3, i ≠ j → 0 < obstr3M i j ∧ obstr3M i j + obstr3M j i ≤ 3 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | norm_num [obstr3M, obstr3K, obstr3E, allOnes, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hprin : ∀ S : Finset (Fin 3), S.Nonempty →
      (∀ w : Fin 3 → ℚ, (∀ j ∈ S, 0 ≤ w j) → ∃ i ∈ S, 0 ≤ ∑ j ∈ S, obstr3E i j * w j) ∧
      (∀ w : Fin 3 → ℚ, (∀ j ∈ S, 0 ≤ w j) → ∃ i ∈ S, 0 ≤ ∑ j ∈ S, obstr3E j i * w j) := by
    intro S hSne
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;> by_cases h2 : (2 : Fin 3) ∈ S
    · -- S = {0, 1, 2}
      have hS : S = Finset.univ := by
        ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E Finset.univ ![5, 0, 1] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ Finset.univ ![0, 1, 0] ?_ ?_ ?_⟩
      · intro i _; fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_three]
      · intro j _; fin_cases j <;> norm_num [Fin.sum_univ_three, obstr3E, Matrix.of_apply]
      · intro i _; fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_three]
      · intro j _; fin_cases j <;>
          norm_num [Fin.sum_univ_three, obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · -- S = {0, 1}
      have hS : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E {0, 1} ![1, 0, 0] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ {0, 1} ![0, 1, 0] ?_ ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num
      · norm_num
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [obstr3E, Matrix.of_apply]
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num
      · norm_num
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · -- S = {0, 2}
      have hS : S = {0, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E {0, 2} ![5, 0, 1] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ {0, 2} ![4, 0, 15] ?_ ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num
      · norm_num
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [obstr3E, Matrix.of_apply]
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num
      · norm_num
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · -- S = {0}
      have hS : S = {0} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E {0} ![1, 0, 0] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ {0} ![1, 0, 0] ?_ ?_ ?_⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; norm_num
      · norm_num
      · intro j hj; rw [Finset.mem_singleton.mp hj]; norm_num [obstr3E, Matrix.of_apply]
      · intro i hi; rw [Finset.mem_singleton.mp hi]; norm_num
      · norm_num
      · intro j hj; rw [Finset.mem_singleton.mp hj]
        norm_num [obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · -- S = {1, 2}
      have hS : S = {1, 2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E {1, 2} ![0, 0, 1] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ {1, 2} ![0, 1, 0] ?_ ?_ ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num
      · norm_num
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [obstr3E, Matrix.of_apply]
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> norm_num
      · norm_num
      · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> norm_num [obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · -- S = {1}
      have hS : S = {1} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E {1} ![0, 1, 0] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ {1} ![0, 1, 0] ?_ ?_ ?_⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; norm_num
      · norm_num
      · intro j hj; rw [Finset.mem_singleton.mp hj]; norm_num [obstr3E, Matrix.of_apply]
      · intro i hi; rw [Finset.mem_singleton.mp hi]; norm_num
      · norm_num
      · intro j hj; rw [Finset.mem_singleton.mp hj]
        norm_num [obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · -- S = {2}
      have hS : S = {2} := by ext x; fin_cases x <;> simp [h0, h1, h2]
      subst hS
      refine ⟨principal_nonneg_of_left_cert obstr3E {2} ![0, 0, 1] ?_ ?_ ?_,
        principal_nonneg_of_left_cert obstr3Eᵀ {2} ![0, 0, 1] ?_ ?_ ?_⟩
      · intro i hi; rw [Finset.mem_singleton.mp hi]; norm_num
      · norm_num
      · intro j hj; rw [Finset.mem_singleton.mp hj]; norm_num [obstr3E, Matrix.of_apply]
      · intro i hi; rw [Finset.mem_singleton.mp hi]; norm_num
      · norm_num
      · intro j hj; rw [Finset.mem_singleton.mp hj]
        norm_num [obstr3E, Matrix.transpose_apply, Matrix.of_apply]
    · exfalso
      obtain ⟨x, hx⟩ := hSne
      fin_cases x <;> simp [h0, h1, h2] at hx
  have hK1 : obstr3K *ᵥ (fun _ => (1 : ℚ)) = fun _ => -1 := by
    ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obstr3K, obstr3E,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hMx : obstr3M *ᵥ (fun _ => (256 / 769 : ℚ)) = fun _ => 1 := by
    ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obstr3M, obstr3K, obstr3E, allOnes,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  have hsumx : ∑ _i : Fin 3, (256 / 769 : ℚ) = 768 / 769 := by
    norm_num
  have hMI : (obstr3M - allOnes) * obstr3Inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, obstr3M, obstr3K, obstr3E, obstr3Inv, allOnes,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
  have hIM : obstr3Inv * (obstr3M - allOnes) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, obstr3M, obstr3K, obstr3E, obstr3Inv, allOnes,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul]
  have hInv_pos : ∀ i j : Fin 3, 0 < obstr3Inv i j := by
    intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [obstr3Inv, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  refine ⟨hrel, hdiag, hoff, hprin, hK1, hMx, hsumx, hMI, hIM, hInv_pos, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obstr3Inv,
        Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  · ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obstr3M, obstr3K, obstr3E,
        obstr3Inv, allOnes, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  · norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, obstr3Inv,
      Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]

/-! ### 7B. Nine-Vertex `C_4[H, 1, 1, 1]` `(T - A)` vs `(R - A)` Separation -/

/-- Decidable adjacency function for `C_4[H, 1, 1, 1]` on `Fin 9` (rows:
`236, 236, 46, 46, 56, 016, 7, 8, 012345`). -/
def nineVertAdj (i j : Fin 9) : Bool :=
  match i.val with
  | 0 => j.val == 2 || j.val == 3 || j.val == 6
  | 1 => j.val == 2 || j.val == 3 || j.val == 6
  | 2 => j.val == 4 || j.val == 6
  | 3 => j.val == 4 || j.val == 6
  | 4 => j.val == 5 || j.val == 6
  | 5 => j.val == 0 || j.val == 1 || j.val == 6
  | 6 => j.val == 7
  | 7 => j.val == 8
  | _ => j.val < 6

/-- The 9-vertex digraph `D = C_4[H, 1, 1, 1]` (`H = C_4[2, 2, 1, 1]`). -/
def nineVertDigraph : Digraph (Fin 9) where
  adj i j := nineVertAdj i j = true
  loopless i := by fin_cases i <;> decide

/-- Self-converse reversal involution `0 ↔ 2, 1 ↔ 3, 4 ↔ 5, 6 ↔ 8, 7 ↔ 7` on `Fin 9`. -/
def nineVertRevFun : Fin 9 → Fin 9
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩
  | ⟨4, _⟩ => ⟨5, by omega⟩
  | ⟨5, _⟩ => ⟨4, by omega⟩
  | ⟨6, _⟩ => ⟨8, by omega⟩
  | ⟨7, _⟩ => ⟨7, by omega⟩
  | ⟨8, _⟩ => ⟨6, by omega⟩

/-- Self-converse equivalence `nineVertRev : Fin 9 ≃ Fin 9`. -/
def nineVertRev : Fin 9 ≃ Fin 9 where
  toFun := nineVertRevFun
  invFun := nineVertRevFun
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Exact integer numerator of the positive load solution `13811 * x` on `nineVertDigraph`. -/
def nineVertXNum : Fin 9 → ℤ :=
  ![410, 410, 470, 470, 920, 770, 3527, 3428, 3461]

/-- Exact integer numerator of `13811 * s_i` on `nineVertDigraph`. -/
def nineVertSNum : Fin 9 → ℤ :=
  ![4467, 4467, 4447, 4447, 4297, 4347, 3428, 3461, 3450]

/-- Exact positive integer stationary-balance vector `w` satisfying `w_i s_i = x_i ∑_{j → i} w_j`. -/
def nineVertWNum : Fin 9 → ℤ :=
  ![35299896733944319060, 35299896733944319060,
    40646774638419659220, 40646774638419659220,
    84630885617119475120, 70608799170832833020,
    316002972026768755425, 312989941666501962900, 313987880610945882202]

/-- Common positive denominator `D_* = wᵀ s_num = 4597251620870825586104000`. -/
def nineVertDen : ℤ := 4597251620870825586104000

/-- Positive exact-load vector `x = nineVertXNum / 13811`. -/
noncomputable def nineVertX (i : Fin 9) : ℝ := (nineVertXNum i : ℝ) / 13811

/-- Positive stationary probability `π_i = w_i * s_num_i / D_*` of `weightBiasedMarkov`. -/
noncomputable def nineVertPi (i : Fin 9) : ℝ :=
  ((nineVertWNum i * nineVertSNum i : ℤ) : ℝ) / (nineVertDen : ℝ)

/-- Normalized stationary dual functional `ν_i = π_i / s_i = 13811 * w_i / D_*`. -/
noncomputable def nineVertNu (i : Fin 9) : ℝ :=
  nineVertPi i / mass nineVertX (outNbhd nineVertDigraph i)

private lemma nineVert_qFree3 : GaloisResidual.QFree nineVertDigraph 3 := by
  have h1 : ∀ v : Fin 9, ¬ nineVertDigraph.adj v v := nineVertDigraph.loopless
  have h2 : ∀ u v : Fin 9, ¬ (nineVertDigraph.adj u v ∧ nineVertDigraph.adj v u) := by
    have hb : ∀ u v : Fin 9, !(nineVertAdj u v && nineVertAdj v u) = true := by decide
    intro u v ⟨huv, hvu⟩
    have := hb u v
    simp [nineVertDigraph] at huv hvu
    simp [huv, hvu] at this
  have h3 : ∀ u v w : Fin 9,
      ¬ (nineVertDigraph.adj u v ∧ nineVertDigraph.adj v w ∧ nineVertDigraph.adj w u) := by
    have hb : ∀ u v w : Fin 9, !(nineVertAdj u v && nineVertAdj v w && nineVertAdj w u) = true := by
      decide
    intro u v w ⟨huv, hvw, hwu⟩
    have := hb u v w
    simp [nineVertDigraph] at huv hvw hwu
    simp [huv, hvw, hwu] at this
  intro m hm1 hm3 ⟨v, hcyc⟩
  interval_cases m
  · rcases hcyc with ⟨w, hvw, rfl⟩
    exact h1 _ hvw
  · rcases hcyc with ⟨w, hvw, ⟨z, hwz, rfl⟩⟩
    exact h2 _ _ ⟨hvw, hwz⟩
  · rcases hcyc with ⟨w, hvw, ⟨u, hwu, ⟨z, huz, rfl⟩⟩⟩
    exact h3 _ _ _ ⟨hvw, hwu, huz⟩

private lemma nineVert_strong : nineVertDigraph.IsStronglyConnected := by
  have h6_to_all : ∀ j : Fin 9, nineVertDigraph.Reaches 6 j := by
    have h67 : nineVertDigraph.adj 6 7 := rfl
    have h78 : nineVertDigraph.adj 7 8 := rfl
    have h68 : nineVertDigraph.Reaches 6 8 :=
      Relation.ReflTransGen.head h67 (Relation.ReflTransGen.single h78)
    intro j
    fin_cases j
    · exact h68.tail rfl
    · exact h68.tail rfl
    · exact h68.tail rfl
    · exact h68.tail rfl
    · exact h68.tail rfl
    · exact h68.tail rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single h67
    · exact h68
  have hall_to_6 : ∀ i : Fin 9, nineVertDigraph.Reaches i 6 := by
    intro i
    fin_cases i
    · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.single rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (rfl : nineVertDigraph.adj 7 8)
        (Relation.ReflTransGen.head (rfl : nineVertDigraph.adj 8 0)
          (Relation.ReflTransGen.single rfl))
    · exact Relation.ReflTransGen.head (rfl : nineVertDigraph.adj 8 0)
        (Relation.ReflTransGen.single rfl)
  intro i j
  exact (hall_to_6 i).trans (h6_to_all j)

private lemma nineVert_outMass (i : Fin 9) :
    mass nineVertX (outNbhd nineVertDigraph i) = (nineVertSNum i : ℝ) / 13811 := by
  have hfilt : outNbhd nineVertDigraph i = Finset.univ.filter fun j : Fin 9 => nineVertAdj i j = true := by
    ext j; simp [mem_outNbhd, nineVertDigraph]
  unfold mass
  rw [hfilt, Finset.sum_filter]
  fin_cases i <;>
    simp [Fin.sum_univ_succ, nineVertAdj, nineVertX, nineVertXNum, nineVertSNum] <;> norm_num

private def nineVertSecondAdj (i j : Fin 9) : Bool :=
  (j != i) && !nineVertAdj i j &&
  ((nineVertAdj i 0 && nineVertAdj 0 j) ||
   (nineVertAdj i 1 && nineVertAdj 1 j) ||
   (nineVertAdj i 2 && nineVertAdj 2 j) ||
   (nineVertAdj i 3 && nineVertAdj 3 j) ||
   (nineVertAdj i 4 && nineVertAdj 4 j) ||
   (nineVertAdj i 5 && nineVertAdj 5 j) ||
   (nineVertAdj i 6 && nineVertAdj 6 j) ||
   (nineVertAdj i 7 && nineVertAdj 7 j) ||
   (nineVertAdj i 8 && nineVertAdj 8 j))

private lemma nineVert_secondOutN_mass (i : Fin 9) :
    mass nineVertX (secondOutN nineVertDigraph i) - mass nineVertX (outNbhd nineVertDigraph i) =
      ((![(-119 : ℤ), -119, -249, -249, -49, 21, 33, -11, 77] i : ℤ) : ℝ) / 13811 := by
  have hex : ∀ j : Fin 9,
      (∃ u : Fin 9, nineVertAdj i u = true ∧ nineVertAdj u j = true) ↔
      ((nineVertAdj i 0 && nineVertAdj 0 j) ||
       (nineVertAdj i 1 && nineVertAdj 1 j) ||
       (nineVertAdj i 2 && nineVertAdj 2 j) ||
       (nineVertAdj i 3 && nineVertAdj 3 j) ||
       (nineVertAdj i 4 && nineVertAdj 4 j) ||
       (nineVertAdj i 5 && nineVertAdj 5 j) ||
       (nineVertAdj i 6 && nineVertAdj 6 j) ||
       (nineVertAdj i 7 && nineVertAdj 7 j) ||
       (nineVertAdj i 8 && nineVertAdj 8 j)) = true := by
    intro j
    constructor
    · rintro ⟨⟨u, hu⟩, hu1, hu2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true]
      interval_cases u
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hu1, hu2⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hu1, hu2⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hu1, hu2⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hu1, hu2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hu1, hu2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hu1, hu2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hu1, hu2⟩))
      · exact Or.inl (Or.inr ⟨hu1, hu2⟩)
      · exact Or.inr ⟨hu1, hu2⟩
    · intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
      · exact ⟨6, h⟩
      · exact ⟨7, h⟩
      · exact ⟨8, h⟩
  have hset : secondOutN nineVertDigraph i =
      Finset.univ.filter fun j : Fin 9 => nineVertSecondAdj i j = true := by
    ext j
    simp only [mem_secondOutN, Finset.mem_filter, Finset.mem_univ, true_and, nineVertSecondAdj,
      Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', nineVertDigraph, Bool.not_eq_true]
    rw [hex j]
    tauto
  rw [nineVert_outMass i]
  unfold mass
  rw [hset, Finset.sum_filter]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, nineVertSecondAdj, nineVertAdj, nineVertX, nineVertXNum, nineVertSNum]

private lemma nineVert_nonAdjNbhd_mass (i : Fin 9) :
    mass nineVertX (nonAdjNbhd nineVertDigraph i) - mass nineVertX (outNbhd nineVertDigraph i) =
      ((![(291 : ℤ), 291, 221, 221, -49, 21, 33, -11, 77] i : ℤ) : ℝ) / 13811 := by
  have hset : nonAdjNbhd nineVertDigraph i =
      Finset.univ.filter fun j : Fin 9 =>
        decide (j ≠ i ∧ nineVertAdj i j = false ∧ nineVertAdj j i = false) = true := by
    ext j
    simp only [nonAdjNbhd, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      nineVertDigraph, Bool.not_eq_true]
  rw [nineVert_outMass i]
  unfold mass
  rw [hset, Finset.sum_filter]
  fin_cases i <;>
    simp [Fin.sum_univ_succ, nineVertAdj, nineVertX, nineVertXNum, nineVertSNum] <;> norm_num

/-- **Astra #120 Nine-Vertex `(T - A)` vs `(R - A)` Stationary Separation (`§3.3`):**
On `D = C_4[H, 1, 1, 1]` (`nineVertDigraph` on `Fin 9`, `H = C_4[2, 2, 1, 1]`):
1. `D` is `QFree(3)`, strongly connected, and self-converse (`nineVertRev`);
2. `x = nineVertX > 0` solves `(I + 3 A) *ᵥ x = 1` with `∑ x = 13866 / 13811`;
3. `π = nineVertPi > 0` (`∑ π = 1`) satisfies the exact stationary balance
   `π i = x i * ∑_{j → i} ν j` (`ν i = π i / s_i`);
4. Exact stationary operator separation:
   - `νᵀ (T - A) x = -145322279668422748621 / 4597251620870825586104000 < 0`
   - `νᵀ (R - A) x = 67008561202280398547379 / 4597251620870825586104000 > 0`
   with identical values (via `nineVertRev`) on the reversed digraph `D.op`! -/
theorem nineVert_secondNbhd_vs_nonNbhd_separation :
    GaloisResidual.QFree nineVertDigraph 3 ∧
    nineVertDigraph.IsStronglyConnected ∧
    (∀ i j : Fin 9, nineVertDigraph.adj (nineVertRev i) (nineVertRev j) ↔ nineVertDigraph.adj j i) ∧
    (∀ i : Fin 9, 0 < nineVertX i) ∧
    (chLoadMat nineVertDigraph 3 *ᵥ nineVertX = fun _ => 1) ∧
    (∑ i : Fin 9, nineVertX i = 13866 / 13811) ∧
    (∀ i : Fin 9, 0 < nineVertPi i) ∧
    (∑ i : Fin 9, nineVertPi i = 1) ∧
    (∀ i : Fin 9, nineVertPi i = nineVertX i * mass nineVertNu (inNbhd nineVertDigraph i)) ∧
    (∑ i : Fin 9, nineVertNu i *
        (mass nineVertX (secondOutN nineVertDigraph i) -
         mass nineVertX (outNbhd nineVertDigraph i)) =
      -145322279668422748621 / 4597251620870825586104000) ∧
    (∑ i : Fin 9, nineVertNu i *
        (mass nineVertX (secondOutN nineVertDigraph i) -
         mass nineVertX (outNbhd nineVertDigraph i)) < 0) ∧
    (∑ i : Fin 9, nineVertNu i *
        (mass nineVertX (nonAdjNbhd nineVertDigraph i) -
         mass nineVertX (outNbhd nineVertDigraph i)) =
      67008561202280398547379 / 4597251620870825586104000) ∧
    (0 < ∑ i : Fin 9, nineVertNu i *
        (mass nineVertX (nonAdjNbhd nineVertDigraph i) -
         mass nineVertX (outNbhd nineVertDigraph i))) := by
  have hrev : ∀ i j : Fin 9,
      nineVertDigraph.adj (nineVertRev i) (nineVertRev j) ↔ nineVertDigraph.adj j i := by
    have hb : ∀ i j : Fin 9, nineVertAdj (nineVertRevFun i) (nineVertRevFun j) = nineVertAdj j i := by
      decide
    intro i j
    change nineVertAdj (nineVertRevFun i) (nineVertRevFun j) = true ↔ nineVertAdj j i = true
    rw [hb i j]
  have hx_pos : ∀ i : Fin 9, 0 < nineVertX i := by
    intro i; fin_cases i <;> norm_num [nineVertX, nineVertXNum]
  have hload : chLoadMat nineVertDigraph 3 *ᵥ nineVertX = fun _ => 1 := by
    ext i
    rw [chLoadMat_mulVec, nineVert_outMass i]
    fin_cases i <;> norm_num [nineVertX, nineVertXNum, nineVertSNum]
  have hx_sum : ∑ i : Fin 9, nineVertX i = 13866 / 13811 := by
    simp [Fin.sum_univ_succ, nineVertX, nineVertXNum]; norm_num
  have hpi_pos : ∀ i : Fin 9, 0 < nineVertPi i := by
    intro i; fin_cases i <;> norm_num [nineVertPi, nineVertWNum, nineVertSNum, nineVertDen]
  have hpi_sum : ∑ i : Fin 9, nineVertPi i = 1 := by
    simp [Fin.sum_univ_succ, nineVertPi, nineVertWNum, nineVertSNum, nineVertDen]; norm_num
  have hnu_eq : ∀ i : Fin 9, nineVertNu i = 13811 * (nineVertWNum i : ℝ) / (nineVertDen : ℝ) := by
    intro i
    unfold nineVertNu nineVertPi
    rw [nineVert_outMass i]
    have hsne : (nineVertSNum i : ℝ) ≠ 0 := by
      fin_cases i <;> simp [nineVertSNum]
    have hdne : (nineVertDen : ℝ) ≠ 0 := by simp [nineVertDen]
    push_cast
    field_simp [hsne, hdne]
  have hbal : ∀ i : Fin 9, nineVertPi i = nineVertX i * mass nineVertNu (inNbhd nineVertDigraph i) := by
    intro i
    have hfilt : inNbhd nineVertDigraph i = Finset.univ.filter fun j : Fin 9 => nineVertAdj j i = true := by
      ext j; simp [mem_inNbhd, nineVertDigraph]
    unfold mass
    rw [hfilt, Finset.sum_filter]
    simp_rw [hnu_eq]
    fin_cases i <;>
      simp [Fin.sum_univ_succ, nineVertAdj, nineVertPi, nineVertX, nineVertXNum,
        nineVertWNum, nineVertSNum, nineVertDen] <;> norm_num
  have hT_eq : ∑ i : Fin 9, nineVertNu i *
      (mass nineVertX (secondOutN nineVertDigraph i) -
       mass nineVertX (outNbhd nineVertDigraph i)) =
      -145322279668422748621 / 4597251620870825586104000 := by
    simp_rw [hnu_eq, nineVert_secondOutN_mass]
    simp [Fin.sum_univ_succ, nineVertWNum, nineVertDen]
    norm_num
  have hR_eq : ∑ i : Fin 9, nineVertNu i *
      (mass nineVertX (nonAdjNbhd nineVertDigraph i) -
       mass nineVertX (outNbhd nineVertDigraph i)) =
      67008561202280398547379 / 4597251620870825586104000 := by
    simp_rw [hnu_eq, nineVert_nonAdjNbhd_mass]
    simp [Fin.sum_univ_succ, nineVertWNum, nineVertDen]
    norm_num
  exact ⟨nineVert_qFree3, nineVert_strong, hrev, hx_pos, hload, hx_sum, hpi_pos, hpi_sum, hbal,
    hT_eq, by rw [hT_eq]; norm_num, hR_eq, by rw [hR_eq]; norm_num⟩

/-! ### 7C. Infinite `9/17` Three-Layer Biregular Family (`r ≥ 1`) -/

/-- Vertex type of Astra #120's three-layer biregular family at parameter `r`:
`X = Fin (3 r + 1)`, `Y = Fin (3 r + 1) × Fin (2 r)`, `Z = Fin (3 r + 1) × Fin (2 r) × Fin r`. -/
abbrev ThreeLayerVert (r : ℕ) : Type :=
  Fin (3 * r + 1) ⊕ (Fin (3 * r + 1) × Fin (2 * r)) ⊕ (Fin (3 * r + 1) × Fin (2 * r) × Fin r)

/-- Exact adjacency of the three-layer `9/17` digraph family (`v = 3 r + 1, m = 2 r, h = r`):
- `X i → X i'` iff `1 ≤ cycDist (3 r + 1) i i' ≤ r`;
- `X i → Y (i', j)` iff `i' = i`;
- `Y (i, j) → X i'` iff `1 ≤ cycDist (3 r + 1) i i' ≤ 2 r`;
- `Y (i, j) → Z (i', j', k)` iff `i' = i ∧ j' = j`;
- `Z (i, j, k) → X i'` iff `i' ≠ i`. -/
def threeLayerDigraph (r : ℕ) : Digraph (ThreeLayerVert r) where
  adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl i' => CyclicIntervalRel (3 * r + 1) r i i'
    | Sum.inl i, Sum.inr (Sum.inl (i', _)) => i' = i
    | Sum.inr (Sum.inl (i, _)), Sum.inl i' => CyclicIntervalRel (3 * r + 1) (2 * r) i i'
    | Sum.inr (Sum.inl (i, j)), Sum.inr (Sum.inr (i', j', _)) => i' = i ∧ j' = j
    | Sum.inr (Sum.inr (i, _, _)), Sum.inl i' => i' ≠ i
    | _, _ => False
  loopless u := by
    rcases u with i | ⟨i, j⟩ | ⟨i, j, k⟩
    · intro h; have := h.1; rw [cycDist_self] at this; omega
    · exact id
    · exact id

/-- Lumped `(9, 6, 2) / 17` stationary probability on `ThreeLayerVert r`. -/
noncomputable def threeLayerPi (r : ℕ) : ThreeLayerVert r → ℝ
  | Sum.inl _ => 9 / (17 * ((3 * r + 1 : ℕ) : ℝ))
  | Sum.inr (Sum.inl _) => 3 / (17 * ((3 * r + 1 : ℕ) : ℝ) * (r : ℝ))
  | Sum.inr (Sum.inr _) => 1 / (17 * ((3 * r + 1 : ℕ) : ℝ) * ((r : ℝ) ^ 2))

private lemma cycDist_add_symm {m : ℕ} {a b : Fin m} (hab : a ≠ b) :
    cycDist m a b + cycDist m b a = m := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  simp only [cycDist]
  have h1 : (b.val + m - a.val) % m + (a.val + m - b.val) % m = m := by
    by_cases hlt : a.val < b.val
    · have hba : b.val + m - a.val = m + (b.val - a.val) := by omega
      have hab' : a.val + m - b.val < m := by omega
      rw [hba, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hab']
      omega
    · have hgt : b.val < a.val := by omega
      have hab' : a.val + m - b.val = m + (a.val - b.val) := by omega
      have hba : b.val + m - a.val < m := by omega
      rw [hab', Nat.add_mod_left, Nat.mod_eq_of_lt hba, Nat.mod_eq_of_lt (by omega)]
      omega
  exact h1

private lemma threeLayerDigraph_qFree3 {r : ℕ} : GaloisResidual.QFree (threeLayerDigraph r) 3 := by
  have hstep3 : ∀ a b c : Fin (3 * r + 1),
      CyclicIntervalRel (3 * r + 1) r a b →
      CyclicIntervalRel (3 * r + 1) r b c →
      ¬ CyclicIntervalRel (3 * r + 1) r c a := by
    intro a b c hab hbc hca
    have hsh : cycShift a (cycDist (3 * r + 1) a b + cycDist (3 * r + 1) b c + cycDist (3 * r + 1) c a) = a := by
      rw [← cycShift_add, ← cycShift_add, cycShift_cycDist, cycShift_cycDist, cycShift_cycDist]
    have hmod := (cycShift_eq_iff a a _).mp hsh
    rw [cycDist_self, Nat.mod_eq_of_lt (by have := hab.2; have := hbc.2; have := hca.2; omega)] at hmod
    have := hab.1; omega
  have hno_r_2r : ∀ a b : Fin (3 * r + 1),
      CyclicIntervalRel (3 * r + 1) r a b →
      ¬ CyclicIntervalRel (3 * r + 1) (2 * r) b a := by
    intro a b hab hba
    have hne : a ≠ b := by
      intro h; subst h; have := hab.1; rw [cycDist_self] at this; omega
    have hsum := cycDist_add_symm hne
    have := hab.2; have := hba.2; omega
  have hno2 : ∀ u v : ThreeLayerVert r,
      ¬ ((threeLayerDigraph r).adj u v ∧ (threeLayerDigraph r).adj v u) := by
    intro u v ⟨huv, hvu⟩
    rcases u with i | ⟨i, j⟩ | ⟨i, j, k⟩ <;> rcases v with i' | ⟨i', j'⟩ | ⟨i', j', k'⟩ <;>
      simp only [threeLayerDigraph] at huv hvu
    · have hne : i ≠ i' := by
        intro h; subst h; have := huv.1; rw [cycDist_self] at this; omega
      have hsum := cycDist_add_symm hne
      have := huv.2; have := hvu.2; omega
    · subst huv; have := hvu.1; rw [cycDist_self] at this; omega
    · subst hvu; have := huv.1; rw [cycDist_self] at this; omega
  have hno3 : ∀ u v w : ThreeLayerVert r,
      ¬ ((threeLayerDigraph r).adj u v ∧ (threeLayerDigraph r).adj v w ∧ (threeLayerDigraph r).adj w u) := by
    intro u v w ⟨huv, hvw, hwu⟩
    rcases u with i | ⟨i, j⟩ | ⟨i, j, k⟩ <;>
      rcases v with i' | ⟨i', j'⟩ | ⟨i', j', k'⟩ <;>
      rcases w with i'' | ⟨i'', j''⟩ | ⟨i'', j'', k''⟩ <;>
      simp only [threeLayerDigraph] at huv hvw hwu
    · exact hstep3 i i' i'' huv hvw hwu
    · subst hvw; exact hno_r_2r _ _ huv hwu
    · subst huv; exact hno_r_2r _ _ hwu hvw
    · subst huv; exact hwu hvw.1.symm
    · subst hwu; exact hno_r_2r _ _ hvw huv
    · subst hwu; exact hvw huv.1.symm
    · exact huv (hvw.symm.trans hwu.1.symm)
  intro m hm1 hm3 ⟨u, hcyc⟩
  interval_cases m
  · rcases hcyc with ⟨v, huv, rfl⟩; exact (threeLayerDigraph r).loopless _ huv
  · rcases hcyc with ⟨v, huv, ⟨w, hvw, rfl⟩⟩; exact hno2 _ _ ⟨huv, hvw⟩
  · rcases hcyc with ⟨v, huv, ⟨w, hvw, ⟨z, hwz, rfl⟩⟩⟩; exact hno3 _ _ _ ⟨huv, hvw, hwz⟩

private lemma threeLayerDigraph_strong {r : ℕ} (hr : 1 ≤ r) :
    (threeLayerDigraph r).IsStronglyConnected := by
  have hX_step : ∀ i : Fin (3 * r + 1),
      (threeLayerDigraph r).adj (Sum.inl i) (Sum.inl (cycShift i 1)) := fun i => by
    change CyclicIntervalRel (3 * r + 1) r i (cycShift i 1)
    rw [CyclicIntervalRel, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]
    exact ⟨le_rfl, hr⟩
  have hX_reach : ∀ a b : Fin (3 * r + 1),
      (threeLayerDigraph r).Reaches (Sum.inl a) (Sum.inl b) := by
    intro a b
    have hwalk : ∀ d : ℕ, (threeLayerDigraph r).Reaches (Sum.inl a) (Sum.inl (cycShift a d)) := by
      intro d
      induction d with
      | zero =>
        have h0 : cycShift a 0 = a := by
          ext; simp [cycShift, Nat.mod_eq_of_lt a.isLt]
        rw [h0]
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        have hEq : cycShift a (d + 1) = cycShift (cycShift a d) 1 := (cycShift_add a d 1).symm
        rw [hEq]
        exact ih.tail (hX_step (cycShift a d))
    simpa only [cycShift_cycDist] using hwalk (cycDist (3 * r + 1) a b)
  let x0 : ThreeLayerVert r := Sum.inl ⟨0, by omega⟩
  have hto_x0 : ∀ u : ThreeLayerVert r, (threeLayerDigraph r).Reaches u x0 := by
    intro u
    rcases u with i | ⟨i, j⟩ | ⟨i, j, k⟩
    · exact hX_reach i ⟨0, by omega⟩
    · have hadj : (threeLayerDigraph r).adj (Sum.inr (Sum.inl (i, j))) (Sum.inl (cycShift i 1)) := by
        change CyclicIntervalRel (3 * r + 1) (2 * r) i (cycShift i 1)
        rw [CyclicIntervalRel, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]
        exact ⟨le_rfl, by omega⟩
      exact Relation.ReflTransGen.head hadj (hX_reach (cycShift i 1) ⟨0, by omega⟩)
    · have hne : cycShift i 1 ≠ i := by
        intro h
        have := congrArg (cycDist (3 * r + 1) i) h
        rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega), cycDist_self] at this
        omega
      have hadj : (threeLayerDigraph r).adj (Sum.inr (Sum.inr (i, j, k))) (Sum.inl (cycShift i 1)) := hne
      exact Relation.ReflTransGen.head hadj (hX_reach (cycShift i 1) ⟨0, by omega⟩)
  have hfrom_x0 : ∀ v : ThreeLayerVert r, (threeLayerDigraph r).Reaches x0 v := by
    intro v
    rcases v with i | ⟨i, j⟩ | ⟨i, j, k⟩
    · exact hX_reach ⟨0, by omega⟩ i
    · exact (hX_reach ⟨0, by omega⟩ i).tail (show (threeLayerDigraph r).adj (Sum.inl i) (Sum.inr (Sum.inl (i, j))) from rfl)
    · exact ((hX_reach ⟨0, by omega⟩ i).tail
        (show (threeLayerDigraph r).adj (Sum.inl i) (Sum.inr (Sum.inl (i, j))) from rfl)).tail
        (show (threeLayerDigraph r).adj (Sum.inr (Sum.inl (i, j))) (Sum.inr (Sum.inr (i, j, k))) from ⟨rfl, rfl⟩)
  intro u v
  exact (hto_x0 u).trans (hfrom_x0 v)

private lemma card_cyclicInterval_inDeg_fin {m d : ℕ} (hdm : d < m) (i' : Fin m) :
    (Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i i').card = d := by
  have hm : 0 < m := by omega
  let e : Fin d → Fin m := fun s => ⟨(i'.val + m - (s.val + 1)) % m, Nat.mod_lt _ hm⟩
  have hshift : ∀ s : Fin d, cycShift (e s) (s.val + 1) = i' := fun s => by
    ext; simp only [cycShift, e]
    have h1 : (i'.val + m - (s.val + 1)) % m + (s.val + 1) ≡ i'.val + m [MOD m] := by
      have := Nat.ModEq.add_right (s.val + 1) (Nat.mod_modEq (i'.val + m - (s.val + 1)) m)
      have hsub : i'.val + m - (s.val + 1) + (s.val + 1) = i'.val + m := by omega
      rwa [hsub] at this
    have h2 : (i'.val + m) % m = i'.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i'.isLt]
    exact Eq.trans h1 h2
  have hdist : ∀ s : Fin d, cycDist m (e s) i' = s.val + 1 := fun s => by
    have h := (cycShift_eq_iff (e s) i' (s.val + 1)).mp (hshift s)
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact h.symm
  have hinj : Function.Injective e := fun s₁ s₂ heq => by
    have h := congrArg (fun x => cycDist m x i') heq
    rw [hdist s₁, hdist s₂] at h
    exact Fin.ext (by omega)
  have hset : (Finset.univ.filter fun i : Fin m => CyclicIntervalRel m d i i') = Finset.univ.image e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      let s : Fin d := ⟨cycDist m i i' - 1, by omega⟩
      refine ⟨s, ?_⟩
      have hsh1 : cycShift (e s) (cycDist m i i') = i' := by
        have hs1 : s.val + 1 = cycDist m i i' := by dsimp [s]; omega
        rw [← hs1]; exact hshift s
      have heq : cycShift (e s) (cycDist m i i') = cycShift i (cycDist m i i') :=
        hsh1.trans (cycShift_cycDist i i').symm
      ext
      have hval := congrArg Fin.val heq
      simp only [cycShift] at hval
      have hmod : (e s).val ≡ i.val [MOD m] := Nat.ModEq.add_right_cancel' (cycDist m i i') hval
      rw [Nat.ModEq, Nat.mod_eq_of_lt (e s).isLt, Nat.mod_eq_of_lt i.isLt] at hmod
      exact hmod
    · rintro ⟨s, rfl⟩
      rw [CyclicIntervalRel, hdist s]
      exact ⟨by omega, by omega⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma card_cyclicInterval_outDeg_fin {m d : ℕ} (hdm : d < m) (i : Fin m) :
    (Finset.univ.filter fun i' : Fin m => CyclicIntervalRel m d i i').card = d := by
  let e : Fin d → Fin m := fun s => cycShift i (s.val + 1)
  have hdist : ∀ s : Fin d, cycDist m i (e s) = s.val + 1 := fun s => by
    dsimp only [e]
    rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega)]
  have hinj : Function.Injective e := fun s₁ s₂ heq => by
    have h := congrArg (cycDist m i) heq
    rw [hdist s₁, hdist s₂] at h
    exact Fin.ext (by omega)
  have hset : (Finset.univ.filter fun i' : Fin m => CyclicIntervalRel m d i i') = Finset.univ.image e := by
    ext i'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨cycDist m i i' - 1, by omega⟩, ?_⟩
      dsimp only [e]
      have hadd : cycDist m i i' - 1 + 1 = cycDist m i i' := by omega
      rw [hadd]
      exact cycShift_cycDist i i'
    · rintro ⟨s, rfl⟩
      rw [CyclicIntervalRel, hdist s]
      exact ⟨by omega, by omega⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- **Astra #120 Infinite `9/17` Three-Layer Family (`§3.3`, ALL `r ≥ 1`):**
For EVERY integer `r ≥ 1`, `D = threeLayerDigraph r` on `n = (3 r + 1)(1 + 2 r + 2 r²)` vertices:
1. Is `QFree(3)`, strongly connected, `3 r`-out-regular, with exact in-degrees `L = r + 4 r² + 6 r³`
   on `X` and `1` on `Y, Z`;
2. Has uniform positive exact load `x ≡ 1 / (9 r + 1)` solving `(I + 3 A) *ᵥ x = 1` and lumped
   `(9, 6, 2) / 17` stationary law `π = threeLayerPi r`;
3. Achieves the exact stationary incoming/excess ratio
   `ρ(r) = (9 L + 8 - 51 r) / (17 (n - 1 - 9 r))`,
   which strictly exceeds `1 / 2` (while remaining `< 1`) for EVERY `r ≥ 11`! -/
theorem threeLayer_infinite_nine_seventeenths_family {r : ℕ} (hr : 1 ≤ r) :
    let D := threeLayerDigraph r
    let n : ℕ := (3 * r + 1) * (1 + 2 * r + 2 * r ^ 2)
    let L : ℕ := r + 4 * r ^ 2 + 6 * r ^ 3
    let x : ThreeLayerVert r → ℝ := fun _ => 1 / (9 * (r : ℝ) + 1)
    let π : ThreeLayerVert r → ℝ := threeLayerPi r
    let s : ThreeLayerVert r → ℝ := fun u => mass x (outNbhd D u)
    let t : ThreeLayerVert r → ℝ := fun u => mass x (inNbhd D u)
    let J_t : ℝ := ∑ u : ThreeLayerVert r, π u * ((t u - s u) / s u)
    let Λ : ℝ := ∑ u : ThreeLayerVert r, π u / s u
    let σ : ℝ := ∑ u : ThreeLayerVert r, x u
    Fintype.card (ThreeLayerVert r) = n ∧
    GaloisResidual.QFree D 3 ∧
    D.IsStronglyConnected ∧
    (∀ u : ThreeLayerVert r, (outNbhd D u).card = 3 * r) ∧
    (∀ i : Fin (3 * r + 1), (inNbhd D (Sum.inl i)).card = L) ∧
    (∀ ij : Fin (3 * r + 1) × Fin (2 * r), (inNbhd D (Sum.inr (Sum.inl ij))).card = 1) ∧
    (∀ ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r, (inNbhd D (Sum.inr (Sum.inr ijk))).card = 1) ∧
    (∀ u : ThreeLayerVert r, 0 < x u) ∧
    (chLoadMat D 3 *ᵥ x = fun _ => 1) ∧
    (∀ u : ThreeLayerVert r, 0 < π u) ∧
    (∑ u : ThreeLayerVert r, π u = 1) ∧
    (∀ u : ThreeLayerVert r, π u = x u * ∑ v ∈ inNbhd D u, π v / s v) ∧
    (J_t / ((σ - 1) * Λ) =
      (9 * (L : ℝ) + 8 - 51 * (r : ℝ)) / (17 * ((n : ℝ) - 1 - 9 * (r : ℝ)))) ∧
    (11 ≤ r → (1 / 2 : ℝ) < J_t / ((σ - 1) * Λ)) ∧
    (J_t / ((σ - 1) * Λ) < 1) := by
  dsimp only
  let D := threeLayerDigraph r
  let n : ℕ := (3 * r + 1) * (1 + 2 * r + 2 * r ^ 2)
  let L : ℕ := r + 4 * r ^ 2 + 6 * r ^ 3
  let x : ThreeLayerVert r → ℝ := fun _ => 1 / (9 * (r : ℝ) + 1)
  let π : ThreeLayerVert r → ℝ := threeLayerPi r
  let s : ThreeLayerVert r → ℝ := fun u => mass x (outNbhd D u)
  let t : ThreeLayerVert r → ℝ := fun u => mass x (inNbhd D u)
  have hcard : Fintype.card (ThreeLayerVert r) = n := by
    simp only [ThreeLayerVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, n]
    ring
  have hout_card : ∀ u : ThreeLayerVert r, (outNbhd D u).card = 3 * r := by
    have hcard_sum : ∀ (p : ThreeLayerVert r → Prop),
        (Finset.univ.filter p).card =
          (Finset.univ.filter fun i : Fin (3 * r + 1) => p (Sum.inl i)).card +
          (Finset.univ.filter fun ij : Fin (3 * r + 1) × Fin (2 * r) => p (Sum.inr (Sum.inl ij))).card +
          (Finset.univ.filter fun ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r => p (Sum.inr (Sum.inr ijk))).card := by
      intro p
      simp only [Finset.card_filter, Fintype.sum_sum_type, add_assoc]
    intro u
    have hout_filt : outNbhd D u = Finset.univ.filter fun v => D.adj u v := by
      ext v; simp [mem_outNbhd]
    rw [hout_filt, hcard_sum]
    rcases u with i | ⟨i, j⟩ | ⟨i, j, k⟩
    · have hf1 : (Finset.univ.filter fun i' : Fin (3 * r + 1) => D.adj (Sum.inl i) (Sum.inl i')) =
          Finset.univ.filter fun i' : Fin (3 * r + 1) => CyclicIntervalRel (3 * r + 1) r i i' := by
        ext i'; simp [D, threeLayerDigraph]
      have hf2 : (Finset.univ.filter fun ij : Fin (3 * r + 1) × Fin (2 * r) =>
            D.adj (Sum.inl i) (Sum.inr (Sum.inl ij))) =
          Finset.univ.image (fun j : Fin (2 * r) => (i, j)) := by
        ext ⟨i', j'⟩; simp [D, threeLayerDigraph, eq_comm]
      have hf3 : (Finset.univ.filter fun ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r =>
            D.adj (Sum.inl i) (Sum.inr (Sum.inr ijk))) = ∅ := by
        ext ijk; simp [D, threeLayerDigraph]
      rw [hf1, hf2, hf3, card_cyclicInterval_outDeg_fin (by omega) i,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin, Finset.card_empty]
      omega
    · have hf1 : (Finset.univ.filter fun i' : Fin (3 * r + 1) =>
            D.adj (Sum.inr (Sum.inl (i, j))) (Sum.inl i')) =
          Finset.univ.filter fun i' : Fin (3 * r + 1) => CyclicIntervalRel (3 * r + 1) (2 * r) i i' := by
        ext i'; simp [D, threeLayerDigraph]
      have hf2 : (Finset.univ.filter fun ij : Fin (3 * r + 1) × Fin (2 * r) =>
            D.adj (Sum.inr (Sum.inl (i, j))) (Sum.inr (Sum.inl ij))) = ∅ := by
        ext ij; simp [D, threeLayerDigraph]
      have hf3 : (Finset.univ.filter fun ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r =>
            D.adj (Sum.inr (Sum.inl (i, j))) (Sum.inr (Sum.inr ijk))) =
          Finset.univ.image (fun k : Fin r => (i, j, k)) := by
        ext ⟨i', j', k'⟩; simp [D, threeLayerDigraph, eq_comm]
      rw [hf1, hf2, hf3, card_cyclicInterval_outDeg_fin (by omega) i, Finset.card_empty,
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
        Finset.card_univ, Fintype.card_fin]
      omega
    · have hf1 : (Finset.univ.filter fun i' : Fin (3 * r + 1) =>
            D.adj (Sum.inr (Sum.inr (i, j, k))) (Sum.inl i')) = Finset.univ.erase i := by
        ext i'; simp [D, threeLayerDigraph]
      have hf2 : (Finset.univ.filter fun ij : Fin (3 * r + 1) × Fin (2 * r) =>
            D.adj (Sum.inr (Sum.inr (i, j, k))) (Sum.inr (Sum.inl ij))) = ∅ := by
        ext ij; simp [D, threeLayerDigraph]
      have hf3 : (Finset.univ.filter fun ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r =>
            D.adj (Sum.inr (Sum.inr (i, j, k))) (Sum.inr (Sum.inr ijk))) = ∅ := by
        ext ijk; simp [D, threeLayerDigraph]
      rw [hf1, hf2, hf3, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, Finset.card_empty, Finset.card_empty]
      omega
  -- Exact in-neighborhood counts by layer
  have hinX_parts : ∀ i : Fin (3 * r + 1),
      (Finset.univ.filter fun a : Fin (3 * r + 1) => D.adj (Sum.inl a) (Sum.inl i)).card = r ∧
      (Finset.univ.filter fun ab : Fin (3 * r + 1) × Fin (2 * r) =>
        D.adj (Sum.inr (Sum.inl ab)) (Sum.inl i)).card = 4 * r ^ 2 ∧
      (Finset.univ.filter fun abc : Fin (3 * r + 1) × Fin (2 * r) × Fin r =>
        D.adj (Sum.inr (Sum.inr abc)) (Sum.inl i)).card = 6 * r ^ 3 := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · have hf : (Finset.univ.filter fun a : Fin (3 * r + 1) => D.adj (Sum.inl a) (Sum.inl i)) =
          Finset.univ.filter fun a : Fin (3 * r + 1) => CyclicIntervalRel (3 * r + 1) r a i := by
        ext a; simp [D, threeLayerDigraph]
      rw [hf]
      exact card_cyclicInterval_inDeg_fin (by omega) i
    · have hprod : (Finset.univ.filter fun ab : Fin (3 * r + 1) × Fin (2 * r) =>
          D.adj (Sum.inr (Sum.inl ab)) (Sum.inl i)) =
          (Finset.univ.filter fun a : Fin (3 * r + 1) => CyclicIntervalRel (3 * r + 1) (2 * r) a i) ×ˢ
            (Finset.univ : Finset (Fin (2 * r))) := by
        ext ⟨a, b⟩; simp [D, threeLayerDigraph]
      rw [hprod, Finset.card_product, card_cyclicInterval_inDeg_fin (by omega) i,
        Finset.card_univ, Fintype.card_fin]
      ring
    · have hprod : (Finset.univ.filter fun abc : Fin (3 * r + 1) × Fin (2 * r) × Fin r =>
          D.adj (Sum.inr (Sum.inr abc)) (Sum.inl i)) =
          (Finset.univ.erase i) ×ˢ (Finset.univ : Finset (Fin (2 * r) × Fin r)) := by
        ext ⟨a, b, c⟩; simp [D, threeLayerDigraph, ne_comm]
      rw [hprod, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin]
      have hsub : 3 * r + 1 - 1 = 3 * r := by omega
      rw [hsub]; ring
  have hinX_card : ∀ i : Fin (3 * r + 1), (inNbhd D (Sum.inl i)).card = L := fun i => by
    have hin_filt : inNbhd D (Sum.inl i) = Finset.univ.filter fun v => D.adj v (Sum.inl i) := by
      ext v; simp [mem_inNbhd]
    rw [hin_filt, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [← Finset.card_filter]
    obtain ⟨h1, h2, h3⟩ := hinX_parts i
    rw [h1, h2, h3]; dsimp only [L]; ring
  have hinY_eq : ∀ ij : Fin (3 * r + 1) × Fin (2 * r), inNbhd D (Sum.inr (Sum.inl ij)) = {Sum.inl ij.1} := by
    intro ⟨i, j⟩
    ext v
    simp only [mem_inNbhd, Finset.mem_singleton]
    rcases v with i' | ⟨i', j'⟩ | ⟨i', j', k'⟩
    · simp [D, threeLayerDigraph, eq_comm]
    · simp [D, threeLayerDigraph]
    · simp [D, threeLayerDigraph]
  have hinZ_eq : ∀ ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r,
      inNbhd D (Sum.inr (Sum.inr ijk)) = {Sum.inr (Sum.inl (ijk.1, ijk.2.1))} := by
    intro ⟨i, j, k⟩
    ext v
    simp only [mem_inNbhd, Finset.mem_singleton]
    rcases v with i' | ⟨i', j'⟩ | ⟨i', j', k'⟩
    · simp [D, threeLayerDigraph]
    · simp [D, threeLayerDigraph, eq_comm]
    · simp [D, threeLayerDigraph]
  have hinY_card : ∀ ij, (inNbhd D (Sum.inr (Sum.inl ij))).card = 1 := fun ij => by
    rw [hinY_eq ij, Finset.card_singleton]
  have hinZ_card : ∀ ijk, (inNbhd D (Sum.inr (Sum.inr ijk))).card = 1 := fun ijk => by
    rw [hinZ_eq ijk, Finset.card_singleton]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hv_pos : (0 : ℝ) < ((3 * r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (3 * r)
  have h9r1_pos : (0 : ℝ) < 9 * (r : ℝ) + 1 := by linarith
  have hx_pos : ∀ u : ThreeLayerVert r, 0 < x u := fun _ => div_pos zero_lt_one h9r1_pos
  have hs_eq : ∀ u : ThreeLayerVert r, s u = (3 * (r : ℝ)) / (9 * (r : ℝ) + 1) := fun u => by
    dsimp only [s, mass, x]
    rw [Finset.sum_const, hout_card u, nsmul_eq_mul]
    push_cast; ring
  have hs_pos : (0 : ℝ) < (3 * (r : ℝ)) / (9 * (r : ℝ) + 1) := by positivity
  have hload : chLoadMat D 3 *ᵥ x = fun _ => 1 := by
    ext u
    rw [chLoadMat_mulVec]
    change x u + ((3 : ℕ) : ℝ) * s u = 1
    rw [hs_eq u]
    dsimp only [x]
    push_cast
    field_simp [h9r1_pos.ne']
    ring
  have hpi_pos : ∀ u : ThreeLayerVert r, 0 < π u := by
    intro u
    rcases u with i | ij | ijk <;> dsimp only [π, threeLayerPi] <;> positivity
  have hpi_sum : ∑ u : ThreeLayerVert r, π u = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ _i : Fin (3 * r + 1), π (Sum.inl _i) = 9 / 17 := by
      simp only [π, threeLayerPi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hv_pos.ne']
    have h2 : ∑ _ij : Fin (3 * r + 1) × Fin (2 * r), π (Sum.inr (Sum.inl _ij)) = 6 / 17 := by
      simp only [π, threeLayerPi, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hv_pos.ne', hr_pos.ne']; ring
    have h3 : ∑ _ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r, π (Sum.inr (Sum.inr _ijk)) = 2 / 17 := by
      simp only [π, threeLayerPi, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; field_simp [hv_pos.ne', hr_pos.ne']
    rw [h1, h2, h3]; norm_num
  have hbal : ∀ u : ThreeLayerVert r, π u = x u * ∑ v ∈ inNbhd D u, π v / s v := by
    intro u
    have hrew : x u * ∑ v ∈ inNbhd D u, π v / s v = (∑ v ∈ inNbhd D u, π v) / (3 * (r : ℝ)) := by
      have hdiv : ∀ v ∈ inNbhd D u, π v / s v = π v * ((9 * (r : ℝ) + 1) / (3 * (r : ℝ))) := fun v _ => by
        rw [hs_eq v, div_div_eq_mul_div]; ring
      rw [Finset.sum_congr rfl hdiv, ← Finset.sum_mul]
      dsimp only [x]
      field_simp [h9r1_pos.ne', hr_pos.ne']
    rw [hrew]
    rcases u with i | ij | ijk
    · have hin_filt : inNbhd D (Sum.inl i) = Finset.univ.filter fun v => D.adj v (Sum.inl i) := by
        ext v; simp [mem_inNbhd]
      rw [hin_filt, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [← Finset.sum_filter]
      obtain ⟨h1, h2, h3⟩ := hinX_parts i
      have hs1 : ∑ a ∈ Finset.univ.filter (fun a : Fin (3 * r + 1) => D.adj (Sum.inl a) (Sum.inl i)),
          π (Sum.inl a) = (r : ℝ) * (9 / (17 * ((3 * r + 1 : ℕ) : ℝ))) := by
        simp only [π, threeLayerPi, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast h1
      have hs2 : ∑ ab ∈ Finset.univ.filter (fun ab : Fin (3 * r + 1) × Fin (2 * r) =>
            D.adj (Sum.inr (Sum.inl ab)) (Sum.inl i)),
          π (Sum.inr (Sum.inl ab)) = ((4 * r ^ 2 : ℕ) : ℝ) * (3 / (17 * ((3 * r + 1 : ℕ) : ℝ) * (r : ℝ))) := by
        simp only [π, threeLayerPi, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast h2
      have hs3 : ∑ abc ∈ Finset.univ.filter (fun abc : Fin (3 * r + 1) × Fin (2 * r) × Fin r =>
            D.adj (Sum.inr (Sum.inr abc)) (Sum.inl i)),
          π (Sum.inr (Sum.inr abc)) = ((6 * r ^ 3 : ℕ) : ℝ) * (1 / (17 * ((3 * r + 1 : ℕ) : ℝ) * ((r : ℝ) ^ 2))) := by
        simp only [π, threeLayerPi, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast h3
      rw [hs1, hs2, hs3]
      dsimp only [π, threeLayerPi]
      push_cast
      field_simp [hv_pos.ne', hr_pos.ne']
      ring
    · rw [hinY_eq ij, Finset.sum_singleton]
      dsimp only [π, threeLayerPi]
      field_simp [hv_pos.ne', hr_pos.ne']
      ring
    · rw [hinZ_eq ijk, Finset.sum_singleton]
      dsimp only [π, threeLayerPi]
      field_simp [hv_pos.ne', hr_pos.ne']
  -- Exact ratio calculation
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 - 9 * (r : ℝ) := by
    have hn_eq : (n : ℝ) = (3 * (r : ℝ) + 1) * (1 + 2 * (r : ℝ) + 2 * (r : ℝ) ^ 2) := by
      dsimp only [n]; push_cast; ring
    rw [hn_eq]
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hratio_eq :
      (∑ u : ThreeLayerVert r, π u * ((t u - s u) / s u)) /
        (((∑ u : ThreeLayerVert r, x u) - 1) * ∑ u : ThreeLayerVert r, π u / s u) =
      (9 * (L : ℝ) + 8 - 51 * (r : ℝ)) / (17 * ((n : ℝ) - 1 - 9 * (r : ℝ))) := by
    have hΛ : ∑ u : ThreeLayerVert r, π u / s u = (9 * (r : ℝ) + 1) / (3 * (r : ℝ)) := by
      have hpt : ∀ u : ThreeLayerVert r, π u / s u = π u * ((9 * (r : ℝ) + 1) / (3 * (r : ℝ))) := fun u => by
        rw [hs_eq u, div_div_eq_mul_div]; ring
      rw [Finset.sum_congr rfl fun u _ => hpt u, ← Finset.sum_mul, hpi_sum, one_mul]
    have hσ : (∑ u : ThreeLayerVert r, x u) - 1 = ((n : ℝ) - 1 - 9 * (r : ℝ)) / (9 * (r : ℝ) + 1) := by
      have hsum : ∑ u : ThreeLayerVert r, x u = (n : ℝ) / (9 * (r : ℝ) + 1) := by
        simp only [x, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; ring
      rw [hsum]
      field_simp [h9r1_pos.ne']
      ring
    have hJt : ∑ u : ThreeLayerVert r, π u * ((t u - s u) / s u) =
        (9 * (L : ℝ) + 8 - 51 * (r : ℝ)) / (17 * (3 * (r : ℝ))) := by
      have hpt : ∀ u : ThreeLayerVert r, π u * ((t u - s u) / s u) =
          π u * (((inNbhd D u).card : ℝ) / (3 * (r : ℝ))) - π u := fun u => by
        have ht : t u = ((inNbhd D u).card : ℝ) / (9 * (r : ℝ) + 1) := by
          dsimp only [t, mass, x]
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        rw [ht, hs_eq u]
        field_simp [h9r1_pos.ne', hr_pos.ne']
      simp_rw [hpt, Finset.sum_sub_distrib, hpi_sum]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hX : ∑ i : Fin (3 * r + 1), π (Sum.inl i) * (((inNbhd D (Sum.inl i)).card : ℝ) / (3 * (r : ℝ))) =
          (9 * (L : ℝ)) / (17 * (3 * (r : ℝ))) := by
        simp_rw [hinX_card]
        simp only [π, threeLayerPi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hv_pos.ne', hr_pos.ne']
      have hY : ∑ ij : Fin (3 * r + 1) × Fin (2 * r),
          π (Sum.inr (Sum.inl ij)) * (((inNbhd D (Sum.inr (Sum.inl ij))).card : ℝ) / (3 * (r : ℝ))) =
          6 / (17 * (3 * (r : ℝ))) := by
        simp_rw [hinY_card]
        simp only [π, threeLayerPi, Nat.cast_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hv_pos.ne', hr_pos.ne']; ring
      have hZ : ∑ ijk : Fin (3 * r + 1) × Fin (2 * r) × Fin r,
          π (Sum.inr (Sum.inr ijk)) * (((inNbhd D (Sum.inr (Sum.inr ijk))).card : ℝ) / (3 * (r : ℝ))) =
          2 / (17 * (3 * (r : ℝ))) := by
        simp_rw [hinZ_card]
        simp only [π, threeLayerPi, Nat.cast_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hv_pos.ne', hr_pos.ne']
      rw [hX, hY, hZ]
      field_simp [hr_pos.ne']
      ring
    rw [hJt, hσ, hΛ]
    field_simp [h9r1_pos.ne', hr_pos.ne', hden_pos.ne']
  have hgt_half : 11 ≤ r → (1 / 2 : ℝ) <
      (9 * (L : ℝ) + 8 - 51 * (r : ℝ)) / (17 * ((n : ℝ) - 1 - 9 * (r : ℝ))) := by
    intro hr11
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
    have hL_eq : (L : ℝ) = (r : ℝ) + 4 * (r : ℝ) ^ 2 + 6 * (r : ℝ) ^ 3 := by
      dsimp only [L]; push_cast; ring
    have hn_eq : (n : ℝ) = (3 * (r : ℝ) + 1) * (1 + 2 * (r : ℝ) + 2 * (r : ℝ) ^ 2) := by
      dsimp only [n]; push_cast; ring
    rw [hL_eq, hn_eq]
    set k : ℝ := (r : ℝ) - 11
    have hk : 0 ≤ k := by
      have : (11 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr11
      linarith
    have hr_k : (r : ℝ) = k + 11 := by linarith
    rw [hr_k]
    nlinarith [sq_nonneg k, mul_nonneg hk (sq_nonneg k)]
  have hlt_one : (9 * (L : ℝ) + 8 - 51 * (r : ℝ)) / (17 * ((n : ℝ) - 1 - 9 * (r : ℝ))) < 1 := by
    rw [div_lt_one (by positivity)]
    have hL_eq : (L : ℝ) = (r : ℝ) + 4 * (r : ℝ) ^ 2 + 6 * (r : ℝ) ^ 3 := by
      dsimp only [L]; push_cast; ring
    have hn_eq : (n : ℝ) = (3 * (r : ℝ) + 1) * (1 + 2 * (r : ℝ) + 2 * (r : ℝ) ^ 2) := by
      dsimp only [n]; push_cast; ring
    rw [hL_eq, hn_eq]
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    set k : ℝ := (r : ℝ) - 1
    have hk : 0 ≤ k := by linarith
    have hr_k : (r : ℝ) = k + 1 := by linarith
    rw [hr_k]
    nlinarith [sq_nonneg k, mul_nonneg hk (sq_nonneg k)]
  exact ⟨hcard, threeLayerDigraph_qFree3, threeLayerDigraph_strong hr, hout_card, hinX_card,
    hinY_card, hinZ_card, hx_pos, hload, hpi_pos, hpi_sum, hbal, hratio_eq,
    fun hr11 => hratio_eq ▸ hgt_half hr11, hratio_eq ▸ hlt_one⟩

/-- **Asymptotic `9 / 17` Limit of the Three-Layer Stationary Ratio:** -/
theorem threeLayer_ratio_tendsto_nine_seventeenths :
    Filter.Tendsto
      (fun r : ℕ =>
        (9 * ((r + 4 * r ^ 2 + 6 * r ^ 3 : ℕ) : ℝ) + 8 - 51 * (r : ℝ)) /
          (17 * ((((3 * r + 1) * (1 + 2 * r + 2 * r ^ 2) : ℕ) : ℝ) - 1 - 9 * (r : ℝ))))
      Filter.atTop (nhds (9 / 17 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max 2 N, fun r hr => ?_⟩
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (le_max_left 2 N) hr
  have hrN : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_trans (le_max_right 2 N) hr
  have hden_pos : (0 : ℝ) < 6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ) := by nlinarith
  have hdiff :
      (9 * ((r + 4 * r ^ 2 + 6 * r ^ 3 : ℕ) : ℝ) + 8 - 51 * (r : ℝ)) /
        (17 * ((((3 * r + 1) * (1 + 2 * r + 2 * r ^ 2) : ℕ) : ℝ) - 1 - 9 * (r : ℝ))) -
        (9 / 17 : ℝ) =
      (-36 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 8) /
        (17 * (6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ))) := by
    push_cast
    have hsimp : (3 * (r : ℝ) + 1) * (1 + 2 * (r : ℝ) + 2 * (r : ℝ) ^ 2) - 1 - 9 * (r : ℝ) =
        6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ) := by ring
    rw [hsimp]
    have hd17_pos : (0 : ℝ) < 17 * (6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ)) :=
      mul_pos (by norm_num) hden_pos
    rw [div_sub_div _ _ hd17_pos.ne' (by norm_num : (17 : ℝ) ≠ 0),
      div_eq_div_iff (mul_ne_zero hd17_pos.ne' (by norm_num : (17 : ℝ) ≠ 0)) hd17_pos.ne']
    ring
  have hd17_pos : (0 : ℝ) < 17 * (6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ)) :=
    mul_pos (by norm_num) hden_pos
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hd17_pos]
  have hnum_le : |-36 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 8| ≤ 40 * (r : ℝ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hden_ge : 40 * (r : ℝ) ^ 3 ≤ 17 * (6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ)) := by
    nlinarith
  have hle_inv : |-36 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 8| /
      (17 * (6 * (r : ℝ) ^ 3 + 8 * (r : ℝ) ^ 2 - 4 * (r : ℝ))) ≤ 1 / (r : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  have hinv_lt : 1 / (r : ℝ) < ε := by
    rw [div_lt_iff₀ (by linarith)]
    have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact lt_of_le_of_lt hle_inv hinv_lt

end Block7StationaryObstructions

end DATG.Targets.CH.SignedInverseAndStability

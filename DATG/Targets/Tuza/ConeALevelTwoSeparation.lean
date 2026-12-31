/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.LasserreConditioning
import DATG.Targets.Tuza.FractionalEightFifths
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.ConeALevelTwoSeparation — Certified Strict 3-Way Hierarchy Separation on `Cone(A)`

Formalizes the strict 3-way Lasserre / Schrijver / Lovász hierarchy separation on the extremal
10-vertex, 14-triangle `K₄`-free private-edge Tuza host `Cone(A)` (`graphA` base):

```text
  4 = α(L(A)) ≤ las_+(L(A), 2) ≤ las(L(A), 2) ≤ 87/20 < 83/19 ≤ ϑ'(L(A)) ≤ 559/125 < 9/2 = ϑ(L(A))
```

## Architecture
1. **Unconditional Triangle-Free Line-Graph Level-2 Bounds (`triangleFree_lineGraph_lasserre_level2_bounds`):**
   Instantiates `DATG.Core.LasserreConditioning.lasserre_triangleFree_lineGraph_level2_bounds`
   with `FractionalEightFifths.triangleFree_lineGraph_lovaszTheta_le_nine_eighths` and
   `triangleFree_lineGraph_schrijverTheta_le_sqrt5_div2`, yielding
   `las(L(H), 2) ≤ (9/8) * m(H) - 1/8` and `las_+(L(H), 2) ≤ (√5/2) * m(H) - (√5/2 - 1)`
   for every finite triangle-free graph `H` with `1 ≤ m(H)`.
2. **Universal Order-9 Triangle-Free Level-2 Upper Bound (`triangleFree_card9_lasserre_level2_le_87_20`,
   `coneA_lasserre_level2_le_87_20`):**
   Combines `FractionalEightFifths.triangleFree_card7_classify` + `lovaszTheta_lineGraph_S7_le`
   (`ϑ(L(Q)) ≤ 3350/1000 = 67/20` for every 7-vertex triangle-free graph `Q`) with
   `DATG.Core.LasserreConditioning`'s Level-2 Neighborhood Conditioning Theorem to certify
   `las(L(H), 2) ≤ 1 + 67/20 = 87/20` for every 9-vertex triangle-free graph `H`, and in
   particular for `coneAGraph` (`graphA`) and `graphB`.
3. **Exact 7-Vector Integer Gram Certificate for `ϑ'(L(A)) ≥ 83/19` (`coneA_schrijverTheta_ge_83_19`):**
   Applies the rank-1 nonnegative repair `P' = P + 2(e₀ + e₁₂)(e₀ + e₁₂)ᵀ` (`120 * P' = ∑_{k<7} w'_k v_k v_kᵀ`,
   entrywise `≥ 0`, vanishing on all edges of `L(A)`, `tr(P') = 76`, `sum(P') = 332`) to prove
   `83/19 ≤ schrijverTheta (lineGraph coneAGraph)` via pure kernel arithmetic.
4. **Flagship Strict 3-Way Separation (`coneA_strict_three_way_hierarchy_separation` &
   `coneA_host_strict_three_way_hierarchy_separation`):**
   Assembles the complete chain both on `lineGraph coneAGraph` and directly on the triangle
   conflict graph of the 10-vertex `K₄`-free host `coneGraph coneAGraph`.
-/

namespace DATG.Targets.Tuza.ConeALevelTwoSeparation

open Matrix Finset
open scoped BigOperators Classical
open DATG.Core.LovaszTheta
open DATG.Core.BlossomMatching
open DATG.Core.LasserreHierarchy
open DATG.Targets.Tuza.FractionalEightFifths
open DATG.Targets.Tuza.UndirectedFrontier
open DATG.Targets.Tuza.UndirectedCapThreeAndRounding

/-- Alias for the 9-vertex triangle-free base graph `graphA` of the 10-vertex `K₄`-free host
`Cone(A)` (whose triangle conflict graph is isomorphic to `lineGraph coneAGraph`). -/
abbrev coneAGraph : SimpleGraph (Fin 9) := graphA

/-! ## Section 1: Unconditional Triangle-Free Line-Graph Level-2 Bounds -/

/-- **Unconditional Triangle-Free Line-Graph Level-2 Bounds:**
For EVERY finite triangle-free graph `H` with `1 ≤ matchingNumber H`:
- `las(L(H), 2) ≤ (9 / 8) * m(H) - 1 / 8`, and
- `las_+(L(H), 2) ≤ (√5 / 2) * m(H) - (√5 / 2 - 1)`. -/
theorem triangleFree_lineGraph_lasserre_level2_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (htf : H.CliqueFree 3) (hm : 1 ≤ matchingNumber H) :
    lasserreIndepOpt (lineGraph H) 2 ≤ (9 / 8 : ℝ) * (matchingNumber H : ℝ) - 1 / 8 ∧
    lasserreNNIndepOpt (lineGraph H) 2 ≤
      (Real.sqrt 5 / 2) * (matchingNumber H : ℝ) - (Real.sqrt 5 / 2 - 1) :=
  DATG.Core.LasserreConditioning.lasserre_triangleFree_lineGraph_level2_bounds H htf hm
    (fun _ _ _ hS => triangleFree_lineGraph_lovaszTheta_le_nine_eighths hS)
    (fun _ _ _ hS => triangleFree_lineGraph_schrijverTheta_le_sqrt5_div2 hS)

/-! ## Section 2: Order-7 Rational Bound `67/20` & Order-9 Level-2 Bound `87/20` -/

/-- **Sharp Rational Order-7 Triangle-Free Line-Graph Bound:**
Every triangle-free graph `Q` on `Fin 7` satisfies `ϑ(L(Q)) ≤ 67 / 20` (`= 3350 / 1000`). -/
theorem triangleFree_card7_lovaszTheta_le_67_20 (Q : SimpleGraph (Fin 7)) (htf : Q.CliqueFree 3) :
    lovaszTheta (lineGraph Q) ≤ 67 / 20 := by
  rcases triangleFree_card7_classify Q htf with hbip | hvc3 | ⟨φ, hφ⟩
  · rw [lovaszTheta_bipartite_lineGraph_eq_matchingNumber Q hbip]
    obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching Q
    have h2m := hM.two_mul_card_le
    simp only [Fintype.card_fin] at h2m
    have hm3 : (matchingNumber Q : ℝ) ≤ 3 := by exact_mod_cast (show matchingNumber Q ≤ 3 by omega)
    linarith
  · have hle := lovaszTheta_lineGraph_le_vertexCoverNum Q
    have hvcR : (vertexCoverNum Q : ℝ) ≤ 3 := by exact_mod_cast hvc3
    linarith
  · let Q' : SimpleGraph (Fin 7) :=
      { Adj := fun i j => Q.Adj (φ.symm i) (φ.symm j)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => Q.loopless.irrefl _ h⟩ }
    have hiso : Q ≃g Q' := { toEquiv := φ, map_rel_iff' := fun {a b} => by simp [Q'] }
    have hle : Q' ≤ graphS7 := fun i j h => by simpa using hφ (φ.symm i) (φ.symm j) h
    calc lovaszTheta (lineGraph Q)
        = lovaszTheta (lineGraph Q') := lovaszTheta_congr (lineGraphCongr hiso)
      _ ≤ lovaszTheta (lineGraph graphS7) := lovaszTheta_lineGraph_mono hle
      _ ≤ 3350 / 1000 := lovaszTheta_lineGraph_S7_le
      _ = 67 / 20 := by norm_num

/-- **Universal Order-9 Triangle-Free Line-Graph Level-2 Bound:**
For EVERY triangle-free graph `H` on `9` vertices, `las(L(H), 2) ≤ 87 / 20`. -/
theorem triangleFree_card9_lasserre_level2_le_87_20 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} (hcard : Fintype.card V = 9) (htf : H.CliqueFree 3) :
    lasserreIndepOpt (lineGraph H) 2 ≤ 87 / 20 := by
  have hcond : lasserreIndepOpt (lineGraph H) 2 ≤ 1 + (67 / 20 : ℝ) := by
    refine DATG.Core.LasserreConditioning.lasserreIndepOpt_two_le_one_add_of_forall_lovaszTheta_nonNbr
      (lineGraph H) (B := 67 / 20) (by norm_num) fun e => ?_
    rcases e with ⟨e₀, he⟩
    induction e₀ using Sym2.ind with | h u v =>
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have huv : u ≠ v := H.ne_of_adj hadj
    let S : Set V := {x : V | x ≠ u ∧ x ≠ v}
    change lovaszTheta ((DATG.Core.LasserreConditioning.lineGraph H).induce
      (DATG.Core.LasserreConditioning.nonClosedNbr
        (DATG.Core.LasserreConditioning.lineGraph H) ⟨s(u, v), he⟩)) ≤ 67 / 20
    rw [lovaszTheta_congr (DATG.Core.LasserreConditioning.lineGraph_nonClosedNbr_iso H u v he)]
    have hcardS : Fintype.card S = 7 := by
      have hc2 := DATG.Core.LasserreConditioning.card_delete_two_verts huv
      change Fintype.card S + 2 = Fintype.card V at hc2
      omega
    let e7 : S ≃ Fin 7 := Fintype.equivFinOfCardEq hcardS
    let Q7 : SimpleGraph (Fin 7) :=
      { Adj := fun i j => H.Adj (e7.symm i).1 (e7.symm j).1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun _ h => H.loopless.irrefl _ h⟩ }
    have hiso : H.induce S ≃g Q7 := { toEquiv := e7, map_rel_iff' := fun {a b} => by simp [Q7] }
    have hQ7_tf : Q7.CliqueFree 3 := fun s ⟨hcl, hsc⟩ =>
      htf (s.image fun i => (e7.symm i).1)
        ⟨fun x hx y hy hxy => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
          exact hcl hi hj fun h => hxy (congrArg (fun k => (e7.symm k).1) h),
         by rw [Finset.card_image_of_injective _ (fun a b h => e7.symm.injective (Subtype.ext h)), hsc]⟩
    change lovaszTheta (lineGraph (H.induce S)) ≤ 67 / 20
    rw [lovaszTheta_congr (lineGraphCongr hiso)]
    exact triangleFree_card7_lovaszTheta_le_67_20 Q7 hQ7_tf
  linarith

/-- **Level-2 Lasserre Upper Bound on `L(A)`:** `las(L(coneAGraph), 2) ≤ 87 / 20`. -/
theorem coneA_lasserre_level2_le_87_20 :
    lasserreIndepOpt (lineGraph coneAGraph) 2 ≤ 87 / 20 :=
  triangleFree_card9_lasserre_level2_le_87_20 (Fintype.card_fin 9) graphA_cliqueFree_three

/-- **Level-2 Lasserre Upper Bound on `L(B)`:** `las(L(graphB), 2) ≤ 87 / 20`. -/
theorem graphB_lasserre_level2_le_87_20 :
    lasserreIndepOpt (lineGraph graphB) 2 ≤ 87 / 20 :=
  triangleFree_card9_lasserre_level2_le_87_20 (Fintype.card_fin 9) graphB_cliqueFree_three

/-! ## Section 3: Exact 7-Vector Integer Gram Lower Bound `83/19 ≤ ϑ'(L(A))` -/

section ExactGramCertificate

/-- Fast kernel-friendly finite sum over `Fin m → ℤ`. -/
private def sumFinInt : (m : ℕ) → (Fin m → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

private lemma sumFinInt_eq_sum : ∀ (m : ℕ) (f : Fin m → ℤ), sumFinInt m f = ∑ i : Fin m, f i
  | 0, _ => by simp [sumFinInt]
  | n + 1, f => by rw [sumFinInt, Fin.sum_univ_castSucc, sumFinInt_eq_sum n]

/-- Fast kernel-friendly universal quantifier over `Fin m → Bool`. -/
private def allFin : (m : ℕ) → (Fin m → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p i.castSucc) && p (Fin.last n)

private lemma allFin_eq_true : ∀ {m : ℕ} {p : Fin m → Bool},
    allFin m p = true → ∀ i : Fin m, p i = true
  | 0, _, _, i => Fin.elim0 i
  | n + 1, p, h, i => by
    simp only [allFin, Bool.and_eq_true] at h
    refine Fin.lastCases h.2 (fun j => allFin_eq_true h.1 j) i

/-- Concrete edge-incidence graph on `Fin m` given an edge enumeration `E : Fin m → Fin n × Fin n`. -/
private def edgeAdjGraph {n m : ℕ} (E : Fin m → Fin n × Fin n) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧
    ((E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨ (E i).2 = (E j).2)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rcases h with h | h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance {n m : ℕ} (E : Fin m → Fin n × Fin n) : DecidableRel (edgeAdjGraph E).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Generic isomorphism `edgeAdjGraph E ≃g lineGraph H` from a verified edge enumeration `E`. -/
private noncomputable def lineGraph_iso_edgeAdjGraph {n m : ℕ} (H : SimpleGraph (Fin n))
    (E : Fin m → Fin n × Fin n)
    (hvalid : ∀ k : Fin m, (E k).1 < (E k).2 ∧ H.Adj (E k).1 (E k).2)
    (hinj : ∀ k₁ k₂ : Fin m, E k₁ = E k₂ → k₁ = k₂)
    (hsurj : ∀ u v : Fin n, u < v → H.Adj u v → ∃ k : Fin m, E k = (u, v)) :
    edgeAdjGraph E ≃g lineGraph H :=
  let toEdge : Fin m → {e : Sym2 (Fin n) // e ∈ H.edgeFinset} := fun k =>
    ⟨s((E k).1, (E k).2), SimpleGraph.mem_edgeFinset.mpr (hvalid k).2⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun k₁ k₂ heq => ?_, fun ⟨e₀, he⟩ => ?_⟩
    · have hs := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinj k₁ k₂ (Prod.ext h1 h2)
      · exfalso; have := (hvalid k₁).1; have := (hvalid k₂).1; omega
    · induction e₀ using Sym2.ind with | h u v =>
      have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      have huv : u ≠ v := H.ne_of_adj hadj
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · obtain ⟨k, hk⟩ := hsurj u v hlt hadj
        exact ⟨k, Subtype.ext (by simp [toEdge, hk])⟩
      · obtain ⟨k, hk⟩ := hsurj v u hgt hadj.symm
        exact ⟨k, Subtype.ext (by simp [toEdge, hk, Sym2.eq_swap])⟩
  { toEquiv := Equiv.ofBijective toEdge hbij
    map_rel_iff' := fun {k₁ k₂} => by
      change (lineGraph H).Adj (toEdge k₁) (toEdge k₂) ↔ (edgeAdjGraph E).Adj k₁ k₂
      simp only [lineGraph, edgeAdjGraph, toEdge, ne_eq, Subtype.mk.injEq]
      constructor
      · rintro ⟨hne, v, hv1, hv2⟩
        refine ⟨fun h => hne (by rw [h]), ?_⟩
        rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h <;> simp [h]
      · rintro ⟨hne, hv⟩
        refine ⟨fun h => hne (hbij.1 (Subtype.ext h)), ?_⟩
        rcases hv with h | h | h | h
        · exact ⟨(E k₁).1, by simp, by simp [h]⟩
        · exact ⟨(E k₁).1, by simp, by simp [h]⟩
        · exact ⟨(E k₁).2, by simp, by simp [h]⟩
        · exact ⟨(E k₁).2, by simp, by simp [h]⟩ }

/-- The 14 edges of `coneAGraph` in lexicographic order. -/
private def edgesA : Fin 14 → Fin 9 × Fin 9 :=
  ![(0, 1), (0, 4), (0, 6), (1, 2), (1, 7), (2, 3), (2, 5), (3, 4), (3, 6), (3, 7), (4, 8), (5, 6), (5, 8), (7, 8)]

private noncomputable def isoLineA : edgeAdjGraph edgesA ≃g lineGraph coneAGraph :=
  lineGraph_iso_edgeAdjGraph coneAGraph edgesA (by decide) (by decide) (by decide)

/-- Exact entrywise-nonnegative rank-7 integer Gram matrix `P' = P + 2(e₀ + e₁₂)(e₀ + e₁₂)ᵀ`
on `L(A)` (`tr(P') = 76`, `sum(P') = 332`, `sum/tr = 83/19`). -/
private def primalAPrimeArr : Array (Array ℤ) := #[
  #[6, 0, 0, 0, 0, 1, 3, 1, 1, 1, 3, 3, 0, 3],
  #[0, 6, 0, 4, 2, 2, 0, 0, 3, 1, 0, 3, 3, 3],
  #[0, 0, 6, 2, 4, 1, 3, 3, 0, 2, 3, 0, 3, 0],
  #[0, 4, 2, 6, 0, 0, 0, 2, 1, 3, 0, 3, 3, 3],
  #[0, 2, 4, 0, 6, 3, 3, 1, 2, 0, 3, 0, 3, 0],
  #[1, 2, 1, 0, 3, 4, 0, 0, 0, 0, 2, 3, 1, 1],
  #[3, 0, 3, 0, 3, 0, 6, 2, 3, 1, 4, 0, 0, 2],
  #[1, 0, 3, 2, 1, 0, 2, 4, 0, 0, 0, 1, 1, 3],
  #[1, 3, 0, 1, 2, 0, 3, 0, 4, 0, 1, 0, 1, 2],
  #[1, 1, 2, 3, 0, 0, 1, 0, 0, 4, 3, 2, 1, 0],
  #[3, 0, 3, 0, 3, 2, 4, 0, 1, 3, 6, 2, 0, 0],
  #[3, 3, 0, 3, 0, 3, 0, 1, 0, 2, 2, 6, 0, 4],
  #[0, 3, 3, 3, 3, 1, 0, 1, 1, 1, 0, 0, 6, 0],
  #[3, 3, 0, 3, 0, 1, 2, 3, 2, 0, 0, 4, 0, 6]]

private def primalAPrimeW : Fin 7 → ℕ := ![30, 20, 20, 5, 1, 224, 240]

private def primalAPrimeVArr : Array (Array ℤ) := #[
  #[4, 0, 0, 0, 0, 1, 3, 1, 1, 1, 3, 3, -2, 3],
  #[0, 6, 0, 4, 2, 2, 0, 0, 3, 1, 0, 3, 3, 3],
  #[0, 0, 6, 2, 4, 1, 3, 3, 0, 2, 3, 0, 3, 0],
  #[0, 0, 0, 8, -8, -5, -3, 3, -3, 5, -3, 3, 0, 3],
  #[0, 0, 0, 0, 0, 15, -15, -1, -15, 1, 1, 15, 0, -1],
  #[0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 1],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]]

/-- **Certified Nonnegative Primal Lower Bound on `ϑ'(L(A))`:**
`83 / 19 ≤ schrijverTheta (lineGraph coneAGraph)`, proved by the exact 7-vector integer
Gram matrix `P' = P + 2(e₀ + e₁₂)(e₀ + e₁₂)ᵀ` (`tr(P') = 76`, `sum(P') = 332`, entrywise `≥ 0`). -/
theorem coneA_schrijverTheta_ge_83_19 :
    (83 / 19 : ℝ) ≤ schrijverTheta (lineGraph coneAGraph) := by
  rw [← schrijverTheta_congr isoLineA]
  let P : Fin 14 → Fin 14 → ℤ := fun i j => (primalAPrimeArr.getD i.1 #[]).getD j.1 0
  let V : Fin 7 → Fin 14 → ℤ := fun k i => (primalAPrimeVArr.getD k.1 #[]).getD i.1 0
  have hcheck : allFin 14 (fun i => allFin 14 (fun j =>
      decide ((120 : ℤ) * P i j = sumFinInt 7 (fun k => (primalAPrimeW k : ℤ) * V k i * V k j)) &&
      decide (0 ≤ P i j) &&
      (if decide ((edgeAdjGraph edgesA).Adj i j) then decide (P i j = 0) else true))) = true := by
    decide
  have htr_check : sumFinInt 14 (fun i => P i i) = 76 := by decide
  have hsum_check : sumFinInt 14 (fun i => sumFinInt 14 (fun j => P i j)) = 332 := by decide
  have hP_psd : (Matrix.of fun i j : Fin 14 => (P i j : ℝ)).PosSemidef :=
    posSemidef_of_weighted_int_gram 120 (by decide) P primalAPrimeW V fun i j => by
      have hij := allFin_eq_true (allFin_eq_true hcheck i) j
      simp only [Bool.and_eq_true, decide_eq_true_eq, sumFinInt_eq_sum] at hij
      exact hij.1.1
  let B : Matrix (Fin 14) (Fin 14) ℝ := (1 / 76 : ℝ) • Matrix.of fun i j => (P i j : ℝ)
  have hB : IsSchrijverFeasible (edgeAdjGraph edgesA) B := by
    refine ⟨⟨posSemidef_smul (by norm_num) hP_psd, ?_, ?_⟩, ?_⟩
    · dsimp only [B]; rw [Matrix.trace_smul, smul_eq_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [sumFinInt_eq_sum] at htr_check
      have htrR : (∑ i : Fin 14, (P i i : ℝ)) = 76 := by exact_mod_cast htr_check
      rw [htrR]; norm_num
    · intro i j hadj
      have hij := allFin_eq_true (allFin_eq_true hcheck i) j
      simp only [Bool.and_eq_true, decide_eq_true_eq, hadj, ↓reduceIte] at hij
      simp [B, hij.2]
    · intro i j
      have hij := allFin_eq_true (allFin_eq_true hcheck i) j
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hij
      have hPnn : (0 : ℝ) ≤ (P i j : ℝ) := by exact_mod_cast hij.1.2
      simp only [B, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      positivity
  have hsumB : ∑ i : Fin 14, ∑ j : Fin 14, B i j = 83 / 19 := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, ← Finset.mul_sum]
    rw [sumFinInt_eq_sum] at hsum_check
    have h1 : ∀ i : Fin 14, sumFinInt 14 (fun j => P i j) = ∑ j : Fin 14, P i j :=
      fun i => sumFinInt_eq_sum 14 _
    simp_rw [h1] at hsum_check
    have hsumR : ∑ i : Fin 14, ∑ j : Fin 14, (P i j : ℝ) = 332 := by exact_mod_cast hsum_check
    rw [hsumR]; norm_num
  exact le_csSup (schrijverTheta_bddAbove (edgeAdjGraph edgesA)) ⟨B, hB, hsumB.symm⟩

/-- Exact matching number `matchingNumber coneAGraph = 4`. -/
lemma coneA_matchingNumber_eq_four : matchingNumber coneAGraph = 4 := by
  apply le_antisymm
  · obtain ⟨M, hM, hMcard⟩ := exists_isMaxMatching coneAGraph
    have h2 := hM.two_mul_card_le
    simp only [Fintype.card_fin] at h2
    omega
  · let M : Finset (Sym2 (Fin 9)) := {s(0, 1), s(2, 3), s(4, 8), s(5, 6)}
    have hM : IsMatching coneAGraph M := by
      refine ⟨fun e he => ?_, fun v => ?_⟩
      · simp only [M, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;>
          exact (@SimpleGraph.mem_edgeFinset _ coneAGraph _
            (@SimpleGraph.fintypeEdgeSet _ coneAGraph _ (fun a b => Classical.propDecidable _))).mpr (by decide)
      · fin_cases v <;> decide
    have hcard : M.card = 4 := by decide
    rw [← hcard]; exact hM.card_le_matchingNumber

end ExactGramCertificate

/-! ## Section 4: Flagship Strict 3-Way Hierarchy Separation on `Cone(A)` -/

/-- **Flagship Strict 3-Way Hierarchy Separation on `L(A)`:**
`4 ≤ las_+(L(A), 2) ≤ las(L(A), 2) ≤ 87/20 < 83/19 ≤ ϑ'(L(A)) ≤ 559/125 < 9/2 = ϑ(L(A))`.
Unconstrained Level-2 Lasserre strictly beats nonnegatively-constrained Level-1 Schrijver `ϑ'`,
which in turn strictly beats Lovász's `ϑ`, on `DATG`'s extremal `K₄`-free Tuza host `Cone(A)`. -/
theorem coneA_strict_three_way_hierarchy_separation :
    (4 : ℝ) ≤ lasserreNNIndepOpt (lineGraph coneAGraph) 2 ∧
    lasserreNNIndepOpt (lineGraph coneAGraph) 2 ≤ lasserreIndepOpt (lineGraph coneAGraph) 2 ∧
    lasserreIndepOpt (lineGraph coneAGraph) 2 ≤ 87 / 20 ∧
    (87 / 20 : ℝ) < 83 / 19 ∧
    (83 / 19 : ℝ) ≤ schrijverTheta (lineGraph coneAGraph) ∧
    schrijverTheta (lineGraph coneAGraph) ≤ 559 / 125 ∧
    (559 / 125 : ℝ) < 9 / 2 ∧
    lovaszTheta (lineGraph coneAGraph) = 9 / 2 := by
  have h4 : (4 : ℝ) ≤ lasserreNNIndepOpt (lineGraph coneAGraph) 2 := by
    have hα : (4 : ℝ) = (DATG.Core.IndependentSets.indepNum (lineGraph coneAGraph) : ℝ) := by
      rw [indepNum_lineGraph_eq_matchingNumber coneAGraph, coneA_matchingNumber_eq_four]
      norm_num
    rw [hα]
    exact indepNum_le_lasserreNNIndepOpt (lineGraph coneAGraph) (by decide)
  have hschr_ub : schrijverTheta (lineGraph coneAGraph) ≤ 559 / 125 := by
    have h := schrijverTheta_lineGraph_A_le
    linarith
  exact ⟨h4,
    lasserreNNIndepOpt_le_lasserreIndepOpt (lineGraph coneAGraph) (by decide),
    coneA_lasserre_level2_le_87_20,
    by norm_num,
    coneA_schrijverTheta_ge_83_19,
    hschr_ub,
    by norm_num,
    lovaszTheta_lineGraph_A_eq_nine_halves⟩

/-- **Full 10-Vertex `K₄`-Free Host Transfer (`Cone(A)` Triangle Conflict Graph):**
Transfers the entire strict 3-way hierarchy separation directly to the triangle conflict graph
of the 10-vertex, 14-triangle `K₄`-free private-edge Tuza host `G := coneGraph coneAGraph`. -/
theorem coneA_host_strict_three_way_hierarchy_separation :
    let G := coneGraph coneAGraph
    let cols : {t : UndirTri G // t ∈ allUndirTris G} → Finset (Sym2 (Option (Fin 9))) :=
      fun r => triEdges r.1
    G.CliqueFree 4 ∧
    IsPrivateRowSystem cols ∧
    nuUndir G (allUndirTris G) = 4 ∧
    tauUndir G (allUndirTris G) = 5 ∧
    (4 : ℝ) ≤ lasserreNNIndepOpt (conflictGraph cols) 2 ∧
    lasserreNNIndepOpt (conflictGraph cols) 2 ≤ lasserreIndepOpt (conflictGraph cols) 2 ∧
    lasserreIndepOpt (conflictGraph cols) 2 ≤ 87 / 20 ∧
    (87 / 20 : ℝ) < 83 / 19 ∧
    (83 / 19 : ℝ) ≤ schrijverTheta (conflictGraph cols) ∧
    schrijverTheta (conflictGraph cols) ≤ 559 / 125 ∧
    (559 / 125 : ℝ) < 9 / 2 ∧
    lovaszTheta (conflictGraph cols) = 9 / 2 ∧
    tauStarUndir G (allUndirTris G) = 9 / 2 := by
  dsimp only
  obtain ⟨hk4, hpriv, ⟨iso⟩, _, _⟩ := coneGraph_k4Free_and_invariants graphA_cliqueFree_three
  obtain ⟨_, _, hnu, htau, _, _, _, hτstar⟩ := coneA_strict_sdp_separation
  obtain ⟨h4, hnn, hlas2, hgap1, hschr_lb, hschr_ub, hgap2, hlov⟩ :=
    coneA_strict_three_way_hierarchy_separation
  rw [← DATG.Core.LasserreConditioning.lasserreNNIndepOpt_congr iso 2] at h4 hnn
  rw [← DATG.Core.LasserreConditioning.lasserreIndepOpt_congr iso 2] at hnn hlas2
  rw [← schrijverTheta_congr iso] at hschr_lb hschr_ub
  rw [← lovaszTheta_congr iso] at hlov
  exact ⟨hk4, hpriv, hnu, htau, h4, hnn, hlas2, hgap1, hschr_lb, hschr_ub, hgap2, hlov, hτstar⟩

end DATG.Targets.Tuza.ConeALevelTwoSeparation
